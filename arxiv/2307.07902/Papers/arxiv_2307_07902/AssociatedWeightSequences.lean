module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the regularization of
   sequences and associated weight functions", arXiv:2307.07902 (v1),
   https://arxiv.org/abs/2307.07902, DOI: https://doi.org/10.36045/j.bbms.230808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07902.AssociatedRepresentations
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-!
# Associated Weight Sequences and Restricted Duals

Formalization of Section 2.7 of Gerhard Schindl, *"On the regularization of sequences and
associated weight functions"* (`arXiv:2307.07902v1`), under standard Lean axioms.

## Main declarations

* `associatedWeightSeq`:
  `associatedWeightSeq_nonneg`, `associatedWeightSeq_le`, `associatedWeightSeq_zero`,
  `isPosSeq_associatedWeightSeq`, `associatedWeightSeq_eq_mul_exp_youngConjugate`,
  `isLogConvexWeightSeq_associatedWeightSeq`, `associatedWeightSeq_eq_self`, and
  `associatedWeightSeq_le_logConvexMinorant`.
* Finite-limit restricted dual `restrictedAssociatedWeightSeq`:
  `restrictedAssociatedWeightSeq_nonneg`, `restrictedAssociatedWeightSeq_le`,
  `restrictedAssociatedWeightSeq_zero`, `isPosSeq_restrictedAssociatedWeightSeq`,
  `isLogConvexWeightSeq_restrictedAssociatedWeightSeq`, `restrictedAssociatedWeightSeq_eq_self`, and
  `restrictedAssociatedWeightSeq_le_logConvexMinorant`.

## Source correspondence

* `arXiv:2307.07902v1`, Section 2.7 (`\label{assosequsect}`, L322–352):
  properties `(i)`–`(iii)` for `associatedWeightSeq` and the finite-limit variant
  `restrictedAssociatedWeightSeq`.

## Formalization Notes

None in Section 2.7.
-/

namespace Papers.arxiv_2307_07902

open Filter Topology
open scoped ENNReal

public section

/-! ### Section 2.7: Associated weight sequences `associatedWeightSeq` and restricted variant -/

private lemma associatedTerm_le_div_zero {M : ℕ → ℝ} (hM : IsPosSeq M) {t : ℝ} (_ht : 0 < t)
    (p : ℕ) :
    ENNReal.ofReal t ^ p / EReal.exp (associatedFun M t) ≤ ENNReal.ofReal (M p / M 0) := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  have h0_ne : ENNReal.ofReal (M 0) ≠ 0 := (ENNReal.ofReal_pos.mpr hM0).ne'
  have hp_ne : ENNReal.ofReal (M p) ≠ 0 := (ENNReal.ofReal_pos.mpr hMp).ne'
  have hle_exp :
      ENNReal.ofReal (M 0) * ENNReal.ofReal t ^ p / ENNReal.ofReal (M p) ≤
        EReal.exp (associatedFun M t) := by
    rw [exp_associatedFun_eq_iSup]
    exact le_iSup (fun q : ℕ ↦
      ENNReal.ofReal (M 0) * ENNReal.ofReal t ^ q / ENNReal.ofReal (M q)) p
  by_cases hE : EReal.exp (associatedFun M t) = ⊤
  · rw [hE, ENNReal.div_top]; exact bot_le
  · have hE0 : EReal.exp (associatedFun M t) ≠ 0 := by
      have h1 : (1 : ℝ≥0∞) ≤ EReal.exp (associatedFun M t) := by
        rw [← EReal.exp_zero, EReal.exp_le_exp_iff]; exact associatedFun_nonneg hM t
      exact (lt_of_lt_of_le zero_lt_one h1).ne'
    rw [ENNReal.div_le_iff hE0 hE, ENNReal.ofReal_div_of_pos hM0]
    rw [ENNReal.div_le_iff hp_ne ENNReal.ofReal_ne_top] at hle_exp
    have hmul := mul_le_mul_right hle_exp (ENNReal.ofReal (M 0))⁻¹
    rw [ENNReal.div_eq_inv_mul]
    calc ENNReal.ofReal t ^ p
        = (ENNReal.ofReal (M 0))⁻¹ * (ENNReal.ofReal (M 0) * ENNReal.ofReal t ^ p) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0_ne ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (M 0))⁻¹ * (EReal.exp (associatedFun M t) * ENNReal.ofReal (M p)) := hmul
      _ = (ENNReal.ofReal (M 0))⁻¹ * ENNReal.ofReal (M p) * EReal.exp (associatedFun M t) := by
          ring

private lemma exists_pos_lt_and_associatedFun_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) {C : ℝ} (hC : 0 < C) :
    ∃ t : ℝ, 0 < t ∧ t < C ∧ associatedFun M t = 0 := by
  have hinf : 0 < weightRootInf M := (weightRootLiminf_pos_iff hM).mp hι
  let u : ℝ≥0∞ := min (min (weightRootInf M) (ENNReal.ofReal C)) 1
  have hu_pos : 0 < u := lt_min (lt_min hinf (ENNReal.ofReal_pos.mpr hC)) zero_lt_one
  have hu_lt : u < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  let t : ℝ := u.toReal / 2
  have hu_pos_real : 0 < u.toReal := ENNReal.toReal_pos hu_pos.ne' hu_lt.ne
  have ht_pos : 0 < t := half_pos hu_pos_real
  have hu_le_C : u.toReal ≤ C := by
    rw [← ENNReal.toReal_ofReal hC.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ _).trans (min_le_right _ _))
  have ht_lt_C : t < C := by dsimp only [t]; linarith
  have ht_le_inf : ENNReal.ofReal t ≤ weightRootInf M := by
    refine (ENNReal.ofReal_le_ofReal (half_le_self hu_pos_real.le)).trans ?_
    rw [ENNReal.ofReal_toReal hu_lt.ne]
    exact (min_le_left _ _).trans (min_le_left _ _)
  exact ⟨t, ht_pos, ht_lt_C, associatedFun_eq_zero_of_le_weightRootInf hM hι ht_pos.le ht_le_inf⟩

private lemma mul_iSup_assoc_le {M : ℕ → ℝ} (hM : IsPosSeq M) {P : ℝ → Prop}
    (hP : ∀ x, P x → 0 < x) (p : ℕ) :
    M 0 * (⨆ t : {s : ℝ // P s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)).toReal ≤ M p := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  have hsup : (⨆ t : {s : ℝ // P s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)) ≤ ENNReal.ofReal (M p / M 0) :=
    iSup_le fun t ↦ associatedTerm_le_div_zero hM (hP t.1 t.2) p
  have htoReal : (⨆ t : {s : ℝ // P s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)).toReal ≤ M p / M 0 := by
    rw [← ENNReal.toReal_ofReal (div_pos hMp hM0).le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
  exact (mul_le_mul_of_nonneg_left htoReal hM0.le).trans_eq (mul_div_cancel₀ _ hM0.ne')

private lemma mul_iSup_assoc_zero {M : ℕ → ℝ} (hM : IsPosSeq M) {P : ℝ → Prop}
    (h_ex : ∃ t₀ : ℝ, P t₀ ∧ associatedFun M t₀ = 0) :
    M 0 * (⨆ t : {s : ℝ // P s},
      ENNReal.ofReal (t : ℝ) ^ 0 / EReal.exp (associatedFun M t)).toReal = M 0 := by
  rcases h_ex with ⟨t₀, ht₀, ht₀_zero⟩
  have hsup : (⨆ t : {s : ℝ // P s},
      ENNReal.ofReal (t : ℝ) ^ 0 / EReal.exp (associatedFun M t)) = 1 := by
    refine le_antisymm (iSup_le fun t ↦ ?_) (le_iSup_of_le ⟨t₀, ht₀⟩ ?_)
    · rw [pow_zero]
      have h1 : (1 : ℝ≥0∞) ≤ EReal.exp (associatedFun M t) := by
        rw [← EReal.exp_zero, EReal.exp_le_exp_iff]; exact associatedFun_nonneg hM t
      exact ENNReal.div_le_of_le_mul (by simpa using h1)
    · rw [pow_zero, ht₀_zero, EReal.exp_zero, div_one]
  rw [hsup, ENNReal.toReal_one, mul_one]

private lemma mul_iSup_assoc_pos {M : ℕ → ℝ} (hM : IsPosSeq M) {P : ℝ → Prop}
    (hP : ∀ x, P x → 0 < x) (h_ex : ∃ t₀ : ℝ, P t₀ ∧ associatedFun M t₀ = 0) (p : ℕ) :
    0 < M 0 * (⨆ t : {s : ℝ // P s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)).toReal := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  rcases h_ex with ⟨t₀, ht₀, ht₀_zero⟩
  have ht₀_pos : 0 < t₀ := hP t₀ ht₀
  have hle : ENNReal.ofReal (t₀ ^ p) ≤ ⨆ t : {s : ℝ // P s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t) := by
    refine le_iSup_of_le ⟨t₀, ht₀⟩ ?_
    rw [ht₀_zero, EReal.exp_zero, div_one, ENNReal.ofReal_pow ht₀_pos.le p]
  have htop : (⨆ t : {s : ℝ // P s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)) ≠ ⊤ :=
    (lt_of_le_of_lt (iSup_le fun (t : {s : ℝ // P s}) ↦
      associatedTerm_le_div_zero hM (hP t.1 t.2) p) ENNReal.ofReal_lt_top).ne
  have hpos : 0 < (⨆ t : {s : ℝ // P s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (pow_pos ht₀_pos p)) hle).ne' htop
  exact mul_pos hM0 hpos

private lemma isLogConvex_mul_iSup_assoc {M : ℕ → ℝ} (hM : IsPosSeq M) {P : ℝ → Prop}
    (hP : ∀ x, P x → 0 < x) :
    IsLogConvexWeightSeq (fun p ↦ M 0 * (⨆ t : {s : ℝ // P s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)).toReal) := by
  rw [isLogConvexWeightSeq_iff]
  intro p hp
  let S : ℕ → ℝ≥0∞ := fun q ↦ ⨆ t : {s : ℝ // P s},
    ENNReal.ofReal (t : ℝ) ^ q / EReal.exp (associatedFun M t)
  have hS_lt : ∀ q, S q < ⊤ := fun q ↦
    lt_of_le_of_lt (iSup_le fun t ↦ associatedTerm_le_div_zero hM (hP t.1 t.2) q)
      ENNReal.ofReal_lt_top
  have hSp_sq : S p ^ 2 ≤ S (p - 1) * S (p + 1) := by
    have hpt : S p ≤ (S (p - 1) * S (p + 1)) ^ (1 / 2 : ℝ) := by
      refine iSup_le fun t ↦ ?_
      have hterm_sq : (ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)) ^ 2 ≤
          S (p - 1) * S (p + 1) := by
        have hmul_eq : (ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)) ^ 2 =
            (ENNReal.ofReal (t : ℝ) ^ (p - 1) / EReal.exp (associatedFun M t)) *
              (ENNReal.ofReal (t : ℝ) ^ (p + 1) / EReal.exp (associatedFun M t)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sq, mul_mul_mul_comm,
            mul_mul_mul_comm (ENNReal.ofReal (t : ℝ) ^ (p - 1))]
          congr 1
          rw [← pow_add, ← pow_add, show p + p = (p - 1) + (p + 1) by omega]
        rw [hmul_eq]
        exact mul_le_mul' (le_iSup (fun x : {s : ℝ // P s} ↦
            ENNReal.ofReal (x : ℝ) ^ (p - 1) / EReal.exp (associatedFun M x)) t)
          (le_iSup (fun x : {s : ℝ // P s} ↦
            ENNReal.ofReal (x : ℝ) ^ (p + 1) / EReal.exp (associatedFun M x)) t)
      have hrpow := ENNReal.rpow_le_rpow hterm_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hrpow
      exact hrpow
    have hsq := ENNReal.rpow_le_rpow hpt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at hsq
    exact hsq
  have hreal_sq : (S p).toReal ^ 2 ≤ (S (p - 1)).toReal * (S (p + 1)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (hS_lt _).ne (hS_lt _).ne) hSp_sq
    simpa [ENNReal.toReal_pow, ENNReal.toReal_mul] using h
  change (M 0 * (S p).toReal) ^ 2 ≤ (M 0 * (S (p - 1)).toReal) * (M 0 * (S (p + 1)).toReal)
  calc (M 0 * (S p).toReal) ^ 2
      = (M 0) ^ 2 * (S p).toReal ^ 2 := by ring
    _ ≤ (M 0) ^ 2 * ((S (p - 1)).toReal * (S (p + 1)).toReal) :=
        mul_le_mul_of_nonneg_left hreal_sq (sq_nonneg (M 0))
    _ = (M 0 * (S (p - 1)).toReal) * (M 0 * (S (p + 1)).toReal) := by ring

/-- Non-negativity `0 ≤ associatedWeightSeq M p` for any positive sequence `M`. -/
theorem associatedWeightSeq_nonneg {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    0 ≤ associatedWeightSeq M p := by
  rw [associatedWeightSeq_apply]
  exact mul_nonneg (isPosSeq_iff.mp hM 0).le ENNReal.toReal_nonneg

/-- Pointwise bound `associatedWeightSeq M p ≤ M p` for any positive sequence `M` and `p : ℕ`. -/
theorem associatedWeightSeq_le {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    associatedWeightSeq M p ≤ M p := by
  rw [associatedWeightSeq_apply]
  exact mul_iSup_assoc_le hM (fun _ h ↦ h) p

/-- Normalization at `0`: `associatedWeightSeq M 0 = M 0` whenever `0 < weightRootLiminf M`. -/
theorem associatedWeightSeq_zero {M : ℕ → ℝ} (hM : IsPosSeq M) (hι : 0 < weightRootLiminf M) :
    associatedWeightSeq M 0 = M 0 := by
  rw [associatedWeightSeq_apply]
  rcases exists_pos_lt_and_associatedFun_zero hM hι zero_lt_one with ⟨t₀, ht₀_pos, _, ht₀_zero⟩
  exact mul_iSup_assoc_zero hM ⟨t₀, ht₀_pos, ht₀_zero⟩

/-- Strict positivity of `associatedWeightSeq M` whenever `0 < weightRootLiminf M`. -/
theorem isPosSeq_associatedWeightSeq {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) :
    IsPosSeq (associatedWeightSeq M) := by
  rcases exists_pos_lt_and_associatedFun_zero hM hι zero_lt_one with ⟨t₀, ht₀_pos, _, ht₀_zero⟩
  refine isPosSeq_iff.mpr fun p ↦ ?_
  rw [associatedWeightSeq_apply]
  exact mul_iSup_assoc_pos hM (fun _ h ↦ h) ⟨t₀, ht₀_pos, ht₀_zero⟩ p

/-- Young-conjugate representation
`associatedWeightSeq M p = M 0 * exp (youngConjugate (associatedFun M) p).toReal`. -/
theorem associatedWeightSeq_eq_mul_exp_youngConjugate {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) (p : ℕ) :
    associatedWeightSeq M p = M 0 * Real.exp (youngConjugate (associatedFun M) p).toReal := by
  let S : ℝ≥0∞ := ⨆ t : {s : ℝ // 0 < s},
    ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)
  have hS_pos : 0 < S := by
    rcases exists_pos_lt_and_associatedFun_zero hM hι zero_lt_one with ⟨t₀, ht₀_pos, _, ht₀_zero⟩
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (pow_pos ht₀_pos p)) ?_
    refine le_iSup_of_le ⟨t₀, ht₀_pos⟩ ?_
    rw [ht₀_zero, EReal.exp_zero, div_one, ENNReal.ofReal_pow ht₀_pos.le p]
  have hS_lt : S < ⊤ :=
    lt_of_le_of_lt (iSup_le fun t ↦ associatedTerm_le_div_zero hM t.2 p) ENNReal.ofReal_lt_top
  have hS_real : 0 < S.toReal := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  have hY_bot := youngConjugate_associatedFun_ne_bot hM hι p
  have hY_top := youngConjugate_associatedFun_ne_top hM (Nat.cast_nonneg p)
  let Y : ℝ := (youngConjugate (associatedFun M) p).toReal
  have hY_eq : youngConjugate (associatedFun M) p = (Y : EReal) :=
    (EReal.coe_toReal hY_top hY_bot).symm
  have hS_eq : S = ENNReal.ofReal (Real.exp Y) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun t ↦ ?_
      rcases eq_top_or_lt_top (associatedFun M t) with htop | hlt_top
      · rw [htop, EReal.exp_top, ENNReal.div_top]; exact bot_le
      · lift associatedFun M t to ℝ using ⟨hlt_top.ne, associatedFun_ne_bot hM t⟩ with w hw
        have hle_Y : (p : ℝ) * Real.log t - w ≤ Y := by
          have hle : (((p : ℝ) * Real.log t - w : ℝ) : EReal) ≤ (Y : EReal) := by
            rw [← hY_eq, youngConjugate_apply]
            refine le_iSup_of_le (Real.log t) ?_
            rw [Real.exp_log t.2, ← hw, EReal.coe_sub]
          exact EReal.coe_le_coe_iff.mp hle
        rw [← ENNReal.ofReal_pow t.2.le p, EReal.exp_coe,
          ← ENNReal.ofReal_div_of_pos (Real.exp_pos w)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_log t.2, ← Real.exp_nat_mul,
          ← Real.exp_add, show (p : ℝ) * Real.log t + -w = (p : ℝ) * Real.log t - w by ring]
        exact Real.exp_le_exp.mpr hle_Y
    · have hle_log : Y ≤ Real.log S.toReal := by
        have hle_E : (Y : EReal) ≤ (Real.log S.toReal : EReal) := by
          rw [← hY_eq, youngConjugate_apply]
          refine iSup_le fun s ↦ ?_
          rcases eq_top_or_lt_top (associatedFun M (Real.exp s)) with htop | hlt_top
          · rw [htop]; exact bot_le
          · lift associatedFun M (Real.exp s) to ℝ using
              ⟨hlt_top.ne, associatedFun_ne_bot hM (Real.exp s)⟩ with w hw
            rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
            have hterm_le : ENNReal.ofReal (Real.exp s) ^ p / EReal.exp (w : EReal) ≤ S := by
              rw [hw]; exact le_iSup (fun t : {x : ℝ // 0 < x} ↦
                ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t))
                ⟨Real.exp s, Real.exp_pos s⟩
            rw [← ENNReal.ofReal_pow (Real.exp_pos s).le p, EReal.exp_coe,
              ← ENNReal.ofReal_div_of_pos (Real.exp_pos w),
              ← ENNReal.ofReal_toReal hS_lt.ne,
              ENNReal.ofReal_le_ofReal_iff hS_real.le] at hterm_le
            have hexp_le : Real.exp ((p : ℝ) * s - w) ≤ S.toReal := by
              rwa [← Real.exp_nat_mul, ← Real.exp_sub] at hterm_le
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
        exact EReal.coe_le_coe_iff.mp hle_E
      conv_rhs => rw [← ENNReal.ofReal_toReal hS_lt.ne, ← Real.exp_log hS_real]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle_log)
  rw [associatedWeightSeq_apply]
  change M 0 * S.toReal = M 0 * Real.exp Y
  rw [hS_eq, ENNReal.toReal_ofReal (Real.exp_pos Y).le]

/-- `associatedWeightSeq M` is log-convex for any positive sequence `M`. -/
theorem isLogConvexWeightSeq_associatedWeightSeq {M : ℕ → ℝ} (hM : IsPosSeq M) :
    IsLogConvexWeightSeq (associatedWeightSeq M) := by
  simpa [associatedWeightSeq_def] using isLogConvex_mul_iSup_assoc hM (P := (0 < ·)) fun _ h ↦ h

/-- If `M` is positive and log-convex, then `associatedWeightSeq M = M`. -/
theorem associatedWeightSeq_eq_self {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) :
    associatedWeightSeq M = M := by
  ext p
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact associatedWeightSeq_zero hM (tendsto_weightQuot_and_rpow_inv_weightRootLiminf hM hlc).1
  · refine le_antisymm (associatedWeightSeq_le hM p) ?_
    have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
    have hMp : 0 < M p := isPosSeq_iff.mp hM p
    let μ := Ultradifferentiable.weightQuot M p
    have hμ : 0 < μ := weightQuot_pos hM p
    have hpos_val : 0 < M 0 * μ ^ p / M p := div_pos (mul_pos hM0 (pow_pos hμ p)) hMp
    have hsup_ge : ENNReal.ofReal (M p / M 0) ≤ ⨆ t : {s : ℝ // 0 < s},
        ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t) := by
      refine le_iSup_of_le ⟨μ, hμ⟩ ?_
      rw [associatedFun_weightQuot hM hlc hp, EReal.exp_coe, Real.exp_log hpos_val,
        ← ENNReal.ofReal_pow hμ.le p, ← ENNReal.ofReal_div_of_pos hpos_val]
      have hdiv_eq : μ ^ p / (M 0 * μ ^ p / M p) = M p / M 0 := by
        field_simp [hM0.ne', hMp.ne', hμ.ne']
      rw [hdiv_eq]
    have htop : (⨆ t : {s : ℝ // 0 < s},
        ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)) ≠ ⊤ :=
      (lt_of_le_of_lt (iSup_le fun t ↦ associatedTerm_le_div_zero hM t.2 p)
        ENNReal.ofReal_lt_top).ne
    have htoReal : M p / M 0 ≤ (⨆ t : {s : ℝ // 0 < s},
        ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal htop).mp hsup_ge
    rw [associatedWeightSeq_apply]
    exact (mul_div_cancel₀ (M p) hM0.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left htoReal hM0.le)

/-- For any positive sequence `M`, `associatedWeightSeq M ≤ logConvexMinorant M`. -/
theorem associatedWeightSeq_le_logConvexMinorant {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    associatedWeightSeq M p ≤ logConvexMinorant M p :=
  le_logConvexMinorant (associatedWeightSeq_nonneg hM)
    (isLogConvexWeightSeq_associatedWeightSeq hM) (associatedWeightSeq_le hM) p

/-- Non-negativity `0 ≤ restrictedAssociatedWeightSeq M C p` for any positive sequence `M`. -/
theorem restrictedAssociatedWeightSeq_nonneg {M : ℕ → ℝ} (hM : IsPosSeq M) (C : ℝ) (p : ℕ) :
    0 ≤ restrictedAssociatedWeightSeq M C p := by
  rw [restrictedAssociatedWeightSeq_apply]
  exact mul_nonneg (isPosSeq_iff.mp hM 0).le ENNReal.toReal_nonneg

/-- `restrictedAssociatedWeightSeq M C p ≤ M p` for any positive sequence `M`. -/
theorem restrictedAssociatedWeightSeq_le {M : ℕ → ℝ} (hM : IsPosSeq M) (C : ℝ) (p : ℕ) :
    restrictedAssociatedWeightSeq M C p ≤ M p := by
  rw [restrictedAssociatedWeightSeq_apply]
  exact mul_iSup_assoc_le hM (fun _ h ↦ h.1) p

/-- Normalization at `0`: `restrictedAssociatedWeightSeq M C 0 = M 0` whenever
`0 < weightRootLiminf M` and `0 < C`. -/
theorem restrictedAssociatedWeightSeq_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) {C : ℝ} (hC : 0 < C) :
    restrictedAssociatedWeightSeq M C 0 = M 0 := by
  rw [restrictedAssociatedWeightSeq_apply]
  rcases exists_pos_lt_and_associatedFun_zero hM hι hC with ⟨t₀, ht₀_pos, ht₀_lt, ht₀_zero⟩
  exact mul_iSup_assoc_zero hM ⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, ht₀_zero⟩

/-- Strict positivity of `restrictedAssociatedWeightSeq M C` whenever `0 < weightRootLiminf M`
and `0 < C`. -/
theorem isPosSeq_restrictedAssociatedWeightSeq {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) {C : ℝ} (hC : 0 < C) :
    IsPosSeq (restrictedAssociatedWeightSeq M C) := by
  rcases exists_pos_lt_and_associatedFun_zero hM hι hC with ⟨t₀, ht₀_pos, ht₀_lt, ht₀_zero⟩
  refine isPosSeq_iff.mpr fun p ↦ ?_
  rw [restrictedAssociatedWeightSeq_apply]
  exact mul_iSup_assoc_pos hM (fun _ h ↦ h.1) ⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, ht₀_zero⟩ p

/-- `restrictedAssociatedWeightSeq M C` is log-convex for any positive sequence `M` and `C : ℝ`.
-/
theorem isLogConvexWeightSeq_restrictedAssociatedWeightSeq {M : ℕ → ℝ} (hM : IsPosSeq M)
    (C : ℝ) :
    IsLogConvexWeightSeq (restrictedAssociatedWeightSeq M C) := by
  simpa [restrictedAssociatedWeightSeq_def] using
    isLogConvex_mul_iSup_assoc hM (P := fun x ↦ 0 < x ∧ x < C) fun _ h ↦ h.1

/-- If `M` is positive and log-convex with `(M p) ^ (1 / p) → C`, then
`restrictedAssociatedWeightSeq M C = M`, including when `weightQuot M p = C`. -/
theorem restrictedAssociatedWeightSeq_eq_self {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {C : ℝ}
    (hlim : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 C)) :
    restrictedAssociatedWeightSeq M C = M := by
  classical
  rcases pos_and_tendsto_weightQuot_of_tendsto_rpow_inv hM hlc hlim with ⟨hC_pos, hq⟩
  have hι : 0 < weightRootLiminf M := (tendsto_weightQuot_and_rpow_inv_weightRootLiminf hM hlc).1
  have hmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  ext p
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact restrictedAssociatedWeightSeq_zero hM hι hC_pos
  · refine le_antisymm (restrictedAssociatedWeightSeq_le hM C p) ?_
    have hMp : 0 < M p := isPosSeq_iff.mp hM p
    let S : ℝ≥0∞ := ⨆ t : {s : ℝ // 0 < s ∧ s < C},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)
    have hS_lt : S ≠ ⊤ :=
      (lt_of_le_of_lt (iSup_le fun t ↦ associatedTerm_le_div_zero hM t.2.1 p)
        ENNReal.ofReal_lt_top).ne
    have hle_C : Ultradifferentiable.weightQuot M p ≤ C :=
      weightQuot_le_of_tendsto hM hlc hq hp
    have hdiv_le_S : M p / M 0 ≤ S.toReal := by
      rcases lt_or_eq_of_le hle_C with hlt_C | heq_C
      · have hsup_ge : ENNReal.ofReal (M p / M 0) ≤ S := by
          let μ := Ultradifferentiable.weightQuot M p
          have hμ : 0 < μ := weightQuot_pos hM p
          have hpos_val : 0 < M 0 * μ ^ p / M p := div_pos (mul_pos hM0 (pow_pos hμ p)) hMp
          refine le_iSup_of_le ⟨μ, hμ, hlt_C⟩ ?_
          rw [associatedFun_weightQuot hM hlc hp, EReal.exp_coe, Real.exp_log hpos_val,
            ← ENNReal.ofReal_pow hμ.le p, ← ENNReal.ofReal_div_of_pos hpos_val]
          have hdiv_eq : μ ^ p / (M 0 * μ ^ p / M p) = M p / M 0 := by
            field_simp [hM0.ne', hMp.ne', hμ.ne']
          rw [hdiv_eq]
        exact (ENNReal.ofReal_le_iff_le_toReal hS_lt).mp hsup_ge
      · have hratio_tend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n + 2 : ℝ))) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
          refine h1.congr fun n ↦ ?_
          push_cast
          field_simp
          ring
        by_cases h1_eq : Ultradifferentiable.weightQuot M 1 = C
        · have hprod : M p / M 0 = C ^ p := by
            rw [div_zero_eq_prod_weightQuot hM p]
            calc ∏ i ∈ Finset.Icc 1 p, Ultradifferentiable.weightQuot M i
                = ∏ _i ∈ Finset.Icc 1 p, C := Finset.prod_congr rfl fun i hi ↦
                  le_antisymm (weightQuot_le_of_tendsto hM hlc hq (Finset.mem_Icc.mp hi).1)
                    (h1_eq ▸ hmono (by simp) (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).1)
              _ = C ^ p := by rw [Finset.prod_const, Nat.card_Icc]; simp
          let t_seq : ℕ → ℝ := fun n ↦ C * ((n + 1 : ℝ) / (n + 2 : ℝ))
          have ht_mem : ∀ n : ℕ, 0 < t_seq n ∧ t_seq n < C := fun n ↦
            ⟨mul_pos hC_pos (div_pos (by positivity) (by positivity)),
              (mul_lt_iff_lt_one_right hC_pos).mpr (by rw [div_lt_one (by positivity)]; linarith)⟩
          have hle_seq : ∀ n : ℕ, t_seq n ^ p ≤ S.toReal := fun n ↦ by
            refine (ENNReal.ofReal_le_iff_le_toReal hS_lt).mp ?_
            refine le_iSup_of_le ⟨t_seq n, ht_mem n⟩ ?_
            rw [associatedFun_eq_zero_of_le_weightQuot_one hM hlc (ht_mem n).1.le
                ((ht_mem n).2.le.trans_eq h1_eq.symm),
              EReal.exp_zero, div_one, ENNReal.ofReal_pow (ht_mem n).1.le p]
          have ht_tend : Tendsto (fun n : ℕ ↦ t_seq n ^ p) atTop (𝓝 (C ^ p)) := by
            have h1 : Tendsto t_seq atTop (𝓝 C) := by
              simpa [t_seq, mul_one] using hratio_tend.const_mul C
            exact h1.pow p
          exact hprod.le.trans (le_of_tendsto ht_tend (Filter.Eventually.of_forall hle_seq))
        · have h1_lt : Ultradifferentiable.weightQuot M 1 < C :=
            lt_of_le_of_ne (weightQuot_le_of_tendsto hM hlc hq le_rfl) h1_eq
          have h1_lt_p : 1 < p := by
            by_contra hle1
            have hp1 : p = 1 := by omega
            subst hp1
            exact h1_lt.ne heq_C
          let F := (Finset.Ico 1 p).filter (fun k ↦ Ultradifferentiable.weightQuot M k < C)
          have h1F : 1 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, h1_lt_p⟩, h1_lt⟩
          let q := F.max' ⟨1, h1F⟩
          have hqF : q ∈ F := Finset.max'_mem F ⟨1, h1F⟩
          have hq_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hqF).1
          have hq1 : 1 ≤ q := hq_mem.1
          have hqp : q < p := hq_mem.2
          have hμq_lt : Ultradifferentiable.weightQuot M q < C := (Finset.mem_filter.mp hqF).2
          have hμ_eq_C : ∀ i : ℕ, q + 1 ≤ i → i ≤ p → Ultradifferentiable.weightQuot M i = C :=
            fun i hqi hip ↦ by
              rcases eq_or_lt_of_le hip with rfl | hip_lt
              · exact heq_C
              · have hi_not : i ∉ F := fun hiF ↦ by
                  have := Finset.le_max' F i hiF
                  omega
                have hle := weightQuot_le_of_tendsto hM hlc hq (by omega : 1 ≤ i)
                have hnot_lt : ¬ Ultradifferentiable.weightQuot M i < C := fun hlt ↦
                  hi_not (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hip_lt⟩, hlt⟩)
                exact le_antisymm hle (not_lt.mp hnot_lt)
          have hμq1_eq : Ultradifferentiable.weightQuot M (q + 1) = C :=
            hμ_eq_C (q + 1) le_rfl hqp
          have hMp_div : M p / M q = C ^ (p - q) := by
            rw [div_eq_prod_weightQuot_Icc hM hqp.le]
            calc ∏ i ∈ Finset.Icc (q + 1) p, Ultradifferentiable.weightQuot M i
                = ∏ _i ∈ Finset.Icc (q + 1) p, C := Finset.prod_congr rfl fun i hi ↦
                  hμ_eq_C i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
              _ = C ^ (p - q) := by
                  rw [Finset.prod_const, Nat.card_Icc, show p + 1 - (q + 1) = p - q by omega]
          let μq := Ultradifferentiable.weightQuot M q
          have hμq_pos : 0 < μq := weightQuot_pos hM q
          have hMq_pos : 0 < M q := isPosSeq_iff.mp hM q
          let t_seq : ℕ → ℝ := fun n ↦ μq + (C - μq) * ((n + 1 : ℝ) / (n + 2 : ℝ))
          have ht_bounds : ∀ n : ℕ, μq < t_seq n ∧ t_seq n < C := fun n ↦ by
            have h01 : 0 < (n + 1 : ℝ) / (n + 2 : ℝ) ∧ (n + 1 : ℝ) / (n + 2 : ℝ) < 1 :=
              ⟨div_pos (by positivity) (by positivity),
                by rw [div_lt_one (by positivity)]; linarith⟩
            have hdiff : 0 < C - μq := sub_pos.mpr hμq_lt
            refine ⟨by dsimp only [t_seq]; nlinarith [h01.1], ?_⟩
            dsimp only [t_seq]; nlinarith [h01.2]
          have hle_seq : ∀ n : ℕ, (M q / M 0) * t_seq n ^ (p - q) ≤ S.toReal := fun n ↦ by
            have ht_mem : 0 < t_seq n ∧ t_seq n < C :=
              ⟨hμq_pos.trans (ht_bounds n).1, (ht_bounds n).2⟩
            refine (ENNReal.ofReal_le_iff_le_toReal hS_lt).mp ?_
            refine le_iSup_of_le ⟨t_seq n, ht_mem⟩ ?_
            have hω := associatedFun_eq_log_of_mem_Icc_weightQuot hM hlc hq1
              (ht_bounds n).1.le ((ht_bounds n).2.le.trans_eq hμq1_eq.symm)
            have hpos_val : 0 < M 0 * t_seq n ^ q / M q :=
              div_pos (mul_pos hM0 (pow_pos ht_mem.1 q)) hMq_pos
            rw [hω, EReal.exp_coe, Real.exp_log hpos_val, ← ENNReal.ofReal_pow ht_mem.1.le p,
              ← ENNReal.ofReal_div_of_pos hpos_val]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpq_eq : p = q + (p - q) := by omega
            conv_rhs => rw [hpq_eq, pow_add]
            have heq : M q / M 0 * t_seq n ^ (p - q) =
                t_seq n ^ q * t_seq n ^ (p - q) / (M 0 * t_seq n ^ q / M q) := by
              field_simp [hM0.ne', hMq_pos.ne', ht_mem.1.ne']
            exact heq.le
          have ht_tend : Tendsto (fun n : ℕ ↦ (M q / M 0) * t_seq n ^ (p - q)) atTop
              (𝓝 ((M q / M 0) * C ^ (p - q))) := by
            have h1 : Tendsto t_seq atTop (𝓝 C) := by
              simpa [t_seq, mul_one, add_sub_cancel] using
                (tendsto_const_nhds (x := μq)).add (hratio_tend.const_mul (C - μq))
            exact (h1.pow (p - q)).const_mul (M q / M 0)
          have hlim_eq : (M q / M 0) * C ^ (p - q) = M p / M 0 := by
            rw [← hMp_div]; field_simp [hM0.ne', hMq_pos.ne']
          exact hlim_eq ▸ le_of_tendsto ht_tend (Filter.Eventually.of_forall hle_seq)
    rw [restrictedAssociatedWeightSeq_apply]
    exact (mul_div_cancel₀ (M p) hM0.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hdiv_le_S hM0.le)

/-- For any positive sequence `M` and `C : ℝ`,
`restrictedAssociatedWeightSeq M C ≤ logConvexMinorant M`. -/
theorem restrictedAssociatedWeightSeq_le_logConvexMinorant {M : ℕ → ℝ} (hM : IsPosSeq M)
    (C : ℝ) (p : ℕ) :
    restrictedAssociatedWeightSeq M C p ≤ logConvexMinorant M p :=
  le_logConvexMinorant (restrictedAssociatedWeightSeq_nonneg hM C)
    (isLogConvexWeightSeq_restrictedAssociatedWeightSeq hM C)
    (restrictedAssociatedWeightSeq_le hM C) p

end

end Papers.arxiv_2307_07902
