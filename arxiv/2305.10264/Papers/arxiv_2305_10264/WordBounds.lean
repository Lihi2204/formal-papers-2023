module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoria Rudykh, Nikita Shulga, "Difference
   of irrationality measure functions", arXiv:2305.10264, https://arxiv.org/abs/2305.10264, DOI:
   https://doi.org/10.1007/s00605-023-01914-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10264.WordLemmas
import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange

/-!
# Complete-Quotient Tail Bounds, Moshchevitin's Word-Gap Lemma, and Dubickas's Theorem

This module formalizes Lemmas 7–9 (`\label{lemma3}`, `\label{lemma4}`, `\label{lemma6}`) and
Theorem 1 (`\label{dubic}`, together with the Kan–Moshchevitin sign-change theorem) from
Sections 1 and 2 of Viktoria Rudykh and Nikita Shulga, *Difference of irrationality measure
functions* (`arXiv:2305.10264`).

## Main declarations

- `Papers.«arxiv-2305.10264».sqrt_two_add_one_le_max_cfIter_of_cfPartQuot_eq_two`,
  `Papers.«arxiv-2305.10264».not_sqrt_two_add_one_le_min_cfIter_of_cfPartQuot_eq_two`,
  `Papers.«arxiv-2305.10264».five_halves_lt_cfIter_of_two_one`,
  `Papers.«arxiv-2305.10264».twenty_nine_twelfths_lt_cfIter_of_two_two_two_one`,
  `Papers.«arxiv-2305.10264».seventeen_sevenths_lt_cfIter_of_two_two_ge_three`: complete-quotient
  tail bounds at partial quotient $2$ and counterexample to the $\min$-formulation.
- `Papers.«arxiv-2305.10264».irrationalityMeasureFun_convDen_pred_lt_of_convDen_succ_le`,
  `Papers.«arxiv-2305.10264».irrationalityMeasureFun_convDen_lt_of_left_lt_right`,
  `Papers.«arxiv-2305.10264».exists_irrationalityMeasureFun_diff_ge_of_left_mem_denomWord`,
  `Papers.«arxiv-2305.10264».exists_irrationalityMeasureFun_diff_ge_of_right_mem_denomWord`:
  Kan–Moshchevitin convergent comparison inequality (convergent-denominator and word-order
  forms) and Moshchevitin's word-gap lemma.
- `Papers.«arxiv-2305.10264».infinite_distInt_lt_irrationalityMeasureFun`,
  `Papers.«arxiv-2305.10264».infinite_irrationalityMeasureFun_lt`,
  `Papers.«arxiv-2305.10264».infinite_irrationalityMeasureFun_sign_change`,
  `Papers.«arxiv-2305.10264».forall_exists_irrationalityMeasureFun_lt`: Dubickas's theorem and the
  Kan–Moshchevitin sign-change theorem.

## Source correspondence

In `main.tex` (`arXiv:2305.10264`):
- `\label{dubic}`: `infinite_distInt_lt_irrationalityMeasureFun`,
  `infinite_irrationalityMeasureFun_lt`, `infinite_irrationalityMeasureFun_sign_change`,
  `forall_exists_irrationalityMeasureFun_lt`.
- `\label{lemma3}`: `sqrt_two_add_one_le_max_cfIter_of_cfPartQuot_eq_two`,
  `sqrt_two_add_one_le_cfIter_or_succ_of_cfPartQuot_eq_two`,
  `not_sqrt_two_add_one_le_min_cfIter_of_cfPartQuot_eq_two`,
  `five_halves_lt_cfIter_of_two_one`, `twenty_nine_twelfths_lt_cfIter_of_two_two_two_one`,
  `seventeen_sevenths_lt_cfIter_of_two_two_ge_three`.
- `\label{lemma4}`: `irrationalityMeasureFun_convDen_pred_lt_of_convDen_succ_le`,
  `irrationalityMeasureFun_convDen_lt_of_left_lt_right`.
- `\label{lemma6}`: `exists_irrationalityMeasureFun_diff_ge_of_left_mem_denomWord`,
  `exists_irrationalityMeasureFun_diff_ge_of_right_mem_denomWord`.

## Formalization notes

- In Lemma 7 (`\label{lemma3}`, `arXiv:2305.10264`, Section 2), the displayed inequality writes
  $\min(\alpha_n, \alpha_{n+1}) \ge \sqrt{2} + 1$ when $a_n = 2$, whereas the proof and all
  downstream applications in Section 3 establish and use $\max(\alpha_n, \alpha_{n+1}) \ge
  \sqrt{2} + 1$ (equivalently $\alpha_n \ge \sqrt{2} + 1$ or $\alpha_{n+1} \ge \sqrt{2} + 1$). For
  example, at $\alpha = (\varphi + 1)^{-1}$ and $n = 1$, $a_1 = 2$ while
  $\min(\alpha_1, \alpha_2) = \varphi < \sqrt{2} + 1$
  (`not_sqrt_two_add_one_le_min_cfIter_of_cfPartQuot_eq_two`); the sharp statement with $\max$ is
  proved as `sqrt_two_add_one_le_max_cfIter_of_cfPartQuot_eq_two`.
-/

public section

namespace Papers.arxiv_2305_10264

open Real Dynamics PaperLib.Dynamics

/-! ### 1. Tail bounds at `a_n = 2`, Kan–Moshchevitin bridge, and Moshchevitin's gap lemma -/

private lemma cfIter_eq_cfPartQuot_add_one_div {α : ℝ} (hα : Irrational α) (n : ℕ) :
    cfIter α n = (cfPartQuot α n : ℝ) + 1 / cfIter α (n + 1) := by
  have hfr : Int.fract (cfIter α n) ≠ 0 := fun h0 ↦ by
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h0
    exact irrational_cfIter hα n ⟨m, by simpa using hm⟩
  rw [cfPartQuot_def, cfIter_succ, one_div, inv_inv, Int.floor_add_fract]

private lemma cfPartQuot_lt_cfIter {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (cfPartQuot α n : ℝ) < cfIter α n := by
  rw [cfIter_eq_cfPartQuot_add_one_div hα n]
  linarith [one_div_pos.mpr (zero_lt_one.trans (one_lt_cfIter_succ hα n))]

private lemma cfIter_lt_cfPartQuot_add_one (α : ℝ) (n : ℕ) :
    cfIter α n < (cfPartQuot α n : ℝ) + 1 := by
  rw [cfPartQuot_def]; exact Int.lt_floor_add_one (cfIter α n)

/-- Repaired tail bound at partial quotient `2`: for irrational `α` and `cfPartQuot α n = 2`,
`√2 + 1 ≤ max (cfIter α n) (cfIter α (n + 1))`. -/
theorem sqrt_two_add_one_le_max_cfIter_of_cfPartQuot_eq_two {α : ℝ} (hα : Irrational α) {n : ℕ}
    (ha : cfPartQuot α n = 2) :
    √2 + 1 ≤ max (cfIter α n) (cfIter α (n + 1)) := by
  rcases le_or_gt (√2 + 1) (cfIter α (n + 1)) with hge | hlt
  · exact hge.trans (le_max_right _ _)
  · refine (le_max_left _ _).trans' ?_
    have hy_pos : 0 < cfIter α (n + 1) := zero_lt_one.trans (one_lt_cfIter_succ hα n)
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hinv_eq : 1 / (√2 + 1) = √2 - 1 := by
      rw [one_div]; exact inv_eq_of_mul_eq_one_right (by linear_combination hsq)
    have hinv_lt : √2 - 1 < 1 / cfIter α (n + 1) :=
      hinv_eq ▸ one_div_lt_one_div_of_lt hy_pos hlt
    rw [cfIter_eq_cfPartQuot_add_one_div hα n, ha, Int.cast_ofNat]
    linarith

/-- Disjunctive form: for irrational `α` and `cfPartQuot α n = 2`, either `√2 + 1 ≤ cfIter α n`
or `√2 + 1 ≤ cfIter α (n + 1)`. -/
theorem sqrt_two_add_one_le_cfIter_or_succ_of_cfPartQuot_eq_two {α : ℝ} (hα : Irrational α) {n : ℕ}
    (ha : cfPartQuot α n = 2) :
    √2 + 1 ≤ cfIter α n ∨ √2 + 1 ≤ cfIter α (n + 1) :=
  le_max_iff.mp (sqrt_two_add_one_le_max_cfIter_of_cfPartQuot_eq_two hα ha)

/-- Counterexample to `\min(\alpha_n, \alpha_{n+1}) \ge \sqrt{2} + 1`: at
`α = (Real.goldenRatio + 1)⁻¹` and `n = 1`, `α` is irrational with `cfPartQuot α 1 = 2`, while
`min (cfIter α 1) (cfIter α 2) = Real.goldenRatio < √2 + 1`. -/
theorem not_sqrt_two_add_one_le_min_cfIter_of_cfPartQuot_eq_two :
    ∃ α : ℝ, Irrational α ∧ cfPartQuot α 1 = 2 ∧ min (cfIter α 1) (cfIter α 2) < √2 + 1 := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hα_irr : Irrational (Real.goldenRatio + 1)⁻¹ := by
    simpa using (Real.goldenRatio_irrational.add_intCast 1).inv
  have hα0 : 0 < (Real.goldenRatio + 1)⁻¹ := inv_pos.mpr (by linarith)
  have hα1 : (Real.goldenRatio + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hiter1 : cfIter (Real.goldenRatio + 1)⁻¹ 1 = Real.goldenRatio + 1 := by
    rw [cfIter_succ, cfIter_zero, Int.fract_eq_self.mpr ⟨hα0.le, hα1⟩, inv_inv]
  have hpq1 : cfPartQuot (Real.goldenRatio + 1)⁻¹ 1 = 2 := by
    rw [cfPartQuot_def, hiter1, Int.floor_eq_iff]
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hiter2 : cfIter (Real.goldenRatio + 1)⁻¹ 2 = Real.goldenRatio := by
    rw [cfIter_succ, hiter1,
      show Real.goldenRatio + 1 = Real.goldenRatio + (1 : ℤ) by push_cast; rfl,
      Int.fract_add_intCast, ← cfIter_zero Real.goldenRatio,
      ← cfIter_succ, cfIter_goldenRatio]
    rfl
  have h1_sqrt2 : (1 : ℝ) < √2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine ⟨(Real.goldenRatio + 1)⁻¹, hα_irr, hpq1, ?_⟩
  rw [hiter1, hiter2, min_eq_right (by linarith)]
  linarith

/-- If `α` is irrational with `cfPartQuot α n = 2` and `cfPartQuot α (n + 1) = 1`, then
`5 / 2 < cfIter α n`. -/
theorem five_halves_lt_cfIter_of_two_one {α : ℝ} (hα : Irrational α) {n : ℕ}
    (ha0 : cfPartQuot α n = 2) (ha1 : cfPartQuot α (n + 1) = 1) :
    5 / 2 < cfIter α n := by
  have hy_pos : 0 < cfIter α (n + 1) := zero_lt_one.trans (one_lt_cfIter_succ hα n)
  have hy_lt2 : cfIter α (n + 1) < 2 := by
    have := cfIter_lt_cfPartQuot_add_one α (n + 1)
    rw [ha1, Int.cast_one] at this; linarith
  rw [cfIter_eq_cfPartQuot_add_one_div hα n, ha0, Int.cast_ofNat]
  linarith [one_div_lt_one_div_of_lt hy_pos hy_lt2]

/-- If `α` is irrational with `(a_n, a_{n+1}, a_{n+2}, a_{n+3}) = (2, 2, 2, 1)`, then
`29 / 12 < cfIter α n`. -/
theorem twenty_nine_twelfths_lt_cfIter_of_two_two_two_one {α : ℝ} (hα : Irrational α) {n : ℕ}
    (ha0 : cfPartQuot α n = 2) (ha1 : cfPartQuot α (n + 1) = 2)
    (ha2 : cfPartQuot α (n + 2) = 2) (ha3 : cfPartQuot α (n + 3) = 1) :
    29 / 12 < cfIter α n := by
  have hiter2 : 5 / 2 < cfIter α (n + 2) := five_halves_lt_cfIter_of_two_one hα ha2 ha3
  have hiter1_lt : cfIter α (n + 1) < 12 / 5 := by
    rw [cfIter_eq_cfPartQuot_add_one_div hα (n + 1), ha1, Int.cast_ofNat]
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 5 / 2) hiter2]
  have hy_pos : 0 < cfIter α (n + 1) := zero_lt_one.trans (one_lt_cfIter_succ hα n)
  rw [cfIter_eq_cfPartQuot_add_one_div hα n, ha0, Int.cast_ofNat]
  linarith [one_div_lt_one_div_of_lt hy_pos hiter1_lt]

/-- If `α` is irrational with `cfPartQuot α n = 2`, `cfPartQuot α (n + 1) = 2`, and
`3 ≤ cfPartQuot α (n + 2)`, then `17 / 7 < cfIter α n`. -/
theorem seventeen_sevenths_lt_cfIter_of_two_two_ge_three {α : ℝ} (hα : Irrational α) {n : ℕ}
    (ha0 : cfPartQuot α n = 2) (ha1 : cfPartQuot α (n + 1) = 2)
    (ha2 : 3 ≤ cfPartQuot α (n + 2)) :
    17 / 7 < cfIter α n := by
  have hiter2 : (3 : ℝ) < cfIter α (n + 2) :=
    (show (3 : ℝ) ≤ (cfPartQuot α (n + 2) : ℝ) from mod_cast ha2).trans_lt
      (cfPartQuot_lt_cfIter hα (n + 2))
  have hiter1_lt : cfIter α (n + 1) < 7 / 3 := by
    rw [cfIter_eq_cfPartQuot_add_one_div hα (n + 1), ha1, Int.cast_ofNat]
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 3) hiter2]
  have hy_pos : 0 < cfIter α (n + 1) := zero_lt_one.trans (one_lt_cfIter_succ hα n)
  rw [cfIter_eq_cfPartQuot_add_one_div hα n, ha0, Int.cast_ofNat]
  linarith [one_div_lt_one_div_of_lt hy_pos hiter1_lt]

/-- **Lemma 8 (`\label{lemma4}`, Kan–Moshchevitin convergent comparison)**: if `α` and `β` are
irrational with `2 ≤ n`, `2 ≤ s`, and `convDen α (n + 1) ≤ convDen β s`, then
`ψ_β(t_{s-1}) < ψ_α(q_{n-1})`. -/
theorem irrationalityMeasureFun_convDen_pred_lt_of_convDen_succ_le {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) {n s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hconv : convDen α (n + 1) ≤ convDen β s) :
    β.irrationalityMeasureFun (convDen β (s - 1)) <
      α.irrationalityMeasureFun (convDen α (n - 1)) :=
  hα.irrationalityMeasureFun_convDen_lt_of_convDen_le hβ hn hs hconv

/-- Word-order form of the Kan–Moshchevitin inequality: if `denomWord α β p₁ = .left (n + 1)` and
`denomWord α β p₂ = .right s` with `p₁ ≤ p₂`, `2 ≤ n`, and `2 ≤ s`, then
`ψ_β(t_{s-1}) < ψ_α(q_{n-1})`. -/
theorem irrationalityMeasureFun_convDen_lt_of_left_lt_right {α β : ℝ} (hα : Irrational α)
    (hβ : Irrational β) {p₁ p₂ n s : ℕ} (hp : p₁ ≤ p₂) (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hw₁ : denomWord α β p₁ = .left (n + 1)) (hw₂ : denomWord α β p₂ = .right s) :
    β.irrationalityMeasureFun (convDen β (s - 1)) <
      α.irrationalityMeasureFun (convDen α (n - 1)) := by
  obtain ⟨_, hq_eq, _⟩ := (denomWord_eq_left_iff hα hβ).mp hw₁
  obtain ⟨_, ht_eq, _⟩ := (denomWord_eq_right_iff hα hβ).mp hw₂
  have hle : convDen α (n + 1) ≤ convDen β s := by
    rw [hq_eq, ht_eq]
    exact (denomUnionSeq_strictMono (β := β) (Or.inl hα)).monotone hp
  exact irrationalityMeasureFun_convDen_pred_lt_of_convDen_succ_le hα hβ hn hs hle

/-- Moshchevitin's word-gap lemma (`Q^r` form): if `DenomLetter.left r` (`Q^r`) occurs in
`denomWord α β` for irrational `α, β` and `C ≤ cfIter α (r + 1)`, then either
`(√C - 1) * min (ψ_α(t)) (ψ_β(t)) ≤ |ψ_α(t) - ψ_β(t)|` holds for every
`t ∈ [q_r(α) - 1, q_r(α))`, or it holds at `t = q_r(α)`. -/
theorem exists_irrationalityMeasureFun_diff_ge_of_left_mem_denomWord {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β)
    {r : ℕ} (hr : DenomLetter.left r ∈ Set.range (denomWord α β)) {C : ℝ}
    (hC : C ≤ cfIter α (r + 1)) :
    (∀ t ∈ Set.Ico ((convDen α r : ℝ) - 1) (convDen α r),
        (√C - 1) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
          |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|) ∨
      (√C - 1) * min (α.irrationalityMeasureFun (convDen α r))
          (β.irrationalityMeasureFun (convDen α r)) ≤
        |α.irrationalityMeasureFun (convDen α r) - β.irrationalityMeasureFun (convDen α r)| := by
  rcases le_or_gt C 1 with hC1 | hC1
  · refine Or.inr ?_
    have hsqrt : √C - 1 ≤ 0 := by linarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt hC1]
    have hmin : 0 ≤ min (α.irrationalityMeasureFun (convDen α r))
        (β.irrationalityMeasureFun (convDen α r)) :=
      le_min (Real.irrationalityMeasureFun_nonneg _ _) (Real.irrationalityMeasureFun_nonneg _ _)
    exact (mul_nonpos_of_nonpos_of_nonneg hsqrt hmin).trans (abs_nonneg _)
  · obtain ⟨hr1, hqr2, hq_lt⟩ := one_le_and_convDen_pred_lt_of_left_mem_denomWord hα hβ hr
    have hnotβ := (left_mem_range_denomWord_iff hα hβ).mp hr
    let qr := convDen α r
    have hqr_sub1_ge1 : (1 : ℝ) ≤ (qr : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (qr : ℝ) := mod_cast hqr2
      linarith
    have hqr_ge1 : (1 : ℝ) ≤ (qr : ℝ) := by linarith
    let l := lastConvDenIdx β ((qr : ℝ) - 1)
    have hl_le : (convDen β l : ℝ) ≤ (qr : ℝ) - 1 := convDen_lastConvDenIdx_le hβ hqr_sub1_ge1
    have hl_gt_sub1 : (qr : ℝ) - 1 < (convDen β (l + 1) : ℝ) :=
      lt_convDen_lastConvDenIdx_succ hβ ((qr : ℝ) - 1)
    have hqr_lt_tl1 : (qr : ℝ) < (convDen β (l + 1) : ℝ) := by
      have hcast : (qr : ℝ) < ((convDen β (l + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hle_nat : qr ≤ convDen β (l + 1) := Nat.lt_succ_iff.mp (mod_cast hcast)
      exact mod_cast hle_nat.lt_of_ne fun heq ↦ hnotβ ⟨l + 1, heq.symm⟩
    have hβ_const : ∀ t ∈ Set.Ico ((qr : ℝ) - 1) (qr : ℝ),
        β.irrationalityMeasureFun t = β.irrationalityMeasureFun qr := fun t ⟨ht_lo, ht_hi⟩ ↦ by
      rw [hβ.irrationalityMeasureFun_eq_cfApproxDist (hl_le.trans ht_lo) (ht_hi.trans hqr_lt_tl1),
        hβ.irrationalityMeasureFun_eq_cfApproxDist (hl_le.trans (by linarith)) hqr_lt_tl1]
    have hα_const : ∀ t ∈ Set.Ico ((qr : ℝ) - 1) (qr : ℝ),
        α.irrationalityMeasureFun t = α.irrationalityMeasureFun (convDen α (r - 1)) :=
      fun t ⟨ht_lo, ht_hi⟩ ↦ by
        have hpred_le : (convDen α (r - 1) : ℝ) ≤ (qr : ℝ) - 1 := by
          have hcast : (convDen α (r - 1) : ℝ) + 1 ≤ (qr : ℝ) := mod_cast hq_lt
          linarith
        have hsucc_eq : convDen α (r - 1 + 1) = qr := by dsimp only [qr]; congr 1; omega
        rw [hα.irrationalityMeasureFun_eq_cfApproxDist (n := r - 1) (hpred_le.trans ht_lo)
            (hsucc_eq.symm ▸ ht_hi),
          hα.irrationalityMeasureFun_eq_cfApproxDist (n := r - 1) le_rfl
            (hsucc_eq.symm ▸ mod_cast hq_lt)]
    let ξprev := α.irrationalityMeasureFun (convDen α (r - 1))
    let ξcur := α.irrationalityMeasureFun qr
    let y := β.irrationalityMeasureFun qr
    have hξcur_pos : 0 < ξcur := hα.irrationalityMeasureFun_pos hqr_ge1
    have hy_pos : 0 < y := hβ.irrationalityMeasureFun_pos hqr_ge1
    have hratio : ξprev / ξcur = cfIter α (r + 1) :=
      hα.irrationalityMeasureFun_convDen_pred_div hq_lt
    have hC_mul : C * ξcur ≤ ξprev := (le_div_iff₀ hξcur_pos).mp (hratio ▸ hC)
    have hsqrt_gt1 : 1 < √C := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hC1
    have hsqrt_pos : 0 < √C := zero_lt_one.trans hsqrt_gt1
    have hsqC : √C ^ 2 = C := Real.sq_sqrt (zero_le_one.trans hC1.le)
    rcases le_total (√C * ξcur) y with hhi | hlo
    · refine Or.inr ?_
      change (√C - 1) * min ξcur y ≤ |ξcur - y|
      have hξ_lt_y : ξcur < y := (lt_mul_of_one_lt_left hξcur_pos hsqrt_gt1).trans_le hhi
      rw [min_eq_left hξ_lt_y.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ_lt_y.le)]
      linarith
    · refine Or.inl fun t ht ↦ ?_
      rw [hα_const t ht, hβ_const t ht]
      change (√C - 1) * min ξprev y ≤ |ξprev - y|
      have hmul_y : √C * y ≤ ξprev := by
        calc √C * y ≤ √C * (√C * ξcur) := mul_le_mul_of_nonneg_left hlo hsqrt_pos.le
          _ = √C ^ 2 * ξcur := by ring
          _ = C * ξcur := by rw [hsqC]
          _ ≤ ξprev := hC_mul
      have hy_lt_ξprev : y < ξprev := (lt_mul_of_one_lt_left hy_pos hsqrt_gt1).trans_le hmul_y
      rw [min_eq_right hy_lt_ξprev.le, abs_of_nonneg (sub_nonneg.mpr hy_lt_ξprev.le)]
      linarith

/-- Symmetric `T_s` form of Moshchevitin's word-gap lemma: if `DenomLetter.right s` (`T_s`) occurs
in `denomWord α β` for irrational `α, β` and `C ≤ cfIter β (s + 1)`, then either
`(√C - 1) * min (ψ_α(t)) (ψ_β(t)) ≤ |ψ_α(t) - ψ_β(t)|` holds for every
`t ∈ [t_s(β) - 1, t_s(β))`, or it holds at `t = t_s(β)`. -/
theorem exists_irrationalityMeasureFun_diff_ge_of_right_mem_denomWord {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β)
    {s : ℕ} (hs : DenomLetter.right s ∈ Set.range (denomWord α β)) {C : ℝ}
    (hC : C ≤ cfIter β (s + 1)) :
    (∀ t ∈ Set.Ico ((convDen β s : ℝ) - 1) (convDen β s),
        (√C - 1) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
          |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|) ∨
      (√C - 1) * min (α.irrationalityMeasureFun (convDen β s))
          (β.irrationalityMeasureFun (convDen β s)) ≤
        |α.irrationalityMeasureFun (convDen β s) - β.irrationalityMeasureFun (convDen β s)| := by
  have hs' : DenomLetter.left s ∈ Set.range (denomWord β α) :=
    (left_mem_range_denomWord_iff hβ hα).mpr ((right_mem_range_denomWord_iff hα hβ).mp hs)
  rcases exists_irrationalityMeasureFun_diff_ge_of_left_mem_denomWord hβ hα hs' hC with h1 | h2
  · exact Or.inl fun t ht ↦ by rw [min_comm, abs_sub_comm]; exact h1 t ht
  · exact Or.inr (by rw [min_comm, abs_sub_comm]; exact h2)

/-! ### 2. Dubickas's theorem and the Kan–Moshchevitin sign-change theorem -/

private lemma convDen_mul_cfApproxDist_add_eq_one {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    (Dynamics.convDen ξ (k + 1) : ℝ) * cfApproxDist ξ k +
      (Dynamics.convDen ξ k : ℝ) * cfApproxDist ξ (k + 1) = 1 := by
  have h := den_convergent_mul_abs_err_add_eq_one (hξ.not_of_terminatedAt k)
  rw [← cfApproxDist_eq_abs_convergent hξ k,
    ← cfApproxDist_eq_abs_convergent hξ (k + 1),
    den_convergent_eq_convDen hξ k,
    den_convergent_eq_convDen hξ (k + 1)] at h
  exact h

/-- **Dubickas's theorem**: for any two irrational numbers `α, β : ℝ` with `α ± β ∉ ℤ`,
`Real.distInt (n * β) < α.irrationalityMeasureFun n` holds for infinitely many `n : ℕ` (`1 ≤ n`). -/
theorem infinite_distInt_lt_irrationalityMeasureFun {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    {n : ℕ | 1 ≤ n ∧ distInt ((n : ℝ) * β) < α.irrationalityMeasureFun n}.Infinite := by
  by_contra hfin_neg
  obtain ⟨N₀, hN₀⟩ := (Set.not_infinite.mp hfin_neg).bddAbove
  have hge_of_gt : ∀ n : ℕ, N₀ + 1 ≤ n → α.irrationalityMeasureFun n ≤ distInt ((n : ℝ) * β) := by
    intro n hn; by_contra! hlt; exact (hN₀ ⟨by omega, hlt⟩).not_gt (by omega)
  let M₀ := max (N₀ + 1) (Dynamics.convDen α 2)
  let S₁ := M₀ + 2
  have htS₁_ge : M₀ ≤ Dynamics.convDen β (S₁ - 1) := by
    simpa [S₁] using le_convDen_succ hβ M₀
  have hmonα := monotone_nat_of_le_succ (convDen_le_succ hα)
  have hmonβ := monotone_nat_of_le_succ (convDen_le_succ hβ)
  have hstep : ∀ s : ℕ, S₁ ≤ s →
      Dynamics.convDen β s <
        Dynamics.convDen α (Dynamics.lastConvDenIdx α (Dynamics.convDen β (s - 1)) + 2) := by
    intro s hs
    let j := Dynamics.lastConvDenIdx α (Dynamics.convDen β (s - 1))
    have hts1_ge : M₀ ≤ Dynamics.convDen β (s - 1) := htS₁_ge.trans (hmonβ (by omega))
    have hj2 : 2 ≤ j :=
      Dynamics.le_lastConvDenIdx_of_convDen_le hα
        (mod_cast (le_max_right (N₀ + 1) (Dynamics.convDen α 2)).trans hts1_ge)
    have hts1_ge1 : (1 : ℝ) ≤ (Dynamics.convDen β (s - 1) : ℝ) :=
      mod_cast Dynamics.one_le_convDen hβ (s - 1)
    have hqj_le : (Dynamics.convDen α j : ℝ) ≤ Dynamics.convDen β (s - 1) :=
      Dynamics.convDen_lastConvDenIdx_le hα hts1_ge1
    have hqj1_gt : (Dynamics.convDen β (s - 1) : ℝ) < Dynamics.convDen α (j + 1) :=
      Dynamics.lt_convDen_lastConvDenIdx_succ hα _
    have hψα_eq : α.irrationalityMeasureFun (Dynamics.convDen β (s - 1)) =
        α.irrationalityMeasureFun (Dynamics.convDen α j) := by
      rw [hα.irrationalityMeasureFun_eq_cfApproxDist hqj_le hqj1_gt,
        hα.irrationalityMeasureFun_eq_cfApproxDist le_rfl
          (mod_cast Dynamics.convDen_lt_succ_of_one_le hα (by omega))]
    have hψβ_eq : distInt ((Dynamics.convDen β (s - 1) : ℝ) * β) =
        β.irrationalityMeasureFun (Dynamics.convDen β (s - 1)) := by
      symm
      refine hβ.irrationalityMeasureFun_eq_distInt_convDen le_rfl ?_
      exact_mod_cast
        Dynamics.convDen_lt_succ_of_one_le hβ (show 1 ≤ s - 1 by dsimp only [S₁] at hs; omega)
    have hle_ψ : α.irrationalityMeasureFun (Dynamics.convDen α j) ≤
        β.irrationalityMeasureFun (Dynamics.convDen β (s - 1)) := by
      rw [← hψα_eq, ← hψβ_eq]
      exact hge_of_gt _ ((le_max_left (N₀ + 1) _).trans hts1_ge)
    by_contra! hge_conv
    have hkm := hα.irrationalityMeasureFun_convDen_lt_of_convDen_le hβ
      (n := j + 1) (s := s) (by omega) (by dsimp only [S₁] at hs; omega) hge_conv
    simp only [Nat.add_sub_cancel] at hkm
    linarith
  have hpairs_inf : {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      Dynamics.convDen α p.1 = Dynamics.convDen β p.2 ∧
      Dynamics.convDen α (p.1 + 1) = Dynamics.convDen β (p.2 + 1)}.Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨P, hP⟩ ↦ ?_
    obtain ⟨k, hk_def⟩ :
        ∃ k, k = max (P.1 + 2) (Dynamics.convDen β (S₁ - 1) + 2) := ⟨_, rfl⟩
    have hqk_gt : Dynamics.convDen β (S₁ - 1) < Dynamics.convDen α k := by
      have hle := le_convDen_succ hα (k - 1)
      rw [show k - 1 + 1 = k by omega] at hle
      omega
    have hex_m : ∃ m : ℕ, S₁ ≤ m ∧ Dynamics.convDen α k ≤ Dynamics.convDen β m :=
      ⟨max S₁ (Dynamics.convDen α k + 1), le_max_left _ _,
        (le_convDen_succ hβ (Dynamics.convDen α k)).trans (hmonβ (le_max_right _ _))⟩
    classical
    obtain ⟨s, hs_def⟩ : ∃ s, s = Nat.find hex_m := ⟨_, rfl⟩
    have hs_spec : S₁ ≤ s ∧ Dynamics.convDen α k ≤ Dynamics.convDen β s :=
      hs_def ▸ Nat.find_spec hex_m
    obtain ⟨hs_ge, hqk_le_ts⟩ := hs_spec
    have hts1_lt_qk : Dynamics.convDen β (s - 1) < Dynamics.convDen α k := by
      rcases eq_or_lt_of_le hs_ge with rfl | hgt
      · exact hqk_gt
      · by_contra! hle
        exact Nat.find_min hex_m (hs_def ▸ show s - 1 < s by omega) ⟨by omega, hle⟩
    obtain ⟨j, hj_def⟩ :
        ∃ j, j = Dynamics.lastConvDenIdx α (Dynamics.convDen β (s - 1)) := ⟨_, rfl⟩
    have hts1_ge : M₀ ≤ Dynamics.convDen β (s - 1) := htS₁_ge.trans (hmonβ (by omega))
    have hts1_ge1 : (1 : ℝ) ≤ (Dynamics.convDen β (s - 1) : ℝ) :=
      mod_cast Dynamics.one_le_convDen hβ (s - 1)
    have hqj_le : Dynamics.convDen α j ≤ Dynamics.convDen β (s - 1) := by
      rw [hj_def]; exact_mod_cast Dynamics.convDen_lastConvDenIdx_le hα hts1_ge1
    have hts_lt_qj2 : Dynamics.convDen β s < Dynamics.convDen α (j + 2) := by
      rw [hj_def]; exact hstep s hs_ge
    have hkj : k = j + 1 := by
      have h1 : j < k := by by_contra! hle; have := hmonα hle; omega
      have h2 : k < j + 2 := by by_contra! hge; have := hmonα hge; omega
      omega
    subst hkj
    have hj1 : 1 ≤ j := by omega
    have hs1 : 1 ≤ s - 1 := by dsimp only [S₁] at hs_ge; omega
    have hDα_j : cfApproxDist α j ≤ cfApproxDist β (s - 1) := by
      have h1 : α.irrationalityMeasureFun (Dynamics.convDen β (s - 1)) =
          cfApproxDist α j :=
        hα.irrationalityMeasureFun_eq_cfApproxDist (mod_cast hqj_le) (mod_cast hts1_lt_qk)
      have h2 : distInt ((Dynamics.convDen β (s - 1) : ℝ) * β) =
          cfApproxDist β (s - 1) :=
        distInt_convDen_eq_cfApproxDist_of_one_le hβ hs1
      rw [← h1, ← h2]
      exact hge_of_gt _ ((le_max_left (N₀ + 1) _).trans hts1_ge)
    have hDα_j1 : cfApproxDist α (j + 1) ≤ cfApproxDist β s := by
      have h1 : α.irrationalityMeasureFun (Dynamics.convDen β s) =
          cfApproxDist α (j + 1) :=
        hα.irrationalityMeasureFun_eq_cfApproxDist (mod_cast hqk_le_ts) (mod_cast hts_lt_qj2)
      have h2 : distInt ((Dynamics.convDen β s : ℝ) * β) = cfApproxDist β s :=
        distInt_convDen_eq_cfApproxDist_of_one_le hβ (by omega)
      rw [← h1, ← h2]
      exact hge_of_gt _ (((le_max_left (N₀ + 1) _).trans hts1_ge).trans
        (hts1_lt_qk.le.trans hqk_le_ts))
    have hidα := convDen_mul_cfApproxDist_add_eq_one hα j
    have hidβ := convDen_mul_cfApproxDist_add_eq_one hβ (s - 1)
    rw [show s - 1 + 1 = s by omega] at hidβ
    have hpos_s1 : 0 < cfApproxDist β (s - 1) := cfApproxDist_pos hβ (s - 1)
    have hpos_s : 0 < cfApproxDist β s := cfApproxDist_pos hβ s
    have hqj_R : (Dynamics.convDen α j : ℝ) ≤ Dynamics.convDen β (s - 1) := mod_cast hqj_le
    have hqj1_R : (Dynamics.convDen α (j + 1) : ℝ) ≤ Dynamics.convDen β s := mod_cast hqk_le_ts
    have hterm1 : (Dynamics.convDen α (j + 1) : ℝ) * cfApproxDist α j ≤
        (Dynamics.convDen β s : ℝ) * cfApproxDist β (s - 1) :=
      mul_le_mul hqj1_R hDα_j (cfApproxDist_nonneg α j) (Nat.cast_nonneg _)
    have hterm2 : (Dynamics.convDen α j : ℝ) * cfApproxDist α (j + 1) ≤
        (Dynamics.convDen β (s - 1) : ℝ) * cfApproxDist β s :=
      mul_le_mul hqj_R hDα_j1 (cfApproxDist_nonneg α (j + 1)) (Nat.cast_nonneg _)
    have heq_j1 : Dynamics.convDen α (j + 1) = Dynamics.convDen β s := by
      by_contra hne
      have hlt : (Dynamics.convDen α (j + 1) : ℝ) < Dynamics.convDen β s :=
        hqj1_R.lt_of_ne (mod_cast hne)
      have hstrict : (Dynamics.convDen α (j + 1) : ℝ) * cfApproxDist α j <
          (Dynamics.convDen β s : ℝ) * cfApproxDist β (s - 1) :=
        (mul_le_mul_of_nonneg_left hDα_j (Nat.cast_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right hlt hpos_s1)
      linarith
    have heq_j : Dynamics.convDen α j = Dynamics.convDen β (s - 1) := by
      by_contra hne
      have hlt : (Dynamics.convDen α j : ℝ) < Dynamics.convDen β (s - 1) :=
        hqj_R.lt_of_ne (mod_cast hne)
      have hstrict : (Dynamics.convDen α j : ℝ) * cfApproxDist α (j + 1) <
          (Dynamics.convDen β (s - 1) : ℝ) * cfApproxDist β s :=
        (mul_le_mul_of_nonneg_left hDα_j1 (Nat.cast_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right hlt hpos_s)
      linarith
    have hmem : (j, s - 1) ∈ {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        Dynamics.convDen α p.1 = Dynamics.convDen β p.2 ∧
        Dynamics.convDen α (p.1 + 1) = Dynamics.convDen β (p.2 + 1)} :=
      ⟨hj1, hs1, heq_j, by rwa [show s - 1 + 1 = s by omega]⟩
    have hjP : j ≤ P.1 := (hP hmem).1
    omega
  exact hpairs_inf (finite_convDen_eq_and_succ_eq hα hβ hsep)

/-- **Kan–Moshchevitin one-sided theorem**: for irrational `α, β : ℝ` with `α ± β ∉ ℤ`,
`β.irrationalityMeasureFun n < α.irrationalityMeasureFun n` holds for infinitely many `n : ℕ`
(`1 ≤ n`). -/
theorem infinite_irrationalityMeasureFun_lt {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    {n : ℕ | 1 ≤ n ∧ β.irrationalityMeasureFun n < α.irrationalityMeasureFun n}.Infinite := by
  refine (infinite_distInt_lt_irrationalityMeasureFun hα hβ hsep).mono ?_
  rintro n ⟨hn1, hlt⟩
  exact ⟨hn1, (irrationalityMeasureFun_le_distInt β hn1 le_rfl).trans_lt hlt⟩

/-- **Kan–Moshchevitin sign-change theorem** (`ℕ` form): for irrational `α, β : ℝ` with
`α ± β ∉ ℤ`, both `β.irrationalityMeasureFun n < α.irrationalityMeasureFun n` and
`α.irrationalityMeasureFun n < β.irrationalityMeasureFun n` hold for infinitely many `n : ℕ`
(`1 ≤ n`). -/
theorem infinite_irrationalityMeasureFun_sign_change {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    {n : ℕ | 1 ≤ n ∧ β.irrationalityMeasureFun n < α.irrationalityMeasureFun n}.Infinite ∧
      {n : ℕ | 1 ≤ n ∧ α.irrationalityMeasureFun n < β.irrationalityMeasureFun n}.Infinite := by
  have hsep' : ∀ z : ℤ, β + α ≠ z ∧ β - α ≠ z := fun z ↦
    ⟨by rw [add_comm]; exact (hsep z).1, fun h ↦ (hsep (-z)).2 (by push_cast; linarith)⟩
  exact ⟨infinite_irrationalityMeasureFun_lt hα hβ hsep,
    infinite_irrationalityMeasureFun_lt hβ hα hsep'⟩

/-- **Kan–Moshchevitin sign-change theorem** (real threshold form): for irrational `α, β : ℝ` with
`α ± β ∉ ℤ` and every `T : ℝ`, there exist `t₁ ≥ T` and `t₂ ≥ T` with
`β.irrationalityMeasureFun t₁ < α.irrationalityMeasureFun t₁` and
`α.irrationalityMeasureFun t₂ < β.irrationalityMeasureFun t₂`. -/
theorem forall_exists_irrationalityMeasureFun_lt {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) (T : ℝ) :
    (∃ t : ℝ, T ≤ t ∧ β.irrationalityMeasureFun t < α.irrationalityMeasureFun t) ∧
      (∃ t : ℝ, T ≤ t ∧ α.irrationalityMeasureFun t < β.irrationalityMeasureFun t) := by
  obtain ⟨hinf₁, hinf₂⟩ := infinite_irrationalityMeasureFun_sign_change hα hβ hsep
  obtain ⟨n₁, ⟨_, hlt₁⟩, hn₁⟩ := hinf₁.exists_gt ⌈T⌉₊
  obtain ⟨n₂, ⟨_, hlt₂⟩, hn₂⟩ := hinf₂.exists_gt ⌈T⌉₊
  exact ⟨⟨n₁, (Nat.le_ceil T).trans (mod_cast hn₁.le), hlt₁⟩,
    ⟨n₂, (Nat.le_ceil T).trans (mod_cast hn₂.le), hlt₂⟩⟩

end Papers.arxiv_2305_10264
