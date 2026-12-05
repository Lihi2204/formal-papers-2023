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

public import Papers.arxiv_2305_10264.WordBounds

/-!
# Single-Letter Partial-Quotient Restrictions, `B`-Block Structure, and Fibonacci Continuants

This module formalizes Propositions 10 and 11 (`\label{prop1}`, `\label{prop2}`), the Fibonacci
continuant identity (`\eqref{eq3}`), and the intermediate denominator inequality (`\eqref{qqt}`)
from Section 3 of Viktoria Rudykh and Nikita Shulga, *Difference of irrationality measure
functions* (`arXiv:2305.10264`).

## Main declarations

- `Papers.«arxiv-2305.10264».prop1_of_denomWord_left`,
  `Papers.«arxiv-2305.10264».prop1_of_denomWord_right`: Proposition 10 (`\label{prop1}`) — under
  the uniform small-difference assumption `|ψ_α(t) - ψ_β(t)| < C_2 min(ψ_α(t), ψ_β(t))` for
  `t ≥ T₀`, every late `Q^n` in `W` forces `α_{n+1} < K^2`, `a_{n+1} ∈ {1, 2}`, and
  `(a_{n+1}, a_{n+2}) ≠ (2, 1)`, with `a_{n+1} = 1` outside the strict sandwich
  `ξ_n < ψ_β(q_n) < ξ_{n-1}` (and symmetrically for `T_s`).
- `Papers.«arxiv-2305.10264».prop2_of_denomWord_block`: Proposition 11 (`\label{prop2}`) — along
  any late consecutive `B`-block `B^{n-1}_{s-1} ... B^{n+k}_{s+m}` with `k` letters `Q` and `m`
  letters `T`, one has `a_{n+1} = ... = a_{n+k-1} = 1`, `a_{n+k} ∈ {1, 2}` (when `1 ≤ k`), and
  `b_{s+1} = ... = b_{s+m-1} = 1`, `b_{s+m} ∈ {1, 2}` (when `1 ≤ m`).
- `Papers.«arxiv-2305.10264».convDen_add_eq_fib_mul`,
  `Papers.«arxiv-2305.10264».convDen_eq_fib_ratio_of_block_eq`,
  `Papers.«arxiv-2305.10264».convDen_succ_lt_of_block_gt`: continuant-Fibonacci expansion
  `q_{n+k} = F_{k'+1} q_n + F_{k'} q_{n-1}`, equation `\eqref{eq3}` for `t_s`, and inequality
  `\eqref{qqt}` (`q_{n+1} < t_s` when `2 ≤ k` and `m' + 1 ≤ k'`).

## Source correspondence

In `main.tex` (`arXiv:2305.10264`, Section 3):
- `\label{prop1}`: `prop1_of_denomWord_left`, `prop1_of_denomWord_right`.
- `\label{prop2}`: `prop2_of_denomWord_block`.
- `\eqref{eq3}`: `convDen_add_eq_fib_mul`, `convDen_eq_fib_ratio_of_block_eq`.
- `\eqref{qqt}`: `convDen_succ_lt_of_block_gt`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2305_10264

open Real Dynamics PaperLib.Dynamics

/-! ### 1. Proposition 10 (`\label{prop1}`): partial-quotient restrictions at `Q^n` and `T_s` -/

/-- Auxiliary plateau stability across `[q_n - 1/2, q_n + 1/2]` when `Q^n` occurs in
`denomWord α β`. -/
private lemma plateau_values_around_left_letter {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {n : ℕ} (hn : DenomLetter.left n ∈ Set.range (denomWord α β)) :
    let qr := convDen α n
    α.irrationalityMeasureFun ((qr : ℝ) - 1 / 2) =
        α.irrationalityMeasureFun (convDen α (n - 1)) ∧
      α.irrationalityMeasureFun ((qr : ℝ) + 1 / 2) = α.irrationalityMeasureFun qr ∧
      β.irrationalityMeasureFun ((qr : ℝ) - 1 / 2) = β.irrationalityMeasureFun qr ∧
      β.irrationalityMeasureFun ((qr : ℝ) + 1 / 2) = β.irrationalityMeasureFun qr := by
  obtain ⟨hn1, hqr2, hq_lt⟩ := one_le_and_convDen_pred_lt_of_left_mem_denomWord hα hβ hn
  have hnotβ := (left_mem_range_denomWord_iff hα hβ).mp hn
  let qr := convDen α n
  have hqr_sub_ge1 : (1 : ℝ) ≤ (qr : ℝ) - 1 / 2 := by
    have : (2 : ℝ) ≤ (qr : ℝ) := mod_cast hqr2
    linarith
  have hpred_le : (convDen α (n - 1) : ℝ) ≤ (qr : ℝ) - 1 / 2 := by
    have hcast : (convDen α (n - 1) : ℝ) + 1 ≤ (qr : ℝ) := mod_cast hq_lt
    linarith
  have hsucc_eq : convDen α (n - 1 + 1) = qr := by dsimp only [qr]; congr 1; omega
  have hα_left : α.irrationalityMeasureFun ((qr : ℝ) - 1 / 2) =
      α.irrationalityMeasureFun (convDen α (n - 1)) := by
    rw [hα.irrationalityMeasureFun_eq_cfApproxDist (n := n - 1) hpred_le
        (by rw [hsucc_eq]; linarith),
      hα.irrationalityMeasureFun_eq_cfApproxDist (n := n - 1) le_rfl
        (by rw [hsucc_eq]; exact_mod_cast hq_lt)]
  have hqn_lt_qn1 : (qr : ℝ) < (convDen α (n + 1) : ℝ) :=
    mod_cast convDen_lt_succ_of_one_le hα hn1
  have hqn_add_lt : (qr : ℝ) + 1 / 2 < (convDen α (n + 1) : ℝ) := by
    have hcast : (qr : ℝ) + 1 ≤ (convDen α (n + 1) : ℝ) :=
      mod_cast convDen_lt_succ_of_one_le hα hn1
    linarith
  have hα_right : α.irrationalityMeasureFun ((qr : ℝ) + 1 / 2) =
      α.irrationalityMeasureFun qr := by
    rw [hα.irrationalityMeasureFun_eq_cfApproxDist (n := n) (by linarith) hqn_add_lt,
      hα.irrationalityMeasureFun_eq_cfApproxDist (n := n) le_rfl hqn_lt_qn1]
  let l := lastConvDenIdx β ((qr : ℝ) - 1 / 2)
  have hl_le : (convDen β l : ℝ) ≤ (qr : ℝ) - 1 / 2 := convDen_lastConvDenIdx_le hβ hqr_sub_ge1
  have hl_gt : (qr : ℝ) - 1 / 2 < (convDen β (l + 1) : ℝ) :=
    lt_convDen_lastConvDenIdx_succ hβ ((qr : ℝ) - 1 / 2)
  have hqr_lt_tl1 : (qr : ℝ) < (convDen β (l + 1) : ℝ) := by
    have hcast : (qr : ℝ) < ((convDen β (l + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hle_nat : qr ≤ convDen β (l + 1) := Nat.lt_succ_iff.mp (mod_cast hcast)
    exact mod_cast hle_nat.lt_of_ne fun heq ↦ hnotβ ⟨l + 1, heq.symm⟩
  have hqr_add_lt_tl1 : (qr : ℝ) + 1 / 2 < (convDen β (l + 1) : ℝ) := by
    have hcast : (qr : ℝ) + 1 ≤ (convDen β (l + 1) : ℝ) := mod_cast hqr_lt_tl1
    linarith
  have hβ_left : β.irrationalityMeasureFun ((qr : ℝ) - 1 / 2) = β.irrationalityMeasureFun qr := by
    rw [hβ.irrationalityMeasureFun_eq_cfApproxDist hl_le hl_gt,
      hβ.irrationalityMeasureFun_eq_cfApproxDist (hl_le.trans (by linarith)) hqr_lt_tl1]
  have hβ_right : β.irrationalityMeasureFun ((qr : ℝ) + 1 / 2) = β.irrationalityMeasureFun qr := by
    rw [hβ.irrationalityMeasureFun_eq_cfApproxDist (hl_le.trans (by linarith)) hqr_add_lt_tl1,
      hβ.irrationalityMeasureFun_eq_cfApproxDist (hl_le.trans (by linarith)) hqr_lt_tl1]
  exact ⟨hα_left, hα_right, hβ_left, hβ_right⟩

/-- **Proposition 10 (`\label{prop1}`, `Q^n` form)**: under the small-difference assumption
`|ψ_α(t) - ψ_β(t)| < C_2 min(ψ_α(t), ψ_β(t))` for `t ≥ T₀`, if `Q^n` occurs in `denomWord α β`
with `T₀ ≤ q_n(α) - 1 / 2`:
1. If `ξ_n < ψ_β(q_n) < ξ_{n-1}`, then `α_{n+1} < K^2`, `a_{n+1} ∈ {1, 2}`, and
   `(a_{n+1}, a_{n+2}) ≠ (2, 1)`.
2. If `ξ_{n-1} ≤ ψ_β(q_n)` or `ψ_β(q_n) ≤ ξ_n`, then `α_{n+1} < K` and `a_{n+1} = 1`.
In particular, both (1) and (2) hold unconditionally whenever `Q^n` occurs with
`T₀ ≤ q_n(α) - 1 / 2`. -/
theorem prop1_of_denomWord_left {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n : ℕ} (hn : DenomLetter.left n ∈ Set.range (denomWord α β))
    (hT : T₀ ≤ (convDen α n : ℝ) - 1 / 2) :
    (α.irrationalityMeasureFun (convDen α n) < β.irrationalityMeasureFun (convDen α n) →
        β.irrationalityMeasureFun (convDen α n) <
          α.irrationalityMeasureFun (convDen α (n - 1)) →
        cfIter α (n + 1) < irrationalitySilverRatio ^ 2 ∧
          (cfPartQuot α (n + 1) = 1 ∨ cfPartQuot α (n + 1) = 2) ∧
          ¬ (cfPartQuot α (n + 1) = 2 ∧ cfPartQuot α (n + 2) = 1)) ∧
      ((α.irrationalityMeasureFun (convDen α (n - 1)) ≤
            β.irrationalityMeasureFun (convDen α n) ∨
          β.irrationalityMeasureFun (convDen α n) ≤
            α.irrationalityMeasureFun (convDen α n)) →
        cfIter α (n + 1) < irrationalitySilverRatio ∧ cfPartQuot α (n + 1) = 1) ∧
      cfIter α (n + 1) < irrationalitySilverRatio ^ 2 ∧
      (cfPartQuot α (n + 1) = 1 ∨ cfPartQuot α (n + 1) = 2) ∧
      ¬ (cfPartQuot α (n + 1) = 2 ∧ cfPartQuot α (n + 2) = 1) := by
  obtain ⟨_, hqr2, hq_lt⟩ := one_le_and_convDen_pred_lt_of_left_mem_denomWord hα hβ hn
  obtain ⟨hα_left, hα_right, hβ_left, hβ_right⟩ := plateau_values_around_left_letter hα hβ hn
  let qr := convDen α n
  let ξprev := α.irrationalityMeasureFun (convDen α (n - 1))
  let ξcur := α.irrationalityMeasureFun qr
  let y := β.irrationalityMeasureFun qr
  have hqr_ge1 : (1 : ℝ) ≤ (qr : ℝ) := by
    have : (2 : ℝ) ≤ (qr : ℝ) := mod_cast hqr2
    linarith
  have hξcur_pos : 0 < ξcur := hα.irrationalityMeasureFun_pos hqr_ge1
  have hy_pos : 0 < y := hβ.irrationalityMeasureFun_pos hqr_ge1
  have hratio : ξprev / ξcur = cfIter α (n + 1) :=
    hα.irrationalityMeasureFun_convDen_pred_div hq_lt
  have hK_eq : irrationalitySilverConst + 1 = irrationalitySilverRatio :=
    irrationalitySilverRatio_eq_add_one.symm
  have hpart1 : ξcur < y → y < ξprev →
      cfIter α (n + 1) < irrationalitySilverRatio ^ 2 ∧
        (cfPartQuot α (n + 1) = 1 ∨ cfPartQuot α (n + 1) = 2) ∧
        ¬ (cfPartQuot α (n + 1) = 2 ∧ cfPartQuot α (n + 2) = 1) := by
    intro hlt1 hlt2
    have h1 := heq1 (qr : ℝ) (by linarith)
    have h2 := heq1 ((qr : ℝ) - 1 / 2) hT
    change |ξcur - y| < irrationalitySilverConst * min ξcur y at h1
    rw [hα_left, hβ_left] at h2
    change |ξprev - y| < irrationalitySilverConst * min ξprev y at h2
    rw [min_eq_left hlt1.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt1.le)] at h1
    rw [min_eq_right hlt2.le, abs_of_nonneg (sub_nonneg.mpr hlt2.le)] at h2
    have hy_lt : y < irrationalitySilverRatio * ξcur := by
      linear_combination h1 + ξcur * hK_eq
    have hξprev_lt : ξprev < irrationalitySilverRatio * y := by
      linear_combination h2 + y * hK_eq
    have hK_pos : 0 < irrationalitySilverRatio := irrationalitySilverRatio_pos
    have hsq_mul : ξprev < irrationalitySilverRatio ^ 2 * ξcur := by
      calc ξprev < irrationalitySilverRatio * y := hξprev_lt
        _ < irrationalitySilverRatio * (irrationalitySilverRatio * ξcur) :=
            mul_lt_mul_of_pos_left hy_lt hK_pos
        _ = irrationalitySilverRatio ^ 2 * ξcur := by ring
    have hiter_lt : cfIter α (n + 1) < irrationalitySilverRatio ^ 2 := by
      rw [← hratio]; exact (div_lt_iff₀ hξcur_pos).mpr hsq_mul
    have hiter_gt1 : 1 < cfIter α (n + 1) := one_lt_cfIter_succ hα n
    have hK2_lt : irrationalitySilverRatio ^ 2 < 5 / 2 := by
      linarith [irrationalitySilverRatio_sq_lt_twenty_nine_twelfths.2]
    have hpq_ge1 : (1 : ℤ) ≤ cfPartQuot α (n + 1) := one_le_cfPartQuot_succ hα n
    have hpq_lt3 : cfPartQuot α (n + 1) < 3 := by
      have hfloor_le : (cfPartQuot α (n + 1) : ℝ) ≤ cfIter α (n + 1) := by
        rw [cfPartQuot_def]; exact Int.floor_le _
      exact_mod_cast (show (cfPartQuot α (n + 1) : ℝ) < 3 by linarith)
    refine ⟨hiter_lt, by omega, ?_⟩
    rintro ⟨ha1, ha2⟩
    have h52 := five_halves_lt_cfIter_of_two_one hα ha1 ha2
    linarith
  have hpart2 : (ξprev ≤ y ∨ y ≤ ξcur) →
      cfIter α (n + 1) < irrationalitySilverRatio ∧ cfPartQuot α (n + 1) = 1 := by
    intro hor
    have hxi_lt : ξcur < ξprev := by
      have h1_mul := (lt_div_iff₀ hξcur_pos).mp (hratio.symm ▸ one_lt_cfIter_succ hα n)
      rwa [one_mul] at h1_mul
    have hiter_lt : cfIter α (n + 1) < irrationalitySilverRatio := by
      rcases hor with hge | hle
      · have h := heq1 ((qr : ℝ) + 1 / 2) (by linarith)
        rw [hα_right, hβ_right] at h
        change |ξcur - y| < irrationalitySilverConst * min ξcur y at h
        have hlt_y : ξcur < y := hxi_lt.trans_le hge
        rw [min_eq_left hlt_y.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt_y.le)] at h
        have hmul : ξprev < irrationalitySilverRatio * ξcur := by
          calc ξprev ≤ y := hge
            _ < (irrationalitySilverConst + 1) * ξcur := by linarith
            _ = irrationalitySilverRatio * ξcur := by rw [hK_eq]
        rw [← hratio]; exact (div_lt_iff₀ hξcur_pos).mpr hmul
      · have h := heq1 ((qr : ℝ) - 1 / 2) hT
        rw [hα_left, hβ_left] at h
        change |ξprev - y| < irrationalitySilverConst * min ξprev y at h
        have hlt_prev : y < ξprev := hle.trans_lt hxi_lt
        rw [min_eq_right hlt_prev.le, abs_of_nonneg (sub_nonneg.mpr hlt_prev.le)] at h
        have hC2_pos : 0 < irrationalitySilverConst := irrationalitySilverConst_pos
        have hmul : ξprev < irrationalitySilverRatio * ξcur := by
          have hC2_le : irrationalitySilverConst * y ≤ irrationalitySilverConst * ξcur :=
            mul_le_mul_of_nonneg_left hle hC2_pos.le
          calc ξprev < (irrationalitySilverConst + 1) * ξcur := by linarith
            _ = irrationalitySilverRatio * ξcur := by rw [hK_eq]
        rw [← hratio]; exact (div_lt_iff₀ hξcur_pos).mpr hmul
    have hiter_gt1 : 1 < cfIter α (n + 1) := one_lt_cfIter_succ hα n
    have hK_lt2 : irrationalitySilverRatio < 2 := by
      linarith [irrationalitySilverRatio_lt]
    have hpq_ge1 : (1 : ℤ) ≤ cfPartQuot α (n + 1) := one_le_cfPartQuot_succ hα n
    have hpq_lt2 : cfPartQuot α (n + 1) < 2 := by
      have hfloor_le : (cfPartQuot α (n + 1) : ℝ) ≤ cfIter α (n + 1) := by
        rw [cfPartQuot_def]; exact Int.floor_le _
      exact_mod_cast (show (cfPartQuot α (n + 1) : ℝ) < 2 by linarith)
    exact ⟨hiter_lt, by omega⟩
  refine ⟨hpart1, hpart2, ?_⟩
  rcases lt_or_ge ξcur y with h1 | h1
  · rcases lt_or_ge y ξprev with h2 | h2
    · exact hpart1 h1 h2
    · obtain ⟨hlt, hpq⟩ := hpart2 (Or.inl h2)
      have hK_gt1 : 1 < irrationalitySilverRatio := by
        rw [irrationalitySilverRatio_eq_add_one]; linarith [irrationalitySilverConst_pos]
      have hK_lt_sq : irrationalitySilverRatio < irrationalitySilverRatio ^ 2 := by
        nlinarith [irrationalitySilverRatio_pos]
      exact ⟨hlt.trans hK_lt_sq, Or.inl hpq, by omega⟩
  · obtain ⟨hlt, hpq⟩ := hpart2 (Or.inr h1)
    have hK_gt1 : 1 < irrationalitySilverRatio := by
      rw [irrationalitySilverRatio_eq_add_one]; linarith [irrationalitySilverConst_pos]
    have hK_lt_sq : irrationalitySilverRatio < irrationalitySilverRatio ^ 2 := by
      nlinarith [irrationalitySilverRatio_pos]
    exact ⟨hlt.trans hK_lt_sq, Or.inl hpq, by omega⟩

/-- Symmetric `T_s` form of Proposition 10 (`\label{prop1}`). -/
theorem prop1_of_denomWord_right {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {s : ℕ} (hs : DenomLetter.right s ∈ Set.range (denomWord α β))
    (hT : T₀ ≤ (convDen β s : ℝ) - 1 / 2) :
    cfIter β (s + 1) < irrationalitySilverRatio ^ 2 ∧
      (cfPartQuot β (s + 1) = 1 ∨ cfPartQuot β (s + 1) = 2) ∧
      ¬ (cfPartQuot β (s + 1) = 2 ∧ cfPartQuot β (s + 2) = 1) := by
  have heq1' : ∀ t : ℝ, T₀ ≤ t →
      |β.irrationalityMeasureFun t - α.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (β.irrationalityMeasureFun t) (α.irrationalityMeasureFun t) := fun t ht ↦ by
    rw [abs_sub_comm, min_comm]; exact heq1 t ht
  have hs' : DenomLetter.left s ∈ Set.range (denomWord β α) :=
    (left_mem_range_denomWord_iff hβ hα).mpr ((right_mem_range_denomWord_iff hα hβ).mp hs)
  exact (prop1_of_denomWord_left hβ hα heq1' hs' hT).2.2

/-! ### 2. Proposition 11 (`\label{prop2}`): partial quotients along consecutive `B`-blocks -/

/-- **Proposition 11 (`\label{prop2}`)**: if `denomWord α β k₁ = B^{n-1}_{s-1}` and
`denomWord α β k₂ = B^{n+k}_{s+m}` are consecutive `B`-letters (`2 ≤ n`, `2 ≤ s`, `1 ≤ k₁ < k₂`)
with `k` intermediate `Q`-letters and `m` intermediate `T`-letters, and `T₀ ≤ q_n(α) - 1` and
`T₀ ≤ t_s(β) - 1`, then:
- if `1 ≤ k`, then `a_{n+i} = 1` for all `1 ≤ i ≤ k - 1`, and `a_{n+k} ∈ {1, 2}`;
- if `1 ≤ m`, then `b_{s+j} = 1` for all `1 ≤ j ≤ m - 1`, and `b_{s+m} ∈ {1, 2}`. -/
theorem prop2_of_denomWord_block {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {k₁ k₂ n s : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ < k₂) (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hmid : ∀ p, k₁ < p → p < k₂ → ¬ (denomWord α β p).IsBoth)
    (hTα : T₀ ≤ (convDen α n : ℝ) - 1) (hTβ : T₀ ≤ (convDen β s : ℝ) - 1) :
    let k := ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsLeft}).card
    let m := ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsRight}).card
    denomWord α β k₁ = .both (n - 1) (s - 1) →
    denomWord α β k₂ = .both (n + k) (s + m) →
      (1 ≤ k →
        (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1) ∧
          (cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2)) ∧
      (1 ≤ m →
        (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → cfPartQuot β (s + j) = 1) ∧
          (cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2)) := by
  intro k m hb₁ hb₂
  obtain ⟨_, _, _, _, _, hL_ex, hR_ex⟩ :=
    denomWord_block_between_both hα hβ hk₁ hk hb₁ hb₂ hmid
  have hmonα := monotone_nat_of_le_succ (convDen_le_succ hα)
  have hmonβ := monotone_nat_of_le_succ (convDen_le_succ hβ)
  have hleft_part : 1 ≤ k →
      (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1) ∧
        (cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2) := by
    intro hk1
    have hmem_last : DenomLetter.left (n + k - 1) ∈ Set.range (denomWord α β) := by
      obtain ⟨p, _, hpw⟩ := hL_ex (n + k - 1) (by omega) (by omega)
      exact ⟨p, hpw⟩
    have hT_last : T₀ ≤ (convDen α (n + k - 1) : ℝ) - 1 / 2 := by
      have hle : (convDen α n : ℝ) ≤ (convDen α (n + k - 1) : ℝ) := mod_cast hmonα (by omega)
      linarith
    have hlast_or : cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2 := by
      have h := (prop1_of_denomWord_left hα hβ heq1 hmem_last hT_last).2.2.2.1
      rwa [show n + k - 1 + 1 = n + k by omega] at h
    refine ⟨fun i hi1 hi2 ↦ ?_, hlast_or⟩
    have hmem_i0 : DenomLetter.left (n + i - 1) ∈ Set.range (denomWord α β) := by
      obtain ⟨p, _, hpw⟩ := hL_ex (n + i - 1) (by omega) (by omega)
      exact ⟨p, hpw⟩
    have hmem_i1 : DenomLetter.left (n + i) ∈ Set.range (denomWord α β) := by
      obtain ⟨p, _, hpw⟩ := hL_ex (n + i) (by omega) (by omega)
      exact ⟨p, hpw⟩
    have hT_i0 : T₀ ≤ (convDen α (n + i - 1) : ℝ) - 1 / 2 := by
      have hle : (convDen α n : ℝ) ≤ (convDen α (n + i - 1) : ℝ) := mod_cast hmonα (by omega)
      linarith
    have hi_or : cfPartQuot α (n + i) = 1 ∨ cfPartQuot α (n + i) = 2 := by
      have h := (prop1_of_denomWord_left hα hβ heq1 hmem_i0 hT_i0).2.2.2.1
      rwa [show n + i - 1 + 1 = n + i by omega] at h
    rcases hi_or with h1 | h2
    · exact h1
    · exfalso
      have hsqrt_eq : √(√2 + 1) - 1 = irrationalitySilverConst :=
        irrationalitySilverConst_def.symm
      rcases sqrt_two_add_one_le_cfIter_or_succ_of_cfPartQuot_eq_two hα h2 with hge0 | hge1
      · have hC : √2 + 1 ≤ cfIter α ((n + i - 1) + 1) := by
          rwa [show n + i - 1 + 1 = n + i by omega]
        rcases exists_irrationalityMeasureFun_diff_ge_of_left_mem_denomWord hα hβ hmem_i0 hC with
          hIco | hpt
        · have ht_ge : T₀ ≤ (convDen α (n + i - 1) : ℝ) - 1 := by
            have hle : (convDen α n : ℝ) ≤ (convDen α (n + i - 1) : ℝ) := mod_cast hmonα (by omega)
            linarith
          have hlt := heq1 ((convDen α (n + i - 1) : ℝ) - 1) ht_ge
          have hge := hIco ((convDen α (n + i - 1) : ℝ) - 1)
            (Set.left_mem_Ico.mpr (by linarith))
          rw [hsqrt_eq] at hge
          linarith
        · have ht_ge : T₀ ≤ (convDen α (n + i - 1) : ℝ) := by
            have hle : (convDen α n : ℝ) ≤ (convDen α (n + i - 1) : ℝ) := mod_cast hmonα (by omega)
            linarith
          have hlt := heq1 (convDen α (n + i - 1) : ℝ) ht_ge
          rw [hsqrt_eq] at hpt
          linarith
      · rcases exists_irrationalityMeasureFun_diff_ge_of_left_mem_denomWord hα hβ hmem_i1 hge1 with
          hIco | hpt
        · have ht_ge : T₀ ≤ (convDen α (n + i) : ℝ) - 1 := by
            have hle : (convDen α n : ℝ) ≤ (convDen α (n + i) : ℝ) := mod_cast hmonα (by omega)
            linarith
          have hlt := heq1 ((convDen α (n + i) : ℝ) - 1) ht_ge
          have hge := hIco ((convDen α (n + i) : ℝ) - 1) (Set.left_mem_Ico.mpr (by linarith))
          rw [hsqrt_eq] at hge
          linarith
        · have ht_ge : T₀ ≤ (convDen α (n + i) : ℝ) := by
            have hle : (convDen α n : ℝ) ≤ (convDen α (n + i) : ℝ) := mod_cast hmonα (by omega)
            linarith
          have hlt := heq1 (convDen α (n + i) : ℝ) ht_ge
          rw [hsqrt_eq] at hpt
          linarith
  have hright_part : 1 ≤ m →
      (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → cfPartQuot β (s + j) = 1) ∧
        (cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2) := by
    intro hm1
    have hmem_last : DenomLetter.right (s + m - 1) ∈ Set.range (denomWord α β) := by
      obtain ⟨p, _, hpw⟩ := hR_ex (s + m - 1) (by omega) (by omega)
      exact ⟨p, hpw⟩
    have hT_last : T₀ ≤ (convDen β (s + m - 1) : ℝ) - 1 / 2 := by
      have hle : (convDen β s : ℝ) ≤ (convDen β (s + m - 1) : ℝ) := mod_cast hmonβ (by omega)
      linarith
    have hlast_or : cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2 := by
      have h := (prop1_of_denomWord_right hα hβ heq1 hmem_last hT_last).2.1
      rwa [show s + m - 1 + 1 = s + m by omega] at h
    refine ⟨fun j hj1 hj2 ↦ ?_, hlast_or⟩
    have hmem_j0 : DenomLetter.right (s + j - 1) ∈ Set.range (denomWord α β) := by
      obtain ⟨p, _, hpw⟩ := hR_ex (s + j - 1) (by omega) (by omega)
      exact ⟨p, hpw⟩
    have hmem_j1 : DenomLetter.right (s + j) ∈ Set.range (denomWord α β) := by
      obtain ⟨p, _, hpw⟩ := hR_ex (s + j) (by omega) (by omega)
      exact ⟨p, hpw⟩
    have hT_j0 : T₀ ≤ (convDen β (s + j - 1) : ℝ) - 1 / 2 := by
      have hle : (convDen β s : ℝ) ≤ (convDen β (s + j - 1) : ℝ) := mod_cast hmonβ (by omega)
      linarith
    have hj_or : cfPartQuot β (s + j) = 1 ∨ cfPartQuot β (s + j) = 2 := by
      have h := (prop1_of_denomWord_right hα hβ heq1 hmem_j0 hT_j0).2.1
      rwa [show s + j - 1 + 1 = s + j by omega] at h
    rcases hj_or with h1 | h2
    · exact h1
    · exfalso
      have hsqrt_eq : √(√2 + 1) - 1 = irrationalitySilverConst :=
        irrationalitySilverConst_def.symm
      rcases sqrt_two_add_one_le_cfIter_or_succ_of_cfPartQuot_eq_two hβ h2 with hge0 | hge1
      · have hC : √2 + 1 ≤ cfIter β ((s + j - 1) + 1) := by
          rwa [show s + j - 1 + 1 = s + j by omega]
        rcases exists_irrationalityMeasureFun_diff_ge_of_right_mem_denomWord hα hβ hmem_j0 hC with
          hIco | hpt
        · have ht_ge : T₀ ≤ (convDen β (s + j - 1) : ℝ) - 1 := by
            have hle : (convDen β s : ℝ) ≤ (convDen β (s + j - 1) : ℝ) := mod_cast hmonβ (by omega)
            linarith
          have hlt := heq1 ((convDen β (s + j - 1) : ℝ) - 1) ht_ge
          have hge := hIco ((convDen β (s + j - 1) : ℝ) - 1)
            (Set.left_mem_Ico.mpr (by linarith))
          rw [hsqrt_eq] at hge
          linarith
        · have ht_ge : T₀ ≤ (convDen β (s + j - 1) : ℝ) := by
            have hle : (convDen β s : ℝ) ≤ (convDen β (s + j - 1) : ℝ) := mod_cast hmonβ (by omega)
            linarith
          have hlt := heq1 (convDen β (s + j - 1) : ℝ) ht_ge
          rw [hsqrt_eq] at hpt
          linarith
      · rcases exists_irrationalityMeasureFun_diff_ge_of_right_mem_denomWord hα hβ hmem_j1 hge1 with
          hIco | hpt
        · have ht_ge : T₀ ≤ (convDen β (s + j) : ℝ) - 1 := by
            have hle : (convDen β s : ℝ) ≤ (convDen β (s + j) : ℝ) := mod_cast hmonβ (by omega)
            linarith
          have hlt := heq1 ((convDen β (s + j) : ℝ) - 1) ht_ge
          have hge := hIco ((convDen β (s + j) : ℝ) - 1) (Set.left_mem_Ico.mpr (by linarith))
          rw [hsqrt_eq] at hge
          linarith
        · have ht_ge : T₀ ≤ (convDen β (s + j) : ℝ) := by
            have hle : (convDen β s : ℝ) ≤ (convDen β (s + j) : ℝ) := mod_cast hmonβ (by omega)
            linarith
          have hlt := heq1 (convDen β (s + j) : ℝ) ht_ge
          rw [hsqrt_eq] at hpt
          linarith
  exact ⟨hleft_part, hright_part⟩

/-! ### 3. Fibonacci continuant identity (`\eqref{eq3}`) and inequality (`\eqref{qqt}`) -/

private lemma convDen_add_eq_fib_mul_of_all_one {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ k → cfPartQuot α (n + i) = 1) →
      convDen α (n + k) = Nat.fib (k + 1) * convDen α n + Nat.fib k * convDen α (n - 1)
  | 0, _ => by simp
  | 1, hall => by
    have ha1 : cfPartQuotNat α (n + 1) = 1 := by
      rw [cfPartQuotNat_def, hall 1 le_rfl le_rfl]; rfl
    have hpred : convDenPred α n = convDen α (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp
    rw [convDen_succ_eq, ha1, hpred, Nat.fib_two, Nat.fib_one]
    ring
  | k + 2, hall => by
    have ih1 := convDen_add_eq_fib_mul_of_all_one hα hn (k + 1)
      (fun i hi1 hi2 ↦ hall i hi1 (by omega))
    have ih0 := convDen_add_eq_fib_mul_of_all_one hα hn k
      (fun i hi1 hi2 ↦ hall i hi1 (by omega))
    have ha : cfPartQuotNat α (n + k + 2) = 1 := by
      rw [cfPartQuotNat_def, show n + k + 2 = n + (k + 2) by omega,
        hall (k + 2) (by omega) le_rfl]; rfl
    rw [show n + (k + 2) = (n + k) + 2 by omega, convDen_add_two, ha, one_mul,
      show n + k + 1 = n + (k + 1) by omega, ih1, ih0,
      show k + 2 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two (n := k + 1), Nat.fib_add_two (n := k)]
    ring

/-- **Fibonacci continuant expansion**: if `1 ≤ n`, `1 ≤ k`, `a_{n+1} = ... = a_{n+k-1} = 1`, and
`a_{n+k} ∈ {1, 2}`, then setting `k' := if a_{n+k} = 1 then k else k + 1`, one has
`q_{n+k} = Nat.fib (k' + 1) * q_n + Nat.fib k' * q_{n-1}`. -/
theorem convDen_add_eq_fib_mul {α : ℝ} (hα : Irrational α) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hmid : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1)
    (hlast : cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2) :
    let k' := if cfPartQuot α (n + k) = 1 then k else k + 1
    convDen α (n + k) = Nat.fib (k' + 1) * convDen α n + Nat.fib k' * convDen α (n - 1) := by
  intro k'
  rcases hlast with h1 | h2
  · have hk' : k' = k := by simp [k', h1]
    rw [hk']
    refine convDen_add_eq_fib_mul_of_all_one hα hn k fun i hi1 hi2 ↦ ?_
    rcases eq_or_lt_of_le hi2 with rfl | hlt
    · exact h1
    · exact hmid i hi1 (by omega)
  · have hk' : k' = k + 1 := by simp [k', h2]
    rw [hk']
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rcases m with _ | m
    · simp only [Nat.zero_add]
      have ha1 : cfPartQuotNat α (n + 1) = 2 := by rw [cfPartQuotNat_def, h2]; rfl
      have hpred : convDenPred α n = convDen α (n - 1) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp
      rw [convDen_succ_eq, ha1, hpred, show Nat.fib 3 = 2 by decide, show Nat.fib 2 = 1 by decide]
      ring
    · have ih1 := convDen_add_eq_fib_mul_of_all_one hα hn (m + 1)
        (fun i hi1 hi2 ↦ hmid i hi1 (by omega))
      have ih0 := convDen_add_eq_fib_mul_of_all_one hα hn m
        (fun i hi1 hi2 ↦ hmid i hi1 (by omega))
      have ha : cfPartQuotNat α (n + m + 2) = 2 := by
        rw [cfPartQuotNat_def, show n + m + 2 = n + (m + 1 + 1) by omega, h2]; rfl
      rw [show n + (m + 1 + 1) = (n + m) + 2 by omega, convDen_add_two, ha,
        show n + m + 1 = n + (m + 1) by omega, ih1, ih0,
        show m + 1 + 1 + 1 + 1 = (m + 2) + 2 by omega,
        show m + 1 + 1 + 1 = (m + 1) + 2 by omega,
        Nat.fib_add_two (n := m + 2), Nat.fib_add_two (n := m + 1),
        Nat.fib_add_two (n := m)]
      ring

/-- **Equation `\eqref{eq3}`**: when `q_{n-1} = t_{s-1}` and `q_{n+k} = t_{s+m}` with Fibonacci
block lengths `k', m' ≥ 1`, one has
`t_s = (F_{k'+1} / F_{m'+1}) * q_n + ((F_{k'} - F_{m'}) / F_{m'+1}) * q_{n-1}`. -/
theorem convDen_eq_fib_ratio_of_block_eq {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {n s k m : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmidα : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1)
    (hlastα : cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2)
    (hmidβ : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → cfPartQuot β (s + j) = 1)
    (hlastβ : cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β (s + m)) :
    let k' := if cfPartQuot α (n + k) = 1 then k else k + 1
    let m' := if cfPartQuot β (s + m) = 1 then m else m + 1
    (convDen β s : ℝ) =
      ((Nat.fib (k' + 1) : ℝ) / (Nat.fib (m' + 1) : ℝ)) * (convDen α n : ℝ) +
        (((Nat.fib k' : ℝ) - (Nat.fib m' : ℝ)) / (Nat.fib (m' + 1) : ℝ)) *
          (convDen α (n - 1) : ℝ) := by
  intro k' m'
  have hfibα := convDen_add_eq_fib_mul hα hn hk hmidα hlastα
  have hfibβ := convDen_add_eq_fib_mul hβ hs hm hmidβ hlastβ
  dsimp only at hfibα hfibβ
  have hnat : Nat.fib (k' + 1) * convDen α n + Nat.fib k' * convDen α (n - 1) =
      Nat.fib (m' + 1) * convDen β s + Nat.fib m' * convDen α (n - 1) := by
    rw [← hfibα, hend_eq, hfibβ, ← hpred_eq]
  have hm'_pos : 0 < (Nat.fib (m' + 1) : ℝ) := by
    have : 0 < Nat.fib (m' + 1) := Nat.fib_pos.mpr (by omega)
    exact_mod_cast this
  have hreal : (Nat.fib (k' + 1) : ℝ) * (convDen α n : ℝ) +
      (Nat.fib k' : ℝ) * (convDen α (n - 1) : ℝ) =
      (Nat.fib (m' + 1) : ℝ) * (convDen β s : ℝ) +
        (Nat.fib m' : ℝ) * (convDen α (n - 1) : ℝ) := by
    exact_mod_cast hnat
  field_simp [hm'_pos.ne']
  linarith

/-- **Inequality `\eqref{qqt}`**: under the assumptions of `convDen_eq_fib_ratio_of_block_eq`, if
`2 ≤ k` and `m' + 1 ≤ k'`, then `q_{n+1} < t_s`. -/
theorem convDen_succ_lt_of_block_gt {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {n s k m : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hmidα : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1)
    (hlastα : cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2)
    (hmidβ : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → cfPartQuot β (s + j) = 1)
    (hlastβ : cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β (s + m))
    (hkm : (if cfPartQuot β (s + m) = 1 then m else m + 1) + 1 ≤
      if cfPartQuot α (n + k) = 1 then k else k + 1) :
    convDen α (n + 1) < convDen β s := by
  set k' := if cfPartQuot α (n + k) = 1 then k else k + 1
  set m' := if cfPartQuot β (s + m) = 1 then m else m + 1
  have hfibα := convDen_add_eq_fib_mul hα (by omega : 1 ≤ n) (by omega : 1 ≤ k) hmidα hlastα
  have hfibβ := convDen_add_eq_fib_mul hβ hs hm hmidβ hlastβ
  dsimp only at hfibα hfibβ
  have hnat : Nat.fib (k' + 1) * convDen α n + Nat.fib k' * convDen α (n - 1) =
      Nat.fib (m' + 1) * convDen β s + Nat.fib m' * convDen α (n - 1) := by
    rw [← hfibα, hend_eq, hfibβ, ← hpred_eq]
  have ha_n1 : cfPartQuotNat α (n + 1) = 1 := by
    rw [cfPartQuotNat_def, hmidα 1 le_rfl (by omega)]; rfl
  have hpred_n : convDenPred α n = convDen α (n - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp
  have hqn1 : convDen α (n + 1) = convDen α n + convDen α (n - 1) := by
    rw [convDen_succ_eq, ha_n1, one_mul, hpred_n]
  have hfib_k1 : Nat.fib (m' + 2) ≤ Nat.fib (k' + 1) := Nat.fib_mono (by omega)
  have hfib_k : Nat.fib (m' + 1) ≤ Nat.fib k' := Nat.fib_mono hkm
  have hfib_m2 : Nat.fib (m' + 2) = Nat.fib (m' + 1) + Nat.fib m' := by
    rw [Nat.fib_add_two]; ring
  have hqn_gt : convDen α (n - 1) < convDen α n := by
    have h := convDen_lt_succ_of_one_le hα (by omega : 1 ≤ n - 1)
    rwa [show n - 1 + 1 = n by omega] at h
  have hFm'_pos : 0 < Nat.fib m' := Nat.fib_pos.mpr (by dsimp only [m']; split_ifs <;> omega)
  have hFm'1_pos : 0 < Nat.fib (m' + 1) := Nat.fib_pos.mpr (by omega)
  have hprod : Nat.fib (m' + 1) * convDen α (n + 1) < Nat.fib (m' + 1) * convDen β s := by
    rw [hqn1]
    nlinarith
  exact (Nat.mul_lt_mul_left hFm'1_pos).mp hprod

end Papers.arxiv_2305_10264
