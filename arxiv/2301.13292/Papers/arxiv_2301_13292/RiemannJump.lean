module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of
   entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation",
   arXiv:2301.13292, https://arxiv.org/abs/2301.13292, DOI:
   https://doi.org/10.1007/s10884-024-10361-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13292.RiemannAnsatz

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2301_13292.PiecewiseGaussian
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Unilateral Limits and Jump Equivalences for the Self-Similar Riemann Ansatz

This module formalizes Section 2 (second half) of E. Yu. Panov,
*On the structure of entropy solutions to the Riemann problem for a degenerate nonlinear parabolic
equation* (arXiv:2301.13292): unilateral limits at breakpoint clusters `c = ξ_k = ⋯ = ξ_l`,
diffusion-flux continuity `[A(u)] = 0`, conservative Rankine–Hugoniot and Oleinik jump
equivalences, and
isolated breakpoint specializations.

## Main declarations

- `riemannClusterLeftIdx`: left cluster node index `k'`.
- `riemannLeftDiffDeriv`, `riemannRightDiffDeriv`: unilateral diffusion-flux derivatives
  `A(u)'(ξ_k-)` and `A(u)'(ξ_l+)`.
- `tendsto_riemannAnsatz_nhdsLT`, `tendsto_riemannAnsatz_nhdsGT`,
  `tendsto_deriv_diffFlux_nhdsLT`, `tendsto_deriv_diffFlux_nhdsGT`: unilateral limits at clusters.
- `diffFlux_jump_eq_zero`: `[A(u)] = 0`.
- `riemann_rankineHugoniot_iff`, `riemann_oleinik_iff`, `riemann_oleinik_of_rh_iff`: equivalences
  between conservative jump conditions and algebraic cluster conditions.
- `riemann_rankineHugoniot_pos_pos_iff`, `riemann_rankineHugoniot_pos_zero_iff`,
  `not_riemann_rankineHugoniot_pos_zero`, `riemann_rankineHugoniot_zero_pos_iff`,
  `riemann_rankineHugoniot_zero_zero_iff`, `riemann_oleinik_isolated`: isolated breakpoint
  specializations.
- `continuousAt_riemannAnsatz_of_pos_pos`, `hasDerivAt_riemannAnsatz_of_pos_eq`,
  `continuousAt_deriv_riemannAnsatz_of_pos_eq`: continuity and `C^1` gluing at isolated weak
  discontinuities (`\label{c++}` with `a_k = a_{k-1}`).

## Source correspondence

`NonltDiff.tex` (Section 2):
- Unilateral limits and diffusion-flux derivatives `\label{der-}`, `\label{der+}`:
  `riemannLeftDiffDeriv`, `riemannRightDiffDeriv`, `tendsto_deriv_diffFlux_nhdsLT`,
  `tendsto_deriv_diffFlux_nhdsGT`.
- Continuity `\label{RG1a}` and jump equivalences `\label{RGa} ↔ \label{RGb}`,
  `\label{Ola} ↔ \label{Olb}`: `diffFlux_jump_eq_zero`, `riemann_rankineHugoniot_iff`,
  `riemann_oleinik_iff`, `riemann_oleinik_of_rh_iff`.
- Isolated breakpoint formulas `\label{c++}`, `\label{c00}`:
  `riemann_rankineHugoniot_pos_pos_iff`, `riemann_rankineHugoniot_pos_zero_iff`,
  `not_riemann_rankineHugoniot_pos_zero`, `riemann_rankineHugoniot_zero_pos_iff`,
  `riemann_rankineHugoniot_zero_zero_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ContDiff

/-! ### 1. Left cluster index and unilateral diffusion-flux derivatives -/

section JumpRelations

private lemma ereal_sub_div_coe (x v a : ℝ) :
    ((x : EReal) - (v : EReal)) / (a : EReal) = (((x - v) / a : ℝ) : EReal) := by
  rw [← EReal.coe_sub, ← EReal.coe_div]

private lemma pwConstV_eq_pwConst {n : ℕ} (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ) :
    pwConstV uNode vVal = pwConst uNode vVal := by
  ext u; rw [pwConstV_def, pwConst_def]

/-- Left node index `k'` of a breakpoint cluster `[ξ_k, ..., ξ_l]`: equals `k` if `0 < a_{k-1}`,
and `k - 1` otherwise. -/
def riemannClusterLeftIdx {n : ℕ} (aVal : Fin n → ℝ) (k : ℕ) : ℕ :=
  if hk : 1 ≤ k ∧ k ≤ n then
    if 0 < aVal ⟨k - 1, (Nat.sub_lt hk.1 zero_lt_one).trans_le hk.2⟩ then k else k - 1
  else k - 1

/-- Defining formula for `riemannClusterLeftIdx`. -/
theorem riemannClusterLeftIdx_def {n : ℕ} (aVal : Fin n → ℝ) (k : ℕ) :
    riemannClusterLeftIdx aVal k =
      if hk : 1 ≤ k ∧ k ≤ n then
        if 0 < aVal ⟨k - 1, (Nat.sub_lt hk.1 zero_lt_one).trans_le hk.2⟩ then k else k - 1
      else k - 1 := by
  rfl

/-- Evaluation of `riemannClusterLeftIdx` when `0 < a_{k-1}`. -/
@[simp]
theorem riemannClusterLeftIdx_of_pos {n : ℕ} {aVal : Fin n → ℝ} {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (ha : 0 < aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkn⟩) :
    riemannClusterLeftIdx aVal k = k := by
  simp [riemannClusterLeftIdx_def, hk1, hkn, ha]

/-- Evaluation of `riemannClusterLeftIdx` when `a_{k-1} ≤ 0`. -/
@[simp]
theorem riemannClusterLeftIdx_of_nonpos {n : ℕ} {aVal : Fin n → ℝ} {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (ha : aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkn⟩ ≤ 0) :
    riemannClusterLeftIdx aVal k = k - 1 := by
  simp [riemannClusterLeftIdx_def, hk1, hkn, not_lt.mpr ha]

/-- `riemannClusterLeftIdx aVal k ≤ k`. -/
theorem riemannClusterLeftIdx_le {n : ℕ} (aVal : Fin n → ℝ) (k : ℕ) :
    riemannClusterLeftIdx aVal k ≤ k := by
  rw [riemannClusterLeftIdx_def]; split_ifs <;> omega

/-- `k - 1 ≤ riemannClusterLeftIdx aVal k`. -/
theorem pred_le_riemannClusterLeftIdx {n : ℕ} (aVal : Fin n → ℝ) (k : ℕ) :
    k - 1 ≤ riemannClusterLeftIdx aVal k := by
  rw [riemannClusterLeftIdx_def]; split_ifs <;> omega

/-- Left unilateral diffusion-flux derivative `A(u)'(ξ_k-)` at a breakpoint `k ∈ [1, d]`. -/
def riemannLeftDiffDeriv {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ) (vVal aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ riemannDim hn aVal then
    let hk1 : k - 1 < n :=
      (Nat.sub_lt hk.1 zero_lt_one).trans_le (hk.2.trans (riemannDim_le hn aVal))
    if 0 < aVal ⟨k - 1, hk1⟩ then
      let x := ξ ⟨k - 1, (Nat.sub_lt hk.1 zero_lt_one).trans_le hk.2⟩
      (aVal ⟨k - 1, hk1⟩ *
        (uNode ⟨k, Nat.lt_succ_of_le (hk.2.trans (riemannDim_le hn aVal))⟩ -
         uNode ⟨k - 1, Nat.lt_succ_of_lt hk1⟩) /
        (extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k - 1, hk1⟩) / aVal ⟨k - 1, hk1⟩) -
         extGaussCDF ((riemannBreak hn aVal ξ (k - 1) - vVal ⟨k - 1, hk1⟩) /
           aVal ⟨k - 1, hk1⟩))) *
        gaussianPDFReal 0 1 ((x - vVal ⟨k - 1, hk1⟩) / aVal ⟨k - 1, hk1⟩)
    else 0
  else 0

/-- Defining formula for `riemannLeftDiffDeriv`. -/
theorem riemannLeftDiffDeriv_def {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (k : ℕ) :
    riemannLeftDiffDeriv hn uNode vVal aVal ξ k =
      if hk : 1 ≤ k ∧ k ≤ riemannDim hn aVal then
        let hk1 : k - 1 < n :=
          (Nat.sub_lt hk.1 zero_lt_one).trans_le (hk.2.trans (riemannDim_le hn aVal))
        if 0 < aVal ⟨k - 1, hk1⟩ then
          let x := ξ ⟨k - 1, (Nat.sub_lt hk.1 zero_lt_one).trans_le hk.2⟩
          (aVal ⟨k - 1, hk1⟩ *
            (uNode ⟨k, Nat.lt_succ_of_le (hk.2.trans (riemannDim_le hn aVal))⟩ -
             uNode ⟨k - 1, Nat.lt_succ_of_lt hk1⟩) /
            (extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k - 1, hk1⟩) / aVal ⟨k - 1, hk1⟩) -
             extGaussCDF ((riemannBreak hn aVal ξ (k - 1) - vVal ⟨k - 1, hk1⟩) /
               aVal ⟨k - 1, hk1⟩))) *
            gaussianPDFReal 0 1 ((x - vVal ⟨k - 1, hk1⟩) / aVal ⟨k - 1, hk1⟩)
        else 0
      else 0 := by
  rfl

/-- Evaluation of `riemannLeftDiffDeriv` when `0 < a_{k-1}`. -/
theorem riemannLeftDiffDeriv_of_pos {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ξ : Fin (riemannDim hn aVal) → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal)
    (ha : 0 < aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le
      (hkd.trans (riemannDim_le hn aVal))⟩) :
    riemannLeftDiffDeriv hn uNode vVal aVal ξ k =
      (aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩ *
        (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
         uNode ⟨k - 1, Nat.lt_succ_of_lt
           ((Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal)))⟩) /
        (extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k - 1,
            (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩) /
          aVal ⟨k - 1,
            (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩) -
         extGaussCDF ((riemannBreak hn aVal ξ (k - 1) - vVal ⟨k - 1,
            (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩) /
          aVal ⟨k - 1,
            (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩))) *
        gaussianPDFReal 0 1
          ((ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ -
            vVal ⟨k - 1,
              (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩) /
           aVal ⟨k - 1,
             (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩) := by
  simp [riemannLeftDiffDeriv_def, hk1, hkd, ha]

/-- `riemannLeftDiffDeriv` vanishes when `a_{k-1} ≤ 0`. -/
@[simp]
theorem riemannLeftDiffDeriv_of_nonpos {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ξ : Fin (riemannDim hn aVal) → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal)
    (ha : aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le
      (hkd.trans (riemannDim_le hn aVal))⟩ ≤ 0) :
    riemannLeftDiffDeriv hn uNode vVal aVal ξ k = 0 := by
  simp [riemannLeftDiffDeriv_def, hk1, hkd, not_lt.mpr ha]

/-- Strict positivity of `riemannLeftDiffDeriv` when `0 < a_{k-1}` and `ξ` is admissible. -/
theorem riemannLeftDiffDeriv_pos {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : IsAdmissibleRiemannVec hn aVal ξ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal)
    (ha : 0 < aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le
      (hkd.trans (riemannDim_le hn aVal))⟩) :
    0 < riemannLeftDiffDeriv hn uNode vVal aVal ξ k := by
  rw [riemannLeftDiffDeriv_of_pos uNode vVal ξ hk1 hkd ha]
  have hk_lt : k - 1 < n :=
    (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))
  have hbr : riemannBreak hn aVal ξ (k - 1) < riemannBreak hn aVal ξ k := by
    simpa [Nat.sub_add_cancel hk1] using riemannBreak_lt_succ_of_admissible hξ (by omega) hk_lt ha
  have hdu : 0 < uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
      uNode ⟨k - 1, Nat.lt_succ_of_lt hk_lt⟩ :=
    sub_pos.mpr (hu_mono (Fin.mk_lt_mk.mpr (Nat.sub_lt hk1 zero_lt_one)))
  have hden := cdf_sub_div_pos_of_lt (v := vVal ⟨k - 1, hk_lt⟩) ha hbr
  have hpdf := gaussianPDFReal_pos 0 1
    ((ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ - vVal ⟨k - 1, hk_lt⟩) /
      aVal ⟨k - 1, hk_lt⟩) one_ne_zero
  positivity

/-- Nonnegativity of `riemannLeftDiffDeriv` for admissible `ξ` and strictly increasing `uNode`. -/
theorem riemannLeftDiffDeriv_nonneg {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : IsAdmissibleRiemannVec hn aVal ξ) (k : ℕ) :
    0 ≤ riemannLeftDiffDeriv hn uNode vVal aVal ξ k := by
  by_cases hk : 1 ≤ k ∧ k ≤ riemannDim hn aVal
  · by_cases ha : 0 < aVal ⟨k - 1, (Nat.sub_lt hk.1 zero_lt_one).trans_le
        (hk.2.trans (riemannDim_le hn aVal))⟩
    · exact (riemannLeftDiffDeriv_pos hu_mono vVal hξ hk.1 hk.2 ha).le
    · rw [riemannLeftDiffDeriv_of_nonpos uNode vVal ξ hk.1 hk.2 (not_lt.mp ha)]
  · simp [riemannLeftDiffDeriv_def, hk]

/-- Right unilateral diffusion-flux derivative `A(u)'(ξ_l+)` at a breakpoint `l ∈ [1, d]`. -/
def riemannRightDiffDeriv {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ) (vVal aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (l : ℕ) : ℝ :=
  if hl : 1 ≤ l ∧ l ≤ riemannDim hn aVal then
    if hln : l < n then
      if 0 < aVal ⟨l, hln⟩ then
        let x := ξ ⟨l - 1, (Nat.sub_lt hl.1 zero_lt_one).trans_le hl.2⟩
        (aVal ⟨l, hln⟩ * (uNode ⟨l + 1, Nat.succ_lt_succ hln⟩ - uNode ⟨l, Nat.lt_succ_of_lt hln⟩) /
          (extGaussCDF ((riemannBreak hn aVal ξ (l + 1) - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩) -
           extGaussCDF ((riemannBreak hn aVal ξ l - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩))) *
          gaussianPDFReal 0 1 ((x - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩)
      else 0
    else 0
  else 0

/-- Defining formula for `riemannRightDiffDeriv`. -/
theorem riemannRightDiffDeriv_def {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (l : ℕ) :
    riemannRightDiffDeriv hn uNode vVal aVal ξ l =
      if hl : 1 ≤ l ∧ l ≤ riemannDim hn aVal then
        if hln : l < n then
          if 0 < aVal ⟨l, hln⟩ then
            let x := ξ ⟨l - 1, (Nat.sub_lt hl.1 zero_lt_one).trans_le hl.2⟩
            (aVal ⟨l, hln⟩ * (uNode ⟨l + 1, Nat.succ_lt_succ hln⟩ -
                uNode ⟨l, Nat.lt_succ_of_lt hln⟩) /
              (extGaussCDF ((riemannBreak hn aVal ξ (l + 1) - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩) -
               extGaussCDF ((riemannBreak hn aVal ξ l - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩))) *
              gaussianPDFReal 0 1 ((x - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩)
          else 0
        else 0
      else 0 := by
  rfl

/-- Evaluation of `riemannRightDiffDeriv` when `l < n` and `0 < a_l`. -/
theorem riemannRightDiffDeriv_of_pos {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ξ : Fin (riemannDim hn aVal) → ℝ) {l : ℕ}
    (hl1 : 1 ≤ l) (hld : l ≤ riemannDim hn aVal) (hln : l < n) (ha : 0 < aVal ⟨l, hln⟩) :
    riemannRightDiffDeriv hn uNode vVal aVal ξ l =
      (aVal ⟨l, hln⟩ * (uNode ⟨l + 1, Nat.succ_lt_succ hln⟩ - uNode ⟨l, Nat.lt_succ_of_lt hln⟩) /
        (extGaussCDF ((riemannBreak hn aVal ξ (l + 1) - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩) -
         extGaussCDF ((riemannBreak hn aVal ξ l - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩))) *
        gaussianPDFReal 0 1
          ((ξ ⟨l - 1, (Nat.sub_lt hl1 zero_lt_one).trans_le hld⟩ - vVal ⟨l, hln⟩) /
            aVal ⟨l, hln⟩) := by
  simp [riemannRightDiffDeriv_def, hl1, hld, hln, ha]

/-- `riemannRightDiffDeriv` vanishes when `a_l ≤ 0` or `n ≤ l`. -/
theorem riemannRightDiffDeriv_of_nonpos {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ξ : Fin (riemannDim hn aVal) → ℝ) {l : ℕ}
    (ha : ∀ hln : l < n, aVal ⟨l, hln⟩ ≤ 0) :
    riemannRightDiffDeriv hn uNode vVal aVal ξ l = 0 := by
  rw [riemannRightDiffDeriv_def]; split_ifs with hl hln hpos
  · exact absurd hpos (not_lt.mpr (ha hln))
  · rfl
  · rfl
  · rfl

/-- Strict positivity of `riemannRightDiffDeriv` when `l < n`, `0 < a_l`, and `ξ` is admissible. -/
theorem riemannRightDiffDeriv_pos {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : IsAdmissibleRiemannVec hn aVal ξ) {l : ℕ}
    (hl1 : 1 ≤ l) (hld : l ≤ riemannDim hn aVal) (hln : l < n) (ha : 0 < aVal ⟨l, hln⟩) :
    0 < riemannRightDiffDeriv hn uNode vVal aVal ξ l := by
  rw [riemannRightDiffDeriv_of_pos uNode vVal ξ hl1 hld hln ha]
  have hbr := riemannBreak_lt_succ_of_admissible hξ hld hln ha
  have hdu : 0 < uNode ⟨l + 1, Nat.succ_lt_succ hln⟩ - uNode ⟨l, Nat.lt_succ_of_lt hln⟩ :=
    sub_pos.mpr (hu_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self l)))
  have hden := cdf_sub_div_pos_of_lt (v := vVal ⟨l, hln⟩) ha hbr
  have hpdf := gaussianPDFReal_pos 0 1
    ((ξ ⟨l - 1, (Nat.sub_lt hl1 zero_lt_one).trans_le hld⟩ - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩)
    one_ne_zero
  positivity

/-- Nonnegativity of `riemannRightDiffDeriv` for admissible `ξ` and strictly increasing `uNode`. -/
theorem riemannRightDiffDeriv_nonneg {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : IsAdmissibleRiemannVec hn aVal ξ) (l : ℕ) :
    0 ≤ riemannRightDiffDeriv hn uNode vVal aVal ξ l := by
  by_cases hl : 1 ≤ l ∧ l ≤ riemannDim hn aVal
  · by_cases hln : l < n
    · by_cases ha : 0 < aVal ⟨l, hln⟩
      · exact (riemannRightDiffDeriv_pos hu_mono vVal hξ hl.1 hl.2 hln ha).le
      · exact (riemannRightDiffDeriv_of_nonpos uNode vVal ξ (fun _ ↦ not_lt.mp ha)).ge
    · exact (riemannRightDiffDeriv_of_nonpos uNode vVal ξ (fun h ↦ (hln h).elim)).ge
  · simp [riemannRightDiffDeriv_def, hl]

/-! ### 2. Unilateral limits at clusters -/

private lemma eventually_Ioo_left_of_cluster {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} {k l : ℕ} (hkl : k ≤ l) {c : ℝ}
    (hleft : riemannBreak hn aVal ξ (k - 1) < (c : EReal))
    (hcluster : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal)) :
    ∀ᶠ x : ℝ in 𝓝[<] c,
      riemannBreak hn aVal ξ (k - 1) < (x : EReal) ∧ (x : EReal) < riemannBreak hn aVal ξ k := by
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.mp hleft
  exact eventually_of_mem (Ioo_mem_nhdsLT (EReal.coe_lt_coe_iff.mp hb2)) fun x hx ↦
    ⟨hb1.trans (EReal.coe_lt_coe_iff.mpr hx.1),
      (EReal.coe_lt_coe_iff.mpr hx.2).trans_eq (hcluster k le_rfl hkl).symm⟩

private lemma eventually_Ioo_right_of_cluster {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} {k l : ℕ} (hkl : k ≤ l) {c : ℝ}
    (hcluster : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal))
    (hright : (c : EReal) < riemannBreak hn aVal ξ (l + 1)) :
    ∀ᶠ x : ℝ in 𝓝[>] c,
      riemannBreak hn aVal ξ l < (x : EReal) ∧ (x : EReal) < riemannBreak hn aVal ξ (l + 1) := by
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.mp hright
  exact eventually_of_mem (Ioo_mem_nhdsGT (EReal.coe_lt_coe_iff.mp hb1)) fun x hx ↦
    ⟨(hcluster l hkl le_rfl).symm ▸ EReal.coe_lt_coe_iff.mpr hx.1,
      (EReal.coe_lt_coe_iff.mpr hx.2).trans hb2⟩

private lemma xi_eq_of_cluster {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} {k l i : ℕ} {c : ℝ}
    (hi1 : k ≤ i) (hi2 : i ≤ l) (h1 : 1 ≤ i) (hid : i ≤ riemannDim hn aVal)
    (hcluster : ∀ j, k ≤ j → j ≤ l → riemannBreak hn aVal ξ j = (c : EReal)) :
    ξ ⟨i - 1, (Nat.sub_lt h1 zero_lt_one).trans_le hid⟩ = c := by
  have heq : riemannBreak hn aVal ξ ((i - 1) + 1) = (c : EReal) := by
    rw [Nat.sub_add_cancel h1]; exact hcluster i hi1 hi2
  rwa [riemannBreak_succ hn aVal ξ ((Nat.sub_lt h1 zero_lt_one).trans_le hid),
    EReal.coe_eq_coe_iff] at heq

/-- Left limit of `riemannAnsatz` at a cluster point `c = ξ_k = ⋯ = ξ_l`: converges to `u_{k'}`. -/
theorem tendsto_riemannAnsatz_nhdsLT {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k l : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l) (hld : l ≤ riemannDim hn aVal) {c : ℝ}
    (hleft : riemannBreak hn aVal ξ (k - 1) < (c : EReal))
    (hcluster : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal)) :
    Tendsto (riemannAnsatz hn uNode vVal aVal ξ) (𝓝[<] c)
      (𝓝 (uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
        ((riemannClusterLeftIdx_le aVal k).trans
          (hkl.trans (hld.trans (riemannDim_le hn aVal))))⟩)) := by
  have hkd : k ≤ riemannDim hn aVal := hkl.trans hld
  have hk_n : k ≤ n := hkd.trans (riemannDim_le hn aVal)
  have hk_lt : k - 1 < n := (Nat.sub_lt hk1 zero_lt_one).trans_le hk_n
  have hev := eventually_Ioo_left_of_cluster hkl hleft hcluster
  have hkm_le : k - 1 ≤ riemannDim hn aVal := (Nat.sub_le k 1).trans hkd
  have hkm_succ : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  by_cases ha : 0 < aVal ⟨k - 1, hk_lt⟩
  · have hpos := riemannClusterLeftIdx_of_pos hk1 hk_n ha
    let L := extGaussCDF ((riemannBreak hn aVal ξ (k - 1) - vVal ⟨k - 1, hk_lt⟩) /
      aVal ⟨k - 1, hk_lt⟩)
    let R := extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k - 1, hk_lt⟩) / aVal ⟨k - 1, hk_lt⟩)
    have hden : R - L ≠ 0 := (cdf_sub_div_pos_of_lt (v := vVal ⟨k - 1, hk_lt⟩) ha
      (hleft.trans_eq (hcluster k le_rfl hkl).symm)).ne'
    have hR : cdf (gaussianReal 0 1) ((c - vVal ⟨k - 1, hk_lt⟩) / aVal ⟨k - 1, hk_lt⟩) = R := by
      simp [R, hcluster k le_rfl hkl, ereal_sub_div_coe, extGaussCDF_coe]
    have hlim := tendsto_pieceGauss_at (F := 𝓝[<] c) (c := c)
      (tendsto_id.mono_left nhdsWithin_le_nhds) (uNode ⟨k - 1, Nat.lt_succ_of_lt hk_lt⟩)
      (uNode ⟨(k - 1) + 1, Nat.succ_lt_succ hk_lt⟩) (vVal ⟨k - 1, hk_lt⟩) (aVal ⟨k - 1, hk_lt⟩)
      L (R - L)
    have h_eq : uNode ⟨k - 1, Nat.lt_succ_of_lt hk_lt⟩ +
        (uNode ⟨(k - 1) + 1, Nat.succ_lt_succ hk_lt⟩ - uNode ⟨k - 1, Nat.lt_succ_of_lt hk_lt⟩) *
          ((cdf (gaussianReal 0 1) ((c - vVal ⟨k - 1, hk_lt⟩) / aVal ⟨k - 1, hk_lt⟩) - L) /
            (R - L)) =
        uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans
            (hkl.trans (hld.trans (riemannDim_le hn aVal))))⟩ := by
      rw [hR, div_self hden, mul_one, add_sub_cancel]
      exact congrArg uNode (Fin.ext (by simp [hpos, hkm_succ]))
    rw [h_eq] at hlim
    exact hlim.congr' (hev.mono fun x hx ↦ by
      have hlt2 : (x : EReal) < riemannBreak hn aVal ξ ((k - 1) + 1) := by
        simpa [hkm_succ] using hx.2
      simpa [L, R, hkm_succ] using
        (riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hξ hkm_le hk_lt ha hx.1 hlt2).symm)
  · have hnp := riemannClusterLeftIdx_of_nonpos hk1 hk_n (not_lt.mp ha)
    refine tendsto_const_nhds.congr' (hev.mono fun x hx ↦ ?_)
    have heq := riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hξ hkm_le (fun _ ↦ not_lt.mp ha)
      hx.1 (by simpa [hkm_succ] using hx.2)
    rw [show (⟨k - 1, Nat.lt_succ_of_le (hkm_le.trans (riemannDim_le hn aVal))⟩ : Fin (n + 1)) =
      ⟨riemannClusterLeftIdx aVal k, _⟩ from Fin.ext hnp.symm] at heq
    exact heq.symm

/-- Right limit of `riemannAnsatz` at a cluster point `c = ξ_k = ⋯ = ξ_l`: converges to `u_l`. -/
theorem tendsto_riemannAnsatz_nhdsGT {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k l : ℕ} (hkl : k ≤ l) (hld : l ≤ riemannDim hn aVal) {c : ℝ}
    (hcluster : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal))
    (hright : (c : EReal) < riemannBreak hn aVal ξ (l + 1)) :
    Tendsto (riemannAnsatz hn uNode vVal aVal ξ) (𝓝[>] c)
      (𝓝 (uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩)) := by
  have hev := eventually_Ioo_right_of_cluster hkl hcluster hright
  by_cases hln : l < n
  · by_cases ha : 0 < aVal ⟨l, hln⟩
    · let L := extGaussCDF ((riemannBreak hn aVal ξ l - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩)
      let D := extGaussCDF ((riemannBreak hn aVal ξ (l + 1) - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩) - L
      have hL : cdf (gaussianReal 0 1) ((c - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩) = L := by
        simp [L, hcluster l hkl le_rfl, ereal_sub_div_coe, extGaussCDF_coe]
      have hlim := tendsto_pieceGauss_at (F := 𝓝[>] c) (c := c)
        (tendsto_id.mono_left nhdsWithin_le_nhds) (uNode ⟨l, Nat.lt_succ_of_lt hln⟩)
        (uNode ⟨l + 1, Nat.succ_lt_succ hln⟩) (vVal ⟨l, hln⟩) (aVal ⟨l, hln⟩) L D
      simp only [hL, sub_self, zero_div, mul_zero, add_zero] at hlim
      exact hlim.congr' (hev.mono fun x hx ↦
        (riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hξ hld hln ha hx.1 hx.2).symm)
    · exact tendsto_const_nhds.congr' (hev.mono fun x hx ↦
        (riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hξ hld (fun _ ↦ not_lt.mp ha) hx.1 hx.2).symm)
  · exact tendsto_const_nhds.congr' (hev.mono fun x hx ↦
      (riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hξ hld (fun h ↦ (hln h).elim) hx.1 hx.2).symm)

/-- Left limit of `deriv (A ∘ u)` at a cluster point `c = ξ_k = ⋯ = ξ_l`. -/
theorem tendsto_deriv_diffFlux_nhdsLT {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) {k l : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l)
    (hld : l ≤ riemannDim hn aVal) {c : ℝ} (hleft : riemannBreak hn aVal ξ (k - 1) < (c : EReal))
    (hcluster : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal)) :
    Tendsto (deriv (fun y ↦ ∫ s in (0 : ℝ)..riemannAnsatz hn uNode vVal aVal ξ y,
        pwConstA uNode aVal s ^ 2)) (𝓝[<] c)
      (𝓝 (riemannLeftDiffDeriv hn uNode vVal aVal ξ k)) := by
  have hkd : k ≤ riemannDim hn aVal := hkl.trans hld
  have hk_lt : k - 1 < n :=
    (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))
  have hkm_le : k - 1 ≤ riemannDim hn aVal := (Nat.sub_le k 1).trans hkd
  have hkm_succ : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  have hev := eventually_Ioo_left_of_cluster hkl hleft hcluster
  by_cases ha : 0 < aVal ⟨k - 1, hk_lt⟩
  · have hxi := xi_eq_of_cluster le_rfl hkl hk1 hkd hcluster
    rw [riemannLeftDiffDeriv_of_pos uNode vVal ξ hk1 hkd ha, hxi]
    let C := aVal ⟨k - 1, hk_lt⟩ *
      (uNode ⟨(k - 1) + 1, Nat.succ_lt_succ hk_lt⟩ - uNode ⟨k - 1, Nat.lt_succ_of_lt hk_lt⟩) /
      (extGaussCDF ((riemannBreak hn aVal ξ ((k - 1) + 1) - vVal ⟨k - 1, hk_lt⟩) /
          aVal ⟨k - 1, hk_lt⟩) -
       extGaussCDF ((riemannBreak hn aVal ξ (k - 1) - vVal ⟨k - 1, hk_lt⟩) /
          aVal ⟨k - 1, hk_lt⟩))
    have hlim := tendsto_mul_gaussianPDFReal (F := 𝓝[<] c) (c := c)
      (tendsto_id.mono_left nhdsWithin_le_nhds) C (vVal ⟨k - 1, hk_lt⟩) (aVal ⟨k - 1, hk_lt⟩)
    have hlim' := hlim
    dsimp only [C] at hlim'
    simp only [hkm_succ] at hlim'
    refine hlim'.congr' (hev.mono fun x hx ↦ ?_)
    simpa [hkm_succ] using (deriv_diffFlux_riemannAnsatz_Ioo_pos hu_mono vVal hξ hkm_le hk_lt ha
      hx.1 (by simpa [hkm_succ] using hx.2)).symm
  · rw [riemannLeftDiffDeriv_of_nonpos uNode vVal ξ hk1 hkd (not_lt.mp ha)]
    exact tendsto_const_nhds.congr' (hev.mono fun x hx ↦
      (hasDerivAt_diffFlux_riemannAnsatz_Ioo_zero uNode vVal hξ hkm_le (fun _ ↦ not_lt.mp ha)
        hx.1 (by simpa [hkm_succ] using hx.2)).deriv.symm)

/-- Right limit of `deriv (A ∘ u)` at a cluster point `c = ξ_k = ⋯ = ξ_l`. -/
theorem tendsto_deriv_diffFlux_nhdsGT {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) {k l : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l)
    (hld : l ≤ riemannDim hn aVal) {c : ℝ}
    (hcluster : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal))
    (hright : (c : EReal) < riemannBreak hn aVal ξ (l + 1)) :
    Tendsto (deriv (fun y ↦ ∫ s in (0 : ℝ)..riemannAnsatz hn uNode vVal aVal ξ y,
        pwConstA uNode aVal s ^ 2)) (𝓝[>] c)
      (𝓝 (riemannRightDiffDeriv hn uNode vVal aVal ξ l)) := by
  have hl1 : 1 ≤ l := hk1.trans hkl
  have hev := eventually_Ioo_right_of_cluster hkl hcluster hright
  by_cases hln : l < n
  · by_cases ha : 0 < aVal ⟨l, hln⟩
    · have hxi := xi_eq_of_cluster hkl le_rfl hl1 hld hcluster
      rw [riemannRightDiffDeriv_of_pos uNode vVal ξ hl1 hld hln ha, hxi]
      let C := aVal ⟨l, hln⟩ *
        (uNode ⟨l + 1, Nat.succ_lt_succ hln⟩ - uNode ⟨l, Nat.lt_succ_of_lt hln⟩) /
        (extGaussCDF ((riemannBreak hn aVal ξ (l + 1) - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩) -
         extGaussCDF ((riemannBreak hn aVal ξ l - vVal ⟨l, hln⟩) / aVal ⟨l, hln⟩))
      exact (tendsto_mul_gaussianPDFReal (F := 𝓝[>] c) (c := c)
        (tendsto_id.mono_left nhdsWithin_le_nhds) C (vVal ⟨l, hln⟩) (aVal ⟨l, hln⟩)).congr'
        (hev.mono fun x hx ↦
          (deriv_diffFlux_riemannAnsatz_Ioo_pos hu_mono vVal hξ hld hln ha hx.1 hx.2).symm)
    · rw [riemannRightDiffDeriv_of_nonpos uNode vVal ξ (fun _ ↦ not_lt.mp ha)]
      exact tendsto_const_nhds.congr' (hev.mono fun x hx ↦
        (hasDerivAt_diffFlux_riemannAnsatz_Ioo_zero uNode vVal hξ hld (fun _ ↦ not_lt.mp ha)
          hx.1 hx.2).deriv.symm)
  · rw [riemannRightDiffDeriv_of_nonpos uNode vVal ξ (fun h ↦ (hln h).elim)]
    exact tendsto_const_nhds.congr' (hev.mono fun x hx ↦
      (hasDerivAt_diffFlux_riemannAnsatz_Ioo_zero uNode vVal hξ hld (fun h ↦ (hln h).elim)
        hx.1 hx.2).deriv.symm)

/-! ### 3. Rankine–Hugoniot and Oleinik jump equivalences -/

/-- Diffusion potential continuity `[A(u)] = 0` (`RG1a`) across any cluster `[u_{k'}, u_l]`. -/
theorem diffFlux_jump_eq_zero {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) {aVal : Fin n → ℝ} (ha_nonneg : ∀ i, 0 ≤ aVal i)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : IsAdmissibleRiemannVec hn aVal ξ) {k l : ℕ}
    (hk1 : 1 ≤ k) (hkl : k ≤ l) (hld : l ≤ riemannDim hn aVal) {c : ℝ}
    (hcluster : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal)) :
    (∫ s in (0 : ℝ)..uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩,
        pwConstA uNode aVal s ^ 2) -
      (∫ s in (0 : ℝ)..uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans
            (hkl.trans (hld.trans (riemannDim_le hn aVal))))⟩,
        pwConstA uNode aVal s ^ 2) = 0 := by
  let k' := riemannClusterLeftIdx aVal k
  have hk'l : k' ≤ l := (riemannClusterLeftIdx_le aVal k).trans hkl
  have hln : l ≤ n := hld.trans (riemannDim_le hn aVal)
  rw [intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_pwConstA_sq uNode aVal _ _)
      (intervalIntegrable_pwConstA_sq uNode aVal _ _),
    intervalIntegral_pwConstA_sq_span hu_mono aVal (Fin.mk_le_mk.mpr hk'l)]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨hm1, hm2⟩ := (Finset.mem_filter.mp hm).2
  have ha0 : aVal m = 0 := by
    have hk_pred : k - 1 ≤ m.val := (pred_le_riemannClusterLeftIdx aVal k).trans hm1
    by_cases hmk : m.val = k - 1
    · have hnp : ¬ 0 < aVal m := fun hpos ↦ by
        have hk'eq : k' = k := riemannClusterLeftIdx_of_pos hk1 (hkl.trans hln) (by
          rwa [show (⟨k - 1, _⟩ : Fin n) = m from Fin.ext hmk.symm])
        change k' ≤ m.val at hm1; rw [hk'eq, hmk] at hm1; omega
      exact le_antisymm (not_lt.mp hnp) (ha_nonneg m)
    · have hnot_pos : ¬ 0 < aVal m := fun hpos ↦ by
        have hlt := riemannBreak_lt_succ_of_admissible hξ (hm2.le.trans hld) m.isLt hpos
        rw [hcluster m.val (by omega) hm2.le, hcluster (m.val + 1) (by omega) hm2] at hlt
        exact lt_irrefl _ hlt
      exact le_antisymm (not_lt.mp hnot_pos) (ha_nonneg m)
  simp [ha0]

private lemma riemann_partial_sum_eq {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k l j : ℕ} (hk1 : 1 ≤ k)
    (hld : l ≤ riemannDim hn aVal) (hkj : k - 1 ≤ j) (hjl : j ≤ l) {c : ℝ}
    (hcluster : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal)) :
    -c * (uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩ -
        uNode ⟨j, Nat.lt_succ_of_le (hjl.trans (hld.trans (riemannDim_le hn aVal)))⟩) +
      ((∫ s in (0 : ℝ)..uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩,
          pwConstV uNode vVal s) -
       (∫ s in (0 : ℝ)..uNode ⟨j, Nat.lt_succ_of_le
            (hjl.trans (hld.trans (riemannDim_le hn aVal)))⟩,
          pwConstV uNode vVal s)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (riemannDim hn aVal) ↦ j ≤ i.val ∧ i.val < l),
        (vVal ⟨i.val, Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal)⟩ - ξ i) *
          (uNode ⟨i.val + 1,
              Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩ -
           uNode ⟨i.val,
              Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩) := by
  have hln : l ≤ n := hld.trans (riemannDim_le hn aVal)
  rw [pwConstV_eq_pwConst, pwConst_rankineHugoniot_sum hu_mono vVal c hjl hln]
  refine (Finset.sum_bij (fun (i : Fin (riemannDim hn aVal)) _ ↦
      (⟨i.val, Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal)⟩ : Fin n)) ?_ ?_ ?_ ?_).symm
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
  · intro _ _ _ _ heq; exact Fin.ext (Fin.mk.inj heq)
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b.val, hb.2.trans_le hld⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hki : k ≤ i.val + 1 := by have := hkj.trans hi.1; omega
    have hxi : ξ i = c := by
      simpa [Nat.add_sub_cancel] using
        xi_eq_of_cluster (k := k) (l := l) (i := i.val + 1)
          hki hi.2 (Nat.succ_pos _) i.isLt hcluster
    rw [hxi]; rfl

/-- Equivalence between the conservative Rankine–Hugoniot condition `(RGa)` and the algebraic
shock-speed relation `(RGb)` at a cluster `[u_{k'}, u_l]` (`c = ξ_k = ⋯ = ξ_l`). -/
theorem riemann_rankineHugoniot_iff {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k l : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l)
    (hld : l ≤ riemannDim hn aVal) {c : ℝ}
    (hcluster : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal)) :
    -c * (uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩ -
        uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans
            (hkl.trans (hld.trans (riemannDim_le hn aVal))))⟩) +
      ((∫ s in (0 : ℝ)..uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩,
          pwConstV uNode vVal s) -
       (∫ s in (0 : ℝ)..uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans
            (hkl.trans (hld.trans (riemannDim_le hn aVal))))⟩,
          pwConstV uNode vVal s)) -
      (riemannRightDiffDeriv hn uNode vVal aVal ξ l -
       riemannLeftDiffDeriv hn uNode vVal aVal ξ k) = 0 ↔
    (∑ i ∈ Finset.univ.filter (fun i : Fin (riemannDim hn aVal) ↦
        riemannClusterLeftIdx aVal k ≤ i.val ∧ i.val < l),
      (vVal ⟨i.val, Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal)⟩ - ξ i) *
        (uNode ⟨i.val + 1,
            Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩ -
         uNode ⟨i.val,
            Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩)) -
      (riemannRightDiffDeriv hn uNode vVal aVal ξ l -
       riemannLeftDiffDeriv hn uNode vVal aVal ξ k) = 0 := by
  rw [riemann_partial_sum_eq hu_mono vVal ξ hk1 hld
    (pred_le_riemannClusterLeftIdx aVal k) ((riemannClusterLeftIdx_le aVal k).trans hkl) hcluster]

/-- Equivalence between the continuous Oleinik jump condition `(Ola)` on `[u_{k'}, u_l]` and the
finite nodal check over `k' ≤ j ≤ l`. -/
theorem riemann_oleinik_iff {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k l : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l)
    (hld : l ≤ riemannDim hn aVal) {c : ℝ}
    (hcluster : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal)) :
    (∀ w ∈ Set.Icc
        (uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans
            (hkl.trans (hld.trans (riemannDim_le hn aVal))))⟩)
        (uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩),
      -c * (uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩ - w) +
        ((∫ s in (0 : ℝ)..uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩,
            pwConstV uNode vVal s) -
         (∫ s in (0 : ℝ)..w, pwConstV uNode vVal s)) -
        riemannRightDiffDeriv hn uNode vVal aVal ξ l ≤ 0) ↔
    (∀ j : ℕ, riemannClusterLeftIdx aVal k ≤ j → j ≤ l →
      (∑ i ∈ Finset.univ.filter (fun i : Fin (riemannDim hn aVal) ↦ j ≤ i.val ∧ i.val < l),
        (vVal ⟨i.val, Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal)⟩ - ξ i) *
          (uNode ⟨i.val + 1,
              Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩ -
           uNode ⟨i.val,
              Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩)) -
        riemannRightDiffDeriv hn uNode vVal aVal ξ l ≤ 0) := by
  have hln : l ≤ n := hld.trans (riemannDim_le hn aVal)
  have hk'l : riemannClusterLeftIdx aVal k ≤ l := (riemannClusterLeftIdx_le aVal k).trans hkl
  have haff := pwConst_oleinik_affine_iff hu_mono vVal c
    (riemannRightDiffDeriv hn uNode vVal aVal ξ l) hk'l hln
  rw [← pwConstV_eq_pwConst uNode vVal] at haff
  refine haff.trans ⟨fun h j hj1 hj2 ↦ ?_, fun h j hj1 hj2 ↦ ?_⟩
  · rw [← riemann_partial_sum_eq hu_mono vVal ξ hk1 hld
      ((pred_le_riemannClusterLeftIdx aVal k).trans hj1) hj2 hcluster]; exact h j hj1 hj2
  · rw [riemann_partial_sum_eq hu_mono vVal ξ hk1 hld
      ((pred_le_riemannClusterLeftIdx aVal k).trans hj1) hj2 hcluster]; exact h j hj1 hj2

/-- Under Rankine–Hugoniot and admissibility, `(Ola)` reduces to the strict interior nodal Oleinik
inequalities `(Olb)` (`k' < j < l`). -/
theorem riemann_oleinik_of_rh_iff {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : IsAdmissibleRiemannVec hn aVal ξ) {k l : ℕ}
    (hk1 : 1 ≤ k) (hkl : k ≤ l) (hld : l ≤ riemannDim hn aVal) {c : ℝ}
    (hcluster : ∀ i, k ≤ i → i ≤ l → riemannBreak hn aVal ξ i = (c : EReal))
    (hRH : -c * (uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩ -
        uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans
            (hkl.trans (hld.trans (riemannDim_le hn aVal))))⟩) +
      ((∫ s in (0 : ℝ)..uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩,
          pwConstV uNode vVal s) -
       (∫ s in (0 : ℝ)..uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans
            (hkl.trans (hld.trans (riemannDim_le hn aVal))))⟩,
          pwConstV uNode vVal s)) -
      (riemannRightDiffDeriv hn uNode vVal aVal ξ l -
       riemannLeftDiffDeriv hn uNode vVal aVal ξ k) = 0) :
    (∀ w ∈ Set.Icc
        (uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans
            (hkl.trans (hld.trans (riemannDim_le hn aVal))))⟩)
        (uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩),
      -c * (uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩ - w) +
        ((∫ s in (0 : ℝ)..uNode ⟨l, Nat.lt_succ_of_le (hld.trans (riemannDim_le hn aVal))⟩,
            pwConstV uNode vVal s) -
         (∫ s in (0 : ℝ)..w, pwConstV uNode vVal s)) -
        riemannRightDiffDeriv hn uNode vVal aVal ξ l ≤ 0) ↔
    (∀ j : ℕ, riemannClusterLeftIdx aVal k < j → j < l →
      (∑ i ∈ Finset.univ.filter (fun i : Fin (riemannDim hn aVal) ↦ j ≤ i.val ∧ i.val < l),
        (vVal ⟨i.val, Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal)⟩ - ξ i) *
          (uNode ⟨i.val + 1,
              Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩ -
           uNode ⟨i.val,
              Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩)) -
        riemannRightDiffDeriv hn uNode vVal aVal ξ l ≤ 0) := by
  rw [riemann_oleinik_iff hu_mono vVal ξ hk1 hkl hld hcluster]
  refine ⟨fun h j hj1 hj2 ↦ h j hj1.le hj2.le, fun h j hj1 hj2 ↦ ?_⟩
  rcases eq_or_lt_of_le hj1 with hjk | hj1'
  · rw [← hjk]
    have hRH' := (riemann_rankineHugoniot_iff hu_mono vVal ξ hk1 hkl hld hcluster).mp hRH
    linarith [riemannLeftDiffDeriv_nonneg hu_mono vVal hξ k]
  · rcases eq_or_lt_of_le hj2 with hjl | hj2'
    · rw [hjl]
      have hempty : Finset.univ.filter
          (fun i : Fin (riemannDim hn aVal) ↦ l ≤ i.val ∧ i.val < l) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hempty, Finset.sum_empty]
      linarith [riemannRightDiffDeriv_nonneg hu_mono vVal hξ l]
    · exact h j hj1' hj2'

private lemma riemann_cluster_singleton {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal) :
    ∀ i, k ≤ i → i ≤ k → riemannBreak hn aVal ξ i =
      (ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ : EReal) := by
  intro i hi1 hi2
  obtain rfl : i = k := le_antisymm hi2 hi1
  conv_lhs =>
    rw [← Nat.sub_add_cancel hk1,
      riemannBreak_succ hn aVal ξ ((Nat.sub_lt hk1 zero_lt_one).trans_le hkd)]

private lemma riemann_isolated_pos_sub {n : ℕ} {hn : 0 < n} (f : Fin (n + 1) → ℝ)
    {aVal : Fin n → ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal)
    (ha_left : 0 < aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le
      (hkd.trans (riemannDim_le hn aVal))⟩) :
    f ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
      f ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
        ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩ = 0 := by
  have hpos := riemannClusterLeftIdx_of_pos hk1 (hkd.trans (riemannDim_le hn aVal)) ha_left
  rw [show (⟨riemannClusterLeftIdx aVal k, _⟩ : Fin (n + 1)) =
    ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ from Fin.ext hpos, sub_self]

private lemma riemann_isolated_zero_sum {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ξ : Fin (riemannDim hn aVal) → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal)
    (ha_left : aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le
      (hkd.trans (riemannDim_le hn aVal))⟩ ≤ 0) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (riemannDim hn aVal) ↦
        riemannClusterLeftIdx aVal k ≤ i.val ∧ i.val < k),
      (vVal ⟨i.val, Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal)⟩ - ξ i) *
        (uNode ⟨i.val + 1,
            Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩ -
         uNode ⟨i.val,
            Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (riemannDim_le hn aVal))⟩) =
      (vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩ -
        ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) *
        (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
         uNode ⟨k - 1, Nat.lt_succ_of_lt
           ((Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal)))⟩) := by
  let idx : Fin (riemannDim hn aVal) := ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩
  have hnp := riemannClusterLeftIdx_of_nonpos hk1 (hkd.trans (riemannDim_le hn aVal)) ha_left
  have hfilt : Finset.univ.filter (fun i : Fin (riemannDim hn aVal) ↦
      riemannClusterLeftIdx aVal k ≤ i.val ∧ i.val < k) = {idx} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, hnp, idx]; omega
  rw [hfilt, Finset.sum_singleton]
  simp only [idx, Nat.sub_add_cancel hk1]

/-! ### 4. Isolated breakpoint specializations (`c++`, `c+0`, `c0+`, `c00`) -/

/-- Isolated `(c++)` Rankine–Hugoniot specialization (`0 < a_{k-1}` and `0 < a_k`):
explicit equality of right and left diffusion-flux derivatives. -/
theorem riemann_rankineHugoniot_pos_pos_iff {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal)
    (hkn : k < n)
    (ha_left : 0 < aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩)
    (ha_right : 0 < aVal ⟨k, hkn⟩) :
    -(ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) *
        (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
         uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
           ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩) +
      ((∫ s in (0 : ℝ)..uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩,
          pwConstV uNode vVal s) -
       (∫ s in (0 : ℝ)..uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩,
          pwConstV uNode vVal s)) -
      (riemannRightDiffDeriv hn uNode vVal aVal ξ k -
       riemannLeftDiffDeriv hn uNode vVal aVal ξ k) = 0 ↔
    (aVal ⟨k, hkn⟩ *
      (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) /
      (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
       extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩))) *
      gaussianPDFReal 0 1
        ((ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ - vVal ⟨k, hkn⟩) /
          aVal ⟨k, hkn⟩) =
    (aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩ *
      (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
       uNode ⟨k - 1, Nat.lt_succ_of_lt ((Nat.sub_lt hk1 zero_lt_one).trans hkn)⟩) /
      (extGaussCDF ((riemannBreak hn aVal ξ k -
          vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) /
          aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) -
       extGaussCDF ((riemannBreak hn aVal ξ (k - 1) -
          vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) /
          aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩))) *
      gaussianPDFReal 0 1
        ((ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ -
            vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) /
          aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) := by
  rw [riemann_isolated_pos_sub uNode hk1 hkd ha_left,
    riemann_isolated_pos_sub (fun j ↦ ∫ s in (0 : ℝ)..uNode j, pwConstV uNode vVal s) hk1 hkd
      ha_left,
    riemannRightDiffDeriv_of_pos uNode vVal ξ hk1 hkd hkn ha_right,
    riemannLeftDiffDeriv_of_pos uNode vVal ξ hk1 hkd ha_left]
  constructor <;> intro h <;> linarith

/-- Isolated `(c+0)` Rankine–Hugoniot form (`0 < a_{k-1}` and `a_k ≤ 0` or `k = n`):
reduces to `A(u)'(ξ_k-) = 0`. -/
theorem riemann_rankineHugoniot_pos_zero_iff {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal)
    (ha_left : 0 < aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le
      (hkd.trans (riemannDim_le hn aVal))⟩)
    (ha_right : ∀ hkn : k < n, aVal ⟨k, hkn⟩ ≤ 0) :
    -(ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) *
        (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
         uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
           ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩) +
      ((∫ s in (0 : ℝ)..uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩,
          pwConstV uNode vVal s) -
       (∫ s in (0 : ℝ)..uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩,
          pwConstV uNode vVal s)) -
      (riemannRightDiffDeriv hn uNode vVal aVal ξ k -
       riemannLeftDiffDeriv hn uNode vVal aVal ξ k) = 0 ↔
    (aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩ *
      (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
       uNode ⟨k - 1, Nat.lt_succ_of_lt
         ((Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal)))⟩) /
      (extGaussCDF ((riemannBreak hn aVal ξ k -
          vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩) /
          aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩) -
       extGaussCDF ((riemannBreak hn aVal ξ (k - 1) -
          vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩) /
          aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le
            (hkd.trans (riemannDim_le hn aVal))⟩))) *
      gaussianPDFReal 0 1
        ((ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ -
            vVal ⟨k - 1,
              (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩) /
          aVal ⟨k - 1,
            (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩) = 0 := by
  rw [riemann_isolated_pos_sub uNode hk1 hkd ha_left,
    riemann_isolated_pos_sub (fun j ↦ ∫ s in (0 : ℝ)..uNode j, pwConstV uNode vVal s) hk1 hkd
      ha_left,
    riemannRightDiffDeriv_of_nonpos uNode vVal ξ ha_right,
    riemannLeftDiffDeriv_of_pos uNode vVal ξ hk1 hkd ha_left]
  constructor <;> intro h <;> linarith

/-- Isolated `(c+0)` Rankine–Hugoniot impossibility (`0 < a_{k-1}` and `a_k ≤ 0` or `k = n`). -/
theorem not_riemann_rankineHugoniot_pos_zero {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : IsAdmissibleRiemannVec hn aVal ξ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal)
    (ha_left : 0 < aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le
      (hkd.trans (riemannDim_le hn aVal))⟩)
    (ha_right : ∀ hkn : k < n, aVal ⟨k, hkn⟩ ≤ 0) :
    -(ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) *
        (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
         uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
           ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩) +
      ((∫ s in (0 : ℝ)..uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩,
          pwConstV uNode vVal s) -
       (∫ s in (0 : ℝ)..uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩,
          pwConstV uNode vVal s)) -
      (riemannRightDiffDeriv hn uNode vVal aVal ξ k -
       riemannLeftDiffDeriv hn uNode vVal aVal ξ k) ≠ 0 := by
  rw [riemann_isolated_pos_sub uNode hk1 hkd ha_left,
    riemann_isolated_pos_sub (fun j ↦ ∫ s in (0 : ℝ)..uNode j, pwConstV uNode vVal s) hk1 hkd
      ha_left,
    riemannRightDiffDeriv_of_nonpos uNode vVal ξ ha_right]
  linarith [riemannLeftDiffDeriv_pos hu_mono vVal hξ hk1 hkd ha_left]

/-- Isolated `(c0+)` Rankine–Hugoniot specialization (`a_{k-1} ≤ 0`, `k < n`, `0 < a_k`). -/
theorem riemann_rankineHugoniot_zero_pos_iff {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal)
    (hkn : k < n)
    (ha_left : aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩ ≤ 0)
    (ha_right : 0 < aVal ⟨k, hkn⟩) :
    -(ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) *
        (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
         uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
           ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩) +
      ((∫ s in (0 : ℝ)..uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩,
          pwConstV uNode vVal s) -
       (∫ s in (0 : ℝ)..uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩,
          pwConstV uNode vVal s)) -
      (riemannRightDiffDeriv hn uNode vVal aVal ξ k -
       riemannLeftDiffDeriv hn uNode vVal aVal ξ k) = 0 ↔
    (vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩ -
        ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) *
      (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
       uNode ⟨k - 1, Nat.lt_succ_of_lt ((Nat.sub_lt hk1 zero_lt_one).trans hkn)⟩) -
      (aVal ⟨k, hkn⟩ *
        (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) /
        (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
         extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩))) *
        gaussianPDFReal 0 1
          ((ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ - vVal ⟨k, hkn⟩) /
            aVal ⟨k, hkn⟩) = 0 := by
  rw [riemann_rankineHugoniot_iff hu_mono vVal ξ hk1 le_rfl hkd
      (riemann_cluster_singleton ξ hk1 hkd),
    riemann_isolated_zero_sum uNode vVal ξ hk1 hkd ha_left,
    riemannLeftDiffDeriv_of_nonpos uNode vVal ξ hk1 hkd ha_left,
    riemannRightDiffDeriv_of_pos uNode vVal ξ hk1 hkd hkn ha_right, sub_zero]

/-- Isolated `(c00)` Rankine–Hugoniot specialization (`a_{k-1} ≤ 0` and `a_k ≤ 0` or `k = n`):
reduces to the shock speed `ξ_{k-1} = v_{k-1}`. -/
theorem riemann_rankineHugoniot_zero_zero_iff {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal)
    (ha_left : aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le
      (hkd.trans (riemannDim_le hn aVal))⟩ ≤ 0)
    (ha_right : ∀ hkn : k < n, aVal ⟨k, hkn⟩ ≤ 0) :
    -(ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) *
        (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
         uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
           ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩) +
      ((∫ s in (0 : ℝ)..uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩,
          pwConstV uNode vVal s) -
       (∫ s in (0 : ℝ)..uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩,
          pwConstV uNode vVal s)) -
      (riemannRightDiffDeriv hn uNode vVal aVal ξ k -
       riemannLeftDiffDeriv hn uNode vVal aVal ξ k) = 0 ↔
    ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ =
      vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le (hkd.trans (riemannDim_le hn aVal))⟩ := by
  rw [riemann_rankineHugoniot_iff hu_mono vVal ξ hk1 le_rfl hkd
      (riemann_cluster_singleton ξ hk1 hkd),
    riemann_isolated_zero_sum uNode vVal ξ hk1 hkd ha_left,
    riemannRightDiffDeriv_of_nonpos uNode vVal ξ ha_right,
    riemannLeftDiffDeriv_of_nonpos uNode vVal ξ hk1 hkd ha_left, sub_zero, sub_zero]
  have hdu : uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
      uNode ⟨k - 1, Nat.lt_succ_of_lt ((Nat.sub_lt hk1 zero_lt_one).trans_le
        (hkd.trans (riemannDim_le hn aVal)))⟩ ≠ 0 :=
    (sub_pos.mpr (hu_mono (Fin.mk_lt_mk.mpr (Nat.sub_lt hk1 zero_lt_one)))).ne'
  rw [mul_eq_zero, or_iff_left hdu, sub_eq_zero, eq_comm]

/-- At an isolated breakpoint (`k = l`), the Oleinik condition holds automatically whenever the
Rankine–Hugoniot condition holds. -/
theorem riemann_oleinik_isolated {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : IsAdmissibleRiemannVec hn aVal ξ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal)
    (hRH : -(ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) *
        (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
         uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
           ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩) +
      ((∫ s in (0 : ℝ)..uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩,
          pwConstV uNode vVal s) -
       (∫ s in (0 : ℝ)..uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩,
          pwConstV uNode vVal s)) -
      (riemannRightDiffDeriv hn uNode vVal aVal ξ k -
       riemannLeftDiffDeriv hn uNode vVal aVal ξ k) = 0) :
    ∀ w ∈ Set.Icc
        (uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
          ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩)
        (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩),
      -(ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) *
          (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ - w) +
        ((∫ s in (0 : ℝ)..uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩,
            pwConstV uNode vVal s) -
         (∫ s in (0 : ℝ)..w, pwConstV uNode vVal s)) -
        riemannRightDiffDeriv hn uNode vVal aVal ξ k ≤ 0 := by
  rw [riemann_oleinik_of_rh_iff hu_mono vVal hξ hk1 le_rfl hkd
    (riemann_cluster_singleton ξ hk1 hkd) hRH]
  intro j hj1 hj2
  have hk_pred := pred_le_riemannClusterLeftIdx aVal k
  omega

private lemma riemannAnsatz_eq_node_of_cluster {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ riemannDim hn aVal)
    (hright : riemannBreak hn aVal ξ k < riemannBreak hn aVal ξ (k + 1)) :
    riemannAnsatz hn uNode vVal aVal ξ
        (ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) =
      uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ := by
  let c : ℝ := ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩
  have hce : riemannBreak hn aVal ξ k = (c : EReal) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1,
      riemannBreak_succ hn aVal ξ ((Nat.sub_lt hk1 zero_lt_one).trans_le hkd)]
  have hc_lt : (c : EReal) < riemannBreak hn aVal ξ (k + 1) := hce ▸ hright
  by_cases hkn : k < n
  · by_cases ha : 0 < aVal ⟨k, hkn⟩
    · rw [riemannAnsatz_eq_of_mem_Ico_pos uNode vVal hξ hkd hkn ha hce.le hc_lt, hce,
        ereal_sub_div_coe, extGaussCDF_coe, sub_self, zero_div, mul_zero, add_zero]
    · exact riemannAnsatz_eq_of_mem_Ico_zero uNode vVal hξ hkd (fun _ ↦ not_lt.mp ha)
        hce.le hc_lt
  · exact riemannAnsatz_eq_of_mem_Ico_zero uNode vVal hξ hkd (fun h ↦ (hkn h).elim)
      hce.le hc_lt

/-- Continuity of `riemannAnsatz` at an isolated weak discontinuity `ξ_k` (`0 < a_{k-1}, a_k`). -/
theorem continuousAt_riemannAnsatz_of_pos_pos {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : IsAdmissibleRiemannVec hn aVal ξ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k ≤ riemannDim hn aVal) (hkn : k < n)
    (ha_left : 0 < aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩)
    (ha_right : 0 < aVal ⟨k, hkn⟩) :
    ContinuousAt (riemannAnsatz hn uNode vVal aVal ξ)
      (ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) := by
  let c : ℝ := ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩
  have hce : riemannBreak hn aVal ξ k = (c : EReal) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1,
      riemannBreak_succ hn aVal ξ ((Nat.sub_lt hk1 zero_lt_one).trans_le hkd)]
  have hleft : riemannBreak hn aVal ξ (k - 1) < (c : EReal) := by
    rw [← hce, ← Nat.sub_add_cancel hk1]
    exact riemannBreak_lt_succ_of_admissible hξ ((Nat.sub_le k 1).trans hkd)
      ((Nat.sub_lt hk1 zero_lt_one).trans hkn) ha_left
  have hright := riemannBreak_lt_succ_of_admissible hξ hkd hkn ha_right
  have hlt := tendsto_riemannAnsatz_nhdsLT uNode vVal hξ.monotone hk1 le_rfl hkd hleft
    (riemann_cluster_singleton ξ hk1 hkd)
  have hk_idx := riemannClusterLeftIdx_of_pos hk1 (hkd.trans (riemannDim_le hn aVal)) ha_left
  have hc_eq : uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
      ((riemannClusterLeftIdx_le aVal k).trans (hkd.trans (riemannDim_le hn aVal)))⟩ =
      riemannAnsatz hn uNode vVal aVal ξ c := by
    rw [riemannAnsatz_eq_node_of_cluster uNode vVal hξ.monotone hk1 hkd hright]
    exact congrArg uNode (Fin.ext hk_idx)
  have hIio : ContinuousWithinAt (riemannAnsatz hn uNode vVal aVal ξ) (Set.Iio c) c := by
    change Tendsto (riemannAnsatz hn uNode vVal aVal ξ) (𝓝[<] c)
      (𝓝 (riemannAnsatz hn uNode vVal aVal ξ c))
    rwa [← hc_eq]
  have hIci := continuousWithinAt_riemannAnsatz_Ici uNode vVal hξ.monotone c
  simpa only [Set.Iio_union_Ici, continuousWithinAt_univ] using hIio.union hIci

/-- Differentiability of `riemannAnsatz` at `ξ_k` when `a_k = a_{k-1} > 0` and `(c++)` holds. -/
theorem hasDerivAt_riemannAnsatz_of_pos_eq {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : IsAdmissibleRiemannVec hn aVal ξ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k ≤ riemannDim hn aVal) (hkn : k < n)
    (ha_left : 0 < aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩)
    (ha_right : 0 < aVal ⟨k, hkn⟩)
    (ha_eq : aVal ⟨k, hkn⟩ = aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩)
    (hcpp : (aVal ⟨k, hkn⟩ *
        (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) /
        (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
         extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩))) *
        gaussianPDFReal 0 1
          ((ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ - vVal ⟨k, hkn⟩) /
            aVal ⟨k, hkn⟩) =
      (aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩ *
        (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
         uNode ⟨k - 1, Nat.lt_succ_of_lt ((Nat.sub_lt hk1 zero_lt_one).trans hkn)⟩) /
        (extGaussCDF ((riemannBreak hn aVal ξ k -
            vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) /
            aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) -
         extGaussCDF ((riemannBreak hn aVal ξ (k - 1) -
            vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) /
            aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩))) *
        gaussianPDFReal 0 1
          ((ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ -
              vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) /
            aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩)) :
    HasDerivAt (riemannAnsatz hn uNode vVal aVal ξ)
      ((uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
        uNode ⟨k - 1, Nat.lt_succ_of_lt ((Nat.sub_lt hk1 zero_lt_one).trans hkn)⟩) /
        (aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩ *
          (extGaussCDF ((riemannBreak hn aVal ξ k -
              vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) /
              aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) -
           extGaussCDF ((riemannBreak hn aVal ξ (k - 1) -
              vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) /
              aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩))) *
        gaussianPDFReal 0 1
          ((ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ -
              vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) /
            aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩))
      (ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) := by
  let hk_lt : k - 1 < n := (Nat.sub_lt hk1 zero_lt_one).trans hkn
  let hk_d : k - 1 < riemannDim hn aVal := (Nat.sub_lt hk1 zero_lt_one).trans_le hkd
  let c : ℝ := ξ ⟨k - 1, hk_d⟩
  have hce : riemannBreak hn aVal ξ k = (c : EReal) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, riemannBreak_succ hn aVal ξ hk_d]
  have hleft : riemannBreak hn aVal ξ (k - 1) < (c : EReal) := by
    rw [← hce, ← Nat.sub_add_cancel hk1]
    exact riemannBreak_lt_succ_of_admissible hξ ((Nat.sub_le k 1).trans hkd) hk_lt ha_left
  have hright := riemannBreak_lt_succ_of_admissible hξ hkd hkn ha_right
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.mp hleft
  obtain ⟨b', hb'1, hb'2⟩ := EReal.lt_iff_exists_real_btwn.mp (hce ▸ hright)
  let aL := aVal ⟨k - 1, hk_lt⟩
  let vL := vVal ⟨k - 1, hk_lt⟩
  let uL0 := uNode ⟨k - 1, Nat.lt_succ_of_lt hk_lt⟩
  let uL1 := uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩
  let LL := extGaussCDF ((riemannBreak hn aVal ξ (k - 1) - vL) / aL)
  let RL := extGaussCDF ((riemannBreak hn aVal ξ k - vL) / aL)
  have hDL : 0 < RL - LL := cdf_sub_div_pos_of_lt (v := vL) ha_left (hleft.trans_eq hce.symm)
  let fL : ℝ → ℝ := fun y ↦
    uL0 + (uL1 - uL0) * ((cdf (gaussianReal 0 1) ((y - vL) / aL) - LL) / (RL - LL))
  have hfL_ev : riemannAnsatz hn uNode vVal aVal ξ =ᶠ[𝓝[Set.Iic c] c] fL := by
    refine Filter.eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp hb2))) self_mem_nhdsWithin) fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · rw [riemannAnsatz_eq_node_of_cluster uNode vVal hξ.monotone hk1 hkd hright]
      have hRL : cdf (gaussianReal 0 1) ((c - vL) / aL) = RL := by
        simp [RL, hce, ereal_sub_div_coe, extGaussCDF_coe]
      dsimp only [fL]; rw [hRL, div_self hDL.ne', mul_one, add_sub_cancel]
    · have hkm_succ : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      have heq := riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hξ.monotone
        ((Nat.sub_le k 1).trans hkd) hk_lt ha_left (hb1.trans (EReal.coe_lt_coe_iff.mpr hy.1))
        (by simpa [hkm_succ, hce] using EReal.coe_lt_coe_iff.mpr hy_lt)
      refine heq.trans ?_
      simp only [fL, hkm_succ]; rfl
  have hL_der : HasDerivWithinAt (riemannAnsatz hn uNode vVal aVal ξ)
      ((uL1 - uL0) / (aL * (RL - LL)) * gaussianPDFReal 0 1 ((c - vL) / aL)) (Set.Iic c) c :=
    (hasDerivAt_pieceGauss uL0 uL1 vL aL LL (RL - LL) c ha_left.ne'
      hDL.ne').hasDerivWithinAt.congr_of_eventuallyEq hfL_ev (hfL_ev.eq_of_nhdsWithin le_rfl)
  let aR := aVal ⟨k, hkn⟩
  let vR := vVal ⟨k, hkn⟩
  let uR0 := uNode ⟨k, Nat.lt_succ_of_lt hkn⟩
  let uR1 := uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩
  let LR := extGaussCDF ((riemannBreak hn aVal ξ k - vR) / aR)
  let RR := extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vR) / aR)
  have hDR : 0 < RR - LR := cdf_sub_div_pos_of_lt (v := vR) ha_right hright
  let fR : ℝ → ℝ := fun y ↦
    uR0 + (uR1 - uR0) * ((cdf (gaussianReal 0 1) ((y - vR) / aR) - LR) / (RR - LR))
  have hfR_ev : riemannAnsatz hn uNode vVal aVal ξ =ᶠ[𝓝[Set.Ici c] c] fR := by
    refine Filter.eventually_of_mem (Ico_mem_nhdsGE (EReal.coe_lt_coe_iff.mp hb'1)) fun y hy ↦ ?_
    exact riemannAnsatz_eq_of_mem_Ico_pos uNode vVal hξ.monotone hkd hkn ha_right
      (hce.symm ▸ EReal.coe_le_coe_iff.mpr hy.1) ((EReal.coe_lt_coe_iff.mpr hy.2).trans hb'2)
  have hR_der : HasDerivWithinAt (riemannAnsatz hn uNode vVal aVal ξ)
      ((uR1 - uR0) / (aR * (RR - LR)) * gaussianPDFReal 0 1 ((c - vR) / aR)) (Set.Ici c) c :=
    (hasDerivAt_pieceGauss uR0 uR1 vR aR LR (RR - LR) c ha_right.ne'
      hDR.ne').hasDerivWithinAt.congr_of_eventuallyEq hfR_ev (hfR_ev.eq_of_nhdsWithin le_rfl)
  have hd_eq : (uR1 - uR0) / (aR * (RR - LR)) * gaussianPDFReal 0 1 ((c - vR) / aR) =
      (uL1 - uL0) / (aL * (RL - LL)) * gaussianPDFReal 0 1 ((c - vL) / aL) := by
    have hmul : aL ^ 2 * ((uR1 - uR0) / (aR * (RR - LR)) * gaussianPDFReal 0 1 ((c - vR) / aR)) =
        aL ^ 2 * ((uL1 - uL0) / (aL * (RL - LL)) * gaussianPDFReal 0 1 ((c - vL) / aL)) := by
      have haL0 : aL ≠ 0 := ha_left.ne'
      have haR_eq : aR = aL := ha_eq
      calc aL ^ 2 * ((uR1 - uR0) / (aR * (RR - LR)) * gaussianPDFReal 0 1 ((c - vR) / aR))
          = (aR * (uR1 - uR0) / (RR - LR)) * gaussianPDFReal 0 1 ((c - vR) / aR) := by
            rw [← haR_eq]; field_simp [ha_right.ne']
        _ = (aL * (uL1 - uL0) / (RL - LL)) * gaussianPDFReal 0 1 ((c - vL) / aL) := hcpp
        _ = aL ^ 2 * ((uL1 - uL0) / (aL * (RL - LL)) * gaussianPDFReal 0 1 ((c - vL) / aL)) := by
            field_simp [haL0]
    exact mul_left_cancel₀ (pow_ne_zero 2 ha_left.ne') hmul
  rw [hd_eq] at hR_der
  simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hL_der.union hR_der

/-- Continuity of `deriv (riemannAnsatz ...)` at `ξ_k` when `a_k = a_{k-1} > 0` and `(c++)`
holds. -/
theorem continuousAt_deriv_riemannAnsatz_of_pos_eq {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : IsAdmissibleRiemannVec hn aVal ξ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k ≤ riemannDim hn aVal) (hkn : k < n)
    (ha_left : 0 < aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩)
    (ha_right : 0 < aVal ⟨k, hkn⟩)
    (ha_eq : aVal ⟨k, hkn⟩ = aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩)
    (hcpp : (aVal ⟨k, hkn⟩ *
        (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) /
        (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
         extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩))) *
        gaussianPDFReal 0 1
          ((ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ - vVal ⟨k, hkn⟩) /
            aVal ⟨k, hkn⟩) =
      (aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩ *
        (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
         uNode ⟨k - 1, Nat.lt_succ_of_lt ((Nat.sub_lt hk1 zero_lt_one).trans hkn)⟩) /
        (extGaussCDF ((riemannBreak hn aVal ξ k -
            vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) /
            aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) -
         extGaussCDF ((riemannBreak hn aVal ξ (k - 1) -
            vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) /
            aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩))) *
        gaussianPDFReal 0 1
          ((ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩ -
              vVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩) /
            aVal ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans hkn⟩)) :
    ContinuousAt (deriv (riemannAnsatz hn uNode vVal aVal ξ))
      (ξ ⟨k - 1, (Nat.sub_lt hk1 zero_lt_one).trans_le hkd⟩) := by
  let hk_lt : k - 1 < n := (Nat.sub_lt hk1 zero_lt_one).trans hkn
  let hk_d : k - 1 < riemannDim hn aVal := (Nat.sub_lt hk1 zero_lt_one).trans_le hkd
  let c : ℝ := ξ ⟨k - 1, hk_d⟩
  have hce : riemannBreak hn aVal ξ k = (c : EReal) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, riemannBreak_succ hn aVal ξ hk_d]
  have hleft : riemannBreak hn aVal ξ (k - 1) < (c : EReal) := by
    rw [← hce, ← Nat.sub_add_cancel hk1]
    exact riemannBreak_lt_succ_of_admissible hξ ((Nat.sub_le k 1).trans hkd) hk_lt ha_left
  have hright := riemannBreak_lt_succ_of_admissible hξ hkd hkn ha_right
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.mp hleft
  obtain ⟨b', hb'1, hb'2⟩ := EReal.lt_iff_exists_real_btwn.mp (hce ▸ hright)
  have hc_der := (hasDerivAt_riemannAnsatz_of_pos_eq uNode vVal hξ hk1 hkd hkn ha_left ha_right
    ha_eq hcpp).deriv
  let aL := aVal ⟨k - 1, hk_lt⟩
  let vL := vVal ⟨k - 1, hk_lt⟩
  let CL := (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
      uNode ⟨k - 1, Nat.lt_succ_of_lt hk_lt⟩) /
    (aL * (extGaussCDF ((riemannBreak hn aVal ξ k - vL) / aL) -
      extGaussCDF ((riemannBreak hn aVal ξ (k - 1) - vL) / aL)))
  have hIio : ContinuousWithinAt (deriv (riemannAnsatz hn uNode vVal aVal ξ)) (Set.Iio c) c := by
    change Tendsto (deriv (riemannAnsatz hn uNode vVal aVal ξ)) (𝓝[<] c)
      (𝓝 (deriv (riemannAnsatz hn uNode vVal aVal ξ) c))
    rw [hc_der]
    refine (tendsto_mul_gaussianPDFReal (F := 𝓝[<] c) (c := c)
      (tendsto_id.mono_left nhdsWithin_le_nhds) CL vL aL).congr' ?_
    refine eventually_of_mem (Ioo_mem_nhdsLT (EReal.coe_lt_coe_iff.mp hb2)) fun y hy ↦ ?_
    have hkm_succ : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
    have hd := (hasDerivAt_riemannAnsatz_Ioo_pos uNode vVal hξ.monotone ((Nat.sub_le k 1).trans hkd)
      hk_lt ha_left (hb1.trans (EReal.coe_lt_coe_iff.mpr hy.1))
      (by simpa [hkm_succ, hce] using EReal.coe_lt_coe_iff.mpr hy.2)).deriv
    rw [hd]; simp only [CL, hkm_succ]; rfl
  let aR := aVal ⟨k, hkn⟩
  let vR := vVal ⟨k, hkn⟩
  let CR := (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) /
    (aR * (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vR) / aR) -
      extGaussCDF ((riemannBreak hn aVal ξ k - vR) / aR)))
  have hIoi : ContinuousWithinAt (deriv (riemannAnsatz hn uNode vVal aVal ξ)) (Set.Ioi c) c := by
    change Tendsto (deriv (riemannAnsatz hn uNode vVal aVal ξ)) (𝓝[>] c)
      (𝓝 (deriv (riemannAnsatz hn uNode vVal aVal ξ) c))
    have hc_eq_R : deriv (riemannAnsatz hn uNode vVal aVal ξ) c =
        CR * gaussianPDFReal 0 1 ((c - vR) / aR) := by
      rw [hc_der]
      have haL0 : aL ≠ 0 := ha_left.ne'
      have hmul : aL ^ 2 * (CR * gaussianPDFReal 0 1 ((c - vR) / aR)) =
          aL ^ 2 * (CL * gaussianPDFReal 0 1 ((c - vL) / aL)) := by
        have haR_eq : aR = aL := ha_eq
        calc aL ^ 2 * (CR * gaussianPDFReal 0 1 ((c - vR) / aR))
            = (aR * (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) /
                (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vR) / aR) -
                 extGaussCDF ((riemannBreak hn aVal ξ k - vR) / aR))) *
                gaussianPDFReal 0 1 ((c - vR) / aR) := by
              rw [← haR_eq]; dsimp only [CR]; field_simp [ha_right.ne']
          _ = (aL * (uNode ⟨k, Nat.lt_succ_of_le (hkd.trans (riemannDim_le hn aVal))⟩ -
                  uNode ⟨k - 1, Nat.lt_succ_of_lt hk_lt⟩) /
                (extGaussCDF ((riemannBreak hn aVal ξ k - vL) / aL) -
                 extGaussCDF ((riemannBreak hn aVal ξ (k - 1) - vL) / aL))) *
                gaussianPDFReal 0 1 ((c - vL) / aL) := hcpp
          _ = aL ^ 2 * (CL * gaussianPDFReal 0 1 ((c - vL) / aL)) := by
              dsimp only [CL]; field_simp [haL0]
      exact (mul_left_cancel₀ (pow_ne_zero 2 ha_left.ne') hmul).symm
    rw [hc_eq_R]
    refine (tendsto_mul_gaussianPDFReal (F := 𝓝[>] c) (c := c)
      (tendsto_id.mono_left nhdsWithin_le_nhds) CR vR aR).congr' ?_
    refine eventually_of_mem (Ioo_mem_nhdsGT (EReal.coe_lt_coe_iff.mp hb'1)) fun y hy ↦ ?_
    exact (hasDerivAt_riemannAnsatz_Ioo_pos uNode vVal hξ.monotone hkd hkn ha_right
      (hce.symm ▸ EReal.coe_lt_coe_iff.mpr hy.1)
      ((EReal.coe_lt_coe_iff.mpr hy.2).trans hb'2)).deriv.symm
  have huniv : (Set.Iio c ∪ Set.Ioi c) ∪ ({c} : Set ℝ) = Set.univ := by
    ext y; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    rcases lt_trichotomy y c with h | h | h <;> simp [h]
  have hcomb := (hIio.union hIoi).union
    (continuousWithinAt_singleton (f := deriv (riemannAnsatz hn uNode vVal aVal ξ)) (x := c))
  rwa [huniv, continuousWithinAt_univ] at hcomb

end JumpRelations

end Papers.arxiv_2301_13292
