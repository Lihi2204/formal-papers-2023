/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.SingleBreatherLimits
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# 2-Soliton Degeneration and Breather Localization

This module formalizes background decay and width localization of the single breather
`singleBreather`, the 2-soliton Benjamin–Ono solution (`twoSolitonFC`, `twoSolitonF'C`,
`twoSolitonWave`), and the degeneration limit from single breathers to 2-soliton solutions as
$\phi \to 0^+$ with $k = c_0 \tanh \phi \to 0^+$ and $\xi \mapsto \xi + \pi k^{-1}$ from Jinbing
Chen and Dmitry E. Pelinovsky, *Bright and dark breathers of the Benjamin–Ono equation on the
traveling periodic background* (`arXiv:2312.10268v1`), under standard Lean axioms. The
double-limit remainder analysis and discrepancy for `twoPeriodicFC` and `twoPeriodicF'C` live in
`Papers.arxiv_2312_10268.TwoSolitonDoubleLimit`.

## Main declarations

- `Papers.arxiv_2312_10268.singleBreather_sub_periodicWave_le`,
  `Papers.arxiv_2312_10268.singleBreather_tendsto_periodicWave`, and
  `Papers.arxiv_2312_10268.singleBreather_localization_atTop`: uniform background decay as
  $|\eta| \to \infty$ (zero phase shift) and width localization as $c \to \infty$.
- `Papers.arxiv_2312_10268.twoSolitonFC`, `Papers.arxiv_2312_10268.twoSolitonF'C`,
  `Papers.arxiv_2312_10268.twoSolitonF`, `Papers.arxiv_2312_10268.twoSolitonF'`,
  `Papers.arxiv_2312_10268.twoSolitonWave`: 2-soliton Hirota pair and wave profile,
  conjugation symmetry, half-plane zero-freeness via `norm_mul_add_real_ge`, boundedness,
  `twoSolitonF_isHirotaBilinear`, and `twoSolitonWave_isBOSolution`.
- `Papers.arxiv_2312_10268.tendsto_singleBreatherFC_div_phi`,
  `Papers.arxiv_2312_10268.tendsto_singleBreatherF'C_div_phi`,
  `Papers.arxiv_2312_10268.tendsto_singleBreather_twoSolitonWave`,
  `Papers.arxiv_2312_10268.eventually_brightBreatherSpeed_of_gt`, and
  `Papers.arxiv_2312_10268.eventually_darkBreatherSpeed_of_lt`: breather to 2-soliton limit
  as $\phi \to 0^+$ and speed-region characterizations.

## Source correspondence

- `BObreathersRev.tex`, lines 140–141 (background decay and width
  localization) and lines 311–320 (2-soliton degeneration and speed regions).

## Formalization Notes

None in this module (the $\mathcal{O}(\phi^2 \psi^2)$ double-limit remainder on lines 316, 318 is
treated in `TwoSolitonDoubleLimit.lean`).
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real Asymptotics
open scoped ComplexConjugate

/-! ### 1. Single Breather Background Decay and Width Localization -/

private lemma singleBreather_sub_periodicWave_explicit_le {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) (x t : ℝ) :
    let β : ℝ := breatherBeta (c0 k φ) c k
    let s : ℝ := c * twCoord c η₀ x t
    let M₀ : ℝ :=
      (2 * (c + k * β) * Real.cosh φ + (k * (1 + β ^ 2) + 2 * β * c) * Real.sinh φ + 2 * c) *
        (1 + Real.cosh φ) +
      k * Real.sinh φ * ((1 + β ^ 2) * Real.cosh φ + 2 * β * Real.sinh φ + (1 + β ^ 2))
    let M₁ : ℝ := 2 * k * β * Real.sinh φ
    |singleBreather k φ ξ₀ c η₀ x t - periodicWave k φ ξ₀ x t| ≤
      (M₀ + M₁ * |s|) / ((1 + s ^ 2) * (Real.cosh φ - 1) ^ 2) := by
  intro β s M₀ M₁
  let ξ : ℝ := twCoord (c0 k φ) ξ₀ x t
  have hβ : 0 < β := breatherBeta_pos hc hk hreg
  have hsh : 0 < Real.sinh φ := Real.sinh_pos_iff.mpr hφ
  have hch_pos : 0 < Real.cosh φ := Real.cosh_pos φ
  have hch1 : 0 < Real.cosh φ - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hφ.ne')
  have hden1 : 0 < singleBreatherDen k φ ξ₀ c η₀ x t :=
    singleBreatherDen_pos hk hφ hc hreg x t
  have hden2 : 0 < Real.cos (k * ξ) + Real.cosh φ := cos_add_cosh_pos hφ (k * ξ)
  have hdiff : singleBreather k φ ξ₀ c η₀ x t - periodicWave k φ ξ₀ x t =
      (singleBreatherNum k φ ξ₀ c η₀ x t * (Real.cos (k * ξ) + Real.cosh φ) -
        k * Real.sinh φ * singleBreatherDen k φ ξ₀ c η₀ x t) /
      (singleBreatherDen k φ ξ₀ c η₀ x t * (Real.cos (k * ξ) + Real.cosh φ)) := by
    rw [singleBreather_def, periodicWave_def]
    change singleBreatherNum k φ ξ₀ c η₀ x t / singleBreatherDen k φ ξ₀ c η₀ x t -
        k * Real.sinh φ / (Real.cos (k * ξ) + Real.cosh φ) = _
    field_simp [hden1.ne', hden2.ne']
  have hnum_eq :
      singleBreatherNum k φ ξ₀ c η₀ x t * (Real.cos (k * ξ) + Real.cosh φ) -
        k * Real.sinh φ * singleBreatherDen k φ ξ₀ c η₀ x t =
      (2 * (c + k * β) * Real.cosh φ + (k * (1 + β ^ 2) + 2 * β * c) * Real.sinh φ +
          2 * c * Real.cos (k * ξ)) * (Real.cos (k * ξ) + Real.cosh φ) -
        k * Real.sinh φ *
          ((1 + β ^ 2) * Real.cosh φ + 2 * β * Real.sinh φ + (1 - β ^ 2) * Real.cos (k * ξ)) -
        2 * k * β * Real.sinh φ * Real.sin (k * ξ) * s := by
    rw [singleBreatherNum_def, singleBreatherDen_def]; dsimp only [β, s, ξ]; ring
  have hcos_le : |Real.cos (k * ξ)| ≤ 1 := Real.abs_cos_le_one (k * ξ)
  have hsin_le : |Real.sin (k * ξ)| ≤ 1 := Real.abs_sin_le_one (k * ξ)
  have hsum_cos : |Real.cos (k * ξ) + Real.cosh φ| ≤ 1 + Real.cosh φ :=
    (abs_add_le _ _).trans (by rw [abs_of_pos hch_pos]; linarith)
  have hterm1 :
      |(2 * (c + k * β) * Real.cosh φ + (k * (1 + β ^ 2) + 2 * β * c) * Real.sinh φ +
          2 * c * Real.cos (k * ξ)) * (Real.cos (k * ξ) + Real.cosh φ)| ≤
      (2 * (c + k * β) * Real.cosh φ + (k * (1 + β ^ 2) + 2 * β * c) * Real.sinh φ + 2 * c) *
        (1 + Real.cosh φ) := by
    have hA_le : |2 * (c + k * β) * Real.cosh φ + (k * (1 + β ^ 2) + 2 * β * c) * Real.sinh φ +
        2 * c * Real.cos (k * ξ)| ≤
        2 * (c + k * β) * Real.cosh φ + (k * (1 + β ^ 2) + 2 * β * c) * Real.sinh φ + 2 * c := by
      have hc2 : |2 * c * Real.cos (k * ξ)| ≤ 2 * c := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) hcos_le
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [abs_mul]; exact mul_le_mul hA_le hsum_cos (abs_nonneg _) (by positivity)
  have hterm2 :
      |k * Real.sinh φ *
          ((1 + β ^ 2) * Real.cosh φ + 2 * β * Real.sinh φ + (1 - β ^ 2) * Real.cos (k * ξ))| ≤
      k * Real.sinh φ * ((1 + β ^ 2) * Real.cosh φ + 2 * β * Real.sinh φ + (1 + β ^ 2)) := by
    rw [abs_mul, abs_of_pos (mul_pos hk hsh)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hk hsh).le
    have h1b : |(1 - β ^ 2) * Real.cos (k * ξ)| ≤ 1 + β ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) hcos_le
        (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
  have hterm3 : |2 * k * β * Real.sinh φ * Real.sin (k * ξ) * s| ≤ M₁ * |s| := by
    dsimp only [M₁]; rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hsin_le) (abs_nonneg s)
  have hnum_le :
      |singleBreatherNum k φ ξ₀ c η₀ x t * (Real.cos (k * ξ) + Real.cosh φ) -
        k * Real.sinh φ * singleBreatherDen k φ ξ₀ c η₀ x t| ≤ M₀ + M₁ * |s| := by
    rw [hnum_eq]
    have htri := (abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add hterm1 hterm2)) hterm3)
    dsimp only [M₀]; linarith
  have hden_ge : (1 + s ^ 2) * (Real.cosh φ - 1) ^ 2 ≤
      singleBreatherDen k φ ξ₀ c η₀ x t * (Real.cos (k * ξ) + Real.cosh φ) := by
    have h1 : (1 + s ^ 2) * (Real.cosh φ - 1) ≤ singleBreatherDen k φ ξ₀ c η₀ x t := by
      simpa [s, mul_pow] using singleBreatherDen_ge (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg x t
    have h2 : Real.cosh φ - 1 ≤ Real.cos (k * ξ) + Real.cosh φ := by
      linarith [Real.neg_one_le_cos (k * ξ)]
    calc (1 + s ^ 2) * (Real.cosh φ - 1) ^ 2
        = ((1 + s ^ 2) * (Real.cosh φ - 1)) * (Real.cosh φ - 1) := by ring
      _ ≤ singleBreatherDen k φ ξ₀ c η₀ x t * (Real.cos (k * ξ) + Real.cosh φ) :=
          mul_le_mul h1 h2 hch1.le hden1.le
  rw [hdiff, abs_div, abs_of_pos (mul_pos hden1 hden2)]
  exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge

/-- Uniform algebraic background decay bound for `singleBreather` around `periodicWave`:
`|û(x, t) - u(x, t)| ≤ C / (1 + |c * η|)` uniformly for all `(x, t) ∈ ℝ × ℝ`. -/
theorem singleBreather_sub_periodicWave_le {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ,
      |singleBreather k φ ξ₀ c η₀ x t - periodicWave k φ ξ₀ x t| ≤
        C / (1 + |c * twCoord c η₀ x t|) := by
  let β : ℝ := breatherBeta (c0 k φ) c k
  have hβ : 0 < β := breatherBeta_pos hc hk hreg
  have hsh : 0 < Real.sinh φ := Real.sinh_pos_iff.mpr hφ
  have hch : 0 < Real.cosh φ - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hφ.ne')
  let M₀ : ℝ :=
    (2 * (c + k * β) * Real.cosh φ + (k * (1 + β ^ 2) + 2 * β * c) * Real.sinh φ + 2 * c) *
      (1 + Real.cosh φ) +
    k * Real.sinh φ * ((1 + β ^ 2) * Real.cosh φ + 2 * β * Real.sinh φ + (1 + β ^ 2))
  let M₁ : ℝ := 2 * k * β * Real.sinh φ
  have hM₀ : 0 < M₀ := by have := Real.cosh_pos φ; positivity
  let C : ℝ := 2 * max M₀ M₁ / (Real.cosh φ - 1) ^ 2
  refine ⟨C, by positivity, fun x t ↦ ?_⟩
  let s : ℝ := c * twCoord c η₀ x t
  have hexp := singleBreather_sub_periodicWave_explicit_le (ξ₀ := ξ₀) (η₀ := η₀)
    hk hφ hc hreg x t
  have hnum_le : M₀ + M₁ * |s| ≤ max M₀ M₁ * (1 + |s|) := by
    have h1 : M₀ ≤ max M₀ M₁ := le_max_left M₀ M₁
    have h2 : M₁ ≤ max M₀ M₁ := le_max_right M₀ M₁
    nlinarith [abs_nonneg s]
  have hrat_le : (1 + |s|) / (1 + s ^ 2) ≤ 2 / (1 + |s|) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (1 - |s|), sq_abs s]
  calc |singleBreather k φ ξ₀ c η₀ x t - periodicWave k φ ξ₀ x t|
      ≤ (M₀ + M₁ * |s|) / ((1 + s ^ 2) * (Real.cosh φ - 1) ^ 2) := hexp
    _ ≤ (max M₀ M₁ * (1 + |s|)) / ((1 + s ^ 2) * (Real.cosh φ - 1) ^ 2) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = (max M₀ M₁ / (Real.cosh φ - 1) ^ 2) * ((1 + |s|) / (1 + s ^ 2)) := by
        field_simp [(by positivity : 1 + s ^ 2 ≠ 0), hch.ne']
    _ ≤ (max M₀ M₁ / (Real.cosh φ - 1) ^ 2) * (2 / (1 + |s|)) :=
        mul_le_mul_of_nonneg_left hrat_le (by positivity)
    _ = C / (1 + |s|) := by
        dsimp only [C]; field_simp [hch.ne', (by positivity : 1 + |s| ≠ 0)]

/-- Zero phase shift of the single breather: as `|twCoord c η₀ x t| → ∞`,
`singleBreather k φ ξ₀ c η₀ x t - periodicWave k φ ξ₀ x t → 0`. -/
theorem singleBreather_tendsto_periodicWave {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) :
    Tendsto (fun p : ℝ × ℝ ↦
        singleBreather k φ ξ₀ c η₀ p.1 p.2 - periodicWave k φ ξ₀ p.1 p.2)
      (comap (fun p : ℝ × ℝ ↦ |twCoord c η₀ p.1 p.2|) atTop) (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := singleBreather_sub_periodicWave_le (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hden_top : Tendsto (fun p : ℝ × ℝ ↦ 1 + c * |twCoord c η₀ p.1 p.2|)
      (comap (fun p : ℝ × ℝ ↦ |twCoord c η₀ p.1 p.2|) atTop) atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_comap.const_mul_atTop hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := C)).div_atTop hden_top)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]; have h1 := hbound p.1 p.2; rwa [abs_mul, abs_of_pos hc] at h1

/-- Width localization as `c → ∞`: holding `twCoord c η₀ (x c) (t c) = δ ≠ 0` fixed,
`|singleBreather k φ ξ₀ c η₀ (x c) (t c) - periodicWave k φ ξ₀ (x c) (t c)| → 0` as `c → ∞`. -/
theorem singleBreather_localization_atTop {k φ ξ₀ η₀ δ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hδ : δ ≠ 0) {x t : ℝ → ℝ}
    (hη : ∀ c : ℝ, twCoord c η₀ (x c) (t c) = δ) :
    Tendsto (fun c : ℝ ↦
        |singleBreather k φ ξ₀ c η₀ (x c) (t c) - periodicWave k φ ξ₀ (x c) (t c)|)
      atTop (𝓝 0) := by
  let c₀ : ℝ := c0 k φ
  have hc₀_pos : 0 < c₀ := c0_pos hk hφ
  have hsh : 0 < Real.sinh φ := Real.sinh_pos_iff.mpr hφ
  have hch_pos : 0 < Real.cosh φ := Real.cosh_pos φ
  have hch1 : 0 < Real.cosh φ - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hφ.ne')
  let B₁ : ℝ := (2 * Real.cosh φ + 2) * (1 + Real.cosh φ)
  let B₀ : ℝ :=
    (2 * (k * (8 * k)) * Real.cosh φ + (k * (1 + (8 * k) ^ 2) + 2 * (8 * k)) * Real.sinh φ) *
      (1 + Real.cosh φ) +
    k * Real.sinh φ *
      ((1 + (8 * k) ^ 2) * Real.cosh φ + 2 * (8 * k) * Real.sinh φ + (1 + (8 * k) ^ 2)) +
    2 * k * (8 * k) * Real.sinh φ * |δ|
  let K : ℝ := (B₁ + B₀) / (δ ^ 2 * (Real.cosh φ - 1) ^ 2)
  have hlim : Tendsto (fun c : ℝ ↦ K * c⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (eventually_atTop.mpr ⟨max 1 (2 * (c₀ + k)), ?_⟩)
  intro c hc_ge
  have hc1 : 1 ≤ c := (le_max_left 1 (2 * (c₀ + k))).trans hc_ge
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  have hc_ge2 : 2 * (c₀ + k) ≤ c := (le_max_right 1 (2 * (c₀ + k))).trans hc_ge
  have hreg : k < |c - c₀| := lt_abs.mpr (Or.inl (by linarith))
  have hD_ge : c ^ 2 / 4 ≤ (c - c₀) ^ 2 - k ^ 2 := by
    rw [show (c - c₀) ^ 2 - k ^ 2 = (c - c₀ - k) * (c - c₀ + k) by ring]
    have hmul := mul_le_mul (by linarith : c / 2 ≤ c - c₀ - k)
      (by linarith : c / 2 ≤ c - c₀ + k) (by positivity) (by linarith)
    linarith
  let β : ℝ := breatherBeta c₀ c k
  have hβ_pos : 0 < β := breatherBeta_pos hc_pos hk hreg
  have hβc_le : β * c ≤ 8 * k := by
    rw [show β = 2 * c * k / ((c - c₀) ^ 2 - k ^ 2) from breatherBeta_def c₀ c k,
      mul_comm, ← mul_div_assoc, div_le_iff₀ (lt_of_lt_of_le (by positivity) hD_ge)]
    calc c * (2 * c * k) = 8 * k * (c ^ 2 / 4) := by ring
      _ ≤ 8 * k * ((c - c₀) ^ 2 - k ^ 2) := by gcongr
  have hβ_le : β ≤ 8 * k := by
    have h1 : β * 1 ≤ β * c := mul_le_mul_of_nonneg_left hc1 hβ_pos.le; linarith
  have hexp := singleBreather_sub_periodicWave_explicit_le (ξ₀ := ξ₀) (η₀ := η₀)
    hk hφ hc_pos hreg (x c) (t c)
  rw [hη c] at hexp
  have hnum_le :
      (2 * (c + k * β) * Real.cosh φ + (k * (1 + β ^ 2) + 2 * β * c) * Real.sinh φ + 2 * c) *
        (1 + Real.cosh φ) +
      k * Real.sinh φ * ((1 + β ^ 2) * Real.cosh φ + 2 * β * Real.sinh φ + (1 + β ^ 2)) +
      2 * k * β * Real.sinh φ * |c * δ| ≤ (B₁ + B₀) * c := by
    have hβ_sq : β ^ 2 ≤ (8 * k) ^ 2 := pow_le_pow_left₀ hβ_pos.le hβ_le 2
    have hB₀_scale : B₀ ≤ B₀ * c := le_mul_of_one_le_right (by dsimp only [B₀]; positivity) hc1
    have h2bc : 2 * (β * c) ≤ 2 * (8 * k) := by linarith
    have h12 : (2 * (c + k * β) * Real.cosh φ +
          (k * (1 + β ^ 2) + 2 * (β * c)) * Real.sinh φ + 2 * c) * (1 + Real.cosh φ) +
        k * Real.sinh φ * ((1 + β ^ 2) * Real.cosh φ + 2 * β * Real.sinh φ + (1 + β ^ 2)) ≤
        (2 * (c + k * (8 * k)) * Real.cosh φ +
          (k * (1 + (8 * k) ^ 2) + 2 * (8 * k)) * Real.sinh φ + 2 * c) * (1 + Real.cosh φ) +
        k * Real.sinh φ * ((1 + (8 * k) ^ 2) * Real.cosh φ +
          2 * (8 * k) * Real.sinh φ + (1 + (8 * k) ^ 2)) := by gcongr
    have h3 : 2 * k * β * Real.sinh φ * (c * |δ|) ≤ 2 * k * (8 * k) * Real.sinh φ * |δ| := by
      calc 2 * k * β * Real.sinh φ * (c * |δ|)
          = (2 * k * Real.sinh φ * |δ|) * (β * c) := by ring
        _ ≤ (2 * k * Real.sinh φ * |δ|) * (8 * k) := by gcongr
        _ = _ := by ring
    rw [abs_mul, abs_of_pos hc_pos]
    calc _ = (2 * (c + k * β) * Real.cosh φ +
            (k * (1 + β ^ 2) + 2 * (β * c)) * Real.sinh φ + 2 * c) * (1 + Real.cosh φ) +
          k * Real.sinh φ * ((1 + β ^ 2) * Real.cosh φ + 2 * β * Real.sinh φ + (1 + β ^ 2)) +
          2 * k * β * Real.sinh φ * (c * |δ|) := by ring
      _ ≤ _ := add_le_add h12 h3
      _ = B₁ * c + B₀ := by dsimp only [B₁, B₀]; ring
      _ ≤ (B₁ + B₀) * c := by linarith
  have hden_ge : c ^ 2 * (δ ^ 2 * (Real.cosh φ - 1) ^ 2) ≤
      (1 + (c * δ) ^ 2) * (Real.cosh φ - 1) ^ 2 := by
    calc c ^ 2 * (δ ^ 2 * (Real.cosh φ - 1) ^ 2) = (c * δ) ^ 2 * (Real.cosh φ - 1) ^ 2 := by ring
      _ ≤ (1 + (c * δ) ^ 2) * (Real.cosh φ - 1) ^ 2 := by gcongr; linarith
  have hden_pos : 0 < c ^ 2 * (δ ^ 2 * (Real.cosh φ - 1) ^ 2) :=
    mul_pos (sq_pos_of_pos hc_pos) (mul_pos (sq_pos_of_ne_zero hδ) (pow_pos hch1 2))
  calc |singleBreather k φ ξ₀ c η₀ (x c) (t c) - periodicWave k φ ξ₀ (x c) (t c)|
      ≤ _ := hexp
    _ ≤ ((B₁ + B₀) * c) / (c ^ 2 * (δ ^ 2 * (Real.cosh φ - 1) ^ 2)) :=
        div_le_div₀ (by dsimp only [B₁, B₀]; positivity) hnum_le hden_pos hden_ge
    _ = K * c⁻¹ := by dsimp only [K]; field_simp [hc_pos.ne', hδ, hch1.ne']

/-! ### 2. 2-Soliton Solution and Classical Benjamin–Ono PDE -/

/-- Complexified Hirota `f(z, t)` for the 2-soliton Benjamin–Ono solution. -/
@[expose] noncomputable def twoSolitonFC (c₀ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (1 + I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t) * (1 + I * (c : ℂ) * twCoordC c η₀ z t) +
    ((4 * c * c₀ / (c - c₀) ^ 2 : ℝ) : ℂ)

theorem twoSolitonFC_def (c₀ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    twoSolitonFC c₀ ξ₀ c η₀ z t =
      (1 + I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t) * (1 + I * (c : ℂ) * twCoordC c η₀ z t) +
        ((4 * c * c₀ / (c - c₀) ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Real-axis Hirota `f(x, t)` for the 2-soliton Benjamin–Ono solution. -/
@[expose] noncomputable def twoSolitonF (c₀ ξ₀ c η₀ x t : ℝ) : ℂ :=
  twoSolitonFC c₀ ξ₀ c η₀ (x : ℂ) t

theorem twoSolitonF_def (c₀ ξ₀ c η₀ x t : ℝ) :
    twoSolitonF c₀ ξ₀ c η₀ x t = twoSolitonFC c₀ ξ₀ c η₀ (x : ℂ) t :=
  rfl

/-- Complexified Hirota `f'(z, t)` for the 2-soliton Benjamin–Ono solution. -/
@[expose] noncomputable def twoSolitonF'C (c₀ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (1 - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t) * (1 - I * (c : ℂ) * twCoordC c η₀ z t) +
    ((4 * c * c₀ / (c - c₀) ^ 2 : ℝ) : ℂ)

theorem twoSolitonF'C_def (c₀ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    twoSolitonF'C c₀ ξ₀ c η₀ z t =
      (1 - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t) * (1 - I * (c : ℂ) * twCoordC c η₀ z t) +
        ((4 * c * c₀ / (c - c₀) ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Real-axis Hirota `f'(x, t)` for the 2-soliton Benjamin–Ono solution. -/
@[expose] noncomputable def twoSolitonF' (c₀ ξ₀ c η₀ x t : ℝ) : ℂ :=
  twoSolitonF'C c₀ ξ₀ c η₀ (x : ℂ) t

theorem twoSolitonF'_def (c₀ ξ₀ c η₀ x t : ℝ) :
    twoSolitonF' c₀ ξ₀ c η₀ x t = twoSolitonF'C c₀ ξ₀ c η₀ (x : ℂ) t :=
  rfl

/-- The 2-soliton Benjamin–Ono wave `u(x, t) = Re(i ∂_x log(f'(x, t) / f(x, t)))`. -/
@[expose] noncomputable def twoSolitonWave (c₀ ξ₀ c η₀ x t : ℝ) : ℝ :=
  hirotaWave (twoSolitonF c₀ ξ₀ c η₀) (twoSolitonF' c₀ ξ₀ c η₀) x t

theorem twoSolitonWave_def (c₀ ξ₀ c η₀ x t : ℝ) :
    twoSolitonWave c₀ ξ₀ c η₀ x t =
      hirotaWave (twoSolitonF c₀ ξ₀ c η₀) (twoSolitonF' c₀ ξ₀ c η₀) x t :=
  rfl

/-- Schwarz reflection linking `twoSolitonFC` on the lower half-plane to `twoSolitonF'C` on the
upper half-plane. -/
theorem twoSolitonFC_eq_conj_twoSolitonF'C (c₀ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    twoSolitonFC c₀ ξ₀ c η₀ z t = conj (twoSolitonF'C c₀ ξ₀ c η₀ (conj z) t) := by
  rw [twoSolitonFC_def, twoSolitonF'C_def]
  have htw1 : conj (twCoordC c₀ ξ₀ (conj z) t) = twCoordC c₀ ξ₀ z t := by
    rw [twCoordC_def, twCoordC_def]; simp [map_sub, map_mul, Complex.conj_ofReal]
  have htw2 : conj (twCoordC c η₀ (conj z) t) = twCoordC c η₀ z t := by
    rw [twCoordC_def, twCoordC_def]; simp [map_sub, map_mul, Complex.conj_ofReal]
  simp only [map_add, map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I,
    htw1, htw2, neg_mul, sub_neg_eq_add]

/-- Conjugation symmetry `twoSolitonF' = conj twoSolitonF` on `ℝ × ℝ`. -/
theorem twoSolitonF'_eq_conj (c₀ ξ₀ c η₀ x t : ℝ) :
    twoSolitonF' c₀ ξ₀ c η₀ x t = starRingEnd ℂ (twoSolitonF c₀ ξ₀ c η₀ x t) := by
  have h := congrArg conj (twoSolitonFC_eq_conj_twoSolitonF'C c₀ ξ₀ c η₀ (x : ℂ) t)
  simp only [Complex.conj_ofReal, starRingEnd_self_apply] at h
  rw [twoSolitonF_def, twoSolitonF'_def, h]

/-- Algebraic lower bound for `‖(a₁ + I b₁)(a₂ + I b₂) + r‖` with `a₁, a₂, r > 0`. -/
theorem norm_mul_add_real_ge {a₁ a₂ r : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hr : 0 < r)
    (b₁ b₂ : ℝ) :
    a₁ * a₂ / 2 ≤ ‖((a₁ : ℂ) + I * (b₁ : ℂ)) * ((a₂ : ℂ) + I * (b₂ : ℂ)) + (r : ℂ)‖ := by
  let w : ℂ := ((a₁ : ℂ) + I * (b₁ : ℂ)) * ((a₂ : ℂ) + I * (b₂ : ℂ)) + (r : ℂ)
  have hw_re : w.re = a₁ * a₂ - b₁ * b₂ + r := by
    dsimp only [w]
    simp [mul_re, add_re]
  have hw_im : w.im = a₁ * b₂ + a₂ * b₁ := by
    dsimp only [w]
    simp [mul_im, add_im]
    ring
  have hsq : ‖w‖ ^ 2 = (a₁ * a₂ - b₁ * b₂ + r) ^ 2 + (a₁ * b₂ + a₂ * b₁) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]; ring
  have hprod_pos : 0 < a₁ * a₂ := mul_pos ha₁ ha₂
  have hsq_ge : (a₁ * a₂ / 2) ^ 2 ≤ ‖w‖ ^ 2 := by
    rcases le_or_gt (b₁ * b₂) (a₁ * a₂ / 2) with hle | hgt
    · have h1 : a₁ * a₂ / 2 ≤ a₁ * a₂ - b₁ * b₂ + r := by linarith
      have h2 : (a₁ * a₂ / 2) ^ 2 ≤ (a₁ * a₂ - b₁ * b₂ + r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      linarith [sq_nonneg (a₁ * b₂ + a₂ * b₁)]
    · have him : (a₁ * b₂ + a₂ * b₁) ^ 2 = (a₁ * b₂ - a₂ * b₁) ^ 2 + 4 * (a₁ * a₂) * (b₁ * b₂) :=
        by ring
      have h1 : 2 * (a₁ * a₂) ^ 2 ≤ 4 * (a₁ * a₂) * (b₁ * b₂) := by
        calc 2 * (a₁ * a₂) ^ 2 = 4 * (a₁ * a₂) * (a₁ * a₂ / 2) := by ring
          _ ≤ 4 * (a₁ * a₂) * (b₁ * b₂) := mul_le_mul_of_nonneg_left hgt.le (by positivity)
      have h2 : (a₁ * a₂ / 2) ^ 2 ≤ 2 * (a₁ * a₂) ^ 2 := by nlinarith
      linarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg (a₁ * a₂ - b₁ * b₂ + r)]
  nlinarith [norm_nonneg w]

private lemma twoSoliton_z1_z2_split (c₀ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    let a₁ : ℝ := 1 + c₀ * z.im
    let b₁ : ℝ := -c₀ * twCoord c₀ ξ₀ z.re t
    let a₂ : ℝ := 1 + c * z.im
    let b₂ : ℝ := -c * twCoord c η₀ z.re t
    1 - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t = (a₁ : ℂ) + I * (b₁ : ℂ) ∧
    1 - I * (c : ℂ) * twCoordC c η₀ z t = (a₂ : ℂ) + I * (b₂ : ℂ) := by
  refine ⟨?_, ?_⟩ <;>
  · rw [twCoordC_def, twCoord_def]
    apply Complex.ext <;> simp [mul_re, mul_im, sub_re, sub_im]

private lemma twoSolitonF'C_norm_ge {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    (1 + c₀ * z.im) * (1 + c * z.im) / 2 ≤ ‖twoSolitonF'C c₀ ξ₀ c η₀ z t‖ := by
  obtain ⟨h1, h2⟩ := twoSoliton_z1_z2_split c₀ ξ₀ c η₀ z t
  rw [twoSolitonF'C_def, h1, h2]
  have hr : 0 < 4 * c * c₀ / (c - c₀) ^ 2 :=
    div_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  exact norm_mul_add_real_ge (by nlinarith) (by nlinarith) hr _ _

/-- `twoSolitonF'C` has no zeros in the closed upper half-plane `0 ≤ Im z`. -/
theorem twoSolitonF'C_ne_zero_of_im_ge {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    twoSolitonF'C c₀ ξ₀ c η₀ z t ≠ 0 := by
  have hge := twoSolitonF'C_norm_ge (ξ₀ := ξ₀) (η₀ := η₀) hc₀ hc hne hz t
  have hpos : 0 < (1 + c₀ * z.im) * (1 + c * z.im) / 2 :=
    div_pos (mul_pos (by nlinarith) (by nlinarith)) zero_lt_two
  exact norm_pos_iff.mp (hpos.trans_le hge)

/-- `twoSolitonFC` has no zeros in the closed lower half-plane `Im z ≤ 0`. -/
theorem twoSolitonFC_ne_zero_of_im_le {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) {z : ℂ} (hz : z.im ≤ 0) (t : ℝ) :
    twoSolitonFC c₀ ξ₀ c η₀ z t ≠ 0 := by
  rw [twoSolitonFC_eq_conj_twoSolitonF'C]
  have hz' : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
  exact star_ne_zero.mpr (twoSolitonF'C_ne_zero_of_im_ge hc₀ hc hne hz' t)

theorem twoSolitonF_ne_zero {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) (x t : ℝ) :
    twoSolitonF c₀ ξ₀ c η₀ x t ≠ 0 :=
  twoSolitonFC_ne_zero_of_im_le hc₀ hc hne (by simp) t

theorem twoSolitonF'_ne_zero {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) (x t : ℝ) :
    twoSolitonF' c₀ ξ₀ c η₀ x t ≠ 0 :=
  twoSolitonF'C_ne_zero_of_im_ge hc₀ hc hne (by simp) t

private noncomputable def twoSolGen (c₀ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (1 + (σ : ℂ) * I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t) *
    (1 + (σ : ℂ) * I * (c : ℂ) * twCoordC c η₀ z t) +
    ((4 * c * c₀ / (c - c₀) ^ 2 : ℝ) : ℂ)

private noncomputable def twoSolGenDz (c₀ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (σ : ℂ) * I * (c₀ : ℂ) * (1 + (σ : ℂ) * I * (c : ℂ) * twCoordC c η₀ z t) +
    (σ : ℂ) * I * (c : ℂ) * (1 + (σ : ℂ) * I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t)

private noncomputable def twoSolGenDt (c₀ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  -(σ : ℂ) * I * (c₀ : ℂ) ^ 2 * (1 + (σ : ℂ) * I * (c : ℂ) * twCoordC c η₀ z t) -
    (σ : ℂ) * I * (c : ℂ) ^ 2 * (1 + (σ : ℂ) * I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t)

private noncomputable def twoSolGenDzz (c₀ c σ : ℝ) : ℂ :=
  2 * ((σ : ℂ) * I) ^ 2 * (c₀ : ℂ) * (c : ℂ)

private noncomputable def twoSolGenDzt (c₀ c σ : ℝ) : ℂ :=
  -((σ : ℂ) * I) ^ 2 * (c₀ : ℂ) * (c : ℂ) * ((c₀ : ℂ) + (c : ℂ))

private lemma twoSolGen_one (c₀ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    twoSolGen c₀ ξ₀ c η₀ 1 z t = twoSolitonFC c₀ ξ₀ c η₀ z t := by
  simp only [twoSolGen, twoSolitonFC_def, Complex.ofReal_one, one_mul]

private lemma twoSolGen_neg_one (c₀ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    twoSolGen c₀ ξ₀ c η₀ (-1) z t = twoSolitonF'C c₀ ξ₀ c η₀ z t := by
  simp only [twoSolGen, twoSolitonF'C_def, Complex.ofReal_neg, Complex.ofReal_one]
  ring_nf

private lemma hasDerivAt_twoSolGen_z (c₀ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ twoSolGen c₀ ξ₀ c η₀ σ w t)
      (twoSolGenDz c₀ ξ₀ c η₀ σ z t) z := by
  have h1 := ((hasDerivAt_twCoordC_z c₀ ξ₀ z t).const_mul
    ((σ : ℂ) * I * (c₀ : ℂ))).const_add 1
  have h2 := ((hasDerivAt_twCoordC_z c η₀ z t).const_mul
    ((σ : ℂ) * I * (c : ℂ))).const_add 1
  refine ((h1.mul h2).add_const ((4 * c * c₀ / (c - c₀) ^ 2 : ℝ) : ℂ)).congr_deriv ?_
  dsimp only [twoSolGenDz]
  ring

private lemma hasDerivAt_twoSolGen_t (c₀ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ twoSolGen c₀ ξ₀ c η₀ σ z τ)
      (twoSolGenDt c₀ ξ₀ c η₀ σ z t) t := by
  have h1 := ((hasDerivAt_twCoordC_t c₀ ξ₀ z t).const_mul
    ((σ : ℂ) * I * (c₀ : ℂ))).const_add 1
  have h2 := ((hasDerivAt_twCoordC_t c η₀ z t).const_mul
    ((σ : ℂ) * I * (c : ℂ))).const_add 1
  refine ((h1.mul h2).add_const ((4 * c * c₀ / (c - c₀) ^ 2 : ℝ) : ℂ)).congr_deriv ?_
  dsimp only [twoSolGenDt]
  ring

private lemma hasDerivAt_twoSolGenDz_z (c₀ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ twoSolGenDz c₀ ξ₀ c η₀ σ w t)
      (twoSolGenDzz c₀ c σ) z := by
  have h1 := ((hasDerivAt_twCoordC_z c η₀ z t).const_mul
    ((σ : ℂ) * I * (c : ℂ))).const_add 1 |>.const_mul ((σ : ℂ) * I * (c₀ : ℂ))
  have h2 := ((hasDerivAt_twCoordC_z c₀ ξ₀ z t).const_mul
    ((σ : ℂ) * I * (c₀ : ℂ))).const_add 1 |>.const_mul ((σ : ℂ) * I * (c : ℂ))
  refine (h1.add h2).congr_deriv ?_
  dsimp only [twoSolGenDzz]
  ring

private lemma hasDerivAt_twoSolGenDz_t (c₀ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ twoSolGenDz c₀ ξ₀ c η₀ σ z τ)
      (twoSolGenDzt c₀ c σ) t := by
  have h1 := ((hasDerivAt_twCoordC_t c η₀ z t).const_mul
    ((σ : ℂ) * I * (c : ℂ))).const_add 1 |>.const_mul ((σ : ℂ) * I * (c₀ : ℂ))
  have h2 := ((hasDerivAt_twCoordC_t c₀ ξ₀ z t).const_mul
    ((σ : ℂ) * I * (c₀ : ℂ))).const_add 1 |>.const_mul ((σ : ℂ) * I * (c : ℂ))
  refine (h1.add h2).congr_deriv ?_
  dsimp only [twoSolGenDzt]
  ring

private lemma hasDerivAt_twoSolGenDt_x (c₀ ξ₀ c η₀ σ x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ twoSolGenDt c₀ ξ₀ c η₀ σ (y : ℂ) t)
      (twoSolGenDzt c₀ c σ) x := by
  have h1 := ((hasDerivAt_twCoordC_x c η₀ x t).const_mul
    ((σ : ℂ) * I * (c : ℂ))).const_add 1 |>.const_mul (-(σ : ℂ) * I * (c₀ : ℂ) ^ 2)
  have h2 := ((hasDerivAt_twCoordC_x c₀ ξ₀ x t).const_mul
    ((σ : ℂ) * I * (c₀ : ℂ))).const_add 1 |>.const_mul ((σ : ℂ) * I * (c : ℂ) ^ 2)
  refine (h1.sub h2).congr_deriv ?_
  dsimp only [twoSolGenDzt]
  ring

/-- Real-valuedness and logarithmic-derivative formula for `hirotaWaveC` applied to
`(twoSolitonF, twoSolitonF')`. -/
theorem twoSoliton_hirotaWaveC_eq_real {c₀ ξ₀ c η₀ x t : ℝ}
    (hf0 : twoSolitonF c₀ ξ₀ c η₀ x t ≠ 0) :
    hirotaWaveC (twoSolitonF c₀ ξ₀ c η₀) (twoSolitonF' c₀ ξ₀ c η₀) x t =
      (2 * (deriv (fun y ↦ twoSolitonF c₀ ξ₀ c η₀ y t) x /
        twoSolitonF c₀ ξ₀ c η₀ x t).im : ℝ) := by
  have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ twoSolitonF c₀ ξ₀ c η₀ y t) x := by
    have hfun : (fun y : ℝ ↦ twoSolitonF c₀ ξ₀ c η₀ y t) =
        fun y : ℝ ↦ twoSolGen c₀ ξ₀ c η₀ 1 (y : ℂ) t := by
      ext y; rw [twoSolitonF_def, twoSolGen_one]
    rw [hfun]
    exact ((hasDerivAt_twoSolGen_z c₀ ξ₀ c η₀ 1 (x : ℂ) t).comp_ofReal).differentiableAt
  have h := hirotaWaveC_eq_of_conj_factor (c := fun _ ↦ (1 : ℂ)) (k := 0) hdiff hf0 one_ne_zero
    (fun y ↦ by simpa using twoSolitonF'_eq_conj c₀ ξ₀ c η₀ y t)
  simpa using h

theorem twoSoliton_hirotaWaveC_im_eq_zero {c₀ ξ₀ c η₀ x t : ℝ}
    (hf0 : twoSolitonF c₀ ξ₀ c η₀ x t ≠ 0) :
    (hirotaWaveC (twoSolitonF c₀ ξ₀ c η₀) (twoSolitonF' c₀ ξ₀ c η₀) x t).im = 0 := by
  rw [twoSoliton_hirotaWaveC_eq_real hf0, ofReal_im]

private lemma one_add_le_inv_mul {a M y : ℝ} (ha : 0 < a) (h1 : 1 ≤ M) (haM : a⁻¹ ≤ M)
    (hy : 0 ≤ y) : 1 + y ≤ M * (1 + a * y) := by
  have h2 : 1 ≤ M * a :=
    (inv_mul_cancel₀ ha.ne').symm.trans_le (mul_le_mul_of_nonneg_right haM ha.le)
  nlinarith

private lemma twoSoliton_logDeriv_norm_le {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    let r : ℝ := 4 * c * c₀ / (c - c₀) ^ 2
    let M : ℝ := max 1 (max c₀⁻¹ c⁻¹)
    let K₁ : ℝ := max (2 * (c₀ + c) * M) (4 * (c₀ + c) * r * M)
    ‖twoSolGenDz c₀ ξ₀ c η₀ (-1) z t / twoSolitonF'C c₀ ξ₀ c η₀ z t‖ ≤ K₁ / (1 + z.im) := by
  intro r M K₁
  let z₁ : ℂ := 1 - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t
  let z₂ : ℂ := 1 - I * (c : ℂ) * twCoordC c η₀ z t
  have hr_pos : 0 < r := div_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  have hz_split := twoSoliton_z1_z2_split c₀ ξ₀ c η₀ z t
  have hz₁_ge : 1 + c₀ * z.im ≤ ‖z₁‖ := by
    have h1 := Complex.abs_re_le_norm z₁
    have hre : z₁.re = 1 + c₀ * z.im := by dsimp only [z₁]; rw [hz_split.1]; simp [add_re, mul_re]
    rwa [hre, abs_of_pos (by nlinarith)] at h1
  have hz₂_ge : 1 + c * z.im ≤ ‖z₂‖ := by
    have h1 := Complex.abs_re_le_norm z₂
    have hre : z₂.re = 1 + c * z.im := by dsimp only [z₂]; rw [hz_split.2]; simp [add_re, mul_re]
    rwa [hre, abs_of_pos (by nlinarith)] at h1
  have hz₁_1 : 1 ≤ ‖z₁‖ := by linarith [mul_nonneg hc₀.le hz]
  have hz₂_1 : 1 ≤ ‖z₂‖ := by linarith [mul_nonneg hc.le hz]
  have hlin_c0 : 1 + z.im ≤ M * (1 + c₀ * z.im) :=
    one_add_le_inv_mul hc₀ (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) hz
  have hlin_c : 1 + z.im ≤ M * (1 + c * z.im) :=
    one_add_le_inv_mul hc (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)) hz
  have hDz_eq : twoSolGenDz c₀ ξ₀ c η₀ (-1) z t = -I * ((c₀ : ℂ) * z₂ + (c : ℂ) * z₁) := by
    dsimp only [twoSolGenDz, z₁, z₂]; simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring
  have hDz_le : ‖twoSolGenDz c₀ ξ₀ c η₀ (-1) z t‖ ≤ c₀ * ‖z₂‖ + c * ‖z₁‖ := by
    rw [hDz_eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀.le,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le])
  rw [norm_div]
  rcases le_or_gt (2 * r) (‖z₁‖ * ‖z₂‖) with hbig | hsmall
  · have hF_ge : (1 / 2 : ℝ) * (‖z₁‖ * ‖z₂‖) ≤ ‖twoSolitonF'C c₀ ξ₀ c η₀ z t‖ := by
      rw [twoSolitonF'C_def]
      have htri := norm_sub_norm_le (z₁ * z₂) (-(r : ℂ))
      rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_mul]
        at htri
      linarith
    calc ‖twoSolGenDz c₀ ξ₀ c η₀ (-1) z t‖ / ‖twoSolitonF'C c₀ ξ₀ c η₀ z t‖
        ≤ (c₀ * ‖z₂‖ + c * ‖z₁‖) / ((1 / 2 : ℝ) * (‖z₁‖ * ‖z₂‖)) :=
          div_le_div₀ (by positivity) hDz_le (by positivity) hF_ge
      _ = 2 * c₀ / ‖z₁‖ + 2 * c / ‖z₂‖ := by
          field_simp [(by linarith : ‖z₁‖ ≠ 0), (by linarith : ‖z₂‖ ≠ 0)]
      _ ≤ 2 * c₀ / (1 + c₀ * z.im) + 2 * c / (1 + c * z.im) :=
          add_le_add (div_le_div_of_nonneg_left (by positivity) (by nlinarith) hz₁_ge)
            (div_le_div_of_nonneg_left (by positivity) (by nlinarith) hz₂_ge)
      _ ≤ 2 * c₀ * M / (1 + z.im) + 2 * c * M / (1 + z.im) := by
          refine add_le_add ?_ ?_ <;> rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
          · nlinarith [hlin_c0]
          · nlinarith [hlin_c]
      _ ≤ K₁ / (1 + z.im) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right
            ((by ring : 2 * c₀ * M + 2 * c * M = 2 * (c₀ + c) * M) ▸ le_max_left _ _) (by linarith)
  · have hz₁_le : ‖z₁‖ ≤ 2 * r := (le_mul_of_one_le_right (norm_nonneg _) hz₂_1).trans hsmall.le
    have hz₂_le : ‖z₂‖ ≤ 2 * r := (le_mul_of_one_le_left (norm_nonneg _) hz₁_1).trans hsmall.le
    have hDz_bd : ‖twoSolGenDz c₀ ξ₀ c η₀ (-1) z t‖ ≤ 2 * (c₀ + c) * r := by nlinarith
    have hF_ge : (1 + c₀ * z.im) / 2 ≤ ‖twoSolitonF'C c₀ ξ₀ c η₀ z t‖ := by
      have h1 := twoSolitonF'C_norm_ge (ξ₀ := ξ₀) (η₀ := η₀) hc₀ hc hne hz t
      have h2 : 1 + c₀ * z.im ≤ (1 + c₀ * z.im) * (1 + c * z.im) :=
        le_mul_of_one_le_right (by nlinarith) (by linarith [mul_nonneg hc.le hz])
      linarith
    calc ‖twoSolGenDz c₀ ξ₀ c η₀ (-1) z t‖ / ‖twoSolitonF'C c₀ ξ₀ c η₀ z t‖
        ≤ (2 * (c₀ + c) * r) / ((1 + c₀ * z.im) / 2) :=
          div_le_div₀ (by positivity) hDz_bd (by nlinarith) hF_ge
      _ = 4 * (c₀ + c) * r / (1 + c₀ * z.im) := by rw [div_div_eq_mul_div]; ring
      _ ≤ 4 * (c₀ + c) * r * M / (1 + z.im) := by
          rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hlin_c0 (by positivity : 0 ≤ 4 * (c₀ + c) * r)]
      _ ≤ K₁ / (1 + z.im) := div_le_div_of_nonneg_right (le_max_right _ _) (by linarith)

private lemma twoSolitonF_logDeriv_eq_conj (c₀ ξ₀ c η₀ x t : ℝ) :
    deriv (fun y ↦ twoSolitonF c₀ ξ₀ c η₀ y t) x / twoSolitonF c₀ ξ₀ c η₀ x t =
      conj (twoSolGenDz c₀ ξ₀ c η₀ (-1) (x : ℂ) t / twoSolitonF'C c₀ ξ₀ c η₀ (x : ℂ) t) := by
  have hf'_dx : HasDerivAt (fun y : ℝ ↦ twoSolitonF' c₀ ξ₀ c η₀ y t)
      (twoSolGenDz c₀ ξ₀ c η₀ (-1) (x : ℂ) t) x := by
    rw [show (fun y : ℝ ↦ twoSolitonF' c₀ ξ₀ c η₀ y t) =
        fun y : ℝ ↦ twoSolGen c₀ ξ₀ c η₀ (-1) (y : ℂ) t from
      funext fun y ↦ (twoSolGen_neg_one c₀ ξ₀ c η₀ (y : ℂ) t).symm]
    exact (hasDerivAt_twoSolGen_z c₀ ξ₀ c η₀ (-1) (x : ℂ) t).comp_ofReal
  have hrel : (fun y : ℝ ↦ twoSolitonF c₀ ξ₀ c η₀ y t) =
      Complex.conjCLE.toContinuousLinearMap ∘ (fun y : ℝ ↦ twoSolitonF' c₀ ξ₀ c η₀ y t) := by
    ext y; simp [twoSolitonF'_eq_conj]
  have hd : deriv (fun y ↦ twoSolitonF c₀ ξ₀ c η₀ y t) x =
      conj (twoSolGenDz c₀ ξ₀ c η₀ (-1) (x : ℂ) t) := by
    rw [hrel, (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf'_dx).deriv]
    rfl
  have hfx : twoSolitonF c₀ ξ₀ c η₀ x t = conj (twoSolitonF'C c₀ ξ₀ c η₀ (x : ℂ) t) := by
    rw [← twoSolitonF'_def, twoSolitonF'_eq_conj, starRingEnd_self_apply]
  rw [hd, hfx, map_div₀]

/-- Global uniform boundedness of `twoSolitonWave` on `ℝ × ℝ`. -/
theorem twoSolitonWave_bounded {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) :
    ∃ B : ℝ, ∀ x t : ℝ, |twoSolitonWave c₀ ξ₀ c η₀ x t| ≤ B := by
  let r : ℝ := 4 * c * c₀ / (c - c₀) ^ 2
  let M : ℝ := max 1 (max c₀⁻¹ c⁻¹)
  let K₁ : ℝ := max (2 * (c₀ + c) * M) (4 * (c₀ + c) * r * M)
  refine ⟨2 * K₁, fun x t ↦ ?_⟩
  have hlog : twoSolitonWave c₀ ξ₀ c η₀ x t =
      -2 * (twoSolGenDz c₀ ξ₀ c η₀ (-1) (x : ℂ) t / twoSolitonF'C c₀ ξ₀ c η₀ (x : ℂ) t).im := by
    rw [twoSolitonWave_def, hirotaWave_def,
      twoSoliton_hirotaWaveC_eq_real (twoSolitonF_ne_zero hc₀ hc hne x t), ofReal_re,
      twoSolitonF_logDeriv_eq_conj, Complex.conj_im]; ring
  have hbd := twoSoliton_logDeriv_norm_le (ξ₀ := ξ₀) (η₀ := η₀) hc₀ hc hne
    (z := (x : ℂ)) (by simp) t
  simp only [Complex.ofReal_im, add_zero, div_one] at hbd
  have him := (Complex.abs_im_le_norm _).trans hbd
  rw [hlog, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Exact Hirota bilinear identity `IsHirotaBilinear` for `(twoSolitonF, twoSolitonF')`. -/
theorem twoSolitonF_isHirotaBilinear {c₀ ξ₀ c η₀ : ℝ} (hne : c ≠ c₀) :
    IsHirotaBilinear (twoSolitonF c₀ ξ₀ c η₀) (twoSolitonF' c₀ ξ₀ c η₀) := by
  have hdt : ∀ σ x t, HasDerivAt (fun τ ↦ twoSolGen c₀ ξ₀ c η₀ σ (x : ℂ) τ)
      (twoSolGenDt c₀ ξ₀ c η₀ σ (x : ℂ) t) t :=
    fun σ x t ↦ hasDerivAt_twoSolGen_t c₀ ξ₀ c η₀ σ (x : ℂ) t
  have hdx : ∀ σ (x t : ℝ), HasDerivAt (fun y : ℝ ↦ twoSolGen c₀ ξ₀ c η₀ σ (y : ℂ) t)
      (twoSolGenDz c₀ ξ₀ c η₀ σ (x : ℂ) t) x :=
    fun σ x t ↦ (hasDerivAt_twoSolGen_z c₀ ξ₀ c η₀ σ (x : ℂ) t).comp_ofReal
  have hdxx : ∀ σ (x t : ℝ),
      HasDerivAt (deriv (fun y : ℝ ↦ twoSolGen c₀ ξ₀ c η₀ σ (y : ℂ) t))
        (twoSolGenDzz c₀ c σ) x := fun σ x t ↦ by
    rw [show deriv (fun y : ℝ ↦ twoSolGen c₀ ξ₀ c η₀ σ (y : ℂ) t) =
        fun y : ℝ ↦ twoSolGenDz c₀ ξ₀ c η₀ σ (y : ℂ) t from funext fun y ↦ (hdx σ y t).deriv]
    exact (hasDerivAt_twoSolGenDz_z c₀ ξ₀ c η₀ σ (x : ℂ) t).comp_ofReal
  have hf_eq : ∀ x t, twoSolitonF c₀ ξ₀ c η₀ x t = twoSolGen c₀ ξ₀ c η₀ 1 (x : ℂ) t :=
    fun x t ↦ (twoSolGen_one c₀ ξ₀ c η₀ (x : ℂ) t).symm
  have hf'_eq : ∀ x t, twoSolitonF' c₀ ξ₀ c η₀ x t = twoSolGen c₀ ξ₀ c η₀ (-1) (x : ℂ) t :=
    fun x t ↦ (twoSolGen_neg_one c₀ ξ₀ c η₀ (x : ℂ) t).symm
  rw [isHirotaBilinear_def]
  refine ⟨fun x t ↦ by simp_rw [hf_eq]; exact (hdt 1 x t).differentiableAt,
    fun x t ↦ by simp_rw [hf'_eq]; exact (hdt (-1) x t).differentiableAt,
    fun x t ↦ by simp_rw [hf_eq]; exact (hdx 1 x t).differentiableAt,
    fun x t ↦ by simp_rw [hf'_eq]; exact (hdx (-1) x t).differentiableAt,
    fun x t ↦ by simp_rw [hf_eq]; exact (hdxx 1 x t).differentiableAt,
    fun x t ↦ by simp_rw [hf'_eq]; exact (hdxx (-1) x t).differentiableAt, ?_⟩
  intro x t
  simp_rw [hf_eq, hf'_eq, (hdt _ x t).deriv, (hdx _ x t).deriv, (hdxx _ x t).deriv]
  simp only [twoSolGen, twoSolGenDt, twoSolGenDz, twoSolGenDzz,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul]
  have hc_ne : (c : ℂ) - (c₀ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  rw [← sub_eq_zero]; push_cast; field_simp [hc_ne]; ring_nf

/-- Every 2-soliton wave `twoSolitonWave c₀ ξ₀ c η₀` with `0 < c₀`, `0 < c`, and `c ≠ c₀` is a
classical real solution of the Benjamin–Ono equation. -/
theorem twoSolitonWave_isBOSolution {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) :
    IsBOSolution (twoSolitonWave c₀ ξ₀ c η₀) := by
  rw [show twoSolitonWave c₀ ξ₀ c η₀ =
      hirotaWave (twoSolitonF c₀ ξ₀ c η₀) (twoSolitonF' c₀ ξ₀ c η₀) from rfl]
  let F : ℝ → ℂ → ℂ := fun t z ↦ twoSolitonF'C c₀ ξ₀ c η₀ z t
  let F₁ : ℝ → ℂ → ℂ := fun t z ↦ twoSolGenDz c₀ ξ₀ c η₀ (-1) z t
  let F₂ : ℂ := twoSolGenDzz c₀ c (-1)
  let gC : ℝ → ℂ → ℂ := fun t z ↦ F₁ t z / F t z
  let G₁ : ℝ → ℂ → ℂ := fun t z ↦ F₂ / F t z - gC t z ^ 2
  let G₂ : ℝ → ℂ → ℂ := fun t z ↦ -3 * (F₂ / F t z) * gC t z + 2 * gC t z ^ 3
  let hC : ℝ → ℂ → ℂ := fun t z ↦ conj (gC t (conj z))
  let H₁ : ℝ → ℂ → ℂ := fun t z ↦ conj (G₁ t (conj z))
  let H₂ : ℝ → ℂ → ℂ := fun t z ↦ conj (G₂ t (conj z))
  have hF_ne : ∀ t z, 0 ≤ z.im → F t z ≠ 0 :=
    fun t z hz ↦ twoSolitonF'C_ne_zero_of_im_ge hc₀ hc hne hz t
  have hF_z : ∀ t z, HasDerivAt (F t) (F₁ t z) z := fun t z ↦ by
    rw [show F t = fun w ↦ twoSolGen c₀ ξ₀ c η₀ (-1) w t from
      funext fun w ↦ (twoSolGen_neg_one c₀ ξ₀ c η₀ w t).symm]
    exact hasDerivAt_twoSolGen_z c₀ ξ₀ c η₀ (-1) z t
  have hF₁_z : ∀ t z, HasDerivAt (F₁ t) F₂ z :=
    fun t z ↦ hasDerivAt_twoSolGenDz_z c₀ ξ₀ c η₀ (-1) z t
  have hgC_holo : ∀ t z, 0 ≤ z.im → HasDerivAt (gC t) (G₁ t z) z := fun t z hz ↦ by
    have hne' := hF_ne t z hz
    convert (hF₁_z t z).div (hF_z t z) hne' using 1; dsimp only [G₁, gC]; field_simp [hne']
  have hG₁_holo : ∀ t z, 0 ≤ z.im → HasDerivAt (G₁ t) (G₂ t z) z := fun t z hz ↦ by
    have hne' := hF_ne t z hz
    convert ((hasDerivAt_const z F₂).div (hF_z t z) hne').sub ((hgC_holo t z hz).pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    dsimp only [G₂, G₁, gC]; field_simp [hne']; ring
  have hG₂_holo : ∀ t z, 0 ≤ z.im → DifferentiableAt ℂ (G₂ t) z := fun t z hz ↦
    ((((differentiableAt_const F₂).div (hF_z t z).differentiableAt (hF_ne t z hz)).const_mul
      (-3)).mul (hgC_holo t z hz).differentiableAt).add
      (((hgC_holo t z hz).differentiableAt.pow 3).const_mul 2)
  have hhC_holo : ∀ t z, z.im ≤ 0 → HasDerivAt (hC t) (H₁ t z) z := fun t z hz ↦ by
    simpa [hC, H₁, Function.comp_def] using
      (hgC_holo t (conj z) (by rw [Complex.conj_im]; linarith)).conj_conj
  have hH₁_holo : ∀ t z, z.im ≤ 0 → HasDerivAt (H₁ t) (H₂ t z) z := fun t z hz ↦ by
    simpa [Function.comp_def] using
      (hG₁_holo t (conj z) (by rw [Complex.conj_im]; linarith)).conj_conj
  have hH₂_holo : ∀ t z, z.im ≤ 0 → DifferentiableAt ℂ (H₂ t) z := fun t z hz ↦ by
    simpa [H₂, Function.comp_def] using (hG₂_holo t (conj z)
      (by rw [Complex.conj_im]; linarith)).hasDerivAt.conj_conj.differentiableAt
  have hg_fun : ∀ t : ℝ, (fun y : ℝ ↦ deriv (fun z ↦ twoSolitonF' c₀ ξ₀ c η₀ z t) y /
        twoSolitonF' c₀ ξ₀ c η₀ y t) = fun y : ℝ ↦ gC t (y : ℂ) := fun t ↦ by
    have hF'y : (fun z : ℝ ↦ twoSolitonF' c₀ ξ₀ c η₀ z t) = fun y : ℝ ↦ F t (y : ℂ) :=
      funext fun y ↦ twoSolitonF'_def c₀ ξ₀ c η₀ y t
    ext y; rw [hF'y, ((hF_z t (y : ℂ)).comp_ofReal).deriv]; simp only [gC, F, twoSolitonF'_def]
  have hh_fun : ∀ t : ℝ, (fun y : ℝ ↦ deriv (fun z ↦ twoSolitonF c₀ ξ₀ c η₀ z t) y /
        twoSolitonF c₀ ξ₀ c η₀ y t) = fun y : ℝ ↦ hC t (y : ℂ) := fun t ↦ by
    ext y; rw [twoSolitonF_logDeriv_eq_conj]; dsimp only [hC]; rw [Complex.conj_ofReal]
  have hg1_d : ∀ x t : ℝ, HasDerivAt (fun y : ℝ ↦ gC t (y : ℂ)) (G₁ t (x : ℂ)) x :=
    fun x t ↦ (hgC_holo t (x : ℂ) (by simp)).comp_ofReal
  have hh1_d : ∀ x t : ℝ, HasDerivAt (fun y : ℝ ↦ hC t (y : ℂ)) (H₁ t (x : ℂ)) x :=
    fun x t ↦ (hhC_holo t (x : ℂ) (by simp)).comp_ofReal
  have hg2_d : ∀ x t : ℝ, HasDerivAt (deriv (fun y : ℝ ↦ gC t (y : ℂ))) (G₂ t (x : ℂ)) x :=
    fun x t ↦ by
      rw [show deriv (fun y : ℝ ↦ gC t (y : ℂ)) = fun y : ℝ ↦ G₁ t (y : ℂ) from
        funext fun y ↦ (hg1_d y t).deriv]
      exact (hG₁_holo t (x : ℂ) (by simp)).comp_ofReal
  have hh2_d : ∀ x t : ℝ, HasDerivAt (deriv (fun y : ℝ ↦ hC t (y : ℂ))) (H₂ t (x : ℂ)) x :=
    fun x t ↦ by
      rw [show deriv (fun y : ℝ ↦ hC t (y : ℂ)) = fun y : ℝ ↦ H₁ t (y : ℂ) from
        funext fun y ↦ (hh1_d y t).deriv]
      exact (hH₁_holo t (x : ℂ) (by simp)).comp_ofReal
  let r : ℝ := 4 * c * c₀ / (c - c₀) ^ 2
  let M : ℝ := max 1 (max c₀⁻¹ c⁻¹)
  let K₁ : ℝ := max (2 * (c₀ + c) * M) (4 * (c₀ + c) * r * M)
  let K₂ : ℝ := 4 * c₀ * c * M
  let C : ℝ := 3 * K₂ * K₁ + 2 * K₁ ^ 3
  have hr_pos : 0 < r := div_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hC_nn : 0 ≤ C := by positivity
  have hG₂_decay : ∀ t u y : ℝ, 0 ≤ y → ‖G₂ t ((u : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + y) := by
    intro t u y hy
    let z : ℂ := (u : ℂ) + (y : ℂ) * I
    have hzim : z.im = y := by simp [z]
    have hg_le : ‖gC t z‖ ≤ K₁ / (1 + y) := by
      simpa only [gC, F, F₁, hzim] using
        twoSoliton_logDeriv_norm_le (ξ₀ := ξ₀) (η₀ := η₀) hc₀ hc hne (z := z) (hzim ▸ hy) t
    have hg_c : ‖gC t z‖ ≤ K₁ := hg_le.trans (div_le_self hK₁_nn (by linarith))
    have hF2_n : ‖F₂‖ = 2 * c₀ * c := by
      dsimp only [F₂, twoSolGenDzz]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_one, Complex.norm_I,
        mul_one, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hc₀.le, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have hF_ge : (1 + c₀ * y) / 2 ≤ ‖F t z‖ := by
      have h1 := twoSolitonF'C_norm_ge (ξ₀ := ξ₀) (η₀ := η₀) hc₀ hc hne (z := z) (hzim ▸ hy) t
      rw [hzim] at h1
      have h2 : 1 + c₀ * y ≤ (1 + c₀ * y) * (1 + c * y) :=
        le_mul_of_one_le_right (by nlinarith) (by linarith [mul_nonneg hc.le hy])
      linarith
    have hlin : 1 + y ≤ M * (1 + c₀ * y) :=
      one_add_le_inv_mul hc₀ (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) hy
    have hF2F : ‖F₂ / F t z‖ ≤ K₂ / (1 + y) := by
      rw [norm_div, hF2_n]
      calc 2 * c₀ * c / ‖F t z‖ ≤ 2 * c₀ * c / ((1 + c₀ * y) / 2) :=
            div_le_div₀ (by positivity) le_rfl (by nlinarith) hF_ge
        _ = 4 * c₀ * c / (1 + c₀ * y) := by rw [div_div_eq_mul_div]; ring
        _ ≤ K₂ / (1 + y) := by
            dsimp only [K₂]; rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
            nlinarith [mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 4 * c₀ * c)]
    have htri : ‖G₂ t z‖ ≤ 3 * ‖F₂ / F t z‖ * ‖gC t z‖ + 2 * ‖gC t z‖ ^ 3 := by
      dsimp only [G₂]; refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat, norm_pow]
    have ht1 : 3 * ‖F₂ / F t z‖ * ‖gC t z‖ ≤ 3 * K₂ * K₁ / (1 + y) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hF2F (by positivity)) hg_c (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have ht2 : 2 * ‖gC t z‖ ^ 3 ≤ 2 * K₁ ^ 3 / (1 + y) := by
      calc 2 * ‖gC t z‖ ^ 3 = 2 * ‖gC t z‖ ^ 2 * ‖gC t z‖ := by ring
        _ ≤ 2 * K₁ ^ 2 * (K₁ / (1 + y)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg_c 2)
              (by norm_num)) hg_le (norm_nonneg _) (by positivity)
        _ = 2 * K₁ ^ 3 / (1 + y) := by ring
    exact (htri.trans (add_le_add ht1 ht2)).trans_eq (by dsimp only [C]; ring)
  have hH₂_decay : ∀ t u y : ℝ, 0 ≤ y → ‖H₂ t ((u : ℂ) - (y : ℂ) * I)‖ ≤ C / (1 + y) :=
    fun t u y hy ↦ by
      dsimp only [H₂]
      rw [show conj ((u : ℂ) - (y : ℂ) * I) = (u : ℂ) + (y : ℂ) * I by
        simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I], Complex.norm_conj]
      exact hG₂_decay t u y hy
  have hu_dt : ∀ x t : ℝ, HasDerivAt
      (fun τ ↦ hirotaWaveC (twoSolitonF c₀ ξ₀ c η₀) (twoSolitonF' c₀ ξ₀ c η₀) x τ)
      (I * deriv (fun y ↦ deriv (fun τ ↦ twoSolitonF' c₀ ξ₀ c η₀ y τ) t /
          twoSolitonF' c₀ ξ₀ c η₀ y t -
        deriv (fun τ ↦ twoSolitonF c₀ ξ₀ c η₀ y τ) t / twoSolitonF c₀ ξ₀ c η₀ y t) x) t :=
    fun x t ↦ by
      have hf0 := twoSolitonF_ne_zero (ξ₀ := ξ₀) (η₀ := η₀) hc₀ hc hne x t
      have hf'0 := twoSolitonF'_ne_zero (ξ₀ := ξ₀) (η₀ := η₀) hc₀ hc hne x t
      have hf_dx : ∀ y τ : ℝ, HasDerivAt (fun w : ℝ ↦ twoSolitonF c₀ ξ₀ c η₀ w τ)
          (twoSolGenDz c₀ ξ₀ c η₀ 1 (y : ℂ) τ) y := fun y τ ↦ by
        simpa only [twoSolitonF_def, twoSolGen_one] using
          (hasDerivAt_twoSolGen_z c₀ ξ₀ c η₀ 1 (y : ℂ) τ).comp_ofReal
      have hf'_dx : ∀ y τ : ℝ, HasDerivAt (fun w : ℝ ↦ twoSolitonF' c₀ ξ₀ c η₀ w τ)
          (F₁ τ (y : ℂ)) y := fun y τ ↦ (hF_z τ (y : ℂ)).comp_ofReal
      have hf_dt : ∀ y τ : ℝ, HasDerivAt (fun s : ℝ ↦ twoSolitonF c₀ ξ₀ c η₀ y s)
          (twoSolGenDt c₀ ξ₀ c η₀ 1 (y : ℂ) τ) τ := fun y τ ↦ by
        simpa only [twoSolitonF_def, twoSolGen_one] using
          hasDerivAt_twoSolGen_t c₀ ξ₀ c η₀ 1 (y : ℂ) τ
      have hf'_dt : ∀ y τ : ℝ, HasDerivAt (fun s : ℝ ↦ twoSolitonF' c₀ ξ₀ c η₀ y s)
          (twoSolGenDt c₀ ξ₀ c η₀ (-1) (y : ℂ) τ) τ := fun y τ ↦ by
        simpa only [twoSolitonF'_def, twoSolGen_neg_one] using
          hasDerivAt_twoSolGen_t c₀ ξ₀ c η₀ (-1) (y : ℂ) τ
      have hu_fun : (fun τ ↦ hirotaWaveC (twoSolitonF c₀ ξ₀ c η₀)
            (twoSolitonF' c₀ ξ₀ c η₀) x τ) =
          fun τ ↦ I * (F₁ τ (x : ℂ) / twoSolitonF' c₀ ξ₀ c η₀ x τ -
            twoSolGenDz c₀ ξ₀ c η₀ 1 (x : ℂ) τ / twoSolitonF c₀ ξ₀ c η₀ x τ) :=
        funext fun τ ↦ by rw [hirotaWaveC_def, (hf'_dx x τ).deriv, (hf_dx x τ).deriv]
      have hqt_fun : (fun y : ℝ ↦ deriv (fun τ ↦ twoSolitonF' c₀ ξ₀ c η₀ y τ) t /
            twoSolitonF' c₀ ξ₀ c η₀ y t -
          deriv (fun τ ↦ twoSolitonF c₀ ξ₀ c η₀ y τ) t / twoSolitonF c₀ ξ₀ c η₀ y t) =
          fun y : ℝ ↦ twoSolGenDt c₀ ξ₀ c η₀ (-1) (y : ℂ) t / twoSolitonF' c₀ ξ₀ c η₀ y t -
            twoSolGenDt c₀ ξ₀ c η₀ 1 (y : ℂ) t / twoSolitonF c₀ ξ₀ c η₀ y t :=
        funext fun y ↦ by rw [(hf'_dt y t).deriv, (hf_dt y t).deriv]
      have hqt_dx := ((hasDerivAt_twoSolGenDt_x c₀ ξ₀ c η₀ (-1) x t).div
        (hf'_dx x t) hf'0).sub ((hasDerivAt_twoSolGenDt_x c₀ ξ₀ c η₀ 1 x t).div (hf_dx x t) hf0)
      change HasDerivAt (fun y : ℝ ↦
          twoSolGenDt c₀ ξ₀ c η₀ (-1) (y : ℂ) t / twoSolitonF' c₀ ξ₀ c η₀ y t -
            twoSolGenDt c₀ ξ₀ c η₀ 1 (y : ℂ) t / twoSolitonF c₀ ξ₀ c η₀ y t) _ x at hqt_dx
      rw [hqt_fun, hqt_dx.deriv, hu_fun]
      exact ((((hasDerivAt_twoSolGenDz_t c₀ ξ₀ c η₀ (-1) (x : ℂ) t).div (hf'_dt x t) hf'0).sub
        ((hasDerivAt_twoSolGenDz_t c₀ ξ₀ c η₀ 1 (x : ℂ) t).div (hf_dt x t) hf0)).const_mul
          I).congr_deriv (by ring)
  refine isBOSolution_of_hirotaBilinear (twoSolitonF_isHirotaBilinear hne)
    (twoSolitonF_ne_zero hc₀ hc hne) (twoSolitonF'_ne_zero hc₀ hc hne)
    (fun x t ↦ by rw [hg_fun t]; exact (hg1_d x t).differentiableAt)
    (fun x t ↦ by rw [hh_fun t]; exact (hh1_d x t).differentiableAt)
    (fun x t ↦ by rw [hg_fun t]; exact (hg2_d x t).differentiableAt)
    (fun x t ↦ by rw [hh_fun t]; exact (hh2_d x t).differentiableAt)
    (fun x t ↦ ?_) (fun x t ↦ ?_) hu_dt G₂ H₂ (fun _ ↦ C)
    (fun x t ↦ by rw [hg_fun t, (hg2_d x t).deriv])
    (fun x t ↦ by rw [hh_fun t, (hh2_d x t).deriv])
    hG₂_holo hH₂_holo (fun _ ↦ hC_nn) hG₂_decay hH₂_decay
    (fun x t ↦ twoSoliton_hirotaWaveC_im_eq_zero (twoSolitonF_ne_zero hc₀ hc hne x t))
  · rw [hg_fun t, show deriv (deriv (fun y : ℝ ↦ gC t (y : ℂ))) = fun y : ℝ ↦ G₂ t (y : ℂ) from
      funext fun y ↦ (hg2_d y t).deriv]
    exact (hG₂_holo t (x : ℂ) (by simp)).hasDerivAt.comp_ofReal.differentiableAt
  · rw [hh_fun t, show deriv (deriv (fun y : ℝ ↦ hC t (y : ℂ))) = fun y : ℝ ↦ H₂ t (y : ℂ) from
      funext fun y ↦ (hh2_d y t).deriv]
    exact (hH₂_holo t (x : ℂ) (by simp)).hasDerivAt.comp_ofReal.differentiableAt

/-! ### 3. Breather to 2-Soliton Limit and Speed Regions -/

private lemma hasDerivAt_tanh_real (t : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  have hch := (Real.cosh_pos t).ne'
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch).congr_deriv ?_
  have hsc := Real.cosh_sq_sub_sinh_sq t; field_simp [hch]

private lemma tanh_pos_of_pos {φ : ℝ} (hφ : 0 < φ) : 0 < Real.tanh φ := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hφ) (Real.cosh_pos φ)

private lemma tendsto_tanh_zero : Tendsto Real.tanh (𝓝 (0 : ℝ)) (𝓝 0) := by
  simpa using (hasDerivAt_tanh_real 0).continuousAt.tendsto

private lemma tendsto_mul_tanh (c₀ : ℝ) :
    Tendsto (fun φ : ℝ ↦ c₀ * Real.tanh φ) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun φ : ℝ ↦ c₀ * Real.tanh φ) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := c₀)).mul tendsto_tanh_zero
  exact h.mono_left nhdsWithin_le_nhds

private lemma tendsto_tanh_div_zero :
    Tendsto (fun φ : ℝ ↦ Real.tanh φ / φ) (𝓝[>] 0) (𝓝 1) := by
  have h0 : HasDerivAt Real.tanh 1 0 := by simpa using hasDerivAt_tanh_real 0
  simpa [slope_def_field, div_eq_inv_mul] using
    h0.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hy ↦ ne_of_gt hy)

private noncomputable def sbCoshShift (c₀ ξ₀ : ℝ) (z : ℂ) (t : ℝ) (σ φ : ℝ) : ℂ :=
  Complex.exp (I * ((c₀ * Real.tanh φ : ℝ) : ℂ) * twCoordC c₀ ξ₀ z t + (σ : ℂ) * (φ : ℂ))

private lemma hasDerivAt_sbCoshShift_arg (c₀ ξ₀ : ℝ) (z : ℂ) (t σ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦
        I * ((c₀ * Real.tanh φ : ℝ) : ℂ) * twCoordC c₀ ξ₀ z t + (σ : ℂ) * (φ : ℂ))
      (I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t + (σ : ℂ)) 0 := by
  have h0 : HasDerivAt Real.tanh 1 0 := by simpa using hasDerivAt_tanh_real 0
  have hth : HasDerivAt (fun φ : ℝ ↦ ((c₀ * Real.tanh φ : ℝ) : ℂ)) (c₀ : ℂ) 0 := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h0).const_mul (c₀ : ℂ)
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, ← Complex.ofReal_mul,
      Complex.ofReal_one, mul_one] using h1
  have hφ : HasDerivAt (fun φ : ℝ ↦ (φ : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)
  exact (((hth.const_mul I).mul_const (twCoordC c₀ ξ₀ z t)).add
    (hφ.const_mul (σ : ℂ))).congr_deriv (by ring)

private lemma tendsto_sbCoshShift (c₀ ξ₀ : ℝ) (z : ℂ) (t σ : ℝ) :
    Tendsto (sbCoshShift c₀ ξ₀ z t σ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h0 := (hasDerivAt_sbCoshShift_arg c₀ ξ₀ z t σ).cexp.continuousAt.tendsto
  simp only [mul_zero, Real.tanh_zero, Complex.ofReal_zero, zero_mul, add_zero,
    Complex.exp_zero] at h0
  exact h0.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_sbCoshShift_div (c₀ ξ₀ : ℝ) (z : ℂ) (t σ : ℝ) :
    Tendsto (fun φ : ℝ ↦ (1 - sbCoshShift c₀ ξ₀ z t σ φ) / (φ : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(σ : ℂ) - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t)) := by
  have hd : HasDerivAt (fun φ : ℝ ↦ 1 - sbCoshShift c₀ ξ₀ z t σ φ)
      (-(I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t + (σ : ℂ))) 0 :=
    (((hasDerivAt_sbCoshShift_arg c₀ ξ₀ z t σ).cexp).const_sub 1).congr_deriv (by simp)
  have h0 : Tendsto (slope (fun φ : ℝ ↦ 1 - sbCoshShift c₀ ξ₀ z t σ φ) 0) (𝓝[≠] (0 : ℝ))
      (𝓝 (-(σ : ℂ) - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t)) := by
    convert hd.tendsto_slope using 2; ring
  have hg0 : 1 - sbCoshShift c₀ ξ₀ z t σ 0 = 0 := by dsimp only [sbCoshShift]; simp
  refine (h0.mono_left (nhdsWithin_mono 0 fun _ hy ↦ ne_of_gt hy)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
  simp [slope, sub_zero, hg0, Complex.real_smul, div_eq_inv_mul]

private lemma exp_sb_shift_pi {c₀ ξ₀ φ σ : ℝ} (hc₀ : 0 < c₀) (hφ : 0 < φ) (z : ℂ) (t : ℝ) :
    Complex.exp (I * ((c₀ * Real.tanh φ : ℝ) : ℂ) *
        twCoordC (c0 (c₀ * Real.tanh φ) φ) (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) z t +
        (σ : ℂ) * (φ : ℂ)) =
      -sbCoshShift c₀ ξ₀ z t σ φ := by
  let k : ℝ := c₀ * Real.tanh φ
  have hk_ne : (k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hc₀ (tanh_pos_of_pos hφ)).ne'
  have htw : twCoordC (c0 k φ) (ξ₀ - Real.pi / k) z t =
      twCoordC c₀ ξ₀ z t + (Real.pi : ℂ) / (k : ℂ) := by
    rw [c0_tanh_eq hφ, twCoordC_def, twCoordC_def, Complex.ofReal_sub, Complex.ofReal_div]; ring
  have harg : I * (k : ℂ) * twCoordC (c0 k φ) (ξ₀ - Real.pi / k) z t + (σ : ℂ) * (φ : ℂ) =
      (I * (k : ℂ) * twCoordC c₀ ξ₀ z t + (σ : ℂ) * (φ : ℂ)) + (Real.pi : ℂ) * I := by
    rw [htw]; field_simp [hk_ne]; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; dsimp only [sbCoshShift, k]; ring

private lemma tendsto_breatherBeta_div_phi {c₀ c : ℝ} (hc₀ : 0 < c₀) (hne : c ≠ c₀) :
    Tendsto (fun φ : ℝ ↦ (breatherBeta c₀ c (c₀ * Real.tanh φ) : ℂ) / (φ : ℂ))
      (𝓝[>] 0) (𝓝 ((2 * c * c₀ / (c - c₀) ^ 2 : ℝ) : ℂ)) := by
  have hden_lim : Tendsto (fun φ : ℝ ↦ (c - c₀) ^ 2 - (c₀ * Real.tanh φ) ^ 2)
      (𝓝[>] 0) (𝓝 ((c - c₀) ^ 2)) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] using
      tendsto_const_nhds.sub ((tendsto_mul_tanh c₀).pow 2)
  have hnum_lim : Tendsto (fun φ : ℝ ↦ 2 * c * c₀ * (Real.tanh φ / φ))
      (𝓝[>] 0) (𝓝 (2 * c * c₀)) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := 2 * c * c₀)).mul tendsto_tanh_div_zero
  have hreal : Tendsto (fun φ : ℝ ↦ breatherBeta c₀ c (c₀ * Real.tanh φ) / φ)
      (𝓝[>] 0) (𝓝 (2 * c * c₀ / (c - c₀) ^ 2)) := by
    refine (hnum_lim.div hden_lim (pow_ne_zero 2 (sub_ne_zero.mpr hne))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    simp only [Pi.div_apply]; rw [breatherBeta_def]; field_simp [hφ.ne']
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr'
    (Eventually.of_forall fun φ ↦ by simp only [Function.comp_def, Complex.ofReal_div])

private lemma tendsto_singleBreatherGen_div_phi {c₀ ξ₀ c η₀ σ : ℝ}
    (hc₀ : 0 < c₀) (hne : c ≠ c₀) (hσ : σ ^ 2 = 1) (z : ℂ) (t : ℝ) :
    Tendsto (fun φ : ℝ ↦
      ((breatherBeta (c0 (c₀ * Real.tanh φ) φ) c (c₀ * Real.tanh φ) : ℂ) *
        (1 - Complex.exp (I * ((c₀ * Real.tanh φ : ℝ) : ℂ) *
          twCoordC (c0 (c₀ * Real.tanh φ) φ) (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) z t +
          (σ : ℂ) * (φ : ℂ))) -
        (σ : ℂ) * ((1 + (σ : ℂ) * I * (c : ℂ) * twCoordC c η₀ z t) *
          (1 + Complex.exp (I * ((c₀ * Real.tanh φ : ℝ) : ℂ) *
            twCoordC (c0 (c₀ * Real.tanh φ) φ) (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) z t +
            (σ : ℂ) * (φ : ℂ))))) / (φ : ℂ))
      (𝓝[>] 0) (𝓝 (twoSolGen c₀ ξ₀ c η₀ σ z t)) := by
  have hlim : Tendsto (fun φ : ℝ ↦
      ((breatherBeta c₀ c (c₀ * Real.tanh φ) : ℂ) / (φ : ℂ)) *
        (1 + sbCoshShift c₀ ξ₀ z t σ φ) -
      (σ : ℂ) * (1 + (σ : ℂ) * I * (c : ℂ) * twCoordC c η₀ z t) *
        ((1 - sbCoshShift c₀ ξ₀ z t σ φ) / (φ : ℂ)))
      (𝓝[>] 0) (𝓝 (twoSolGen c₀ ξ₀ c η₀ σ z t)) := by
    have h1 := ((tendsto_breatherBeta_div_phi hc₀ hne).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_sbCoshShift c₀ ξ₀ z t σ))).sub
      ((tendsto_const_nhds (x := (σ : ℂ) *
        (1 + (σ : ℂ) * I * (c : ℂ) * twCoordC c η₀ z t))).mul
        (tendsto_one_sub_sbCoshShift_div c₀ ξ₀ z t σ))
    have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have h2 :
        ((2 * c * c₀ / (c - c₀) ^ 2 : ℝ) : ℂ) * (1 + 1) -
          (σ : ℂ) * (1 + (σ : ℂ) * I * (c : ℂ) * twCoordC c η₀ z t) *
            (-(σ : ℂ) - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t) =
        twoSolGen c₀ ξ₀ c η₀ σ z t := by
      dsimp only [twoSolGen]; push_cast; ring_nf
      rw [show (σ : ℂ) ^ 3 = (σ : ℂ) ^ 2 * (σ : ℂ) by ring, hσc]; ring
    rwa [h2] at h1
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
  rw [exp_sb_shift_pi (ξ₀ := ξ₀) (σ := σ) hc₀ hφ z t, c0_tanh_eq hφ]
  field_simp [Complex.ofReal_ne_zero.mpr hφ.ne']; ring

/-- Limit of `singleBreatherFC / φ` as `φ → 0⁺` to `twoSolitonFC`. -/
theorem tendsto_singleBreatherFC_div_phi {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (_hc : 0 < c) (hne : c ≠ c₀) (z : ℂ) (t : ℝ) :
    Tendsto (fun φ : ℝ ↦
      singleBreatherFC (c₀ * Real.tanh φ) φ (ξ₀ - Real.pi / (c₀ * Real.tanh φ))
        c η₀ z t / (φ : ℂ))
      (𝓝[>] 0) (𝓝 (twoSolitonFC c₀ ξ₀ c η₀ z t)) := by
  have h := tendsto_singleBreatherGen_div_phi (ξ₀ := ξ₀) (η₀ := η₀)
    hc₀ hne (by norm_num : (1 : ℝ) ^ 2 = 1) z t
  rw [twoSolGen_one] at h
  refine h.congr' (Eventually.of_forall fun φ ↦ ?_)
  dsimp only; rw [singleBreatherFC_def]; simp only [Complex.ofReal_one, one_mul]

/-- Limit of `singleBreatherF'C / φ` as `φ → 0⁺` to `twoSolitonF'C`. -/
theorem tendsto_singleBreatherF'C_div_phi {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (_hc : 0 < c) (hne : c ≠ c₀) (z : ℂ) (t : ℝ) :
    Tendsto (fun φ : ℝ ↦
      singleBreatherF'C (c₀ * Real.tanh φ) φ (ξ₀ - Real.pi / (c₀ * Real.tanh φ))
        c η₀ z t / (φ : ℂ))
      (𝓝[>] 0) (𝓝 (twoSolitonF'C c₀ ξ₀ c η₀ z t)) := by
  have h := tendsto_singleBreatherGen_div_phi (ξ₀ := ξ₀) (η₀ := η₀)
    hc₀ hne (by norm_num : (-1 : ℝ) ^ 2 = 1) z t
  rw [twoSolGen_neg_one] at h
  refine h.congr' (Eventually.of_forall fun φ ↦ ?_)
  dsimp only; rw [singleBreatherF'C_def]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring_nf

private lemma hasDerivAt_singleBreatherF_x (k φ ξ₀ c η₀ x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ singleBreatherF k φ ξ₀ c η₀ y t)
      (-I * (c : ℂ) -
        I * ((c : ℂ) + (k : ℂ) * ((breatherBeta (c0 k φ) c k : ℂ) + 1 +
          I * (c : ℂ) * twCoordC c η₀ (x : ℂ) t)) *
          Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) t + (φ : ℂ))) x := by
  rw [show (fun y : ℝ ↦ singleBreatherF k φ ξ₀ c η₀ y t) = fun y : ℝ ↦
      (breatherBeta (c0 k φ) c k : ℂ) *
          (1 - Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t + (φ : ℂ))) -
        (1 + I * (c : ℂ) * twCoordC c η₀ (y : ℂ) t) *
          (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t + (φ : ℂ))) from
    funext fun y ↦ by rw [singleBreatherF_def, singleBreatherFC_def]]
  have hw := (((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).add_const
    (φ : ℂ)).cexp
  have hlin := ((hasDerivAt_twCoordC_x c η₀ x t).const_mul (I * (c : ℂ))).const_add 1
  exact (((hw.const_sub 1).const_mul (breatherBeta (c0 k φ) c k : ℂ)).sub
    (hlin.mul (hw.const_add 1))).congr_deriv (by ring)

private lemma singleBreather_eq_logDeriv_im {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) (x t : ℝ) :
    singleBreather k φ ξ₀ c η₀ x t =
      -k + 2 * (deriv (fun y ↦ singleBreatherF k φ ξ₀ c η₀ y t) x /
        singleBreatherF k φ ξ₀ c η₀ x t).im := by
  have h1 := singleBreather_eq_hirotaWave (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg x t
  let cfac : ℝ → ℂ := fun τ ↦
    -Complex.exp (-(φ : ℂ) - I * (k : ℂ) * ((c0 k φ * τ + ξ₀ : ℝ) : ℂ))
  have h2 := hirotaWaveC_eq_of_conj_factor (c := cfac) (k := k)
    (hasDerivAt_singleBreatherF_x k φ ξ₀ c η₀ x t).differentiableAt
    (singleBreatherF_ne_zero hk hφ hc hreg x t) (neg_ne_zero.mpr (Complex.exp_ne_zero _))
    (fun y ↦ singleBreatherF'_eq_conj k φ ξ₀ c η₀ y t)
  simpa only [ofReal_re] using congrArg Complex.re (h1.symm.trans h2)

/-- Pointwise convergence of `singleBreather` to `twoSolitonWave` as `φ → 0⁺` with
`k = c₀ tanh φ` and `ξ ↦ ξ + π / k`. -/
theorem tendsto_singleBreather_twoSolitonWave {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) (x t : ℝ) :
    Tendsto (fun φ : ℝ ↦
      singleBreather (c₀ * Real.tanh φ) φ (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) c η₀ x t)
      (𝓝[>] 0) (𝓝 (twoSolitonWave c₀ ξ₀ c η₀ x t)) := by
  have hk_lim := tendsto_mul_tanh c₀
  have hreg_ev : ∀ᶠ φ : ℝ in 𝓝[>] (0 : ℝ), c₀ * Real.tanh φ < |c - c₀| :=
    hk_lim.eventually (gt_mem_nhds (abs_sub_pos.mpr hne))
  have hβ_lim : Tendsto (fun φ : ℝ ↦ (breatherBeta c₀ c (c₀ * Real.tanh φ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hφ_C : Tendsto (fun φ : ℝ ↦ (φ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun φ : ℝ ↦ (φ : ℂ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
      exact h.mono_left nhdsWithin_le_nhds
    have hmul := (tendsto_breatherBeta_div_phi hc₀ hne).mul hφ_C
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    field_simp [Complex.ofReal_ne_zero.mpr hφ.ne']
  have hd_two : HasDerivAt (fun y : ℝ ↦ twoSolitonF c₀ ξ₀ c η₀ y t)
      (twoSolGenDz c₀ ξ₀ c η₀ 1 (x : ℂ) t) x := by
    rw [show (fun y : ℝ ↦ twoSolitonF c₀ ξ₀ c η₀ y t) =
        fun y : ℝ ↦ twoSolGen c₀ ξ₀ c η₀ 1 (y : ℂ) t from
      funext fun y ↦ by rw [twoSolitonF_def, twoSolGen_one]]
    exact (hasDerivAt_twoSolGen_z c₀ ξ₀ c η₀ 1 (x : ℂ) t).comp_ofReal
  have hderiv_lim : Tendsto (fun φ : ℝ ↦
      deriv (fun y ↦ singleBreatherF (c₀ * Real.tanh φ) φ
        (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) c η₀ y t) x / (φ : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun y ↦ twoSolitonF c₀ ξ₀ c η₀ y t) x)) := by
    have hk_div : Tendsto (fun φ : ℝ ↦ ((c₀ * Real.tanh φ / φ : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (c₀ : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (by
        simpa only [mul_one] using (tendsto_const_nhds (x := c₀)).mul tendsto_tanh_div_zero)).congr'
        (Eventually.of_forall fun φ ↦ by simp only [Function.comp_def]; congr 1; ring)
    have hlim : Tendsto (fun φ : ℝ ↦
        -I * (c : ℂ) * ((1 - sbCoshShift c₀ ξ₀ (x : ℂ) t 1 φ) / (φ : ℂ)) +
          I * ((c₀ * Real.tanh φ / φ : ℝ) : ℂ) *
            ((breatherBeta c₀ c (c₀ * Real.tanh φ) : ℂ) + 1 +
              I * (c : ℂ) * twCoordC c η₀ (x : ℂ) t) *
            sbCoshShift c₀ ξ₀ (x : ℂ) t 1 φ)
        (𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun y ↦ twoSolitonF c₀ ξ₀ c η₀ y t) x)) := by
      have h1 := ((tendsto_const_nhds (x := -I * (c : ℂ))).mul
          (tendsto_one_sub_sbCoshShift_div c₀ ξ₀ (x : ℂ) t 1)).add
        ((((tendsto_const_nhds (x := I)).mul hk_div).mul
          ((hβ_lim.add (tendsto_const_nhds (x := (1 : ℂ)))).add
            (tendsto_const_nhds (x := I * (c : ℂ) * twCoordC c η₀ (x : ℂ) t)))).mul
          (tendsto_sbCoshShift c₀ ξ₀ (x : ℂ) t 1))
      have h2 :
          -I * (c : ℂ) * (-((1 : ℝ) : ℂ) - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ (x : ℂ) t) +
            I * (c₀ : ℂ) * (0 + 1 + I * (c : ℂ) * twCoordC c η₀ (x : ℂ) t) * 1 =
          deriv (fun y : ℝ ↦ twoSolitonF c₀ ξ₀ c η₀ y t) x := by
        rw [hd_two.deriv]; dsimp only [twoSolGenDz]; simp only [Complex.ofReal_one]; ring
      rwa [h2] at h1
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    have hexp1 := exp_sb_shift_pi (ξ₀ := ξ₀) (σ := 1) hc₀ hφ (x : ℂ) t
    simp only [Complex.ofReal_one, one_mul] at hexp1
    rw [(hasDerivAt_singleBreatherF_x (c₀ * Real.tanh φ) φ (ξ₀ - Real.pi / (c₀ * Real.tanh φ))
      c η₀ x t).deriv, hexp1, c0_tanh_eq hφ]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hφ.ne']; ring
  have hf_lim : Tendsto (fun φ : ℝ ↦
      singleBreatherF (c₀ * Real.tanh φ) φ (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) c η₀ x t /
        (φ : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (twoSolitonF c₀ ξ₀ c η₀ x t)) := by
    simpa only [singleBreatherF_def, twoSolitonF_def] using
      tendsto_singleBreatherFC_div_phi (ξ₀ := ξ₀) (η₀ := η₀) hc₀ hc hne (x : ℂ) t
  have hquot_lim : Tendsto (fun φ : ℝ ↦
      deriv (fun y ↦ singleBreatherF (c₀ * Real.tanh φ) φ
        (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) c η₀ y t) x /
      singleBreatherF (c₀ * Real.tanh φ) φ (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) c η₀ x t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (deriv (fun y ↦ twoSolitonF c₀ ξ₀ c η₀ y t) x / twoSolitonF c₀ ξ₀ c η₀ x t)) := by
    refine (hderiv_lim.div hf_lim (twoSolitonF_ne_zero hc₀ hc hne x t)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    simp only [Pi.div_apply]; field_simp [Complex.ofReal_ne_zero.mpr hφ.ne']
  have him_lim : Tendsto (fun φ : ℝ ↦
      -(c₀ * Real.tanh φ) + 2 * (deriv (fun y ↦ singleBreatherF (c₀ * Real.tanh φ) φ
        (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) c η₀ y t) x /
        singleBreatherF (c₀ * Real.tanh φ) φ (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) c η₀ x t).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (twoSolitonWave c₀ ξ₀ c η₀ x t)) := by
    rw [show twoSolitonWave c₀ ξ₀ c η₀ x t =
        2 * (deriv (fun y ↦ twoSolitonF c₀ ξ₀ c η₀ y t) x / twoSolitonF c₀ ξ₀ c η₀ x t).im by
      rw [twoSolitonWave_def, hirotaWave_def,
        twoSoliton_hirotaWaveC_eq_real (twoSolitonF_ne_zero hc₀ hc hne x t), ofReal_re]]
    simpa only [neg_zero, zero_add, Function.comp_def] using
      hk_lim.neg.add (tendsto_const_nhds.mul (Complex.continuous_im.continuousAt.tendsto.comp
        hquot_lim))
  refine him_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hreg_ev] with φ (hφ : 0 < φ) hreg
  have hreg' : c₀ * Real.tanh φ < |c - c0 (c₀ * Real.tanh φ) φ| := by rwa [c0_tanh_eq hφ]
  exact (singleBreather_eq_logDeriv_im (mul_pos hc₀ (tanh_pos_of_pos hφ)) hφ hc hreg' x t).symm

/-- For `c > c₀ > 0`, `k = c₀ tanh φ` enters the bright breather speed region `(BB)` as
`φ → 0⁺`. -/
theorem eventually_brightBreatherSpeed_of_gt {c₀ c : ℝ} (hc₀ : 0 < c₀) (hgt : c > c₀) :
    ∀ᶠ φ : ℝ in 𝓝[>] 0, IsBrightBreatherSpeed (c₀ * Real.tanh φ) φ c := by
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_mul_tanh c₀).eventually (gt_mem_nhds (sub_pos.mpr hgt))] with φ (hφ : 0 < φ) hlt
  rw [isBrightBreatherSpeed_iff, c0_tanh_eq hφ]
  exact ⟨mul_pos hc₀ (tanh_pos_of_pos hφ), hφ, by linarith⟩

/-- For `0 < c < c₀`, `k = c₀ tanh φ` enters the dark breather speed region `(DB)` as
`φ → 0⁺`. -/
theorem eventually_darkBreatherSpeed_of_lt {c₀ c : ℝ} (hc : 0 < c) (hlt : c < c₀) :
    ∀ᶠ φ : ℝ in 𝓝[>] 0, IsDarkBreatherSpeed (c₀ * Real.tanh φ) φ c := by
  have hc₀ : 0 < c₀ := lt_trans hc hlt
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_mul_tanh c₀).eventually (gt_mem_nhds (sub_pos.mpr hlt))] with φ (hφ : 0 < φ) hlt'
  rw [isDarkBreatherSpeed_iff, c0_tanh_eq hφ]
  exact ⟨mul_pos hc₀ (tanh_pos_of_pos hφ), hφ, hc, by linarith⟩

end Papers.arxiv_2312_10268

end
