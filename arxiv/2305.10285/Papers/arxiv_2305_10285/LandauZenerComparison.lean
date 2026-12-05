module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelkader El Makouri, Abdallah Slaoui,
   Rachid Ahl Laamara, "Monitored non-adiabatic and coherent-controlled quantum unital Otto heat
   engines: First four cumulants", arXiv:2305.10285 (v1), https://arxiv.org/abs/2305.10285v1, DOI:
   https://doi.org/10.1103/PhysRevE.108.044114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10285/README.md.
-/

public import Papers.arxiv_2305_10285.ProjectiveAndLandauZener

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Monitored vs. Unmonitored Landau–Zener Comparison (Appendix D & Figure 9)

Formalizes Appendix D and Figure 9 (`WMWUM.pdf`) panels (c)–(f) on the adjoint-convention
repaired Landau–Zener carriers (`lzUnitaryUMat_repaired`, `lzUnitaryVMat_repaired`, `lzChannel`):

* `lzUnmonitoredQM`, `lzUnmonitoredQT`, `lzUnmonitoredW`, `lzUnmonitoredQM_eq`,
  `lzUnmonitoredQT_eq`: unmonitored heat and work helpers and closed-form identities.
* `lz_unmonitoredW_pos_gt_gap_parametric`, `lz_panel_c_witness`, `lz_panel_d_witness`:
  panels (c)–(d) (`ν₂ > ν₁`, `δ ≥ 1 / 2`) positive unmonitored work and Otto-bound violation.
* `lz_panel_e_formulas`, `lz_panel_e_regime`, `lz_panel_e_endpoint_zero`,
  `lz_panel_e_tendsto_one`: panel (e) (`ν₂ = ν₁ > 0`) positive efficiency approaching `1`.
* `lz_panel_f_small_delta_lt_monitored`, `lz_panel_f_large_delta_gt_otto`: panel (f)
  (`ν₂ > ν₁`) small-`δ` vs. large-`δ` efficiency comparisons.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
* `ElMakouri-Slaoui-AhlLaamara.tex` Appendix D (lines 1079–1093) and Figure 9 (`WMWUM.pdf`)
  panels (c)–(f).
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2305_10285

/-! ### Unmonitored repaired Landau–Zener heat and work helpers -/

/-- Unmonitored channel heat `⟨Q_M⟩^{um}` for the repaired Landau–Zener unitary `U_rep`. -/
def lzUnmonitoredQM (β ν₁ ν₂ δ φ α χ : ℝ) : ℝ :=
  let U := lzUnitaryUMat_repaired δ φ
  let ρ₂ := U * Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹ * Uᴴ
  Complex.re ((lzChannel α χ ρ₂ - ρ₂) * twoLevelHam 1 ν₂).trace

/-- Definitional expansion of `lzUnmonitoredQM`. -/
theorem lzUnmonitoredQM_def (β ν₁ ν₂ δ φ α χ : ℝ) :
    lzUnmonitoredQM β ν₁ ν₂ δ φ α χ =
      let U := lzUnitaryUMat_repaired δ φ
      let ρ₂ := U * Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹ * Uᴴ
      Complex.re ((lzChannel α χ ρ₂ - ρ₂) * twoLevelHam 1 ν₂).trace := by
  rw [lzUnmonitoredQM]

/-- Unmonitored bath heat `⟨Q_T⟩^{um}` for the repaired Landau–Zener pair `(U_rep, V_rep)`. -/
def lzUnmonitoredQT (β ν₁ δ φ α χ : ℝ) : ℝ :=
  let U := lzUnitaryUMat_repaired δ φ
  let V := lzUnitaryVMat_repaired δ φ
  let ρ₁ := Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹
  let ρ₄ := V * lzChannel α χ (U * ρ₁ * Uᴴ) * Vᴴ
  Complex.re ((ρ₁ - ρ₄) * twoLevelHam 1 ν₁).trace

/-- Definitional expansion of `lzUnmonitoredQT`. -/
theorem lzUnmonitoredQT_def (β ν₁ δ φ α χ : ℝ) :
    lzUnmonitoredQT β ν₁ δ φ α χ =
      let U := lzUnitaryUMat_repaired δ φ
      let V := lzUnitaryVMat_repaired δ φ
      let ρ₁ := Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹
      let ρ₄ := V * lzChannel α χ (U * ρ₁ * Uᴴ) * Vᴴ
      Complex.re ((ρ₁ - ρ₄) * twoLevelHam 1 ν₁).trace := by
  rw [lzUnmonitoredQT]

/-- Unmonitored extracted work `⟨W⟩^{um} = ⟨Q_M⟩^{um} + ⟨Q_T⟩^{um}` for the repaired
Landau–Zener cycle. -/
def lzUnmonitoredW (β ν₁ ν₂ δ φ α χ : ℝ) : ℝ :=
  lzUnmonitoredQM β ν₁ ν₂ δ φ α χ + lzUnmonitoredQT β ν₁ δ φ α χ

/-- Definitional expansion of `lzUnmonitoredW`. -/
theorem lzUnmonitoredW_def (β ν₁ ν₂ δ φ α χ : ℝ) :
    lzUnmonitoredW β ν₁ ν₂ δ φ α χ =
      lzUnmonitoredQM β ν₁ ν₂ δ φ α χ + lzUnmonitoredQT β ν₁ δ φ α χ := by
  rw [lzUnmonitoredW]

/-- Closed-form repaired unmonitored channel heat `⟨Q_M⟩^{um}` on `0 ≤ δ ≤ 1` for `β ≠ 0`. -/
theorem lzUnmonitoredQM_eq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (β ν₁ ν₂ φ α χ : ℝ)
    (hβ : β ≠ 0) :
    lzUnmonitoredQM β ν₁ ν₂ δ φ α χ =
      ν₂ * Real.sin α *
        (2 * Real.sqrt (δ * (1 - δ)) * Real.cos α * Real.cos (φ + χ) +
          Real.sin α - 2 * δ * Real.sin α) * Real.tanh (β * ν₁) := by
  rw [lzUnmonitoredQM_def]
  have h := unmonitoredQM_repaired_eq hδ0 hδ1 φ α χ β ν₁ ν₂ hβ
  dsimp only at h ⊢
  rwa [lzUnitaryU_repaired_def] at h

/-- Closed-form repaired unmonitored bath heat `⟨Q_T⟩^{um}` on `0 ≤ δ ≤ 1` for `β ≠ 0`. -/
theorem lzUnmonitoredQT_eq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (β ν₁ φ α χ : ℝ) (hβ : β ≠ 0) :
    lzUnmonitoredQT β ν₁ δ φ α χ =
      ν₁ * Real.tanh (β * ν₁) *
        (((1 - 2 * δ) * Real.cos α -
            2 * Real.sqrt (δ * (1 - δ)) * Real.sin α * Real.cos (φ + χ)) *
          ((1 - 2 * δ) * Real.cos α -
            2 * Real.sqrt (δ * (1 - δ)) * Real.sin α * Real.cos (φ - χ)) - 1) := by
  rw [lzUnmonitoredQT_def]
  have h := unmonitoredQT_repaired_eq hδ0 hδ1 φ α χ β ν₁ hβ
  dsimp only at h ⊢
  rwa [lzUnitaryU_repaired_def, lzUnitaryV_repaired_def] at h

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_pos (by linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]) (Real.cosh_pos x)

private lemma sqrt_gt_of_sq {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < b) : a < Real.sqrt b := by
  rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (sq_nonneg a) h

private lemma sqrt_lt_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a < b ^ 2) :
    Real.sqrt a < b := by
  rw [← Real.sqrt_sq hb]; exact Real.sqrt_lt_sqrt ha h

private lemma sqrt2_lt : Real.sqrt 2 < 2 :=
  sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 :=
  sqrt_gt_of_sq (by norm_num) (by norm_num)

private lemma sqrt3_lt : Real.sqrt 3 < 2 :=
  sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)

private lemma cos_one_fifth_ge : (49 / 50 : ℝ) ≤ Real.cos (1 / 10 + 1 / 10) := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := 1 / 10 + 1 / 10)]

private lemma avgW_half_neg {β ν₁ ν₂ θ : ℝ} (hβ : 0 < β) (hν₁ : 0 < ν₁) :
    avgW β ν₁ ν₂ (1 / 2) (1 / 2) θ < 0 := by
  rw [avgW_def]
  have heq : 2 * ((1 - 2 * (1 / 2 : ℝ)) * θ * ν₂ -
      (θ + (1 - 2 * θ) * (1 / 2 + 1 / 2 - 2 * (1 / 2) * (1 / 2))) * ν₁) *
      Real.tanh (β * ν₁) = -(ν₁ * Real.tanh (β * ν₁)) := by ring
  rw [heq]
  exact neg_lt_zero.mpr (mul_pos hν₁ (tanh_pos_of_pos (mul_pos hβ hν₁)))

private lemma lz_pi_div_four_formulas {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (β ν₁ ν₂ : ℝ)
    (hβ : β ≠ 0) :
    lzUnmonitoredQM β ν₁ ν₂ δ 0 (Real.pi / 4) 0 =
      ν₂ * Real.tanh (β * ν₁) * (1 / 2 - δ + Real.sqrt (δ * (1 - δ))) ∧
    lzUnmonitoredQT β ν₁ δ 0 (Real.pi / 4) 0 =
      ν₁ * Real.tanh (β * ν₁) * ((4 * δ - 2) * Real.sqrt (δ * (1 - δ)) - 1 / 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : Real.sqrt (δ * (1 - δ)) ^ 2 = δ * (1 - δ) :=
    Real.sq_sqrt (mul_nonneg hδ0 (sub_nonneg.mpr hδ1))
  refine ⟨?_, ?_⟩
  · rw [lzUnmonitoredQM_eq hδ0 hδ1 (hβ := hβ), Real.sin_pi_div_four, Real.cos_pi_div_four,
      add_zero, Real.cos_zero]
    calc _ = ν₂ * Real.tanh (β * ν₁) *
        (Real.sqrt 2 ^ 2 / 4 * (2 * Real.sqrt (δ * (1 - δ)) + 1 - 2 * δ)) := by ring
      _ = _ := by rw [h2]; ring
  · rw [lzUnmonitoredQT_eq hδ0 hδ1 (hβ := hβ), Real.sin_pi_div_four, Real.cos_pi_div_four,
      add_zero, sub_zero, Real.cos_zero]
    calc _ = ν₁ * Real.tanh (β * ν₁) * (Real.sqrt 2 ^ 2 / 4 * ((1 - 2 * δ) ^ 2 +
        4 * Real.sqrt (δ * (1 - δ)) ^ 2 - 4 * (1 - 2 * δ) * Real.sqrt (δ * (1 - δ))) - 1) := by
          ring
      _ = _ := by rw [h2, hsq]; ring

private lemma lz_half_pi_div_three_formulas {φ χ : ℝ} (hcos_diff : Real.cos (φ - χ) = 1)
    (β ν₁ ν₂ : ℝ) (hβ : β ≠ 0) :
    lzUnmonitoredQM β ν₁ ν₂ (1 / 2) φ (Real.pi / 3) χ =
      ν₂ * Real.tanh (β * ν₁) * (Real.sqrt 3 / 4 * Real.cos (φ + χ)) ∧
    lzUnmonitoredQT β ν₁ (1 / 2) φ (Real.pi / 3) χ =
      ν₁ * Real.tanh (β * ν₁) * (3 / 4 * Real.cos (φ + χ) - 1) := by
  have hs : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [lzUnmonitoredQM_eq (δ := 1 / 2) (by norm_num) (by norm_num) (hβ := hβ),
      Real.sin_pi_div_three, Real.cos_pi_div_three, hs]; ring
  · rw [lzUnmonitoredQT_eq (δ := 1 / 2) (by norm_num) (by norm_num) (hβ := hβ),
      Real.sin_pi_div_three, Real.cos_pi_div_three, hs, hcos_diff]
    calc _ = ν₁ * Real.tanh (β * ν₁) * (Real.sqrt 3 ^ 2 / 4 * Real.cos (φ + χ) - 1) := by ring
      _ = _ := by rw [h3]

/-! ### Panels (c) & (d): `ν₂ > ν₁` with `δ ≥ 1 / 2` -/

/-- Panels (c) and (d) parametric theorem: for all `0 < β`, `0 < ν₁ < ν₂`, `α = π / 4`, and
`φ = χ = 0`, at `δ = 1 / 2` the repaired unmonitored cycle extracts `⟨W⟩^{um} > 0` with exact Otto
efficiency `1 - ν₁ / ν₂` while monitored `⟨⟨W⟩⟩ < 0`; at `δ = 4 / 5 ≥ 1 / 2` it exceeds the Otto
bound (`1 - ν₁ / ν₂ < ⟨W⟩^{um} / ⟨Q_M⟩^{um} < 1`). -/
theorem lz_unmonitoredW_pos_gt_gap_parametric {β ν₁ ν₂ : ℝ}
    (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂) :
    (let qM := lzUnmonitoredQM β ν₁ ν₂ (1 / 2) 0 (Real.pi / 4) 0
     let qT := lzUnmonitoredQT β ν₁ (1 / 2) 0 (Real.pi / 4) 0
     let qW := lzUnmonitoredW β ν₁ ν₂ (1 / 2) 0 (Real.pi / 4) 0
     0 < qM ∧ qT < 0 ∧ 0 < qW ∧ qW / qM = 1 - ν₁ / ν₂ ∧
       avgW β ν₁ ν₂ (1 / 2) (1 / 2) (thetaOf 1 (lzChannel (Real.pi / 4) 0)) < 0) ∧
    (let qM := lzUnmonitoredQM β ν₁ ν₂ (4 / 5) 0 (Real.pi / 4) 0
     let qT := lzUnmonitoredQT β ν₁ (4 / 5) 0 (Real.pi / 4) 0
     let qW := lzUnmonitoredW β ν₁ ν₂ (4 / 5) 0 (Real.pi / 4) 0
     (1 / 2 : ℝ) ≤ 4 / 5 ∧
       0 < qM ∧ qT < 0 ∧ 0 < qW ∧ 1 - ν₁ / ν₂ < qW / qM ∧ qW / qM < 1) := by
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (mul_pos hβ hν₁)
  have hν₂ : 0 < ν₂ := hν₁.trans hν
  refine ⟨?_, ?_⟩
  · obtain ⟨hQM, hQT⟩ :=
      lz_pi_div_four_formulas (δ := 1 / 2) (by norm_num) (by norm_num) β ν₁ ν₂ hβ.ne'
    have hs : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hQM' : lzUnmonitoredQM β ν₁ ν₂ (1 / 2) 0 (Real.pi / 4) 0 =
        1 / 2 * ν₂ * Real.tanh (β * ν₁) := by rw [hQM, hs]; ring
    have hQT' : lzUnmonitoredQT β ν₁ (1 / 2) 0 (Real.pi / 4) 0 =
        -(1 / 2 * ν₁ * Real.tanh (β * ν₁)) := by rw [hQT, hs]; ring
    have hQW' : lzUnmonitoredW β ν₁ ν₂ (1 / 2) 0 (Real.pi / 4) 0 =
        1 / 2 * (ν₂ - ν₁) * Real.tanh (β * ν₁) := by rw [lzUnmonitoredW_def, hQM', hQT']; ring
    have hqM : 0 < lzUnmonitoredQM β ν₁ ν₂ (1 / 2) 0 (Real.pi / 4) 0 := by rw [hQM']; positivity
    refine ⟨hqM, by rw [hQT']; nlinarith,
      by rw [hQW']; exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hν)) ht, ?_,
      avgW_half_neg hβ hν₁⟩
    rw [hQW', hQM', mul_div_mul_right _ _ ht.ne', div_eq_iff (by positivity)]
    field_simp [hν₂.ne']
  · obtain ⟨hQM, hQT⟩ :=
      lz_pi_div_four_formulas (δ := 4 / 5) (by norm_num) (by norm_num) β ν₁ ν₂ hβ.ne'
    have hs : Real.sqrt ((4 / 5 : ℝ) * (1 - 4 / 5)) = 2 / 5 := by
      rw [show (4 / 5 : ℝ) * (1 - 4 / 5) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hQM' : lzUnmonitoredQM β ν₁ ν₂ (4 / 5) 0 (Real.pi / 4) 0 =
        1 / 10 * ν₂ * Real.tanh (β * ν₁) := by rw [hQM, hs]; ring
    have hQT' : lzUnmonitoredQT β ν₁ (4 / 5) 0 (Real.pi / 4) 0 =
        -(1 / 50 * ν₁ * Real.tanh (β * ν₁)) := by rw [hQT, hs]; ring
    have hQW' : lzUnmonitoredW β ν₁ ν₂ (4 / 5) 0 (Real.pi / 4) 0 =
        (1 / 10 * ν₂ - 1 / 50 * ν₁) * Real.tanh (β * ν₁) := by
      rw [lzUnmonitoredW_def, hQM', hQT']; ring
    have hqM : 0 < lzUnmonitoredQM β ν₁ ν₂ (4 / 5) 0 (Real.pi / 4) 0 := by rw [hQM']; positivity
    have hdiv : lzUnmonitoredW β ν₁ ν₂ (4 / 5) 0 (Real.pi / 4) 0 /
        lzUnmonitoredQM β ν₁ ν₂ (4 / 5) 0 (Real.pi / 4) 0 = 1 - ν₁ / (5 * ν₂) := by
      rw [hQW', hQM', mul_div_mul_right _ _ ht.ne', div_eq_iff (by positivity)]
      field_simp [hν₂.ne']; ring
    have hqT : lzUnmonitoredQT β ν₁ (4 / 5) 0 (Real.pi / 4) 0 < 0 := by rw [hQT']; nlinarith
    refine ⟨by norm_num, hqM, hqT, by rw [hQW']; exact mul_pos (by linarith) ht, ?_,
      by rw [div_lt_one hqM, lzUnmonitoredW_def]; linarith⟩
    rw [hdiv, sub_lt_sub_iff_left, div_lt_div_iff₀ (by positivity) hν₂]; nlinarith

/-- Panel (c) witness (`ν₁ = 2 / 5, ν₂ = 9 / 10, α = π / 4, φ = χ = 0, β = 1 / 2, δ = 3 / 4`):
the unmonitored engine extracts positive work with efficiency strictly exceeding the Otto bound
`1 - ν₁ / ν₂ = 5 / 9` and strictly below `1`, while the monitored engine outputs negative work. -/
theorem lz_panel_c_witness :
    let β : ℝ := 1 / 2
    let ν₁ : ℝ := 2 / 5
    let ν₂ : ℝ := 9 / 10
    let δ : ℝ := 3 / 4
    let qM := lzUnmonitoredQM β ν₁ ν₂ δ 0 (Real.pi / 4) 0
    let qW := lzUnmonitoredW β ν₁ ν₂ δ 0 (Real.pi / 4) 0
    1 / 2 ≤ δ ∧ 0 < qM ∧ 0 < qW ∧ 1 - ν₁ / ν₂ < qW / qM ∧ qW / qM < 1 ∧
      avgW β ν₁ ν₂ δ δ (thetaOf 1 (lzChannel (Real.pi / 4) 0)) < 0 := by
  intro β ν₁ ν₂ δ qM qW
  obtain ⟨hQM, hQT⟩ :=
    lz_pi_div_four_formulas (δ := 3 / 4) (by norm_num) (by norm_num) β ν₁ ν₂ (by norm_num [β])
  have hs : Real.sqrt ((3 / 4 : ℝ) * (1 - 3 / 4)) = Real.sqrt 3 / 4 := by
    rw [show (3 / 4 : ℝ) * (1 - 3 / 4) = 3 / 16 by norm_num, Real.sqrt_div (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (by norm_num [β, ν₁])
  have hQM' : lzUnmonitoredQM β ν₁ ν₂ δ 0 (Real.pi / 4) 0 =
      Real.tanh (β * ν₁) * (9 * (Real.sqrt 3 - 1) / 40) := by
    rw [hQM, hs]; dsimp only [ν₂]; ring
  have hQT' : lzUnmonitoredQT β ν₁ δ 0 (Real.pi / 4) 0 =
      Real.tanh (β * ν₁) * ((Real.sqrt 3 - 2) / 10) := by
    rw [hQT, hs]; dsimp only [ν₁, δ]; ring
  have hQW' : lzUnmonitoredW β ν₁ ν₂ δ 0 (Real.pi / 4) 0 =
      Real.tanh (β * ν₁) * ((13 * Real.sqrt 3 - 17) / 40) := by
    rw [lzUnmonitoredW_def, hQM', hQT']; ring
  have hqM_pos : 0 < qM := by dsimp only [qM]; rw [hQM']; exact mul_pos ht (by linarith [sqrt3_gt])
  have hqT_neg : lzUnmonitoredQT β ν₁ δ 0 (Real.pi / 4) 0 < 0 := by
    rw [hQT']; exact mul_neg_of_pos_of_neg ht (by linarith [sqrt3_lt])
  have hotto : 1 - ν₁ / ν₂ < qW / qM := by
    rw [lt_div_iff₀ hqM_pos]; dsimp only [qM, qW]; rw [hQM', hQW']
    change (1 - (2 / 5 : ℝ) / (9 / 10)) * _ < _; nlinarith [sqrt3_gt]
  have havg : avgW β ν₁ ν₂ δ δ (thetaOf 1 (lzChannel (Real.pi / 4) 0)) < 0 := by
    rw [avgW_def, thetaOf_lzChannel, Real.sin_pi_div_four,
      show (Real.sqrt 2 / 2) ^ 2 = 1 / 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    dsimp only [δ, ν₁, ν₂]; nlinarith
  exact ⟨by norm_num [δ], hqM_pos,
    by dsimp only [qW]; rw [hQW']; exact mul_pos ht (by linarith [sqrt3_gt]),
    hotto, by rw [div_lt_one hqM_pos]; dsimp only [qM, qW]; rw [lzUnmonitoredW_def]; linarith,
    havg⟩

/-- Panel (d) witness (`ν₁ = 2 / 5, ν₂ = 6 / 5, α = π / 3, β = 1 / 2, δ = 1 / 2`): both
`(φ = 0, χ = 0)` and `(φ = 1 / 10, χ = 1 / 10)` yield strictly positive unmonitored work
`⟨W⟩^{um} > 0` while monitored `⟨⟨W⟩⟩ < 0`. -/
theorem lz_panel_d_witness :
    let β : ℝ := 1 / 2
    let ν₁ : ℝ := 2 / 5
    let ν₂ : ℝ := 6 / 5
    let δ : ℝ := 1 / 2
    let α : ℝ := Real.pi / 3
    0 < lzUnmonitoredW β ν₁ ν₂ δ 0 α 0 ∧
      avgW β ν₁ ν₂ δ δ (thetaOf 1 (lzChannel α 0)) < 0 ∧
      0 < lzUnmonitoredW β ν₁ ν₂ δ (1 / 10) α (1 / 10) ∧
      avgW β ν₁ ν₂ δ δ (thetaOf 1 (lzChannel α (1 / 10))) < 0 := by
  intro β ν₁ ν₂ δ α
  have hpos {φ χ : ℝ} (hc1 : 49 / 50 ≤ Real.cos (φ + χ)) (hc2 : Real.cos (φ - χ) = 1) :
      0 < lzUnmonitoredW β ν₁ ν₂ δ φ α χ := by
    obtain ⟨hQM, hQT⟩ := lz_half_pi_div_three_formulas hc2 β ν₁ ν₂ (by norm_num [β])
    have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (by norm_num [β, ν₁])
    have hfac : 0 < ν₂ * (Real.sqrt 3 / 4 * Real.cos (φ + χ)) +
        ν₁ * (3 / 4 * Real.cos (φ + χ) - 1) := by dsimp only [ν₁, ν₂]; nlinarith [sqrt3_gt]
    rw [lzUnmonitoredW_def, hQM, hQT]; nlinarith [mul_pos ht hfac]
  exact ⟨hpos (by norm_num) (by norm_num), avgW_half_neg (by norm_num) (by norm_num),
    hpos cos_one_fifth_ge (by norm_num), avgW_half_neg (by norm_num) (by norm_num)⟩

/-! ### Panel (e): Equal-gap unmonitored efficiency up to unity -/

/-- Panel (e) exact algebraic formulas at `ν₂ = ν₁`, `α = π / 4`, `φ = χ = 0` for `0 ≤ δ ≤ 1` and
`β ≠ 0`. -/
theorem lz_panel_e_formulas {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (β ν₁ : ℝ) (hβ : β ≠ 0) :
    lzUnmonitoredQM β ν₁ ν₁ δ 0 (Real.pi / 4) 0 =
      ν₁ * Real.tanh (β * ν₁) * (1 / 2 - δ + Real.sqrt (δ * (1 - δ))) ∧
    lzUnmonitoredQT β ν₁ δ 0 (Real.pi / 4) 0 =
      ν₁ * Real.tanh (β * ν₁) * ((4 * δ - 2) * Real.sqrt (δ * (1 - δ)) - 1 / 2) ∧
    lzUnmonitoredW β ν₁ ν₁ δ 0 (Real.pi / 4) 0 =
      ν₁ * Real.tanh (β * ν₁) * ((4 * δ - 1) * Real.sqrt (δ * (1 - δ)) - δ) := by
  obtain ⟨hQM, hQT⟩ := lz_pi_div_four_formulas hδ0 hδ1 β ν₁ ν₁ hβ
  exact ⟨hQM, hQT, by rw [lzUnmonitoredW_def, hQM, hQT]; ring⟩

/-- Panel (e) operating regime (`ν₂ = ν₁ > 0`, `β > 0`, `α = π / 4`, `φ = χ = 0`): on
`1 / 2 < δ < (2 + √2) / 4`, we have `qM > 0`, `qT < 0`, `qW > 0`, and
`qW / qM = 2 δ - 2 √(δ(1 - δ)) ∈ (0, 1)`, strictly exceeding the zero Otto bound. -/
theorem lz_panel_e_regime {β ν₁ δ : ℝ} (hβ : 0 < β) (hν₁ : 0 < ν₁)
    (hδ0 : 1 / 2 < δ) (hδ1 : δ < (2 + Real.sqrt 2) / 4) :
    let qM := lzUnmonitoredQM β ν₁ ν₁ δ 0 (Real.pi / 4) 0
    let qT := lzUnmonitoredQT β ν₁ δ 0 (Real.pi / 4) 0
    let qW := lzUnmonitoredW β ν₁ ν₁ δ 0 (Real.pi / 4) 0
    0 < qM ∧ qT < 0 ∧ 0 < qW ∧
      qW / qM = 2 * δ - 2 * Real.sqrt (δ * (1 - δ)) ∧
      0 < qW / qM ∧ qW / qM < 1 := by
  have h0 : 0 ≤ δ := by linarith
  have h1 : δ ≤ 1 := by linarith [sqrt2_lt]
  obtain ⟨hQM, hQT, hQW⟩ := lz_panel_e_formulas h0 h1 β ν₁ hβ.ne'
  have hvt : 0 < ν₁ * Real.tanh (β * ν₁) := mul_pos hν₁ (tanh_pos_of_pos (mul_pos hβ hν₁))
  have hu : (δ - 1 / 2) ^ 2 < 1 / 8 := by
    have hsq : (δ - 1 / 2) ^ 2 < (Real.sqrt 2 / 4) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    linarith [show (Real.sqrt 2 / 4) ^ 2 = 1 / 8 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  have hsq_rt : Real.sqrt (δ * (1 - δ)) ^ 2 = δ * (1 - δ) :=
    Real.sq_sqrt (mul_nonneg h0 (sub_nonneg.mpr h1))
  have hQM_fac : 0 < 1 / 2 - δ + Real.sqrt (δ * (1 - δ)) := by
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _)
      (by linear_combination 2 * hu : (δ - 1 / 2) ^ 2 < δ * (1 - δ))
    rw [Real.sqrt_sq (by linarith)] at hlt; linarith
  have hQT_fac : (4 * δ - 2) * Real.sqrt (δ * (1 - δ)) - 1 / 2 < 0 := by
    have hsq_lt : ((4 * δ - 2) * Real.sqrt (δ * (1 - δ))) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      have hid : ((4 * δ - 2) * Real.sqrt (δ * (1 - δ))) ^ 2 =
          (1 / 2 : ℝ) ^ 2 - (4 * (δ - 1 / 2) ^ 2 - 1 / 2) ^ 2 := by
        linear_combination (4 * δ - 2) ^ 2 * hsq_rt
      linarith [sq_pos_of_neg (by linarith : 4 * (δ - 1 / 2) ^ 2 - 1 / 2 < 0)]
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rw [Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _)),
      Real.sqrt_sq (by norm_num)] at hlt; linarith
  have hqM_pos : 0 < lzUnmonitoredQM β ν₁ ν₁ δ 0 (Real.pi / 4) 0 := by
    rw [hQM]; exact mul_pos hvt hQM_fac
  have hqT_neg : lzUnmonitoredQT β ν₁ δ 0 (Real.pi / 4) 0 < 0 := by
    rw [hQT]; exact mul_neg_of_pos_of_neg hvt hQT_fac
  have hfac_eq : (1 / 2 - δ + Real.sqrt (δ * (1 - δ))) * (2 * δ - 2 * Real.sqrt (δ * (1 - δ))) =
      (4 * δ - 1) * Real.sqrt (δ * (1 - δ)) - δ := by linear_combination -2 * hsq_rt
  have hdiv : lzUnmonitoredW β ν₁ ν₁ δ 0 (Real.pi / 4) 0 /
      lzUnmonitoredQM β ν₁ ν₁ δ 0 (Real.pi / 4) 0 = 2 * δ - 2 * Real.sqrt (δ * (1 - δ)) := by
    rw [hQW, hQM, ← hfac_eq, ← mul_assoc]
    exact mul_div_cancel_left₀ _ (mul_pos hvt hQM_fac).ne'
  have heta_pos : 0 < 2 * δ - 2 * Real.sqrt (δ * (1 - δ)) := by
    have hlt := Real.sqrt_lt_sqrt (mul_nonneg h0 (sub_nonneg.mpr h1))
      (by nlinarith : δ * (1 - δ) < δ ^ 2)
    rw [Real.sqrt_sq h0] at hlt; linarith
  exact ⟨hqM_pos, hqT_neg, by rw [hQW, ← hfac_eq]; exact mul_pos hvt (mul_pos hQM_fac heta_pos),
    hdiv, hdiv ▸ heta_pos, by rw [div_lt_one hqM_pos, lzUnmonitoredW_def]; linarith⟩

private lemma delta0_sqrt :
    let δ₀ : ℝ := (2 + Real.sqrt 2) / 4
    Real.sqrt (δ₀ * (1 - δ₀)) = Real.sqrt 2 / 4 := by
  intro δ₀
  have heq : δ₀ * (1 - δ₀) = (Real.sqrt 2 / 4) ^ 2 := by
    dsimp only [δ₀]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [heq, Real.sqrt_sq (by positivity)]

/-- Panel (e) critical endpoint `δ₀ = (2 + √2) / 4` (`β ≠ 0`): both `⟨Q_M⟩^{um}` and `⟨Q_T⟩^{um}`
vanish simultaneously, explaining the `0 / 0` limit of unit efficiency. -/
theorem lz_panel_e_endpoint_zero (β ν₁ : ℝ) (hβ : β ≠ 0) :
    let δ₀ : ℝ := (2 + Real.sqrt 2) / 4
    lzUnmonitoredQM β ν₁ ν₁ δ₀ 0 (Real.pi / 4) 0 = 0 ∧
      lzUnmonitoredQT β ν₁ δ₀ 0 (Real.pi / 4) 0 = 0 := by
  intro δ₀
  have hδ0 : 0 ≤ δ₀ := by dsimp only [δ₀]; positivity
  have hδ1 : δ₀ ≤ 1 := by dsimp only [δ₀]; linarith [sqrt2_lt]
  obtain ⟨hQM, hQT, _⟩ := lz_panel_e_formulas hδ0 hδ1 β ν₁ hβ
  rw [hQM, hQT, delta0_sqrt]
  refine ⟨by rw [show 1 / 2 - δ₀ + Real.sqrt 2 / 4 = 0 by dsimp only [δ₀]; ring, mul_zero], ?_⟩
  rw [show (4 * δ₀ - 2) * (Real.sqrt 2 / 4) - 1 / 2 = 0 by
    dsimp only [δ₀]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num, mul_zero]

/-- Panel (e) limit: as `δ → ((2 + √2) / 4)⁻`, the equal-gap unmonitored efficiency
`⟨W⟩^{um} / ⟨Q_M⟩^{um}` tends to `1`. -/
theorem lz_panel_e_tendsto_one {β ν₁ : ℝ} (hβ : 0 < β) (hν₁ : 0 < ν₁) :
    Filter.Tendsto
      (fun δ ↦ lzUnmonitoredW β ν₁ ν₁ δ 0 (Real.pi / 4) 0 /
        lzUnmonitoredQM β ν₁ ν₁ δ 0 (Real.pi / 4) 0)
      (nhdsWithin ((2 + Real.sqrt 2) / 4) (Set.Iio ((2 + Real.sqrt 2) / 4)))
      (nhds 1) := by
  let δ₀ : ℝ := (2 + Real.sqrt 2) / 4
  let g : ℝ → ℝ := fun δ ↦ 2 * δ - 2 * Real.sqrt (δ * (1 - δ))
  have hcont : Filter.Tendsto g (nhdsWithin δ₀ (Set.Iio δ₀)) (nhds (g δ₀)) :=
    (Continuous.continuousWithinAt (by fun_prop)).tendsto
  have hg : g δ₀ = 1 := by dsimp only [g]; rw [delta0_sqrt]; dsimp only [δ₀]; ring
  have hev : (fun δ ↦ lzUnmonitoredW β ν₁ ν₁ δ 0 (Real.pi / 4) 0 /
      lzUnmonitoredQM β ν₁ ν₁ δ 0 (Real.pi / 4) 0) =ᶠ[nhdsWithin δ₀ (Set.Iio δ₀)] g := by
    have h1 : Set.Ioi (1 / 2 : ℝ) ∈ nhdsWithin δ₀ (Set.Iio δ₀) :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by dsimp [δ₀]; linarith [Real.sqrt_pos.mpr zero_lt_two]))
    filter_upwards [Filter.inter_mem h1 self_mem_nhdsWithin] with δ ⟨hδ_gt, hδ_lt⟩
    exact (lz_panel_e_regime hβ hν₁ hδ_gt hδ_lt).2.2.2.1
  rw [hg] at hcont; exact hcont.congr' hev.symm

/-! ### Panel (f): Small-`δ` vs. large-`δ` efficiency comparison for `ν₂ > ν₁` -/

private lemma lz_panel_f_small_aux {φ χ : ℝ} (hcos_lo : 49 / 50 ≤ Real.cos (φ + χ))
    (hcos_hi : Real.cos (φ + χ) ≤ 1) (hcos_diff : Real.cos (φ - χ) = 1) :
    let β : ℝ := 1 / 2
    let ν₁ : ℝ := 2 / 5
    let ν₂ : ℝ := 9 / 10
    let δ : ℝ := 1 / 64
    let α : ℝ := Real.pi / 3
    let qM := lzUnmonitoredQM β ν₁ ν₂ δ φ α χ
    let qW := lzUnmonitoredW β ν₁ ν₂ δ φ α χ
    let aQM := avgQM β ν₁ ν₂ δ (thetaOf 1 (lzChannel α χ))
    let aW := avgW β ν₁ ν₂ δ δ (thetaOf 1 (lzChannel α χ))
    0 < qM ∧ 0 < qW ∧ 0 < aQM ∧ 0 < aW ∧ qW / qM < aW / aQM := by
  intro β ν₁ ν₂ δ α qM qW aQM aW
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (by norm_num [β, ν₁])
  have hsqrt_δ : Real.sqrt (δ * (1 - δ)) = 3 / 64 * Real.sqrt 7 := by
    rw [show δ * (1 - δ) = (3 / 64 : ℝ) ^ 2 * 7 by norm_num [δ],
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrt21 : Real.sqrt 3 * Real.sqrt 7 = Real.sqrt 21 := by
    rw [← Real.sqrt_mul (by norm_num), show (3 : ℝ) * 7 = 21 by norm_num]
  have hs21_gt : 9 / 2 < Real.sqrt 21 := sqrt_gt_of_sq (by norm_num) (by norm_num)
  have hs21_lt : Real.sqrt 21 < 23 / 5 := sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hQM : lzUnmonitoredQM β ν₁ ν₂ δ φ α χ = Real.tanh (β * ν₁) *
      (837 / 1280 + 27 / 1280 * Real.sqrt 21 * Real.cos (φ + χ)) := by
    rw [lzUnmonitoredQM_eq (δ := δ) (by norm_num [δ]) (by norm_num [δ]) (hβ := by norm_num [β]),
      Real.sin_pi_div_three, Real.cos_pi_div_three, hsqrt_δ]
    dsimp only [ν₂, δ]
    linear_combination Real.tanh (β * ν₁) *
      ((279 / 1280 : ℝ) * h3 + 27 / 1280 * Real.cos (φ + χ) * hsqrt21)
  have hQT : lzUnmonitoredQT β ν₁ δ φ α χ = Real.tanh (β * ν₁) *
      (2 / 5 * ((31 / 64 - 3 / 64 * Real.sqrt 21 * Real.cos (φ + χ)) *
        (31 / 64 - 3 / 64 * Real.sqrt 21) - 1)) := by
    rw [lzUnmonitoredQT_eq (δ := δ) (by norm_num [δ]) (by norm_num [δ]) (hβ := by norm_num [β]),
      Real.sin_pi_div_three, Real.cos_pi_div_three, hsqrt_δ, hcos_diff]
    dsimp only [ν₁, δ]; simp only [← hsqrt21]; ring
  have hqM_pos : 0 < qM := by dsimp only [qM]; rw [hQM]; exact mul_pos ht (by nlinarith)
  have hf1 : 0 < 31 / 64 - 3 / 64 * Real.sqrt 21 * Real.cos (φ + χ) ∧
      31 / 64 - 3 / 64 * Real.sqrt 21 * Real.cos (φ + χ) < 3 / 10 := ⟨by nlinarith, by nlinarith⟩
  have hf2 : 0 < 31 / 64 - 3 / 64 * Real.sqrt 21 ∧
      31 / 64 - 3 / 64 * Real.sqrt 21 < 3 / 10 := ⟨by linarith, by linarith⟩
  have hqW_pos : 0 < qW := by
    dsimp only [qW]; rw [lzUnmonitoredW_def, hQM, hQT, ← mul_add]
    exact mul_pos ht (by nlinarith [mul_pos hf1.1 hf2.1])
  have hqM_ub : qM < Real.tanh (β * ν₁) * (2403 / 3200) := by
    dsimp only [qM]; rw [hQM]; exact mul_lt_mul_of_pos_left (by nlinarith) ht
  have hqT_ub : lzUnmonitoredQT β ν₁ δ φ α χ < Real.tanh (β * ν₁) * (-(91 / 250)) := by
    rw [hQT]; exact mul_lt_mul_of_pos_left (by nlinarith [hf1.1, hf1.2, hf2.1, hf2.2]) ht
  have hum_lt : qW / qM < 13 / 25 := by
    rw [div_lt_iff₀ hqM_pos]; dsimp only [qW]; rw [lzUnmonitoredW_def]; linarith
  have haQM : aQM = Real.tanh (β * ν₁) * (837 / 1280) := by
    dsimp only [aQM, ν₂, δ]; rw [avgQM_def, thetaOf_lzChannel, Real.sq_sin_pi_div_three]; ring
  have haW : aW = Real.tanh (β * ν₁) * (3561 / 10240) := by
    dsimp only [aW, ν₁, ν₂, δ]; rw [avgW_def, thetaOf_lzChannel, Real.sq_sin_pi_div_three]; ring
  have ha_eq : aW / aQM = 1187 / 2232 := by
    rw [haW, haQM, mul_div_mul_left _ _ ht.ne']; norm_num
  exact ⟨hqM_pos, hqW_pos, by rw [haQM]; positivity, by rw [haW]; positivity, by linarith⟩

/-- Panel (f) small-`δ` regime (`ν₁ = 2 / 5, ν₂ = 9 / 10, α = π / 3, β = 1 / 2, δ = 1 / 64`):
for both `(φ = 0, χ = 0)` and `(φ = 1 / 10, χ = 1 / 10)`, both engines extract positive work
and the monitored efficiency strictly exceeds the unmonitored efficiency (`η^{um} < η^m`). -/
theorem lz_panel_f_small_delta_lt_monitored :
    let β : ℝ := 1 / 2
    let ν₁ : ℝ := 2 / 5
    let ν₂ : ℝ := 9 / 10
    let δ : ℝ := 1 / 64
    let α : ℝ := Real.pi / 3
    (let qM := lzUnmonitoredQM β ν₁ ν₂ δ 0 α 0
     let qW := lzUnmonitoredW β ν₁ ν₂ δ 0 α 0
     let aQM := avgQM β ν₁ ν₂ δ (thetaOf 1 (lzChannel α 0))
     let aW := avgW β ν₁ ν₂ δ δ (thetaOf 1 (lzChannel α 0))
     0 < qM ∧ 0 < qW ∧ 0 < aQM ∧ 0 < aW ∧ qW / qM < aW / aQM) ∧
    (let qM := lzUnmonitoredQM β ν₁ ν₂ δ (1 / 10) α (1 / 10)
     let qW := lzUnmonitoredW β ν₁ ν₂ δ (1 / 10) α (1 / 10)
     let aQM := avgQM β ν₁ ν₂ δ (thetaOf 1 (lzChannel α (1 / 10)))
     let aW := avgW β ν₁ ν₂ δ δ (thetaOf 1 (lzChannel α (1 / 10)))
     0 < qM ∧ 0 < qW ∧ 0 < aQM ∧ 0 < aW ∧ qW / qM < aW / aQM) := by
  exact ⟨lz_panel_f_small_aux (φ := 0) (χ := 0) (by norm_num) (by norm_num) (by norm_num),
    lz_panel_f_small_aux (φ := 1 / 10) (χ := 1 / 10) cos_one_fifth_ge (Real.cos_le_one _)
      (by norm_num)⟩

private lemma lz_panel_f_large_aux {φ χ : ℝ} (hcos_lo : 49 / 50 ≤ Real.cos (φ + χ))
    (hcos_hi : Real.cos (φ + χ) ≤ 1) (hcos_diff : Real.cos (φ - χ) = 1) :
    let β : ℝ := 1 / 2
    let ν₁ : ℝ := 2 / 5
    let ν₂ : ℝ := 9 / 10
    let δ : ℝ := 1 / 2
    let α : ℝ := Real.pi / 3
    let qM := lzUnmonitoredQM β ν₁ ν₂ δ φ α χ
    let qW := lzUnmonitoredW β ν₁ ν₂ δ φ α χ
    0 < qM ∧ 0 < qW ∧ 1 - ν₁ / ν₂ < qW / qM ∧ qW / qM < 1 ∧
      avgW β ν₁ ν₂ δ δ (thetaOf 1 (lzChannel α χ)) < 0 := by
  intro β ν₁ ν₂ δ α qM qW
  obtain ⟨hQM, hQT⟩ :=
    lz_half_pi_div_three_formulas hcos_diff β ν₁ ν₂ (by norm_num [β])
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (by norm_num [β, ν₁])
  have hqM_pos : 0 < qM := by
    dsimp only [qM]; rw [hQM]; dsimp only [ν₂]
    exact mul_pos (mul_pos (by norm_num) ht) (by nlinarith [sqrt3_gt])
  have hqT_neg : lzUnmonitoredQT β ν₁ δ φ α χ < 0 := by
    rw [hQT]; dsimp only [ν₁]; exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) ht) (by linarith)
  have hotto : 1 - ν₁ / ν₂ < qW / qM := by
    rw [lt_div_iff₀ hqM_pos]; dsimp only [qM, qW]; rw [lzUnmonitoredW_def, hQM, hQT]
    have hfac : (1 - ν₁ / ν₂) * (ν₂ * (Real.sqrt 3 / 4 * Real.cos (φ + χ))) <
        ν₂ * (Real.sqrt 3 / 4 * Real.cos (φ + χ)) + ν₁ * (3 / 4 * Real.cos (φ + χ) - 1) := by
      dsimp only [ν₁, ν₂]; nlinarith [sqrt3_gt]
    nlinarith [mul_lt_mul_of_pos_left hfac ht]
  exact ⟨hqM_pos, (div_pos_iff_of_pos_right hqM_pos).mp
      ((by norm_num [ν₁, ν₂] : (0 : ℝ) < 1 - ν₁ / ν₂).trans hotto),
    hotto, by rw [div_lt_one hqM_pos]; dsimp only [qM, qW]; rw [lzUnmonitoredW_def]; linarith,
    avgW_half_neg (by norm_num) (by norm_num)⟩

/-- Panel (f) large-`δ` regime (`ν₁ = 2 / 5, ν₂ = 9 / 10, α = π / 3, β = 1 / 2, δ = 1 / 2`): for
both `(φ = 0, χ = 0)` and `(φ = 1 / 10, χ = 1 / 10)`, the unmonitored efficiency strictly exceeds
the Otto bound (`1 - ν₁ / ν₂ < η^{um} < 1`) while monitored `⟨⟨W⟩⟩ < 0`. -/
theorem lz_panel_f_large_delta_gt_otto :
    let β : ℝ := 1 / 2
    let ν₁ : ℝ := 2 / 5
    let ν₂ : ℝ := 9 / 10
    let δ : ℝ := 1 / 2
    let α : ℝ := Real.pi / 3
    (let qM := lzUnmonitoredQM β ν₁ ν₂ δ 0 α 0
     let qW := lzUnmonitoredW β ν₁ ν₂ δ 0 α 0
     0 < qM ∧ 0 < qW ∧ 1 - ν₁ / ν₂ < qW / qM ∧ qW / qM < 1 ∧
       avgW β ν₁ ν₂ δ δ (thetaOf 1 (lzChannel α 0)) < 0) ∧
    (let qM := lzUnmonitoredQM β ν₁ ν₂ δ (1 / 10) α (1 / 10)
     let qW := lzUnmonitoredW β ν₁ ν₂ δ (1 / 10) α (1 / 10)
     0 < qM ∧ 0 < qW ∧ 1 - ν₁ / ν₂ < qW / qM ∧ qW / qM < 1 ∧
       avgW β ν₁ ν₂ δ δ (thetaOf 1 (lzChannel α (1 / 10))) < 0) := by
  exact ⟨lz_panel_f_large_aux (φ := 0) (χ := 0) (by norm_num) (by norm_num) (by norm_num),
    lz_panel_f_large_aux (φ := 1 / 10) (χ := 1 / 10) cos_one_fifth_ge (Real.cos_le_one _)
      (by norm_num)⟩

end Papers.arxiv_2305_10285
