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

public import Papers.arxiv_2305_10285.Defs

/-!
# Fluctuation Bounds and Eq. (407), Eq. (413), Eq. (526) Repairs

Formalizes Section II.H of El Makouri, Slaoui, and Ahl Laamara (`arXiv:2305.10285v1`):
1. **Symmetric bounds** (Sec. II.H.1): RF identities (Eq. 405, repaired Eq. 407) and literal
   Eq. (407) counterexample; Eq. (413) `condnu` vacuity for `1/2 < δ < 1`
   (`erratum_eq413_condnu_vacuity`, proving `δ < 1 / 2` is necessary); heat-engine, accelerator
   (`sym_rf_accel_lt`, `sym_rf_accel_eq_at_condnu`, `sym_rf_accel_gt_of_condnu_fail`,
   `exists_sym_accel_fluctuation_cases`), and heater bounds (incl. `δ = 1` equality of Eq. 421,
   `sym_rf_heater_eq_at_one`); variance ordering (Eq. 431), fluctuation bounds (Eq. 440), and
   tighter Otto bound (Eqs. 451–475), including standalone `HOPM` without `0 < avgW`
   (`sym_fluctuation_ratio_otto_sq_of_hopm`, `exists_sym_accel_otto_sq_bound`).
2. **Asymmetric bounds** (Sec. II.H.2): symmetrized RF identity (Eq. 484), nonnegativity of
   `asyFactorA` and `asyFactorAAtOne` on `[0, 1]^3` (Eqs. 498–521), `ConNu2` (Eq. 526) and its
   vacuity for `1 < δ + ζ` (`erratum_eq526_connu2_vacuity`), variance ordering (Eq. 531),
   symmetrized ratio bounds (Eqs. 543, 547), and overall asymmetric heat-engine bounds
   (`asy_fluctuation_ratio_bounds_overall_heat_engine`,
   `exists_asy_overall_heat_engine_with_non_engine_branch`) without `δ, ζ < 1 / 2`.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `Papers.arxiv_2305_10285.sym_rf_diff_eq`,
  `Papers.arxiv_2305_10285.sym_rf_diff_eq_repaired`,
  `Papers.arxiv_2305_10285.erratum_eq407_counterexample`,
  `Papers.arxiv_2305_10285.erratum_eq413_condnu_vacuity`,
  `Papers.arxiv_2305_10285.sym_rf_work_ge_heat`,
  `Papers.arxiv_2305_10285.sym_rf_heater_violation`,
  `Papers.arxiv_2305_10285.sym_rf_heater_eq_at_one`,
  `Papers.arxiv_2305_10285.sym_rf_accel_lt`,
  `Papers.arxiv_2305_10285.sym_rf_accel_eq_at_condnu`,
  `Papers.arxiv_2305_10285.sym_rf_accel_gt_of_condnu_fail`,
  `Papers.arxiv_2305_10285.exists_sym_accel_fluctuation_cases`,
  `Papers.arxiv_2305_10285.sym_fluctuation_ratio_bounds`,
  `Papers.arxiv_2305_10285.sym_fluctuation_ratio_otto_sq_of_hopm`,
  `Papers.arxiv_2305_10285.sym_fluctuation_ratio_otto_sq_bound`,
  `Papers.arxiv_2305_10285.exists_sym_accel_otto_sq_bound`
* `Papers.arxiv_2305_10285.asyFactorA`, `Papers.arxiv_2305_10285.asyFactorAAtOne`,
  `Papers.arxiv_2305_10285.asy_rf_diff_eq`, `Papers.arxiv_2305_10285.asyFactorA_nonneg`,
  `Papers.arxiv_2305_10285.erratum_eq526_connu2_vacuity`,
  `Papers.arxiv_2305_10285.asy_fluctuation_ratio_bounds`,
  `Papers.arxiv_2305_10285.asy_fluctuation_ratio_bounds_overall_heat_engine`,
  `Papers.arxiv_2305_10285.asy_fluctuation_ratio_bounds_heat_engine`,
  `Papers.arxiv_2305_10285.exists_asy_overall_heat_engine_with_non_engine_branch`

## Source correspondence & errata
* `ElMakouri-Slaoui-AhlLaamara.tex` Sections II.H.1 and II.H.2.
* **Eq. (407) (`wqh` line 2)**: omits `θ` in `2(1 - 2δ)ν₂ tanh(βν₁)` (`sym_rf_diff_eq_repaired`,
  `erratum_eq407_counterexample`).
* **Eq. (413) (`condnu`) vacuity**: omitting `δ < 1 / 2` makes Eq. (413) hold trivially for
  `1 / 2 < δ < 1`, violating Eqs. (417), (431), and (440) (`erratum_eq413_condnu_vacuity`).
* **Eq. (421) heater boundary**: strict `<` fails at `δ = 1` where equality holds while still a
  heater (`sym_rf_heater_violation`, `sym_rf_heater_le`, `sym_rf_heater_eq_at_one`).
* **Eq. (526) (`ConNu2`) vacuity**: omitting `δ + ζ < 1` makes Eq. (526) hold trivially for
  `1 < δ + ζ`, violating Eqs. (531) and (543) (`erratum_eq526_connu2_vacuity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_10285

/-! ### Hyperbolic-tangent and cycle-parameter helpers -/

private lemma tanh_sq_lt_one (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (sq_pos_of_pos (Real.cosh_pos x))]
  linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_pos (by linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]) (Real.cosh_pos x)

private lemma tanh_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.tanh x ≠ 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have hpos := tanh_pos (neg_pos.mpr h); rw [Real.tanh_neg] at hpos; linarith
  · exact (hx rfl).elim
  · exact (tanh_pos h).ne'

private lemma tanh_half_log_three : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have he_sq : Real.exp (Real.log 3 / 2) * Real.exp (Real.log 3 / 2) = 3 := by
    rw [← Real.exp_add, show Real.log 3 / 2 + Real.log 3 / 2 = Real.log 3 by ring,
      Real.exp_log (by norm_num)]
  have he_pos : 0 < Real.exp (Real.log 3 / 2) := Real.exp_pos _
  generalize Real.exp (Real.log 3 / 2) = e at he_sq he_pos ⊢; field_simp; linarith

private lemma c_asym_eq (δ ζ θ : ℝ) :
    θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ) =
      θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ) := by ring

private lemma c_sym_pos {δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hθ0 : 0 < θ) :
    0 < θ + 2 * δ * (1 - δ) * (1 - 2 * θ) := by
  rw [show θ + 2 * δ * (1 - δ) * (1 - 2 * θ) = θ * (1 - 2 * δ) ^ 2 + 2 * δ * (1 - δ) by ring]
  rcases eq_or_ne (1 - 2 * δ) 0 with h0 | hne
  · have hδh : δ = 1 / 2 := by linarith
    subst hδh; norm_num
  · exact add_pos_of_pos_of_nonneg (mul_pos hθ0 (sq_pos_of_ne_zero hne)) (by nlinarith)

private lemma c_asym_bounds {δ ζ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 ≤ θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ) ∧
      θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ) ≤ 1 := by
  set s := δ + ζ - 2 * δ * ζ
  have hs0 : 0 ≤ s := by
    rw [show s = δ * (1 - ζ) + ζ * (1 - δ) by dsimp [s]; ring]; nlinarith
  have hs1 : s ≤ 1 := by
    have : 1 - s = (1 - δ) * (1 - ζ) + δ * ζ := by dsimp [s]; ring
    nlinarith
  rw [show θ + (1 - 2 * θ) * s = θ * (1 - s) + (1 - θ) * s by ring]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma c_asym_pos {δ ζ θ : ℝ} (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ) (hδζ : δ + ζ < 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    0 < θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ) := by
  set s := δ + ζ - 2 * δ * ζ
  have hs0 : 0 ≤ s := by
    rw [show s = δ * (1 - ζ) + ζ * (1 - δ) by dsimp [s]; ring]; nlinarith
  have h1s : 0 < 1 - s := by
    have : 1 - s = (1 - δ - ζ) + 2 * δ * ζ := by dsimp [s]; ring
    nlinarith
  rw [show θ + (1 - 2 * θ) * s = θ * (1 - s) + (1 - θ) * s by ring]
  exact add_pos_of_pos_of_nonneg (mul_pos hθ0 h1s) (mul_nonneg (by linarith) hs0)

private lemma one_sub_c_asym_tanh_sq_pos {β ν₁ δ ζ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 < 1 - (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * Real.tanh (β * ν₁) ^ 2 := by
  have ⟨hc0, hc1⟩ := c_asym_bounds hδ0 hδ1 hζ0 hζ1 hθ0 hθ1
  have ht1 := tanh_sq_lt_one (β * ν₁); have ht0 : 0 ≤ Real.tanh (β * ν₁) ^ 2 := sq_nonneg _
  nlinarith

private lemma varQM_pos {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hν₂ : ν₂ ≠ 0) : 0 < varQM β ν₁ ν₂ δ θ := by
  rw [varQM_def]
  have h1 : (1 - 2 * δ) ^ 2 * θ ≤ 1 :=
    (mul_le_of_le_one_left hθ0.le (by nlinarith : (1 - 2 * δ) ^ 2 ≤ 1)).trans hθ1
  have hlt : 0 < 1 - (1 - 2 * δ) ^ 2 * θ * Real.tanh (β * ν₁) ^ 2 := by
    nlinarith [mul_le_of_le_one_left (sq_nonneg (Real.tanh (β * ν₁))) h1, tanh_sq_lt_one (β * ν₁)]
  rw [show -4 * θ * ν₂ ^ 2 * (-1 + (1 - 2 * δ) ^ 2 * θ * Real.tanh (β * ν₁) ^ 2) =
    4 * θ * ν₂ ^ 2 * (1 - (1 - 2 * δ) ^ 2 * θ * Real.tanh (β * ν₁) ^ 2) by ring]
  exact mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hν₂)) hlt

private lemma rf_cross_to_ratio {vW aW vQ aQ η : ℝ} (hvQ : 0 < vQ) (haW : aW ≠ 0)
    (haQ : aQ ≠ 0) (hη : aW / aQ = η) (hrf : vQ / aQ ^ 2 ≤ vW / aW ^ 2) :
    η ^ 2 ≤ vW / vQ := by
  rw [← hη, div_pow, div_le_div_iff₀ (sq_pos_of_ne_zero haQ) hvQ]
  have h := mul_le_mul_of_nonneg_right hrf
    (mul_pos (sq_pos_of_ne_zero haW) (sq_pos_of_ne_zero haQ)).le
  rw [show vQ / aQ ^ 2 * (aW ^ 2 * aQ ^ 2) = vQ * aW ^ 2 by field_simp,
    show vW / aW ^ 2 * (aW ^ 2 * aQ ^ 2) = vW * aQ ^ 2 by field_simp] at h
  linarith

/-- Symmetric efficiency `symEta` equals `avgW / avgQM` whenever `avgQM ≠ 0`. -/
theorem symEta_eq_avgW_div_avgQM {β ν₁ ν₂ δ θ : ℝ} (hQM : avgQM β ν₁ ν₂ δ θ ≠ 0) :
    avgW β ν₁ ν₂ δ δ θ / avgQM β ν₁ ν₂ δ θ = symEta ν₁ ν₂ δ θ := by
  rw [avgQM_def] at hQM; rw [avgW_def, avgQM_def, symEta_def]
  generalize Real.tanh (β * ν₁) = t at hQM ⊢
  have hδ : 1 - 2 * δ ≠ 0 := fun h ↦ hQM (by simp [h])
  have hθ : θ ≠ 0 := fun h ↦ hQM (by simp [h])
  have hν₂ : ν₂ ≠ 0 := fun h ↦ hQM (by simp [h])
  have ht : t ≠ 0 := fun h ↦ hQM (by simp [h])
  field_simp; ring

/-- Asymmetric efficiency `asyEta` equals `(avgW_F + avgW_B) / (avgQM_F + avgQM_B)`. -/
theorem asyEta_eq_avgW_sum_div_avgQM_sum {β ν₁ ν₂ δ ζ θ : ℝ}
    (hQM : avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ ≠ 0) :
    (avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ) /
        (avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ) =
      asyEta ν₁ ν₂ δ ζ θ := by
  rw [avgQM_def, avgQM_def] at hQM; rw [avgW_def, avgW_def, avgQM_def, avgQM_def, asyEta_def]
  generalize Real.tanh (β * ν₁) = t at hQM ⊢
  rw [show 2 * (1 - 2 * δ) * θ * ν₂ * t + 2 * (1 - 2 * ζ) * θ * ν₂ * t =
    4 * (1 - δ - ζ) * θ * ν₂ * t by ring] at hQM ⊢
  have hu : 1 - δ - ζ ≠ 0 := fun h ↦ hQM (by simp [h])
  have hθ : θ ≠ 0 := fun h ↦ hQM (by simp [h])
  have hν₂ : ν₂ ≠ 0 := fun h ↦ hQM (by simp [h])
  have ht : t ≠ 0 := fun h ↦ hQM (by simp [h])
  field_simp; ring

/-! ### Part 1: Symmetric fluctuation ratio bounds (Section II.H.1) -/

private lemma sym_denom_nonzero {β ν₁ ν₂ δ θ : ℝ} (hQM : avgQM β ν₁ ν₂ δ θ ≠ 0)
    (hW : avgW β ν₁ ν₂ δ δ θ ≠ 0) :
    1 - 2 * δ ≠ 0 ∧ θ ≠ 0 ∧ ν₂ ≠ 0 ∧ Real.tanh (β * ν₁) ≠ 0 ∧
      (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ - θ * (1 - 2 * δ) * ν₂ ≠ 0 := by
  rw [avgQM_def] at hQM; rw [avgW_def] at hW
  refine ⟨fun h ↦ hQM (by simp [h]), fun h ↦ hQM (by simp [h]),
    fun h ↦ hQM (by simp [h]), fun h ↦ hQM (by simp [h]), fun h ↦ hW ?_⟩
  rw [show (1 - 2 * δ) * θ * ν₂ - (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ)) * ν₁ =
    -(((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ - θ * (1 - 2 * δ) * ν₂)) by ring, h]; simp

/-- Exact relative-fluctuation difference identity for the symmetric Otto cycle
(Eq. 405, `wqh` line 1). -/
theorem sym_rf_diff_eq {β ν₁ ν₂ δ θ : ℝ} (hQM : avgQM β ν₁ ν₂ δ θ ≠ 0)
    (hW : avgW β ν₁ ν₂ δ δ θ ≠ 0) :
    varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 -
        varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 =
      2 * (1 - δ) * δ * ν₁ *
          (-((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁) + 2 * θ * (1 - 2 * δ) * ν₂) *
          (Real.tanh (β * ν₁))⁻¹ ^ 2 /
        (θ * (1 - 2 * δ) ^ 2 *
          ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ - θ * (1 - 2 * δ) * ν₂) ^ 2) := by
  obtain ⟨hδ, hθ, _, ht, hwf⟩ := sym_denom_nonzero hQM hW
  have haw2 : avgW β ν₁ ν₂ δ δ θ ^ 2 ≠ 0 := pow_ne_zero 2 hW
  have haqm2 : avgQM β ν₁ ν₂ δ θ ^ 2 ≠ 0 := pow_ne_zero 2 hQM
  have hrhs : θ * (1 - 2 * δ) ^ 2 *
      ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ - θ * (1 - 2 * δ) * ν₂) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hθ (pow_ne_zero 2 hδ)) (pow_ne_zero 2 hwf)
  rw [div_sub_div _ _ haw2 haqm2, inv_pow, ← div_eq_mul_inv, div_div,
    div_eq_div_iff (mul_ne_zero haw2 haqm2) (mul_ne_zero (pow_ne_zero 2 ht) hrhs),
    varW_def, avgW_def, varQM_def, avgQM_def]
  generalize Real.tanh (β * ν₁) = t at *; ring

/-- Repaired Eq. (407) (`wqh` line 2) with the omitted factor `θ` restored inside
`avgW + 2 * (1 - 2 * δ) * θ * ν₂ * tanh(β * ν₁)`. -/
theorem sym_rf_diff_eq_repaired {β ν₁ ν₂ δ θ : ℝ} (hQM : avgQM β ν₁ ν₂ δ θ ≠ 0)
    (hW : avgW β ν₁ ν₂ δ δ θ ≠ 0) :
    varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 -
        varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 =
      (1 - δ) * δ * ν₁ *
          (avgW β ν₁ ν₂ δ δ θ + 2 * (1 - 2 * δ) * θ * ν₂ * Real.tanh (β * ν₁)) *
          (Real.tanh (β * ν₁))⁻¹ ^ 3 /
        (θ * (1 - 2 * δ) ^ 2 *
          ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ - θ * (1 - 2 * δ) * ν₂) ^ 2) := by
  rw [sym_rf_diff_eq hQM hW]
  obtain ⟨hδ, hθ, _, ht, hwf⟩ := sym_denom_nonzero hQM hW
  have hrhs : θ * (1 - 2 * δ) ^ 2 *
      ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ - θ * (1 - 2 * δ) * ν₂) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hθ (pow_ne_zero 2 hδ)) (pow_ne_zero 2 hwf)
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_div,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 ht) hrhs) (mul_ne_zero (pow_ne_zero 3 ht) hrhs),
    avgW_def]
  generalize Real.tanh (β * ν₁) = t at *; ring

/-- Refutation of the literal un-repaired Eq. (407) missing `θ` in `2(1 - 2δ)ν₂ tanh(βν₁)`,
evaluated at a strict symmetric heat-engine point (`β = 1, ν₁ = 1, ν₂ = 3, δ = 1/4, θ = 1/2`). -/
theorem erratum_eq407_counterexample :
    ∃ β ν₁ ν₂ δ θ : ℝ,
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ 0 < δ ∧ δ < 1 / 2 ∧ 0 < θ ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 -
          varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 ≠
        (1 - δ) * δ * ν₁ *
            (avgW β ν₁ ν₂ δ δ θ + 2 * (1 - 2 * δ) * ν₂ * Real.tanh (β * ν₁)) *
            (Real.tanh (β * ν₁))⁻¹ ^ 3 /
          (θ * (1 - 2 * δ) ^ 2 *
            ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ - θ * (1 - 2 * δ) * ν₂) ^ 2) := by
  have ht : 0 < Real.tanh (1 : ℝ) := tanh_pos one_pos
  refine ⟨1, 1, 3, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [avgQM_def]; norm_num; exact ht
  · rw [avgQT_def]; norm_num; exact ht
  · rw [avgW_def]; norm_num; exact ht
  · have hQM : avgQM 1 1 3 (1 / 4) (1 / 2) ≠ 0 := by rw [avgQM_def]; norm_num; exact ht.ne'
    have hW : avgW 1 1 3 (1 / 4) (1 / 4) (1 / 2) ≠ 0 := by rw [avgW_def]; norm_num; exact ht.ne'
    rw [sym_rf_diff_eq hQM hW, avgW_def]; norm_num at ht ⊢
    generalize Real.tanh (1 : ℝ) = t at ht ⊢; intro heq
    have h48 : (48 : ℝ) * t⁻¹ ^ 2 = 84 * t⁻¹ ^ 2 := by field_simp [ht.ne'] at heq; linarith
    nlinarith [sq_pos_of_pos (inv_pos.mpr ht)]

private lemma sym_condnu_props {ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hν₁ : 0 < ν₁)
    (hcond : ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (2 * (1 - 2 * δ) * θ)) * ν₁ ≤ ν₂) :
    0 < 1 - 2 * δ ∧ 0 < ν₂ ∧
      (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ ≤ 2 * (1 - 2 * δ) * θ * ν₂ := by
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have hc_pos := c_sym_pos hδ0 (by linarith) hθ0
  have hden : 0 < 2 * (1 - 2 * δ) * θ := by positivity
  have hmul : (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ ≤ 2 * (1 - 2 * δ) * θ * ν₂ := by
    have := mul_le_mul_of_nonneg_left hcond hden.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hden.ne'] at this
  exact ⟨h12δ, by linarith [mul_pos (div_pos hc_pos hden) hν₁], hmul⟩

/-- Relative-fluctuation ordering (Eqs. 417 `mqcqhw` and 425) under threshold Eq. (413)
`condnu` and `0 ≤ δ < 1 / 2` (see `erratum_eq413_condnu_vacuity` showing `δ < 1 / 2` is
necessary, and `sym_rf_heater_eq_at_one` for the `δ = 1` heater boundary of Eq. 421). -/
theorem sym_rf_work_ge_heat {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : β ≠ 0) (hν₁ : 0 < ν₁)
    (hcond : ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (2 * (1 - 2 * δ) * θ)) * ν₁ ≤ ν₂)
    (hW : avgW β ν₁ ν₂ δ δ θ ≠ 0) :
    varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 ≤ varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 ∧
      symEta ν₁ ν₂ δ θ ^ 2 ≤ varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ := by
  obtain ⟨h12δ, hν₂, hmul⟩ := sym_condnu_props hδ0 hδhalf hθ0 hν₁ hcond
  have ht : Real.tanh (β * ν₁) ≠ 0 := tanh_ne_zero (mul_ne_zero hβ hν₁.ne')
  have hQM : avgQM β ν₁ ν₂ δ θ ≠ 0 := by rw [avgQM_def]; positivity
  have hrf : varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 ≤
      varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 := by
    have h0 : 0 ≤ varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 -
        varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 := by
      rw [sym_rf_diff_eq hQM hW]
      exact div_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hδ0) hν₁.le)
        (by linarith)) (sq_nonneg _)) (by positivity)
    linarith
  exact ⟨hrf, rf_cross_to_ratio (varQM_pos hδ0 (by linarith) hθ0 hθ1 hν₂.ne') hW hQM
    (symEta_eq_avgW_div_avgQM hQM) hrf⟩

private lemma heater_core {β ν₁ ν₂ δ θ : ℝ} (hδhalf : 1 / 2 < δ) (hδ1 : δ ≤ 1)
    (hθ0 : 0 < θ) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    avgQM β ν₁ ν₂ δ θ < 0 ∧ avgQT β ν₁ δ δ θ < 0 ∧ avgW β ν₁ ν₂ δ δ θ < 0 ∧
      varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 -
          varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 =
        2 * (1 - δ) * δ * ν₁ *
            (-((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁) + 2 * θ * (1 - 2 * δ) * ν₂) *
            (Real.tanh (β * ν₁))⁻¹ ^ 2 /
          (θ * (1 - 2 * δ) ^ 2 *
            ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ - θ * (1 - 2 * δ) * ν₂) ^ 2) ∧
      0 < θ * (1 - 2 * δ) ^ 2 *
        ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ - θ * (1 - 2 * δ) * ν₂) ^ 2 ∧
      (-((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁) + 2 * θ * (1 - 2 * δ) * ν₂) < 0 ∧
      0 < (Real.tanh (β * ν₁))⁻¹ ^ 2 := by
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos (mul_pos hβ hν₁)
  have h12δ : 1 - 2 * δ < 0 := by linarith
  have hc_pos := c_sym_pos (by linarith) hδ1 hθ0
  have hθ12ν : θ * (1 - 2 * δ) * ν₂ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hθ0 h12δ) hν₂
  have hqm : avgQM β ν₁ ν₂ δ θ < 0 := by
    rw [avgQM_def]; exact mul_neg_of_neg_of_pos (by linarith) ht
  have hqt : avgQT β ν₁ δ δ θ < 0 := by
    rw [avgQT_def, show θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ) =
      θ + 2 * δ * (1 - δ) * (1 - 2 * θ) by ring]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hν₁) ht
  have hw : avgW β ν₁ ν₂ δ δ θ < 0 := by
    rw [avgW_def, show (1 - 2 * δ) * θ * ν₂ - (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ)) * ν₁ =
      θ * (1 - 2 * δ) * ν₂ - (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ by ring]
    exact mul_neg_of_neg_of_pos (by nlinarith) ht
  have hfac : 0 < (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ - θ * (1 - 2 * δ) * ν₂ := by nlinarith
  exact ⟨hqm, hqt, hw, sym_rf_diff_eq hqm.ne hw.ne,
    mul_pos (mul_pos hθ0 (sq_pos_of_neg h12δ)) (sq_pos_of_pos hfac),
    by nlinarith, sq_pos_of_pos (inv_pos.mpr ht)⟩

/-- Weak heater bound for `1/2 < δ ≤ 1`: `varW / avgW^2 ≤ varQM / avgQM^2`. -/
theorem sym_rf_heater_le {β ν₁ ν₂ δ θ : ℝ} (hδhalf : 1 / 2 < δ) (hδ1 : δ ≤ 1)
    (hθ0 : 0 < θ) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    avgQM β ν₁ ν₂ δ θ < 0 ∧ avgQT β ν₁ δ δ θ < 0 ∧ avgW β ν₁ ν₂ δ δ θ < 0 ∧
      varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 ≤
        varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 := by
  rcases heater_core hδhalf hδ1 hθ0 hβ hν₁ hν₂ with ⟨hqm, hqt, hw, hdiff, hden, hnum, hinv⟩
  have h0 : 0 ≤ 2 * (1 - δ) * δ * ν₁ :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hν₁.le
  have hle := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h0 hnum.le) hinv.le) hden.le
  rw [← hdiff] at hle; exact ⟨hqm, hqt, hw, by linarith⟩

/-- Strict heater violation (Eq. 421) for `1/2 < δ < 1`:
`varW / avgW^2 < varQM / avgQM^2`. -/
theorem sym_rf_heater_violation {β ν₁ ν₂ δ θ : ℝ} (hδhalf : 1 / 2 < δ) (hδ1 : δ < 1)
    (hθ0 : 0 < θ) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    avgQM β ν₁ ν₂ δ θ < 0 ∧ avgQT β ν₁ δ δ θ < 0 ∧ avgW β ν₁ ν₂ δ δ θ < 0 ∧
      varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 <
        varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 := by
  rcases heater_core hδhalf hδ1.le hθ0 hβ hν₁ hν₂ with ⟨hqm, hqt, hw, hdiff, hden, hnum, hinv⟩
  have h0 : 0 < 2 * (1 - δ) * δ * ν₁ := mul_pos (mul_pos (by linarith) (by linarith)) hν₁
  have hlt :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h0 hnum) hinv) hden
  rw [← hdiff] at hlt; exact ⟨hqm, hqt, hw, by linarith⟩

/-- Boundary refinement of Eq. (421): at `δ = 1` the symmetric system is still a heater, yet
`varW / avgW^2 = varQM / avgQM^2`. -/
theorem sym_rf_heater_eq_at_one {β ν₁ ν₂ θ : ℝ} (hθ0 : 0 < θ) (hβ : 0 < β) (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) :
    avgQM β ν₁ ν₂ 1 θ < 0 ∧ avgQT β ν₁ 1 1 θ < 0 ∧ avgW β ν₁ ν₂ 1 1 θ < 0 ∧
      varW β ν₁ ν₂ 1 1 θ / avgW β ν₁ ν₂ 1 1 θ ^ 2 =
        varQM β ν₁ ν₂ 1 θ / avgQM β ν₁ ν₂ 1 θ ^ 2 := by
  rcases heater_core (by norm_num) le_rfl hθ0 hβ hν₁ hν₂ with ⟨hqm, hqt, hw, hdiff, _, _, _⟩
  simp only [sub_self, mul_zero, zero_mul, zero_div] at hdiff; exact ⟨hqm, hqt, hw, by linarith⟩

/-- Exact variance-difference identity for the symmetric cycle (Eq. 431 `34R`). -/
theorem sym_var_diff_eq (β ν₁ ν₂ δ θ : ℝ) :
    varQM β ν₁ ν₂ δ θ - varW β ν₁ ν₂ δ δ θ =
      4 * ν₁ *
        (2 * δ ^ 2 * (-1 + 2 * θ) * ν₁ + θ * (ν₁ - 2 * ν₂) +
          2 * δ * (ν₁ - 2 * θ * ν₁ + 2 * θ * ν₂)) *
        (-1 + (θ + 2 * (-1 + δ) * δ * (-1 + 2 * θ)) * Real.tanh (β * ν₁) ^ 2) := by
  rw [varQM_def, varW_def]; ring

/-- `coth` form of Eq. (431) (`34R`) when `Real.tanh (β * ν₁) ≠ 0`. -/
theorem sym_var_diff_eq_coth {β ν₁ ν₂ δ θ : ℝ} (ht : Real.tanh (β * ν₁) ≠ 0) :
    varQM β ν₁ ν₂ δ θ - varW β ν₁ ν₂ δ δ θ =
      4 * ν₁ *
        (avgW β ν₁ ν₂ δ δ θ +
          (θ + 2 * (-1 + δ) * δ * (-1 + 2 * θ)) * ν₁ * Real.tanh (β * ν₁)) *
        (1 - (θ + 2 * (-1 + δ) * δ * (-1 + 2 * θ)) * Real.tanh (β * ν₁) ^ 2) *
        (Real.tanh (β * ν₁))⁻¹ := by
  rw [sym_var_diff_eq, avgW_def]; generalize Real.tanh (β * ν₁) = t at ht ⊢; field_simp; ring

private lemma sym_var_pos2 (β ν₁ : ℝ) {δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    0 < 1 - (θ + 2 * (-1 + δ) * δ * (-1 + 2 * θ)) * Real.tanh (β * ν₁) ^ 2 := by
  rw [show θ + 2 * (-1 + δ) * δ * (-1 + 2 * θ) = θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ) by ring]
  exact one_sub_c_asym_tanh_sq_pos hδ0 (by linarith) hδ0 (by linarith) hθ0.le hθ1

/-- Variance ordering `varW ≤ varQM` under threshold Eq. (413) `condnu` and `0 ≤ δ < 1 / 2`
(see `erratum_eq413_condnu_vacuity` showing `δ < 1 / 2` is necessary). -/
theorem sym_var_work_le_heat (β : ℝ) {ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hν₁ : 0 ≤ ν₁)
    (hcond : ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (2 * (1 - 2 * δ) * θ)) * ν₁ ≤ ν₂) :
    varW β ν₁ ν₂ δ δ θ ≤ varQM β ν₁ ν₂ δ θ := by
  have hden : 0 < 2 * (1 - 2 * δ) * θ := by nlinarith
  have hmul : (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ ≤ 2 * (1 - 2 * δ) * θ * ν₂ := by
    have := mul_le_mul_of_nonneg_left hcond hden.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hden.ne'] at this
  have hfac1 : 2 * δ ^ 2 * (-1 + 2 * θ) * ν₁ + θ * (ν₁ - 2 * ν₂) +
      2 * δ * (ν₁ - 2 * θ * ν₁ + 2 * θ * ν₂) ≤ 0 := by linarith
  have hpos2 := sym_var_pos2 β ν₁ hδ0 hδhalf hθ0 hθ1
  rw [← sub_nonneg, sym_var_diff_eq]
  exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac1)
    (by linarith)

private lemma sym_avgW_pos_imp_condnu {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁)
    (hW : 0 < avgW β ν₁ ν₂ δ δ θ) :
    ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (2 * (1 - 2 * δ) * θ)) * ν₁ < ν₂ ∧
      ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / ((1 - 2 * δ) * θ)) * ν₁ < ν₂ ∧ ν₁ < ν₂ := by
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos (mul_pos hβ hν₁)
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have hc_pos := c_sym_pos hδ0 (by linarith) hθ0
  rw [avgW_def] at hW
  have hcore : (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ < (1 - 2 * δ) * θ * ν₂ := by
    rw [show 2 * ((1 - 2 * δ) * θ * ν₂ - (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ)) * ν₁) *
      Real.tanh (β * ν₁) = 2 * ((1 - 2 * δ) * θ * ν₂ -
        (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁) * Real.tanh (β * ν₁) by ring] at hW
    nlinarith
  have hden1 : 0 < (1 - 2 * δ) * θ := mul_pos h12δ hθ0
  have hcond_full : ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / ((1 - 2 * δ) * θ)) * ν₁ < ν₂ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden1]; linarith
  have hcond_half :
      ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (2 * (1 - 2 * δ) * θ)) * ν₁ < ν₂ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hc_pos hν₁]
  have hge1 : (1 - 2 * δ) * θ ≤ θ + 2 * δ * (1 - δ) * (1 - 2 * θ) := by
    linarith [show θ + 2 * δ * (1 - δ) * (1 - 2 * θ) - (1 - 2 * δ) * θ =
      2 * δ * ((1 - δ) * (1 - θ) + δ * θ) by ring,
      mul_nonneg (by linarith : 0 ≤ 2 * δ) (by nlinarith : 0 ≤ (1 - δ) * (1 - θ) + δ * θ)]
  exact ⟨hcond_half, hcond_full, by nlinarith [mul_le_mul_of_nonneg_right hge1 hν₁.le]⟩

/-- Strict variance ordering `varW < varQM` in the symmetric heat-engine regime. -/
theorem sym_var_work_lt_heat {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁)
    (hW : 0 < avgW β ν₁ ν₂ δ δ θ) :
    varW β ν₁ ν₂ δ δ θ < varQM β ν₁ ν₂ δ θ := by
  have ⟨hcond, _, _⟩ := sym_avgW_pos_imp_condnu hδ0 hδhalf hθ0 hθ1 hβ hν₁ hW
  have hden : 0 < 2 * (1 - 2 * δ) * θ := by nlinarith
  have hmul : (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ < 2 * (1 - 2 * δ) * θ * ν₂ := by
    have := mul_lt_mul_of_pos_left hcond hden
    rwa [← mul_assoc, mul_div_cancel₀ _ hden.ne'] at this
  have hfac1 : 2 * δ ^ 2 * (-1 + 2 * θ) * ν₁ + θ * (ν₁ - 2 * ν₂) +
      2 * δ * (ν₁ - 2 * θ * ν₁ + 2 * θ * ν₂) < 0 := by linarith
  have hpos2 := sym_var_pos2 β ν₁ hδ0 hδhalf hθ0 hθ1
  rw [← sub_pos, sym_var_diff_eq]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) hfac1) (by linarith)

/-- Symmetric fluctuation ratio bounds (Eq. 440 `UppLo`): `symEta^2 ≤ varW / varQM ≤ 1`
under threshold Eq. (413) `condnu` and `0 ≤ δ < 1 / 2` (see `erratum_eq413_condnu_vacuity`
showing `δ < 1 / 2` is necessary, and `sym_rf_heater_eq_at_one` for Eq. 421 at `δ = 1`). -/
theorem sym_fluctuation_ratio_bounds {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : β ≠ 0) (hν₁ : 0 < ν₁)
    (hcond : ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (2 * (1 - 2 * δ) * θ)) * ν₁ ≤ ν₂)
    (hW : avgW β ν₁ ν₂ δ δ θ ≠ 0) :
    symEta ν₁ ν₂ δ θ ^ 2 ≤ varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ ∧
      varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ ≤ 1 := by
  have ⟨_, hlo⟩ := sym_rf_work_ge_heat hδ0 hδhalf hθ0 hθ1 hβ hν₁ hcond hW
  have ⟨_, hν₂, _⟩ := sym_condnu_props hδ0 hδhalf hθ0 hν₁ hcond
  exact ⟨hlo, (div_le_one (varQM_pos hδ0 (by linarith) hθ0 hθ1 hν₂.ne')).mpr
    (sym_var_work_le_heat β hδ0 hδhalf hθ0 hθ1 hν₁.le hcond)⟩

/-- Vacuity counterexample to literal Eq. (413) `condnu` without `δ < 1 / 2`: for
`1 / 2 < δ < 1`, the literal inequality `condnu * ν₁ ≤ ν₂` holds trivially (since `1 - 2 * δ < 0`
makes the left-hand side negative), while all three conclusions of Eqs. (417), (431), and (440)
fail (`varW / avgW^2 < varQM / avgQM^2`, `varQM < varW`, and `1 < varW / varQM`). -/
theorem erratum_eq413_condnu_vacuity :
    ∃ β ν₁ ν₂ δ θ : ℝ,
      0 < β ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ 1 / 2 < δ ∧ δ < 1 ∧ 0 < θ ∧ θ ≤ 1 ∧
      ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (2 * (1 - 2 * δ) * θ)) * ν₁ ≤ ν₂ ∧
      varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 <
        varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 ∧
      varQM β ν₁ ν₂ δ θ < varW β ν₁ ν₂ δ δ θ ∧
      1 < varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ := by
  refine ⟨Real.log 3 / 2, 1, 1, 3 / 4, 1 / 2,
    div_pos (Real.log_pos (by norm_num)) (by norm_num),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_⟩ <;>
  · simp only [varW_def, avgW_def, varQM_def, avgQM_def, mul_one, tanh_half_log_three]
    norm_num

/-- Strict upper bound `varW / varQM < 1` in the symmetric heat-engine regime (Eq. 440). -/
theorem sym_fluctuation_ratio_bounds_heat_engine {β ν₁ ν₂ δ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁)
    (hW : 0 < avgW β ν₁ ν₂ δ δ θ) :
    symEta ν₁ ν₂ δ θ ^ 2 ≤ varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ ∧
      varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ < 1 := by
  have ⟨hcond, _, hν⟩ := sym_avgW_pos_imp_condnu hδ0 hδhalf hθ0 hθ1 hβ hν₁ hW
  have ⟨_, hlo⟩ := sym_rf_work_ge_heat hδ0 hδhalf hθ0 hθ1 hβ.ne' hν₁ hcond.le hW.ne'
  exact ⟨hlo, (div_lt_one (varQM_pos hδ0 (by linarith) hθ0 hθ1 (by linarith))).mpr
    (sym_var_work_lt_heat hδ0 hδhalf hθ0 hθ1 hβ hν₁ hW)⟩

private lemma sym_avgQT_neg {β ν₁ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hθ0 : 0 < θ) (hβ : 0 < β) (hν₁ : 0 < ν₁) : avgQT β ν₁ δ δ θ < 0 := by
  have hc_pos := c_sym_pos hδ0 hδ1 hθ0
  rw [avgQT_def, show θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ) =
    θ + 2 * δ * (1 - δ) * (1 - 2 * θ) by ring]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hν₁)
    (tanh_pos (mul_pos hβ hν₁))

/-- Symmetric accelerator regime (`0 ≤ δ < 1 / 2`, `condnu < ν₂`, `avgW < 0`, Sec. II.H.1
lines 419–423, 442–444): the cycle operates as an accelerator (`0 < avgQM`, `avgQT < 0`,
`avgW < 0`) with `varW / varQM < 1`, and for `0 < δ`, strict orderings
`varQM / avgQM^2 < varW / avgW^2` and `symEta^2 < varW / varQM < 1`. -/
theorem sym_rf_accel_lt {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁)
    (hcond : ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (2 * (1 - 2 * δ) * θ)) * ν₁ < ν₂)
    (hW : avgW β ν₁ ν₂ δ δ θ < 0) :
    (0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ avgW β ν₁ ν₂ δ δ θ < 0) ∧
      varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ < 1 ∧
      (0 < δ →
        varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 <
          varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 ∧
        symEta ν₁ ν₂ δ θ ^ 2 < varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ ∧
        varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ < 1) := by
  obtain ⟨h12δ, hν₂, _⟩ := sym_condnu_props hδ0 hδhalf hθ0 hν₁ hcond.le
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos (mul_pos hβ hν₁)
  have hqm : 0 < avgQM β ν₁ ν₂ δ θ := by rw [avgQM_def]; positivity
  have hqt := sym_avgQT_neg hδ0 (by linarith) hθ0 hβ hν₁
  have hden : 0 < 2 * (1 - 2 * δ) * θ := by positivity
  have hmul : (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ < 2 * (1 - 2 * δ) * θ * ν₂ := by
    have := mul_lt_mul_of_pos_left hcond hden
    rwa [← mul_assoc, mul_div_cancel₀ _ hden.ne'] at this
  have hvqm : 0 < varQM β ν₁ ν₂ δ θ := varQM_pos hδ0 (by linarith) hθ0 hθ1 hν₂.ne'
  have hvar_lt : varW β ν₁ ν₂ δ δ θ < varQM β ν₁ ν₂ δ θ := by
    have hfac1 : 2 * δ ^ 2 * (-1 + 2 * θ) * ν₁ + θ * (ν₁ - 2 * ν₂) +
        2 * δ * (ν₁ - 2 * θ * ν₁ + 2 * θ * ν₂) < 0 := by linarith
    have hpos2 := sym_var_pos2 β ν₁ hδ0 hδhalf hθ0 hθ1
    rw [← sub_pos, sym_var_diff_eq]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) hfac1) (by linarith)
  have hlt1 : varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ < 1 := (div_lt_one hvqm).mpr hvar_lt
  refine ⟨⟨hqm, hqt, hW⟩, hlt1, fun hδpos ↦ ?_⟩
  have hrf_lt : varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 <
      varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 := by
    have h0 : 0 < varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 -
        varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 := by
      rw [sym_rf_diff_eq hqm.ne' hW.ne]
      have hfac : (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ - θ * (1 - 2 * δ) * ν₂ ≠ 0 :=
        (sym_denom_nonzero hqm.ne' hW.ne).2.2.2.2
      have hnum1 : 0 < -((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁) +
          2 * θ * (1 - 2 * δ) * ν₂ := by linarith
      exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
        (by linarith)) hδpos) hν₁) hnum1) (sq_pos_of_pos (inv_pos.mpr ht)))
        (mul_pos (mul_pos hθ0 (sq_pos_of_pos h12δ)) (sq_pos_of_ne_zero hfac))
    linarith
  have heta_lt : symEta ν₁ ν₂ δ θ ^ 2 < varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ := by
    rw [← symEta_eq_avgW_div_avgQM hqm.ne', div_pow, div_lt_div_iff₀ (sq_pos_of_pos hqm) hvqm]
    have h := mul_lt_mul_of_pos_right hrf_lt (mul_pos (sq_pos_of_neg hW) (sq_pos_of_pos hqm))
    rw [show varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 *
          (avgW β ν₁ ν₂ δ δ θ ^ 2 * avgQM β ν₁ ν₂ δ θ ^ 2) =
        varQM β ν₁ ν₂ δ θ * avgW β ν₁ ν₂ δ δ θ ^ 2 by field_simp [hqm.ne'],
      show varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 *
          (avgW β ν₁ ν₂ δ δ θ ^ 2 * avgQM β ν₁ ν₂ δ θ ^ 2) =
        varW β ν₁ ν₂ δ δ θ * avgQM β ν₁ ν₂ δ θ ^ 2 by field_simp [hW.ne]] at h
    linarith
  exact ⟨hrf_lt, heta_lt, hlt1⟩

/-- Boundary equality in the symmetric accelerator regime at Eq. (413) `condnu`: when
`0 < δ < 1 / 2` and `ν₂ = condnu * ν₁`, the cycle is an accelerator with
`varQM / avgQM^2 = varW / avgW^2`, `varW / varQM = 1`, and `varW = varQM`. -/
theorem sym_rf_accel_eq_at_condnu {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁)
    (hcond : ν₂ = ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (2 * (1 - 2 * δ) * θ)) * ν₁) :
    (0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ avgW β ν₁ ν₂ δ δ θ < 0) ∧
      varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 =
        varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 ∧
      varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ = 1 ∧
      varW β ν₁ ν₂ δ δ θ = varQM β ν₁ ν₂ δ θ := by
  obtain ⟨h12δ, hν₂, _⟩ := sym_condnu_props hδ0.le hδhalf hθ0 hν₁ hcond.ge
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos (mul_pos hβ hν₁)
  have hqm : 0 < avgQM β ν₁ ν₂ δ θ := by rw [avgQM_def]; positivity
  have hqt := sym_avgQT_neg hδ0.le (by linarith) hθ0 hβ hν₁
  have hden : 0 < 2 * (1 - 2 * δ) * θ := by positivity
  have hmul : (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ = 2 * (1 - 2 * δ) * θ * ν₂ := by
    have := congrArg (fun x ↦ (2 * (1 - 2 * δ) * θ) * x) hcond
    rwa [← mul_assoc, mul_div_cancel₀ _ hden.ne', eq_comm] at this
  have hw : avgW β ν₁ ν₂ δ δ θ < 0 := by
    rw [avgW_def, show 2 * ((1 - 2 * δ) * θ * ν₂ -
        (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ)) * ν₁) * Real.tanh (β * ν₁) =
      (2 * (1 - 2 * δ) * θ * ν₂ - 2 * ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁)) *
        Real.tanh (β * ν₁) by ring, hmul]
    have hneg : 2 * (1 - 2 * δ) * θ * ν₂ - 2 * (2 * (1 - 2 * δ) * θ * ν₂) < 0 := by
      nlinarith [mul_pos (mul_pos h12δ hθ0) hν₂]
    exact mul_neg_of_neg_of_pos hneg ht
  have hvqm : 0 < varQM β ν₁ ν₂ δ θ := varQM_pos hδ0.le (by linarith) hθ0 hθ1 hν₂.ne'
  have hrf_eq : varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 =
      varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 := by
    have hdiff := sym_rf_diff_eq hqm.ne' hw.ne
    have hzero : -((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁) + 2 * θ * (1 - 2 * δ) * ν₂ =
        0 := by linarith
    rw [hzero] at hdiff; simp only [mul_zero, zero_mul, zero_div] at hdiff; linarith
  have hvar_eq : varW β ν₁ ν₂ δ δ θ = varQM β ν₁ ν₂ δ θ := by
    have hdiff := sym_var_diff_eq β ν₁ ν₂ δ θ
    have hzero : 2 * δ ^ 2 * (-1 + 2 * θ) * ν₁ + θ * (ν₁ - 2 * ν₂) +
        2 * δ * (ν₁ - 2 * θ * ν₁ + 2 * θ * ν₂) = 0 := by linarith
    rw [hzero] at hdiff; simp only [mul_zero, zero_mul] at hdiff; linarith
  exact ⟨⟨hqm, hqt, hw⟩, hrf_eq, by rw [hvar_eq, div_self hvqm.ne'], hvar_eq⟩

/-- Symmetric accelerator fluctuation reversal when Eq. (413) `condnu` fails (`ν₂ < condnu`
with `0 < δ < 1 / 2`): the cycle is an accelerator (`0 < avgQM`, `avgQT < 0`, `avgW < 0`), yet
`varW / avgW^2 < varQM / avgQM^2` and `1 < varW / varQM`. -/
theorem sym_rf_accel_gt_of_condnu_fail {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hfail : ν₂ < ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (2 * (1 - 2 * δ) * θ)) * ν₁) :
    (0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ avgW β ν₁ ν₂ δ δ θ < 0) ∧
      varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 <
        varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 ∧
      1 < varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ := by
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos (mul_pos hβ hν₁)
  have hqm : 0 < avgQM β ν₁ ν₂ δ θ := by rw [avgQM_def]; positivity
  have hqt := sym_avgQT_neg hδ0.le (by linarith) hθ0 hβ hν₁
  have hden : 0 < 2 * (1 - 2 * δ) * θ := by positivity
  have hmul : 2 * (1 - 2 * δ) * θ * ν₂ < (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ := by
    have := mul_lt_mul_of_pos_left hfail hden
    rwa [← mul_assoc, mul_div_cancel₀ _ hden.ne'] at this
  have hw : avgW β ν₁ ν₂ δ δ θ < 0 := by
    rw [avgW_def, show 2 * ((1 - 2 * δ) * θ * ν₂ -
        (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ)) * ν₁) * Real.tanh (β * ν₁) =
      (2 * (1 - 2 * δ) * θ * ν₂ - 2 * (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁) *
        Real.tanh (β * ν₁) by ring]
    have hpos : 0 < (1 - 2 * δ) * θ * ν₂ := mul_pos (mul_pos h12δ hθ0) hν₂
    exact mul_neg_of_neg_of_pos (by linarith) ht
  have hvqm : 0 < varQM β ν₁ ν₂ δ θ := varQM_pos hδ0.le (by linarith) hθ0 hθ1 hν₂.ne'
  have hrf_lt : varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 <
      varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 := by
    have hdiff := sym_rf_diff_eq hqm.ne' hw.ne
    have hfac : (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ - θ * (1 - 2 * δ) * ν₂ ≠ 0 :=
      (sym_denom_nonzero hqm.ne' hw.ne).2.2.2.2
    have hnum1 : -((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁) +
        2 * θ * (1 - 2 * δ) * ν₂ < 0 := by linarith
    have hneg : varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 -
        varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 < 0 := by
      rw [hdiff]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hδ0) hν₁) hnum1)
        (sq_pos_of_pos (inv_pos.mpr ht)))
        (mul_pos (mul_pos hθ0 (sq_pos_of_pos h12δ)) (sq_pos_of_ne_zero hfac))
    linarith
  have hvar_lt : varQM β ν₁ ν₂ δ θ < varW β ν₁ ν₂ δ δ θ := by
    have hfac1 : 0 < 2 * δ ^ 2 * (-1 + 2 * θ) * ν₁ + θ * (ν₁ - 2 * ν₂) +
        2 * δ * (ν₁ - 2 * θ * ν₁ + 2 * θ * ν₂) := by linarith
    have hpos2 := sym_var_pos2 β ν₁ hδ0.le hδhalf hθ0 hθ1
    have hneg : varQM β ν₁ ν₂ δ θ - varW β ν₁ ν₂ δ δ θ < 0 := by
      rw [sym_var_diff_eq]
      exact mul_neg_of_pos_of_neg (mul_pos (by positivity) hfac1) (by linarith)
    linarith
  exact ⟨⟨hqm, hqt, hw⟩, hrf_lt, (one_lt_div hvqm).mpr hvar_lt⟩

/-- Concrete witnesses (`β = Real.log 3 / 2, ν₁ = 1, δ = 1 / 4, θ = 1 / 2` with
`ν₂ = 7 / 4, 1, 3 / 4`) realizing `< 1`, `= 1`, and `> 1` for `varW / varQM` inside the
strict symmetric accelerator regime (`0 < avgQM`, `avgQT < 0`, `avgW < 0`). -/
theorem exists_sym_accel_fluctuation_cases :
    (∃ β ν₁ ν₂ δ θ : ℝ,
      0 < β ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ 0 < δ ∧ δ < 1 / 2 ∧ 0 < θ ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ avgW β ν₁ ν₂ δ δ θ < 0 ∧
      symEta ν₁ ν₂ δ θ ^ 2 < varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ ∧
      varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ < 1 ∧
      varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 <
        varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2) ∧
    (∃ β ν₁ ν₂ δ θ : ℝ,
      0 < β ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ 0 < δ ∧ δ < 1 / 2 ∧ 0 < θ ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ avgW β ν₁ ν₂ δ δ θ < 0 ∧
      varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ = 1 ∧
      varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2 =
        varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2) ∧
    (∃ β ν₁ ν₂ δ θ : ℝ,
      0 < β ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ 0 < δ ∧ δ < 1 / 2 ∧ 0 < θ ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ avgW β ν₁ ν₂ δ δ θ < 0 ∧
      1 < varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ ∧
      varW β ν₁ ν₂ δ δ θ / avgW β ν₁ ν₂ δ δ θ ^ 2 <
        varQM β ν₁ ν₂ δ θ / avgQM β ν₁ ν₂ δ θ ^ 2) := by
  have hβ : 0 < Real.log 3 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hlt_w : avgW (Real.log 3 / 2) 1 (7 / 4) (1 / 4) (1 / 4) (1 / 2) < 0 := by
    simp only [avgW_def, mul_one, tanh_half_log_three]; norm_num
  have ⟨⟨hqm1, hqt1, hw1⟩, _, h1⟩ := sym_rf_accel_lt (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hβ (by norm_num) (by norm_num) hlt_w
  have ⟨⟨hqm2, hqt2, hw2⟩, hrf2, hrat2, _⟩ := sym_rf_accel_eq_at_condnu
    (β := Real.log 3 / 2) (ν₁ := 1) (ν₂ := 1) (δ := 1 / 4) (θ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ (by norm_num) (by norm_num)
  have ⟨⟨hqm3, hqt3, hw3⟩, hrf3, hrat3⟩ := sym_rf_accel_gt_of_condnu_fail
    (β := Real.log 3 / 2) (ν₁ := 1) (ν₂ := 3 / 4) (δ := 1 / 4) (θ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ (by norm_num) (by norm_num)
    (by norm_num)
  have ⟨hrf1, heta1, hlt1⟩ := h1 (by norm_num)
  exact ⟨⟨Real.log 3 / 2, 1, 7 / 4, 1 / 4, 1 / 2, hβ, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hqm1, hqt1, hw1, heta1, hlt1, hrf1⟩,
    ⟨Real.log 3 / 2, 1, 1, 1 / 4, 1 / 2, hβ, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hqm2, hqt2, hw2, hrat2, hrf2⟩,
    ⟨Real.log 3 / 2, 1, 3 / 4, 1 / 4, 1 / 2, hβ, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hqm3, hqt3, hw3, hrat3, hrf3⟩⟩

/-- Exact identity for the tighter Otto-efficiency lower bound (Eq. 451 `Tight`). -/
theorem sym_tight_otto_diff_eq (β ν₁ ν₂ δ θ : ℝ) :
    varW β ν₁ ν₂ δ δ θ * ν₂ ^ 2 - varQM β ν₁ ν₂ δ θ * (ν₂ - ν₁) ^ 2 =
      8 * δ * ν₁ * ν₂ ^ 2 * ((1 - δ) * ν₁ + 2 * δ * θ * ν₁ + 2 * θ * (ν₂ - ν₁)) +
        16 * δ * ν₁ * ν₂ ^ 2 * (1 - δ - θ + 2 * δ * θ) *
          ((1 - 2 * δ) * θ * ν₂ - (1 - δ) * (δ + θ - 2 * δ * θ) * ν₁) *
          Real.tanh (β * ν₁) ^ 2 := by
  rw [varW_def, varQM_def]; ring

/-- Positive-work threshold (Eq. 316) implies Eq. (459) `HOPM` via Eq. (463). -/
theorem sym_hopm_of_heat_engine {ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hν₁ : 0 ≤ ν₁)
    (hposW : (θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) * ν₁ ≤ (1 - 2 * δ) * θ * ν₂) :
    (1 - δ) * (δ + θ - 2 * δ * θ) * ν₁ ≤ (1 - 2 * δ) * θ * ν₂ := by
  have heq : (θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) * ν₁ -
      (1 - δ) * (δ + θ - 2 * δ * θ) * ν₁ = δ * (1 - δ - θ + 2 * δ * θ) * ν₁ := by ring
  have hnonneg : 0 ≤ 1 - δ - θ + 2 * δ * θ := by
    rw [show 1 - δ - θ + 2 * δ * θ = (1 - δ) * (1 - θ) + δ * θ by ring]; nlinarith
  linarith [mul_nonneg (mul_nonneg hδ0 hnonneg) hν₁]

/-- Standalone Eq. (459) `HOPM` lower bound without assuming `0 < avgW`: under `0 ≤ δ < 1 / 2`,
`0 < θ ≤ 1`, `0 < ν₁ ≤ ν₂`, and `(1 - δ) * (δ + θ - 2 * δ * θ) * ν₁ ≤ (1 - 2 * δ) * θ * ν₂`,
`(1 - ν₁ / ν₂)^2 ≤ varW / varQM` and `1 - ν₁ / ν₂ ≤ √(varW / varQM)` hold for any `β : ℝ`. -/
theorem sym_fluctuation_ratio_otto_sq_of_hopm (β : ℝ) {ν₁ ν₂ δ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hν₁ : 0 < ν₁) (hν₁₂ : ν₁ ≤ ν₂)
    (hhopm : (1 - δ) * (δ + θ - 2 * δ * θ) * ν₁ ≤ (1 - 2 * δ) * θ * ν₂) :
    (1 - ν₁ / ν₂) ^ 2 ≤ varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ ∧
      1 - ν₁ / ν₂ ≤ Real.sqrt (varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ) := by
  have hν₂ : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₁₂
  have hotto0 : 0 ≤ 1 - ν₁ / ν₂ := by linarith [(div_le_one hν₂).mpr hν₁₂]
  have htight := sym_tight_otto_diff_eq β ν₁ ν₂ δ θ
  have hterm1 : 0 ≤ 8 * δ * ν₁ * ν₂ ^ 2 *
      ((1 - δ) * ν₁ + 2 * δ * θ * ν₁ + 2 * θ * (ν₂ - ν₁)) :=
    mul_nonneg (by positivity) (by nlinarith)
  have hnonneg2 : 0 ≤ 1 - δ - θ + 2 * δ * θ := by
    rw [show 1 - δ - θ + 2 * δ * θ = (1 - δ) * (1 - θ) + δ * θ by ring]; nlinarith
  have hterm2 : 0 ≤ 16 * δ * ν₁ * ν₂ ^ 2 * (1 - δ - θ + 2 * δ * θ) *
      ((1 - 2 * δ) * θ * ν₂ - (1 - δ) * (δ + θ - 2 * δ * θ) * ν₁) *
      Real.tanh (β * ν₁) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
  have hvqm : 0 < varQM β ν₁ ν₂ δ θ := varQM_pos hδ0 (by linarith) hθ0 hθ1 hν₂.ne'
  have hsq : (1 - ν₁ / ν₂) ^ 2 ≤ varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ := by
    rw [show (1 - ν₁ / ν₂) ^ 2 = (ν₂ - ν₁) ^ 2 / ν₂ ^ 2 by field_simp,
      div_le_div_iff₀ (sq_pos_of_pos hν₂) hvqm]; linarith
  exact ⟨hsq, by simpa [Real.sqrt_sq hotto0] using Real.sqrt_le_sqrt hsq⟩

/-- Tighter Otto-efficiency fluctuation bounds (Eqs. 471 `UppLoM8` and 475) in the symmetric
heat-engine regime: `symEta^2 ≤ (1 - ν₁ / ν₂)^2 ≤ varW / varQM < 1`. -/
theorem sym_fluctuation_ratio_otto_sq_bound {β ν₁ ν₂ δ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁)
    (hW : 0 < avgW β ν₁ ν₂ δ δ θ) :
    symEta ν₁ ν₂ δ θ ^ 2 ≤ (1 - ν₁ / ν₂) ^ 2 ∧
      (1 - ν₁ / ν₂) ^ 2 ≤ varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ ∧
      varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ < 1 ∧
      symEta ν₁ ν₂ δ θ ≤ 1 - ν₁ / ν₂ ∧
      1 - ν₁ / ν₂ ≤ Real.sqrt (varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ) ∧
      Real.sqrt (varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ) < 1 := by
  have ⟨_, hcond_full, hν⟩ := sym_avgW_pos_imp_condnu hδ0 hδhalf hθ0 hθ1 hβ hν₁ hW
  have hν₂ : 0 < ν₂ := lt_trans hν₁ hν
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos (mul_pos hβ hν₁)
  have hQM : 0 < avgQM β ν₁ ν₂ δ θ := by rw [avgQM_def]; positivity
  have heta0 : 0 ≤ symEta ν₁ ν₂ δ θ := by
    rw [← symEta_eq_avgW_div_avgQM hQM.ne']; exact (div_pos hW hQM).le
  have heta_le_otto : symEta ν₁ ν₂ δ θ ≤ 1 - ν₁ / ν₂ := by
    rw [symEta_def]
    have hnum : (1 - 2 * δ) * θ ≤ θ + 2 * δ * (1 - 2 * θ) * (1 - δ) := by
      linarith [show θ + 2 * δ * (1 - 2 * θ) * (1 - δ) - (1 - 2 * δ) * θ =
        2 * δ * ((1 - δ) * (1 - θ) + δ * θ) by ring,
        mul_nonneg (by linarith : 0 ≤ 2 * δ) (by nlinarith : 0 ≤ (1 - δ) * (1 - θ) + δ * θ)]
    linarith [le_mul_of_one_le_right (div_pos hν₁ hν₂).le
      ((one_le_div (mul_pos h12δ hθ0)).mpr hnum)]
  have hposW : (θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) * ν₁ ≤ (1 - 2 * δ) * θ * ν₂ := by
    have hden1 : 0 < (1 - 2 * δ) * θ := mul_pos h12δ hθ0
    have := mul_le_mul_of_nonneg_left hcond_full.le hden1.le
    rw [← mul_assoc, mul_div_cancel₀ _ hden1.ne'] at this; linarith
  have hhopm := sym_hopm_of_heat_engine hδ0 (by linarith) hθ0.le hθ1 hν₁.le hposW
  have ⟨hsq2, hsqrt2⟩ :=
    sym_fluctuation_ratio_otto_sq_of_hopm β hδ0 hδhalf hθ0 hθ1 hν₁ hν.le hhopm
  have ⟨_, hlt1⟩ := sym_fluctuation_ratio_bounds_heat_engine hδ0 hδhalf hθ0 hθ1 hβ hν₁ hW
  exact ⟨by nlinarith, hsq2, hlt1, heta_le_otto, hsqrt2,
    by simpa using Real.sqrt_lt_sqrt ((sq_nonneg _).trans hsq2) hlt1⟩

/-- Concrete accelerator witness (`β = Real.log 3 / 2, ν₁ = 1, ν₂ = 7 / 4, δ = 1 / 4, θ = 1 / 2`)
where `avgW < 0`, yet Eq. (459) `HOPM` holds and `(1 - ν₁ / ν₂)^2 ≤ varW / varQM < 1`. -/
theorem exists_sym_accel_otto_sq_bound :
    ∃ β ν₁ ν₂ δ θ : ℝ,
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ 0 < δ ∧ δ < 1 / 2 ∧ 0 < θ ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ avgW β ν₁ ν₂ δ δ θ < 0 ∧
      (1 - δ) * (δ + θ - 2 * δ * θ) * ν₁ ≤ (1 - 2 * δ) * θ * ν₂ ∧
      (1 - ν₁ / ν₂) ^ 2 ≤ varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ ∧
      varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ < 1 ∧
      1 - ν₁ / ν₂ ≤ Real.sqrt (varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ) ∧
      Real.sqrt (varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ) < 1 := by
  have hβ : 0 < Real.log 3 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hhopm : (1 - (1 / 4 : ℝ)) * (1 / 4 + 1 / 2 - 2 * (1 / 4) * (1 / 2)) * 1 ≤
      (1 - 2 * (1 / 4)) * (1 / 2) * (7 / 4) := by norm_num
  have ⟨hsq, hsqrt⟩ := sym_fluctuation_ratio_otto_sq_of_hopm (Real.log 3 / 2)
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hhopm
  have hlt_w : avgW (Real.log 3 / 2) 1 (7 / 4) (1 / 4) (1 / 4) (1 / 2) < 0 := by
    simp only [avgW_def, mul_one, tanh_half_log_three]; norm_num
  have ⟨⟨hqm, hqt, hw⟩, hlt1, _⟩ := sym_rf_accel_lt (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hβ (by norm_num) (by norm_num) hlt_w
  exact ⟨Real.log 3 / 2, 1, 7 / 4, 1 / 4, 1 / 2, hβ, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hqm, hqt, hw, hhopm, hsq, hlt1, hsqrt,
    by simpa using Real.sqrt_lt_sqrt (by positivity) hlt1⟩

/-! ### Part 2: Asymmetric fluctuation ratio bounds (Section II.H.2) -/

/-- Auxiliary factor `A` in the asymmetric relative-fluctuation difference (Eq. 498 `AAAA`). -/
def asyFactorA (β ν₁ δ ζ θ : ℝ) : ℝ :=
  -(δ ^ 2 * θ + δ * (-1 + 2 * ζ - 2 * θ * ζ) + ζ * (-1 + θ * ζ)) *
      (Real.tanh (β * ν₁))⁻¹ ^ 2 -
    θ * (δ - ζ) ^ 2 * (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ))

lemma asyFactorA_def (β ν₁ δ ζ θ : ℝ) :
    asyFactorA β ν₁ δ ζ θ =
      -(δ ^ 2 * θ + δ * (-1 + 2 * ζ - 2 * θ * ζ) + ζ * (-1 + θ * ζ)) *
          (Real.tanh (β * ν₁))⁻¹ ^ 2 -
        θ * (δ - ζ) ^ 2 * (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) := by rfl

/-- Reduced factor `A` at `coth^2(β * ν₁) = 1` (Eq. 510 `AZ+`). -/
def asyFactorAAtOne (δ ζ θ : ℝ) : ℝ :=
  (δ + ζ - 2 * δ * ζ) -
    θ * (δ - ζ) ^ 2 * (1 + θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ))

lemma asyFactorAAtOne_def (δ ζ θ : ℝ) :
    asyFactorAAtOne δ ζ θ =
      (δ + ζ - 2 * δ * ζ) -
        θ * (δ - ζ) ^ 2 * (1 + θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) := by rfl

private lemma asy_avgQM_sum (β ν₁ ν₂ δ ζ θ : ℝ) :
    avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ =
      -4 * θ * (-1 + δ + ζ) * ν₂ * Real.tanh (β * ν₁) := by
  rw [avgQM_def, avgQM_def]; ring

private lemma asy_avgW_sum (β ν₁ ν₂ δ ζ θ : ℝ) :
    avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ =
      -4 * ((θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
        θ * (-1 + δ + ζ) * ν₂) * Real.tanh (β * ν₁) := by
  rw [avgW_def, avgW_def]; ring

private lemma asy_varQM_sum (β ν₁ ν₂ δ ζ θ : ℝ) :
    varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ =
      8 * θ * ν₂ ^ 2 - 8 * θ ^ 2 * ((-1 + δ + ζ) ^ 2 + (δ - ζ) ^ 2) * ν₂ ^ 2 *
        Real.tanh (β * ν₁) ^ 2 := by
  rw [varQM_def, varQM_def]; ring

private lemma asy_varW_sum (β ν₁ ν₂ δ ζ θ : ℝ) :
    varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ =
      8 * (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ ^ 2 +
        16 * θ * (-1 + δ + ζ) * ν₁ * ν₂ + 8 * θ * ν₂ ^ 2 -
        8 * (((θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
          θ * (-1 + δ + ζ) * ν₂) ^ 2 + θ ^ 2 * (δ - ζ) ^ 2 * ν₂ ^ 2) *
          Real.tanh (β * ν₁) ^ 2 := by
  rw [varW_def, varW_def]; ring

private lemma asyFactorA_eq_ud (β ν₁ δ ζ θ : ℝ) :
    asyFactorA β ν₁ δ ζ θ =
      ((1 - (-1 + δ + ζ) ^ 2 + (δ - ζ) ^ 2) / 2 - θ * (δ - ζ) ^ 2) *
          (Real.tanh (β * ν₁))⁻¹ ^ 2 -
        θ * (δ - ζ) ^ 2 * (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) := by
  rw [asyFactorA_def]; ring

private lemma asy_denom_nonzero {β ν₁ ν₂ δ ζ θ : ℝ}
    (hQM : avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ ≠ 0)
    (hW : avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ ≠ 0) :
    -1 + δ + ζ ≠ 0 ∧ θ ≠ 0 ∧ ν₂ ≠ 0 ∧ Real.tanh (β * ν₁) ≠ 0 ∧
      (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
        θ * (-1 + δ + ζ) * ν₂ ≠ 0 := by
  rw [asy_avgQM_sum] at hQM
  refine ⟨fun h ↦ hQM (by simp [h]), fun h ↦ hQM (by simp [h]), fun h ↦ hQM (by simp [h]),
    fun h ↦ hQM (by simp [h]), fun h ↦ ?_⟩
  apply hW; rw [asy_avgW_sum, h]; simp

/-- Exact symmetrized relative-fluctuation difference identity for the asymmetric Otto cycle
(Eq. 484 `Asssm`). -/
theorem asy_rf_diff_eq {β ν₁ ν₂ δ ζ θ : ℝ}
    (hQM : avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ ≠ 0)
    (hW : avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ ≠ 0) :
    2 * (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ) ^ 2 -
        2 * (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) /
          (avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ) ^ 2 =
      ν₁ * (-(θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
          2 * θ * (1 - δ - ζ) * ν₂) * asyFactorA β ν₁ δ ζ θ /
        (θ * (-1 + δ + ζ) ^ 2 *
          ((θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
            θ * (-1 + δ + ζ) * ν₂) ^ 2) := by
  obtain ⟨hu, hθ, _, ht, hwf⟩ := asy_denom_nonzero hQM hW
  have haw2 : (avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ) ^ 2 ≠ 0 := pow_ne_zero 2 hW
  have haqm2 : (avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ) ^ 2 ≠ 0 := pow_ne_zero 2 hQM
  have hrhs : θ * (-1 + δ + ζ) ^ 2 *
      ((θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
        θ * (-1 + δ + ζ) * ν₂) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hθ (pow_ne_zero 2 hu)) (pow_ne_zero 2 hwf)
  rw [div_sub_div _ _ haw2 haqm2, div_eq_div_iff (mul_ne_zero haw2 haqm2) hrhs,
    asy_varW_sum, asy_avgW_sum, asy_varQM_sum, asy_avgQM_sum, asyFactorA_eq_ud, inv_pow,
    show 1 - δ - ζ = -(-1 + δ + ζ) by ring]
  have hc : 2 * (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) =
      1 - (-1 + δ + ζ) ^ 2 + (δ - ζ) ^ 2 +
        2 * θ * ((-1 + δ + ζ) ^ 2 - (δ - ζ) ^ 2) := by ring
  generalize θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ) = c at hc ⊢
  generalize -1 + δ + ζ = u at hc ⊢; generalize δ - ζ = d at hc ⊢
  generalize Real.tanh (β * ν₁) = t at ht ⊢; field_simp; apply sub_eq_zero.mp
  calc _ = -16 * ν₁ * u ^ 2 * (c * ν₁ + ν₂ * θ * u) ^ 2 * (c * ν₁ + 2 * ν₂ * θ * u) *
        (2 * c - (1 - u ^ 2 + d ^ 2 + 2 * θ * (u ^ 2 - d ^ 2))) := by ring
    _ = 0 := by rw [← hc, sub_self, mul_zero]

private lemma asyFactorA_coeff_eq (δ ζ θ : ℝ) :
    -(δ ^ 2 * θ + δ * (-1 + 2 * ζ - 2 * θ * ζ) + ζ * (-1 + θ * ζ)) =
      (δ + ζ - 2 * δ * ζ) - θ * (δ - ζ) ^ 2 := by ring

/-- `asyFactorA` at `coth^2 = 1` equals `asyFactorAAtOne` (Eqs. 506, 510 `AZ+`). -/
theorem asyFactorAAtOne_eq (δ ζ θ : ℝ) :
    -(θ * (δ - ζ) ^ 2 - (δ + ζ - 2 * δ * ζ)) -
        θ * (δ - ζ) ^ 2 * (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) =
      asyFactorAAtOne δ ζ θ := by rw [asyFactorAAtOne_def]; ring

/-- Specialization of `asyFactorAAtOne` at `θ = 1` (Eq. 515). -/
theorem asyFactorAAtOne_one_eq (δ ζ : ℝ) :
    asyFactorAAtOne δ ζ 1 =
      δ * (1 - δ) + ζ * (1 - ζ) - (δ - ζ) ^ 2 * (1 - δ - ζ + 2 * δ * ζ) := by
  rw [asyFactorAAtOne_def]; ring

/-- Factored form of `asyFactorAAtOne` at `θ = 1` (Eq. 521). -/
theorem asyFactorAAtOne_one_eq_521 (δ ζ : ℝ) :
    asyFactorAAtOne δ ζ 1 =
      (1 - 2 * δ) * (ζ ^ 3 + δ * (1 - ζ ^ 2)) +
        (1 - 2 * ζ) * (δ ^ 3 + ζ * (1 - δ ^ 2)) + 2 * δ * ζ := by
  rw [asyFactorAAtOne_def]; ring

/-- `asyFactorAAtOne` is nonnegative on the entire unit cube `[0, 1]^3`. -/
theorem asyFactorAAtOne_nonneg {δ ζ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 ≤ asyFactorAAtOne δ ζ θ := by
  set s : ℝ := δ + ζ - 2 * δ * ζ
  have hs1 : s ≤ 1 := by
    nlinarith [show 1 - s = (1 - δ) * (1 - ζ) + δ * ζ by dsimp [s]; ring]
  have hθ_max : θ * (1 + θ + (1 - 2 * θ) * s) ≤ 1 * (1 + 1 + (1 - 2 * 1) * s) := by
    linarith [show 1 * (1 + 1 + (1 - 2 * 1) * s) - θ * (1 + θ + (1 - 2 * θ) * s) =
      (1 - θ) * ((1 - s) * (1 + 2 * θ) + (1 - θ)) by ring,
      mul_nonneg (by linarith : 0 ≤ 1 - θ) (by nlinarith : 0 ≤ (1 - s) * (1 + 2 * θ) + (1 - θ))]
  have hge1 : asyFactorAAtOne δ ζ 1 ≤ asyFactorAAtOne δ ζ θ := by
    rw [asyFactorAAtOne_def, asyFactorAAtOne_def]; nlinarith [sq_nonneg (δ - ζ)]
  have hpos1 : 0 ≤ asyFactorAAtOne δ ζ 1 := by
    rw [show asyFactorAAtOne δ ζ 1 =
      (δ * (1 - δ) + ζ * (1 - ζ)) * ((1 - δ) * (1 - ζ) + δ * ζ) +
        4 * (δ * (1 - δ)) * (ζ * (1 - ζ)) by rw [asyFactorAAtOne_one_eq]; ring]
    exact add_nonneg (mul_nonneg (add_nonneg (by nlinarith) (by nlinarith)) (by nlinarith))
      (mul_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (by nlinarith))
  linarith

/-- Lower bound `asyFactorAAtOne ≤ asyFactorA` using `coth^2(β * ν₁) ≥ 1`. -/
theorem asyFactorA_ge_atOne {β ν₁ δ ζ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hθ1 : θ ≤ 1) (hβν : β * ν₁ ≠ 0) :
    asyFactorAAtOne δ ζ θ ≤ asyFactorA β ν₁ δ ζ θ := by
  have hcoeff : 0 ≤ -(δ ^ 2 * θ + δ * (-1 + 2 * ζ - 2 * θ * ζ) + ζ * (-1 + θ * ζ)) := by
    rw [asyFactorA_coeff_eq, show (δ + ζ - 2 * δ * ζ) - θ * (δ - ζ) ^ 2 =
      (1 - θ) * (δ - ζ) ^ 2 + δ * (1 - δ) + ζ * (1 - ζ) by ring]
    nlinarith [sq_nonneg (δ - ζ)]
  have hcoth : 1 ≤ (Real.tanh (β * ν₁))⁻¹ ^ 2 := by
    rw [inv_pow, ← one_div, one_le_div (sq_pos_of_ne_zero (tanh_ne_zero hβν))]
    exact (tanh_sq_lt_one _).le
  rw [asyFactorA_def, ← asyFactorAAtOne_eq, show -(θ * (δ - ζ) ^ 2 - (δ + ζ - 2 * δ * ζ)) =
    -(δ ^ 2 * θ + δ * (-1 + 2 * ζ - 2 * θ * ζ) + ζ * (-1 + θ * ζ)) by ring]
  nlinarith

/-- `asyFactorA` is nonnegative on `[0, 1]^3` whenever `β * ν₁ ≠ 0`. -/
theorem asyFactorA_nonneg {β ν₁ δ ζ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβν : β * ν₁ ≠ 0) :
    0 ≤ asyFactorA β ν₁ δ ζ θ :=
  (asyFactorAAtOne_nonneg hδ0 hδ1 hζ0 hζ1 hθ0 hθ1).trans
    (asyFactorA_ge_atOne hδ0 hδ1 hζ0 hζ1 hθ1 hβν)

private lemma asy_condnu_props {ν₁ ν₂ δ ζ θ : ℝ} (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ)
    (hδζ : δ + ζ < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hν₁ : 0 < ν₁)
    (hcond : ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (2 * (1 - δ - ζ) * θ)) * ν₁ ≤ ν₂) :
    0 < 1 - δ - ζ ∧ 0 < ν₂ ∧
      (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ ≤ 2 * (1 - δ - ζ) * θ * ν₂ := by
  have hu : 0 < 1 - δ - ζ := by linarith
  have hc_pos := c_asym_pos hδ0 hζ0 hδζ hθ0 hθ1
  have hden : 0 < 2 * (1 - δ - ζ) * θ := by positivity
  have hmul : (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ ≤ 2 * (1 - δ - ζ) * θ * ν₂ := by
    have := mul_le_mul_of_nonneg_left hcond hden.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hden.ne'] at this
  exact ⟨hu, by linarith [mul_pos (div_pos hc_pos hden) hν₁], hmul⟩

/-- Asymmetric relative-fluctuation ordering under threshold Eq. (526) `ConNu2` and `δ + ζ < 1`
(see `erratum_eq526_connu2_vacuity` showing `δ + ζ < 1` is necessary). -/
theorem asy_rf_work_ge_heat {β ν₁ ν₂ δ ζ θ : ℝ} (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ)
    (hδζ : δ + ζ < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : β ≠ 0) (hν₁ : 0 < ν₁)
    (hcond : ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (2 * (1 - δ - ζ) * θ)) * ν₁ ≤ ν₂)
    (hW : avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ ≠ 0) :
    2 * (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) /
          (avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ) ^ 2 ≤
        2 * (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ) ^ 2 ∧
      asyEta ν₁ ν₂ δ ζ θ ^ 2 ≤
        (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) := by
  obtain ⟨hu, hν₂, hmul⟩ := asy_condnu_props hδ0 hζ0 hδζ hθ0 hθ1 hν₁ hcond
  have ht : Real.tanh (β * ν₁) ≠ 0 := tanh_ne_zero (mul_ne_zero hβ hν₁.ne')
  have hQM : avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ ≠ 0 := by
    rw [asy_avgQM_sum]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hθ0.ne')
      (by linarith)) hν₂.ne') ht
  have ⟨_, _, _, _, hwf⟩ := asy_denom_nonzero hQM hW
  have hnum1 : 0 ≤ -(θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
      2 * θ * (1 - δ - ζ) * ν₂ := by rw [c_asym_eq]; linarith
  have hA := asyFactorA_nonneg hδ0 (by linarith) hζ0 (by linarith) hθ0.le hθ1
    (mul_ne_zero hβ hν₁.ne')
  have hden_pos : 0 < θ * (-1 + δ + ζ) ^ 2 *
      ((θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
        θ * (-1 + δ + ζ) * ν₂) ^ 2 :=
    mul_pos (mul_pos hθ0 (sq_pos_of_neg (by linarith))) (sq_pos_of_ne_zero hwf)
  have hrf : 2 * (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) /
      (avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ) ^ 2 ≤
      2 * (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
      (avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ) ^ 2 := by
    rw [← sub_nonneg, asy_rf_diff_eq hQM hW]
    exact div_nonneg (mul_nonneg (mul_nonneg hν₁.le hnum1) hA) hden_pos.le
  have hvqm : 0 < varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ :=
    add_pos (varQM_pos hδ0 (by linarith) hθ0 hθ1 hν₂.ne')
      (varQM_pos hζ0 (by linarith) hθ0 hθ1 hν₂.ne')
  have hdiv2 : (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) /
      (avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ) ^ 2 ≤
      (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
      (avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ) ^ 2 := by
    simpa [mul_div_assoc] using div_le_div_of_nonneg_right hrf (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨hrf, rf_cross_to_ratio hvqm hW hQM (asyEta_eq_avgW_sum_div_avgQM_sum hQM) hdiv2⟩

/-- Exact variance-difference identity for the asymmetric Otto cycle (Eq. 531). -/
theorem asy_var_diff_eq (β ν₁ ν₂ δ ζ θ : ℝ) :
    (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) -
        (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) =
      -8 * ν₁ *
        ((θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
          2 * θ * (-1 + δ + ζ) * ν₂) *
        (1 - (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) *
          Real.tanh (β * ν₁) ^ 2) := by
  rw [varQM_def, varQM_def, varW_def, varW_def]; ring

/-- `coth` form of Eq. (531) when `Real.tanh (β * ν₁) ≠ 0`. -/
theorem asy_var_diff_eq_coth {β ν₁ ν₂ δ ζ θ : ℝ} (ht : Real.tanh (β * ν₁) ≠ 0) :
    (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) -
        (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) =
      4 * ν₁ *
        (avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ +
          2 * (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ * Real.tanh (β * ν₁)) *
        (1 - (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * Real.tanh (β * ν₁) ^ 2) *
        (Real.tanh (β * ν₁))⁻¹ := by
  rw [asy_var_diff_eq, avgW_def, avgW_def]
  generalize Real.tanh (β * ν₁) = t at ht ⊢; field_simp; ring

/-- Asymmetric variance ordering `varW_F + varW_B ≤ varQM_F + varQM_B` under `ConNu2` and
`δ + ζ < 1` (see `erratum_eq526_connu2_vacuity` showing `δ + ζ < 1` is necessary). -/
theorem asy_var_work_le_heat (β : ℝ) {ν₁ ν₂ δ ζ θ : ℝ} (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ)
    (hδζ : δ + ζ < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hν₁ : 0 ≤ ν₁)
    (hcond : ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (2 * (1 - δ - ζ) * θ)) * ν₁ ≤ ν₂) :
    varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ ≤ varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ := by
  have hden : 0 < 2 * (1 - δ - ζ) * θ := by nlinarith
  have hmul : (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ ≤ 2 * (1 - δ - ζ) * θ * ν₂ := by
    have := mul_le_mul_of_nonneg_left hcond hden.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hden.ne'] at this
  have hfac1 : (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
      2 * θ * (-1 + δ + ζ) * ν₂ ≤ 0 := by rw [c_asym_eq]; linarith
  have hpos2 : 0 < 1 - (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) *
      Real.tanh (β * ν₁) ^ 2 := by
    rw [c_asym_eq]
    exact one_sub_c_asym_tanh_sq_pos hδ0 (by linarith) hζ0 (by linarith) hθ0.le hθ1
  rw [← sub_nonneg, asy_var_diff_eq]
  exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hfac1) hpos2.le

/-- Asymmetric fluctuation ratio bounds (Eq. 543 `UppLo2`) under `ConNu2` and `δ + ζ < 1`
(see `erratum_eq526_connu2_vacuity` showing `δ + ζ < 1` is necessary). -/
theorem asy_fluctuation_ratio_bounds {β ν₁ ν₂ δ ζ θ : ℝ} (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ)
    (hδζ : δ + ζ < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : β ≠ 0) (hν₁ : 0 < ν₁)
    (hcond : ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (2 * (1 - δ - ζ) * θ)) * ν₁ ≤ ν₂)
    (hW : avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ ≠ 0) :
    asyEta ν₁ ν₂ δ ζ θ ^ 2 ≤
        (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) ∧
      (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) ≤ 1 := by
  have ⟨_, hlo⟩ := asy_rf_work_ge_heat hδ0 hζ0 hδζ hθ0 hθ1 hβ hν₁ hcond hW
  have ⟨_, hν₂, _⟩ := asy_condnu_props hδ0 hζ0 hδζ hθ0 hθ1 hν₁ hcond
  have hvqm : 0 < varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ :=
    add_pos (varQM_pos hδ0 (by linarith) hθ0 hθ1 hν₂.ne')
      (varQM_pos hζ0 (by linarith) hθ0 hθ1 hν₂.ne')
  exact ⟨hlo, (div_le_one hvqm).mpr (asy_var_work_le_heat β hδ0 hζ0 hδζ hθ0 hθ1 hν₁.le hcond)⟩

/-- Vacuity counterexample to literal Eq. (526) `ConNu2` without `δ + ζ < 1`: for
`1 < δ + ζ`, the literal inequality `ConNu2 * ν₁ ≤ ν₂` holds trivially (since `1 - δ - ζ < 0`),
yet Eqs. (531) and (543) fail (`varQM_F + varQM_B < varW_F + varW_B`,
`1 < (varW_F + varW_B) / (varQM_F + varQM_B)`, and the symmetrized RF inequality reverses). -/
theorem erratum_eq526_connu2_vacuity :
    ∃ β ν₁ ν₂ δ ζ θ : ℝ,
      0 < β ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ 0 ≤ ζ ∧ ζ ≤ 1 ∧ 1 < δ + ζ ∧
      0 < θ ∧ θ ≤ 1 ∧
      ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (2 * (1 - δ - ζ) * θ)) * ν₁ ≤ ν₂ ∧
      2 * (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ) ^ 2 <
        2 * (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) /
          (avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ) ^ 2 ∧
      varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ <
        varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ ∧
      1 < (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
        (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) := by
  refine ⟨Real.log 3 / 2, 1, 1, 3 / 4, 1 / 2, 1 / 2,
    div_pos (Real.log_pos (by norm_num)) (by norm_num),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
  · simp only [varW_def, avgW_def, varQM_def, avgQM_def, mul_one, tanh_half_log_three]
    norm_num

/-- Strict asymmetric fluctuation ratio bounds (Eqs. 543 `UppLo2` and 547 `UppLo3`) in the
overall asymmetric heat-engine regime (`0 ≤ δ`, `0 ≤ ζ`, `δ + ζ < 1`,
`0 < avgW_F + avgW_B`), without requiring `δ < 1 / 2` or `ζ < 1 / 2` individually. -/
theorem asy_fluctuation_ratio_bounds_overall_heat_engine {β ν₁ ν₂ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ) (hδζ : δ + ζ < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hβ : 0 < β) (hν₁ : 0 < ν₁)
    (hW : 0 < avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ) :
    asyEta ν₁ ν₂ δ ζ θ ^ 2 ≤
        (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) ∧
      (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) < 1 ∧
      asyEta ν₁ ν₂ δ ζ θ ≤
        Real.sqrt ((varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ)) ∧
      Real.sqrt ((varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ)) < 1 := by
  have hu : 0 < 1 - δ - ζ := by linarith
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos (mul_pos hβ hν₁)
  have hWsum : 0 < -4 * ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ +
      θ * (-1 + δ + ζ) * ν₂) * Real.tanh (β * ν₁) := by
    rw [← c_asym_eq, ← asy_avgW_sum]; exact hW
  have hcore : (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ < (1 - δ - ζ) * θ * ν₂ := by
    nlinarith
  have hc_pos := c_asym_pos hδ0 hζ0 hδζ hθ0 hθ1
  have hden : 0 < 2 * (1 - δ - ζ) * θ := by positivity
  have hcond : ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (2 * (1 - δ - ζ) * θ)) * ν₁ < ν₂ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [mul_pos (mul_pos hu hθ0) hν₁]
  have ⟨_, hlo⟩ := asy_rf_work_ge_heat hδ0 hζ0 hδζ hθ0 hθ1 hβ.ne' hν₁ hcond.le hW.ne'
  have ⟨_, hν₂, _⟩ := asy_condnu_props hδ0 hζ0 hδζ hθ0 hθ1 hν₁ hcond.le
  have hvqm : 0 < varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ :=
    add_pos (varQM_pos hδ0 (by linarith) hθ0 hθ1 hν₂.ne')
      (varQM_pos hζ0 (by linarith) hθ0 hθ1 hν₂.ne')
  have hfac1 : (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
      2 * θ * (-1 + δ + ζ) * ν₂ < 0 := by rw [c_asym_eq]; nlinarith [mul_pos (mul_pos hu hθ0) hν₂]
  have hpos2 : 0 < 1 - (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) *
      Real.tanh (β * ν₁) ^ 2 := by
    rw [c_asym_eq]
    exact one_sub_c_asym_tanh_sq_pos hδ0 (by linarith) hζ0 (by linarith) hθ0.le hθ1
  have hvar_lt : varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ <
      varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ := by
    rw [← sub_pos, asy_var_diff_eq]
    exact mul_pos (mul_pos_of_neg_of_neg (by linarith) hfac1) hpos2
  have hlt1 : (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
      (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) < 1 := (div_lt_one hvqm).mpr hvar_lt
  have hsumQM : 0 < avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ := by
    rw [asy_avgQM_sum]
    exact mul_pos (mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hν₂) ht
  have heta0 : 0 ≤ asyEta ν₁ ν₂ δ ζ θ := by
    rw [← asyEta_eq_avgW_sum_div_avgQM_sum hsumQM.ne']
    exact (div_pos hW hsumQM).le
  exact ⟨hlo, hlt1, by simpa [Real.sqrt_sq heta0] using Real.sqrt_le_sqrt hlo,
    by simpa using Real.sqrt_lt_sqrt ((sq_nonneg _).trans hlo) hlt1⟩

/-- Strict asymmetric fluctuation ratio bounds (Eqs. 543 `UppLo2` and 547 `UppLo3`) in the
heat-engine regime (`0 < avgW_F`, `0 < avgW_B`, `δ < 1/2`, `ζ < 1/2`). -/
theorem asy_fluctuation_ratio_bounds_heat_engine {β ν₁ ν₂ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2) (hζ0 : 0 ≤ ζ) (hζhalf : ζ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁)
    (hWF : 0 < avgW β ν₁ ν₂ δ ζ θ) (hWB : 0 < avgW β ν₁ ν₂ ζ δ θ) :
    asyEta ν₁ ν₂ δ ζ θ ^ 2 ≤
        (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) ∧
      (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) < 1 ∧
      asyEta ν₁ ν₂ δ ζ θ ≤
        Real.sqrt ((varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ)) ∧
      Real.sqrt ((varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ)) < 1 :=
  asy_fluctuation_ratio_bounds_overall_heat_engine hδ0 hζ0 (by linarith) hθ0 hθ1 hβ hν₁
    (add_pos hWF hWB)

/-- Concrete witness (`β = Real.log 3 / 2, ν₁ = 1, ν₂ = 5, δ = 3 / 4, ζ = 0, θ = 1 / 2`) of
an overall asymmetric heat engine (`0 < avgW_F + avgW_B`, `0 < avgQM_F + avgQM_B`, `δ + ζ < 1`)
where the forward branch is not a heat engine (`1 / 2 < δ`, `avgQM_F < 0`, `avgW_F < 0`), yet
`asyEta^2 ≤ (varW_F + varW_B) / (varQM_F + varQM_B) < 1`. -/
theorem exists_asy_overall_heat_engine_with_non_engine_branch :
    ∃ β ν₁ ν₂ δ ζ θ : ℝ,
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ 1 / 2 < δ ∧ δ ≤ 1 ∧ 0 ≤ ζ ∧ ζ ≤ 1 ∧ δ + ζ < 1 ∧
      0 < θ ∧ θ < 1 ∧
      avgQM β ν₁ ν₂ δ θ < 0 ∧ avgW β ν₁ ν₂ δ ζ θ < 0 ∧
      0 < avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ ∧
      0 < avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ ∧
      asyEta ν₁ ν₂ δ ζ θ ^ 2 ≤
        (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) ∧
      (varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ) < 1 ∧
      asyEta ν₁ ν₂ δ ζ θ ≤
        Real.sqrt ((varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ)) ∧
      Real.sqrt ((varW β ν₁ ν₂ δ ζ θ + varW β ν₁ ν₂ ζ δ θ) /
          (varQM β ν₁ ν₂ δ θ + varQM β ν₁ ν₂ ζ θ)) < 1 := by
  have hβ : 0 < Real.log 3 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hqmF : avgQM (Real.log 3 / 2) 1 5 (3 / 4) (1 / 2) < 0 := by
    simp only [avgQM_def, mul_one, tanh_half_log_three]; norm_num
  have hwF : avgW (Real.log 3 / 2) 1 5 (3 / 4) 0 (1 / 2) < 0 := by
    simp only [avgW_def, mul_one, tanh_half_log_three]; norm_num
  have hqmSum : 0 < avgQM (Real.log 3 / 2) 1 5 (3 / 4) (1 / 2) +
      avgQM (Real.log 3 / 2) 1 5 0 (1 / 2) := by
    simp only [avgQM_def, mul_one, tanh_half_log_three]; norm_num
  have hwSum : 0 < avgW (Real.log 3 / 2) 1 5 (3 / 4) 0 (1 / 2) +
      avgW (Real.log 3 / 2) 1 5 0 (3 / 4) (1 / 2) := by
    simp only [avgW_def, mul_one, tanh_half_log_three]; norm_num
  have ⟨hlo, hlt1, hslo, hslt1⟩ := asy_fluctuation_ratio_bounds_overall_heat_engine
    (show (0 : ℝ) ≤ 3 / 4 by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    hβ (by norm_num) hwSum
  exact ⟨Real.log 3 / 2, 1, 5, 3 / 4, 0, 1 / 2, hβ, by norm_num, by norm_num, by norm_num,
    by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    hqmF, hwF, hqmSum, hwSum, hlo, hlt1, hslo, hslt1⟩

end Papers.arxiv_2305_10285
