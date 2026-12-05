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
# Positive Work Thresholds, Otto Efficiency, Unmonitored Decomposition, and Regimes

Formalizes Sections II.E–II.G of El Makouri, Slaoui, and Ahl Laamara (`arXiv:2305.10285v1`):
equal-gap non-positive work, positive-work frequency thresholds, Otto efficiency upper bounds and
monotonicity, monitored vs. unmonitored cycle decomposition, the no-refrigerator theorem, and
operation-mode classification at positive and negative inverse temperatures.

## Main declarations
* `Papers.arxiv_2305_10285.avgW_sym_equal_gap_nonpos`,
  `Papers.arxiv_2305_10285.avgW_asy_equal_gap_sum_nonpos`: no positive work at equal gaps
  for `β ≥ 0`, with an explicit asymmetric single-direction positive-work witness.
* `Papers.arxiv_2305_10285.avgW_sym_pos_iff`,
  `Papers.arxiv_2305_10285.avgW_asy_sum_pos_iff`: exact frequency thresholds for positive work.
* `Papers.arxiv_2305_10285.symEta_le_otto`, `Papers.arxiv_2305_10285.asyEta_le_otto`,
  `Papers.arxiv_2305_10285.exists_forward_eff_gt_otto`: Otto efficiency bounds and forward-only
  violation when `δ ≠ ζ`.
* `Papers.arxiv_2305_10285.unmonitored_QM_eq_avgQM`,
  `Papers.arxiv_2305_10285.unmonitored_state_decomp_C`,
  `Papers.arxiv_2305_10285.unmonitored_state_decomp_D`: coherence decomposition between the
  monitored and unmonitored Otto cycles for Pauli channels.
* `Papers.arxiv_2305_10285.avgQT_nonpos_of_nonneg`,
  `Papers.arxiv_2305_10285.no_refrigerator_of_nonneg`,
  `Papers.arxiv_2305_10285.not_accel_typo_of_nonneg`,
  `Papers.arxiv_2305_10285.mode_flip_neg_beta`: no-refrigerator theorem and operation regimes.

## Source correspondence
* `ElMakouri-Slaoui-AhlLaamara.tex` Sections II.E–II.G (lines 266–396).

## Formalization Notes
* Eq. `KamKam` writes `≥` for positive combined work `≪W≫_F + ≪W≫_B > 0` and states the
  threshold is `> ν₁` for `δ + ζ < 1`; equality gives zero work and `δ = 0, ζ = 1/2, θ = 1`
  hits equality with `ν₁`.
* Section II.F claims `⟨Q_M⟩^{um} = ≪Q_M≫_F` for arbitrary unital channels via Pauli channels;
  `exists_unital_unmonitoredQM_ne_avgQM` exhibits a non-Pauli unital rotation where they differ,
  and Eq. `444` requires `ρ₄^{deph}` to mean `V ρ₃^{deph} V†` rather than `B₁`-dephasing of `ρ₄`.
* Section II.G (accelerator sign) writes `≪Q_T≫ > 0` at `β > 0`, contradicting line 318 and
  `avgQT_nonpos_of_nonneg`; `not_accel_typo_of_nonneg` refutes the positive-`≪Q_T≫` condition.
-/

public section

noncomputable section

open Matrix Complex
open scoped ComplexOrder

namespace Papers.arxiv_2305_10285

/-! ### Auxiliary hyperbolic tangent and first-law identities -/

private lemma tanh_neg_eq (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg,
    neg_div]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  refine div_pos ?_ (Real.cosh_pos x)
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.tanh_zero]
  · exact (tanh_pos_of_pos hpos).le

private lemma tanh_nonpos_of_nonpos {x : ℝ} (hx : x ≤ 0) : Real.tanh x ≤ 0 := by
  have h := tanh_nonneg_of_nonneg (neg_nonneg.mpr hx)
  rw [tanh_neg_eq] at h
  linarith

/-- First-law energy balance for monitored averages: `⟨⟨Q_M⟩⟩_F + ⟨⟨Q_T⟩⟩ = ⟨⟨W⟩⟩_F`. -/
theorem avgQM_add_avgQT_eq_avgW (β ν₁ ν₂ δ ζ θ : ℝ) :
    avgQM β ν₁ ν₂ δ θ + avgQT β ν₁ δ ζ θ = avgW β ν₁ ν₂ δ ζ θ := by
  rw [avgQM_def, avgQT_def, avgW_def]
  ring

/-- Symmetry of bath heat `⟨⟨Q_T⟩⟩` under forward/backward swap `δ ↔ ζ`. -/
theorem avgQT_swap (β ν₁ δ ζ θ : ℝ) :
    avgQT β ν₁ ζ δ θ = avgQT β ν₁ δ ζ θ := by
  rw [avgQT_def, avgQT_def]
  ring

/-- Combined forward and backward channel heat `⟨⟨Q_M⟩⟩_F + ⟨⟨Q_M⟩⟩_B`. -/
theorem avgQM_add_sym_eq (β ν₁ ν₂ δ ζ θ : ℝ) :
    avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ =
      4 * (1 - δ - ζ) * θ * ν₂ * Real.tanh (β * ν₁) := by
  rw [avgQM_def, avgQM_def]
  ring

/-- Combined forward and backward extracted work `⟨⟨W⟩⟩_F + ⟨⟨W⟩⟩_B`. -/
theorem avgW_add_sym_eq (β ν₁ ν₂ δ ζ θ : ℝ) :
    avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ =
      4 * ((1 - δ - ζ) * θ * ν₂ - (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁) *
        Real.tanh (β * ν₁) := by
  rw [avgW_def, avgW_def]
  ring

/-! ### Equal-gap non-positive work (Sec. II.E, Eq. `Manipula`) -/

/-- Auxiliary convexity bound `0 ≤ a + b - 2 a b ≤ 1` for `a, b ∈ [0, 1]`. -/
theorem one_sub_two_mul_bounds {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ a + b - 2 * a * b ∧ a + b - 2 * a * b ≤ 1 := by
  have h1 : 0 ≤ a * (1 - b) + b * (1 - a) := by positivity
  have h2 : 0 ≤ (1 - a) * (1 - b) + a * b := by positivity
  constructor <;> linarith

/-- Equal-gap (`ν₂ = ν₁`) monitored channel heat `⟨⟨Q_M⟩⟩`. -/
theorem avgQM_equal_gap (β ν₁ δ θ : ℝ) :
    avgQM β ν₁ ν₁ δ θ = 2 * (1 - 2 * δ) * θ * ν₁ * Real.tanh (β * ν₁) :=
  avgQM_def β ν₁ ν₁ δ θ

/-- Symmetric equal-gap (`ν₂ = ν₁`, `ζ = δ`) bath heat `⟨⟨Q_T⟩⟩`. -/
theorem avgQT_sym_equal_gap (β ν₁ δ θ : ℝ) :
    avgQT β ν₁ δ δ θ = -2 * (θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) * ν₁ * Real.tanh (β * ν₁) := by
  rw [avgQT_def]
  ring

/-- Symmetric equal-gap (`ν₂ = ν₁`, `ζ = δ`) extracted work `⟨⟨W⟩⟩`. -/
theorem avgW_sym_equal_gap (β ν₁ δ θ : ℝ) :
    avgW β ν₁ ν₁ δ δ θ = 4 * δ * (δ + θ - 2 * δ * θ - 1) * ν₁ * Real.tanh (β * ν₁) := by
  rw [avgW_def]
  ring

/-- In the symmetric equal-gap cycle (`ν₂ = ν₁`, `ζ = δ`) at `β ≥ 0`, extracted work is
non-positive: `⟨⟨W⟩⟩ ≤ 0`. -/
theorem avgW_sym_equal_gap_nonpos {β ν₁ δ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hβ : 0 ≤ β) (hν₁ : 0 ≤ ν₁) :
    avgW β ν₁ ν₁ δ δ θ ≤ 0 := by
  rw [avgW_sym_equal_gap]
  have hle : δ + θ - 2 * δ * θ ≤ 1 := (one_sub_two_mul_bounds hδ0 hδ1 hθ0 hθ1).2
  have ht : 0 ≤ Real.tanh (β * ν₁) := tanh_nonneg_of_nonneg (mul_nonneg hβ hν₁)
  have hprod : 0 ≤ 4 * δ * (1 - (δ + θ - 2 * δ * θ)) * ν₁ * Real.tanh (β * ν₁) := by
    have hsub : 0 ≤ 1 - (δ + θ - 2 * δ * θ) := sub_nonneg.mpr hle
    positivity
  linarith

/-- Forward asymmetric equal-gap work `⟨⟨W⟩⟩_F` (Eq. 283). -/
theorem avgW_asy_equal_gap (β ν₁ δ ζ θ : ℝ) :
    avgW β ν₁ ν₁ δ ζ θ =
      -2 * (δ + ζ - 2 * δ * ζ - 2 * θ * ζ * (1 - 2 * δ)) * ν₁ * Real.tanh (β * ν₁) := by
  rw [avgW_def]
  ring

/-- Backward asymmetric equal-gap work `⟨⟨W⟩⟩_B` (Eq. 289). -/
theorem avgW_asy_equal_gap_backward (β ν₁ δ ζ θ : ℝ) :
    avgW β ν₁ ν₁ ζ δ θ =
      -2 * (δ + ζ - 2 * δ * ζ - 2 * θ * δ * (1 - 2 * ζ)) * ν₁ * Real.tanh (β * ν₁) := by
  rw [avgW_def]
  ring

/-- Combined forward and backward equal-gap work (Eq. `Manipula`). -/
theorem avgW_asy_equal_gap_sum_eq (β ν₁ δ ζ θ : ℝ) :
    avgW β ν₁ ν₁ δ ζ θ + avgW β ν₁ ν₁ ζ δ θ =
      -4 * ((δ + ζ - 2 * δ * ζ) * (1 - θ) + 2 * δ * θ * ζ) * ν₁ * Real.tanh (β * ν₁) := by
  rw [avgW_def, avgW_def]
  ring

/-- For an asymmetric equal-gap cycle (`ν₂ = ν₁`) at `β ≥ 0`, the combined forward and backward
work is non-positive: `⟨⟨W⟩⟩_F + ⟨⟨W⟩⟩_B ≤ 0`. -/
theorem avgW_asy_equal_gap_sum_nonpos {β ν₁ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : 0 ≤ β) (hν₁ : 0 ≤ ν₁) :
    avgW β ν₁ ν₁ δ ζ θ + avgW β ν₁ ν₁ ζ δ θ ≤ 0 := by
  rw [avgW_asy_equal_gap_sum_eq]
  have hu : 0 ≤ δ + ζ - 2 * δ * ζ := (one_sub_two_mul_bounds hδ0 hδ1 hζ0 hζ1).1
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have ht : 0 ≤ Real.tanh (β * ν₁) := tanh_nonneg_of_nonneg (mul_nonneg hβ hν₁)
  have hpos : 0 ≤ 4 * ((δ + ζ - 2 * δ * ζ) * (1 - θ) + 2 * δ * θ * ζ) * ν₁ *
      Real.tanh (β * ν₁) := by positivity
  linarith

/-- Witness showing that at equal gaps (`ν₂ = ν₁`) and `β > 0`, the forward asymmetric work
`⟨⟨W⟩⟩_F` can individually be strictly positive when `δ ≠ ζ`. -/
theorem exists_avgW_equal_gap_pos :
    ∃ δ ζ θ β ν₁ : ℝ,
      0 ≤ δ ∧ δ ≤ 1 ∧ 0 ≤ ζ ∧ ζ ≤ 1 ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ 0 < β ∧ 0 < ν₁ ∧
        0 < avgW β ν₁ ν₁ δ ζ θ := by
  refine ⟨0, 1 / 4, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [avgW_asy_equal_gap]
  have ht : 0 < Real.tanh (1 * 1) := tanh_pos_of_pos (by norm_num)
  have hnum : -2 * ((0 : ℝ) + 1 / 4 - 2 * 0 * (1 / 4) -
      2 * 1 * (1 / 4) * (1 - 2 * 0)) * 1 = 1 / 2 := by norm_num
  rw [hnum]
  positivity

/-! ### Positive work conditions and Otto efficiency bound (Sec. II.E) -/

/-- Characterization of strictly positive channel heat `⟨⟨Q_M⟩⟩_F > 0` for `β > 0, ν₂ > 0`. -/
theorem avgQM_pos_iff {β ν₁ ν₂ δ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    0 < avgQM β ν₁ ν₂ δ θ ↔ δ < 1 / 2 ∧ 0 < θ := by
  rw [avgQM_def]
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (mul_pos hβ hν₁)
  have hfac : 0 < 2 * ν₂ * Real.tanh (β * ν₁) := by positivity
  have hrew : 2 * (1 - 2 * δ) * θ * ν₂ * Real.tanh (β * ν₁) =
      ((1 - 2 * δ) * θ) * (2 * ν₂ * Real.tanh (β * ν₁)) := by ring
  rw [hrew, mul_pos_iff_of_pos_right hfac]
  constructor
  · intro h
    rcases mul_pos_iff.mp h with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact ⟨by linarith, h2⟩
    · exfalso; linarith
  · rintro ⟨hδ, hθ⟩
    exact mul_pos (by linarith) hθ

/-- Symmetric positive work threshold (`Hey`, Eq. 316): for `0 ≤ δ < 1/2`, `0 < θ ≤ 1`,
`0 < β`, `0 < ν₁`, `⟨⟨W⟩⟩ > 0` iff `ν₂ > ((θ + 2δ(1 - 2θ)(1 - δ)) / (θ(1 - 2δ))) ν₁`. -/
theorem avgW_sym_pos_iff {β ν₁ ν₂ δ θ : ℝ}
    (hδ : δ < 1 / 2) (hθ : 0 < θ) (hβ : 0 < β) (hν₁ : 0 < ν₁) :
    0 < avgW β ν₁ ν₂ δ δ θ ↔
      ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ))) * ν₁ < ν₂ := by
  rw [avgW_def]
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (mul_pos hβ hν₁)
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have hden : 0 < θ * (1 - 2 * δ) := mul_pos hθ h12δ
  have hcoeff : 0 < 2 * (θ * (1 - 2 * δ)) * Real.tanh (β * ν₁) := by positivity
  have hid :
      2 * ((1 - 2 * δ) * θ * ν₂ -
        (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ)) * ν₁) * Real.tanh (β * ν₁) =
        (ν₂ - ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ))) * ν₁) *
          (2 * (θ * (1 - 2 * δ)) * Real.tanh (β * ν₁)) := by
    field_simp [hden.ne']
    ring
  rw [hid, mul_pos_iff_of_pos_right hcoeff, sub_pos]

private lemma symFrac_ge_one {δ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    1 ≤ (θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / ((1 - 2 * δ) * θ) := by
  have hden : 0 < (1 - 2 * δ) * θ := mul_pos (by linarith) hθ0
  rw [le_div_iff₀ hden, one_mul, ← sub_nonneg]
  have hdiff : θ + 2 * δ * (1 - 2 * θ) * (1 - δ) - (1 - 2 * δ) * θ =
      2 * δ * ((1 - δ) * (1 - θ) + δ * θ) := by ring
  rw [hdiff]
  have h1δ : 0 ≤ 1 - δ := by linarith
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  positivity

private lemma symFrac_gt_one {δ θ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    1 < (θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / ((1 - 2 * δ) * θ) := by
  have hden : 0 < (1 - 2 * δ) * θ := mul_pos (by linarith) hθ0
  rw [lt_div_iff₀ hden, one_mul, ← sub_pos]
  have hdiff : θ + 2 * δ * (1 - 2 * θ) * (1 - δ) - (1 - 2 * δ) * θ =
      2 * δ * ((1 - δ) * (1 - θ) + δ * θ) := by ring
  rw [hdiff]
  have hpos_inner : 0 < (1 - δ) * (1 - θ) + δ * θ := by
    have h1δ : 0 ≤ 1 - δ := by linarith
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    linarith [mul_nonneg h1δ h1θ, mul_pos hδ0 hθ0]
  positivity

/-- The symmetric positive-work gap threshold is at least `ν₁`, and strictly exceeds `ν₁`
whenever `0 < δ`. -/
theorem symThreshold_ge {ν₁ δ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hν₁ : 0 ≤ ν₁) :
    ν₁ ≤ ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ))) * ν₁ := by
  rw [mul_comm θ (1 - 2 * δ)]
  calc
    ν₁ = 1 * ν₁ := (one_mul ν₁).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (symFrac_ge_one hδ0 hδ hθ0 hθ1) hν₁

/-- Strict gap requirement `ν₁ < threshold` for symmetric non-adiabatic cycles (`0 < δ < 1/2`). -/
theorem symThreshold_gt {ν₁ δ θ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hν₁ : 0 < ν₁) :
    ν₁ < ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ))) * ν₁ := by
  rw [mul_comm θ (1 - 2 * δ)]
  calc
    ν₁ = 1 * ν₁ := (one_mul ν₁).symm
    _ < _ := mul_lt_mul_of_pos_right (symFrac_gt_one hδ0 hδ hθ0 hθ1) hν₁

/-- Forward asymmetric positive work condition (`δ < 1/2`). -/
theorem avgW_asy_forward_pos_iff {β ν₁ ν₂ δ ζ θ : ℝ}
    (hδ : δ < 1 / 2) (hθ : 0 < θ) (hβ : 0 < β) (hν₁ : 0 < ν₁) :
    0 < avgW β ν₁ ν₂ δ ζ θ ↔
      ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (θ * (1 - 2 * δ))) * ν₁ < ν₂ := by
  rw [avgW_def]
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (mul_pos hβ hν₁)
  rw [mul_pos_iff_of_pos_right ht]
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have hcoeff : 0 < 2 * (θ * (1 - 2 * δ)) := by positivity
  have hid :
      2 * ((1 - 2 * δ) * θ * ν₂ - (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁) =
        (ν₂ - ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (θ * (1 - 2 * δ))) * ν₁) *
          (2 * (θ * (1 - 2 * δ))) := by
    field_simp [hθ.ne', h12δ.ne']
  rw [hid, mul_pos_iff_of_pos_right hcoeff, sub_pos]

/-- Backward asymmetric positive work condition (`ζ < 1/2`). -/
theorem avgW_asy_backward_pos_iff {β ν₁ ν₂ δ ζ θ : ℝ}
    (hζ : ζ < 1 / 2) (hθ : 0 < θ) (hβ : 0 < β) (hν₁ : 0 < ν₁) :
    0 < avgW β ν₁ ν₂ ζ δ θ ↔
      ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (θ * (1 - 2 * ζ))) * ν₁ < ν₂ := by
  have h := avgW_asy_forward_pos_iff (ν₂ := ν₂) (ζ := δ) hζ hθ hβ hν₁
  have hsym : ζ + δ - 2 * ζ * δ = δ + ζ - 2 * δ * ζ := by ring
  simpa [hsym] using h

/-- Combined asymmetric positive work condition (`KamKam`, Eq. 322): strict positivity
`⟨⟨W⟩⟩_F + ⟨⟨W⟩⟩_B > 0` requires strict inequality `ν₂ > threshold` (whereas Eq. 322 writes
`≥`). -/
theorem avgW_asy_sum_pos_iff {β ν₁ ν₂ δ ζ θ : ℝ}
    (hδζ : δ + ζ < 1) (hθ : 0 < θ) (hβ : 0 < β) (hν₁ : 0 < ν₁) :
    0 < avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ ↔
      ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (θ * (1 - δ - ζ))) * ν₁ < ν₂ := by
  rw [avgW_add_sym_eq]
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (mul_pos hβ hν₁)
  rw [mul_pos_iff_of_pos_right ht]
  have h1δζ : 0 < 1 - δ - ζ := by linarith
  have hcoeff : 0 < 4 * (θ * (1 - δ - ζ)) := by positivity
  have hid :
      4 * ((1 - δ - ζ) * θ * ν₂ - (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁) =
        (ν₂ - ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (θ * (1 - δ - ζ))) * ν₁) *
          (4 * (θ * (1 - δ - ζ))) := by
    field_simp [hθ.ne', h1δζ.ne']
  rw [hid, mul_pos_iff_of_pos_right hcoeff, sub_pos]

/-- At equality in Eq. `KamKam`, combined work vanishes (`= 0`), confirming strict `>` is
necessary for `⟨⟨W⟩⟩_F + ⟨⟨W⟩⟩_B > 0`. -/
theorem avgW_asy_sum_eq_zero_at_threshold (β ν₁ δ ζ θ : ℝ)
    (hδζ : δ + ζ ≠ 1) (hθ : θ ≠ 0) :
    avgW β ν₁
      (((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (θ * (1 - δ - ζ))) * ν₁) δ ζ θ +
      avgW β ν₁
        (((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (θ * (1 - δ - ζ))) * ν₁) ζ δ θ = 0 := by
  rw [avgW_add_sym_eq]
  have h1 : 1 - δ - ζ ≠ 0 := fun h ↦ hδζ (by linarith)
  have hzero : (1 - δ - ζ) * θ *
      (((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (θ * (1 - δ - ζ))) * ν₁) -
      (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ = 0 := by
    field_simp [hθ, h1]
    ring
  rw [hzero, mul_zero, zero_mul]

/-- The asymmetric combined threshold is at least `ν₁` for `δ, ζ ≥ 0, δ + ζ < 1, 0 < θ ≤ 1`. -/
theorem asyThreshold_ge {ν₁ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ) (hδζ : δ + ζ < 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hν₁ : 0 ≤ ν₁) :
    ν₁ ≤ ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (θ * (1 - δ - ζ))) * ν₁ := by
  have hden : 0 < θ * (1 - δ - ζ) := mul_pos hθ0 (by linarith)
  have hdiff : θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ) - θ * (1 - δ - ζ) =
      (δ * (1 - ζ) + ζ * (1 - δ)) * (1 - θ) + 2 * δ * θ * ζ := by ring
  have hfrac : 1 ≤ (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (θ * (1 - δ - ζ)) := by
    rw [le_div_iff₀ hden, one_mul, ← sub_nonneg, hdiff]
    have h1δ : 0 ≤ 1 - δ := by linarith
    have h1ζ : 0 ≤ 1 - ζ := by linarith
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    positivity
  calc
    ν₁ = 1 * ν₁ := (one_mul ν₁).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac hν₁

/-- Strict inequality `ν₁ < asyThreshold` holds iff either `(0 < δ + ζ ∧ θ < 1)` or
`(0 < δ ∧ 0 < ζ)`; at `δ = 0, ζ = 1/2, θ = 1` (so `0 < δ + ζ < 1`), equality still holds. -/
theorem asyThreshold_gt_iff {ν₁ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ) (hδζ : δ + ζ < 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hν₁ : 0 < ν₁) :
    ν₁ < ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (θ * (1 - δ - ζ))) * ν₁ ↔
      (0 < δ + ζ ∧ θ < 1) ∨ (0 < δ ∧ 0 < ζ) := by
  have hden : 0 < θ * (1 - δ - ζ) := mul_pos hθ0 (by linarith)
  have hdiff : θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ) - θ * (1 - δ - ζ) =
      (δ * (1 - ζ) + ζ * (1 - δ)) * (1 - θ) + 2 * δ * θ * ζ := by ring
  have h1 : ν₁ < ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) / (θ * (1 - δ - ζ))) * ν₁ ↔
      0 < (δ * (1 - ζ) + ζ * (1 - δ)) * (1 - θ) + 2 * δ * θ * ζ := by
    rw [← div_lt_iff₀ hν₁, div_self hν₁.ne', lt_div_iff₀ hden, one_mul, ← sub_pos, hdiff]
  rw [h1]
  have h1δ : 0 < 1 - δ := by linarith
  have h1ζ : 0 < 1 - ζ := by linarith
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  constructor
  · intro hpos
    by_contra hneg
    rw [not_or, not_and, not_and, not_lt, not_lt] at hneg
    rcases hneg with ⟨hA, hB⟩
    have hdz0 : δ * ζ = 0 := by
      rcases eq_or_lt_of_le hδ0 with rfl | hd
      · simp
      · simp [le_antisymm (hB hd) hζ0]
    have ht1 : (δ * (1 - ζ) + ζ * (1 - δ)) * (1 - θ) = 0 := by
      rcases eq_or_lt_of_le (add_nonneg hδ0 hζ0) with hsum | hsum
      · simp [show δ = 0 by linarith, show ζ = 0 by linarith]
      · simp [le_antisymm hθ1 (hA hsum)]
    have ht2 : 2 * δ * θ * ζ = 0 := by
      calc 2 * δ * θ * ζ = 2 * θ * (δ * ζ) := by ring
        _ = 0 := by rw [hdz0, mul_zero]
    linarith
  · rintro (⟨hsum, hθlt⟩ | ⟨hd, hz⟩)
    · have hu : 0 < δ * (1 - ζ) + ζ * (1 - δ) := by
        rcases eq_or_lt_of_le hδ0 with rfl | hd
        · nlinarith
        · nlinarith [mul_pos hd h1ζ, mul_nonneg hζ0 h1δ.le]
      linarith [mul_pos hu (sub_pos.mpr hθlt), show 0 ≤ 2 * δ * θ * ζ by positivity]
    · linarith [show 0 ≤ (δ * (1 - ζ) + ζ * (1 - δ)) * (1 - θ) by positivity,
        show 0 < 2 * δ * θ * ζ by positivity]

/-- Symmetric efficiency identity (`symmm`, Eq. 328). -/
theorem avgW_div_avgQM_eq_symEta {β ν₁ ν₂ δ θ : ℝ}
    (hQM : avgQM β ν₁ ν₂ δ θ ≠ 0) :
    avgW β ν₁ ν₂ δ δ θ / avgQM β ν₁ ν₂ δ θ = symEta ν₁ ν₂ δ θ := by
  rw [avgQM_def] at hQM
  have h12δ : 1 - 2 * δ ≠ 0 := fun h ↦ hQM (by simp [h])
  have hθ : θ ≠ 0 := fun h ↦ hQM (by simp [h])
  have hν₂ : ν₂ ≠ 0 := fun h ↦ hQM (by simp [h])
  have ht : Real.tanh (β * ν₁) ≠ 0 := fun h ↦ hQM (by simp [h])
  rw [avgW_def, avgQM_def, symEta_def, mul_div_mul_right _ _ ht]
  field_simp [h12δ, hθ, hν₂]
  ring

/-- Symmetric efficiency is upper-bounded by Otto efficiency `1 - ν₁ / ν₂`. -/
theorem symEta_le_otto {ν₁ ν₂ δ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hν₁ : 0 ≤ ν₁) (hν₂ : 0 < ν₂) :
    symEta ν₁ ν₂ δ θ ≤ 1 - ν₁ / ν₂ := by
  rw [symEta_def]
  have hν : 0 ≤ ν₁ / ν₂ := div_nonneg hν₁ hν₂.le
  have hmul : ν₁ / ν₂ * 1 ≤
      ν₁ / ν₂ * ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / ((1 - 2 * δ) * θ)) :=
    mul_le_mul_of_nonneg_left (symFrac_ge_one hδ0 hδ hθ0 hθ1) hν
  linarith

/-- Symmetric efficiency attains Otto efficiency `1 - ν₁ / ν₂` iff `δ = 0`. -/
theorem symEta_eq_otto_iff {ν₁ ν₂ δ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    symEta ν₁ ν₂ δ θ = 1 - ν₁ / ν₂ ↔ δ = 0 := by
  constructor
  · intro heq
    by_contra hne
    have hlt : ν₁ / ν₂ * 1 <
        ν₁ / ν₂ * ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / ((1 - 2 * δ) * θ)) :=
      mul_lt_mul_of_pos_left (symFrac_gt_one (lt_of_le_of_ne hδ0 (Ne.symm hne)) hδ hθ0 hθ1)
        (div_pos hν₁ hν₂)
    rw [symEta_def] at heq
    linarith
  · rintro rfl
    rw [symEta_def]
    field_simp [hθ0.ne']
    ring

/-- Symmetric efficiency is monotone non-decreasing in the channel flip probability `θ`. -/
theorem symEta_mono_theta {ν₁ ν₂ δ θ₁ θ₂ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hθ₁ : 0 < θ₁) (hθ : θ₁ ≤ θ₂)
    (hν₁ : 0 ≤ ν₁) (hν₂ : 0 < ν₂) :
    symEta ν₁ ν₂ δ θ₁ ≤ symEta ν₁ ν₂ δ θ₂ := by
  have hθ₂ : 0 < θ₂ := lt_of_lt_of_le hθ₁ hθ
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have h1δ : 0 ≤ 1 - δ := by linarith
  rw [symEta_def, symEta_def]
  have hid (θ : ℝ) (hθp : θ ≠ 0) :
      (θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / ((1 - 2 * δ) * θ) =
        (1 - 2 * δ) + 2 * δ * (1 - δ) / (1 - 2 * δ) * θ⁻¹ := by
    field_simp [h12δ.ne', hθp]
    ring
  rw [hid θ₁ hθ₁.ne', hid θ₂ hθ₂.ne']
  have hinv : θ₂⁻¹ ≤ θ₁⁻¹ := (inv_le_inv₀ hθ₂ hθ₁).mpr hθ
  have hcoeff : 0 ≤ 2 * δ * (1 - δ) / (1 - 2 * δ) := by positivity
  have hν : 0 ≤ ν₁ / ν₂ := div_nonneg hν₁ hν₂.le
  have hprod : 2 * δ * (1 - δ) / (1 - 2 * δ) * θ₂⁻¹ ≤
      2 * δ * (1 - δ) / (1 - 2 * δ) * θ₁⁻¹ := mul_le_mul_of_nonneg_left hinv hcoeff
  have hmul : ν₁ / ν₂ * (1 - 2 * δ + 2 * δ * (1 - δ) / (1 - 2 * δ) * θ₂⁻¹) ≤
      ν₁ / ν₂ * (1 - 2 * δ + 2 * δ * (1 - δ) / (1 - 2 * δ) * θ₁⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) hν
  linarith

/-- Symmetric extracted work `⟨⟨W⟩⟩` is monotone non-decreasing in `θ` for `0 ≤ δ < 1/2`,
`0 ≤ β`, and `0 ≤ ν₁ ≤ ν₂`. At `δ = 1/2` all `θ`-curves cross (`avgW_sym_at_half` in
`RegimesAndSensitivity`), and for `δ > 1/2` the `θ`-ordering reverses
(`avgW_sym_anti_theta_above_half`), refuting unguarded global `θ`-monotonicity in `.tex:309`. -/
theorem avgW_sym_mono_theta {β ν₁ ν₂ δ θ₁ θ₂ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hθ : θ₁ ≤ θ₂) (hβ : 0 ≤ β)
    (hν₁ : 0 ≤ ν₁) (hν : ν₁ ≤ ν₂) :
    avgW β ν₁ ν₂ δ δ θ₁ ≤ avgW β ν₁ ν₂ δ δ θ₂ := by
  rw [avgW_def, avgW_def]
  have ht : 0 ≤ Real.tanh (β * ν₁) := tanh_nonneg_of_nonneg (mul_nonneg hβ hν₁)
  have hdiff :
      2 * ((1 - 2 * δ) * θ₂ * ν₂ - (θ₂ + (1 - 2 * θ₂) * (δ + δ - 2 * δ * δ)) * ν₁) *
          Real.tanh (β * ν₁) -
        2 * ((1 - 2 * δ) * θ₁ * ν₂ - (θ₁ + (1 - 2 * θ₁) * (δ + δ - 2 * δ * δ)) * ν₁) *
          Real.tanh (β * ν₁) =
        2 * (θ₂ - θ₁) * (1 - 2 * δ) * (ν₂ - (1 - 2 * δ) * ν₁) * Real.tanh (β * ν₁) := by
    ring
  have h12δ : 0 ≤ 1 - 2 * δ := by linarith
  have hgap : 0 ≤ ν₂ - (1 - 2 * δ) * ν₁ := by nlinarith
  have hθd : 0 ≤ θ₂ - θ₁ := sub_nonneg.mpr hθ
  have hnonneg : 0 ≤ 2 * (θ₂ - θ₁) * (1 - 2 * δ) * (ν₂ - (1 - 2 * δ) * ν₁) *
      Real.tanh (β * ν₁) := by positivity
  linarith

/-- Asymmetric combined efficiency identity (`PropreEff`, Eq. 332). -/
theorem avgW_sum_div_avgQM_sum_eq_asyEta {β ν₁ ν₂ δ ζ θ : ℝ}
    (hQM : avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ ≠ 0) :
    (avgW β ν₁ ν₂ δ ζ θ + avgW β ν₁ ν₂ ζ δ θ) /
      (avgQM β ν₁ ν₂ δ θ + avgQM β ν₁ ν₂ ζ θ) = asyEta ν₁ ν₂ δ ζ θ := by
  rw [avgQM_add_sym_eq] at hQM
  have h1δζ : 1 - δ - ζ ≠ 0 := fun h ↦ hQM (by simp [h])
  have hθ : θ ≠ 0 := fun h ↦ hQM (by simp [h])
  have hν₂ : ν₂ ≠ 0 := fun h ↦ hQM (by simp [h])
  have ht : Real.tanh (β * ν₁) ≠ 0 := fun h ↦ hQM (by simp [h])
  rw [avgW_add_sym_eq, avgQM_add_sym_eq, asyEta_def, mul_div_mul_right _ _ ht]
  field_simp [h1δζ, hθ, hν₂]
  ring

/-- Asymmetric combined efficiency is upper-bounded by Otto efficiency `1 - ν₁ / ν₂` (`PropE`,
Eq. 336). -/
theorem asyEta_le_otto {ν₁ ν₂ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ) (hδζ : δ + ζ < 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 < ν₂) :
    asyEta ν₁ ν₂ δ ζ θ ≤ 1 - ν₁ / ν₂ := by
  rw [asyEta_def]
  have hden : 0 < (1 - δ - ζ) * θ := mul_pos (by linarith) hθ0
  have hdiff : (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) - (1 - δ - ζ) * θ =
      (δ * (1 - ζ) + ζ * (1 - δ)) * (1 - θ) + 2 * δ * θ * ζ := by ring
  have h1δ : 0 ≤ 1 - δ := by linarith
  have h1ζ : 0 ≤ 1 - ζ := by linarith
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have h1 : 1 ≤ (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) /
      ((1 - δ - ζ) * θ) := by
    rw [le_div_iff₀ hden, one_mul, ← sub_nonneg, hdiff]
    positivity
  have hν : 0 ≤ ν₁ / ν₂ := div_nonneg hν₁ hν₂.le
  have hmul : ν₁ / ν₂ ≤ (ν₁ / ν₂) *
      ((θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) / ((1 - δ - ζ) * θ)) := by
    calc
      ν₁ / ν₂ = (ν₁ / ν₂) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hν
  linarith

/-- Witness showing that for an asymmetric cycle (`δ ≠ ζ`), the forward-only efficiency
`⟨⟨W⟩⟩_F / ⟨⟨Q_M⟩⟩_F` can strictly exceed the Otto efficiency `1 - ν₁ / ν₂`. -/
theorem exists_forward_eff_gt_otto :
    ∃ β ν₁ ν₂ δ ζ θ : ℝ,
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ 0 ≤ δ ∧ δ < 1 / 2 ∧
      0 ≤ ζ ∧ ζ ≤ 1 / 2 ∧ δ + ζ < 1 ∧ 0 < θ ∧ θ ≤ 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧
      1 - ν₁ / ν₂ < avgW β ν₁ ν₂ δ ζ θ / avgQM β ν₁ ν₂ δ θ := by
  refine ⟨1, 1, 2, 0, 1 / 2, 3 / 4, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_⟩
  · rw [avgQM_def]
    have ht : 0 < Real.tanh (1 * 1) := tanh_pos_of_pos (by norm_num)
    have hnum : 2 * (1 - 2 * (0 : ℝ)) * (3 / 4) * 2 = 3 := by norm_num
    rw [hnum]
    positivity
  · rw [avgW_def, avgQM_def]
    have ht : Real.tanh (1 * 1) ≠ 0 := (tanh_pos_of_pos (by norm_num)).ne'
    rw [mul_div_mul_right _ _ ht]
    norm_num

/-! ### Monitored vs. unmonitored decomposition (Sec. II.F, Eqs. `Wow`, `444`) -/

/-- Projective dephasing map `Δ_B(X) = ∑ m, |m⟩_B⟨m| X |m⟩_B⟨m|` in eigenbasis `B ∈ U(2)`. -/
def dephase (B : Matrix.unitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ m : Fin 2, basisProj B m * X * basisProj B m

lemma dephase_def (B : Matrix.unitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    dephase B X = ∑ m : Fin 2, basisProj B m * X * basisProj B m := by rfl

/-- Off-diagonal coherence part `X - Δ_B(X)` in eigenbasis `B ∈ U(2)`. -/
def offDiag (B : Matrix.unitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  X - dephase B X

lemma offDiag_def (B : Matrix.unitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    offDiag B X = X - dephase B X := by rfl

/-- Decomposition `X = Δ_B(X) + offDiag B X`. -/
lemma dephase_add_offDiag (B : Matrix.unitaryGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    dephase B X + offDiag B X = X := by
  rw [offDiag_def, add_sub_cancel]

private lemma basisProj_mul_self_part (B : Matrix.unitaryGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 2) :
    basisProj B m * X * basisProj B m = (B.1ᴴ * X * B.1) m m • basisProj B m := by
  have hmid (M : Matrix (Fin 2) (Fin 2) ℂ) :
      Matrix.single m m (1 : ℂ) * M * Matrix.single m m 1 = M m m • Matrix.single m m 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [Matrix.mul_apply, Matrix.single_apply]
  rw [basisProj_def]
  calc
    B.1 * Matrix.single m m 1 * B.1ᴴ * X * (B.1 * Matrix.single m m 1 * B.1ᴴ)
        = B.1 * (Matrix.single m m 1 * (B.1ᴴ * X * B.1) * Matrix.single m m 1) * B.1ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = B.1 * ((B.1ᴴ * X * B.1) m m • Matrix.single m m 1) * B.1ᴴ := by rw [hmid]
    _ = (B.1ᴴ * X * B.1) m m • (B.1 * Matrix.single m m 1 * B.1ᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Explicit spectral expansion `Δ_B(X) = (Bᴴ X B)₀₀ |+⟩⟨+| + (Bᴴ X B)₁₁ |-⟩⟨-|`. -/
lemma dephase_eq_sum_diag (B : Matrix.unitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    dephase B X =
      (B.1ᴴ * X * B.1) 0 0 • basisProj B 0 + (B.1ᴴ * X * B.1) 1 1 • basisProj B 1 := by
  rw [dephase_def, Fin.sum_univ_two, basisProj_mul_self_part, basisProj_mul_self_part]

/-- Explicit off-diagonal expansion `offDiag B X` in the `B` eigenbasis. -/
lemma offDiag_eq_sum (B : Matrix.unitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    offDiag B X =
      (B.1ᴴ * X * B.1) 0 1 • (B.1 * Matrix.single 0 1 1 * B.1ᴴ) +
        (B.1ᴴ * X * B.1) 1 0 • (B.1 * Matrix.single 1 0 1 * B.1ᴴ) := by
  have hM : B.1ᴴ * X * B.1 =
      ∑ a : Fin 2, ∑ b : Fin 2, (B.1ᴴ * X * B.1) a b • Matrix.single a b (1 : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  have hX : X = ∑ a : Fin 2, ∑ b : Fin 2,
      (B.1ᴴ * X * B.1) a b • (B.1 * Matrix.single a b (1 : ℂ) * B.1ᴴ) := by
    calc
      X = (B.1 * B.1ᴴ) * X * (B.1 * B.1ᴴ) := by
          rw [unitary_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
      _ = B.1 * (B.1ᴴ * X * B.1) * B.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = B.1 * (∑ a : Fin 2, ∑ b : Fin 2,
            (B.1ᴴ * X * B.1) a b • Matrix.single a b 1) * B.1ᴴ := by rw [← hM]
      _ = _ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [offDiag_def, dephase_eq_sum_diag]
  conv_lhs => lhs; rw [hX]
  simp only [Fin.sum_univ_two, basisProj_def]
  abel

/-- Unmonitored initial thermal state `ρ₁ = e^{-β H₁} / Z` at point **A**. -/
def unmonitoredState1 (B₁ : Matrix.unitaryGroup (Fin 2) ℂ) (β ν₁ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.gibbsDensity (twoLevelHam B₁ ν₁) β⁻¹

lemma unmonitoredState1_def (B₁ : Matrix.unitaryGroup (Fin 2) ℂ) (β ν₁ : ℝ) :
    unmonitoredState1 B₁ β ν₁ = Matrix.gibbsDensity (twoLevelHam B₁ ν₁) β⁻¹ := by rfl

/-- Unmonitored state `ρ₂ = U ρ₁ U†` at point **B** after expansion unitary `U`. -/
def unmonitoredState2 (B₁ U : Matrix.unitaryGroup (Fin 2) ℂ) (β ν₁ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  U.1 * unmonitoredState1 B₁ β ν₁ * U.1ᴴ

lemma unmonitoredState2_def (B₁ U : Matrix.unitaryGroup (Fin 2) ℂ) (β ν₁ : ℝ) :
    unmonitoredState2 B₁ U β ν₁ = U.1 * unmonitoredState1 B₁ β ν₁ * U.1ᴴ := by rfl

/-- Unmonitored state `ρ₃ = Φ(ρ₂)` at point **C** after channel `Φ`. -/
def unmonitoredState3 (B₁ U : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (β ν₁ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Φ (unmonitoredState2 B₁ U β ν₁)

lemma unmonitoredState3_def (B₁ U : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (β ν₁ : ℝ) :
    unmonitoredState3 B₁ U Φ β ν₁ = Φ (unmonitoredState2 B₁ U β ν₁) := by rfl

/-- Unmonitored state `ρ₄ = V ρ₃ V†` at point **D** after compression unitary `V`. -/
def unmonitoredState4 (B₁ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (β ν₁ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  V.1 * unmonitoredState3 B₁ U Φ β ν₁ * V.1ᴴ

lemma unmonitoredState4_def (B₁ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (β ν₁ : ℝ) :
    unmonitoredState4 B₁ U V Φ β ν₁ = V.1 * unmonitoredState3 B₁ U Φ β ν₁ * V.1ᴴ := by rfl

/-- Unmonitored average channel heat `⟨Q_M⟩^{um} = Re Tr[(ρ₃ - ρ₂) H₂]`. -/
def unmonitoredQM (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (β ν₁ ν₂ : ℝ) : ℝ :=
  Complex.re ((unmonitoredState3 B₁ U Φ β ν₁ - unmonitoredState2 B₁ U β ν₁) *
    twoLevelHam B₂ ν₂).trace

lemma unmonitoredQM_def (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (β ν₁ ν₂ : ℝ) :
    unmonitoredQM B₁ B₂ U Φ β ν₁ ν₂ =
      Complex.re ((unmonitoredState3 B₁ U Φ β ν₁ - unmonitoredState2 B₁ U β ν₁) *
        twoLevelHam B₂ ν₂).trace := by rfl

/-- Unmonitored average bath heat `⟨Q_T⟩^{um} = Re Tr[(ρ₁ - ρ₄) H₁]`. -/
def unmonitoredQT (B₁ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (β ν₁ : ℝ) : ℝ :=
  Complex.re ((unmonitoredState1 B₁ β ν₁ - unmonitoredState4 B₁ U V Φ β ν₁) *
    twoLevelHam B₁ ν₁).trace

lemma unmonitoredQT_def (B₁ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (β ν₁ : ℝ) :
    unmonitoredQT B₁ U V Φ β ν₁ =
      Complex.re ((unmonitoredState1 B₁ β ν₁ - unmonitoredState4 B₁ U V Φ β ν₁) *
        twoLevelHam B₁ ν₁).trace := by rfl

/-- Unmonitored average extracted work `⟨W⟩^{um} = ⟨Q_M⟩^{um} + ⟨Q_T⟩^{um}`. -/
def unmonitoredW (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (β ν₁ ν₂ : ℝ) : ℝ :=
  unmonitoredQM B₁ B₂ U Φ β ν₁ ν₂ + unmonitoredQT B₁ U V Φ β ν₁

lemma unmonitoredW_def (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (β ν₁ ν₂ : ℝ) :
    unmonitoredW B₁ B₂ U V Φ β ν₁ ν₂ =
      unmonitoredQM B₁ B₂ U Φ β ν₁ ν₂ + unmonitoredQT B₁ U V Φ β ν₁ := by rfl

private lemma re_trace_mul_twoLevelHam (B : Matrix.unitaryGroup (Fin 2) ℂ) (ν : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Complex.re (M * twoLevelHam B ν).trace =
      ν * (Complex.re ((B.1ᴴ * M * B.1) 0 0) - Complex.re ((B.1ᴴ * M * B.1) 1 1)) := by
  have hdiag (k : Fin 2) : (M * basisProj B k).trace = (B.1ᴴ * M * B.1) k k := by
    have h := (Matrix.trace_mul_single (B.1ᴴ * M * B.1) k k (1 : ℂ)).symm
    simp only [MulOpposite.op_one, one_smul] at h
    rw [h, basisProj_def]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm _ B.1ᴴ]
    simp only [Matrix.mul_assoc]
  rw [twoLevelHam_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub,
    Matrix.trace_sub, hdiag 0, hdiag 1, Complex.re_ofReal_mul, Complex.sub_re]

private lemma unmonitoredState2_diag (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ)
    (β ν₁ : ℝ) (hβ : β ≠ 0) (m : Fin 2) :
    (B₂.1ᴴ * unmonitoredState2 B₁ U β ν₁ * B₂.1) m m =
      ((∑ n : Fin 2, gibbsPop β ν₁ n * transProbU B₁ B₂ U n m : ℝ) : ℂ) := by
  rw [unmonitoredState2_def, unmonitoredState1_def, gibbsDensity_twoLevelHam B₁ β ν₁ hβ]
  have hW : B₂.1ᴴ * (U.1 * (B₁.1 * Matrix.diagonal (fun n ↦ (gibbsPop β ν₁ n : ℂ)) * B₁.1ᴴ) *
      U.1ᴴ) * B₂.1 =
      (B₂.1ᴴ * U.1 * B₁.1) * Matrix.diagonal (fun n ↦ (gibbsPop β ν₁ n : ℂ)) *
        (B₂.1ᴴ * U.1 * B₁.1)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hterm (n : Fin 2) :
      ((B₂.1ᴴ * U.1 * B₁.1) * Matrix.diagonal (fun i ↦ (gibbsPop β ν₁ i : ℂ))) m n *
        (B₂.1ᴴ * U.1 * B₁.1)ᴴ n m =
        ((gibbsPop β ν₁ n * ‖(B₂.1ᴴ * U.1 * B₁.1) m n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_right_comm, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm, ← Complex.ofReal_mul]
  rw [hW, Matrix.mul_apply, Fin.sum_univ_two, hterm 0, hterm 1, ← Complex.ofReal_add]
  simp only [transProbU_def, Fin.sum_univ_two]

/-- Unmonitored energy `E₁ = Re Tr(ρ₁ H₁)` at point **A** equals `-ν₁ tanh(β ν₁)`. -/
theorem unmonitored_E1_eq (B₁ : Matrix.unitaryGroup (Fin 2) ℂ) (β ν₁ : ℝ) (hβ : β ≠ 0) :
    Complex.re (unmonitoredState1 B₁ β ν₁ * twoLevelHam B₁ ν₁).trace =
      -ν₁ * Real.tanh (β * ν₁) := by
  rw [re_trace_mul_twoLevelHam, unmonitoredState1_def, gibbsDensity_twoLevelHam B₁ β ν₁ hβ]
  have hconj (k : Fin 2) :
      (B₁.1ᴴ * (B₁.1 * Matrix.diagonal (fun i ↦ (gibbsPop β ν₁ i : ℂ)) * B₁.1ᴴ) * B₁.1) k k =
        (gibbsPop β ν₁ k : ℂ) := by
    calc
      (B₁.1ᴴ * (B₁.1 * Matrix.diagonal (fun i ↦ (gibbsPop β ν₁ i : ℂ)) * B₁.1ᴴ) * B₁.1) k k
          = ((B₁.1ᴴ * B₁.1) * Matrix.diagonal (fun i ↦ (gibbsPop β ν₁ i : ℂ)) *
              (B₁.1ᴴ * B₁.1)) k k := by simp only [Matrix.mul_assoc]
      _ = (gibbsPop β ν₁ k : ℂ) := by
          rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_apply_eq]
  rw [hconj 0, hconj 1, Complex.ofReal_re, Complex.ofReal_re]
  have hdiff : gibbsPop β ν₁ 0 - gibbsPop β ν₁ 1 = -Real.tanh (β * ν₁) := by
    linarith [gibbsPop_one_sub_zero β ν₁]
  rw [hdiff]
  ring

/-- Unmonitored energy `E₂ = Re Tr(ρ₂ H₂)` at point **B** depends only on `δ` (`Δ_{B₂}(ρ₂)`). -/
theorem unmonitored_E2_eq (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ) (β ν₁ ν₂ : ℝ)
    (hβ : β ≠ 0) :
    Complex.re (unmonitoredState2 B₁ U β ν₁ * twoLevelHam B₂ ν₂).trace =
      -(1 - 2 * deltaOf B₁ B₂ U) * ν₂ * Real.tanh (β * ν₁) := by
  rw [re_trace_mul_twoLevelHam, unmonitoredState2_diag _ _ _ _ _ hβ,
    unmonitoredState2_diag _ _ _ _ _ hβ, Complex.ofReal_re, Complex.ofReal_re]
  simp only [Fin.sum_univ_two, transProbU_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have hdiff : gibbsPop β ν₁ 1 - gibbsPop β ν₁ 0 = Real.tanh (β * ν₁) :=
    gibbsPop_one_sub_zero β ν₁
  have hlin : (gibbsPop β ν₁ 0 * (1 - deltaOf B₁ B₂ U) + gibbsPop β ν₁ 1 * deltaOf B₁ B₂ U) -
      (gibbsPop β ν₁ 0 * deltaOf B₁ B₂ U + gibbsPop β ν₁ 1 * (1 - deltaOf B₁ B₂ U)) =
      -(1 - 2 * deltaOf B₁ B₂ U) * (gibbsPop β ν₁ 1 - gibbsPop β ν₁ 0) := by ring
  rw [hlin, hdiff]
  ring

private lemma dephase_unmonitoredState2_eq (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ) (β ν₁ : ℝ)
    (hβ : β ≠ 0) :
    dephase B₂ (unmonitoredState2 B₁ U β ν₁) =
      (Complex.re ((B₂.1ᴴ * unmonitoredState2 B₁ U β ν₁ * B₂.1) 0 0) : ℂ) • basisProj B₂ 0 +
        (Complex.re ((B₂.1ᴴ * unmonitoredState2 B₁ U β ν₁ * B₂.1) 1 1) : ℂ) • basisProj B₂ 1 ∧
      Complex.re ((B₂.1ᴴ * unmonitoredState2 B₁ U β ν₁ * B₂.1) 0 0) -
        Complex.re ((B₂.1ᴴ * unmonitoredState2 B₁ U β ν₁ * B₂.1) 1 1) =
        -(1 - 2 * deltaOf B₁ B₂ U) * Real.tanh (β * ν₁) := by
  have hdiag (m : Fin 2) :
      (B₂.1ᴴ * unmonitoredState2 B₁ U β ν₁ * B₂.1) m m =
        (Complex.re ((B₂.1ᴴ * unmonitoredState2 B₁ U β ν₁ * B₂.1) m m) : ℂ) := by
    rw [unmonitoredState2_diag B₁ B₂ U β ν₁ hβ, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [dephase_eq_sum_diag]
    congr 1 <;> congr 1
    · exact hdiag 0
    · exact hdiag 1
  · simp only [unmonitoredState2_diag B₁ B₂ U β ν₁ hβ, Complex.ofReal_re, Fin.sum_univ_two,
      transProbU_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [← gibbsPop_one_sub_zero β ν₁]
    ring

private lemma basisProj_conj_diag (B : Matrix.unitaryGroup (Fin 2) ℂ) (a b : Fin 2) :
    (B.1ᴴ * basisProj B a * B.1) b b = if a = b then 1 else 0 := by
  rw [basisProj_def, ← Matrix.mul_assoc B.1ᴴ, ← Matrix.mul_assoc B.1ᴴ,
    unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_assoc, unitary_conjTranspose_mul,
    Matrix.mul_one, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- For any unital quantum channel `Φ`, applying `Φ` to the `B₂`-dephased state `Δ_{B₂}(ρ₂)`
reproduces the exact monitored channel heat `⟨⟨Q_M⟩⟩_F`. -/
theorem unmonitored_QM_dephase_eq_avgQM (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (hun : Φ 1 = 1) (β ν₁ ν₂ : ℝ) (hβ : β ≠ 0) :
    Complex.re ((Φ (dephase B₂ (unmonitoredState2 B₁ U β ν₁)) -
      dephase B₂ (unmonitoredState2 B₁ U β ν₁)) * twoLevelHam B₂ ν₂).trace =
      avgQM β ν₁ ν₂ (deltaOf B₁ B₂ U) (thetaOf B₂ Φ) := by
  set ρ₂ := unmonitoredState2 B₁ U β ν₁
  set q₀ : ℝ := Complex.re ((B₂.1ᴴ * ρ₂ * B₂.1) 0 0)
  set q₁ : ℝ := Complex.re ((B₂.1ᴴ * ρ₂ * B₂.1) 1 1)
  have ⟨hdeph, hqdiff⟩ := dephase_unmonitoredState2_eq B₁ B₂ U β ν₁ hβ
  change dephase B₂ ρ₂ = (q₀ : ℂ) • basisProj B₂ 0 + (q₁ : ℂ) • basisProj B₂ 1 at hdeph
  change q₀ - q₁ = -(1 - 2 * deltaOf B₁ B₂ U) * Real.tanh (β * ν₁) at hqdiff
  have hΦd :
      Φ (dephase B₂ ρ₂) = (q₀ : ℂ) • Φ (basisProj B₂ 0) + (q₁ : ℂ) • Φ (basisProj B₂ 1) := by
    rw [hdeph, map_add, map_smul, map_smul]
  have hE3 : Complex.re (Φ (dephase B₂ ρ₂) * twoLevelHam B₂ ν₂).trace =
      ν₂ * (q₀ - q₁) * (1 - 2 * thetaOf B₂ Φ) := by
    rw [re_trace_mul_twoLevelHam, hΦd]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    change ν₂ * (q₀ * transProbChannel B₂ Φ 0 0 + q₁ * transProbChannel B₂ Φ 1 0 -
      (q₀ * transProbChannel B₂ Φ 0 1 + q₁ * transProbChannel B₂ Φ 1 1)) = _
    rw [transProbChannel_eq B₂ hΦ 0 0, transProbChannel_eq B₂ hΦ 0 1,
      transProbChannel_eq B₂ hΦ 1 0, transProbChannel_eq B₂ hΦ 1 1, hParamOf_eq_one B₂ hun]
    ring
  have hE2d : Complex.re (dephase B₂ ρ₂ * twoLevelHam B₂ ν₂).trace = ν₂ * (q₀ - q₁) := by
    rw [re_trace_mul_twoLevelHam, hdeph]
    simp [Matrix.mul_add, Matrix.add_mul, basisProj_conj_diag]
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, hE3, hE2d, hqdiff, avgQM_def]
  ring

private lemma conj_rotatedPauli_basis (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 4)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    B₂.1ᴴ * (rotatedPauli B₂ i * (B₂.1 * X * B₂.1ᴴ) * (rotatedPauli B₂ i)ᴴ) * B₂.1 =
      pauliMat i * X * pauliMat i := by
  have hh : (rotatedPauli B₂ i)ᴴ = rotatedPauli B₂ i := by
    rw [rotatedPauli_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (isHermitian_pauliMat i).eq, Matrix.mul_assoc]
  rw [hh, rotatedPauli_def]
  calc
    B₂.1ᴴ * ((B₂.1 * pauliMat i * B₂.1ᴴ) * (B₂.1 * X * B₂.1ᴴ) *
        (B₂.1 * pauliMat i * B₂.1ᴴ)) * B₂.1
        = (B₂.1ᴴ * B₂.1) * pauliMat i * (B₂.1ᴴ * B₂.1) * X *
            (B₂.1ᴴ * B₂.1) * pauliMat i * (B₂.1ᴴ * B₂.1) := by
          simp only [Matrix.mul_assoc]
    _ = pauliMat i * X * pauliMat i := by
        rw [unitary_conjTranspose_mul]
        simp only [Matrix.one_mul, Matrix.mul_one]

private lemma dephase_pauliChannel_offDiag (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    dephase B₂ (pauliChannel B₂ p (offDiag B₂ X)) = 0 := by
  have hdiag (a b : Fin 2) (hab : a ≠ b) (m : Fin 2) :
      (B₂.1ᴴ * pauliChannel B₂ p (B₂.1 * Matrix.single a b (1 : ℂ) * B₂.1ᴴ) * B₂.1) m m = 0 := by
    rw [pauliChannel_apply B₂ hp]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, conj_rotatedPauli_basis]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hz : (pauliMat i * Matrix.single a b (1 : ℂ) * pauliMat i) m m = 0 := by
      fin_cases a <;> fin_cases b
      · contradiction
      · fin_cases i <;> fin_cases m <;>
          simp [pauliMat_zero, pauliMat_one, pauliMat_two, pauliMat_three, TauCeti.pauli_apply,
            Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.single_apply, Fin.sum_univ_two]
      · fin_cases i <;> fin_cases m <;>
          simp [pauliMat_zero, pauliMat_one, pauliMat_two, pauliMat_three, TauCeti.pauli_apply,
            Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.single_apply, Fin.sum_univ_two]
      · contradiction
    rw [hz, mul_zero]
  rw [dephase_eq_sum_diag, offDiag_eq_sum]
  simp only [map_add, map_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hdiag 0 1 Fin.zero_ne_one 0, hdiag 1 0 Fin.zero_ne_one.symm 0,
    hdiag 0 1 Fin.zero_ne_one 1, hdiag 1 0 Fin.zero_ne_one.symm 1]
  simp

private lemma offDiag_pauliChannel_dephase (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    offDiag B₂ (pauliChannel B₂ p (dephase B₂ X)) = 0 := by
  have hoff (c a b : Fin 2) (hab : a ≠ b) :
      (B₂.1ᴴ * pauliChannel B₂ p (basisProj B₂ c) * B₂.1) a b = 0 := by
    rw [pauliChannel_apply B₂ hp, basisProj_def]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, conj_rotatedPauli_basis]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hz : (pauliMat i * Matrix.single c c (1 : ℂ) * pauliMat i) a b = 0 := by
      fin_cases a <;> fin_cases b
      · contradiction
      · fin_cases i <;> fin_cases c <;>
          simp [pauliMat_zero, pauliMat_one, pauliMat_two, pauliMat_three, TauCeti.pauli_apply,
            Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.single_apply, Fin.sum_univ_two]
      · fin_cases i <;> fin_cases c <;>
          simp [pauliMat_zero, pauliMat_one, pauliMat_two, pauliMat_three, TauCeti.pauli_apply,
            Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.single_apply, Fin.sum_univ_two]
      · contradiction
    rw [hz, mul_zero]
  rw [offDiag_eq_sum, dephase_eq_sum_diag]
  simp only [map_add, map_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hoff 0 0 1 Fin.zero_ne_one, hoff 1 0 1 Fin.zero_ne_one,
    hoff 0 1 0 Fin.zero_ne_one.symm, hoff 1 1 0 Fin.zero_ne_one.symm]
  simp

/-- A Pauli channel commutes with `B₂`-dephasing: `Δ_{B₂}(Φ(X)) = Φ(Δ_{B₂}(X))`. -/
theorem pauliChannel_dephase_comm (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    dephase B₂ (pauliChannel B₂ p X) = pauliChannel B₂ p (dephase B₂ X) := by
  have hlin : pauliChannel B₂ p X =
      pauliChannel B₂ p (dephase B₂ X) + pauliChannel B₂ p (offDiag B₂ X) := by
    rw [← map_add, dephase_add_offDiag]
  have hdeph_add (A C : Matrix (Fin 2) (Fin 2) ℂ) :
      dephase B₂ (A + C) = dephase B₂ A + dephase B₂ C := by
    simp only [dephase_def, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  have hdiag : dephase B₂ (pauliChannel B₂ p (dephase B₂ X)) =
      pauliChannel B₂ p (dephase B₂ X) := by
    have h0 := offDiag_pauliChannel_dephase B₂ hp X
    rw [offDiag_def, sub_eq_zero] at h0
    exact h0.symm
  rw [hlin, hdeph_add, dephase_pauliChannel_offDiag B₂ hp X, add_zero, hdiag]

/-- Unmonitored state decomposition at point **C** (Eq. `Wow`, Eq. 351) for Pauli channels:
`ρ₃ = Δ_{B₂}(ρ₃) + Φ(offDiag B₂ ρ₂)`. -/
theorem unmonitored_state_decomp_C (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ)
    {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (β ν₁ : ℝ) (hβ : β ≠ 0) :
    unmonitoredState3 B₁ U (pauliChannel B₂ p) β ν₁ =
      dephase B₂ (unmonitoredState3 B₁ U (pauliChannel B₂ p) β ν₁) +
        pauliChannel B₂ p (offDiag B₂ (unmonitoredState2 B₁ U β ν₁)) := by
  rw [unmonitoredState3_def, unmonitoredState2_def, unmonitoredState1_def,
    gibbsDensity_twoLevelHam B₁ β ν₁ hβ, pauliChannel_dephase_comm B₂ hp, ← map_add,
    dephase_add_offDiag]

/-- Unmonitored state decomposition at point **D** (Eq. `444`, Eq. 357) for Pauli channels:
`ρ₄ = V Δ_{B₂}(ρ₃) V† + V Φ(offDiag B₂ ρ₂) V†`, where the first term evolves the dephased state
at **C** (carrying the monitored energy `E₄^{mon}`). -/
theorem unmonitored_state_decomp_D (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (β ν₁ : ℝ) (hβ : β ≠ 0) :
    unmonitoredState4 B₁ U V (pauliChannel B₂ p) β ν₁ =
      V.1 * dephase B₂ (unmonitoredState3 B₁ U (pauliChannel B₂ p) β ν₁) * V.1ᴴ +
        V.1 * pauliChannel B₂ p (offDiag B₂ (unmonitoredState2 B₁ U β ν₁)) * V.1ᴴ := by
  rw [unmonitoredState4_def]
  nth_rw 1 [unmonitored_state_decomp_C B₁ B₂ U hp β ν₁ hβ]
  simp only [Matrix.mul_add, Matrix.add_mul]

private lemma re_trace_mul_twoLevelHam_eq_zero_of_dephase_zero
    (B : Matrix.unitaryGroup (Fin 2) ℂ) {M : Matrix (Fin 2) (Fin 2) ℂ} (ν : ℝ)
    (hM : dephase B M = 0) :
    Complex.re (M * twoLevelHam B ν).trace = 0 := by
  rw [dephase_eq_sum_diag] at hM
  have hdiag (m : Fin 2) : (B.1ᴴ * M * B.1) m m = 0 := by
    have hbij := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ (B.1ᴴ * N * B.1) m m) hM
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, basisProj_conj_diag, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.zero_apply] at hbij
    fin_cases m <;> simpa using hbij
  rw [re_trace_mul_twoLevelHam, hdiag 0, hdiag 1]
  simp

/-- For every Pauli channel `Φ = pauliChannel B₂ p`, the unmonitored channel heat coincides
identically with the monitored average `⟨Q_M⟩^{um} = ⟨⟨Q_M⟩⟩_F`, independent of `B₂`-coherences
in `ρ₂`. -/
theorem unmonitored_QM_eq_avgQM (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ)
    {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin 4, p i = 1) (β ν₁ ν₂ : ℝ)
    (hβ : β ≠ 0) :
    unmonitoredQM B₁ B₂ U (pauliChannel B₂ p) β ν₁ ν₂ =
      avgQM β ν₁ ν₂ (deltaOf B₁ B₂ U) (thetaOf B₂ (pauliChannel B₂ p)) := by
  set Φ := pauliChannel B₂ p
  have hΦ : Matrix.IsQuantumChannel Φ := isQuantumChannel_pauliChannel B₂ hp hsum
  have hun : Φ 1 = 1 := pauliChannel_one B₂ hp hsum
  set ρ₂ := unmonitoredState2 B₁ U β ν₁
  have hE3_off : Complex.re (Φ (offDiag B₂ ρ₂) * twoLevelHam B₂ ν₂).trace = 0 :=
    re_trace_mul_twoLevelHam_eq_zero_of_dephase_zero B₂ ν₂ (dephase_pauliChannel_offDiag B₂ hp ρ₂)
  have hE2_off : Complex.re (offDiag B₂ ρ₂ * twoLevelHam B₂ ν₂).trace = 0 := by
    refine re_trace_mul_twoLevelHam_eq_zero_of_dephase_zero B₂ ν₂ ?_
    rw [dephase_eq_sum_diag]
    have hdiag (m : Fin 2) : (B₂.1ᴴ * offDiag B₂ ρ₂ * B₂.1) m m = 0 := by
      rw [offDiag_eq_sum]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hsingle (a b : Fin 2) (hab : a ≠ b) :
          (B₂.1ᴴ * (B₂.1 * Matrix.single a b (1 : ℂ) * B₂.1ᴴ) * B₂.1) m m = 0 := by
        rw [← Matrix.mul_assoc B₂.1ᴴ, ← Matrix.mul_assoc B₂.1ᴴ, unitary_conjTranspose_mul,
          Matrix.one_mul, Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one,
          Matrix.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ (hab (h.1.trans h.2.symm)).elim
      rw [hsingle 0 1 Fin.zero_ne_one, hsingle 1 0 Fin.zero_ne_one.symm]
      simp
    rw [hdiag 0, hdiag 1]
    simp
  have hdecomp : (unmonitoredState3 B₁ U Φ β ν₁ - ρ₂) * twoLevelHam B₂ ν₂ =
      (Φ (dephase B₂ ρ₂) - dephase B₂ ρ₂) * twoLevelHam B₂ ν₂ +
        Φ (offDiag B₂ ρ₂) * twoLevelHam B₂ ν₂ - offDiag B₂ ρ₂ * twoLevelHam B₂ ν₂ := by
    rw [unmonitoredState3_def]
    have h1 : Φ ρ₂ = Φ (dephase B₂ ρ₂) + Φ (offDiag B₂ ρ₂) := by
      rw [← map_add, dephase_add_offDiag]
    have h2 : ρ₂ = dephase B₂ ρ₂ + offDiag B₂ ρ₂ := (dephase_add_offDiag B₂ ρ₂).symm
    conv_lhs => lhs; lhs; rw [h1]
    conv_lhs => lhs; rhs; rw [h2]
    simp only [Matrix.sub_mul, Matrix.add_mul]
    abel
  rw [unmonitoredQM_def]
  change Complex.re ((unmonitoredState3 B₁ U Φ β ν₁ - ρ₂) * twoLevelHam B₂ ν₂).trace = _
  rw [hdecomp, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re, hE3_off,
    hE2_off, add_zero, sub_zero]
  exact unmonitored_QM_dephase_eq_avgQM B₁ B₂ U hΦ hun β ν₁ ν₂ hβ

/-- Exact unmonitored vs. monitored bath-heat comparison for Pauli channels:
`⟨Q_T⟩^{um} = ⟨⟨Q_T⟩⟩ - Re Tr[V Φ(offDiag_{B₂}(ρ₂)) V† H₁]`. -/
theorem unmonitored_QT_eq_avgQT_sub (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin 4, p i = 1) (β ν₁ : ℝ) (hβ : β ≠ 0) :
    unmonitoredQT B₁ U V (pauliChannel B₂ p) β ν₁ =
      avgQT β ν₁ (deltaOf B₁ B₂ U) (zetaOf B₁ B₂ V) (thetaOf B₂ (pauliChannel B₂ p)) -
        Complex.re ((V.1 * pauliChannel B₂ p (offDiag B₂ (unmonitoredState2 B₁ U β ν₁)) * V.1ᴴ) *
          twoLevelHam B₁ ν₁).trace := by
  set Φ := pauliChannel B₂ p
  have hΦ : Matrix.IsQuantumChannel Φ := isQuantumChannel_pauliChannel B₂ hp hsum
  have hun : Φ 1 = 1 := pauliChannel_one B₂ hp hsum
  set ρ₂ := unmonitoredState2 B₁ U β ν₁
  set q₀ : ℝ := Complex.re ((B₂.1ᴴ * ρ₂ * B₂.1) 0 0)
  set q₁ : ℝ := Complex.re ((B₂.1ᴴ * ρ₂ * B₂.1) 1 1)
  have ⟨hdeph2, hqdiff⟩ := dephase_unmonitoredState2_eq B₁ B₂ U β ν₁ hβ
  change dephase B₂ ρ₂ = (q₀ : ℂ) • basisProj B₂ 0 + (q₁ : ℂ) • basisProj B₂ 1 at hdeph2
  change q₀ - q₁ = -(1 - 2 * deltaOf B₁ B₂ U) * Real.tanh (β * ν₁) at hqdiff
  have hdeph3 : dephase B₂ (unmonitoredState3 B₁ U Φ β ν₁) =
      ((q₀ * (1 - thetaOf B₂ Φ) + q₁ * thetaOf B₂ Φ : ℝ) : ℂ) • basisProj B₂ 0 +
        ((q₀ * thetaOf B₂ Φ + q₁ * (1 - thetaOf B₂ Φ) : ℝ) : ℂ) • basisProj B₂ 1 := by
    have h0 := offDiag_pauliChannel_dephase B₂ hp ρ₂
    rw [offDiag_def, sub_eq_zero] at h0
    have hcomm :
        dephase B₂ (unmonitoredState3 B₁ U Φ β ν₁) = dephase B₂ (Φ (dephase B₂ ρ₂)) := by
      rw [unmonitoredState3_def, pauliChannel_dephase_comm B₂ hp]
      exact h0
    rw [hcomm, dephase_eq_sum_diag, hdeph2]
    simp only [map_add, map_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hre_entry (a b : Fin 2) :
        (B₂.1ᴴ * Φ (basisProj B₂ a) * B₂.1) b b = (transProbChannel B₂ Φ a b : ℂ) := by
      have hh : (B₂.1ᴴ * Φ (basisProj B₂ a) * B₂.1).IsHermitian := by
        have hbp : (basisProj B₂ a).IsHermitian := (posSemidef_basisProj B₂ a).isHermitian
        have hΦh := hΦ.isHermitian hbp
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hΦh.eq, Matrix.mul_assoc]
      have h00 := hh.apply b b
      rw [transProbChannel_def]
      exact (Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using h00)).symm
    rw [hre_entry 0 0, hre_entry 1 0, hre_entry 0 1, hre_entry 1 1,
      transProbChannel_eq B₂ hΦ 0 0, transProbChannel_eq B₂ hΦ 0 1,
      transProbChannel_eq B₂ hΦ 1 0, transProbChannel_eq B₂ hΦ 1 1, hParamOf_eq_one B₂ hun]
    simp only [sub_self, zero_add, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  set r₀ : ℝ := q₀ * (1 - thetaOf B₂ Φ) + q₁ * thetaOf B₂ Φ
  set r₁ : ℝ := q₀ * thetaOf B₂ Φ + q₁ * (1 - thetaOf B₂ Φ)
  have hE4_deph :
      Complex.re ((V.1 * dephase B₂ (unmonitoredState3 B₁ U Φ β ν₁) * V.1ᴴ) *
        twoLevelHam B₁ ν₁).trace =
        -(1 - 2 * deltaOf B₁ B₂ U) * (1 - 2 * thetaOf B₂ Φ) * (1 - 2 * zetaOf B₁ B₂ V) *
          ν₁ * Real.tanh (β * ν₁) := by
    rw [re_trace_mul_twoLevelHam, hdeph3]
    have hconj_bp (k l : Fin 2) :
        Complex.re ((B₁.1ᴴ * (V.1 * basisProj B₂ k * V.1ᴴ) * B₁.1) l l) =
          transProbV B₁ B₂ V k l := by
      rw [basisProj_def, transProbV_def]
      have hM : B₁.1ᴴ * (V.1 * (B₂.1 * Matrix.single k k (1 : ℂ) * B₂.1ᴴ) * V.1ᴴ) * B₁.1 =
          (B₁.1ᴴ * V.1 * B₂.1) * Matrix.single k k 1 * (B₁.1ᴴ * V.1 * B₂.1)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [hM, Matrix.mul_apply, Fin.sum_univ_two]
      have hrow (j : Fin 2) :
          ((B₁.1ᴴ * V.1 * B₂.1) * Matrix.single k k (1 : ℂ)) l j =
            if j = k then (B₁.1ᴴ * V.1 * B₂.1) l k else 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases k <;> fin_cases j <;> simp
      rw [hrow 0, hrow 1]
      fin_cases k <;>
        simp [Matrix.conjTranspose_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          -Complex.ofReal_pow]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, hconj_bp]
    rw [transProbV_eq B₁ B₂ V 0 0, transProbV_eq B₁ B₂ V 0 1,
      transProbV_eq B₁ B₂ V 1 0, transProbV_eq B₁ B₂ V 1 1]
    have hr_diff : r₀ * (1 - zetaOf B₁ B₂ V) + r₁ * zetaOf B₁ B₂ V -
        (r₀ * zetaOf B₁ B₂ V + r₁ * (1 - zetaOf B₁ B₂ V)) =
        (q₀ - q₁) * (1 - 2 * thetaOf B₂ Φ) * (1 - 2 * zetaOf B₁ B₂ V) := by
      simp only [r₀, r₁]
      ring
    change ν₁ * (r₀ * (1 - zetaOf B₁ B₂ V) + r₁ * zetaOf B₁ B₂ V -
      (r₀ * zetaOf B₁ B₂ V + r₁ * (1 - zetaOf B₁ B₂ V))) = _
    rw [hr_diff, hqdiff]
    ring
  rw [unmonitoredQT_def, unmonitored_state_decomp_D B₁ B₂ U V hp β ν₁ hβ]
  have hsplit : (unmonitoredState1 B₁ β ν₁ -
      (V.1 * dephase B₂ (unmonitoredState3 B₁ U Φ β ν₁) * V.1ᴴ +
        V.1 * Φ (offDiag B₂ ρ₂) * V.1ᴴ)) * twoLevelHam B₁ ν₁ =
      unmonitoredState1 B₁ β ν₁ * twoLevelHam B₁ ν₁ -
        (V.1 * dephase B₂ (unmonitoredState3 B₁ U Φ β ν₁) * V.1ᴴ) * twoLevelHam B₁ ν₁ -
        (V.1 * Φ (offDiag B₂ ρ₂) * V.1ᴴ) * twoLevelHam B₁ ν₁ := by
    simp only [Matrix.sub_mul, Matrix.add_mul]
    abel
  rw [hsplit, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re,
    unmonitored_E1_eq B₁ β ν₁ hβ, hE4_deph, avgQT_def]
  ring

/-- Exact unmonitored vs. monitored work comparison for Pauli channels:
`⟨W⟩^{um} = ⟨⟨W⟩⟩_F - Re Tr[V Φ(offDiag_{B₂}(ρ₂)) V† H₁]`. -/
theorem unmonitored_W_eq_avgW_sub (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin 4, p i = 1) (β ν₁ ν₂ : ℝ)
    (hβ : β ≠ 0) :
    unmonitoredW B₁ B₂ U V (pauliChannel B₂ p) β ν₁ ν₂ =
      avgW β ν₁ ν₂ (deltaOf B₁ B₂ U) (zetaOf B₁ B₂ V) (thetaOf B₂ (pauliChannel B₂ p)) -
        Complex.re ((V.1 * pauliChannel B₂ p (offDiag B₂ (unmonitoredState2 B₁ U β ν₁)) * V.1ᴴ) *
          twoLevelHam B₁ ν₁).trace := by
  rw [unmonitoredW_def, unmonitored_QM_eq_avgQM B₁ B₂ U hp hsum β ν₁ ν₂ hβ,
    unmonitored_QT_eq_avgQT_sub B₁ B₂ U V hp hsum β ν₁ hβ, ← avgQM_add_avgQT_eq_avgW]
  ring

/-- When `ρ₂` is diagonal in basis `B₂` (`offDiag B₂ ρ₂ = 0`), monitored and unmonitored
average bath heat and work coincide: `⟨Q_T⟩^{um} = ⟨⟨Q_T⟩⟩` and `⟨W⟩^{um} = ⟨⟨W⟩⟩_F`. -/
theorem unmonitored_eq_avg_of_offDiag_eq_zero (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin 4, p i = 1) {β ν₁ ν₂ : ℝ}
    (hβ : β ≠ 0) (hoff : offDiag B₂ (unmonitoredState2 B₁ U β ν₁) = 0) :
    unmonitoredQT B₁ U V (pauliChannel B₂ p) β ν₁ =
        avgQT β ν₁ (deltaOf B₁ B₂ U) (zetaOf B₁ B₂ V) (thetaOf B₂ (pauliChannel B₂ p)) ∧
      unmonitoredW B₁ B₂ U V (pauliChannel B₂ p) β ν₁ ν₂ =
        avgW β ν₁ ν₂ (deltaOf B₁ B₂ U) (zetaOf B₁ B₂ V) (thetaOf B₂ (pauliChannel B₂ p)) := by
  rw [unmonitored_QT_eq_avgQT_sub B₁ B₂ U V hp hsum β ν₁ hβ,
    unmonitored_W_eq_avgW_sub B₁ B₂ U V hp hsum β ν₁ ν₂ hβ, hoff, map_zero, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, sub_zero, sub_zero]
  exact ⟨rfl, rfl⟩

/-- Counterexample showing that for a general unital quantum channel (outside the `pauliChannel`
subclass), `⟨Q_M⟩^{um}` can differ from `⟨⟨Q_M⟩⟩_F`, so Sec. II.F's coherence-independence claim
depends on the Pauli-channel assumption (cf. `exists_unital_not_pauliChannel`). -/
theorem exists_unital_unmonitoredQM_ne_avgQM :
    ∃ (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ)
      (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.IsQuantumChannel Φ ∧ Φ 1 = 1 ∧
      unmonitoredQM B₁ B₂ U Φ 1 1 1 ≠ avgQM 1 1 1 (deltaOf B₁ B₂ U) (thetaOf B₂ Φ) := by
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then 3 / 5 else -4 / 5
    else if j = 0 then 4 / 5 else 3 / 5
  have hR_unit : R ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_neg,
        map_ofNat] <;> norm_num
  have hR_mul : R * Rᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hR_unit
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨R, hR_unit⟩
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := Matrix.unitaryChannel R
  have h1 : (1 : Matrix.unitaryGroup (Fin 2) ℂ).1 = 1 := rfl
  refine ⟨1, 1, U, Φ, Matrix.isQuantumChannel_unitaryChannel_of_mem_unitaryGroup hR_unit,
    by simp [Φ, Matrix.unitaryChannel_apply, hR_mul], ?_⟩
  have hδ : deltaOf 1 1 U = 16 / 25 := by
    rw [deltaOf_def, transProbU_def, h1]
    simp [Matrix.conjTranspose_one, U, R]
    norm_num
  have hθ : thetaOf 1 Φ = 16 / 25 := by
    rw [thetaOf_def, transProbChannel_def, basisProj_def, h1]
    simp [Matrix.conjTranspose_one, Φ, Matrix.unitaryChannel_apply, R, Matrix.mul_apply,
      Matrix.single_apply, Fin.sum_univ_two, map_div₀, map_ofNat]
    norm_num
  have hE2 : Complex.re (unmonitoredState2 1 U 1 1 * twoLevelHam 1 1).trace =
      7 / 25 * Real.tanh 1 := by
    rw [unmonitored_E2_eq 1 1 U 1 1 1 one_ne_zero, hδ]
    simp only [mul_one]
    ring
  have hE3 : Complex.re (unmonitoredState3 1 U Φ 1 1 * twoLevelHam 1 1).trace =
      527 / 625 * Real.tanh 1 := by
    rw [re_trace_mul_twoLevelHam, unmonitoredState3_def, unmonitoredState2_def,
      unmonitoredState1_def, gibbsDensity_twoLevelHam 1 1 1 one_ne_zero, h1]
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Φ,
      Matrix.unitaryChannel_apply, U]
    have hcomp :
        Complex.re ((R * (R * Matrix.diagonal (fun i ↦ (gibbsPop 1 1 i : ℂ)) * Rᴴ) * Rᴴ) 0 0) -
          Complex.re ((R * (R * Matrix.diagonal (fun i ↦ (gibbsPop 1 1 i : ℂ)) * Rᴴ) * Rᴴ) 1 1) =
          527 / 625 * (gibbsPop 1 1 1 - gibbsPop 1 1 0) := by
      simp [-gibbsPop_zero, -gibbsPop_one, R, Matrix.mul_apply, Fin.sum_univ_two, map_div₀,
        map_neg, map_ofNat]
      ring
    rw [one_mul, hcomp, gibbsPop_one_sub_zero, mul_one]
  have hUM : unmonitoredQM 1 1 U Φ 1 1 1 = 352 / 625 * Real.tanh 1 := by
    rw [unmonitoredQM_def, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, hE3, hE2]
    ring
  have hMon : avgQM 1 1 1 (deltaOf 1 1 U) (thetaOf 1 Φ) = -224 / 625 * Real.tanh 1 := by
    rw [avgQM_def, hδ, hθ]
    simp only [mul_one]
    ring
  have ht : 0 < Real.tanh 1 := tanh_pos_of_pos one_pos
  rw [hUM, hMon]
  intro heq
  linarith

/-! ### No-refrigerator theorem and thermal operation modes (Sec. II.G, lines 364–396) -/

/-- The bath-heat coefficient `θ + (1 - 2θ)(δ + ζ - 2δζ)` lies in `[0, 1]` whenever
`δ, ζ, θ ∈ [0, 1]`. -/
theorem theta_add_one_sub_two_theta_mul_bounds {δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 ≤ θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ) ∧
      θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ) ≤ 1 := by
  have ⟨hu0, hu1⟩ := one_sub_two_mul_bounds hδ0 hδ1 hζ0 hζ1
  have hconv : θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ) =
      (1 - (δ + ζ - 2 * δ * ζ)) * θ + (δ + ζ - 2 * δ * ζ) * (1 - θ) := by ring
  have h1u : 0 ≤ 1 - (δ + ζ - 2 * δ * ζ) := sub_nonneg.mpr hu1
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  constructor
  · rw [hconv]
    positivity
  · have hdiff : 1 - (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) =
        (1 - (δ + ζ - 2 * δ * ζ)) * (1 - θ) + (δ + ζ - 2 * δ * ζ) * θ := by ring
    linarith [show 0 ≤ (1 - (δ + ζ - 2 * δ * ζ)) * (1 - θ) + (δ + ζ - 2 * δ * ζ) * θ by
      positivity]

/-- For non-negative inverse temperature `β ≥ 0` (`ν₁ ≥ 0`, `δ, ζ, θ ∈ [0, 1]`), bath heat
is always non-positive: `⟨⟨Q_T⟩⟩ ≤ 0`. -/
theorem avgQT_nonpos_of_nonneg {β ν₁ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : 0 ≤ β) (hν₁ : 0 ≤ ν₁) :
    avgQT β ν₁ δ ζ θ ≤ 0 := by
  rw [avgQT_def]
  have hc := (theta_add_one_sub_two_theta_mul_bounds hδ0 hδ1 hζ0 hζ1 hθ0 hθ1).1
  have ht : 0 ≤ Real.tanh (β * ν₁) := tanh_nonneg_of_nonneg (mul_nonneg hβ hν₁)
  have hpos : 0 ≤ 2 * (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ * Real.tanh (β * ν₁) := by
    positivity
  linarith

/-- Strict negativity `⟨⟨Q_T⟩⟩ < 0` when `δ + ζ < 1` (or `δ = ζ`), `0 < θ ≤ 1`, `0 < β`,
`0 < ν₁`. -/
theorem avgQT_neg_of_pos_of_sum_lt_one {β ν₁ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ) (hδζ : δ + ζ < 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁) :
    avgQT β ν₁ δ ζ θ < 0 := by
  rw [avgQT_def]
  have hu1 : δ + ζ - 2 * δ * ζ < 1 := by
    have h1 : 0 < (1 - δ) * (1 - ζ) + δ * ζ := by
      have h1δ : 0 < 1 - δ := by linarith
      have h1ζ : 0 < 1 - ζ := by linarith
      linarith [mul_pos h1δ h1ζ, mul_nonneg hδ0 hζ0]
    linarith
  have hu0 : 0 ≤ δ + ζ - 2 * δ * ζ :=
    (one_sub_two_mul_bounds hδ0 (by linarith) hζ0 (by linarith)).1
  have hc : 0 < θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ) := by
    have hconv : θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ) =
        (1 - (δ + ζ - 2 * δ * ζ)) * θ + (δ + ζ - 2 * δ * ζ) * (1 - θ) := by ring
    rw [hconv]
    have h1 : 0 < (1 - (δ + ζ - 2 * δ * ζ)) * θ := mul_pos (sub_pos.mpr hu1) hθ0
    have h2 : 0 ≤ (δ + ζ - 2 * δ * ζ) * (1 - θ) := mul_nonneg hu0 (sub_nonneg.mpr hθ1)
    linarith
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (mul_pos hβ hν₁)
  have hpos : 0 < 2 * (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ * Real.tanh (β * ν₁) := by
    positivity
  linarith

/-- For non-positive inverse temperature `β ≤ 0` (`ν₁ ≥ 0`, `δ, ζ, θ ∈ [0, 1]`), bath heat is
always non-negative: `0 ≤ ⟨⟨Q_T⟩⟩`. -/
theorem avgQT_nonneg_of_neg {β ν₁ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : β ≤ 0) (hν₁ : 0 ≤ ν₁) :
    0 ≤ avgQT β ν₁ δ ζ θ := by
  rw [avgQT_def]
  have hc := (theta_add_one_sub_two_theta_mul_bounds hδ0 hδ1 hζ0 hζ1 hθ0 hθ1).1
  have ht : Real.tanh (β * ν₁) ≤ 0 :=
    tanh_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hβ hν₁)
  have hneg : 2 * (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ * Real.tanh (β * ν₁) ≤ 0 := by
    have ha : 0 ≤ 2 * (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos ha ht
  linarith

/-- **No-refrigerator theorem** (`β ≥ 0`): heat cannot be absorbed from the thermal bath
(`¬ (0 < ⟨⟨Q_T⟩⟩)`). -/
theorem no_refrigerator_of_nonneg {β ν₁ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : 0 ≤ β) (hν₁ : 0 ≤ ν₁) :
    ¬ (0 < avgQT β ν₁ δ ζ θ) :=
  not_lt.mpr (avgQT_nonpos_of_nonneg hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hβ hν₁)

/-- **No-heater theorem at negative temperature** (`β ≤ 0`): heat cannot be dumped into the
negative-temperature bath (`¬ (⟨⟨Q_T⟩⟩ < 0)`). -/
theorem no_heater_of_nonpos {β ν₁ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : β ≤ 0) (hν₁ : 0 ≤ ν₁) :
    ¬ (avgQT β ν₁ δ ζ θ < 0) :=
  not_lt.mpr (avgQT_nonneg_of_neg hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hβ hν₁)

/-- Refutation of the positive-`β` accelerator `⟨⟨Q_T⟩⟩ > 0` sign typo in Sec. II.G (line 375):
under `β ≥ 0`, `ν₁ ≥ 0`, `δ, ζ, θ ∈ [0, 1]`, the condition `⟨⟨Q_T⟩⟩ > 0 ∧ ⟨⟨Q_M⟩⟩ > 0 ∧ ⟨⟨W⟩⟩ < 0`
is impossible (contradicting line 318's `⟨⟨Q_T⟩⟩ < 0` and `avgQT_nonpos_of_nonneg`). -/
theorem not_accel_typo_of_nonneg {β ν₁ ν₂ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : 0 ≤ β) (hν₁ : 0 ≤ ν₁) :
    ¬ (0 < avgQT β ν₁ δ ζ θ ∧ 0 < avgQM β ν₁ ν₂ δ θ ∧ avgW β ν₁ ν₂ δ ζ θ < 0) :=
  fun ⟨hQT, _, _⟩ ↦ no_refrigerator_of_nonneg hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hβ hν₁ hQT

/-- Non-vacuity witness showing the corrected line-318 positive-`β` accelerator regime
(`⟨⟨Q_T⟩⟩ < 0`, `⟨⟨Q_M⟩⟩ > 0`, `⟨⟨W⟩⟩ < 0`) is inhabited. -/
theorem exists_accel_corrected_nonneg :
    ∃ β ν₁ ν₂ δ ζ θ : ℝ,
      0 < β ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ 0 ≤ ζ ∧ ζ ≤ 1 ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      avgQT β ν₁ δ ζ θ < 0 ∧ 0 < avgQM β ν₁ ν₂ δ θ ∧ avgW β ν₁ ν₂ δ ζ θ < 0 := by
  have ht : 0 < Real.tanh (1 * 2) := tanh_pos_of_pos (by norm_num)
  refine ⟨1, 2, 1, 0, 0, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [avgQT_def]
    rw [show -2 * (1 / 2 + (1 - 2 * (1 / 2)) * (0 + 0 - 2 * 0 * (0 : ℝ))) * 2 *
        Real.tanh (1 * 2) = (-2 : ℝ) * Real.tanh (1 * 2) by norm_num]
    linarith
  · rw [avgQM_def]
    rw [show 2 * (1 - 2 * (0 : ℝ)) * (1 / 2) * 1 * Real.tanh (1 * 2) = Real.tanh (1 * 2) by
      norm_num]
    exact ht
  · rw [avgW_def]
    rw [show 2 * ((1 - 2 * (0 : ℝ)) * (1 / 2) * 1 -
        (1 / 2 + (1 - 2 * (1 / 2)) * (0 + 0 - 2 * 0 * 0)) * 2) * Real.tanh (1 * 2) =
        (-1 : ℝ) * Real.tanh (1 * 2) by norm_num]
    linarith

/-- Symmetric positive-`β` heat engine mode (`⟨⟨Q_T⟩⟩ < 0`, `⟨⟨Q_M⟩⟩ > 0`, `⟨⟨W⟩⟩ > 0`)
characterization for `δ ≥ 0`, `θ ∈ [0, 1]`, `β > 0`, `ν₁ > 0`, `ν₂ > 0`. -/
theorem sym_mode_engine_iff {β ν₁ ν₂ δ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    (avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgQM β ν₁ ν₂ δ θ ∧ 0 < avgW β ν₁ ν₂ δ δ θ) ↔
      δ < 1 / 2 ∧ 0 < θ ∧
        ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ))) * ν₁ < ν₂ := by
  constructor
  · rintro ⟨_, hQM, hW⟩
    rcases (avgQM_pos_iff hθ0 hβ hν₁ hν₂).mp hQM with ⟨hδ, hθ⟩
    exact ⟨hδ, hθ, (avgW_sym_pos_iff hδ hθ hβ hν₁).mp hW⟩
  · rintro ⟨hδ, hθ, hν⟩
    refine ⟨avgQT_neg_of_pos_of_sum_lt_one hδ0 hδ0 (by linarith) hθ hθ1 hβ hν₁,
      (avgQM_pos_iff hθ0 hβ hν₁ hν₂).mpr ⟨hδ, hθ⟩,
      (avgW_sym_pos_iff hδ hθ hβ hν₁).mpr hν⟩

/-- Symmetric positive-`β` corrected accelerator mode (`⟨⟨Q_T⟩⟩ < 0`, `⟨⟨Q_M⟩⟩ > 0`,
`⟨⟨W⟩⟩ < 0`, line 318) characterization for `δ ≥ 0`, `θ ∈ [0, 1]`, `β > 0`, `ν₁ > 0`, `ν₂ > 0`. -/
theorem sym_mode_accel_iff {β ν₁ ν₂ δ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    (avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgQM β ν₁ ν₂ δ θ ∧ avgW β ν₁ ν₂ δ δ θ < 0) ↔
      δ < 1 / 2 ∧ 0 < θ ∧
        ν₂ < ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ))) * ν₁ := by
  have hneg (hδ : δ < 1 / 2) (hθ : 0 < θ) :
      avgW β ν₁ ν₂ δ δ θ < 0 ↔
        ν₂ < ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ))) * ν₁ := by
    rw [avgW_def]
    have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (mul_pos hβ hν₁)
    have h12δ : 0 < 1 - 2 * δ := by linarith
    have hden : 0 < θ * (1 - 2 * δ) := mul_pos hθ h12δ
    have hcoeff : 0 < 2 * (θ * (1 - 2 * δ)) * Real.tanh (β * ν₁) := by positivity
    have hid :
        2 * ((1 - 2 * δ) * θ * ν₂ -
          (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ)) * ν₁) * Real.tanh (β * ν₁) =
          (ν₂ - ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ))) * ν₁) *
            (2 * (θ * (1 - 2 * δ)) * Real.tanh (β * ν₁)) := by
      field_simp [hden.ne']
      ring
    have hmul : (ν₂ - ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ))) * ν₁) *
        (2 * (θ * (1 - 2 * δ)) * Real.tanh (β * ν₁)) < 0 ↔
        ν₂ - ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ))) * ν₁ < 0 :=
      ⟨fun h ↦ neg_of_mul_neg_left h hcoeff.le, fun h ↦ mul_neg_of_neg_of_pos h hcoeff⟩
    rw [hid, hmul, sub_neg]
  constructor
  · rintro ⟨_, hQM, hW⟩
    rcases (avgQM_pos_iff hθ0 hβ hν₁ hν₂).mp hQM with ⟨hδ, hθ⟩
    exact ⟨hδ, hθ, (hneg hδ hθ).mp hW⟩
  · rintro ⟨hδ, hθ, hν⟩
    refine ⟨avgQT_neg_of_pos_of_sum_lt_one hδ0 hδ0 (by linarith) hθ hθ1 hβ hν₁,
      (avgQM_pos_iff hθ0 hβ hν₁ hν₂).mpr ⟨hδ, hθ⟩, (hneg hδ hθ).mpr hν⟩

/-- Symmetric positive-`β` heater mode (`⟨⟨Q_T⟩⟩ < 0`, `⟨⟨Q_M⟩⟩ < 0`, `⟨⟨W⟩⟩ < 0`)
characterization for `δ, θ ∈ [0, 1]`, `β > 0`, `ν₁ > 0`, `ν₂ > 0`. -/
theorem sym_mode_heater_iff {β ν₁ ν₂ δ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    (avgQT β ν₁ δ δ θ < 0 ∧ avgQM β ν₁ ν₂ δ θ < 0 ∧ avgW β ν₁ ν₂ δ δ θ < 0) ↔
      1 / 2 < δ ∧ 0 < θ := by
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (mul_pos hβ hν₁)
  constructor
  · rintro ⟨_, hQM, _⟩
    rw [avgQM_def] at hQM
    have hneg : (1 - 2 * δ) * θ < 0 := by
      have hfac : 0 < 2 * ν₂ * Real.tanh (β * ν₁) := by positivity
      have hrew : 2 * (1 - 2 * δ) * θ * ν₂ * Real.tanh (β * ν₁) =
          ((1 - 2 * δ) * θ) * (2 * ν₂ * Real.tanh (β * ν₁)) := by ring
      rw [hrew] at hQM
      exact neg_of_mul_neg_left hQM hfac.le
    rcases mul_neg_iff.mp hneg with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exfalso; linarith
    · exact ⟨by linarith, h2⟩
  · rintro ⟨hδ, hθ⟩
    have hQM : avgQM β ν₁ ν₂ δ θ < 0 := by
      rw [avgQM_def]
      have h1 : 1 - 2 * δ < 0 := by linarith
      have ha : 0 < 2 * θ * ν₂ * Real.tanh (β * ν₁) := by positivity
      have hrew : 2 * (1 - 2 * δ) * θ * ν₂ * Real.tanh (β * ν₁) =
          (1 - 2 * δ) * (2 * θ * ν₂ * Real.tanh (β * ν₁)) := by ring
      rw [hrew]
      exact mul_neg_of_neg_of_pos h1 ha
    have hu : δ + δ - 2 * δ * δ < 1 := by
      have hdiff : 1 - (δ + δ - 2 * δ * δ) = (1 - δ) ^ 2 + δ ^ 2 := by ring
      have hpos : 0 < (1 - δ) ^ 2 + δ ^ 2 := by nlinarith
      linarith
    have hQT : avgQT β ν₁ δ δ θ < 0 := by
      rw [avgQT_def]
      have hconv : θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ) =
          (1 - (δ + δ - 2 * δ * δ)) * θ + (δ + δ - 2 * δ * δ) * (1 - θ) := by ring
      have h1 : 0 < (1 - (δ + δ - 2 * δ * δ)) * θ := mul_pos (sub_pos.mpr hu) hθ
      have hu0 : 0 ≤ δ + δ - 2 * δ * δ := (one_sub_two_mul_bounds hδ0 hδ1 hδ0 hδ1).1
      have h2 : 0 ≤ (δ + δ - 2 * δ * δ) * (1 - θ) := mul_nonneg hu0 (sub_nonneg.mpr hθ1)
      have hc : 0 < θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ) := by linarith
      have hpos : 0 < 2 * (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ)) * ν₁ * Real.tanh (β * ν₁) := by
        positivity
      linarith
    have hW : avgW β ν₁ ν₂ δ δ θ < 0 := by
      rw [← avgQM_add_avgQT_eq_avgW]
      linarith
    exact ⟨hQT, hQM, hW⟩

/-- Negating `β ↦ -β` flips the signs of `⟨⟨Q_M⟩⟩_F`, `⟨⟨Q_T⟩⟩`, and `⟨⟨W⟩⟩_F`. -/
theorem neg_beta_flip (β ν₁ ν₂ δ ζ θ : ℝ) :
    avgQM (-β) ν₁ ν₂ δ θ = -avgQM β ν₁ ν₂ δ θ ∧
      avgQT (-β) ν₁ δ ζ θ = -avgQT β ν₁ δ ζ θ ∧
      avgW (-β) ν₁ ν₂ δ ζ θ = -avgW β ν₁ ν₂ δ ζ θ := by
  rw [avgQM_def, avgQM_def, avgQT_def, avgQT_def, avgW_def, avgW_def, neg_mul, tanh_neg_eq]
  refine ⟨by ring, by ring, by ring⟩

/-- Under `β ↦ -β`, positive-temperature Heat Engine (`E`), corrected Accelerator (`A`), and
Heater (`H`) map equivalently to negative-temperature Accelerator (`A⁻`), Heat Engine (`E⁻`), and
unit-efficiency Heat Engine (`E'`), respectively. -/
theorem mode_flip_neg_beta (β ν₁ ν₂ δ ζ θ : ℝ) :
    ((avgQT β ν₁ δ ζ θ < 0 ∧ 0 < avgQM β ν₁ ν₂ δ θ ∧ 0 < avgW β ν₁ ν₂ δ ζ θ) ↔
      (0 < avgQT (-β) ν₁ δ ζ θ ∧ avgQM (-β) ν₁ ν₂ δ θ < 0 ∧ avgW (-β) ν₁ ν₂ δ ζ θ < 0)) ∧
    ((avgQT β ν₁ δ ζ θ < 0 ∧ 0 < avgQM β ν₁ ν₂ δ θ ∧ avgW β ν₁ ν₂ δ ζ θ < 0) ↔
      (0 < avgQT (-β) ν₁ δ ζ θ ∧ avgQM (-β) ν₁ ν₂ δ θ < 0 ∧ 0 < avgW (-β) ν₁ ν₂ δ ζ θ)) ∧
    ((avgQT β ν₁ δ ζ θ < 0 ∧ avgQM β ν₁ ν₂ δ θ < 0 ∧ avgW β ν₁ ν₂ δ ζ θ < 0) ↔
      (0 < avgQT (-β) ν₁ δ ζ θ ∧ 0 < avgQM (-β) ν₁ ν₂ δ θ ∧ 0 < avgW (-β) ν₁ ν₂ δ ζ θ)) := by
  have ⟨hQM, hQT, hW⟩ := neg_beta_flip β ν₁ ν₂ δ ζ θ
  rw [hQM, hQT, hW]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> rintro ⟨a, b, c⟩ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- In mode `E'` (`β < 0`, absorbing heat from both reservoirs), efficiency equals unity:
`⟨⟨W⟩⟩_F / (⟨⟨Q_T⟩⟩ + ⟨⟨Q_M⟩⟩_F) = 1`. -/
theorem eff_eq_one_of_pos_heats {β ν₁ ν₂ δ ζ θ : ℝ}
    (hQT : 0 < avgQT β ν₁ δ ζ θ) (hQM : 0 < avgQM β ν₁ ν₂ δ θ) :
    avgW β ν₁ ν₂ δ ζ θ / (avgQT β ν₁ δ ζ θ + avgQM β ν₁ ν₂ δ θ) = 1 := by
  rw [← avgQM_add_avgQT_eq_avgW, add_comm (avgQT β ν₁ δ ζ θ)]
  exact div_self (by linarith)

/-- Witness showing that at negative inverse temperature (`β < 0`), strictly positive work
`⟨⟨W⟩⟩ > 0` is achievable even at equal energy gaps `ν₂ = ν₁`. -/
theorem exists_equal_gap_pos_work_neg_beta :
    ∃ β ν₁ δ ζ θ : ℝ,
      β < 0 ∧ 0 < ν₁ ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ 0 ≤ ζ ∧ ζ ≤ 1 ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      0 < avgW β ν₁ ν₁ δ ζ θ := by
  refine ⟨-1, 1, 1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [avgW_def]
  have ht : Real.tanh (-1 * 1) = -Real.tanh 1 := by
    rw [neg_one_mul, tanh_neg_eq]
  have htp : 0 < Real.tanh 1 := tanh_pos_of_pos one_pos
  rw [ht]
  have hid : 2 * ((1 - 2 * (1 / 2 : ℝ)) * (1 / 2) * 1 -
      (1 / 2 + (1 - 2 * (1 / 2)) * (1 / 2 + 1 / 2 - 2 * (1 / 2) * (1 / 2))) * 1) *
      (-Real.tanh 1) = Real.tanh 1 := by ring
  rw [hid]
  exact htp

end Papers.arxiv_2305_10285
