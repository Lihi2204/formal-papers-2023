module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold D. Kim, Chrysoula Tsogka, "Synthetic
   aperture imaging of dispersive targets", arXiv:2303.03439 (v1),
   https://arxiv.org/abs/2303.03439v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2303_03439.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Kirchhoff Migration and Far-Field Range Asymptotics for a Single Dispersive Point Target

Formalization of Section 4 and the first half of Subsection 4.1 of Kim and Tsogka
(`arXiv:2303.03439v1`): substitution of the single-target SAR measurement matrix into Kirchhoff
migration (KM), monotonicity and `√ε` half-width scaling of the tunable modified KM transformation,
far-field (`L → ∞`) range-difference and KM asymptotics, and dimensionless rescaling of the
range-profile kernel `a(y)` to `A(Y)`.

## Main declarations

- `Papers.arxiv_2303_03439.kirchhoffMigration_singleTarget_eq`: single-target KM substitution.
- `Papers.arxiv_2303_03439.modifiedKirchhoffMigration_strictMonoOn`,
  `Papers.arxiv_2303_03439.modifiedKirchhoffMigration_eq_half_iff`,
  `Papers.arxiv_2303_03439.modifiedKirchhoffMigration_quadratic_halfWidth`,
  `Papers.arxiv_2303_03439.modifiedKirchhoffMigration_quadratic_halfWidth_isBigO`:
  properties and `√ε` half-width scaling of tunable modified KM.
- `Papers.arxiv_2303_03439.farField_range_diff_isBigO`,
  `Papers.arxiv_2303_03439.kirchhoffMigration_farField_isBigO`:
  far-field range-difference and KM asymptotics as `L → ∞`.
- `Papers.arxiv_2303_03439.rangeKernel_rescale_eq`: dimensionless rescaling `a(y)` to `A(Y)`.

## Source correspondence

- `KimTsogka-2023-arXiv.tex` Section 4, Equations (6)–(7).
- `KimTsogka-2023-arXiv.tex` Subsection 4.1, Equations (8)–(14).

## Formalization Notes

- Equation (14) in the source prints `κ₀ = k₀ sin θ c / (2π B)`; substituting
  `y = c Y / (2π B sin θ)` into `2 k₀ y sin θ` cancels `sin θ`, yielding
  `2 (k₀ c / (2π B)) Y` in `rangeKernel_rescale_eq`.
-/

public section

namespace Papers.arxiv_2303_03439

open Complex Real Filter Asymptotics

/-! ### Section 4: Single-target KM substitution and tunable modified KM -/

/-- Substituting the single-target SAR measurement matrix `d_{mn}` into the KM
imaging function yields Equation (8) of Kim and Tsogka. -/
theorem kirchhoffMigration_singleTarget_eq {M N : ℕ} (ϱ₀ : ℝ → ℂ) (y₀ y : Space3)
    (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ) :
    kirchhoffMigration (sarMeasurementMatrix ϱ₀ y₀ x ω c) x ω c y =
      ∑ m : Fin M, ϱ₀ (ω m) * ∑ n : Fin N,
        Complex.exp (Complex.I * (2 * ω m * (‖x n - y₀‖ - ‖x n - y‖) / c)) /
          ((4 * Real.pi * ‖x n - y₀‖) ^ 2 : ℝ) := by
  rw [kirchhoffMigration_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sarMeasurementMatrix_apply, sarMeasurementEntry_def]
  have hexp :
      Complex.exp (Complex.I * (2 * ω m * ‖x n - y₀‖ / c)) *
          Complex.exp (-Complex.I * (2 * ω m * ‖x n - y‖ / c)) =
        Complex.exp (Complex.I * (2 * ω m * (‖x n - y₀‖ - ‖x n - y‖) / c)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc
    ϱ₀ (ω m) * Complex.exp (Complex.I * (2 * ω m * ‖x n - y₀‖ / c)) /
          (((4 * Real.pi * ‖x n - y₀‖) ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (2 * ω m * ‖x n - y‖ / c))
      = ϱ₀ (ω m) *
          (Complex.exp (Complex.I * (2 * ω m * ‖x n - y₀‖ / c)) *
            Complex.exp (-Complex.I * (2 * ω m * ‖x n - y‖ / c)) /
            (((4 * Real.pi * ‖x n - y₀‖) ^ 2 : ℝ) : ℂ)) := by ring
    _ = ϱ₀ (ω m) *
          (Complex.exp (Complex.I * (2 * ω m * (‖x n - y₀‖ - ‖x n - y‖) / c)) /
            (((4 * Real.pi * ‖x n - y₀‖) ^ 2 : ℝ) : ℂ)) := by rw [hexp]

/-- At normalized KM value `u = 0`, the modified KM transformation equals `ε`. -/
@[simp]
theorem modifiedKirchhoffMigration_zero (ε : ℝ) : modifiedKirchhoffMigration ε 0 = ε := by
  rw [modifiedKirchhoffMigration_def]; simp

/-- At normalized KM peak value `u = 1` (for `ε ≠ 0`), the modified KM transformation equals `1`. -/
@[simp]
theorem modifiedKirchhoffMigration_one {ε : ℝ} (hε : ε ≠ 0) :
    modifiedKirchhoffMigration ε 1 = 1 := by
  rw [modifiedKirchhoffMigration_def, show 1 - (1 - ε) * 1 = ε by ring, div_self hε]

/-- For `0 < ε < 1`, the tunable modified KM transformation `u ↦ ε / (1 - (1 - ε) u)` is
strictly increasing on `[0, 1]`. -/
theorem modifiedKirchhoffMigration_strictMonoOn {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    StrictMonoOn (modifiedKirchhoffMigration ε) (Set.Icc 0 1) := by
  intro u₁ _ u₂ hu₂ hlt
  rw [modifiedKirchhoffMigration_def, modifiedKirchhoffMigration_def]
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hden₂ : 0 < 1 - (1 - ε) * u₂ := by nlinarith [hu₂.2]
  exact div_lt_div_of_pos_left hε0 hden₂ (by nlinarith)

/-- Half-maximum level set characterization: for `ε ≠ 0` and `ε ≠ 1`,
`I_ε^KM(u) = 1 / 2` if and only if `u = 1 - ε / (1 - ε)`. -/
theorem modifiedKirchhoffMigration_eq_half_iff {ε u : ℝ} (hε0 : ε ≠ 0) (hε1 : ε ≠ 1) :
    modifiedKirchhoffMigration ε u = 1 / 2 ↔ u = 1 - ε / (1 - ε) := by
  rw [modifiedKirchhoffMigration_def]
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε1.symm
  constructor
  · intro h
    have hden : 1 - (1 - ε) * u ≠ 0 := fun hz ↦ by rw [hz, div_zero] at h; norm_num at h
    have hmul : 2 * ε = 1 - (1 - ε) * u := by
      rw [div_eq_div_iff hden (by norm_num : (2 : ℝ) ≠ 0)] at h; linarith
    have hu : (1 - ε) * u = (1 - ε) - ε := by linarith
    calc
      u = ((1 - ε) * u) / (1 - ε) := by rw [mul_div_cancel_left₀ _ h1ε]
      _ = ((1 - ε) - ε) / (1 - ε) := by rw [hu]
      _ = 1 - ε / (1 - ε) := by rw [sub_div, div_self h1ε]
  · intro hu
    have hden : 1 - (1 - ε) * u = 2 * ε := by
      rw [hu, mul_sub, mul_one, mul_div_cancel₀ _ h1ε]; ring
    rw [hden]; field_simp [hε0]

/-- Half-width `√ε` scaling for a quadratic peak `u(δ) = 1 - κ δ^2` (`κ > 0`):
`I_ε^KM(1 - κ δ^2) = 1 / 2` if and only if `|δ| = √ε / √(κ (1 - ε))`. -/
theorem modifiedKirchhoffMigration_quadratic_halfWidth {ε κ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hκ : 0 < κ) :
    modifiedKirchhoffMigration ε (1 - κ * δ ^ 2) = 1 / 2 ↔
      |δ| = Real.sqrt ε / Real.sqrt (κ * (1 - ε)) := by
  rw [modifiedKirchhoffMigration_eq_half_iff hε0.ne' hε1.ne]
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hκ1ε : 0 < κ * (1 - ε) := mul_pos hκ h1ε
  have hsq_eq : 1 - κ * δ ^ 2 = 1 - ε / (1 - ε) ↔ δ ^ 2 = ε / (κ * (1 - ε)) := by
    constructor
    · intro h
      have h1 : κ * δ ^ 2 = ε / (1 - ε) := by linarith
      calc
        δ ^ 2 = (κ * δ ^ 2) / κ := by rw [mul_div_cancel_left₀ _ hκ.ne']
        _ = (ε / (1 - ε)) / κ := by rw [h1]
        _ = ε / (κ * (1 - ε)) := by rw [div_div, mul_comm]
    · intro h
      have : κ * δ ^ 2 = ε / (1 - ε) := by rw [h]; field_simp [hκ.ne', h1ε.ne']
      linarith
  rw [hsq_eq, ← Real.sqrt_div hε0.le]
  constructor
  · intro h; rw [← Real.sqrt_sq_eq_abs, h]
  · intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h; simp only [sq_abs] at hsq
    rw [hsq, Real.sq_sqrt (div_nonneg hε0.le hκ1ε.le)]

/-- As `ε → 0⁺`, the half-width `√ε / √(κ (1 - ε))` is `O(√ε)`. -/
theorem modifiedKirchhoffMigration_quadratic_halfWidth_isBigO {κ : ℝ} (hκ : 0 < κ) :
    (fun ε ↦ Real.sqrt ε / Real.sqrt (κ * (1 - ε))) =O[nhdsWithin 0 (Set.Ioi 0)] Real.sqrt := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / Real.sqrt (κ * (1 / 2)), ?_⟩
  have hnhds : Set.Iio (1 / 2 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [hnhds, self_mem_nhdsWithin] with ε hε_lt _
  simp only [Set.mem_Iio] at hε_lt
  have hsqrt_pos : 0 < Real.sqrt (κ * (1 / 2)) := Real.sqrt_pos.mpr (mul_pos hκ (by norm_num))
  have hsqrt_le : Real.sqrt (κ * (1 / 2)) ≤ Real.sqrt (κ * (1 - ε)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg ε) (Real.sqrt_nonneg _)),
    Real.norm_of_nonneg (Real.sqrt_nonneg ε), div_eq_mul_inv, one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hsqrt_pos hsqrt_le) (Real.sqrt_nonneg ε)

/-! ### Subsection 4.1: Far-field range-difference and KM asymptotics -/

private lemma space3_norm_sq (a b c : ℝ) :
    ‖(!₂[a, b, c] : Space3)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma sensor_target_norm_sq (ξ x₀ y₀ θ L : ℝ) :
    ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀, 0]‖ ^ 2 =
      L ^ 2 - 2 * y₀ * Real.sin θ * L + ((ξ - x₀) ^ 2 + y₀ ^ 2) := by
  have hsub : (!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀, 0] =
      !₂[ξ - x₀, L * Real.sin θ - y₀, L * Real.cos θ] := by
    ext i; fin_cases i <;> simp
  rw [hsub, space3_norm_sq]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc
    (ξ - x₀) ^ 2 + (L * Real.sin θ - y₀) ^ 2 + (L * Real.cos θ) ^ 2
      = L ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) - 2 * y₀ * Real.sin θ * L +
          ((ξ - x₀) ^ 2 + y₀ ^ 2) := by ring
    _ = L ^ 2 - 2 * y₀ * Real.sin θ * L + ((ξ - x₀) ^ 2 + y₀ ^ 2) := by rw [hsc]; ring

private lemma sensor_target_norm_sub_id_isBigO (ξ x₀ y₀ θ : ℝ) :
    (fun L ↦ ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀, 0]‖ - L) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  set C₀ : ℝ := 2 * |y₀ * Real.sin θ| + ((ξ - x₀) ^ 2 + y₀ ^ 2)
  refine ⟨C₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  set D : ℝ := ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀, 0]‖
  have hDnonneg : 0 ≤ D := norm_nonneg _
  have hDLpos : 0 < D + L := by linarith
  have hdiff : D - L = (D ^ 2 - L ^ 2) / (D + L) := by
    rw [show D ^ 2 - L ^ 2 = (D - L) * (D + L) by ring, mul_div_cancel_right₀ _ hDLpos.ne']
  rw [Real.norm_eq_abs, norm_one, mul_one, hdiff, abs_div, abs_of_pos hDLpos, div_le_iff₀ hDLpos]
  have hsq : D ^ 2 - L ^ 2 = -2 * y₀ * Real.sin θ * L + ((ξ - x₀) ^ 2 + y₀ ^ 2) := by
    dsimp [D]; rw [sensor_target_norm_sq]; ring
  have habs_num : |D ^ 2 - L ^ 2| ≤ C₀ * L := by
    rw [hsq]
    have h1 : |-2 * y₀ * Real.sin θ * L| = 2 * |y₀ * Real.sin θ| * L := by
      rw [show -2 * y₀ * Real.sin θ * L = (-2) * (y₀ * Real.sin θ) * L by ring, abs_mul, abs_mul,
        abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_pos hLpos]; norm_num
    have h2 : |(ξ - x₀) ^ 2 + y₀ ^ 2| = (ξ - x₀) ^ 2 + y₀ ^ 2 := abs_of_nonneg (by positivity)
    calc
      |-2 * y₀ * Real.sin θ * L + ((ξ - x₀) ^ 2 + y₀ ^ 2)|
        ≤ |-2 * y₀ * Real.sin θ * L| + |(ξ - x₀) ^ 2 + y₀ ^ 2| := abs_add_le _ _
      _ = 2 * |y₀ * Real.sin θ| * L + ((ξ - x₀) ^ 2 + y₀ ^ 2) := by rw [h1, h2]
      _ ≤ 2 * |y₀ * Real.sin θ| * L + ((ξ - x₀) ^ 2 + y₀ ^ 2) * L := by
        nlinarith [show 0 ≤ (ξ - x₀) ^ 2 + y₀ ^ 2 by positivity]
      _ = C₀ * L := by dsimp [C₀]; ring
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  exact habs_num.trans (by nlinarith)

/-- Far-field range-difference asymptotic (Equation (9) of Kim and Tsogka):
`|x_n - y_0| - |x_n - y| = y sin θ + O(L⁻¹)` as `L → ∞`. -/
theorem farField_range_diff_isBigO (ξ x₀ y₀ y θ : ℝ) :
    (fun L ↦
        ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀, 0]‖ -
          ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀ + y, 0]‖ -
          y * Real.sin θ) =O[atTop]
      (fun L ↦ L⁻¹) := by
  have hO₁ := sensor_target_norm_sub_id_isBigO ξ x₀ y₀ θ
  have hO₂ := sensor_target_norm_sub_id_isBigO ξ x₀ (y₀ + y) θ
  rw [Asymptotics.isBigO_iff] at hO₁ hO₂ ⊢
  obtain ⟨C₁, hC₁⟩ := hO₁
  obtain ⟨C₂, hC₂⟩ := hO₂
  set K : ℝ := |y₀ ^ 2 - (y₀ + y) ^ 2| + |y * Real.sin θ| * (max C₁ 0 + max C₂ 0)
  refine ⟨2 * K, ?_⟩
  have hLbound : ∀ᶠ L : ℝ in atTop,
      L / 2 ≤ ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀, 0]‖ := by
    filter_upwards [hC₁, eventually_ge_atTop (2 * max C₁ 0 + 1)] with L h1 _
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_sub_le_iff] at h1; linarith [le_max_left C₁ 0]
  filter_upwards [hC₁, hC₂, hLbound, eventually_ge_atTop (1 : ℝ)] with L h1 h2 hD₀_ge hL1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  set D₀ : ℝ := ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀, 0]‖
  set D₁ : ℝ := ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀ + y, 0]‖
  have hDsum_pos : 0 < D₀ + D₁ := by
    linarith [norm_nonneg
      ((!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀ + y, 0])]
  have hsq_diff : D₀ ^ 2 - D₁ ^ 2 = 2 * y * Real.sin θ * L + (y₀ ^ 2 - (y₀ + y) ^ 2) := by
    dsimp [D₀, D₁]; rw [sensor_target_norm_sq, sensor_target_norm_sq]; ring
  have hrewrite :
      D₀ - D₁ - y * Real.sin θ =
        ((y₀ ^ 2 - (y₀ + y) ^ 2) - y * Real.sin θ * ((D₀ - L) + (D₁ - L))) / (D₀ + D₁) := by
    have h0 : D₀ - D₁ = (D₀ ^ 2 - D₁ ^ 2) / (D₀ + D₁) := by
      have hfac : D₀ ^ 2 - D₁ ^ 2 = (D₀ - D₁) * (D₀ + D₁) := by ring
      rw [hfac, mul_div_cancel_right₀ _ hDsum_pos.ne']
    rw [h0, hsq_diff, div_sub' hDsum_pos.ne']; congr 1; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hLpos, hrewrite, abs_div,
    abs_of_pos hDsum_pos, div_le_iff₀ hDsum_pos]
  rw [Real.norm_eq_abs, norm_one, mul_one] at h1 h2
  have h1' : |D₀ - L| ≤ max C₁ 0 := le_trans h1 (le_max_left C₁ 0)
  have h2' : |D₁ - L| ≤ max C₂ 0 := le_trans h2 (le_max_left C₂ 0)
  have hnum : |(y₀ ^ 2 - (y₀ + y) ^ 2) - y * Real.sin θ * ((D₀ - L) + (D₁ - L))| ≤ K := by
    calc
      |(y₀ ^ 2 - (y₀ + y) ^ 2) - y * Real.sin θ * ((D₀ - L) + (D₁ - L))|
        ≤ |y₀ ^ 2 - (y₀ + y) ^ 2| + |y * Real.sin θ * ((D₀ - L) + (D₁ - L))| := abs_sub _ _
      _ = |y₀ ^ 2 - (y₀ + y) ^ 2| + |y * Real.sin θ| * |(D₀ - L) + (D₁ - L)| := by rw [abs_mul]
      _ ≤ |y₀ ^ 2 - (y₀ + y) ^ 2| + |y * Real.sin θ| * (|D₀ - L| + |D₁ - L|) := by
        gcongr; exact abs_add_le _ _
      _ ≤ |y₀ ^ 2 - (y₀ + y) ^ 2| + |y * Real.sin θ| * (max C₁ 0 + max C₂ 0) := by gcongr
      _ = K := rfl
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hden : L / 2 ≤ D₀ + D₁ := by
    linarith [norm_nonneg
      ((!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀ + y, 0])]
  calc
    |(y₀ ^ 2 - (y₀ + y) ^ 2) - y * Real.sin θ * ((D₀ - L) + (D₁ - L))| ≤ K := hnum
    _ = (2 * K) * (L⁻¹ * (L / 2)) := by field_simp [hLpos.ne']
    _ ≤ (2 * K) * (L⁻¹ * (D₀ + D₁)) := by gcongr
    _ = (2 * K) * L⁻¹ * (D₀ + D₁) := by ring

private lemma single_sensor_km_term_isBigO (ξ x₀ y₀ y θ ω c : ℝ) (hc : c ≠ 0) :
    (fun L : ℝ ↦
        (L : ℂ) ^ 2 *
            (Complex.exp
                (Complex.I *
                  (2 * ω *
                    (‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀, 0]‖ -
                      ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀ + y, 0]‖) /
                    c)) /
              (((4 * Real.pi *
                  ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀, 0]‖) ^ 2 : ℝ) :
                ℂ)) -
          Complex.exp (Complex.I * (2 * ω * y * Real.sin θ / c)) /
            (((4 * Real.pi : ℝ) ^ 2 : ℝ) : ℂ)) =O[atTop]
      (fun L ↦ L⁻¹) := by
  have hdiff := farField_range_diff_isBigO ξ x₀ y₀ y θ
  have hO₁ := sensor_target_norm_sub_id_isBigO ξ x₀ y₀ θ
  rw [Asymptotics.isBigO_iff] at hdiff hO₁ ⊢
  obtain ⟨Cd, hCd⟩ := hdiff
  obtain ⟨C₁, hC₁⟩ := hO₁
  set C₁' : ℝ := max C₁ 0
  set Cnum : ℝ := 2 * |y₀ * Real.sin θ| + ((ξ - x₀) ^ 2 + y₀ ^ 2)
  set Ctot : ℝ := (1 / (4 * Real.pi) ^ 2) * (4 * Cnum + |2 * ω / c| * max Cd 0)
  refine ⟨Ctot, ?_⟩
  filter_upwards [hCd, hC₁, eventually_ge_atTop (2 * C₁' + 1)] with L hd h1 hL
  have hLpos : 0 < L := by have : 0 ≤ C₁' := le_max_right C₁ 0; linarith
  set D₀ : ℝ := ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀, 0]‖
  set D₁ : ℝ := ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - !₂[x₀, y₀ + y, 0]‖
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_sub_le_iff] at h1
  have hD₀_ge : L / 2 ≤ D₀ := by have : C₁ ≤ C₁' := le_max_left C₁ 0; linarith
  have hD₀_pos : 0 < D₀ := by linarith
  have hpi_pos : 0 < 4 * Real.pi := by positivity
  set E₁ : ℂ := Complex.exp (Complex.I * (2 * ω * (D₀ - D₁) / c))
  set E₂ : ℂ := Complex.exp (Complex.I * (2 * ω * y * Real.sin θ / c))
  have hsplit :
      (L : ℂ) ^ 2 * (E₁ / (((4 * Real.pi * D₀) ^ 2 : ℝ) : ℂ)) -
          E₂ / (((4 * Real.pi : ℝ) ^ 2 : ℝ) : ℂ) =
        ((1 / (4 * Real.pi) ^ 2 : ℝ) : ℂ) *
          ((((L ^ 2 / D₀ ^ 2 - 1 : ℝ) : ℂ) * E₁) + (E₁ - E₂)) := by
    push_cast; field_simp [hpi_pos.ne', hD₀_pos.ne']; ring
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnormE₁ : ‖E₁‖ = 1 := by
    have hE₁ : E₁ = Complex.exp (Complex.I * ((2 * ω * (D₀ - D₁) / c : ℝ) : ℂ)) := by
      dsimp [E₁]; push_cast; ring
    rw [hE₁]; exact Complex.norm_exp_I_mul_ofReal _
  have hnormE₂ : ‖E₂‖ = 1 := by
    have hE₂ : E₂ = Complex.exp (Complex.I * ((2 * ω * y * Real.sin θ / c : ℝ) : ℂ)) := by
      dsimp [E₂]; push_cast; ring
    rw [hE₂]; exact Complex.norm_exp_I_mul_ofReal _
  have hterm1 : ‖(((L ^ 2 / D₀ ^ 2 - 1 : ℝ) : ℂ) * E₁)‖ ≤ (4 * Cnum) * L⁻¹ := by
    rw [norm_mul, hnormE₁, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hsub1 : L ^ 2 / D₀ ^ 2 - 1 = (L ^ 2 - D₀ ^ 2) / D₀ ^ 2 := by field_simp [hD₀_pos.ne']
    rw [hsub1, abs_div, abs_of_pos (sq_pos_of_pos hD₀_pos), div_le_iff₀ (sq_pos_of_pos hD₀_pos)]
    have hsq_diff : L ^ 2 - D₀ ^ 2 = 2 * y₀ * Real.sin θ * L - ((ξ - x₀) ^ 2 + y₀ ^ 2) := by
      dsimp [D₀]; rw [sensor_target_norm_sq]; ring
    have habs_sq : |L ^ 2 - D₀ ^ 2| ≤ Cnum * L := by
      rw [hsq_diff]
      calc
        |2 * y₀ * Real.sin θ * L - ((ξ - x₀) ^ 2 + y₀ ^ 2)|
          ≤ |2 * y₀ * Real.sin θ * L| + |(ξ - x₀) ^ 2 + y₀ ^ 2| := abs_sub _ _
        _ = 2 * |y₀ * Real.sin θ| * L + ((ξ - x₀) ^ 2 + y₀ ^ 2) := by
          have hmul : 2 * y₀ * Real.sin θ * L = 2 * (y₀ * Real.sin θ) * L := by ring
          rw [hmul, abs_mul, abs_mul, abs_of_pos (by norm_num : (2 : ℝ) > 0), abs_of_pos hLpos,
            abs_of_nonneg (show 0 ≤ (ξ - x₀) ^ 2 + y₀ ^ 2 by positivity)]
        _ ≤ 2 * |y₀ * Real.sin θ| * L + ((ξ - x₀) ^ 2 + y₀ ^ 2) * L := by
          have hL1 : 1 ≤ L := by have : 0 ≤ C₁' := le_max_right C₁ 0; linarith
          nlinarith [show 0 ≤ (ξ - x₀) ^ 2 + y₀ ^ 2 by positivity]
        _ = Cnum * L := by dsimp [Cnum]; ring
    have hD₀_sq : L ^ 2 / 4 ≤ D₀ ^ 2 := by nlinarith
    have hCnum : 0 ≤ Cnum := by dsimp [Cnum]; positivity
    calc
      |L ^ 2 - D₀ ^ 2| ≤ Cnum * L := habs_sq
      _ = (4 * Cnum) * L⁻¹ * (L ^ 2 / 4) := by field_simp [hLpos.ne']
      _ ≤ (4 * Cnum) * L⁻¹ * D₀ ^ 2 := by gcongr
  have hterm2 : ‖E₁ - E₂‖ ≤ (|2 * ω / c| * max Cd 0) * L⁻¹ := by
    have hmul_exp :
        E₂ * Complex.exp (Complex.I * ((2 * ω / c) * (D₀ - D₁ - y * Real.sin θ) : ℝ)) = E₁ := by
      dsimp [E₁, E₂]; rw [← Complex.exp_add]; congr 2; push_cast; field_simp [hc]; ring
    have hfactor :
        E₁ - E₂ =
          E₂ * (Complex.exp (Complex.I * ((2 * ω / c) * (D₀ - D₁ - y * Real.sin θ) : ℝ)) - 1) := by
      rw [mul_sub, mul_one, hmul_exp]
    rw [hfactor, norm_mul, hnormE₂, one_mul]
    set δ : ℝ := (2 * ω / c) * (D₀ - D₁ - y * Real.sin θ)
    have hle : ‖Complex.exp (Complex.I * (δ : ℂ)) - 1‖ ≤ |δ| := by
      rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2)]
      have hsin : |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)] at hsin
      linarith
    have habsδ : |δ| = |2 * ω / c| * |D₀ - D₁ - y * Real.sin θ| := abs_mul _ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hd
    have hd' : |D₀ - D₁ - y * Real.sin θ| ≤ max Cd 0 * |L⁻¹| :=
      le_trans hd (mul_le_mul_of_nonneg_right (le_max_left Cd 0) (abs_nonneg _))
    rw [abs_inv, abs_of_pos hLpos] at hd'
    calc
      ‖Complex.exp (Complex.I * (δ : ℂ)) - 1‖
        ≤ |δ| := hle
      _ = |2 * ω / c| * |D₀ - D₁ - y * Real.sin θ| := habsδ
      _ ≤ |2 * ω / c| * (max Cd 0 * L⁻¹) := by gcongr
      _ = (|2 * ω / c| * max Cd 0) * L⁻¹ := by ring
  rw [Real.norm_eq_abs, abs_inv, abs_of_pos hLpos]
  calc
    (1 / (4 * Real.pi) ^ 2) * ‖(((L ^ 2 / D₀ ^ 2 - 1 : ℝ) : ℂ) * E₁) + (E₁ - E₂)‖
      ≤ (1 / (4 * Real.pi) ^ 2) * (‖(((L ^ 2 / D₀ ^ 2 - 1 : ℝ) : ℂ) * E₁)‖ + ‖E₁ - E₂‖) := by
        gcongr; exact norm_add_le _ _
    _ ≤ (1 / (4 * Real.pi) ^ 2) * ((4 * Cnum) * L⁻¹ + (|2 * ω / c| * max Cd 0) * L⁻¹) := by
        gcongr
    _ = Ctot * L⁻¹ := by dsimp [Ctot]; ring

/-- Asymptotic KM behavior in the far field `L → ∞` (, Equation (10)):
`L^2 I^KM(x_0, y_0 + y, 0) = (N / (4π)^2) ∑_{m} ϱ_0(ω_m) exp(i 2 ω_m y sin θ / c) + O(L⁻¹)`. -/
theorem kirchhoffMigration_farField_isBigO {M N : ℕ} (ϱ₀ : ℝ → ℂ)
    (a x₀ y₀ y θ c : ℝ) (hc : c ≠ 0) (ω : Fin M → ℝ) :
    (fun L : ℝ ↦
        (L : ℂ) ^ 2 *
            kirchhoffMigration (sarMeasurementMatrix ϱ₀ !₂[x₀, y₀, 0] (flightPathPos a L θ N) ω c)
              (flightPathPos a L θ N) ω c !₂[x₀, y₀ + y, 0] -
          ((N : ℂ) / (((4 * Real.pi : ℝ) ^ 2 : ℝ) : ℂ)) *
            ∑ m : Fin M, ϱ₀ (ω m) *
              Complex.exp (Complex.I * (2 * ω m * y * Real.sin θ / c))) =O[atTop]
      (fun L ↦ L⁻¹) := by
  have htermN : ∀ (m : Fin M) (n : Fin N),
      (fun L : ℝ ↦
          (L : ℂ) ^ 2 *
              (Complex.exp
                  (Complex.I *
                    (2 * ω m *
                      (‖flightPathPos a L θ N n - !₂[x₀, y₀, 0]‖ -
                        ‖flightPathPos a L θ N n - !₂[x₀, y₀ + y, 0]‖) /
                      c)) /
                (((4 * Real.pi * ‖flightPathPos a L θ N n - !₂[x₀, y₀, 0]‖) ^ 2 : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (2 * ω m * y * Real.sin θ / c)) /
              (((4 * Real.pi : ℝ) ^ 2 : ℝ) : ℂ)) =O[atTop]
        (fun L ↦ L⁻¹) := by
    intro m n
    simpa only [flightPathPos_def] using
      single_sensor_km_term_isBigO (-a / 2 + a * (n : ℝ) / ((N : ℝ) - 1)) x₀ y₀ y θ (ω m) c hc
  have hsumN : ∀ m : Fin M,
      (∑ n ∈ (Finset.univ : Finset (Fin N)), fun L : ℝ ↦
          (L : ℂ) ^ 2 *
              (Complex.exp
                  (Complex.I *
                    (2 * ω m *
                      (‖flightPathPos a L θ N n - !₂[x₀, y₀, 0]‖ -
                        ‖flightPathPos a L θ N n - !₂[x₀, y₀ + y, 0]‖) /
                      c)) /
                (((4 * Real.pi * ‖flightPathPos a L θ N n - !₂[x₀, y₀, 0]‖) ^ 2 : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (2 * ω m * y * Real.sin θ / c)) /
              (((4 * Real.pi : ℝ) ^ 2 : ℝ) : ℂ)) =O[atTop]
        (fun L ↦ L⁻¹) :=
    fun m ↦ Asymptotics.IsBigO.sum fun n _ ↦ htermN m n
  have hsumM :
      (∑ m ∈ (Finset.univ : Finset (Fin M)), fun L : ℝ ↦
          ϱ₀ (ω m) *
            (∑ n ∈ (Finset.univ : Finset (Fin N)), fun L' : ℝ ↦
              (L' : ℂ) ^ 2 *
                  (Complex.exp
                      (Complex.I *
                        (2 * ω m *
                          (‖flightPathPos a L' θ N n - !₂[x₀, y₀, 0]‖ -
                            ‖flightPathPos a L' θ N n - !₂[x₀, y₀ + y, 0]‖) /
                          c)) /
                    (((4 * Real.pi * ‖flightPathPos a L' θ N n - !₂[x₀, y₀, 0]‖) ^ 2 : ℝ) : ℂ)) -
                Complex.exp (Complex.I * (2 * ω m * y * Real.sin θ / c)) /
                  (((4 * Real.pi : ℝ) ^ 2 : ℝ) : ℂ)) L) =O[atTop]
        (fun L ↦ L⁻¹) :=
    Asymptotics.IsBigO.sum fun m _ ↦ (hsumN m).const_mul_left (ϱ₀ (ω m))
  refine hsumM.congr' ?_ EventuallyEq.rfl
  filter_upwards with L
  rw [Finset.sum_apply, kirchhoffMigration_singleTarget_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_apply]
  have hconst :
      ((N : ℂ) / (((4 * Real.pi : ℝ) ^ 2 : ℝ) : ℂ)) *
          (ϱ₀ (ω m) * Complex.exp (Complex.I * (2 * ω m * y * Real.sin θ / c))) =
        ϱ₀ (ω m) *
          ∑ _n ∈ (Finset.univ : Finset (Fin N)),
            Complex.exp (Complex.I * (2 * ω m * y * Real.sin θ / c)) /
              (((4 * Real.pi : ℝ) ^ 2 : ℝ) : ℂ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hlhs :
      (L : ℂ) ^ 2 *
          (ϱ₀ (ω m) *
            ∑ n : Fin N,
              Complex.exp
                  (Complex.I *
                    (2 * ω m *
                      (‖flightPathPos a L θ N n - !₂[x₀, y₀, 0]‖ -
                        ‖flightPathPos a L θ N n - !₂[x₀, y₀ + y, 0]‖) /
                      c)) /
                (((4 * Real.pi * ‖flightPathPos a L θ N n - !₂[x₀, y₀, 0]‖) ^ 2 : ℝ) : ℂ)) =
        ϱ₀ (ω m) *
          ∑ n : Fin N,
            (L : ℂ) ^ 2 *
              (Complex.exp
                  (Complex.I *
                    (2 * ω m *
                      (‖flightPathPos a L θ N n - !₂[x₀, y₀, 0]‖ -
                        ‖flightPathPos a L θ N n - !₂[x₀, y₀ + y, 0]‖) /
                      c)) /
                (((4 * Real.pi * ‖flightPathPos a L θ N n - !₂[x₀, y₀, 0]‖) ^ 2 : ℝ) : ℂ)) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hlhs, hconst, ← mul_sub, Finset.sum_sub_distrib]

/-- Dimensionless rescaling of the range-profile sum `a(y)` to `A(Y)` (, Equations
(11)–(14), with the exact phase factor `2 (k₀ c / (2π B)) Y`). -/
theorem rangeKernel_rescale_eq {M : ℕ} (ϱ : Fin M → ℂ) (k₀ B c θ Y : ℝ)
    (hB : B ≠ 0) (hc : c ≠ 0) (hθ : Real.sin θ ≠ 0) :
    rangeKernel ϱ (wavenumberGrid k₀ B c M) θ (c / (2 * Real.pi * B * Real.sin θ) * Y) =
      Complex.exp (Complex.I * (2 * (k₀ * c / (2 * Real.pi * B)) * Y)) *
        rescaledRangeKernel ϱ Y := by
  rw [rangeKernel_def, rescaledRangeKernel_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [wavenumberGrid_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hreal :
      2 * (k₀ + 2 * Real.pi * B / c * (-1 / 2 + (m : ℝ) / ((M : ℝ) - 1))) *
          (c / (2 * Real.pi * B * Real.sin θ) * Y) * Real.sin θ =
        2 * (k₀ * c / (2 * Real.pi * B)) * Y +
          (-1 + 2 * (m : ℝ) / ((M : ℝ) - 1)) * Y := by
    field_simp [hB, hc, hθ, hpi]
  have hexp :
      Complex.exp
          (Complex.I *
            (((2 * (k₀ + 2 * Real.pi * B / c * (-1 / 2 + (m : ℝ) / ((M : ℝ) - 1))) *
              (c / (2 * Real.pi * B * Real.sin θ) * Y) * Real.sin θ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (2 * (k₀ * c / (2 * Real.pi * B)) * Y)) *
          Complex.exp (Complex.I * ((-1 + 2 * (m : ℝ) / ((M : ℝ) - 1)) * Y)) := by
    rw [hreal, Complex.ofReal_add, mul_add, Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  calc
    ϱ m *
        Complex.exp
          (Complex.I *
            (2 * ((k₀ + 2 * Real.pi * B / c * (-1 / 2 + (m : ℝ) / ((M : ℝ) - 1)) : ℝ) : ℂ) *
              ((c / (2 * Real.pi * B * Real.sin θ) * Y : ℝ) : ℂ) * (Real.sin θ : ℂ)))
      = ϱ m *
          Complex.exp
            (Complex.I *
              (((2 * (k₀ + 2 * Real.pi * B / c * (-1 / 2 + (m : ℝ) / ((M : ℝ) - 1))) *
                (c / (2 * Real.pi * B * Real.sin θ) * Y) * Real.sin θ : ℝ) : ℂ))) := by
        congr 2; push_cast; ring
    _ = ϱ m *
          (Complex.exp (Complex.I * (2 * (k₀ * c / (2 * Real.pi * B)) * Y)) *
            Complex.exp (Complex.I * ((-1 + 2 * (m : ℝ) / ((M : ℝ) - 1)) * Y))) := by
        rw [hexp]
    _ = Complex.exp (Complex.I * (2 * (k₀ * c / (2 * Real.pi * B)) * Y)) *
          (ϱ m * Complex.exp (Complex.I * ((-1 + 2 * (m : ℝ) / ((M : ℝ) - 1)) * Y))) := by ring

end Papers.arxiv_2303_03439

end
