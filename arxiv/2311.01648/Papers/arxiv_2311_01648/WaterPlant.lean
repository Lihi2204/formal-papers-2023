module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swadesh Pal, Malay Banerjee, Roderick
   Melnik, "The Role of Soil Surface in a Sustainable Semiarid Ecosystem", arXiv:2311.01648
   (v1), https://arxiv.org/abs/2311.01648v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01648.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Species Water-Plant Equilibria, Stability, and Turing Instability

Formalization of the steady-state classification, planar linear stability analysis, flat-ground
Turing diffusion-driven instability threshold, and downhill-advection instability threshold
(`\ref{SEQ1}`, `\ref{SWPML}`, `Methods` / `Results: Absence of herbivores`) for the
non-dimensional two-species water-plant subsystem in Swadesh Pal, Malay Banerjee, and Roderick
Melnik, *The Role of Soil Surface in a Sustainable Semiarid Ecosystem* (`arXiv:2311.01648v1`).

All results are proved under standard Lean axioms.

## Main declarations
* Steady-state existence, bounds, and classification (`\ref{SEQ1}`):
  `isWaterPlantEquilibrium_zero`, `waterPlantEqUpper_mul`, `waterPlantEqLower_mul`,
  `waterPlantEqUpper_snd_mul_lower_snd`, `isWaterPlantEquilibrium_upper`,
  `isWaterPlantEquilibrium_lower`, `waterPlantEqUpper_bounds`, `waterPlantEqLower_bounds`,
  `waterPlantEqUpper_ne_lower`, `isWaterPlantEquilibrium_iff_of_lt`,
  `isWaterPlantEquilibrium_iff_of_eq`, `isWaterPlantEquilibrium_iff_of_gt`,
  `isWaterPlantEquilibrium_iff`.
* Linear stability (`Matrix.IsHurwitzStable`):
  `waterPlantJacobian_eq_partial_derivs`, `isHurwitzStable_waterPlantJacobian_zero`,
  `waterPlantJacobian_lower_det_neg`, `not_isHurwitzStable_waterPlantJacobian_lower`,
  `exists_pos_planarCharRoot_waterPlantJacobian_lower`,
  `isHurwitzStable_waterPlantJacobian_upper_iff`,
  `isHurwitzStable_waterPlantJacobian_upper_of_le_two`,
  `waterPlantJacobian_upper_unstable_counterexample`.
* Flat-ground dispersion, critical water diffusivity, and downhill-flow threshold (`\ref{SWPML}`):
  `det_waterPlantAdvDispMatrix_flat_eq`, `det_waterPlantAdvDispMatrix_flat_eq_zero_iff`,
  `waterPlantDispB_neg`, `waterPlantDispC_pos_of_small`,
  `one_lt_criticalWaterDiffusion_waterPlant`, `criticalWaterDiffusion_minus_branch_counterexample`,
  `exists_waterPlantDispC_neg_iff`, `isTuringUnstable_waterPlantSwappedJacobian_iff`,
  `exists_growing_cos_mode_waterPlant_of_gt_critical`,
  `exists_pos_root_waterPlantAdvDispMatrix_of_gt_critical`,
  `waterPlantDispC_zero_diffusion_pos`, `waterPlantAdvDispMatrix_flat_zero_du_re_neg`,
  `not_isTuringUnstable_waterPlant_zero_diffusion`,
  `waterPlantAdvDispMatrix_zero_du_advection_threshold`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_01648

/-! ### 1. Steady-State Existence, Bounds, and Complete Classification -/

/-- The bare water-only state `(α, 0)` is an equilibrium for all parameter values `(α, β)`. -/
theorem isWaterPlantEquilibrium_zero (α β : ℝ) :
    IsWaterPlantEquilibrium α β (waterPlantEqZero α).1 (waterPlantEqZero α).2 := by
  rw [isWaterPlantEquilibrium_def, waterPlantEqZero_def]
  constructor <;> ring

private lemma waterPlant_disc_props {α β : ℝ} (hβ : 0 < β) (hα : 2 * β ≤ α) :
    0 < α ∧ 0 ≤ α ^ 2 - 4 * β ^ 2 ∧
    Real.sqrt (α ^ 2 - 4 * β ^ 2) < α ∧
    0 < α - Real.sqrt (α ^ 2 - 4 * β ^ 2) ∧
    0 < α + Real.sqrt (α ^ 2 - 4 * β ^ 2) ∧
    (α - Real.sqrt (α ^ 2 - 4 * β ^ 2)) * (α + Real.sqrt (α ^ 2 - 4 * β ^ 2)) = 4 * β ^ 2 := by
  have hα_pos : 0 < α := by linarith
  have hdisc_nn : 0 ≤ α ^ 2 - 4 * β ^ 2 := by nlinarith
  have hsqrt_sq : Real.sqrt (α ^ 2 - 4 * β ^ 2) ^ 2 = α ^ 2 - 4 * β ^ 2 := Real.sq_sqrt hdisc_nn
  have hsqrt_lt : Real.sqrt (α ^ 2 - 4 * β ^ 2) < α := by
    have hlt : α ^ 2 - 4 * β ^ 2 < α ^ 2 := by nlinarith [sq_pos_of_pos hβ]
    calc Real.sqrt (α ^ 2 - 4 * β ^ 2) < Real.sqrt (α ^ 2) := Real.sqrt_lt_sqrt hdisc_nn hlt
      _ = |α| := Real.sqrt_sq_eq_abs α
      _ = α := abs_of_pos hα_pos
  have hsqrt_nn : 0 ≤ Real.sqrt (α ^ 2 - 4 * β ^ 2) := Real.sqrt_nonneg _
  refine ⟨hα_pos, hdisc_nn, hsqrt_lt, by linarith, by linarith, ?_⟩
  linear_combination -hsqrt_sq

private lemma waterPlant_disc_strict {α β : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    0 < Real.sqrt (α ^ 2 - 4 * β ^ 2) ∧ α - 2 * β < Real.sqrt (α ^ 2 - 4 * β ^ 2) := by
  have hdisc_pos : 0 < α ^ 2 - 4 * β ^ 2 := by nlinarith
  have hsqrt_sq : Real.sqrt (α ^ 2 - 4 * β ^ 2) ^ 2 = α ^ 2 - 4 * β ^ 2 :=
    Real.sq_sqrt hdisc_pos.le
  refine ⟨Real.sqrt_pos.mpr hdisc_pos, ?_⟩
  have hsq_gt : (α - 2 * β) ^ 2 < Real.sqrt (α ^ 2 - 4 * β ^ 2) ^ 2 := by
    have h4 : 0 < 4 * β * (α - 2 * β) := by positivity
    linarith
  nlinarith [Real.sqrt_nonneg (α ^ 2 - 4 * β ^ 2)]

/-- Product identity `u₁ * v₁ = β` for the upper vegetated equilibrium when `0 < β` and
`2 * β ≤ α`. -/
theorem waterPlantEqUpper_mul {α β : ℝ} (hβ : 0 < β) (hα : 2 * β ≤ α) :
    (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 = β := by
  obtain ⟨_, _, _, hsub_pos, _, _⟩ := waterPlant_disc_props hβ hα
  rw [waterPlantEqUpper_def]; dsimp only
  field_simp [hsub_pos.ne']

/-- Product identity `u₂ * v₂ = β` for the lower vegetated equilibrium when `0 < β` and
`2 * β ≤ α`. -/
theorem waterPlantEqLower_mul {α β : ℝ} (hβ : 0 < β) (hα : 2 * β ≤ α) :
    (waterPlantEqLower α β).1 * (waterPlantEqLower α β).2 = β := by
  obtain ⟨_, _, _, _, hadd_pos, _⟩ := waterPlant_disc_props hβ hα
  rw [waterPlantEqLower_def]; dsimp only
  field_simp [hadd_pos.ne']

/-- Reciprocal plant-density identity `v₁ * v₂ = 1` between the upper and lower vegetated
equilibria when `0 < β` and `2 * β ≤ α`. -/
theorem waterPlantEqUpper_snd_mul_lower_snd {α β : ℝ} (hβ : 0 < β) (hα : 2 * β ≤ α) :
    (waterPlantEqUpper α β).2 * (waterPlantEqLower α β).2 = 1 := by
  obtain ⟨_, _, _, _, _, hprod⟩ := waterPlant_disc_props hβ hα
  rw [waterPlantEqUpper_def, waterPlantEqLower_def]; dsimp only
  rw [div_mul_div_comm, show 2 * β * (2 * β) = 4 * β ^ 2 by ring, hprod]
  exact div_self (by positivity)

/-- Sum identity `u₁ + u₂ = α` for the water densities of the two vegetated equilibria. -/
theorem waterPlantEqUpper_add_lower_fst (α β : ℝ) :
    (waterPlantEqUpper α β).1 + (waterPlantEqLower α β).1 = α := by
  rw [waterPlantEqUpper_def, waterPlantEqLower_def]; dsimp only; ring

private lemma isWaterPlantEquilibrium_of_mul_add {α β u v : ℝ}
    (huv : u * v = β) (hsum : u + β * v = α) :
    IsWaterPlantEquilibrium α β u v := by
  rw [isWaterPlantEquilibrium_def]
  have hsq : u * v ^ 2 = β * v := by
    calc u * v ^ 2 = (u * v) * v := by ring
      _ = β * v := by rw [huv]
  exact ⟨by linarith, by linarith⟩

/-- The upper vegetated state `(u₁, v₁)` satisfies the steady-state equations whenever `0 < β`
and `2 * β ≤ α`. -/
theorem isWaterPlantEquilibrium_upper {α β : ℝ} (hβ : 0 < β) (hα : 2 * β ≤ α) :
    IsWaterPlantEquilibrium α β (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2 := by
  obtain ⟨_, _, _, hsub_pos, _, hprod⟩ := waterPlant_disc_props hβ hα
  have huv := waterPlantEqUpper_mul hβ hα
  have hsum := waterPlantEqUpper_add_lower_fst α β
  have hu_prod : (waterPlantEqUpper α β).1 * (waterPlantEqLower α β).1 = β ^ 2 := by
    rw [waterPlantEqUpper_def, waterPlantEqLower_def]; dsimp only
    linear_combination (1 / 4 : ℝ) * hprod
  have hu1_ne : (waterPlantEqUpper α β).1 ≠ 0 := by
    rw [waterPlantEqUpper_def]; dsimp only; linarith
  have hbv : β * (waterPlantEqUpper α β).2 = (waterPlantEqLower α β).1 :=
    mul_left_cancel₀ hu1_ne (by linear_combination β * huv - hu_prod)
  exact isWaterPlantEquilibrium_of_mul_add huv (by linarith)

/-- The lower vegetated state `(u₂, v₂)` satisfies the steady-state equations whenever `0 < β`
and `2 * β ≤ α`. -/
theorem isWaterPlantEquilibrium_lower {α β : ℝ} (hβ : 0 < β) (hα : 2 * β ≤ α) :
    IsWaterPlantEquilibrium α β (waterPlantEqLower α β).1 (waterPlantEqLower α β).2 := by
  obtain ⟨_, _, _, _, hadd_pos, hprod⟩ := waterPlant_disc_props hβ hα
  have huv := waterPlantEqLower_mul hβ hα
  have hsum := waterPlantEqUpper_add_lower_fst α β
  have hu_prod : (waterPlantEqUpper α β).1 * (waterPlantEqLower α β).1 = β ^ 2 := by
    rw [waterPlantEqUpper_def, waterPlantEqLower_def]; dsimp only
    linear_combination (1 / 4 : ℝ) * hprod
  have hu2_ne : (waterPlantEqLower α β).1 ≠ 0 := by
    rw [waterPlantEqLower_def]; dsimp only; linarith
  have hbv : β * (waterPlantEqLower α β).2 = (waterPlantEqUpper α β).1 :=
    mul_left_cancel₀ hu2_ne (by linear_combination β * huv - hu_prod)
  exact isWaterPlantEquilibrium_of_mul_add huv (by linarith)

/-- Strict ordering bounds `0 < u₁ < β` and `1 < v₁` for the upper vegetated equilibrium when
`0 < β` and `2 * β < α`. -/
theorem waterPlantEqUpper_bounds {α β : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    0 < (waterPlantEqUpper α β).1 ∧
    (waterPlantEqUpper α β).1 < β ∧
    1 < (waterPlantEqUpper α β).2 := by
  obtain ⟨_, _, _, hsub_pos, _, _⟩ := waterPlant_disc_props hβ hα.le
  obtain ⟨_, hgt⟩ := waterPlant_disc_strict hβ hα
  rw [waterPlantEqUpper_def]; dsimp only
  refine ⟨by linarith, by linarith, ?_⟩
  rw [one_lt_div hsub_pos]; linarith

/-- Strict ordering bounds `β < u₂ < α` and `0 < v₂ < 1` for the lower vegetated equilibrium when
`0 < β` and `2 * β < α`. -/
theorem waterPlantEqLower_bounds {α β : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    β < (waterPlantEqLower α β).1 ∧
    (waterPlantEqLower α β).1 < α ∧
    0 < (waterPlantEqLower α β).2 ∧
    (waterPlantEqLower α β).2 < 1 := by
  obtain ⟨_, _, hsqrt_lt, _, hadd_pos, _⟩ := waterPlant_disc_props hβ hα.le
  obtain ⟨hsqrt_pos, _⟩ := waterPlant_disc_strict hβ hα
  rw [waterPlantEqLower_def]; dsimp only
  refine ⟨by linarith, by linarith, div_pos (by linarith) hadd_pos, ?_⟩
  rw [div_lt_one hadd_pos]; linarith

/-- The upper and lower vegetated equilibria are distinct whenever `0 < β` and `2 * β < α`. -/
theorem waterPlantEqUpper_ne_lower {α β : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    waterPlantEqUpper α β ≠ waterPlantEqLower α β := by
  intro h
  have hu1 : (waterPlantEqUpper α β).1 < β := (waterPlantEqUpper_bounds hβ hα).2.1
  have hu2 : β < (waterPlantEqLower α β).1 := (waterPlantEqLower_bounds hβ hα).1
  rw [h] at hu1; linarith

private lemma waterPlantEq_vegetated_quad {α β u v : ℝ}
    (heq : IsWaterPlantEquilibrium α β u v) (hv : v ≠ 0) :
    u * v = β ∧ (2 * u - α) ^ 2 = α ^ 2 - 4 * β ^ 2 := by
  rw [isWaterPlantEquilibrium_def] at heq
  obtain ⟨h1, h2⟩ := heq
  have hfac : v * (u * v - β) = 0 := by linear_combination h2
  have huv : u * v = β := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hv)
  have hlin : u + β * v = α := by
    have hsq : u * v ^ 2 = β * v := by
      calc u * v ^ 2 = (u * v) * v := by ring
        _ = β * v := by rw [huv]
    linarith
  refine ⟨huv, ?_⟩
  have hquad : u ^ 2 - α * u + β ^ 2 = 0 := by
    calc u ^ 2 - α * u + β ^ 2 = u * (u + β * v - α) - β * (u * v - β) := by ring
      _ = 0 := by rw [hlin, sub_self, mul_zero, huv, sub_self, mul_zero, sub_zero]
  linear_combination 4 * hquad

/-- Below the saddle-node threshold (`0 ≤ α < 2 * β`, `0 < β`), `(α, 0)` is the unique
equilibrium. -/
theorem isWaterPlantEquilibrium_iff_of_lt {α β u v : ℝ}
    (hα_nn : 0 ≤ α) (hβ : 0 < β) (hα : α < 2 * β) :
    IsWaterPlantEquilibrium α β u v ↔ (u, v) = waterPlantEqZero α := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_cases hv : v = 0
    · rw [isWaterPlantEquilibrium_def] at heq
      have hu : u = α := by have := heq.1; rw [hv] at this; linarith
      rw [waterPlantEqZero_def, Prod.mk.injEq]; exact ⟨hu, hv⟩
    · obtain ⟨_, hquad⟩ := waterPlantEq_vegetated_quad heq hv
      have hdisc_neg : α ^ 2 - 4 * β ^ 2 < 0 := by nlinarith
      linarith [sq_nonneg (2 * u - α)]
  · rw [Prod.mk.injEq, waterPlantEqZero_def] at h
    rw [h.1, h.2]; exact isWaterPlantEquilibrium_zero α β

/-- At the saddle-node threshold (`α = 2 * β`, `0 < β`), the equilibria are `(α, 0)` and
`(β, 1)`. -/
theorem isWaterPlantEquilibrium_iff_of_eq {α β u v : ℝ} (hβ : 0 < β) (hα : α = 2 * β) :
    IsWaterPlantEquilibrium α β u v ↔
      (u, v) = waterPlantEqZero α ∨ (u, v) = (β, 1) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hv : v = 0
    · left; rw [isWaterPlantEquilibrium_def] at heq
      have hu : u = α := by have := heq.1; rw [hv] at this; linarith
      rw [waterPlantEqZero_def, Prod.mk.injEq]; exact ⟨hu, hv⟩
    · right
      obtain ⟨huv, hquad⟩ := waterPlantEq_vegetated_quad heq hv
      rw [hα] at hquad
      have hsq0 : (2 * u - 2 * β) ^ 2 = 0 := by linarith
      have hu : u = β := by have := sq_eq_zero_iff.mp hsq0; linarith
      have hv1 : v = 1 :=
        mul_left_cancel₀ hβ.ne' ((hu ▸ huv).trans (mul_one β).symm)
      rw [Prod.mk.injEq]; exact ⟨hu, hv1⟩
  · rintro (h | h)
    · rw [Prod.mk.injEq, waterPlantEqZero_def] at h
      rw [h.1, h.2]; exact isWaterPlantEquilibrium_zero α β
    · rw [Prod.mk.injEq] at h
      rw [h.1, h.2, isWaterPlantEquilibrium_def, hα]; constructor <;> ring

/-- Above the saddle-node threshold (`2 * β < α`, `0 < β`), the equilibria are precisely
`(α, 0)`, `(u₁, v₁)`, and `(u₂, v₂)`. -/
theorem isWaterPlantEquilibrium_iff_of_gt {α β u v : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    IsWaterPlantEquilibrium α β u v ↔
      (u, v) = waterPlantEqZero α ∨
      (u, v) = waterPlantEqUpper α β ∨
      (u, v) = waterPlantEqLower α β := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hv : v = 0
    · left; rw [isWaterPlantEquilibrium_def] at heq
      have hu : u = α := by have := heq.1; rw [hv] at this; linarith
      rw [waterPlantEqZero_def, Prod.mk.injEq]; exact ⟨hu, hv⟩
    · right
      obtain ⟨huv, hquad⟩ := waterPlantEq_vegetated_quad heq hv
      obtain ⟨_, hdisc_nn, _, _, _, _⟩ := waterPlant_disc_props hβ hα.le
      set s : ℝ := Real.sqrt (α ^ 2 - 4 * β ^ 2)
      have hs : s ^ 2 = α ^ 2 - 4 * β ^ 2 := Real.sq_sqrt hdisc_nn
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hquad.trans hs.symm) with hpos | hneg
      · right
        have hu : u = (waterPlantEqLower α β).1 := by
          rw [waterPlantEqLower_def]; dsimp only; linarith
        have hu_ne : (waterPlantEqLower α β).1 ≠ 0 :=
          (hβ.trans (waterPlantEqLower_bounds hβ hα).1).ne'
        have hv2 : v = (waterPlantEqLower α β).2 :=
          mul_left_cancel₀ hu_ne ((hu ▸ huv).trans (waterPlantEqLower_mul hβ hα.le).symm)
        ext <;> assumption
      · left
        have hu : u = (waterPlantEqUpper α β).1 := by
          rw [waterPlantEqUpper_def]; dsimp only; linarith
        have hu_ne : (waterPlantEqUpper α β).1 ≠ 0 :=
          (waterPlantEqUpper_bounds hβ hα).1.ne'
        have hv1 : v = (waterPlantEqUpper α β).2 :=
          mul_left_cancel₀ hu_ne ((hu ▸ huv).trans (waterPlantEqUpper_mul hβ hα.le).symm)
        ext <;> assumption
  · rintro (h | h | h)
    · rw [Prod.mk.injEq, waterPlantEqZero_def] at h
      rw [h.1, h.2]; exact isWaterPlantEquilibrium_zero α β
    · rw [Prod.mk.injEq] at h
      rw [h.1, h.2]; exact isWaterPlantEquilibrium_upper hβ hα.le
    · rw [Prod.mk.injEq] at h
      rw [h.1, h.2]; exact isWaterPlantEquilibrium_lower hβ hα.le

/-- Complete equilibrium classification across all three parameter regimes (`α < 2 * β`,
`α = 2 * β`, and `2 * β < α`) for `0 ≤ α` and `0 < β`. -/
theorem isWaterPlantEquilibrium_iff {α β u v : ℝ} (hα_nn : 0 ≤ α) (hβ : 0 < β) :
    IsWaterPlantEquilibrium α β u v ↔
      if α < 2 * β then (u, v) = waterPlantEqZero α
      else if α = 2 * β then (u, v) = waterPlantEqZero α ∨ (u, v) = (β, 1)
      else (u, v) = waterPlantEqZero α ∨
        (u, v) = waterPlantEqUpper α β ∨
        (u, v) = waterPlantEqLower α β := by
  split_ifs with hlt heq
  · exact isWaterPlantEquilibrium_iff_of_lt hα_nn hβ hlt
  · exact isWaterPlantEquilibrium_iff_of_eq hβ heq
  · exact isWaterPlantEquilibrium_iff_of_gt hβ
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))

/-! ### 2. Linear Stability of Equilibria (`Matrix.IsHurwitzStable`) -/

/-- Trace formula for the two-species water-plant Jacobian `waterPlantJacobian β u v`. -/
theorem waterPlantJacobian_trace (β u v : ℝ) :
    (waterPlantJacobian β u v).trace = -1 - v ^ 2 + (2 * u * v - β) := by
  rw [Matrix.trace_fin_two]; rfl

/-- Determinant formula for the two-species water-plant Jacobian `waterPlantJacobian β u v`. -/
theorem waterPlantJacobian_det (β u v : ℝ) :
    (waterPlantJacobian β u v).det = β * (1 + v ^ 2) - 2 * u * v := by
  rw [Matrix.det_fin_two]
  change (-1 - v ^ 2) * (2 * u * v - β) - (-2 * u * v) * v ^ 2 = _
  ring

/-- The entries of `waterPlantJacobian β u v` equal the partial derivatives of the
non-dimensional water-plant reaction terms `(α - u - u v², u v² - β v)`. -/
theorem waterPlantJacobian_eq_partial_derivs (α β u v : ℝ) :
    waterPlantJacobian β u v 0 0 = deriv (fun x ↦ α - x - x * v ^ 2) u ∧
    waterPlantJacobian β u v 0 1 = deriv (fun y ↦ α - u - u * y ^ 2) v ∧
    waterPlantJacobian β u v 1 0 = deriv (fun x ↦ x * v ^ 2 - β * v) u ∧
    waterPlantJacobian β u v 1 1 = deriv (fun y ↦ u * y ^ 2 - β * y) v := by
  have h00 : HasDerivAt (fun x : ℝ ↦ α - x - x * v ^ 2) (-1 - v ^ 2) u := by
    have h1 := ((hasDerivAt_const u α).sub (hasDerivAt_id' u)).sub
      ((hasDerivAt_id' u).mul_const (v ^ 2))
    convert h1 using 1; ring
  have h01 : HasDerivAt (fun y : ℝ ↦ α - u - u * y ^ 2) (-2 * u * v) v := by
    have h1 := (hasDerivAt_const v (α - u)).sub
      (((hasDerivAt_pow 2 v).const_mul u))
    convert h1 using 1; ring
  have h10 : HasDerivAt (fun x : ℝ ↦ x * v ^ 2 - β * v) (v ^ 2) u := by
    have h1 := ((hasDerivAt_id' u).mul_const (v ^ 2)).sub (hasDerivAt_const u (β * v))
    convert h1 using 1; ring
  have h11 : HasDerivAt (fun y : ℝ ↦ u * y ^ 2 - β * y) (2 * u * v - β) v := by
    have h1 := ((hasDerivAt_pow 2 v).const_mul u).sub ((hasDerivAt_id' v).const_mul β)
    convert h1 using 1; ring
  exact ⟨h00.deriv.symm, h01.deriv.symm, h10.deriv.symm, h11.deriv.symm⟩

/-- The bare water-only equilibrium `(α, 0)` is linearly Hurwitz stable for every `0 < β`. -/
theorem isHurwitzStable_waterPlantJacobian_zero (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    (waterPlantJacobian β α 0).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, waterPlantJacobian_trace, waterPlantJacobian_det]
  exact ⟨by linarith, by linarith⟩

/-- At the lower vegetated equilibrium `(u₂, v₂)` (`0 < β`, `2 * β < α`), the Jacobian
determinant is strictly negative. -/
theorem waterPlantJacobian_lower_det_neg {α β : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    (waterPlantJacobian β (waterPlantEqLower α β).1 (waterPlantEqLower α β).2).det < 0 := by
  have huv := waterPlantEqLower_mul hβ hα.le
  obtain ⟨_, _, _, hv2_lt⟩ := waterPlantEqLower_bounds hβ hα
  rw [waterPlantJacobian_det]
  have hv2_sq : (waterPlantEqLower α β).2 ^ 2 < 1 := by nlinarith
  have hdet_eq : β * (1 + (waterPlantEqLower α β).2 ^ 2) -
      2 * (waterPlantEqLower α β).1 * (waterPlantEqLower α β).2 =
      β * ((waterPlantEqLower α β).2 ^ 2 - 1) := by
    linear_combination -2 * huv
  rw [hdet_eq]
  exact mul_neg_of_pos_of_neg hβ (sub_neg.mpr hv2_sq)

/-- The lower vegetated equilibrium `(u₂, v₂)` is linearly unstable (`¬ IsHurwitzStable`)
whenever `0 < β` and `2 * β < α`. -/
theorem not_isHurwitzStable_waterPlantJacobian_lower {α β : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    ¬ (waterPlantJacobian β (waterPlantEqLower α β).1 (waterPlantEqLower α β).2).IsHurwitzStable :=
  fun hst ↦ not_lt.mpr (waterPlantJacobian_lower_det_neg hβ hα).le
    ((Matrix.isHurwitzStable_fin_two_iff _).mp hst).2

/-- At `(u₂, v₂)` (`0 < β`, `2 * β < α`), the linearization admits a strictly positive real
characteristic root `μ > 0`. -/
theorem exists_pos_planarCharRoot_waterPlantJacobian_lower {α β : ℝ}
    (hβ : 0 < β) (hα : 2 * β < α) :
    ∃ μ : ℝ, 0 < μ ∧
      ODE.IsPlanarCharRoot
        (-1 - (waterPlantEqLower α β).2 ^ 2)
        (-2 * (waterPlantEqLower α β).1 * (waterPlantEqLower α β).2)
        ((waterPlantEqLower α β).2 ^ 2)
        (2 * (waterPlantEqLower α β).1 * (waterPlantEqLower α β).2 - β) μ := by
  have hdet := waterPlantJacobian_lower_det_neg hβ hα
  rw [Matrix.det_fin_two] at hdet
  exact ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet

/-- For `0 < β` and `2 * β < α`, the upper vegetated equilibrium `(u₁, v₁)` is Hurwitz stable
if and only if `β < 1 + v₁ ^ 2`. -/
theorem isHurwitzStable_waterPlantJacobian_upper_iff {α β : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    (waterPlantJacobian β (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2).IsHurwitzStable ↔
      β < 1 + (waterPlantEqUpper α β).2 ^ 2 := by
  have huv := waterPlantEqUpper_mul hβ hα.le
  have hv1_gt : 1 < (waterPlantEqUpper α β).2 := (waterPlantEqUpper_bounds hβ hα).2.2
  have hv1_sq : 1 < (waterPlantEqUpper α β).2 ^ 2 := by nlinarith
  rw [Matrix.isHurwitzStable_fin_two_iff, waterPlantJacobian_trace, waterPlantJacobian_det]
  have htr_eq : -1 - (waterPlantEqUpper α β).2 ^ 2 +
      (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) =
      β - (1 + (waterPlantEqUpper α β).2 ^ 2) := by
    linear_combination 2 * huv
  have hdet_pos : 0 < β * (1 + (waterPlantEqUpper α β).2 ^ 2) -
      2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 := by
    have hdet_eq : β * (1 + (waterPlantEqUpper α β).2 ^ 2) -
        2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 =
        β * ((waterPlantEqUpper α β).2 ^ 2 - 1) := by
      linear_combination -2 * huv
    rw [hdet_eq]
    exact mul_pos hβ (sub_pos.mpr hv1_sq)
  rw [htr_eq, sub_neg]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hdet_pos⟩⟩

/-- Whenever `0 < β`, `β ≤ 2`, and `2 * β < α` (in particular for `β = 0.45`), the upper
vegetated equilibrium `(u₁, v₁)` is unconditionally Hurwitz stable. -/
theorem isHurwitzStable_waterPlantJacobian_upper_of_le_two {α β : ℝ}
    (hβ : 0 < β) (hβ2 : β ≤ 2) (hα : 2 * β < α) :
    (waterPlantJacobian β (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2).IsHurwitzStable := by
  rw [isHurwitzStable_waterPlantJacobian_upper_iff hβ hα]
  have hv1_gt : 1 < (waterPlantEqUpper α β).2 := (waterPlantEqUpper_bounds hβ hα).2.2
  nlinarith

/-- Counterexample showing that `0 < β` and `2 * β < α` alone do not guarantee linear stability of
`(u₁, v₁)` when `β > 2`: at `(α, β) = (6.1, 3)`, `(u₁, v₁) = (2.5, 1.2)` has `1 + v₁² = 2.44 < 3`,
so `waterPlantJacobian 3 u₁ v₁` has positive trace and is not Hurwitz stable. -/
theorem waterPlantJacobian_upper_unstable_counterexample :
    ∃ α β : ℝ, 0 < β ∧ 2 * β < α ∧
      ¬ (waterPlantJacobian β
        (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2).IsHurwitzStable := by
  refine ⟨6.1, 3, by norm_num, by norm_num, ?_⟩
  rw [isHurwitzStable_waterPlantJacobian_upper_iff (by norm_num) (by norm_num)]
  have hsqrt : Real.sqrt ((6.1 : ℝ) ^ 2 - 4 * 3 ^ 2) = 1.1 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.1)]
    norm_num
  rw [waterPlantEqUpper_def]; dsimp only
  rw [hsqrt]; norm_num

/-! ### 3. Flat-Ground Dispersion Polynomial and Critical Water Diffusivity -/

/-- On flat ground (`a_x = a_y = 0`) with `kSq = l ^ 2 + m ^ 2`, the characteristic determinant
of `waterPlantAdvDispMatrix` is `λ ^ 2 - B(k²) λ + C(k²)`. -/
theorem det_waterPlantAdvDispMatrix_flat_eq (β du u v l m kSq : ℝ)
    (hk : kSq = l ^ 2 + m ^ 2) (lam : ℂ) :
    (waterPlantAdvDispMatrix β du 0 0 u v l m - lam • 1).det =
      lam ^ 2 - (waterPlantDispB (-1 - v ^ 2) (2 * u * v - β) du kSq : ℂ) * lam +
        (waterPlantDispC (-1 - v ^ 2) (-2 * u * v) (v ^ 2) (2 * u * v - β) du kSq : ℂ) := by
  rw [Matrix.det_fin_two, waterPlantDispB_def, waterPlantDispC_def, hk]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one,
    one_ne_zero, smul_eq_mul, mul_one, mul_zero, sub_zero]
  change (((-1 - v ^ 2 - du * (l ^ 2 + m ^ 2) : ℝ) : ℂ) +
      Complex.I * ((l * 0 + m * 0 : ℝ) : ℂ) - lam) *
      ((2 * u * v - β - (l ^ 2 + m ^ 2) : ℝ) - lam) -
    ((-2 * u * v : ℝ) : ℂ) * ((v ^ 2 : ℝ) : ℂ) = _
  push_cast; ring

/-- Whenever `a₁₁ + a₂₂ < 0`, `0 ≤ du`, and `0 < kSq`, the dispersion trace term
`waterPlantDispB a₁₁ a₂₂ du kSq` is strictly negative. -/
theorem waterPlantDispB_neg {a₁₁ a₂₂ du kSq : ℝ}
    (htr : a₁₁ + a₂₂ < 0) (hdu : 0 ≤ du) (hkSq : 0 < kSq) :
    waterPlantDispB a₁₁ a₂₂ du kSq < 0 := by
  rw [waterPlantDispB_def]
  linarith [mul_pos hkSq (by linarith : 0 < du + 1)]

/-- Trace identity relating the coordinate-swapped Jacobian `waterPlantSwappedJacobian` to
`waterPlantJacobian`. -/
theorem waterPlantSwappedJacobian_trace (β u v : ℝ) :
    (waterPlantSwappedJacobian β u v).trace = (waterPlantJacobian β u v).trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  change (2 * u * v - β) + (-1 - v ^ 2) = (-1 - v ^ 2) + (2 * u * v - β)
  ring

/-- Determinant identity relating the coordinate-swapped Jacobian `waterPlantSwappedJacobian`
to `waterPlantJacobian`. -/
theorem waterPlantSwappedJacobian_det (β u v : ℝ) :
    (waterPlantSwappedJacobian β u v).det = (waterPlantJacobian β u v).det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  change (2 * u * v - β) * (-1 - v ^ 2) - v ^ 2 * (-2 * u * v) =
    (-1 - v ^ 2) * (2 * u * v - β) - (-2 * u * v) * v ^ 2
  ring

private lemma turing_quad_threshold_iff {a₁₁ a₁₂ a₂₁ a₂₂ du : ℝ}
    (ha₁₁ : a₁₁ < 0) (ha₂₂ : 0 < a₂₂) (htr : a₁₁ + a₂₂ < 0)
    (hdet : 0 < a₁₁ * a₂₂ - a₁₂ * a₂₁) (hoff : a₁₂ * a₂₁ < 0) :
    1 < criticalWaterDiffusion a₁₁ a₁₂ a₂₁ a₂₂ ∧
    (0 < du ∧ 0 < du * a₂₂ + a₁₁ ∧
      4 * du * (a₁₁ * a₂₂ - a₁₂ * a₂₁) < (du * a₂₂ + a₁₁) ^ 2 ↔
      criticalWaterDiffusion a₁₁ a₁₂ a₂₁ a₂₂ < du) := by
  set D : ℝ := a₁₁ * a₂₂ - a₁₂ * a₂₁
  set B₀ : ℝ := a₁₁ * a₂₂ - 2 * a₁₂ * a₂₁
  set Δ₀ : ℝ := B₀ ^ 2 - a₁₁ ^ 2 * a₂₂ ^ 2
  have hΔ₀_eq : Δ₀ = 4 * D * (-a₁₂ * a₂₁) := by dsimp [Δ₀, B₀, D]; ring
  have hΔ₀_pos : 0 < Δ₀ := by rw [hΔ₀_eq]; exact mul_pos (by positivity) (by linarith)
  set R : ℝ := Real.sqrt Δ₀
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hΔ₀_pos
  have hR_sq : R ^ 2 = Δ₀ := Real.sq_sqrt hΔ₀_pos.le
  have hB₀_pos : 0 < B₀ := by
    dsimp [B₀]; dsimp [D] at hdet; nlinarith [mul_neg_of_neg_of_pos ha₁₁ ha₂₂]
  have hR_lt_B₀ : R < B₀ := by
    have hlt : Δ₀ < B₀ ^ 2 := by
      dsimp [Δ₀]; linarith [mul_pos (sq_pos_of_neg ha₁₁) (sq_pos_of_pos ha₂₂)]
    calc R < Real.sqrt (B₀ ^ 2) := Real.sqrt_lt_sqrt hΔ₀_pos.le hlt
      _ = |B₀| := Real.sqrt_sq_eq_abs B₀
      _ = B₀ := abs_of_pos hB₀_pos
  have ha₂₂_sq_pos : 0 < a₂₂ ^ 2 := sq_pos_of_pos ha₂₂
  set dc : ℝ := (B₀ + R) / a₂₂ ^ 2
  set dm : ℝ := (B₀ - R) / a₂₂ ^ 2
  have hdm_lt_dc : dm < dc := (div_lt_div_iff_of_pos_right ha₂₂_sq_pos).mpr (by linarith)
  have hpoly : ∀ x : ℝ, (x * a₂₂ + a₁₁) ^ 2 - 4 * x * D = a₂₂ ^ 2 * (x - dm) * (x - dc) :=
    fun x ↦ by
      have hsum : dm + dc = 2 * B₀ / a₂₂ ^ 2 := by dsimp [dm, dc]; ring
      have hprod : dm * dc = a₁₁ ^ 2 / a₂₂ ^ 2 := by
        dsimp [dm, dc]; rw [div_mul_div_comm]
        have hnum : (B₀ - R) * (B₀ + R) = a₁₁ ^ 2 * a₂₂ ^ 2 := by
          have : B₀ ^ 2 - R ^ 2 = a₁₁ ^ 2 * a₂₂ ^ 2 := by dsimp [Δ₀] at hR_sq; linarith
          linarith
        rw [hnum]; field_simp [ha₂₂_sq_pos.ne']
      calc (x * a₂₂ + a₁₁) ^ 2 - 4 * x * D
          = a₂₂ ^ 2 * x ^ 2 - 2 * B₀ * x + a₁₁ ^ 2 := by dsimp [B₀, D]; ring
        _ = a₂₂ ^ 2 * (x ^ 2 - (dm + dc) * x + dm * dc) := by
              rw [hsum, hprod]; field_simp [ha₂₂_sq_pos.ne']
        _ = a₂₂ ^ 2 * (x - dm) * (x - dc) := by ring
  set x₀ : ℝ := -a₁₁ / a₂₂
  have hx₀_pos : 0 < x₀ := div_pos (neg_pos.mpr ha₁₁) ha₂₂
  have hx₀_neg : a₂₂ ^ 2 * (x₀ - dm) * (x₀ - dc) < 0 := by
    rw [← hpoly x₀]
    have hzero : x₀ * a₂₂ + a₁₁ = 0 := by dsimp [x₀]; field_simp [ha₂₂.ne']; ring
    rw [hzero]; nlinarith
  have hx₀_lt_dc : x₀ < dc := by
    by_contra hge; push Not at hge
    nlinarith [mul_nonneg ha₂₂_sq_pos.le (sub_nonneg.mpr (hdm_lt_dc.le.trans hge)),
      sub_nonneg.mpr hge]
  have hdm_lt_x₀ : dm < x₀ := by
    by_contra hge; push Not at hge
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hge) (sub_nonpos.mpr hx₀_lt_dc.le)]
  have hone_lt_x₀ : 1 < x₀ := by dsimp [x₀]; rw [one_lt_div ha₂₂]; linarith
  change 1 < dc ∧ (0 < du ∧ 0 < du * a₂₂ + a₁₁ ∧ 4 * du * D < (du * a₂₂ + a₁₁) ^ 2 ↔ dc < du)
  refine ⟨hone_lt_x₀.trans hx₀_lt_dc, fun ⟨_, hlin, hdisc⟩ ↦ ?_, fun hgt ↦ ?_⟩
  · have hx₀_lt_du : x₀ < du := by dsimp [x₀]; rw [div_lt_iff₀ ha₂₂]; linarith
    have hpos : 0 < a₂₂ ^ 2 * (du - dm) * (du - dc) := by rw [← hpoly du]; exact sub_pos.mpr hdisc
    by_contra hle; push Not at hle
    nlinarith [mul_pos ha₂₂_sq_pos (sub_pos.mpr (hdm_lt_x₀.trans hx₀_lt_du))]
  · have hx₀_lt_du : x₀ < du := hx₀_lt_dc.trans hgt
    have hlin : 0 < du * a₂₂ + a₁₁ := by
      have := (div_lt_iff₀ ha₂₂).mp hx₀_lt_du; linarith
    have hpos : 0 < a₂₂ ^ 2 * (du - dm) * (du - dc) :=
      mul_pos (mul_pos ha₂₂_sq_pos (sub_pos.mpr (hdm_lt_dc.trans hgt))) (sub_pos.mpr hgt)
    rw [← hpoly du] at hpos
    exact ⟨((hone_lt_x₀.trans hx₀_lt_dc).trans hgt).trans' zero_lt_one, hlin, sub_pos.mp hpos⟩

private lemma waterPlant_upper_entry_signs {α β : ℝ}
    (hβ : 0 < β) (hα : 2 * β < α) (hstab : β < 1 + (waterPlantEqUpper α β).2 ^ 2) :
    let u₁ := (waterPlantEqUpper α β).1
    let v₁ := (waterPlantEqUpper α β).2
    let a₁₁ := -1 - v₁ ^ 2
    let a₁₂ := -2 * u₁ * v₁
    let a₂₁ := v₁ ^ 2
    let a₂₂ := 2 * u₁ * v₁ - β
    a₁₁ < 0 ∧ 0 < a₂₂ ∧ a₁₁ + a₂₂ < 0 ∧
    0 < a₁₁ * a₂₂ - a₁₂ * a₂₁ ∧ a₁₂ * a₂₁ < 0 := by
  intro u₁ v₁ a₁₁ a₁₂ a₂₁ a₂₂
  have huv := waterPlantEqUpper_mul hβ hα.le
  have hv1_gt : 1 < v₁ := (waterPlantEqUpper_bounds hβ hα).2.2
  have hv1_sq : 1 < v₁ ^ 2 := by nlinarith
  have ha₂₂_eq : a₂₂ = β := by dsimp [a₂₂]; linear_combination 2 * huv
  have hdet_eq : a₁₁ * a₂₂ - a₁₂ * a₂₁ = β * (v₁ ^ 2 - 1) := by
    dsimp [a₁₁, a₁₂, a₂₁, a₂₂]; linear_combination -2 * huv
  have ha₁₂_eq : a₁₂ = -2 * β := by dsimp [a₁₂]; linear_combination -2 * huv
  refine ⟨by dsimp [a₁₁]; linarith, ha₂₂_eq ▸ hβ, by dsimp [a₁₁]; linarith,
    hdet_eq ▸ mul_pos hβ (sub_pos.mpr hv1_sq), ?_⟩
  rw [ha₁₂_eq]; dsimp [a₂₁]; nlinarith

/-- The critical water diffusion threshold `d_u^c` at the temporally stable upper vegetated
equilibrium `(u₁, v₁)` satisfies `1 < d_u^c` whenever `0 < β`, `2 * β < α`, and
`β < 1 + v₁ ^ 2`. -/
theorem one_lt_criticalWaterDiffusion_waterPlant {α β : ℝ}
    (hβ : 0 < β) (hα : 2 * β < α) (hstab : β < 1 + (waterPlantEqUpper α β).2 ^ 2) :
    1 < criticalWaterDiffusion
      (-1 - (waterPlantEqUpper α β).2 ^ 2)
      (-2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2)
      ((waterPlantEqUpper α β).2 ^ 2)
      (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) := by
  obtain ⟨ha₁₁, ha₂₂, htr, hdet, hoff⟩ := waterPlant_upper_entry_signs hβ hα hstab
  exact (turing_quad_threshold_iff ha₁₁ ha₂₂ htr hdet hoff (du := 1)).1

/-- Counterexample showing that the `-` branch of the `±` formula for `d_u^c` is not a Turing
threshold: at the temporally stable equilibrium `(u₁, v₁) = (0.5, 2)` for `(α, β) = (2.5, 1)`,
choosing `du = 5` satisfies `d_u^- = 11 - √96 < 5`, yet `C(k²) = 5 k⁴ + 3 > 0` for all `k² ≥ 0`. -/
theorem criticalWaterDiffusion_minus_branch_counterexample :
    ∃ α β du : ℝ,
      0 < β ∧ 2 * β < α ∧ β < 1 + (waterPlantEqUpper α β).2 ^ 2 ∧ 0 < du ∧
      let u₁ := (waterPlantEqUpper α β).1
      let v₁ := (waterPlantEqUpper α β).2
      let a₁₁ := -1 - v₁ ^ 2
      let a₁₂ := -2 * u₁ * v₁
      let a₂₁ := v₁ ^ 2
      let a₂₂ := 2 * u₁ * v₁ - β
      let duMinus :=
        ((a₁₁ * a₂₂ - 2 * a₁₂ * a₂₁) -
          Real.sqrt ((a₁₁ * a₂₂ - 2 * a₁₂ * a₂₁) ^ 2 - a₁₁ ^ 2 * a₂₂ ^ 2)) / a₂₂ ^ 2
      duMinus < du ∧
      ∀ kSq : ℝ, 0 ≤ kSq → 0 < waterPlantDispC a₁₁ a₁₂ a₂₁ a₂₂ du kSq := by
  refine ⟨5 / 2, 1, 5, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · have hsqrt : Real.sqrt ((5 / 2 : ℝ) ^ 2 - 4 * 1 ^ 2) = 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
    rw [waterPlantEqUpper_def]; dsimp only; rw [hsqrt]; norm_num
  · have hsqrt : Real.sqrt ((5 / 2 : ℝ) ^ 2 - 4 * 1 ^ 2) = 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
    have hu₁ : (waterPlantEqUpper (5 / 2) 1).1 = 1 / 2 := by
      rw [waterPlantEqUpper_def]; dsimp only; rw [hsqrt]; norm_num
    have hv₁ : (waterPlantEqUpper (5 / 2) 1).2 = 2 := by
      rw [waterPlantEqUpper_def]; dsimp only; rw [hsqrt]; norm_num
    dsimp only
    rw [hu₁, hv₁]
    constructor
    · have h96 : (6 : ℝ) < Real.sqrt (((-1 - (2 : ℝ) ^ 2) * (2 * (1 / 2) * 2 - 1) -
          2 * (-2 * (1 / 2) * 2) * 2 ^ 2) ^ 2 -
          (-1 - (2 : ℝ) ^ 2) ^ 2 * (2 * (1 / 2) * 2 - 1) ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hnum : (-1 - (2 : ℝ) ^ 2) * (2 * (1 / 2) * 2 - 1) -
          2 * (-2 * (1 / 2) * 2) * 2 ^ 2 = 11 := by norm_num
      have hden : (2 * (1 / 2 : ℝ) * 2 - 1) ^ 2 = 1 := by norm_num
      rw [hden, div_one]; linarith
    · intro kSq hkSq
      rw [waterPlantDispC_def]
      have hpos : 0 ≤ 5 * kSq ^ 2 := by positivity
      linarith

/-- Exact Turing diffusion-driven instability threshold (`TauCeti.PDE.IsTuringUnstable`) at
`(u₁, v₁)`: for `0 < β`, `2 * β < α`, and `β < 1 + v₁ ^ 2`, the swapped water-plant Jacobian is
Turing unstable if and only if `criticalWaterDiffusion ... < du`. -/
theorem isTuringUnstable_waterPlantSwappedJacobian_iff {α β du : ℝ}
    (hβ : 0 < β) (hα : 2 * β < α) (hstab : β < 1 + (waterPlantEqUpper α β).2 ^ 2) :
    TauCeti.PDE.IsTuringUnstable
        (waterPlantSwappedJacobian β (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2) du ↔
      criticalWaterDiffusion
        (-1 - (waterPlantEqUpper α β).2 ^ 2)
        (-2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2)
        ((waterPlantEqUpper α β).2 ^ 2)
        (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) < du := by
  obtain ⟨ha₁₁, ha₂₂, htr, hdet, hoff⟩ := waterPlant_upper_entry_signs hβ hα hstab
  have hst := (isHurwitzStable_waterPlantJacobian_upper_iff hβ hα).mpr hstab
  rw [Matrix.isHurwitzStable_fin_two_iff, ← waterPlantSwappedJacobian_trace,
    ← waterPlantSwappedJacobian_det] at hst
  rw [TauCeti.PDE.isTuringUnstable_iff]
  have hM00 :
      (waterPlantSwappedJacobian β (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2) 0 0 =
        2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β := rfl
  have hM11 :
      (waterPlantSwappedJacobian β (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2) 1 1 =
        -1 - (waterPlantEqUpper α β).2 ^ 2 := rfl
  have hMdet :
      (waterPlantSwappedJacobian β (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2).det =
        (-1 - (waterPlantEqUpper α β).2 ^ 2) *
          (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) -
        (-2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2) *
          ((waterPlantEqUpper α β).2 ^ 2) := by
    rw [waterPlantSwappedJacobian_det, waterPlantJacobian_det]; ring
  rw [hM00, hM11, hMdet]; rw [hMdet] at hst
  obtain ⟨_, heq⟩ := turing_quad_threshold_iff ha₁₁ ha₂₂ htr hdet hoff (du := du)
  exact ⟨fun ⟨hdu, _, _, hlin, hdisc⟩ ↦ heq.mp ⟨hdu, hlin, hdisc⟩,
    fun hgt ↦ let ⟨hdu, hlin, hdisc⟩ := heq.mpr hgt; ⟨hdu, hst.1, hst.2, hlin, hdisc⟩⟩

/-- Above the critical water diffusivity `d_u > d_u^c`, the linearized planar reaction-diffusion
system on `EuclideanSpace ℝ (Fin 2)` admits exponentially growing classical cosine modes. -/
theorem exists_growing_cos_mode_waterPlant_of_gt_critical {α β du : ℝ}
    (hβ : 0 < β) (hα : 2 * β < α) (hstab : β < 1 + (waterPlantEqUpper α β).2 ^ 2)
    (hdu : criticalWaterDiffusion
      (-1 - (waterPlantEqUpper α β).2 ^ 2)
      (-2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2)
      ((waterPlantEqUpper α β).2 ^ 2)
      (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) < du) :
    ∃ Ψ₁ Ψ₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ,
      TauCeti.PDE.IsLinearizedComplexRDSol
        (waterPlantSwappedJacobian β (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2)
        du Set.univ Ψ₁ Ψ₂ ∧
      Filter.Tendsto (fun t ↦ ‖(Ψ₁ t 0, Ψ₂ t 0)‖) Filter.atTop Filter.atTop :=
  ((isTuringUnstable_waterPlantSwappedJacobian_iff hβ hα hstab).mpr
    hdu).exists_isLinearizedComplexRDSol_tendsto_atTop

/-- When groundwater diffusion vanishes (`du = 0`), the dispersion constant term `C(k²)` at
`(u₁, v₁)` is strictly positive for all `0 ≤ kSq`. -/
theorem waterPlantDispC_zero_diffusion_pos {α β kSq : ℝ}
    (hβ : 0 < β) (hα : 2 * β < α) (hkSq : 0 ≤ kSq) :
    0 < waterPlantDispC
      (-1 - (waterPlantEqUpper α β).2 ^ 2)
      (-2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2)
      ((waterPlantEqUpper α β).2 ^ 2)
      (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) 0 kSq := by
  have huv := waterPlantEqUpper_mul hβ hα.le
  have hv1_gt : 1 < (waterPlantEqUpper α β).2 := (waterPlantEqUpper_bounds hβ hα).2.2
  have hv1_sq : 1 < (waterPlantEqUpper α β).2 ^ 2 := by nlinarith
  rw [waterPlantDispC_def]
  have hrew : 0 * kSq ^ 2 -
      (0 * (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) +
        (-1 - (waterPlantEqUpper α β).2 ^ 2)) * kSq +
      ((-1 - (waterPlantEqUpper α β).2 ^ 2) *
        (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) -
        (-2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2) *
          (waterPlantEqUpper α β).2 ^ 2) =
      (1 + (waterPlantEqUpper α β).2 ^ 2) * kSq +
        β * ((waterPlantEqUpper α β).2 ^ 2 - 1) := by
    linear_combination -2 * huv
  rw [hrew]
  have h1 : 0 ≤ (1 + (waterPlantEqUpper α β).2 ^ 2) * kSq := by positivity
  have h2 : 0 < β * ((waterPlantEqUpper α β).2 ^ 2 - 1) := mul_pos hβ (sub_pos.mpr hv1_sq)
  linarith

/-- In the absence of groundwater diffusion (`du = 0`), no Turing diffusion-driven instability
occurs at `(u₁, v₁)`. -/
theorem not_isTuringUnstable_waterPlant_zero_diffusion (α β : ℝ) :
    ¬ TauCeti.PDE.IsTuringUnstable
      (waterPlantSwappedJacobian β (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2) 0 :=
  fun hT ↦ lt_irrefl 0 (TauCeti.PDE.isTuringUnstable_iff.mp hT).1

/-- On flat ground (`a_x = a_y = 0`) with `kSq = l ^ 2 + m ^ 2`, the determinant of
`waterPlantAdvDispMatrix β du 0 0 u v l m - lam • 1` vanishes if and only if `lam` equals one of
the two dispersion roots `λ₊(k²)` or `λ₋(k²)`. -/
theorem det_waterPlantAdvDispMatrix_flat_eq_zero_iff (β du u v l m kSq : ℝ)
    (hk : kSq = l ^ 2 + m ^ 2) (lam : ℂ) :
    (waterPlantAdvDispMatrix β du 0 0 u v l m - lam • 1).det = 0 ↔
      lam = waterPlantDispRootPlus (-1 - v ^ 2) (-2 * u * v) (v ^ 2) (2 * u * v - β) du kSq ∨
      lam = waterPlantDispRootMinus (-1 - v ^ 2) (-2 * u * v) (v ^ 2) (2 * u * v - β) du kSq := by
  rw [det_waterPlantAdvDispMatrix_flat_eq β du u v l m kSq hk lam,
    waterPlantDispRootPlus_def, waterPlantDispRootMinus_def]
  set b : ℝ := waterPlantDispB (-1 - v ^ 2) (2 * u * v - β) du kSq
  set c : ℝ := waterPlantDispC (-1 - v ^ 2) (-2 * u * v) (v ^ 2) (2 * u * v - β) du kSq
  set s : ℂ := TauCeti.PDE.csqrtReal (b ^ 2 - 4 * c)
  have hs : s ^ 2 = ((b ^ 2 - 4 * c : ℝ) : ℂ) := TauCeti.PDE.csqrtReal_sq (b ^ 2 - 4 * c)
  have hfac :
      lam ^ 2 - (b : ℂ) * lam + (c : ℂ) =
        (lam - ((b : ℂ) + s) / 2) * (lam - ((b : ℂ) - s) / 2) := by
    have hsq : s ^ 2 = (b : ℂ) ^ 2 - 4 * (c : ℂ) := by simpa [Complex.ofReal_sub] using hs
    linear_combination hsq / 4
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- On flat ground (`a_x = a_y = 0`) without groundwater diffusion (`du = 0`), every Fourier
perturbation around the temporally stable equilibrium `(u₁, v₁)` has strictly negative growth
rate `lam.re < 0`. -/
theorem waterPlantAdvDispMatrix_flat_zero_du_re_neg {α β : ℝ}
    (hβ : 0 < β) (hα : 2 * β < α) (hstab : β < 1 + (waterPlantEqUpper α β).2 ^ 2)
    (l m : ℝ) (lam : ℂ)
    (hdet : (waterPlantAdvDispMatrix β 0 0 0
      (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2 l m - lam • 1).det = 0) :
    lam.re < 0 := by
  obtain ⟨_, _, htr, _, _⟩ := waterPlant_upper_entry_signs hβ hα hstab
  set kSq : ℝ := l ^ 2 + m ^ 2
  have hkSq : 0 ≤ kSq := by positivity
  rw [det_waterPlantAdvDispMatrix_flat_eq β 0 _ _ l m kSq rfl lam] at hdet
  set b : ℝ := waterPlantDispB (-1 - (waterPlantEqUpper α β).2 ^ 2)
    (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) 0 kSq
  set c : ℝ := waterPlantDispC (-1 - (waterPlantEqUpper α β).2 ^ 2)
    (-2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2)
    ((waterPlantEqUpper α β).2 ^ 2)
    (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) 0 kSq
  have hb_neg : b < 0 := by
    dsimp only [b]; rw [waterPlantDispB_def]; linarith
  have hc_pos : 0 < c := waterPlantDispC_zero_diffusion_pos hβ hα hkSq
  have hquad : lam ^ 2 + ((-b : ℝ) : ℂ) * lam + (c : ℂ) = 0 := by
    rw [Complex.ofReal_neg]; linear_combination hdet
  exact (ODE.forall_re_neg_of_quadratic_iff (-b) c).mpr ⟨neg_pos.mpr hb_neg, hc_pos⟩ lam hquad

/-- Whenever the Jacobian determinant `a₁₁ a₂₂ - a₁₂ a₂₁` is strictly positive and `0 ≤ du`, the
dispersion constant term `C(k²)` is strictly positive for all sufficiently small `k² ≥ 0`. -/
theorem waterPlantDispC_pos_of_small {a₁₁ a₁₂ a₂₁ a₂₂ du : ℝ}
    (hdet : 0 < a₁₁ * a₂₂ - a₁₂ * a₂₁) (hdu : 0 ≤ du) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ kSq : ℝ, 0 ≤ kSq → kSq < δ →
      0 < waterPlantDispC a₁₁ a₁₂ a₂₁ a₂₂ du kSq := by
  set D : ℝ := a₁₁ * a₂₂ - a₁₂ * a₂₁
  set M : ℝ := |du * a₂₂ + a₁₁| + 1
  have hM : 0 < M := by positivity
  refine ⟨D / M, div_pos hdet hM, fun kSq hkSq hlt ↦ ?_⟩
  rw [waterPlantDispC_def]
  have h1 : 0 ≤ du * kSq ^ 2 := by positivity
  have h2 : (du * a₂₂ + a₁₁) * kSq ≤ M * kSq := by
    have hle : du * a₂₂ + a₁₁ ≤ M := (le_abs_self _).trans (by linarith)
    exact mul_le_mul_of_nonneg_right hle hkSq
  have h3 : M * kSq < D := by
    have := (lt_div_iff₀ hM).mp hlt
    linarith
  linarith

/-- At the temporally stable upper vegetated equilibrium `(u₁, v₁)` (`0 < β`, `2 * β < α`,
`β < 1 + v₁ ^ 2`), for positive water diffusivity `0 < du`, the flat-ground dispersion constant
term `C(k²)` attains strictly negative values at some positive squared wavenumber `k² > 0` if and
only if `du > d_u^c`. -/
theorem exists_waterPlantDispC_neg_iff {α β du : ℝ}
    (hβ : 0 < β) (hα : 2 * β < α) (hstab : β < 1 + (waterPlantEqUpper α β).2 ^ 2) (hdu : 0 < du) :
    (∃ kSq : ℝ, 0 < kSq ∧
        waterPlantDispC
          (-1 - (waterPlantEqUpper α β).2 ^ 2)
          (-2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2)
          ((waterPlantEqUpper α β).2 ^ 2)
          (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) du kSq < 0) ↔
      criticalWaterDiffusion
        (-1 - (waterPlantEqUpper α β).2 ^ 2)
        (-2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2)
        ((waterPlantEqUpper α β).2 ^ 2)
        (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) < du := by
  obtain ⟨ha₁₁, ha₂₂, htr, hdet, hoff⟩ := waterPlant_upper_entry_signs hβ hα hstab
  set a₁₁ : ℝ := -1 - (waterPlantEqUpper α β).2 ^ 2
  set a₁₂ : ℝ := -2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2
  set a₂₁ : ℝ := (waterPlantEqUpper α β).2 ^ 2
  set a₂₂ : ℝ := 2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β
  set D : ℝ := a₁₁ * a₂₂ - a₁₂ * a₂₁
  obtain ⟨_, hthresh⟩ := turing_quad_threshold_iff ha₁₁ ha₂₂ htr hdet hoff (du := du)
  rw [← hthresh]
  constructor
  · rintro ⟨kSq, hkSq, hC⟩
    rw [waterPlantDispC_def] at hC
    have hlin : 0 < du * a₂₂ + a₁₁ := by
      by_contra hle; push Not at hle
      have h1 : 0 ≤ du * kSq ^ 2 := by positivity
      have h2 : (du * a₂₂ + a₁₁) * kSq ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hkSq.le
      linarith
    have hdisc : 4 * du * D < (du * a₂₂ + a₁₁) ^ 2 := by
      have hsq : 0 ≤ (2 * du * kSq - (du * a₂₂ + a₁₁)) ^ 2 := sq_nonneg _
      have hid : 4 * du * (du * kSq ^ 2 - (du * a₂₂ + a₁₁) * kSq + D) =
          (2 * du * kSq - (du * a₂₂ + a₁₁)) ^ 2 - ((du * a₂₂ + a₁₁) ^ 2 - 4 * du * D) := by ring
      nlinarith
    exact ⟨hdu, hlin, hdisc⟩
  · rintro ⟨_, hlin, hdisc⟩
    refine ⟨(du * a₂₂ + a₁₁) / (2 * du), div_pos hlin (by linarith), ?_⟩
    rw [waterPlantDispC_def]
    have hval : du * ((du * a₂₂ + a₁₁) / (2 * du)) ^ 2 -
        (du * a₂₂ + a₁₁) * ((du * a₂₂ + a₁₁) / (2 * du)) + D =
        (4 * du * D - (du * a₂₂ + a₁₁) ^ 2) / (4 * du) := by
      field_simp [hdu.ne']; ring
    rw [hval]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- Irrespective of the downhill water flow `(ax, ay)`, whenever groundwater diffusivity exceeds
`d_u^c` at the temporally stable equilibrium `(u₁, v₁)`, there exists a transverse wavevector
`(l, m)` orthogonal to `(ax, ay)` with a strictly positive real dispersion eigenvalue. -/
theorem exists_pos_root_waterPlantAdvDispMatrix_of_gt_critical {α β du : ℝ}
    (hβ : 0 < β) (hα : 2 * β < α) (hstab : β < 1 + (waterPlantEqUpper α β).2 ^ 2)
    (hdu : criticalWaterDiffusion
      (-1 - (waterPlantEqUpper α β).2 ^ 2)
      (-2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2)
      ((waterPlantEqUpper α β).2 ^ 2)
      (2 * (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 - β) < du)
    (ax ay : ℝ) :
    ∃ l m r : ℝ, 0 < r ∧
      (waterPlantAdvDispMatrix β du ax ay
        (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2 l m - (r : ℂ) • 1).det = 0 := by
  have hdu_pos : 0 < du :=
    zero_lt_one.trans ((one_lt_criticalWaterDiffusion_waterPlant hβ hα hstab).trans hdu)
  obtain ⟨kSq, hkSq, hC⟩ :=
    (exists_waterPlantDispC_neg_iff hβ hα hstab hdu_pos).mpr hdu
  obtain ⟨l, m, hlm_sq, hlm_orth⟩ : ∃ l m : ℝ, l ^ 2 + m ^ 2 = kSq ∧ l * ax + m * ay = 0 := by
    by_cases hflow : ax ^ 2 + ay ^ 2 = 0
    · have hax : ax = 0 := by nlinarith [sq_nonneg ax, sq_nonneg ay]
      have hay : ay = 0 := by nlinarith [sq_nonneg ax, sq_nonneg ay]
      exact ⟨Real.sqrt kSq, 0, by rw [Real.sq_sqrt hkSq.le]; ring, by rw [hax, hay]; ring⟩
    · have hflow_pos : 0 < ax ^ 2 + ay ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hflow)
      set s : ℝ := Real.sqrt (kSq / (ax ^ 2 + ay ^ 2))
      refine ⟨-ay * s, ax * s, ?_, by ring⟩
      have hs_sq : s ^ 2 = kSq / (ax ^ 2 + ay ^ 2) :=
        Real.sq_sqrt (div_nonneg hkSq.le hflow_pos.le)
      calc (-ay * s) ^ 2 + (ax * s) ^ 2 = (ax ^ 2 + ay ^ 2) * s ^ 2 := by ring
        _ = kSq := by rw [hs_sq]; field_simp [hflow_pos.ne']
  set u₁ : ℝ := (waterPlantEqUpper α β).1
  set v₁ : ℝ := (waterPlantEqUpper α β).2
  set b : ℝ := waterPlantDispB (-1 - v₁ ^ 2) (2 * u₁ * v₁ - β) du kSq
  set c : ℝ := waterPlantDispC (-1 - v₁ ^ 2) (-2 * u₁ * v₁) (v₁ ^ 2) (2 * u₁ * v₁ - β) du kSq
  have hdisc_pos : 0 < b ^ 2 - 4 * c := by nlinarith [sq_nonneg b]
  set r : ℝ := (b + Real.sqrt (b ^ 2 - 4 * c)) / 2
  have hsqrt_sq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc_pos.le
  have hr_pos : 0 < r := by
    have hlt : |b| < Real.sqrt (b ^ 2 - 4 * c) := by
      have : b ^ 2 < b ^ 2 - 4 * c := by linarith
      calc |b| = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
        _ < Real.sqrt (b ^ 2 - 4 * c) := Real.sqrt_lt_sqrt (sq_nonneg b) this
    have := neg_le_abs b
    dsimp only [r]; linarith
  refine ⟨l, m, r, hr_pos, ?_⟩
  have hmat : waterPlantAdvDispMatrix β du ax ay u₁ v₁ l m =
      waterPlantAdvDispMatrix β du 0 0 u₁ v₁ l m := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [waterPlantAdvDispMatrix_apply, hlm_orth]
  rw [hmat, det_waterPlantAdvDispMatrix_flat_eq β du u₁ v₁ l m kSq hlm_sq.symm (r : ℂ)]
  have hreal : r ^ 2 - b * r + c = 0 := by
    dsimp only [r]; linear_combination hsqrt_sq / 4
  have hcast :
      (r : ℂ) ^ 2 - (b : ℂ) * (r : ℂ) + (c : ℂ) = ((r ^ 2 - b * r + c : ℝ) : ℂ) := by
    push_cast; ring
  change (r : ℂ) ^ 2 - (b : ℂ) * (r : ℂ) + (c : ℂ) = 0
  rw [hcast, hreal, Complex.ofReal_zero]

private lemma complex_quad_re_neg_of_rh {p q r s : ℝ} {z : ℂ}
    (hp : 0 < p) (hr : 0 < r) (hrh : 0 < p ^ 2 * r + p * q * s - s ^ 2)
    (hroot : z ^ 2 + ((p : ℂ) - Complex.I * (q : ℂ)) * z + ((r : ℂ) - Complex.I * (s : ℂ)) = 0) :
    z.re < 0 := by
  have hre_eq : z.re ^ 2 - z.im ^ 2 + p * z.re + q * z.im + r = 0 := by
    have := congrArg Complex.re hroot
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      sq] at this
    linarith
  have him_eq : (2 * z.re + p) * z.im = q * z.re + s := by
    have := congrArg Complex.im hroot
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im,
      sq] at this
    linarith
  by_contra hge; push Not at hge
  have h2xp : 0 < 2 * z.re + p := by linarith
  have hcomb :
      4 * z.re ^ 4 + 8 * p * z.re ^ 3 + (5 * p ^ 2 + 4 * r + q ^ 2) * z.re ^ 2 +
        (p ^ 3 + 4 * p * r + p * q ^ 2) * z.re + (p ^ 2 * r + p * q * s - s ^ 2) = 0 := by
    have hmul : (2 * z.re + p) ^ 2 * (z.re ^ 2 - z.im ^ 2 + p * z.re + q * z.im + r) = 0 := by
      rw [hre_eq, mul_zero]
    have hsub : (2 * z.re + p) * z.im - (q * z.re + s) = 0 := sub_eq_zero.mpr him_eq
    linear_combination hmul + ((2 * z.re + p) * z.im + (q * z.re + s) - q * (2 * z.re + p)) * hsub
  have h1 : 0 ≤ 4 * z.re ^ 4 := by positivity
  have h2 : 0 ≤ 8 * p * z.re ^ 3 := by positivity
  have h3 : 0 ≤ (5 * p ^ 2 + 4 * r + q ^ 2) * z.re ^ 2 := by positivity
  have h4 : 0 ≤ (p ^ 3 + 4 * p * r + p * q ^ 2) * z.re := by positivity
  linarith

private lemma exists_complex_quad_re_pos_of_rh_neg {p q r s : ℝ}
    (hp : 0 < p) (hrh : p ^ 2 * r + p * q * s - s ^ 2 < 0) :
    ∃ z : ℂ, 0 < z.re ∧
      z ^ 2 + ((p : ℂ) - Complex.I * (q : ℂ)) * z + ((r : ℂ) - Complex.I * (s : ℂ)) = 0 := by
  let f : ℝ → ℝ := fun x ↦
    4 * x ^ 4 + 8 * p * x ^ 3 + (5 * p ^ 2 + 4 * r + q ^ 2) * x ^ 2 +
      (p ^ 3 + 4 * p * r + p * q ^ 2) * x + (p ^ 2 * r + p * q * s - s ^ 2)
  have hf_cont : Continuous f := by
    unfold f; fun_prop
  have hf0 : f 0 < 0 := by simp only [f]; linarith
  set c2 : ℝ := 5 * p ^ 2 + 4 * r + q ^ 2
  set c1 : ℝ := p ^ 3 + 4 * p * r + p * q ^ 2
  set c0 : ℝ := p ^ 2 * r + p * q * s - s ^ 2
  set B : ℝ := 1 + |c2| + |c1| + |c0|
  have hB1 : 1 ≤ B := by
    dsimp [B]
    linarith [abs_nonneg c2, abs_nonneg c1, abs_nonneg c0]
  have hB_pos : 0 < B := by linarith
  have hfB : 0 ≤ f B := by
    change 0 ≤ 4 * B ^ 4 + 8 * p * B ^ 3 + c2 * B ^ 2 + c1 * B + c0
    have hB2 : B ≤ B ^ 2 := by nlinarith
    have hB3 : B ^ 2 ≤ B ^ 3 := by nlinarith
    have hB4 : B ^ 3 ≤ B ^ 4 := by nlinarith
    have hc1 : -|c2| * B ^ 2 ≤ c2 * B ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_abs_le c2) (sq_nonneg B)
    have hc2 : -|c1| * B ≤ c1 * B :=
      mul_le_mul_of_nonneg_right (neg_abs_le c1) hB_pos.le
    have hc3 : -|c0| ≤ c0 := neg_abs_le c0
    have hsum : |c2| + |c1| + |c0| ≤ B := by dsimp [B]; linarith
    have hdom : |c2| * B ^ 2 + |c1| * B + |c0| ≤ B ^ 3 := by
      have h1 : |c1| * B ≤ |c1| * B ^ 2 := mul_le_mul_of_nonneg_left hB2 (abs_nonneg c1)
      have h2 : |c0| ≤ |c0| * B ^ 2 := le_mul_of_one_le_right (abs_nonneg c0) (by nlinarith)
      nlinarith
    have h8p : 0 ≤ 8 * p * B ^ 3 := by positivity
    nlinarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 0) (f B) := ⟨hf0.le, hfB⟩
  obtain ⟨x, ⟨hx0, _⟩, hfx⟩ := intermediate_value_Icc hB_pos.le hf_cont.continuousOn h0_mem
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 (fun h ↦ by rw [← h] at hfx; linarith)
  have h2xp : 0 < 2 * x + p := by linarith
  set y : ℝ := (q * x + s) / (2 * x + p)
  refine ⟨⟨x, y⟩, hx_pos, ?_⟩
  have him : (2 * x + p) * y = q * x + s := mul_div_cancel₀ _ h2xp.ne'
  have hre : x ^ 2 - y ^ 2 + p * x + q * y + r = 0 := by
    have hmul : (2 * x + p) ^ 2 * (x ^ 2 - y ^ 2 + p * x + q * y + r) = 0 := by
      have hsub : (2 * x + p) * y - (q * x + s) = 0 := sub_eq_zero.mpr him
      dsimp [f] at hfx
      linear_combination hfx - ((2 * x + p) * y + (q * x + s) - q * (2 * x + p)) * hsub
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 h2xp.ne')
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, sq]
    linarith
  · simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im, sq]
    linarith

private lemma exists_min_advection_ratio {a₁₁ a₂₂ D : ℝ}
    (ha₁₁ : a₁₁ < 0) (ha₂₂ : 0 < a₂₂) (htr : a₁₁ + a₂₂ < 0) (hdet : 0 < D) :
    let g : ℝ → ℝ := fun s ↦
      (-(a₁₁ + a₂₂) + s) ^ 2 * (-a₁₁ * s + D) / ((-a₁₁) * (a₂₂ - s) * s)
    ∃ sStar : ℝ, 0 < sStar ∧ sStar < a₂₂ ∧ 0 < g sStar ∧
      ∀ s : ℝ, 0 < s → s < a₂₂ → g sStar ≤ g s := by
  intro g
  have hneg_a₁₁ : 0 < -a₁₁ := neg_pos.mpr ha₁₁
  have hg_pos : ∀ s : ℝ, 0 < s → s < a₂₂ → 0 < g s := by
    intro s hs0 hs2
    have hp : 0 < -(a₁₁ + a₂₂) + s := by linarith
    have hr : 0 < -a₁₁ * s + D := by
      have : 0 < (-a₁₁) * s := mul_pos hneg_a₁₁ hs0
      linarith
    have hden : 0 < (-a₁₁) * (a₂₂ - s) * s :=
      mul_pos (mul_pos hneg_a₁₁ (sub_pos.mpr hs2)) hs0
    exact div_pos (mul_pos (sq_pos_of_pos hp) hr) hden
  set s₀ : ℝ := a₂₂ / 2
  have hs₀_pos : 0 < s₀ := half_pos ha₂₂
  have hs₀_lt : s₀ < a₂₂ := half_lt_self ha₂₂
  set M₀ : ℝ := g s₀
  have hM₀_pos : 0 < M₀ := hg_pos s₀ hs₀_pos hs₀_lt
  set cMin : ℝ := (a₁₁ + a₂₂) ^ 2 * D
  have hcMin_pos : 0 < cMin := mul_pos (sq_pos_of_neg htr) hdet
  set ε : ℝ := min (a₂₂ / 4) (cMin / (2 * (-a₁₁) * a₂₂ * M₀))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hcMin_pos (by positivity))
  have hε_le_q : ε ≤ a₂₂ / 4 := min_le_left _ _
  have hε_le_b : ε ≤ cMin / (2 * (-a₁₁) * a₂₂ * M₀) := min_le_right _ _
  have hs₀_mem : s₀ ∈ Set.Icc ε (a₂₂ - ε) := by
    dsimp only [s₀]; exact ⟨by linarith, by linarith⟩
  have hg_cont : ContinuousOn g (Set.Icc ε (a₂₂ - ε)) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs ↦ ?_)
    have hs0 : 0 < s := lt_of_lt_of_le hε_pos hs.1
    have hs2 : 0 < a₂₂ - s := by linarith [hs.2]
    exact (mul_pos (mul_pos hneg_a₁₁ hs2) hs0).ne'
  obtain ⟨sStar, hsStar_mem, hsStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨s₀, hs₀_mem⟩ hg_cont
  have hsStar_pos : 0 < sStar := lt_of_lt_of_le hε_pos hsStar_mem.1
  have hsStar_lt : sStar < a₂₂ := by linarith [hsStar_mem.2]
  have hgStar_pos : 0 < g sStar := hg_pos sStar hsStar_pos hsStar_lt
  have hgStar_le_M₀ : g sStar ≤ M₀ := hsStar_min hs₀_mem
  refine ⟨sStar, hsStar_pos, hsStar_lt, hgStar_pos, fun s hs0 hs2 ↦ ?_⟩
  by_cases hmem : s ∈ Set.Icc ε (a₂₂ - ε)
  · exact hsStar_min hmem
  · have hout : s < ε ∨ a₂₂ - ε < s := by
      by_contra h
      push Not at h
      exact hmem ⟨h.1, h.2⟩
    have hprod_lt : (a₂₂ - s) * s < a₂₂ * ε := by
      rcases hout with hlt | hgt
      · calc (a₂₂ - s) * s < a₂₂ * s :=
              mul_lt_mul_of_pos_right (by linarith) hs0
          _ < a₂₂ * ε := mul_lt_mul_of_pos_left hlt ha₂₂
      · calc (a₂₂ - s) * s < ε * s :=
              mul_lt_mul_of_pos_right (by linarith) hs0
          _ < ε * a₂₂ := mul_lt_mul_of_pos_left hs2 hε_pos
          _ = a₂₂ * ε := mul_comm _ _
    have hden_pos : 0 < (-a₁₁) * (a₂₂ - s) * s :=
      mul_pos (mul_pos hneg_a₁₁ (sub_pos.mpr hs2)) hs0
    have hden_lt : (-a₁₁) * (a₂₂ - s) * s < cMin / (2 * M₀) := by
      have h1 : (-a₁₁) * ((a₂₂ - s) * s) < (-a₁₁) * (a₂₂ * ε) :=
        mul_lt_mul_of_pos_left hprod_lt hneg_a₁₁
      have h2 : (-a₁₁) * a₂₂ * ε ≤ cMin / (2 * M₀) := by
        have hmul := mul_le_mul_of_nonneg_left hε_le_b (mul_pos hneg_a₁₁ ha₂₂).le
        have hrew : (-a₁₁) * a₂₂ * (cMin / (2 * (-a₁₁) * a₂₂ * M₀)) = cMin / (2 * M₀) := by
          field_simp [ha₁₁.ne, ha₂₂.ne', hM₀_pos.ne']
        linarith
      linarith
    have hnum_ge : cMin ≤ (-(a₁₁ + a₂₂) + s) ^ 2 * (-a₁₁ * s + D) := by
      have hp_ge : (a₁₁ + a₂₂) ^ 2 ≤ (-(a₁₁ + a₂₂) + s) ^ 2 := by
        have h1 : -(a₁₁ + a₂₂) ≤ -(a₁₁ + a₂₂) + s := by linarith
        have h2 : 0 ≤ -(a₁₁ + a₂₂) := by linarith
        have h3 : (-(a₁₁ + a₂₂)) ^ 2 ≤ (-(a₁₁ + a₂₂) + s) ^ 2 := by
          simpa only [sq] using mul_self_le_mul_self h2 h1
        linarith
      have hr_ge : D ≤ -a₁₁ * s + D := by
        have : 0 ≤ (-a₁₁) * s := (mul_pos hneg_a₁₁ hs0).le
        linarith
      exact mul_le_mul hp_ge hr_ge hdet.le (sq_nonneg _)
    have hM₀_lt : M₀ < g s := by
      dsimp only [g]
      rw [lt_div_iff₀ hden_pos]
      have hmul : M₀ * ((-a₁₁) * (a₂₂ - s) * s) < M₀ * (cMin / (2 * M₀)) :=
        mul_lt_mul_of_pos_left hden_lt hM₀_pos
      have hhalf : M₀ * (cMin / (2 * M₀)) = cMin / 2 := by
        field_simp [hM₀_pos.ne']
      linarith
    linarith

/-- Without groundwater diffusion (`d_u = 0`) and transverse flow (`a_y = 0`), the temporally
stable upper vegetated equilibrium `(u₁, v₁)` (`0 < β`, `2 * β < α`, `β < 1 + v₁ ^ 2`) admits a
single critical downhill water-flow threshold `ac > 0` below which every Fourier perturbation has
strictly negative growth rate `lam.re < 0` and above which there exists an unstable longitudinal
mode with `0 < lam.re`. -/
theorem waterPlantAdvDispMatrix_zero_du_advection_threshold {α β : ℝ}
    (hβ : 0 < β) (hα : 2 * β < α) (hstab : β < 1 + (waterPlantEqUpper α β).2 ^ 2) :
    ∃ ac : ℝ, 0 < ac ∧
      (∀ ax l m : ℝ, |ax| < ac → ∀ lam : ℂ,
        (waterPlantAdvDispMatrix β 0 ax 0 (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2 l m -
          lam • 1).det = 0 → lam.re < 0) ∧
      (∀ ax : ℝ, ac < |ax| → ∃ l : ℝ, ∃ lam : ℂ,
        (waterPlantAdvDispMatrix β 0 ax 0 (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2 l 0 -
          lam • 1).det = 0 ∧ 0 < lam.re) := by
  set u₁ : ℝ := (waterPlantEqUpper α β).1
  set v₁ : ℝ := (waterPlantEqUpper α β).2
  set a₁₁ : ℝ := -1 - v₁ ^ 2
  set a₁₂ : ℝ := -2 * u₁ * v₁
  set a₂₁ : ℝ := v₁ ^ 2
  set a₂₂ : ℝ := 2 * u₁ * v₁ - β
  obtain ⟨ha₁₁, ha₂₂, htr, hdet, _⟩ := waterPlant_upper_entry_signs hβ hα hstab
  set D : ℝ := a₁₁ * a₂₂ - a₁₂ * a₂₁
  have hneg_a₁₁ : 0 < -a₁₁ := neg_pos.mpr ha₁₁
  have hdet_poly (ax l m : ℝ) (lam : ℂ) :
      (waterPlantAdvDispMatrix β 0 ax 0 u₁ v₁ l m - lam • 1).det =
        lam ^ 2 +
          (((-(a₁₁ + a₂₂) + (l ^ 2 + m ^ 2) : ℝ) : ℂ) - Complex.I * ((l * ax : ℝ) : ℂ)) * lam +
          (((-a₁₁ * (l ^ 2 + m ^ 2) + D : ℝ) : ℂ) -
            Complex.I * ((l * ax * (l ^ 2 + m ^ 2 - a₂₂) : ℝ) : ℂ)) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero, smul_eq_mul, mul_one, mul_zero, sub_zero]
    change (((-1 - v₁ ^ 2 - 0 * (l ^ 2 + m ^ 2) : ℝ) : ℂ) +
        Complex.I * ((l * ax + m * 0 : ℝ) : ℂ) - lam) *
        ((2 * u₁ * v₁ - β - (l ^ 2 + m ^ 2) : ℝ) - lam) -
      ((-2 * u₁ * v₁ : ℝ) : ℂ) * ((v₁ ^ 2 : ℝ) : ℂ) = _
    dsimp only [D, a₁₁, a₁₂, a₂₁, a₂₂]
    push_cast; ring
  have hrh_id (ax l m : ℝ) :
      let kSq := l ^ 2 + m ^ 2
      let p := -(a₁₁ + a₂₂) + kSq
      let q := l * ax
      let r := -a₁₁ * kSq + D
      let s := l * ax * (kSq - a₂₂)
      p ^ 2 * r + p * q * s - s ^ 2 =
        p ^ 2 * r + (-a₁₁) * (kSq - a₂₂) * l ^ 2 * ax ^ 2 := by
    dsimp only; ring
  let g : ℝ → ℝ := fun s ↦
    (-(a₁₁ + a₂₂) + s) ^ 2 * (-a₁₁ * s + D) / ((-a₁₁) * (a₂₂ - s) * s)
  obtain ⟨sStar, hsStar_pos, hsStar_lt, hgStar_pos, hgStar_global⟩ :=
    exists_min_advection_ratio ha₁₁ ha₂₂ htr hdet
  refine ⟨Real.sqrt (g sStar), Real.sqrt_pos.mpr hgStar_pos, ?_, ?_⟩
  · intro ax l m hax lam hlam
    rw [hdet_poly] at hlam
    set kSq : ℝ := l ^ 2 + m ^ 2
    have hkSq_nn : 0 ≤ kSq := by positivity
    have hp : 0 < -(a₁₁ + a₂₂) + kSq := by linarith
    have hr : 0 < -a₁₁ * kSq + D := by
      have : 0 ≤ (-a₁₁) * kSq := mul_nonneg hneg_a₁₁.le hkSq_nn
      linarith
    apply complex_quad_re_neg_of_rh hp hr _ hlam
    rw [hrh_id]
    by_cases hk : a₂₂ ≤ kSq
    · have h1 : 0 < (-(a₁₁ + a₂₂) + kSq) ^ 2 * (-a₁₁ * kSq + D) :=
        mul_pos (sq_pos_of_pos hp) hr
      have h2 : 0 ≤ (-a₁₁) * (kSq - a₂₂) * l ^ 2 * ax ^ 2 := by
        have : 0 ≤ kSq - a₂₂ := sub_nonneg.mpr hk
        positivity
      linarith
    · push Not at hk
      by_cases hl : l = 0
      · rw [hl]; ring_nf
        have h1 : 0 < (-(a₁₁ + a₂₂) + m ^ 2) ^ 2 * (-a₁₁ * m ^ 2 + D) := by
          have hp' : 0 < -(a₁₁ + a₂₂) + m ^ 2 := by linarith [sq_nonneg m]
          have hr' : 0 < -a₁₁ * m ^ 2 + D := by
            have : 0 ≤ (-a₁₁) * m ^ 2 := mul_nonneg hneg_a₁₁.le (sq_nonneg m)
            linarith
          exact mul_pos (sq_pos_of_pos hp') hr'
        linarith
      · have hkSq_pos : 0 < kSq := by
          have : 0 < l ^ 2 := sq_pos_of_ne_zero hl
          dsimp only [kSq]; linarith [sq_nonneg m]
        have hax_sq : ax ^ 2 < g sStar := by
          have h1 : |ax| ^ 2 < Real.sqrt (g sStar) ^ 2 :=
            sq_lt_sq' (by linarith [abs_nonneg ax, Real.sqrt_nonneg (g sStar)]) hax
          rwa [sq_abs, Real.sq_sqrt hgStar_pos.le] at h1
        have hax_lt_g : ax ^ 2 < g kSq := lt_of_lt_of_le hax_sq (hgStar_global kSq hkSq_pos hk)
        have hden_pos : 0 < (-a₁₁) * (a₂₂ - kSq) * kSq :=
          mul_pos (mul_pos hneg_a₁₁ (sub_pos.mpr hk)) hkSq_pos
        have hmul_lt :
            (-a₁₁) * (a₂₂ - kSq) * kSq * ax ^ 2 <
              (-(a₁₁ + a₂₂) + kSq) ^ 2 * (-a₁₁ * kSq + D) := by
          have := (lt_div_iff₀ hden_pos).mp hax_lt_g
          linarith
        have hl_le : l ^ 2 ≤ kSq := by dsimp only [kSq]; linarith [sq_nonneg m]
        have hle_k :
            (-a₁₁) * (a₂₂ - kSq) * l ^ 2 * ax ^ 2 ≤ (-a₁₁) * (a₂₂ - kSq) * kSq * ax ^ 2 := by
          have hc1 : 0 ≤ (-a₁₁) * (a₂₂ - kSq) :=
            mul_nonneg hneg_a₁₁.le (sub_pos.mpr hk).le
          have hstep := mul_le_mul_of_nonneg_left hl_le hc1
          exact mul_le_mul_of_nonneg_right hstep (sq_nonneg ax)
        linarith
  · intro ax hax
    refine ⟨Real.sqrt sStar, ?_⟩
    have hl_sq : Real.sqrt sStar ^ 2 + (0 : ℝ) ^ 2 = sStar := by
      rw [Real.sq_sqrt hsStar_pos.le]; ring
    have hax_sq : g sStar < ax ^ 2 := by
      have h1 : Real.sqrt (g sStar) ^ 2 < |ax| ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (g sStar), abs_nonneg ax]) hax
      rwa [sq_abs, Real.sq_sqrt hgStar_pos.le] at h1
    set p₀ : ℝ := -(a₁₁ + a₂₂) + sStar
    set r₀ : ℝ := -a₁₁ * sStar + D
    have hp₀ : 0 < p₀ := by dsimp only [p₀]; linarith
    have hden_pos : 0 < (-a₁₁) * (a₂₂ - sStar) * sStar :=
      mul_pos (mul_pos hneg_a₁₁ (sub_pos.mpr hsStar_lt)) hsStar_pos
    have hrh_neg :
        p₀ ^ 2 * r₀ + p₀ * (Real.sqrt sStar * ax) * (Real.sqrt sStar * ax * (sStar - a₂₂)) -
          (Real.sqrt sStar * ax * (sStar - a₂₂)) ^ 2 < 0 := by
      have hrew := hrh_id ax (Real.sqrt sStar) 0
      dsimp only at hrew
      rw [hl_sq, Real.sq_sqrt hsStar_pos.le] at hrew
      rw [hrew]
      have hmul : (-a₁₁) * (a₂₂ - sStar) * sStar * g sStar = p₀ ^ 2 * r₀ := by
        dsimp only [g, p₀, r₀]
        exact mul_div_cancel₀ _ hden_pos.ne'
      have hlt :
          (-a₁₁) * (a₂₂ - sStar) * sStar * g sStar <
            (-a₁₁) * (a₂₂ - sStar) * sStar * ax ^ 2 :=
        mul_lt_mul_of_pos_left hax_sq hden_pos
      linarith
    obtain ⟨lam, hre, hroot⟩ := exists_complex_quad_re_pos_of_rh_neg hp₀ hrh_neg
    refine ⟨lam, ?_, hre⟩
    rw [hdet_poly, hl_sq]
    exact hroot

end Papers.arxiv_2311_01648
