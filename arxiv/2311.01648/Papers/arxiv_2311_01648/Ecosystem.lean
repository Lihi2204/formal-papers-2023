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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Three-Species Water-Plant-Herbivore Ecosystem Analysis

Equilibrium classification (`\ref{SEQ}`), linear stability, transcritical and Hopf bifurcations
(Fig. 1, Fig. 6), and flat-ground Turing instability analysis (`\ref{NDSTMV}`, Fig. 2) for the
non-dimensional three-species water-plant-herbivore system of Swadesh Pal, Malay Banerjee, and
Roderick Melnik, *The Role of Soil Surface in a Sustainable Semiarid Ecosystem*
(`arXiv:2311.01648v1`).

All results are proved under standard Lean axioms.

## Main declarations
* Steady-state classification (`\ref{SEQ}`): `isEcosystemEquilibrium_zero_iff`,
  `isEcosystemEquilibrium_waterOnly`, `isEcosystemEquilibrium_upper`,
  `isEcosystemEquilibrium_lower`, `not_exists_interior_ecosystemEquilibrium_of_eq`,
  `isEcosystemEquilibrium_interior_iff`, `ecosystemInterior_pos_iff`,
  `ecosystemInterior_pos_iff_between`.
* Jacobian verification, boundary stability & transcritical bifurcation (Fig. 1):
  `ecosystemJacobian_eq_partial_derivs`, `isHurwitzStable_ecosystemJacobian_waterOnly`,
  `not_isHurwitzStable_ecosystemJacobian_lower`,
  `isHurwitzStable_ecosystemJacobian_upper_iff`, `transcritical_bifurcation_at_upper`.
* Interior stability & Hopf bifurcation (Fig. 1, Fig. 6):
  `isHurwitzStable_ecosystemJacobian_interior_iff`, `hopf_bifurcation_at_interior`,
  `fig6_gamma_011_hopf_unstable`, `exists_hopf_bifurcation_between_01_011`.
* Groundwater diffusion and flat-ground Turing instability (Fig. 2):
  `det_ecosystemDiffMatrix_zero_du_neg`, `fig2_baseline_zero_du_hurwitzStable`,
  `fig2_baseline_high_du_turing_unstable`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_01648

open Matrix Polynomial

/-! ### 1. Algebraic Helpers for Vegetated Equilibria and Block-Triangular Jacobians -/

private lemma disc_pos {α β : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    0 < α ^ 2 - 4 * β ^ 2 := by
  nlinarith

private lemma disc_sqrt_bounds {α β : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    0 < α - Real.sqrt (α ^ 2 - 4 * β ^ 2) ∧
      α - Real.sqrt (α ^ 2 - 4 * β ^ 2) < 2 * β ∧
      2 * β < α + Real.sqrt (α ^ 2 - 4 * β ^ 2) := by
  have hd : 0 < α ^ 2 - 4 * β ^ 2 := disc_pos hβ hα
  have hsq : Real.sqrt (α ^ 2 - 4 * β ^ 2) ^ 2 = α ^ 2 - 4 * β ^ 2 := Real.sq_sqrt hd.le
  have hs_nonneg : 0 ≤ Real.sqrt (α ^ 2 - 4 * β ^ 2) := Real.sqrt_nonneg _
  have hs_lt_α : Real.sqrt (α ^ 2 - 4 * β ^ 2) < α := by nlinarith
  have hprod :
      (α - Real.sqrt (α ^ 2 - 4 * β ^ 2)) * (α + Real.sqrt (α ^ 2 - 4 * β ^ 2)) = 4 * β ^ 2 := by
    linear_combination -hsq
  refine ⟨by linarith, ?_, by linarith⟩
  nlinarith

private lemma upper_eq_props {α β : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    0 < (waterPlantEqUpper α β).1 ∧
      1 < (waterPlantEqUpper α β).2 ∧
      (waterPlantEqUpper α β).1 * (waterPlantEqUpper α β).2 = β ∧
      IsWaterPlantEquilibrium α β (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2 := by
  obtain ⟨hm_pos, hm_lt, _⟩ := disc_sqrt_bounds hβ hα
  have hsq : Real.sqrt (α ^ 2 - 4 * β ^ 2) ^ 2 = α ^ 2 - 4 * β ^ 2 :=
    Real.sq_sqrt (disc_pos hβ hα).le
  simp only [waterPlantEqUpper_def, isWaterPlantEquilibrium_def]
  refine ⟨by linarith, (one_lt_div hm_pos).mpr hm_lt, ?_, ?_, ?_⟩
  · field_simp [hm_pos.ne']
  · field_simp [hm_pos.ne']
    linear_combination -hsq
  · field_simp [hm_pos.ne']
    ring

private lemma lower_eq_props {α β : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    0 < (waterPlantEqLower α β).1 ∧
      0 < (waterPlantEqLower α β).2 ∧
      (waterPlantEqLower α β).2 < 1 ∧
      (waterPlantEqLower α β).1 * (waterPlantEqLower α β).2 = β ∧
      IsWaterPlantEquilibrium α β (waterPlantEqLower α β).1 (waterPlantEqLower α β).2 := by
  obtain ⟨_, _, hp_gt⟩ := disc_sqrt_bounds hβ hα
  have hp_pos : 0 < α + Real.sqrt (α ^ 2 - 4 * β ^ 2) := by linarith
  have hsq : Real.sqrt (α ^ 2 - 4 * β ^ 2) ^ 2 = α ^ 2 - 4 * β ^ 2 :=
    Real.sq_sqrt (disc_pos hβ hα).le
  simp only [waterPlantEqLower_def, isWaterPlantEquilibrium_def]
  refine ⟨by linarith, div_pos (by linarith) hp_pos, (div_lt_one hp_pos).mpr hp_gt, ?_, ?_, ?_⟩
  · field_simp [hp_pos.ne']
  · field_simp [hp_pos.ne']
    linear_combination -hsq
  · field_simp [hp_pos.ne']
    ring

private lemma blockUpperTri_eval_charpoly (a₁₁ a₁₂ a₂₁ a₂₂ a₂₃ c r : ℝ) :
    let M : Matrix (Fin 3) (Fin 3) ℝ := ![![a₁₁, a₁₂, 0], ![a₂₁, a₂₂, a₂₃], ![0, 0, c]]
    M.charpoly.eval r = (r - c) * (r ^ 2 - (a₁₁ + a₂₂) * r + (a₁₁ * a₂₂ - a₁₂ * a₂₁)) := by
  intro M
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  have h00 : M 0 0 = a₁₁ := rfl
  have h01 : M 0 1 = a₁₂ := rfl
  have h02 : M 0 2 = 0 := rfl
  have h10 : M 1 0 = a₂₁ := rfl
  have h11 : M 1 1 = a₂₂ := rfl
  have h12 : M 1 2 = a₂₃ := rfl
  have h20 : M 2 0 = 0 := rfl
  have h21 : M 2 1 = 0 := rfl
  have h22 : M 2 2 = c := rfl
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

private lemma blockUpperTri_aeval_charpoly (a₁₁ a₁₂ a₂₁ a₂₂ a₂₃ c : ℝ) (z : ℂ) :
    let M : Matrix (Fin 3) (Fin 3) ℝ := ![![a₁₁, a₁₂, 0], ![a₂₁, a₂₂, a₂₃], ![0, 0, c]]
    aeval z M.charpoly =
      (z - (c : ℂ)) *
        (z ^ 2 - ((a₁₁ + a₂₂ : ℝ) : ℂ) * z + ((a₁₁ * a₂₂ - a₁₂ * a₂₁ : ℝ) : ℂ)) := by
  intro M
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  have h00 : M 0 0 = a₁₁ := rfl
  have h01 : M 0 1 = a₁₂ := rfl
  have h02 : M 0 2 = 0 := rfl
  have h10 : M 1 0 = a₂₁ := rfl
  have h11 : M 1 1 = a₂₂ := rfl
  have h12 : M 1 2 = a₂₃ := rfl
  have h20 : M 2 0 = 0 := rfl
  have h21 : M 2 1 = 0 := rfl
  have h22 : M 2 2 = c := rfl
  have halg : ∀ x : ℝ, algebraMap ℝ ℂ x = (x : ℂ) := fun _ ↦ rfl
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
    h00, h01, h02, h10, h11, h12, h20, h21, h22, halg, Complex.ofReal_zero,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

/-! ### 2. Steady-State Classification (`\ref{SEQ}`) -/

/-- Herbivore-free equilibria `(u, v, 0)` of the three-species system (`\ref{SEQ}`) coincide
with the two-species water-plant equilibria (`\ref{SEQ1}`) satisfying `v + h ≠ 0`. -/
theorem isEcosystemEquilibrium_zero_iff (α β γ h μ η u v : ℝ) :
    IsEcosystemEquilibrium α β γ h μ η u v 0 ↔ v + h ≠ 0 ∧ IsWaterPlantEquilibrium α β u v := by
  simp only [isEcosystemEquilibrium_def, isWaterPlantEquilibrium_def, mul_zero, zero_div,
    sub_zero, and_true]

/-- The bare water-only state `(α, 0, 0)` is always an equilibrium of (`\ref{SEQ}`) for `0 < h`. -/
theorem isEcosystemEquilibrium_waterOnly (α β γ h μ η : ℝ) (hh : 0 < h) :
    IsEcosystemEquilibrium α β γ h μ η α 0 0 := by
  rw [isEcosystemEquilibrium_zero_iff]
  simp only [isWaterPlantEquilibrium_def, zero_add, ne_eq, hh.ne', not_false_eq_true,
    OfNat.ofNat_ne_zero, zero_pow, mul_zero, sub_self, and_true]

/-- For `0 < β`, `2 * β < α`, and `0 < h`, the upper vegetated equilibrium `(u₁, v₁, 0)` solves
(`\ref{SEQ}`). -/
theorem isEcosystemEquilibrium_upper (α β γ h μ η : ℝ) (hβ : 0 < β) (hα : 2 * β < α)
    (hh : 0 < h) :
    IsEcosystemEquilibrium α β γ h μ η
      (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2 0 := by
  obtain ⟨_, hv1, _, heq⟩ := upper_eq_props hβ hα
  rw [isEcosystemEquilibrium_zero_iff]
  exact ⟨by linarith, heq⟩

/-- For `0 < β`, `2 * β < α`, and `0 < h`, the lower vegetated equilibrium `(u₂, v₂, 0)` solves
(`\ref{SEQ}`). -/
theorem isEcosystemEquilibrium_lower (α β γ h μ η : ℝ) (hβ : 0 < β) (hα : 2 * β < α)
    (hh : 0 < h) :
    IsEcosystemEquilibrium α β γ h μ η
      (waterPlantEqLower α β).1 (waterPlantEqLower α β).2 0 := by
  obtain ⟨_, hv2, _, _, heq⟩ := lower_eq_props hβ hα
  rw [isEcosystemEquilibrium_zero_iff]
  exact ⟨by linarith, heq⟩

/-- When `μ * γ = η` and `0 < h`, `0 < η`, no equilibrium of (`\ref{SEQ}`) has `w ≠ 0`. -/
theorem not_exists_interior_ecosystemEquilibrium_of_eq (α β γ h μ η : ℝ)
    (hh : 0 < h) (hη : 0 < η) (heq : μ * γ = η) :
    ¬ ∃ u v w, w ≠ 0 ∧ IsEcosystemEquilibrium α β γ h μ η u v w := by
  rintro ⟨u, v, w, hw, hv_ne, _, _, h3⟩
  rw [heq] at h3
  have hmul : η * v * w - η * w * (v + h) = 0 := by
    field_simp [hv_ne] at h3
    linarith
  have hzero : η * h * w = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hηh | hw0
  · rcases mul_eq_zero.mp hηh with rfl | rfl
    · exact lt_irrefl 0 hη
    · exact lt_irrefl 0 hh
  · exact hw hw0

/-- For `0 < h`, `0 < η`, `0 < γ`, and `μ * γ ≠ η`, the unique solution of (`\ref{SEQ}`) with
`w ≠ 0` is `(ecosystemInteriorU, ecosystemInteriorV, ecosystemInteriorW)`. -/
theorem isEcosystemEquilibrium_interior_iff (α β γ h μ η u v w : ℝ)
    (hh : 0 < h) (hη : 0 < η) (hγ : 0 < γ) (hne : μ * γ ≠ η) :
    (IsEcosystemEquilibrium α β γ h μ η u v w ∧ w ≠ 0) ↔
      (u, v, w) = (ecosystemInteriorU α γ h μ η,
        ecosystemInteriorV γ h μ η, ecosystemInteriorW α β γ h μ η) ∧
      ecosystemInteriorW α β γ h μ η ≠ 0 := by
  set d : ℝ := μ * γ - η
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hden_pos : 0 < h ^ 2 * η ^ 2 + d ^ 2 := by positivity
  constructor
  · rintro ⟨⟨hv_ne, eq1, eq2, eq3⟩, hw⟩
    have heq3 : μ * γ * v - (v + h) * η = 0 := by
      field_simp [hv_ne] at eq3
      exact mul_left_cancel₀ hw (by linarith [eq3])
    have hv : v = ecosystemInteriorV γ h μ η := by
      simp only [ecosystemInteriorV_def]
      field_simp [hd]
      linear_combination heq3
    have hu : u = ecosystemInteriorU α γ h μ η := by
      simp only [ecosystemInteriorU_def]
      rw [hv, ecosystemInteriorV_def] at eq1
      field_simp [hd, hden_pos.ne'] at eq1 ⊢
      linear_combination -eq1
    have hμ : μ ≠ 0 := by
      intro hμ0
      rw [hμ0, zero_mul, zero_mul, zero_mul, zero_div, zero_sub, neg_eq_zero] at eq3
      rcases mul_eq_zero.mp eq3 with rfl | rfl
      · exact lt_irrefl 0 hη
      · exact hw rfl
    have hw_eq : w = ecosystemInteriorW α β γ h μ η := by
      simp only [ecosystemInteriorW_def]
      rw [← hu, ← hv]
      have hclear2 : v * ((u * v - β) * (v + h) - γ * w) = 0 := by
        field_simp [hv_ne] at eq2; linarith [eq2]
      have hclear3 : w * (v * γ * μ - (v + h) * η) = 0 := by
        field_simp [hv_ne] at eq3; linarith [eq3]
      have hlin : μ * (α - u - β * v) - η * w = 0 :=
        mul_left_cancel₀ hv_ne
          (by linear_combination μ * hclear2 + hclear3 + μ * (v + h) * eq1)
      field_simp [hη.ne']
      linear_combination -hlin
    exact ⟨by simp only [hu, hv, hw_eq], hw_eq ▸ hw⟩
  · rintro ⟨huvw, hw_star⟩
    rcases huvw with ⟨rfl, rfl, rfl⟩
    have hμ : μ ≠ 0 := by
      intro hμ0
      simp only [ecosystemInteriorW_def, hμ0, zero_mul, zero_div, ne_eq, not_true_eq_false]
        at hw_star
    have hv_add : ecosystemInteriorV γ h μ η + h = h * μ * γ / d := by
      simp only [ecosystemInteriorV_def]
      field_simp [hd]
      ring
    have hv_ne : ecosystemInteriorV γ h μ η + h ≠ 0 := by
      rw [hv_add]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hh.ne' hμ) hγ.ne') hd
    refine ⟨⟨hv_ne, ?_, ?_, ?_⟩, hw_star⟩
    · simp only [ecosystemInteriorU_def, ecosystemInteriorV_def]
      field_simp [hd, hden_pos.ne']
      ring
    · rw [hv_add]
      simp only [ecosystemInteriorW_def, ecosystemInteriorU_def, ecosystemInteriorV_def]
      field_simp [hd, hden_pos.ne', hη.ne', hμ, hh.ne', hγ.ne']
      ring
    · rw [hv_add]
      simp only [ecosystemInteriorW_def, ecosystemInteriorV_def]
      field_simp [hd, hη.ne', hμ, hh.ne', hγ.ne']
      ring

/-- Strict positivity of the coexisting steady state `(u_*, v_*, w_*)` for `0 < α`, `0 < h`,
`0 < μ`, and `0 < η` holds iff `η < μ * γ` and `u_* + β * v_* < α`. -/
theorem ecosystemInterior_pos_iff (α β γ h μ η : ℝ)
    (hα : 0 < α) (hh : 0 < h) (hμ : 0 < μ) (hη : 0 < η) :
    (0 < ecosystemInteriorU α γ h μ η ∧
      0 < ecosystemInteriorV γ h μ η ∧
      0 < ecosystemInteriorW α β γ h μ η) ↔
    η < μ * γ ∧
      ecosystemInteriorU α γ h μ η + β * ecosystemInteriorV γ h μ η < α := by
  constructor
  · rintro ⟨_, hv, hw⟩
    have hd : 0 < μ * γ - η := by
      simp only [ecosystemInteriorV_def] at hv
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with hd0 | hd_neg
      · rw [hd0, div_zero] at hv; exact lt_irrefl 0 hv
      · have : h * η / (μ * γ - η) < 0 := div_neg_of_pos_of_neg (mul_pos hh hη) hd_neg
        linarith
    have hw_num : 0 < α - ecosystemInteriorU α γ h μ η - β * ecosystemInteriorV γ h μ η := by
      simp only [ecosystemInteriorW_def] at hw
      have hmul : 0 < μ * (α - ecosystemInteriorU α γ h μ η - β * ecosystemInteriorV γ h μ η) :=
        (div_pos_iff_of_pos_right hη).mp hw
      exact (mul_pos_iff_of_pos_left hμ).mp hmul
    exact ⟨sub_pos.mp hd, by linarith⟩
  · rintro ⟨hηγ, hsum⟩
    have hd : 0 < μ * γ - η := sub_pos.mpr hηγ
    refine ⟨?_, ?_, ?_⟩
    · simp only [ecosystemInteriorU_def]; positivity
    · simp only [ecosystemInteriorV_def]; positivity
    · simp only [ecosystemInteriorW_def]
      have : 0 < α - ecosystemInteriorU α γ h μ η - β * ecosystemInteriorV γ h μ η := by linarith
      positivity

/-- When `2 * β < α`, strict positivity of `(u_*, v_*, w_*)` is equivalent to `η < μ * γ` and
`v₂ < v_* < v₁` between the lower and upper vegetated plant densities. -/
theorem ecosystemInterior_pos_iff_between (α β γ h μ η : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (h2β : 2 * β < α)
    (hh : 0 < h) (hμ : 0 < μ) (hη : 0 < η) :
    (0 < ecosystemInteriorU α γ h μ η ∧
      0 < ecosystemInteriorV γ h μ η ∧
      0 < ecosystemInteriorW α β γ h μ η) ↔
    η < μ * γ ∧
      (waterPlantEqLower α β).2 < ecosystemInteriorV γ h μ η ∧
      ecosystemInteriorV γ h μ η < (waterPlantEqUpper α β).2 := by
  rw [ecosystemInterior_pos_iff α β γ h μ η hα hh hμ hη]
  obtain ⟨hm_pos, _, _⟩ := disc_sqrt_bounds hβ h2β
  have hd_pos : 0 < α ^ 2 - 4 * β ^ 2 := disc_pos hβ h2β
  have hp_pos : 0 < α + Real.sqrt (α ^ 2 - 4 * β ^ 2) := by
    have := Real.sqrt_nonneg (α ^ 2 - 4 * β ^ 2); linarith
  have hsq : Real.sqrt (α ^ 2 - 4 * β ^ 2) ^ 2 = α ^ 2 - 4 * β ^ 2 := Real.sq_sqrt hd_pos.le
  have hprod_id (v : ℝ) :
      (v - (waterPlantEqLower α β).2) * ((waterPlantEqUpper α β).2 - v) =
        -(β * v ^ 2 - α * v + β) / β := by
    simp only [waterPlantEqLower_def, waterPlantEqUpper_def]
    have h4 : α ^ 2 - 4 * β ^ 2 = α ^ 2 - β ^ 2 * 4 := by ring
    have hm_ne : α - Real.sqrt (α ^ 2 - β ^ 2 * 4) ≠ 0 := by rw [← h4]; exact hm_pos.ne'
    field_simp [hp_pos.ne', hm_ne, hβ.ne']
    rw [← h4]
    ring_nf at hsq ⊢
    rw [hsq]
    ring
  constructor
  · rintro ⟨hηγ, hsum⟩
    have hd : 0 < μ * γ - η := sub_pos.mpr hηγ
    set v : ℝ := ecosystemInteriorV γ h μ η
    have hv_pos : 0 < v := by simp only [v, ecosystemInteriorV_def]; positivity
    have hu_eq : ecosystemInteriorU α γ h μ η = α / (1 + v ^ 2) := by
      simp only [v, ecosystemInteriorU_def, ecosystemInteriorV_def]
      field_simp [hd.ne']
      ring
    rw [hu_eq] at hsum
    have h1v : 0 < 1 + v ^ 2 := by positivity
    have hmul : α + β * v * (1 + v ^ 2) < α * (1 + v ^ 2) := by
      have := (div_lt_iff₀ h1v).mp (by linarith : α / (1 + v ^ 2) < α - β * v)
      linarith
    have hquad : β * v ^ 2 - α * v + β < 0 := by nlinarith
    have hfac : (v - (waterPlantEqLower α β).2) * ((waterPlantEqUpper α β).2 - v) > 0 := by
      rw [hprod_id]; exact div_pos (by linarith) hβ
    have hv_lt : (waterPlantEqLower α β).2 < (waterPlantEqUpper α β).2 := by
      obtain ⟨_, _, hv2_lt, _, _⟩ := lower_eq_props hβ h2β
      obtain ⟨_, hv1_gt, _, _⟩ := upper_eq_props hβ h2β
      linarith
    rcases mul_pos_iff.mp hfac with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hηγ, sub_pos.mp h1, sub_pos.mp h2⟩
    · linarith
  · rintro ⟨hηγ, hv_lo, hv_hi⟩
    have hd : 0 < μ * γ - η := sub_pos.mpr hηγ
    set v : ℝ := ecosystemInteriorV γ h μ η
    have hv_pos : 0 < v := by simp only [v, ecosystemInteriorV_def]; positivity
    have hu_eq : ecosystemInteriorU α γ h μ η = α / (1 + v ^ 2) := by
      simp only [v, ecosystemInteriorU_def, ecosystemInteriorV_def]
      field_simp [hd.ne']
      ring
    have hfac : (v - (waterPlantEqLower α β).2) * ((waterPlantEqUpper α β).2 - v) > 0 :=
      mul_pos (sub_pos.mpr hv_lo) (sub_pos.mpr hv_hi)
    rw [hprod_id] at hfac
    have hquad : β * v ^ 2 - α * v + β < 0 := by
      have := (div_pos_iff_of_pos_right hβ).mp hfac
      linarith
    refine ⟨hηγ, ?_⟩
    rw [hu_eq, ← sub_pos]
    have h1v : 0 < 1 + v ^ 2 := by positivity
    have hsub : α - (α / (1 + v ^ 2) + β * v) = -v * (β * v ^ 2 - α * v + β) / (1 + v ^ 2) := by
      field_simp [h1v.ne']
      ring
    rw [hsub]
    exact div_pos (by nlinarith) h1v

/-! ### 3. Jacobian Verification, Boundary Stability & Transcritical Bifurcation (Fig. 1) -/

/-- Whenever `v + h ≠ 0`, the nine entries of `ecosystemJacobian β γ h μ η u v w` equal the
partial derivatives of the three non-dimensional reaction terms in (`\ref{NDSTMV}`). -/
theorem ecosystemJacobian_eq_partial_derivs (α β γ h μ η u v w : ℝ) (hvh : v + h ≠ 0) :
    ecosystemJacobian β γ h μ η u v w 0 0 = deriv (fun x ↦ α - x - x * v ^ 2) u ∧
    ecosystemJacobian β γ h μ η u v w 0 1 = deriv (fun y ↦ α - u - u * y ^ 2) v ∧
    ecosystemJacobian β γ h μ η u v w 0 2 = deriv (fun _ ↦ α - u - u * v ^ 2) w ∧
    ecosystemJacobian β γ h μ η u v w 1 0 =
      deriv (fun x ↦ x * v ^ 2 - β * v - γ * v * w / (v + h)) u ∧
    ecosystemJacobian β γ h μ η u v w 1 1 =
      deriv (fun y ↦ u * y ^ 2 - β * y - γ * y * w / (y + h)) v ∧
    ecosystemJacobian β γ h μ η u v w 1 2 =
      deriv (fun z ↦ u * v ^ 2 - β * v - γ * v * z / (v + h)) w ∧
    ecosystemJacobian β γ h μ η u v w 2 0 =
      deriv (fun _ ↦ μ * γ * v * w / (v + h) - η * w) u ∧
    ecosystemJacobian β γ h μ η u v w 2 1 =
      deriv (fun y ↦ μ * γ * y * w / (y + h) - η * w) v ∧
    ecosystemJacobian β γ h μ η u v w 2 2 =
      deriv (fun z ↦ μ * γ * v * z / (v + h) - η * z) w := by
  have hhol : HasDerivAt (fun y : ℝ ↦ y / (y + h)) (h / (v + h) ^ 2) v := by
    have h1 := (hasDerivAt_id' v).div ((hasDerivAt_id' v).add_const h) hvh
    convert h1 using 1; field_simp [hvh]; ring
  have h00 : HasDerivAt (fun x : ℝ ↦ α - x - x * v ^ 2) (-1 - v ^ 2) u := by
    have h1 := ((hasDerivAt_const u α).sub (hasDerivAt_id' u)).sub
      ((hasDerivAt_id' u).mul_const (v ^ 2))
    convert h1 using 1; ring
  have h01 : HasDerivAt (fun y : ℝ ↦ α - u - u * y ^ 2) (-2 * u * v) v := by
    have h1 := (hasDerivAt_const v (α - u)).sub ((hasDerivAt_pow 2 v).const_mul u)
    convert h1 using 1; ring
  have h02 : HasDerivAt (fun _ : ℝ ↦ α - u - u * v ^ 2) 0 w := hasDerivAt_const w _
  have h10 : HasDerivAt (fun x : ℝ ↦ x * v ^ 2 - β * v - γ * v * w / (v + h)) (v ^ 2) u := by
    have h1 := (((hasDerivAt_id' u).mul_const (v ^ 2)).sub (hasDerivAt_const u (β * v))).sub
      (hasDerivAt_const u (γ * v * w / (v + h)))
    convert h1 using 1; ring
  have h11 : HasDerivAt (fun y : ℝ ↦ u * y ^ 2 - β * y - γ * y * w / (y + h))
      (2 * u * v - β - γ * h * w / (v + h) ^ 2) v := by
    have hq : HasDerivAt (fun y : ℝ ↦ γ * w * (y / (y + h))) (γ * w * (h / (v + h) ^ 2)) v :=
      hhol.const_mul (γ * w)
    have h1 := (((hasDerivAt_pow 2 v).const_mul u).sub ((hasDerivAt_id' v).const_mul β)).sub hq
    have hfun : (fun y : ℝ ↦ u * y ^ 2 - β * y - γ * y * w / (y + h)) =
        (fun y : ℝ ↦ u * y ^ 2 - β * y - γ * w * (y / (y + h))) := by ext y; ring
    rw [hfun]; convert h1 using 1; ring
  have h12 : HasDerivAt (fun z : ℝ ↦ u * v ^ 2 - β * v - γ * v * z / (v + h))
      (-γ * v / (v + h)) w := by
    have h1 := (hasDerivAt_const w (u * v ^ 2 - β * v)).sub
      (((hasDerivAt_id' w).const_mul (γ * v)).div_const (v + h))
    convert h1 using 1; ring
  have h20 : HasDerivAt (fun _ : ℝ ↦ μ * γ * v * w / (v + h) - η * w) 0 u := hasDerivAt_const u _
  have h21 : HasDerivAt (fun y : ℝ ↦ μ * γ * y * w / (y + h) - η * w)
      (μ * γ * h * w / (v + h) ^ 2) v := by
    have hq : HasDerivAt (fun y : ℝ ↦ μ * γ * w * (y / (y + h)))
        (μ * γ * w * (h / (v + h) ^ 2)) v := hhol.const_mul (μ * γ * w)
    have h1 := hq.sub (hasDerivAt_const v (η * w))
    have hfun : (fun y : ℝ ↦ μ * γ * y * w / (y + h) - η * w) =
        (fun y : ℝ ↦ μ * γ * w * (y / (y + h)) - η * w) := by ext y; ring
    rw [hfun]; convert h1 using 1; ring
  have h22 : HasDerivAt (fun z : ℝ ↦ μ * γ * v * z / (v + h) - η * z)
      (μ * γ * v / (v + h) - η) w := by
    have h1 := (((hasDerivAt_id' w).const_mul (μ * γ * v)).div_const (v + h)).sub
      ((hasDerivAt_id' w).const_mul η)
    convert h1 using 1; ring
  exact ⟨h00.deriv.symm, h01.deriv.symm, h02.deriv.symm, h10.deriv.symm, h11.deriv.symm,
    h12.deriv.symm, h20.deriv.symm, h21.deriv.symm, h22.deriv.symm⟩

/-- The bare water-only equilibrium `(α, 0, 0)` is linearly stable (`IsHurwitzStable`) for all
`0 < β` and `0 < η`. -/
theorem isHurwitzStable_ecosystemJacobian_waterOnly (α β γ h μ η : ℝ)
    (hβ : 0 < β) (hη : 0 < η) :
    (ecosystemJacobian β γ h μ η α 0 0).IsHurwitzStable := by
  have hdiag : ecosystemJacobian β γ h μ η α 0 0 = Matrix.diagonal ![-1, -β, -η] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ecosystemJacobian_apply, Matrix.diagonal]
  rw [hdiag, Matrix.isHurwitzStable_diagonal_iff]
  intro i
  fin_cases i <;> simp <;> linarith

/-- The lower vegetated equilibrium `(u₂, v₂, 0)` is linearly unstable (`¬ IsHurwitzStable`)
whenever `0 < β` and `2 * β < α`. -/
theorem not_isHurwitzStable_ecosystemJacobian_lower (α β γ h μ η : ℝ)
    (hβ : 0 < β) (hα : 2 * β < α) :
    ¬ (ecosystemJacobian β γ h μ η
      (waterPlantEqLower α β).1 (waterPlantEqLower α β).2 0).IsHurwitzStable := by
  obtain ⟨_, hv2_pos, hv2_lt, huv2, _⟩ := lower_eq_props hβ hα
  set u₂ : ℝ := (waterPlantEqLower α β).1
  set v₂ : ℝ := (waterPlantEqLower α β).2
  set t : ℝ := -1 - v₂ ^ 2 + β
  set d : ℝ := β * (v₂ ^ 2 - 1)
  have hd_neg : d < 0 := by
    have : v₂ ^ 2 < 1 := by nlinarith
    nlinarith
  have hdisc_pos : 0 < t ^ 2 - 4 * d := by nlinarith [sq_nonneg t]
  set r : ℝ := (t + Real.sqrt (t ^ 2 - 4 * d)) / 2
  have hr_pos : 0 < r := by
    have hsq : Real.sqrt (t ^ 2 - 4 * d) ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hdisc_pos.le
    have hs_nonneg : 0 ≤ Real.sqrt (t ^ 2 - 4 * d) := Real.sqrt_nonneg _
    have : -t < Real.sqrt (t ^ 2 - 4 * d) := by nlinarith
    dsimp [r]; linarith
  have hr_quad : r ^ 2 - t * r + d = 0 := by
    have hsq : Real.sqrt (t ^ 2 - 4 * d) ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hdisc_pos.le
    dsimp [r]; linear_combination hsq / 4
  have hJ_eq :
      ecosystemJacobian β γ h μ η u₂ v₂ 0 =
        ![![-1 - v₂ ^ 2, -2 * u₂ * v₂, 0],
          ![v₂ ^ 2, 2 * u₂ * v₂ - β, -γ * v₂ / (v₂ + h)],
          ![0, 0, μ * γ * v₂ / (v₂ + h) - η]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ecosystemJacobian_apply]
  have hchar : (ecosystemJacobian β γ h μ η u₂ v₂ 0).charpoly.eval r = 0 := by
    rw [hJ_eq, blockUpperTri_eval_charpoly]
    have htr : -1 - v₂ ^ 2 + (2 * u₂ * v₂ - β) = t := by dsimp [t]; linear_combination 2 * huv2
    have hdet : (-1 - v₂ ^ 2) * (2 * u₂ * v₂ - β) - -2 * u₂ * v₂ * v₂ ^ 2 = d := by
      dsimp [d]; linear_combination -2 * huv2
    rw [htr, hdet, hr_quad, mul_zero]
  intro hstab
  have haeval : aeval (r : ℂ) (ecosystemJacobian β γ h μ η u₂ v₂ 0).charpoly = 0 := by
    have hcast :
        aeval (algebraMap ℝ ℂ r) (ecosystemJacobian β γ h μ η u₂ v₂ 0).charpoly =
          algebraMap ℝ ℂ ((ecosystemJacobian β γ h μ η u₂ v₂ 0).charpoly.eval r) := by
      rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_id]
    change aeval (algebraMap ℝ ℂ r) (ecosystemJacobian β γ h μ η u₂ v₂ 0).charpoly = 0
    rw [hcast, hchar, map_zero]
  have hre : (r : ℂ).re < 0 := (Matrix.isHurwitzStable_iff.mp hstab) (r : ℂ) haeval
  rw [Complex.ofReal_re] at hre
  linarith

/-- For `0 < β` and `2 * β < α`, the upper vegetated equilibrium `(u₁, v₁, 0)` is linearly
stable iff both `β < 1 + v₁ ^ 2` (temporal stability of `(u₁, v₁)` in the two-species subsystem)
and `μ * γ * v₁ / (v₁ + h) < η` (crossing the transcritical bifurcation surface in Fig. 1). -/
theorem isHurwitzStable_ecosystemJacobian_upper_iff (α β γ h μ η : ℝ)
    (hβ : 0 < β) (hα : 2 * β < α) :
    (ecosystemJacobian β γ h μ η
      (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2 0).IsHurwitzStable ↔
    β < 1 + (waterPlantEqUpper α β).2 ^ 2 ∧
      μ * γ * (waterPlantEqUpper α β).2 / ((waterPlantEqUpper α β).2 + h) < η := by
  obtain ⟨_, hv1_gt, huv1, _⟩ := upper_eq_props hβ hα
  set u₁ : ℝ := (waterPlantEqUpper α β).1
  set v₁ : ℝ := (waterPlantEqUpper α β).2
  set p : ℝ := 1 + v₁ ^ 2 - β
  set q : ℝ := β * (v₁ ^ 2 - 1)
  set c : ℝ := μ * γ * v₁ / (v₁ + h) - η
  have hq_pos : 0 < q := by
    have : 1 < v₁ ^ 2 := by nlinarith
    dsimp [q]; nlinarith
  have hJ_eq :
      ecosystemJacobian β γ h μ η u₁ v₁ 0 =
        ![![-1 - v₁ ^ 2, -2 * u₁ * v₁, 0],
          ![v₁ ^ 2, 2 * u₁ * v₁ - β, -γ * v₁ / (v₁ + h)],
          ![0, 0, c]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ecosystemJacobian_apply, c]
  have haeval_eq (z : ℂ) :
      aeval z (ecosystemJacobian β γ h μ η u₁ v₁ 0).charpoly =
        (z - (c : ℂ)) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
    rw [hJ_eq, blockUpperTri_aeval_charpoly]
    have htr : -1 - v₁ ^ 2 + (2 * u₁ * v₁ - β) = -p := by dsimp [p]; linear_combination 2 * huv1
    have hdet : (-1 - v₁ ^ 2) * (2 * u₁ * v₁ - β) - -2 * u₁ * v₁ * v₁ ^ 2 = q := by
      dsimp [q]; linear_combination -2 * huv1
    rw [htr, hdet, Complex.ofReal_neg]
    ring
  rw [Matrix.isHurwitzStable_iff]
  constructor
  · intro hstab
    have hquad_stab : ∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → z.re < 0 := by
      intro z hz
      exact hstab z (by rw [haeval_eq, hz, mul_zero])
    have hp_pos : 0 < p := ((ODE.forall_re_neg_of_quadratic_iff p q).mp hquad_stab).1
    have hc0 : aeval (c : ℂ) (ecosystemJacobian β γ h μ η u₁ v₁ 0).charpoly = 0 := by
      rw [haeval_eq, sub_self, zero_mul]
    have hre : (c : ℂ).re < 0 := hstab (c : ℂ) hc0
    rw [Complex.ofReal_re] at hre
    exact ⟨sub_pos.mp hp_pos, sub_lt_zero.mp hre⟩
  · rintro ⟨hβ_lt, hlt⟩ z hz
    have hp_pos : 0 < p := sub_pos.mpr hβ_lt
    rw [haeval_eq, mul_eq_zero] at hz
    rcases hz with hlin | hquad
    · have hzc : z = (c : ℂ) := sub_eq_zero.mp hlin
      rw [hzc, Complex.ofReal_re]
      exact sub_lt_zero.mpr hlt
    · exact (ODE.forall_re_neg_of_quadratic_iff p q).mpr ⟨hp_pos, hq_pos⟩ z hquad

/-- At the transcritical threshold `μ * γ * v₁ / (v₁ + h) = η` (blue surface in Fig. 1), the
coexisting steady state `(u_*, v_*, w_*)` meets `(u₁, v₁, 0)` and the Jacobian at `(u₁, v₁, 0)`
becomes singular (`det = 0`). -/
theorem transcritical_bifurcation_at_upper (α β γ h μ η : ℝ)
    (hβ : 0 < β) (hα : 2 * β < α) (hh : 0 < h) (hη : 0 < η)
    (hthr : μ * γ * (waterPlantEqUpper α β).2 / ((waterPlantEqUpper α β).2 + h) = η) :
    (ecosystemInteriorU α γ h μ η,
      ecosystemInteriorV γ h μ η,
      ecosystemInteriorW α β γ h μ η) =
    ((waterPlantEqUpper α β).1, (waterPlantEqUpper α β).2, 0) ∧
    (ecosystemJacobian β γ h μ η
      (waterPlantEqUpper α β).1 (waterPlantEqUpper α β).2 0).det = 0 := by
  obtain ⟨_, hv1_gt, huv1, heq1, _⟩ := upper_eq_props hβ hα
  set u₁ : ℝ := (waterPlantEqUpper α β).1
  set v₁ : ℝ := (waterPlantEqUpper α β).2
  have hv1h : v₁ + h ≠ 0 := by linarith
  have hmul : (μ * γ - η) * v₁ = h * η := by
    field_simp [hv1h] at hthr
    linarith
  have hd : μ * γ - η ≠ 0 := by
    intro hd0
    rw [hd0, zero_mul] at hmul
    nlinarith
  have hv_eq : ecosystemInteriorV γ h μ η = v₁ := by
    simp only [ecosystemInteriorV_def]
    field_simp [hd]
    linarith
  have hden_pos : 0 < h ^ 2 * η ^ 2 + (μ * γ - η) ^ 2 := by positivity
  have hu_eq : ecosystemInteriorU α γ h μ η = u₁ := by
    simp only [ecosystemInteriorU_def]
    field_simp [hden_pos.ne']
    have hα_eq : α = u₁ * (1 + v₁ ^ 2) := by linear_combination heq1
    have hh_eq : η ^ 2 * h ^ 2 = v₁ ^ 2 * (μ * γ - η) ^ 2 := by
      linear_combination -(h * η + v₁ * (μ * γ - η)) * hmul
    rw [hα_eq, hh_eq]
    ring
  have hw_eq : ecosystemInteriorW α β γ h μ η = 0 := by
    simp only [ecosystemInteriorW_def, hu_eq, hv_eq]
    have hnum : α - u₁ - β * v₁ = 0 := by linear_combination heq1 + v₁ * huv1
    rw [hnum, mul_zero, zero_div]
  refine ⟨by simp only [hu_eq, hv_eq, hw_eq], ?_⟩
  rw [Matrix.det_fin_three]
  simp [ecosystemJacobian_apply, hthr]

/-! ### 4. Interior Equilibrium Stability & Hopf Bifurcation (Fig. 1) -/

/-- Routh–Hurwitz linear stability characterization (`Matrix.isHurwitzStable_fin_three_iff`) for
the three-species Jacobian at an interior state `(u_*, v_*, w_*)`. -/
theorem isHurwitzStable_ecosystemJacobian_interior_iff (β γ h μ η uStar vStar wStar : ℝ) :
    (ecosystemJacobian β γ h μ η uStar vStar wStar).IsHurwitzStable ↔
      let J := ecosystemJacobian β γ h μ η uStar vStar wStar
      J.trace < 0 ∧ 0 < J.principalMinorSum 2 ∧ J.det < 0 ∧
        J.trace * J.principalMinorSum 2 < J.det :=
  Matrix.isHurwitzStable_fin_three_iff _

/-- At the Hopf bifurcation surface `(-J.trace) * J.principalMinorSum 2 = -J.det` with
`0 < J.principalMinorSum 2` (magenta surface in Fig. 1), the characteristic polynomial of the
three-species Jacobian possesses a purely imaginary eigenvalue `z` (`z.re = 0 ∧ 0 < z.im`). -/
theorem hopf_bifurcation_at_interior (β γ h μ η uStar vStar wStar : ℝ)
    (hpms : 0 < (ecosystemJacobian β γ h μ η uStar vStar wStar).principalMinorSum 2)
    (hhopf :
      (-(ecosystemJacobian β γ h μ η uStar vStar wStar).trace) *
        (ecosystemJacobian β γ h μ η uStar vStar wStar).principalMinorSum 2 =
      -(ecosystemJacobian β γ h μ η uStar vStar wStar).det) :
    ∃ z : ℂ, z.re = 0 ∧ 0 < z.im ∧
      aeval z (ecosystemJacobian β γ h μ η uStar vStar wStar).charpoly = 0 := by
  set J : Matrix (Fin 3) (Fin 3) ℝ := ecosystemJacobian β γ h μ η uStar vStar wStar
  obtain ⟨z, hre, him, hroot⟩ :=
    Polynomial.exists_purelyImaginary_root_of_cubic_hopf hpms hhopf.symm
  refine ⟨z, hre, him, ?_⟩
  rw [Matrix.aeval_charpoly_fin_three]
  change z ^ 3 - (J.trace : ℂ) * z ^ 2 + (J.principalMinorSum 2 : ℂ) * z - (J.det : ℂ) = 0
  have hcast :
      z ^ 3 - (J.trace : ℂ) * z ^ 2 + (J.principalMinorSum 2 : ℂ) * z - (J.det : ℂ) =
        z ^ 3 + ((-J.trace : ℝ) : ℂ) * z ^ 2 +
          ((J.principalMinorSum 2 : ℝ) : ℂ) * z + ((-J.det : ℝ) : ℂ) := by
    simp only [Complex.ofReal_neg]
    ring
  rw [hcast]
  exact hroot

/-- At the Fig. 6 baseline with `γ = 0.11` (`α = 2.8125`, `β = 0.45`, `h = 1`, `μ = 0.8`,
`η = 0.05`, right of the magenta Hopf surface in Fig. 1), the interior steady state
`(u_*, v_*, w_*)` is strictly positive and both `(u_*, v_*, w_*)` and `(u₁, v₁, 0)` are linearly
unstable, leaving the bare water-only equilibrium `(α, 0, 0)` as the sole linearly stable state. -/
theorem fig6_gamma_011_hopf_unstable :
    0 < ecosystemInteriorU 2.8125 0.11 1 0.8 0.05 ∧
    0 < ecosystemInteriorV 0.11 1 0.8 0.05 ∧
    0 < ecosystemInteriorW 2.8125 0.45 0.11 1 0.8 0.05 ∧
    ¬ (ecosystemJacobian 0.45 0.11 1 0.8 0.05
        (ecosystemInteriorU 2.8125 0.11 1 0.8 0.05)
        (ecosystemInteriorV 0.11 1 0.8 0.05)
        (ecosystemInteriorW 2.8125 0.45 0.11 1 0.8 0.05)).IsHurwitzStable ∧
    ¬ (ecosystemJacobian 0.45 0.11 1 0.8 0.05
        (waterPlantEqUpper 2.8125 0.45).1
        (waterPlantEqUpper 2.8125 0.45).2 0).IsHurwitzStable := by
  have hu : ecosystemInteriorU 2.8125 0.11 1 0.8 0.05 = 16245 / 15776 := by
    simp only [ecosystemInteriorU_def]; norm_num
  have hv : ecosystemInteriorV 0.11 1 0.8 0.05 = 25 / 19 := by
    simp only [ecosystemInteriorV_def]; norm_num
  have hw : ecosystemInteriorW 2.8125 0.45 0.11 1 0.8 0.05 = 356895 / 18734 := by
    simp only [ecosystemInteriorW_def, hu, hv]; norm_num
  refine ⟨by rw [hu]; norm_num, by rw [hv]; norm_num, by rw [hw]; norm_num, ?_, ?_⟩
  · rw [hu, hv, hw, isHurwitzStable_ecosystemJacobian_interior_iff]
    rintro ⟨_, hpms, _, _⟩
    rw [Matrix.principalMinorSum_two_fin_three] at hpms
    simp only [ecosystemJacobian_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hpms
    norm_num at hpms
  · rw [isHurwitzStable_ecosystemJacobian_upper_iff 2.8125 0.45 0.11 1 0.8 0.05
      (by norm_num) (by norm_num : (2 : ℝ) * 0.45 < 2.8125)]
    have hv1 : 1 < (waterPlantEqUpper 2.8125 0.45).2 :=
      (upper_eq_props (by norm_num : (0 : ℝ) < 0.45) (by norm_num : (2 : ℝ) * 0.45 < 2.8125)).2.1
    have hden : 0 < (waterPlantEqUpper 2.8125 0.45).2 + 1 := by linarith
    rintro ⟨_, hlt⟩
    have hmul := (div_lt_iff₀ hden).mp hlt
    have hv1_gt : (25 / 19 : ℝ) < (waterPlantEqUpper 2.8125 0.45).2 := by
      rw [waterPlantEqUpper_def]; dsimp only
      have hsqrt_gt : (2.6 : ℝ) < Real.sqrt ((2.8125 : ℝ) ^ 2 - 4 * 0.45 ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.6)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsub_pos : 0 < 2.8125 - Real.sqrt ((2.8125 : ℝ) ^ 2 - 4 * 0.45 ^ 2) :=
        (disc_sqrt_bounds (by norm_num : (0 : ℝ) < 0.45) (by norm_num)).1
      rw [div_lt_div_iff₀ (by norm_num) hsub_pos]; linarith
    linarith

/-- Between `γ = 0.1` (left of the magenta Hopf surface in Fig. 1) and `γ = 0.11` (right of the
Hopf surface), at the baseline `α = 2.8125`, `β = 0.45`, `h = 1`, `μ = 0.8`, `η = 0.05`, there
exists a Hopf bifurcation parameter `γ_H ∈ (0.1, 0.11)` at which `(u_*, v_*, w_*)` is strictly
positive and the three-species Jacobian admits a purely imaginary eigenvalue. -/
theorem exists_hopf_bifurcation_between_01_011 :
    ∃ γ ∈ Set.Ioo (0.1 : ℝ) 0.11,
      0 < ecosystemInteriorU 2.8125 γ 1 0.8 0.05 ∧
      0 < ecosystemInteriorV γ 1 0.8 0.05 ∧
      0 < ecosystemInteriorW 2.8125 0.45 γ 1 0.8 0.05 ∧
      ∃ z : ℂ, z.re = 0 ∧ 0 < z.im ∧
        aeval z (ecosystemJacobian 0.45 γ 1 0.8 0.05
          (ecosystemInteriorU 2.8125 γ 1 0.8 0.05)
          (ecosystemInteriorV γ 1 0.8 0.05)
          (ecosystemInteriorW 2.8125 0.45 γ 1 0.8 0.05)).charpoly = 0 := by
  let Jof : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun γ ↦
    ecosystemJacobian 0.45 γ 1 0.8 0.05
      (ecosystemInteriorU 2.8125 γ 1 0.8 0.05)
      (ecosystemInteriorV γ 1 0.8 0.05)
      (ecosystemInteriorW 2.8125 0.45 γ 1 0.8 0.05)
  let H : ℝ → ℝ := fun γ ↦ (Jof γ).trace * (Jof γ).principalMinorSum 2 - (Jof γ).det
  have hden_ne : ∀ γ ∈ Set.Icc (0.1 : ℝ) 0.11,
      0.8 * γ - 0.05 ≠ 0 ∧ (1 : ℝ) ^ 2 * 0.05 ^ 2 + (0.8 * γ - 0.05) ^ 2 ≠ 0 ∧
      ecosystemInteriorV γ 1 0.8 0.05 + 1 ≠ 0 := by
    intro γ ⟨hlo, _⟩
    have hd : 0 < 0.8 * γ - 0.05 := by linarith
    have hv : 0 < ecosystemInteriorV γ 1 0.8 0.05 := by
      simp only [ecosystemInteriorV_def]; positivity
    exact ⟨hd.ne', by positivity, by linarith⟩
  have hcont_v : ContinuousOn (fun γ ↦ ecosystemInteriorV γ 1 0.8 0.05) (Set.Icc 0.1 0.11) := by
    simp only [ecosystemInteriorV_def]
    exact continuousOn_const.div (by fun_prop) (fun γ hγ ↦ (hden_ne γ hγ).1)
  have hcont_u : ContinuousOn (fun γ ↦ ecosystemInteriorU 2.8125 γ 1 0.8 0.05)
      (Set.Icc 0.1 0.11) := by
    simp only [ecosystemInteriorU_def]
    exact (by fun_prop : ContinuousOn (fun γ : ℝ ↦ 2.8125 * (0.8 * γ - 0.05) ^ 2) _).div
      (by fun_prop) (fun γ hγ ↦ (hden_ne γ hγ).2.1)
  have hcont_w : ContinuousOn (fun γ ↦ ecosystemInteriorW 2.8125 0.45 γ 1 0.8 0.05)
      (Set.Icc 0.1 0.11) := by
    simp only [ecosystemInteriorW_def]
    exact ((continuousOn_const.sub hcont_u).sub (continuousOn_const.mul hcont_v)
      |>.const_mul 0.8).div_const 0.05
  have hcont_vh : ContinuousOn (fun γ ↦ ecosystemInteriorV γ 1 0.8 0.05 + 1) (Set.Icc 0.1 0.11) :=
    hcont_v.add continuousOn_const
  have hcont_entry : ∀ i j : Fin 3, ContinuousOn (fun γ ↦ Jof γ i j) (Set.Icc 0.1 0.11) := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ContinuousOn (fun γ ↦ -1 - (ecosystemInteriorV γ 1 0.8 0.05) ^ 2) _
      exact continuousOn_const.sub (hcont_v.pow 2)
    · change ContinuousOn (fun γ ↦ -2 * ecosystemInteriorU 2.8125 γ 1 0.8 0.05 *
        ecosystemInteriorV γ 1 0.8 0.05) _
      exact (continuousOn_const.mul hcont_u).mul hcont_v
    · change ContinuousOn (fun _ ↦ (0 : ℝ)) _; exact continuousOn_const
    · change ContinuousOn (fun γ ↦ (ecosystemInteriorV γ 1 0.8 0.05) ^ 2) _; exact hcont_v.pow 2
    · change ContinuousOn (fun γ ↦ 2 * ecosystemInteriorU 2.8125 γ 1 0.8 0.05 *
        ecosystemInteriorV γ 1 0.8 0.05 - 0.45 -
        γ * 1 * ecosystemInteriorW 2.8125 0.45 γ 1 0.8 0.05 /
          (ecosystemInteriorV γ 1 0.8 0.05 + 1) ^ 2) _
      exact (((continuousOn_const.mul hcont_u).mul hcont_v).sub continuousOn_const).sub
        (((continuousOn_id.mul continuousOn_const).mul hcont_w).div (hcont_vh.pow 2)
          (fun γ hγ ↦ pow_ne_zero 2 (hden_ne γ hγ).2.2))
    · change ContinuousOn (fun γ ↦ -γ * ecosystemInteriorV γ 1 0.8 0.05 /
        (ecosystemInteriorV γ 1 0.8 0.05 + 1)) _
      exact (continuousOn_id.neg.mul hcont_v).div hcont_vh (fun γ hγ ↦ (hden_ne γ hγ).2.2)
    · change ContinuousOn (fun _ ↦ (0 : ℝ)) _; exact continuousOn_const
    · change ContinuousOn (fun γ ↦ 0.8 * γ * 1 * ecosystemInteriorW 2.8125 0.45 γ 1 0.8 0.05 /
        (ecosystemInteriorV γ 1 0.8 0.05 + 1) ^ 2) _
      exact (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).mul hcont_w).div
        (hcont_vh.pow 2) (fun γ hγ ↦ pow_ne_zero 2 (hden_ne γ hγ).2.2)
    · change ContinuousOn (fun γ ↦ 0.8 * γ * ecosystemInteriorV γ 1 0.8 0.05 /
        (ecosystemInteriorV γ 1 0.8 0.05 + 1) - 0.05) _
      exact (((continuousOn_const.mul continuousOn_id).mul hcont_v).div hcont_vh
        (fun γ hγ ↦ (hden_ne γ hγ).2.2)).sub continuousOn_const
  have hcont_H : ContinuousOn H (Set.Icc 0.1 0.11) := by
    have htr_c : ContinuousOn (fun γ ↦ (Jof γ).trace) (Set.Icc 0.1 0.11) := by
      have h : (fun γ ↦ (Jof γ).trace) = fun γ ↦ Jof γ 0 0 + Jof γ 1 1 + Jof γ 2 2 := by
        ext γ; exact Matrix.trace_fin_three _
      rw [h]; exact ((hcont_entry 0 0).add (hcont_entry 1 1)).add (hcont_entry 2 2)
    have hpms_c : ContinuousOn (fun γ ↦ (Jof γ).principalMinorSum 2) (Set.Icc 0.1 0.11) := by
      have h : (fun γ ↦ (Jof γ).principalMinorSum 2) = fun γ ↦
          (Jof γ 0 0 * Jof γ 1 1 - Jof γ 0 1 * Jof γ 1 0) +
          (Jof γ 0 0 * Jof γ 2 2 - Jof γ 0 2 * Jof γ 2 0) +
          (Jof γ 1 1 * Jof γ 2 2 - Jof γ 1 2 * Jof γ 2 1) := by
        ext γ; exact Matrix.principalMinorSum_two_fin_three _
      rw [h]
      exact ((((hcont_entry 0 0).mul (hcont_entry 1 1)).sub
          ((hcont_entry 0 1).mul (hcont_entry 1 0))).add
        (((hcont_entry 0 0).mul (hcont_entry 2 2)).sub
          ((hcont_entry 0 2).mul (hcont_entry 2 0)))).add
        (((hcont_entry 1 1).mul (hcont_entry 2 2)).sub
          ((hcont_entry 1 2).mul (hcont_entry 2 1)))
    have hdet_c : ContinuousOn (fun γ ↦ (Jof γ).det) (Set.Icc 0.1 0.11) := by
      have h : (fun γ ↦ (Jof γ).det) = fun γ ↦
          Jof γ 0 0 * Jof γ 1 1 * Jof γ 2 2 - Jof γ 0 0 * Jof γ 1 2 * Jof γ 2 1 -
          Jof γ 0 1 * Jof γ 1 0 * Jof γ 2 2 + Jof γ 0 1 * Jof γ 1 2 * Jof γ 2 0 +
          Jof γ 0 2 * Jof γ 1 0 * Jof γ 2 1 - Jof γ 0 2 * Jof γ 1 1 * Jof γ 2 0 := by
        ext γ; exact Matrix.det_fin_three _
      rw [h]
      exact (((((((hcont_entry 0 0).mul (hcont_entry 1 1)).mul (hcont_entry 2 2)).sub
          (((hcont_entry 0 0).mul (hcont_entry 1 2)).mul (hcont_entry 2 1))).sub
          (((hcont_entry 0 1).mul (hcont_entry 1 0)).mul (hcont_entry 2 2))).add
          (((hcont_entry 0 1).mul (hcont_entry 1 2)).mul (hcont_entry 2 0))).add
          (((hcont_entry 0 2).mul (hcont_entry 1 0)).mul (hcont_entry 2 1))).sub
          (((hcont_entry 0 2).mul (hcont_entry 1 1)).mul (hcont_entry 2 0))
    exact (htr_c.mul hpms_c).sub hdet_c
  have hH_lo : H 0.1 < 0 := by
    have hu : ecosystemInteriorU 2.8125 0.1 1 0.8 0.05 = 405 / 544 := by
      simp only [ecosystemInteriorU_def]; norm_num
    have hv : ecosystemInteriorV 0.1 1 0.8 0.05 = 5 / 3 := by
      simp only [ecosystemInteriorV_def]; norm_num
    have hw : ecosystemInteriorW 2.8125 0.45 0.1 1 0.8 0.05 = 717 / 34 := by
      simp only [ecosystemInteriorW_def, hu, hv]; norm_num
    dsimp only [H, Jof]
    rw [hu, hv, hw, Matrix.trace_fin_three, Matrix.principalMinorSum_two_fin_three,
      Matrix.det_fin_three]
    simp only [ecosystemJacobian_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hH_hi : 0 < H 0.11 := by
    have hu : ecosystemInteriorU 2.8125 0.11 1 0.8 0.05 = 16245 / 15776 := by
      simp only [ecosystemInteriorU_def]; norm_num
    have hv : ecosystemInteriorV 0.11 1 0.8 0.05 = 25 / 19 := by
      simp only [ecosystemInteriorV_def]; norm_num
    have hw : ecosystemInteriorW 2.8125 0.45 0.11 1 0.8 0.05 = 356895 / 18734 := by
      simp only [ecosystemInteriorW_def, hu, hv]; norm_num
    dsimp only [H, Jof]
    rw [hu, hv, hw, Matrix.trace_fin_three, Matrix.principalMinorSum_two_fin_three,
      Matrix.det_fin_three]
    simp only [ecosystemJacobian_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  obtain ⟨γ, ⟨hγ_lo, hγ_hi⟩, hHγ⟩ :=
    intermediate_value_Icc (by norm_num : (0.1 : ℝ) ≤ 0.11) hcont_H ⟨hH_lo.le, hH_hi.le⟩
  have hγ_gt : (0.1 : ℝ) < γ := lt_of_le_of_ne hγ_lo (fun h ↦ by rw [← h] at hHγ; linarith)
  have hγ_lt : γ < (0.11 : ℝ) := lt_of_le_of_ne hγ_hi (fun h ↦ by rw [h] at hHγ; linarith)
  set u := ecosystemInteriorU 2.8125 γ 1 0.8 0.05
  set v := ecosystemInteriorV γ 1 0.8 0.05
  set w := ecosystemInteriorW 2.8125 0.45 γ 1 0.8 0.05
  have hd_pos : 0 < 0.8 * γ - 0.05 := by linarith
  have hv_lo : (25 / 19 : ℝ) ≤ v := by
    dsimp only [v]; rw [ecosystemInteriorV_def, div_le_div_iff₀ (by norm_num) hd_pos]; linarith
  have hv_hi : v ≤ (5 / 3 : ℝ) := by
    dsimp only [v]; rw [ecosystemInteriorV_def, div_le_div_iff₀ hd_pos (by norm_num)]; linarith
  have hv_pos : 0 < v := by linarith
  have hu_eq : u = 2.8125 / (1 + v ^ 2) := by
    dsimp only [u, v]; rw [ecosystemInteriorU_def, ecosystemInteriorV_def]
    field_simp [hd_pos.ne']; ring
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  have hu_le : u ≤ 2.8125 / (1 + (25 / 19 : ℝ) ^ 2) := by
    rw [hu_eq]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hw_pos : 0 < w := by
    dsimp only [w]; rw [ecosystemInteriorW_def]
    have hnum : 0 < 2.8125 - u - 0.45 * v := by linarith
    positivity
  have hJ22 : Jof γ 2 2 = 0 := by
    change 0.8 * γ * v / (v + 1) - 0.05 = 0
    have hv1 : v + 1 ≠ 0 := by linarith
    dsimp only [v] at hv1 ⊢; rw [ecosystemInteriorV_def] at hv1 ⊢
    field_simp [hd_pos.ne', hv1]; ring
  have hdet_neg : (Jof γ).det < 0 := by
    rw [Matrix.det_fin_three, hJ22]
    have h02 : Jof γ 0 2 = 0 := rfl
    have h20 : Jof γ 2 0 = 0 := rfl
    have h00 : Jof γ 0 0 = -1 - v ^ 2 := rfl
    have h12 : Jof γ 1 2 = -γ * v / (v + 1) := rfl
    have h21 : Jof γ 2 1 = 0.8 * γ * 1 * w / (v + 1) ^ 2 := rfl
    rw [h02, h20, h00, h12, h21]
    have hpos : 0 < (1 + v ^ 2) * (γ * v / (v + 1)) * (0.8 * γ * w / (v + 1) ^ 2) := by
      have : 0 < γ := by linarith
      have : 0 < v + 1 := by linarith
      positivity
    linarith [show (-1 - v ^ 2) * Jof γ 1 1 * 0 -
        (-1 - v ^ 2) * (-γ * v / (v + 1)) * (0.8 * γ * 1 * w / (v + 1) ^ 2) -
        Jof γ 0 1 * Jof γ 1 0 * 0 + Jof γ 0 1 * (-γ * v / (v + 1)) * 0 +
        0 * Jof γ 1 0 * (0.8 * γ * 1 * w / (v + 1) ^ 2) - 0 * Jof γ 1 1 * 0 =
        -((1 + v ^ 2) * (γ * v / (v + 1)) * (0.8 * γ * w / (v + 1) ^ 2)) by ring]
  have htr_neg : (Jof γ).trace < 0 := by
    rw [Matrix.trace_fin_three, hJ22]
    have h00 : Jof γ 0 0 = -1 - v ^ 2 := rfl
    have h11 : Jof γ 1 1 = 2 * u * v - 0.45 - γ * 1 * w / (v + 1) ^ 2 := rfl
    rw [h00, h11]
    have ham : 2 * u * v ≤ 2.8125 := by
      rw [hu_eq]
      have h1v : 0 < 1 + v ^ 2 := by positivity
      have hsq : 0 ≤ (v - 1) ^ 2 := sq_nonneg _
      have hle : 2 * v / (1 + v ^ 2) ≤ 1 := by rw [div_le_one h1v]; linarith
      have hrew : 2 * (2.8125 / (1 + v ^ 2)) * v = 2.8125 * (2 * v / (1 + v ^ 2)) := by ring
      rw [hrew]; nlinarith
    have hterm : 0 ≤ γ * 1 * w / (v + 1) ^ 2 := by
      have : 0 < γ := by linarith
      positivity
    nlinarith
  have hpms_pos : 0 < (Jof γ).principalMinorSum 2 := by
    dsimp only [H] at hHγ
    nlinarith
  have hhopf : (-(Jof γ).trace) * (Jof γ).principalMinorSum 2 = -(Jof γ).det := by
    dsimp only [H] at hHγ
    linarith
  exact ⟨γ, ⟨hγ_gt, hγ_lt⟩, hu_pos, hv_pos, hw_pos,
    hopf_bifurcation_at_interior 0.45 γ 1 0.8 0.05 u v w hpms_pos hhopf⟩

/-! ### 5. Role of Groundwater Diffusion on Flat Ground (`\ref{NDSTMV}`, Fig. 2) -/

private lemma det_ecosystemDiffMatrix_eq (β γ h μ η du dw u v w kSq : ℝ)
    (heq : μ * γ * v / (v + h) = η) :
    let b₁₁ : ℝ := -1 - v ^ 2
    let b₁₂ : ℝ := -2 * u * v
    let b₂₁ : ℝ := v ^ 2
    let b₂₂ : ℝ := 2 * u * v - β - γ * h * w / (v + h) ^ 2
    let b₂₃ : ℝ := -γ * v / (v + h)
    let b₃₂ : ℝ := μ * γ * h * w / (v + h) ^ 2
    (ecosystemDiffMatrix β γ h μ η du dw u v w kSq).det =
      -kSq * dw * (du * kSq ^ 2 - (du * b₂₂ + b₁₁) * kSq + (b₁₁ * b₂₂ - b₁₂ * b₂₁)) -
        (b₁₁ - kSq * du) * b₂₃ * b₃₂ := by
  set M := ecosystemDiffMatrix β γ h μ η du dw u v w kSq
  have h00 : M 0 0 = -1 - v ^ 2 - kSq * du := rfl
  have h01 : M 0 1 = -2 * u * v := by change -2 * u * v - kSq * 0 = _; ring
  have h02 : M 0 2 = 0 := by change (0 : ℝ) - kSq * 0 = _; ring
  have h10 : M 1 0 = v ^ 2 := by change v ^ 2 - kSq * 0 = _; ring
  have h11 : M 1 1 = 2 * u * v - β - γ * h * w / (v + h) ^ 2 - kSq := by
    change 2 * u * v - β - γ * h * w / (v + h) ^ 2 - kSq * 1 = _; ring
  have h12 : M 1 2 = -γ * v / (v + h) := by change -γ * v / (v + h) - kSq * 0 = _; ring
  have h20 : M 2 0 = 0 := by change (0 : ℝ) - kSq * 0 = _; ring
  have h21 : M 2 1 = μ * γ * h * w / (v + h) ^ 2 := by
    change μ * γ * h * w / (v + h) ^ 2 - kSq * 0 = _; ring
  have h22 : M 2 2 = -kSq * dw := by
    change μ * γ * v / (v + h) - η - kSq * dw = _; rw [heq]; ring
  rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  dsimp only
  ring

/-- Without groundwater diffusion (`d_u = 0`), any interior state with `0 < v_*`, `0 < w_*`,
`0 < γ`, `0 < h`, `0 < μ`, `μ * γ * v_* / (v_* + h) = η`, and `0 ≤ b₁₁ * b₂₂ - b₁₂ * b₂₁` has
strictly negative dispersion determinant for all `d_w ≥ 0` and all wavenumbers `kSq = k² ≥ 0`,
ruling out stationary Turing bifurcations. -/
theorem det_ecosystemDiffMatrix_zero_du_neg (β γ h μ η dw uStar vStar wStar kSq : ℝ)
    (hv : 0 < vStar) (hw : 0 < wStar) (hγ : 0 < γ) (hh : 0 < h) (hμ : 0 < μ)
    (heq : μ * γ * vStar / (vStar + h) = η)
    (hminor :
      0 ≤ (-1 - vStar ^ 2) * (2 * uStar * vStar - β - γ * h * wStar / (vStar + h) ^ 2) -
        (-2 * uStar * vStar) * vStar ^ 2)
    (hdw : 0 ≤ dw) (hk : 0 ≤ kSq) :
    (ecosystemDiffMatrix β γ h μ η 0 dw uStar vStar wStar kSq).det < 0 := by
  rw [det_ecosystemDiffMatrix_eq β γ h μ η 0 dw uStar vStar wStar kSq heq]
  set Δ : ℝ :=
    (-1 - vStar ^ 2) * (2 * uStar * vStar - β - γ * h * wStar / (vStar + h) ^ 2) -
      (-2 * uStar * vStar) * vStar ^ 2
  set b₂₃ : ℝ := -γ * vStar / (vStar + h)
  set b₃₂ : ℝ := μ * γ * h * wStar / (vStar + h) ^ 2
  have hb₁₁ : -1 - vStar ^ 2 < 0 := by nlinarith [sq_nonneg vStar]
  have hb₂₃ : b₂₃ < 0 := div_neg_of_neg_of_pos (by nlinarith) (by linarith)
  have hb₃₂ : 0 < b₃₂ := by dsimp [b₃₂]; positivity
  have hterm1 : (-1 - vStar ^ 2) * dw * kSq ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hb₁₁.le hdw) (sq_nonneg kSq)
  have hterm2 : 0 ≤ dw * Δ * kSq := mul_nonneg (mul_nonneg hdw hminor) hk
  have hterm3 : -((-1 - vStar ^ 2) * b₂₃ * b₃₂) < 0 :=
    neg_lt_zero.mpr (mul_pos (mul_pos_of_neg_of_neg hb₁₁ hb₂₃) hb₃₂)
  have hexpand :
      -kSq * dw * (0 * kSq ^ 2 - (0 * (2 * uStar * vStar - β - γ * h * wStar / (vStar + h) ^ 2) +
        (-1 - vStar ^ 2)) * kSq + Δ) - (-1 - vStar ^ 2 - kSq * 0) * b₂₃ * b₃₂ =
      (-1 - vStar ^ 2) * dw * kSq ^ 2 - dw * Δ * kSq - (-1 - vStar ^ 2) * b₂₃ * b₃₂ := by ring
  linarith

/-- At the Fig. 2 baseline (`α = 2.8125`, `β = 0.45`, `γ = 0.1`, `h = 1`, `μ = 0.8`, `η = 0.05`),
when groundwater diffusion vanishes (`d_u = 0`), the coexisting steady state remains linearly
stable (`IsHurwitzStable`) for all herbivore diffusivities `d_w ≥ 0` and all wavenumbers
`kSq = k² ≥ 0`. -/
theorem fig2_baseline_zero_du_hurwitzStable (dw kSq : ℝ) (hdw : 0 ≤ dw) (hk : 0 ≤ kSq) :
    (ecosystemDiffMatrix 0.45 0.1 1 0.8 0.05 0 dw
      (ecosystemInteriorU 2.8125 0.1 1 0.8 0.05)
      (ecosystemInteriorV 0.1 1 0.8 0.05)
      (ecosystemInteriorW 2.8125 0.45 0.1 1 0.8 0.05) kSq).IsHurwitzStable := by
  have hu_val : ecosystemInteriorU 2.8125 0.1 1 0.8 0.05 = 405 / 544 := by
    simp only [ecosystemInteriorU_def]; norm_num
  have hv_val : ecosystemInteriorV 0.1 1 0.8 0.05 = 5 / 3 := by
    simp only [ecosystemInteriorV_def]; norm_num
  have hw_val : ecosystemInteriorW 2.8125 0.45 0.1 1 0.8 0.05 = 717 / 34 := by
    simp only [ecosystemInteriorW_def, hu_val, hv_val]; norm_num
  rw [hu_val, hv_val, hw_val, Matrix.isHurwitzStable_fin_three_iff_minimal]
  set M := ecosystemDiffMatrix 0.45 0.1 1 0.8 0.05 0 dw (405 / 544) (5 / 3) (717 / 34) kSq
  have h00 : M 0 0 = -34 / 9 := by
    change -1 - (5 / 3) ^ 2 - kSq * 0 = _; norm_num
  have h01 : M 0 1 = -675 / 272 := by
    change -2 * (405 / 544) * (5 / 3) - kSq * 0 = _; norm_num
  have h02 : M 0 2 = 0 := by change (0 : ℝ) - kSq * 0 = _; ring
  have h10 : M 1 0 = 25 / 9 := by
    change (5 / 3) ^ 2 - kSq * 0 = _; norm_num
  have h11 : M 1 1 = 7551 / 4352 - kSq := by
    change 2 * (405 / 544) * (5 / 3) - 0.45 - 0.1 * 1 * (717 / 34) / (5 / 3 + 1) ^ 2 -
      kSq * 1 = _
    norm_num
  have h12 : M 1 2 = -1 / 16 := by
    change -0.1 * (5 / 3) / (5 / 3 + 1) - kSq * 0 = _; norm_num
  have h20 : M 2 0 = 0 := by change (0 : ℝ) - kSq * 0 = _; ring
  have h21 : M 2 1 = 6453 / 27200 := by
    change 0.8 * 0.1 * 1 * (717 / 34) / (5 / 3 + 1) ^ 2 - kSq * 0 = _; norm_num
  have h22 : M 2 2 = -kSq * dw := by
    change 0.8 * 0.1 * (5 / 3) / (5 / 3 + 1) - 0.05 - kSq * dw = _; norm_num
  have htr : M.trace = -80009 / 39168 - (1 + dw) * kSq := by
    rw [Matrix.trace_fin_three, h00, h11, h22]; ring
  have hpms :
      M.principalMinorSum 2 =
        153853 / 435200 + (34 / 9) * kSq + (80009 / 39168) * dw * kSq + dw * kSq ^ 2 := by
    rw [Matrix.principalMinorSum_two_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]; ring
  have hdet :
      M.det = -(34 / 9) * dw * kSq ^ 2 - (737 / 2176) * dw * kSq - 717 / 12800 := by
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]; ring
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ (1 + dw) * kSq := mul_nonneg (by linarith) hk
    linarith [htr]
  · have h1 : 0 ≤ (34 / 9) * dw * kSq ^ 2 := by positivity
    have h2 : 0 ≤ (737 / 2176) * dw * kSq := by positivity
    linarith [hdet]
  · rw [htr, hpms, hdet]
    have hdiff :
        (-80009 / 39168 - (1 + dw) * kSq) *
            (153853 / 435200 + (34 / 9) * kSq + (80009 / 39168) * dw * kSq + dw * kSq ^ 2) -
          (-(34 / 9) * dw * kSq ^ 2 - (737 / 2176) * dw * kSq - 717 / 12800) =
        -(11354787173 / 17045913600 + (284492693 / 35251200) * kSq +
          (6401440081 / 1534132224 + 6453 / 435200) * dw * kSq + (34 / 9) * kSq ^ 2 +
          (80009 / 19584) * dw * kSq ^ 2 + (80009 / 39168) * dw ^ 2 * kSq ^ 2 +
          dw * kSq ^ 3 + dw ^ 2 * kSq ^ 3) := by ring
    have h1 : 0 ≤ (284492693 / 35251200) * kSq := by positivity
    have h2 : 0 ≤ (6401440081 / 1534132224 + 6453 / 435200) * dw * kSq := by positivity
    have h3 : 0 ≤ (34 / 9) * kSq ^ 2 := by positivity
    have h4 : 0 ≤ (80009 / 19584) * dw * kSq ^ 2 := by positivity
    have h5 : 0 ≤ (80009 / 39168) * dw ^ 2 * kSq ^ 2 := by positivity
    have h6 : 0 ≤ dw * kSq ^ 3 := by positivity
    have h7 : 0 ≤ dw ^ 2 * kSq ^ 3 := by positivity
    linarith [hdiff]

/-- At the Fig. 2 baseline, groundwater diffusion `d_u = 500` destabilizes the coexisting steady
state even with zero herbivore diffusion (`d_w = 0`, contrasting with `d_u = 0`), and for
`d_w = 100` (Fig. 3(a)) yields a strictly positive dispersion determinant (`0 < det`) at
`k² = 1 / 10`, triggering stationary Turing patterns. -/
theorem fig2_baseline_high_du_turing_unstable :
    ∃ kSq : ℝ, 0 < kSq ∧
      ¬ (ecosystemDiffMatrix 0.45 0.1 1 0.8 0.05 500 0
        (ecosystemInteriorU 2.8125 0.1 1 0.8 0.05)
        (ecosystemInteriorV 0.1 1 0.8 0.05)
        (ecosystemInteriorW 2.8125 0.45 0.1 1 0.8 0.05) kSq).IsHurwitzStable ∧
      0 < (ecosystemDiffMatrix 0.45 0.1 1 0.8 0.05 500 100
        (ecosystemInteriorU 2.8125 0.1 1 0.8 0.05)
        (ecosystemInteriorV 0.1 1 0.8 0.05)
        (ecosystemInteriorW 2.8125 0.45 0.1 1 0.8 0.05) kSq).det := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  have hu_val : ecosystemInteriorU 2.8125 0.1 1 0.8 0.05 = 405 / 544 := by
    simp only [ecosystemInteriorU_def]; norm_num
  have hv_val : ecosystemInteriorV 0.1 1 0.8 0.05 = 5 / 3 := by
    simp only [ecosystemInteriorV_def]; norm_num
  have hw_val : ecosystemInteriorW 2.8125 0.45 0.1 1 0.8 0.05 = 717 / 34 := by
    simp only [ecosystemInteriorW_def, hu_val, hv_val]; norm_num
  rw [hu_val, hv_val, hw_val]
  refine ⟨fun hstab ↦ ?_, ?_⟩
  · rw [Matrix.isHurwitzStable_fin_three_iff] at hstab
    obtain ⟨_, hpms, _, _⟩ := hstab
    set M0 :=
      ecosystemDiffMatrix 0.45 0.1 1 0.8 5e-2 500 0 (405 / 544) (5 / 3) (717 / 34) (1 / 10 : ℝ)
    have h00 : M0 0 0 = -484 / 9 := by
      change -1 - (5 / 3) ^ 2 - (1 / 10 : ℝ) * 500 = _; norm_num
    have h01 : M0 0 1 = -675 / 272 := by
      change -2 * (405 / 544) * (5 / 3) - (1 / 10 : ℝ) * 0 = _; norm_num
    have h02 : M0 0 2 = 0 := by change (0 : ℝ) - (1 / 10 : ℝ) * 0 = _; ring
    have h10 : M0 1 0 = 25 / 9 := by change (5 / 3) ^ 2 - (1 / 10 : ℝ) * 0 = _; norm_num
    have h11 : M0 1 1 = 35579 / 21760 := by
      change 2 * (405 / 544) * (5 / 3) - 0.45 - 0.1 * 1 * (717 / 34) / (5 / 3 + 1) ^ 2 -
        (1 / 10 : ℝ) * 1 = _
      norm_num
    have h12 : M0 1 2 = -1 / 16 := by
      change -0.1 * (5 / 3) / (5 / 3 + 1) - (1 / 10 : ℝ) * 0 = _; norm_num
    have h20 : M0 2 0 = 0 := by change (0 : ℝ) - (1 / 10 : ℝ) * 0 = _; ring
    have h21 : M0 2 1 = 6453 / 27200 := by
      change 0.8 * 0.1 * 1 * (717 / 34) / (5 / 3 + 1) ^ 2 - (1 / 10 : ℝ) * 0 = _; norm_num
    have h22 : M0 2 2 = 0 := by
      change 0.8 * 0.1 * (5 / 3) / (5 / 3 + 1) - 5e-2 - (1 / 10 : ℝ) * 0 = _; norm_num
    rw [Matrix.principalMinorSum_two_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22] at hpms
    norm_num at hpms
  · rw [det_ecosystemDiffMatrix_eq 0.45 0.1 1 0.8 5e-2 500 100
      (405 / 544) (5 / 3) (717 / 34) (1 / 10) (by norm_num)]
    norm_num

end Papers.arxiv_2311_01648
