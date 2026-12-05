module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Bolbot, Dimitrios Mitsotakis,
   Athanasios E. Tzavaras, "Dispersive shocks in diffusive-dispersive approximations of
   elasticity and quantum-hydrodynamics", arXiv:2301.00197, https://arxiv.org/abs/2301.00197.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00197.WeakFrictionWellBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small-Energy Quarter-Cycle Bounds and Discrete Exponential Decay

Formalizes the small-energy decay analysis of Section 3.2 (`mod-disp.tex` lines 1117–1129):

1. Quarter-cycle phase-plane comparison bounds via `arctan` (`arctan_quarter_cycle_after_root`,
   `arctan_quarter_cycle_before_root`).
2. Half-cycle time bounds and energy contraction (`half_cycle_small_energy_bounds`).
3. Full small-energy discrete cycle exponential decay (`bistable_small_energy_cycle_decay`).
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-- Quarter-cycle upper time bound `(q - t_star) ≤ π / (2 √m)` after a crossing `u(t_star) = uᵣ`. -/
theorem arctan_quarter_cycle_after_root {φ : ℝ → ℝ} {uᵣ c m p t_star q sgn : ℝ}
    {u : ℝ → ℝ} (hc : 0 ≤ c) (hm : 0 < m) (hp : p < t_star) (hq : t_star < q)
    (hsgn : sgn ^ 2 = 1) (hu : ODE.IsDampedSecondOrderSolution φ c u)
    (hpos_d : ∀ t ∈ Ioo p q, 0 < sgn * deriv u t) (hroot : u t_star = uᵣ)
    (hforce : ∀ t ∈ Icc t_star q, m * (u t - uᵣ) ^ 2 ≤ (u t - uᵣ) * φ (u t)) :
    q - t_star ≤ Real.pi / (2 * Real.sqrt m) := by
  let rm := Real.sqrt m
  have hrm : 0 < rm := Real.sqrt_pos.mpr hm
  have hrm_sq : rm ^ 2 = m := Real.sq_sqrt hm.le
  let w : ℝ → ℝ := fun t ↦ sgn * (u t - uᵣ)
  let dw : ℝ → ℝ := fun t ↦ sgn * deriv u t
  have hw_d : ∀ t, HasDerivAt w (dw t) t := fun t ↦
    ((hu.hasDerivAt t).sub_const uᵣ).const_mul sgn
  have hdw_d : ∀ t, HasDerivAt dw (-c * dw t - sgn * φ (u t)) t := fun t ↦
    ((hu.hasDerivAt_deriv t).const_mul sgn).congr_deriv (by dsimp [dw]; ring)
  have hw_mono : StrictMonoOn w (Icc t_star q) := strictMonoOn_of_deriv_pos (convex_Icc t_star q)
    (fun t _ ↦ (hw_d t).continuousAt.continuousWithinAt) fun t ht ↦ by
      have ht' : t ∈ Ioo t_star q := interior_Icc (a := t_star) (b := q) ▸ ht
      rw [(hw_d t).deriv]
      exact hpos_d t ⟨hp.trans ht'.1, ht'.2⟩
  have hw_nn : ∀ t ∈ Icc t_star q, 0 ≤ w t := fun t ht ↦ by
    have h0 : w t_star = 0 := by simp [w, hroot]
    exact h0 ▸ hw_mono.monotoneOn (left_mem_Icc.mpr hq.le) ht ht.1
  by_contra hbig; push Not at hbig
  let S := (t_star + Real.pi / (2 * rm) + q) / 2
  have hS_gt : t_star < S := by
    have hp_pos : 0 < Real.pi / (2 * rm) := div_pos Real.pi_pos (by positivity)
    dsimp [S]; linarith
  have hS_lt : S < q := by dsimp [S]; linarith
  have hS_pi : Real.pi / (2 * rm) < S - t_star := by dsimp [S]; linarith
  let r : ℝ → ℝ := fun t ↦ rm * w t / dw t
  let g : ℝ → ℝ := fun t ↦ Real.arctan (r t) - rm * t
  have hdw_pos : ∀ t ∈ Icc t_star S, 0 < dw t := fun t ht ↦
    hpos_d t ⟨hp.trans_le ht.1, ht.2.trans_lt hS_lt⟩
  have hg_mono : MonotoneOn g (Icc t_star S) := monotoneOn_of_deriv_nonneg (convex_Icc t_star S)
    (fun t ht ↦ (((((hw_d t).const_mul rm).div (hdw_d t) (hdw_pos t ht).ne').arctan).sub
      ((hasDerivAt_id' t).const_mul rm)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (((((hw_d t).const_mul rm).div (hdw_d t)
        (hdw_pos t (interior_subset ht)).ne').arctan).sub
      ((hasDerivAt_id' t).const_mul rm)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht' := interior_subset ht
      have hr_d : HasDerivAt r
          ((rm * dw t * dw t - rm * w t * (-c * dw t - sgn * φ (u t))) / (dw t) ^ 2) t :=
        ((hw_d t).const_mul rm).div (hdw_d t) (hdw_pos t ht').ne'
      have hg_d : HasDerivAt g
          (1 / (1 + (r t) ^ 2) *
            ((rm * dw t * dw t - rm * w t * (-c * dw t - sgn * φ (u t))) / (dw t) ^ 2) -
              rm * 1) t :=
        (hr_d.arctan).sub ((hasDerivAt_id' t).const_mul rm)
      rw [hg_d.deriv, mul_one]
      have hdw_sq : 0 < (dw t) ^ 2 := sq_pos_of_pos (hdw_pos t ht')
      have hden_pos : 0 < (dw t) ^ 2 + m * (w t) ^ 2 := by positivity
      have h1r : 1 + (r t) ^ 2 = ((dw t) ^ 2 + m * (w t) ^ 2) / (dw t) ^ 2 := by
        dsimp [r]; rw [div_pow, mul_pow, hrm_sq, one_add_div hdw_sq.ne']
      have hf_t : m * (w t) ^ 2 ≤ w t * (sgn * φ (u t)) := by
        have hf0 := hforce t ⟨ht'.1, ht'.2.trans hS_lt.le⟩
        have hwsq : (w t) ^ 2 = (u t - uᵣ) ^ 2 := by
          dsimp [w]; rw [mul_pow, hsgn, one_mul]
        have hwφ : w t * (sgn * φ (u t)) = (u t - uᵣ) * φ (u t) := by
          dsimp [w]; calc sgn * (u t - uᵣ) * (sgn * φ (u t))
              = sgn ^ 2 * ((u t - uᵣ) * φ (u t)) := by ring
            _ = (u t - uᵣ) * φ (u t) := by rw [hsgn, one_mul]
        rw [hwsq, hwφ]; exact hf0
      have hnum_ge : rm * ((dw t) ^ 2 + m * (w t) ^ 2) ≤
          rm * (dw t * dw t + w t * (c * dw t + sgn * φ (u t))) := by
        refine mul_le_mul_of_nonneg_left ?_ hrm.le
        have hc_nn : 0 ≤ c * (w t * dw t) :=
          mul_nonneg hc (mul_nonneg (hw_nn t ⟨ht'.1, ht'.2.trans hS_lt.le⟩) (hdw_pos t ht').le)
        nlinarith
      have hquot_ge : rm ≤ (1 / (1 + (r t) ^ 2)) *
          ((rm * dw t * dw t - rm * w t * (-c * dw t - sgn * φ (u t))) / (dw t) ^ 2) := by
        rw [h1r, one_div_div]
        have heq : ((dw t) ^ 2 / ((dw t) ^ 2 + m * (w t) ^ 2)) *
            ((rm * dw t * dw t - rm * w t * (-c * dw t - sgn * φ (u t))) / (dw t) ^ 2) =
            (rm * (dw t * dw t + w t * (c * dw t + sgn * φ (u t)))) /
              ((dw t) ^ 2 + m * (w t) ^ 2) := by
          field_simp [(hdw_pos t ht').ne', hden_pos.ne']; ring
        rw [heq, le_div_iff₀ hden_pos]; linarith
      linarith
  have hle := hg_mono (left_mem_Icc.mpr hS_gt.le) (right_mem_Icc.mpr hS_gt.le) hS_gt.le
  have hg0 : g t_star = -(rm * t_star) := by simp [g, r, w, hroot]
  have harc := Real.arctan_lt_pi_div_two (r S)
  change g t_star ≤ g S at hle
  rw [hg0] at hle
  dsimp [g] at hle
  have hrm_pi : rm * (S - t_star) < Real.pi / 2 := by linarith
  have hpi_lt : Real.pi / 2 < rm * (S - t_star) := by
    have hmul := mul_lt_mul_of_pos_left hS_pi hrm
    have hlhs : rm * (Real.pi / (2 * rm)) = Real.pi / 2 := by field_simp [hrm.ne']
    linarith
  linarith

private lemma arctan_quarter_cycle_before_root {φ : ℝ → ℝ} {uᵣ c m p t_star q sgn : ℝ}
    {u : ℝ → ℝ} (hc_sq : c ^ 2 ≤ m) (hm : 0 < m) (hp : p < t_star) (hq : t_star < q)
    (hsgn : sgn ^ 2 = 1) (hu : ODE.IsDampedSecondOrderSolution φ c u)
    (hdp : 0 ≤ sgn * deriv u p) (hpos_d : ∀ t ∈ Ioo p q, 0 < sgn * deriv u t)
    (hroot : u t_star = uᵣ)
    (hforce : ∀ t ∈ Icc p t_star, m * (u t - uᵣ) ^ 2 ≤ (u t - uᵣ) * φ (u t)) :
    t_star - p ≤ Real.pi / Real.sqrt m := by
  let rm := Real.sqrt m
  have hrm : 0 < rm := Real.sqrt_pos.mpr hm
  have hrm_sq : rm ^ 2 = m := Real.sq_sqrt hm.le
  let w : ℝ → ℝ := fun t ↦ sgn * (u t - uᵣ)
  let dw : ℝ → ℝ := fun t ↦ sgn * deriv u t
  have hw_d : ∀ t, HasDerivAt w (dw t) t := fun t ↦
    ((hu.hasDerivAt t).sub_const uᵣ).const_mul sgn
  have hdw_d : ∀ t, HasDerivAt dw (-c * dw t - sgn * φ (u t)) t := fun t ↦
    ((hu.hasDerivAt_deriv t).const_mul sgn).congr_deriv (by dsimp [dw]; ring)
  have hw_mono : StrictMonoOn w (Icc p t_star) := strictMonoOn_of_deriv_pos (convex_Icc p t_star)
    (fun t _ ↦ (hw_d t).continuousAt.continuousWithinAt) fun t ht ↦ by
      have ht' : t ∈ Ioo p t_star := interior_Icc (a := p) (b := t_star) ▸ ht
      rw [(hw_d t).deriv]
      exact hpos_d t ⟨ht'.1, ht'.2.trans hq⟩
  have hw_neg : ∀ t ∈ Ico p t_star, w t < 0 := fun t ht ↦ by
    have h0 : w t_star = 0 := by simp [w, hroot]
    exact h0 ▸ hw_mono ⟨ht.1, ht.2.le⟩ (right_mem_Icc.mpr hp.le) ht.2
  by_contra hbig; push Not at hbig
  let S := (p + Real.pi / rm + t_star) / 2
  have hS_gt : p < S := by
    have hp_pos : 0 < Real.pi / rm := div_pos Real.pi_pos hrm
    dsimp [S]; linarith
  have hS_lt : S < t_star := by dsimp [S]; linarith
  have hS_pi : Real.pi / rm < S - p := by dsimp [S]; linarith
  let r : ℝ → ℝ := fun t ↦ dw t / (rm * w t)
  let g : ℝ → ℝ := fun t ↦ Real.arctan (r t) + (rm / 2) * t
  have hw_ne : ∀ t ∈ Icc p S, rm * w t ≠ 0 := fun t ht ↦
    mul_ne_zero hrm.ne' (hw_neg t ⟨ht.1, ht.2.trans_lt hS_lt⟩).ne
  have hg_anti : AntitoneOn g (Icc p S) := antitoneOn_of_deriv_nonpos (convex_Icc p S)
    (fun t ht ↦ ((((hdw_d t).div ((hw_d t).const_mul rm) (hw_ne t ht)).arctan).add
      ((hasDerivAt_id' t).const_mul (rm / 2))).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((((hdw_d t).div ((hw_d t).const_mul rm)
        (hw_ne t (interior_subset ht))).arctan).add
      ((hasDerivAt_id' t).const_mul (rm / 2))).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht' := interior_subset ht
      have hr_d : HasDerivAt r
          (((-c * dw t - sgn * φ (u t)) * (rm * w t) - dw t * (rm * dw t)) / (rm * w t) ^ 2) t :=
        (hdw_d t).div ((hw_d t).const_mul rm) (hw_ne t ht')
      have hg_d : HasDerivAt g
          (1 / (1 + (r t) ^ 2) *
            (((-c * dw t - sgn * φ (u t)) * (rm * w t) - dw t * (rm * dw t)) / (rm * w t) ^ 2) +
              (rm / 2) * 1) t :=
        (hr_d.arctan).add ((hasDerivAt_id' t).const_mul (rm / 2))
      rw [hg_d.deriv, mul_one]
      have hw_t_neg : w t < 0 := hw_neg t ⟨ht'.1, ht'.2.trans_lt hS_lt⟩
      have hden_w : 0 < m * (w t) ^ 2 := mul_pos hm (sq_pos_of_neg hw_t_neg)
      have hden_pos : 0 < m * (w t) ^ 2 + (dw t) ^ 2 := by positivity
      have hrmw_sq : (rm * w t) ^ 2 = m * (w t) ^ 2 := by rw [mul_pow, hrm_sq]
      have h1r : 1 + (r t) ^ 2 = (m * (w t) ^ 2 + (dw t) ^ 2) / (m * (w t) ^ 2) := by
        dsimp [r]; rw [div_pow, hrmw_sq, one_add_div hden_w.ne']
      have hf_t : m * (w t) ^ 2 ≤ w t * (sgn * φ (u t)) := by
        have hf0 := hforce t ⟨ht'.1, ht'.2.trans hS_lt.le⟩
        have hwsq : (w t) ^ 2 = (u t - uᵣ) ^ 2 := by
          dsimp [w]; rw [mul_pow, hsgn, one_mul]
        have hwφ : w t * (sgn * φ (u t)) = (u t - uᵣ) * φ (u t) := by
          dsimp [w]; calc sgn * (u t - uᵣ) * (sgn * φ (u t))
              = sgn ^ 2 * ((u t - uᵣ) * φ (u t)) := by ring
            _ = (u t - uᵣ) * φ (u t) := by rw [hsgn, one_mul]
        rw [hwsq, hwφ]; exact hf0
      have hquad : (m * (w t) ^ 2 + (dw t) ^ 2) / 2 ≤
          c * dw t * w t + m * (w t) ^ 2 + (dw t) ^ 2 := by
        have hsq1 : 0 ≤ (dw t + c * w t) ^ 2 + (m - c ^ 2) * (w t) ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hc_sq) (sq_nonneg _))
        linarith [hsq1]
      have hnum_le : rm * (-c * dw t * w t - w t * (sgn * φ (u t)) - (dw t) ^ 2) ≤
          -(rm / 2) * (m * (w t) ^ 2 + (dw t) ^ 2) := by
        have h1 : -c * dw t * w t - w t * (sgn * φ (u t)) - (dw t) ^ 2 ≤
            -(m * (w t) ^ 2 + (dw t) ^ 2) / 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h1 hrm.le]
      have hquot_le : (1 / (1 + (r t) ^ 2)) *
          (((-c * dw t - sgn * φ (u t)) * (rm * w t) - dw t * (rm * dw t)) / (rm * w t) ^ 2) ≤
          -(rm / 2) := by
        rw [h1r, one_div_div, hrmw_sq]
        have heq : (m * (w t) ^ 2 / (m * (w t) ^ 2 + (dw t) ^ 2)) *
            (((-c * dw t - sgn * φ (u t)) * (rm * w t) - dw t * (rm * dw t)) /
              (m * (w t) ^ 2)) =
            (rm * (-c * dw t * w t - w t * (sgn * φ (u t)) - (dw t) ^ 2)) /
              (m * (w t) ^ 2 + (dw t) ^ 2) := by
          field_simp [hm.ne', hw_t_neg.ne, hden_pos.ne']
        rw [heq, div_le_iff₀ hden_pos]; linarith
      linarith
  have hle := hg_anti (left_mem_Icc.mpr hS_gt.le) (right_mem_Icc.mpr hS_gt.le) hS_gt.le
  have hrp_le : r p ≤ 0 := div_nonpos_of_nonneg_of_nonpos hdp
    (mul_nonpos_of_nonneg_of_nonpos hrm.le (hw_neg p (left_mem_Ico.mpr hp)).le)
  have harcp_le : Real.arctan (r p) ≤ 0 := Real.arctan_le_zero.mpr hrp_le
  have harcS : -(Real.pi / 2) < Real.arctan (r S) := Real.neg_pi_div_two_lt_arctan (r S)
  dsimp [g] at hle
  have hrm_pi : (rm / 2) * (S - p) < Real.pi / 2 := by linarith
  have hpi_lt : Real.pi / 2 < (rm / 2) * (S - p) := by
    have := mul_lt_mul_of_pos_left hS_pi (half_pos hrm)
    have hrhs : (rm / 2) * (Real.pi / rm) = Real.pi / 2 := by field_simp [hrm.ne']
    linarith
  linarith

private lemma half_cycle_small_energy_bounds {φ : ℝ → ℝ} {U : Set ℝ}
    {uₗ uᵣ u_s a b m M c p q sgn : ℝ} {u : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 < c) (hc_sq : c ^ 2 ≤ m)
    (hm : 0 < m) (hmM : m ≤ M) (ha : uₗ ≤ a) (hb : b ≤ u_s)
    (hquad : ∀ u ∈ Icc a b, (m / 2) * (u - uᵣ) ^ 2 ≤ bistablePotential φ uᵣ u ∧
      bistablePotential φ uᵣ u ≤ (M / 2) * (u - uᵣ) ^ 2 ∧ m * (u - uᵣ) ^ 2 ≤ (u - uᵣ) * φ u)
    (hu : ODE.IsDampedSecondOrderSolution φ c u)
    (hu_mem : ∀ t ∈ Icc p q, u t ∈ Icc a b) (hpq : p < q) (hsgn : sgn ^ 2 = 1)
    (hdp : deriv u p = 0) (_hdq : deriv u q = 0)
    (hpos_d : ∀ t ∈ Ioo p q, 0 < sgn * deriv u t)
    (hup : sgn * (u p - uᵣ) < 0) (huq : 0 < sgn * (u q - uᵣ)) :
    1 / Real.sqrt M ≤ q - p ∧ q - p ≤ 3 * Real.pi / (2 * Real.sqrt m) ∧
      bistableEnergy φ uᵣ (u q) (deriv u q) ≤
        bistableEnergy φ uᵣ (u p) (deriv u p) *
          (1 - (8 * m / (9 * Real.pi ^ 2 * M)) * c * (q - p)) := by
  let E : ℝ → ℝ := fun t ↦ bistableEnergy φ uᵣ (u t) (deriv u t)
  have hE_anti : ∀ t₁ t₂, p ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ q → E t₂ ≤ E t₁ := fun t₁ t₂ h1 h12 h2 ↦
    bistableEnergy_antitone_on hU_open hU_sub hφ.continuousOn h.lt_mid.le h.lt_barrier.le
      hc.le h12 (hu.on (Icc t₁ t₂))
      fun t ht ↦ Icc_subset_Icc ha hb (hu_mem t ⟨h1.trans ht.1, ht.2.trans h2⟩)
  have hsub_pq : E q - E p = -c * ∫ t in p..q, (deriv u t) ^ 2 :=
    bistableEnergy_sub_eq_on hU_open hU_sub hφ.continuousOn h.lt_mid.le h.lt_barrier.le
      (by rw [uIcc_of_le hpq.le]; exact hu.on (Icc p q))
      fun t ht ↦ Icc_subset_Icc ha hb (hu_mem t (by rwa [uIcc_of_le hpq.le] at ht))
  have hsgn_ne : sgn ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hsgn; norm_num at hsgn
  let w : ℝ → ℝ := fun t ↦ sgn * (u t - uᵣ)
  have hw_cont : ContinuousOn w (Icc p q) :=
    (continuous_const.mul (hu.continuous.sub continuous_const)).continuousOn
  obtain ⟨t_star, ht_mem, ht_w0⟩ := intermediate_value_Ioo hpq.le hw_cont ⟨hup, huq⟩
  have ht_root : u t_star = uᵣ := by
    have h0 := mul_eq_zero.mp (ht_w0 : sgn * (u t_star - uᵣ) = 0)
    linarith [h0.resolve_left hsgn_ne]
  have hdt1 := arctan_quarter_cycle_before_root hc_sq hm ht_mem.1 ht_mem.2 hsgn hu
    (by simp [hdp]) hpos_d ht_root
    fun t ht ↦ (hquad (u t) (hu_mem t ⟨ht.1, ht.2.trans ht_mem.2.le⟩)).2.2
  have hdt2 := arctan_quarter_cycle_after_root hc.le hm ht_mem.1 ht_mem.2 hsgn hu
    hpos_d ht_root
    fun t ht ↦ (hquad (u t) (hu_mem t ⟨ht_mem.1.le.trans ht.1, ht.2⟩)).2.2
  have hqp_ub : q - p ≤ 3 * Real.pi / (2 * Real.sqrt m) := by
    have h1 : t_star - p + (q - t_star) = q - p := by ring
    linarith [show Real.pi / Real.sqrt m + Real.pi / (2 * Real.sqrt m) =
      3 * Real.pi / (2 * Real.sqrt m) by ring]
  have hEp_pos : 0 < E p := by
    have hne : u p ≠ uᵣ := fun h0 ↦ by simp [h0] at hup
    dsimp [E]; rw [bistableEnergy_apply, hdp]
    have hq0 := (hquad (u p) (hu_mem p (left_mem_Icc.mpr hpq.le))).1
    have hsq : 0 < (u p - uᵣ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
  have hEp_ub : E p ≤ (M / 2) * (u p - uᵣ) ^ 2 := by
    dsimp [E]; rw [bistableEnergy_apply, hdp, zero_pow two_ne_zero, zero_div, zero_add]
    exact (hquad (u p) (hu_mem p (left_mem_Icc.mpr hpq.le))).2.1
  have hvel_ub : ∀ t ∈ Icc p t_star, |deriv u t| ≤ Real.sqrt (2 * E p) := fun t ht ↦ by
    have hEt := hE_anti p t le_rfl ht.1 (ht.2.trans ht_mem.2.le)
    have hΦ := bistablePotential_nonneg_of_mem_Icc h (hφ.continuousOn.mono hU_sub)
      (Icc_subset_Icc ha hb (hu_mem t ⟨ht.1, ht.2.trans ht_mem.2.le⟩))
    dsimp [E] at hEt; rw [bistableEnergy_apply] at hEt
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hu_diff_lb : Real.sqrt (2 * E p / M) ≤ |u t_star - u p| := by
    rw [ht_root, ← Real.sqrt_sq_eq_abs, show (uᵣ - u p) ^ 2 = (u p - uᵣ) ^ 2 by ring]
    exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ (hm.trans_le hmM)]; linarith)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) ht_mem.1
    hu.continuous.continuousOn fun t _ ↦ hu.hasDerivAt t
  have hmvt : |u t_star - u p| ≤ Real.sqrt (2 * E p) * (t_star - p) := by
    have heq : u t_star - u p = deriv u ξ * (t_star - p) :=
      (div_eq_iff (sub_pos.mpr ht_mem.1).ne').mp hslope.symm
    rw [heq, abs_mul, abs_of_pos (sub_pos.mpr ht_mem.1)]
    exact mul_le_mul_of_nonneg_right (hvel_ub ξ ⟨hξ.1.le, hξ.2.le⟩) (sub_pos.mpr ht_mem.1).le
  have htp_lb : 1 / Real.sqrt M ≤ t_star - p := by
    have hM_pos : 0 < M := hm.trans_le hmM
    have hrt_mul : Real.sqrt (2 * E p / M) * Real.sqrt M = Real.sqrt (2 * E p) := by
      rw [Real.sqrt_div (by linarith), div_mul_cancel₀ _ (Real.sqrt_pos.mpr hM_pos).ne']
    have h1 : Real.sqrt (2 * E p) * (1 / Real.sqrt M) ≤ Real.sqrt (2 * E p) * (t_star - p) := by
      calc Real.sqrt (2 * E p) * (1 / Real.sqrt M)
          = (Real.sqrt (2 * E p / M) * Real.sqrt M) * (1 / Real.sqrt M) := by rw [hrt_mul]
        _ = Real.sqrt (2 * E p / M) := by
            rw [mul_assoc, mul_one_div_cancel (Real.sqrt_pos.mpr hM_pos).ne', mul_one]
        _ ≤ |u t_star - u p| := hu_diff_lb
        _ ≤ Real.sqrt (2 * E p) * (t_star - p) := hmvt
    exact le_of_mul_le_mul_left h1 (Real.sqrt_pos.mpr (by linarith))
  have hqp_lb : 1 / Real.sqrt M ≤ q - p := htp_lb.trans (by linarith [ht_mem.2])
  have hint_pt : (u t_star - u p) ^ 2 / (t_star - p) ≤ ∫ t in p..t_star, (deriv u t) ^ 2 :=
    integral_sq_deriv_ge_div_sub_env ht_mem.1 (fun t _ ↦ hu.hasDerivAt t)
      hu.continuous_deriv.continuousOn
  have hi_split := intervalIntegral.integral_add_adjacent_intervals
    ((hu.continuous_deriv.pow 2).intervalIntegrable (μ := volume) p t_star)
    ((hu.continuous_deriv.pow 2).intervalIntegrable (μ := volume) t_star q)
  have hi_nn := intervalIntegral.integral_nonneg (μ := volume) ht_mem.2.le
    fun t _ ↦ sq_nonneg (deriv u t)
  have hint_pq : 2 * E p / (M * (q - p)) ≤ ∫ t in p..q, (deriv u t) ^ 2 := by
    have hM_pos : 0 < M := hm.trans_le hmM
    have hnum : 2 * E p / M ≤ (u t_star - u p) ^ 2 := by
      rw [ht_root, show (uᵣ - u p) ^ 2 = (u p - uᵣ) ^ 2 by ring, div_le_iff₀ hM_pos]; linarith
    have hstep1 : 2 * E p / (M * (q - p)) ≤ (u t_star - u p) ^ 2 / (t_star - p) := by
      rw [← div_div]
      exact (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr ht_mem.1)
        (by linarith [ht_mem.2])).trans (div_le_div_of_nonneg_right hnum (sub_pos.mpr ht_mem.1).le)
    change (∫ t in p..t_star, (deriv u t) ^ 2) + ∫ t in t_star..q, (deriv u t) ^ 2 =
      ∫ t in p..q, (deriv u t) ^ 2 at hi_split
    linarith [hstep1, hint_pt, hi_split, hi_nn]
  have hT_sq : (q - p) / (3 * Real.pi / (2 * Real.sqrt m)) ^ 2 ≤ 1 / (q - p) := by
    have hTpos : 0 < 3 * Real.pi / (2 * Real.sqrt m) := by positivity
    rw [div_le_div_iff₀ (sq_pos_of_pos hTpos) (sub_pos.mpr hpq), one_mul, ← sq]
    exact sq_le_sq' (by linarith [sub_pos.mpr hpq, hTpos]) hqp_ub
  have hM_pos : 0 < M := hm.trans_le hmM
  have hcoef : (8 * m / (9 * Real.pi ^ 2 * M)) * (q - p) ≤ 2 / (M * (q - p)) := by
    have h2 : (8 * m / (9 * Real.pi ^ 2)) * (q - p) ≤ 2 / (q - p) := by
      have hheq : (8 * m / (9 * Real.pi ^ 2)) * (q - p) =
          2 * ((q - p) / (3 * Real.pi / (2 * Real.sqrt m)) ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm.le]; field_simp [Real.pi_pos.ne', hm.ne']
        ring
      rw [hheq, div_eq_mul_one_div 2 (q - p)]
      exact mul_le_mul_of_nonneg_left hT_sq zero_le_two
    calc (8 * m / (9 * Real.pi ^ 2 * M)) * (q - p)
        = ((8 * m / (9 * Real.pi ^ 2)) * (q - p)) / M := by ring
      _ ≤ (2 / (q - p)) / M := div_le_div_of_nonneg_right h2 hM_pos.le
      _ = 2 / (M * (q - p)) := by rw [div_div, mul_comm (q - p) M]
  have hdrop : (8 * m / (9 * Real.pi ^ 2 * M)) * c * (q - p) * E p ≤
      c * ∫ t in p..q, (deriv u t) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hcoef hEp_pos.le
    have heq1 : 2 / (M * (q - p)) * E p = 2 * E p / (M * (q - p)) := by ring
    rw [heq1] at h1
    calc (8 * m / (9 * Real.pi ^ 2 * M)) * c * (q - p) * E p
        = c * ((8 * m / (9 * Real.pi ^ 2 * M)) * (q - p) * E p) := by ring
      _ ≤ c * (2 * E p / (M * (q - p))) := mul_le_mul_of_nonneg_left h1 hc.le
      _ ≤ c * ∫ t in p..q, (deriv u t) ^ 2 := mul_le_mul_of_nonneg_left hint_pq hc.le
  refine ⟨hqp_lb, hqp_ub, ?_⟩
  change E q ≤ E p * (1 - 8 * m / (9 * Real.pi ^ 2 * M) * c * (q - p))
  linarith

/-- **Small-energy period bounds and discrete exponential decay (`mod-disp.tex` lines
1117–1129)**: once the heteroclinic energy enters the convex potential well `[uᵣ - α, uᵣ + β]`
with `0 < c ≤ √m`, consecutive maxima `x_n = bistableMaxSeq u_c n` satisfy `x_n - x_{n-1} ∈
[α_t, T_sm]` and `E(x_n) ≤ E(x_{n-1}) (1 - K_d c (x_n - x_{n-1}))`, yielding exponential decay
`E(x_n) ≤ E(x_{k₀}) exp(-K_d c (x_n - x_{k₀}))` for all `n ≥ k₀`. -/
theorem bistable_small_energy_cycle_decay {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) :
    ∃ c₀ ∈ Ioo 0 (bistableCritDamping φ uᵣ), ∃ E_in ∈ Ioo 0 (bistableMaxEnergy φ uₗ uᵣ),
      ∃ α_t T_sm K_d : ℝ, 0 < α_t ∧ α_t ≤ T_sm ∧ 0 < K_d ∧
        ∀ {c : ℝ} {u_c : ℝ → ℝ}, c ∈ Ioo 0 c₀ →
          ODE.IsDampedSecondOrderSolution φ c u_c → (∀ τ, u_c τ ∈ Ioo uₗ u_s) →
          Tendsto u_c atBot (𝓝 uₗ) → Tendsto u_c atTop (𝓝 uᵣ) →
          deriv u_c 0 = 0 → u_c 0 ∈ Ioo uᵣ u_s →
          ∀ k₀ n : ℕ, bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c k₀))
              (deriv u_c (bistableMaxSeq u_c k₀)) ≤ E_in →
            (k₀ ≤ n →
              α_t ≤ bistableMaxSeq u_c (n + 1) - bistableMaxSeq u_c n ∧
              bistableMaxSeq u_c (n + 1) - bistableMaxSeq u_c n ≤ T_sm ∧
              bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c (n + 1)))
                  (deriv u_c (bistableMaxSeq u_c (n + 1))) ≤
                bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c n))
                  (deriv u_c (bistableMaxSeq u_c n)) *
                  (1 - K_d * c * (bistableMaxSeq u_c (n + 1) - bistableMaxSeq u_c n))) ∧
            (k₀ ≤ n →
              bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c n))
                  (deriv u_c (bistableMaxSeq u_c n)) ≤
                bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c k₀))
                  (deriv u_c (bistableMaxSeq u_c k₀)) *
                  Real.exp (-K_d * c * (bistableMaxSeq u_c n - bistableMaxSeq u_c k₀))) := by
  have hφ_cont : ContinuousOn φ (Icc uₗ u_s) := hφ.continuousOn.mono hU_sub
  obtain ⟨α, β, E_in, m, M, hα_pos, hβ_pos, hEin, hm, hmM, hα_lo, hβ_hi, hΦα, hΦβ, hEin_max,
    hderiv, hquad⟩ := exists_bistable_convex_well_params hU_open hU_sub hφ h
  have hforce : ∀ u ∈ Icc (uᵣ - α) (uᵣ + β), m * (u - uᵣ) ^ 2 ≤ (u - uᵣ) * φ u :=
    force_mul_ge_on_convex_well hU_open hU_sub hφ h hα_lo.le (by linarith) (by linarith)
      hβ_hi.le fun u hu ↦ (hderiv u hu).1
  let c₀ : ℝ := min (bistableCritDamping φ uᵣ / 2) (Real.sqrt m)
  have hcstar_pos := bistableCritDamping_pos h
  have hc₀_pos : 0 < c₀ := lt_min (half_pos hcstar_pos) (Real.sqrt_pos.mpr hm)
  have hc₀_lt : c₀ < bistableCritDamping φ uᵣ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hcstar_pos)
  let α_t : ℝ := 2 / Real.sqrt M
  let T_sm : ℝ := 3 * Real.pi / Real.sqrt m
  let K_h : ℝ := 8 * m / (9 * Real.pi ^ 2 * M)
  let K_d : ℝ := K_h * (1 / Real.sqrt M) / (3 * Real.pi / Real.sqrt m)
  have hM_pos : 0 < M := hm.trans hmM
  have hα_t : 0 < α_t := by dsimp [α_t]; positivity
  have hKh : 0 < K_h := by dsimp [K_h]; positivity
  have hKd : 0 < K_d := by dsimp [K_d]; positivity
  have hhalf_le : 1 / Real.sqrt M ≤ 3 * Real.pi / (2 * Real.sqrt m) := by
    have hm_le_M : Real.sqrt m ≤ Real.sqrt M := Real.sqrt_le_sqrt hmM.le
    have h1 : (1 : ℝ) ≤ 3 * Real.pi / 2 := by nlinarith [Real.two_le_pi]
    calc 1 / Real.sqrt M
        ≤ 1 / Real.sqrt m := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm) hm_le_M
      _ ≤ (3 * Real.pi / 2) / Real.sqrt m := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg m)
      _ = 3 * Real.pi / (2 * Real.sqrt m) := by ring
  have hα_le_T : α_t ≤ T_sm := by
    dsimp [α_t, T_sm]
    calc 2 / Real.sqrt M = 2 * (1 / Real.sqrt M) := by ring
      _ ≤ 2 * (3 * Real.pi / (2 * Real.sqrt m)) := mul_le_mul_of_nonneg_left hhalf_le zero_le_two
      _ = 3 * Real.pi / Real.sqrt m := by ring
  refine ⟨c₀, ⟨hc₀_pos, hc₀_lt⟩, E_in, ⟨hEin, hEin_max⟩, α_t, T_sm, K_d, hα_t, hα_le_T, hKd,
    fun {c u_c} hc_mem hu hu_mem hbot htop hd0 hu0 k₀ n hEk₀ ↦ ?_⟩
  have hc : 0 < c := hc_mem.1
  have hc_star : c ∈ Ioo 0 (bistableCritDamping φ uᵣ) := ⟨hc, hc_mem.2.trans hc₀_lt⟩
  have hc_sq : c ^ 2 ≤ m := by
    have hc_le : c ≤ Real.sqrt m := hc_mem.2.le.trans (min_le_right _ _)
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg m]) hc_le
    rwa [Real.sq_sqrt hm.le] at hsq
  have hE_anti : ∀ t₁ t₂, t₁ ≤ t₂ → bistableEnergy φ uᵣ (u_c t₂) (deriv u_c t₂) ≤
      bistableEnergy φ uᵣ (u_c t₁) (deriv u_c t₁) := fun t₁ t₂ h12 ↦
    bistableEnergy_antitone_on hU_open hU_sub hφ.continuousOn h.lt_mid.le h.lt_barrier.le
      hc.le h12 (hu.on (Icc t₁ t₂)) fun t _ ↦ Ioo_subset_Icc_self (hu_mem t)
  obtain ⟨hextr, hmono_x, _, _, _⟩ := bistableExtrema_properties hU_open hU_sub hφ h hc_star hu
    hu_mem hbot htop hd0 hu0
  have step_of_le : ∀ m₀ : ℕ, k₀ ≤ m₀ →
      α_t ≤ bistableMaxSeq u_c (m₀ + 1) - bistableMaxSeq u_c m₀ ∧
      bistableMaxSeq u_c (m₀ + 1) - bistableMaxSeq u_c m₀ ≤ T_sm ∧
      bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c (m₀ + 1)))
          (deriv u_c (bistableMaxSeq u_c (m₀ + 1))) ≤
        bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c m₀))
          (deriv u_c (bistableMaxSeq u_c m₀)) *
          (1 - K_d * c * (bistableMaxSeq u_c (m₀ + 1) - bistableMaxSeq u_c m₀)) := fun m₀ hm₀ ↦ by
    let x₀ := bistableMaxSeq u_c m₀
    let y₁ := bistableMinSeq u_c (m₀ + 1)
    let x₁ := bistableMaxSeq u_c (m₀ + 1)
    obtain ⟨hx0_y1, hy1_x1, hdx0, hux0, hdy1, huy1, hneg01, hpos11⟩ := hextr m₀
    have hdx1 := (hextr (m₀ + 1)).2.2.1
    have hux1 := (hextr (m₀ + 1)).2.2.2.1
    have hE_k₀_m₀ : bistableEnergy φ uᵣ (u_c x₀) (deriv u_c x₀) ≤ E_in :=
      (hE_anti _ _ (hmono_x.monotone hm₀)).trans hEk₀
    have hmem_well : ∀ t, x₀ ≤ t → u_c t ∈ Icc (uᵣ - α) (uᵣ + β) := fun t ht ↦ by
      have hΦ_le : bistablePotential φ uᵣ (u_c t) ≤ E_in := by
        have h1 := hE_anti x₀ t ht
        rw [bistableEnergy_apply] at h1
        nlinarith [sq_nonneg (deriv u_c t), hE_k₀_m₀]
      exact mem_Icc_well_of_bistablePotential_le_env h hφ_cont hα_pos hβ_pos hα_lo.le hβ_hi.le
        hΦα hΦβ (Ioo_subset_Icc_self (hu_mem t)) hΦ_le
    have hquad_all : ∀ u ∈ Icc (uᵣ - α) (uᵣ + β),
        (m / 2) * (u - uᵣ) ^ 2 ≤ bistablePotential φ uᵣ u ∧
        bistablePotential φ uᵣ u ≤ (M / 2) * (u - uᵣ) ^ 2 ∧
        m * (u - uᵣ) ^ 2 ≤ (u - uᵣ) * φ u := fun u hu ↦
      ⟨(hquad u hu).1, (hquad u hu).2, hforce u hu⟩
    obtain ⟨hdt_dn_lb, hdt_dn_ub, hE_dn⟩ := half_cycle_small_energy_bounds hU_open hU_sub hφ h
      hc hc_sq hm hmM.le hα_lo.le hβ_hi.le hquad_all hu
      (fun t ht ↦ hmem_well t ht.1) hx0_y1 (by norm_num : (-1 : ℝ) ^ 2 = 1) hdx0 hdy1
      (fun t ht ↦ by linarith [hneg01 t ht]) (by linarith [hux0.1]) (by linarith [huy1.2])
    obtain ⟨hdt_up_lb, hdt_up_ub, _⟩ := half_cycle_small_energy_bounds hU_open hU_sub hφ h
      hc hc_sq hm hmM.le hα_lo.le hβ_hi.le hquad_all hu
      (fun t ht ↦ hmem_well t (hx0_y1.le.trans ht.1)) hy1_x1 (by norm_num : (1 : ℝ) ^ 2 = 1)
      hdy1 hdx1 (fun t ht ↦ by simpa using hpos11 t ht) (by linarith [huy1.2])
      (by linarith [hux1.1])
    have hsplit : x₁ - x₀ = (y₁ - x₀) + (x₁ - y₁) := by ring
    have hT_half_eq : 3 * Real.pi / (2 * Real.sqrt m) * 2 = T_sm := by dsimp [T_sm]; ring
    have hsum_ub : x₁ - x₀ ≤ 3 * Real.pi / (2 * Real.sqrt m) * 2 := by
      dsimp [x₀, x₁, y₁] at *; linarith
    have hsum_lb : (2 : ℝ) / Real.sqrt M ≤ x₁ - x₀ := by
      have h2 : (2 : ℝ) / Real.sqrt M = 1 / Real.sqrt M + 1 / Real.sqrt M := by ring
      dsimp [x₀, x₁, y₁] at *; linarith
    refine ⟨by dsimp [α_t]; exact hsum_lb, by linarith [hsum_ub, hT_half_eq], ?_⟩
    have hE_x1_y1 := hE_anti y₁ x₁ hy1_x1.le
    have hy1_rel : K_d * (x₁ - x₀) ≤ K_h * (y₁ - x₀) := by
      have hT_pos : 0 < 3 * Real.pi / Real.sqrt m := by positivity
      have h1 : (1 / Real.sqrt M) * (x₁ - x₀) ≤ (3 * Real.pi / Real.sqrt m) * (y₁ - x₀) := by
        nlinarith [hdt_dn_lb, show x₁ - x₀ ≤ 3 * Real.pi / Real.sqrt m by linarith]
      have h2 : (1 / Real.sqrt M) / (3 * Real.pi / Real.sqrt m) * (x₁ - x₀) ≤ y₁ - x₀ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hT_pos]; linarith
      calc K_d * (x₁ - x₀)
          = K_h * ((1 / Real.sqrt M) / (3 * Real.pi / Real.sqrt m) * (x₁ - x₀)) := by
            dsimp [K_d]; ring
        _ ≤ K_h * (y₁ - x₀) := mul_le_mul_of_nonneg_left h2 hKh.le
    have hEx0_nn : 0 ≤ bistableEnergy φ uᵣ (u_c x₀) (deriv u_c x₀) := by
      rw [bistableEnergy_apply]
      exact add_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
        (bistablePotential_nonneg_of_mem_Icc h hφ_cont (Ioo_subset_Icc_self (hu_mem x₀)))
    have hfac : 1 - K_h * c * (y₁ - x₀) ≤ 1 - K_d * c * (x₁ - x₀) := by
      have h1 := mul_le_mul_of_nonneg_left hy1_rel hc.le
      linarith
    exact hE_x1_y1.trans (hE_dn.trans (mul_le_mul_of_nonneg_left hfac hEx0_nn))
  refine ⟨step_of_le n, fun hkn ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction d with
  | zero => simp
  | succ m_i ih =>
    have hkm : k₀ ≤ k₀ + m_i := by omega
    have hih := ih hkm
    obtain ⟨_, _, hstep⟩ := step_of_le (k₀ + m_i) hkm
    have hexp_step : 1 - K_d * c * (bistableMaxSeq u_c (k₀ + m_i + 1) -
        bistableMaxSeq u_c (k₀ + m_i)) ≤
        Real.exp (-K_d * c * (bistableMaxSeq u_c (k₀ + m_i + 1) -
          bistableMaxSeq u_c (k₀ + m_i))) := by
      have h1 := Real.add_one_le_exp (-K_d * c * (bistableMaxSeq u_c (k₀ + m_i + 1) -
        bistableMaxSeq u_c (k₀ + m_i)))
      linarith
    have hEm_nn : 0 ≤ bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c (k₀ + m_i)))
        (deriv u_c (bistableMaxSeq u_c (k₀ + m_i))) := by
      rw [bistableEnergy_apply]
      exact add_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
        (bistablePotential_nonneg_of_mem_Icc h hφ_cont
          (Ioo_subset_Icc_self (hu_mem (bistableMaxSeq u_c (k₀ + m_i)))))
    calc bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c (k₀ + (m_i + 1))))
          (deriv u_c (bistableMaxSeq u_c (k₀ + (m_i + 1))))
        ≤ bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c (k₀ + m_i)))
            (deriv u_c (bistableMaxSeq u_c (k₀ + m_i))) *
            (1 - K_d * c * (bistableMaxSeq u_c (k₀ + m_i + 1) -
              bistableMaxSeq u_c (k₀ + m_i))) := by simpa [add_assoc] using hstep
      _ ≤ bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c (k₀ + m_i)))
            (deriv u_c (bistableMaxSeq u_c (k₀ + m_i))) *
            Real.exp (-K_d * c * (bistableMaxSeq u_c (k₀ + m_i + 1) -
              bistableMaxSeq u_c (k₀ + m_i))) := mul_le_mul_of_nonneg_left hexp_step hEm_nn
      _ ≤ (bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c k₀))
            (deriv u_c (bistableMaxSeq u_c k₀)) *
            Real.exp (-K_d * c * (bistableMaxSeq u_c (k₀ + m_i) - bistableMaxSeq u_c k₀))) *
            Real.exp (-K_d * c * (bistableMaxSeq u_c (k₀ + m_i + 1) -
              bistableMaxSeq u_c (k₀ + m_i))) :=
          mul_le_mul_of_nonneg_right hih (Real.exp_pos _).le
      _ = bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c k₀))
            (deriv u_c (bistableMaxSeq u_c k₀)) *
            Real.exp (-K_d * c * (bistableMaxSeq u_c (k₀ + (m_i + 1)) -
              bistableMaxSeq u_c k₀)) := by
          rw [mul_assoc, ← Real.exp_add]; simp only [← add_assoc]; congr 2; ring

end Papers.arxiv_2301_00197
