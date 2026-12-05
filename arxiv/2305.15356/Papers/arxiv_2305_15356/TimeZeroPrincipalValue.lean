module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Slit Boundary Traces and Principal Value Sign Characterization for $v_\alpha$

Formalization under standard Lean axioms of the slit boundary trace definitions and Cauchy
principal value lemmas from Section 3 (`\label{trzy}`, `\eqref{naprostej}`, and Lemma 3.2
`\label{lem:pomoc}`) of Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`):

* Upper and lower slit trace vector fields `timeZeroVPlus` and `timeZeroVMinus` along
  $(0, \infty) \times \{0\}$ (`\eqref{naprostej}`).
* Existence and homogeneous scaling of the symmetric Cauchy principal value
  $\mathrm{PV}\int_0^\infty \frac{t^{\alpha - 1}}{s - t}\,dt$ around $s > 0$
  (`hasCauchyPVPos_timeZero_vertical`, `cauchyPVPos_timeZero_vertical_scale`).
* Sign characterization of $\mathrm{PV}\int_0^\infty \frac{t^{\alpha - 1}}{1 - t}\,dt$ for
  $\alpha \in (0, 1)$, vanishing if and only if $\alpha = 1/2$
  (`cauchyPV_rpow_one_sub_lt_zero`, `cauchyPV_rpow_one_sub_eq_zero`,
  `cauchyPV_rpow_one_sub_gt_zero`, `cauchyPV_rpow_one_sub_eq_zero_iff`, Lemma 3.2).

## Source correspondence

* Section 3, Proposition 3.1, `\eqref{naprostej}`: `timeZeroVPlus`,
  `timeZeroVMinus`, `hasCauchyPVPos_timeZero_vertical`, `cauchyPVPos_timeZero_vertical_scale`.
* Section 3, Lemma 3.2: `exists_hasCauchyPVPos_rpow_one_sub`,
  `cauchyPV_rpow_one_sub_lt_zero`, `cauchyPV_rpow_one_sub_eq_zero`,
  `cauchyPV_rpow_one_sub_gt_zero`, `cauchyPV_rpow_one_sub_eq_zero_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Interval Real

/-! ### Boundary trace vector fields along the positive real axis -/

/-- Upper boundary trace $v^+(s, 0)$ of the time-zero Kaden velocity field along $(0, \infty)$. -/
def timeZeroVPlus (α s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(α / 2) * s ^ (α - 1),
    (α / (2 * Real.pi)) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) s]

/-- Unapplied definitional equation for `timeZeroVPlus`. -/
theorem timeZeroVPlus_def (α s : ℝ) :
    timeZeroVPlus α s =
      !₂[-(α / 2) * s ^ (α - 1),
        (α / (2 * Real.pi)) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) s] := by
  rfl

/-- First coordinate $v^+_1(s, 0) = -\frac{\alpha}{2} s^{\alpha - 1}$ of `timeZeroVPlus`. -/
@[simp]
theorem timeZeroVPlus_apply_zero (α s : ℝ) : timeZeroVPlus α s 0 = -(α / 2) * s ^ (α - 1) := by
  rfl

/-- Second coordinate
$v^+_2(s, 0) = \frac{\alpha}{2\pi} \mathrm{PV}\int_0^\infty \frac{t^{\alpha - 1}}{s - t}\,dt$
of `timeZeroVPlus`. -/
@[simp]
theorem timeZeroVPlus_apply_one (α s : ℝ) :
    timeZeroVPlus α s 1 =
      (α / (2 * Real.pi)) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) s := by
  rfl

/-- Lower boundary trace $v^-(s, 0)$ of the time-zero Kaden velocity field along $(0, \infty)$. -/
def timeZeroVMinus (α s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(α / 2) * s ^ (α - 1),
    (α / (2 * Real.pi)) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) s]

/-- Unapplied definitional equation for `timeZeroVMinus`. -/
theorem timeZeroVMinus_def (α s : ℝ) :
    timeZeroVMinus α s =
      !₂[(α / 2) * s ^ (α - 1),
        (α / (2 * Real.pi)) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) s] := by
  rfl

/-- First coordinate $v^-_1(s, 0) = \frac{\alpha}{2} s^{\alpha - 1}$ of `timeZeroVMinus`. -/
@[simp]
theorem timeZeroVMinus_apply_zero (α s : ℝ) : timeZeroVMinus α s 0 = (α / 2) * s ^ (α - 1) := by
  rfl

/-- Second coordinate
$v^-_2(s, 0) = \frac{\alpha}{2\pi} \mathrm{PV}\int_0^\infty \frac{t^{\alpha - 1}}{s - t}\,dt$
of `timeZeroVMinus`. -/
@[simp]
theorem timeZeroVMinus_apply_one (α s : ℝ) :
    timeZeroVMinus α s 1 =
      (α / (2 * Real.pi)) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) s := by
  rfl

/-! ### Principal-value existence, sign characterization, and scaling along the slit -/

private lemma rpow_one_sub_inv_image {ε : ℝ} (hε : 0 < ε) :
    (fun ξ : ℝ ↦ ξ⁻¹) '' Ioo (0 : ℝ) ((1 + ε)⁻¹) = Ioi (1 + ε) := by
  have h1ε : 0 < 1 + ε := by linarith
  ext t; simp only [mem_image, mem_Ioo, mem_Ioi]
  refine ⟨by rintro ⟨ξ, ⟨hξ0, hξ1⟩, rfl⟩; exact (lt_inv_comm₀ hξ0 h1ε).mp hξ1, fun ht ↦ ?_⟩
  have ht0 : 0 < t := lt_trans h1ε ht
  exact ⟨t⁻¹, ⟨inv_pos.mpr ht0, (inv_lt_inv₀ ht0 h1ε).mpr ht⟩, inv_inv t⟩

private lemma rpow_one_sub_inv_eqOn (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    EqOn (fun ξ : ℝ ↦ |-(ξ ^ 2)⁻¹| • ((ξ⁻¹) ^ (α - 1) / (1 - ξ⁻¹)))
      (fun ξ : ℝ ↦ -(ξ ^ (-α) / (1 - ξ))) (Ioo (0 : ℝ) ((1 + ε)⁻¹)) := by
  intro ξ hξ
  have hξ1 : ξ < 1 := lt_trans hξ.2 (inv_lt_one_of_one_lt₀ (by linarith))
  have h1ξ' : 1 - ξ⁻¹ ≠ 0 := fun h ↦ by linarith [inv_eq_one.mp (by linarith : ξ⁻¹ = 1)]
  dsimp only
  rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hξ.1)),
    Real.inv_rpow hξ.1.le, ← Real.rpow_neg hξ.1.le, show -(α - 1) = 1 + (-α) by ring,
    Real.rpow_add hξ.1, Real.rpow_one]
  field_simp [hξ.1.ne', (show 1 - ξ ≠ 0 by linarith), (show ξ - 1 ≠ 0 by linarith), h1ξ']
  ring

private lemma rpow_one_sub_inv_subst {α ε : ℝ} (hε : 0 < ε) :
    (∫ t in Ioi (1 + ε), t ^ (α - 1) / (1 - t)) =
      -∫ ξ in Ioo (0 : ℝ) ((1 + ε)⁻¹), ξ ^ (-α) / (1 - ξ) := by
  have hderiv : ∀ ξ ∈ Ioo (0 : ℝ) ((1 + ε)⁻¹),
      HasDerivWithinAt (fun u : ℝ ↦ u⁻¹) (-(ξ ^ 2)⁻¹) (Ioo (0 : ℝ) ((1 + ε)⁻¹)) ξ :=
    fun _ hξ ↦ (hasDerivAt_inv hξ.1.ne').hasDerivWithinAt
  rw [← rpow_one_sub_inv_image hε,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
      (fun _ _ _ _ h ↦ inv_injective h), ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioo (rpow_one_sub_inv_eqOn α hε)

private lemma integrableOn_rpow_div_one_sub_Ioo {p b : ℝ} (hp : -1 < p)
    (hb0 : 0 < b) (hb1 : b < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ p / (1 - t)) (Ioo (0 : ℝ) b) := by
  refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) hp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb0.le] at hi
  refine (hi.const_mul ((1 - b)⁻¹)).mono' ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ ↦ t ^ p / (1 - t)) (Ioo (0 : ℝ) b) :=
      ContinuousOn.div (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl ht.1.ne')
        (continuousOn_const.sub continuousOn_id) (fun _ ht ↦ ne_of_gt (by linarith [ht.2, hb1]))
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hc.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht.1.le _) (by linarith [ht.2, hb1])),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith [ht.2]))
      (Real.rpow_nonneg ht.1.le _)

private lemma rpow_one_sub_pv_split {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∫ t in (0 : ℝ)..(1 - ε), t ^ (α - 1) / (1 - t)) +
      (∫ t in Ioi (1 + ε), t ^ (α - 1) / (1 - t)) =
    (∫ t in Ioo (0 : ℝ) (1 - ε), (t ^ (α - 1) - t ^ (-α)) / (1 - t)) -
      ∫ t in Ico (1 - ε) ((1 + ε)⁻¹), t ^ (-α) / (1 - t) := by
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1p_pos : 0 < 1 + ε := by linarith
  have hlt_inv : 1 - ε < (1 + ε)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ h1p_pos]; nlinarith [sq_pos_of_pos hε0]
  have hint_pos :=
    integrableOn_rpow_div_one_sub_Ioo (p := α - 1) (by linarith) h1ε_pos (by linarith)
  have hint_neg := integrableOn_rpow_div_one_sub_Ioo (p := -α) (by linarith)
    (inv_pos.mpr h1p_pos) (inv_lt_one_of_one_lt₀ (by linarith))
  have hunion : Ioo (0 : ℝ) ((1 + ε)⁻¹) = Ioo (0 : ℝ) (1 - ε) ∪ Ico (1 - ε) ((1 + ε)⁻¹) := by
    ext t; simp only [mem_Ioo, mem_union, mem_Ico]
    exact ⟨fun ht ↦ (lt_or_ge t (1 - ε)).elim (fun h ↦ Or.inl ⟨ht.1, h⟩) (fun h ↦ Or.inr ⟨h, ht.2⟩),
      fun h ↦ h.elim (fun a ↦ ⟨a.1, lt_trans a.2 hlt_inv⟩)
        (fun a ↦ ⟨lt_of_lt_of_le h1ε_pos a.1, a.2⟩)⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) (1 - ε)) (Ico (1 - ε) ((1 + ε)⁻¹)) :=
    Set.disjoint_left.mpr fun _ ht1 ht2 ↦ by linarith [ht1.2, ht2.1]
  rw [intervalIntegral.integral_of_le h1ε_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    rpow_one_sub_inv_subst hε0, hunion,
    setIntegral_union hdisj measurableSet_Ico
      (hint_neg.mono_set (hunion ▸ subset_union_left))
      (hint_neg.mono_set (hunion ▸ subset_union_right)),
    ← sub_eq_add_neg, sub_add_eq_sub_sub,
    ← integral_sub hint_pos (hint_neg.mono_set (hunion ▸ subset_union_left))]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

private lemma tendsto_rpow_one_sub_remainder {α : ℝ} (hα0 : 0 < α) :
    Tendsto (fun ε : ℝ ↦ ∫ t in Ico (1 - ε) ((1 + ε)⁻¹), t ^ (-α) / (1 - t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlin : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) ^ (-α) * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ (1 / 2 : ℝ) ^ (-α) * ε) := continuous_const.mul continuous_id
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    refine setIntegral_nonneg measurableSet_Ico fun t ht ↦ ?_
    have ht1 : t < 1 := lt_trans ht.2 (inv_lt_one_of_one_lt₀ (by linarith [hε.1]))
    exact div_nonneg (Real.rpow_nonneg (lt_of_lt_of_le (by linarith [hε.2]) ht.1).le _)
      (by linarith)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have h1p_pos : 0 < 1 + ε := by linarith [hε.1]
    have hinv_lt1 : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [hε.1])
    have hlt_inv : 1 - ε ≤ (1 + ε)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1p_pos]; nlinarith [sq_nonneg ε]
    have hc : ContinuousOn (fun t : ℝ ↦ t ^ (-α) / (1 - t)) (Icc (1 - ε) ((1 + ε)⁻¹)) :=
      ContinuousOn.div
        (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦
          Or.inl (lt_of_lt_of_le (by linarith [hε.2]) ht.1).ne')
        (continuousOn_const.sub continuousOn_id)
        (fun _ ht ↦ ne_of_gt (by linarith [ht.2, hinv_lt1]))
    have hmono := setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ico_subset_Icc_self)
      (integrableOn_const (μ := volume) (hs := measure_Ico_lt_top.ne)
        (C := (1 / 2 : ℝ) ^ (-α) * (1 - (1 + ε)⁻¹)⁻¹)) measurableSet_Ico fun t ht ↦ by
        rw [div_eq_mul_inv]
        exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by norm_num)
          (le_trans (by linarith [hε.2]) ht.1) (by linarith))
          (inv_anti₀ (by linarith [ht.2, hinv_lt1]) (by linarith [ht.2]))
          (inv_nonneg.mpr (by linarith [ht.2, hinv_lt1])) (by positivity)
    rw [setIntegral_const, Measure.real, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlt_inv), smul_eq_mul] at hmono
    refine hmono.trans_eq ?_
    rw [show 1 - (1 + ε)⁻¹ = ε / (1 + ε) by field_simp [h1p_pos.ne']; ring,
      show (1 + ε)⁻¹ - (1 - ε) = ε ^ 2 / (1 + ε) by field_simp [h1p_pos.ne']; ring]
    field_simp [hε.1.ne', h1p_pos.ne']

private lemma integrableOn_rpow_symm_diff_Ioo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ ↦ (t ^ (α - 1) - t ^ (-α)) / (1 - t)) (Ioo (0 : ℝ) 1) := by
  have hsplit : Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 := by
    ext t; simp only [mem_Ioo, mem_union, mem_Ioc]
    exact ⟨fun ht ↦ (le_or_gt t (1 / 2)).elim (fun h ↦ Or.inl ⟨ht.1, h⟩) (fun h ↦ Or.inr ⟨h, ht.2⟩),
      fun h ↦ h.elim (fun a ↦ ⟨a.1, lt_of_le_of_lt a.2 (by norm_num)⟩)
        (fun a ↦ ⟨lt_trans (by norm_num) a.1, a.2⟩)⟩
  have hcont : ∀ S : Set ℝ, (∀ t, t ∈ S → 0 < t ∧ t < 1) →
      ContinuousOn (fun t : ℝ ↦ (t ^ (α - 1) - t ^ (-α)) / (1 - t)) S := fun S hS ↦
    ContinuousOn.div
      ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hS t ht).1.ne').sub
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hS t ht).1.ne'))
      (continuousOn_const.sub continuousOn_id) (fun t ht ↦ ne_of_gt (by linarith [(hS t ht).2]))
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hi1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (1 / 2 : ℝ)) (r := α - 1)
      (by linarith)
    have hi2 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (1 / 2 : ℝ)) (r := -α)
      (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hi1 hi2
    refine ((hi1.add hi2).const_mul 2).mono' ((hcont _ fun t (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) ↦
      ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have h1t_ge : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
    have hnn1 : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg ht.1.le _
    have hnn2 : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.1.le _
    have habs : |t ^ (α - 1) - t ^ (-α)| ≤ t ^ (α - 1) + t ^ (-α) :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2])
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h1t_pos, div_le_iff₀ h1t_pos]
    change |t ^ (α - 1) - t ^ (-α)| ≤ 2 * (t ^ (α - 1) + t ^ (-α)) * (1 - t)
    nlinarith
  · let M : ℝ := (1 - α) * (1 / 2 : ℝ) ^ (α - 2) + α * (1 / 2 : ℝ) ^ (-α - 1)
    have hderiv : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ ↦ t ^ (α - 1) - t ^ (-α))
          ((α - 1) * t ^ (α - 2) - (-α) * t ^ (-α - 1)) (Icc (1 / 2 : ℝ) 1) t := by
      intro t ht; have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have hd1 := Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl ht0.ne')
      rw [show α - 1 - 1 = α - 2 by ring] at hd1
      exact (hd1.sub (Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht0.ne'))).hasDerivWithinAt
    have hbound : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ‖(α - 1) * t ^ (α - 2) - (-α) * t ^ (-α - 1)‖ ≤ M := by
      intro t ht; have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      rw [Real.norm_eq_abs]; dsimp only [M]
      calc |(α - 1) * t ^ (α - 2) - (-α) * t ^ (-α - 1)|
          ≤ |(α - 1) * t ^ (α - 2)| + |(-α) * t ^ (-α - 1)| := abs_sub _ _
        _ = (1 - α) * t ^ (α - 2) + α * t ^ (-α - 1) := by
            rw [abs_mul, abs_mul, abs_of_neg (by linarith : α - 1 < 0),
              abs_of_neg (by linarith : -α < 0), abs_of_nonneg (Real.rpow_nonneg ht0.le _),
              abs_of_nonneg (Real.rpow_nonneg ht0.le _)]; ring
        _ ≤ (1 - α) * (1 / 2 : ℝ) ^ (α - 2) + α * (1 / 2 : ℝ) ^ (-α - 1) := by
            have h1 : t ^ (α - 2) ≤ (1 / 2 : ℝ) ^ (α - 2) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1 (by linarith)
            have h2 : t ^ (-α - 1) ≤ (1 / 2 : ℝ) ^ (-α - 1) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1 (by linarith)
            nlinarith
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono' ((hcont _ fun t
      (ht : t ∈ Ioo (1 / 2 : ℝ) 1) ↦ ⟨lt_trans (by norm_num) ht.1, ht.2⟩).aestronglyMeasurable
      measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc _ _)
      (x := (1 : ℝ)) ⟨by norm_num, le_rfl⟩ (y := t) ⟨ht.1.le, ht.2.le⟩
    rw [show (1 : ℝ) ^ (α - 1) - (1 : ℝ) ^ (-α) = 0 by simp, sub_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, show |t - 1| = 1 - t by rw [abs_of_neg (by linarith)]; ring] at hsub
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h1t, div_le_iff₀ h1t]
    exact hsub

private lemma hasCauchyPVPos_rpow_one_sub_eq_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasCauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1
      (∫ t in Ioo (0 : ℝ) 1, (t ^ (α - 1) - t ^ (-α)) / (1 - t)) := by
  rw [hasCauchyPVPos_iff]
  refine ⟨zero_lt_one, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have h1ε_pos : 0 < 1 - ε := by linarith [hε.2]
    have h1p_pos : 0 < 1 + ε := by linarith [hε.1]
    refine ⟨?_, ?_⟩
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1ε_pos.le]
      exact (integrableOn_rpow_div_one_sub_Ioo (p := α - 1) (by linarith) h1ε_pos
        (by linarith [hε.1])).congr_set_ae Ioo_ae_eq_Ioc.symm
    · have hderiv : ∀ ξ ∈ Ioo (0 : ℝ) ((1 + ε)⁻¹),
          HasDerivWithinAt (fun u : ℝ ↦ u⁻¹) (-(ξ ^ 2)⁻¹) (Ioo (0 : ℝ) ((1 + ε)⁻¹)) ξ :=
        fun _ hξ ↦ (hasDerivAt_inv hξ.1.ne').hasDerivWithinAt
      rw [← rpow_one_sub_inv_image hε.1,
        integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv
          (fun _ _ _ _ h ↦ inv_injective h)]
      have hint_neg : IntegrableOn (fun ξ : ℝ ↦ -(ξ ^ (-α) / (1 - ξ)))
          (Ioo (0 : ℝ) ((1 + ε)⁻¹)) :=
        (integrableOn_rpow_div_one_sub_Ioo (p := -α) (by linarith) (inv_pos.mpr h1p_pos)
          (inv_lt_one_of_one_lt₀ (by linarith [hε.1]))).neg
      exact hint_neg.congr_fun (rpow_one_sub_inv_eqOn α hε.1).symm measurableSet_Ioo
  · let h : ℝ → ℝ := fun t ↦ (t ^ (α - 1) - t ^ (-α)) / (1 - t)
    have hint : IntegrableOn h (Ioo (0 : ℝ) 1) := integrableOn_rpow_symm_diff_Ioo hα0 hα1
    have hdom : Tendsto (fun ε : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) (1 - ε)).indicator h t)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioo (0 : ℝ) 1, h t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖h t‖)
        (Eventually.of_forall fun _ ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioo)
        (Eventually.of_forall fun _ ↦
          Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
        hint.norm ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht ↦ (tendsto_const_nhds (x := h t)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith [ht.2] : 0 < 1 - t)] with ε hε
      simp [show t ∈ Ioo (0 : ℝ) (1 - ε) from ⟨ht.1, by linarith [hε.2]⟩]
    have hmain : Tendsto (fun ε : ℝ ↦ ∫ t in Ioo (0 : ℝ) (1 - ε), h t)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioo (0 : ℝ) 1, h t)) := by
      refine hdom.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_right (Ioo_subset_Ioo le_rfl (by linarith [hε.1]))]
    have hsub : Tendsto (fun ε : ℝ ↦ (∫ t in Ioo (0 : ℝ) (1 - ε), h t) -
        ∫ t in Ico (1 - ε) ((1 + ε)⁻¹), t ^ (-α) / (1 - t)) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in Ioo (0 : ℝ) 1, h t)) := by
      simpa using hmain.sub (tendsto_rpow_one_sub_remainder hα0)
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (rpow_one_sub_pv_split hα0 hα1 hε.1 hε.2).symm

/-- Existence of the symmetric Cauchy principal value
$\mathrm{PV}\int_0^\infty \frac{t^{\alpha - 1}}{1 - t}\,dt$ around $s = 1$ for $0 < \alpha < 1$. -/
theorem exists_hasCauchyPVPos_rpow_one_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ L : ℝ, HasCauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1 L :=
  ⟨_, hasCauchyPVPos_rpow_one_sub_eq_integral hα0 hα1⟩

private lemma rpow_symm_diff_factor {α t : ℝ} (ht0 : 0 < t) :
    (t ^ (α - 1) - t ^ (-α)) / (1 - t) = t ^ (-α) * (t ^ (2 * α - 1) - 1) / (1 - t) := by
  rw [mul_sub, mul_one, ← Real.rpow_add ht0, show -α + (2 * α - 1) = α - 1 by ring]

private lemma setIntegral_pos_Ioo_of_forall_pos {g : ℝ → ℝ} (hint : IntegrableOn g (Ioo (0 : ℝ) 1))
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < g t) : 0 < ∫ t in Ioo (0 : ℝ) 1, g t := by
  have hsupp : Function.support g ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext t; exact ⟨fun h ↦ h.2, fun ht ↦ ⟨(hpos t ht).ne', ht⟩⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hpos t ht).le) hint,
    hsupp, Real.volume_Ioo]
  simp

/-- For $\alpha \in (1/2, 1)$, the principal value
$\mathrm{PV}\int_0^\infty \frac{t^{\alpha - 1}}{1 - t}\,dt$ is strictly negative. -/
theorem cauchyPV_rpow_one_sub_lt_zero {α : ℝ} (hα_half : 1 / 2 < α) (hα1 : α < 1) :
    cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1 < 0 := by
  have hα0 : 0 < α := by linarith
  rw [(hasCauchyPVPos_rpow_one_sub_eq_integral hα0 hα1).cauchyPVPos_eq, ← neg_pos, ← integral_neg]
  refine setIntegral_pos_Ioo_of_forall_pos
    (integrableOn_rpow_symm_diff_Ioo hα0 hα1).neg fun t ht ↦ ?_
  have hpow_lt : t ^ (2 * α - 1) < 1 := Real.rpow_lt_one ht.1.le ht.2 (by linarith)
  change 0 < -((t ^ (α - 1) - t ^ (-α)) / (1 - t))
  rw [rpow_symm_diff_factor ht.1, ← neg_div, neg_mul_eq_mul_neg, neg_sub]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) (by linarith)) (by linarith [ht.2])

/-- At $\alpha = 1/2$, the principal value
$\mathrm{PV}\int_0^\infty \frac{t^{-1/2}}{1 - t}\,dt$ vanishes. -/
theorem cauchyPV_rpow_one_sub_eq_zero :
    cauchyPVPos (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) / (1 - t)) 1 = 0 := by
  rw [(hasCauchyPVPos_rpow_one_sub_eq_integral (by norm_num) (by norm_num)).cauchyPVPos_eq]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, sub_self, zero_div]

/-- For $\alpha \in (0, 1/2)$, the principal value
$\mathrm{PV}\int_0^\infty \frac{t^{\alpha - 1}}{1 - t}\,dt$ is strictly positive. -/
theorem cauchyPV_rpow_one_sub_gt_zero {α : ℝ} (hα0 : 0 < α) (hα_half : α < 1 / 2) :
    0 < cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1 := by
  have hα1 : α < 1 := by linarith
  rw [(hasCauchyPVPos_rpow_one_sub_eq_integral hα0 hα1).cauchyPVPos_eq]
  refine setIntegral_pos_Ioo_of_forall_pos (integrableOn_rpow_symm_diff_Ioo hα0 hα1) fun t ht ↦ ?_
  have hpow_gt : 1 < t ^ (2 * α - 1) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht.1 ht.2 (by linarith)
  rw [rpow_symm_diff_factor ht.1]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) (by linarith)) (by linarith [ht.2])

/-- Sign characterization: for $\alpha \in (0, 1)$,
$\mathrm{PV}\int_0^\infty \frac{t^{\alpha - 1}}{1 - t}\,dt = 0$ if and only if $\alpha = 1/2$. -/
theorem cauchyPV_rpow_one_sub_eq_zero_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1 = 0 ↔ α = 1 / 2 := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ cauchyPV_rpow_one_sub_eq_zero⟩
  rcases lt_trichotomy α (1 / 2) with hlt | heq | hgt
  · exact absurd hzero (cauchyPV_rpow_one_sub_gt_zero hα0 hlt).ne'
  · exact heq
  · exact absurd hzero (cauchyPV_rpow_one_sub_lt_zero hgt hα1).ne

private lemma rpow_sub_scale_eqOn (α : ℝ) {s : ℝ} (hs : 0 < s) {S : Set ℝ}
    (hS0 : ∀ u ∈ S, 0 < u) (hS1 : ∀ u ∈ S, u ≠ 1) :
    EqOn (fun u : ℝ ↦ |s| • ((s * u) ^ (α - 1) / (s - s * u)))
      (fun u : ℝ ↦ s ^ (α - 1) * (u ^ (α - 1) / (1 - u))) S := by
  intro u hu
  dsimp only
  rw [smul_eq_mul, abs_of_pos hs, Real.mul_rpow hs.le (hS0 u hu).le,
    show s - s * u = s * (1 - u) by ring]
  field_simp [hs.ne', sub_ne_zero.mpr (hS1 u hu).symm]

private lemma integral_rpow_sub_scale {α s : ℝ} (hs : 0 < s) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS0 : ∀ u ∈ S, 0 < u) (hS1 : ∀ u ∈ S, u ≠ 1) :
    (∫ t in (fun u : ℝ ↦ s * u) '' S, t ^ (α - 1) / (s - t)) =
      s ^ (α - 1) * ∫ u in S, u ^ (α - 1) / (1 - u) := by
  have hderiv : ∀ u ∈ S, HasDerivWithinAt (fun x : ℝ ↦ s * x) s S u := fun u _ ↦ by
    simpa using ((hasDerivAt_id u).const_mul s).hasDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul hSm hderiv
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hs.ne' h), ← integral_const_mul]
  exact setIntegral_congr_fun hSm (rpow_sub_scale_eqOn α hs hS0 hS1)

private lemma integrableOn_rpow_sub_scale {α s : ℝ} (hs : 0 < s) {S : Set ℝ}
    (hSm : MeasurableSet S) (hS0 : ∀ u ∈ S, 0 < u) (hS1 : ∀ u ∈ S, u ≠ 1)
    (hInt : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) / (1 - u)) S) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) ((fun u : ℝ ↦ s * u) '' S) := by
  have hderiv : ∀ u ∈ S, HasDerivWithinAt (fun x : ℝ ↦ s * x) s S u := fun u _ ↦ by
    simpa using ((hasDerivAt_id u).const_mul s).hasDerivWithinAt
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul hSm hderiv
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hs.ne' h)]
  exact IntegrableOn.congr_fun (hInt.const_mul (s ^ (α - 1)))
    (rpow_sub_scale_eqOn α hs hS0 hS1).symm hSm

private lemma hasCauchyPVPos_timeZero_vertical_of_unit {α s L : ℝ}
    (hs : 0 < s) (hL : HasCauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1 L) :
    HasCauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) s (s ^ (α - 1) * L) := by
  rw [hasCauchyPVPos_iff]
  have ht_div : Tendsto (fun ε : ℝ ↦ ε / s) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_id.div_const s).tendsto 0).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact div_pos hε hs⟩
  have himg1 (ε : ℝ) : (fun u : ℝ ↦ s * u) '' Ioo (0 : ℝ) (1 - ε / s) = Ioo (0 : ℝ) (s - ε) := by
    ext t; simp only [mem_image, mem_Ioo]
    refine ⟨?_, fun ht ↦ ⟨t / s, ⟨div_pos ht.1 hs, ?_⟩, mul_div_cancel₀ _ hs.ne'⟩⟩
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have hlt := mul_lt_mul_of_pos_left hu1 hs
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hs.ne'] at hlt
      exact ⟨mul_pos hs hu0, hlt⟩
    · rw [lt_sub_iff_add_lt, ← add_div, div_lt_one hs]; linarith [ht.2]
  have himg2 (ε : ℝ) : (fun u : ℝ ↦ s * u) '' Ioi (1 + ε / s) = Ioi (s + ε) := by
    ext t; simp only [mem_image, mem_Ioi]
    refine ⟨?_, fun ht ↦ ⟨t / s, ?_, mul_div_cancel₀ _ hs.ne'⟩⟩
    · rintro ⟨u, hu, rfl⟩
      have hlt := mul_lt_mul_of_pos_left hu hs
      rwa [mul_add, mul_one, mul_div_cancel₀ _ hs.ne'] at hlt
    · rw [← div_self hs.ne', ← add_div, div_lt_div_iff_of_pos_right hs]; exact ht
  refine ⟨hs, ?_, ?_⟩
  · filter_upwards [ht_div.eventually hL.eventually_integrable, Ioo_mem_nhdsGT hs]
      with ε ⟨hInt1, hInt2⟩ hε
    have h1_pos : 0 < 1 - ε / s := by rw [sub_pos, div_lt_one hs]; exact hε.2
    refine ⟨?_, ?_⟩
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hε.2])]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1_pos.le] at hInt1
      have hInt1' :
          IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) / (1 - u)) (Ioo (0 : ℝ) (1 - ε / s)) :=
        hInt1.congr_set_ae Ioo_ae_eq_Ioc
      have hscaled := integrableOn_rpow_sub_scale hs measurableSet_Ioo (fun _ hu ↦ hu.1)
        (fun _ hu ↦ (lt_trans hu.2 (sub_lt_self 1 (div_pos hε.1 hs))).ne) hInt1'
      rw [himg1 ε] at hscaled
      exact hscaled.congr_set_ae Ioo_ae_eq_Ioc.symm
    · rw [← himg2 ε]
      exact integrableOn_rpow_sub_scale hs measurableSet_Ioi
        (fun _ hu ↦ lt_trans (add_pos zero_lt_one (div_pos hε.1 hs)) hu)
        (fun _ hu ↦ (lt_trans (lt_add_of_pos_right 1 (div_pos hε.1 hs)) hu).ne') hInt2
  · refine ((hL.tendsto.comp ht_div).const_mul (s ^ (α - 1))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs] with ε hε
    dsimp only [Function.comp_apply]
    have h1 : (∫ t in (0 : ℝ)..(s - ε), t ^ (α - 1) / (s - t)) =
        s ^ (α - 1) * ∫ u in (0 : ℝ)..(1 - ε / s), u ^ (α - 1) / (1 - u) := by
      have h1_pos : 0 < 1 - ε / s := by rw [sub_pos, div_lt_one hs]; exact hε.2
      rw [intervalIntegral.integral_of_le (by linarith [hε.2]),
        intervalIntegral.integral_of_le h1_pos.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← himg1 ε]
      exact integral_rpow_sub_scale hs measurableSet_Ioo (fun _ hu ↦ hu.1)
        (fun _ hu ↦ (lt_trans hu.2 (sub_lt_self 1 (div_pos hε.1 hs))).ne)
    have h2 : (∫ t in Ioi (s + ε), t ^ (α - 1) / (s - t)) =
        s ^ (α - 1) * ∫ u in Ioi (1 + ε / s), u ^ (α - 1) / (1 - u) := by
      rw [← himg2 ε]
      exact integral_rpow_sub_scale hs measurableSet_Ioi
        (fun _ hu ↦ lt_trans (add_pos zero_lt_one (div_pos hε.1 hs)) hu)
        (fun _ hu ↦ (lt_trans (lt_add_of_pos_right 1 (div_pos hε.1 hs)) hu).ne')
    rw [h1, h2, mul_add]

/-- Existence of the symmetric Cauchy principal value
$\mathrm{PV}\int_0^\infty \frac{t^{\alpha - 1}}{s - t}\,dt$ around any $s > 0$ for
$0 < \alpha < 1$. -/
theorem hasCauchyPVPos_timeZero_vertical {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    ∃ L : ℝ, HasCauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) s L := by
  obtain ⟨L₁, hL₁⟩ := exists_hasCauchyPVPos_rpow_one_sub hα0 hα1
  exact ⟨s ^ (α - 1) * L₁, hasCauchyPVPos_timeZero_vertical_of_unit hs hL₁⟩

/-- Homogeneous scaling identity
$\mathrm{PV}\int_0^\infty \frac{t^{\alpha - 1}}{s - t}\,dt =
s^{\alpha - 1} \mathrm{PV}\int_0^\infty \frac{t^{\alpha - 1}}{1 - t}\,dt$ for $s > 0$ and
$0 < \alpha < 1$. -/
theorem cauchyPVPos_timeZero_vertical_scale {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (s - t)) s =
      s ^ (α - 1) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1 := by
  obtain ⟨L₁, hL₁⟩ := exists_hasCauchyPVPos_rpow_one_sub hα0 hα1
  rw [hL₁.cauchyPVPos_eq, (hasCauchyPVPos_timeZero_vertical_of_unit hs hL₁).cauchyPVPos_eq]

example : ¬ HasCauchyPVPos (fun t : ℝ ↦ 1 / t) 1 0 := by
  intro h
  obtain ⟨ε, hε_int, hε⟩ := (h.eventually_integrable.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hint : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 (1 - ε) := by
    simpa only [one_div] using hε_int.1
  rw [intervalIntegrable_inv_iff] at hint
  rcases hint with h0 | h0
  · linarith [hε.2]
  · exact h0 left_mem_uIcc

end Papers.arxiv_2305_15356
