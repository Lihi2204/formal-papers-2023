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

public import Papers.arxiv_2305_15356.TimeZeroRegularity
public import Papers.arxiv_2305_15356.SlitPolarCoords

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Poisson-Kernel Jump Limits for the Time-Zero Kaden Velocity Field

Formalization under standard Lean axioms of the horizontal kernel integrability and upper/lower
Poisson jump limits (`\eqref{harm}`, Proposition 3.1 `\label{wlasnosci}`) of
Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`):

* Integrability of the harmonic and anharmonic slit Biot–Savart kernels on $(0, \infty)$
  (`integrableOn_timeZero_harm_Ioi`, `integrableOn_timeZero_anharm_Ioi`).
* Joint two-variable non-tangential upper and lower Poisson-kernel jump limits
  (`tendsto_timeZero_harm_joint_upper`, `tendsto_timeZero_harm_joint_lower`).
* Vertical one-dimensional Poisson-kernel jump limits
  (`tendsto_timeZero_harm_upper`, `tendsto_timeZero_harm_lower`, `\eqref{harm}`).

## Source correspondence

* Section 3, Proposition 3.1, `\eqref{harm}`:
  `tendsto_timeZero_harm_joint_upper`, `tendsto_timeZero_harm_joint_lower`,
  `tendsto_timeZero_harm_upper`, `tendsto_timeZero_harm_lower`.

## Formalization Notes

None in these statements.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Real

/-! ### Integrability of horizontal slit Biot–Savart kernels -/

private lemma integrableOn_timeZero_coord_Ioi {α x₁ x₂ C : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx₂ : x₂ ≠ 0) {num : ℝ → ℝ} (hnum_cont : ContinuousOn num (Ioi (0 : ℝ)))
    (hnum_le : ∀ s : ℝ, 0 < s →
      |num s| ≤ C * ‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖) :
    IntegrableOn (fun s : ℝ ↦ num s * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2)) (Ioi (0 : ℝ)) := by
  have hx : (!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) ∉ halfLineSlit :=
    mem_halfLineSlit_compl_of_snd_ne_zero hx₂
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ num s * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (ContinuousOn.div
      (hnum_cont.mul (ContinuousOn.rpow_const continuousOn_id
        fun _ (hs : _ ∈ Ioi (0 : ℝ)) ↦ Or.inl hs.ne'))
      (((continuousOn_const.sub continuousOn_id).pow 2).add continuousOn_const)
      (fun _ _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero hx₂)).ne')).aestronglyMeasurable measurableSet_Ioi
  refine ((integrableOn_timeZero_kernel hα0 hα1 hx).norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.out.le _
  have hnsq : ‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖ ^ 2 =
      (x₁ - s) ^ 2 + x₂ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hnp : 0 < ‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖ :=
    norm_pos_iff.mpr fun h ↦ by
      have h0 : (x₁ - s) ^ 2 + x₂ ^ 2 = 0 := by rw [← hnsq, h]; simp
      have : x₂ ^ 2 = 0 := by nlinarith [sq_nonneg (x₁ - s)]
      exact hx₂ (sq_eq_zero_iff.mp this)
  have hden_pos : 0 < (x₁ - s) ^ 2 + x₂ ^ 2 := by rw [← hnsq]; exact sq_pos_of_pos hnp
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hsp, abs_of_pos hden_pos, ← hnsq,
    norm_smul, Real.norm_of_nonneg (div_nonneg hsp (sq_nonneg _)), norm_perp, sq]
  calc |num s| * s ^ (α - 1) / (‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖ *
          ‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖)
      ≤ (C * ‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖) * s ^ (α - 1) /
          (‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖ *
            ‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖) := by
        gcongr; exact hnum_le s hs.out
    _ = C * (s ^ (α - 1) / (‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖ *
          ‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖) *
          ‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖) := by
        field_simp [hnp.ne']

/-- Integrability on $(0, \infty)$ of the harmonic Poisson-kernel integrand
$s \mapsto \frac{x_2 s^{\alpha - 1}}{(x_1 - s)^2 + x_2^2}$ for $x_2 \ne 0$. -/
theorem integrableOn_timeZero_harm_Ioi {α x₁ x₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx₂ : x₂ ≠ 0) :
    IntegrableOn (fun s : ℝ ↦ x₂ * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2)) (Ioi (0 : ℝ)) :=
  integrableOn_timeZero_coord_Ioi hα0 hα1 hx₂ continuousOn_const fun s _ ↦ by
    rw [one_mul]
    have hnsq : ‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖ ^ 2 =
        (x₁ - s) ^ 2 + x₂ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      (by rw [sq_abs, hnsq]; linarith [sq_nonneg (x₁ - s)])

/-- Integrability on $(0, \infty)$ of the anharmonic Hilbert-kernel integrand
$s \mapsto \frac{(x_1 - s) s^{\alpha - 1}}{(x_1 - s)^2 + x_2^2}$ for $x_2 \ne 0$. -/
theorem integrableOn_timeZero_anharm_Ioi {α x₁ x₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx₂ : x₂ ≠ 0) :
    IntegrableOn (fun s : ℝ ↦ (x₁ - s) * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2)) (Ioi (0 : ℝ)) :=
  integrableOn_timeZero_coord_Ioi hα0 hα1 hx₂ (continuousOn_const.sub continuousOn_id) fun s _ ↦ by
    rw [one_mul]
    have hnsq : ‖(!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) - !₂[s, 0]‖ ^ 2 =
        (x₁ - s) ^ 2 + x₂ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      (by rw [sq_abs, hnsq]; linarith [sq_nonneg x₂])

/-! ### Poisson-kernel jump limits (`\eqref{harm}`) -/

private lemma integral_univ_poisson_kernel (x₁ : ℝ) {x₂ : ℝ} (hx₂ : 0 < x₂) :
    (∫ s : ℝ, x₂ / ((x₁ - s) ^ 2 + x₂ ^ 2)) = Real.pi := by
  have hshift : (∫ s : ℝ, x₂ / ((x₁ - s) ^ 2 + x₂ ^ 2)) =
      ∫ y : ℝ, x₂ / (y ^ 2 + x₂ ^ 2) :=
    MeasureTheory.integral_sub_left_eq_self (fun y : ℝ ↦ x₂ / (y ^ 2 + x₂ ^ 2)) volume x₁
  have hscale : (∫ u : ℝ, x₂ / ((x₂ * u) ^ 2 + x₂ ^ 2)) =
      |x₂⁻¹| • ∫ y : ℝ, x₂ / (y ^ 2 + x₂ ^ 2) :=
    MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ ↦ x₂ / (y ^ 2 + x₂ ^ 2)) x₂
  have hcongr : (fun u : ℝ ↦ x₂ / ((x₂ * u) ^ 2 + x₂ ^ 2)) =
      fun u : ℝ ↦ x₂⁻¹ * (1 + u ^ 2)⁻¹ := by
    ext u; have hpos : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hx₂.ne', hpos]; ring
  rw [hcongr, integral_const_mul, smul_eq_mul, abs_of_pos (inv_pos.mpr hx₂)] at hscale
  rw [hshift, mul_left_cancel₀ (inv_ne_zero hx₂.ne') hscale.symm, integral_univ_inv_one_add_sq]

private lemma integrable_poisson_kernel (x₁ : ℝ) {x₂ : ℝ} (hx₂ : 0 < x₂) :
    Integrable (fun s : ℝ ↦ x₂ / ((x₁ - s) ^ 2 + x₂ ^ 2)) volume := by
  have hbase : Integrable (fun y : ℝ ↦ x₂ / (y ^ 2 + x₂ ^ 2)) volume := by
    refine ((integrable_inv_one_add_sq.const_mul x₂⁻¹).comp_mul_left' (inv_ne_zero hx₂.ne')).congr
      (Eventually.of_forall fun y ↦ ?_)
    have hpos : (1 + (x₂⁻¹ * y) ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hx₂.ne', hpos]; ring
  exact hbase.comp_sub_left x₁

/-- Joint upper Poisson-kernel jump limit as $(x_1, x_2) \to (s_0, 0)$ with $x_2 > 0$. -/
theorem tendsto_timeZero_harm_joint_upper {α s₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs₀ : 0 < s₀) :
    Tendsto (fun p : ℝ × ℝ ↦ (1 / (2 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ), p.2 * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2))
      (𝓝[{p : ℝ × ℝ | 0 < p.2}] (s₀, 0)) (𝓝 ((1 / 2) * s₀ ^ (α - 1))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_rpow_const s₀ (α - 1) (Or.inl hs₀.ne')) (η / 2) (half_pos hη)
  let δ₀ : ℝ := min (s₀ / 4) (δ₁ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (half_pos hδ₁_pos)
  have hδ₀_le : δ₀ ≤ s₀ / 4 := min_le_left _ _
  have hδ₀_lt : δ₀ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos)
  let I₀ : Set ℝ := Ioc (s₀ - δ₀) (s₀ + δ₀)
  have hI₀_sub : I₀ ⊆ Ioi (0 : ℝ) := fun s hs ↦ by
    change s₀ - δ₀ < s ∧ s ≤ s₀ + δ₀ at hs
    change 0 < s; linarith
  have hint_rpow_left : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioc (0 : ℝ) (s₀ - δ₀)) := by
    have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s₀ - δ₀) (r := α - 1)
      (by linarith)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hi
  let K : ℝ := (1 / (2 * Real.pi)) *
    ((4 / δ₀ ^ 2) * (∫ s in Ioc (0 : ℝ) (s₀ - δ₀), s ^ (α - 1)) +
      16 * Real.pi * s₀ ^ (α - 1) / δ₀) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ ∫ s in Ioc (0 : ℝ) (s₀ - δ₀), s ^ (α - 1) :=
      setIntegral_nonneg measurableSet_Ioc fun _ hs ↦ Real.rpow_nonneg hs.1.le _
    dsimp [K]; positivity
  refine ⟨min (δ₀ / 2) (η / (4 * K)), lt_min (half_pos hδ₀_pos) (by positivity), ?_⟩
  rintro ⟨x₁, x₂⟩ (hx₂ : 0 < x₂) hdist
  have hx₁_dist : |x₁ - s₀| < δ₀ / 2 := by
    have h1 : dist x₁ s₀ ≤ dist (x₁, x₂) (s₀, (0 : ℝ)) :=
      (Prod.dist_eq (x := (x₁, x₂)) (y := (s₀, (0 : ℝ)))).symm ▸ le_max_left _ _
    rw [Real.dist_eq] at h1; exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist (min_le_left _ _))
  have hx₂_lt : x₂ < η / (4 * K) := by
    have h1 : dist x₂ (0 : ℝ) ≤ dist (x₁, x₂) (s₀, (0 : ℝ)) :=
      (Prod.dist_eq (x := (x₁, x₂)) (y := (s₀, (0 : ℝ)))).symm ▸ le_max_right _ _
    rw [Real.dist_eq, sub_zero, abs_of_pos hx₂] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist (min_le_right _ _))
  let P : ℝ → ℝ := fun s ↦ x₂ / ((x₁ - s) ^ 2 + x₂ ^ 2)
  have hP_int : Integrable P volume := integrable_poisson_kernel x₁ hx₂
  have hP_nn : ∀ s : ℝ, 0 ≤ P s := fun _ ↦ by dsimp [P]; positivity
  have hhalf_eq : (1 / 2) * s₀ ^ (α - 1) =
      (1 / (2 * Real.pi)) * (s₀ ^ (α - 1) * ∫ s : ℝ, P s) := by
    rw [integral_univ_poisson_kernel x₁ hx₂]; field_simp [Real.pi_ne_zero]
  have hsdiff_eq : Ioi (0 : ℝ) \ I₀ = Ioc (0 : ℝ) (s₀ - δ₀) ∪ Ioi (s₀ + δ₀) := by
    ext s; simp only [Set.mem_sdiff, I₀, mem_Ioi, mem_Ioc, mem_union, not_and, not_le]
    exact ⟨fun ⟨hs0, hnot⟩ ↦
        (le_or_gt s (s₀ - δ₀)).elim (fun h ↦ Or.inl ⟨hs0, h⟩) (fun h ↦ Or.inr (hnot h)),
      fun h ↦ h.elim (fun a ↦ ⟨a.1, fun _ ↦ by linarith [a.2]⟩)
        (fun a ↦ ⟨by linarith, fun _ ↦ a⟩)⟩
  have hdisj_lr : Disjoint (Ioc (0 : ℝ) (s₀ - δ₀)) (Ioi (s₀ + δ₀)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, mem_Ioi.mp h2]
  have hint_main := integrableOn_timeZero_harm_Ioi (x₁ := x₁) hα0 hα1 hx₂.ne'
  have hcongr : ∀ s : ℝ, x₂ * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2) = P s * s ^ (α - 1) :=
    fun _ ↦ by dsimp [P]; ring
  have hcompl_le : (∫ s in I₀ᶜ, P s) ≤ 8 * Real.pi * x₂ / δ₀ := by
    have hdom := integrable_poisson_kernel s₀ hδ₀_pos
    refine (setIntegral_mono_on hP_int.integrableOn (hdom.const_mul (8 * x₂ / δ₀)).integrableOn
      measurableSet_Ioc.compl fun s hs ↦ ?_).trans ?_
    · simp only [mem_compl_iff, mem_Ioc, not_and, not_le] at hs
      have habs_s : δ₀ ≤ |s - s₀| := (le_or_gt s (s₀ - δ₀)).elim
        (fun h1 ↦ by rw [abs_of_nonpos (by linarith)]; linarith)
        (fun h1 ↦ by have h2 := hs h1; rw [abs_of_pos (by linarith)]; linarith)
      have habs_x : δ₀ / 2 ≤ |x₁ - s| := by
        have htri : |s - s₀| ≤ |x₁ - s| + |x₁ - s₀| := by
          rw [abs_sub_comm x₁ s]
          simpa [sub_add_sub_cancel] using abs_add_le (s - x₁) (x₁ - s₀)
        linarith [(abs_lt.mp hx₁_dist).2]
      have hsq1 : δ₀ ^ 2 ≤ 4 * (x₁ - s) ^ 2 := by
        have h : (δ₀ / 2) ^ 2 ≤ |x₁ - s| ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (half_pos hδ₀_pos), abs_abs]; exact habs_x)
        rw [sq_abs] at h; linarith
      have hsq2 : (s₀ - s) ^ 2 ≤ 4 * (x₁ - s) ^ 2 := by
        have htri : |s₀ - s| ≤ 2 * |x₁ - s| := by
          have h1 : |s₀ - s| ≤ |s₀ - x₁| + |x₁ - s| := by
            simpa [sub_add_sub_cancel] using abs_add_le (s₀ - x₁) (x₁ - s)
          rw [abs_sub_comm s₀ x₁] at h1; linarith [(abs_lt.mp hx₁_dist).2]
        have h : |s₀ - s| ^ 2 ≤ (2 * |x₁ - s|) ^ 2 :=
          (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr htri
        rw [sq_abs, mul_pow, sq_abs] at h; linarith
      dsimp [P]
      calc x₂ / ((x₁ - s) ^ 2 + x₂ ^ 2)
          ≤ 8 * x₂ / ((s₀ - s) ^ 2 + δ₀ ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc x₂ * ((s₀ - s) ^ 2 + δ₀ ^ 2)
                ≤ x₂ * (4 * (x₁ - s) ^ 2 + 4 * (x₁ - s) ^ 2) :=
                  mul_le_mul_of_nonneg_left (add_le_add hsq2 hsq1) hx₂.le
              _ = 8 * x₂ * (x₁ - s) ^ 2 := by ring
              _ ≤ 8 * x₂ * ((x₁ - s) ^ 2 + x₂ ^ 2) := by nlinarith [sq_nonneg x₂]
        _ = (8 * x₂ / δ₀) * (δ₀ / ((s₀ - s) ^ 2 + δ₀ ^ 2)) := by
            field_simp [hδ₀_pos.ne']
    · rw [integral_const_mul]
      have hle :=
        (setIntegral_le_integral (s := I₀ᶜ) hdom
          (Eventually.of_forall fun _ ↦ by positivity)).trans_eq
          (integral_univ_poisson_kernel s₀ hδ₀_pos)
      calc (8 * x₂ / δ₀) * ∫ s in I₀ᶜ, δ₀ / ((s₀ - s) ^ 2 + δ₀ ^ 2)
          ≤ (8 * x₂ / δ₀) * Real.pi := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 8 * Real.pi * x₂ / δ₀ := by ring
  have hint_P : IntegrableOn (fun s : ℝ ↦ P s * s ^ (α - 1)) (Ioi (0 : ℝ)) := by
    simpa only [hcongr] using hint_main
  have hmid_le : |∫ s in I₀, P s * (s ^ (α - 1) - s₀ ^ (α - 1))| ≤ (η / 2) * Real.pi := by
    have hint_diff : IntegrableOn (fun s : ℝ ↦ P s * (s ^ (α - 1) - s₀ ^ (α - 1))) I₀ :=
      ((hint_P.mono_set hI₀_sub).sub (hP_int.integrableOn.mul_const (s₀ ^ (α - 1)))).congr_fun
        (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint_diff.norm
      (hP_int.integrableOn.const_mul (η / 2)) measurableSet_Ioc fun s hs ↦ ?_).trans ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP_nn s)]
      have hd := hδ₁ (Real.dist_eq s s₀ ▸ abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      rw [Real.dist_eq] at hd
      exact (mul_le_mul_of_nonneg_left hd.le (hP_nn s)).trans_eq (mul_comm _ _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        ((setIntegral_le_integral hP_int (Eventually.of_forall hP_nn)).trans_eq
          (integral_univ_poisson_kernel x₁ hx₂)) (by positivity)
  have hleft_sub : Ioc (0 : ℝ) (s₀ - δ₀) ⊆ Ioi 0 := fun s hs ↦ hs.1
  have hright_sub : Ioi (s₀ + δ₀) ⊆ Ioi 0 := fun s hs ↦ by
    change s₀ + δ₀ < s at hs; change 0 < s; linarith
  have hleft_le : |∫ s in Ioc (0 : ℝ) (s₀ - δ₀), P s * s ^ (α - 1)| ≤
      (4 * x₂ / δ₀ ^ 2) * ∫ s in Ioc (0 : ℝ) (s₀ - δ₀), s ^ (α - 1) := by
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      mul_nonneg (hP_nn s) (Real.rpow_nonneg hs.1.le _))]
    refine (setIntegral_mono_on (hint_P.mono_set hleft_sub)
      (hint_rpow_left.const_mul (4 * x₂ / δ₀ ^ 2)) measurableSet_Ioc fun s hs ↦ ?_).trans_eq
      (integral_const_mul _ _)
    have hgap : δ₀ / 2 ≤ x₁ - s := by linarith [(abs_lt.mp hx₁_dist).1, hs.2]
    have hsq : δ₀ ^ 2 / 4 ≤ (x₁ - s) ^ 2 + x₂ ^ 2 := by nlinarith [sq_nonneg x₂]
    dsimp [P]
    have hsp : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.1.le _
    calc x₂ / ((x₁ - s) ^ 2 + x₂ ^ 2) * s ^ (α - 1)
        ≤ (x₂ / (δ₀ ^ 2 / 4)) * s ^ (α - 1) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hx₂.le (by positivity) hsq) hsp
      _ = (4 * x₂ / δ₀ ^ 2) * s ^ (α - 1) := by ring
  have hright_le : |∫ s in Ioi (s₀ + δ₀), P s * s ^ (α - 1)| ≤
      s₀ ^ (α - 1) * (8 * Real.pi * x₂ / δ₀) := by
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (hP_nn s) (Real.rpow_nonneg (lt_trans (by linarith) hs).le _))]
    have hsub_r : Ioi (s₀ + δ₀) ⊆ I₀ᶜ := fun s hs hmem ↦ by
      simp only [I₀, mem_Ioc] at hmem; linarith [mem_Ioi.mp hs, hmem.2]
    refine (setIntegral_mono_on (hint_P.mono_set hright_sub)
      ((hP_int.integrableOn.mono_set hsub_r).mul_const (s₀ ^ (α - 1)))
      measurableSet_Ioi fun s hs ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hs₀ (by linarith [mem_Ioi.mp hs]) (by linarith))
        (hP_nn s)).trans ?_
    rw [integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hP_int.integrableOn
      (Eventually.of_forall hP_nn) hsub_r.eventuallySubset).trans hcompl_le)
      (Real.rpow_nonneg hs₀.le _)
  let J_mid := ∫ s in I₀, P s * (s ^ (α - 1) - s₀ ^ (α - 1))
  let J_left := ∫ s in Ioc (0 : ℝ) (s₀ - δ₀), P s * s ^ (α - 1)
  let J_right := ∫ s in Ioi (s₀ + δ₀), P s * s ^ (α - 1)
  let J_tail := s₀ ^ (α - 1) * ∫ s in I₀ᶜ, P s
  have hmid_diff : (∫ s in I₀, P s * s ^ (α - 1)) - s₀ ^ (α - 1) * ∫ s in I₀, P s = J_mid := by
    rw [mul_comm (s₀ ^ (α - 1)), ← integral_mul_const,
      ← integral_sub (hint_P.mono_set hI₀_sub) (hP_int.integrableOn.mul_const _)]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hsplit_main : (∫ s in Ioi (0 : ℝ), P s * s ^ (α - 1)) =
      (∫ s in I₀, P s * s ^ (α - 1)) + (J_left + J_right) := by
    have hu : Ioi (0 : ℝ) = I₀ ∪ (Ioc (0 : ℝ) (s₀ - δ₀) ∪ Ioi (s₀ + δ₀)) := by
      rw [← hsdiff_eq, union_sdiff_cancel hI₀_sub]
    have hdisj_i : Disjoint I₀ (Ioc (0 : ℝ) (s₀ - δ₀) ∪ Ioi (s₀ + δ₀)) := by
      rw [← hsdiff_eq]; exact disjoint_sdiff_self_right
    rw [hu, setIntegral_union hdisj_i (measurableSet_Ioc.union measurableSet_Ioi)
      (hint_P.mono_set hI₀_sub)
      ((hint_P.mono_set hleft_sub).union (hint_P.mono_set hright_sub)),
      setIntegral_union hdisj_lr measurableSet_Ioi (hint_P.mono_set hleft_sub)
        (hint_P.mono_set hright_sub)]
  dsimp only; simp_rw [hcongr]
  have hP_split : (∫ s : ℝ, P s) = (∫ s in I₀, P s) + ∫ s in I₀ᶜ, P s :=
    (MeasureTheory.integral_add_compl measurableSet_Ioc hP_int).symm
  rw [Real.dist_eq, hhalf_eq, hsplit_main, hP_split]
  have hrearr :
      (1 / (2 * Real.pi)) * ((∫ s in I₀, P s * s ^ (α - 1)) + (J_left + J_right)) -
      (1 / (2 * Real.pi)) * (s₀ ^ (α - 1) * ((∫ s in I₀, P s) + ∫ s in I₀ᶜ, P s)) =
      (1 / (2 * Real.pi)) * (J_mid + J_left + J_right - J_tail) := by
    dsimp [J_tail]; rw [← hmid_diff]; ring
  rw [hrearr, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have htail_nn : 0 ≤ J_tail :=
    mul_nonneg (Real.rpow_nonneg hs₀.le _)
      (setIntegral_nonneg measurableSet_Ioc.compl fun s _ ↦ hP_nn s)
  have htri1 := abs_sub (J_mid + J_left + J_right) J_tail
  rw [abs_of_nonneg htail_nn] at htri1
  have htri2 := abs_add_le (J_mid + J_left) J_right
  have htri3 := abs_add_le J_mid J_left
  have htail_bd : J_tail ≤ s₀ ^ (α - 1) * (8 * Real.pi * x₂ / δ₀) :=
    mul_le_mul_of_nonneg_left hcompl_le (Real.rpow_nonneg hs₀.le _)
  have h3 : x₂ * K < η / 4 := by rw [← lt_div_iff₀ hK_pos]; simpa [div_div] using hx₂_lt
  have h2 : x₂ * ((1 / (2 * Real.pi)) *
      ((4 / δ₀ ^ 2) * (∫ s in Ioc (0 : ℝ) (s₀ - δ₀), s ^ (α - 1)) +
        16 * Real.pi * s₀ ^ (α - 1) / δ₀)) ≤ x₂ * K := by
    apply mul_le_mul_of_nonneg_left _ hx₂.le; dsimp [K]; linarith
  have hpi : (1 / (2 * Real.pi)) * ((η / 2) * Real.pi) = η / 4 := by
    field_simp [Real.pi_ne_zero]; ring
  have hleft_rew : (4 * x₂ / δ₀ ^ 2) * ∫ s in Ioc (0 : ℝ) (s₀ - δ₀), s ^ (α - 1) =
      x₂ * ((4 / δ₀ ^ 2) * ∫ s in Ioc (0 : ℝ) (s₀ - δ₀), s ^ (α - 1)) := by ring
  have hright_rew : s₀ ^ (α - 1) * (8 * Real.pi * x₂ / δ₀) +
      s₀ ^ (α - 1) * (8 * Real.pi * x₂ / δ₀) = x₂ * (16 * Real.pi * s₀ ^ (α - 1) / δ₀) := by ring
  have hlin : |J_mid + J_left + J_right - J_tail| ≤ (η / 2) * Real.pi +
      x₂ * ((4 / δ₀ ^ 2) * (∫ s in Ioc (0 : ℝ) (s₀ - δ₀), s ^ (α - 1)) +
        16 * Real.pi * s₀ ^ (α - 1) / δ₀) := by
    calc |J_mid + J_left + J_right - J_tail|
        ≤ |J_mid| + |J_left| + |J_right| + J_tail := by linarith
      _ ≤ (η / 2) * Real.pi +
            (4 * x₂ / δ₀ ^ 2) * (∫ s in Ioc (0 : ℝ) (s₀ - δ₀), s ^ (α - 1)) +
            (s₀ ^ (α - 1) * (8 * Real.pi * x₂ / δ₀) +
              s₀ ^ (α - 1) * (8 * Real.pi * x₂ / δ₀)) := by
          linarith
      _ = (η / 2) * Real.pi +
            x₂ * ((4 / δ₀ ^ 2) * (∫ s in Ioc (0 : ℝ) (s₀ - δ₀), s ^ (α - 1)) +
              16 * Real.pi * s₀ ^ (α - 1) / δ₀) := by
          rw [hleft_rew, hright_rew]; ring
  calc (1 / (2 * Real.pi)) * |J_mid + J_left + J_right - J_tail|
      ≤ (1 / (2 * Real.pi)) * ((η / 2) * Real.pi +
          x₂ * ((4 / δ₀ ^ 2) * (∫ s in Ioc (0 : ℝ) (s₀ - δ₀), s ^ (α - 1)) +
            16 * Real.pi * s₀ ^ (α - 1) / δ₀)) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = (1 / (2 * Real.pi)) * ((η / 2) * Real.pi) +
          x₂ * ((1 / (2 * Real.pi)) *
            ((4 / δ₀ ^ 2) * (∫ s in Ioc (0 : ℝ) (s₀ - δ₀), s ^ (α - 1)) +
              16 * Real.pi * s₀ ^ (α - 1) / δ₀)) := by ring
    _ < η / 4 + η / 4 := by linarith
    _ < η := by linarith

/-- Joint lower Poisson-kernel jump limit as $(x_1, x_2) \to (s_0, 0)$ with $x_2 < 0$. -/
theorem tendsto_timeZero_harm_joint_lower {α s₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs₀ : 0 < s₀) :
    Tendsto (fun p : ℝ × ℝ ↦ (1 / (2 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ), p.2 * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2))
      (𝓝[{p : ℝ × ℝ | p.2 < 0}] (s₀, 0)) (𝓝 (-(1 / 2) * s₀ ^ (α - 1))) := by
  have hneg_map : Tendsto (fun p : ℝ × ℝ ↦ (p.1, -p.2))
      (𝓝[{p : ℝ × ℝ | p.2 < 0}] (s₀, 0)) (𝓝[{p : ℝ × ℝ | 0 < p.2}] (s₀, 0)) := by
    have ht0 : Tendsto (fun p : ℝ × ℝ ↦ (p.1, -p.2)) (𝓝 (s₀, (0 : ℝ))) (𝓝 (s₀, (0 : ℝ))) := by
      simpa using (continuous_fst.prodMk continuous_snd.neg).tendsto (s₀, (0 : ℝ))
    exact tendsto_nhdsWithin_iff.mpr ⟨ht0.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with p (hp : p.2 < 0); exact neg_pos.mpr hp⟩
  have hcomp := ((tendsto_timeZero_harm_joint_upper hα0 hα1 hs₀).comp hneg_map).neg
  rw [show -((1 / 2) * s₀ ^ (α - 1)) = -(1 / 2) * s₀ ^ (α - 1) by ring] at hcomp
  refine hcomp.congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  have hcongr : (fun s : ℝ ↦ (-p.2) * s ^ (α - 1) / ((p.1 - s) ^ 2 + (-p.2) ^ 2)) =
      fun s : ℝ ↦ -(p.2 * s ^ (α - 1) / ((p.1 - s) ^ 2 + p.2 ^ 2)) := by ext s; ring
  rw [hcongr, integral_neg]; ring

/-- Upper Poisson-kernel jump limit
$\lim_{x_2 \to 0^+} \frac{1}{2\pi} \int_0^\infty \frac{x_2 s^{\alpha - 1}}{(x_1 - s)^2 + x_2^2}\,ds
= \frac{1}{2} x_1^{\alpha - 1}$ for $0 < \alpha < 1$ and $x_1 > 0$. -/
theorem tendsto_timeZero_harm_upper {α x₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx₁ : 0 < x₁) :
    Tendsto (fun x₂ : ℝ ↦ (1 / (2 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ), x₂ * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2))
      (𝓝[>] 0) (𝓝 ((1 / 2) * x₁ ^ (α - 1))) :=
  (tendsto_timeZero_harm_joint_upper hα0 hα1 hx₁).comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with x₂ (hx₂ : 0 < x₂); exact hx₂⟩)

/-- Lower Poisson-kernel jump limit
$\lim_{x_2 \to 0^-} \frac{1}{2\pi} \int_0^\infty \frac{x_2 s^{\alpha - 1}}{(x_1 - s)^2 + x_2^2}\,ds
= -\frac{1}{2} x_1^{\alpha - 1}$ for $0 < \alpha < 1$ and $x_1 > 0$. -/
theorem tendsto_timeZero_harm_lower {α x₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx₁ : 0 < x₁) :
    Tendsto (fun x₂ : ℝ ↦ (1 / (2 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ), x₂ * s ^ (α - 1) / ((x₁ - s) ^ 2 + x₂ ^ 2))
      (𝓝[<] 0) (𝓝 (-(1 / 2) * x₁ ^ (α - 1))) :=
  (tendsto_timeZero_harm_joint_lower hα0 hα1 hx₁).comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with x₂ (hx₂ : x₂ < 0); exact hx₂⟩)

end Papers.arxiv_2305_15356
