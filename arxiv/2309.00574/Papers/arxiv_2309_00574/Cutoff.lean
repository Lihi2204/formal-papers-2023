module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On blow-up
   conditions for nonlinear higher order evolution inequalities", arXiv:2309.00574,
   https://arxiv.org/abs/2309.00574, DOI: https://doi.org/10.1007/s00028-024-01027-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2309_00574.WeakSolutions

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth Radial-Temporal Cutoffs and Scaled Cylinder Energy Estimates

Smooth radial, temporal, and spacetime cutoffs adapted to nested scaled cylinders
$Q_{r_1}^\varkappa \subset Q_{r_2}^\varkappa$, Fubini ball-integral identities for initial traces,
uniform spatial and temporal derivative bounds on dyadic shells $0 < R \le r_1 < r_2 \le 2 R$, and
a priori nonlinear cylinder energy estimates for weak solutions of higher-order evolution
inequalities in A. A. Kon'kov and A. E. Shishkov, *On blow-up conditions for nonlinear higher order
evolution inequalities* (`sn-konkov-shishkov.tex`, arXiv:2309.00574).

## Main declarations

- **Smooth radial-temporal cutoffs**: `spatialCutoff`, `temporalCutoff`,
  `cylinderCutoff`, `contDiff_spatialCutoff`,
  `contDiff_temporalCutoff`, `contDiff_cylinderCutoff`,
  `hasCompactSupport_spatialCutoff`, `hasCompactSupport_cylinderCutoff`.
- **Initial-trace Fubini ball-integral identity**: `spatialCutoff_eq_setIntegral_Ioo`,
  `integral_mul_spatialCutoff_eq_ballIntegral`,
  `integral_mul_spatialCutoff_nonneg_of_ballIntegral_nonneg`,
  `integral_mul_spatialCutoff_nonneg_of_ae_nonneg`.
- **Uniform cutoff derivative bounds**:
  `timeIteratedDeriv_cylinderCutoff_eq_zero_of_notMem`,
  `exists_timeIteratedDeriv_cylinderCutoff_bound`,
  `spatialMultiDeriv_cylinderCutoff_eq_zero_of_notMem`,
  `exists_spatialMultiDeriv_cylinderCutoff_bound`.
- **Nonlinear cylinder energy estimates**:
  `cylinderEnergy_le_cutoff_layer_sum_of_ballIntegral_nonneg`,
  `cylinderEnergy_le_cutoff_layer_sum`,
  `cylinderEnergy_le_sdiff_sum_of_ballIntegral_nonneg`,
  `cylinderEnergy_le_sdiff_sum`.

## Source correspondence

- `sn-konkov-shishkov.tex`:
  - Section 3 (`\label{L3.1}`, lines 778–929):
    `spatialCutoff`, `temporalCutoff`, `cylinderCutoff`,
    `exists_timeIteratedDeriv_cylinderCutoff_bound`,
    `exists_spatialMultiDeriv_cylinderCutoff_bound`,
    `cylinderEnergy_le_cutoff_layer_sum`.
  - Section 3 (`\label{PL3.2.5}`, lines 996–1054, 1266–1295,
    2107–2141): `cylinderEnergy_le_sdiff_sum`,
    `cylinderEnergy_le_sdiff_sum_of_ballIntegral_nonneg`.
  - Sections 1 & 4 (`\label{1.1c}`, lines 179–272, 4012–4035):
    `spatialCutoff_eq_setIntegral_Ioo`,
    `integral_mul_spatialCutoff_eq_ballIntegral`,
    `integral_mul_spatialCutoff_nonneg_of_ballIntegral_nonneg`,
    `integral_mul_spatialCutoff_nonneg_of_ae_nonneg`,
    `cylinderEnergy_le_cutoff_layer_sum_of_ballIntegral_nonneg`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2309_00574

/-! ### 1. Smooth Radial, Temporal, and Cylinder Cutoffs -/

section Cutoffs

/-- Smooth radial cutoff $\psi_s(x) = \varphi_0\bigl(\frac{r_2 - \|x\|}{r_2 - r_1}\bigr)$ on
`EuclideanSpace ℝ (Fin n)` constructed from `Real.smoothTransition`. -/
noncomputable def spatialCutoff (n : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition ((r₂ - ‖x‖) / (r₂ - r₁))

lemma spatialCutoff_def (n : ℕ) (r₁ r₂ : ℝ) :
    spatialCutoff n r₁ r₂ = fun x ↦ Real.smoothTransition ((r₂ - ‖x‖) / (r₂ - r₁)) := by rfl
lemma spatialCutoff_apply (n : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialCutoff n r₁ r₂ x = Real.smoothTransition ((r₂ - ‖x‖) / (r₂ - r₁)) := by rfl

/-- Smooth temporal cutoff $\psi_t(t) = \varphi_0(t + 2) \,
\varphi_0\bigl(\frac{r_2^\varkappa - t}{r_2^\varkappa - r_1^\varkappa}\bigr)$ with compact support
in $[-2, r_2^\varkappa]$, identically equal to $1$ on $[-1, r_1^\varkappa]$. -/
noncomputable def temporalCutoff (κ r₁ r₂ : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 2) * Real.smoothTransition ((r₂ ^ κ - t) / (r₂ ^ κ - r₁ ^ κ))

lemma temporalCutoff_def (κ r₁ r₂ : ℝ) : temporalCutoff κ r₁ r₂ = fun t ↦
    Real.smoothTransition (t + 2) * Real.smoothTransition ((r₂ ^ κ - t) / (r₂ ^ κ - r₁ ^ κ)) :=
  by rfl
lemma temporalCutoff_apply (κ r₁ r₂ t : ℝ) : temporalCutoff κ r₁ r₂ t =
    Real.smoothTransition (t + 2) * Real.smoothTransition ((r₂ ^ κ - t) / (r₂ ^ κ - r₁ ^ κ)) :=
  by rfl

/-- Smooth spacetime cutoff $\varphi(x, t) = \psi_s(x) \, \psi_t(t)$ adapted to nested scaled
cylinders $Q_{r_1}^\varkappa \subset Q_{r_2}^\varkappa$. -/
noncomputable def cylinderCutoff (n : ℕ) (κ r₁ r₂ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  spatialCutoff n r₁ r₂ z.1 * temporalCutoff κ r₁ r₂ z.2

lemma cylinderCutoff_def (n : ℕ) (κ r₁ r₂ : ℝ) :
    cylinderCutoff n κ r₁ r₂ = fun z ↦ spatialCutoff n r₁ r₂ z.1 * temporalCutoff κ r₁ r₂ z.2 :=
  by rfl
lemma cylinderCutoff_apply (n : ℕ) (κ r₁ r₂ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    cylinderCutoff n κ r₁ r₂ z = spatialCutoff n r₁ r₂ z.1 * temporalCutoff κ r₁ r₂ z.2 := by rfl

lemma spatialCutoff_nonneg (n : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ spatialCutoff n r₁ r₂ x := Real.smoothTransition.nonneg _
lemma spatialCutoff_le_one (n : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialCutoff n r₁ r₂ x ≤ 1 := Real.smoothTransition.le_one _
lemma temporalCutoff_nonneg (κ r₁ r₂ t : ℝ) : 0 ≤ temporalCutoff κ r₁ r₂ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
lemma temporalCutoff_le_one (κ r₁ r₂ t : ℝ) : temporalCutoff κ r₁ r₂ t ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (mul_one 1)
lemma cylinderCutoff_nonneg (n : ℕ) (κ r₁ r₂ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    0 ≤ cylinderCutoff n κ r₁ r₂ z :=
  mul_nonneg (spatialCutoff_nonneg n r₁ r₂ z.1) (temporalCutoff_nonneg κ r₁ r₂ z.2)
lemma cylinderCutoff_le_one (n : ℕ) (κ r₁ r₂ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    cylinderCutoff n κ r₁ r₂ z ≤ 1 :=
  (mul_le_mul (spatialCutoff_le_one n r₁ r₂ z.1) (temporalCutoff_le_one κ r₁ r₂ z.2)
    (temporalCutoff_nonneg κ r₁ r₂ z.2) zero_le_one).trans_eq (mul_one 1)

lemma spatialCutoff_eq_one_of_le {n : ℕ} {r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hr : r₁ < r₂) (hx : ‖x‖ ≤ r₁) : spatialCutoff n r₁ r₂ x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hr)).mpr (sub_le_sub_left hx r₂))
lemma spatialCutoff_eq_one_of_mem_ball {n : ℕ} {r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hr : r₁ < r₂) (hx : x ∈ Metric.ball 0 r₁) : spatialCutoff n r₁ r₂ x = 1 :=
  spatialCutoff_eq_one_of_le hr (mem_ball_zero_iff.mp hx).le
lemma spatialCutoff_eq_zero_of_le {n : ℕ} {r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hr : r₁ < r₂) (hx : r₂ ≤ ‖x‖) : spatialCutoff n r₁ r₂ x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hr).le)
lemma support_spatialCutoff {n : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    Function.support (spatialCutoff n r₁ r₂) = Metric.ball 0 r₂ := by
  ext x; rw [mem_support, spatialCutoff_apply, Ne, Real.smoothTransition.zero_iff_nonpos, not_le,
    div_pos_iff_of_pos_right (sub_pos.mpr hr), sub_pos, mem_ball_zero_iff]

/-- `spatialCutoff` has compact support for $r_1 < r_2$. -/
lemma hasCompactSupport_spatialCutoff {n : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    HasCompactSupport (spatialCutoff n r₁ r₂) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂)
    ((support_spatialCutoff hr).trans_subset Metric.ball_subset_closedBall)

/-- `spatialCutoff` is $C^\infty$ for $0 < r_1 < r_2$. -/
lemma contDiff_spatialCutoff {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ContDiff ℝ (⊤ : ℕ∞) (spatialCutoff n r₁ r₂) := by
  rw [contDiff_iff_contDiffAt]; intro x; rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hr₁] with y hy
    exact spatialCutoff_eq_one_of_mem_ball hr hy
  · exact Real.smoothTransition.contDiffAt.comp x
      ((contDiffAt_const.sub (contDiffAt_id.norm ℝ hx)).div contDiffAt_const (sub_pos.mpr hr).ne')

lemma temporalCutoff_eq_one_of_mem_Icc {κ r₁ r₂ t : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hκ : 0 < κ) (ht : t ∈ Set.Icc (-1) (r₁ ^ κ)) : temporalCutoff κ r₁ r₂ t = 1 := by
  rcases Set.mem_Icc.mp ht with ⟨ht1, ht2⟩
  rw [temporalCutoff_apply, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr (Real.rpow_lt_rpow hr₁.le hr hκ))).mpr (sub_le_sub_left ht2 _)),
    mul_one]
lemma temporalCutoff_eq_zero_of_le_neg_two {κ r₁ r₂ t : ℝ} (ht : t ≤ -2) :
    temporalCutoff κ r₁ r₂ t = 0 := by
  rw [temporalCutoff_apply, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
lemma temporalCutoff_eq_zero_of_rpow_le {κ r₁ r₂ t : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hκ : 0 < κ) (ht : r₂ ^ κ ≤ t) : temporalCutoff κ r₁ r₂ t = 0 := by
  rw [temporalCutoff_apply, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
      (sub_pos.mpr (Real.rpow_lt_rpow hr₁.le hr hκ)).le), mul_zero]
lemma temporalCutoff_zero {κ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hκ : 0 < κ) :
    temporalCutoff κ r₁ r₂ 0 = 1 :=
  temporalCutoff_eq_one_of_mem_Icc hr₁ hr hκ ⟨by norm_num, (Real.rpow_pos_of_pos hr₁ κ).le⟩
lemma iteratedDeriv_temporalCutoff_zero {i : ℕ} {κ r₁ r₂ : ℝ} (hi : 1 ≤ i)
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hκ : 0 < κ) :
    iteratedDeriv i (temporalCutoff κ r₁ r₂) 0 = 0 := by
  have hev : temporalCutoff κ r₁ r₂ =ᶠ[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (⟨by norm_num, Real.rpow_pos_of_pos hr₁ κ⟩ : (0 : ℝ) ∈ Set.Ioo (-1) (r₁ ^ κ))] with t ht
    exact temporalCutoff_eq_one_of_mem_Icc hr₁ hr hκ (Set.Ioo_subset_Icc_self ht)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp [hev.iteratedDeriv_eq, iteratedDeriv_const]

/-- `temporalCutoff` is $C^\infty$ on $\mathbb{R}$. -/
lemma contDiff_temporalCutoff (κ r₁ r₂ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (temporalCutoff κ r₁ r₂) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
lemma hasCompactSupport_temporalCutoff {κ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hκ : 0 < κ) :
    HasCompactSupport (temporalCutoff κ r₁ r₂) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := r₂ ^ κ))
    fun t ht ↦ ⟨?_, ?_⟩
  · by_contra! hlt; exact mem_support.mp ht (temporalCutoff_eq_zero_of_le_neg_two hlt.le)
  · by_contra! hgt; exact mem_support.mp ht (temporalCutoff_eq_zero_of_rpow_le hr₁ hr hκ hgt.le)
lemma cylinderCutoff_eq_one_of_mem_scaledCylinder {n : ℕ} {κ r₁ r₂ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hκ : 0 < κ)
    (hz : z ∈ scaledCylinder n r₁ κ) : cylinderCutoff n κ r₁ r₂ z = 1 := by
  rcases mem_scaledCylinder.mp hz with ⟨hz1, hz2_pos, hz2_lt⟩
  rw [cylinderCutoff_apply, spatialCutoff_eq_one_of_le hr hz1.le,
    temporalCutoff_eq_one_of_mem_Icc hr₁ hr hκ ⟨by linarith, hz2_lt.le⟩, mul_one]

/-- `cylinderCutoff` is $C^\infty$ for $0 < r_1 < r_2$. -/
lemma contDiff_cylinderCutoff {n : ℕ} {κ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ContDiff ℝ (⊤ : ℕ∞) (cylinderCutoff n κ r₁ r₂) :=
  ((contDiff_spatialCutoff hr₁ hr).comp contDiff_fst).mul
    ((contDiff_temporalCutoff κ r₁ r₂).comp contDiff_snd)

/-- `cylinderCutoff` has compact support for $0 < r_1 < r_2$ and $0 < \varkappa$. -/
lemma hasCompactSupport_cylinderCutoff {n : ℕ} {κ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hκ : 0 < κ) : HasCompactSupport (cylinderCutoff n κ r₁ r₂) :=
  HasCompactSupport.of_support_subset_isCompact
    ((hasCompactSupport_spatialCutoff hr).prod (hasCompactSupport_temporalCutoff hr₁ hr hκ))
    fun _ hz ↦ ⟨subset_tsupport _ (mem_support.mpr (mul_ne_zero_iff.mp (mem_support.mp hz)).1),
      subset_tsupport _ (mem_support.mpr (mul_ne_zero_iff.mp (mem_support.mp hz)).2)⟩

end Cutoffs

/-! ### 2. Initial-Trace Fubini Ball-Integral Identity -/

section BallIntegralIdentity

private lemma continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) := by
  simpa only [iteratedDeriv_one] using
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv 1 (by simp)

/-- Fundamental-theorem-of-calculus representation of `spatialCutoff` as an integral
of concentric open-ball indicators over $(r_1, r_2)$. -/
lemma spatialCutoff_eq_setIntegral_Ioo {n : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    spatialCutoff n r₁ r₂ x = ∫ ρ in Set.Ioo r₁ r₂, (Metric.ball 0 ρ).indicator
      (fun _ ↦ deriv Real.smoothTransition ((r₂ - ρ) / (r₂ - r₁)) / (r₂ - r₁)) x := by
  let δ : ℝ := r₂ - r₁
  have hδ : 0 < δ := sub_pos.mpr hr
  let K : ℝ → ℝ := fun ρ ↦ deriv Real.smoothTransition ((r₂ - ρ) / δ) / δ
  have hite : (fun ρ : ℝ ↦ (Metric.ball 0 ρ).indicator (fun _ ↦ K ρ) x) =
      (Set.Ioi ‖x‖).indicator K := by
    ext ρ; by_cases hxρ : x ∈ Metric.ball 0 ρ
    · rw [Set.indicator_of_mem hxρ, Set.indicator_of_mem (mem_ball_zero_iff.mp hxρ)]
    · rw [Set.indicator_of_notMem hxρ,
        Set.indicator_of_notMem fun h ↦ hxρ (mem_ball_zero_iff.mpr h)]
  have hinter : Set.Ioo r₁ r₂ ∩ Set.Ioi ‖x‖ = Set.Ioo (max r₁ ‖x‖) r₂ := by
    ext ρ; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi, max_lt_iff]; tauto
  change spatialCutoff n r₁ r₂ x =
    ∫ ρ in Set.Ioo r₁ r₂, (Metric.ball 0 ρ).indicator (fun _ ↦ K ρ) x
  rw [hite, setIntegral_indicator measurableSet_Ioi, hinter]
  rcases le_or_gt r₂ ‖x‖ with hx_ge | hx_lt
  · rw [Set.Ioo_eq_empty (not_lt.mpr (hx_ge.trans (le_max_right r₁ ‖x‖))), setIntegral_empty,
      spatialCutoff_eq_zero_of_le hr hx_ge]
  · let a : ℝ := max r₁ ‖x‖
    let G : ℝ → ℝ := fun ρ ↦ -Real.smoothTransition ((r₂ - ρ) / δ)
    have hst_cd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    have hderiv : ∀ ρ ∈ Set.uIcc a r₂, HasDerivAt G (K ρ) ρ := fun ρ _ ↦ by
      have hinner : HasDerivAt (fun s : ℝ ↦ (r₂ - s) / δ) (-(1 / δ)) ρ := by
        simpa only [zero_sub, one_div, neg_div] using
          ((hasDerivAt_const ρ r₂).fun_sub (hasDerivAt_id' ρ)).div_const δ
      have hcomp := (hst_cd.differentiable (by simp) _).hasDerivAt.comp ρ hinner
      exact (show -(deriv Real.smoothTransition ((r₂ - ρ) / δ) * -(1 / δ)) = K ρ by
        dsimp [K]; ring) ▸ hcomp.fun_neg
    have hK_cont : Continuous K := (continuous_deriv_smoothTransition.comp
      ((continuous_const.sub continuous_id).div_const δ)).div_const δ
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (max_lt hr hx_lt).le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hK_cont.intervalIntegrable a r₂),
      show G r₂ = 0 by simp [G], zero_sub, neg_neg]
    rcases le_or_gt ‖x‖ r₁ with hx_r₁ | hx_r₁
    · rw [show a = r₁ from max_eq_left hx_r₁, spatialCutoff_eq_one_of_le hr hx_r₁]
      simp [δ, div_self hδ.ne']
    · rw [show a = ‖x‖ from max_eq_right hx_r₁.le, spatialCutoff_apply]

/-- Layer-cake Fubini identity expressing $\int_{\mathbb{R}^n} v(x) \psi_s(x) \, dx$ for
$v \in L_{1,\mathrm{loc}}(\mathbb{R}^n)$ as a weighted average of concentric ball integrals
$\int_{B_\rho(0)} v(x) \, dx$ over $\rho \in (r_1, r_2)$. -/
theorem integral_mul_spatialCutoff_eq_ballIntegral {n : ℕ} {r₁ r₂ : ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemLocLpSpace n 1 v) (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ∫ x, v x * spatialCutoff n r₁ r₂ x =
      ∫ ρ in Set.Ioo r₁ r₂, (deriv Real.smoothTransition ((r₂ - ρ) / (r₂ - r₁)) / (r₂ - r₁)) *
        (∫ x in Metric.ball 0 ρ, v x) := by
  let δ : ℝ := r₂ - r₁
  let K : ℝ → ℝ := fun ρ ↦ deriv Real.smoothTransition ((r₂ - ρ) / δ) / δ
  have hv_ball := memLocLpSpace_one_iff_integrableOn.mp hv r₂ (hr₁.trans hr)
  have hK_int : IntegrableOn K (Set.Ioo r₁ r₂) volume :=
    (((continuous_deriv_smoothTransition.comp
      ((continuous_const.sub continuous_id).div_const δ)).div_const δ).continuousOn
      |>.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  let μ₁ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
  let μ₂ := volume.restrict (Set.Ioo r₁ r₂)
  let U : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {q | q.1 ∈ Metric.ball 0 q.2}
  have hU : MeasurableSet U := (show U = {q | ‖q.1‖ < q.2} by ext q; simp [U]) ▸
    (isOpen_lt continuous_fst.norm continuous_snd).measurableSet
  have hF_int := (hv_ball.mul_prod hK_int).indicator hU
  have hfub := (integral_prod _ hF_int).symm.trans (integral_prod_symm _ hF_int)
  have hlhs1 : ∫ x, v x * spatialCutoff n r₁ r₂ x =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂, v x * spatialCutoff n r₁ r₂ x := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂
    · simp [hx]
    · simp [hx, spatialCutoff_eq_zero_of_le hr
        (not_lt.mp (by simpa only [mem_ball_zero_iff] using hx))]
  have hlhs2 : ∫ x, (∫ ρ, U.indicator (fun q ↦ v q.1 * K q.2) (x, ρ) ∂μ₂) ∂μ₁ =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂, v x * spatialCutoff n r₁ r₂ x := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    have hpt : (fun ρ : ℝ ↦ U.indicator (fun q ↦ v q.1 * K q.2) (x, ρ)) =
        fun ρ : ℝ ↦ v x * (Metric.ball 0 ρ).indicator (fun _ ↦ K ρ) x := by
      ext ρ; by_cases hxρ : x ∈ Metric.ball 0 ρ
      · rw [Set.indicator_of_mem (show (x, ρ) ∈ U from hxρ), Set.indicator_of_mem hxρ]
      · rw [Set.indicator_of_notMem (show (x, ρ) ∉ U from hxρ), Set.indicator_of_notMem hxρ,
          mul_zero]
    rw [hpt, integral_const_mul, ← spatialCutoff_eq_setIntegral_Ioo hr x]
  have hrhs : ∫ ρ, (∫ x, U.indicator (fun q ↦ v q.1 * K q.2) (x, ρ) ∂μ₁) ∂μ₂ =
      ∫ ρ in Set.Ioo r₁ r₂, K ρ * (∫ x in Metric.ball 0 ρ, v x) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    have hpt : (fun x : EuclideanSpace ℝ (Fin n) ↦ U.indicator (fun q ↦ v q.1 * K q.2) (x, ρ)) =
        (Metric.ball 0 ρ).indicator (fun x ↦ K ρ * v x) := by
      ext x; by_cases hxρ : x ∈ Metric.ball 0 ρ
      · rw [Set.indicator_of_mem (show (x, ρ) ∈ U from hxρ), Set.indicator_of_mem hxρ, mul_comm]
      · rw [Set.indicator_of_notMem (show (x, ρ) ∉ U from hxρ), Set.indicator_of_notMem hxρ]
    rw [hpt, setIntegral_indicator measurableSet_ball,
      Set.inter_eq_right.mpr (Metric.ball_subset_ball (Set.mem_Ioo.mp hρ).2.le),
      integral_const_mul]
  rw [hlhs1, ← hlhs2, hfub, hrhs]

/-- Nonnegativity of $\int_{\mathbb{R}^n} v(x) \psi_s(x) \, dx$ whenever $v \in L_{1,\mathrm{loc}}$
has nonnegative ball integrals $\int_{B_\rho(0)} v(x) \, dx \ge 0$ for all $\rho \in (r_1, r_2)$. -/
theorem integral_mul_spatialCutoff_nonneg_of_ballIntegral_nonneg {n : ℕ} {r₁ r₂ : ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemLocLpSpace n 1 v) (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hball : ∀ ρ ∈ Set.Ioo r₁ r₂, 0 ≤ ∫ x in Metric.ball 0 ρ, v x) :
    0 ≤ ∫ x, v x * spatialCutoff n r₁ r₂ x := by
  rw [integral_mul_spatialCutoff_eq_ballIntegral hv hr₁ hr]
  exact setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦
    mul_nonneg (div_nonneg Real.smoothTransition.monotone.deriv_nonneg (sub_pos.mpr hr).le)
      (hball ρ hρ)

/-- Nonnegativity of $\int_{\mathbb{R}^n} v(x) \psi_s(x) \, dx$ for a.e. nonnegative
$v \in L_{1,\mathrm{loc}}(\mathbb{R}^n)$ and $0 < r_1 < r_2$. -/
theorem integral_mul_spatialCutoff_nonneg_of_ae_nonneg {n : ℕ} {r₁ r₂ : ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemLocLpSpace n 1 v) (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hv_nn : ∀ᵐ x ∂volume, 0 ≤ v x) : 0 ≤ ∫ x, v x * spatialCutoff n r₁ r₂ x :=
  integral_mul_spatialCutoff_nonneg_of_ballIntegral_nonneg hv hr₁ hr fun _ _ ↦
    setIntegral_nonneg_of_ae hv_nn

end BallIntegralIdentity

/-! ### 3. Uniform Cutoff Derivative Bounds on Dyadic Shells -/

section DerivativeBounds

private lemma iteratedDeriv_smoothTransition_of_nonpos (i : ℕ) {u : ℝ} (hu : u ≤ 0) :
    iteratedDeriv i Real.smoothTransition u = 0 := by
  have hst_cd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hopen := (show Set.EqOn Real.smoothTransition (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iio 0) from
    fun s hs ↦ Real.smoothTransition.zero_of_nonpos (Set.mem_Iio.mp hs).le).iteratedDeriv_of_isOpen
    isOpen_Iio i
  refine (closure_Iio (a := (0 : ℝ)) ▸ closure_minimal (fun s hs ↦ ?_)
    (isClosed_eq (hst_cd.continuous_iteratedDeriv i (by simp)) continuous_const)) hu
  change iteratedDeriv i Real.smoothTransition s = 0; rw [hopen hs]; simp

private lemma iteratedDeriv_smoothTransition_of_one_le {i : ℕ} (hi : 1 ≤ i) {u : ℝ} (hu : 1 ≤ u) :
    iteratedDeriv i Real.smoothTransition u = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hst_cd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hopen := (show Set.EqOn Real.smoothTransition (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 1) from
    fun s hs ↦ Real.smoothTransition.one_of_one_le (Set.mem_Ioi.mp hs).le).iteratedDeriv_of_isOpen
    isOpen_Ioi (j + 1)
  refine (closure_Ioi (a := (1 : ℝ)) ▸ closure_minimal (fun s hs ↦ ?_)
    (isClosed_eq (hst_cd.continuous_iteratedDeriv (j + 1) (by simp)) continuous_const)) hu
  change iteratedDeriv (j + 1) Real.smoothTransition s = 0
  rw [hopen hs]; simp [iteratedDeriv_const]

private lemma exists_abs_iteratedDeriv_smoothTransition_le (i : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, |iteratedDeriv i Real.smoothTransition u| ≤ M := by
  have hst_cd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont := continuous_abs.comp (hst_cd.continuous_iteratedDeriv i (by simp))
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hcont.continuousOn
  refine ⟨max (|iteratedDeriv i Real.smoothTransition u₀|) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u ↦ ?_⟩
  rcases lt_or_ge u 0 with hu0 | hu0
  · rw [iteratedDeriv_smoothTransition_of_nonpos i hu0.le, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  · rcases le_or_gt u 1 with hu1 | hu1
    · exact (hu₀ ⟨hu0, hu1⟩).trans (le_max_left _ _)
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp only [iteratedDeriv_zero, Real.smoothTransition.one_of_one_le hu1.le, abs_one]
        exact le_max_right _ _
      · rw [iteratedDeriv_smoothTransition_of_one_le hi hu1.le, abs_zero]
        exact zero_le_one.trans (le_max_right _ _)

private lemma iteratedDeriv_temporalCutoff_of_pos (k : ℕ) {κ r₁ r₂ t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (temporalCutoff κ r₁ r₂) t = (-1 : ℝ) ^ k * ((r₂ ^ κ - r₁ ^ κ)⁻¹) ^ k *
      iteratedDeriv k Real.smoothTransition ((r₂ ^ κ - t) / (r₂ ^ κ - r₁ ^ κ)) := by
  let c : ℝ := (r₂ ^ κ - r₁ ^ κ)⁻¹
  have hev : temporalCutoff κ r₁ r₂ =ᶠ[𝓝 t]
      fun s : ℝ ↦ Real.smoothTransition (c * (r₂ ^ κ - s)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (-1 : ℝ) < t by linarith)] with s hs
    rw [temporalCutoff_apply, Real.smoothTransition.one_of_one_le
      (by linarith [Set.mem_Ioi.mp hs]), one_mul, div_eq_inv_mul]
  have hval := congr_fun (iteratedDeriv_comp_const_sub k
    (fun w : ℝ ↦ Real.smoothTransition (c * w)) (r₂ ^ κ)) t
  simp only [smul_eq_mul, iteratedDeriv_comp_const_mul (Real.smoothTransition.contDiff (n := k)) c]
    at hval
  rw [hev.iteratedDeriv_eq, hval, ← mul_assoc, ← div_eq_inv_mul]

/-- For $k \ge 1$, $0 < r_1 < r_2$, and $0 < \varkappa$, $\partial_t^k \varphi(z) = 0$ at every
point $z \in \mathbb{R}_+^{n+1}$ outside $B_{r_2}(0) \times (r_1^\varkappa, r_2^\varkappa)$. -/
lemma timeIteratedDeriv_cylinderCutoff_eq_zero_of_notMem {n k : ℕ} {κ r₁ r₂ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hk : 1 ≤ k) (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hκ : 0 < κ)
    (hz : z ∈ upperHalfSpace n)
    (hnot : z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ Set.Ioo (r₁ ^ κ) (r₂ ^ κ)) :
    timeIteratedDeriv k (cylinderCutoff n κ r₁ r₂) z = 0 := by
  have hrpow := Real.rpow_lt_rpow hr₁.le hr hκ
  rw [cylinderCutoff_def, timeIteratedDeriv_mul_sep]
  by_cases hz1 : z.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂
  · rw [iteratedDeriv_temporalCutoff_of_pos k (mem_upperHalfSpace.mp hz)]
    rcases le_or_gt z.2 (r₁ ^ κ) with hle | hgt
    · rw [iteratedDeriv_smoothTransition_of_one_le hk
        ((one_le_div (sub_pos.mpr hrpow)).mpr (sub_le_sub_left hle _)), mul_zero, mul_zero]
    · have hge : r₂ ^ κ ≤ z.2 := not_lt.mp fun hlt ↦ hnot ⟨hz1, hgt, hlt⟩
      rw [iteratedDeriv_smoothTransition_of_nonpos k (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hge) (sub_pos.mpr hrpow).le), mul_zero, mul_zero]
  · rw [spatialCutoff_eq_zero_of_le hr (not_lt.mp (by simpa only [mem_ball_zero_iff] using hz1)),
      zero_mul]

/-- Uniform bound and temporal layer support localization for $\partial_t^k \varphi$ ($k \ge 1$)
on $\mathbb{R}_+^{n+1}$, with constant $C_t > 0$ depending only on $k$. -/
theorem exists_timeIteratedDeriv_cylinderCutoff_bound {k : ℕ} (hk : 1 ≤ k) :
    ∃ C_t : ℝ, 0 < C_t ∧ ∀ {n : ℕ} {κ r₁ r₂ : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ},
      0 < r₁ → r₁ < r₂ → 0 < κ → z ∈ upperHalfSpace n →
      (z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ Set.Ioo (r₁ ^ κ) (r₂ ^ κ) →
        timeIteratedDeriv k (cylinderCutoff n κ r₁ r₂) z = 0) ∧
      |timeIteratedDeriv k (cylinderCutoff n κ r₁ r₂) z| ≤ C_t / (r₂ ^ κ - r₁ ^ κ) ^ k := by
  obtain ⟨C_t, hCt_pos, hCt⟩ := exists_abs_iteratedDeriv_smoothTransition_le k
  refine ⟨C_t, hCt_pos, fun {n κ r₁ r₂ z} hr₁ hr hκ hz ↦
    ⟨timeIteratedDeriv_cylinderCutoff_eq_zero_of_notMem hk hr₁ hr hκ hz, ?_⟩⟩
  have hden := sub_pos.mpr (Real.rpow_lt_rpow hr₁.le hr hκ)
  rw [cylinderCutoff_def, timeIteratedDeriv_mul_sep,
    iteratedDeriv_temporalCutoff_of_pos k (mem_upperHalfSpace.mp hz), abs_mul, abs_mul, abs_mul,
    show |(-1 : ℝ) ^ k| = 1 by simp, one_mul, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hden k))]
  exact (mul_le_mul ((abs_of_nonneg (spatialCutoff_nonneg n r₁ r₂ z.1)).trans_le
    (spatialCutoff_le_one n r₁ r₂ z.1)) (mul_le_mul_of_nonneg_left (hCt _)
    (inv_nonneg.mpr (pow_nonneg hden.le k))) (by positivity) zero_le_one).trans_eq
    (by rw [one_mul, mul_comm, div_eq_mul_inv])

private noncomputable def normProfile (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition (4 * ‖y‖ - 1) * ‖y‖

private lemma contDiff_normProfile (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (normProfile n) := by
  rw [contDiff_iff_contDiffAt]; intro y; rcases eq_or_ne y 0 with rfl | hy
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
      (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
    have hw0 : 4 * ‖w‖ - 1 ≤ 0 := by linarith [mem_ball_zero_iff.mp hw]
    rw [normProfile, Real.smoothTransition.zero_of_nonpos hw0, zero_mul]
  · have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖) y :=
      contDiffAt_id.norm ℝ hy
    exact (Real.smoothTransition.contDiffAt.comp y
      ((contDiffAt_const.mul hnorm).sub contDiffAt_const)).mul hnorm

private lemma normProfile_eq_norm {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : 1 / 2 ≤ ‖y‖) :
    normProfile n y = ‖y‖ := by
  rw [normProfile, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- For $|\alpha| = m \ge 1$, $0 < r_1 < r_2$, and $0 < \varkappa$,
$\partial_x^\alpha \varphi(z) = 0$ at every point $z \in \mathbb{R}_+^{n+1}$ outside
$(B_{r_2}(0) \setminus B_{r_1}(0)) \times (0, r_2^\varkappa)$. -/
lemma spatialMultiDeriv_cylinderCutoff_eq_zero_of_notMem {n m : ℕ} {κ r₁ r₂ : ℝ}
    {α : Fin n → ℕ} {z : EuclideanSpace ℝ (Fin n) × ℝ} (hm : 1 ≤ m) (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hκ : 0 < κ) (hα : α ∈ multiIndexFinset n m) (hz : z ∈ upperHalfSpace n)
    (hnot : z ∉ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁) ×ˢ
      Set.Ioo 0 (r₂ ^ κ)) : spatialMultiDeriv α (cylinderCutoff n κ r₁ r₂) z = 0 := by
  have hsc_cd := contDiff_spatialCutoff (n := n) hr₁ hr
  rw [cylinderCutoff_def, spatialMultiDeriv_mul_sep]
  by_cases hz2_mem : z.2 ∈ Set.Ioo 0 (r₂ ^ κ)
  · have hz1_not : z.1 ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁ :=
      fun h1 ↦ hnot ⟨h1, hz2_mem⟩
    suffices hsp : spatialPartialDeriv α (spatialCutoff n r₁ r₂) z.1 = 0 by rw [hsp, zero_mul]
    by_cases hball1 : z.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁
    · have hev : spatialCutoff n r₁ r₂ =ᶠ[𝓝 z.1] fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball1] with y hy
        exact spatialCutoff_eq_one_of_mem_ball hr hy
      have heq : iteratedFDeriv ℝ m (spatialCutoff n r₁ r₂) z.1 =
          iteratedFDeriv ℝ m (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) z.1 := by
        simp only [← iteratedFDerivWithin_univ]
        exact (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.eq_of_nhds m
      have hf0 : iteratedFDeriv ℝ m (spatialCutoff n r₁ r₂) z.1 = 0 := by
        rw [heq, iteratedFDeriv_const_of_ne (by omega : m ≠ 0)]; rfl
      have habs := abs_spatialPartialDeriv_le_norm_iteratedFDeriv α hsc_cd z.1
      rw [mem_multiIndexFinset.mp hα, hf0, norm_zero, abs_nonpos_iff] at habs; exact habs
    · have hr₂_le : r₂ ≤ ‖z.1‖ :=
        not_lt.mp fun hlt ↦ hz1_not ⟨mem_ball_zero_iff.mpr hlt, hball1⟩
      have htsupp : tsupport (spatialPartialDeriv α (spatialCutoff n r₁ r₂)) ⊆
          Metric.closedBall 0 r₂ := (tsupport_spatialPartialDeriv_subset α _).trans
        ((support_spatialCutoff hr ▸ Subset.rfl : tsupport (spatialCutoff n r₁ r₂) ⊆
          closure (Metric.ball 0 r₂)).trans closure_ball_subset_closedBall)
      have hvanish_gt : ∀ y : EuclideanSpace ℝ (Fin n), r₂ < ‖y‖ →
          spatialPartialDeriv α (spatialCutoff n r₁ r₂) y = 0 := fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun hyt ↦
          hy.not_ge (mem_closedBall_zero_iff.mp (htsupp hyt))
      rcases lt_or_eq_of_le hr₂_le with hgt | heq_norm
      · exact hvanish_gt z.1 hgt
      · have hr₂_pos : 0 < r₂ := hr₁.trans hr
        have hcont := (contDiff_spatialPartialDeriv α hsc_cd).continuous
        have htend_seq : Tendsto (fun j : ℕ ↦ (1 + 1 / ((j : ℝ) + 1)) • z.1) atTop (𝓝 z.1) := by
          have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) + 1 / ((j : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          simpa only [add_zero, one_smul] using h1.smul (tendsto_const_nhds (x := z.1))
        refine tendsto_nhds_unique (hcont.tendsto z.1 |>.comp htend_seq)
          (tendsto_const_nhds.congr fun j ↦ (hvanish_gt _ ?_).symm)
        have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ← heq_norm]; nlinarith
  · rw [temporalCutoff_eq_zero_of_rpow_le hr₁ hr hκ
      (not_lt.mp fun hlt ↦ hz2_mem ⟨mem_upperHalfSpace.mp hz, hlt⟩), mul_zero]

/-- Uniform spatial derivative bound and annular support localization for
$\partial_x^\alpha \varphi$ ($n \ge 1$, $|\alpha| = m \ge 1$) across dyadic shells
$0 < R \le r_1 < r_2 \le 2 R$, with constant $C_x > 0$ depending only on $n$ and $m$. -/
theorem exists_spatialMultiDeriv_cylinderCutoff_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ C_x : ℝ, 0 < C_x ∧ ∀ {R r₁ r₂ κ : ℝ} {α : Fin n → ℕ} {z : EuclideanSpace ℝ (Fin n) × ℝ},
      0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R → 0 < κ →
      α ∈ multiIndexFinset n m → z ∈ upperHalfSpace n →
      (z ∉ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁) ×ˢ
          Set.Ioo 0 (r₂ ^ κ) → spatialMultiDeriv α (cylinderCutoff n κ r₁ r₂) z = 0) ∧
      |spatialMultiDeriv α (cylinderCutoff n κ r₁ r₂) z| ≤ C_x / (r₂ - r₁) ^ m := by
  choose M hM_pos hM using exists_abs_iteratedDeriv_smoothTransition_le
  let C₀ : ℝ := (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ M
  have hC₀_pos : 0 < C₀ :=
    (hM_pos 0).trans_le (Finset.le_sup' M (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp [PiLp.norm_single]⟩
  have hB_ex : ∀ i : ℕ, ∃ B : ℝ, ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖iteratedFDeriv ℝ i (normProfile n) y‖ ≤ B := fun i ↦ by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖iteratedFDeriv ℝ i (normProfile n) y‖) :=
      continuous_norm.comp ((contDiff_normProfile n).continuous_iteratedFDeriv (by simp))
    obtain ⟨y₀, _, hy₀⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn
      hsphere_ne hcont.continuousOn
    exact ⟨‖iteratedFDeriv ℝ i (normProfile n) y₀‖, fun y hy ↦ hy₀ hy⟩
  choose B hB using hB_ex
  have hIcc_ne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  let D : ℝ := max 1 ((Finset.Icc 1 m).sup' hIcc_ne B)
  have hD_one : 1 ≤ D := le_max_left _ _
  let C_x : ℝ := (m.factorial : ℝ) * C₀ * D ^ m
  have hCx_pos : 0 < C_x := mul_pos (mul_pos (Nat.cast_pos.mpr m.factorial_pos) hC₀_pos)
    (pow_pos (zero_lt_one.trans_le hD_one) m)
  refine ⟨C_x, hCx_pos, fun {R r₁ r₂ κ α z} hR hRr₁ hr₁₂ hr₂R hκ hα hz ↦ ?_⟩
  have hr₁ : 0 < r₁ := hR.trans_le hRr₁
  have hvanish := spatialMultiDeriv_cylinderCutoff_eq_zero_of_notMem hm hr₁ hr₁₂ hκ hα hz
  refine ⟨hvanish, ?_⟩
  let δ : ℝ := r₂ - r₁
  have hδ_pos : 0 < δ := sub_pos.mpr hr₁₂
  by_cases hz_mem :
      z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁) ×ˢ Set.Ioo 0 (r₂ ^ κ)
  · rcases hz_mem with ⟨⟨_, hz1_not_ball1⟩, _⟩
    have hr₁_le_norm : r₁ ≤ ‖z.1‖ :=
      not_lt.mp (by simpa only [mem_ball_zero_iff] using hz1_not_ball1)
    let x : EuclideanSpace ℝ (Fin n) := z.1
    let ρ : ℝ := ‖x‖
    have hδ_le_ρ : δ ≤ ρ := (show δ ≤ r₁ by dsimp [δ]; linarith).trans hr₁_le_norm
    have hρ_pos : 0 < ρ := hr₁.trans_le hr₁_le_norm
    let innerMap : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ r₂ / δ + (-(ρ / δ)) • normProfile n (ρ⁻¹ • y)
    have hinner_cd : ContDiff ℝ (⊤ : ℕ∞) innerMap := contDiff_const.add
      (((contDiff_normProfile n).comp (contDiff_id.const_smul ρ⁻¹)).const_smul _)
    have hev : spatialCutoff n r₁ r₂ =ᶠ[𝓝 x] (Real.smoothTransition ∘ innerMap) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show ρ / 2 < ‖x‖ by change ρ / 2 < ρ; linarith)] with y hy
      have hy_half : 1 / 2 ≤ ‖ρ⁻¹ • y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
        have hmul := mul_lt_mul_of_pos_left (hy : ρ / 2 < ‖y‖) (inv_pos.mpr hρ_pos)
        have hhalf : ρ⁻¹ * (ρ / 2) = 1 / 2 := by field_simp [hρ_pos.ne']
        linarith
      simp only [Function.comp_apply, innerMap, smul_eq_mul, normProfile_eq_norm hy_half,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), spatialCutoff_apply]
      congr 1; rw [show -(ρ / δ) * (ρ⁻¹ * ‖y‖) = -(‖y‖ / δ) by field_simp [hρ_pos.ne', hδ_pos.ne'],
        ← sub_eq_add_neg, sub_div]
    have hfderiv_eq : iteratedFDeriv ℝ m (spatialCutoff n r₁ r₂) x =
        iteratedFDeriv ℝ m (Real.smoothTransition ∘ innerMap) x := by
      simp only [← iteratedFDerivWithin_univ]
      exact (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.eq_of_nhds m
    have hC_bound : ∀ i, i ≤ m →
        ‖iteratedFDeriv ℝ i Real.smoothTransition (innerMap x)‖ ≤ C₀ := fun i hi ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact (hM i _).trans (Finset.le_sup' M (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    have hD_bound : ∀ i, 1 ≤ i → i ≤ m →
        ‖iteratedFDeriv ℝ i innerMap x‖ ≤ (D / δ) ^ i := fun i hi1 him ↦ by
      let scaledNorm : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ normProfile n (ρ⁻¹ • y)
      have hprof_i : ContDiff ℝ i (normProfile n) := (contDiff_normProfile n).of_le (by simp)
      have hscaled_i : ContDiff ℝ i scaledNorm := hprof_i.comp (contDiff_id.const_smul ρ⁻¹)
      have hadd := iteratedFDeriv_add_apply (i := i) (𝕜 := ℝ) (x := x)
        (f := fun _ : EuclideanSpace ℝ (Fin n) ↦ r₂ / δ)
        (g := fun y : EuclideanSpace ℝ (Fin n) ↦ (-(ρ / δ)) • scaledNorm y)
        contDiffAt_const (hscaled_i.const_smul (-(ρ / δ))).contDiffAt
      have hc0 : iteratedFDeriv ℝ i (fun _ : EuclideanSpace ℝ (Fin n) ↦ r₂ / δ) x = 0 := by
        rw [iteratedFDeriv_const_of_ne (by omega : i ≠ 0)]; rfl
      change ‖iteratedFDeriv ℝ i ((fun _ ↦ r₂ / δ) + fun y ↦ (-(ρ / δ)) • scaledNorm y) x‖ ≤ _
      rw [hadd, hc0, zero_add, iteratedFDeriv_const_smul_apply' hscaled_i.contDiffAt,
        show scaledNorm = fun y ↦ normProfile n (ρ⁻¹ • y) from rfl,
        iteratedFDeriv_comp_const_smul ρ⁻¹ hprof_i, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hρ_pos hδ_pos),
        abs_of_pos (pow_pos (inv_pos.mpr hρ_pos) i)]
      have hunit : ρ⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
        exact inv_mul_cancel₀ hρ_pos.ne'
      have hBi : ‖iteratedFDeriv ℝ i (normProfile n) (ρ⁻¹ • x)‖ ≤ D ^ i :=
        ((hB i _ hunit).trans ((Finset.le_sup' B (Finset.mem_Icc.mpr ⟨hi1, him⟩)).trans
          (le_max_right _ _))).trans (le_self_pow₀ hD_one (by omega : i ≠ 0))
      have hscale_le : ρ / δ * (ρ⁻¹) ^ i ≤ (δ⁻¹) ^ i := by
        rw [(Nat.sub_add_cancel hi1).symm, pow_succ, pow_succ, div_eq_mul_inv,
          show ρ * δ⁻¹ * ((ρ⁻¹) ^ (i - 1) * ρ⁻¹) = (ρ * ρ⁻¹) * (δ⁻¹ * (ρ⁻¹) ^ (i - 1)) by ring,
          mul_inv_cancel₀ hρ_pos.ne', one_mul, mul_comm ((δ⁻¹) ^ (i - 1)) δ⁻¹]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.mpr hρ_pos.le) (inv_anti₀ hδ_pos hδ_le_ρ) (i - 1))
          (inv_nonneg.mpr hδ_pos.le)
      exact ((mul_assoc (ρ / δ) ((ρ⁻¹) ^ i) _).symm ▸ mul_le_mul hscale_le hBi (norm_nonneg _)
        (pow_nonneg (inv_nonneg.mpr hδ_pos.le) i)).trans_eq
        (by rw [div_eq_mul_inv, mul_pow, mul_comm])
    have hcomp_le := norm_iteratedFDeriv_comp_le (Real.smoothTransition.contDiff (n := m))
      (hinner_cd.of_le (by simp) : ContDiff ℝ m innerMap) le_rfl x hC_bound hD_bound
    have habs := abs_spatialPartialDeriv_le_norm_iteratedFDeriv α
      (contDiff_spatialCutoff hr₁ hr₁₂) x
    rw [mem_multiIndexFinset.mp hα, hfderiv_eq] at habs
    have hsp_le : |spatialPartialDeriv α (spatialCutoff n r₁ r₂) x| ≤ C_x / δ ^ m :=
      (habs.trans hcomp_le).trans_eq (by rw [div_pow, mul_div_assoc'])
    have ht_abs : |temporalCutoff κ r₁ r₂ z.2| ≤ 1 :=
      (abs_of_nonneg (temporalCutoff_nonneg κ r₁ r₂ z.2)).trans_le
        (temporalCutoff_le_one κ r₁ r₂ z.2)
    rw [cylinderCutoff_def, spatialMultiDeriv_mul_sep, abs_mul]
    exact (mul_le_mul hsp_le ht_abs (abs_nonneg _)
      (div_nonneg hCx_pos.le (pow_nonneg hδ_pos.le m))).trans_eq (mul_one _)
  · rw [hvanish hz_mem, abs_zero]; exact div_nonneg hCx_pos.le (pow_nonneg hδ_pos.le m)

end DerivativeBounds

/-! ### 4. Nonlinear Cylinder Energy A Priori Estimates -/

section CylinderEnergyEstimates

private lemma abs_setIntegral_upperHalfSpace_cutoff_le {n l : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {w ψ g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (B : ℝ)
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ upperHalfSpace n)
    (hwψ_int : IntegrableOn (fun z ↦ (-1 : ℝ) ^ l * w z * ψ z) (upperHalfSpace n) volume)
    (hg_int : IntegrableOn g S volume) (hψ_zero : ∀ z ∈ upperHalfSpace n, z ∉ S → ψ z = 0)
    (hbound : ∀ᵐ z ∂(volume.restrict S), |w z| * |ψ z| ≤ B * g z) :
    |∫ z in upperHalfSpace n, (-1 : ℝ) ^ l * w z * ψ z| ≤ B * ∫ z in S, g z := by
  let fn : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ (-1 : ℝ) ^ l * w z * ψ z
  have hind : ∫ z in upperHalfSpace n, fn z = ∫ z in upperHalfSpace n, S.indicator fn z :=
    setIntegral_congr_fun (measurableSet_upperHalfSpace n) fun z hz ↦ by
      by_cases hzS : z ∈ S
      · exact (Set.indicator_of_mem hzS fn).symm
      · rw [Set.indicator_of_notMem hzS fn]; dsimp only [fn]; rw [hψ_zero z hz hzS, mul_zero]
  rw [hind, setIntegral_indicator hS_meas, Set.inter_eq_right.mpr hS_sub]
  have hint_S : IntegrableOn (fun z ↦ |(-1 : ℝ) ^ l * w z * ψ z|) S volume := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using (hwψ_int.mono_set hS_sub).norm
  refine (abs_integral_le_integral_abs.trans
    (integral_mono_ae hint_S (hg_int.const_mul B) ?_)).trans_eq (integral_const_mul B _)
  filter_upwards [hbound] with z hz
  rwa [abs_mul, abs_mul, show |(-1 : ℝ) ^ l| = 1 by simp, one_mul]

private lemma initialTrace_cylinderCutoff_integral_nonneg {n k : ℕ} {κ r₁ r₂ : ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} (hk : 1 ≤ k)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hκ : 0 < κ) (hball : ∀ ρ ∈ Set.Ioo r₁ r₂,
      0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) :
    0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k,
      (-1 : ℝ) ^ (i : ℕ) * uInit ⟨k - 1 - (i : ℕ), by omega⟩ x *
        timeIteratedDeriv (i : ℕ) (cylinderCutoff n κ r₁ r₂) (x, 0) := by
  have hinit_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin k,
      (-1 : ℝ) ^ (i : ℕ) * uInit ⟨k - 1 - (i : ℕ), by omega⟩ x *
        timeIteratedDeriv (i : ℕ) (cylinderCutoff n κ r₁ r₂) (x, 0)) =
      fun x ↦ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x * spatialCutoff n r₁ r₂ x := by
    ext x; rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp only [pow_zero, one_mul, Nat.sub_zero, timeIteratedDeriv_zero, cylinderCutoff_apply,
        temporalCutoff_zero hr₁ hr₁₂ hκ, mul_one]
    · intro i _ hi_ne
      simp only [cylinderCutoff_def, timeIteratedDeriv_mul_sep, iteratedDeriv_temporalCutoff_zero
        (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hi_ne (Fin.ext h0)) hr₁ hr₁₂ hκ, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hinit_eq]; exact integral_mul_spatialCutoff_nonneg_of_ballIntegral_nonneg
    (huInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) hr₁ hr₁₂ hball

/-- A priori estimate bounding the inner cylinder energy $C \, E(r_1)$ on dyadic shells
$0 < R \le r_1 < r_2 \le 2 R$ by the temporal layer $L^1$ integral and spatial annular $L^p$
integral whenever all concentric ball integrals of $u_{k - 1}$ are nonnegative on $(r_1, r_2)$. -/
theorem cylinderEnergy_le_cutoff_layer_sum_of_ballIntegral_nonneg {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R r₁ r₂ : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R →
      (∀ ρ ∈ Set.Ioo r₁ r₂,
        0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      C * cylinderEnergy n κ f u r₁ ≤
        (1 / (r₂ ^ κ - r₁ ^ κ) ^ k) *
          (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ Set.Ioo (r₁ ^ κ) (r₂ ^ κ),
            |u z|) +
        (1 / (r₂ - r₁) ^ m) *
          (∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁) ×ˢ
            Set.Ioo 0 (r₂ ^ κ), |u z| ^ p) := by
  obtain ⟨C_t, hCt_pos, hCt⟩ := exists_timeIteratedDeriv_cylinderCutoff_bound hk
  obtain ⟨C_x, hCx_pos, hCx⟩ := exists_spatialMultiDeriv_cylinderCutoff_bound hn hm
  have hcard_pos : 0 < ((multiIndexFinset n m).card : ℝ) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨Pi.single ⟨0, by omega⟩ m, single_mem_multiIndexFinset _ m⟩)
  let K : ℝ := C_t + ((multiIndexFinset n m).card : ℝ) * A * C_x
  have hK_right_pos : 0 < ((multiIndexFinset n m).card : ℝ) * A * C_x :=
    mul_pos (mul_pos hcard_pos hA) hCx_pos
  have hK_pos : 0 < K := add_pos hCt_pos hK_right_pos
  refine ⟨K⁻¹, inv_pos.mpr hK_pos,
    fun {a uInit f u R r₁ r₂} ha huInit hf hu hR hRr₁ hr₁₂ hr₂R hball ↦ ?_⟩
  have hr₁ := hR.trans_le hRr₁
  have hrpow_pos := Real.rpow_pos_of_pos hr₁ κ
  have hrpow_lt := Real.rpow_lt_rpow hr₁.le hr₁₂ hκ
  rcases isGlobalWeakSolution_iff.mp hu with ⟨hu1, hup, huf, hweak⟩
  let φ := cylinderCutoff n κ r₁ r₂
  have hφ_cd := contDiff_cylinderCutoff (n := n) (κ := κ) hr₁ hr₁₂
  have hφ_supp := hasCompactSupport_cylinderCutoff (n := n) hr₁ hr₁₂ hκ
  have hφ_nn := cylinderCutoff_nonneg n κ r₁ r₂
  have hinit_nn := initialTrace_cylinderCutoff_integral_nonneg hk huInit hr₁ hr₁₂ hκ hball
  have henergy_le : cylinderEnergy n κ f u r₁ ≤ ∫ z in upperHalfSpace n, f |u z| * φ z := by
    have hcongr : ∫ z in scaledCylinder n r₁ κ, f |u z| =
        ∫ z in scaledCylinder n r₁ κ, f |u z| * φ z :=
      setIntegral_congr_fun (measurableSet_scaledCylinder n r₁ κ) fun z hz ↦ by
        rw [show φ z = 1 from cylinderCutoff_eq_one_of_mem_scaledCylinder hr₁ hr₁₂ hκ hz, mul_one]
    rw [cylinderEnergy_apply, hcongr]
    exact setIntegral_mono_set (huf.integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp)
      (Eventually.of_forall fun z ↦ mul_nonneg (hf.nonneg (abs_nonneg (u z))) (hφ_nn z))
      (Eventually.of_forall (scaledCylinder_subset_upperHalfSpace n r₁ κ))
  let St := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ Set.Ioo (r₁ ^ κ) (r₂ ^ κ)
  have hSt_meas : MeasurableSet St := measurableSet_ball.prod measurableSet_Ioo
  have hSt_sub_cyl : St ⊆ scaledCylinder n r₂ κ := fun z ⟨hz1, hz2⟩ ↦
    mem_scaledCylinder.mpr ⟨mem_ball_zero_iff.mp hz1, hrpow_pos.trans hz2.1, hz2.2⟩
  have hSt_sub_half := hSt_sub_cyl.trans (scaledCylinder_subset_upperHalfSpace n r₂ κ)
  have htime_int : IntegrableOn (fun z ↦ (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z)
      (upperHalfSpace n) volume := by
    have h1 : IntegrableOn (fun z ↦ (-1 : ℝ) ^ k * (u z * timeIteratedDeriv k φ z))
        (upperHalfSpace n) volume := (hu1.integrableOn_mul_of_hasCompactSupport
      (continuous_timeIteratedDeriv k hφ_cd)
      (hasCompactSupport_timeIteratedDeriv k hφ_supp)).const_mul ((-1 : ℝ) ^ k)
    simpa only [mul_assoc] using h1
  have hu_abs_St : IntegrableOn (fun z ↦ |u z|) St volume := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using
      (hu1.integrableOn_of_subset_scaledCylinder hSt_sub_cyl).norm
  have htime_bound : |∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z| ≤
      C_t * ((1 / (r₂ ^ κ - r₁ ^ κ) ^ k) * ∫ z in St, |u z|) := by
    refine (abs_setIntegral_upperHalfSpace_cutoff_le (C_t / (r₂ ^ κ - r₁ ^ κ) ^ k) hSt_meas
      hSt_sub_half htime_int hu_abs_St (fun z hz hzS ↦ (hCt hr₁ hr₁₂ hκ hz).1 hzS) ?_).trans_eq
      (by rw [div_eq_mul_one_div, mul_assoc])
    filter_upwards [ae_restrict_mem hSt_meas] with z hzS; rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hCt hr₁ hr₁₂ hκ (hSt_sub_half hzS)).2 (abs_nonneg _)
  let Sx := (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁) ×ˢ
    Set.Ioo 0 (r₂ ^ κ)
  have hSx_meas : MeasurableSet Sx :=
    (measurableSet_ball.diff measurableSet_ball).prod measurableSet_Ioo
  have hSx_sub_cyl : Sx ⊆ scaledCylinder n r₂ κ := fun z ⟨⟨hz1, _⟩, hz2⟩ ↦
    mem_scaledCylinder.mpr ⟨mem_ball_zero_iff.mp hz1, hz2.1, hz2.2⟩
  have hSx_sub_half := hSx_sub_cyl.trans (scaledCylinder_subset_upperHalfSpace n r₂ κ)
  have hup_Sx := hup.integrableOn_abs_rpow_of_subset_scaledCylinder hp hSx_sub_cyl
  have hspace_sum_int : ∀ α ∈ multiIndexFinset n m,
      IntegrableOn (fun z ↦ (-1 : ℝ) ^ m * a α z (u z) * spatialMultiDeriv α φ z)
        (upperHalfSpace n) volume := fun α hα ↦ by
    have h1 : IntegrableOn (fun z ↦ (-1 : ℝ) ^ m * (a α z (u z) * spatialMultiDeriv α φ z))
        (upperHalfSpace n) volume := (ha.integrableOn_mul_of_hasCompactSupport hp hα hup
      (continuous_spatialMultiDeriv α hφ_cd)
      (hasCompactSupport_spatialMultiDeriv α hφ_supp)).const_mul ((-1 : ℝ) ^ m)
    simpa only [mul_assoc] using h1
  have hspace_term : ∀ α ∈ multiIndexFinset n m,
      |∫ z in upperHalfSpace n, (-1 : ℝ) ^ m * a α z (u z) * spatialMultiDeriv α φ z| ≤
        (A * C_x) * ((1 / (r₂ - r₁) ^ m) * ∫ z in Sx, |u z| ^ p) := fun α hα ↦ by
    rcases isAdmissibleOperator_iff.mp ha α hα with ⟨_, _, hgrowth⟩
    refine (abs_setIntegral_upperHalfSpace_cutoff_le (A * C_x / (r₂ - r₁) ^ m) hSx_meas
      hSx_sub_half (hspace_sum_int α hα) hup_Sx
      (fun z hz hzS ↦ (hCx hR hRr₁ hr₁₂ hr₂R hκ hα hz).1 hzS) ?_).trans_eq
      (by rw [div_eq_mul_one_div, mul_assoc])
    have hg_Sx : ∀ᵐ z ∂(volume.restrict Sx), ∀ ζ : ℝ, |a α z ζ| ≤ A * |ζ| ^ p := by
      rw [← Measure.restrict_restrict_of_subset hSx_sub_half]; exact ae_restrict_of_ae hgrowth
    filter_upwards [ae_restrict_mem hSx_meas, hg_Sx] with z hzS hgz
    exact (mul_le_mul (hgz (u z)) (hCx hR hRr₁ hr₁₂ hr₂R hκ hα (hSx_sub_half hzS)).2
      (abs_nonneg _) (mul_nonneg hA.le (Real.rpow_nonneg (abs_nonneg _) p))).trans_eq (by ring)
  have hspace_bound : |∫ z in upperHalfSpace n,
      ∑ α ∈ multiIndexFinset n m, (-1 : ℝ) ^ m * a α z (u z) * spatialMultiDeriv α φ z| ≤
      (((multiIndexFinset n m).card : ℝ) * A * C_x) *
        ((1 / (r₂ - r₁) ^ m) * ∫ z in Sx, |u z| ^ p) := by
    rw [integral_finsetSum _ hspace_sum_int]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hspace_term)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hIt_nn := mul_nonneg (one_div_nonneg.mpr (pow_nonneg (sub_pos.mpr hrpow_lt).le k))
    (setIntegral_nonneg (μ := volume) hSt_meas fun z _ ↦ abs_nonneg (u z))
  have hIx_nn := mul_nonneg (one_div_nonneg.mpr (pow_nonneg (sub_pos.mpr hr₁₂).le m))
    (setIntegral_nonneg (μ := volume) hSx_meas fun z _ ↦ Real.rpow_nonneg (abs_nonneg (u z)) p)
  let I₁ := ∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z
  let I₂ := ∫ z in upperHalfSpace n,
    ∑ α ∈ multiIndexFinset n m, (-1 : ℝ) ^ m * a α z (u z) * spatialMultiDeriv α φ z
  have hdiff_le : I₁ - I₂ ≤ |I₁| + |I₂| := by
    have hnorm := norm_sub_le I₁ I₂; simp only [Real.norm_eq_abs] at hnorm
    exact (le_abs_self _).trans hnorm
  have htotal : cylinderEnergy n κ f u r₁ ≤ K * ((1 / (r₂ ^ κ - r₁ ^ κ) ^ k) * (∫ z in St, |u z|) +
      (1 / (r₂ - r₁) ^ m) * (∫ z in Sx, |u z| ^ p)) :=
    ((((le_add_of_nonneg_of_le hinit_nn henergy_le).trans (hweak φ hφ_cd hφ_supp hφ_nn)).trans
      hdiff_le).trans (add_le_add htime_bound hspace_bound)).trans ((add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK_right_pos.le) hIt_nn)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCt_pos.le) hIx_nn)).trans_eq
        (mul_add K _ _).symm)
  exact (mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hK_pos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul])

/-- A priori estimate bounding the inner cylinder energy $C \, E(r_1)$ on dyadic shells
$0 < R \le r_1 < r_2 \le 2 R$ by the temporal layer $L^1$ integral and spatial annular $L^p$
integral for any global weak solution with a.e. nonnegative initial trace $u_{k - 1} \ge 0$. -/
theorem cylinderEnergy_le_cutoff_layer_sum {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R r₁ r₂ : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R →
      (∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      C * cylinderEnergy n κ f u r₁ ≤
        (1 / (r₂ ^ κ - r₁ ^ κ) ^ k) *
          (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ Set.Ioo (r₁ ^ κ) (r₂ ^ κ),
            |u z|) +
        (1 / (r₂ - r₁) ^ m) *
          (∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁) ×ˢ
            Set.Ioo 0 (r₂ ^ κ), |u z| ^ p) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    cylinderEnergy_le_cutoff_layer_sum_of_ballIntegral_nonneg hn hk hm hA hp hκ
  exact ⟨C, hC_pos, fun ha huInit hf hu hR hRr₁ hr₁₂ hr₂R huInit_nn ↦
    hC ha huInit hf hu hR hRr₁ hr₁₂ hr₂R fun _ _ ↦ setIntegral_nonneg_of_ae huInit_nn⟩

/-- Cylinder-difference variant bounding $C \, E(r_1)$ on dyadic shells
$0 < R \le r_1 < r_2 \le 2 R$ by $L^1$ and $L^p$ integrals over
$Q_{r_2}^\varkappa \setminus Q_{r_1}^\varkappa$ under nonnegativity of concentric ball integrals of
$u_{k - 1}$ on $(r_1, r_2)$. -/
theorem cylinderEnergy_le_sdiff_sum_of_ballIntegral_nonneg {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R r₁ r₂ : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R →
      (∀ ρ ∈ Set.Ioo r₁ r₂,
        0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      C * cylinderEnergy n κ f u r₁ ≤
        (1 / (r₂ ^ κ - r₁ ^ κ) ^ k) *
          (∫ z in scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ, |u z|) +
        (1 / (r₂ - r₁) ^ m) *
          (∫ z in scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ, |u z| ^ p) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    cylinderEnergy_le_cutoff_layer_sum_of_ballIntegral_nonneg hn hk hm hA hp hκ
  refine ⟨C, hC_pos, fun {a uInit f u R r₁ r₂} ha huInit hf hu hR hRr₁ hr₁₂ hr₂R hball ↦ ?_⟩
  have hr₁ := hR.trans_le hRr₁
  have hrpow_pos := Real.rpow_pos_of_pos hr₁ κ
  have hrpow_lt := Real.rpow_lt_rpow hr₁.le hr₁₂ hκ
  rcases isGlobalWeakSolution_iff.mp hu with ⟨hu1, hup, _, _⟩
  have hint_t : IntegrableOn (fun z ↦ |u z|)
      (scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ) volume := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using
      (hu1.integrableOn_of_subset_scaledCylinder Set.sdiff_subset).norm
  have hint_x := hup.integrableOn_abs_rpow_of_subset_scaledCylinder hp
    (Set.sdiff_subset : scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ ⊆ scaledCylinder n r₂ κ)
  exact (hC ha huInit hf hu hR hRr₁ hr₁₂ hr₂R hball).trans (add_le_add
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_t
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun z ⟨hz1, hz2⟩ ↦
        ⟨mem_scaledCylinder.mpr ⟨mem_ball_zero_iff.mp hz1, hrpow_pos.trans hz2.1, hz2.2⟩,
          fun hz_in ↦ hz2.1.not_gt (mem_scaledCylinder.mp hz_in).2.2⟩))
      (one_div_nonneg.mpr (pow_nonneg (sub_pos.mpr hrpow_lt).le k)))
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_x
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (Eventually.of_forall fun z ⟨⟨hz1, hz1_not⟩, hz2⟩ ↦
        ⟨mem_scaledCylinder.mpr ⟨mem_ball_zero_iff.mp hz1, hz2.1, hz2.2⟩,
          fun hz_in ↦ hz1_not (mem_ball_zero_iff.mpr (mem_scaledCylinder.mp hz_in).1)⟩))
      (one_div_nonneg.mpr (pow_nonneg (sub_pos.mpr hr₁₂).le m))))

/-- Cylinder-difference variant bounding $C \, E(r_1)$ on dyadic shells
$0 < R \le r_1 < r_2 \le 2 R$ by $L^1$ and $L^p$ integrals over
$Q_{r_2}^\varkappa \setminus Q_{r_1}^\varkappa$ for any global weak solution with a.e. nonnegative
initial trace $u_{k - 1} \ge 0$. -/
theorem cylinderEnergy_le_sdiff_sum {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R r₁ r₂ : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R →
      (∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      C * cylinderEnergy n κ f u r₁ ≤
        (1 / (r₂ ^ κ - r₁ ^ κ) ^ k) *
          (∫ z in scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ, |u z|) +
        (1 / (r₂ - r₁) ^ m) *
          (∫ z in scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ, |u z| ^ p) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    cylinderEnergy_le_sdiff_sum_of_ballIntegral_nonneg hn hk hm hA hp hκ
  exact ⟨C, hC_pos, fun ha huInit hf hu hR hRr₁ hr₁₂ hr₂R huInit_nn ↦
    hC ha huInit hf hu hR hRr₁ hr₁₂ hr₂R fun _ _ ↦ setIntegral_nonneg_of_ae huInit_nn⟩

end CylinderEnergyEstimates

end Papers.arxiv_2309_00574
