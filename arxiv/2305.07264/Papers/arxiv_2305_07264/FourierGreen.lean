module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Wu, "Simple blow-up solutions of
   singular Liouville equations", arXiv:2305.07264v1, https://arxiv.org/abs/2305.07264v1, DOI:
   https://doi.org/10.1090/proc/16639. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2305_07264.BubbleModeZeroODE
public import Papers.arxiv_2305_07264.ModeLBounds
public import Papers.arxiv_2305_07264.ModeLODE
public import Papers.arxiv_2305_07264.PolarCalculus

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Angular Fourier Projections and Planar Fourier-Green Operator

Angular Fourier projections (`radProj0`, `cosProj`, `sinProj`), mode-summed planar Green's
operator `fourierGreenOp`, uniform convergence, continuity, linearity under subtraction, and
weighted `solWeight` bounds in the non-quantized regime $\alpha > -1$, $\alpha \notin \mathbb{N}$,
proved under standard Lean axioms.

## Main declarations

* `radProj0`, `cosProj`, `sinProj`: angular Fourier projections with continuity, subtraction
  linearity, and weighted `rhsWeight` bounds.
* `modeGreenTerm`, `fourierGreenOp`, `modeGreenTerm_continuousOn`, `exists_fourierGreenOp_bound`,
  `fourierGreenOp_sub`, `continuousOn_bubblePotential_punctured`: Fourier-Green operator, uniform
  convergence, `solWeight` bound, and linearity on `closedBall 0 R`.

## Source correspondence

`main.tex` (`arXiv:2305.07264`) §2: Fourier decomposition of the
linearized operator and uniform weighted inversion.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_07264

open Filter MeasureTheory Metric Set Topology

/-! ### Part 1: Angular Fourier Projections on `closedBall 0 R` -/

/-- Radial (mode-`0`) angular average `(2π)⁻¹ ∫_0^{2π} g(r e^{iθ}) dθ`. -/
def radProj0 (g : ℂ → ℝ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ)
/-- Definitional unfolding of `radProj0`. -/
theorem radProj0_def (g : ℂ → ℝ) (r : ℝ) : radProj0 g r =
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) := by rfl
/-- Cosine Fourier projection `π⁻¹ ∫_0^{2π} g(r e^{iθ}) cos(l θ) dθ`. -/
def cosProj (g : ℂ → ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) * Real.cos ((l : ℝ) * θ)
/-- Definitional unfolding of `cosProj`. -/
theorem cosProj_def (g : ℂ → ℝ) (l : ℕ) (r : ℝ) : cosProj g l r = Real.pi⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) * Real.cos ((l : ℝ) * θ) := by rfl
/-- Sine Fourier projection `π⁻¹ ∫_0^{2π} g(r e^{iθ}) sin(l θ) dθ`. -/
def sinProj (g : ℂ → ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) * Real.sin ((l : ℝ) * θ)
/-- Definitional unfolding of `sinProj`. -/
theorem sinProj_def (g : ℂ → ℝ) (l : ℕ) (r : ℝ) : sinProj g l r = Real.pi⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) * Real.sin ((l : ℝ) * θ) := by rfl

private lemma circleMap_mem_closedBall {R r : ℝ} (hr : r ∈ Icc 0 R) (θ : ℝ) :
    circleMap 0 r θ ∈ closedBall (0 : ℂ) R := by
  rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg hr.1]; exact hr.2

private lemma continuous_cos_mul (l : ℕ) : Continuous (fun θ : ℝ ↦ Real.cos ((l : ℝ) * θ)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)
private lemma continuous_sin_mul (l : ℕ) : Continuous (fun θ : ℝ ↦ Real.sin ((l : ℝ) * θ)) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

/-- Continuity in radius `r ∈ [0, R]` of weighted angular integrals
`∫ θ in 0..2π, g (circleMap 0 r θ) * w θ`. -/
theorem continuousOn_circleMap_integral_mul {R : ℝ} {g : ℂ → ℝ}
    (hg : ContinuousOn g (closedBall 0 R)) {w : ℝ → ℝ} (hw : Continuous w) :
    ContinuousOn (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) * w θ)
      (Icc 0 R) := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuousOn (s := Icc 0 (2 * Real.pi)))
  rw [show (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) * w θ) =
      fun r : ℝ ↦ ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 r θ) * w θ from
    funext fun _ ↦ intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ max M₁ 0 * max M₂ 0)
    (fun r hr ↦ ((hg.comp (continuous_circleMap 0 r).continuousOn fun θ _ ↦
      circleMap_mem_closedBall hr θ).mul hw.continuousOn).aestronglyMeasurable measurableSet_Ioc)
    (fun r hr ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      rw [norm_mul]
      exact mul_le_mul ((hM₁ _ (circleMap_mem_closedBall hr θ)).trans (le_max_left _ _))
        ((hM₂ θ ⟨hθ.1.le, hθ.2⟩).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
    (integrableOn_const (measure_Ioc_lt_top (a := (0 : ℝ)) (b := 2 * Real.pi)).ne) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
  have hcm : Continuous (fun r : ℝ ↦ circleMap 0 r θ) := by
    rw [show (fun r : ℝ ↦ circleMap 0 r θ) = fun r : ℝ ↦ (r : ℂ) * Complex.exp (θ * Complex.I) from
      funext fun r ↦ circleMap_zero r θ]
    exact Complex.continuous_ofReal.mul continuous_const
  exact (hg.comp hcm.continuousOn fun r hr ↦ circleMap_mem_closedBall hr θ).mul continuousOn_const

/-- Continuity of `radProj0 g` on `[0, R]` for `g` continuous on `closedBall 0 R`. -/
theorem radProj0_continuousOn {R : ℝ} {g : ℂ → ℝ} (hg : ContinuousOn g (closedBall 0 R)) :
    ContinuousOn (radProj0 g) (Icc 0 R) :=
  ((continuousOn_const (c := (2 * Real.pi)⁻¹)).mul
    (continuousOn_circleMap_integral_mul hg (w := fun _ ↦ (1 : ℝ)) continuous_const)).congr
    fun _ _ ↦ by simp only [radProj0_def, mul_one, Pi.mul_apply]
/-- Continuity of `cosProj g l` on `[0, R]` for `g` continuous on `closedBall 0 R`. -/
theorem cosProj_continuousOn {R : ℝ} {g : ℂ → ℝ} (hg : ContinuousOn g (closedBall 0 R)) (l : ℕ) :
    ContinuousOn (cosProj g l) (Icc 0 R) :=
  ((continuousOn_const (c := Real.pi⁻¹)).mul
    (continuousOn_circleMap_integral_mul hg (continuous_cos_mul l))).congr fun _ _ ↦ rfl
/-- Continuity of `sinProj g l` on `[0, R]` for `g` continuous on `closedBall 0 R`. -/
theorem sinProj_continuousOn {R : ℝ} {g : ℂ → ℝ} (hg : ContinuousOn g (closedBall 0 R)) (l : ℕ) :
    ContinuousOn (sinProj g l) (Icc 0 R) :=
  ((continuousOn_const (c := Real.pi⁻¹)).mul
    (continuousOn_circleMap_integral_mul hg (continuous_sin_mul l))).congr fun _ _ ↦ rfl

private lemma intervalIntegrable_circleMap_mul {R : ℝ} {g : ℂ → ℝ}
    (hg : ContinuousOn g (closedBall 0 R)) {w : ℝ → ℝ} (hw : Continuous w)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    IntervalIntegrable (fun θ : ℝ ↦ g (circleMap 0 r θ) * w θ) volume 0 (2 * Real.pi) :=
  ((hg.comp (continuous_circleMap 0 r).continuousOn fun θ _ ↦
    circleMap_mem_closedBall hr θ).mul hw.continuousOn).intervalIntegrable

private lemma circleMap_mul_sub {R : ℝ} {g₁ g₂ : ℂ → ℝ} (hg₁ : ContinuousOn g₁ (closedBall 0 R))
    (hg₂ : ContinuousOn g₂ (closedBall 0 R)) {w : ℝ → ℝ} (hw : Continuous w) {r : ℝ}
    (hr : r ∈ Icc 0 R) (c : ℝ) :
    c * (∫ θ in (0 : ℝ)..(2 * Real.pi), g₁ (circleMap 0 r θ) * w θ) -
    c * (∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ (circleMap 0 r θ) * w θ) =
    c * ∫ θ in (0 : ℝ)..(2 * Real.pi), (g₁ (circleMap 0 r θ) - g₂ (circleMap 0 r θ)) * w θ := by
  rw [← mul_sub, ← intervalIntegral.integral_sub (intervalIntegrable_circleMap_mul hg₁ hw hr)
    (intervalIntegrable_circleMap_mul hg₂ hw hr)]
  exact congrArg _ (intervalIntegral.integral_congr fun _ _ ↦ by ring)

/-- Linearity of `radProj0` under subtraction on `[0, R]`. -/
theorem radProj0_sub {R : ℝ} {g₁ g₂ : ℂ → ℝ} (hg₁ : ContinuousOn g₁ (closedBall 0 R))
    (hg₂ : ContinuousOn g₂ (closedBall 0 R)) {r : ℝ} (hr : r ∈ Icc 0 R) :
    radProj0 g₁ r - radProj0 g₂ r = radProj0 (fun y ↦ g₁ y - g₂ y) r := by
  simpa only [radProj0_def, mul_one] using
    circleMap_mul_sub hg₁ hg₂ (w := fun _ ↦ (1 : ℝ)) continuous_const hr (2 * Real.pi)⁻¹
/-- Linearity of `cosProj` under subtraction on `[0, R]`. -/
theorem cosProj_sub {R : ℝ} {g₁ g₂ : ℂ → ℝ} (hg₁ : ContinuousOn g₁ (closedBall 0 R))
    (hg₂ : ContinuousOn g₂ (closedBall 0 R)) (l : ℕ) {r : ℝ} (hr : r ∈ Icc 0 R) :
    cosProj g₁ l r - cosProj g₂ l r = cosProj (fun y ↦ g₁ y - g₂ y) l r := by
  rw [cosProj_def, cosProj_def, cosProj_def]
  exact circleMap_mul_sub hg₁ hg₂ (continuous_cos_mul l) hr Real.pi⁻¹
/-- Linearity of `sinProj` under subtraction on `[0, R]`. -/
theorem sinProj_sub {R : ℝ} {g₁ g₂ : ℂ → ℝ} (hg₁ : ContinuousOn g₁ (closedBall 0 R))
    (hg₂ : ContinuousOn g₂ (closedBall 0 R)) (l : ℕ) {r : ℝ} (hr : r ∈ Icc 0 R) :
    sinProj g₁ l r - sinProj g₂ l r = sinProj (fun y ↦ g₁ y - g₂ y) l r := by
  rw [sinProj_def, sinProj_def, sinProj_def]
  exact circleMap_mul_sub hg₁ hg₂ (continuous_sin_mul l) hr Real.pi⁻¹

private lemma abs_integral_circleMap_mul_le {α R M : ℝ} {g : ℂ → ℝ} (w : ℝ → ℝ)
    (hg_bd : ∀ y ∈ closedBall (0 : ℂ) R, |g y| ≤ M * rhsWeight α ‖y‖)
    (hw : ∀ θ, |w θ| ≤ 1) {r : ℝ} (hr : r ∈ Icc 0 R) :
    |∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) * w θ| ≤
      2 * Real.pi * (M * rhsWeight α r) := by
  have hbound : ∀ θ ∈ uIoc (0 : ℝ) (2 * Real.pi),
      ‖g (circleMap 0 r θ) * w θ‖ ≤ M * rhsWeight α r := fun θ _ ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw θ)).trans
      (by simpa only [hnorm] using hg_bd (circleMap 0 r θ) (circleMap_mem_closedBall hr θ))
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos,
    mul_comm (M * rhsWeight α r)] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Weighted `rhsWeight` bound for `radProj0 g`. -/
theorem abs_radProj0_le {α R M : ℝ} {g : ℂ → ℝ}
    (hg_bd : ∀ y ∈ closedBall (0 : ℂ) R, |g y| ≤ M * rhsWeight α ‖y‖)
    {r : ℝ} (hr : r ∈ Icc 0 R) : |radProj0 g r| ≤ M * rhsWeight α r := by
  have hpi := Real.two_pi_pos; rw [radProj0_def, abs_mul, abs_of_pos (inv_pos.mpr hpi)]
  have h := abs_integral_circleMap_mul_le (fun _ ↦ (1 : ℝ)) hg_bd (fun _ ↦ by simp) hr
  simp only [mul_one] at h
  exact (mul_le_mul_of_nonneg_left h (inv_pos.mpr hpi).le).trans_eq (inv_mul_cancel_left₀ hpi.ne' _)

private lemma abs_pi_inv_circleMap_le {α R M : ℝ} {g : ℂ → ℝ} (w : ℝ → ℝ)
    (hg_bd : ∀ y ∈ closedBall (0 : ℂ) R, |g y| ≤ M * rhsWeight α ‖y‖) (hw : ∀ θ, |w θ| ≤ 1)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    |Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) * w θ| ≤
      2 * M * rhsWeight α r := by
  have hpi := Real.pi_pos; rw [abs_mul, abs_of_pos (inv_pos.mpr hpi)]
  exact (mul_le_mul_of_nonneg_left (abs_integral_circleMap_mul_le w hg_bd hw hr)
    (inv_pos.mpr hpi).le).trans_eq (by field_simp [hpi.ne'])

/-- Weighted `rhsWeight` bound for `cosProj g l`. -/
theorem abs_cosProj_le {α R M : ℝ} {g : ℂ → ℝ}
    (hg_bd : ∀ y ∈ closedBall (0 : ℂ) R, |g y| ≤ M * rhsWeight α ‖y‖)
    (l : ℕ) {r : ℝ} (hr : r ∈ Icc 0 R) : |cosProj g l r| ≤ 2 * M * rhsWeight α r :=
  abs_pi_inv_circleMap_le _ hg_bd (fun _ ↦ Real.abs_cos_le_one _) hr
/-- Weighted `rhsWeight` bound for `sinProj g l`. -/
theorem abs_sinProj_le {α R M : ℝ} {g : ℂ → ℝ}
    (hg_bd : ∀ y ∈ closedBall (0 : ℂ) R, |g y| ≤ M * rhsWeight α ‖y‖)
    (l : ℕ) {r : ℝ} (hr : r ∈ Icc 0 R) : |sinProj g l r| ≤ 2 * M * rhsWeight α r :=
  abs_pi_inv_circleMap_le _ hg_bd (fun _ ↦ Real.abs_sin_le_one _) hr

/-! ### Part 2: Fourier-Green Operator, Uniform Convergence, and Linearity -/

/-- Mode-`l` summand in the planar Fourier-Green operator on `closedBall 0 R`. -/
def modeGreenTerm (α R : ℝ) (g : ℂ → ℝ) (l : ℕ) (y : ℂ) : ℝ :=
  if l = 0 then modeZeroGreen α (radProj0 g) ‖y‖
  else modeLGreen α l R (cosProj g l) ‖y‖ * cosMode l y +
    modeLGreen α l R (sinProj g l) ‖y‖ * sinMode l y
/-- Definitional unfolding of `modeGreenTerm`. -/
theorem modeGreenTerm_def (α R : ℝ) (g : ℂ → ℝ) (l : ℕ) (y : ℂ) :
    modeGreenTerm α R g l y = if l = 0 then modeZeroGreen α (radProj0 g) ‖y‖
      else modeLGreen α l R (cosProj g l) ‖y‖ * cosMode l y +
        modeLGreen α l R (sinProj g l) ‖y‖ * sinMode l y := by rfl
/-- Value of `modeGreenTerm` at the origin is zero. -/
@[simp] theorem modeGreenTerm_zero (α R : ℝ) (g : ℂ → ℝ) (l : ℕ) :
    modeGreenTerm α R g l 0 = 0 := by
  rw [modeGreenTerm_def]; split_ifs <;> simp [modeZeroGreen_zero, modeLGreen_zero]
/-- Planar Fourier-Green operator `∑' l : ℕ, modeGreenTerm α R g l y` inverting `Δ + V_α`. -/
def fourierGreenOp (α R : ℝ) (g : ℂ → ℝ) (y : ℂ) : ℝ := ∑' l : ℕ, modeGreenTerm α R g l y
/-- Definitional unfolding of `fourierGreenOp`. -/
theorem fourierGreenOp_def (α R : ℝ) (g : ℂ → ℝ) (y : ℂ) :
    fourierGreenOp α R g y = ∑' l : ℕ, modeGreenTerm α R g l y := by rfl
/-- Value of `fourierGreenOp` at the origin is zero. -/
@[simp] theorem fourierGreenOp_zero (α R : ℝ) (g : ℂ → ℝ) :
    fourierGreenOp α R g 0 = 0 := by simp [fourierGreenOp_def]

private lemma abs_modeGreenTerm_le_of_ne_zero {α C₁ R M : ℝ} {g : ℂ → ℝ} {l : ℕ}
    (hG₁ : ∀ l, 1 ≤ l → ∀ R > 0, ∀ M ≥ 0, ∀ h : ℝ → ℝ, ContinuousOn h (Icc 0 R) →
      (∀ t ∈ Icc 0 R, |h t| ≤ M * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α))) →
      ∀ r ∈ Icc 0 R, |modeLGreen α l R h r| ≤
        C₁ / (l : ℝ) ^ 2 * M * (r * (1 + r) ^ (max 0 (1 - 2 * α) - 1) * (Real.log (2 + r)) ^ 2))
    (hl : l ≠ 0) (hR : 0 < R) (hM : 0 ≤ M) (hg : ContinuousOn g (closedBall 0 R))
    (hg_bd : ∀ y ∈ closedBall (0 : ℂ) R, |g y| ≤ M * rhsWeight α ‖y‖)
    {y : ℂ} (hy : y ∈ closedBall (0 : ℂ) R) :
    |modeGreenTerm α R g l y| ≤ (4 * C₁ / (l : ℝ) ^ 2) * (M * solWeight α ‖y‖) := by
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl
  have hyr : ‖y‖ ∈ Icc 0 R := ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩
  rw [modeGreenTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hl]
  have hb1 := hG₁ l hl1 R hR (2 * M) (by positivity) (cosProj g l) (cosProj_continuousOn hg l)
    (fun t ht ↦ by simpa only [rhsWeight_def] using abs_cosProj_le hg_bd l ht) ‖y‖ hyr
  have hb2 := hG₁ l hl1 R hR (2 * M) (by positivity) (sinProj g l) (sinProj_continuousOn hg l)
    (fun t ht ↦ by simpa only [rhsWeight_def] using abs_sinProj_le hg_bd l ht) ‖y‖ hyr
  rw [← solWeight_def] at hb1 hb2
  have hc := (abs_mul _ _).trans_le
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_cosMode_le_one l y)).trans hb1)
  have hs := (abs_mul _ _).trans_le
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_sinMode_le_one l y)).trans hb2)
  exact (abs_add_le _ _).trans ((add_le_add hc hs).trans_eq (by ring))

/-- Continuity of each mode summand `modeGreenTerm α R g l` on `closedBall 0 R`. -/
theorem modeGreenTerm_continuousOn {α R M : ℝ} (hα : -1 < α)
    (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ)) (hR : 0 < R) (hM : 0 ≤ M) {g : ℂ → ℝ}
    (hg : ContinuousOn g (closedBall 0 R))
    (hg_bd : ∀ y ∈ closedBall (0 : ℂ) R, |g y| ≤ M * rhsWeight α ‖y‖) (l : ℕ) :
    ContinuousOn (modeGreenTerm α R g l) (closedBall 0 R) := by
  have hmn : MapsTo (fun z : ℂ ↦ ‖z‖) (closedBall 0 R) (Icc 0 R) := fun z hz ↦
    ⟨norm_nonneg z, mem_closedBall_zero_iff.mp hz⟩
  by_cases hl : l = 0
  · subst hl; exact ((modeZeroGreen_continuousOn hα (radProj0_continuousOn hg)).comp
      continuous_norm.continuousOn hmn).congr fun _ _ ↦ by simp [modeGreenTerm_def]
  · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl
    obtain ⟨C₁, _, hG₁⟩ := exists_modeLGreen_bound hα hα_nat
    have hc_cont := modeLGreen_continuousOn hα hl1 (cosProj_continuousOn hg l) fun t ht ↦ by
      simpa only [rhsWeight_def] using abs_cosProj_le hg_bd l ht
    have hs_cont := modeLGreen_continuousOn hα hl1 (sinProj_continuousOn hg l) fun t ht ↦ by
      simpa only [rhsWeight_def] using abs_sinProj_le hg_bd l ht
    intro y hy; by_cases hy0 : y = 0
    · subst hy0
      have hB_cont : ContinuousOn (fun z : ℂ ↦ (4 * C₁ / (l : ℝ) ^ 2) * (M * solWeight α ‖z‖))
          (closedBall 0 R) := continuousOn_const.mul (continuousOn_const.mul
            ((continuousOn_solWeight α).comp continuous_norm.continuousOn fun z _ ↦ norm_nonneg z))
      have hB_tend : Tendsto (fun z : ℂ ↦ (4 * C₁ / (l : ℝ) ^ 2) * (M * solWeight α ‖z‖))
          (𝓝[closedBall (0 : ℂ) R] 0) (𝓝 0) := by
        simpa only [ContinuousWithinAt, norm_zero, solWeight_def, zero_mul, mul_zero] using
          hB_cont (0 : ℂ) (mem_closedBall_self hR.le)
      rw [ContinuousWithinAt, modeGreenTerm_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hB_tend.neg) hB_tend ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with z hz using
          neg_le_of_abs_le (abs_modeGreenTerm_le_of_ne_zero hG₁ hl hR hM hg hg_bd hz)
      · filter_upwards [self_mem_nhdsWithin] with z hz using
          le_of_abs_le (abs_modeGreenTerm_le_of_ne_zero hG₁ hl hR hM hg hg_bd hz)
    · refine (((hc_cont.comp continuous_norm.continuousOn hmn y hy).mul
        ((contDiffOn_cosMode l).continuousOn.continuousAt
          (isOpen_compl_singleton.mem_nhds hy0)).continuousWithinAt).add
        ((hs_cont.comp continuous_norm.continuousOn hmn y hy).mul
          ((contDiffOn_sinMode l).continuousOn.continuousAt
            (isOpen_compl_singleton.mem_nhds hy0)).continuousWithinAt)).congr
        (fun _ _ ↦ by simp [modeGreenTerm_def, hl]) (by simp [modeGreenTerm_def, hl])

/-- Uniform convergence, continuity, vanishing at `0`, and `solWeight` bound for `fourierGreenOp`
in the non-quantized regime `-1 < α`, `α ∉ ℕ`. -/
theorem exists_fourierGreenOp_bound {α : ℝ} (hα : -1 < α) (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ)) :
    ∃ C_FG > 0, ∀ R > 0, ∀ M ≥ 0, ∀ g : ℂ → ℝ,
      ContinuousOn g (closedBall 0 R) →
      (∀ y ∈ closedBall (0 : ℂ) R, |g y| ≤ M * rhsWeight α ‖y‖) →
      TendstoUniformlyOn (fun N y ↦ ∑ l ∈ Finset.range N, modeGreenTerm α R g l y)
        (fourierGreenOp α R g) atTop (closedBall 0 R) ∧
      ContinuousOn (fourierGreenOp α R g) (closedBall 0 R) ∧
      fourierGreenOp α R g 0 = 0 ∧
      ∀ y ∈ closedBall (0 : ℂ) R, |fourierGreenOp α R g y| ≤ C_FG * M * solWeight α ‖y‖ := by
  obtain ⟨C₀, hC₀, hG₀⟩ := exists_modeZeroGreen_bound_rhsWeight hα
  obtain ⟨C₁, hC₁, hG₁⟩ := exists_modeLGreen_bound hα hα_nat
  let u : ℕ → ℝ := fun l ↦ if l = 0 then C₀ else 4 * C₁ / (l : ℝ) ^ 2
  have hu_nn : ∀ l : ℕ, 0 ≤ u l := fun l ↦ by dsimp [u]; split_ifs <;> positivity
  have hu_sum : Summable u :=
    (((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (4 * C₁)).congr
      (f := fun l : ℕ ↦ 4 * C₁ * (1 / (l : ℝ) ^ 2)) (g := fun l : ℕ ↦ 4 * C₁ / (l : ℝ) ^ 2)
      fun _ ↦ by ring).congr_cofinite (by
        filter_upwards [eventually_cofinite_ne 0] with l hl; simp [u, hl])
  let C_FG : ℝ := ∑' l : ℕ, u l
  have hCFG : 0 < C_FG :=
    lt_of_lt_of_le hC₀ (by simpa [u] using hu_sum.le_tsum 0 fun k _ ↦ hu_nn k)
  refine ⟨C_FG, hCFG, fun R hR M hM g hg hg_bd ↦ ?_⟩
  have hterm : ∀ l : ℕ, ∀ y ∈ closedBall (0 : ℂ) R,
      |modeGreenTerm α R g l y| ≤ u l * (M * solWeight α ‖y‖) := fun l y hy ↦ by
    by_cases hl : l = 0
    · subst hl; simp only [modeGreenTerm_def, u, ↓reduceIte, ← mul_assoc]
      exact hG₀ hR hM (radProj0_continuousOn hg) (fun t ht ↦ abs_radProj0_le hg_bd ht)
        ‖y‖ ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩
    · simpa only [u, hl, ↓reduceIte] using
        abs_modeGreenTerm_le_of_ne_zero hG₁ hl hR hM hg hg_bd hy
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    ((continuousOn_solWeight α).comp continuous_norm.continuousOn fun z _ ↦ norm_nonneg z)
  have hunif : TendstoUniformlyOn (fun N y ↦ ∑ l ∈ Finset.range N, modeGreenTerm α R g l y)
      (fourierGreenOp α R g) atTop (closedBall 0 R) := by
    refine tendstoUniformlyOn_tsum_nat (hu_sum.mul_right (M * max S 0)) fun l y hy ↦ ?_
    have hS_le : solWeight α ‖y‖ ≤ max S 0 := by
      have h := hS y hy; dsimp only [Function.comp_apply] at h
      rw [Real.norm_of_nonneg (solWeight_nonneg (norm_nonneg y))] at h
      exact h.trans (le_max_left _ _)
    rw [Real.norm_eq_abs]
    exact (hterm l y hy).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_le hM) (hu_nn l))
  refine ⟨hunif, hunif.continuousOn (Frequently.of_forall fun N ↦ continuousOn_finsetSum _
    fun l _ ↦ modeGreenTerm_continuousOn hα hα_nat hR hM hg hg_bd l),
    fourierGreenOp_zero α R g, fun y hy ↦ ?_⟩
  have hsum_y : Summable (fun l : ℕ ↦ modeGreenTerm α R g l y) :=
    Summable.of_norm_bounded (hu_sum.mul_right (M * solWeight α ‖y‖)) fun l ↦ by
      rw [Real.norm_eq_abs]; exact hterm l y hy
  rw [fourierGreenOp_def, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsum_y.norm).trans ((hsum_y.norm.tsum_le_tsum
    (fun l ↦ by rw [Real.norm_eq_abs]; exact hterm l y hy) (hu_sum.mul_right _)).trans_eq
    (by rw [tsum_mul_right, mul_assoc]))

private lemma integral_mul_congr_Icc {R a b : ℝ} {g₁ g₂ w : ℝ → ℝ} (heq : EqOn g₁ g₂ (Icc 0 R))
    (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R) :
    ∫ t in a..b, t * g₁ t * w t = ∫ t in a..b, t * g₂ t * w t :=
  intervalIntegral.integral_congr fun t ht ↦ by rw [heq (uIcc_subset_Icc ha hb ht)]

/-- Linearity of `fourierGreenOp` under subtraction for continuous weighted right-hand sides. -/
theorem fourierGreenOp_sub {α R M₁ M₂ : ℝ} (hα : -1 < α) (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ))
    (hR : 0 < R) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) {g₁ g₂ : ℂ → ℝ}
    (hg₁ : ContinuousOn g₁ (closedBall 0 R)) (hg₂ : ContinuousOn g₂ (closedBall 0 R))
    (hb₁ : ∀ y ∈ closedBall (0 : ℂ) R, |g₁ y| ≤ M₁ * rhsWeight α ‖y‖)
    (hb₂ : ∀ y ∈ closedBall (0 : ℂ) R, |g₂ y| ≤ M₂ * rhsWeight α ‖y‖)
    {y : ℂ} (hy : y ∈ closedBall (0 : ℂ) R) :
    fourierGreenOp α R g₁ y - fourierGreenOp α R g₂ y =
      fourierGreenOp α R (fun z ↦ g₁ z - g₂ z) y := by
  obtain ⟨C₁, _, hG₁⟩ := exists_modeLGreen_bound hα hα_nat
  have hsum : ∀ {M : ℝ} {g : ℂ → ℝ}, 0 ≤ M → ContinuousOn g (closedBall 0 R) →
      (∀ z ∈ closedBall (0 : ℂ) R, |g z| ≤ M * rhsWeight α ‖z‖) →
      Summable (fun l : ℕ ↦ modeGreenTerm α R g l y) := fun {M g} hM hg hgb ↦ by
    have hinv : Summable (fun l : ℕ ↦ (4 * C₁ / (l : ℝ) ^ 2) * (M * solWeight α ‖y‖)) :=
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left
        (4 * C₁ * (M * solWeight α ‖y‖))).congr fun _ ↦ by ring
    refine Summable.of_norm_bounded_eventually_nat hinv ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with l hl
    rw [Real.norm_eq_abs]
    exact abs_modeGreenTerm_le_of_ne_zero hG₁ (Nat.one_le_iff_ne_zero.mp hl) hR hM hg hgb hy
  rw [fourierGreenOp_def, fourierGreenOp_def, fourierGreenOp_def,
    ← Summable.tsum_sub (hsum hM₁ hg₁ hb₁) (hsum hM₂ hg₂ hb₂)]
  refine tsum_congr fun l ↦ ?_
  have hyr : ‖y‖ ∈ Icc 0 R := ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩
  have h0m : (0 : ℝ) ∈ Icc 0 R := left_mem_Icc.2 hR.le
  have hRm : R ∈ Icc 0 R := right_mem_Icc.2 hR.le
  by_cases hl : l = 0
  · subst hl; simp only [modeGreenTerm_def, ↓reduceIte]
    rw [modeZeroGreen_sub hα (radProj0_continuousOn hg₁) (radProj0_continuousOn hg₂) hyr,
      modeZeroGreen_def, modeZeroGreen_def,
      integral_mul_congr_Icc (fun t ht ↦ radProj0_sub hg₁ hg₂ ht) h0m hyr,
      integral_mul_congr_Icc (fun t ht ↦ radProj0_sub hg₁ hg₂ ht) h0m hyr]
  · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl
    simp only [modeGreenTerm_def, hl, ↓reduceIte]
    have hcs := modeLGreen_sub hα hl1 (cosProj_continuousOn hg₁ l) (cosProj_continuousOn hg₂ l)
      (fun t ht ↦ by simpa only [rhsWeight_def] using abs_cosProj_le hb₁ l ht)
      (fun t ht ↦ by simpa only [rhsWeight_def] using abs_cosProj_le hb₂ l ht) hyr
    have hss := modeLGreen_sub hα hl1 (sinProj_continuousOn hg₁ l) (sinProj_continuousOn hg₂ l)
      (fun t ht ↦ by simpa only [rhsWeight_def] using abs_sinProj_le hb₁ l ht)
      (fun t ht ↦ by simpa only [rhsWeight_def] using abs_sinProj_le hb₂ l ht) hyr
    have hcong : ∀ {f₁ f₂ : ℝ → ℝ}, EqOn f₁ f₂ (Icc 0 R) →
        modeLGreen α l R f₁ ‖y‖ = modeLGreen α l R f₂ ‖y‖ := fun heq ↦ by
      rw [modeLGreen_def, modeLGreen_def, integral_mul_congr_Icc heq h0m hyr,
        integral_mul_congr_Icc heq h0m hyr, integral_mul_congr_Icc heq hyr hRm]
    rw [hcong fun t ht ↦ cosProj_sub hg₁ hg₂ l ht] at hcs
    rw [hcong fun t ht ↦ sinProj_sub hg₁ hg₂ l ht] at hss
    linear_combination cosMode l y * hcs + sinMode l y * hss

/-- Continuity of `y ↦ bubblePotential α ‖y‖` on the punctured ball `ball 0 R \ {0}`. -/
theorem continuousOn_bubblePotential_punctured {α R : ℝ} (hα : -1 < α) :
    ContinuousOn (fun y : ℂ ↦ bubblePotential α ‖y‖) (ball 0 R \ {0}) := by
  have h : ContinuousOn (fun y : ℂ ↦
      8 * (1 + α) ^ 2 * ‖y‖ ^ (2 * α) / (1 + ‖y‖ ^ (2 + 2 * α)) ^ 2) (ball 0 R \ {0}) :=
    (continuousOn_const.mul (continuous_norm.continuousOn.rpow_const (s := ball 0 R \ {0})
      fun y hy ↦ Or.inl (norm_ne_zero_iff.mpr hy.2))).div
      (((continuousOn_const.add (continuous_norm.continuousOn.rpow_const fun _ _ ↦
        Or.inr (by linarith))).pow 2)) fun y _ ↦
      pow_ne_zero 2 (by linarith [Real.rpow_nonneg (norm_nonneg y) (2 + 2 * α)])
  exact h.congr fun y _ ↦ bubblePotential_eq (norm_nonneg y)

end Papers.arxiv_2305_07264
end
