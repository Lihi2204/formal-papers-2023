module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alicia Cordero, Eva G. Villalba, Juan R.
   Torregrosa, Paula Triguero-Navarro, "Introducing memory to a family of multi-step
   multidimensional iterative methods with weight function", arXiv:2301.07991,
   https://arxiv.org/abs/2301.07991, DOI: https://doi.org/10.1016/j.exmath.2023.04.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Genocchi–Hermite, Kurchatov, and Coordinate Divided Differences

Banach-space and finite-dimensional divided-difference operators used in the convergence and
efficiency analysis of derivative-free Steffensen-type methods with memory, formalized under
standard Lean axioms.

## Main declarations

- **Genocchi–Hermite divided-difference operator**:
  - `Papers.arxiv_2301_07991.genocchiDivDiff`, `Papers.arxiv_2301_07991.genocchiDivDiff_def`,
    `Papers.arxiv_2301_07991.genocchiDivDiff_self`,
    `Papers.arxiv_2301_07991.genocchiDivDiff_comm`,
    `Papers.arxiv_2301_07991.genocchiDivDiff_apply_sub`,
    `Papers.arxiv_2301_07991.genocchiDivDiff_real`.
- **Kurchatov divided-difference operator**:
  - `Papers.arxiv_2301_07991.kurchatovDivDiff`, `Papers.arxiv_2301_07991.kurchatovDivDiff_def`,
    `Papers.arxiv_2301_07991.kurchatovDivDiff_self`.
- **Local derivative bounds, Taylor expansions, and perturbation invertibility**:
  - `Papers.arxiv_2301_07991.exists_ball_norm_fderiv_two_three_le`,
    `Papers.arxiv_2301_07991.norm_fderiv_sub_le_of_ball`,
    `Papers.arxiv_2301_07991.norm_fderiv_sub_fderiv_two_le_of_ball`,
    `Papers.arxiv_2301_07991.norm_genocchiDivDiff_sub_fderiv_le`,
    `Papers.arxiv_2301_07991.norm_genocchiDivDiff_sub_secondDeriv_le`,
    `Papers.arxiv_2301_07991.norm_kurchatovDivDiff_sub_fderiv_le`,
    `Papers.arxiv_2301_07991.isInvertible_genocchiDivDiff_of_norm_lt`,
    `Papers.arxiv_2301_07991.norm_inverse_genocchiDivDiff_le`.
- **Potra–Pták coordinate divided-difference matrix**:
  - `Papers.arxiv_2301_07991.coordDivDiffMatrix`,
    `Papers.arxiv_2301_07991.coordDivDiffMatrix_def`,
    `Papers.arxiv_2301_07991.coordDivDiffMatrix_apply`,
    `Papers.arxiv_2301_07991.coordDivDiffMatrix_mulVec_sub`,
    `Papers.arxiv_2301_07991.coordDivDiffMatrix_one_eq`,
    `Papers.arxiv_2301_07991.coordDivDiffMatrix_one_mulVec_eq_genocchiDivDiff`.

## Source correspondence

Formalizes the divided-difference foundations of
`Articulo_sinformato.tex` (`arXiv:2301.07991`, `arXiv:2301.07991v1`,
under standard Lean axioms):
- Section 2 (`lines 107–112`): Genocchi–Hermite integral formula and local expansion.
- Section 3 (`lines 240–246, 255–305`): Kurchatov operator `[2x - y, y; F]` and local Taylor bounds
  for `[x, y; F]` and `[2x - y, y; F]` around `α`.
- Section 4 (`lines 343–344`): Potra–Pták coordinate divided-difference matrix `[x, y; F]` and its
  one-dimensional agreement with `genocchiDivDiff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_07991

open Filter MeasureTheory Metric Set
open scoped ContDiff Interval Matrix Topology

section DividedDiffDefs

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The Genocchi–Hermite divided-difference operator `[x, y; F] : E →L[ℝ] F'` defined by the
Bochner integral `∫ t in (0 : ℝ)..1, fderiv ℝ F (y + t • (x - y))`. -/
noncomputable def genocchiDivDiff (F : E → F') (x y : E) : E →L[ℝ] F' :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ F (y + t • (x - y))

/-- Definitional equation for `genocchiDivDiff`. -/
theorem genocchiDivDiff_def (F : E → F') (x y : E) :
    genocchiDivDiff F x y = ∫ t in (0 : ℝ)..1, fderiv ℝ F (y + t • (x - y)) :=
  rfl

/-- At coinciding points, the Genocchi–Hermite divided difference equals the Fréchet derivative,
provided the codomain is complete. -/
@[simp]
theorem genocchiDivDiff_self [CompleteSpace F'] (F : E → F') (x : E) :
    genocchiDivDiff F x x = fderiv ℝ F x := by
  simp [genocchiDivDiff_def]

/-- Symmetry of the Genocchi–Hermite divided-difference operator: `[x, y; F] = [y, x; F]`. -/
theorem genocchiDivDiff_comm (F : E → F') (x y : E) :
    genocchiDivDiff F x y = genocchiDivDiff F y x := by
  have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t ↦ fderiv ℝ F (y + t • (x - y))) 1
  simp only [sub_self, sub_zero] at hcomp
  rw [genocchiDivDiff_def, genocchiDivDiff_def, ← hcomp]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  module

private lemma affine_mem_of_convex {s : Set E} (hs : Convex ℝ s) {x y : E} (hy : y ∈ s)
    (hx : x ∈ s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : y + t • (x - y) ∈ s := by
  have hmem : (1 - t) • y + t • x ∈ s := hs hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simpa [sub_smul, smul_sub] using (by
    convert hmem using 1
    module)

private lemma hasDerivAt_line {y x : E} (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
  simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y

/-- Secant identity for the Genocchi–Hermite divided difference: if `F` is `C¹` on an open set
`D` containing `segment ℝ y x` and `F'` is complete, then
`genocchiDivDiff F x y (x - y) = F x - F y`. -/
theorem genocchiDivDiff_apply_sub [CompleteSpace F'] {D : Set E} (hD : IsOpen D)
    {F : E → F'} {x y : E} (hseg : segment ℝ y x ⊆ D) (hF : ContDiffOn ℝ 1 F D) :
    genocchiDivDiff F x y (x - y) = F x - F y := by
  have hc : ContinuousOn (fderiv ℝ F) D := hF.continuousOn_fderiv_of_isOpen hD le_rfl
  have hline_cont : Continuous fun t : ℝ ↦ y + t • (x - y) := by fun_prop
  have hline_mem : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ D := fun t ht ↦
    hseg (affine_mem_of_convex (convex_segment y x) (left_mem_segment ℝ y x)
      (right_mem_segment ℝ y x) ht)
  have hint : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ F (y + t • (x - y))) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (hc.comp hline_cont.continuousOn fun t ht ↦ hline_mem t ht)
  rw [genocchiDivDiff_def, ContinuousLinearMap.intervalIntegral_apply hint]
  have hdiff : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ F (y + s • (x - y)))
        (fderiv ℝ F (y + t • (x - y)) (x - y)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hd := (hF.differentiableOn one_ne_zero).differentiableAt (hD.mem_nhds (hline_mem t ht))
    exact hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line t)
  have hint_apply : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ F (y + t • (x - y)) (x - y))
      volume 0 1 :=
    ⟨(ContinuousLinearMap.apply ℝ F' (x - y)).integrable_comp hint.1,
      (ContinuousLinearMap.apply ℝ F' (x - y)).integrable_comp hint.2⟩
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint_apply

/-- One-dimensional specialization: for `F : ℝ → ℝ` that is `C¹` on `uIcc x y` with `x ≠ y`,
`genocchiDivDiff F x y 1 = (F x - F y) / (x - y)`. -/
theorem genocchiDivDiff_real {F : ℝ → ℝ} {x y : ℝ} (hxy : x ≠ y)
    (hF : ContDiffOn ℝ 1 F (uIcc x y)) :
    genocchiDivDiff F x y 1 = (F x - F y) / (x - y) := by
  have hmem_Icc : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ uIcc x y := fun t ht ↦ by
    rw [uIcc_comm]
    exact affine_mem_of_convex (convex_uIcc y x) left_mem_uIcc right_mem_uIcc ht
  have hmem_nhds : ∀ t ∈ Ioo (0 : ℝ) 1, uIcc x y ∈ 𝓝 (y + t • (x - y)) := by
    intro t ht
    refine mem_nhds_iff.mpr ⟨uIoo x y, uIoo_subset_uIcc_self, isOpen_Ioo, ?_⟩
    simp only [smul_eq_mul]
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [uIoo_of_le h.le]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    · rw [uIoo_of_ge h.le]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hline_cont : Continuous fun t : ℝ ↦ y + t • (x - y) := by fun_prop
  have hcw : ContinuousOn (fderivWithin ℝ F (uIcc x y)) (uIcc x y) :=
    hF.continuousOn_fderivWithin (uniqueDiffOn_uIcc hxy) le_rfl
  have hint_within : IntervalIntegrable
      (fun t : ℝ ↦ fderivWithin ℝ F (uIcc x y) (y + t • (x - y))) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (hcw.comp hline_cont.continuousOn fun t ht ↦ hmem_Icc t ht)
  have hint : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ F (y + t • (x - y))) volume 0 1 := by
    refine hint_within.congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le zero_le_one] at ht
    exact fderivWithin_of_mem_nhds (hmem_nhds t ht)
  have hmul : (x - y) * genocchiDivDiff F x y 1 = F x - F y := by
    rw [genocchiDivDiff_def, ContinuousLinearMap.intervalIntegral_apply hint,
      ← intervalIntegral.integral_const_mul]
    have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1,
        (x - y) * fderiv ℝ F (y + t • (x - y)) 1 = fderiv ℝ F (y + t • (x - y)) (x - y) := by
      intro t _
      rw [← smul_eq_mul (x - y), ← map_smul, smul_eq_mul (x - y), mul_one]
    rw [intervalIntegral.integral_congr hcongr]
    have hcont : ContinuousOn (fun t : ℝ ↦ F (y + t • (x - y))) (Icc 0 1) :=
      hF.continuousOn.comp hline_cont.continuousOn fun t ht ↦ hmem_Icc t ht
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ F (y + s • (x - y)))
          (fderiv ℝ F (y + t • (x - y)) (x - y)) t := by
      intro t ht
      have hd := (hF.differentiableOn one_ne_zero).differentiableAt (hmem_nhds t ht)
      exact hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line t)
    have hint_apply : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ F (y + t • (x - y)) (x - y))
        volume 0 1 :=
      ⟨(ContinuousLinearMap.apply ℝ ℝ (x - y)).integrable_comp hint.1,
        (ContinuousLinearMap.apply ℝ ℝ (x - y)).integrable_comp hint.2⟩
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
      hint_apply
  rw [mul_comm] at hmul
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hxy) hmul

/-- The Kurchatov divided-difference operator `[2x - y, y; F] : E →L[ℝ] F'`, defined via the
Genocchi–Hermite divided difference as `genocchiDivDiff F ((2 : ℝ) • x - y) y`. -/
noncomputable def kurchatovDivDiff (F : E → F') (x y : E) : E →L[ℝ] F' :=
  genocchiDivDiff F ((2 : ℝ) • x - y) y

/-- Definitional equation for `kurchatovDivDiff`. -/
theorem kurchatovDivDiff_def (F : E → F') (x y : E) :
    kurchatovDivDiff F x y = genocchiDivDiff F ((2 : ℝ) • x - y) y :=
  rfl

/-- At coinciding points, the Kurchatov divided difference equals the Fréchet derivative,
provided the codomain is complete. -/
@[simp]
theorem kurchatovDivDiff_self [CompleteSpace F'] (F : E → F') (x : E) :
    kurchatovDivDiff F x x = fderiv ℝ F x := by
  rw [kurchatovDivDiff_def, two_smul, add_sub_cancel_right, genocchiDivDiff_self]

end DividedDiffDefs

section LocalBounds

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

private lemma integral_id_zero_one : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s * s / 2) t t := fun t _ ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ s * s / 2) ((1 * t + t * 1) / 2) t :=
      ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const (2 : ℝ)
    convert h using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 := continuous_id.intervalIntegrable 0 1
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integral_one_sub_zero_one : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (fun t : ℝ ↦ t) 1
  simpa [integral_id_zero_one] using h

/-- On an open domain `D` where `F` is `C³`, any point `α ∈ D` has an open ball
`Metric.ball α r ⊆ D` on which the second and third Fréchet derivatives are uniformly bounded by
nonnegative constants `M₂` and `M₃`. -/
theorem exists_ball_norm_fderiv_two_three_le {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D)
    {F : E → F'} (hF : ContDiffOn ℝ 3 F D) :
    ∃ r > 0, ∃ M₂ ≥ 0, ∃ M₃ ≥ 0,
      Metric.ball α r ⊆ D ∧
      (∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂) ∧
      (∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z‖ ≤ M₃) := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hD α hα
  have hF₁ : ContDiffOn ℝ 2 (fderiv ℝ F) D := hF.fderiv_of_isOpen hD (by norm_num)
  have hF₂ : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ F)) D := hF₁.fderiv_of_isOpen hD (by norm_num)
  have hF₃ : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) D :=
    hF₂.fderiv_of_isOpen hD (by norm_num)
  have hcont₂ : ContinuousAt (fderiv ℝ (fderiv ℝ F)) α :=
    (hF₂.continuousOn α hα).continuousAt (hD.mem_nhds hα)
  have hcont₃ : ContinuousAt (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) α :=
    (hF₃.continuousOn α hα).continuousAt (hD.mem_nhds hα)
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcont₂.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ (fderiv ℝ F) α‖)))
  obtain ⟨r₃, hr₃, hb₃⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcont₃.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) α‖)))
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃),
    ‖fderiv ℝ (fderiv ℝ F) α‖ + 1, by positivity,
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) α‖ + 1, by positivity, ?_, ?_, ?_⟩
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  · intro z hz
    exact (hb₂ z (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)).le
  · intro z hz
    exact (hb₃ z (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)).le

/-- Mean-value bound for the first Fréchet derivative of a `C²` map on a ball around `α`. -/
theorem norm_fderiv_sub_le_of_ball {F : E → F'} {α : E} {r M₂ : ℝ}
    (hF : ContDiffOn ℝ 2 F (Metric.ball α r))
    (hM₂ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    {z : E} (hz : z ∈ Metric.ball α r) :
    ‖fderiv ℝ F z - fderiv ℝ F α‖ ≤ M₂ * ‖z - α‖ := by
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.1 hz)
  have hF₁ : ContDiffOn ℝ 1 (fderiv ℝ F) (Metric.ball α r) :=
    hF.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hdiff : ∀ w ∈ Metric.ball α r, DifferentiableAt ℝ (fderiv ℝ F) w := fun w hw ↦
    (hF₁.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
  exact (convex_ball α r).norm_image_sub_le_of_norm_fderiv_le hdiff hM₂
    (Metric.mem_ball_self hr) hz

/-- Second-order Taylor bound for the first Fréchet derivative of a `C³` map on a ball around `α`:
`‖fderiv ℝ F z - fderiv ℝ F α - fderiv ℝ (fderiv ℝ F) α (z - α)‖ ≤ (M₃ / 2) * ‖z - α‖ ^ 2`. -/
theorem norm_fderiv_sub_fderiv_two_le_of_ball {F : E → F'} {α : E} {r M₃ : ℝ}
    (hF : ContDiffOn ℝ 3 F (Metric.ball α r))
    (hM₃ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z‖ ≤ M₃)
    {z : E} (hz : z ∈ Metric.ball α r) :
    ‖fderiv ℝ F z - fderiv ℝ F α - fderiv ℝ (fderiv ℝ F) α (z - α)‖ ≤ (M₃ / 2) * ‖z - α‖ ^ 2 := by
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.1 hz)
  have hα : α ∈ Metric.ball α r := Metric.mem_ball_self hr
  have hF₁ : ContDiffOn ℝ 2 (fderiv ℝ F) (Metric.ball α r) :=
    hF.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  let S : E →L[ℝ] E →L[ℝ] F' := fderiv ℝ (fderiv ℝ F) α
  let φ : ℝ → E →L[ℝ] F' := fun s ↦ fderiv ℝ F (α + s • (z - α)) - fderiv ℝ F α - S (s • (z - α))
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, α + s • (z - α) ∈ Metric.ball α r := fun s hs ↦
    affine_mem_of_convex (convex_ball α r) hα hz hs
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ((fderiv ℝ (fderiv ℝ F) (α + s • (z - α)) - S) (z - α)) s := by
    intro s hs
    have hdiff : DifferentiableAt ℝ (fderiv ℝ F) (α + s • (z - α)) :=
      (hF₁.differentiableOn (by norm_num)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hmem s hs))
    have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ F (α + t • (z - α)))
        (fderiv ℝ (fderiv ℝ F) (α + s • (z - α)) (z - α)) s :=
      hdiff.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line s)
    have h2 : HasDerivAt (fun t : ℝ ↦ S (t • (z - α))) (S (z - α)) s := by
      have hlin : (fun t : ℝ ↦ S (t • (z - α))) = fun t : ℝ ↦ t • S (z - α) := by
        ext1 t; exact map_smul S t (z - α)
      rw [hlin]
      simpa using (hasDerivAt_id s).smul_const (S (z - α))
    convert (h1.sub_const (fderiv ℝ F α)).sub h2 using 1
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) := fun s hs ↦
    (hderiv s hs).continuousAt.continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ φ (Ioo (0 : ℝ) 1) := fun s hs ↦
    (hderiv s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
  have hbound : ∀ᵐ s, s ∈ Ioo (0 : ℝ) 1 → ‖deriv φ s‖ ≤ M₃ * s * ‖z - α‖ ^ 2 := by
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    rw [(hderiv s hs_Icc).deriv]
    have hlip := norm_fderiv_sub_le_of_ball hF₁ hM₃ (hmem s hs_Icc)
    have hsnorm : ‖(α + s • (z - α)) - α‖ = s * ‖z - α‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
    rw [hsnorm] at hlip
    calc ‖(fderiv ℝ (fderiv ℝ F) (α + s • (z - α)) - S) (z - α)‖
        ≤ ‖fderiv ℝ (fderiv ℝ F) (α + s • (z - α)) - S‖ * ‖z - α‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₃ * (s * ‖z - α‖)) * ‖z - α‖ := by gcongr
      _ = M₃ * s * ‖z - α‖ ^ 2 := by ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ M₃ * s * ‖z - α‖ ^ 2) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    fun_prop
  have hmain := norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one hcont hdiff_Ioo hbound hint
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = fderiv ℝ F z - fderiv ℝ F α - S (z - α) := by simp [φ]
  rw [hφ1, hφ0, sub_zero] at hmain
  refine hmain.trans_eq ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_id_zero_one]
  ring

private lemma intervalIntegrable_fderiv_line {F : E → F'} {α : E} {r : ℝ}
    (hF : ContDiffOn ℝ 2 F (Metric.ball α r)) {x y : E}
    (hx : x ∈ Metric.ball α r) (hy : y ∈ Metric.ball α r) :
    IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ F (y + t • (x - y))) volume 0 1 := by
  have hc : ContinuousOn (fderiv ℝ F) (Metric.ball α r) :=
    hF.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hline : Continuous fun t : ℝ ↦ y + t • (x - y) := by fun_prop
  exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    (hc.comp hline.continuousOn fun t ht ↦ affine_mem_of_convex (convex_ball α r) hy hx ht)

/-- Linear error estimate for the Genocchi–Hermite divided difference around `α` for a `C²` map:
`‖genocchiDivDiff F x y - fderiv ℝ F α‖ ≤ (M₂ / 2) * (‖x - α‖ + ‖y - α‖)`. -/
theorem norm_genocchiDivDiff_sub_fderiv_le [CompleteSpace F'] {F : E → F'} {α : E} {r M₂ : ℝ}
    (hF : ContDiffOn ℝ 2 F (Metric.ball α r))
    (hM₂ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    {x y : E} (hx : x ∈ Metric.ball α r) (hy : y ∈ Metric.ball α r) :
    ‖genocchiDivDiff F x y - fderiv ℝ F α‖ ≤ (M₂ / 2) * (‖x - α‖ + ‖y - α‖) := by
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.1 hx)
  have hM₂₀ : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ α (Metric.mem_ball_self hr))
  have hint := intervalIntegrable_fderiv_line hF hx hy
  have hconst : ∫ _t in (0 : ℝ)..1, fderiv ℝ F α = fderiv ℝ F α := by simp
  rw [genocchiDivDiff_def, ← hconst,
    ← intervalIntegral.integral_sub hint intervalIntegrable_const]
  have hle : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖fderiv ℝ F (y + t • (x - y)) - fderiv ℝ F α‖ ≤
        M₂ * ((1 - t) * ‖y - α‖ + t * ‖x - α‖) := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hmem : y + t • (x - y) ∈ Metric.ball α r :=
      affine_mem_of_convex (convex_ball α r) hy hx ht_Icc
    have hsub := norm_fderiv_sub_le_of_ball hF hM₂ hmem
    have hdecomp : y + t • (x - y) - α = (1 - t) • (y - α) + t • (x - α) := by module
    have hnorm : ‖y + t • (x - y) - α‖ ≤ (1 - t) * ‖y - α‖ + t * ‖x - α‖ := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_Icc.2),
        Real.norm_of_nonneg ht_Icc.1]
    exact hsub.trans (mul_le_mul_of_nonneg_left hnorm hM₂₀)
  have hB : IntervalIntegrable (fun t : ℝ ↦ M₂ * ((1 - t) * ‖y - α‖ + t * ‖x - α‖)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    fun_prop
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hle) hB
  refine hnorm_int.trans_eq ?_
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * ‖y - α‖) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t * ‖x - α‖) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_one_sub_zero_one, integral_id_zero_one]
  ring

/-- Second-order error estimate for the Genocchi–Hermite divided difference around `α` for a `C³`
map:
`‖genocchiDivDiff F x y - fderiv ℝ F α - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) α ((x - α) + (y - α))‖`
is at most `(M₃ / 2) * (‖x - α‖ + ‖y - α‖) ^ 2`. -/
theorem norm_genocchiDivDiff_sub_secondDeriv_le [CompleteSpace F'] {F : E → F'} {α : E}
    {r M₃ : ℝ} (hF : ContDiffOn ℝ 3 F (Metric.ball α r))
    (hM₃ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z‖ ≤ M₃)
    {x y : E} (hx : x ∈ Metric.ball α r) (hy : y ∈ Metric.ball α r) :
    ‖genocchiDivDiff F x y - fderiv ℝ F α -
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) α ((x - α) + (y - α))‖ ≤
      (M₃ / 2) * (‖x - α‖ + ‖y - α‖) ^ 2 := by
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.1 hx)
  have hM₃₀ : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ α (Metric.mem_ball_self hr))
  let S : E →L[ℝ] E →L[ℝ] F' := fderiv ℝ (fderiv ℝ F) α
  have hint₁ : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ F (y + t • (x - y))) volume 0 1 :=
    intervalIntegrable_fderiv_line (hF.of_le (by norm_num)) hx hy
  have hintS : IntervalIntegrable (fun t : ℝ ↦ S (y + t • (x - y) - α)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    fun_prop
  have hS_int : ∫ t in (0 : ℝ)..1, S (y + t • (x - y) - α) =
      (1 / 2 : ℝ) • S ((x - α) + (y - α)) := by
    have hfun : (fun t : ℝ ↦ S (y + t • (x - y) - α)) =
        fun t : ℝ ↦ (1 - t) • S (y - α) + t • S (x - α) := by
      ext1 t
      have hdecomp : y + t • (x - y) - α = (1 - t) • (y - α) + t • (x - α) := by module
      rw [hdecomp, map_add, map_smul, map_smul]
    rw [hfun, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      integral_one_sub_zero_one, integral_id_zero_one, map_add, smul_add]
    abel
  have hconst : ∫ _t in (0 : ℝ)..1, fderiv ℝ F α = fderiv ℝ F α := by simp
  have hdiff_int :
      genocchiDivDiff F x y - fderiv ℝ F α - (1 / 2 : ℝ) • S ((x - α) + (y - α)) =
        ∫ t in (0 : ℝ)..1,
          (fderiv ℝ F (y + t • (x - y)) - fderiv ℝ F α - S (y + t • (x - y) - α)) := by
    conv_lhs =>
      rw [genocchiDivDiff_def, ← hconst, ← hS_int,
        ← intervalIntegral.integral_sub hint₁ intervalIntegrable_const,
        ← intervalIntegral.integral_sub (hint₁.sub intervalIntegrable_const) hintS]
  rw [hdiff_int]
  have hbound : ∀ t ∈ Ι (0 : ℝ) 1,
      ‖fderiv ℝ F (y + t • (x - y)) - fderiv ℝ F α - S (y + t • (x - y) - α)‖ ≤
        (M₃ / 2) * (‖x - α‖ + ‖y - α‖) ^ 2 := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hmem : y + t • (x - y) ∈ Metric.ball α r :=
      affine_mem_of_convex (convex_ball α r) hy hx ht_Icc
    have hrem := norm_fderiv_sub_fderiv_two_le_of_ball hF hM₃ hmem
    have hdecomp : y + t • (x - y) - α = (1 - t) • (y - α) + t • (x - α) := by module
    have hnorm : ‖y + t • (x - y) - α‖ ≤ ‖x - α‖ + ‖y - α‖ := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_Icc.2),
        Real.norm_of_nonneg ht_Icc.1]
      have h1 : (1 - t) * ‖y - α‖ ≤ 1 * ‖y - α‖ :=
        mul_le_mul_of_nonneg_right (sub_le_self 1 ht_Icc.1) (norm_nonneg _)
      have h2 : t * ‖x - α‖ ≤ 1 * ‖x - α‖ :=
        mul_le_mul_of_nonneg_right ht_Icc.2 (norm_nonneg _)
      linarith
    refine hrem.trans ?_
    have hsq : ‖y + t • (x - y) - α‖ ^ 2 ≤ (‖x - α‖ + ‖y - α‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Error estimate for Kurchatov's divided difference `[2x - y, y; F]` around `α`:
`‖kurchatovDivDiff F x y - fderiv ℝ F α‖ ≤ M₂ * ‖x - α‖ + 2 * M₃ * (‖x - α‖ + ‖y - α‖) ^ 2`. -/
theorem norm_kurchatovDivDiff_sub_fderiv_le [CompleteSpace F'] {F : E → F'} {α : E}
    {r M₂ M₃ : ℝ} (hF : ContDiffOn ℝ 3 F (Metric.ball α r))
    (hM₂ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    (hM₃ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z‖ ≤ M₃)
    {x y : E} (hy : y ∈ Metric.ball α r) (hxy : (2 : ℝ) • x - y ∈ Metric.ball α r) :
    ‖kurchatovDivDiff F x y - fderiv ℝ F α‖ ≤ M₂ * ‖x - α‖ + 2 * M₃ * (‖x - α‖ + ‖y - α‖) ^ 2 := by
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.1 hy)
  have hα : α ∈ Metric.ball α r := Metric.mem_ball_self hr
  have hM₃₀ : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ α hα)
  rw [kurchatovDivDiff_def]
  set x' : E := (2 : ℝ) • x - y
  set S : E →L[ℝ] E →L[ℝ] F' := fderiv ℝ (fderiv ℝ F) α
  have hlin : (1 / 2 : ℝ) • S ((x' - α) + (y - α)) = S (x - α) := by
    have hvec : (x' - α) + (y - α) = (2 : ℝ) • (x - α) := by
      dsimp only [x']
      module
    rw [hvec, map_smul, smul_smul]
    norm_num
  have hrem := norm_genocchiDivDiff_sub_secondDeriv_le hF hM₃ hxy hy
  rw [hlin] at hrem
  have hx'_bound : ‖x' - α‖ ≤ 2 * ‖x - α‖ + ‖y - α‖ := by
    have hvec : x' - α = (2 : ℝ) • (x - α) - (y - α) := by
      dsimp only [x']
      module
    rw [hvec]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hsum_bound : ‖x' - α‖ + ‖y - α‖ ≤ 2 * (‖x - α‖ + ‖y - α‖) := by linarith
  have hquad : (M₃ / 2) * (‖x' - α‖ + ‖y - α‖) ^ 2 ≤ 2 * M₃ * (‖x - α‖ + ‖y - α‖) ^ 2 := by
    have hsq : (‖x' - α‖ + ‖y - α‖) ^ 2 ≤ (2 * (‖x - α‖ + ‖y - α‖)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_bound 2
    calc (M₃ / 2) * (‖x' - α‖ + ‖y - α‖) ^ 2
        ≤ (M₃ / 2) * (2 * (‖x - α‖ + ‖y - α‖)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * M₃ * (‖x - α‖ + ‖y - α‖) ^ 2 := by ring
  have hS_bound : ‖S (x - α)‖ ≤ M₂ * ‖x - α‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM₂ α hα) (norm_nonneg _))
  calc ‖genocchiDivDiff F x' y - fderiv ℝ F α‖
      = ‖(genocchiDivDiff F x' y - fderiv ℝ F α - S (x - α)) + S (x - α)‖ := by
        congr 1; abel
    _ ≤ ‖genocchiDivDiff F x' y - fderiv ℝ F α - S (x - α)‖ + ‖S (x - α)‖ := norm_add_le _ _
    _ ≤ (M₃ / 2) * (‖x' - α‖ + ‖y - α‖) ^ 2 + M₂ * ‖x - α‖ := add_le_add hrem hS_bound
    _ ≤ 2 * M₃ * (‖x - α‖ + ‖y - α‖) ^ 2 + M₂ * ‖x - α‖ := add_le_add hquad le_rfl
    _ = M₂ * ‖x - α‖ + 2 * M₃ * (‖x - α‖ + ‖y - α‖) ^ 2 := by ring

/-- Invertibility of the Genocchi–Hermite divided difference `genocchiDivDiff F x y` near an
invertible derivative `fderiv ℝ F α`, via `ContinuousLinearMap.IsInvertible.of_mul_norm_sub_lt`. -/
theorem isInvertible_genocchiDivDiff_of_norm_lt [CompleteSpace E] [CompleteSpace F']
    {F : E → F'} {α : E} {r M₂ K : ℝ}
    (hF : ContDiffOn ℝ 2 F (Metric.ball α r))
    (hM₂ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    (hinv : (fderiv ℝ F α).IsInvertible) (hK : ‖(fderiv ℝ F α).inverse‖ ≤ K)
    {x y : E} (hx : x ∈ Metric.ball α r) (hy : y ∈ Metric.ball α r)
    (hlt : K * ((M₂ / 2) * (‖x - α‖ + ‖y - α‖)) < 1) :
    (genocchiDivDiff F x y).IsInvertible := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hK
  have hdiff := norm_genocchiDivDiff_sub_fderiv_le hF hM₂ hx hy
  have hmul : K * ‖genocchiDivDiff F x y - fderiv ℝ F α‖ < 1 :=
    (mul_le_mul_of_nonneg_left hdiff hK₀).trans_lt hlt
  exact hinv.of_mul_norm_sub_lt hK hmul

/-- Neumann bound on the inverse of `genocchiDivDiff F x y` near an invertible derivative
`fderiv ℝ F α`, via `ContinuousLinearMap.IsInvertible.norm_inverse_le_of_mul_norm_sub_lt`. -/
theorem norm_inverse_genocchiDivDiff_le [CompleteSpace E] [CompleteSpace F']
    {F : E → F'} {α : E} {r M₂ K : ℝ}
    (hF : ContDiffOn ℝ 2 F (Metric.ball α r))
    (hM₂ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    (hinv : (fderiv ℝ F α).IsInvertible) (hK : ‖(fderiv ℝ F α).inverse‖ ≤ K)
    {x y : E} (hx : x ∈ Metric.ball α r) (hy : y ∈ Metric.ball α r)
    (hlt : K * ((M₂ / 2) * (‖x - α‖ + ‖y - α‖)) < 1) :
    ‖(genocchiDivDiff F x y).inverse‖ ≤ K / (1 - K * ((M₂ / 2) * (‖x - α‖ + ‖y - α‖))) := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hK
  have hdiff := norm_genocchiDivDiff_sub_fderiv_le hF hM₂ hx hy
  have hmul_le : K * ‖genocchiDivDiff F x y - fderiv ℝ F α‖ ≤
      K * ((M₂ / 2) * (‖x - α‖ + ‖y - α‖)) :=
    mul_le_mul_of_nonneg_left hdiff hK₀
  have hmul : K * ‖genocchiDivDiff F x y - fderiv ℝ F α‖ < 1 := hmul_le.trans_lt hlt
  have hinv_le := hinv.norm_inverse_le_of_mul_norm_sub_lt hK hmul
  refine hinv_le.trans ?_
  exact div_le_div_of_nonneg_left hK₀ (sub_pos.mpr hlt) (sub_le_sub_left hmul_le 1)

end LocalBounds

section CoordMatrix

/-- The Potra–Pták first-order coordinate divided-difference matrix `[x, y; F]` for
`F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`. Its `(i, j)` entry is
`(Fᵢ(x₁, …, xⱼ, yⱼ₊₁, …, yₙ) - Fᵢ(x₁, …, xⱼ₋₁, yⱼ, …, yₙ)) / (xⱼ - yⱼ)`. -/
noncomputable def coordDivDiffMatrix {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (F (WithLp.toLp 2 fun k : Fin n ↦ if k ≤ j then x k else y k) i -
      F (WithLp.toLp 2 fun k : Fin n ↦ if k < j then x k else y k) i) / (x j - y j)

/-- Definitional equation for `coordDivDiffMatrix`. -/
theorem coordDivDiffMatrix_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    coordDivDiffMatrix F x y = Matrix.of fun i j ↦
      (F (WithLp.toLp 2 fun k : Fin n ↦ if k ≤ j then x k else y k) i -
        F (WithLp.toLp 2 fun k : Fin n ↦ if k < j then x k else y k) i) / (x j - y j) :=
  rfl

/-- Entrywise evaluation of `coordDivDiffMatrix`. -/
@[simp]
theorem coordDivDiffMatrix_apply {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    coordDivDiffMatrix F x y i j =
      (F (WithLp.toLp 2 fun k : Fin n ↦ if k ≤ j then x k else y k) i -
        F (WithLp.toLp 2 fun k : Fin n ↦ if k < j then x k else y k) i) / (x j - y j) :=
  rfl

/-- Secant identity for the Potra–Pták coordinate divided-difference matrix: whenever `x j ≠ y j`
for all `j`, `coordDivDiffMatrix F x y *ᵥ (x.ofLp - y.ofLp) = (F x).ofLp - (F y).ofLp`. -/
theorem coordDivDiffMatrix_mulVec_sub {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : ∀ j, x j ≠ y j) :
    coordDivDiffMatrix F x y *ᵥ (x.ofLp - y.ofLp) = (F x).ofLp - (F y).ofLp := by
  let mix : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦
    WithLp.toLp 2 fun k : Fin n ↦ if (k : ℕ) < m then x k else y k
  have hmix0 : mix 0 = y := by ext k; simp [mix]
  have hmixn : mix n = x := by ext k; simp [mix, k.isLt]
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, coordDivDiffMatrix_apply]
  have hterm : ∀ j : Fin n,
      (F (WithLp.toLp 2 fun k : Fin n ↦ if k ≤ j then x k else y k) i -
        F (WithLp.toLp 2 fun k : Fin n ↦ if k < j then x k else y k) i) / (x j - y j) *
          (x.ofLp j - y.ofLp j) =
        F (mix (j.val + 1)) i - F (mix j.val) i := by
    intro j
    have hne : x j - y j ≠ 0 := sub_ne_zero.mpr (hxy j)
    have hsucc : (WithLp.toLp 2 fun k : Fin n ↦ if k ≤ j then x k else y k) = mix (j.val + 1) := by
      ext k
      simp only [mix, Fin.le_def, Nat.lt_succ_iff]
    have hpred : (WithLp.toLp 2 fun k : Fin n ↦ if k < j then x k else y k) = mix j.val := by
      ext k
      simp only [mix, Fin.lt_def]
    rw [hsucc, hpred]
    exact div_mul_cancel₀ _ hne
  simp_rw [hterm]
  have hrange : (∑ j : Fin n, (F (mix (j.val + 1)) i - F (mix j.val) i)) =
      ∑ m ∈ Finset.range n, (F (mix (m + 1)) i - F (mix m) i) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ F (mix (m + 1)) i - F (mix m) i)]
  rw [hrange, Finset.sum_range_sub (fun m ↦ F (mix m) i) n, hmixn, hmix0]

/-- One-dimensional specialization of `coordDivDiffMatrix`: for `n = 1`, the matrix has unique
entry `(F x 0 - F y 0) / (x 0 - y 0)`. -/
theorem coordDivDiffMatrix_one_eq
    (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (x y : EuclideanSpace ℝ (Fin 1)) :
    coordDivDiffMatrix F x y = Matrix.of (fun _ _ ↦ (F x 0 - F y 0) / (x 0 - y 0)) := by
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have hle : (WithLp.toLp 2 fun k : Fin 1 ↦ if k ≤ 0 then x k else y k) = x := by
    ext k; obtain rfl : k = 0 := Subsingleton.elim k 0; simp
  have hlt : (WithLp.toLp 2 fun k : Fin 1 ↦ if k < 0 then x k else y k) = y := by
    ext k; obtain rfl : k = 0 := Subsingleton.elim k 0; simp
  simp only [coordDivDiffMatrix_apply, Matrix.of_apply]
  rw [hle, hlt]

/-- In dimension `1`, the Potra–Pták coordinate divided-difference matrix agrees with the
Genocchi–Hermite divided-difference operator for `C¹` maps on an open set containing the segment
between distinct points `x` and `y`. -/
theorem coordDivDiffMatrix_one_mulVec_eq_genocchiDivDiff
    {D : Set (EuclideanSpace ℝ (Fin 1))} (hD : IsOpen D)
    {F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {x y : EuclideanSpace ℝ (Fin 1)} (hxy : x ≠ y) (hseg : segment ℝ y x ⊆ D)
    (hF : ContDiffOn ℝ 1 F D) (v : EuclideanSpace ℝ (Fin 1)) :
    WithLp.toLp 2 (coordDivDiffMatrix F x y *ᵥ v.ofLp) = genocchiDivDiff F x y v := by
  have h0 : x 0 ≠ y 0 := by
    intro h0
    apply hxy
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact h0
  have hxy_all : ∀ j : Fin 1, x j ≠ y j := fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact h0
  have hsub0 : x 0 - y 0 ≠ 0 := sub_ne_zero.mpr h0
  have hv : v = (v 0 / (x 0 - y 0)) • (x - y) := by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [div_mul_cancel₀ _ hsub0]
  have hmul := coordDivDiffMatrix_mulVec_sub F hxy_all
  have hgen := genocchiDivDiff_apply_sub hD hseg hF
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [WithLp.ofLp_smul, WithLp.ofLp_sub, Matrix.mulVec_smul, hmul, map_smul, hgen]
  ext i
  simp

end CoordMatrix

end Papers.arxiv_2301_07991
