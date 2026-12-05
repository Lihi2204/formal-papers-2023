module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pintz, "A remark on density theorems
   for Riemann's zeta-function", arXiv:2310.04544, https://arxiv.org/abs/2310.04544. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04544.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Papers.arxiv_2310_04544.PerronContour
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Gaussian-Smoothed Perron Weight (`\eqref{eq:3.8}`, `\eqref{eq:3.10}`)

Formalizes the Gaussian-smoothed Perron weight `gaussianPerronWeight` of Section 3 of János Pintz,
*"A remark on density theorems for Riemann's zeta-function"* (`arXiv:2310.04544v1`,
`\eqref{eq:3.7}`–`\eqref{eq:3.10}`):

- `gaussianPerronWeight`: `f(n) := (2πi)⁻¹ ∫_{(3)} exp(s² / L + (λ - log n) s) s⁻¹ ds`.
- `gaussianPerronWeight_eq_line`: vertical contour invariance on `Re s = u > 0`.
- `norm_gaussianPerronWeight_le`: uniform upper bound `‖f(n)‖ ≤ 30 * L * Real.log (L + 2)`
  (`\eqref{eq:3.10}`).
- `norm_gaussianPerronWeight_one_sub_one_le`: residue extraction `‖f(1) - 1‖ ≤ exp 8 * √L e^{-4λ}`
  via contour shift to `Re s = -4` (`\eqref{eq:3.7}`).
- `norm_gaussianPerronWeight_tail_le` & `sum_tail_mollifierConv_gaussianPerronWeight_le`:
  rapid decay `f(n)` for `n ≥ e^{λ + 3}` via contour shift to `Re s = L` (`\eqref{eq:3.8}`).
-/

open scoped Real Topology
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2310_04544

/-- Gaussian-smoothed Perron kernel weight (`\eqref{eq:3.10}`):
`f(n) := (2πi)⁻¹ ∫_{(3)} exp(s² / L + (λ - log n) s) s⁻¹ ds`. -/
public noncomputable def gaussianPerronWeight (L lam : ℝ) (n : ℕ) : ℂ :=
  ((2 * Real.pi : ℂ))⁻¹ *
    ∫ t : ℝ, Complex.exp (((3 : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * ((3 : ℂ) + (t : ℂ) * I)) /
      ((3 : ℂ) + (t : ℂ) * I)

/-- Definitional unfolding of `gaussianPerronWeight`. -/
public theorem gaussianPerronWeight_eq (L lam : ℝ) (n : ℕ) :
    gaussianPerronWeight L lam n =
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, Complex.exp (((3 : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
            ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * ((3 : ℂ) + (t : ℂ) * I)) /
          ((3 : ℂ) + (t : ℂ) * I) := by
  unfold gaussianPerronWeight
  rfl

/-- Gaussian integral bound on vertical lines: `∫ y : ℝ, Real.exp (-(y ^ 2 / L)) ≤ 2 * √L`
for all `L > 0`. -/
public lemma integral_exp_neg_sq_div_le {L : ℝ} (hL : 0 < L) :
    ∫ y : ℝ, Real.exp (-(y ^ 2 / L)) ≤ 2 * Real.sqrt L := by
  have heq : (fun y : ℝ ↦ Real.exp (-(y ^ 2 / L))) = fun y : ℝ ↦ Real.exp (-(1 / L) * y ^ 2) := by
    ext y; congr 1; ring
  rw [heq, integral_gaussian (1 / L), one_div, div_inv_eq_mul, mul_comm Real.pi L,
    Real.sqrt_mul hL.le]
  have hpi : Real.sqrt Real.pi ≤ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    linarith [Real.pi_lt_four]
  have hsqL : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  nlinarith

/-- Horizontal contour deformation for `g(s) = exp(s² / L + c s) / s` between two nonzero vertical
lines `Re s = u₁` and `Re s = u₂` (`u₁ ≤ u₂`, `u₂ > 0`), accounting for the simple pole at `s = 0`
of residue `1` whenever `u₁ < 0`. -/
private lemma mellin_gauss_vertical_shift {c L u₁ u₂ : ℝ} (hL : 0 < L) (hu₁_ne : u₁ ≠ 0)
    (hu₂ : 0 < u₂) (hu12 : u₁ ≤ u₂) :
    ((2 * Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, Complex.exp (((u₂ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
            (c : ℂ) * ((u₂ : ℂ) + (t : ℂ) * I)) / ((u₂ : ℂ) + (t : ℂ) * I) =
      (if u₁ < 0 then (1 : ℂ) else 0) +
        ((2 * Real.pi : ℂ))⁻¹ *
          ∫ t : ℝ, Complex.exp (((u₁ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
              (c : ℂ) * ((u₁ : ℂ) + (t : ℂ) * I)) / ((u₁ : ℂ) + (t : ℂ) * I) := by
  let g : ℂ → ℂ := fun w ↦ Complex.exp (w ^ 2 / (L : ℂ) + (c : ℂ) * w) / w
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hg_diff : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ g w := fun w hw ↦
    (Complex.differentiable_exp.differentiableAt.comp w
      (((differentiableAt_id.pow 2).div_const _).add
        ((differentiableAt_const _).mul differentiableAt_id))).div differentiableAt_id hw
  have hre_exp : ∀ x y : ℝ,
      ((((x : ℂ) + (y : ℂ) * I) ^ 2 / (L : ℂ) + (c : ℂ) * ((x : ℂ) + (y : ℂ) * I))).re =
      (x ^ 2 - y ^ 2) / L + c * x := by
    intro x y
    have hdiv : (((x : ℂ) + (y : ℂ) * I) ^ 2 / (L : ℂ)).re =
        (((x : ℂ) + (y : ℂ) * I) ^ 2).re / L := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]; ring
    have hre1 : (((x : ℂ) + (y : ℂ) * I) ^ 2).re = x ^ 2 - y ^ 2 := by simp [sq]
    have hre2 : ((c : ℂ) * ((x : ℂ) + (y : ℂ) * I)).re = c * x := by simp
    rw [add_re, hdiv, hre1, hre2]
  have hline_int : ∀ u : ℝ, u ≠ 0 →
      Integrable (fun y : ℝ ↦ g ((u : ℂ) + (y : ℂ) * I)) := by
    intro u hu
    have hu_pos : 0 < |u| := abs_pos.mpr hu
    set C_u : ℝ := Real.exp (u ^ 2 / L + c * u) / |u|
    have hdom : Integrable (fun y : ℝ ↦ C_u * Real.exp (-(1 / L) * y ^ 2)) :=
      (integrable_exp_neg_mul_sq (one_div_pos.mpr hL)).const_mul C_u
    have hcont_u : Continuous (fun y : ℝ ↦ g ((u : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ (hg_diff _ fun h0 ↦ by
        have := congrArg Complex.re h0
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, zero_re] at this
        exact hu this).continuousAt.comp
        (by fun_prop : Continuous fun y : ℝ ↦ (u : ℂ) + (y : ℂ) * I).continuousAt
    refine hdom.mono' hcont_u.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    dsimp only [g]
    rw [norm_div, Complex.norm_exp, hre_exp]
    have hden : |u| ≤ ‖(u : ℂ) + (y : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((u : ℂ) + (y : ℂ) * I)
    have hexp_eq : Real.exp ((u ^ 2 - y ^ 2) / L + c * u) =
        Real.exp (u ^ 2 / L + c * u) * Real.exp (-(1 / L) * y ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    calc Real.exp (u ^ 2 / L + c * u) * Real.exp (-(1 / L) * y ^ 2) /
            ‖(u : ℂ) + (y : ℂ) * I‖
        ≤ Real.exp (u ^ 2 / L + c * u) * Real.exp (-(1 / L) * y ^ 2) / |u| :=
          div_le_div_of_nonneg_left (by positivity) hu_pos hden
      _ = C_u * Real.exp (-(1 / L) * y ^ 2) := by dsimp only [C_u]; ring
  set U_box : ℝ := max |u₁| u₂
  have hU_nn : 0 ≤ U_box := le_max_of_le_right hu₂.le
  set C_box : ℝ := Real.exp (U_box ^ 2 / L + |c| * U_box)
  have hrect : ∀ R : ℝ, 1 ≤ R →
      ((2 * Real.pi : ℂ))⁻¹ * (∫ y in (-R)..R, g ((u₂ : ℂ) + (y : ℂ) * I)) -
      ((2 * Real.pi : ℂ))⁻¹ * (∫ y in (-R)..R, g ((u₁ : ℂ) + (y : ℂ) * I)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ x in u₁..u₂, g ((x : ℂ) + (R : ℂ) * I)) -
          (∫ x in u₁..u₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I))) =
      if u₁ < 0 then (1 : ℂ) else 0 := by
    intro R hR
    set z₀ : ℂ := (u₁ : ℂ) + ((-R : ℝ) : ℂ) * I
    set w₀ : ℂ := (u₂ : ℂ) + (R : ℂ) * I
    have hz₀_re : z₀.re = u₁ := by simp [z₀]
    have hz₀_im : z₀.im = -R := by simp [z₀]
    have hw₀_re : w₀.re = u₂ := by simp [w₀]
    have hw₀_im : w₀.im = R := by simp [w₀]
    have hoff : ∀ w ∈ frontier (Rectangle z₀ w₀), w ≠ 0 := by
      intro w hw h0
      rw [h0, frontier_rectangle, hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hw
      rcases hw with ⟨_, h2⟩ | ⟨h1, _⟩
      · rcases h2 with h2 | h2 <;> (simp at h2; linarith)
      · rcases h1 with h1 | h1
        · simp at h1; exact hu₁_ne h1.symm
        · simp at h1; linarith
    have hcont_g : ContinuousOn g (frontier (Rectangle z₀ w₀)) := fun w hw ↦
      (hg_diff w (hoff w hw)).continuousAt.continuousWithinAt
    have hbdry := Complex.integral_rectBoundary hcont_g
    rw [hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hbdry
    simp only [smul_eq_mul] at hbdry
    have hres_box : ∫ t in (0 : ℝ)..4, deriv (rectBoundary z₀ w₀) t • g (rectBoundary z₀ w₀ t) =
        2 * (Real.pi : ℂ) * I * (if u₁ < 0 then (1 : ℂ) else 0) := by
      split_ifs with hu₁_neg
      · have hmero0 : ∀ s ∈ ({(0 : ℂ)} : Finset ℂ), s ∈ (univ : Set ℂ) → MeromorphicAt g s := by
          intro s hs _
          rw [Finset.mem_singleton] at hs; subst hs
          exact ((Complex.differentiable_exp.comp
            (((differentiable_id.pow 2).div_const _).add
              ((differentiable_const _).mul differentiable_id))).analyticAt
            (0 : ℂ)).meromorphicAt.div analyticAt_id.meromorphicAt
        have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
          (f := g) (S := {(0 : ℂ)}) (U := univ) isOpen_univ
          (fun w hw ↦ (hg_diff w (by simpa using hw.2)).differentiableWithinAt)
          hmero0 (isPiecewiseC1On_rectBoundary z₀ w₀) (fun _ _ ↦ mem_univ _)
          ((rectBoundary_zero z₀ w₀).trans (rectBoundary_four z₀ w₀).symm)
          (fun t _ hmem ↦ hoff _ (rectBoundary_mem_frontier t) (by simpa using hmem))
          (TauCeti.Contour.isNullHomologous_rectBoundary (subset_univ _))
        have hw0 : TauCeti.Contour.windingNumber (rectBoundary z₀ w₀) 0 4 0 = 1 := by
          refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
          rw [mem_reProdIm, hz₀_re, hz₀_im, hw₀_re, hw₀_im]
          exact ⟨⟨by simp [hu₁_neg], by simp [hu₂]⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
        have hres0 : TauCeti.Contour.residue g 0 = 1 := by
          refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
            (hmero0 0 (Finset.mem_singleton_self 0) (mem_univ 0)) ?_
          have hev : (fun z : ℂ ↦ (z - 0) * g z) =ᶠ[𝓝[≠] 0]
              fun z : ℂ ↦ Complex.exp (z ^ 2 / (L : ℂ) + (c : ℂ) * z) := by
            filter_upwards [self_mem_nhdsWithin] with z hz
            dsimp only [g]; rw [sub_zero]; exact mul_div_cancel₀ _ hz
          have hcont0 : ContinuousAt (fun z : ℂ ↦ Complex.exp (z ^ 2 / (L : ℂ) + (c : ℂ) * z)) 0 :=
            (Complex.differentiable_exp.differentiableAt.comp (0 : ℂ)
              (((differentiableAt_id.pow 2).div_const _).add
                ((differentiableAt_const _).mul differentiableAt_id))).continuousAt
          have hval0 : Complex.exp ((0 : ℂ) ^ 2 / (L : ℂ) + (c : ℂ) * 0) = 1 := by simp
          have ht0 : Tendsto (fun z : ℂ ↦ Complex.exp (z ^ 2 / (L : ℂ) + (c : ℂ) * z))
              (𝓝[≠] 0) (𝓝 1) := by
            rw [← hval0]
            exact hcont0.tendsto.mono_left nhdsWithin_le_nhds
          exact ht0.congr' (EventuallyEq.symm hev)
        rw [Finset.sum_singleton, hw0, hres0, one_mul] at hres
        simpa [smul_eq_mul] using hres
      · push Not at hu₁_neg
        have hu₁_pos : 0 < u₁ := lt_of_le_of_ne hu₁_neg hu₁_ne.symm
        have hdiff_rect : DifferentiableOn ℂ g (Rectangle z₀ w₀) := by
          intro w hw
          refine (hg_diff w fun h0 ↦ ?_).differentiableWithinAt
          rw [h0] at hw
          simp [Rectangle, reProdIm, hz₀_re, hw₀_re, uIcc_of_le hu12] at hw
          linarith [hw.1.1]
        have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z₀ w₀
          hdiff_rect
        rw [Complex.integral_rectBoundary hcont_g, hcauchy, mul_zero]
    simp only [smul_eq_mul] at hres_box
    rw [hres_box] at hbdry
    have hpi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hdiv_pi : (2 * (Real.pi : ℂ) * I)⁻¹ * (2 * (Real.pi : ℂ) * I *
        (if u₁ < 0 then (1 : ℂ) else 0)) = if u₁ < 0 then (1 : ℂ) else 0 := by
      field_simp [hpi_ne]
    rw [← hdiv_pi, hbdry]
    have hcomm_I : ∀ (x y : ℝ), (x : ℂ) + I * (y : ℂ) = (x : ℂ) + (y : ℂ) * I := fun x y ↦ by ring
    field_simp [hpi_ne]
    simp only [hcomm_I]
    ring
  have hhoriz_tendsto : ∀ y0 : ℝ → ℝ, (∀ᶠ R in atTop, |y0 R| = R) →
      Tendsto (fun R : ℝ ↦ ∫ x in u₁..u₂, g ((x : ℂ) + (y0 R : ℂ) * I)) atTop (𝓝 0) := by
    intro y0 hy0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (g := fun R : ℝ ↦ C_box * Real.exp (-(1 / L) * R ^ 2) * (u₂ - u₁))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hy0] with R hR hy0R
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C_box * Real.exp (-(1 / L) * R ^ 2)) ?_).trans ?_
      · intro x hx
        rw [uIoc_of_le hu12] at hx
        have hx_abs : |x| ≤ U_box := by
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · have : -U_box ≤ -|u₁| := neg_le_neg (le_max_left _ _)
            linarith [neg_abs_le u₁, hx.1]
          · exact hx.2.trans (le_max_right _ _)
        have hx2_le : x ^ 2 ≤ U_box ^ 2 := by
          have : |x| ^ 2 ≤ U_box ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
          rwa [sq_abs] at this
        have hcx_le : c * x ≤ |c| * U_box :=
          (le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx_abs (abs_nonneg c))
        have hy_sq : (y0 R) ^ 2 = R ^ 2 := by rw [← sq_abs, hy0R]
        dsimp only [g]
        rw [norm_div, Complex.norm_exp, hre_exp]
        have hden1 : (1 : ℝ) ≤ ‖(x : ℂ) + (y0 R : ℂ) * I‖ := by
          calc (1 : ℝ) ≤ R := hR
            _ = |y0 R| := hy0R.symm
            _ ≤ ‖(x : ℂ) + (y0 R : ℂ) * I‖ := by
                simpa using Complex.abs_im_le_norm ((x : ℂ) + (y0 R : ℂ) * I)
        have hexp_le : Real.exp ((x ^ 2 - (y0 R) ^ 2) / L + c * x) ≤
            C_box * Real.exp (-(1 / L) * R ^ 2) := by
          dsimp only [C_box]
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hnum : (x ^ 2 - (y0 R) ^ 2) / L + c * x ≤
              (U_box ^ 2 - R ^ 2) / L + |c| * U_box := by
            rw [hy_sq]
            have : (x ^ 2 - R ^ 2) / L ≤ (U_box ^ 2 - R ^ 2) / L :=
              div_le_div_of_nonneg_right (by linarith) hL.le
            linarith
          have hrhs : U_box ^ 2 / L + |c| * U_box + -(1 / L) * R ^ 2 =
              (U_box ^ 2 - R ^ 2) / L + |c| * U_box := by ring
          linarith
        exact (div_le_self (by positivity) hden1).trans hexp_le
      · rw [abs_of_nonneg (by linarith)]
    · have hsq_top : Tendsto (fun R : ℝ ↦ R ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hneg_bot : Tendsto (fun R : ℝ ↦ -(1 / L) * R ^ 2) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith [one_div_pos.mpr hL]) hsq_top
      have hexp_0 : Tendsto (fun R : ℝ ↦ Real.exp (-(1 / L) * R ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hneg_bot
      simpa using (hexp_0.const_mul (C_box * (u₂ - u₁))).congr (fun R ↦ by ring_nf)
  have hlim_u₂ : Tendsto (fun R : ℝ ↦ ((2 * Real.pi : ℂ))⁻¹ *
      ∫ y in (-R)..R, g ((u₂ : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (((2 * Real.pi : ℂ))⁻¹ * ∫ y : ℝ, g ((u₂ : ℂ) + (y : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral (hline_int u₂ hu₂.ne')
      tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hlim_u₁_raw : Tendsto (fun R : ℝ ↦ ((2 * Real.pi : ℂ))⁻¹ *
      ∫ y in (-R)..R, g ((u₁ : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (((2 * Real.pi : ℂ))⁻¹ * ∫ y : ℝ, g ((u₁ : ℂ) + (y : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral (hline_int u₁ hu₁_ne)
      tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hlim_lhs : Tendsto (fun R : ℝ ↦
      ((2 * Real.pi : ℂ))⁻¹ * (∫ y in (-R)..R, g ((u₂ : ℂ) + (y : ℂ) * I)) -
      ((2 * Real.pi : ℂ))⁻¹ * (∫ y in (-R)..R, g ((u₁ : ℂ) + (y : ℂ) * I)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ x in u₁..u₂, g ((x : ℂ) + (R : ℂ) * I)) -
          (∫ x in u₁..u₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)))) atTop
      (𝓝 (((2 * Real.pi : ℂ))⁻¹ * (∫ y : ℝ, g ((u₂ : ℂ) + (y : ℂ) * I)) -
        ((2 * Real.pi : ℂ))⁻¹ * (∫ y : ℝ, g ((u₁ : ℂ) + (y : ℂ) * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ * ((0 : ℂ) - 0))) := by
    refine (hlim_u₂.sub hlim_u₁_raw).sub ?_
    have htop := hhoriz_tendsto id ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ abs_of_nonneg hR)
    have hbot := hhoriz_tendsto (fun R ↦ -R)
      ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ by rw [abs_neg, abs_of_nonneg hR])
    exact (htop.sub hbot).const_mul _
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      ((2 * Real.pi : ℂ))⁻¹ * (∫ y in (-R)..R, g ((u₂ : ℂ) + (y : ℂ) * I)) -
      ((2 * Real.pi : ℂ))⁻¹ * (∫ y in (-R)..R, g ((u₁ : ℂ) + (y : ℂ) * I)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ x in u₁..u₂, g ((x : ℂ) + (R : ℂ) * I)) -
          (∫ x in u₁..u₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)))) atTop
      (𝓝 (if u₁ < 0 then (1 : ℂ) else 0)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ (hrect R hR).symm)
  have heq_lim := tendsto_nhds_unique hlim_lhs hlim_rhs
  dsimp only [g] at heq_lim
  linear_combination heq_lim

/-- Vertical line invariance of `gaussianPerronWeight` on any `Re s = u > 0`. -/
public theorem gaussianPerronWeight_eq_line {L lam u : ℝ} (hL : 0 < L) (hu : 0 < u) (n : ℕ) :
    gaussianPerronWeight L lam n =
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, Complex.exp (((u : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
            ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * ((u : ℂ) + (t : ℂ) * I)) /
          ((u : ℂ) + (t : ℂ) * I) := by
  unfold gaussianPerronWeight
  by_cases hu3 : u ≤ 3
  · have h := mellin_gauss_vertical_shift (c := lam - Real.log (n : ℝ)) hL hu.ne' (by norm_num) hu3
    rw [ite_eq_right (fun hlt ↦ absurd hlt (not_lt.mpr hu.le)), zero_add] at h
    exact h
  · push Not at hu3
    have h := mellin_gauss_vertical_shift (c := lam - Real.log (n : ℝ)) hL (by norm_num) hu hu3.le
    rw [ite_eq_right (by norm_num), zero_add] at h
    exact h.symm

/-- Uniform upper bound (`\eqref{eq:3.10}`): for `2 ≤ L`, `lam ≤ L`, and `1 ≤ n`,
`‖gaussianPerronWeight L lam n‖ ≤ 36 * L * Real.log (L + 2)`. -/
public theorem norm_gaussianPerronWeight_le {L lam : ℝ} (hL : 2 ≤ L) (hlam : lam ≤ L)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖gaussianPerronWeight L lam n‖ ≤ 36 * L * Real.log (L + 2) := by
  have hL_pos : 0 < L := by linarith
  have hu_pos : 0 < 1 / L := one_div_pos.mpr hL_pos
  rw [gaussianPerronWeight_eq_line hL_pos hu_pos n, norm_mul, norm_inv, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpi_inv : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hc_le : (lam - Real.log (n : ℝ)) * (1 / L) ≤ 1 := by
    have : lam - Real.log (n : ℝ) ≤ L := by linarith
    calc (lam - Real.log (n : ℝ)) * (1 / L) ≤ L * (1 / L) :=
          mul_le_mul_of_nonneg_right this hu_pos.le
      _ = 1 := mul_one_div_cancel hL_pos.ne'
  have hdiv_re : ∀ z : ℂ, (z / (L : ℂ)).re = z.re / L := fun z ↦ by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]; ring
  have hre_bd : ∀ t : ℝ,
      ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)).re ≤
      2 - t ^ 2 / L := by
    intro t
    rw [add_re, hdiv_re]
    simp only [sq, Complex.mul_re, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    have h1 : (1 / L * (1 / L) - t * t) / L ≤ 1 - t * t / L := by
      have hsq : 1 / L * (1 / L) ≤ L := by
        have : 1 / L ≤ 1 := div_le_one_of_le₀ (by linarith) hL_pos.le
        nlinarith
      rw [div_le_iff₀ hL_pos]
      have : (1 - t * t / L) * L = L - t * t := by field_simp [hL_pos.ne']
      linarith
    have ht_sq : t ^ 2 / L = t * t / L := by ring
    linarith
  have hdom : ∀ t : ℝ,
      ‖Complex.exp ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) /
        (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      L * Real.exp 2 * Real.exp (-(t ^ 2 / L)) := by
    intro t
    rw [norm_div, Complex.norm_exp]
    have hden : 1 / L ≤ ‖((1 / L : ℝ) : ℂ) + (t : ℂ) * I‖ := by
      have h1 := Complex.abs_re_le_norm (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, abs_of_pos hu_pos] at h1
      exact h1
    have hexp_le : Real.exp ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)).re ≤
        Real.exp 2 * Real.exp (-(t ^ 2 / L)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith [hre_bd t]
    calc _ ≤ (Real.exp 2 * Real.exp (-(t ^ 2 / L))) / (1 / L) :=
          div_le_div₀ (by positivity) hexp_le hu_pos hden
      _ = L * Real.exp 2 * Real.exp (-(t ^ 2 / L)) := by field_simp [hL_pos.ne']
  have hint_dom : Integrable (fun t : ℝ ↦ L * Real.exp 2 * Real.exp (-(t ^ 2 / L))) := by
    have heq : (fun t : ℝ ↦ L * Real.exp 2 * Real.exp (-(t ^ 2 / L))) =
        fun t : ℝ ↦ L * Real.exp 2 * Real.exp (-(1 / L) * t ^ 2) := by
      ext t; congr 2; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq hu_pos).const_mul (L * Real.exp 2)
  have hint_fn : Integrable (fun t : ℝ ↦
      Complex.exp ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) /
      (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) :=
    hint_dom.mono' (by
      refine Continuous.aestronglyMeasurable (Continuous.div ?_ ?_ fun t ↦ ?_)
      · exact Complex.continuous_exp.comp (by fun_prop)
      · fun_prop
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith)
      (Eventually.of_forall hdom)
  have hsplit_1 : (∫ t : ℝ,
      Complex.exp ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) /
      (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) =
      (∫ t : ℝ in (-1 : ℝ)..1,
        Complex.exp ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) /
        (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) +
      ∫ t : ℝ in (Set.Icc (-1 : ℝ) 1)ᶜ,
        Complex.exp ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) /
        (((1 / L : ℝ) : ℂ) + (t : ℂ) * I) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hint_fn,
      intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioc_ae_eq_Icc]
  have hmid_bd : ‖∫ t : ℝ in (-1 : ℝ)..1,
      Complex.exp ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) /
      (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 2 * L * Real.exp 2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := L * Real.exp 2) fun t _ ↦ ?_).trans ?_
    · calc _ ≤ L * Real.exp 2 * Real.exp (-(t ^ 2 / L)) := hdom t
        _ ≤ L * Real.exp 2 * 1 := by
            gcongr
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        _ = L * Real.exp 2 := mul_one _
    · norm_num; ring_nf; rfl
  have houter_bd : ‖∫ t : ℝ in (Set.Icc (-1 : ℝ) 1)ᶜ,
      Complex.exp ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) /
      (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 2 * L * Real.exp 2 := by
    have hint_g : Integrable (fun t : ℝ ↦ Real.exp 2 * Real.exp (-(t ^ 2 / L))) := by
      have heq : (fun t : ℝ ↦ Real.exp 2 * Real.exp (-(t ^ 2 / L))) =
          fun t : ℝ ↦ Real.exp 2 * Real.exp (-(1 / L) * t ^ 2) := by
        ext t; congr 2; ring
      rw [heq]
      exact (integrable_exp_neg_mul_sq hu_pos).const_mul (Real.exp 2)
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ t : ℝ in (Set.Icc (-1 : ℝ) 1)ᶜ,
          ‖Complex.exp ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
              ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) /
            (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t : ℝ in (Set.Icc (-1 : ℝ) 1)ᶜ, Real.exp 2 * Real.exp (-(t ^ 2 / L)) := by
          refine setIntegral_mono_on hint_fn.norm.integrableOn hint_g.integrableOn
            measurableSet_Icc.compl fun t ht ↦ ?_
          have ht1 : 1 ≤ |t| := by
            simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
            rcases ht with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [norm_div, Complex.norm_exp]
          have hden : 1 ≤ ‖((1 / L : ℝ) : ℂ) + (t : ℂ) * I‖ :=
            ht1.trans (by simpa using Complex.abs_im_le_norm (((1 / L : ℝ) : ℂ) + (t : ℂ) * I))
          have hexp_le : Real.exp ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
              ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)).re ≤
              Real.exp 2 * Real.exp (-(t ^ 2 / L)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hre_bd t])
          exact (div_le_self (by positivity) hden).trans hexp_le
      _ ≤ ∫ t : ℝ, Real.exp 2 * Real.exp (-(t ^ 2 / L)) :=
          setIntegral_le_integral hint_g (Eventually.of_forall fun _ ↦ by positivity)
      _ = Real.exp 2 * ∫ t : ℝ, Real.exp (-(t ^ 2 / L)) := integral_const_mul _ _
      _ ≤ Real.exp 2 * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_sq_div_le hL_pos) (by positivity)
      _ ≤ 2 * L * Real.exp 2 := by
          have hsq : Real.sqrt L ≤ L := by
            rw [Real.sqrt_le_left hL_pos.le]; nlinarith
          nlinarith [Real.exp_pos 2]
  have hexp2 : Real.exp 2 ≤ 9 := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      _ ≤ 3 * 3 := mul_le_mul h1 h1 (Real.exp_nonneg _) (by norm_num)
      _ = 9 := by norm_num
  have hlogL : 1 ≤ Real.log (L + 2) := by
    have h1 : Real.exp 1 ≤ L + 2 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (L + 2) := Real.log_le_log (Real.exp_pos 1) h1
  rw [hsplit_1]
  have hsum_norm :
      ‖(∫ t : ℝ in (-1 : ℝ)..1,
          Complex.exp ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
            ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) /
          (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) +
        ∫ t : ℝ in (Set.Icc (-1 : ℝ) 1)ᶜ,
          Complex.exp ((((1 / L : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
            ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)) /
          (((1 / L : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 36 * L * Real.log (L + 2) := by
    refine (norm_add_le _ _).trans ?_
    have h1 : 4 * L * Real.exp 2 ≤ 36 * L * 1 := by
      have hLnn : 0 ≤ L := hL_pos.le
      calc 4 * L * Real.exp 2 ≤ 4 * L * 9 := by gcongr
        _ = 36 * L * 1 := by ring
    calc _ ≤ 2 * L * Real.exp 2 + 2 * L * Real.exp 2 := add_le_add hmid_bd houter_bd
      _ = 4 * L * Real.exp 2 := by ring
      _ ≤ 36 * L * 1 := h1
      _ ≤ 36 * L * Real.log (L + 2) := by gcongr
  calc (2 * Real.pi)⁻¹ * _ ≤ 1 * (36 * L * Real.log (L + 2)) :=
        mul_le_mul hpi_inv hsum_norm (norm_nonneg _) zero_le_one
    _ = 36 * L * Real.log (L + 2) := one_mul _

/-- Residue extraction at `n = 1` (`\eqref{eq:3.7}`–`\eqref{eq:3.8}`):
for `2 ≤ L`, `‖gaussianPerronWeight L lam 1 - 1‖ ≤ Real.exp 8 * √L * e^{-4 lam}`. -/
public theorem norm_gaussianPerronWeight_one_sub_one_le {L : ℝ} (hL : 2 ≤ L) (lam : ℝ) :
    ‖gaussianPerronWeight L lam 1 - 1‖ ≤ Real.exp 8 * Real.sqrt L * Real.exp (-4 * lam) := by
  have hL_pos : 0 < L := by linarith
  have hshift := mellin_gauss_vertical_shift (c := lam - Real.log ((1 : ℕ) : ℝ))
    hL_pos (by norm_num : (-4 : ℝ) ≠ 0) (by norm_num : (0 : ℝ) < 3) (by norm_num : (-4 : ℝ) ≤ 3)
  simp only [show (-4 : ℝ) < 0 by norm_num, ↓reduceIte] at hshift
  unfold gaussianPerronWeight
  have hsub : ((2 * Real.pi : ℂ))⁻¹ *
      (∫ t : ℝ, Complex.exp (((3 : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          ((lam - Real.log ((1 : ℕ) : ℝ) : ℝ) : ℂ) * ((3 : ℂ) + (t : ℂ) * I)) /
        ((3 : ℂ) + (t : ℂ) * I)) - 1 =
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, Complex.exp ((((-4 : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
            ((lam - Real.log ((1 : ℕ) : ℝ) : ℝ) : ℂ) * (((-4 : ℝ) : ℂ) + (t : ℂ) * I)) /
          (((-4 : ℝ) : ℂ) + (t : ℂ) * I) := by
    linear_combination hshift
  rw [hsub, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpi_inv : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hdiv_re : ∀ z : ℂ, (z / (L : ℂ)).re = z.re / L := fun z ↦ by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]; ring
  have hdom : ∀ t : ℝ,
      ‖Complex.exp ((((-4 : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          ((lam - Real.log ((1 : ℕ) : ℝ) : ℝ) : ℂ) * (((-4 : ℝ) : ℂ) + (t : ℂ) * I)) /
        (((-4 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (1 / 4) * Real.exp 8 * Real.exp (-4 * lam) * Real.exp (-(t ^ 2 / L)) := by
    intro t
    rw [norm_div, Complex.norm_exp]
    have hden : (4 : ℝ) ≤ ‖((-4 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm (((-4 : ℝ) : ℂ) + (t : ℂ) * I)
    have hre : ((((-4 : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log ((1 : ℕ) : ℝ) : ℝ) : ℂ) * (((-4 : ℝ) : ℂ) + (t : ℂ) * I)).re ≤
        8 + (-4 * lam) + -(t ^ 2 / L) := by
      rw [add_re, hdiv_re]
      simp only [Nat.cast_one, Real.log_one, sub_zero, sq, Complex.mul_re, add_re,
        ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        add_im, mul_im, zero_add]
      have h16 : (16 - t * t) / L ≤ 8 - t * t / L := by
        rw [div_le_iff₀ hL_pos]
        have : (8 - t * t / L) * L = 8 * L - t * t := by field_simp [hL_pos.ne']
        linarith
      linarith
    have hexp_le : Real.exp ((((-4 : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log ((1 : ℕ) : ℝ) : ℝ) : ℂ) * (((-4 : ℝ) : ℂ) + (t : ℂ) * I)).re ≤
        Real.exp 8 * Real.exp (-4 * lam) * Real.exp (-(t ^ 2 / L)) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr hre
    calc _ ≤ (Real.exp 8 * Real.exp (-4 * lam) * Real.exp (-(t ^ 2 / L))) / 4 :=
          div_le_div₀ (by positivity) hexp_le (by norm_num) hden
      _ = (1 / 4) * Real.exp 8 * Real.exp (-4 * lam) * Real.exp (-(t ^ 2 / L)) := by ring
  have hint_dom : Integrable (fun t : ℝ ↦
      (1 / 4) * Real.exp 8 * Real.exp (-4 * lam) * Real.exp (-(t ^ 2 / L))) := by
    have heq : (fun t : ℝ ↦ (1 / 4) * Real.exp 8 * Real.exp (-4 * lam) * Real.exp (-(t ^ 2 / L))) =
        fun t : ℝ ↦ ((1 / 4) * Real.exp 8 * Real.exp (-4 * lam)) * Real.exp (-(1 / L) * t ^ 2) := by
      ext t; congr 2; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq (one_div_pos.mpr hL_pos)).const_mul _
  have hint_bd : ‖∫ t : ℝ, Complex.exp ((((-4 : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log ((1 : ℕ) : ℝ) : ℝ) : ℂ) * (((-4 : ℝ) : ℂ) + (t : ℂ) * I)) /
      (((-4 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp 8 * Real.sqrt L * Real.exp (-4 * lam) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hint_dom (Eventually.of_forall hdom)).trans ?_
    rw [integral_const_mul]
    calc (1 / 4) * Real.exp 8 * Real.exp (-4 * lam) * ∫ t : ℝ, Real.exp (-(t ^ 2 / L))
        ≤ (1 / 4) * Real.exp 8 * Real.exp (-4 * lam) * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_sq_div_le hL_pos) (by positivity)
      _ ≤ Real.exp 8 * Real.sqrt L * Real.exp (-4 * lam) := by
          have : 0 ≤ Real.exp 8 * Real.sqrt L * Real.exp (-4 * lam) := by positivity
          linarith
  calc (2 * Real.pi)⁻¹ * _ ≤ 1 * (Real.exp 8 * Real.sqrt L * Real.exp (-4 * lam)) :=
        mul_le_mul hpi_inv hint_bd (norm_nonneg _) zero_le_one
    _ = Real.exp 8 * Real.sqrt L * Real.exp (-4 * lam) := one_mul _

/-- Rapid decay of `gaussianPerronWeight L lam n` for `n ≥ e^{λ + 3}` (`\eqref{eq:3.8}`),
obtained by shifting the contour to `Re s = L`. -/
public theorem norm_gaussianPerronWeight_tail_le {L lam : ℝ} (hL : 2 ≤ L)
    {n : ℕ} (hn : 1 ≤ n) (hlog : lam + 3 ≤ Real.log (n : ℝ)) :
    ‖gaussianPerronWeight L lam n‖ ≤
      Real.sqrt L * Real.exp (-2 * L) * (Real.exp (lam + 3) / (n : ℝ)) ^ 2 := by
  have hL_pos : 0 < L := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [gaussianPerronWeight_eq_line hL_pos hL_pos n, norm_mul, norm_inv, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpi_inv : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  set d : ℝ := Real.log (n : ℝ) - (lam + 3)
  have hd_nn : 0 ≤ d := by dsimp only [d]; linarith
  have hpow_d : (Real.exp (lam + 3) / (n : ℝ)) ^ 2 = Real.exp (-2 * d) := by
    have h1 : Real.exp (lam + 3) / (n : ℝ) = Real.exp (-d) := by
      rw [← Real.exp_log hn_pos, ← Real.exp_sub]; congr 1; dsimp only [d]; ring
    rw [h1, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hdiv_re : ∀ z : ℂ, (z / (L : ℂ)).re = z.re / L := fun z ↦ by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]; ring
  have hdom : ∀ t : ℝ,
      ‖Complex.exp (((L : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * ((L : ℂ) + (t : ℂ) * I)) /
        ((L : ℂ) + (t : ℂ) * I)‖ ≤
      (1 / 2) * Real.exp (-2 * L) * Real.exp (-2 * d) * Real.exp (-(t ^ 2 / L)) := by
    intro t
    rw [norm_div, Complex.norm_exp]
    have hden : (2 : ℝ) ≤ ‖(L : ℂ) + (t : ℂ) * I‖ := by
      have h1 := Complex.abs_re_le_norm ((L : ℂ) + (t : ℂ) * I)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, abs_of_pos hL_pos] at h1
      linarith
    have hre : (((L : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * ((L : ℂ) + (t : ℂ) * I)).re ≤
        -2 * L + -2 * d + -(t ^ 2 / L) := by
      rw [add_re, hdiv_re]
      have hre1 : (((L : ℂ) + (t : ℂ) * I) ^ 2).re = L * L - t * t := by simp [sq]
      have hre2 : (((lam - Real.log (n : ℝ) : ℝ) : ℂ) * ((L : ℂ) + (t : ℂ) * I)).re =
          (lam - Real.log (n : ℝ)) * L := by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add]
        ring
      rw [hre1, hre2]
      have hL2_eq : (L * L - t * t) / L = L - t ^ 2 / L := by field_simp [hL_pos.ne']
      have hlog_eq : lam - Real.log (n : ℝ) = -3 - d := by dsimp only [d]; ring
      rw [hL2_eq, hlog_eq]
      nlinarith
    have hexp_le : Real.exp (((L : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * ((L : ℂ) + (t : ℂ) * I)).re ≤
        Real.exp (-2 * L) * Real.exp (-2 * d) * Real.exp (-(t ^ 2 / L)) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr hre
    calc _ ≤ (Real.exp (-2 * L) * Real.exp (-2 * d) * Real.exp (-(t ^ 2 / L))) / 2 :=
          div_le_div₀ (by positivity) hexp_le (by norm_num) hden
      _ = (1 / 2) * Real.exp (-2 * L) * Real.exp (-2 * d) * Real.exp (-(t ^ 2 / L)) := by ring
  have hint_dom : Integrable (fun t : ℝ ↦
      (1 / 2) * Real.exp (-2 * L) * Real.exp (-2 * d) * Real.exp (-(t ^ 2 / L))) := by
    convert (integrable_exp_neg_mul_sq (one_div_pos.mpr hL_pos)).const_mul
      ((1 / 2) * Real.exp (-2 * L) * Real.exp (-2 * d)) using 1
    ext t; ring_nf
  have hint_bd : ‖∫ t : ℝ, Complex.exp (((L : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * ((L : ℂ) + (t : ℂ) * I)) /
      ((L : ℂ) + (t : ℂ) * I)‖ ≤
      Real.sqrt L * Real.exp (-2 * L) * Real.exp (-2 * d) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hint_dom (Eventually.of_forall hdom)).trans ?_
    rw [integral_const_mul]
    calc (1 / 2) * Real.exp (-2 * L) * Real.exp (-2 * d) * ∫ t : ℝ, Real.exp (-(t ^ 2 / L))
        ≤ (1 / 2) * Real.exp (-2 * L) * Real.exp (-2 * d) * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_sq_div_le hL_pos) (by positivity)
      _ = Real.sqrt L * Real.exp (-2 * L) * Real.exp (-2 * d) := by ring
  rw [hpow_d]
  calc (2 * Real.pi)⁻¹ * _ ≤ 1 * (Real.sqrt L * Real.exp (-2 * L) * Real.exp (-2 * d)) :=
        mul_le_mul hpi_inv hint_bd (norm_nonneg _) zero_le_one
    _ = Real.sqrt L * Real.exp (-2 * L) * Real.exp (-2 * d) := one_mul _

/-- Tail sum bound (`\eqref{eq:3.8}`): for `2 ≤ L`, `0 ≤ lam ≤ L`, `X : ℕ`, and `0 ≤ ρ.re`,
the tail series `∑'_{n > ⌊e^{λ + 3}⌋} a_n n^{-ρ} f(n)` is bounded by
`16 * Real.exp (9 / 2) * Real.sqrt L * Real.exp (-L / 2)`. -/
public theorem sum_tail_mollifierConv_gaussianPerronWeight_le {L lam : ℝ} (hL : 2 ≤ L)
    (hlam0 : 0 ≤ lam) (hlamL : lam ≤ L) (X : ℕ) {ρ : ℂ} (hρ0 : 0 ≤ ρ.re) :
    let Y₁_nat : ℕ := Nat.floor (Real.exp (lam + 3))
    Summable (fun n : ℕ ↦ if Y₁_nat < n then
      mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n else 0) ∧
    ‖∑' n : ℕ, if Y₁_nat < n then
      mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n else 0‖ ≤
      16 * Real.exp (9 / 2 : ℝ) * Real.sqrt L * Real.exp (-L / 2) := by
  intro Y₁_nat
  have hY1_ge1_nat : 1 ≤ Y₁_nat := by
    have h1 : ((1 : ℕ) : ℝ) ≤ Real.exp (lam + 3) := by
      rw [Nat.cast_one]; exact Real.one_le_exp (by linarith)
    exact Nat.le_floor h1
  have hY1_pos : (1 : ℝ) ≤ (Y₁_nat : ℝ) := Nat.one_le_cast.mpr hY1_ge1_nat
  have hY1_ge : Real.exp (lam + 3) ≤ (Y₁_nat : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  set C_tail : ℝ := 4 * Real.sqrt L * Real.exp (-2 * L) * (Real.exp (lam + 3)) ^ 2
  have hterm_bd : ∀ n : ℕ,
      ‖if Y₁_nat < n then
        mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n else 0‖ ≤
      if Y₁_nat < n then
        C_tail * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) else 0 := by
    intro n
    split_ifs with hn_gt
    · have hn1 : 1 ≤ n := by omega
      have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_ge : lam + 3 ≤ Real.log (n : ℝ) := by
        rw [Real.le_log_iff_exp_le hn_pos]
        exact (Nat.lt_of_floor_lt hn_gt).le
      have ha_bd : ‖mollifierCoeff X n‖ ≤ 2 * Real.sqrt (n : ℝ) := by
        refine (norm_mollifierCoeff_le_iterDivCount X n).trans ?_
        have hsub : n.divisors ⊆ Finset.Icc 1 (Nat.sqrt n) ∪
            (Finset.Icc 1 (Nat.sqrt n)).image (fun d ↦ n / d) := by
          intro d hd
          rw [Nat.mem_divisors] at hd
          obtain ⟨hdvd, hn0⟩ := hd
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
          rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
          by_cases hd_le : d ≤ Nat.sqrt n
          · exact Or.inl ⟨hd1, hd_le⟩
          · push Not at hd_le
            have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
            have hq_le : n / d ≤ Nat.sqrt n := by
              by_contra hnot
              push Not at hnot
              have hmul : (n / d) * d = n := Nat.div_mul_cancel hdvd
              have hsq : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
              have hmul_le : (n.sqrt + 1) * (n.sqrt + 1) ≤ (n / d) * d :=
                Nat.mul_le_mul (by omega) (by omega)
              omega
            exact Or.inr ⟨n / d, Finset.mem_Icc.mpr ⟨hq1, hq_le⟩, Nat.div_div_self hdvd (by omega)⟩
        have hcard : (RiemannZeta.iterDivCount 2 n : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
          have hc : n.divisors.card ≤ 2 * Nat.sqrt n :=
            (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
              have h1 : (Finset.Icc 1 (Nat.sqrt n)).card = Nat.sqrt n := by simp
              have h2 : ((Finset.Icc 1 (Nat.sqrt n)).image (fun d ↦ n / d)).card ≤ Nat.sqrt n :=
                Finset.card_image_le.trans (by simp)
              omega))
          rw [RiemannZeta.iterDivCount_two_eq_card_divisors]
          exact_mod_cast hc
        have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le, sq]
          exact_mod_cast Nat.sqrt_le n
        linarith
      have hpow_bd : ‖(n : ℂ) ^ (-ρ)‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn1) (by linarith)
      have hf_bd := norm_gaussianPerronWeight_tail_le hL hn1 hlog_ge
      have htele_step : Real.sqrt (n : ℝ) / (n : ℝ) ^ 2 ≤
          2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
        have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have hsq_n1 : Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) - 1 := by
          rw [Real.sq_sqrt hn1_pos.le, Nat.cast_sub hn1, Nat.cast_one]
        have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hsn1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
        have hsn_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
        have hdiff_id : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by nlinarith
        have hinv_diff : 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
            1 / ((Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [div_sub_div _ _ hsn1_pos.ne' hsn_pos.ne', one_mul, mul_one]
          rw [div_eq_div_iff (mul_pos hsn1_pos hsn_pos).ne' (by positivity)]
          calc (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
                ((Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
                  Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))
              = ((Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
                  (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) *
                  (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by ring
            _ = 1 * (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by rw [hdiff_id]
        rw [hinv_diff, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]
        have hsum_le : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          linarith
        have hden_le : (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
            Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * (n : ℝ) := by
          calc _ ≤ (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by gcongr
            _ = 2 * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) ^ 2) := by ring
            _ = 2 * Real.sqrt (n : ℝ) * (n : ℝ) := by rw [hsq_n]
        have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hn_pos.le]
      rw [norm_mul, norm_mul]
      calc ‖mollifierCoeff X n‖ * ‖(n : ℂ) ^ (-ρ)‖ * ‖gaussianPerronWeight L lam n‖
          ≤ (2 * Real.sqrt (n : ℝ)) * 1 *
              (Real.sqrt L * Real.exp (-2 * L) * (Real.exp (lam + 3) / (n : ℝ)) ^ 2) := by
            refine mul_le_mul (mul_le_mul ha_bd hpow_bd (norm_nonneg _) (by positivity))
              hf_bd (norm_nonneg _) (by positivity)
        _ = (2 * Real.sqrt L * Real.exp (-2 * L) * (Real.exp (lam + 3)) ^ 2) *
              (Real.sqrt (n : ℝ) / (n : ℝ) ^ 2) := by ring
        _ ≤ (2 * Real.sqrt L * Real.exp (-2 * L) * (Real.exp (lam + 3)) ^ 2) *
              (2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ))) := by gcongr
        _ = C_tail * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
            dsimp only [C_tail]; ring
    · simp
  have hsum_tele : Summable (fun n : ℕ ↦
      if Y₁_nat < n then
        C_tail * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) else 0) ∧
      (∑' n : ℕ, if Y₁_nat < n then
        C_tail * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) else 0) =
        C_tail * (1 / Real.sqrt (Y₁_nat : ℝ)) := by
    have hshift_sum : HasSum (fun k : ℕ ↦
        C_tail * (1 / Real.sqrt ((Y₁_nat + k : ℕ) : ℝ) -
          1 / Real.sqrt ((Y₁_nat + k + 1 : ℕ) : ℝ)))
        (C_tail * (1 / Real.sqrt (Y₁_nat : ℝ))) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
        refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ _)))]
      have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
          C_tail * (1 / Real.sqrt ((Y₁_nat + k : ℕ) : ℝ) -
            1 / Real.sqrt ((Y₁_nat + k + 1 : ℕ) : ℝ)) =
          C_tail * (1 / Real.sqrt (Y₁_nat : ℝ)) -
            C_tail * (1 / Real.sqrt ((Y₁_nat + N : ℕ) : ℝ)) := by
        intro N
        induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring_nf
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ ↦ C_tail * (1 / Real.sqrt ((Y₁_nat + N : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt ((Y₁_nat + N : ℕ) : ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
            ((tendsto_add_atTop_nat Y₁_nat).congr fun k ↦ Nat.add_comm k Y₁_nat))
        have hdiv0 : Tendsto (fun N : ℕ ↦ C_tail * ((1 : ℝ) / Real.sqrt ((Y₁_nat + N : ℕ) : ℝ)))
            atTop (𝓝 0) := by
          simpa using
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_top).const_mul C_tail
        exact hdiv0
      simpa using tendsto_const_nhds.sub h0
    have hcongr_k : ∀ k : ℕ,
        (if Y₁_nat < k + (Y₁_nat + 1) then
          C_tail * (1 / Real.sqrt ((k + (Y₁_nat + 1) - 1 : ℕ) : ℝ) -
            1 / Real.sqrt ((k + (Y₁_nat + 1) : ℕ) : ℝ)) else 0) =
        C_tail * (1 / Real.sqrt ((Y₁_nat + k : ℕ) : ℝ) -
          1 / Real.sqrt ((Y₁_nat + k + 1 : ℕ) : ℝ)) := by
      intro k
      have hgt : Y₁_nat < k + (Y₁_nat + 1) := by omega
      simp only [hgt, ↓reduceIte]
      have h1 : k + (Y₁_nat + 1) - 1 = Y₁_nat + k := by omega
      have h2 : k + (Y₁_nat + 1) = Y₁_nat + k + 1 := by omega
      rw [h1, h2]
    refine ⟨?_, ?_⟩
    · rw [← summable_nat_add_iff (Y₁_nat + 1)]
      exact hshift_sum.summable.congr fun k ↦ (hcongr_k k).symm
    · rw [← Summable.sum_add_tsum_nat_add (Y₁_nat + 1)]
      · have hzero : ∑ i ∈ Finset.range (Y₁_nat + 1),
            (if Y₁_nat < i then
              C_tail * (1 / Real.sqrt ((i - 1 : ℕ) : ℝ) - 1 / Real.sqrt (i : ℝ)) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [Finset.mem_range] at hi
            simp [show ¬ Y₁_nat < i by omega]
        rw [hzero, zero_add, ← hshift_sum.tsum_eq]
        exact tsum_congr hcongr_k
      · rw [← summable_nat_add_iff (Y₁_nat + 1)]
        exact hshift_sum.summable.congr fun k ↦ (hcongr_k k).symm
  have hsummable : Summable (fun n : ℕ ↦ if Y₁_nat < n then
      mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n else 0) :=
    Summable.of_norm_bounded hsum_tele.1 hterm_bd
  refine ⟨hsummable, (norm_tsum_le_tsum_norm hsummable.norm).trans ?_⟩
  refine ((hsummable.norm.tsum_le_tsum hterm_bd hsum_tele.1).trans_eq hsum_tele.2).trans ?_
  dsimp only [C_tail]
  have hratio_sq : (Real.exp (lam + 3)) ^ 2 / Real.sqrt (Y₁_nat : ℝ) ≤
      4 * Real.exp ((3 / 2 : ℝ) * (lam + 3)) := by
    have hY1_half : Real.exp ((lam + 3) / 2) ≤ 2 * Real.sqrt (Y₁_nat : ℝ) := by
      have hsq_le : Real.exp (lam + 3) ≤ 4 * (Y₁_nat : ℝ) := by linarith
      calc Real.exp ((lam + 3) / 2) = Real.sqrt (Real.exp (lam + 3)) := by
            rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
        _ ≤ Real.sqrt (4 * (Y₁_nat : ℝ)) := Real.sqrt_le_sqrt hsq_le
        _ = 2 * Real.sqrt (Y₁_nat : ℝ) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    have hexp_id : (Real.exp (lam + 3)) ^ 2 =
        Real.exp ((3 / 2 : ℝ) * (lam + 3)) * Real.exp ((lam + 3) / 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    calc (Real.exp (lam + 3)) ^ 2
        = Real.exp ((3 / 2 : ℝ) * (lam + 3)) * Real.exp ((lam + 3) / 2) := hexp_id
      _ ≤ Real.exp ((3 / 2 : ℝ) * (lam + 3)) * (2 * Real.sqrt (Y₁_nat : ℝ)) :=
          mul_le_mul_of_nonneg_left hY1_half (Real.exp_nonneg _)
      _ ≤ 4 * Real.exp ((3 / 2 : ℝ) * (lam + 3)) * Real.sqrt (Y₁_nat : ℝ) := by
          have : 0 ≤ Real.exp ((3 / 2 : ℝ) * (lam + 3)) * Real.sqrt (Y₁_nat : ℝ) := by positivity
          linarith
  have hexp_comb : Real.exp (-2 * L) * Real.exp ((3 / 2 : ℝ) * (lam + 3)) ≤
      Real.exp (9 / 2 : ℝ) * Real.exp (-L / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc 4 * Real.sqrt L * Real.exp (-2 * L) * (Real.exp (lam + 3)) ^ 2 *
        (1 / Real.sqrt (Y₁_nat : ℝ))
      = 4 * Real.sqrt L * Real.exp (-2 * L) *
          ((Real.exp (lam + 3)) ^ 2 / Real.sqrt (Y₁_nat : ℝ)) := by ring
    _ ≤ 4 * Real.sqrt L * Real.exp (-2 * L) *
          (4 * Real.exp ((3 / 2 : ℝ) * (lam + 3))) := by gcongr
    _ = 16 * Real.sqrt L * (Real.exp (-2 * L) * Real.exp ((3 / 2 : ℝ) * (lam + 3))) := by ring
    _ ≤ 16 * Real.sqrt L * (Real.exp (9 / 2 : ℝ) * Real.exp (-L / 2)) := by gcongr
    _ = 16 * Real.exp (9 / 2 : ℝ) * Real.sqrt L * Real.exp (-L / 2) := by ring

end Papers.arxiv_2310_04544

