module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.PseudofunctionsSobolev1D

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Singular Support of `(x + i0)^λ`

This module formalizes the singular-support characterization
`\mathrm{sing\,supp}((x + i0)^\lambda) = \{0\}` (`Section 4`,
Proposition `\ref{prop:NLW1D}`, lines 321–328) of Heiko Gimperlein and
Michael Oberguggenberger, *"Solutions to semilinear wave equations of very low regularity"*
(`arXiv:2302.13772`).

## Source correspondence

`main.tex`:
* Section 4 (`Proposition \ref{prop:NLW1D}`, lines 321–328):
  `singularSupport_xPlusI0Tempered`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section PseudofunctionsSingularSupport1D

/-- Integration by parts on `ℝ` for a test function `φ : 𝓓((⊤ : Opens ℝ), ℝ)` supported away
from `0` against a function `F : ℝ → ℂ` differentiable on `ℝ \ {0}`. -/
private theorem integral_lineDerivOp_mul_eq_neg_of_tsupport_subset_ne_zero
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ0 : tsupport φ ⊆ {x : ℝ | x ≠ 0})
    {F F' : ℝ → ℂ} (hF_cont : ContinuousOn F {x : ℝ | x ≠ 0})
    (hF'_cont : ContinuousOn F' {x : ℝ | x ≠ 0})
    (hF_deriv : ∀ x : ℝ, x ≠ 0 → HasDerivAt F (F' x) x) :
    (∫ x : ℝ, ((∂_{(1 : ℝ)} φ) x : ℂ) * F x) = -∫ x : ℝ, (φ x : ℂ) * F' x := by
  have h0_not : (0 : ℝ) ∈ (tsupport φ)ᶜ := fun hmem ↦ hφ0 hmem rfl
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.isOpen_iff.mp (isClosed_tsupport (f := (φ : ℝ → ℝ))).isOpen_compl 0 h0_not
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
  let B : ℝ := max (R + 1) (δ + 1)
  have hδB : δ < B := by dsimp [B]; linarith [le_max_right (R + 1) (δ + 1)]
  have hφ_near0 : ∀ x : ℝ, |x| ≤ δ / 2 → φ x = 0 := fun x hx ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      linarith
    exact hδ_ball hdist hmem
  have hφ_far : ∀ x : ℝ, B ≤ |x| → φ x = 0 := fun x hx ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hdist : dist x 0 ≤ R := hR hmem
    rw [Real.dist_eq, sub_zero] at hdist
    have hRB : R + 1 ≤ B := le_max_left (R + 1) (δ + 1)
    linarith
  have hdφ_near0 : ∀ x : ℝ, |x| < δ / 2 → (∂_{(1 : ℝ)} φ) x = 0 := fun x hx ↦ by
    have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.ball_mem_nhds x (show 0 < δ / 2 - |x| by linarith)] with y hy
      have hdist : |y - x| < δ / 2 - |x| := by simpa [Real.dist_eq] using hy
      have hy_le : |y| ≤ δ / 2 := by
        have htri : |y| ≤ |y - x| + |x| := by simpa [sub_add_cancel] using abs_add_le (y - x) x
        linarith
      exact hφ_near0 y hy_le
    rw [TestFunction.lineDerivOp_apply_eq_fderiv, hev.fderiv_eq]
    simp
  have hdφ_far : ∀ x : ℝ, B < |x| → (∂_{(1 : ℝ)} φ) x = 0 := fun x hx ↦ by
    have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.ball_mem_nhds x (show 0 < |x| - B by linarith)] with y hy
      have hdist : |y - x| < |x| - B := by simpa [Real.dist_eq] using hy
      have hy_ge : B ≤ |y| := by
        have htri : |x| ≤ |x - y| + |y| := by simpa [sub_add_cancel] using abs_add_le (x - y) y
        rw [abs_sub_comm] at htri
        linarith
      exact hφ_far y hy_ge
    rw [TestFunction.lineDerivOp_apply_eq_fderiv, hev.fderiv_eq]
    simp
  let G : ℝ → ℂ := fun x ↦ ((∂_{(1 : ℝ)} φ) x : ℂ) * F x + (φ x : ℂ) * F' x
  have hG_zero_outside : ∀ x : ℝ, x ∉ Set.Icc (-B) (-(δ / 2)) ∪ Set.Icc (δ / 2) B → G x = 0 := by
    intro x hx
    simp only [Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le] at hx
    rcases hx with ⟨h1 | h2, h3 | h4⟩
    · have hfar : B < |x| := by rw [abs_of_neg (by linarith)]; linarith
      dsimp [G]; rw [hφ_far x hfar.le, hdφ_far x hfar]; simp
    · linarith
    · have hnear : |x| < δ / 2 := abs_lt.mpr ⟨h2, h3⟩
      dsimp [G]; rw [hφ_near0 x hnear.le, hdφ_near0 x hnear]; simp
    · have hfar : B < |x| := by rw [abs_of_pos (by linarith)]; linarith
      dsimp [G]; rw [hφ_far x hfar.le, hdφ_far x hfar]; simp
  have hpos_int : (∫ x in (δ / 2)..B, G x) = 0 := by
    have hcont : ContinuousOn (fun x : ℝ ↦ (φ x : ℂ) * F x) (Set.Icc (δ / 2) B) := by
      refine (Complex.continuous_ofReal.comp φ.continuous).continuousOn.mul (hF_cont.mono ?_)
      intro x hx; exact ne_of_gt (by linarith [hx.1])
    have hderiv : ∀ x ∈ Set.Ioo (δ / 2) B,
        HasDerivAt (fun y : ℝ ↦ (φ y : ℂ) * F y) (G x) x := fun x hx ↦ by
      have hx0 : x ≠ 0 := ne_of_gt (by linarith [hx.1])
      have hφ_d : HasDerivAt (fun y : ℝ ↦ (φ y : ℂ)) ((∂_{(1 : ℝ)} φ) x : ℂ) x := by
        have h1 : HasDerivAt (φ : ℝ → ℝ) ((∂_{(1 : ℝ)} φ) x) x := by
          rw [TestFunction.lineDerivOp_apply_eq_fderiv]
          exact (φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasDerivAt
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1).congr_deriv (by simp)
      exact hφ_d.mul (hF_deriv x hx0)
    have hint : IntervalIntegrable G volume (δ / 2) B := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      have hsub : Set.Icc (δ / 2) B ⊆ {x : ℝ | x ≠ 0} := fun x hx ↦ ne_of_gt (by linarith [hx.1])
      exact ((Complex.continuous_ofReal.comp (∂_{(1 : ℝ)} φ).continuous).continuousOn.mul
        (hF_cont.mono hsub)).add
        ((Complex.continuous_ofReal.comp φ.continuous).continuousOn.mul (hF'_cont.mono hsub))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv hint,
      hφ_far B (by rw [abs_of_pos (by linarith)]),
      hφ_near0 (δ / 2) (by rw [abs_of_pos (by linarith)])]
    simp
  have hneg_int : (∫ x in (-B)..(-(δ / 2)), G x) = 0 := by
    have hcont : ContinuousOn (fun x : ℝ ↦ (φ x : ℂ) * F x) (Set.Icc (-B) (-(δ / 2))) := by
      refine (Complex.continuous_ofReal.comp φ.continuous).continuousOn.mul (hF_cont.mono ?_)
      intro x hx; exact ne_of_lt (by linarith [hx.2])
    have hderiv : ∀ x ∈ Set.Ioo (-B) (-(δ / 2)),
        HasDerivAt (fun y : ℝ ↦ (φ y : ℂ) * F y) (G x) x := fun x hx ↦ by
      have hx0 : x ≠ 0 := ne_of_lt (by linarith [hx.2])
      have hφ_d : HasDerivAt (fun y : ℝ ↦ (φ y : ℂ)) ((∂_{(1 : ℝ)} φ) x : ℂ) x := by
        have h1 : HasDerivAt (φ : ℝ → ℝ) ((∂_{(1 : ℝ)} φ) x) x := by
          rw [TestFunction.lineDerivOp_apply_eq_fderiv]
          exact (φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasDerivAt
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1).congr_deriv (by simp)
      exact hφ_d.mul (hF_deriv x hx0)
    have hint : IntervalIntegrable G volume (-B) (-(δ / 2)) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      have hsub : Set.Icc (-B) (-(δ / 2)) ⊆ {x : ℝ | x ≠ 0} :=
        fun x hx ↦ ne_of_lt (by linarith [hx.2])
      exact ((Complex.continuous_ofReal.comp (∂_{(1 : ℝ)} φ).continuous).continuousOn.mul
        (hF_cont.mono hsub)).add
        ((Complex.continuous_ofReal.comp φ.continuous).continuousOn.mul (hF'_cont.mono hsub))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv hint,
      hφ_near0 (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]),
      hφ_far (-B) (by rw [abs_neg, abs_of_pos (by linarith)])]
    simp
  have hsupp_G : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.union isCompact_Icc) fun x hx ↦ by
      by_contra hnot
      exact hx (hG_zero_outside x hnot)
  have hcont_G : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hev : G =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ_pos)] with y hy
        have hy_abs : |y| < δ / 2 := by simpa [Real.dist_eq] using hy
        dsimp [G]; rw [hφ_near0 y hy_abs.le, hdφ_near0 y hy_abs]; simp
      exact (continuousAt_const).congr hev.symm
    · exact (((Complex.continuous_ofReal.comp (∂_{(1 : ℝ)} φ).continuous).continuousAt.mul
        (hF_cont.continuousAt (isOpen_ne.mem_nhds hx0))).add
        ((Complex.continuous_ofReal.comp φ.continuous).continuousAt.mul
          (hF'_cont.continuousAt (isOpen_ne.mem_nhds hx0))))
  have hint_G : Integrable G volume := hcont_G.integrable_of_hasCompactSupport hsupp_G
  have hint1 : Integrable (fun x : ℝ ↦ ((∂_{(1 : ℝ)} φ) x : ℂ) * F x) volume := by
    have hsupp1 : HasCompactSupport (fun x : ℝ ↦ ((∂_{(1 : ℝ)} φ) x : ℂ) * F x) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.union isCompact_Icc)
        fun x hx ↦ by
          by_contra hnot
          have h0 : G x = 0 := hG_zero_outside x hnot
          have hφx : φ x = 0 := by
            simp only [Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le] at hnot
            rcases hnot with ⟨h1 | h2, h3 | h4⟩
            · exact hφ_far x (by rw [abs_of_neg (by linarith)]; linarith)
            · linarith
            · exact hφ_near0 x (abs_lt.mpr ⟨h2, h3⟩).le
            · exact hφ_far x (by rw [abs_of_pos (by linarith)]; linarith)
          simp only [G, hφx, Complex.ofReal_zero, zero_mul, add_zero] at h0
          exact hx h0
    have hcont1 : Continuous (fun x : ℝ ↦ ((∂_{(1 : ℝ)} φ) x : ℂ) * F x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        have hev : (fun y : ℝ ↦ ((∂_{(1 : ℝ)} φ) y : ℂ) * F y) =ᶠ[𝓝 (0 : ℝ)] 0 := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ_pos)] with y hy
          have hy_abs : |y| < δ / 2 := by simpa [Real.dist_eq] using hy
          simp [hdφ_near0 y hy_abs]
        exact continuousAt_const.congr hev.symm
      · exact (Complex.continuous_ofReal.comp (∂_{(1 : ℝ)} φ).continuous).continuousAt.mul
          (hF_cont.continuousAt (isOpen_ne.mem_nhds hx0))
    exact hcont1.integrable_of_hasCompactSupport hsupp1
  have hint2 : Integrable (fun x : ℝ ↦ (φ x : ℂ) * F' x) volume := by
    have h2 : (fun x : ℝ ↦ (φ x : ℂ) * F' x) = fun x : ℝ ↦ G x - ((∂_{(1 : ℝ)} φ) x : ℂ) * F x := by
      ext x; dsimp [G]; ring
    rw [h2]; exact hint_G.sub hint1
  have hG_tot : (∫ x : ℝ, G x) = 0 := by
    let S_neg : Set ℝ := Set.Icc (-B) (-(δ / 2))
    let S_pos : Set ℝ := Set.Icc (δ / 2) B
    have hdisj : Disjoint S_neg S_pos := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
    have h1 : (∫ x : ℝ, G x) = ∫ x : ℝ in S_neg ∪ S_pos, G x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero hG_zero_outside).symm
    rw [h1, setIntegral_union hdisj measurableSet_Icc hint_G.integrableOn hint_G.integrableOn,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith), hneg_int, hpos_int, add_zero]
  have hadd : (∫ x : ℝ, G x) =
      (∫ x : ℝ, ((∂_{(1 : ℝ)} φ) x : ℂ) * F x) + ∫ x : ℝ, (φ x : ℂ) * F' x :=
    integral_add hint1 hint2
  rw [hG_tot] at hadd
  exact eq_neg_of_add_eq_zero_left hadd.symm

/-- Smoothness of `xPlusI0Fun (lam : ℂ)` on `{x : ℝ | x ≠ 0}`. -/
theorem contDiffOn_xPlusI0Fun_ne_zero (lam : ℝ) :
    ContDiffOn ℝ ∞ (xPlusI0Fun (lam : ℂ)) {x : ℝ | x ≠ 0} := by
  intro x hx
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hev : xPlusI0Fun (lam : ℂ) =ᶠ[𝓝 x]
        fun y : ℝ ↦ Complex.exp (Complex.I * Real.pi * (lam : ℂ)) *
          ((((-y) ^ lam : ℝ) : ℂ)) := by
      filter_upwards [Iio_mem_nhds hneg] with y hy
      have hy_neg : y < 0 := hy
      have hny : 0 ≤ -y := by linarith
      rw [xPlusI0Fun_def, ite_eq_right (not_lt.mpr hy_neg.le), ite_eq_left hy_neg,
        Complex.ofReal_cpow hny lam]
    have hneg_cd : ContDiffAt ℝ ∞ (fun y : ℝ ↦ -y) x := contDiff_neg.contDiffAt
    have hcd : ContDiffAt ℝ ∞
        (fun y : ℝ ↦ Complex.exp (Complex.I * Real.pi * (lam : ℂ)) * ((((-y) ^ lam : ℝ) : ℂ))) x :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (hneg_cd.rpow_const_of_ne (neg_pos.mpr hneg).ne'))
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : xPlusI0Fun (lam : ℂ) =ᶠ[𝓝 x] fun y : ℝ ↦ (((y ^ lam : ℝ) : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      have hy_pos : 0 < y := hy
      rw [xPlusI0Fun_def, ite_eq_left hy_pos, Complex.ofReal_cpow hy_pos.le lam]
    have hid_cd : ContDiffAt ℝ ∞ (fun y : ℝ ↦ y) x := contDiff_id.contDiffAt
    have hcd : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (((y ^ lam : ℝ) : ℂ))) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x (hid_cd.rpow_const_of_ne hpos.ne')
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Derivative of `xPlusI0Fun (μ : ℂ)` on `x ≠ 0`. -/
private theorem hasDerivAt_xPlusI0Fun (μ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (xPlusI0Fun (μ : ℂ)) ((μ : ℂ) * xPlusI0Fun ((μ - 1 : ℝ) : ℂ) x) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hnx : 0 < -x := neg_pos.mpr hneg
    have hreal : HasDerivAt (fun y : ℝ ↦ (-y) ^ μ) ((μ * (-x) ^ (μ - 1)) * (-1)) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (hasDerivAt_neg x).rpow_const (p := μ) (Or.inl hnx.ne')
    have hc : HasDerivAt (fun y : ℝ ↦ ((((-y) ^ μ) : ℝ) : ℂ))
        ((((μ * (-x) ^ (μ - 1)) * (-1) : ℝ) : ℂ)) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal).congr_deriv (by simp)
    have hev : (fun y : ℝ ↦ Complex.exp (Complex.I * Real.pi * (μ : ℂ)) * ((((-y) ^ μ) : ℝ) : ℂ))
        =ᶠ[𝓝 x] xPlusI0Fun (μ : ℂ) := by
      filter_upwards [Iio_mem_nhds hneg] with y hy
      have hy_neg : y < 0 := hy
      have hny : 0 ≤ -y := by linarith
      rw [xPlusI0Fun_def, ite_eq_right (not_lt.mpr hy_neg.le), ite_eq_left hy_neg,
        Complex.ofReal_cpow hny μ]
    have hval : Complex.exp (Complex.I * Real.pi * (μ : ℂ)) *
        ((((μ * (-x) ^ (μ - 1)) * (-1) : ℝ) : ℂ)) =
        (μ : ℂ) * xPlusI0Fun ((μ - 1 : ℝ) : ℂ) x := by
      rw [xPlusI0Fun_def, ite_eq_right (not_lt.mpr hneg.le), ite_eq_left hneg]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one,
        Complex.ofReal_cpow hnx.le (μ - 1)]
      have hexp : Complex.exp (Complex.I * Real.pi * (μ : ℂ)) * (-1 : ℂ) =
          Complex.exp (Complex.I * Real.pi * ((μ - 1 : ℝ) : ℂ)) := by
        have h1 : Complex.exp (Complex.I * Real.pi * (μ : ℂ)) =
            Complex.exp (Complex.I * Real.pi * ((μ - 1 : ℝ) : ℂ)) *
              Complex.exp (Real.pi * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [h1, Complex.exp_pi_mul_I]; ring
      calc
        Complex.exp (Complex.I * Real.pi * (μ : ℂ)) *
            ((μ : ℂ) * ((-x : ℝ) : ℂ) ^ ((μ - 1 : ℝ) : ℂ) * (-1 : ℂ))
            = (μ : ℂ) * ((Complex.exp (Complex.I * Real.pi * (μ : ℂ)) * (-1 : ℂ)) *
                ((-x : ℝ) : ℂ) ^ ((μ - 1 : ℝ) : ℂ)) := by ring
        _ = (μ : ℂ) * (Complex.exp (Complex.I * Real.pi * ((μ - 1 : ℝ) : ℂ)) *
              ((-x : ℝ) : ℂ) ^ ((μ - 1 : ℝ) : ℂ)) := by rw [hexp]
    rw [← hval]
    exact (hc.const_mul _).congr_of_eventuallyEq hev.symm
  · have hreal : HasDerivAt (fun y : ℝ ↦ y ^ μ) (μ * x ^ (μ - 1)) x := by
      simpa using (hasDerivAt_id x).rpow_const (p := μ) (Or.inl hpos.ne')
    have hc : HasDerivAt (fun y : ℝ ↦ (((y ^ μ) : ℝ) : ℂ)) (((μ * x ^ (μ - 1) : ℝ) : ℂ)) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal).congr_deriv (by simp)
    have hev : (fun y : ℝ ↦ (((y ^ μ) : ℝ) : ℂ)) =ᶠ[𝓝 x] xPlusI0Fun (μ : ℂ) := by
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      have hy_pos : 0 < y := hy
      rw [xPlusI0Fun_def, ite_eq_left hy_pos, Complex.ofReal_cpow hy_pos.le μ]
    have hval : (((μ * x ^ (μ - 1) : ℝ) : ℂ)) = (μ : ℂ) * xPlusI0Fun ((μ - 1 : ℝ) : ℂ) x := by
      rw [xPlusI0Fun_def, ite_eq_left hpos, Complex.ofReal_mul, Complex.ofReal_cpow hpos.le (μ - 1)]
    rw [← hval]
    exact hc.congr_of_eventuallyEq hev.symm

/-- Derivative of `logXPlusI0Fun` on `x ≠ 0` equals `xPlusI0Fun (-1)`. -/
private theorem hasDerivAt_logXPlusI0Fun {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt logXPlusI0Fun (xPlusI0Fun ((-1 : ℝ) : ℂ) x) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hnx : 0 < -x := neg_pos.mpr hneg
    have hreal : HasDerivAt (fun y : ℝ ↦ Real.log (-y)) ((-x)⁻¹ * (-1)) x :=
      HasDerivAt.comp x (Real.hasDerivAt_log hnx.ne') (hasDerivAt_neg x)
    have hc : HasDerivAt (fun y : ℝ ↦ (Real.log (-y) : ℂ) + Complex.I * Real.pi)
        (((((-x)⁻¹ * (-1) : ℝ) : ℂ))) x :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal).add_const _).congr_deriv
        (by simp)
    have hev : (fun y : ℝ ↦ (Real.log (-y) : ℂ) + Complex.I * Real.pi) =ᶠ[𝓝 x] logXPlusI0Fun := by
      filter_upwards [Iio_mem_nhds hneg] with y hy
      have hy_neg : y < 0 := hy
      rw [logXPlusI0Fun_def, ite_eq_right (not_lt.mpr hy_neg.le), ite_eq_left hy_neg]
    have hval : ((((-x)⁻¹ * (-1) : ℝ) : ℂ)) = xPlusI0Fun ((-1 : ℝ) : ℂ) x := by
      rw [xPlusI0Fun_def, ite_eq_right (not_lt.mpr hneg.le), ite_eq_left hneg,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.cpow_neg_one]
      have hexp : Complex.exp (Complex.I * Real.pi * (-1 : ℂ)) = -1 := by
        have h1 : Complex.I * Real.pi * (-1 : ℂ) = -(Real.pi * Complex.I) := by ring
        rw [h1, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      rw [hexp, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_neg]
      norm_num
    rw [← hval]
    exact hc.congr_of_eventuallyEq hev.symm
  · have hreal : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hpos.ne'
    have hc : HasDerivAt (fun y : ℝ ↦ (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal).congr_deriv (by simp)
    have hev : (fun y : ℝ ↦ (Real.log y : ℂ)) =ᶠ[𝓝 x] logXPlusI0Fun := by
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      have hy_pos : 0 < y := hy
      rw [logXPlusI0Fun_def, ite_eq_left hy_pos]
    have hval : ((x⁻¹ : ℝ) : ℂ) = xPlusI0Fun ((-1 : ℝ) : ℂ) x := by
      rw [xPlusI0Fun_def, ite_eq_left hpos, Complex.ofReal_inv, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.cpow_neg_one]
    rw [← hval]
    exact hc.congr_of_eventuallyEq hev.symm

/-- On `{x : ℝ | x ≠ 0}`, `xPlusI0Tempered lam` pairs against any test function
`φ : 𝓓((⊤ : Opens ℝ), ℝ)` supported away from `0` via `∫ y, φ y • xPlusI0Fun lam y`. -/
theorem xPlusI0Tempered_eq_integral_of_tsupport_subset_ne_zero (lam : ℝ)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ0 : tsupport φ ⊆ {x : ℝ | x ≠ 0}) :
    (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) φ =
      ∫ y : ℝ, φ y • xPlusI0Fun (lam : ℂ) y := by
  suffices h : ∀ (k : ℕ) (μ : ℝ), -(k : ℝ) - 1 < μ →
      ∀ (ψ : 𝓓((⊤ : Opens ℝ), ℝ)), tsupport ψ ⊆ {x : ℝ | x ≠ 0} →
      (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered μ)) ψ =
        ∫ y : ℝ, ψ y • xPlusI0Fun (μ : ℂ) y by
    refine h (Nat.floor (-lam) + 1) lam ?_ φ hφ0
    push_cast
    have hlt : -lam < (Nat.floor (-lam) : ℝ) + 1 := Nat.lt_floor_add_one (-lam)
    linarith
  intro k
  induction k with
  | zero =>
    intro μ hμ ψ hψ0
    rw [TemperedDistribution.toDistribution_apply,
      xPlusI0Tempered_eq_of_neg_one_lt (by push_cast at hμ; linarith), temperedOfPolyLocInt_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [Complex.real_smul]
  | succ k ih =>
    intro μ hμ ψ hψ0
    by_cases hμ1 : μ = -1
    · subst hμ1
      rw [TemperedDistribution.toDistribution_apply, xPlusI0Tempered_neg_one,
        TemperedDistribution.lineDerivOp_apply_apply]
      have hlog_eq : xPlusI0LogTempered (-∂_{(1 : ℝ)} (toSchwartzComplex ψ)) =
          -∫ x : ℝ, ((∂_{(1 : ℝ)} ψ) x : ℂ) * logXPlusI0Fun x := by
        rw [xPlusI0LogTempered_def, temperedOfPolyLocInt_apply, ← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have hd : (∂_{(1 : ℝ)} (toSchwartzComplex ψ)) x = ((∂_{(1 : ℝ)} ψ) x : ℂ) := by
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, TestFunction.lineDerivOp_apply_eq_fderiv]
          have hcomp : (toSchwartzComplex ψ : ℝ → ℂ) =
              Complex.ofRealCLM ∘ (ψ : ℝ → ℝ) := by ext y; simp
          rw [hcomp, fderiv_comp x Complex.ofRealCLM.differentiableAt
            (ψ.contDiff.differentiable (by simp) x)]; simp
        dsimp only; rw [neg_apply, hd, neg_mul]
      rw [hlog_eq]
      have hlog_cont : ContinuousOn logXPlusI0Fun {x : ℝ | x ≠ 0} := fun x hx ↦
        (hasDerivAt_logXPlusI0Fun hx).continuousAt.continuousWithinAt
      have hderiv_cont : ContinuousOn (xPlusI0Fun ((-1 : ℝ) : ℂ)) {x : ℝ | x ≠ 0} :=
        (contDiffOn_xPlusI0Fun_ne_zero (-1)).continuousOn
      rw [integral_lineDerivOp_mul_eq_neg_of_tsupport_subset_ne_zero ψ hψ0 hlog_cont hderiv_cont
        (fun x hx ↦ hasDerivAt_logXPlusI0Fun hx), neg_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [Complex.real_smul]
    · have hμ_add_ne : μ + 1 ≠ 0 := by intro h0; apply hμ1; linarith
      have hμC_ne : ((μ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_add_ne
      have hμC_ne' : (μ : ℂ) + 1 ≠ 0 := by exact_mod_cast hμC_ne
      have hstep : xPlusI0Tempered μ =
          (((μ + 1 : ℝ) : ℂ)⁻¹) • ∂_{(1 : ℝ)} (xPlusI0Tempered (μ + 1)) := by
        rw [lineDerivOp_xPlusI0Tempered hμ_add_ne, add_sub_cancel_right, smul_smul,
          inv_mul_cancel₀ hμC_ne, one_smul]
      rw [hstep, map_smul, smul_apply, smul_eq_mul,
        TemperedDistribution.toDistribution_apply,
        TemperedDistribution.lineDerivOp_apply_apply]
      let dψ : 𝓓((⊤ : Opens ℝ), ℝ) := ∂_{(1 : ℝ)} ψ
      have hdψ0 : tsupport dψ ⊆ {x : ℝ | x ≠ 0} :=
        (TestFunction.tsupport_lineDerivOp_subset ψ (1 : ℝ)).trans hψ0
      have hpair : (xPlusI0Tempered (μ + 1)) (-∂_{(1 : ℝ)} (toSchwartzComplex ψ)) =
          -∫ x : ℝ, ((∂_{(1 : ℝ)} ψ) x : ℂ) * xPlusI0Fun ((μ + 1 : ℝ) : ℂ) x := by
        have h1 : (xPlusI0Tempered (μ + 1)) (-(toSchwartzComplex dψ)) =
            -(TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered (μ + 1))) dψ := by
          rw [map_neg, TemperedDistribution.toDistribution_apply]
        have hd_eq' : -∂_{(1 : ℝ)} (toSchwartzComplex ψ) =
            -(toSchwartzComplex dψ) := by
          ext y
          rw [neg_apply, neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
            toSchwartzComplex_apply, TestFunction.lineDerivOp_apply_eq_fderiv]
          have hcomp : (toSchwartzComplex ψ : ℝ → ℂ) =
              Complex.ofRealCLM ∘ (ψ : ℝ → ℝ) := by ext z; simp
          rw [hcomp, fderiv_comp y Complex.ofRealCLM.differentiableAt
            (ψ.contDiff.differentiable (by simp) y)]; simp
        rw [hd_eq', h1, ih (μ + 1) (by push_cast at hμ ⊢; linarith) dψ hdψ0]
        refine congrArg (-·) (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
        simp [dψ, Complex.real_smul]
      rw [hpair, integral_lineDerivOp_mul_eq_neg_of_tsupport_subset_ne_zero ψ hψ0
        (contDiffOn_xPlusI0Fun_ne_zero (μ + 1)).continuousOn
        ((contDiffOn_xPlusI0Fun_ne_zero μ).continuousOn.const_mul _)
        (fun x hx ↦ by simpa using hasDerivAt_xPlusI0Fun (μ + 1) hx), neg_neg,
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Complex.real_smul]; push_cast
      field_simp [hμC_ne']

/-- **Singular support of `(x + i0)^λ`** (`Section 4`, Proposition `\ref{prop:NLW1D}`, line 325):
For every `λ < 0`, `\mathrm{sing\,supp}((x + i0)^λ) = \{0\}`. -/
theorem singularSupport_xPlusI0Tempered {lam : ℝ} (hlam : lam < 0) :
    Distribution.singularSupport
      (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) = {0} := by
  ext x₀
  simp only [Distribution.mem_singularSupport_iff, Opens.mem_top, true_and, Set.mem_singleton_iff]
  constructor
  · intro hnot_smooth; by_contra hx₀; apply hnot_smooth
    refine ⟨{x : ℝ | x ≠ 0}, isOpen_ne, hx₀,
      xPlusI0Fun (lam : ℂ), contDiffOn_xPlusI0Fun_ne_zero lam, fun φ hφ0 ↦ ?_⟩
    exact xPlusI0Tempered_eq_integral_of_tsupport_subset_ne_zero lam φ hφ0
  · rintro rfl hsmooth
    obtain ⟨U, hUo, h0U, f, hf_smooth, hrep⟩ := hsmooth
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
    have hsub_ball : Metric.closedBall (0 : ℝ) (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hr_ball
    obtain ⟨ψ_fun, hψ_smooth, _, hψ_eq1, hψ_supp, hψ_U⟩ :=
      (isCompact_closedBall (0 : ℝ) (r / 2)).exists_contDiff_cutoff hUo hsub_ball
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨ψ_fun, hψ_smooth, hψ_supp, fun _ _ ↦ trivial⟩
    have hψ0 : ψ 0 = 1 := Set.mem_singleton_iff.mp
      (Set.mem_preimage.mp (interior_subset (hψ_eq1 (Metric.mem_closedBall_self (by positivity)))))
    let χ : 𝓢(ℝ, ℂ) := toSchwartzComplex ψ
    have hχ0 : χ 0 = 1 := by simp [χ, hψ0]
    let g_fun : ℝ → ℂ := fun x : ℝ ↦ (ψ_fun x : ℂ) * f x
    have hg_smooth : ContDiff ℝ ∞ g_fun := by
      have hprod : ContDiffOn ℝ ∞ g_fun U :=
        (Complex.ofRealCLM.contDiff.comp hψ_smooth).contDiffOn.mul hf_smooth
      refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
      by_cases hxU : x ∈ U
      · exact hprod.contDiffAt (hUo.mem_nhds hxU)
      · have hx_not : x ∉ tsupport ψ_fun := fun hm ↦ hxU (hψ_U hm)
        have hev : g_fun =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : ℂ)) := by
          filter_upwards [(isClosed_tsupport (f := ψ_fun)).isOpen_compl.mem_nhds hx_not] with y hy
          have hnot_y : y ∉ tsupport ψ_fun := hy
          simp [g_fun, image_eq_zero_of_notMem_tsupport hnot_y]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hg_supp : HasCompactSupport g_fun :=
      HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun x hx ↦ by
        by_contra hnot; exact hx (by simp [g_fun, image_eq_zero_of_notMem_tsupport hnot])
    let g_sch : 𝓢(ℝ, ℂ) := hg_supp.toSchwartzMap hg_smooth
    have heq_sch : TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ χ x) (xPlusI0Tempered lam) =
        (g_sch : 𝓢'(ℝ, ℂ)) := by
      ext η
      rw [TemperedDistribution.smulLeftCLM_apply_apply]
      have hφc_supp : HasCompactSupport (fun x : ℝ ↦ (ψ_fun x : ℂ) * η x) :=
        HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun x hx ↦ by
          by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
      let φ_c : 𝓓((⊤ : Opens ℝ), ℂ) :=
        ⟨fun x : ℝ ↦ (ψ_fun x : ℂ) * η x,
          (Complex.ofRealCLM.contDiff.comp hψ_smooth).mul (η.smooth ⊤), hφc_supp, fun _ _ ↦ trivial⟩
      have hφ_c_U : tsupport φ_c ⊆ U :=
        (tsupport_mul_subset_left (f := fun x : ℝ ↦ (ψ_fun x : ℂ)) (g := η)).trans
          ((tsupport_comp_subset (g := Complex.ofRealCLM)
            Complex.ofRealCLM.map_zero ψ_fun).trans hψ_U)
      let φ_re : 𝓓((⊤ : Opens ℝ), ℝ) :=
        ⟨fun x : ℝ ↦ (φ_c x).re, Complex.reCLM.contDiff.comp φ_c.contDiff,
          φ_c.hasCompactSupport.comp_left Complex.reCLM.map_zero, fun _ _ ↦ trivial⟩
      let φ_im : 𝓓((⊤ : Opens ℝ), ℝ) :=
        ⟨fun x : ℝ ↦ (φ_c x).im, Complex.imCLM.contDiff.comp φ_c.contDiff,
          φ_c.hasCompactSupport.comp_left Complex.imCLM.map_zero, fun _ _ ↦ trivial⟩
      have hφ_re_U : tsupport φ_re ⊆ U :=
        (tsupport_comp_subset (g := Complex.reCLM) Complex.reCLM.map_zero φ_c).trans hφ_c_U
      have hφ_im_U : tsupport φ_im ⊆ U :=
        (tsupport_comp_subset (g := Complex.imCLM) Complex.imCLM.map_zero φ_c).trans hφ_c_U
      have hpair1 : (xPlusI0Tempered lam) (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ χ x) η) =
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) φ_re +
            Complex.I *
              (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) φ_im := by
        rw [TemperedDistribution.toDistribution_apply,
          TemperedDistribution.toDistribution_apply]
        have hre_eq :
            toSchwartzComplex φ_re + Complex.I • toSchwartzComplex φ_im =
              SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ χ x) η := by
          ext x
          rw [add_apply, smul_apply, smul_eq_mul, toSchwartzComplex_apply, toSchwartzComplex_apply,
            SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth]
          change (((ψ_fun x : ℂ) * η x).re : ℂ) +
              Complex.I * (((ψ_fun x : ℂ) * η x).im : ℂ) = χ x * η x
          rw [mul_comm Complex.I, show χ x = (ψ_fun x : ℂ) by simp [χ, ψ]; rfl]
          exact Complex.re_add_im ((ψ_fun x : ℂ) * η x)
        rw [← hre_eq, map_add, map_smul, smul_eq_mul]
      have hint_re : Integrable (fun x : ℝ ↦ φ_re x • f x) volume :=
        TestFunction.integrable_smul (Ω := ⟨U, hUo⟩)
          ⟨φ_re, φ_re.contDiff, φ_re.hasCompactSupport, hφ_re_U⟩
          (hf_smooth.continuousOn.locallyIntegrableOn hUo.measurableSet)
      have hint_im : Integrable (fun x : ℝ ↦ φ_im x • f x) volume :=
        TestFunction.integrable_smul (Ω := ⟨U, hUo⟩)
          ⟨φ_im, φ_im.contDiff, φ_im.hasCompactSupport, hφ_im_U⟩
          (hf_smooth.continuousOn.locallyIntegrableOn hUo.measurableSet)
      rw [hpair1, hrep φ_re hφ_re_U, hrep φ_im hφ_im_U, ← integral_const_mul,
        ← integral_add hint_re (hint_im.const_mul Complex.I)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [φ_re, φ_im, φ_c, g_sch, g_fun, Complex.real_smul]
      have hmul : (ψ_fun x : ℂ) * η x =
          (((ψ_fun x : ℂ) * η x).re : ℂ) + Complex.I * (((ψ_fun x : ℂ) * η x).im : ℂ) := by
        simpa [mul_comm] using (Complex.re_add_im ((ψ_fun x : ℂ) * η x)).symm
      calc
        (((ψ_fun x : ℂ) * η x).re : ℂ) * f x + Complex.I * ((((ψ_fun x : ℂ) * η x).im : ℂ) * f x)
            = ((((ψ_fun x : ℂ) * η x).re : ℂ) +
                Complex.I * (((ψ_fun x : ℂ) * η x).im : ℂ)) * f x := by ring
        _ = ((ψ_fun x : ℂ) * η x) * f x := by rw [← hmul]
        _ = η x * ((ψ_fun x : ℂ) * f x) := by ring
    have hmem : (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ χ x)
        (xPlusI0Tempered lam)).MemSobolev (lam + 1) 2 := by rw [heq_sch]; exact g_sch.memSobolev
    exact not_memSobolev_smul_xPlusI0Tempered_of_ge hlam (by linarith) hχ0 hmem
end PseudofunctionsSingularSupport1D
end Papers.arxiv_2302_13772
