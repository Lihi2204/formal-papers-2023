module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Pagnini and Claudio Runfola,
   "Mellin definition of the fractional Laplacian", arXiv:2305.04251v2 (main.tex, 2023-05-07),
   https://arxiv.org/abs/2305.04251v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
public import PaperLib.Analysis.MellinTransform.Differential
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Papers.arxiv_2305_04251.FractionalLaplacianMellin

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Riesz Fractional Derivative (`\ref{Cor1}`) and Relations with Caputo / Riemann--Liouville

This module formalizes the one-dimensional Riesz space-fractional derivative `\mathcal{D}_x^\alpha`
(`\eqref{RieszD}`), its equivalence with the 1D fractional Laplacian, and **Corollary `\ref{Cor1}`**
(`\eqref{eq:corollary}`) from Gianni Pagnini and Claudio Runfola, *Mellin definition of the
fractional Laplacian* (`arXiv:2305.04251`, `main.tex`, Sections 1, 2, 3.1, and Appendix).

## Main declarations

- `Papers.«arxiv-2305.04251».rieszDeriv` and `Papers.«arxiv-2305.04251».rieszDeriv_def`:
  one-dimensional Riesz fractional derivative `\mathcal{D}_x^\alpha` (`\eqref{RieszD}`).
- `Papers.«arxiv-2305.04251».rieszDeriv_eq_fractionalLaplacian_one`: equivalence
  `\mathcal{D}_x^\alpha f(x) = \mathcal{L}_\alpha f(x)` in dimension `n = 1` for `0 < α < 2`.
- `Papers.«arxiv-2305.04251».mellin_rieszDeriv_eq`: **Corollary `\ref{Cor1}`**
  (`\eqref{eq:corollary}`) for symmetric Schwartz functions on `0 < s.re < 1` (`s ≠ α, α - 1`),
  and `Papers.«arxiv-2305.04251».mellin_rieszDeriv_removable_pole_witness` at `s = α - 1`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2305_04251

/-! ### 1D Riesz fractional derivative (`\eqref{RieszD}`) and equivalence with
  `\mathcal{L}_\alpha` -/

section RieszDefinition

/-- One-dimensional Riesz space-fractional derivative `\mathcal{D}_x^\alpha` of order `α`
(`\eqref{RieszD}`):
`\mathcal{D}_x^\alpha f(x) = \frac{\Gamma(1 + \alpha)}{\pi} \sin\frac{\pi\alpha}{2}
  \int_0^\infty \frac{f(x + z) - 2 f(x) + f(x - z)}{z^{1 + \alpha}} \, dz`. -/
noncomputable def rieszDeriv (α : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Real.Gamma (1 + α) / Real.pi * Real.sin (Real.pi * α / 2) : ℝ) : ℂ) *
    ∫ z in Ioi (0 : ℝ), (f (x + z) - 2 * f x + f (x - z)) / ((z ^ (1 + α) : ℝ) : ℂ)

/-- Definitional formula for `rieszDeriv`. -/
theorem rieszDeriv_def (α : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    rieszDeriv α f x =
      ((Real.Gamma (1 + α) / Real.pi * Real.sin (Real.pi * α / 2) : ℝ) : ℂ) *
        ∫ z in Ioi (0 : ℝ), (f (x + z) - 2 * f x + f (x - z)) / ((z ^ (1 + α) : ℝ) : ℂ) := by
  unfold rieszDeriv
  rfl

private lemma norm_euclideanSpace_single_zero (z : ℝ) :
    ‖EuclideanSpace.single (0 : Fin 1) z‖ = |z| := by
  simp

private lemma riesz_gamma_const_identity {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (-1 / Real.Gamma (-α / 2)) *
        ((2 : ℝ) ^ α * Real.Gamma ((α + 1) / 2) / Real.sqrt Real.pi) =
      Real.Gamma (1 + α) / Real.pi * Real.sin (Real.pi * α / 2) := by
  have hdup_c := Complex.Gamma_mul_Gamma_add_half (((α + 1) / 2 : ℝ) : ℂ)
  have hdup_arg : (2 : ℂ) * (((α + 1) / 2 : ℝ) : ℂ) = ((1 + α : ℝ) : ℂ) := by
    push_cast; ring
  have hdup_half : (((α + 1) / 2 : ℝ) : ℂ) + 1 / 2 = ((α / 2 + 1 : ℝ) : ℂ) := by
    push_cast; ring
  have hdup_pow : (2 : ℂ) ^ (1 - (2 : ℂ) * (((α + 1) / 2 : ℝ) : ℂ)) =
      (((2 : ℝ) ^ (-α) : ℝ) : ℂ) := by
    rw [hdup_arg, show (1 : ℂ) - ((1 + α : ℝ) : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow zero_le_two]
    norm_num
  rw [hdup_pow, hdup_arg, hdup_half] at hdup_c
  simp only [Complex.Gamma_ofReal] at hdup_c
  have hdup_r : Real.Gamma ((α + 1) / 2) * Real.Gamma (α / 2 + 1) =
      Real.Gamma (1 + α) * (2 : ℝ) ^ (-α) * Real.sqrt Real.pi := by
    exact_mod_cast hdup_c
  have hrefl_c := Complex.Gamma_mul_Gamma_one_sub ((-α / 2 : ℝ) : ℂ)
  have hrefl_arg : 1 - ((-α / 2 : ℝ) : ℂ) = ((α / 2 + 1 : ℝ) : ℂ) := by
    push_cast; ring
  have hrefl_sin : Complex.sin ((Real.pi : ℂ) * ((-α / 2 : ℝ) : ℂ)) =
      ((-Real.sin (Real.pi * α / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    congr 1
    rw [show Real.pi * (-α / 2) = -(Real.pi * α / 2) by ring, Real.sin_neg]
  rw [hrefl_arg, hrefl_sin] at hrefl_c
  simp only [Complex.Gamma_ofReal] at hrefl_c
  have hrefl_r : Real.Gamma (-α / 2) * Real.Gamma (α / 2 + 1) =
      Real.pi / (-Real.sin (Real.pi * α / 2)) := by
    exact_mod_cast hrefl_c
  have hsin_ne : Real.sin (Real.pi * α / 2) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
    · positivity
    · have : Real.pi * α < Real.pi * 2 := mul_lt_mul_of_pos_left hα2 Real.pi_pos
      linarith
  have hG_neg_ne : Real.Gamma (-α / 2) ≠ 0 := by
    intro h0
    have hc : Complex.Gamma ((-α / 2 : ℝ) : ℂ) = 0 := by
      rw [Complex.Gamma_ofReal, h0, Complex.ofReal_zero]
    refine Complex.Gamma_ne_zero (fun m hm ↦ ?_) hc
    have hre := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    rcases eq_or_ne m 0 with rfl | hm0
    · simp at hre; linarith
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
      linarith
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2_pow : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1 := by
    rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
  have hG1a_eq : Real.Gamma (1 + α) =
      Real.Gamma ((α + 1) / 2) * Real.Gamma (α / 2 + 1) * (2 : ℝ) ^ α / Real.sqrt Real.pi := by
    rw [hdup_r]
    have hassoc : Real.Gamma (1 + α) * (2 : ℝ) ^ (-α) * Real.sqrt Real.pi * (2 : ℝ) ^ α /
        Real.sqrt Real.pi =
        Real.Gamma (1 + α) * ((2 : ℝ) ^ (-α) * (2 : ℝ) ^ α) *
          (Real.sqrt Real.pi / Real.sqrt Real.pi) := by ring
    rw [hassoc, h2_pow, div_self hsqrt_ne, mul_one, mul_one]
  have hG_alpha2_eq : Real.Gamma (α / 2 + 1) =
      Real.pi / (-Real.sin (Real.pi * α / 2) * Real.Gamma (-α / 2)) := by
    rw [← div_div, ← hrefl_r, mul_comm (Real.Gamma (-α / 2)), mul_div_cancel_right₀ _ hG_neg_ne]
  rw [hG1a_eq, hG_alpha2_eq]
  field_simp [hsin_ne, hG_neg_ne, hsqrt_ne, hpi_ne]
  have hsin_comm : Real.sin (α * Real.pi / 2) ≠ 0 := by rwa [mul_comm]
  rw [mul_comm (Real.Gamma _), div_mul_cancel_left₀ hsin_comm]
  congr 1
  exact one_div _

private lemma heatKernel_eq {n : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.heatKernel t y =
      (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]

private lemma integral_heatKernel_one_mul_rpow_Ioi {α : ℝ} (hα0 : 0 < α) {z : ℝ} (hz : 0 < z) :
    (∫ t in Ioi (0 : ℝ),
        TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) * t ^ (-α / 2 - 1)) =
      ((2 : ℝ) ^ α * Real.Gamma ((α + 1) / 2) / Real.sqrt Real.pi) * z ^ (-(1 + α)) := by
  have hz_sq_pos : 0 < z ^ 2 / 4 := by positivity
  have hrew : (∫ t in Ioi (0 : ℝ),
        TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) * t ^ (-α / 2 - 1)) =
      ∫ t in Ioi (0 : ℝ), (4 * Real.pi) ^ (-(1 : ℝ) / 2) *
        (t ^ (-((α + 1) / 2 + 1)) * Real.exp (-((z ^ 2 / 4) / t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [heatKernel_eq, norm_euclideanSpace_single_zero, abs_of_pos hz]
    have h4pi_split : (4 * Real.pi * t) ^ (-((1 : ℕ) : ℝ) / 2) =
        (4 * Real.pi) ^ (-(1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2) := by
      rw [Nat.cast_one, Real.mul_rpow (by positivity) ht.le]
    rw [h4pi_split]
    have ht_comb : t ^ (-(1 : ℝ) / 2) * t ^ (-α / 2 - 1) = t ^ (-((α + 1) / 2 + 1)) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    have hexp_eq : -z ^ 2 / (4 * t) = -((z ^ 2 / 4) / t) := by ring
    rw [hexp_eq]
    calc (4 * Real.pi) ^ (-(1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2) *
            Real.exp (-((z ^ 2 / 4) / t)) * t ^ (-α / 2 - 1)
        = (4 * Real.pi) ^ (-(1 : ℝ) / 2) *
            ((t ^ (-(1 : ℝ) / 2) * t ^ (-α / 2 - 1)) * Real.exp (-((z ^ 2 / 4) / t))) := by ring
      _ = _ := by rw [ht_comb]
  rw [hrew, integral_const_mul,
    TauCeti.integral_rpow_mul_exp_neg_div_Ioi (by linarith : 0 < (α + 1) / 2) hz_sq_pos]
  have h4pi : (4 * Real.pi) ^ (-(1 : ℝ) / 2) = 1 / (2 * Real.sqrt Real.pi) := by
    rw [Real.mul_rpow (by norm_num) Real.pi_pos.le,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg Real.pi_pos.le,
      ← Real.sqrt_eq_rpow]
    ring
  have hz_pow : (1 / (z ^ 2 / 4)) ^ ((α + 1) / 2) = (2 : ℝ) ^ (α + 1) * z ^ (-(1 + α)) := by
    have hdiv : 1 / (z ^ 2 / 4) = (2 : ℝ) ^ (2 : ℝ) * z ^ (-2 : ℝ) := by
      have h2_sq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [h2_sq, Real.rpow_neg hz.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      field_simp
    rw [hdiv, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hz.le _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hz.le]
    congr 2 <;> ring
  rw [h4pi, hz_pow, show α + 1 = α + (1 : ℝ) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
  ring

private lemma norm_second_diff_schwartz_le {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {x y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ closedBall x 1, ‖iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ ≤ M) :
    ‖f (x + y) + f (x - y) - 2 * f x‖ ≤ 2 * M * ‖y‖ ^ 2 := by
  let g : ℝ → ℂ := fun s ↦ f (x + s • y) + f (x - s • y) - 2 * f x
  let g' : ℝ → ℂ := fun s ↦
    (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) (x + s • y) -
      fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) (x - s • y)) y
  have hf_sm : ContDiff ℝ (⊤ : ℕ∞) (f : EuclideanSpace ℝ (Fin n) → ℂ) := f.smooth ⊤
  have hf_diff : Differentiable ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) :=
    hf_sm.differentiable (by simp)
  have hfd_diff : Differentiable ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) :=
    (hf_sm.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp)
  have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ x + u • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add x
    have h2 : HasDerivAt (fun u : ℝ ↦ x - u • y) (-y) s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_sub x
    have hf1 : HasDerivAt (fun u : ℝ ↦ f (x + u • y))
        (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) (x + s • y) y) s :=
      (hf_diff (x + s • y)).hasFDerivAt.comp_hasDerivAt s h1
    have hf2 : HasDerivAt (fun u : ℝ ↦ f (x - u • y))
        (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) (x - s • y) (-y)) s :=
      (hf_diff (x - s • y)).hasFDerivAt.comp_hasDerivAt s h2
    refine ((hf1.add hf2).sub_const (2 * f x)).congr_deriv ?_
    simp [g', map_neg, sub_eq_add_neg]
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖g' s‖ ≤ 2 * M * ‖y‖ ^ 2 := by
    intro s hs
    have hconv : Convex ℝ (closedBall x 1) := convex_closedBall x 1
    have hmem1 : x + s • y ∈ closedBall x 1 := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      nlinarith [hs.1, hs.2, norm_nonneg y]
    have hmem2 : x - s • y ∈ closedBall x 1 := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hs.1]
      nlinarith [hs.1, hs.2, norm_nonneg y]
    have hfd_bound : ∀ z ∈ closedBall x 1,
        ‖fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z‖ ≤ M := by
      intro z hz
      let e₁ := (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℂ).symm
      have heq1 : iteratedFDeriv ℝ 1 (f : EuclideanSpace ℝ (Fin n) → ℂ) =
          e₁.toContinuousLinearMap ∘ fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
        ext w m
        simp [e₁, iteratedFDeriv_one_apply]
      have h1 : fderiv ℝ (iteratedFDeriv ℝ 1 (f : EuclideanSpace ℝ (Fin n) → ℂ)) z =
          e₁.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z) := by
        rw [heq1]
        exact (e₁.toContinuousLinearMap.hasFDerivAt.comp z (hfd_diff z).hasFDerivAt).fderiv
      have hnorm1 : ‖fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z‖ ≤
          ‖fderiv ℝ (iteratedFDeriv ℝ 1 (f : EuclideanSpace ℝ (Fin n) → ℂ)) z‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
        have hv : ‖e₁ ((fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z) v)‖ =
            ‖(fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z) v‖ := e₁.norm_map _
        have hcomp_v : (e₁.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z)) v =
            e₁ ((fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z) v) := rfl
        rw [← hv, ← hcomp_v, ← h1]
        exact ContinuousLinearMap.le_opNorm _ v
      have h2 : ‖fderiv ℝ (iteratedFDeriv ℝ 1 (f : EuclideanSpace ℝ (Fin n) → ℂ)) z‖ =
          ‖iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ := by
        rw [show (2 : ℕ) = 1 + 1 from rfl,
          iteratedFDeriv_succ_eq_comp_left (f := (f : EuclideanSpace ℝ (Fin n) → ℂ)) (n := 1)]
        simp
      exact hnorm1.trans (h2.trans_le (hM z hz))
    have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hfd_diff z).hasFDerivAt.hasFDerivWithinAt) hfd_bound hmem2 hmem1
    have hdiff_pt : (x + s • y) - (x - s • y) = (2 * s) • y := by module
    rw [hdiff_pt, norm_smul, Real.norm_of_nonneg (by linarith [hs.1])] at hmvt
    calc ‖g' s‖
        ≤ ‖fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) (x + s • y) -
            fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) (x - s • y)‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * (2 * s * ‖y‖)) * ‖y‖ := by gcongr
      _ = (2 * M * ‖y‖ ^ 2) * s := by ring
      _ ≤ (2 * M * ‖y‖ ^ 2) * 1 := by gcongr; exact hs.2
      _ = 2 * M * ‖y‖ ^ 2 := mul_one _
  have hmvt1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbound (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g, two_mul]
  have hg1 : g 1 = f (x + y) + f (x - y) - 2 * f x := by simp [g]
  simpa [hg1, hg0] using hmvt1

private lemma heatPropagator_sub_self_eq_second_diff {n : ℕ} {t : ℝ} (ht : 0 < t)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    heatPropagator t f x - f x =
      (1 / 2 : ℂ) * ∫ y : EuclideanSpace ℝ (Fin n),
        (TauCeti.heatKernel t y : ℂ) * (f (x + y) + f (x - y) - 2 * f x) := by
  have hconv := heatPropagator_eq_conv ht f x
  have hsym_int : (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f (x - y)) =
      ∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f (x + y) := by
    rw [← integral_neg_eq_self]
    congr 1 with y
    simp [heatKernel_eq, sub_neg_eq_add]
  have hhk_c : (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ)) = 1 := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm
      (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) ht)
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hcomm, TauCeti.integral_heatKernel ht, Complex.ofReal_one]
  have hconst_int : (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f x) = f x := by
    rw [integral_mul_const, hhk_c, one_mul]
  have hint_sub : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * f (x - y)) := by
    obtain ⟨B, _, hB⟩ := f.decay 0 0
    have hmeas : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * f (x - y)) volume := by
      have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) := by
        simp only [heatKernel_eq]; fun_prop
      exact (hc1.mul (f.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    refine ((TauCeti.integrable_heatKernel ht).mul_const B).mono' hmeas
      (Eventually.of_forall fun y ↦ ?_)
    have hb := hB (x - y)
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hb
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht y).le]
    exact mul_le_mul_of_nonneg_left hb (TauCeti.heatKernel_pos ht y).le
  have hint_add : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * f (x + y)) := by
    have hcomp := hint_sub.comp_neg
    refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
    simp [heatKernel_eq, sub_neg_eq_add]
  have hint_const : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * f x) := by
    have hmeas : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * f x) volume := by
      have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) := by
        simp only [heatKernel_eq]; fun_prop
      exact (hc1.mul continuous_const).aestronglyMeasurable
    refine ((TauCeti.integrable_heatKernel ht).mul_const ‖f x‖).mono' hmeas
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht y).le]
  have hint_2const : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * (2 * f x)) := by
    refine (hint_const.const_mul (2 : ℂ)).congr (Eventually.of_forall fun y ↦ ?_)
    ring
  have hsplit : (∫ y : EuclideanSpace ℝ (Fin n),
        (TauCeti.heatKernel t y : ℂ) * (f (x + y) + f (x - y) - 2 * f x)) =
      (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f (x + y)) +
        (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f (x - y)) -
        (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * (2 * f x)) := by
    have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (TauCeti.heatKernel t y : ℂ) * (f (x + y) + f (x - y) - 2 * f x)) =
        fun y ↦
          ((TauCeti.heatKernel t y : ℂ) * f (x + y) + (TauCeti.heatKernel t y : ℂ) * f (x - y)) -
          (TauCeti.heatKernel t y : ℂ) * (2 * f x) := by
      ext y; ring
    have hint_sum : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.heatKernel t y : ℂ) * f (x + y) + (TauCeti.heatKernel t y : ℂ) * f (x - y)) :=
      hint_add.add hint_sub
    rw [hrew, integral_sub hint_sum hint_2const, integral_add hint_add hint_sub]
  have h2const_val :
      (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * (2 * f x)) = 2 * f x := by
    have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * (2 * f x)) =
        fun y ↦ (2 : ℂ) * ((TauCeti.heatKernel t y : ℂ) * f x) := by
      ext y; ring
    rw [hrew, integral_const_mul, hconst_int]
  rw [hsplit, ← hsym_int, h2const_val, ← hconv]
  ring

/-- **Equivalence of the 1D Riesz fractional derivative (`\eqref{RieszD}`) and the 1D fractional
Laplacian (`\mathcal{L}_\alpha`)**: for `0 < α < 2` and any Schwartz function
`f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)`, `\mathcal{D}_x^\alpha f(x) = \mathcal{L}_\alpha f(x)`. -/
theorem rieszDeriv_eq_fractionalLaplacian_one {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (x : ℝ) :
    rieszDeriv α (fun y : ℝ ↦ f (EuclideanSpace.single 0 y)) x =
      fractionalLaplacian α f (EuclideanSpace.single 0 x) := by
  let g : ℝ → ℂ := fun y ↦ f (EuclideanSpace.single 0 y)
  have hsingle_add : ∀ y z : ℝ,
      EuclideanSpace.single (0 : Fin 1) y + EuclideanSpace.single (0 : Fin 1) z =
        EuclideanSpace.single (0 : Fin 1) (y + z) := fun y z ↦ by
    ext i; fin_cases i; simp
  have hsingle_sub : ∀ y z : ℝ,
      EuclideanSpace.single (0 : Fin 1) y - EuclideanSpace.single (0 : Fin 1) z =
        EuclideanSpace.single (0 : Fin 1) (y - z) := fun y z ↦ by
    ext i; fin_cases i; simp
  have hsingle_neg : ∀ z : ℝ,
      -(EuclideanSpace.single (0 : Fin 1) z) = EuclideanSpace.single (0 : Fin 1) (-z) := fun z ↦ by
    ext i; fin_cases i; simp
  have hisom_single : Isometry (fun z : ℝ ↦ EuclideanSpace.single (0 : Fin 1) z) :=
    AddMonoidHomClass.isometry_of_norm
      ({ toFun := fun z ↦ EuclideanSpace.single (0 : Fin 1) z
         map_zero' := by ext i; fin_cases i; simp
         map_add' := fun a b ↦ (hsingle_add a b).symm } : ℝ →+ EuclideanSpace ℝ (Fin 1))
      (fun z ↦ by
        change ‖EuclideanSpace.single (0 : Fin 1) z‖ = ‖z‖
        rw [norm_euclideanSpace_single_zero, Real.norm_eq_abs])
  have hmeas_emb : MeasurableEmbedding (fun z : ℝ ↦ EuclideanSpace.single (0 : Fin 1) z) :=
    hisom_single.isClosedEmbedding.measurableEmbedding
  have hmap_vol : Measure.map (fun z : ℝ ↦ EuclideanSpace.single (0 : Fin 1) z) volume =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
    have hmp : MeasurePreserving
        (WithLp.toLp 2 ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm) volume
        (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
      (PiLp.volume_preserving_toLp (ι := Fin 1)).comp
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    have hfun : (WithLp.toLp 2 ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm) =
        fun z : ℝ ↦ EuclideanSpace.single (0 : Fin 1) z := by
      ext z i; fin_cases i; simp
    rw [← hfun]
    exact hmp.map_eq
  -- Step 1: Express `heatPropagator t f (single 0 x) - f (single 0 x)` as a half-line integral
  -- over `Ioi 0`.
  have hhp_half : ∀ t : ℝ, 0 < t →
      heatPropagator t f (EuclideanSpace.single 0 x) - f (EuclideanSpace.single 0 x) =
        ∫ z in Ioi (0 : ℝ),
          (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
            (g (x + z) - 2 * g x + g (x - z)) := by
    intro t ht
    rw [heatPropagator_sub_self_eq_second_diff ht f (EuclideanSpace.single 0 x), ← hmap_vol,
      hmeas_emb.integral_map]
    have hrew_g : (∫ z : ℝ, (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
          (f (EuclideanSpace.single 0 x + EuclideanSpace.single 0 z) +
            f (EuclideanSpace.single 0 x - EuclideanSpace.single 0 z) -
            2 * f (EuclideanSpace.single 0 x))) =
        ∫ z : ℝ, (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
          (g (x + z) - 2 * g x + g (x - z)) := by
      congr 1 with z
      rw [hsingle_add, hsingle_sub]
      dsimp only [g]
      ring
    have hsplit_R : (∫ z : ℝ, (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
          (g (x + z) - 2 * g x + g (x - z))) =
        2 * ∫ z in Ioi (0 : ℝ), (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
          (g (x + z) - 2 * g x + g (x - z)) := by
      have hint_R : Integrable
          (fun z : ℝ ↦ (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
            (g (x + z) - 2 * g x + g (x - z))) := by
        obtain ⟨B, _, hB⟩ := f.decay 0 0
        have hK1 : Integrable
            (fun z : ℝ ↦ TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z)) := by
          change Integrable (TauCeti.heatKernel t ∘ fun z : ℝ ↦ EuclideanSpace.single (0 : Fin 1) z)
          rw [← hmeas_emb.integrable_map_iff, hmap_vol]
          exact TauCeti.integrable_heatKernel ht
        have hmeas : AEStronglyMeasurable (fun z : ℝ ↦
              (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
                (g (x + z) - 2 * g x + g (x - z))) volume := by
          have hcont : Continuous fun z : ℝ ↦
              (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
                (g (x + z) - 2 * g x + g (x - z)) := by
            have hsingle_cont : Continuous (fun z : ℝ ↦ EuclideanSpace.single (0 : Fin 1) z) :=
              hisom_single.continuous
            dsimp only [g]
            simp only [heatKernel_eq]
            fun_prop
          exact hcont.aestronglyMeasurable
        refine (hK1.mul_const (4 * B)).mono' hmeas (Eventually.of_forall fun z ↦ ?_)
        have hb1 := hB (EuclideanSpace.single 0 (x + z))
        have hb2 := hB (EuclideanSpace.single 0 x)
        have hb3 := hB (EuclideanSpace.single 0 (x - z))
        simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hb1 hb2 hb3
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (TauCeti.heatKernel_pos ht (EuclideanSpace.single (0 : Fin 1) z)).le]
        have htri : ‖g (x + z) - 2 * g x + g (x - z)‖ ≤ 4 * B := by
          calc ‖g (x + z) - 2 * g x + g (x - z)‖
              ≤ ‖g (x + z) - 2 * g x‖ + ‖g (x - z)‖ := norm_add_le _ _
            _ ≤ (‖g (x + z)‖ + ‖2 * g x‖) + ‖g (x - z)‖ := by gcongr; exact norm_sub_le _ _
            _ = ‖g (x + z)‖ + 2 * ‖g x‖ + ‖g (x - z)‖ := by
                rw [norm_mul, Complex.norm_ofNat]
            _ ≤ B + 2 * B + B := by dsimp only [g]; linarith
            _ = 4 * B := by ring
        exact mul_le_mul_of_nonneg_left htri (TauCeti.heatKernel_pos ht _).le
      have heven : ∀ z : ℝ, (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) (-z)) : ℂ) *
            (g (x + -z) - 2 * g x + g (x - -z)) =
          (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
            (g (x + z) - 2 * g x + g (x - z)) := by
        intro z
        rw [← hsingle_neg, heatKernel_eq, norm_neg]
        simp only [heatKernel_eq, sub_neg_eq_add, ← sub_eq_add_neg]
        ring
      have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := Iic_union_Ioi.symm
      rw [← setIntegral_univ, huniv,
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_R.integrableOn
          hint_R.integrableOn]
      have hIic_eq :
          (∫ z in Iic (0 : ℝ), (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
            (g (x + z) - 2 * g x + g (x - z))) =
          ∫ z in Ioi (0 : ℝ), (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
            (g (x + z) - 2 * g x + g (x - z)) := by
        have hneg_Ioi : (∫ z in Ioi (0 : ℝ),
              (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) (-z)) : ℂ) *
                (g (x + -z) - 2 * g x + g (x - -z))) =
            ∫ z in Iic (0 : ℝ), (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
              (g (x + z) - 2 * g x + g (x - z)) := by
          simpa using integral_comp_neg_Ioi (0 : ℝ)
            (fun z : ℝ ↦ (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) : ℂ) *
              (g (x + z) - 2 * g x + g (x - z)))
        rw [← hneg_Ioi]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ heven z
      rw [hIic_eq]
      ring
    rw [hrew_g, hsplit_R]
    ring
  -- Step 2: Integrate against `t ^ (-α/2 - 1)` over `t ∈ (0, ∞)` and apply Fubini.
  rw [fractionalLaplacian_eq_heatSemigroup hα0 hα2 f (EuclideanSpace.single 0 x), rieszDeriv_def]
  have houter_t : (∫ t in Ioi (0 : ℝ),
        (heatPropagator t f (EuclideanSpace.single 0 x) - f (EuclideanSpace.single 0 x)) *
          ((t ^ (-α / 2 - 1) : ℝ) : ℂ)) =
      ∫ t in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ),
        ((TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) *
              t ^ (-α / 2 - 1) : ℝ) : ℂ) *
          (g (x + z) - 2 * g x + g (x - z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [hhp_half t ht, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    push_cast
    ring
  have hsecond_bound : ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ z : ℝ, 0 < z →
      ‖g (x + z) - 2 * g x + g (x - z)‖ ≤ B₂ * min (z ^ 2) 1 := by
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := f.decay 0 2
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := f.decay 0 0
    refine ⟨max (2 * M₂) (4 * M₀), by positivity, fun z hz ↦ ?_⟩
    by_cases hz1 : z ≤ 1
    · rw [min_eq_left (by nlinarith)]
      have h1 := norm_second_diff_schwartz_le f
        (x := EuclideanSpace.single 0 x)
        (y := EuclideanSpace.single 0 z)
        (by rw [norm_euclideanSpace_single_zero, abs_of_pos hz]; exact hz1)
        hM₂_nn.le (fun w _ ↦ by
          have hb := hM₂ w
          simpa only [pow_zero, one_mul] using hb)
      rw [hsingle_add, hsingle_sub, norm_euclideanSpace_single_zero, abs_of_pos hz] at h1
      calc ‖g (x + z) - 2 * g x + g (x - z)‖
          = ‖f (EuclideanSpace.single 0 (x + z)) + f (EuclideanSpace.single 0 (x - z)) -
              2 * f (EuclideanSpace.single 0 x)‖ := by dsimp only [g]; ring_nf
        _ ≤ 2 * M₂ * z ^ 2 := h1
        _ ≤ max (2 * M₂) (4 * M₀) * z ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · push Not at hz1
      rw [min_eq_right (by nlinarith), mul_one]
      have hb1 := hM₀ (EuclideanSpace.single 0 (x + z))
      have hb2 := hM₀ (EuclideanSpace.single 0 x)
      have hb3 := hM₀ (EuclideanSpace.single 0 (x - z))
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hb1 hb2 hb3
      calc ‖g (x + z) - 2 * g x + g (x - z)‖
          ≤ ‖g (x + z) - 2 * g x‖ + ‖g (x - z)‖ := norm_add_le _ _
        _ ≤ (‖g (x + z)‖ + ‖2 * g x‖) + ‖g (x - z)‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖g (x + z)‖ + 2 * ‖g x‖ + ‖g (x - z)‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ ≤ M₀ + 2 * M₀ + M₀ := by dsimp only [g]; linarith
        _ = 4 * M₀ := by ring
        _ ≤ max (2 * M₂) (4 * M₀) := le_max_right _ _
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := hsecond_bound
  let C_α : ℝ := (2 : ℝ) ^ α * Real.Gamma ((α + 1) / 2) / Real.sqrt Real.pi
  have hC_α_nn : 0 ≤ C_α := by
    dsimp only [C_α]
    have := Real.Gamma_pos_of_pos (by linarith : 0 < (α + 1) / 2)
    positivity
  have hprod_int : Integrable
      (Function.uncurry fun (t z : ℝ) ↦
        ((TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) *
              t ^ (-α / 2 - 1) : ℝ) : ℂ) *
          (g (x + z) - 2 * g x + g (x - z)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (t z : ℝ) ↦
          ((TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) *
              t ^ (-α / 2 - 1) : ℝ) : ℂ) *
            (g (x + z) - 2 * g x + g (x - z)))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      have hsingle_cont : Continuous (fun z : ℝ ↦ EuclideanSpace.single (0 : Fin 1) z) :=
        hisom_single.continuous
      have hm1 : Measurable fun p : ℝ × ℝ ↦
          ((TauCeti.heatKernel p.1 (EuclideanSpace.single (0 : Fin 1) p.2) *
            p.1 ^ (-α / 2 - 1) : ℝ) : ℂ) := by
        simp only [heatKernel_eq]; fun_prop
      have hm2 : Continuous fun p : ℝ × ℝ ↦ g (x + p.2) - 2 * g x + g (x - p.2) := by
        dsimp only [g]
        fun_prop
      exact (hm1.mul hm2.measurable).aestronglyMeasurable
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      have hdom : IntegrableOn (fun t : ℝ ↦
            (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) * t ^ (-α / 2 - 1)) *
              ‖g (x + z) - 2 * g x + g (x - z)‖) (Ioi 0) := by
        have hbase : IntegrableOn (fun t : ℝ ↦ (4 * Real.pi) ^ (-(1 : ℝ) / 2) *
              (t ^ (-((α + 1) / 2 + 1)) * Real.exp (-((z ^ 2 / 4) / t)))) (Ioi 0) :=
          (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi
            (by linarith : 0 < (α + 1) / 2) (by positivity : 0 < z ^ 2 / 4)).const_mul _
        refine IntegrableOn.congr_fun (hbase.mul_const ‖g (x + z) - 2 * g x + g (x - z)‖)
          (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
        congr 1
        rw [heatKernel_eq, norm_euclideanSpace_single_zero, abs_of_pos hz, Nat.cast_one,
          Real.mul_rpow (by positivity) ht.le]
        have ht_comb : t ^ (-(1 : ℝ) / 2) * t ^ (-α / 2 - 1) =
            t ^ (-((α + 1) / 2 + 1)) := by
          rw [← Real.rpow_add ht]; congr 1; ring
        have hexp_eq : -z ^ 2 / (4 * t) = -((z ^ 2 / 4) / t) := by ring
        rw [hexp_eq, ← ht_comb]
        ring
      have hmeas_z : AEStronglyMeasurable (fun t : ℝ ↦
            ((TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) *
              t ^ (-α / 2 - 1) : ℝ) : ℂ) *
              (g (x + z) - 2 * g x + g (x - z))) (volume.restrict (Ioi 0)) := by
        have hm : Measurable fun t : ℝ ↦
            ((TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) *
              t ^ (-α / 2 - 1) : ℝ) : ℂ) *
              (g (x + z) - 2 * g x + g (x - z)) := by
          simp only [heatKernel_eq]; fun_prop
        exact hm.aestronglyMeasurable
      refine hdom.mono' hmeas_z ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg
            (mul_nonneg (TauCeti.heatKernel_pos ht _).le (Real.rpow_nonneg ht.le _)),
        le_rfl]
    · have hint_z : IntegrableOn (fun z : ℝ ↦
            C_α * B₂ * (min (z ^ 2) 1 * z ^ (-(1 + α)))) (Ioi 0) := by
        have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
        rw [hunion]
        refine IntegrableOn.union ?_ ?_
        · have hpow : IntegrableOn (fun z : ℝ ↦ z ^ (1 - α)) (Ioc 0 1) := by
            rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
            exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
          refine IntegrableOn.congr_fun (hpow.const_mul (C_α * B₂))
            (fun z (hz : z ∈ Ioc 0 1) ↦ ?_) measurableSet_Ioc
          rw [min_eq_left (by nlinarith [hz.1, hz.2]),
            show z ^ 2 = z ^ (2 : ℝ) by norm_num, ← Real.rpow_add hz.1]
          congr 2
          ring
        · have hpow : IntegrableOn (fun z : ℝ ↦ z ^ (-(1 + α))) (Ioi 1) :=
            integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
          refine IntegrableOn.congr_fun (hpow.const_mul (C_α * B₂))
            (fun z (hz : 1 < z) ↦ ?_) measurableSet_Ioi
          rw [min_eq_right (by nlinarith)]
          ring
      have hmeas_outer : AEStronglyMeasurable (fun z : ℝ ↦
            ∫ t in Ioi (0 : ℝ), ‖Function.uncurry (fun t z : ℝ ↦
              ((TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) *
              t ^ (-α / 2 - 1) : ℝ) : ℂ) *
                (g (x + z) - 2 * g x + g (x - z))) (t, z)‖)
            (volume.restrict (Ioi 0)) :=
        (AEStronglyMeasurable.prod_swap hmeas.norm).integral_prod_right'
      refine hint_z.mono' hmeas_outer ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), ‖Function.uncurry (fun t z : ℝ ↦
            ((TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) *
              t ^ (-α / 2 - 1) : ℝ) : ℂ) *
              (g (x + z) - 2 * g x + g (x - z))) (t, z)‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hcongr : (∫ t in Ioi (0 : ℝ), ‖Function.uncurry (fun t z : ℝ ↦
              ((TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) *
              t ^ (-α / 2 - 1) : ℝ) : ℂ) *
                (g (x + z) - 2 * g x + g (x - z))) (t, z)‖) =
          (∫ t in Ioi (0 : ℝ),
              TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) * t ^ (-α / 2 - 1)) *
            ‖g (x + z) - 2 * g x + g (x - z)‖ := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg
            (mul_nonneg (TauCeti.heatKernel_pos ht _).le (Real.rpow_nonneg ht.le _))]
      rw [hcongr, integral_heatKernel_one_mul_rpow_Ioi hα0 hz]
      dsimp only [C_α]
      calc ((2 : ℝ) ^ α * Real.Gamma ((α + 1) / 2) / Real.sqrt Real.pi * z ^ (-(1 + α))) *
              ‖g (x + z) - 2 * g x + g (x - z)‖
          ≤ ((2 : ℝ) ^ α * Real.Gamma ((α + 1) / 2) / Real.sqrt Real.pi * z ^ (-(1 + α))) *
              (B₂ * min (z ^ 2) 1) :=
            mul_le_mul_of_nonneg_left (hB₂ z hz)
              (mul_nonneg hC_α_nn (Real.rpow_nonneg hz.le _))
        _ = (2 : ℝ) ^ α * Real.Gamma ((α + 1) / 2) / Real.sqrt Real.pi * B₂ *
              (min (z ^ 2) 1 * z ^ (-(1 + α))) := by ring
  have hinner_z : (∫ z in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
        ((TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) *
              t ^ (-α / 2 - 1) : ℝ) : ℂ) *
          (g (x + z) - 2 * g x + g (x - z))) =
      (C_α : ℂ) * ∫ z in Ioi (0 : ℝ),
        (g (x + z) - 2 * g x + g (x - z)) / ((z ^ (1 + α) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    rw [integral_mul_const]
    have hint_real : IntegrableOn
        (fun t : ℝ ↦ TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) z) * t ^ (-α / 2 - 1))
        (Ioi 0) := by
      have hbase : IntegrableOn (fun t : ℝ ↦ (4 * Real.pi) ^ (-(1 : ℝ) / 2) *
            (t ^ (-((α + 1) / 2 + 1)) * Real.exp (-((z ^ 2 / 4) / t)))) (Ioi 0) :=
        (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi
          (by linarith : 0 < (α + 1) / 2) (by positivity : 0 < z ^ 2 / 4)).const_mul _
      refine hbase.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      rw [heatKernel_eq, norm_euclideanSpace_single_zero, abs_of_pos hz, Nat.cast_one,
        Real.mul_rpow (by positivity) ht.le]
      have ht_comb : t ^ (-(1 : ℝ) / 2) * t ^ (-α / 2 - 1) =
          t ^ (-((α + 1) / 2 + 1)) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      have hexp_eq : -z ^ 2 / (4 * t) = -((z ^ 2 / 4) / t) := by ring
      rw [hexp_eq]
      calc (4 * Real.pi) ^ (-(1 : ℝ) / 2) *
              (t ^ (-((α + 1) / 2 + 1)) * Real.exp (-((z ^ 2 / 4) / t)))
          = (4 * Real.pi) ^ (-(1 : ℝ) / 2) *
              ((t ^ (-(1 : ℝ) / 2) * t ^ (-α / 2 - 1)) *
                Real.exp (-((z ^ 2 / 4) / t))) := by rw [ht_comb]
        _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2) *
              Real.exp (-((z ^ 2 / 4) / t)) * t ^ (-α / 2 - 1) := by ring
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hcomm, integral_heatKernel_one_mul_rpow_Ioi hα0 hz, Real.rpow_neg hz.le, Complex.ofReal_mul,
      Complex.ofReal_inv, div_eq_mul_inv]
    have hCα_eq :
        (((2 : ℝ) ^ α * Real.Gamma ((α + 1) / 2) *
          (Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) = (C_α : ℂ) := rfl
    rw [hCα_eq]
    ring
  rw [houter_t, integral_integral_swap hprod_int, hinner_z, ← mul_assoc, ← Complex.ofReal_mul,
    riesz_gamma_const_identity hα0 hα2]

end RieszDefinition

/-! ### Corollary `\ref{Cor1}` (`\eqref{eq:corollary}`) and Gamma-reflection derivation -/

section CorollaryOne

/-- Euler's duplication formula in the normalization of `\eqref{eq:gammaproperty1}`:
`\Gamma(2z) = \frac{2^{2z - 1/2}}{\sqrt{2\pi}} \Gamma(z) \Gamma(z + 1/2)`. -/
theorem gamma_duplication_paper (z : ℂ) :
    Complex.Gamma (2 * z) =
      ((2 : ℂ) ^ (2 * z - 1 / 2) / (Real.sqrt (2 * Real.pi) : ℂ)) *
        Complex.Gamma z * Complex.Gamma (z + 1 / 2) := by
  have hdup := Complex.Gamma_mul_Gamma_add_half z
  have hsqrt2 :
      (Real.sqrt (2 * Real.pi) : ℂ) = (2 : ℂ) ^ (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_mul zero_le_two, Complex.ofReal_mul, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow zero_le_two]
    norm_num
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hpow_comb :
      (2 : ℂ) ^ (2 * z - 1 / 2) / (2 : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ (1 - 2 * z) = 1 := by
    rw [← Complex.cpow_sub _ _ h2_ne, ← Complex.cpow_add _ _ h2_ne]
    have hexp : 2 * z - 1 / 2 - 1 / 2 + (1 - 2 * z) = 0 := by ring
    rw [hexp, Complex.cpow_zero]
  have hpow_rhs :
      ((2 : ℂ) ^ (2 * z - 1 / 2) / ((2 : ℂ) ^ (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ))) *
        (Complex.Gamma (2 * z) * (2 : ℂ) ^ (1 - 2 * z) * (Real.sqrt Real.pi : ℂ)) =
      Complex.Gamma (2 * z) := by
    have hstep :
        ((2 : ℂ) ^ (2 * z - 1 / 2) / ((2 : ℂ) ^ (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ))) *
          (Complex.Gamma (2 * z) * (2 : ℂ) ^ (1 - 2 * z) * (Real.sqrt Real.pi : ℂ)) =
        Complex.Gamma (2 * z) *
          ((2 : ℂ) ^ (2 * z - 1 / 2) / (2 : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ (1 - 2 * z)) *
          ((Real.sqrt Real.pi : ℂ) / (Real.sqrt Real.pi : ℂ)) := by ring
    rw [hstep, hpow_comb, div_self hsqrt_ne, mul_one, mul_one]
  rw [hsqrt2]
  calc Complex.Gamma (2 * z)
      = ((2 : ℂ) ^ (2 * z - 1 / 2) / ((2 : ℂ) ^ (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ))) *
          (Complex.Gamma (2 * z) * (2 : ℂ) ^ (1 - 2 * z) * (Real.sqrt Real.pi : ℂ)) :=
        hpow_rhs.symm
    _ = ((2 : ℂ) ^ (2 * z - 1 / 2) / ((2 : ℂ) ^ (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ))) *
          (Complex.Gamma z * Complex.Gamma (z + 1 / 2)) := by rw [hdup]
    _ = ((2 : ℂ) ^ (2 * z - 1 / 2) / ((2 : ℂ) ^ (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ))) *
          Complex.Gamma z * Complex.Gamma (z + 1 / 2) := by ring

/-- Euler's reflection formula (`\eqref{eq:gammaproperty2}`):
`\Gamma(z) \Gamma(1 - z) = \frac{\pi}{\sin(\pi z)}`. -/
private theorem gamma_reflection_paper (z : ℂ) :
    Complex.Gamma z * Complex.Gamma (1 - z) = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) :=
  Complex.Gamma_mul_Gamma_one_sub z

/-- Complementary angle identity (`\eqref{eq:trig}`):
`\sin[\frac{\pi}{2}(1 - \phi)] = \cos[\frac{\pi}{2} \phi]`. -/
theorem sin_half_pi_one_sub (φ : ℂ) :
    Complex.sin ((Real.pi : ℂ) / 2 * (1 - φ)) = Complex.cos ((Real.pi : ℂ) / 2 * φ) := by
  rw [show (Real.pi : ℂ) / 2 * (1 - φ) = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) / 2 * φ by ring,
    Complex.sin_pi_div_two_sub]

/-- Intermediate Gamma-duplicated form (`\eqref{eq:formula}`) of Theorem `\ref{Th1}` for general
`n ≥ 1`, valid for `0 < s.re < n`, `s ≠ α`, and `s ≠ α - 1`. -/
theorem mellin_fractionalLaplacian_gamma_form {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hf : IsRadial (f : EuclideanSpace ℝ (Fin n) → ℂ))
    {s : ℂ} (hs₀ : 0 < s.re) (hsn : s.re < n) (hsα : s ≠ (α : ℂ))
    (hsα1 : s ≠ (α : ℂ) - 1) :
    mellin (radialProfile hn (fractionalLaplacian α f)) s =
      -(Complex.Gamma s / Complex.Gamma (s - (α : ℂ))) *
        ((Complex.Gamma ((s - (α : ℂ) + 1) / 2) *
            Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2)) /
          (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (((n : ℂ) - s) / 2))) *
        mellinRadialMero (radialProfileCLM hn f) (s - (α : ℂ)) := by
  rw [mellin_fractionalLaplacian_eq hn hα0 hα2 f hf hs₀ hsn hsα]
  have hdup_s := gamma_duplication_paper (s / 2)
  have hdup_sa := gamma_duplication_paper ((s - (α : ℂ)) / 2)
  have h2s : 2 * (s / 2) = s := by ring
  have h2sa : 2 * ((s - (α : ℂ)) / 2) = s - (α : ℂ) := by ring
  have hs_half : s / 2 + 1 / 2 = (s + 1) / 2 := by ring
  have hsa_half : (s - (α : ℂ)) / 2 + 1 / 2 = (s - (α : ℂ) + 1) / 2 := by ring
  rw [h2s, hs_half] at hdup_s
  rw [h2sa, hsa_half] at hdup_sa
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hpow_s_ne : (2 : ℂ) ^ (s - 1 / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h2_ne)
  have hGs1_ne : Complex.Gamma ((s + 1) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [Complex.div_ofNat_re]; linarith)
  have hGsa_ne : Complex.Gamma (s - (α : ℂ)) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    rcases m with _ | m
    · simp only [Nat.cast_zero, neg_zero, sub_eq_zero] at hm
      exact hsα hm
    · rcases m with _ | m
      · push_cast at hm
        exact hsα1 (sub_eq_iff_eq_add.mp hm |>.trans (by ring))
      · have hre := congrArg Complex.re hm
        rw [Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Nat.cast_succ, Nat.cast_succ,
          Complex.add_re, Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
  have hGsa1_ne : Complex.Gamma ((s - (α : ℂ) + 1) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    apply hGsa_ne
    have h2 := congrArg (· * (2 : ℂ)) hm
    rw [div_mul_cancel₀ _ h2_ne] at h2
    have hm' : s - (α : ℂ) = -((2 * m + 1 : ℕ) : ℂ) := by
      push_cast
      linear_combination h2
    rw [hm', Complex.Gamma_neg_nat_eq_zero]
  have hGs2_solve : Complex.Gamma (s / 2) =
      Complex.Gamma s * (Real.sqrt (2 * Real.pi) : ℂ) /
        ((2 : ℂ) ^ (s - 1 / 2) * Complex.Gamma ((s + 1) / 2)) := by
    rw [hdup_s]
    field_simp [hsqrt_ne, hpow_s_ne, hGs1_ne]
  have hGsa2_solve : Complex.Gamma (s - (α : ℂ)) =
      ((2 : ℂ) ^ (s - (α : ℂ) - 1 / 2) / (Real.sqrt (2 * Real.pi) : ℂ)) *
        Complex.Gamma ((s - (α : ℂ)) / 2) * Complex.Gamma ((s - (α : ℂ) + 1) / 2) := hdup_sa
  have h2_ratio : (2 : ℂ) ^ (α : ℂ) / (2 : ℂ) ^ (s - 1 / 2) =
      1 / (2 : ℂ) ^ (s - (α : ℂ) - 1 / 2) := by
    rw [← Complex.cpow_sub _ _ h2_ne,
      show (α : ℂ) - (s - 1 / 2) = -(s - (α : ℂ) - 1 / 2) by ring,
      Complex.cpow_neg, ← one_div]
  rw [hGs2_solve]
  conv_rhs => rw [hGsa2_solve]
  have hlhs_rw :
      -(2 : ℂ) ^ (α : ℂ) *
          ((Complex.Gamma s * (Real.sqrt (2 * Real.pi) : ℂ) /
              ((2 : ℂ) ^ (s - 1 / 2) * Complex.Gamma ((s + 1) / 2))) *
            Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2) /
            (Complex.Gamma (((n : ℂ) - s) / 2) * Complex.Gamma ((s - (α : ℂ)) / 2))) *
          mellinRadialMero (radialProfileCLM hn f) (s - (α : ℂ)) =
      -(Complex.Gamma s * (Real.sqrt (2 * Real.pi) : ℂ) *
          ((2 : ℂ) ^ (α : ℂ) / (2 : ℂ) ^ (s - 1 / 2)) *
          Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2) /
          (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (((n : ℂ) - s) / 2) *
            Complex.Gamma ((s - (α : ℂ)) / 2)) *
          mellinRadialMero (radialProfileCLM hn f) (s - (α : ℂ))) := by ring
  have hrhs_rw :
      -(Complex.Gamma s /
          ((2 : ℂ) ^ (s - (α : ℂ) - 1 / 2) / (Real.sqrt (2 * Real.pi) : ℂ) *
            Complex.Gamma ((s - (α : ℂ)) / 2) * Complex.Gamma ((s - (α : ℂ) + 1) / 2))) *
          (Complex.Gamma ((s - (α : ℂ) + 1) / 2) *
            Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2) /
            (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (((n : ℂ) - s) / 2))) *
          mellinRadialMero (radialProfileCLM hn f) (s - (α : ℂ)) =
      -(Complex.Gamma s * (Real.sqrt (2 * Real.pi) : ℂ) *
          (1 / (2 : ℂ) ^ (s - (α : ℂ) - 1 / 2)) *
          Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2) /
          (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (((n : ℂ) - s) / 2) *
            Complex.Gamma ((s - (α : ℂ)) / 2)) *
          mellinRadialMero (radialProfileCLM hn f) (s - (α : ℂ))) := by
    have hpow_sa_ne : (2 : ℂ) ^ (s - (α : ℂ) - 1 / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl h2_ne)
    have hGns2_ne : Complex.Gamma (((n : ℂ) - s) / 2) ≠ 0 := by
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re]
      linarith
    field_simp [hsqrt_ne, hpow_sa_ne, hGsa1_ne, hGs1_ne, hGsa_ne, hGns2_ne]
  rw [hlhs_rw, hrhs_rw, h2_ratio]

/-- **Corollary `\ref{Cor1}` (`\eqref{eq:corollary}`)**: for `0 < α < 2`, a symmetric Schwartz
function `f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)` (`f (-x) = f x`), and `s : ℂ` in the strip
`0 < s.re < 1` with `s ≠ α` and `s ≠ α - 1`,
`\mathcal{M}(\mathcal{D}_x^\alpha f)(s) =
  -\frac{\Gamma(s)\cos(\frac{\pi}{2}s)}{\Gamma(s-\alpha)\cos[\frac{\pi}{2}(s-\alpha)]}
  \mathcal{M} f(s-\alpha)`. -/
theorem mellin_rieszDeriv_eq {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    (hf : ∀ x : EuclideanSpace ℝ (Fin 1), f (-x) = f x)
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) (hsα : s ≠ (α : ℂ))
    (hsα1 : s ≠ (α : ℂ) - 1) :
    mellin (fun r : ℝ ↦ rieszDeriv α (fun y : ℝ ↦ f (EuclideanSpace.single 0 y)) r) s =
      -((Complex.Gamma s * Complex.cos ((Real.pi : ℂ) / 2 * s)) /
          (Complex.Gamma (s - (α : ℂ)) * Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))))) *
        mellinRadialMero (radialProfileCLM (by decide : 0 < 1) f) (s - (α : ℂ)) := by
  have hn : 0 < 1 := by decide
  have hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ) := by
    rw [isRadial_iff]
    intro x y hxy
    have hnorm : |x 0| = |y 0| := by
      simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hxy
    rcases abs_eq_abs.mp hnorm with h | h
    · have : x = y := by ext i; fin_cases i; exact h
      rw [this]
    · have : x = -y := by ext i; fin_cases i; exact h
      rw [this, hf y]
  have hprof : mellin (fun r : ℝ ↦ rieszDeriv α (fun y : ℝ ↦ f (EuclideanSpace.single 0 y)) r) s =
      mellin (radialProfile hn (fractionalLaplacian α f)) s := by
    rw [mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hnorm_eq : ‖r • radialUnitVec 1 hn‖ = ‖EuclideanSpace.single (0 : Fin 1) r‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one,
        norm_euclideanSpace_single_zero, abs_of_pos hr]
    have hrad_val : radialProfile hn (fractionalLaplacian α f) r =
        fractionalLaplacian α f (EuclideanSpace.single (0 : Fin 1) r) := by
      rw [radialProfile_apply]
      exact (isRadial_iff _).mp hrad.fractionalLaplacian _ _ hnorm_eq
    simp only [hrad_val, smul_eq_mul]
    rw [rieszDeriv_eq_fractionalLaplacian_one hα0 hα2 f r]
  rw [hprof, mellin_fractionalLaplacian_gamma_form hn hα0 hα2 f hrad hs₀
    (by simpa using hs₁) hsα hsα1]
  have hnum_refl := gamma_reflection_paper (((1 : ℂ) - (s - (α : ℂ))) / 2)
  have hnum_arg : 1 - ((1 : ℂ) - (s - (α : ℂ))) / 2 = (s - (α : ℂ) + 1) / 2 := by ring
  have hnum_sin : Complex.sin ((Real.pi : ℂ) * (((1 : ℂ) - (s - (α : ℂ))) / 2)) =
      Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) := by
    rw [show (Real.pi : ℂ) * (((1 : ℂ) - (s - (α : ℂ))) / 2) =
      (Real.pi : ℂ) / 2 * (1 - (s - (α : ℂ))) by ring, sin_half_pi_one_sub]
  rw [hnum_arg, hnum_sin] at hnum_refl
  have hden_refl := gamma_reflection_paper (((1 : ℂ) - s) / 2)
  have hden_arg : 1 - ((1 : ℂ) - s) / 2 = (s + 1) / 2 := by ring
  have hden_sin : Complex.sin ((Real.pi : ℂ) * (((1 : ℂ) - s) / 2)) =
      Complex.cos ((Real.pi : ℂ) / 2 * s) := by
    rw [show (Real.pi : ℂ) * (((1 : ℂ) - s) / 2) = (Real.pi : ℂ) / 2 * (1 - s) by ring,
      sin_half_pi_one_sub]
  rw [hden_arg, hden_sin] at hden_refl
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcos_s_ne : Complex.cos ((Real.pi : ℂ) / 2 * s) ≠ 0 := by
    intro hcos
    rw [Complex.cos_eq_zero_iff] at hcos
    obtain ⟨k, hk⟩ := hcos
    have hre := congrArg Complex.re hk
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_re, Complex.intCast_re,
      Complex.one_re, zero_div, mul_zero, zero_mul, sub_zero] at hre
    have hpi_pos := Real.pi_pos
    have hk_eq : s.re = 2 * (k : ℝ) + 1 := by
      have hdiv : Real.pi * s.re = Real.pi * (2 * (k : ℝ) + 1) := by linarith
      exact mul_left_cancel₀ hpi_pos.ne' hdiv
    rcases le_or_gt k (-1) with hk0 | hk0
    · have hk_le : (k : ℝ) ≤ -(1 : ℝ) := by exact_mod_cast hk0
      nlinarith [hs₀, hk_eq, hk_le]
    · have hk_ge : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mp hk0
      nlinarith [hs₁, hk_eq, hk_ge]
  have hcos_sa_ne : Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) ≠ 0 := by
    intro hcos
    rw [Complex.cos_eq_zero_iff] at hcos
    obtain ⟨k, hk⟩ := hcos
    have hre := congrArg Complex.re hk
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, Complex.add_re,
      Complex.intCast_re, Complex.one_re, zero_div, mul_zero, zero_mul, sub_zero] at hre
    have hpi_pos := Real.pi_pos
    have hk_eq : s.re - α = 2 * (k : ℝ) + 1 := by
      have hdiv : Real.pi * (s.re - α) = Real.pi * (2 * (k : ℝ) + 1) := by linarith
      exact mul_left_cancel₀ hpi_pos.ne' hdiv
    rcases lt_trichotomy k (-1) with hk1 | rfl | hk1
    · have hk_le : (k : ℝ) ≤ -(2 : ℝ) := by exact_mod_cast Int.le_sub_one_of_lt hk1
      nlinarith [hs₀, hα2, hk_eq, hk_le]
    · apply hsα1
      have hdiv_c : s - (α : ℂ) = (-1 : ℂ) := by
        have hmul : (Real.pi : ℂ) * (s - (α : ℂ)) = (Real.pi : ℂ) * (-1 : ℂ) := by
          linear_combination 2 * hk
        exact mul_left_cancel₀ hpi_ne hmul
      linear_combination hdiv_c
    · have hk_ge : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mp hk1
      nlinarith [hs₁, hα0, hk_eq, hk_ge]
  have hnum_prod : Complex.Gamma ((s - (α : ℂ) + 1) / 2) *
      Complex.Gamma (((1 : ℂ) - (s - (α : ℂ))) / 2) =
      (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) := by
    rw [mul_comm, hnum_refl]
  have hden_prod : Complex.Gamma ((s + 1) / 2) *
      Complex.Gamma (((1 : ℂ) - s) / 2) =
      (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) / 2 * s) := by
    rw [mul_comm, hden_refl]
  have hratio : (Complex.Gamma ((s - (α : ℂ) + 1) / 2) *
        Complex.Gamma (((1 : ℂ) - (s - (α : ℂ))) / 2)) /
      (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (((1 : ℂ) - s) / 2)) =
      Complex.cos ((Real.pi : ℂ) / 2 * s) /
        Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) := by
    rw [hnum_prod, hden_prod]
    field_simp [hpi_ne, hcos_s_ne, hcos_sa_ne]
  rw [Nat.cast_one, hratio]
  ring

/-- **Removable singularity witness at `s = α - 1` in `\eqref{eq:corollary}`**: when `α = 3 / 2`
and `s = 1 / 2` (so `0 < s.re < 1` and `s = α - 1`), the denominator of `\eqref{eq:corollary}`
contains `cos(π(s - α)/2) = cos(-π/2) = 0` so the literal RHS evaluates to `0` in Lean, whereas
the true LHS for `f = gaussianPi 1` is non-zero. -/
theorem mellin_rieszDeriv_removable_pole_witness :
    let α : ℝ := 3 / 2
    let s : ℂ := (1 / 2 : ℂ)
    let f := gaussianPi 1
    mellin (fun r : ℝ ↦ rieszDeriv α (fun y : ℝ ↦ f (EuclideanSpace.single 0 y)) r) s ≠ 0 ∧
      (-((Complex.Gamma s * Complex.cos ((Real.pi : ℂ) / 2 * s)) /
          (Complex.Gamma (s - (α : ℂ)) * Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))))) *
        mellinRadialMero (radialProfileCLM (by decide : 0 < 1) f) (s - (α : ℂ)) = 0) := by
  intro α s f
  have hcos_zero : Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) = 0 := by
    have harg : (Real.pi : ℂ) / 2 * (s - (α : ℂ)) = -((Real.pi : ℂ) / 2) := by
      dsimp only [α, s]; push_cast; ring
    rw [harg, Complex.cos_neg, Complex.cos_pi_div_two]
  refine ⟨?_, by simp [hcos_zero]⟩
  have hn : 0 < 1 := by decide
  have hprof : mellin (fun r : ℝ ↦ rieszDeriv α (fun y : ℝ ↦ f (EuclideanSpace.single 0 y)) r) s =
      mellin (radialProfile hn (fractionalLaplacian α f)) s := by
    rw [mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hnorm_eq : ‖r • radialUnitVec 1 hn‖ = ‖EuclideanSpace.single (0 : Fin 1) r‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one,
        norm_euclideanSpace_single_zero, abs_of_pos hr]
    have hrad_val : radialProfile hn (fractionalLaplacian α f) r =
        fractionalLaplacian α f (EuclideanSpace.single (0 : Fin 1) r) := by
      rw [radialProfile_apply]
      exact (isRadial_iff _).mp (isRadial_gaussianPi 1).fractionalLaplacian _ _ hnorm_eq
    simp only [hrad_val, smul_eq_mul]
    rw [rieszDeriv_eq_fractionalLaplacian_one (by norm_num : (0 : ℝ) < α)
      (by norm_num : α < 2) f r]
  have hs_ne_α : s ≠ (α : ℂ) := by
    intro h
    have := congrArg Complex.re h
    dsimp only [α, s] at this
    norm_num at this
  rw [hprof, mellin_fractionalLaplacian_eq hn (by norm_num : (0 : ℝ) < α)
    (by norm_num : α < 2) f (isRadial_gaussianPi 1)
    (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num) hs_ne_α]
  have hsa_eq : s - (α : ℂ) = (-1 : ℂ) := by dsimp only [α, s]; push_cast; ring
  rw [hsa_eq, mellinRadialMero_radialProfile_gaussianPi hn
    (fun k hk ↦ by
      have hre := congrArg Complex.re hk
      simp only [Complex.neg_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, zero_mul, sub_zero] at hre
      rcases eq_or_ne k 0 with rfl | hk0
      · norm_num at hre
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
        linarith)]
  have h2_ne : (2 : ℂ) ^ (α : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hpi_ne : (Real.pi : ℂ) ^ (-(-1 : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hGs2 : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by dsimp only [s]; norm_num)
  have hGnum2 : Complex.Gamma ((((1 : ℕ) : ℂ) - (-1 : ℂ)) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hGden1 : Complex.Gamma ((((1 : ℕ) : ℂ) - s) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by dsimp only [s]; norm_num)
  have hGden2 : Complex.Gamma ((-1 : ℂ) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm
    simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.one_re, Complex.natCast_re] at hre
    rcases eq_or_ne m 0 with rfl | hm0
    · norm_num at hre
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
      linarith
  refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2_ne)
    (div_ne_zero (mul_ne_zero hGs2 hGnum2) (mul_ne_zero hGden1 hGden2)))
    (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) hGden2)

end CorollaryOne

end Papers.arxiv_2305_04251

