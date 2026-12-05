module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08180.EllipsoidFourierIntegrability

import PaperLib.Analysis.MvPolynomial.SphericalZonal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Partial Fourier-Slice Reductions for Ellipsoid and Hyperboloid Radon Transforms

This module establishes the Fourier-slice reductions for `radonEllipsoidHyperboloid` in
dimensions `n = 2` (`partialFourier_radonEllipsoidHyperboloid_two`) and
`3 ≤ n` (`partialFourier_radonEllipsoidHyperboloid_ge_three`).

## Main declarations

* `Papers.arxiv_2306_08180.partialFourier_radonEllipsoidHyperboloid_two`.
* `Papers.arxiv_2306_08180.partialFourier_radonEllipsoidHyperboloid_ge_three`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`, Section 4.1):
  `\label{volt}`, `\label{volty_2}`.

## Formalization Notes

* In `paper_5.tex`, display `(4.7)` (L623) omits a factor of `2` from folding `±x₁`; `(4.10)`
  (L644–645) prints `s ξ` inside `\cos` instead of `ξ √s`. The Lean theorems formalize the
  mathematically exact identities.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Fourier-slice reductions for `n = 2` and `3 ≤ n` -/

private lemma coe_integral_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ) :
    ((∫ x, g x ∂μ : ℝ) : ℂ) = ∫ x, (g x : ℂ) ∂μ := by
  simpa using (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := g)).symm

private lemma integral_cexp_mul_snocVec_add {n : ℕ} (hn : 1 ≤ n)
    (v ξ : EuclideanSpace ℝ (Fin (n - 1))) (w ω : ℝ) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin (n - 1)), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
        ((w : ℂ) * (f₀ (snocVec hn (v + y) ω) : ℂ))) =
      Complex.exp ((⟪v, ξ⟫_ℝ : ℂ) * Complex.I) * ((w : ℂ) * partialFourierSlice hn f₀ ξ ω) := by
  rw [← MeasureTheory.integral_sub_right_eq_self _ v]
  have hsub : (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
      Complex.exp (-((⟪y - v, ξ⟫_ℝ : ℂ) * Complex.I)) *
        ((w : ℂ) * (f₀ (snocVec hn (v + (y - v)) ω) : ℂ))) =
      fun y ↦ (Complex.exp ((⟪v, ξ⟫_ℝ : ℂ) * Complex.I) * (w : ℂ)) *
        (Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * (f₀ (snocVec hn y ω) : ℂ)) := by
    ext y; rw [add_sub_cancel, inner_sub_left,
      show Complex.exp (-(((⟪y, ξ⟫_ℝ - ⟪v, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((⟪v, ξ⟫_ℝ : ℂ) * Complex.I) *
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  rw [hsub, integral_const_mul, partialFourierSlice_def]; ring

private lemma setIntegral_openRadDom_height_eq_volterraSlice {j : ℕ} (hj : j = 0 ∨ j = 1)
    {s a b p : ℝ} (hs : 0 < s) (ha : 0 < a) (hp : p ∈ Ioo a b)
    {w_rad K_img : ℝ → ℝ} {S_slice : ℝ → ℂ} (hS_van : ∀ ω ∉ Icc a b, S_slice ω = 0)
    (hkern : ∀ r ∈ openRadDom j s p,
      (r / (s * ellipsoidHyperboloidHeight j s (s * p ^ 2) r)) *
        K_img (ellipsoidHyperboloidHeight j s (s * p ^ 2) r) = w_rad r) :
    (∫ r in openRadDom j s p,
        (w_rad r : ℂ) * S_slice (ellipsoidHyperboloidHeight j s (s * p ^ 2) r)) =
      ∫ ω in volterraSlice j a b p, (K_img ω : ℂ) * S_slice ω := by
  have hp_pos : 0 < p := ha.trans hp.1
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := fun r ↦ ellipsoidHyperboloidHeight j s (s * p ^ 2) r)
    (f' := fun r ↦ (-1 : ℝ) ^ (j + 1) * r /
      (s * ellipsoidHyperboloidHeight j s (s * p ^ 2) r))
    (measurableSet_openRadDom j s p) (fun r hr ↦ height_hasDerivWithinAt_openRadDom hj hs hp_pos hr)
    (height_injOn_openRadDom hj hs hp_pos) (fun ω ↦ (K_img ω : ℂ) * S_slice ω)
  rw [height_image_openRadDom hj hs hp_pos] at hchg
  have heq : EqOn (fun r ↦ |(-1 : ℝ) ^ (j + 1) * r /
          (s * ellipsoidHyperboloidHeight j s (s * p ^ 2) r)| •
        ((K_img (ellipsoidHyperboloidHeight j s (s * p ^ 2) r) : ℂ) *
          S_slice (ellipsoidHyperboloidHeight j s (s * p ^ 2) r)))
      (fun r ↦ (w_rad r : ℂ) * S_slice (ellipsoidHyperboloidHeight j s (s * p ^ 2) r))
      (openRadDom j s p) := fun r hr ↦ by
    obtain ⟨hr_pos, hω_pos, _⟩ := height_openRadDom_alg hj hs hp_pos hr
    have habs : |(-1 : ℝ) ^ (j + 1) * r / (s * ellipsoidHyperboloidHeight j s (s * p ^ 2) r)| =
        r / (s * ellipsoidHyperboloidHeight j s (s * p ^ 2) r) := by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hr_pos, abs_of_pos (mul_pos hs hω_pos)]
    dsimp only; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, habs, hkern r hr]
  rw [← setIntegral_congr_fun (measurableSet_openRadDom j s p) heq, ← hchg]
  exact setIntegral_openImgDom_eq_volterraSlice hj ha hp (fun ω hω ↦ by rw [hS_van ω hω, mul_zero])

private lemma weight_two_eq_jacobian_kernel {j : ℕ} {s p r ω : ℝ} (hs : 0 < s) (hp_pos : 0 < p)
    (hω_pos : 0 < ω) (hsub_pos : 0 < (-1 : ℝ) ^ j * (p - ω))
    (hr2 : r ^ 2 = s * ((-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2)))
    (hden : s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2 = s * ω ^ 2)
    (hnum : s * p ^ 2 + (1 / s + (-1 : ℝ) ^ (j + 1)) * r ^ 2 =
      (-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2) + s * ω ^ 2)
    (hr_eq : r = Real.sqrt s * Real.sqrt ((-1 : ℝ) ^ j * (p - ω)) * Real.sqrt (p + ω)) (η : ℝ) :
    (r / (s * ω)) * weaklySingularKernel j (1 / 2) (ellipsoidFourierKernelTwo j s η) (p, ω) =
      Real.cos (r * η) * ellipsoidHyperboloidWeight j s (s * p ^ 2) r := by
  rw [weaklySingularKernel_apply, ellipsoidFourierKernelTwo_apply, ← Real.sqrt_eq_rpow]
  have hcos_ev : Real.cos (r * η) = evenCos (s * η ^ 2 * (-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2)) := by
    rw [← evenCos_sq (r * η), mul_pow, hr2]; congr 1; ring
  have hnum_nn : 0 ≤ (-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2) + s * ω ^ 2 := by
    rw [show (-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2) = ((-1 : ℝ) ^ j * (p - ω)) * (p + ω) by ring]
    exact add_nonneg (mul_nonneg hsub_pos.le (add_pos hp_pos hω_pos).le)
      (mul_nonneg hs.le (sq_nonneg ω))
  rw [ellipsoidHyperboloidWeight_def, hden, hnum, Real.sqrt_mul hs.le, Real.sqrt_sq hω_pos.le,
    ← hcos_ev, Real.sqrt_div hnum_nn, show r / (s * ω) =
      (Real.sqrt s * Real.sqrt ((-1 : ℝ) ^ j * (p - ω)) * Real.sqrt (p + ω)) /
        (Real.sqrt s * Real.sqrt s * ω) by rw [hr_eq, Real.mul_self_sqrt hs.le]]
  field_simp [hω_pos.ne', (Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr hsub_pos).ne',
    (Real.sqrt_pos.mpr (add_pos hp_pos hω_pos)).ne']

private lemma weight_high_eq_jacobian_kernel {n j : ℕ} (hn : 3 ≤ n) {s p r ω : ℝ} (hs : 0 < s)
    (hp_pos : 0 < p) (hr_pos : 0 < r) (hω_pos : 0 < ω) (hsub_pos : 0 < (-1 : ℝ) ^ j * (p - ω))
    (hr2 : r ^ 2 = s * ((-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2)))
    (hden : s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2 = s * ω ^ 2)
    (hnum : s * p ^ 2 + (1 / s + (-1 : ℝ) ^ (j + 1)) * r ^ 2 =
      (-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2) + s * ω ^ 2) (η : ℝ) :
    (r / (s * ω)) * (s ^ (((n : ℝ) - 2) / 2) *
      (((-1 : ℝ) ^ j * (p - ω)) ^ (((n : ℝ) - 3) / 2) *
        ellipsoidFourierKernelHigh n j s η (p, ω))) =
      (MvPolynomial.sphereSurfaceArea (n - 2) * ∫ φ in (0 : ℝ)..Real.pi,
        Real.cos (r * η * Real.cos φ) * (Real.sin φ) ^ (n - 3)) *
      (r ^ (n - 2) * ellipsoidHyperboloidWeight j s (s * p ^ 2) r) := by
  have hr_pow : s ^ (((n : ℝ) - 3) / 2) * ((-1 : ℝ) ^ j * (p - ω)) ^ (((n : ℝ) - 3) / 2) *
      (p + ω) ^ (((n : ℝ) - 3) / 2) = r ^ (n - 3) := by
    rw [← Real.mul_rpow hs.le hsub_pos.le, ← Real.mul_rpow (mul_pos hs hsub_pos).le
      (add_pos hp_pos hω_pos).le,
      show s * ((-1 : ℝ) ^ j * (p - ω)) * (p + ω) = r ^ 2 by rw [hr2]; ring,
      show (r ^ 2) = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hr_pos.le,
      show (2 : ℝ) * (((n : ℝ) - 3) / 2) = ((n - 3 : ℕ) : ℝ) by rw [Nat.cast_sub hn]; ring,
      Real.rpow_natCast]
  have hs_split : s ^ (((n : ℝ) - 2) / 2) = Real.sqrt s * s ^ (((n : ℝ) - 3) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs]; congr 1; ring
  have hcos_eq : ∫ φ in (0 : ℝ)..Real.pi,
        evenCos (s * η ^ 2 * (-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2) * (Real.cos φ) ^ 2) *
          (Real.sin φ) ^ (n - 3) =
      ∫ φ in (0 : ℝ)..Real.pi, Real.cos (r * η * Real.cos φ) * (Real.sin φ) ^ (n - 3) :=
    intervalIntegral.integral_congr fun φ _ ↦ by
      rw [← evenCos_sq (r * η * Real.cos φ), mul_pow, mul_pow, hr2]; congr 2; ring
  have hr_succ : r * r ^ (n - 3) = r ^ (n - 2) := by
    rw [← pow_succ', show n - 3 + 1 = n - 2 by omega]
  rw [ellipsoidFourierKernelHigh_apply, hcos_eq, hs_split, ellipsoidHyperboloidWeight_def,
    hden, hnum, Real.sqrt_mul hs.le, Real.sqrt_sq hω_pos.le]
  calc _ = (MvPolynomial.sphereSurfaceArea (n - 2) * ∫ φ in (0 : ℝ)..Real.pi,
          Real.cos (r * η * Real.cos φ) * (Real.sin φ) ^ (n - 3)) *
        ((r * (s ^ (((n : ℝ) - 3) / 2) * ((-1 : ℝ) ^ j * (p - ω)) ^ (((n : ℝ) - 3) / 2) *
          (p + ω) ^ (((n : ℝ) - 3) / 2))) *
          (Real.sqrt s * Real.sqrt ((-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2) + s * ω ^ 2) / (s * ω))) := by
        ring
    _ = _ := by
        rw [hr_pow, hr_succ, show s * ω = Real.sqrt s * Real.sqrt s * ω by
          rw [Real.mul_self_sqrt hs.le]]
        field_simp [(Real.sqrt_pos.mpr hs).ne', hω_pos.ne']

/-- **Fourier-slice reduction (`n = 2`)**: for `j = 0` or `j = 1`, `0 < s`,
`0 < a < b`, `f ∈ L^2_c({a ≤ x_2 ≤ b})`, and any frequency `ξ ∈ ℝ^1`, both real and imaginary parts
of the partial Fourier transform of `p ↦ \mathcal{R}_j f (s p^2, ·)` agree a.e. on `[a, b]` with
`2 * weaklySingularVolterra j a b (1 / 2) (ellipsoidFourierKernelTwo j s (ξ 0))` applied to the
real and imaginary parts of `partialFourierSlice`. -/
theorem partialFourier_radonEllipsoidHyperboloid_two {j : ℕ} (hj : j = 0 ∨ j = 1) {s a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hab : a < b) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsL2CompactSupportOn (slabSet (by norm_num : 1 ≤ 2) a b) f)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    (fun p ↦ (∫ y : EuclideanSpace ℝ (Fin 1),
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (radonEllipsoidHyperboloid (le_refl 2) j s f (s * p ^ 2) y : ℂ)).re)
        =ᵐ[volume.restrict (Icc a b)]
      (fun p ↦ 2 * weaklySingularVolterra j a b (1 / 2) (ellipsoidFourierKernelTwo j s (ξ 0))
        (fun ω ↦ (partialFourierSlice (by norm_num : 1 ≤ 2) f ξ ω).re) p) ∧
    (fun p ↦ (∫ y : EuclideanSpace ℝ (Fin 1),
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (radonEllipsoidHyperboloid (le_refl 2) j s f (s * p ^ 2) y : ℂ)).im)
        =ᵐ[volume.restrict (Icc a b)]
      (fun p ↦ 2 * weaklySingularVolterra j a b (1 / 2) (ellipsoidFourierKernelTwo j s (ξ 0))
        (fun ω ↦ (partialFourierSlice (by norm_num : 1 ≤ 2) f ξ ω).im) p) := by
  obtain ⟨f₀, _, hf₀_slab, hf_ae, hbridge⟩ := radon_two_f0_bridge hj hs ha hab hf
  have hslice_eq : partialFourierSlice (by norm_num : 1 ≤ 2) f₀ ξ =ᵐ[volume.restrict (Icc a b)]
      partialFourierSlice (by norm_num : 1 ≤ 2) f ξ :=
    ae_restrict_of_ae (partialFourierSlice_f0_eq_ae (by norm_num : 1 ≤ 2) hf hf₀_slab.integrable
      hf_ae ξ)
  have hmain : ∀ᵐ p ∂(volume.restrict (Icc a b)),
      (∫ y : EuclideanSpace ℝ (Fin 1), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (radonEllipsoidHyperboloid (le_refl 2) j s f (s * p ^ 2) y : ℂ)) =
        2 * ∫ ω in volterraSlice j a b p,
          (weaklySingularKernel j (1 / 2) (ellipsoidFourierKernelTwo j s (ξ 0)) (p, ω) : ℂ) *
            partialFourierSlice (by norm_num : 1 ≤ 2) f₀ ξ ω := by
    filter_upwards [hbridge] with p ⟨hp, hradon, hF⟩
    have hp_pos : 0 < p := ha.trans hp.1
    let F := radonTwoFourierIntegrand j s p f₀ ξ
    have hF_int : Integrable F (volume.prod volume) := hF ξ
    have hradon_eq : (∫ y : EuclideanSpace ℝ (Fin 1),
          Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
            (radonEllipsoidHyperboloid (le_refl 2) j s f (s * p ^ 2) y : ℂ)) =
        ∫ y : EuclideanSpace ℝ (Fin 1), ∫ x₁ : ℝ, F (y, x₁) :=
      integral_congr_ae (hradon.mono fun y hy_eq ↦ by
        dsimp only; rw [hy_eq, radonEllipsoidHyperboloid_two,
          ← integral_indicator (measurableSet_radonEllipsoidDomain j (s * p ^ 2)),
          coe_integral_eq, ← integral_const_mul]; simp only [F, radonTwoFourierIntegrand_apply])
    let G₁ : ℝ → ℂ := fun x₁ ↦ Complex.exp (((x₁ * ξ 0 : ℝ) : ℂ) * Complex.I) *
      (ellipsoidHyperboloidWeight j s (s * p ^ 2) x₁ : ℂ) *
      partialFourierSlice (by norm_num : 1 ≤ 2) f₀ ξ
        (ellipsoidHyperboloidHeight j s (s * p ^ 2) x₁)
    have hinner_eq : (fun x₁ ↦ ∫ y : EuclideanSpace ℝ (Fin 1), F (y, x₁)) =
        (radonEllipsoidDomain j (s * p ^ 2)).indicator G₁ := by
      ext x₁; by_cases hx₁ : x₁ ∈ radonEllipsoidDomain j (s * p ^ 2)
      · rw [indicator_of_mem hx₁, show (fun y ↦ F (y, x₁)) = fun y ↦
            Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
              ((ellipsoidHyperboloidWeight j s (s * p ^ 2) x₁ : ℂ) *
                (f₀ (snocVec (by norm_num : 1 ≤ 2) (finOneEquivReal.symm x₁ + y)
                  (ellipsoidHyperboloidHeight j s (s * p ^ 2) x₁)) : ℂ)) by
              ext y; simp [F, radonTwoFourierIntegrand_apply, hx₁, add_comm y],
          integral_cexp_mul_snocVec_add (by norm_num : 1 ≤ 2) (finOneEquivReal.symm x₁),
          show ⟪finOneEquivReal.symm x₁, ξ⟫_ℝ = x₁ * ξ 0 by
            rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]]
        dsimp only [G₁]; ring
      · simp [F, radonTwoFourierIntegrand_apply, hx₁]
    have hG₁_int : IntegrableOn G₁ (radonEllipsoidDomain j (s * p ^ 2)) volume := by
      rw [← integrable_indicator_iff (measurableSet_radonEllipsoidDomain j (s * p ^ 2)),
        ← hinner_eq]
      exact hF_int.integral_prod_right
    have hdom_ae := radonEllipsoidDomain_ae_eq_union hj hs hp_pos
    have hpos_int : IntegrableOn G₁ (openRadDom j s p) volume :=
      (hG₁_int.congr_set_ae hdom_ae.symm).mono_set subset_union_right
    have hneg_int : IntegrableOn G₁ (Neg.neg '' openRadDom j s p) volume :=
      (hG₁_int.congr_set_ae hdom_ae.symm).mono_set subset_union_left
    have hneg_comp_int : IntegrableOn (fun x₁ ↦ G₁ (-x₁)) (openRadDom j s p) volume := by
      simpa only [Function.comp_def, neg_injective.preimage_image] using
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding (f := G₁)
          (s := Neg.neg '' openRadDom j s p)).mpr hneg_int
    have hdisj : Disjoint (Neg.neg '' openRadDom j s p) (openRadDom j s p) := by
      rw [Set.disjoint_iff]; rintro x ⟨⟨y, hy, rfl⟩, hx⟩
      have hy0 : 0 < y := pos_of_mem_openRadDom hj hy
      have hx0 : 0 < -y := pos_of_mem_openRadDom hj hx
      linarith
    have hfold : (∫ x₁ in radonEllipsoidDomain j (s * p ^ 2), G₁ x₁) =
        2 * ∫ x₁ in openRadDom j s p,
          ((Real.cos (x₁ * ξ 0) * ellipsoidHyperboloidWeight j s (s * p ^ 2) x₁ : ℝ) : ℂ) *
            partialFourierSlice (by norm_num : 1 ≤ 2) f₀ ξ
              (ellipsoidHyperboloidHeight j s (s * p ^ 2) x₁) := by
      rw [setIntegral_congr_set hdom_ae,
        setIntegral_union hdisj (measurableSet_openRadDom j s p) hneg_int hpos_int]
      have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f := Neg.neg)
        (f' := fun _ ↦ (-1 : ℝ)) (measurableSet_openRadDom j s p)
        (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn G₁
      simp only [abs_neg, abs_one, one_smul] at himg
      rw [himg, ← integral_add hneg_comp_int hpos_int, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_openRadDom j s p) fun x₁ _ ↦ ?_
      have hcos : Complex.exp (((-(x₁ * ξ 0) : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((x₁ * ξ 0 : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.cos (x₁ * ξ 0) : ℝ) : ℂ) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
          Complex.sin_neg, ← Complex.ofReal_cos]; push_cast; ring
      have hsum : G₁ (-x₁) + G₁ x₁ =
          (Complex.exp (((-(x₁ * ξ 0) : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((x₁ * ξ 0 : ℝ) : ℂ) * Complex.I)) *
            ((ellipsoidHyperboloidWeight j s (s * p ^ 2) x₁ : ℂ) *
              partialFourierSlice (by norm_num : 1 ≤ 2) f₀ ξ
                (ellipsoidHyperboloidHeight j s (s * p ^ 2) x₁)) := by
        dsimp only [G₁]; rw [weight_neg, height_neg, neg_mul]; ring
      rw [hsum, hcos]; push_cast; ring
    have hind_chg := setIntegral_openRadDom_height_eq_volterraSlice hj hs ha hp
      (w_rad := fun r ↦ Real.cos (r * ξ 0) * ellipsoidHyperboloidWeight j s (s * p ^ 2) r)
      (K_img := fun ω ↦ weaklySingularKernel j (1 / 2) (ellipsoidFourierKernelTwo j s (ξ 0)) (p, ω))
      (fun ω hω ↦ partialFourierSlice_vanish_of_notMem (by norm_num) hf₀_slab.support_subset ξ hω)
      (fun r hr ↦ by
        obtain ⟨_, hω_pos, hsub_pos, hr2, hden, hnum, hr_eq⟩ :=
          height_openRadDom_alg hj hs hp_pos hr
        exact weight_two_eq_jacobian_kernel hs hp_pos hω_pos hsub_pos hr2 hden hnum hr_eq _)
    rw [hradon_eq, MeasureTheory.integral_integral_swap (f := fun y x₁ ↦ F (y, x₁)) hF_int,
      hinner_eq, integral_indicator (measurableSet_radonEllipsoidDomain j (s * p ^ 2)), hfold,
      hind_chg]
  have hKc :=
    (hasContinuousFstDerivOnVolterra_ellipsoidFourierKernelTwo hj hs ha (b := b) (ξ 0)).continuousOn
  have hr2 := (memLp_weaklySingularVolterra hj hab.le (by norm_num : (1 / 2 : ℝ) < 1) hKc
    ((memLp_partialFourierSlice_re (by norm_num : 1 ≤ 2) a b hf ξ).ae_eq
      (hslice_eq.symm.mono fun _ h ↦ congrArg Complex.re h))).1
  have hi2 := (memLp_weaklySingularVolterra hj hab.le (by norm_num : (1 / 2 : ℝ) < 1) hKc
    ((memLp_partialFourierSlice_im (by norm_num : 1 ≤ 2) a b hf ξ).ae_eq
      (hslice_eq.symm.mono fun _ h ↦ congrArg Complex.im h))).1
  have h1 := complex_mul_partialFourierSlice_re_im (by norm_num : 1 ≤ 2) hj (c := 2)
    (W := weaklySingularKernel j (1 / 2) (ellipsoidFourierKernelTwo j s (ξ 0)))
    hslice_eq hmain hr2 hi2
  refine ⟨h1.1.mono fun p hp ↦ ?_, h1.2.mono fun p hp ↦ ?_⟩ <;>
    simpa [weaklySingularVolterra_apply] using hp

/-- **Fourier-slice reduction (`3 ≤ n`)**: for `3 ≤ n`, `j = 0` or `j = 1`,
`0 < s`, `0 < a < b`, `f ∈ L^2_c({a ≤ x_n ≤ b})`, and `ξ ∈ ℝ^{n-1}`, both real and imaginary parts
of the partial Fourier transform of `p ↦ \mathcal{R}_j f (s p^2, ·)` agree a.e. on `[a, b]` with
`s ^ ((n - 2) / 2) * generalizedAbelOperator j a b ((n - 3) / 2) ...`
applied to the real and imaginary parts of `partialFourierSlice`. -/
theorem partialFourier_radonEllipsoidHyperboloid_ge_three {n j : ℕ} (hn : 3 ≤ n)
    (hj : j = 0 ∨ j = 1) {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn (slabSet (by omega) a b) f)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    (fun p ↦ (∫ y : EuclideanSpace ℝ (Fin (n - 1)),
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (radonEllipsoidHyperboloid (by omega) j s f (s * p ^ 2) y : ℂ)).re)
        =ᵐ[volume.restrict (Icc a b)]
      (fun p ↦ s ^ (((n : ℝ) - 2) / 2) *
        generalizedAbelOperator j a b (((n : ℝ) - 3) / 2)
          (ellipsoidFourierKernelHigh n j s ‖ξ‖)
          (fun ω ↦ (partialFourierSlice (by omega) f ξ ω).re) p) ∧
    (fun p ↦ (∫ y : EuclideanSpace ℝ (Fin (n - 1)),
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (radonEllipsoidHyperboloid (by omega) j s f (s * p ^ 2) y : ℂ)).im)
        =ᵐ[volume.restrict (Icc a b)]
      (fun p ↦ s ^ (((n : ℝ) - 2) / 2) *
        generalizedAbelOperator j a b (((n : ℝ) - 3) / 2)
          (ellipsoidFourierKernelHigh n j s ‖ξ‖)
          (fun ω ↦ (partialFourierSlice (by omega) f ξ ω).im) p) := by
  obtain ⟨f₀, _, hf₀_slab, hf_ae, hbridge⟩ := radon_ge_three_f0_bridge hn hj hs ha hab hf
  have hslice_eq : partialFourierSlice (by omega : 1 ≤ n) f₀ ξ =ᵐ[volume.restrict (Icc a b)]
      partialFourierSlice (by omega) f ξ :=
    ae_restrict_of_ae (partialFourierSlice_f0_eq_ae (by omega : 1 ≤ n) hf hf₀_slab.integrable
      hf_ae ξ)
  have hmain : ∀ᵐ p ∂(volume.restrict (Icc a b)),
      (∫ y : EuclideanSpace ℝ (Fin (n - 1)), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (radonEllipsoidHyperboloid (by omega) j s f (s * p ^ 2) y : ℂ)) =
        ((s ^ (((n : ℝ) - 2) / 2) : ℝ) : ℂ) * ∫ ω in volterraSlice j a b p,
          ((((-1 : ℝ) ^ j * (p - ω)) ^ (((n : ℝ) - 3) / 2) *
            ellipsoidFourierKernelHigh n j s ‖ξ‖ (p, ω) : ℝ) : ℂ) *
            partialFourierSlice (by omega) f₀ ξ ω := by
    filter_upwards [hbridge] with p ⟨hp, hradon, hF⟩
    have hp_pos : 0 < p := ha.trans hp.1
    let F := radonHighFourierIntegrand hn j s p f₀ ξ
    have hF_int : Integrable F (volume.prod (volume.prod volume.toSphere)) := hF ξ
    have hradon_eq : (∫ y : EuclideanSpace ℝ (Fin (n - 1)),
          Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
            (radonEllipsoidHyperboloid (by omega) j s f (s * p ^ 2) y : ℂ)) =
        ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
          ∫ q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
            F (y, q) ∂(volume.prod volume.toSphere) := by
      refine integral_congr_ae (hradon.mp (hF_int.prod_right_ae.mono fun y hy hy_eq ↦ ?_))
      dsimp only; rw [hy_eq, radonEllipsoidHyperboloid_of_three_le hn]
      let Gy : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 → ℝ := fun q ↦
        (radonEllipsoidRadiusDomain j (s * p ^ 2)).indicator
          (fun r ↦ r ^ (n - 2) * ellipsoidHyperboloidWeight j s (s * p ^ 2) r *
            f₀ (snocVec (by omega) (r • (q.2 : EuclideanSpace ℝ (Fin (n - 1))) + y)
              (ellipsoidHyperboloidHeight j s (s * p ^ 2) r))) q.1
      have hGy_int : Integrable Gy (volume.prod volume.toSphere) :=
        ((hy.const_mul (Complex.exp ((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))).re).congr (.of_forall fun q ↦ by
          dsimp only [F, Gy]; rw [radonHighFourierIntegrand_apply]
          rw [← mul_assoc, ← Complex.exp_add]; simp)
      rw [show (fun q ↦ F (y, q)) = fun q ↦
            Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * (Gy q : ℂ) from by
              ext q; simp [F, Gy],
          integral_const_mul, ← coe_integral_eq (volume.prod volume.toSphere) Gy,
          MeasureTheory.integral_prod Gy hGy_int]
      congr 2; rw [← integral_indicator (measurableSet_radonEllipsoidRadiusDomain j (s * p ^ 2))]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      by_cases hr : r ∈ radonEllipsoidRadiusDomain j (s * p ^ 2) <;>
        simp [Gy, hr, integral_const_mul, mul_assoc]
    have hfub : (∫ y : EuclideanSpace ℝ (Fin (n - 1)),
          ∫ q, F (y, q) ∂(volume.prod volume.toSphere)) =
        ∫ r : ℝ, ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
          (∫ y : EuclideanSpace ℝ (Fin (n - 1)), F (y, (r, Θ))) ∂volume.toSphere :=
      (MeasureTheory.integral_integral_swap (f := fun y q ↦ F (y, q)) hF_int).trans
        (MeasureTheory.integral_prod (fun q ↦ ∫ y, F (y, q)) hF_int.integral_prod_right)
    let w_rad : ℝ → ℝ := fun r ↦
      (MvPolynomial.sphereSurfaceArea (n - 2) * ∫ φ in (0 : ℝ)..Real.pi,
        Real.cos (r * ‖ξ‖ * Real.cos φ) * (Real.sin φ) ^ (n - 3)) *
      (r ^ (n - 2) * ellipsoidHyperboloidWeight j s (s * p ^ 2) r)
    let G₁ : ℝ → ℂ := fun r ↦ (w_rad r : ℂ) *
      partialFourierSlice (by omega) f₀ ξ (ellipsoidHyperboloidHeight j s (s * p ^ 2) r)
    have hinner_eq : (fun r : ℝ ↦ ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
          (∫ y : EuclideanSpace ℝ (Fin (n - 1)), F (y, (r, Θ))) ∂volume.toSphere) =
        (radonEllipsoidRadiusDomain j (s * p ^ 2)).indicator G₁ := by
      ext r; by_cases hr : r ∈ radonEllipsoidRadiusDomain j (s * p ^ 2)
      · rw [indicator_of_mem hr]
        have hslice_Θ : ∀ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
            (∫ y : EuclideanSpace ℝ (Fin (n - 1)), F (y, (r, Θ))) =
              Complex.exp ((⟪r • (Θ : EuclideanSpace ℝ (Fin (n - 1))), ξ⟫_ℝ : ℂ) * Complex.I) *
                (((r ^ (n - 2) * ellipsoidHyperboloidWeight j s (s * p ^ 2) r : ℝ) : ℂ) *
                  partialFourierSlice (by omega) f₀ ξ
                    (ellipsoidHyperboloidHeight j s (s * p ^ 2) r)) := fun Θ ↦ by
          rw [show (fun y ↦ F (y, (r, Θ))) = fun y ↦
              Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
                ((r ^ (n - 2) * ellipsoidHyperboloidWeight j s (s * p ^ 2) r : ℝ) : ℂ) *
                (f₀ (snocVec (by omega) (r • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y)
                  (ellipsoidHyperboloidHeight j s (s * p ^ 2) r)) : ℂ) by
                ext y; simp [F, radonHighFourierIntegrand_apply, hr, mul_assoc]]
          simp_rw [mul_assoc]
          exact integral_cexp_mul_snocVec_add (by omega : 1 ≤ n)
            (r • (Θ : EuclideanSpace ℝ (Fin (n - 1)))) ξ _ _ f₀
        simp_rw [hslice_Θ, integral_mul_const, integral_toSphere_cexp_inner hn r ξ]
        dsimp only [G₁, w_rad]; push_cast; ring
      · simp [F, radonHighFourierIntegrand_apply, hr]
    have hind_chg := setIntegral_openRadDom_height_eq_volterraSlice hj hs ha hp (w_rad := w_rad)
      (K_img := fun ω ↦ s ^ (((n : ℝ) - 2) / 2) * (((-1 : ℝ) ^ j * (p - ω)) ^ (((n : ℝ) - 3) / 2) *
        ellipsoidFourierKernelHigh n j s ‖ξ‖ (p, ω)))
      (fun ω hω ↦ partialFourierSlice_vanish_of_notMem (by omega) hf₀_slab.support_subset ξ hω)
      (fun r hr ↦ by
        obtain ⟨hr_pos, hω_pos, hsub_pos, hr2, hden, hnum, _⟩ :=
          height_openRadDom_alg hj hs hp_pos hr
        exact weight_high_eq_jacobian_kernel hn hs hp_pos hr_pos hω_pos hsub_pos hr2 hden hnum _)
    rw [hradon_eq, hfub, hinner_eq,
      integral_indicator (measurableSet_radonEllipsoidRadiusDomain j (s * p ^ 2)),
      setIntegral_congr_set (radonEllipsoidRadiusDomain_ae_eq_openRadDom hj hs hp_pos),
      hind_chg, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_volterraSlice j a b p) fun ω _ ↦ ?_
    push_cast; ring
  have hKc : ContinuousOn (ellipsoidFourierKernelHigh n j s ‖ξ‖) (volterraTriangle j a b) :=
    (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh n hj hs ha 0 ‖ξ‖).continuousOn
  have hα : (-1 : ℝ) < (((n : ℝ) - 3) / 2) := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr2 := (memLp_generalizedAbelOperator hj hab.le hα hKc
    ((memLp_partialFourierSlice_re (by omega : 1 ≤ n) a b hf ξ).ae_eq
      (hslice_eq.symm.mono fun _ h ↦ congrArg Complex.re h))).1
  have hi2 := (memLp_generalizedAbelOperator hj hab.le hα hKc
    ((memLp_partialFourierSlice_im (by omega : 1 ≤ n) a b hf ξ).ae_eq
      (hslice_eq.symm.mono fun _ h ↦ congrArg Complex.im h))).1
  have h1 := complex_mul_partialFourierSlice_re_im (by omega : 1 ≤ n) hj
    (c := s ^ (((n : ℝ) - 2) / 2))
    (W := fun q ↦ ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ (((n : ℝ) - 3) / 2) *
      ellipsoidFourierKernelHigh n j s ‖ξ‖ q)
    hslice_eq hmain hr2 hi2
  refine ⟨h1.1.mono fun p hp ↦ ?_, h1.2.mono fun p hp ↦ ?_⟩ <;>
    simpa [generalizedAbelOperator_apply] using hp

end Papers.arxiv_2306_08180

end
end
