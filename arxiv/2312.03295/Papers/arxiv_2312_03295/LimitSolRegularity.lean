module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, Dongseok Lee, "Singular Layer Physics-Informed Neural Network Method for
   Convection-Dominated Boundary Layer Problems in Two Dimensions", arXiv:2312.03295,
   https://arxiv.org/abs/2312.03295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2312_03295.Compatibility

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularity, Boundary Behavior, and `L²` Bounds of the Outer Limit Solution

Formalizes continuity up to the closure, `C²` interior regularity, upper- and lower-boundary
trace identities, the first-order PDE `-u⁰_y = f`, the Cartesian Laplacian decomposition
`Δ u = ∂_x² u + ∂_y² u`, and uniform / `L²` bounds on `∇ u⁰` and `Δ u⁰` for the outer limit
solution `u⁰(x, y) = ∫_y^{C_u(x)} f(x, s) ds` on the elliptical domain `Ω`.

## Main declarations

* `limitSol_continuousOn_closure`: `u⁰` is continuous on `closure (ellipseOmega A B)`.
* `limitSol_contDiffOn_two`: `u⁰` is `C²` on the open elliptical domain `Ω`.
* `limitSol_eq_zero_upper`, `limitSol_on_ellipseBoundary`, `limitSol_on_ellipseBoundary_upper`:
  vanishing of `u⁰` on the upper semi-ellipse `Γ_+` and trace matching `u⁰ = -v⁰` along the
  ellipse boundary `(A cos τ, B sin τ)`.
* `partialY_limitSol`: fundamental theorem of calculus identity `∂_y u⁰ = -f`.
* `laplacian_eq_partialXX_add_partialYY`: `Δ u = ∂_x² u + ∂_y² u` for `C²` functions on `ℝ²`.
* `limitSol_grad_bdd`, `limitSol_laplacian_bdd`: uniform bounds on `‖∇ u⁰‖` and `|Δ u⁰|` on `Ω`
  under `f ∈ C³` and `SatisfiesCompatibility A 2 f`.
* `memLp_grad_limitSol`, `memLp_laplacian_limitSol`: `L²(Ω)` membership of `∇ u⁰` and `Δ u⁰`.

## Source correspondence

Corresponds to the limit problem and regularity properties of `u⁰` in `\eqref{limit equation}`,
`\eqref{limit solution}`, and `Appendix.tex:18-30, 96-101` of `arXiv:2312.03295`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped ENNReal Topology Gradient Interval

/-! ### Continuity, Interior Regularity, and Boundary Traces of `u⁰` -/

private lemma limitSol_eq_scaled_integral (A B : ℝ) (f : E2 → ℝ) (p : E2) :
    limitSol A B f p =
      (upperBoundary A B (p 0) - p 1) *
        ∫ t in (0 : ℝ)..1, f (mkE2 (p 0) (p 1 + t * (upperBoundary A B (p 0) - p 1))) := by
  rw [limitSol_apply]
  let c := upperBoundary A B (p 0) - p 1
  by_cases hc : c = 0
  · have heq : upperBoundary A B (p 0) = p 1 := sub_eq_zero.mp hc
    simp [heq]
  · have hre : (fun t : ℝ ↦ f (mkE2 (p 0) (p 1 + t * c))) =
        fun t : ℝ ↦ f (mkE2 (p 0) (c * t + p 1)) := by
      ext t; ring_nf
    rw [hre, intervalIntegral.integral_comp_mul_add (fun s ↦ f (mkE2 (p 0) s)) hc (p 1)]
    simp only [mul_zero, zero_add, mul_one, c, sub_add_cancel, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- The outer limit solution `u⁰` is continuous on the closure of the elliptical domain `Ω`. -/
lemma limitSol_continuousOn_closure {A B : ℝ} {f : E2 → ℝ} (hf : Continuous f) :
    ContinuousOn (limitSol A B f) (closure (ellipseOmega A B : Set E2)) := by
  have heq : limitSol A B f = fun p : E2 ↦
      (upperBoundary A B (p 0) - p 1) *
        ∫ t in (0 : ℝ)..1, f (mkE2 (p 0) (p 1 + t * (upperBoundary A B (p 0) - p 1))) :=
    funext (limitSol_eq_scaled_integral A B f)
  rw [heq]
  have hp0 : Continuous (fun p : E2 ↦ p 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hp1 : Continuous (fun p : E2 ↦ p 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hCu : Continuous (fun p : E2 ↦ upperBoundary A B (p 0)) := by
    simp only [upperBoundary_apply]
    exact continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub ((hp0.pow 2).div_const _)))
  have hinner : ContDiff ℝ 0 (fun q : E2 × ℝ ↦
      f (mkE2 (q.1 0) (q.1 1 + q.2 * (upperBoundary A B (q.1 0) - q.1 1)))) := by
    rw [contDiff_zero]
    have hq0 : Continuous (fun q : E2 × ℝ ↦ q.1 0) := hp0.comp continuous_fst
    have hq1 : Continuous (fun q : E2 × ℝ ↦ q.1 1) := hp1.comp continuous_fst
    have hqCu : Continuous (fun q : E2 × ℝ ↦ upperBoundary A B (q.1 0)) := hCu.comp continuous_fst
    exact hf.comp (continuous_mkE2.comp (hq0.prodMk
      (hq1.add (continuous_snd.mul (hqCu.sub hq1)))))
  have hint : Continuous (fun p : E2 ↦
      ∫ t in (0 : ℝ)..1, f (mkE2 (p 0) (p 1 + t * (upperBoundary A B (p 0) - p 1)))) :=
    hinner.parametric_intervalIntegral.continuous
  exact ((hCu.sub hp1).mul hint).continuousOn

private lemma contDiffOn_upperBoundary {A B : ℝ} (hA : 0 < A) {N : ℕ∞} :
    ContDiffOn ℝ N (upperBoundary A B) (Ioo (-A) A) := by
  have hrad : ContDiffOn ℝ N (fun x : ℝ ↦ 1 - x ^ 2 / A ^ 2) (Ioo (-A) A) :=
    (contDiff_const.sub ((contDiff_id.pow 2).div_const _)).contDiffOn
  have hpos : ∀ x ∈ Ioo (-A) A, 1 - x ^ 2 / A ^ 2 ≠ 0 := fun x hx ↦ by
    have hlt : x ^ 2 < A ^ 2 := by nlinarith [hx.1, hx.2]
    have hdiv : x ^ 2 / A ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hA)).mpr hlt
    linarith
  have heq : upperBoundary A B = fun x ↦ B * Real.sqrt (1 - x ^ 2 / A ^ 2) :=
    funext (upperBoundary_apply A B)
  rw [heq]
  exact contDiffOn_const.mul (hrad.sqrt hpos)

/-- On the open elliptical domain `Ω`, `u⁰` is `C²` whenever `f ∈ C²`. -/
lemma limitSol_contDiffOn_two {A B : ℝ} (hA : 0 < A) {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiffOn ℝ 2 (limitSol A B f) (ellipseOmega A B : Set E2) := by
  have heq : limitSol A B f = fun p : E2 ↦
      (upperBoundary A B (p 0) - p 1) *
        ∫ t in (0 : ℝ)..1, f (mkE2 (p 0) (p 1 + t * (upperBoundary A B (p 0) - p 1))) :=
    funext (limitSol_eq_scaled_integral A B f)
  rw [heq]
  have hp0 : ContDiff ℝ 2 (fun p : E2 ↦ p 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ 2 (fun p : E2 ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have hmap : MapsTo (fun p : E2 ↦ p 0) (ellipseOmega A B : Set E2) (Ioo (-A) A) := by
    intro p hp
    rw [mem_ellipseOmega_iff] at hp
    have hy : 0 ≤ (p 1) ^ 2 / B ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hx : (p 0) ^ 2 / A ^ 2 < 1 := by linarith
    have hx2 : (p 0) ^ 2 < A ^ 2 := (div_lt_one (sq_pos_of_pos hA)).mp hx
    exact ⟨by nlinarith, by nlinarith⟩
  have hCu : ContDiffOn ℝ 2 (fun p : E2 ↦ upperBoundary A B (p 0)) (ellipseOmega A B : Set E2) :=
    (contDiffOn_upperBoundary hA).comp hp0.contDiffOn hmap
  have hinner : ContDiffOn ℝ 2
      (fun q : E2 × ℝ ↦ f (mkE2 (q.1 0) (q.1 1 + q.2 * (upperBoundary A B (q.1 0) - q.1 1))))
      ((ellipseOmega A B : Set E2) ×ˢ [[(0 : ℝ), 1]]) := by
    have hfst : MapsTo Prod.fst ((ellipseOmega A B : Set E2) ×ˢ [[(0 : ℝ), 1]])
        (ellipseOmega A B : Set E2) := fun q hq ↦ hq.1
    have hq0 := hp0.contDiffOn.comp contDiffOn_fst hfst
    have hq1 := hp1.contDiffOn.comp contDiffOn_fst hfst
    have hqCu := hCu.comp contDiffOn_fst hfst
    exact hf.contDiffOn.comp
      (prodToE2CLE.contDiff.contDiffOn.comp (hq0.prodMk
        (hq1.add (contDiffOn_snd.mul (hqCu.sub hq1)))) (mapsTo_univ _ _))
      (mapsTo_univ _ _)
  have hint : ContDiffOn ℝ 2 (fun p : E2 ↦
      ∫ t in (0 : ℝ)..1, f (mkE2 (p 0) (p 1 + t * (upperBoundary A B (p 0) - p 1))))
      (ellipseOmega A B : Set E2) :=
    hinner.parametric_intervalIntegral (ellipseOmega A B).isOpen
  exact (hCu.sub hp1.contDiffOn).mul hint

/-- The outer limit solution `u⁰` vanishes on the upper semi-ellipse `∂Ω ∩ {y ≥ 0}`. -/
lemma limitSol_eq_zero_upper {A B : ℝ} (hB : 0 < B) (f : E2 → ℝ) {p : E2}
    (hp : p ∈ frontier (ellipseOmega A B : Set E2)) (hy : 0 ≤ p 1) :
    limitSol A B f p = 0 := by
  have hclosed : IsClosed {q : E2 | (q 0) ^ 2 / A ^ 2 + (q 1) ^ 2 / B ^ 2 ≤ 1} := by
    have h0 : Continuous (fun q : E2 ↦ q 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun q : E2 ↦ q 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact isClosed_le (((h0.pow 2).div_const _).add ((h1.pow 2).div_const _)) continuous_const
  have hsub : (ellipseOmega A B : Set E2) ⊆
      {q : E2 | (q 0) ^ 2 / A ^ 2 + (q 1) ^ 2 / B ^ 2 ≤ 1} := fun q hq ↦
    le_of_lt ((mem_ellipseOmega_iff A B q).mp hq)
  have hle : (p 0) ^ 2 / A ^ 2 + (p 1) ^ 2 / B ^ 2 ≤ 1 :=
    (closure_minimal hsub hclosed) hp.1
  have hnotlt : ¬((p 0) ^ 2 / A ^ 2 + (p 1) ^ 2 / B ^ 2 < 1) := by
    intro hlt
    exact hp.2 (by rw [(ellipseOmega A B).isOpen.interior_eq]; exact hlt)
  have heq1 : (p 0) ^ 2 / A ^ 2 + (p 1) ^ 2 / B ^ 2 = 1 := le_antisymm hle (not_lt.mp hnotlt)
  have hCu : upperBoundary A B (p 0) = p 1 := by
    rw [upperBoundary_apply]
    have hsub1 : 1 - (p 0) ^ 2 / A ^ 2 = (p 1 / B) ^ 2 := by
      rw [div_pow]; linarith
    rw [hsub1, Real.sqrt_sq (div_nonneg hy hB.le), mul_div_cancel₀ _ hB.ne']
  rw [limitSol_apply, hCu, intervalIntegral.integral_same]

/-- Along the parameterized ellipse boundary `(A cos τ, B sin τ)`, `u⁰` equals `-v⁰(τ)`. -/
lemma limitSol_on_ellipseBoundary (A B : ℝ) (f : E2 → ℝ) (τ : ℝ) :
    limitSol A B f (mkE2 (A * Real.cos τ) (B * Real.sin τ)) = -boundaryTrace A B f τ := by
  rw [boundaryTrace_apply, neg_neg]

/-- Along the upper semi-ellipse `τ ∈ [0, π]`, `u⁰(A cos τ, B sin τ) = 0`. -/
lemma limitSol_on_ellipseBoundary_upper {A B : ℝ} (hA : 0 < A) (f : E2 → ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc 0 Real.pi) :
    limitSol A B f (mkE2 (A * Real.cos τ) (B * Real.sin τ)) = 0 := by
  have hsin : 0 ≤ Real.sin τ := Real.sin_nonneg_of_mem_Icc hτ
  have hCu : upperBoundary A B (A * Real.cos τ) = B * Real.sin τ := by
    rw [upperBoundary_apply]
    have hsq : 1 - (A * Real.cos τ) ^ 2 / A ^ 2 = (Real.sin τ) ^ 2 := by
      have hA0 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA.ne'
      rw [mul_pow, mul_div_cancel_left₀ _ hA0]
      linarith [Real.sin_sq_add_cos_sq τ]
    rw [hsq, Real.sqrt_sq hsin]
  rw [limitSol_apply, mkE2_apply_zero, mkE2_apply_one, hCu, intervalIntegral.integral_same]

/-- Fundamental theorem of calculus for `u⁰`: `∂_y u⁰ = -f`. -/
lemma partialY_limitSol {A B : ℝ} {f : E2 → ℝ} (hf : Continuous f) (p : E2) :
    partialY (limitSol A B f) p = -f p := by
  rw [partialY_apply]
  have hfn : (fun y ↦ limitSol A B f (mkE2 (p 0) y)) =
      fun y ↦ -(∫ s in upperBoundary A B (p 0)..y, f (mkE2 (p 0) s)) := by
    ext y
    rw [limitSol_apply, mkE2_apply_zero, mkE2_apply_one, intervalIntegral.integral_symm]
  rw [hfn]
  have hcont : Continuous (fun s ↦ f (mkE2 (p 0) s)) :=
    hf.comp (continuous_mkE2.comp (continuous_const.prodMk continuous_id))
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable (upperBoundary A B (p 0)) (p 1))
    (hcont.stronglyMeasurableAtFilter volume (𝓝 (p 1))) hcont.continuousAt).neg
  simpa [mkE2_eta] using hd.deriv

/-! ### Derivatives, Laplacian Decomposition, and Uniform / `L²` Bounds on `u⁰` -/

private lemma hasDerivAt_upperBoundary {A B x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hx : x ∈ Ioo (-A) A) :
    HasDerivAt (upperBoundary A B) (-(B ^ 2 / A ^ 2) * (x / upperBoundary A B x)) x := by
  have hrad_pos : 0 < 1 - x ^ 2 / A ^ 2 := by
    have hlt : x ^ 2 < A ^ 2 := by nlinarith [hx.1, hx.2]
    linarith [(div_lt_one (sq_pos_of_pos hA)).mpr hlt]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / A ^ 2) (-(2 * x / A ^ 2)) x := by
    have hsq := ((hasDerivAt_pow 2 x).div_const (A ^ 2)).const_sub 1
    simpa [Nat.cast_ofNat] using hsq
  have h2 := (h1.sqrt hrad_pos.ne').const_mul B
  have heq : B * (-(2 * x / A ^ 2) / (2 * Real.sqrt (1 - x ^ 2 / A ^ 2))) =
      -(B ^ 2 / A ^ 2) * (x / upperBoundary A B x) := by
    rw [upperBoundary_apply]
    have hsq0 : Real.sqrt (1 - x ^ 2 / A ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    field_simp [hA.ne', hB.ne', hsq0]
  rw [show upperBoundary A B = fun t ↦ B * Real.sqrt (1 - t ^ 2 / A ^ 2) from
    funext (upperBoundary_apply A B)]
  exact heq ▸ h2

private lemma hasDerivAt_limitSol_x {A B x y : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hx : x ∈ Ioo (-A) A) {f : E2 → ℝ} (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun t ↦ limitSol A B f (mkE2 t y))
      (-(B ^ 2 / A ^ 2) * x * (f (mkE2 x (upperBoundary A B x)) / upperBoundary A B x) +
        limitSol A B (partialX f) (mkE2 x y)) x := by
  let H : ℝ × ℝ → ℝ := fun q ↦ ∫ s in y..q.2, f (mkE2 q.1 s)
  have hH_scaled : H = fun q : ℝ × ℝ ↦
      (q.2 - y) * ∫ t in (0 : ℝ)..1, f (mkE2 q.1 (y + t * (q.2 - y))) := by
    ext ⟨x', u'⟩
    dsimp only [H]
    by_cases hc : u' - y = 0
    · have heq : u' = y := sub_eq_zero.mp hc
      simp [heq]
    · have hre : (fun t : ℝ ↦ f (mkE2 x' (y + t * (u' - y)))) =
          fun t : ℝ ↦ f (mkE2 x' ((u' - y) * t + y)) := by ext t; ring_nf
      rw [hre, intervalIntegral.integral_comp_mul_add (fun s ↦ f (mkE2 x' s)) hc y]
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hH_cd : ContDiff ℝ 1 H := by
    rw [hH_scaled]
    have hinner : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
        f (mkE2 q.1.1 (y + q.2 * (q.1.2 - y)))) :=
      hf.comp (prodToE2CLE.contDiff.comp
        ((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_const.add (contDiff_snd.mul ((contDiff_snd.comp contDiff_fst).sub
            contDiff_const)))))
    exact (contDiff_snd.sub contDiff_const).mul hinner.parametric_intervalIntegral
  have hCu_d := hasDerivAt_upperBoundary hA hB hx
  have hH_fd := (hH_cd.differentiable (by simp) (x, upperBoundary A B x)).hasFDerivAt
  have hcomp := hH_fd.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk hCu_d)
  have h10 : fderiv ℝ H (x, upperBoundary A B x) (1, 0) =
      limitSol A B (partialX f) (mkE2 x y) := by
    have hd := hH_fd.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (upperBoundary A B x)))
    have hF : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ f (mkE2 q.1 q.2)) :=
      hf.comp prodToE2CLE.contDiff
    have hdi := deriv_intervalIntegral_of_contDiff (a := y) (b := upperBoundary A B x) hF x
    have hpx_eq : ∀ s, deriv (fun t ↦ f (mkE2 t s)) x = partialX f (mkE2 x s) := fun s ↦ by
      rw [partialX_apply, mkE2_apply_zero, mkE2_apply_one]
    rw [← hd.deriv]
    simpa [H, Function.comp_def, hpx_eq, limitSol_apply, mkE2_apply_zero, mkE2_apply_one] using hdi
  have h01 : fderiv ℝ H (x, upperBoundary A B x) (0, 1) = f (mkE2 x (upperBoundary A B x)) := by
    have hd := hH_fd.comp_hasDerivAt (upperBoundary A B x)
      ((hasDerivAt_const (upperBoundary A B x) x).prodMk (hasDerivAt_id' (upperBoundary A B x)))
    have hcont : Continuous (fun s ↦ f (mkE2 x s)) :=
      hf.continuous.comp (continuous_mkE2.comp (continuous_const.prodMk continuous_id))
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable y (upperBoundary A B x))
      (hcont.stronglyMeasurableAtFilter volume (𝓝 (upperBoundary A B x))) hcont.continuousAt
    rw [← hd.deriv]
    simpa [H, Function.comp_def] using hftc.deriv
  have hdec : ((1 : ℝ), -(B ^ 2 / A ^ 2) * (x / upperBoundary A B x)) =
      ((1 : ℝ), (0 : ℝ)) + (-(B ^ 2 / A ^ 2) * (x / upperBoundary A B x)) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hfun_eq : (fun t ↦ limitSol A B f (mkE2 t y)) = fun t ↦ H (t, upperBoundary A B t) := by
    ext t; simp [H, limitSol_apply, mkE2_apply_zero, mkE2_apply_one]
  rw [hfun_eq]
  rw [hdec, map_add, map_smul, smul_eq_mul, h10, h01] at hcomp
  have hring : limitSol A B (partialX f) (mkE2 x y) +
      -(B ^ 2 / A ^ 2) * (x / upperBoundary A B x) * f (mkE2 x (upperBoundary A B x)) =
      -(B ^ 2 / A ^ 2) * x * (f (mkE2 x (upperBoundary A B x)) / upperBoundary A B x) +
        limitSol A B (partialX f) (mkE2 x y) := by ring
  exact hring ▸ hcomp

private lemma mem_closedBall_mkE2 {A B x y : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hx : |x| ≤ A) (hy : |y| ≤ B) :
    mkE2 x y ∈ Metric.closedBall (0 : E2) (A + B + 1) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx2 : x ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy2 : y ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hsq : ‖mkE2 x y‖ ^ 2 ≤ (A + B + 1) ^ 2 := by
    rw [mkE2_norm_sq]; nlinarith
  nlinarith [norm_nonneg (mkE2 x y)]

private lemma ellipseOmega_x_mem_Ioo {A B : ℝ} (hA : 0 < A) {p : E2}
    (hp : p ∈ (ellipseOmega A B : Set E2)) : p 0 ∈ Ioo (-A) A := by
  have hmem := (mem_ellipseOmega_iff A B p).mp hp
  have hy : 0 ≤ (p 1) ^ 2 / B ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hx2 : (p 0) ^ 2 < A ^ 2 := (div_lt_one (sq_pos_of_pos hA)).mp (by linarith)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma abs_limitSol_le_of_bound {A B M : ℝ} (hA : 0 < A) (hB : 0 < B) (hM : 0 ≤ M)
    {g : E2 → ℝ} (hg : ∀ q ∈ Metric.closedBall (0 : E2) (A + B + 1), ‖g q‖ ≤ M)
    {p : E2} (hp : p ∈ (ellipseOmega A B : Set E2)) :
    |limitSol A B g p| ≤ (2 * B) * M := by
  rw [limitSol_apply]
  have hx := ellipseOmega_x_mem_Ioo hA hp
  have hyIcc := ellipseOmega_y_mem_Icc hB hp
  have hCu_le : upperBoundary A B (p 0) ≤ B := by
    rw [upperBoundary_apply]
    have hsq : Real.sqrt (1 - (p 0) ^ 2 / A ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith [div_nonneg (sq_nonneg (p 0)) (sq_nonneg A)]
    nlinarith
  have hCu_nonneg : 0 ≤ upperBoundary A B (p 0) := by
    rw [upperBoundary_apply]; positivity
  have hlen : |upperBoundary A B (p 0) - p 1| ≤ 2 * B := by
    rw [abs_le]; constructor <;> linarith [hyIcc.1, hyIcc.2]
  have hle_y : p 1 ≤ upperBoundary A B (p 0) := by
    have hmem := (mem_ellipseOmega_iff A B p).mp hp
    have hsq : (p 1 / B) ^ 2 ≤ 1 - (p 0) ^ 2 / A ^ 2 := by rw [div_pow]; linarith
    have hmul := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) hB.le
    rw [upperBoundary_apply]
    rwa [mul_div_cancel₀ _ hB.ne'] at hmul
  have hbd : ∀ s ∈ uIoc (p 1) (upperBoundary A B (p 0)), ‖g (mkE2 (p 0) s)‖ ≤ M := fun s hs ↦ by
    have hs' := uIoc_subset_uIcc hs
    rw [uIcc_of_le hle_y] at hs'
    have hsIcc : s ∈ Icc (-B) B := ⟨hyIcc.1.trans hs'.1, hs'.2.trans hCu_le⟩
    exact hg _ (mem_closedBall_mkE2 hA hB (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) (abs_le.mpr hsIcc))
  calc
    |∫ s in p 1..upperBoundary A B (p 0), g (mkE2 (p 0) s)| =
        ‖∫ s in p 1..upperBoundary A B (p 0), g (mkE2 (p 0) s)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ M * |upperBoundary A B (p 0) - p 1| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ ≤ M * (2 * B) := mul_le_mul_of_nonneg_left hlen hM
    _ = (2 * B) * M := mul_comm _ _

/-- Uniform bound on `‖∇ u⁰‖` on `ellipseOmega A B` under `ContDiff ℝ 3 f` and
`SatisfiesCompatibility A 2 f`. -/
theorem limitSol_grad_bdd {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {f : E2 → ℝ}
    (hf : ContDiff ℝ 3 f) (hcomp : SatisfiesCompatibility A 2 f) :
    ∃ C ≥ 0, ∀ p ∈ (ellipseOmega A B : Set E2), ‖∇ (limitSol A B f) p‖ ≤ C := by
  have hcomp0 : SatisfiesCompatibility A 0 f := fun α β h ↦
    (satisfiesCompatibility_iff A 2 f).mp hcomp α β (by omega)
  obtain ⟨C₁, hC₁0, hC₁⟩ := compatibility_lemma hA hB (γ := 1) le_rfl
    (hf.of_le (by norm_num)) hcomp0
  have hf_px : ContDiff ℝ 2 (partialX f) := by
    have h1 := contDiff_iteratedPartialXY (N := 3) (α := 1) (β := 0) (by omega) hf
    have heq : partialX f = iteratedPartialXY f 1 0 := funext fun p ↦
      (iteratedPartialXY_one_zero f p).symm
    simpa [heq] using h1
  have hcomp_bar : IsCompact (Metric.closedBall (0 : E2) (A + B + 1)) :=
    isCompact_closedBall 0 (A + B + 1)
  obtain ⟨Cf, hCf⟩ := hcomp_bar.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨Cfx, hCfx⟩ := hcomp_bar.exists_bound_of_continuousOn hf_px.continuous.continuousOn
  have hCf' : ∀ p ∈ (ellipseOmega A B : Set E2), |f p| ≤ max Cf 0 := fun p hp ↦ by
    have hx := ellipseOmega_x_mem_Ioo hA hp
    have hy := ellipseOmega_y_mem_Icc hB hp
    have hmem : p ∈ Metric.closedBall (0 : E2) (A + B + 1) := by
      rw [← mkE2_eta p]
      exact mem_closedBall_mkE2 hA hB (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) (abs_le.mpr hy)
    simpa [Real.norm_eq_abs] using (hCf p hmem).trans (le_max_left Cf 0)
  let Mx := (B ^ 2 / A ^ 2) * A * C₁ + (2 * B) * max Cfx 0
  let My := max Cf 0
  have hMx0 : 0 ≤ Mx := add_nonneg (by positivity) (mul_nonneg (by positivity) (le_max_right _ _))
  have hMy0 : 0 ≤ My := le_max_right _ _
  refine ⟨Mx + My, add_nonneg hMx0 hMy0, fun p hp ↦ ?_⟩
  have hx := ellipseOmega_x_mem_Ioo hA hp
  have hcd2 := (limitSol_contDiffOn_two (B := B) hA (hf.of_le (by norm_num))).contDiffAt
    ((ellipseOmega A B).isOpen.mem_nhds hp)
  have hdiff : DifferentiableAt ℝ (limitSol A B f) p := hcd2.differentiableAt (by simp)
  have hgx : (∇ (limitSol A B f) p) 0 = partialX (limitSol A B f) p := by
    rw [partialX_eq_fderiv hdiff, gradient]
    have h1 : fderiv ℝ (limitSol A B f) p (mkE2 1 0) =
        ⟪(InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (limitSol A B f) p), mkE2 1 0⟫_ℝ := by
      rw [InnerProductSpace.toDual_symm_apply]
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [mkE2_apply_zero, mkE2_apply_one]
  have hgy : (∇ (limitSol A B f) p) 1 = partialY (limitSol A B f) p := by
    rw [partialY_eq_fderiv hdiff, gradient]
    have h1 : fderiv ℝ (limitSol A B f) p (mkE2 0 1) =
        ⟪(InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (limitSol A B f) p), mkE2 0 1⟫_ℝ := by
      rw [InnerProductSpace.toDual_symm_apply]
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [mkE2_apply_zero, mkE2_apply_one]
  have hpx_val : partialX (limitSol A B f) p =
      -(B ^ 2 / A ^ 2) * p 0 *
        (f (mkE2 (p 0) (upperBoundary A B (p 0))) / upperBoundary A B (p 0)) +
      limitSol A B (partialX f) p := by
    rw [partialX_apply]
    have hd := (hasDerivAt_limitSol_x (y := p 1) hA hB hx (hf.of_le (by norm_num))).deriv
    rwa [mkE2_eta] at hd
  have hpx_le : |partialX (limitSol A B f) p| ≤ Mx := by
    rw [hpx_val]
    have ht1 : |-(B ^ 2 / A ^ 2) * p 0 *
        (f (mkE2 (p 0) (upperBoundary A B (p 0))) / upperBoundary A B (p 0))| ≤
        (B ^ 2 / A ^ 2) * A * C₁ := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos (sq_pos_of_pos hB) (sq_pos_of_pos hA))]
      have habsx : |p 0| ≤ A := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
      have hratio : |f (mkE2 (p 0) (upperBoundary A B (p 0))) / upperBoundary A B (p 0)| ≤ C₁ := by
        simpa using hC₁ (p 0) hx
      exact mul_le_mul (mul_le_mul_of_nonneg_left habsx (by positivity)) hratio (abs_nonneg _)
        (by positivity)
    have ht2 : |limitSol A B (partialX f) p| ≤ (2 * B) * max Cfx 0 :=
      abs_limitSol_le_of_bound hA hB (le_max_right _ _)
        (fun q hq ↦ (hCfx q hq).trans (le_max_left Cfx 0)) hp
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have hpy_le : |partialY (limitSol A B f) p| ≤ My := by
    rw [partialY_limitSol hf.continuous p, abs_neg]
    exact hCf' p hp
  have hnorm_sq : ‖∇ (limitSol A B f) p‖ ^ 2 ≤ (Mx + My) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hgx, hgy]
    have h1 : (partialX (limitSol A B f) p) ^ 2 ≤ Mx ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpx_le 2
    have h2 : (partialY (limitSol A B f) p) ^ 2 ≤ My ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpy_le 2
    nlinarith
  nlinarith [norm_nonneg (∇ (limitSol A B f) p)]

/-- Cartesian Laplacian decomposition `Δ u = ∂_x² u + ∂_y² u` at any `C²` point of `ℝ²`. -/
lemma laplacian_eq_partialXX_add_partialYY {u : E2 → ℝ} {p : E2}
    (hu : ContDiffAt ℝ 2 u p) :
    Δ u p = partialX (partialX u) p + partialY (partialY u) p := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 2) ℝ)) p
  rw [hlap, Fin.sum_univ_two]
  have hb0 : (EuclideanSpace.basisFun (Fin 2) ℝ) 0 = mkE2 1 0 := by
    ext i; fin_cases i <;> simp [mkE2_apply_zero, mkE2_apply_one, EuclideanSpace.basisFun_apply]
  have hb1 : (EuclideanSpace.basisFun (Fin 2) ℝ) 1 = mkE2 0 1 := by
    ext i; fin_cases i <;> simp [mkE2_apply_zero, mkE2_apply_one, EuclideanSpace.basisFun_apply]
  rw [hb0, hb1]
  have hu1_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q :=
    (hu.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  have hpx_ev : partialX u =ᶠ[𝓝 p] fun q ↦ fderiv ℝ u q (mkE2 1 0) :=
    hu1_ev.mono fun q hq ↦ partialX_eq_fderiv hq
  have hpy_ev : partialY u =ᶠ[𝓝 p] fun q ↦ fderiv ℝ u q (mkE2 0 1) :=
    hu1_ev.mono fun q hq ↦ partialY_eq_fderiv hq
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdf' : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) (mkE2 (p 0) (p 1)) := by
    simpa [mkE2_eta] using hdf.hasFDerivAt
  let ev0 : (E2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (mkE2 1 0)
  let ev1 : (E2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (mkE2 0 1)
  have hp : mkE2 (p 0) (p 1) = p := mkE2_eta p
  have hxx : partialX (partialX u) p = iteratedFDeriv ℝ 2 u p ![mkE2 1 0, mkE2 1 0] := by
    rw [partialX_apply, iteratedFDeriv_two_apply]
    have heq_x : (fun x ↦ partialX u (mkE2 x (p 1))) =ᶠ[𝓝 (p 0)]
        fun x ↦ fderiv ℝ u (mkE2 x (p 1)) (mkE2 1 0) := by
      have hcont : ContinuousAt (fun x ↦ mkE2 x (p 1)) (p 0) :=
        (continuous_mkE2.comp (continuous_id.prodMk continuous_const)).continuousAt
      exact hpx_ev.comp_tendsto (by simpa [hp] using hcont.tendsto)
    rw [heq_x.deriv_eq]
    have hd1 := hdf'.comp_hasDerivAt (p 0) (hasDerivAt_mkE2_left (p 0) (p 1))
    exact (ev0.hasFDerivAt.comp_hasDerivAt (p 0) hd1).deriv
  have hyy : partialY (partialY u) p = iteratedFDeriv ℝ 2 u p ![mkE2 0 1, mkE2 0 1] := by
    rw [partialY_apply, iteratedFDeriv_two_apply]
    have heq_y : (fun y ↦ partialY u (mkE2 (p 0) y)) =ᶠ[𝓝 (p 1)]
        fun y ↦ fderiv ℝ u (mkE2 (p 0) y) (mkE2 0 1) := by
      have hcont : ContinuousAt (fun y ↦ mkE2 (p 0) y) (p 1) :=
        (continuous_mkE2.comp (continuous_const.prodMk continuous_id)).continuousAt
      exact hpy_ev.comp_tendsto (by simpa [hp] using hcont.tendsto)
    rw [heq_y.deriv_eq]
    have hd1 := hdf'.comp_hasDerivAt (p 1) (hasDerivAt_mkE2_right (p 0) (p 1))
    exact (ev1.hasFDerivAt.comp_hasDerivAt (p 1) hd1).deriv
  rw [hxx, hyy]

/-- Uniform bound on `|Δ u⁰|` on `ellipseOmega A B` under `ContDiff ℝ 3 f` and
`SatisfiesCompatibility A 2 f`. -/
theorem limitSol_laplacian_bdd {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {f : E2 → ℝ}
    (hf : ContDiff ℝ 3 f) (hcomp : SatisfiesCompatibility A 2 f) :
    ∃ C ≥ 0, ∀ p ∈ (ellipseOmega A B : Set E2), |Δ (limitSol A B f) p| ≤ C := by
  have hpx_cd : ContDiff ℝ 2 (partialX f) := by
    have h1 := contDiff_iteratedPartialXY (N := 3) (α := 1) (β := 0) (by omega) hf
    have heq : partialX f = iteratedPartialXY f 1 0 := funext fun p ↦
      (iteratedPartialXY_one_zero f p).symm
    simpa [heq] using h1
  have hpy_cd : ContDiff ℝ 2 (partialY f) := by
    have h1 := contDiff_iteratedPartialXY (N := 3) (α := 0) (β := 1) (by omega) hf
    have heq : partialY f = iteratedPartialXY f 0 1 := funext fun p ↦
      (iteratedPartialXY_zero_one f p).symm
    simpa [heq] using h1
  have hpxx_cd : ContDiff ℝ 1 (partialX (partialX f)) := by
    have h1 := contDiff_iteratedPartialXY (N := 3) (α := 2) (β := 0) (by omega) hf
    have heq : partialX (partialX f) = iteratedPartialXY f 2 0 := by
      ext p
      have h10 : partialX f = iteratedPartialXY f 1 0 := funext fun q ↦
        (iteratedPartialXY_one_zero f q).symm
      rw [h10, partialX_iteratedPartialXY]
    simpa [heq] using h1
  obtain ⟨C3, hC30, hC3⟩ := compatibility_lemma hA hB (γ := 3) (by omega) hf hcomp
  have hcomp_px : SatisfiesCompatibility A 0 (partialX f) := fun α β h ↦ by
    have hα : α = 0 := by omega
    have hβ : β = 0 := by omega
    subst hα; subst hβ
    have hv := (satisfiesCompatibility_iff A 2 f).mp hcomp 1 0 (by omega)
    simpa [iteratedPartialXY_zero_zero, iteratedPartialXY_one_zero] using hv
  obtain ⟨Cx1, hCx10, hCx1⟩ := compatibility_lemma hA hB (γ := 1) le_rfl
    (hpx_cd.of_le (by norm_num)) hcomp_px
  have hcomp_py : SatisfiesCompatibility A 1 (partialY f) := fun α β h ↦ by
    have heq : iteratedPartialXY (partialY f) α β = iteratedPartialXY f α (β + 1) := by
      ext p
      rw [iteratedPartialXY_apply, iteratedPartialXY_apply]
      congr 1
      ext x
      have hfn : (fun y ↦ partialY f (mkE2 x y)) = deriv (fun y ↦ f (mkE2 x y)) := by
        ext y; rw [partialY_apply, mkE2_apply_zero, mkE2_apply_one]
      rw [hfn, ← iteratedDeriv_succ']
    rw [heq]
    exact (satisfiesCompatibility_iff A 2 f).mp hcomp α (β + 1) (by omega)
  obtain ⟨Cy2, hCy20, hCy2⟩ := compatibility_lemma hA hB (γ := 2) (by omega) hpy_cd hcomp_py
  have hcomp_bar : IsCompact (Metric.closedBall (0 : E2) (A + B + 1)) :=
    isCompact_closedBall 0 (A + B + 1)
  obtain ⟨Cxx, hCxx⟩ := hcomp_bar.exists_bound_of_continuousOn hpxx_cd.continuous.continuousOn
  obtain ⟨Cy, hCy⟩ := hcomp_bar.exists_bound_of_continuousOn hpy_cd.continuous.continuousOn
  let K := (B ^ 4 / A ^ 2) * C3 + 2 * (B ^ 2 / A ^ 2) * A * Cx1 +
    (B ^ 4 / A ^ 4) * A ^ 2 * Cy2 + (2 * B) * max Cxx 0 + max Cy 0
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, fun p hp ↦ ?_⟩
  have hx := ellipseOmega_x_mem_Ioo hA hp
  have hcd2 := (limitSol_contDiffOn_two (B := B) hA (hf.of_le (by norm_num))).contDiffAt
    ((ellipseOmega A B).isOpen.mem_nhds hp)
  rw [laplacian_eq_partialXX_add_partialYY hcd2]
  have hyy : partialY (partialY (limitSol A B f)) p = -partialY f p := by
    have hpy_fn : partialY (limitSol A B f) = fun q ↦ -f q :=
      funext (partialY_limitSol hf.continuous)
    rw [hpy_fn, partialY_apply, partialY_apply, deriv.fun_neg]
  have hpx_ev : (fun x ↦ partialX (limitSol A B f) (mkE2 x (p 1))) =ᶠ[𝓝 (p 0)]
      fun x ↦ (-(B ^ 2 / A ^ 2) * (x / upperBoundary A B x)) *
          f (mkE2 x (upperBoundary A B x)) +
        limitSol A B (partialX f) (mkE2 x (p 1)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with x hx'
    rw [partialX_apply]
    have hd := (hasDerivAt_limitSol_x (y := p 1) hA hB hx' (hf.of_le (by norm_num))).deriv
    simp only [mkE2_apply_zero, mkE2_apply_one] at hd ⊢
    rw [hd]; ring
  have hCu_pos : 0 < upperBoundary A B (p 0) := by
    rw [upperBoundary_apply]
    have hlt : (p 0) ^ 2 < A ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_pos hB (Real.sqrt_pos.mpr (by linarith [(div_lt_one (sq_pos_of_pos hA)).mpr hlt]))
  have hCu_d := hasDerivAt_upperBoundary hA hB hx
  have hquot_d : HasDerivAt (fun x ↦ -(B ^ 2 / A ^ 2) * (x / upperBoundary A B x))
      (-(B ^ 4 / A ^ 2) / (upperBoundary A B (p 0)) ^ 3) (p 0) := by
    have hd := ((hasDerivAt_id' (p 0)).div hCu_d hCu_pos.ne').const_mul (-(B ^ 2 / A ^ 2))
    have hsq : A ^ 2 * (upperBoundary A B (p 0)) ^ 2 + B ^ 2 * (p 0) ^ 2 = A ^ 2 * B ^ 2 := by
      rw [upperBoundary_apply, mul_pow, Real.sq_sqrt]
      · field_simp [hA.ne']; ring
      · have hlt : (p 0) ^ 2 < A ^ 2 := by nlinarith [hx.1, hx.2]
        linarith [(div_lt_one (sq_pos_of_pos hA)).mpr hlt]
    have heq : -(B ^ 2 / A ^ 2) * ((1 * upperBoundary A B (p 0) -
        p 0 * (-(B ^ 2 / A ^ 2) * (p 0 / upperBoundary A B (p 0)))) /
        (upperBoundary A B (p 0)) ^ 2) =
        -(B ^ 4 / A ^ 2) / (upperBoundary A B (p 0)) ^ 3 := by
      field_simp [hA.ne', hCu_pos.ne']
      nlinarith [hsq]
    exact heq ▸ hd
  have hfCu_d := hasDerivAt_comp_mkE2 (hf.differentiable (by simp) _) (hasDerivAt_id' (p 0)) hCu_d
  have hlim_d := hasDerivAt_limitSol_x (y := p 1) hA hB hx (hpx_cd.of_le (by norm_num))
  have hxx_val : partialX (partialX (limitSol A B f)) p =
      -(B ^ 4 / A ^ 2) *
        (f (mkE2 (p 0) (upperBoundary A B (p 0))) / (upperBoundary A B (p 0)) ^ 3) -
      2 * (B ^ 2 / A ^ 2) * p 0 *
        (partialX f (mkE2 (p 0) (upperBoundary A B (p 0))) / upperBoundary A B (p 0)) +
      (B ^ 4 / A ^ 4) * (p 0) ^ 2 *
        (partialY f (mkE2 (p 0) (upperBoundary A B (p 0))) / (upperBoundary A B (p 0)) ^ 2) +
      limitSol A B (partialX (partialX f)) p := by
    have htot := (hquot_d.mul hfCu_d).add hlim_d
    rw [partialX_apply, hpx_ev.deriv_eq]
    change deriv (((fun x ↦ -(B ^ 2 / A ^ 2) * (x / upperBoundary A B x)) *
        fun t ↦ f (mkE2 t (upperBoundary A B t))) +
      fun t ↦ limitSol A B (partialX f) (mkE2 t (p 1))) (p 0) = _
    rw [htot.deriv, mkE2_eta]
    field_simp [hA.ne', hCu_pos.ne']
    ring
  have habsx : |p 0| ≤ A := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
  have h1 : |-(B ^ 4 / A ^ 2) *
      (f (mkE2 (p 0) (upperBoundary A B (p 0))) / (upperBoundary A B (p 0)) ^ 3)| ≤
      (B ^ 4 / A ^ 2) * C3 := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC3 (p 0) hx) (by positivity)
  have h2 : |2 * (B ^ 2 / A ^ 2) * p 0 *
      (partialX f (mkE2 (p 0) (upperBoundary A B (p 0))) / upperBoundary A B (p 0))| ≤
      2 * (B ^ 2 / A ^ 2) * A * Cx1 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
    have hr : |partialX f (mkE2 (p 0) (upperBoundary A B (p 0))) / upperBoundary A B (p 0)| ≤
        Cx1 := by simpa using hCx1 (p 0) hx
    exact mul_le_mul (mul_le_mul_of_nonneg_left habsx (by positivity)) hr (abs_nonneg _)
      (by positivity)
  have h3 : |(B ^ 4 / A ^ 4) * (p 0) ^ 2 *
      (partialY f (mkE2 (p 0) (upperBoundary A B (p 0))) / (upperBoundary A B (p 0)) ^ 2)| ≤
      (B ^ 4 / A ^ 4) * A ^ 2 * Cy2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_nonneg (sq_nonneg _)]
    have hxsq : (p 0) ^ 2 ≤ A ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxsq (by positivity)) (hCy2 (p 0) hx)
      (abs_nonneg _) (by positivity)
  have h4 : |limitSol A B (partialX (partialX f)) p| ≤ (2 * B) * max Cxx 0 :=
    abs_limitSol_le_of_bound hA hB (le_max_right _ _)
      (fun q hq ↦ (hCxx q hq).trans (le_max_left Cxx 0)) hp
  have h5 : |-partialY f p| ≤ max Cy 0 := by
    rw [abs_neg]
    have hy := ellipseOmega_y_mem_Icc hB hp
    have hmem : p ∈ Metric.closedBall (0 : E2) (A + B + 1) := by
      rw [← mkE2_eta p]
      exact mem_closedBall_mkE2 hA hB habsx (abs_le.mpr hy)
    simpa [Real.norm_eq_abs] using (hCy p hmem).trans (le_max_left Cy 0)
  rw [hxx_val, hyy]
  let t1 := -(B ^ 4 / A ^ 2) *
    (f (mkE2 (p 0) (upperBoundary A B (p 0))) / (upperBoundary A B (p 0)) ^ 3)
  let t2 := 2 * (B ^ 2 / A ^ 2) * p 0 *
    (partialX f (mkE2 (p 0) (upperBoundary A B (p 0))) / upperBoundary A B (p 0))
  let t3 := (B ^ 4 / A ^ 4) * (p 0) ^ 2 *
    (partialY f (mkE2 (p 0) (upperBoundary A B (p 0))) / (upperBoundary A B (p 0)) ^ 2)
  let t4 := limitSol A B (partialX (partialX f)) p
  let t5 := -partialY f p
  change |t1 - t2 + t3 + t4 + t5| ≤ K
  calc
    |t1 - t2 + t3 + t4 + t5| ≤ |t1 - t2 + t3 + t4| + |t5| := abs_add_le _ _
    _ ≤ |t1 - t2 + t3| + |t4| + |t5| := by linarith [abs_add_le (t1 - t2 + t3) t4]
    _ ≤ |t1 - t2| + |t3| + |t4| + |t5| := by linarith [abs_add_le (t1 - t2) t3]
    _ ≤ |t1| + |t2| + |t3| + |t4| + |t5| := by linarith [abs_sub t1 t2]
    _ ≤ K := by dsimp only [K, t1, t2, t3, t4, t5]; linarith

/-- Square-integrability of `∇ u⁰` on the elliptical domain `Ω`. -/
lemma memLp_grad_limitSol {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {f : E2 → ℝ}
    (hf : ContDiff ℝ 3 f) (hcomp : SatisfiesCompatibility A 2 f) :
    MemLp (∇ (limitSol A B f)) 2 (volume.restrict (ellipseOmega A B : Set E2)) := by
  obtain ⟨C, _, hC⟩ := limitSol_grad_bdd hA hB hf hcomp
  have hfin : IsFiniteMeasure (volume.restrict (ellipseOmega A B : Set E2)) :=
    ⟨by simpa using (isBounded_ellipseOmega hA hB).measure_lt_top⟩
  have hcont : ContinuousOn (∇ (limitSol A B f)) (ellipseOmega A B : Set E2) := by
    have hfd : ContinuousOn (fderiv ℝ (limitSol A B f)) (ellipseOmega A B : Set E2) := by
      have hcd := limitSol_contDiffOn_two (B := B) hA (hf.of_le (by norm_num))
      have h1 := (hcd.fderivWithin (ellipseOmega A B).isOpen.uniqueDiffOn (m := 0)
        (by norm_num)).continuousOn
      exact h1.congr fun p hp ↦ (fderivWithin_of_isOpen (ellipseOmega A B).isOpen hp).symm
    exact (InnerProductSpace.toDual ℝ E2).symm.continuous.comp_continuousOn hfd
  refine MemLp.of_bound (hcont.aestronglyMeasurable (ellipseOmega A B).isOpen.measurableSet) C ?_
  filter_upwards [ae_restrict_mem (ellipseOmega A B).isOpen.measurableSet] with p hp
  exact hC p hp

/-- Square-integrability of `Δ u⁰` on the elliptical domain `Ω`. -/
lemma memLp_laplacian_limitSol {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {f : E2 → ℝ}
    (hf : ContDiff ℝ 3 f) (hcomp : SatisfiesCompatibility A 2 f) :
    MemLp (Δ (limitSol A B f)) 2 (volume.restrict (ellipseOmega A B : Set E2)) := by
  obtain ⟨C, _, hC⟩ := limitSol_laplacian_bdd hA hB hf hcomp
  have hfin : IsFiniteMeasure (volume.restrict (ellipseOmega A B : Set E2)) :=
    ⟨by simpa using (isBounded_ellipseOmega hA hB).measure_lt_top⟩
  have hcont : ContinuousOn (Δ (limitSol A B f)) (ellipseOmega A B : Set E2) := by
    have hcd := limitSol_contDiffOn_two (B := B) hA (hf.of_le (by norm_num))
    have h2 : ContinuousOn (iteratedFDeriv ℝ 2 (limitSol A B f)) (ellipseOmega A B : Set E2) := by
      have h1 := (hcd.continuousOn_iteratedFDerivWithin (m := 2) le_rfl
        (ellipseOmega A B).isOpen.uniqueDiffOn)
      exact h1.congr fun p hp ↦ (iteratedFDerivWithin_of_isOpen 2 (ellipseOmega A B).isOpen hp).symm
    have hlap := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (limitSol A B f) (EuclideanSpace.basisFun (Fin 2) ℝ)
    rw [hlap]
    simp_rw [Fin.sum_univ_two]
    let ev0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E2) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E2) ℝ
        ![(EuclideanSpace.basisFun (Fin 2) ℝ) 0, (EuclideanSpace.basisFun (Fin 2) ℝ) 0]
    let ev1 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E2) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E2) ℝ
        ![(EuclideanSpace.basisFun (Fin 2) ℝ) 1, (EuclideanSpace.basisFun (Fin 2) ℝ) 1]
    exact (ev0.continuous.comp_continuousOn h2).add (ev1.continuous.comp_continuousOn h2)
  refine MemLp.of_bound (hcont.aestronglyMeasurable (ellipseOmega A B).isOpen.measurableSet) C ?_
  filter_upwards [ae_restrict_mem (ellipseOmega A B).isOpen.measurableSet] with p hp
  simpa [Real.norm_eq_abs] using hC p hp

end Papers.arxiv_2312_03295
