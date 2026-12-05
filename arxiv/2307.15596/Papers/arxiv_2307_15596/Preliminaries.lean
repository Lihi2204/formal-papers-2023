module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris Mordukhovich, Vo
   Thanh Phat, Dat Ba Tran, "Inexact proximal methods for weakly convex functions",
   arXiv:2307.15596, https://arxiv.org/abs/2307.15596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15596/README.md.
-/

public import PaperLib.Analysis.Convex.FenchelIntrinsic
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2307_15596.Defs
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Section 2 Preliminaries for Inexact Proximal Methods on Weakly Convex Functions

Formalization of Section 2 (`main.tex:194-446`) of `arXiv:2307.15596v1` ("Inexact Proximal
Methods for Weakly Convex Functions" by Pham Duy Khanh, Boris S. Mordukhovich, Vo Thanh Phat,
and Dat Ba Tran):

- Descent & `C²` equivalences (`Remark 2.2`, `Prop 2.3`): `satisfiesDescent_iff_convexOn`,
  `SatisfiesDescent.of_hasLipschitzGrad`, `prop_characterize_descent_tfae`.
- Weak convexity & proximal bridge (`Remark 2.5`, `Prop 2.6`): `shiftQuad`,
  `highOrderMoreauEnv_weaklyConvex_eq_moreauYosida_shiftQuad`,
  `prox_singleValued_iff_weaklyConvex_and_lipschitz`.
- Weak `ε`-subdifferentials & KL (`Prop 2.8`–`Def 2.13`): `epsSubdiff_quadratic_psd`,
  `weakEpsSubdiff_eq_image_epsSubdifferential`, `weakEpsSubdiff_sum_eq_of_intrinsicInterior`,
  `hasKLPropertyAt_iff_hasLocalSubdiffKLAt`.
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set
open scoped Topology ENNReal InnerProductSpace Pointwise NNReal

/-! ### Descent Condition and `C²` Equivalences (`Remark 2.2`, `Proposition 2.3`) -/

section DescentSection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasFDerivAt_quad_sub {f : H → ℝ} (hf : ContDiff ℝ 1 f) (L : ℝ) (x : H) :
    HasFDerivAt (fun z : H ↦ (L / 2) * ‖z‖ ^ 2 - f z)
      (innerSL ℝ (L • x - gradient f x)) x := by
  have hq : HasFDerivAt (fun z : H ↦ (L / 2) * ‖z‖ ^ 2) (innerSL ℝ (L • x)) x :=
    (((hasFDerivAt_id x).norm_sq).const_mul (L / 2)).congr_fderiv (by
      ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        id_eq, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]; ring)
  have hf' : HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
    ((hf.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt).congr_fderiv (by ext v; rfl)
  exact (hq.sub hf').congr_fderiv
    (by ext v; simp only [sub_apply, innerSL_apply_apply, inner_sub_left])

private lemma quad_sub_identity {f : H → ℝ} (L : ℝ) (x y : H) :
    ((L / 2) * ‖x‖ ^ 2 - f x) - ((L / 2) * ‖y‖ ^ 2 - f y) - ⟪L • y - gradient f y, x - y⟫_ℝ =
      (L / 2) * ‖x - y‖ ^ 2 - (f x - f y - ⟪gradient f y, x - y⟫_ℝ) := by
  rw [show ‖x‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, y⟫_ℝ + ‖y‖ ^ 2 by
    simpa [sub_add_cancel] using norm_add_sq_real (x - y) y]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_comm y x]; ring

omit [CompleteSpace H] in
private lemma convexOn_univ_of_forall_add_inner_le (q : H → ℝ) (g : H → H)
    (h : ∀ y x : H, q y + ⟪g y, x - y⟫_ℝ ≤ q x) : ConvexOn ℝ Set.univ q := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : H := a • x + b • y
  have h1 := mul_le_mul_of_nonneg_left (h z x) ha; have h2 := mul_le_mul_of_nonneg_left (h z y) hb
  have hvec : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z) = (a • x + b • y) - (a + b) • z := by module
      _ = 0 := by rw [hab, one_smul]; exact sub_self z
  have hlin : a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ = 0 := by
    simp only [← real_inner_smul_right, ← inner_add_right, hvec, inner_zero_right]
  have hqz : a * q z + b * q z = q z := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]; linarith

/-- `Remark 2.2`: `SatisfiesDescent f L` iff `x ↦ (L / 2) * ‖x‖ ^ 2 - f x` is convex on `H`. -/
theorem satisfiesDescent_iff_convexOn {f : H → ℝ} {L : ℝ} (hf : ContDiff ℝ 1 f) (hL : 0 < L) :
    SatisfiesDescent f L ↔ ConvexOn ℝ Set.univ (fun x : H ↦ (L / 2) * ‖x‖ ^ 2 - f x) := by
  rw [satisfiesDescent_iff]
  refine ⟨fun ⟨_, _, hdesc⟩ ↦ convexOn_univ_of_forall_add_inner_le _ (fun y ↦ L • y - gradient f y)
      fun y x ↦ by linarith [quad_sub_identity (f := f) L x y, hdesc x y],
    fun hconv ↦ ⟨hL, hf, fun x y ↦ by
      linarith [hconv.add_inner_le_of_hasFDerivAt (g := fun z : H ↦ L • z - gradient f z)
        (hasFDerivAt_quad_sub hf L y) x, quad_sub_identity (f := f) L x y]⟩⟩

/-- Any `C¹` function with `L`-Lipschitz gradient (`L > 0`) satisfies `SatisfiesDescent f L`. -/
theorem SatisfiesDescent.of_hasLipschitzGrad {f : H → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ContDiff ℝ 1 f) (hLip : TauCeti.HasLipschitzGrad L f (gradient f)) :
    SatisfiesDescent f L :=
  (satisfiesDescent_iff).2 ⟨hL, hf, fun x y ↦ hLip.apply_le_add_inner_add_div_norm_sq y x⟩

omit [CompleteSpace H] in
private lemma opNorm_le_of_symmetric_quad_bound {A : H →L[ℝ] H}
    (hA_symm : (A : H →ₗ[ℝ] H).IsSymmetric) {L : ℝ} (hL : 0 ≤ L)
    (hquad : ∀ v : H, |⟪A v, v⟫_ℝ| ≤ L * ‖v‖ ^ 2) : ‖A‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound A hL fun x ↦ ?_
  by_cases hAx : A x = 0; · rw [hAx, norm_zero]; positivity
  by_cases hx : x = 0; · simp [hx]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx; have hAx_pos : 0 < ‖A x‖ := norm_pos_iff.2 hAx
  let u : H := ‖x‖⁻¹ • x; let w : H := ‖A x‖⁻¹ • A x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hAx_pos.le), inv_mul_cancel₀ hAx_pos.ne']
  have hpol : 4 * ⟪A u, w⟫_ℝ = ⟪A (u + w), u + w⟫_ℝ - ⟪A (u - w), u - w⟫_ℝ := by
    have hsym : ⟪A w, u⟫_ℝ = ⟪A u, w⟫_ℝ := (hA_symm w u).trans (real_inner_comm _ _)
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    linarith
  have hpar : ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 4 := by
    have h1 := norm_add_sq_real u w; have h2 := norm_sub_sq_real u w
    rw [hu_norm, hw_norm] at h1 h2; linarith
  have h4 : 4 * |⟪A u, w⟫_ℝ| ≤ 4 * L := by
    calc 4 * |⟪A u, w⟫_ℝ| = |4 * ⟪A u, w⟫_ℝ| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ |⟪A (u + w), u + w⟫_ℝ| + |⟪A (u - w), u - w⟫_ℝ| := by
          rw [hpol, sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ L * (‖u + w‖ ^ 2 + ‖u - w‖ ^ 2) := by linarith [hquad (u + w), hquad (u - w)]
      _ = 4 * L := by rw [hpar]; ring
  have huw_inner : ⟪A u, w⟫_ℝ = ‖x‖⁻¹ * ‖A x‖ := by
    dsimp only [u, w]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hx_pos.ne', hAx_pos.ne']
  have hle_L : ‖x‖⁻¹ * ‖A x‖ ≤ L := by rw [← huw_inner]; linarith [le_abs_self ⟪A u, w⟫_ℝ]
  rwa [inv_mul_le_iff₀ hx_pos, mul_comm] at hle_L

/-- `Proposition 2.3`: for a `C²` function `f : H → ℝ` and `L > 0`, global `L`-Lipschitz
continuity of `∇f`, the quadratic sandwich bound, and `‖∇²f(x)‖ ≤ L` are equivalent. -/
theorem prop_characterize_descent_tfae {f : H → ℝ} {L : ℝ} (hf : ContDiff ℝ 2 f) (hL : 0 < L) :
    List.TFAE [
      ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖,
      ∀ x y : H, |f x - f y - ⟪gradient f y, x - y⟫_ℝ| ≤ (L / 2) * ‖x - y‖ ^ 2,
      ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ L] := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := hf.gradient_right le_rfl
  tfae_have 1 → 2 := fun h1 x y ↦ by
    have hlip : TauCeti.HasLipschitzGrad L f (gradient f) := TauCeti.hasLipschitzGrad_iff.2
      ⟨hL.le, fun z ↦ ((hf1.differentiable one_ne_zero z).hasGradientAt.hasFDerivAt).congr_fderiv
        (by ext v; rfl), h1⟩
    exact hlip.abs_sub_sub_inner_le y x
  tfae_have 3 → 1 := fun h3 x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hgrad_c1.differentiable one_ne_zero z) (fun z _ ↦ h3 z) (mem_univ y) (mem_univ x)
  tfae_have 2 → 3 := fun h2 x ↦ by
    have hfd_grad : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x) x :=
      (hgrad_c1.differentiable one_ne_zero x).hasFDerivAt
    have hsymm : ((fderiv ℝ (gradient f) x : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric :=
      TauCeti.isSymmetric_of_hasFDerivAt_gradient
        (Eventually.of_forall fun z ↦ hf1.differentiable one_ne_zero z) hfd_grad
    refine opNorm_le_of_symmetric_quad_bound hsymm hL.le fun v ↦ ?_
    by_cases hv : v = 0; · simp [hv]
    have hsec : ∀ t : ℝ, t ≠ 0 →
        |⟪t⁻¹ • (gradient f (x + t • v) - gradient f x), v⟫_ℝ| ≤ L * ‖v‖ ^ 2 := fun t ht ↦ by
      have ha := h2 (x + t • v) x; have hb := h2 x (x + t • v)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at ha
      rw [show x - (x + t • v) = -(t • v) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, inner_neg_right, sub_neg_eq_add] at hb
      have hsum : |⟪gradient f (x + t • v) - gradient f x, t • v⟫_ℝ| ≤ L * (t ^ 2 * ‖v‖ ^ 2) := by
        rw [show ⟪gradient f (x + t • v) - gradient f x, t • v⟫_ℝ =
            (f (x + t • v) - f x - ⟪gradient f x, t • v⟫_ℝ) +
              (f x - f (x + t • v) + ⟪gradient f (x + t • v), t • v⟫_ℝ) by
          rw [inner_sub_left]; ring]
        exact (abs_add_le _ _).trans (by linarith)
      rw [real_inner_smul_right, abs_mul] at hsum; rw [real_inner_smul_left, abs_mul, abs_inv]
      have hdiv := div_le_div_of_nonneg_right hsum (sq_pos_of_ne_zero ht).le
      have hlhs : |t| * |⟪gradient f (x + t • v) - gradient f x, v⟫_ℝ| / t ^ 2 =
          |t|⁻¹ * |⟪gradient f (x + t • v) - gradient f x, v⟫_ℝ| := by
        rw [← sq_abs t]; field_simp [abs_ne_zero.2 ht]
      have hrhs : L * (t ^ 2 * ‖v‖ ^ 2) / t ^ 2 = L * ‖v‖ ^ 2 := by field_simp [ht]
      linarith
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfd0 : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hfd_grad
    have hline : HasDerivAt (fun t : ℝ ↦ gradient f (x + t • v)) (fderiv ℝ (gradient f) x v) 0 := by
      simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd0 hpath
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (gradient f (x + t • v) - gradient f x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ (gradient f) x v)) := by
      simpa [slope_def_module, sub_zero] using hasDerivAt_iff_tendsto_slope_zero.1 hline
    exact le_of_tendsto (((continuous_id.inner continuous_const).abs.tendsto _).comp hsl)
      (eventually_nhdsWithin_of_forall fun t (ht : t ∈ ({0} : Set ℝ)ᶜ) ↦ hsec t ht)
  tfae_finish

/-- A `C²` function with two-sided quadratic descent bounds (`SatisfiesDescent f L` and
`SatisfiesDescent (-f) L`) has `L`-Lipschitz gradient. -/
theorem hasLipschitzGrad_of_satisfiesDescent_both {f : H → ℝ} {L : ℝ}
    (hf : ContDiff ℝ 2 f) (hdesc : SatisfiesDescent f L) (hdesc_neg : SatisfiesDescent (-f) L) :
    TauCeti.HasLipschitzGrad L f (gradient f) := by
  rw [satisfiesDescent_iff] at hdesc hdesc_neg
  have h1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨hdesc.1.le, fun x ↦
    ((h1.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt).congr_fderiv (by ext v; rfl), ?_⟩
  refine ((prop_characterize_descent_tfae hf hdesc.1).out 2 1).1 fun x y ↦ ?_
  rw [abs_le]; refine ⟨?_, by linarith [hdesc.2.2 x y]⟩
  have hg1 : HasGradientAt f (gradient f y) y := (h1.differentiable one_ne_zero y).hasGradientAt
  have hg_neg : HasGradientAt (-f) (-gradient f y) y := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using
      (by simpa using hg1.hasFDerivAt.neg :
        HasFDerivAt (-f) (InnerProductSpace.toDual ℝ H (-gradient f y)) y).hasGradientAt
  have h := hdesc_neg.2.2 x y
  rw [Pi.neg_apply, Pi.neg_apply, hg_neg.gradient, inner_neg_left] at h; linarith

end DescentSection

/-! ### Weakly Convex Functions and Quadratic-Shift Moreau Bridge (`Remark 2.5`, `Prop 2.6`) -/

section WeaklyConvexSection

private lemma ereal_add_coe_cancel (a : EReal) (c : ℝ) :
    a + (c : EReal) + ((-c : ℝ) : EReal) = a := by
  induction a with
  | bot | top => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

/-- `Remark 2.5(i)`: weak convexity is monotone in the modulus `ϱ ≤ ρ`. -/
theorem IsWeaklyConvex.mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ϱ ρ : ℝ} {g : H → EReal} (h : ϱ ≤ ρ) (hg : IsWeaklyConvex ϱ g) : IsWeaklyConvex ρ g := by
  rw [isWeaklyConvex_iff] at hg ⊢
  exact ⟨hg.1.trans h, hg.2.1, hg.2.2.1, hg.2.2.2.mono (neg_le_neg h)⟩

/-- `Remark 2.5(i)`: every proper, l.s.c., convex function is `ϱ`-weakly convex (`ϱ ≥ 0`). -/
theorem isWeaklyConvex_of_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ϱ : ℝ} {g : H → EReal} (hϱ : 0 ≤ ϱ) (hprop : VariationalAnalysis.IsProperPotential g)
    (hlsc : LowerSemicontinuous g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    IsWeaklyConvex ϱ g :=
  (isWeaklyConvex_iff).2 ⟨hϱ, hprop, hlsc,
    (VariationalAnalysis.isStronglyConvexWith_zero_iff.2 hconv).mono (by linarith)⟩

/-- `Remark 2.5(ii)`: for `C¹` `g : H → ℝ` and `ϱ > 0`, `ϱ`-weak convexity of `g` is
equivalent to the descent condition with constant `ϱ` for `-g`. -/
theorem isWeaklyConvex_coe_iff_satisfiesDescent_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϱ : ℝ} {g : H → ℝ}
    (hϱ : 0 < ϱ) (hg : ContDiff ℝ 1 g) :
    IsWeaklyConvex ϱ (fun x : H ↦ (g x : EReal)) ↔ SatisfiesDescent (-g) ϱ := by
  have hprop : VariationalAnalysis.IsProperPotential (fun x : H ↦ (g x : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  have hlsc : LowerSemicontinuous (fun x : H ↦ (g x : EReal)) :=
    (continuous_coe_real_ereal.comp hg.continuous).lowerSemicontinuous
  rw [isWeaklyConvex_iff, VariationalAnalysis.isStronglyConvexWith_coe_iff,
    strongConvexOn_iff_convex, show (-g : H → ℝ) = fun x ↦ -g x from rfl,
    satisfiesDescent_iff_convexOn hg.neg hϱ]
  simp only [hϱ.le, hprop, hlsc, true_and]
  rw [show (fun x : H ↦ g x - (-ϱ) / 2 * ‖x‖ ^ 2) = fun x : H ↦ (ϱ / 2) * ‖x‖ ^ 2 - -g x by
    ext x; ring]

/-- Quadratic shift `g(x) + (ϱ / 2) ‖x‖ ^ 2` (`Definition 2.4`). -/
noncomputable def shiftQuad {H : Type*} [NormedAddCommGroup H]
    (g : H → EReal) (ϱ : ℝ) (x : H) : EReal :=
  g x + (((ϱ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `shiftQuad`. -/
theorem shiftQuad_def {H : Type*} [NormedAddCommGroup H] (g : H → EReal) (ϱ : ℝ) :
    shiftQuad g ϱ = fun x ↦ g x + (((ϱ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Evaluation formula for `shiftQuad`. -/
@[simp, grind =]
theorem shiftQuad_apply {H : Type*} [NormedAddCommGroup H] (g : H → EReal) (ϱ : ℝ) (x : H) :
    shiftQuad g ϱ x = g x + (((ϱ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by rfl

/-- If `g` is `ϱ`-weakly convex, then `shiftQuad g ϱ` has convex real epigraph. -/
theorem shiftQuad_convex_epigraph {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ϱ : ℝ} {g : H → EReal} (hg : IsWeaklyConvex ϱ g) :
    Convex ℝ {p : H × ℝ | shiftQuad g ϱ p.1 ≤ (p.2 : EReal)} := by
  rw [isWeaklyConvex_iff] at hg
  rw [show {p : H × ℝ | shiftQuad g ϱ p.1 ≤ (p.2 : EReal)} =
      {p : H × ℝ | g p.1 - (((-ϱ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} by
    ext p; simp only [Set.mem_ofPred_eq, shiftQuad_apply, sub_eq_add_neg, ← EReal.coe_neg]
    rw [show (ϱ / 2) * ‖p.1‖ ^ 2 = -((-ϱ / 2) * ‖p.1‖ ^ 2) by ring]]
  exact hg.2.2.2

/-- If `g` is `ϱ`-weakly convex, then `shiftQuad g ϱ` is proper. -/
theorem shiftQuad_isProperPotential {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ϱ : ℝ} {g : H → EReal} (hg : IsWeaklyConvex ϱ g) :
    VariationalAnalysis.IsProperPotential (shiftQuad g ϱ) := by
  rw [isWeaklyConvex_iff] at hg; obtain ⟨x₀, hx₀⟩ := hg.2.1.exists_ne_top
  exact ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hg.2.1.ne_bot x, EReal.coe_ne_bot _⟩,
    ⟨x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩⟩

/-- If `g` is `ϱ`-weakly convex, then `shiftQuad g ϱ` is lower semicontinuous. -/
theorem shiftQuad_lsc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ϱ : ℝ} {g : H → EReal} (hg : IsWeaklyConvex ϱ g) :
    LowerSemicontinuous (shiftQuad g ϱ) := by
  rw [isWeaklyConvex_iff] at hg
  exact hg.2.2.1.add' (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
    fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

/-- Algebraic proximal objective identity relating `g` and `shiftQuad g ϱ` when
`lam > 0` and `ϱ * lam < 1`. -/
theorem highOrderProxObj_weaklyConvex_eq_shiftQuad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g : H → EReal) {ϱ lam : ℝ} (hlam : 0 < lam)
    (hrho_lam : ϱ * lam < 1) (x y : H) :
    VariationalAnalysis.highOrderProxObj (shiftQuad g ϱ) 2 (lam / (1 - ϱ * lam))
        ((1 - ϱ * lam)⁻¹ • x) y =
      VariationalAnalysis.highOrderProxObj g 2 lam x y +
        ((ϱ / (2 * (1 - ϱ * lam)) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  have h1 : 1 - ϱ * lam ≠ 0 := (sub_pos.2 hrho_lam).ne'
  simp only [VariationalAnalysis.highOrderProxObj_apply, shiftQuad_apply, Real.rpow_two,
    add_assoc, ← EReal.coe_add]
  congr 2
  rw [show ‖(1 - ϱ * lam)⁻¹ • x - y‖ ^ 2 =
      (1 - ϱ * lam)⁻¹ ^ 2 * ‖x‖ ^ 2 - 2 * (1 - ϱ * lam)⁻¹ * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]; ring,
    norm_sub_sq_real x y]
  field_simp [hlam.ne', h1]; ring

/-- Exact Moreau envelope representation of a `ϱ`-weakly convex function via `shiftQuad g ϱ`. -/
theorem highOrderMoreauEnv_weaklyConvex_eq_moreauYosida_shiftQuad {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (g : H → EReal) {ϱ lam : ℝ} (hlam : 0 < lam)
    (hrho_lam : ϱ * lam < 1) (x : H) :
    TauCeti.moreauYosida (shiftQuad g ϱ) (lam / (1 - ϱ * lam)).toNNReal ((1 - ϱ * lam)⁻¹ • x) =
      VariationalAnalysis.highOrderMoreauEnv g 2 lam x +
        ((ϱ / (2 * (1 - ϱ * lam)) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  have hlam' : 0 < lam / (1 - ϱ * lam) := div_pos hlam (sub_pos.2 hrho_lam)
  have hiInf : ∀ (f : H → EReal) (c : ℝ), (⨅ i, (f i + (c : EReal))) = (⨅ i, f i) + (c : EReal) :=
    fun f c ↦ by simpa only [sub_eq_add_neg, EReal.coe_neg, neg_neg] using EReal.iInf_sub_coe f (-c)
  rw [← VariationalAnalysis.highOrderMoreauEnv_two_eq_moreauYosida _ hlam',
    VariationalAnalysis.highOrderMoreauEnv_eq_iInf,
    VariationalAnalysis.highOrderMoreauEnv_eq_iInf, ← hiInf]
  exact iInf_congr fun y ↦ highOrderProxObj_weaklyConvex_eq_shiftQuad g hlam hrho_lam x y

/-- `highOrderMoreauEnv g 2 lam x ≠ ⊥` for `ϱ`-weakly convex `g`, `0 < lam`, `ϱ * lam < 1`. -/
theorem highOrderMoreauEnv_ne_bot_of_weaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x : H) :
    VariationalAnalysis.highOrderMoreauEnv g 2 lam x ≠ ⊥ := by
  have hmy_bot := VariationalAnalysis.moreauYosida_ne_bot (shiftQuad_isProperPotential hg)
    (shiftQuad_convex_epigraph hg) (shiftQuad_lsc hg)
    (Real.toNNReal_pos.2 (div_pos hlam (sub_pos.2 hrho_lam))) ((1 - ϱ * lam)⁻¹ • x)
  rw [highOrderMoreauEnv_weaklyConvex_eq_moreauYosida_shiftQuad g hlam hrho_lam x] at hmy_bot
  intro hbot; rw [hbot, EReal.bot_add] at hmy_bot; exact hmy_bot rfl

/-- `highOrderMoreauEnv g 2 lam x ≠ ⊤` for `ϱ`-weakly convex `g`. -/
theorem highOrderMoreauEnv_ne_top_of_weaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ϱ lam : ℝ} {g : H → EReal} (hg : IsWeaklyConvex ϱ g) (x : H) :
    VariationalAnalysis.highOrderMoreauEnv g 2 lam x ≠ ⊤ :=
  VariationalAnalysis.highOrderMoreauEnv_ne_top (isWeaklyConvex_iff.1 hg).2.1 2 lam x

private lemma highOrderProxOp_weaklyConvex_eq_shiftQuad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x : H) :
    VariationalAnalysis.highOrderProxOp g 2 lam x = VariationalAnalysis.highOrderProxOp
      (shiftQuad g ϱ) 2 (lam / (1 - ϱ * lam)) ((1 - ϱ * lam)⁻¹ • x) := by
  have hlam' : 0 < lam / (1 - ϱ * lam) := div_pos hlam (sub_pos.2 hrho_lam)
  have hτ : 0 < (lam / (1 - ϱ * lam)).toNNReal := Real.toNNReal_pos.2 hlam'
  have hbot_g := highOrderMoreauEnv_ne_bot_of_weaklyConvex hg hlam hrho_lam x
  have htop_g := highOrderMoreauEnv_ne_top_of_weaklyConvex hg (lam := lam) x
  have hbot_s := VariationalAnalysis.moreauYosida_ne_bot (shiftQuad_isProperPotential hg)
    (shiftQuad_convex_epigraph hg) (shiftQuad_lsc hg) hτ ((1 - ϱ * lam)⁻¹ • x)
  have htop_s := VariationalAnalysis.moreauYosida_ne_top (shiftQuad_isProperPotential hg) hτ
    ((1 - ϱ * lam)⁻¹ • x)
  rw [← VariationalAnalysis.highOrderMoreauEnv_two_eq_moreauYosida _ hlam'] at hbot_s htop_s
  ext y; simp only [VariationalAnalysis.mem_highOrderProxOp_iff, hbot_g, htop_g, hbot_s, htop_s,
    ne_eq, not_false_eq_true, true_and]
  rw [highOrderProxObj_weaklyConvex_eq_shiftQuad g hlam hrho_lam x y,
    VariationalAnalysis.highOrderMoreauEnv_two_eq_moreauYosida _ hlam',
    highOrderMoreauEnv_weaklyConvex_eq_moreauYosida_shiftQuad g hlam hrho_lam x]
  set c : ℝ := ϱ / (2 * (1 - ϱ * lam)) * ‖x‖ ^ 2
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    have h1 := congrArg (· + ((-c : ℝ) : EReal)) h
    rwa [ereal_add_coe_cancel, ereal_add_coe_cancel] at h1⟩

/-- Characterization of `proxOp g lam x` via `VariationalAnalysis.proximalOp` of `shiftQuad g ϱ`. -/
theorem proxOp_weaklyConvex_eq_proximalOp_shiftQuad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x : H) :
    proxOp g lam x = VariationalAnalysis.proximalOp (shiftQuad g ϱ)
      (lam / (1 - ϱ * lam)).toNNReal ((1 - ϱ * lam)⁻¹ • x) :=
  proxOp_eq_of_eq_singleton ((highOrderProxOp_weaklyConvex_eq_shiftQuad hg hlam hrho_lam x).trans
    (VariationalAnalysis.highOrderProxOp_two_eq_singleton_proximalOp
      (shiftQuad_isProperPotential hg) (shiftQuad_convex_epigraph hg) (shiftQuad_lsc hg)
      (div_pos hlam (sub_pos.2 hrho_lam)) _))

/-- Single-valuedness `highOrderProxOp g 2 lam x = {proxOp g lam x}` for `ϱ`-weakly convex `g`. -/
theorem highOrderProxOp_weaklyConvex_eq_singleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x : H) :
    VariationalAnalysis.highOrderProxOp g 2 lam x = {proxOp g lam x} := by
  rw [highOrderProxOp_weaklyConvex_eq_shiftQuad hg hlam hrho_lam x,
    VariationalAnalysis.highOrderProxOp_two_eq_singleton_proximalOp
      (shiftQuad_isProperPotential hg) (shiftQuad_convex_epigraph hg) (shiftQuad_lsc hg)
      (div_pos hlam (sub_pos.2 hrho_lam)) _,
    proxOp_weaklyConvex_eq_proximalOp_shiftQuad hg hlam hrho_lam x]

/-- Membership `proxOp g lam x ∈ highOrderProxOp g 2 lam x` for `ϱ`-weakly convex `g`. -/
theorem proxOp_mem_highOrderProxOp_of_weaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x : H) :
    proxOp g lam x ∈ VariationalAnalysis.highOrderProxOp g 2 lam x :=
  (highOrderProxOp_weaklyConvex_eq_singleton hg hlam hrho_lam x).symm ▸ Set.mem_singleton _

/-- `g (proxOp g lam x) ≠ ⊤` for `ϱ`-weakly convex `g`, `0 < lam`, `ϱ * lam < 1`. -/
theorem apply_proxOp_ne_top_of_weaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x : H) :
    g (proxOp g lam x) ≠ ⊤ :=
  VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp
    (proxOp_mem_highOrderProxOp_of_weaklyConvex hg hlam hrho_lam x)

/-- Global `(1 - ϱ * lam)⁻¹`-Lipschitz continuity of `proxOp g lam` (`Proposition 2.6`). -/
theorem proxOp_lipschitzWith_of_weaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) :
    LipschitzWith (Real.toNNReal (1 - ϱ * lam)⁻¹) (proxOp g lam) := by
  have h1 : 0 < 1 - ϱ * lam := sub_pos.2 hrho_lam
  have hlip1 := VariationalAnalysis.lipschitzWith_one_proximalOp (shiftQuad_isProperPotential hg)
    (shiftQuad_convex_epigraph hg) (shiftQuad_lsc hg) (Real.toNNReal_pos.2 (div_pos hlam h1))
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [proxOp_weaklyConvex_eq_proximalOp_shiftQuad hg hlam hrho_lam x,
    proxOp_weaklyConvex_eq_proximalOp_shiftQuad hg hlam hrho_lam y]
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 h1.le), Real.coe_toNNReal _ (inv_nonneg.2 h1.le)] using
    hlip1.dist_le_mul ((1 - ϱ * lam)⁻¹ • x) ((1 - ϱ * lam)⁻¹ • y)

/-- `Remark 2.5(iii)`: for `ϱ`-weakly convex `g`, `0 < lam`, and `ϱ * lam < 1`, the proximal
objective `y ↦ highOrderProxObj g 2 lam x y` is `(lam⁻¹ - ϱ)`-strongly convex (`lam⁻¹ - ϱ > 0`). -/
theorem proxObj_strongConvexOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ϱ lam : ℝ} {g : H → EReal} (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (x : H) :
    VariationalAnalysis.IsStronglyConvexWith (lam⁻¹ - ϱ)
      (VariationalAnalysis.highOrderProxObj g 2 lam x) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff]
  have hrew : ∀ y : H, VariationalAnalysis.highOrderProxObj g 2 lam x y -
      ((((lam⁻¹ - ϱ) / 2) * ‖y‖ ^ 2 : ℝ) : EReal) = shiftQuad g ϱ y +
        (((-lam⁻¹ * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 / (2 * lam) : ℝ) : EReal)) := fun y ↦ by
    simp only [VariationalAnalysis.highOrderProxObj_apply, shiftQuad_apply, Real.rpow_two]
    rw [norm_sub_sq_real]; simp only [sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add]
    congr 2; field_simp [hlam.ne']; ring
  let M : (H × ℝ) →ᵃ[ℝ] (H × ℝ) :=
    { toFun p := (p.1, p.2 - (-lam⁻¹ * ⟪x, p.1⟫_ℝ + ‖x‖ ^ 2 / (2 * lam)))
      linear := { toFun p := (p.1, p.2 + lam⁻¹ * ⟪x, p.1⟫_ℝ)
                  map_add' p q := by ext <;> simp [inner_add_right]; ring
                  map_smul' c p := by ext <;> simp [real_inner_smul_right]; ring }
      map_vadd' p v := by ext <;> simp [inner_add_right]; ring }
  have hpre : {p : H × ℝ | VariationalAnalysis.highOrderProxObj g 2 lam x p.1 -
      ((((lam⁻¹ - ϱ) / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} =
      M ⁻¹' {q : H × ℝ | shiftQuad g ϱ q.1 ≤ (q.2 : EReal)} := by
    ext ⟨y, r⟩; simp only [Set.mem_ofPred_eq, hrew y, Set.mem_preimage]
    change shiftQuad g ϱ y + ((-lam⁻¹ * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      (r : EReal) ↔ shiftQuad g ϱ y ≤ ((r - (-lam⁻¹ * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 / (2 * lam)) : ℝ) : EReal)
    generalize shiftQuad g ϱ y = z; generalize -lam⁻¹ * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 / (2 * lam) = c
    induction z with
    | bot => simp
    | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)]; simp [-EReal.coe_sub]
    | coe s =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; exact le_sub_iff_add_le.symm
  rw [hpre]; exact (shiftQuad_convex_epigraph hg).affine_preimage M

/-- `Remark 2.5(iii)` quadratic lower growth of `highOrderProxObj g 2 lam x` around
`proxOp g lam x`. -/
theorem proxObj_quadratic_growth_of_weaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x y : H) :
    VariationalAnalysis.highOrderMoreauEnv g 2 lam x +
        ((((lam⁻¹ - ϱ) / 2) * ‖y - proxOp g lam x‖ ^ 2 : ℝ) : EReal) ≤
      VariationalAnalysis.highOrderProxObj g 2 lam x y := by
  have hg_bot : ∀ z : H, g z ≠ ⊥ := (isWeaklyConvex_iff.1 hg).2.1.ne_bot
  rcases eq_or_ne (g y) ⊤ with hgy | hgy; · simp [VariationalAnalysis.highOrderProxObj_apply, hgy]
  set p : H := proxOp g lam x
  have hp_mem := proxOp_mem_highOrderProxOp_of_weaklyConvex hg hlam hrho_lam x
  have hbot_obj : ∀ z : H, VariationalAnalysis.highOrderProxObj g 2 lam x z ≠ ⊥ := fun z ↦ by
    rw [VariationalAnalysis.highOrderProxObj_apply]
    exact EReal.add_ne_bot_iff.2 ⟨hg_bot z, EReal.coe_ne_bot _⟩
  have hsc := (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hbot_obj).1
    (proxObj_strongConvexOn hg hlam x)
  have hp_dom : p ∈ {z : H | VariationalAnalysis.highOrderProxObj g 2 lam x z ≠ ⊤} := by
    rw [Set.mem_ofPred_eq, hp_mem.2.2]; exact hp_mem.2.1
  have hy_dom : y ∈ {z : H | VariationalAnalysis.highOrderProxObj g 2 lam x z ≠ ⊤} := by
    rw [Set.mem_ofPred_eq, VariationalAnalysis.highOrderProxObj_apply]
    exact EReal.add_ne_top hgy (EReal.coe_ne_top _)
  have hmin_dom : ∀ z : H, VariationalAnalysis.highOrderProxObj g 2 lam x z ≠ ⊤ →
      (VariationalAnalysis.highOrderProxObj g 2 lam x p).toReal ≤
        (VariationalAnalysis.highOrderProxObj g 2 lam x z).toReal := fun z hzt ↦
    EReal.toReal_le_toReal
      (VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp hp_mem (mem_univ z))
      (hbot_obj p) hzt
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (1 - t) * (((lam⁻¹ - ϱ) / 2) * ‖y - p‖ ^ 2) ≤
        (VariationalAnalysis.highOrderProxObj g 2 lam x y).toReal -
          (VariationalAnalysis.highOrderProxObj g 2 lam x p).toReal := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb := hsc.2 hp_dom hy_dom (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmin_t := hmin_dom ((1 - t) • p + t • y)
      (hsc.1 hp_dom hy_dom (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t))
    simp only [smul_eq_mul, norm_sub_rev p y] at hcomb
    have hcomm : (1 - t) * t * (((lam⁻¹ - ϱ) / 2) * ‖y - p‖ ^ 2) =
        t * ((1 - t) * (((lam⁻¹ - ϱ) / 2) * ‖y - p‖ ^ 2)) := by ring
    rw [hcomm] at hcomb; exact le_of_mul_le_mul_left (by linarith) ht.1
  have hgrowth := le_of_tendsto (by fun_prop : Continuous _).continuousWithinAt hev
  simp only [sub_zero, one_mul] at hgrowth
  rw [← hp_mem.2.2, ← EReal.coe_toReal hp_dom (hbot_obj p),
    ← EReal.coe_toReal hy_dom (hbot_obj y), ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- `Remark 2.5(iv)`: every weakly convex function `g` is lower regular (`frechetSubdiff g x =
limitingSubdiff g x` for all `x : H`). -/
theorem IsWeaklyConvex.lowerRegular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ϱ : ℝ} {g : H → EReal} (hg : IsWeaklyConvex ϱ g) (x : H) :
    VariationalAnalysis.frechetSubdiff g x = VariationalAnalysis.limitingSubdiff g x := by
  let q : H → ℝ := fun z ↦ -(ϱ / 2) * ‖z‖ ^ 2
  have hq_cd : ContDiff ℝ 1 q := (contDiff_id.norm_sq ℝ).const_smul (-(ϱ / 2))
  have hdecomp : g = fun z ↦ shiftQuad g ϱ z + (q z : EReal) := by
    ext z; rw [shiftQuad_apply]; generalize g z = w
    induction w with
    | bot => simp
    | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    | coe r => dsimp only [q]; congr 1; ring
  ext ξ; rw [hdecomp, VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      ((hq_cd.differentiable one_ne_zero x).hasFDerivAt),
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hq_cd.contDiffAt,
    VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph
      (shiftQuad_convex_epigraph hg),
    VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph
      (shiftQuad_convex_epigraph hg)]

/-- Primal inner-product version of `Remark 2.5(iv)`: `innerFrechetSubdiff g x =
innerLimitingSubdiff g x`. -/
theorem IsWeaklyConvex.innerFrechetSubdiff_eq_innerLimitingSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ϱ : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff g x = VariationalAnalysis.innerLimitingSubdiff g x := by
  ext v; simp only [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff, hg.lowerRegular x]

private lemma isStronglyConvexWith_neg_inv_of_prox_singleValued {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {g : H → EReal} (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g) {lam : ℝ} (hlam : 0 < lam)
    (hlam_lt : ENNReal.ofReal lam < VariationalAnalysis.highOrderProxThreshold g 2)
    (hsing : ∀ x : H, ∃! p : H, p ∈ VariationalAnalysis.highOrderProxOp g 2 lam x) :
    VariationalAnalysis.IsStronglyConvexWith (-lam⁻¹) g := by
  let h : H → EReal := fun z ↦ g z + ((‖z‖ ^ 2 / (2 * lam) : ℝ) : EReal)
  have hh_prop : VariationalAnalysis.IsProperPotential h := by
    obtain ⟨x₀, hx₀⟩ := hg_prop.exists_ne_top
    exact ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hg_prop.ne_bot z, EReal.coe_ne_bot _⟩,
      ⟨x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩⟩
  have hh_lsc : LowerSemicontinuous h :=
    hg_lsc.add' (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
      fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  let hstar : H → EReal := TauCeti.fenchelConjugate (innerₗ H) h
  have hhstar_eq : ∀ y : H, hstar y = VariationalAnalysis.asplundFun g lam (lam • y) := fun y ↦ by
    rw [VariationalAnalysis.asplundFun_eq_fenchelConjugate, inv_smul_smul₀ hlam.ne']
  have hhstar_conv : Convex ℝ {q : H × ℝ | hstar q.1 ≤ (q.2 : EReal)} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) h
  have hhstar_lsc : LowerSemicontinuous hstar :=
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ h
  have hhstar_prop : VariationalAnalysis.IsProperPotential hstar :=
    ⟨fun y ↦ by rw [hhstar_eq]; exact VariationalAnalysis.asplundFun_ne_bot hg_prop lam _,
      ⟨0, by rw [hhstar_eq]; exact VariationalAnalysis.asplundFun_ne_top hg_prop hlam hlam_lt _⟩⟩
  have hprox_sing : ∀ x : H, VariationalAnalysis.highOrderProxOp g 2 lam x = {proxOp g lam x} :=
    fun x ↦ by
      obtain ⟨p, hp, huniq⟩ := hsing x
      have hset : VariationalAnalysis.highOrderProxOp g 2 lam x = {p} := by
        ext q; simp only [Set.mem_singleton_iff]; exact ⟨fun hq ↦ huniq q hq, fun hq ↦ hq ▸ hp⟩
      rw [hset, proxOp_eq_of_eq_singleton hset]
  let e : H ≃L[ℝ] H := (LinearEquiv.smulOfNeZero ℝ H lam hlam.ne').toContinuousLinearEquiv
  have hsub_hstar : ∀ y : H,
      TauCeti.subdifferential (innerₗ H) hstar y = {proxOp g lam (lam • y)} := fun y ↦ by
    ext v; rw [← VariationalAnalysis.toDual_mem_limitingSubdiff_iff_mem_subdifferential hhstar_conv]
    have hcomp : hstar =
        (fun z : H ↦ ((VariationalAnalysis.asplundFun g lam z).toReal : EReal)) ∘ e := by
      ext z; rw [Function.comp_apply, show e z = lam • z from rfl, hhstar_eq,
        EReal.coe_toReal (VariationalAnalysis.asplundFun_ne_top hg_prop hlam hlam_lt _)
          (VariationalAnalysis.asplundFun_ne_bot hg_prop lam _)]
    have hdual_eq : InnerProductSpace.toDual ℝ H v =
        (InnerProductSpace.toDual ℝ H (lam⁻¹ • v)).comp (e : H →L[ℝ] H) := by
      ext w; dsimp only [e]; simp [← mul_assoc, inv_mul_cancel₀ hlam.ne']
    rw [hcomp, hdual_eq, VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv
      (φ := fun z : H ↦ ((VariationalAnalysis.asplundFun g lam z).toReal : EReal))
      (e := e) (x := y) (ξ := InnerProductSpace.toDual ℝ H (lam⁻¹ • v))]
    change innerSL ℝ (lam⁻¹ • v) ∈ VariationalAnalysis.limitingSubdiff
      (fun z : H ↦ ((VariationalAnalysis.asplundFun g lam z).toReal : EReal)) (e y) ↔ _
    rw [← VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.innerLimitingSubdiff_asplundFun_eq_convexHull hg_prop hg_lsc hlam hlam_lt
        (e y), show e y = lam • y from rfl, hprox_sing (lam • y), convexHull_singleton,
      Set.image_singleton, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact ⟨fun hv ↦ smul_right_injective H (inv_ne_zero hlam.ne') hv, fun hv ↦ by rw [hv]⟩
  have hflip : (innerₗ H).flip = innerₗ H :=
    LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ real_inner_comm a b
  have hhstar_top : ∀ y : H, hstar y ≠ ⊤ := fun y ↦ by
    rw [hhstar_eq]; exact VariationalAnalysis.asplundFun_ne_top hg_prop hlam hlam_lt _
  have hbiconj_at_prox : ∀ y : H, TauCeti.fenchelConjugate (innerₗ H) hstar
      (proxOp g lam (lam • y)) = h (proxOp g lam (lam • y)) := fun y ↦ by
    set u : H := proxOp g lam (lam • y)
    have hu_mem : u ∈ VariationalAnalysis.highOrderProxOp g 2 lam (lam • y) := by
      rw [hprox_sing]; exact Set.mem_singleton _
    have hgu_bot := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp hu_mem
    have hgu_top := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hu_mem
    have hhu_top : h u ≠ ⊤ := EReal.add_ne_top hgu_top (EReal.coe_ne_top _)
    have hreal_sum : (h u).toReal + (hstar y).toReal = ⟪u, y⟫_ℝ := by
      have hhu_r : (h u).toReal = (g u).toReal + ‖u‖ ^ 2 / (2 * lam) := by
        dsimp only [h]
        rw [EReal.toReal_add hgu_top hgu_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
          EReal.toReal_coe]
      rw [hhu_r, hhstar_eq, VariationalAnalysis.toReal_asplundFun_eq_sub_toReal_highOrderMoreauEnv
          hg_prop hlam hlam_lt (lam • y),
        VariationalAnalysis.toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hu_mem,
        Real.rpow_two, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left, real_inner_comm y u]; field_simp [hlam.ne']; ring
    have hy_sub : y ∈ TauCeti.subdifferential (innerₗ H) h u := by
      have hst_top := hhstar_top y; dsimp only [hstar] at hst_top hreal_sum
      rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ H),
        ← EReal.coe_toReal hhu_top (hh_prop.ne_bot u), ← EReal.coe_toReal hst_top
          (hhstar_prop.ne_bot y), ← EReal.coe_add, innerₗ_apply_apply, hreal_sum]
    simpa only [hflip] using
      TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hy_sub
  let hbiconj : H → EReal := TauCeti.fenchelConjugate (innerₗ H) hstar
  have hbiconj_eq : hbiconj = h := by
    ext z; refine le_antisymm (by simpa only [hbiconj, hflip] using
      TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ H) h z) ?_
    rcases eq_or_ne (hbiconj z) ⊤ with hzt | hzt; · rw [hzt]; exact le_top
    have hbi_prop := VariationalAnalysis.isProperPotential_fenchelConjugate_innerₗ
      hhstar_prop hhstar_conv hhstar_lsc
    by_contra! hgt
    obtain ⟨r, hr_gt, hr_lt⟩ : ∃ r : ℝ, (hbiconj z).toReal < r ∧ (r : EReal) < h z := by
      generalize h z = w at hgt ⊢; induction w with
      | bot => exact False.elim (not_lt_bot hgt)
      | top => exact ⟨(hbiconj z).toReal + 1, lt_add_one _, EReal.coe_lt_top _⟩
      | coe s =>
        rw [← EReal.coe_toReal hzt (hbi_prop.ne_bot z), EReal.coe_lt_coe_iff] at hgt
        exact ⟨((hbiconj z).toReal + s) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have hstar_lsc_real : LowerSemicontinuous (fun y : H ↦ (hstar y).toReal) :=
      lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦ by
        rw [show (fun y : H ↦ (hstar y).toReal) ⁻¹' Set.Iic a = {y : H | hstar y ≤ (a : EReal)} by
          ext y; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
          rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hhstar_top y) (hhstar_prop.ne_bot y)]]
        exact lowerSemicontinuous_iff_isClosed_preimage.1 hhstar_lsc a
    have hstar_lb : ∀ y : H, ⟪z, y⟫_ℝ - (hstar y).toReal ≤ (hbiconj z).toReal := fun y ↦ by
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ H) hstar y z
      rw [innerₗ_apply_apply, real_inner_comm] at hle
      change ((⟪z, y⟫_ℝ : ℝ) : EReal) - hstar y ≤ hbiconj z at hle
      rwa [← EReal.coe_toReal (hhstar_top y) (hhstar_prop.ne_bot y),
        ← EReal.coe_toReal hzt (hbi_prop.ne_bot z), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    let C : ℝ := 2 * max 0 ((hstar 0).toReal + (hbiconj z).toReal)
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    have hprox_approx : ∀ ε : ℝ, 0 < ε → ∃ yε : H, proxOp g lam (lam • yε) = z - ε • yε ∧
        ε * ‖yε‖ ^ 2 ≤ C ∧ (h (z - ε • yε)).toReal ≤ (hbiconj z).toReal := fun ε hε ↦ by
      let F : H → ℝ := fun y ↦ (hstar y).toReal - ⟪z, y⟫_ℝ + (ε / 2) * ‖y‖ ^ 2
      have hF_lsc : LowerSemicontinuous F := by
        rw [show F = fun y ↦ (hstar y).toReal + (-⟪z, y⟫_ℝ + (ε / 2) * ‖y‖ ^ 2) from
          funext fun y ↦ by dsimp only [F]; ring]
        exact hstar_lsc_real.add ((continuous_inner.comp
          (continuous_const.prodMk continuous_id)).neg.add
          (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous
      let R : ℝ := Real.sqrt (C / ε) + 1
      have hR_pos : 0 < R := by dsimp only [R]; positivity
      obtain ⟨yε, _, hyε_min⟩ :=
        (hF_lsc.lowerSemicontinuousOn (Metric.closedBall (0 : H) R)).exists_isMinOn
          ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ (isCompact_closedBall (0 : H) R)
      have hF_glob : ∀ y : H, F yε ≤ F y := fun y ↦ by
        by_cases hy : y ∈ Metric.closedBall (0 : H) R; · exact hyε_min hy
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
        have hlt_R : Real.sqrt (C / ε) < ‖y‖ := by dsimp only [R] at hy; linarith
        have hsq : C / ε < ‖y‖ ^ 2 := (Real.sq_sqrt (div_nonneg hC_nn hε.le)).symm.trans_lt
          (pow_lt_pow_left₀ hlt_R (Real.sqrt_nonneg _) two_ne_zero)
        have hmul : C < ε * ‖y‖ ^ 2 := by linarith [(div_lt_iff₀ hε).1 hsq]
        have hF0 : F 0 ≤ F y := by
          dsimp only [F, C] at hmul ⊢; simp only [inner_zero_right, sub_zero, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
          linarith [hstar_lb y, le_max_right (0 : ℝ) ((hstar 0).toReal + (hbiconj z).toReal)]
        exact (hyε_min (Metric.mem_closedBall_self hR_pos.le)).trans hF0
      have hsub : z - ε • yε ∈ TauCeti.subdifferential (innerₗ H) hstar yε := by
        rw [TauCeti.mem_subdifferential_iff]
        refine ⟨hhstar_prop.ne_bot yε, hhstar_top yε, fun w ↦ ?_⟩
        rw [← EReal.coe_toReal (hhstar_top yε) (hhstar_prop.ne_bot yε),
          ← EReal.coe_toReal (hhstar_top w) (hhstar_prop.ne_bot w), ← EReal.coe_add,
          EReal.coe_le_coe_iff, innerₗ_apply_apply, real_inner_comm]
        have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ⟪z - ε • yε, w - yε⟫_ℝ - (ε / 2) * t * ‖w - yε‖ ^ 2 ≤
            (hstar w).toReal - (hstar yε).toReal := by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          have hconv_t := hhstar_conv
            (show (yε, (hstar yε).toReal) ∈ {q : H × ℝ | hstar q.1 ≤ (q.2 : EReal)} from
              by simp [EReal.coe_toReal (hhstar_top yε) (hhstar_prop.ne_bot yε)])
            (show (w, (hstar w).toReal) ∈ {q : H × ℝ | hstar q.1 ≤ (q.2 : EReal)} from
              by simp [EReal.coe_toReal (hhstar_top w) (hhstar_prop.ne_bot w)])
            (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
          simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq] at hconv_t
          rw [show (1 - t) • yε + t • w = yε + t • (w - yε) by module,
            ← EReal.coe_toReal (hhstar_top _) (hhstar_prop.ne_bot _),
            EReal.coe_le_coe_iff] at hconv_t
          have hF_t := hF_glob (yε + t • (w - yε)); dsimp only [F] at hF_t
          rw [show ‖yε + t • (w - yε)‖ ^ 2 =
              ‖yε‖ ^ 2 + 2 * t * ⟪yε, w - yε⟫_ℝ + t ^ 2 * ‖w - yε‖ ^ 2 by
            rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
              mul_pow, sq_abs]; ring, inner_add_right, real_inner_smul_right] at hF_t
          rw [inner_sub_left, real_inner_smul_left]
          exact le_of_mul_le_mul_left (by linarith :
            t * (⟪z, w - yε⟫_ℝ - ε * ⟪yε, w - yε⟫_ℝ - (ε / 2) * t * ‖w - yε‖ ^ 2) ≤
              t * ((hstar w).toReal - (hstar yε).toReal)) ht.1
        have hlim := le_of_tendsto (by fun_prop : Continuous _).continuousWithinAt hev
        simp only [mul_zero, zero_mul, sub_zero] at hlim; linarith
      have hu_eq : proxOp g lam (lam • yε) = z - ε • yε := by
        rw [hsub_hstar yε, Set.mem_singleton_iff] at hsub; exact hsub.symm
      have hF0 := hF_glob 0; dsimp only [F] at hF0
      simp only [inner_zero_right, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero] at hF0
      refine ⟨yε, hu_eq, ?_, ?_⟩
      · have := hstar_lb yε; have := le_max_right (0 : ℝ) ((hstar 0).toReal + (hbiconj z).toReal)
        dsimp only [C]; linarith
      · have hbi_u_top : hbiconj (z - ε • yε) ≠ ⊤ := by
          dsimp only [hbiconj]; rw [← hu_eq, hbiconj_at_prox]
          exact EReal.add_ne_top (VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp
            (by rw [hprox_sing]; exact Set.mem_singleton _)) (EReal.coe_ne_top _)
        have hfy := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ H)).1 hsub
        change hstar yε + hbiconj (z - ε • yε) = (((innerₗ H) yε (z - ε • yε) : ℝ) : EReal) at hfy
        rw [← EReal.coe_toReal (hhstar_top yε) (hhstar_prop.ne_bot yε),
          ← EReal.coe_toReal hbi_u_top (hbi_prop.ne_bot _), ← EReal.coe_add, EReal.coe_eq_coe_iff,
          innerₗ_apply_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_comm z yε] at hfy
        dsimp only [hbiconj] at hfy; rw [← hu_eq, hbiconj_at_prox, hu_eq] at hfy
        have hlb_yε := hstar_lb yε; have heps_nn : 0 ≤ ε * ‖yε‖ ^ 2 := by positivity
        linarith
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.1 (hh_lsc z r hr_lt)
    let ε : ℝ := min 1 (δ ^ 2 / (4 * (C + 1)))
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    obtain ⟨yε, hu_eq, hyε_C, hreal_le⟩ := hprox_approx ε hε_pos
    have hdist : dist (z - ε • yε) z < δ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
      have hmul : (ε * ‖yε‖) ^ 2 ≤ ε * C := by
        calc (ε * ‖yε‖) ^ 2 = ε * (ε * ‖yε‖ ^ 2) := by ring
          _ ≤ ε * C := mul_le_mul_of_nonneg_left hyε_C hε_pos.le
      have hsq_lt : (ε * ‖yε‖) ^ 2 < (δ / 2) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (δ ^ 2 / (4 * (C + 1)))) hC_nn
        have h2 : (δ ^ 2 / (4 * (C + 1))) * C < (δ / 2) ^ 2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hδ_pos]
        linarith
      have hlt2 : ε * ‖yε‖ < δ / 2 := by nlinarith [norm_nonneg yε]
      linarith
    have hhz_gt : (r : EReal) < h (z - ε • yε) := hδ_ball (Metric.mem_ball.2 hdist)
    have hhu_top : h (z - ε • yε) ≠ ⊤ := by
      rw [← hu_eq]; exact EReal.add_ne_top (VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp
        (by rw [hprox_sing]; exact Set.mem_singleton _)) (EReal.coe_ne_top _)
    rw [← EReal.coe_toReal hhu_top (hh_prop.ne_bot _), EReal.coe_lt_coe_iff] at hhz_gt; linarith
  rw [VariationalAnalysis.isStronglyConvexWith_iff,
    show {p : H × ℝ | g p.1 - (((-lam⁻¹ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} =
      {p : H × ℝ | h p.1 ≤ (p.2 : EReal)} by
      ext ⟨y, r⟩
      have hring : -((-lam⁻¹ / 2) * ‖y‖ ^ 2) = ‖y‖ ^ 2 / (2 * lam) := by field_simp [hlam.ne']
      simp only [Set.mem_ofPred_eq, h, sub_eq_add_neg, ← EReal.coe_neg, hring], ← hbiconj_eq]
  exact TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) hstar

/-- `Proposition 2.6`: for a proper l.s.c. function `g` with prox-boundedness threshold
`λ_g > 0`, `Prox_{λ g}` is single-valued on `H` for all `λ ∈ (0, λ_g)` if and only if `g` is
`λ_g⁻¹`-weakly convex (with `∞⁻¹ = 0`), in which case `Prox_{λ g}` is globally Lipschitz for all
`λ ∈ (0, λ_g)`. -/
theorem prox_singleValued_iff_weaklyConvex_and_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hthresh : 0 < VariationalAnalysis.highOrderProxThreshold g 2) :
    ((∀ lam : ℝ, 0 < lam → ENNReal.ofReal lam < VariationalAnalysis.highOrderProxThreshold g 2 →
        ∀ x : H, ∃! p : H, p ∈ VariationalAnalysis.highOrderProxOp g 2 lam x) ↔
      IsWeaklyConvex (VariationalAnalysis.highOrderProxThreshold g 2)⁻¹.toReal g) ∧
    (IsWeaklyConvex (VariationalAnalysis.highOrderProxThreshold g 2)⁻¹.toReal g →
      ∀ lam : ℝ, 0 < lam → ENNReal.ofReal lam < VariationalAnalysis.highOrderProxThreshold g 2 →
        ∃ K : ℝ≥0, LipschitzWith K (proxOp g lam)) := by
  set T : ℝ≥0∞ := VariationalAnalysis.highOrderProxThreshold g 2
  have hrho_lam_lt : ∀ lam : ℝ, 0 < lam → ENNReal.ofReal lam < T → T⁻¹.toReal * lam < 1 := by
    intro lam hlam hlt; rcases eq_or_ne T ⊤ with hT | hT; · simp [hT]
    have hlam_lt_r : lam < T.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hlam.le hT).1 hlt
    rw [ENNReal.toReal_inv, inv_mul_lt_iff₀ (ENNReal.toReal_pos hthresh.ne' hT)]; linarith
  refine ⟨⟨fun hsing ↦ ?_, fun hwc lam hlam hlt x ↦ ?_⟩, fun hwc lam hlam hlt ↦ ?_⟩
  · rw [isWeaklyConvex_iff]; refine ⟨ENNReal.toReal_nonneg, hg_prop, hg_lsc, ?_⟩
    rw [VariationalAnalysis.isStronglyConvexWith_iff_forall_comb hg_prop.ne_bot]
    intro x y hx hy a b ha hb hab
    have hfin : ∀ lam : ℝ, 0 < lam → ENNReal.ofReal lam < T → g (a • x + b • y) ≠ ⊤ ∧
        (g (a • x + b • y)).toReal + a * b * (-lam⁻¹ / 2) * ‖x - y‖ ^ 2 ≤
          a * (g x).toReal + b * (g y).toReal := fun lam hlam hlt ↦ by
      have hsc := isStronglyConvexWith_neg_inv_of_prox_singleValued hg_prop hg_lsc hlam hlt
        (hsing lam hlam hlt)
      have hcomb := (VariationalAnalysis.isStronglyConvexWith_iff_forall_comb hg_prop.ne_bot).1
        hsc hx hy ha hb hab
      have htop : g (a • x + b • y) ≠ ⊤ := fun ht ↦ by
        rw [ht, EReal.top_add_coe] at hcomb; exact EReal.coe_ne_top _ (top_le_iff.1 hcomb)
      rw [← EReal.coe_toReal htop (hg_prop.ne_bot _), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hcomb
      exact ⟨htop, hcomb⟩
    rcases eq_or_ne T ⊤ with hT | hT
    · obtain ⟨htop, _⟩ := hfin 1 zero_lt_one (hT ▸ ENNReal.ofReal_lt_top)
      rw [← EReal.coe_toReal htop (hg_prop.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
      have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : Tendsto (fun n : ℕ ↦ (g (a • x + b • y)).toReal +
          a * b * (-((n : ℝ) + 1)⁻¹ / 2) * ‖x - y‖ ^ 2) atTop
          (𝓝 ((g (a • x + b • y)).toReal + a * b * (-0 / 2) * ‖x - y‖ ^ 2)) :=
        tendsto_const_nhds.add (((ht0.neg.div_const 2).const_mul (a * b)).mul_const (‖x - y‖ ^ 2))
      simpa [hT] using le_of_tendsto hlim (Eventually.of_forall fun n ↦
        (hfin ((n : ℝ) + 1) (by positivity) (hT ▸ ENNReal.ofReal_lt_top)).2)
    · have hT_pos : 0 < T.toReal := ENNReal.toReal_pos hthresh.ne' hT
      let lam : ℕ → ℝ := fun n ↦ T.toReal * ((n : ℝ) + 1) / ((n : ℝ) + 2)
      have hlam_pos : ∀ n : ℕ, 0 < lam n := fun n ↦ by dsimp only [lam]; positivity
      have hlam_lt : ∀ n : ℕ, ENNReal.ofReal (lam n) < T := fun n ↦ by
        rw [ENNReal.ofReal_lt_iff_lt_toReal (hlam_pos n).le hT]
        dsimp only [lam]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      obtain ⟨htop, _⟩ := hfin (lam 0) (hlam_pos 0) (hlam_lt 0)
      rw [← EReal.coe_toReal htop (hg_prop.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hlam_tend : Tendsto lam atTop (𝓝 T.toReal) := by
        have hinv2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
          rw [show (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) = fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹ by
            ext n; field_simp; ring]
          simpa using tendsto_const_nhds.sub hinv2
        simpa [lam, mul_div_assoc] using hratio.const_mul T.toReal
      have hlim : Tendsto (fun n : ℕ ↦ (g (a • x + b • y)).toReal +
          a * b * (-(lam n)⁻¹ / 2) * ‖x - y‖ ^ 2) atTop
          (𝓝 ((g (a • x + b • y)).toReal + a * b * (-T.toReal⁻¹ / 2) * ‖x - y‖ ^ 2)) :=
        tendsto_const_nhds.add ((((hlam_tend.inv₀ hT_pos.ne').neg.div_const 2).const_mul
          (a * b)).mul_const (‖x - y‖ ^ 2))
      have hle := le_of_tendsto hlim (Eventually.of_forall fun n ↦
        (hfin (lam n) (hlam_pos n) (hlam_lt n)).2)
      rwa [ENNReal.toReal_inv]
  · refine ⟨proxOp g lam x, proxOp_mem_highOrderProxOp_of_weaklyConvex hwc hlam
      (hrho_lam_lt lam hlam hlt) x, fun p hp ↦ ?_⟩
    rwa [highOrderProxOp_weaklyConvex_eq_singleton hwc hlam (hrho_lam_lt lam hlam hlt) x,
      Set.mem_singleton_iff] at hp
  · exact ⟨Real.toNNReal (1 - T⁻¹.toReal * lam)⁻¹,
      proxOp_lipschitzWith_of_weaklyConvex hwc hlam (hrho_lam_lt lam hlam hlt)⟩

end WeaklyConvexSection

/-! ### `ε`-Subdifferential and Weak `ε`-Subdifferential (`Prop 2.8`–`Prop 2.12`) -/

section WeakEpsSubdiffSection

/-- `Proposition 2.8` (operator form): for a self-adjoint positive semidefinite operator `A` on
a finite-dimensional real Hilbert space `H` and `g(x) = (1/2) ⟪A x, x⟫ + ⟪b, x⟫`,
`∂_ε g(x) = {A(x + e) + b | (1/2) ⟪A e, e⟫ ≤ ε}` for all `ε : ℝ` (both sides are empty when
`ε < 0`). -/
theorem epsSubdiff_quadratic_psd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (A : H →L[ℝ] H) (hA_symm : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hA_psd : ∀ z : H, 0 ≤ ⟪A z, z⟫_ℝ) (b : H) {ε : ℝ} (x : H) :
    TauCeti.epsSubdifferential (innerₗ H)
      (fun z : H ↦ (((1 / 2) * ⟪A z, z⟫_ℝ + ⟪b, z⟫_ℝ : ℝ) : EReal)) ε x =
      {v : H | ∃ e : H, (1 / 2) * ⟪A e, e⟫_ℝ ≤ ε ∧ v = A (x + e) + b} := by
  have hquad_diff : ∀ d e : H,
      ((1 / 2) * ⟪A (x + d), x + d⟫_ℝ + ⟪b, x + d⟫_ℝ) -
        ((1 / 2) * ⟪A x, x⟫_ℝ + ⟪b, x⟫_ℝ) - ⟪A (x + e) + b, d⟫_ℝ =
        (1 / 2) * ⟪A d, d⟫_ℝ - ⟪A e, d⟫_ℝ := fun d e ↦ by
    have hsym1 : ⟪x, A d⟫_ℝ = ⟪A d, x⟫_ℝ := real_inner_comm (A d) x
    have hsym2 : ⟪A x, d⟫_ℝ = ⟪A d, x⟫_ℝ := (hA_symm x d).trans (real_inner_comm _ _)
    simp only [map_add, inner_add_left, inner_add_right]; linarith
  ext v; simp only [TauCeti.mem_epsSubdifferential_coe_iff, innerₗ_apply_apply, Set.mem_ofPred_eq]
  constructor
  · intro hv
    have hd_ineq : ∀ d : H, ⟪v - A x - b, d⟫_ℝ ≤ (1 / 2) * ⟪A d, d⟫_ℝ + ε := fun d ↦ by
      have h := hv (x + d); rw [add_sub_cancel_left, real_inner_comm v d] at h
      have hid := hquad_diff d 0; simp only [add_zero, map_zero, inner_zero_left, sub_zero] at hid
      rw [inner_add_left] at hid; rw [inner_sub_left, inner_sub_left]; linarith
    let n : ℕ := Module.finrank ℝ H
    let ob : OrthonormalBasis (Fin n) ℝ H := hA_symm.eigenvectorBasis rfl
    let μ : Fin n → ℝ := hA_symm.eigenvalues rfl; let w : H := v - A x - b
    have hw_ker : ∀ i : Fin n, μ i = 0 → ob.repr w i = 0 := fun i hμ0 ↦ by
      have hzero_Ae : A (ob i) = 0 := by
        change (A : H →ₗ[ℝ] H) (hA_symm.eigenvectorBasis rfl i) = 0
        rw [hA_symm.apply_eigenvectorBasis rfl i]
        change μ i • (hA_symm.eigenvectorBasis rfl i) = 0; rw [hμ0, zero_smul]
      have hbound : ∀ t : ℝ, t * ob.repr w i ≤ ε := fun t ↦ by
        have h := hd_ineq (t • ob i)
        rw [map_smul, hzero_Ae, smul_zero, inner_zero_left, mul_zero, zero_add,
          real_inner_smul_right] at h
        rwa [OrthonormalBasis.repr_apply_apply, real_inner_comm]
      by_contra hne
      have h1 := hbound ((ε + 1) / ob.repr w i); rw [div_mul_cancel₀ _ hne] at h1; linarith
    let c : Fin n → ℝ := fun i ↦ if μ i = 0 then 0 else ob.repr w i / μ i
    let e : H := ob.repr.symm (WithLp.toLp 2 c)
    have hAe_eq : A e = w := by
      apply ob.repr.injective; ext i
      have hdiag := hA_symm.eigenvectorBasis_apply_self_apply rfl e i
      change ob.repr (A e) i = μ i * ob.repr e i at hdiag
      rw [hdiag, show ob.repr e i = c i by simp [e]]; dsimp only [c]
      by_cases hμ0 : μ i = 0; · simp [hμ0, hw_ker i hμ0]
      · simp [hμ0, mul_div_cancel₀ _ hμ0]
    refine ⟨e, ?_, by rw [map_add, hAe_eq]; dsimp only [w]; abel⟩
    have he_test := hd_ineq e; change ⟪w, e⟫_ℝ ≤ (1 / 2) * ⟪A e, e⟫_ℝ + ε at he_test
    rw [← hAe_eq] at he_test; linarith
  · rintro ⟨e, he, rfl⟩ z
    have hpsd := hA_psd ((z - x) - e)
    have hsym_ae : ⟪A (z - x), e⟫_ℝ = ⟪A e, z - x⟫_ℝ :=
      (hA_symm (z - x) e).trans (real_inner_comm _ _)
    have hexp : ⟪A ((z - x) - e), (z - x) - e⟫_ℝ =
        ⟪A (z - x), z - x⟫_ℝ - 2 * ⟪A e, z - x⟫_ℝ + ⟪A e, e⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right (A (z - x)), inner_sub_right (A e), hsym_ae]
      ring
    have hid := hquad_diff (z - x) e; rw [add_sub_cancel] at hid
    have hcomm : ⟪z - x, A (x + e) + b⟫_ℝ = ⟪A (x + e) + b, z - x⟫_ℝ := real_inner_comm _ _
    linarith

/-- `Proposition 2.8` (matrix form on `EuclideanSpace ℝ (Fin n)`): for a positive semidefinite
matrix `A : Matrix (Fin n) (Fin n) ℝ` and `b : EuclideanSpace ℝ (Fin n)`,
`∂_ε ((1/2) ⟪A x, x⟫ + ⟪b, x⟫)(x) = {A(x + e) + b | (1/2) ⟪A e, e⟫ ≤ ε}`. -/
theorem epsSubdiff_quadratic_matrix_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (b : EuclideanSpace ℝ (Fin n)) {ε : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        (((1 / 2) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A z, z⟫_ℝ + ⟪b, z⟫_ℝ : ℝ) : EReal)) ε x =
      {v : EuclideanSpace ℝ (Fin n) | ∃ e : EuclideanSpace ℝ (Fin n),
        (1 / 2) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A e, e⟫_ℝ ≤ ε ∧
        v = Matrix.toEuclideanCLM (𝕜 := ℝ) A (x + e) + b} :=
  epsSubdiff_quadratic_psd (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
    (Matrix.isSymmetric_toEuclideanLin_iff.2 hA.isHermitian)
    (fun z ↦ by rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
                simpa using hA.re_dotProduct_nonneg z.ofLp) b x

/-- `Corollary 2.9`: exact `ε`-subdifferential of `z ↦ ‖z - xBar‖ ^ 2 / (2 * lam)` (`lam > 0`)
on any real inner product space (both sides are empty when `ε < 0`). -/
theorem epsSubdiff_half_norm_sq_div {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (xBar : H) {lam ε : ℝ} (hlam : 0 < lam) (x : H) :
    TauCeti.epsSubdifferential (innerₗ H)
      (fun z : H ↦ ((‖z - xBar‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ε x =
      {v : H | ∃ e : H, ‖e‖ ^ 2 ≤ 2 * lam * ε ∧ v = lam⁻¹ • (x - xBar + e)} := by
  ext v; simp only [TauCeti.mem_epsSubdifferential_coe_iff, innerₗ_apply_apply, Set.mem_ofPred_eq]
  have hid : ∀ d e : H,
      ‖(x + d) - xBar‖ ^ 2 / (2 * lam) - ‖x - xBar‖ ^ 2 / (2 * lam) -
        ⟪lam⁻¹ • (x - xBar + e), d⟫_ℝ = ‖d‖ ^ 2 / (2 * lam) - lam⁻¹ * ⟪e, d⟫_ℝ := fun d e ↦ by
    rw [show ‖(x + d) - xBar‖ ^ 2 = ‖x - xBar‖ ^ 2 + 2 * ⟪x - xBar, d⟫_ℝ + ‖d‖ ^ 2 by
      simpa [add_sub_right_comm] using norm_add_sq_real (x - xBar) d,
      real_inner_smul_left, inner_add_left]; field_simp [hlam.ne']; ring
  constructor
  · intro hv; let e : H := lam • v - (x - xBar)
    have hv_eq : v = lam⁻¹ • (x - xBar + e) := by
      dsimp only [e]; rw [add_sub_cancel, inv_smul_smul₀ hlam.ne']
    refine ⟨e, ?_, hv_eq⟩
    have h := hv (x + e); rw [add_sub_cancel_left, hv_eq, real_inner_comm] at h
    have hd := hid e e; rw [real_inner_self_eq_norm_sq] at hd
    have hmul := mul_le_mul_of_nonneg_left (by linarith : lam⁻¹ * ‖e‖ ^ 2 - ‖e‖ ^ 2 / (2 * lam) ≤ ε)
      (show (0 : ℝ) ≤ 2 * lam by positivity)
    rw [show (2 * lam) * (lam⁻¹ * ‖e‖ ^ 2 - ‖e‖ ^ 2 / (2 * lam)) = ‖e‖ ^ 2 by
      field_simp [hlam.ne']; ring] at hmul; linarith
  · rintro ⟨e, he, rfl⟩ z
    have hcs : ⟪e, z - x⟫_ℝ ≤ (1 / 2) * ‖e‖ ^ 2 + (1 / 2) * ‖z - x‖ ^ 2 := by
      nlinarith [real_inner_le_norm e (z - x), sq_nonneg (‖e‖ - ‖z - x‖)]
    have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hlam.le)
    have hmul2 := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ (2 * lam)⁻¹ by positivity)
    have he1 : (2 * lam)⁻¹ * (2 * lam * ε) = ε := by field_simp [hlam.ne']
    have he2 : lam⁻¹ * ((1 / 2) * ‖e‖ ^ 2 + (1 / 2) * ‖z - x‖ ^ 2) =
        (2 * lam)⁻¹ * ‖e‖ ^ 2 + ‖z - x‖ ^ 2 / (2 * lam) := by field_simp [hlam.ne']
    have hd := hid (z - x) e; rw [add_sub_cancel] at hd
    have hcomm := real_inner_comm (z - x) (lam⁻¹ • (x - xBar + e)); linarith

/-- Example (`main.tex:309-311`): `x ↦ -x ^ 2` on `ℝ` is `2`-weakly convex, while its convex
`ε`-subdifferential at `0` is empty for every `ε ≥ 0`. -/
theorem example_neg_sq_weaklyConvex_empty_epsSubdiff :
    IsWeaklyConvex 2 (fun x : ℝ ↦ (-(x ^ 2) : EReal)) ∧
      ∀ ε : ℝ, 0 ≤ ε →
        TauCeti.epsSubdifferential (innerₗ ℝ) (fun x : ℝ ↦ (-(x ^ 2) : EReal)) ε 0 = ∅ := by
  rw [show (fun x : ℝ ↦ (-(x ^ 2) : EReal)) = fun x : ℝ ↦ (((-(x ^ 2) : ℝ) : EReal)) from
    funext fun x ↦ by norm_cast]
  refine ⟨?_, fun ε hε ↦ eq_empty_of_forall_notMem fun v hv ↦ ?_⟩
  · rw [isWeaklyConvex_iff]
    refine ⟨by norm_num, ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
      (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous, ?_⟩
    rw [VariationalAnalysis.isStronglyConvexWith_iff,
      show {p : ℝ × ℝ | (((-(p.1 ^ 2) : ℝ) : EReal)) -
          (((-2 / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} = {p : ℝ × ℝ | 0 ≤ p.2} by
        ext ⟨x, r⟩; simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, sq_abs, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith]
    exact convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0
  · rw [TauCeti.mem_epsSubdifferential_coe_iff] at hv
    let x : ℝ := |v| + Real.sqrt ε + 1
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have h := hv x
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, sub_zero, zero_pow two_ne_zero,
      neg_zero, zero_add] at h
    have hvx : -|v| * x ≤ v * x := mul_le_mul_of_nonneg_right (neg_abs_le v) hx_pos.le
    have hx_sq : |v| * x + ε + x ≤ x ^ 2 := by
      have hsq_r : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε
      have hxr : Real.sqrt ε ≤ x := by dsimp only [x]; linarith [abs_nonneg v]
      have hx_def : x ^ 2 = (|v| + Real.sqrt ε + 1) * x := by dsimp only [x]; ring
      nlinarith [Real.sqrt_nonneg ε, abs_nonneg v]
    dsimp only [x] at *; linarith

/-- `Remark 2.11(i)`: at `ϱ = 0`, `weakEpsSubdiff g ε 0 xBar` agrees with the standard
convex `ε`-subdifferential `TauCeti.epsSubdifferential (innerₗ H) g ε xBar`. -/
theorem weakEpsSubdiff_zero_eq_epsSubdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g : H → EReal) {ε : ℝ} (hε : 0 ≤ ε) (xBar : H) :
    weakEpsSubdiff g ε 0 xBar = TauCeti.epsSubdifferential (innerₗ H) g ε xBar := by
  ext v; simp only [mem_weakEpsSubdiff_iff, TauCeti.mem_epsSubdifferential_iff, innerₗ_apply_apply,
    real_inner_comm _ v, hε, le_rfl, true_and, zero_div, zero_mul, sub_zero]

private lemma ereal_coe_add_coe_le_add_coe_iff {r c₁ c₂ : ℝ} {w : EReal} :
    ((r + c₁ : ℝ) : EReal) ≤ w + (c₂ : EReal) ↔ (r : EReal) ≤ w + ((c₂ - c₁ : ℝ) : EReal) := by
  induction w with
  | bot => simp [-EReal.coe_add, -EReal.coe_sub]
  | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; simp
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

/-- `Remark 2.11(ii)` (first equality): `∂_{ε, ϱ} g(xBar) = ⋂_{δ > 0} ∂_{ε, ϱ + δ} g(xBar)`. -/
theorem weakEpsSubdiff_eq_iInter_rho {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (ε ϱ : ℝ) (xBar : H) :
    weakEpsSubdiff g ε ϱ xBar = ⋂ δ : {δ : ℝ // 0 < δ}, weakEpsSubdiff g ε (ϱ + δ.1) xBar := by
  ext v; simp only [mem_weakEpsSubdiff_iff, Set.mem_iInter, Subtype.forall]
  refine ⟨fun ⟨hε, hϱ, hbot, htop, hall⟩ δ hδ ↦
    ⟨hε, by linarith, hbot, htop, fun x ↦ le_trans (by gcongr; linarith) (hall x)⟩, fun h ↦ ?_⟩
  obtain ⟨hε, _, hbot, htop, _⟩ := h 1 zero_lt_one
  refine ⟨hε, le_of_forall_pos_le_add fun δ hδ ↦ by linarith [(h δ hδ).2.1], hbot, htop, fun x ↦ ?_⟩
  generalize hgx : g x = w
  induction w with
  | bot =>
    have h1 := (h 1 zero_lt_one).2.2.2.2 x; rw [hgx] at h1
    simp [-EReal.coe_mul, -EReal.coe_pow, -EReal.coe_sub, le_bot_iff,
      EReal.add_eq_bot_iff, hbot] at h1
  | top => exact le_top
  | coe s =>
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let δ : ℝ := (2 * η) / (‖x - xBar‖ ^ 2 + 1)
    have hk := (h δ (div_pos (by positivity) (by positivity))).2.2.2.2 x
    rw [hgx, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
    have hbound : (δ / 2) * ‖x - xBar‖ ^ 2 ≤ η := by
      dsimp only [δ]; rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖x - xBar‖]
    linarith

/-- `Remark 2.11(ii)` (second equality): `∂_{ε, ϱ} g(xBar) = ⋂_{δ > 0} ∂_{ε + δ, ϱ} g(xBar)`. -/
theorem weakEpsSubdiff_eq_iInter_eps {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (ε ϱ : ℝ) (xBar : H) :
    weakEpsSubdiff g ε ϱ xBar = ⋂ δ : {δ : ℝ // 0 < δ}, weakEpsSubdiff g (ε + δ.1) ϱ xBar := by
  ext v; simp only [mem_weakEpsSubdiff_iff, Set.mem_iInter, Subtype.forall]
  refine ⟨fun ⟨hε, hϱ, hbot, htop, hall⟩ δ hδ ↦
    ⟨by linarith, hϱ, hbot, htop, fun x ↦ le_trans (by gcongr; linarith) (hall x)⟩, fun h ↦ ?_⟩
  obtain ⟨_, hϱ, hbot, htop, _⟩ := h 1 zero_lt_one
  refine ⟨le_of_forall_pos_le_add fun δ hδ ↦ by linarith [(h δ hδ).1], hϱ, hbot, htop, fun x ↦ ?_⟩
  generalize hgx : g x = w
  induction w with
  | bot =>
    have h1 := (h 1 zero_lt_one).2.2.2.2 x; rw [hgx] at h1
    simp [-EReal.coe_mul, -EReal.coe_pow, -EReal.coe_sub, -EReal.coe_add, le_bot_iff,
      EReal.add_eq_bot_iff, hbot] at h1
  | top => exact le_top
  | coe s =>
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hk := (h δ hδ).2.2.2.2 x
    rw [hgx, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk; linarith

/-- `Remark 2.11(iii)`: `0 ∈ ∂_{ε, ϱ} g(xBar)` iff `ε ≥ 0`, `ϱ ≥ 0`, `g xBar` is finite, and
`g(xBar) ≤ g(x) + (ϱ / 2) ‖x - xBar‖ ^ 2 + ε` for all `x : H`. -/
theorem zero_mem_weakEpsSubdiff_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (ε ϱ : ℝ) (xBar : H) :
    (0 : H) ∈ weakEpsSubdiff g ε ϱ xBar ↔
      0 ≤ ε ∧ 0 ≤ ϱ ∧ g xBar ≠ ⊥ ∧ g xBar ≠ ⊤ ∧
        ∀ x : H, g xBar ≤ g x + (((ϱ / 2) * ‖x - xBar‖ ^ 2 + ε : ℝ) : EReal) := by
  rw [mem_weakEpsSubdiff_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hbot ↦
    and_congr_right fun htop ↦ forall_congr' fun x ↦ ?_
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, inner_zero_left]
  rw [show (g xBar).toReal + (0 - (ϱ / 2) * ‖x - xBar‖ ^ 2 - ε) =
      (g xBar).toReal + (-((ϱ / 2) * ‖x - xBar‖ ^ 2 + ε)) by ring,
    show g x + (((ϱ / 2) * ‖x - xBar‖ ^ 2 + ε : ℝ) : EReal) =
      g x + (((0 - -((ϱ / 2) * ‖x - xBar‖ ^ 2 + ε) : ℝ) : EReal)) by congr 2; ring]
  simpa only [EReal.coe_zero, add_zero] using
    (ereal_coe_add_coe_le_add_coe_iff (r := (g xBar).toReal)
      (c₁ := -((ϱ / 2) * ‖x - xBar‖ ^ 2 + ε)) (c₂ := 0) (w := g x))

/-- `Proposition 2.12(i)`: `∂_{ε, ϱ} g(xBar) = ∂_ε(g + (ϱ/2) ‖·‖²)(xBar) - ϱ xBar`. -/
theorem weakEpsSubdiff_eq_image_epsSubdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g : H → EReal) {ε ϱ : ℝ} (hε : 0 ≤ ε) (hϱ : 0 ≤ ϱ) {xBar : H}
    (hbot : g xBar ≠ ⊥) (htop : g xBar ≠ ⊤) :
    weakEpsSubdiff g ε ϱ xBar =
      (fun v : H ↦ v - ϱ • xBar) ''
        TauCeti.epsSubdifferential (innerₗ H) (shiftQuad g ϱ) ε xBar := by
  have hmem_iff : ∀ v : H,
      v ∈ weakEpsSubdiff g ε ϱ xBar ↔
        v + ϱ • xBar ∈ TauCeti.epsSubdifferential (innerₗ H) (shiftQuad g ϱ) ε xBar := fun v ↦ by
    simp only [mem_weakEpsSubdiff_iff, TauCeti.mem_epsSubdifferential_iff, innerₗ_apply_apply,
      shiftQuad_apply, EReal.add_ne_bot_iff, EReal.coe_ne_bot, and_true, ne_eq,
      EReal.add_eq_top_iff, EReal.coe_ne_top, or_false, hε, hϱ, hbot, htop,
      not_false_eq_true, true_and]
    refine forall_congr' fun x ↦ ?_
    have hquad : (ϱ / 2) * ‖x‖ ^ 2 - (ϱ / 2) * ‖xBar‖ ^ 2 =
        (ϱ / 2) * ‖x - xBar‖ ^ 2 + ⟪ϱ • xBar, x - xBar⟫_ℝ := by
      rw [show ‖x‖ ^ 2 = ‖x - xBar‖ ^ 2 + 2 * ⟪x - xBar, xBar⟫_ℝ + ‖xBar‖ ^ 2 by
        simpa [sub_add_cancel] using norm_add_sq_real (x - xBar) xBar,
        real_inner_smul_left, real_inner_comm xBar (x - xBar)]; ring
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      add_assoc (g xBar).toReal,
      show ⟪x - xBar, v + ϱ • xBar⟫_ℝ = ⟪v, x - xBar⟫_ℝ + ⟪ϱ • xBar, x - xBar⟫_ℝ by
        rw [real_inner_comm, inner_add_left]]
    set c₁ : ℝ := ⟪v, x - xBar⟫_ℝ - (ϱ / 2) * ‖x - xBar‖ ^ 2 - ε
    set c₂ : ℝ := (ϱ / 2) * ‖xBar‖ ^ 2 + (⟪v, x - xBar⟫_ℝ + ⟪ϱ • xBar, x - xBar⟫_ℝ - ε)
    have h1 := ereal_coe_add_coe_le_add_coe_iff (r := (g xBar).toReal) (c₁ := c₁) (c₂ := 0)
      (w := g x)
    have h2 := ereal_coe_add_coe_le_add_coe_iff (r := (g xBar).toReal) (c₁ := c₂)
      (c₂ := (ϱ / 2) * ‖x‖ ^ 2) (w := g x)
    rw [EReal.coe_zero, add_zero] at h1
    rw [show (ϱ / 2) * ‖x‖ ^ 2 - c₂ = 0 - c₁ by dsimp only [c₁, c₂]; linarith [hquad]] at h2
    exact h1.trans h2.symm
  ext v; rw [hmem_iff]
  exact ⟨fun hv ↦ ⟨v + ϱ • xBar, hv, add_sub_cancel_right v (ϱ • xBar)⟩,
    fun ⟨w, hw, heq⟩ ↦ heq ▸ by rwa [sub_add_cancel]⟩

/-- `Proposition 2.12(ii)` (general inclusion `\eqref{sum cup}`):
`⋃_{ε₁ + ε₂ ≤ ε} (∂_{ε₁, ϱ} g(xBar) + ∂_{ε₂, ρ} h(xBar)) ⊆ ∂_{ε, ϱ + ρ}(g + h)(xBar)`. -/
theorem weakEpsSubdiff_sum_supset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g h : H → EReal) {ε ϱ ρ : ℝ} (hε : 0 ≤ ε) (hϱ : 0 ≤ ϱ) (hρ : 0 ≤ ρ) (xBar : H) :
    (⋃ (ε₁ : ℝ) (_ : 0 ≤ ε₁) (ε₂ : ℝ) (_ : 0 ≤ ε₂) (_ : ε₁ + ε₂ ≤ ε),
      (weakEpsSubdiff g ε₁ ϱ xBar + weakEpsSubdiff h ε₂ ρ xBar)) ⊆
      weakEpsSubdiff (g + h) ε (ϱ + ρ) xBar := by
  rintro v hv; simp only [Set.mem_iUnion] at hv
  obtain ⟨ε₁, hε₁, ε₂, hε₂, hε12, v₁, hv₁, v₂, hv₂, rfl⟩ := hv
  rw [mem_weakEpsSubdiff_iff] at hv₁ hv₂ ⊢
  refine ⟨hε, add_nonneg hϱ hρ, EReal.add_ne_bot_iff.2 ⟨hv₁.2.2.1, hv₂.2.2.1⟩,
    EReal.add_ne_top hv₁.2.2.2.1 hv₂.2.2.2.1, fun x ↦ ?_⟩
  have hle_eps : (g + h) xBar +
      ((⟪v₁ + v₂, x - xBar⟫_ℝ - ((ϱ + ρ) / 2) * ‖x - xBar‖ ^ 2 - ε : ℝ) : EReal) ≤
      (g + h) xBar +
        ((⟪v₁ + v₂, x - xBar⟫_ℝ - ((ϱ + ρ) / 2) * ‖x - xBar‖ ^ 2 - (ε₁ + ε₂) : ℝ) : EReal) :=
    add_le_add_right (EReal.coe_le_coe_iff.2 (by linarith)) ((g + h) xBar)
  refine hle_eps.trans (le_trans (le_of_eq ?_) (add_le_add (hv₁.2.2.2.2 x) (hv₂.2.2.2.2 x)))
  simp only [Pi.add_apply]
  rw [← EReal.coe_toReal hv₁.2.2.2.1 hv₁.2.2.1, ← EReal.coe_toReal hv₂.2.2.2.1 hv₂.2.2.1,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, inner_add_left]
  congr 1; ring

private lemma epsSubdiff_add_subset_of_intrinsicInterior {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f₁ f₂ : H → EReal}
    (hf₁_conv : Convex ℝ {p : H × ℝ | f₁ p.1 ≤ (p.2 : EReal)})
    (hf₂_conv : Convex ℝ {p : H × ℝ | f₂ p.1 ≤ (p.2 : EReal)})
    (hf₁_bot : ∀ z : H, f₁ z ≠ ⊥) (hf₂_bot : ∀ z : H, f₂ z ≠ ⊥)
    (hqual : (intrinsicInterior ℝ {z : H | f₁ z ≠ ⊤} ∩
      intrinsicInterior ℝ {z : H | f₂ z ≠ ⊤}).Nonempty)
    {ε : ℝ} {xBar v : H}
    (hv : v ∈ TauCeti.epsSubdifferential (innerₗ H) (f₁ + f₂) ε xBar) :
    ∃ (ε₁ : ℝ) (_ : 0 ≤ ε₁) (ε₂ : ℝ) (_ : 0 ≤ ε₂) (_ : ε₁ + ε₂ ≤ ε),
      ∃ v₁ ∈ TauCeti.epsSubdifferential (innerₗ H) f₁ ε₁ xBar,
      ∃ v₂ ∈ TauCeti.epsSubdifferential (innerₗ H) f₂ ε₂ xBar,
        v = v₁ + v₂ := by
  have hx_sum_top : (f₁ + f₂) xBar ≠ ⊤ := TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ H) hv
  have hx_f₁ : f₁ xBar ≠ ⊤ := fun ht ↦
    hx_sum_top (by simp [Pi.add_apply, ht, EReal.top_add_of_ne_bot (hf₂_bot xBar)])
  have hx_f₂ : f₂ xBar ≠ ⊤ := fun ht ↦
    hx_sum_top (by simp [Pi.add_apply, ht, EReal.add_top_of_ne_bot (hf₁_bot xBar)])
  have hfy := ((TauCeti.mem_epsSubdifferential_iff_add_fenchelConjugate_le (innerₗ H)).1 hv).2.2
  have hconj_top := TauCeti.fenchelConjugate_ne_top_of_mem_epsSubdifferential (innerₗ H) hv
  have hconj_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ H) hx_sum_top v
  let f₁' : H → EReal := fun z ↦ f₁ z - ((⟪z, v⟫_ℝ : ℝ) : EReal)
  have hf₁'_bot : ∀ z : H, f₁' z ≠ ⊥ := fun z ↦ by
    dsimp only [f₁']; rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.add_ne_bot_iff]
    exact ⟨hf₁_bot z, EReal.coe_ne_bot _⟩
  have hf₁'_conv : Convex ℝ {p : H × ℝ | f₁' p.1 ≤ (p.2 : EReal)} := by
    let M : (H × ℝ) →ₗ[ℝ] (H × ℝ) :=
      { toFun p := (p.1, p.2 + ⟪p.1, v⟫_ℝ)
        map_add' p q := by ext <;> simp [inner_add_left]; ring
        map_smul' c p := by ext <;> simp [real_inner_smul_left]; ring }
    rw [show {p : H × ℝ | f₁' p.1 ≤ (p.2 : EReal)} =
        M ⁻¹' {q : H × ℝ | f₁ q.1 ≤ (q.2 : EReal)} by
      ext ⟨z, r⟩; simp only [Set.mem_ofPred_eq, f₁', Set.mem_preimage]; generalize f₁ z = w
      induction w with
      | bot | top => simp
      | coe s =>
        change ((s - ⟪z, v⟫_ℝ : ℝ) : EReal) ≤ (r : EReal) ↔
          (s : EReal) ≤ ((r + ⟪z, v⟫_ℝ : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; exact sub_le_iff_le_add]
    exact hf₁_conv.linear_preimage M
  have hf₁'_dom : {z : H | f₁' z ≠ ⊤} = {z : H | f₁ z ≠ ⊤} := by
    ext z; simp only [Set.mem_ofPred_eq, f₁', sub_eq_add_neg, ← EReal.coe_neg, ne_eq,
      EReal.add_eq_top_iff, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true,
      and_true, and_false, or_false]
  have hinf_eq : (⨅ z : H, (f₁' z + f₂ z)) =
      -TauCeti.fenchelConjugate (innerₗ H) (f₁ + f₂) v := by
    let Φ : H → EReal := fun z ↦ (innerₗ H) z v - (f₁ + f₂) z
    have hneg_sup : -(⨆ z : H, Φ z) = ⨅ z : H, -(Φ z) :=
      le_antisymm (le_iInf fun z ↦ EReal.neg_le_neg_iff.2 (le_iSup Φ z))
        (EReal.neg_le_neg_iff.1 (by
          rw [neg_neg]
          exact iSup_le fun z ↦ EReal.neg_le_neg_iff.1 (by
            rw [neg_neg]; exact iInf_le (fun w : H ↦ -(Φ w)) z)))
    rw [TauCeti.fenchelConjugate_apply]; change (⨅ z : H, (f₁' z + f₂ z)) = -(⨆ z : H, Φ z)
    rw [hneg_sup]; refine iInf_congr fun z ↦ ?_
    dsimp only [f₁', Φ, Pi.add_apply, innerₗ_apply_apply]
    generalize f₁ z = w₁; generalize f₂ z = w₂
    induction w₁ with
    | bot => simp
    | top => induction w₂ <;> simp
    | coe s₁ =>
      induction w₂ with
      | bot => simp
      | top => rw [← EReal.coe_sub, EReal.coe_add_top, EReal.coe_add_top]; simp
      | coe s₂ => rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub,
          ← EReal.coe_neg, EReal.coe_eq_coe_iff]; ring
  obtain ⟨_, ⟨ψ, hψ_f₁', hψ_f₂, hgap⟩, -⟩ :=
    Convex.fenchel_rockafellar_duality_intrinsicInterior
      hf₁'_conv hf₂_conv hf₁'_bot hf₂_bot (hf₁'_dom ▸ hqual)
      (by rw [hinf_eq, ne_eq, EReal.neg_eq_bot_iff]; exact hconj_top)
  let v₂ : H := -((InnerProductSpace.toDual ℝ H).symm ψ); let v₁ : H := v - v₂
  have hψ_apply : ∀ z : H, ψ z = -⟪z, v₂⟫_ℝ := fun z ↦ by
    dsimp only [v₂]
    rw [inner_neg_right, real_inner_comm, InnerProductSpace.toDual_symm_apply, neg_neg]
  have hconj_f₁ : TauCeti.fenchelConjugate (topDualPairing ℝ H).flip f₁' ψ =
      TauCeti.fenchelConjugate (innerₗ H) f₁ v₁ := by
    rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
    refine iSup_congr fun z ↦ ?_
    simp only [f₁', LinearMap.flip_apply, topDualPairing_apply, hψ_apply, innerₗ_apply_apply, v₁]
    generalize f₁ z = w; induction w with
    | bot | top => simp
    | coe s => rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
        inner_sub_right]; ring
  have hconj_f₂ : TauCeti.fenchelConjugate (topDualPairing ℝ H).flip f₂ (-ψ) =
      TauCeti.fenchelConjugate (innerₗ H) f₂ v₂ := by
    rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
    exact iSup_congr fun z ↦ by simp [hψ_apply]
  rw [hinf_eq, hconj_f₁, hconj_f₂] at hgap; rw [hconj_f₁] at hψ_f₁'; rw [hconj_f₂] at hψ_f₂
  have hf₁v₁_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ H) hx_f₁ v₁
  have hf₂v₂_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ H) hx_f₂ v₂
  have hgap_real : (TauCeti.fenchelConjugate (innerₗ H) (f₁ + f₂) v).toReal =
      (TauCeti.fenchelConjugate (innerₗ H) f₁ v₁).toReal +
        (TauCeti.fenchelConjugate (innerₗ H) f₂ v₂).toReal := by
    rw [← EReal.coe_toReal hconj_top hconj_bot, ← EReal.coe_toReal hψ_f₁' hf₁v₁_bot,
      ← EReal.coe_toReal hψ_f₂ hf₂v₂_bot] at hgap; norm_cast at hgap ⊢; linarith
  have hfy_real : (f₁ xBar).toReal + (f₂ xBar).toReal +
      (TauCeti.fenchelConjugate (innerₗ H) (f₁ + f₂) v).toReal ≤ ⟪xBar, v⟫_ℝ + ε := by
    simp only [Pi.add_apply, innerₗ_apply_apply] at hfy
    rwa [← EReal.coe_toReal hx_f₁ (hf₁_bot xBar), ← EReal.coe_toReal hx_f₂ (hf₂_bot xBar),
      ← EReal.coe_toReal hconj_top hconj_bot, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hfy
  let ε₁ : ℝ := (f₁ xBar).toReal + (TauCeti.fenchelConjugate (innerₗ H) f₁ v₁).toReal - ⟪xBar, v₁⟫_ℝ
  let ε₂ : ℝ := (f₂ xBar).toReal + (TauCeti.fenchelConjugate (innerₗ H) f₂ v₂).toReal - ⟪xBar, v₂⟫_ℝ
  have hε12 : ε₁ + ε₂ ≤ ε := by
    have hv_in : ⟪xBar, v⟫_ℝ = ⟪xBar, v₁⟫_ℝ + ⟪xBar, v₂⟫_ℝ := by
      rw [show v = v₁ + v₂ from (sub_add_cancel v v₂).symm, inner_add_right]
    dsimp only [ε₁, ε₂]; linarith
  refine ⟨ε₁, ?_, ε₂, ?_, hε12, v₁,
    (TauCeti.mem_epsSubdifferential_iff_toReal_add_toReal_fenchelConjugate_le (innerₗ H)).2
      ⟨hf₁_bot xBar, hx_f₁, hψ_f₁', by dsimp only [ε₁]; rw [innerₗ_apply_apply]; linarith⟩, v₂,
    (TauCeti.mem_epsSubdifferential_iff_toReal_add_toReal_fenchelConjugate_le (innerₗ H)).2
      ⟨hf₂_bot xBar, hx_f₂, hψ_f₂, by dsimp only [ε₂]; rw [innerₗ_apply_apply]; linarith⟩,
    (sub_add_cancel v v₂).symm⟩
  · have := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hx_f₁ hψ_f₁'
    rw [innerₗ_apply_apply] at this; dsimp only [ε₁]; linarith
  · have := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hx_f₂ hψ_f₂
    rw [innerₗ_apply_apply] at this; dsimp only [ε₂]; linarith

/-- `Proposition 2.12(ii)` (exact sum rule `\eqref{sum cup}` under relative-interior
qualification on a finite-dimensional real Hilbert space):
`∂_{ε, ϱ + ρ}(g + h)(xBar) = ⋃_{ε₁ + ε₂ ≤ ε} (∂_{ε₁, ϱ} g(xBar) + ∂_{ε₂, ρ} h(xBar))`. -/
theorem weakEpsSubdiff_sum_eq_of_intrinsicInterior {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {ϱ ρ ε : ℝ} {g h : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hh : IsWeaklyConvex ρ h) (hε : 0 ≤ ε)
    (hqual : (intrinsicInterior ℝ {z : H | g z ≠ ⊤} ∩
      intrinsicInterior ℝ {z : H | h z ≠ ⊤}).Nonempty) (xBar : H) :
    weakEpsSubdiff (g + h) ε (ϱ + ρ) xBar =
      ⋃ (ε₁ : ℝ) (_ : 0 ≤ ε₁) (ε₂ : ℝ) (_ : 0 ≤ ε₂) (_ : ε₁ + ε₂ ≤ ε),
        (weakEpsSubdiff g ε₁ ϱ xBar + weakEpsSubdiff h ε₂ ρ xBar) := by
  have hg_raw := isWeaklyConvex_iff.1 hg; have hh_raw := isWeaklyConvex_iff.1 hh
  refine Subset.antisymm (fun v hv ↦ ?_)
    (weakEpsSubdiff_sum_supset g h hε hg_raw.1 hh_raw.1 xBar)
  have hv_mem := mem_weakEpsSubdiff_iff.1 hv
  have hgx_bot := hg_raw.2.1.ne_bot xBar; have hhx_bot := hh_raw.2.1.ne_bot xBar
  have hgx_top : g xBar ≠ ⊤ := fun ht ↦
    hv_mem.2.2.2.1 (by simp [Pi.add_apply, ht, EReal.top_add_of_ne_bot hhx_bot])
  have hhx_top : h xBar ≠ ⊤ := fun ht ↦
    hv_mem.2.2.2.1 (by simp [Pi.add_apply, ht, EReal.add_top_of_ne_bot hgx_bot])
  have hshift_sum : shiftQuad (g + h) (ϱ + ρ) = shiftQuad g ϱ + shiftQuad h ρ := by
    ext z; simp only [shiftQuad_apply, Pi.add_apply]
    generalize hg_z : g z = w₁; generalize hh_z : h z = w₂
    induction w₁ with
    | bot => simp
    | top =>
      have hw₂_bot : w₂ ≠ ⊥ := hh_z ▸ hh_raw.2.1.ne_bot z
      rw [EReal.top_add_of_ne_bot hw₂_bot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨hw₂_bot, EReal.coe_ne_bot _⟩)]
    | coe s₁ =>
      induction w₂ with
      | bot => simp
      | top => rw [EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
          EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩)]
      | coe s₂ => rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
          ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  rw [weakEpsSubdiff_eq_image_epsSubdifferential (g + h) hε (add_nonneg hg_raw.1 hh_raw.1)
    hv_mem.2.2.1 hv_mem.2.2.2.1, hshift_sum] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have hdom₁ : {z : H | shiftQuad g ϱ z ≠ ⊤} = {z : H | g z ≠ ⊤} := by
    ext z; simp only [Set.mem_ofPred_eq, shiftQuad_apply, ne_eq, EReal.add_eq_top_iff,
      EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, and_true, and_false, or_false]
  have hdom₂ : {z : H | shiftQuad h ρ z ≠ ⊤} = {z : H | h z ≠ ⊤} := by
    ext z; simp only [Set.mem_ofPred_eq, shiftQuad_apply, ne_eq, EReal.add_eq_top_iff,
      EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, and_true, and_false, or_false]
  obtain ⟨ε₁, hε₁, ε₂, hε₂, hε12, w₁, hw₁, w₂, hw₂, rfl⟩ :=
    epsSubdiff_add_subset_of_intrinsicInterior
      (shiftQuad_convex_epigraph hg) (shiftQuad_convex_epigraph hh)
      (shiftQuad_isProperPotential hg).ne_bot (shiftQuad_isProperPotential hh).ne_bot
      (by rwa [hdom₁, hdom₂]) hw
  simp only [Set.mem_iUnion, Set.mem_add]
  exact ⟨ε₁, hε₁, ε₂, hε₂, hε12, w₁ - ϱ • xBar,
    (weakEpsSubdiff_eq_image_epsSubdifferential g hε₁ hg_raw.1 hgx_bot hgx_top).symm ▸
      ⟨w₁, hw₁, rfl⟩, w₂ - ρ • xBar,
    (weakEpsSubdiff_eq_image_epsSubdifferential h hε₂ hh_raw.1 hhx_bot hhx_top).symm ▸
      ⟨w₂, hw₂, rfl⟩, by rw [add_smul]; abel⟩

/-- `Proposition 2.12(ii)` (inclusion `\eqref{sum rule eps}`):
`∂_{ε, ϱ + ρ}(g + h)(xBar) ⊆ ∂_{ε, ϱ} g(xBar) + ∂_{ε, ρ} h(xBar)` under relative-interior
qualification. -/
theorem weakEpsSubdiff_sum_subset_of_intrinsicInterior {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {ϱ ρ ε : ℝ} {g h : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hh : IsWeaklyConvex ρ h) (hε : 0 ≤ ε)
    (hqual : (intrinsicInterior ℝ {z : H | g z ≠ ⊤} ∩
      intrinsicInterior ℝ {z : H | h z ≠ ⊤}).Nonempty) (xBar : H) :
    weakEpsSubdiff (g + h) ε (ϱ + ρ) xBar ⊆
      weakEpsSubdiff g ε ϱ xBar + weakEpsSubdiff h ε ρ xBar := by
  intro v hv; rw [weakEpsSubdiff_sum_eq_of_intrinsicInterior hg hh hε hqual xBar] at hv
  simp only [Set.mem_iUnion] at hv ⊢
  obtain ⟨ε₁, hε₁, ε₂, hε₂, hε12, v₁, hv₁, v₂, hv₂, rfl⟩ := hv
  rw [mem_weakEpsSubdiff_iff] at hv₁ hv₂
  exact ⟨v₁, (mem_weakEpsSubdiff_iff).2 ⟨hε, hv₁.2.1, hv₁.2.2.1, hv₁.2.2.2.1,
    fun x ↦ le_trans (by gcongr; linarith) (hv₁.2.2.2.2 x)⟩, v₂, (mem_weakEpsSubdiff_iff).2
    ⟨hε, hv₂.2.1, hv₂.2.2.1, hv₂.2.2.2.1,
      fun x ↦ le_trans (by gcongr; linarith) (hv₂.2.2.2.2 x)⟩, rfl⟩

end WeakEpsSubdiffSection

/-! ### Kurdyka–Łojasiewicz Equivalence and Power-Law Profiles (`Definition 2.13`) -/

section KLSection

private lemma deriv_klPowerFun {M q t : ℝ} (ht : 0 < t) :
    deriv (klPowerFun M q) t = M * (1 - q) * t ^ (-q) := by
  have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := 1 - q) (Or.inl ht.ne')).const_mul M
  rw [show M * ((1 - q) * t ^ (1 - q - 1)) = M * (1 - q) * t ^ (-q) by
    rw [← mul_assoc]; congr 2; ring] at h1
  rw [klPowerFun_def]; exact h1.deriv

private lemma exists_pos_le_ennreal {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ η :=
  ⟨if η = ⊤ then 1 else η.toReal,
    by split_ifs with h; exacts [zero_lt_one, ENNReal.toReal_pos hη.ne' h],
    by split_ifs with h; exacts [h ▸ le_top, ENNReal.ofReal_toReal_le]⟩

private lemma exists_between_ofReal_lt {t : ℝ} (ht : 0 ≤ t) {η : ℝ≥0∞}
    (hlt : ENNReal.ofReal t < η) : ∃ r : ℝ, t < r ∧ ENNReal.ofReal r < η := by
  by_cases hη : η = ⊤
  · exact ⟨t + 1, lt_add_one t, hη ▸ ENNReal.ofReal_lt_top⟩
  · have ht_lt : t < η.toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht hη).1 hlt
    exact ⟨(t + η.toReal) / 2, by linarith,
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hη).2 (by linarith)⟩

/-- For `M > 0`, `q ∈ [0, 1)`, and any horizon `η ∈ (0, ∞]`, `klPowerFun M q` is a KL
desingularizing function on `[0, η)`. -/
theorem isKLDesingularizer_klPowerFun {M q : ℝ} (hM : 0 < M) (hq : q ∈ Set.Ico 0 1)
    {η : ℝ≥0∞} (hη : 0 < η) : IsKLDesingularizer η (klPowerFun M q) := by
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2; have hc_pos : 0 < M * (1 - q) := mul_pos hM h1q_pos
  have hprof_eq : ∀ t : ℝ, 0 ≤ t →
      klPowerFun M q t = TauCeti.lojasiewiczProfile (M * (1 - q)) q t := fun t ht ↦ by
    rw [klPowerFun_apply, TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hq.2 ht,
      mul_div_cancel_right₀ M h1q_pos.ne']
  have hdes_on : ∀ r : ℝ, 0 < r → TauCeti.IsDesingularizingOn r (klPowerFun M q) := fun r hr ↦ by
    have hdes := TauCeti.isDesingularizingOn_lojasiewiczProfile hr hc_pos hq
    refine ⟨hr, by simp [klPowerFun_apply, Real.zero_rpow h1q_pos.ne'],
      hdes.continuousOn.congr fun t ht ↦ hprof_eq t ht.1,
      hdes.concaveOn.congr fun t ht ↦ (hprof_eq t ht.1).symm, fun t ht ↦ ?_⟩
    have hd : HasDerivAt (fun y ↦ M * y ^ (1 - q)) (M * (1 - q) * t ^ (-q)) t := by
      have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := 1 - q) (Or.inl ht.1.ne')).const_mul M
      rwa [show M * ((1 - q) * t ^ (1 - q - 1)) = M * (1 - q) * t ^ (-q) by
        rw [← mul_assoc]; congr 2; ring] at h1
    rw [klPowerFun_def]
    exact ⟨hd.differentiableAt, hd.deriv.symm ▸ mul_pos hc_pos (Real.rpow_pos_of_pos ht.1 _)⟩
  have hopen_pos : IsOpen {t : ℝ | 0 < t ∧ ENNReal.ofReal t < η} :=
    isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  rw [isKLDesingularizer_iff]
  refine ⟨hη, by simp [klPowerFun_apply, Real.zero_rpow h1q_pos.ne'],
    fun t ht _ ↦ by rw [klPowerFun_apply]; exact mul_nonneg hM.le (Real.rpow_nonneg ht _),
    ?_, ?_, ?_, fun t ht _ ↦ (hdes_on (t + 1) (by linarith)).deriv_pos ⟨ht, lt_add_one t⟩⟩
  · intro t ht; obtain ⟨r, hr_gt, _⟩ := exists_between_ofReal_lt ht.1 ht.2
    exact ((hdes_on r (lt_of_le_of_lt ht.1 hr_gt)).continuousOn.continuousWithinAt
      (x := t) ⟨ht.1, hr_gt⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < η} (Iio_mem_nhds hr_gt))
        (fun s ⟨⟨hs0, _⟩, (hsr : s < r)⟩ ↦ ⟨hs0, hsr⟩))
  · refine ⟨fun x hx y hy a b ha hb hab ↦
      ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩,
      fun x hx y hy a b ha hb hab ↦
        (hdes_on (max x y + 1) (by linarith [hx.1, le_max_left x y])).concaveOn.2
          ⟨hx.1, by linarith [le_max_left x y]⟩ ⟨hy.1, by linarith [le_max_right x y]⟩ ha hb hab⟩
    have hmax : a * x + b * y ≤ max x y := by
      calc a * x + b * y ≤ a * max x y + b * max x y :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) ha)
              (mul_le_mul_of_nonneg_left (le_max_right x y) hb)
        _ = max x y := by rw [← add_mul, hab, one_mul]
    exact (ENNReal.ofReal_le_ofReal hmax).trans_lt
      (by rw [ENNReal.ofReal_max]; exact max_lt hx.2 hy.2)
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen_pos]
    refine ⟨fun t ht ↦ ((hdes_on (t + 1) (by linarith [ht.1])).differentiableAt
      ⟨ht.1, lt_add_one t⟩).differentiableWithinAt, by simp, contDiffOn_zero.2 fun t ht ↦ ?_⟩
    exact (((VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn
      (hdes_on (t + 1) (by linarith [ht.1]))).continuousOn_deriv_of_isOpen isOpen_Ioo
      le_rfl).continuousAt (Ioo_mem_nhds ht.1 (lt_add_one t))).continuousWithinAt

/-- Equivalence between `HasKLPropertyAt φ xBar` (`Definition 2.13`) and
`(limitingSubdiff φ xBar).Nonempty ∧ VariationalAnalysis.HasLocalSubdiffKLAt φ xBar`. -/
theorem hasKLPropertyAt_iff_hasLocalSubdiffKLAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal} {xBar : E} :
    HasKLPropertyAt φ xBar ↔
      (VariationalAnalysis.limitingSubdiff φ xBar).Nonempty ∧
        VariationalAnalysis.HasLocalSubdiffKLAt φ xBar := by
  rw [hasKLPropertyAt_iff]; constructor
  · rintro ⟨ψ, hkl⟩; rw [hasDesingularizedKLAt_iff] at hkl
    rcases hkl with ⟨⟨ξ, hξ⟩, η, U, hU, hdes, hkl⟩; rw [isKLDesingularizer_iff] at hdes
    obtain ⟨r, hr_pos, hr_le⟩ := exists_pos_le_ennreal hdes.1
    have hopen : IsOpen {t : ℝ | 0 < t ∧ ENNReal.ofReal t < η} :=
      isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)
    have hsub_ico : Set.Ico 0 r ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < η} := fun t ht ↦
      ⟨ht.1, lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr_pos).2 ht.2) hr_le⟩
    have hsub_ioo : Set.Ioo 0 r ⊆ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < η} := fun t ht ↦
      ⟨ht.1, lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr_pos).2 ht.2) hr_le⟩
    refine ⟨⟨ξ, hξ⟩, hξ.1, hξ.2.1, U, hU, r, ψ,
      ⟨hr_pos, hdes.2.1, hdes.2.2.2.1.mono hsub_ico,
        hdes.2.2.2.2.1.subset hsub_ico (convex_Ico 0 r),
        fun t ht ↦ ⟨(hdes.2.2.2.2.2.1.differentiableOn one_ne_zero t (hsub_ioo ht)).differentiableAt
          (hopen.mem_nhds (hsub_ioo ht)), hdes.2.2.2.2.2.2 t ht.1 (hsub_ioo ht).2⟩⟩,
      fun x hx hxbot hxtop hxval ζ hζ ↦ hkl x hx hxbot hxtop hxval.1
        (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr_pos).2 (by linarith [hxval.2])) hr_le)
        ζ hζ⟩
  · rintro ⟨hne, _, _, U, hU, η, ψ, hdes, hkl⟩
    refine ⟨ψ, ?_⟩; rw [hasDesingularizedKLAt_iff]
    refine ⟨hne, ENNReal.ofReal η, U, hU, ?_, fun x hx hxbot hxtop hxlt hxη ζ hζ ↦ hkl x hx hxbot
      hxtop ⟨hxlt, by linarith [(ENNReal.ofReal_lt_ofReal_iff hdes.eta_pos).1 hxη]⟩ ζ hζ⟩
    rw [isKLDesingularizer_iff,
      show {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ENNReal.ofReal η} = Set.Ico 0 η by
        ext t; simp [ENNReal.ofReal_lt_ofReal_iff hdes.eta_pos],
      show {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ENNReal.ofReal η} = Set.Ioo 0 η by
        ext t; simp [ENNReal.ofReal_lt_ofReal_iff hdes.eta_pos]]
    exact ⟨ENNReal.ofReal_pos.2 hdes.eta_pos, hdes.map_zero,
      fun t ht1 ht2 ↦ hdes.nonneg ⟨ht1, (ENNReal.ofReal_lt_ofReal_iff hdes.eta_pos).1 ht2⟩,
      hdes.continuousOn, hdes.concaveOn,
      VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn hdes,
      fun t ht1 ht2 ↦ hdes.deriv_pos ⟨ht1, (ENNReal.ofReal_lt_ofReal_iff hdes.eta_pos).1 ht2⟩⟩

/-- `main.tex:414`: every nonstationary point `xBar ∈ dom ∂φ` with `0 ∉ ∂φ(xBar)` satisfies
the KL property `HasKLPropertyAt φ xBar`. -/
theorem hasKLPropertyAt_of_nonstationary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {xBar : E} (hne : (VariationalAnalysis.limitingSubdiff φ xBar).Nonempty)
    (h0 : (0 : E →L[ℝ] ℝ) ∉ VariationalAnalysis.limitingSubdiff φ xBar) :
    HasKLPropertyAt φ xBar :=
  let ⟨ξ, hξ⟩ := hne
  hasKLPropertyAt_iff_hasLocalSubdiffKLAt.2 ⟨⟨ξ, hξ⟩,
    VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff hξ.1 hξ.2.1 h0⟩

/-- `HasDesingularizedKLAt φ xBar (klPowerFun M q)` (`q ∈ (0, 1)`, `M > 0`) implies
`VariationalAnalysis.HasSubdiffLojasiewiczAt φ xBar q`. -/
theorem hasSubdiffLojasiewiczAt_of_hasDesingularizedKLAt_klPowerFun {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → EReal} {xBar : E} {M q : ℝ}
    (hM : 0 < M) (hq : q ∈ Set.Ioo 0 1) (hkl : HasDesingularizedKLAt φ xBar (klPowerFun M q)) :
    VariationalAnalysis.HasSubdiffLojasiewiczAt φ xBar q := by
  rw [hasDesingularizedKLAt_iff] at hkl
  rcases hkl with ⟨⟨ξ, hξ⟩, η, U, hU, hdes, hkl_ineq⟩; rw [isKLDesingularizer_iff] at hdes
  obtain ⟨r, hr_pos, hr_le⟩ := exists_pos_le_ennreal hdes.1
  rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_mul_rpow]
  refine ⟨hq, hξ.1, hξ.2.1, U, hU, r, hr_pos, M, hM, fun y hy hybot hytop hyval ζ hζ ↦ ?_⟩
  rw [← deriv_klPowerFun (sub_pos.2 hyval.1)]
  exact hkl_ineq y hy hybot hytop hyval.1
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr_pos).2 (by linarith [hyval.2])) hr_le) ζ hζ

/-- Conversely, `VariationalAnalysis.HasSubdiffLojasiewiczAt φ xBar q` at `xBar ∈ dom ∂φ` implies
`∃ M > 0, HasDesingularizedKLAt φ xBar (klPowerFun M q)`. -/
theorem hasDesingularizedKLAt_klPowerFun_of_hasSubdiffLojasiewiczAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → EReal} {xBar : E} {q : ℝ}
    (hne : (VariationalAnalysis.limitingSubdiff φ xBar).Nonempty)
    (hloj : VariationalAnalysis.HasSubdiffLojasiewiczAt φ xBar q) :
    ∃ M > (0 : ℝ), HasDesingularizedKLAt φ xBar (klPowerFun M q) := by
  rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_mul_rpow] at hloj
  rcases hloj with ⟨hq, _, _, U, hU, η, hη, c, hc, hkl⟩; simp only [hasDesingularizedKLAt_iff]
  refine ⟨c, hc, hne, ENNReal.ofReal η, U, hU,
    isKLDesingularizer_klPowerFun hc ⟨hq.1.le, hq.2⟩ (ENNReal.ofReal_pos.2 hη),
    fun y hy hybot hytop hylt hyη ζ hζ ↦ ?_⟩
  rw [deriv_klPowerFun (sub_pos.2 hylt)]
  exact hkl y hy hybot hytop ⟨hylt, by linarith [(ENNReal.ofReal_lt_ofReal_iff hη).1 hyη]⟩ ζ hζ

end KLSection

end Papers.arxiv_2307_15596
