module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Macías-Virgós, Reihaneh Mehrabi,
   "Relative De Rham cohomology in diffeological spaces", arXiv:2306.06478,
   https://arxiv.org/abs/2306.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_06478.HorizontalForms

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity

/-!
# Diffeology, Mayer-Vietoris Partition of Unity, and De Rham Cohomology of the Circle

This module formalizes the circle examples from Enrique Macías-Virgós and Reihaneh Mehrabi,
*Relative De Rham cohomology in diffeological spaces* (`arXiv:2306.06478v1`, Section 12):

1. **Manifold diffeology and exponential subduction**: equips `Circle` with the scoped manifold
   diffeology `instDiffeologicalSpaceCircle`, proves smoothness and the subduction property of
   `Circle.exp : ℝ → Circle` via the branch-cut-free half-angle inverse, and constructs the
   one-plot generating family `circleExpOpenPlot`.
2. **Two-chart generating family (`Example CIRCLE`)**: defines the open interval domain
   `circleChartDomain = (0, 2π)` in `EuclideanSpace ℝ (Fin 1)` and the two injective plots
   `circlePlotPos` and `circlePlotNeg` matching `α_ε(t) = (-ε sin t, ε cos t)` for `ε = ±1`,
   proves that `circleCharts = ![circlePlotPos, circlePlotNeg]` is a generating family, and proves
   vanishing of positive-degree cohomology and horizontal pullbacks on both charts.
3. **Horizontal Mayer-Vietoris surjectivity**: constructs an explicit smooth partition of unity on
   the pullback of `circlePlotPos` and `circlePlotNeg` using `ContDiffBump`, proving
   `HasMayerVietorisSurj circlePlotPos.toFun circlePlotNeg.toFun` in every degree `k : ℕ`.
4. **De Rham cohomology of `Circle`**: descends `DifferentialForm.dx` along `Circle.exp` to the
   closed volume form `circleVol`, proves vanishing of forms and cohomology in degrees `≥ 2`,
   defines the period functional `circlePeriod`, proves `[circleVol] ≠ 0`, and establishes
   `H^0(Circle) ≃ₗ[ℝ] ℝ` and `H^1(Circle) ≃ₗ[ℝ] ℝ`.

## Main declarations

* `Papers.arxiv_2306_06478.instDiffeologicalSpaceCircle`,
  `Papers.arxiv_2306_06478.isSubduction_circleExp`,
  `Papers.arxiv_2306_06478.circleExpOpenPlot`,
  `Papers.arxiv_2306_06478.isGeneratingFamily_circleExpOpenPlot`.
* `Papers.arxiv_2306_06478.circleChartDomain`, `Papers.arxiv_2306_06478.circlePlotPos`,
  `Papers.arxiv_2306_06478.circlePlotNeg`, `Papers.arxiv_2306_06478.circleCharts`,
  `Papers.arxiv_2306_06478.isGeneratingFamily_circleCharts`,
  `Papers.arxiv_2306_06478.hasMayerVietorisSurj_circleCharts`.
* `Papers.arxiv_2306_06478.circleVol`, `Papers.arxiv_2306_06478.circlePeriod`,
  `Papers.arxiv_2306_06478.circleVol_cohom_ne_zero`,
  `Papers.arxiv_2306_06478.circleCohomZeroEquiv`,
  `Papers.arxiv_2306_06478.circleCohomOneEquiv`,
  `Papers.arxiv_2306_06478.subsingleton_circleCohom_ge_two`.

## Source correspondence

* `arXiv:2306.06478v1` (`main.tex`):
  Section 12 (Examples 12.3 and 12.6, lines 775–779 and 813–815).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Manifold Topology Diffeology

namespace Papers.arxiv_2306_06478

/-! ### 1. Manifold diffeology and exponential subduction on `Circle` -/

/-- Scoped manifold diffeology on `Circle` induced by its smooth 1-manifold structure modeled on
`EuclideanSpace ℝ (Fin 1)`. -/
scoped instance instDiffeologicalSpaceCircle : DiffeologicalSpace Circle :=
  TauCeti.manifoldDiffeology (EuclideanSpace ℝ (Fin 1)) Circle

/-- Scoped compatibility instance identifying `instDiffeologicalSpaceCircle` with the smooth
manifold structure on `Circle`. -/
scoped instance instIsContMDiffCompatibleCircle :
    TauCeti.IsContMDiffCompatible (EuclideanSpace ℝ (Fin 1)) Circle :=
  TauCeti.isContMDiffCompatible_iff_eq_manifoldDiffeology.mpr rfl

/-- The exponential map `Circle.exp : ℝ → Circle` is diffeologically smooth. -/
theorem dSmooth_circleExp : DSmooth Circle.exp :=
  (contMDiff_circleExp (m := (⊤ : ℕ∞))).dSmooth

/-! #### Private half-angle and Euclidean calculus helpers -/

private lemma circle_re_add_one_pos {u : Circle} (hu : u ≠ -1) : 0 < 1 + (u : ℂ).re := by
  have hnorm : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (u : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  have hge : -1 ≤ (u : ℂ).re := by nlinarith
  rcases lt_or_eq_of_le hge with hlt | heq
  · linarith
  · exfalso
    have him : (u : ℂ).im = 0 := by nlinarith
    apply hu; apply Subtype.ext; apply Complex.ext <;> simp [← heq, him]

private lemma circleExp_two_arctan {u : Circle} (hpos : 0 < 1 + (u : ℂ).re) :
    Circle.exp (2 * Real.arctan ((u : ℂ).im / (1 + (u : ℂ).re))) = u := by
  set x : ℝ := (u : ℂ).re
  set y : ℝ := (u : ℂ).im
  have h1x : 1 + x ≠ 0 := hpos.ne'
  have hnorm : x ^ 2 + y ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (u : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  set t : ℝ := y / (1 + x) with ht
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  have hsq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hden_pos.le
  have hden : 1 + t ^ 2 = 2 / (1 + x) := by
    rw [ht]
    field_simp [h1x]
    nlinarith
  have hcos : Real.cos (2 * Real.arctan t) = x := by
    rw [Real.cos_two_mul', Real.cos_arctan, Real.sin_arctan, div_pow (1 : ℝ), div_pow t, one_pow,
      hsq, ← sub_div, ht]
    field_simp [h1x]
    nlinarith
  have hsin : Real.sin (2 * Real.arctan t) = y := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hmul : 2 * (t / √(1 + t ^ 2)) * (1 / √(1 + t ^ 2)) = 2 * t / (1 + t ^ 2) := by
      rw [mul_assoc, div_mul_div_comm, mul_one, ← sq, hsq, mul_div_assoc']
    rw [hmul, hden, ht]
    field_simp [h1x]
  apply Subtype.ext
  rw [Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; exact hcos
  · rw [Complex.exp_ofReal_mul_I_im]; exact hsin

private lemma contDiff_coe_circle_of_isPlot {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → Circle}
    (hp : IsPlot p) : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (p y : ℂ)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let c : Circle → ℂ := (↑)
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) c := contMDiff_coe_sphere
  exact contMDiff_iff_contDiff.mp (hcoe.comp hp.contMDiff)

/-- The exponential map `Circle.exp : ℝ → Circle` is a diffeological subduction. -/
theorem isSubduction_circleExp : IsSubduction Circle.exp where
  surjective := Circle.exp_surjective
  dSmooth := dSmooth_circleExp
  locallyLifts {n p} hp := locallyLifts_iff.mpr fun z _ ↦ by
    obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (p z)
    let w : Circle := p z
    let f : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ (p y : ℂ) * ((w⁻¹ : Circle) : ℂ)
    have hf : ContDiff ℝ (⊤ : ℕ∞) f := (contDiff_coe_circle_of_isPlot hp).mul contDiff_const
    let v : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < 1 + (f y).re}
    have hv_open : IsOpen v :=
      isOpen_lt continuous_const (continuous_const.add (Complex.continuous_re.comp hf.continuous))
    have hzv : z ∈ v := by
      have hfz : f z = 1 := by
        change (w : ℂ) * ((w⁻¹ : Circle) : ℂ) = 1
        rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      simp [v, hfz]
    let lift : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ t₀ + 2 * Real.arctan ((f y).im / (1 + (f y).re))
    have hre : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (f y).re) := Complex.reCLM.contDiff.comp hf
    have him : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (f y).im) := Complex.imCLM.contDiff.comp hf
    have hlift_cd : ContDiffOn ℝ (⊤ : ℕ∞) lift v :=
      contDiffOn_const.add (contDiffOn_const.mul
        ((him.contDiffOn.div (contDiffOn_const.add hre.contDiffOn)
          fun y hy ↦ (hy : 0 < 1 + (f y).re).ne').arctan))
    have hlift_plot : IsPlotOn v lift :=
      isPlotOn_iff_dSmooth_domRestrict.mpr ((dSmooth_open_iff_contDiffOn hv_open).mpr hlift_cd)
    refine ⟨v, hv_open, hzv, subset_univ v, lift, hlift_plot, fun y hy ↦ ?_⟩
    have huf : ((p y * w⁻¹ : Circle) : ℂ) = f y := by simp [f]
    have hpos : 0 < 1 + ((p y * w⁻¹ : Circle) : ℂ).re := huf.symm ▸ hy
    have h2 : Circle.exp (2 * Real.arctan ((f y).im / (1 + (f y).re))) = p y * w⁻¹ := by
      simpa [huf] using circleExp_two_arctan hpos
    change Circle.exp (t₀ + 2 * Real.arctan ((f y).im / (1 + (f y).re))) = p y
    rw [Circle.exp_add, ht₀, h2]
    change w * (p y * w⁻¹) = p y
    rw [mul_comm (p y) w⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The exponential map `Circle.exp` packaged as a single open-domain plot on
`⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))`. -/
@[expose] def circleExpOpenPlot : OpenPlot Circle :=
  OpenPlot.ofPlot (fun t : EuclideanSpace ℝ (Fin 1) ↦ Circle.exp (t 0))
    (dSmooth_circleExp 1 (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.isPlot)

/-- Evaluation formula for `circleExpOpenPlot`. -/
@[simp]
theorem circleExpOpenPlot_toFun (t : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))) :
    circleExpOpenPlot.toFun t = Circle.exp (t.1 0) :=
  rfl

private def topEuclideanOneEquivReal :
    DDiffeomorph (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))) ℝ where
  toFun t := t.1 0
  invFun x := ⟨EuclideanSpace.single (0 : Fin 1) x, trivial⟩
  left_inv t := by apply Subtype.ext; ext i; rw [Fin.fin_one_eq_zero i]; simp
  right_inv x := by simp
  dSmooth_toFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.dSmooth.comp dSmooth_subtype_val
  dSmooth_invFun := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hL : (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) = ⇑L := by
      funext x; ext i; rw [Fin.fin_one_eq_zero i]; simp [L]
    exact (hL ▸ L.contDiff.dSmooth).subtype_mk fun _ ↦ trivial

/-- The single open-domain plot `circleExpOpenPlot` is a subduction onto `Circle`. -/
theorem isSubduction_circleExpOpenPlot : IsSubduction circleExpOpenPlot.toFun where
  surjective x := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective x
    exact ⟨topEuclideanOneEquivReal.symm t,
      congrArg Circle.exp (topEuclideanOneEquivReal.apply_symm_apply t)⟩
  dSmooth := circleExpOpenPlot.dSmooth_toFun
  locallyLifts {n p} hp := locallyLifts_iff.mpr fun z _ ↦ by
    obtain ⟨v, hv, hzv, -, lift, hlift, hEq⟩ :=
      locallyLifts_iff.mp (isSubduction_circleExp.locallyLifts hp) z (mem_univ z)
    refine ⟨v, hv, hzv, subset_univ v, topEuclideanOneEquivReal.symm ∘ lift,
      hlift.dSmooth_comp topEuclideanOneEquivReal.dSmooth_symm, fun y hy ↦ ?_⟩
    exact (congrArg Circle.exp (topEuclideanOneEquivReal.apply_symm_apply (lift y))).trans (hEq hy)

/-- The one-element family consisting of `circleExpOpenPlot` generates the diffeology of
`Circle`. -/
theorem isGeneratingFamily_circleExpOpenPlot :
    IsGeneratingFamily (fun _ : Fin 1 ↦ circleExpOpenPlot) :=
  isGeneratingFamily_of_isSubduction circleExpOpenPlot isSubduction_circleExpOpenPlot

/-! ### 2. The two-chart generating family `circleCharts` -/

/-- Open chart domain `(0, 2π)` inside `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def circleChartDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{t | 0 < t 0 ∧ t 0 < 2 * Real.pi},
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)⟩

/-- Membership characterization for `circleChartDomain`. -/
@[simp, grind =]
theorem mem_circleChartDomain_iff (t : EuclideanSpace ℝ (Fin 1)) :
    t ∈ circleChartDomain ↔ 0 < t 0 ∧ t 0 < 2 * Real.pi :=
  Iff.rfl

/-- `circleChartDomain` is convex in `EuclideanSpace ℝ (Fin 1)`. -/
theorem convex_circleChartDomain :
    Convex ℝ (circleChartDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
  intro x hx y hy a b ha hb hab
  simp only [SetLike.mem_coe, mem_circleChartDomain_iff] at hx hy ⊢
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  rw [h0]
  constructor
  · rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  · rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith

/-- `circleChartDomain` is star-convex with respect to `EuclideanSpace.single 0 Real.pi`. -/
theorem starConvex_circleChartDomain :
    StarConvex ℝ (EuclideanSpace.single (0 : Fin 1) Real.pi)
      (circleChartDomain : Set (EuclideanSpace ℝ (Fin 1))) :=
  convex_circleChartDomain.starConvex <| by simp [Real.pi_pos]

/-- Positive chart plot `α₁ : (0, 2π) → Circle`, `t ↦ Circle.exp (t + π/2) = (-sin t, cos t)`. -/
@[expose] def circlePlotPos : OpenPlot Circle where
  dim := 1
  domain := circleChartDomain
  toFun t := Circle.exp (t.1 0 + Real.pi / 2)
  dSmooth_toFun := dSmooth_circleExp.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.add contDiff_const).dSmooth.comp
      dSmooth_subtype_val)

/-- Negative chart plot `α₋₁ : (0, 2π) → Circle`, `t ↦ Circle.exp (t - π/2) = (sin t, -cos t)`. -/
@[expose] def circlePlotNeg : OpenPlot Circle where
  dim := 1
  domain := circleChartDomain
  toFun t := Circle.exp (t.1 0 - Real.pi / 2)
  dSmooth_toFun := dSmooth_circleExp.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.sub contDiff_const).dSmooth.comp
      dSmooth_subtype_val)

/-- Real and imaginary coordinates of `circlePlotPos` match `(-sin t, cos t)`. -/
theorem circlePlotPos_re_im (t : circleChartDomain) :
    ((circlePlotPos.toFun t : ℂ).re, (circlePlotPos.toFun t : ℂ).im) =
      (-Real.sin (t.1 0), Real.cos (t.1 0)) :=
  Prod.ext
    (by rw [show circlePlotPos.toFun t = Circle.exp (t.1 0 + Real.pi / 2) from rfl,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_add_pi_div_two])
    (by rw [show circlePlotPos.toFun t = Circle.exp (t.1 0 + Real.pi / 2) from rfl,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_add_pi_div_two])

/-- Real and imaginary coordinates of `circlePlotNeg` match `(sin t, -cos t)`. -/
theorem circlePlotNeg_re_im (t : circleChartDomain) :
    ((circlePlotNeg.toFun t : ℂ).re, (circlePlotNeg.toFun t : ℂ).im) =
      (Real.sin (t.1 0), -Real.cos (t.1 0)) :=
  Prod.ext
    (by rw [show circlePlotNeg.toFun t = Circle.exp (t.1 0 - Real.pi / 2) from rfl,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two])
    (by rw [show circlePlotNeg.toFun t = Circle.exp (t.1 0 - Real.pi / 2) from rfl,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two])

/-- The two-plot atlas `![circlePlotPos, circlePlotNeg]` of `Circle`. -/
@[expose] def circleCharts : Fin 2 → OpenPlot Circle :=
  ![circlePlotPos, circlePlotNeg]

private lemma circleExp_shift_injective (c : ℝ) :
    Function.Injective (fun t : circleChartDomain ↦ Circle.exp (t.1 0 + c)) := by
  intro t₁ t₂ h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hdiff : t₁.1 0 - t₂.1 0 = (m : ℝ) * (2 * Real.pi) := by linarith
  have h1 := t₁.2
  have h2 := t₂.2
  simp only [mem_circleChartDomain_iff] at h1 h2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm_lt : (m : ℝ) < 1 := by nlinarith
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith
  have hm0 : m = 0 := by
    have hlt : m < 1 := by exact_mod_cast hm_lt
    have hgt : -1 < m := by exact_mod_cast hm_gt
    omega
  subst hm0
  simp only [Int.cast_zero, zero_mul] at hdiff
  apply Subtype.ext; ext i; rw [Fin.fin_one_eq_zero i]; linarith

/-- `circlePlotPos.toFun` is injective on `(0, 2π)`. -/
theorem circlePlotPos_injective : Function.Injective circlePlotPos.toFun :=
  circleExp_shift_injective (Real.pi / 2)

/-- `circlePlotNeg.toFun` is injective on `(0, 2π)`. -/
theorem circlePlotNeg_injective : Function.Injective circlePlotNeg.toFun := by
  intro (t₁ : circleChartDomain) (t₂ : circleChartDomain) h
  exact circleExp_shift_injective (-(Real.pi / 2)) (by
    change Circle.exp (t₁.1 0 - Real.pi / 2) = Circle.exp (t₂.1 0 - Real.pi / 2) at h
    simpa only [sub_eq_add_neg] using h)

private lemma circleChartSection_mem (c : ℝ) (u : Circle) :
    EuclideanSpace.single (0 : Fin 1)
        (Real.pi + 2 * Real.arctan
          (((u * (Circle.exp c)⁻¹ : Circle) : ℂ).im /
            (1 + ((u * (Circle.exp c)⁻¹ : Circle) : ℂ).re))) ∈ circleChartDomain := by
  have h1 := Real.neg_pi_div_two_lt_arctan
    (((u * (Circle.exp c)⁻¹ : Circle) : ℂ).im /
      (1 + ((u * (Circle.exp c)⁻¹ : Circle) : ℂ).re))
  have h2 := Real.arctan_lt_pi_div_two
    (((u * (Circle.exp c)⁻¹ : Circle) : ℂ).im /
      (1 + ((u * (Circle.exp c)⁻¹ : Circle) : ℂ).re))
  simp only [mem_circleChartDomain_iff, PiLp.single_apply, ↓reduceIte]
  constructor <;> linarith

private lemma circleChartSection_dSmooth (c : ℝ) (w : Circle)
    (hw : ∀ u : Circle, u ≠ w → 0 < 1 + ((u * (Circle.exp c)⁻¹ : Circle) : ℂ).re) :
    DSmooth (fun u : ({u : Circle | u ≠ w} : Set Circle) ↦
      (⟨EuclideanSpace.single (0 : Fin 1)
          (Real.pi + 2 * Real.arctan
            (((u.1 * (Circle.exp c)⁻¹ : Circle) : ℂ).im /
              (1 + ((u.1 * (Circle.exp c)⁻¹ : Circle) : ℂ).re))),
        circleChartSection_mem c u.1⟩ : circleChartDomain)) := by
  intro n p hp
  apply isPlot_subtype_iff.mpr
  have hp_sub : IsPlot (Subtype.val ∘ p) := isPlot_subtype_iff.mp hp
  let f : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ ((p y).1 : ℂ) * (((Circle.exp c)⁻¹ : Circle) : ℂ)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (contDiff_coe_circle_of_isPlot hp_sub).mul contDiff_const
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (f y).re) := Complex.reCLM.contDiff.comp hf
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (f y).im) := Complex.imCLM.contDiff.comp hf
  have hne : ∀ y, 1 + (f y).re ≠ 0 := fun y ↦ (hw (p y).1 (p y).2).ne'
  have hθ : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.pi + 2 * Real.arctan ((f y).im / (1 + (f y).re))) :=
    contDiff_const.add (contDiff_const.mul ((him.div (contDiff_const.add hre) hne).arctan))
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hL : ∀ t : ℝ, EuclideanSpace.single (0 : Fin 1) t = L t := fun t ↦ by
    ext i; rw [Fin.fin_one_eq_zero i]; simp [L]
  have hcd : ContDiff ℝ (⊤ : ℕ∞)
      (fun y ↦ L (Real.pi + 2 * Real.arctan ((f y).im / (1 + (f y).re)))) :=
    L.contDiff.comp hθ
  convert hcd.isPlot using 1
  funext y
  simp [f, hL]

/-- The two-plot atlas `circleCharts = ![circlePlotPos, circlePlotNeg]` generates the manifold
diffeology of `Circle`. -/
theorem isGeneratingFamily_circleCharts : IsGeneratingFamily circleCharts := by
  let w₀ : Circle := Circle.exp (Real.pi / 2)
  let w₁ : Circle := Circle.exp (-Real.pi / 2)
  have hw₀₁ : w₀ ≠ w₁ := by
    intro h
    have him := congrArg (fun z : Circle ↦ (z : ℂ).im) h
    simp only [w₀, w₁, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, neg_div, Real.sin_neg,
      Real.sin_pi_div_two] at him
    linarith
  have hneg₀ : Circle.exp (3 * Real.pi / 2) * (-1) = w₀ := by
    apply Subtype.ext
    simp only [w₀, Circle.coe_mul, Circle.coe_exp, Circle.coe_neg, Circle.coe_one]
    rw [show ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hneg₁ : Circle.exp (Real.pi / 2) * (-1) = w₁ := by
    apply Subtype.ext
    simp only [w₁, Circle.coe_mul, Circle.coe_exp, Circle.coe_neg, Circle.coe_one]
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hpos₀ : ∀ u : Circle, u ≠ w₀ →
      0 < 1 + ((u * (Circle.exp (3 * Real.pi / 2))⁻¹ : Circle) : ℂ).re := fun u hu ↦ by
    apply circle_re_add_one_pos; intro h; apply hu
    calc u = Circle.exp (3 * Real.pi / 2) * (u * (Circle.exp (3 * Real.pi / 2))⁻¹) := by
          rw [mul_comm u, ← mul_assoc, mul_inv_cancel, one_mul]
      _ = Circle.exp (3 * Real.pi / 2) * (-1) := by rw [h]
      _ = w₀ := hneg₀
  have hpos₁ : ∀ u : Circle, u ≠ w₁ →
      0 < 1 + ((u * (Circle.exp (Real.pi / 2))⁻¹ : Circle) : ℂ).re := fun u hu ↦ by
    apply circle_re_add_one_pos; intro h; apply hu
    calc u = Circle.exp (Real.pi / 2) * (u * (Circle.exp (Real.pi / 2))⁻¹) := by
          rw [mul_comm u, ← mul_assoc, mul_inv_cancel, one_mul]
      _ = Circle.exp (Real.pi / 2) * (-1) := by rw [h]
      _ = w₁ := hneg₁
  let V : Fin 2 → Set Circle := ![{u | u ≠ w₀}, {u | u ≠ w₁}]
  have hV : ∀ i : Fin 2, IsOpen[dTopology] (V i) := by
    intro i
    have hd : (@dTopology Circle instDiffeologicalSpaceCircle) =
        (inferInstance : TopologicalSpace Circle) :=
      TauCeti.dTopology_manifoldDiffeology
    rw [hd]; fin_cases i <;> exact isOpen_ne
  have hcov : ∀ x : Circle, ∃ i : Fin 2, x ∈ V i := fun x ↦ by
    by_cases hx : x = w₀
    · exact ⟨1, fun h ↦ hw₀₁ (hx.symm.trans h)⟩
    · exact ⟨0, hx⟩
  let s : ∀ i : Fin 2, V i → (circleCharts i).domain := fun i ↦
    match i with
    | ⟨0, _⟩ => fun u ↦
        ⟨EuclideanSpace.single (0 : Fin 1)
          (Real.pi + 2 * Real.arctan
            (((u.1 * (Circle.exp (3 * Real.pi / 2))⁻¹ : Circle) : ℂ).im /
              (1 + ((u.1 * (Circle.exp (3 * Real.pi / 2))⁻¹ : Circle) : ℂ).re))),
          circleChartSection_mem (3 * Real.pi / 2) u.1⟩
    | ⟨1, _⟩ => fun u ↦
        ⟨EuclideanSpace.single (0 : Fin 1)
          (Real.pi + 2 * Real.arctan
            (((u.1 * (Circle.exp (Real.pi / 2))⁻¹ : Circle) : ℂ).im /
              (1 + ((u.1 * (Circle.exp (Real.pi / 2))⁻¹ : Circle) : ℂ).re))),
          circleChartSection_mem (Real.pi / 2) u.1⟩
  apply isGeneratingFamily_of_open_sections circleCharts V hV hcov s
  · intro i
    fin_cases i
    · exact circleChartSection_dSmooth (3 * Real.pi / 2) w₀ hpos₀
    · exact circleChartSection_dSmooth (Real.pi / 2) w₁ hpos₁
  · intro i y
    fin_cases i
    · change Circle.exp ((EuclideanSpace.single (0 : Fin 1)
          (Real.pi + 2 * Real.arctan _)) 0 + Real.pi / 2) = y.1
      simp only [PiLp.single_apply, ↓reduceIte]
      rw [show (Real.pi + 2 * Real.arctan _) + Real.pi / 2 =
        3 * Real.pi / 2 + 2 * Real.arctan _ by ring,
        Circle.exp_add, circleExp_two_arctan (hpos₀ y.1 y.2),
        mul_comm y.1, ← mul_assoc, mul_inv_cancel, one_mul]
    · change Circle.exp ((EuclideanSpace.single (0 : Fin 1)
          (Real.pi + 2 * Real.arctan _)) 0 - Real.pi / 2) = y.1
      simp only [PiLp.single_apply, ↓reduceIte]
      rw [show (Real.pi + 2 * Real.arctan _) - Real.pi / 2 =
        Real.pi / 2 + 2 * Real.arctan _ by ring,
        Circle.exp_add, circleExp_two_arctan (hpos₁ y.1 y.2),
        mul_comm y.1, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Positive-degree De Rham cohomology of `circleChartDomain` vanishes. -/
theorem subsingleton_circleChartDomain_cohom (k : ℕ) :
    Subsingleton (RealDeRhamCohomology (k + 1) circleChartDomain) :=
  DeRhamCohomology.subsingleton_of_starConvex circleChartDomain.isOpen starConvex_circleChartDomain

/-- The positive chart `circlePlotPos` is cohomologically null in all positive degrees. -/
theorem circlePlotPos_cohomNull (k : ℕ) :
    DeRhamCohomology.map (k := k + 1) (V := ℝ) circlePlotPos.dSmooth_toFun = 0 := by
  have : Subsingleton (RealDeRhamCohomology (k + 1) circlePlotPos.domain) :=
    subsingleton_circleChartDomain_cohom k
  exact Subsingleton.elim _ _

/-- The negative chart `circlePlotNeg` is cohomologically null in all positive degrees. -/
theorem circlePlotNeg_cohomNull (k : ℕ) :
    DeRhamCohomology.map (k := k + 1) (V := ℝ) circlePlotNeg.dSmooth_toFun = 0 := by
  have : Subsingleton (RealDeRhamCohomology (k + 1) circlePlotNeg.domain) :=
    subsingleton_circleChartDomain_cohom k
  exact Subsingleton.elim _ _

/-- The positive chart `circlePlotPos` is horizontally cohomologically null in all positive
degrees. -/
theorem circlePlotPos_horizCohomNull (k : ℕ) :
    horizPullbackCohom (k + 1) circlePlotPos.toFun circlePlotPos.dSmooth_toFun = 0 := by
  have : Subsingleton (RealDeRhamCohomology (k + 1) circlePlotPos.domain) :=
    subsingleton_circleChartDomain_cohom k
  have : Subsingleton (HorizCohomology (k + 1) circlePlotPos.toFun) :=
    (horizCohomEquivOfInjective (k + 1) circlePlotPos_injective).toEquiv.subsingleton
  exact Subsingleton.elim _ _

/-- The negative chart `circlePlotNeg` is horizontally cohomologically null in all positive
degrees. -/
theorem circlePlotNeg_horizCohomNull (k : ℕ) :
    horizPullbackCohom (k + 1) circlePlotNeg.toFun circlePlotNeg.dSmooth_toFun = 0 := by
  have : Subsingleton (RealDeRhamCohomology (k + 1) circlePlotNeg.domain) :=
    subsingleton_circleChartDomain_cohom k
  have : Subsingleton (HorizCohomology (k + 1) circlePlotNeg.toFun) :=
    (horizCohomEquivOfInjective (k + 1) circlePlotNeg_injective).toEquiv.subsingleton
  exact Subsingleton.elim _ _

/-! ### 3. Horizontal Mayer-Vietoris surjectivity for `circleCharts` -/

private def pbFstDom (p : Pullback circlePlotPos.toFun circlePlotNeg.toFun) : circleChartDomain :=
  p.1.1

private def pbSndDom (p : Pullback circlePlotPos.toFun circlePlotNeg.toFun) : circleChartDomain :=
  p.1.2

private lemma pullback_circleCharts_cases
    (p : Pullback circlePlotPos.toFun circlePlotNeg.toFun) :
    ((pbFstDom p).1 0 < Real.pi ∧
      (pbSndDom p).1 = (pbFstDom p).1 + EuclideanSpace.single (0 : Fin 1) Real.pi) ∨
    (Real.pi < (pbFstDom p).1 0 ∧
      (pbSndDom p).1 = (pbFstDom p).1 - EuclideanSpace.single (0 : Fin 1) Real.pi) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp p.2
  have h1 := (pbFstDom p).2
  have h2 := (pbSndDom p).2
  simp only [mem_circleChartDomain_iff] at h1 h2
  have hdiff : (pbFstDom p).1 0 - (pbSndDom p).1 0 = (2 * (m : ℝ) - 1) * Real.pi := by
    change (pbFstDom p).1 0 + Real.pi / 2 =
      (pbSndDom p).1 0 - Real.pi / 2 + (m : ℝ) * (2 * Real.pi) at hm
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm_lt : (m : ℝ) < 3 / 2 := by nlinarith
  have hm_gt : (-1 / 2 : ℝ) < (m : ℝ) := by nlinarith
  have hm_cases : m = 0 ∨ m = 1 := by
    have hle : m ≤ 1 := by
      have : (m : ℝ) < (2 : ℤ) := by norm_num; linarith
      have : m < 2 := by exact_mod_cast this
      omega
    have hge : 0 ≤ m := by
      have : (-1 : ℤ) < (m : ℝ) := by norm_num; linarith
      have : -1 < m := by exact_mod_cast this
      omega
    omega
  rcases hm_cases with rfl | rfl
  · left
    have hs : (pbSndDom p).1 0 = (pbFstDom p).1 0 + Real.pi := by push_cast at hdiff; linarith
    refine ⟨by linarith, ?_⟩
    ext i; rw [Fin.fin_one_eq_zero i]; simp [hs]
  · right
    have hs : (pbSndDom p).1 0 = (pbFstDom p).1 0 - Real.pi := by push_cast at hdiff; linarith
    refine ⟨by linarith, ?_⟩
    ext i; rw [Fin.fin_one_eq_zero i]; simp [hs]

private lemma mem_ball_lo_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ Metric.ball (EuclideanSpace.single (0 : Fin 1) (Real.pi / 2)) (Real.pi / 2) ↔
      0 < x 0 ∧ x 0 < Real.pi := by
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_one]
  simp only [PiLp.single_apply, ↓reduceIte, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs, abs_lt]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private lemma mem_ball_hi_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ Metric.ball (EuclideanSpace.single (0 : Fin 1) (3 * Real.pi / 2)) (Real.pi / 2) ↔
      Real.pi < x 0 ∧ x 0 < 2 * Real.pi := by
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_one]
  simp only [PiLp.single_apply, ↓reduceIte, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs, abs_lt]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private lemma fderiv_univBall_comp_symm_circle {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) {r : ℝ}
    (hr : 0 < r) {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.ball z r) :
    (fderiv ℝ (OpenPartialHomeomorph.univBall z r)
      ((OpenPartialHomeomorph.univBall z r).symm w)).comp
      (fderiv ℝ (OpenPartialHomeomorph.univBall z r).symm w) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
  let φ := OpenPartialHomeomorph.univBall z r
  have hwt : w ∈ φ.target := (OpenPartialHomeomorph.univBall_target z hr).symm ▸ hw
  have hφ_diff : DifferentiableAt ℝ φ (φ.symm w) :=
    (OpenPartialHomeomorph.contDiff_univBall : ContDiff ℝ (⊤ : ℕ∞) φ).differentiable
      (by simp) (φ.symm w)
  have hsymm_diff : DifferentiableAt ℝ φ.symm w :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm :
      ContDiffOn ℝ (⊤ : ℕ∞) φ.symm (Metric.ball z r)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  have hcomp : (φ ∘ φ.symm) =ᶠ[𝓝 w] id := by
    filter_upwards [φ.open_target.mem_nhds hwt] with y hy
    exact φ.right_inv hy
  rw [← fderiv_comp w hφ_diff hsymm_diff, hcomp.fderiv_eq, fderiv_id]

private lemma pullback_eval_eq_of_ball_chart {k m : ℕ}
    (γ : RealDifferentialForm k (Pullback circlePlotPos.toFun circlePlotNeg.toFun))
    {c : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (q : EuclideanSpace ℝ (Fin 1) → Pullback circlePlotPos.toFun circlePlotNeg.toFun)
    (hq : IsPlot q)
    (hq_unique : ∀ p : Pullback circlePlotPos.toFun circlePlotNeg.toFun,
      (pbFstDom p).1 ∈ Metric.ball c r →
        q ((OpenPartialHomeomorph.univBall c r).symm (pbFstDom p).1) = p)
    {p : EuclideanSpace ℝ (Fin m) → Pullback circlePlotPos.toFun circlePlotNeg.toFun}
    (hp : IsPlot p) {z : EuclideanSpace ℝ (Fin m)} (hz : (pbFstDom (p z)).1 ∈ Metric.ball c r) :
    γ.evalPlot p hp z =
      ((γ.evalPlot q hq
          ((OpenPartialHomeomorph.univBall c r).symm (pbFstDom (p z)).1)).compContinuousLinearMap
        (fderiv ℝ (OpenPartialHomeomorph.univBall c r).symm
          (pbFstDom (p z)).1)).compContinuousLinearMap
        (fderiv ℝ (fun y ↦ (pbFstDom (p y)).1) z) := by
  let φ := OpenPartialHomeomorph.univBall c r
  let h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) := fun y ↦ (pbFstDom (p y)).1
  have hh : ContDiff ℝ (⊤ : ℕ∞) h :=
    (isPlot_subtype_iff.mp (hp.dSmooth_comp dSmooth_pbFst)).contDiff
  have hpre : IsOpen (h ⁻¹' Metric.ball c r) := Metric.isOpen_ball.preimage hh.continuous
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hpre z hz
  let ψ := OpenPartialHomeomorph.univBall z δ
  have hψ_target : ψ.target = Metric.ball z δ := OpenPartialHomeomorph.univBall_target z hδ
  have hmaps : ∀ y, h (ψ y) ∈ Metric.ball c r := fun y ↦
    hδ_sub (hψ_target ▸ ψ.map_source (by simp [ψ]))
  have hg : ContDiff ℝ (⊤ : ℕ∞) (φ.symm ∘ (h ∘ ψ)) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm.comp_contDiff
      (hh.comp OpenPartialHomeomorph.contDiff_univBall) hmaps
  have hplot_eq : p ∘ ψ = q ∘ (φ.symm ∘ (h ∘ ψ)) :=
    funext fun y ↦ (hq_unique (p (ψ y)) (hmaps y)).symm
  have hz_ball : z ∈ Metric.ball z δ := Metric.mem_ball_self hδ
  have hzt : z ∈ ψ.target := hψ_target.symm ▸ hz_ball
  have hψ_right : ψ (ψ.symm z) = z := ψ.right_inv hzt
  have hψ_diff : DifferentiableAt ℝ ψ (ψ.symm z) :=
    (OpenPartialHomeomorph.contDiff_univBall : ContDiff ℝ (⊤ : ℕ∞) ψ).differentiable
      (by simp) (ψ.symm z)
  have hh_diff : DifferentiableAt ℝ h (ψ (ψ.symm z)) := hh.differentiable (by simp) (ψ (ψ.symm z))
  have hsymm_diff : DifferentiableAt ℝ φ.symm (h (ψ (ψ.symm z))) := by
    rw [hψ_right]
    exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm :
      ContDiffOn ℝ (⊤ : ℕ∞) φ.symm (Metric.ball c r)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hstep₁ : (γ.evalPlot (p ∘ ψ) (isPlot_reparam hp OpenPartialHomeomorph.contDiff_univBall)
      (ψ.symm z)).compContinuousLinearMap (fderiv ℝ ψ.symm z) = γ.evalPlot p hp z := by
    rw [γ.evalPlot_reparam p hp ψ OpenPartialHomeomorph.contDiff_univBall (ψ.symm z),
      ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
      hψ_right, fderiv_univBall_comp_symm_circle z hδ hz_ball]
    rfl
  rw [← hstep₁, γ.evalPlot_congr (hp₂ := isPlot_reparam hq hg) hplot_eq,
    γ.evalPlot_reparam q hq (φ.symm ∘ (h ∘ ψ)) hg (ψ.symm z),
    fderiv_comp (ψ.symm z) hsymm_diff (hh_diff.comp (ψ.symm z) hψ_diff),
    fderiv_comp (ψ.symm z) hh_diff hψ_diff]
  simp only [Function.comp_apply, hψ_right]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
    ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
    ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc _ (fderiv ℝ ψ (ψ.symm z)) (fderiv ℝ ψ.symm z),
    fderiv_univBall_comp_symm_circle z hδ hz_ball, ContinuousLinearMap.comp_id]

/-- Horizontal Mayer-Vietoris surjectivity holds for the two-chart atlas `circlePlotPos` and
`circlePlotNeg` of `Circle` in every degree `k : ℕ`. -/
theorem hasMayerVietorisSurj_circleCharts :
    HasMayerVietorisSurj circlePlotPos.toFun circlePlotNeg.toFun := by
  intro k γ
  let eπ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) Real.pi
  let cLo : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (Real.pi / 2)
  let cHi : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (3 * Real.pi / 2)
  have hr : 0 < Real.pi / 2 := half_pos Real.pi_pos
  let φLo := OpenPartialHomeomorph.univBall cLo (Real.pi / 2)
  let φHi := OpenPartialHomeomorph.univBall cHi (Real.pi / 2)
  have hφLo_mem : ∀ y, 0 < (φLo y) 0 ∧ (φLo y) 0 < Real.pi := fun y ↦
    (mem_ball_lo_iff _).mp ((OpenPartialHomeomorph.univBall_target cLo hr) ▸
      φLo.map_source (by simp [φLo]))
  have hφHi_mem : ∀ y, Real.pi < (φHi y) 0 ∧ (φHi y) 0 < 2 * Real.pi := fun y ↦
    (mem_ball_hi_iff _).mp ((OpenPartialHomeomorph.univBall_target cHi hr) ▸
      φHi.map_source (by simp [φHi]))
  let qLo : EuclideanSpace ℝ (Fin 1) → Pullback circlePlotPos.toFun circlePlotNeg.toFun :=
    fun y ↦
      ⟨(⟨φLo y, by have h := hφLo_mem y; exact ⟨h.1, by linarith⟩⟩,
        ⟨φLo y + eπ, by
            have h := hφLo_mem y
            have he : (φLo y + eπ) 0 = (φLo y) 0 + Real.pi := by simp [eπ]
            exact ⟨by linarith, by linarith⟩⟩),
        by
          change Circle.exp ((φLo y) 0 + Real.pi / 2) = Circle.exp ((φLo y + eπ) 0 - Real.pi / 2)
          have he : (φLo y + eπ) 0 = (φLo y) 0 + Real.pi := by simp [eπ]
          rw [he]; congr 1; ring⟩
  let qHi : EuclideanSpace ℝ (Fin 1) → Pullback circlePlotPos.toFun circlePlotNeg.toFun :=
    fun y ↦
      ⟨(⟨φHi y, by have h := hφHi_mem y; exact ⟨by linarith, h.2⟩⟩,
        ⟨φHi y - eπ, by
            have h := hφHi_mem y
            have he : (φHi y - eπ) 0 = (φHi y) 0 - Real.pi := by simp [eπ]
            exact ⟨by linarith, by linarith⟩⟩),
        by
          change Circle.exp ((φHi y) 0 + Real.pi / 2) = Circle.exp ((φHi y - eπ) 0 - Real.pi / 2)
          have he : (φHi y - eπ) 0 = (φHi y) 0 - Real.pi := by simp [eπ]
          rw [he, Circle.exp_eq_exp]
          exact ⟨1, by push_cast; ring⟩⟩
  have hqLo : IsPlot qLo := isPlot_subtype_iff.mpr <| isPlot_prod_iff.mpr
    ⟨isPlot_subtype_iff.mpr OpenPartialHomeomorph.contDiff_univBall.isPlot,
     isPlot_subtype_iff.mpr (OpenPartialHomeomorph.contDiff_univBall.add contDiff_const).isPlot⟩
  have hqHi : IsPlot qHi := isPlot_subtype_iff.mpr <| isPlot_prod_iff.mpr
    ⟨isPlot_subtype_iff.mpr OpenPartialHomeomorph.contDiff_univBall.isPlot,
     isPlot_subtype_iff.mpr (OpenPartialHomeomorph.contDiff_univBall.sub contDiff_const).isPlot⟩
  let ωLo : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) [⋀^Fin k]→L[ℝ] ℝ :=
    fun x ↦ (γ.1.evalPlot qLo hqLo (φLo.symm x)).compContinuousLinearMap (fderiv ℝ φLo.symm x)
  let ωHi : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) [⋀^Fin k]→L[ℝ] ℝ :=
    fun x ↦ (γ.1.evalPlot qHi hqHi (φHi.symm x)).compContinuousLinearMap (fderiv ℝ φHi.symm x)
  have hωLo_cd : ContDiffOn ℝ (⊤ : ℕ∞) ωLo (Metric.ball cLo (Real.pi / 2)) := fun x hx ↦ by
    have hsymm : ContDiffAt ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) φLo.symm x :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm :
        ContDiffOn ℝ (⊤ : ℕ∞) φLo.symm (Metric.ball cLo (Real.pi / 2))).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)
    exact (hsymm.differentialForm_pullback
      ((γ.1.contDiff_evalPlot qLo hqLo).contDiffAt (x := φLo.symm x))).contDiffWithinAt
  have hωHi_cd : ContDiffOn ℝ (⊤ : ℕ∞) ωHi (Metric.ball cHi (Real.pi / 2)) := fun x hx ↦ by
    have hsymm : ContDiffAt ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) φHi.symm x :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm :
        ContDiffOn ℝ (⊤ : ℕ∞) φHi.symm (Metric.ball cHi (Real.pi / 2))).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)
    exact (hsymm.differentialForm_pullback
      ((γ.1.contDiff_evalPlot qHi hqHi).contDiffAt (x := φHi.symm x))).contDiffWithinAt
  let ψ : ContDiffBump (Real.pi : ℝ) :=
    ⟨Real.pi / 3, 2 * Real.pi / 3, by positivity, by linarith [Real.pi_pos]⟩
  let φ₁ : ℝ → ℝ := fun t ↦ 1 - ψ t
  let φ₂ : ℝ → ℝ := fun s ↦ -ψ (s + Real.pi) - ψ (s - Real.pi)
  have hφ₁_cd : ContDiff ℝ (⊤ : ℕ∞) φ₁ := contDiff_const.sub ψ.contDiff
  have hφ₂_cd : ContDiff ℝ (⊤ : ℕ∞) φ₂ :=
    (ψ.contDiff.comp (contDiff_id.add contDiff_const)).neg.sub
      (ψ.contDiff.comp (contDiff_id.sub contDiff_const))
  have hφ₁_zero : ∀ t, |t - Real.pi| < Real.pi / 3 → φ₁ t = 0 := fun t ht ↦ by
    have hmem : t ∈ Metric.closedBall Real.pi ψ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact ht.le
    simp [φ₁, ψ.one_of_mem_closedBall hmem]
  have hφ₂_zero : ∀ s, |s - Real.pi| < Real.pi / 3 → φ₂ s = 0 := fun s hs ↦ by
    rw [abs_lt] at hs
    have h1 : ψ (s + Real.pi) = 0 := ψ.zero_of_le_dist <| by
      rw [Real.dist_eq]
      change 2 * Real.pi / 3 ≤ |s + Real.pi - Real.pi|
      rw [add_sub_cancel_right, abs_of_pos (by linarith [Real.pi_pos])]; linarith
    have h2 : ψ (s - Real.pi) = 0 := ψ.zero_of_le_dist <| by
      rw [Real.dist_eq]
      change 2 * Real.pi / 3 ≤ |s - Real.pi - Real.pi|
      rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith
    simp [φ₂, h1, h2]
  have hφ₁_sub_φ₂_lo : ∀ t, 0 < t → t < Real.pi → φ₁ t - φ₂ (t + Real.pi) = 1 :=
    fun t ht₀ htπ ↦ by
      have hz : ψ (t + Real.pi + Real.pi) = 0 := ψ.zero_of_le_dist <| by
        rw [Real.dist_eq]
        change 2 * Real.pi / 3 ≤ |t + Real.pi + Real.pi - Real.pi|
        rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith
      simp only [φ₁, φ₂, hz, add_sub_cancel_right]; ring
  have hφ₁_sub_φ₂_hi : ∀ t, Real.pi < t → t < 2 * Real.pi → φ₁ t - φ₂ (t - Real.pi) = 1 :=
    fun t htπ ht2π ↦ by
      have hz : ψ (t - Real.pi - Real.pi) = 0 := ψ.zero_of_le_dist <| by
        rw [Real.dist_eq]
        change 2 * Real.pi / 3 ≤ |t - Real.pi - Real.pi - Real.pi|
        rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith
      simp only [φ₁, φ₂, hz, sub_add_cancel]; ring
  let θCls : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) [⋀^Fin k]→L[ℝ] ℝ :=
    fun x ↦
      if x 0 < Real.pi then φ₁ (x 0) • ωLo x
      else if Real.pi < x 0 then φ₁ (x 0) • ωHi x
      else 0
  let τCls : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) [⋀^Fin k]→L[ℝ] ℝ :=
    fun y ↦
      if y 0 < Real.pi then φ₂ (y 0) • ωHi (y + eπ)
      else if Real.pi < y 0 then φ₂ (y 0) • ωLo (y - eπ)
      else 0
  have hθCls_cd : ContDiffOn ℝ (⊤ : ℕ∞) θCls circleChartDomain := fun x hx ↦ by
    simp only [SetLike.mem_coe, mem_circleChartDomain_iff] at hx
    rcases lt_trichotomy (x 0) Real.pi with hlt | heq | hgt
    · have hmem : x ∈ Metric.ball cLo (Real.pi / 2) := (mem_ball_lo_iff x).mpr ⟨hx.1, hlt⟩
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ₁ (y 0) • ωLo y) x :=
        (hφ₁_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).contDiffAt.smul
          (hωLo_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hmem))
      refine (hcd.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
      simp [θCls, ((mem_ball_lo_iff y).mp hy).2]
    · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | |y 0 - Real.pi| < Real.pi / 3} :=
        isOpen_lt (continuous_abs.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.sub continuous_const))
          continuous_const
      have hmem : x ∈ {y : EuclideanSpace ℝ (Fin 1) | |y 0 - Real.pi| < Real.pi / 3} := by
        simp [heq, Real.pi_pos]
      refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 1) [⋀^Fin k]→L[ℝ] ℝ))
        |>.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hopen.mem_nhds hmem] with y hy
      simp only [θCls, hφ₁_zero (y 0) hy, zero_smul, ite_self]
    · have hmem : x ∈ Metric.ball cHi (Real.pi / 2) := (mem_ball_hi_iff x).mpr ⟨hgt, hx.2⟩
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ₁ (y 0) • ωHi y) x :=
        (hφ₁_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).contDiffAt.smul
          (hωHi_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hmem))
      refine (hcd.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
      have hy' := (mem_ball_hi_iff y).mp hy
      simp [θCls, not_lt.mpr hy'.1.le, hy'.1]
  have hτCls_cd : ContDiffOn ℝ (⊤ : ℕ∞) τCls circleChartDomain := fun y hy ↦ by
    simp only [SetLike.mem_coe, mem_circleChartDomain_iff] at hy
    rcases lt_trichotomy (y 0) Real.pi with hlt | heq | hgt
    · have hmem : y ∈ Metric.ball cLo (Real.pi / 2) := (mem_ball_lo_iff y).mpr ⟨hy.1, hlt⟩
      have hmem' : y + eπ ∈ Metric.ball cHi (Real.pi / 2) := by
        rw [mem_ball_hi_iff]
        have he : (y + eπ) 0 = y 0 + Real.pi := by simp [eπ]
        exact ⟨by linarith, by linarith⟩
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun w : EuclideanSpace ℝ (Fin 1) ↦ φ₂ (w 0) • ωHi (w + eπ)) y :=
        (hφ₂_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).contDiffAt.smul
          ((hωHi_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hmem')).comp y
            (contDiffAt_id.add contDiffAt_const))
      refine (hcd.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
      simp [τCls, ((mem_ball_lo_iff w).mp hw).2]
    · have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 1) | |w 0 - Real.pi| < Real.pi / 3} :=
        isOpen_lt (continuous_abs.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.sub continuous_const))
          continuous_const
      have hmem : y ∈ {w : EuclideanSpace ℝ (Fin 1) | |w 0 - Real.pi| < Real.pi / 3} := by
        simp [heq, Real.pi_pos]
      refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 1) [⋀^Fin k]→L[ℝ] ℝ))
        |>.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hopen.mem_nhds hmem] with w hw
      simp only [τCls, hφ₂_zero (w 0) hw, zero_smul, ite_self]
    · have hmem : y ∈ Metric.ball cHi (Real.pi / 2) := (mem_ball_hi_iff y).mpr ⟨hgt, hy.2⟩
      have hmem' : y - eπ ∈ Metric.ball cLo (Real.pi / 2) := by
        rw [mem_ball_lo_iff]
        have he : (y - eπ) 0 = y 0 - Real.pi := by simp [eπ]
        exact ⟨by linarith, by linarith⟩
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun w : EuclideanSpace ℝ (Fin 1) ↦ φ₂ (w 0) • ωLo (w - eπ)) y :=
        (hφ₂_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).contDiffAt.smul
          ((hωLo_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hmem')).comp y
            (contDiffAt_id.sub contDiffAt_const))
      refine (hcd.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
      have hw' := (mem_ball_hi_iff w).mp hw
      simp [τCls, not_lt.mpr hw'.1.le, hw'.1]
  let θ : RealDifferentialForm k circleChartDomain :=
    DifferentialForm.ofOpenContDiffOn circleChartDomain.isOpen hθCls_cd
  let τ : RealDifferentialForm k circleChartDomain :=
    DifferentialForm.ofOpenContDiffOn circleChartDomain.isOpen hτCls_cd
  refine ⟨((horizFormsEquivOfInjective k circlePlotPos_injective).symm θ,
    (horizFormsEquivOfInjective k circlePlotNeg_injective).symm τ), ?_⟩
  apply Subtype.ext
  ext m p hp z v
  let pt : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) := fun y ↦ (pbFstDom (p y)).1
  let ps : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) := fun y ↦ (pbSndDom (p y)).1
  have hpt_cont : Continuous pt :=
    (isPlot_subtype_iff.mp (hp.dSmooth_comp dSmooth_pbFst)).contDiff.continuous
  have hpt_mem := (pbFstDom (p z)).2
  simp only [mem_circleChartDomain_iff] at hpt_mem
  change (θCls (pt z)).compContinuousLinearMap (fderiv ℝ pt z) v -
      (τCls (ps z)).compContinuousLinearMap (fderiv ℝ ps z) v = (γ.1.evalPlot p hp z) v
  rcases pullback_circleCharts_cases (p z) with ⟨hlt, hsz⟩ | ⟨hgt, hsz⟩
  · have hzt : pt z ∈ Metric.ball cLo (Real.pi / 2) := (mem_ball_lo_iff _).mpr ⟨hpt_mem.1, hlt⟩
    have hps_ev : ps =ᶠ[𝓝 z] fun y ↦ pt y + eπ := by
      filter_upwards [(Metric.isOpen_ball.preimage hpt_cont).mem_nhds hzt] with y hy
      have hy' := (mem_ball_lo_iff _).mp hy
      rcases pullback_circleCharts_cases (p y) with ⟨_, h⟩ | ⟨hgt', _⟩
      · exact h
      · exfalso; linarith
    have hfderiv_eq : fderiv ℝ ps z = fderiv ℝ pt z := by
      rw [hps_ev.fderiv_eq, fderiv_add_const]
    have hqLo_uniq : ∀ q' : Pullback circlePlotPos.toFun circlePlotNeg.toFun,
        (pbFstDom q').1 ∈ Metric.ball cLo (Real.pi / 2) → qLo (φLo.symm (pbFstDom q').1) = q' := by
      intro q' hq'
      have hrt : φLo (φLo.symm (pbFstDom q').1) = (pbFstDom q').1 :=
        φLo.right_inv ((OpenPartialHomeomorph.univBall_target cLo hr).symm ▸ hq')
      have hq'0 := (mem_ball_lo_iff _).mp hq'
      rcases pullback_circleCharts_cases q' with ⟨_, hq's⟩ | ⟨hgt', _⟩
      · apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · exact hrt
        · change φLo (φLo.symm (pbFstDom q').1) + eπ = (pbSndDom q').1; rw [hrt, hq's]
      · exfalso; linarith
    have hγ := pullback_eval_eq_of_ball_chart γ.1 qLo hqLo hqLo_uniq hp hzt
    have hsz0 : (ps z) 0 = (pt z) 0 + Real.pi := by
      change (pbSndDom (p z)).1 0 = (pbFstDom (p z)).1 0 + Real.pi
      rw [hsz]; simp
    have hps_gt : Real.pi < (ps z) 0 := by linarith [hpt_mem.1]
    have hθ_z : θCls (pt z) = φ₁ ((pt z) 0) • ωLo (pt z) := by
      have hlt' : (pt z) 0 < Real.pi := hlt
      simp only [θCls, hlt', ↓reduceIte]
    have hτ_z : τCls (ps z) = φ₂ ((pt z) 0 + Real.pi) • ωLo (pt z) := by
      have hsub : ps z - eπ = pt z := by
        change (pbSndDom (p z)).1 - eπ = (pbFstDom (p z)).1
        rw [hsz, add_sub_cancel_right]
      simp only [τCls, not_lt.mpr hps_gt.le, hps_gt, ↓reduceIte]
      rw [hsz0, hsub]
    rw [hfderiv_eq, hθ_z, hτ_z, hγ]
    change φ₁ ((pt z) 0) * ((ωLo (pt z)).compContinuousLinearMap (fderiv ℝ pt z) v) -
        φ₂ ((pt z) 0 + Real.pi) * ((ωLo (pt z)).compContinuousLinearMap (fderiv ℝ pt z) v) =
      (ωLo (pt z)).compContinuousLinearMap (fderiv ℝ pt z) v
    rw [← sub_mul, hφ₁_sub_φ₂_lo ((pt z) 0) hpt_mem.1 hlt, one_mul]
  · have hzt : pt z ∈ Metric.ball cHi (Real.pi / 2) := (mem_ball_hi_iff _).mpr ⟨hgt, hpt_mem.2⟩
    have hps_ev : ps =ᶠ[𝓝 z] fun y ↦ pt y - eπ := by
      filter_upwards [(Metric.isOpen_ball.preimage hpt_cont).mem_nhds hzt] with y hy
      have hy' := (mem_ball_hi_iff _).mp hy
      rcases pullback_circleCharts_cases (p y) with ⟨hlt', _⟩ | ⟨_, h⟩
      · exfalso; linarith
      · exact h
    have hfderiv_eq : fderiv ℝ ps z = fderiv ℝ pt z := by
      rw [hps_ev.fderiv_eq, fderiv_sub_const]
    have hqHi_uniq : ∀ q' : Pullback circlePlotPos.toFun circlePlotNeg.toFun,
        (pbFstDom q').1 ∈ Metric.ball cHi (Real.pi / 2) → qHi (φHi.symm (pbFstDom q').1) = q' := by
      intro q' hq'
      have hrt : φHi (φHi.symm (pbFstDom q').1) = (pbFstDom q').1 :=
        φHi.right_inv ((OpenPartialHomeomorph.univBall_target cHi hr).symm ▸ hq')
      have hq'0 := (mem_ball_hi_iff _).mp hq'
      rcases pullback_circleCharts_cases q' with ⟨hlt', _⟩ | ⟨_, hq's⟩
      · exfalso; linarith
      · apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · exact hrt
        · change φHi (φHi.symm (pbFstDom q').1) - eπ = (pbSndDom q').1; rw [hrt, hq's]
    have hγ := pullback_eval_eq_of_ball_chart γ.1 qHi hqHi hqHi_uniq hp hzt
    have hsz0 : (ps z) 0 = (pt z) 0 - Real.pi := by
      change (pbSndDom (p z)).1 0 = (pbFstDom (p z)).1 0 - Real.pi
      rw [hsz]; simp
    have hps_lt : (ps z) 0 < Real.pi := by linarith [hpt_mem.2]
    have hθ_z : θCls (pt z) = φ₁ ((pt z) 0) • ωHi (pt z) := by
      have hgt' : Real.pi < (pt z) 0 := hgt
      simp only [θCls, not_lt.mpr hgt'.le, hgt', ↓reduceIte]
    have hτ_z : τCls (ps z) = φ₂ ((pt z) 0 - Real.pi) • ωHi (pt z) := by
      have hadd : ps z + eπ = pt z := by
        change (pbSndDom (p z)).1 + eπ = (pbFstDom (p z)).1
        rw [hsz, sub_add_cancel]
      simp only [τCls, hps_lt, ↓reduceIte]
      rw [hsz0, hadd]
    rw [hfderiv_eq, hθ_z, hτ_z, hγ]
    change φ₁ ((pt z) 0) * ((ωHi (pt z)).compContinuousLinearMap (fderiv ℝ pt z) v) -
        φ₂ ((pt z) 0 - Real.pi) * ((ωHi (pt z)).compContinuousLinearMap (fderiv ℝ pt z) v) =
      (ωHi (pt z)).compContinuousLinearMap (fderiv ℝ pt z) v
    rw [← sub_mul, hφ₁_sub_φ₂_hi ((pt z) 0) hgt hpt_mem.2, one_mul]

/-! ### 4. De Rham cohomology of `Circle` -/

private lemma eq_const_of_continuous_countable_range {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Continuous g) (hcnt : (Set.range g).Countable)
    (x y : EuclideanSpace ℝ (Fin m)) : g x = g y := by
  by_contra hne
  have hpre : IsPreconnected (Set.range g) := by
    rw [← Set.image_univ]; exact isPreconnected_univ.image g hg.continuousOn
  have hlt_aux : ∀ a b : ℝ, a < b → a ∈ Set.range g → b ∈ Set.range g → False :=
    fun a b hab ha hb ↦ by
      have hcntIcc : (Set.Icc a b).Countable := hcnt.mono (hpre.Icc_subset ha hb)
      have hle : Cardinal.mk (Set.Icc a b) ≤ Cardinal.aleph0 :=
        Cardinal.le_aleph0_iff_set_countable.mpr hcntIcc
      rw [Cardinal.mk_Icc_real hab] at hle
      exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_aux (g x) (g y) hlt ⟨x, rfl⟩ ⟨y, rfl⟩
  · exact hlt_aux (g y) (g x) hgt ⟨y, rfl⟩ ⟨x, rfl⟩

/-- The canonical 1-form `DifferentialForm.dx` on `ℝ` is `Circle.exp`-horizontal. -/
theorem dx_mem_horizForms_circleExp : DifferentialForm.dx ∈ horizForms 1 Circle.exp := by
  intro m p₁ p₂ hp₁ hp₂ hcomp
  have hcnt : (Set.range (p₁ - p₂)).Countable := by
    refine (Set.countable_range fun n : ℤ ↦ (n : ℝ) * (2 * Real.pi)).mono ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (congrFun hcomp z)
    exact ⟨n, by simp [Pi.sub_apply]; linarith⟩
  have hconst : ∀ z, p₁ z - p₂ z = p₁ 0 - p₂ 0 := fun z ↦
    eq_const_of_continuous_countable_range (hp₁.contDiff.continuous.sub hp₂.contDiff.continuous)
      hcnt z 0
  let c : ℝ := p₁ 0 - p₂ 0
  have hp_eq : p₁ = fun z ↦ p₂ z + c := funext fun z ↦ by linarith [hconst z]
  ext z v
  rw [DifferentialForm.dx_evalPlot_apply, DifferentialForm.dx_evalPlot_apply, hp_eq,
    fderiv_add_const]

/-- The canonical volume 1-form on `Circle`, obtained by descending `DifferentialForm.dx` along
the subduction `Circle.exp`. -/
def circleVol : RealDifferentialForm 1 Circle :=
  (subductionHorizLinearEquiv 1 isSubduction_circleExp).symm
    ⟨DifferentialForm.dx, dx_mem_horizForms_circleExp⟩

/-- Pulling back `circleVol` along `Circle.exp` recovers `DifferentialForm.dx`. -/
@[simp]
theorem pullback_circleExp_circleVol :
    DifferentialForm.pullback dSmooth_circleExp circleVol = DifferentialForm.dx :=
  congrArg Subtype.val
    ((subductionHorizLinearEquiv 1 isSubduction_circleExp).apply_symm_apply
      ⟨DifferentialForm.dx, dx_mem_horizForms_circleExp⟩)

private lemma subsingleton_realForms_ge_two (k : ℕ) :
    Subsingleton (RealDifferentialForm (k + 2) ℝ) := by
  refine ⟨fun ω₁ ω₂ ↦ ?_⟩
  ext m p hp z v
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) := L ∘ p
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := L.contDiff.comp hp.contDiff
  have hp_eq : p = ⇑proj₀ ∘ f := funext fun y ↦ by simp [proj₀, f, L]
  have hzero : ∀ (ω : RealDifferentialForm (k + 2) ℝ), ω.evalPlot p hp z v = 0 := fun ω ↦ by
    rw [ω.evalPlot_congr (hp₂ := isPlot_reparam proj₀.contDiff.isPlot hf) hp_eq,
      ω.evalPlot_reparam proj₀ proj₀.contDiff.isPlot f hf z]
    let A := ω.evalPlot proj₀ proj₀.contDiff.isPlot (f z)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let w : Fin (k + 2) → EuclideanSpace ℝ (Fin 1) := fun i ↦ fderiv ℝ f z (v i)
    have hw : w = fun i ↦ (w i 0) • e₀ := funext fun i ↦ by
      ext j; rw [Fin.fin_one_eq_zero j]; simp [e₀]
    change A w = 0
    rw [hw]
    change A.toAlternatingMap (fun i ↦ (w i 0) • e₀) = 0
    rw [A.toAlternatingMap.map_smul_univ,
      A.toAlternatingMap.map_eq_zero_of_eq (fun _ ↦ e₀) rfl (Fin.zero_ne_one (n := k)),
      smul_zero]
  rw [hzero ω₁, hzero ω₂]

/-- All real differential forms of degree `≥ 2` on `Circle` vanish. -/
theorem subsingleton_circleForms_ge_two (k : ℕ) :
    Subsingleton (RealDifferentialForm (k + 2) Circle) := by
  have : Subsingleton (RealDifferentialForm (k + 2) ℝ) := subsingleton_realForms_ge_two k
  exact Function.Injective.subsingleton
    (DifferentialForm.pullback_injective_of_isSubduction isSubduction_circleExp)

/-- The canonical volume form `circleVol` on `Circle` is closed. -/
theorem circleVol_mem_closedForms : circleVol ∈ DifferentialForm.closedForms 1 Circle ℝ := by
  have : Subsingleton (RealDifferentialForm 2 Circle) := subsingleton_circleForms_ge_two 0
  rw [DifferentialForm.mem_closedForms_iff]
  exact Subsingleton.elim _ _

/-- All De Rham cohomology groups of `Circle` in degree `≥ 2` vanish. -/
theorem subsingleton_circleCohom_ge_two (k : ℕ) :
    Subsingleton (RealDeRhamCohomology (k + 2) Circle) := by
  have : Subsingleton (RealDifferentialForm (k + 2) Circle) := subsingleton_circleForms_ge_two k
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨α, rfl⟩ := DeRhamCohomology.mk_surjective a
  obtain ⟨β, rfl⟩ := DeRhamCohomology.mk_surjective b
  congr 1; exact Subtype.ext (Subsingleton.elim _ _)

/-! #### Coefficient representation of 1-forms on `ℝ` and the period isomorphism -/

private def realFormOneCoeff : RealDifferentialForm 1 ℝ →ₗ[ℝ] (ℝ → ℝ) where
  toFun ω t :=
    ω.evalPlot (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.isPlot
      (EuclideanSpace.single (0 : Fin 1) t)
      (fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma contDiff_realFormOneCoeff (ω : RealDifferentialForm 1 ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (realFormOneCoeff ω) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  let ev : (EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
      (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have heq : realFormOneCoeff ω =
      fun t ↦ ev (ω.evalPlot (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.isPlot (L t)) := by
    funext t
    have hLt : L t = EuclideanSpace.single (0 : Fin 1) t := by
      ext i; rw [Fin.fin_one_eq_zero i]; simp [L]
    simp [realFormOneCoeff, ev, hLt]
  rw [heq]
  exact ev.contDiff.comp ((ω.contDiff_evalPlot _ _).comp L.contDiff)

private lemma realFormOne_evalPlot_eq (ω : RealDifferentialForm 1 ℝ) {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m) → ℝ) (hp : IsPlot p) (z : EuclideanSpace ℝ (Fin m))
    (v : Fin 1 → EuclideanSpace ℝ (Fin m)) :
    ω.evalPlot p hp z v = realFormOneCoeff ω (p z) * fderiv ℝ p z (v 0) := by
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀
  let f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) := L ∘ p
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := L.contDiff.comp hp.contDiff
  have hp_eq : p = ⇑proj₀ ∘ f := funext fun y ↦ by simp [proj₀, f, L, e₀]
  have hfz : f z = EuclideanSpace.single (0 : Fin 1) (p z) := by
    ext i; rw [Fin.fin_one_eq_zero i]; simp [f, L, e₀]
  have hfderiv : fderiv ℝ f z (v 0) = (fderiv ℝ p z (v 0)) • e₀ := by
    change fderiv ℝ (⇑L ∘ p) z (v 0) = _
    rw [fderiv_comp z L.differentiableAt (hp.contDiff.differentiable (by simp) z), L.fderiv]
    simp [L]
  rw [ω.evalPlot_congr (hp₂ := isPlot_reparam proj₀.contDiff.isPlot hf) hp_eq,
    ω.evalPlot_reparam proj₀ proj₀.contDiff.isPlot f hf z]
  let A := ω.evalPlot proj₀ proj₀.contDiff.isPlot (f z)
  have hv_eq : (fun i : Fin 1 ↦ fderiv ℝ f z (v i)) =
      fun _ ↦ (fderiv ℝ p z (v 0)) • e₀ := by
    funext i; rw [Fin.fin_one_eq_zero i, hfderiv]
  change A (fun i : Fin 1 ↦ fderiv ℝ f z (v i)) = _
  rw [hv_eq]
  change A.toAlternatingMap (fun _ : Fin 1 ↦ (fderiv ℝ p z (v 0)) • e₀) = _
  rw [A.toAlternatingMap.map_smul_univ]
  simp only [Fin.prod_univ_one, smul_eq_mul, A, hfz]
  rw [mul_comm]
  rfl

private lemma realFormOneCoeff_injective : Function.Injective realFormOneCoeff := by
  intro ω₁ ω₂ h
  ext m p hp z v
  rw [realFormOne_evalPlot_eq ω₁, realFormOne_evalPlot_eq ω₂, h]

private lemma realFormOneCoeff_dx : realFormOneCoeff DifferentialForm.dx = fun _ ↦ 1 := by
  funext t
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))
    (EuclideanSpace.single (0 : Fin 1) t) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1
  rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).fderiv]
  simp

private lemma realFormOneCoeff_extDeriv (f : DSmoothMap ℝ ℝ) :
    realFormOneCoeff
      (DifferentialForm.extDeriv ((DifferentialForm.zeroFormLinearEquiv ℝ ℝ).symm f)) =
      deriv f := by
  funext t
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) [⋀^Fin 0]→L[ℝ] ℝ :=
    ((DifferentialForm.zeroFormLinearEquiv ℝ ℝ).symm f).evalPlot proj₀ proj₀.contDiff.isPlot
  have hg_diff : DifferentiableAt ℝ g (EuclideanSpace.single (0 : Fin 1) t) :=
    (((DifferentialForm.zeroFormLinearEquiv ℝ ℝ).symm f).contDiff_evalPlot
      proj₀ proj₀.contDiff.isPlot).differentiable (by simp) _
  change _root_.extDeriv g (EuclideanSpace.single (0 : Fin 1) t) (fun _ ↦ e₀) = deriv f t
  rw [extDeriv_apply hg_diff]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, pow_zero, one_smul, add_zero]
  have heval : (fun x : EuclideanSpace ℝ (Fin 1) ↦ g x ((0 : Fin 1).removeNth (fun _ ↦ e₀))) =
      ⇑f ∘ ⇑proj₀ := funext fun x ↦ by rfl
  rw [heval]
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (⇑f) := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀
    have heq : (⇑f) = (⇑f ∘ ⇑proj₀) ∘ ⇑L := funext fun x ↦ by simp [proj₀, L, e₀]
    rw [heq]
    exact (isPlot_iff_contDiff.mp (f.dSmooth 1 proj₀ proj₀.contDiff.isPlot)).comp L.contDiff
  have hf_diff : DifferentiableAt ℝ (⇑f) t := hf_cd.differentiable (by simp) t
  have hpt : proj₀ (EuclideanSpace.single (0 : Fin 1) t) = t := by simp [proj₀]
  rw [fderiv_comp _ (hpt.symm ▸ hf_diff) proj₀.differentiableAt, proj₀.fderiv, hpt]
  simp [proj₀, e₀]

private lemma realFormOneCoeff_pullback_circleExp_periodic (ω : RealDifferentialForm 1 Circle) :
    Function.Periodic (realFormOneCoeff (DifferentialForm.pullback dSmooth_circleExp ω))
      (2 * Real.pi) := by
  intro t
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let q₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ proj₀ x + 2 * Real.pi
  have hq₂ : IsPlot q₂ := (proj₀.contDiff.add contDiff_const).isPlot
  have hcomp : Circle.exp ∘ ⇑proj₀ = Circle.exp ∘ q₂ := funext fun x ↦ by
    simp only [Function.comp_apply, q₂]
    exact Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
  have hhor := pullback_mem_horizForms dSmooth_circleExp ω proj₀ q₂ proj₀.contDiff.isPlot hq₂ hcomp
  have hval := DFunLike.congr_fun (congrFun hhor (EuclideanSpace.single (0 : Fin 1) t))
    (fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [realFormOne_evalPlot_eq _ q₂ hq₂] at hval
  have hfd : fderiv ℝ q₂ (EuclideanSpace.single (0 : Fin 1) t)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by
    have : fderiv ℝ q₂ (EuclideanSpace.single (0 : Fin 1) t) = proj₀ := by simp [q₂]
    rw [this]; simp [proj₀]
  rw [hfd, mul_one] at hval
  simpa [q₂, proj₀, realFormOneCoeff] using hval.symm

private lemma circleFormIntegral_extDeriv (η : RealDifferentialForm 0 Circle) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      realFormOneCoeff (DifferentialForm.pullback dSmooth_circleExp (DifferentialForm.extDeriv η)) t
      = 0 := by
  let f : DSmoothMap ℝ ℝ :=
    DifferentialForm.zeroFormLinearEquiv ℝ ℝ (DifferentialForm.pullback dSmooth_circleExp η)
  have hf_eq : DifferentialForm.pullback dSmooth_circleExp (DifferentialForm.extDeriv η) =
      DifferentialForm.extDeriv ((DifferentialForm.zeroFormLinearEquiv ℝ ℝ).symm f) := by
    rw [DifferentialForm.pullback_extDeriv, LinearEquiv.symm_apply_apply]
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (⇑f) := by
    let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have heq : (⇑f) = (⇑f ∘ ⇑proj₀) ∘ ⇑L := funext fun x ↦ by simp [proj₀, L]
    rw [heq]
    exact (isPlot_iff_contDiff.mp (f.dSmooth 1 proj₀ proj₀.contDiff.isPlot)).comp L.contDiff
  have hper : f (2 * Real.pi) = f 0 := by
    have hexp : Circle.exp (2 * Real.pi) = Circle.exp 0 :=
      Circle.exp_eq_exp.mpr ⟨1, by push_cast; ring⟩
    change (DifferentialForm.pullback dSmooth_circleExp η).evalPlot
        (fun _ : EuclideanSpace ℝ (Fin 0) ↦ 2 * Real.pi) isPlot_const 0 ![] =
      (DifferentialForm.pullback dSmooth_circleExp η).evalPlot
        (fun _ : EuclideanSpace ℝ (Fin 0) ↦ 0) isPlot_const 0 ![]
    simp only [DifferentialForm.pullback_evalPlot]
    have hcomp : Circle.exp ∘ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ 2 * Real.pi) =
        Circle.exp ∘ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ 0) := funext fun _ ↦ hexp
    exact congrArg (fun A ↦ A ![]) (congrFun (η.evalPlot_congr hcomp) 0)
  rw [hf_eq, realFormOneCoeff_extDeriv,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hf_cd.differentiable (by simp) x)
      ((contDiff_infty_iff_deriv.mp hf_cd).2.continuous.intervalIntegrable 0 (2 * Real.pi)),
    hper, sub_self]

/-- The period linear functional `H^1(Circle) →ₗ[ℝ] ℝ` integrating a closed 1-form around `Circle`
via `∫ t in 0..2π, f(t) dt`. -/
def circlePeriod : RealDeRhamCohomology 1 Circle →ₗ[ℝ] ℝ :=
  Submodule.liftQ
    ((DifferentialForm.exactForms 1 Circle ℝ).comap
      (DifferentialForm.closedForms 1 Circle ℝ).subtype)
    { toFun := fun ω ↦
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (DifferentialForm.pullback dSmooth_circleExp ω.1).evalPlot
            (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.isPlot
            (EuclideanSpace.single (0 : Fin 1) t)
            (fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      map_add' := fun ω₁ ω₂ ↦ by
        have h1 : IntervalIntegrable
            (realFormOneCoeff (DifferentialForm.pullback dSmooth_circleExp ω₁.1))
            MeasureTheory.volume 0 (2 * Real.pi) :=
          (contDiff_realFormOneCoeff _).continuous.intervalIntegrable 0 (2 * Real.pi)
        have h2 : IntervalIntegrable
            (realFormOneCoeff (DifferentialForm.pullback dSmooth_circleExp ω₂.1))
            MeasureTheory.volume 0 (2 * Real.pi) :=
          (contDiff_realFormOneCoeff _).continuous.intervalIntegrable 0 (2 * Real.pi)
        exact intervalIntegral.integral_add h1 h2
      map_smul' := fun c ω ↦ by
        simp [smul_eq_mul] }
    fun ω hω ↦ by
      rw [LinearMap.mem_ker]
      rw [Submodule.mem_comap, Submodule.coe_subtype, DifferentialForm.mem_exactForms_succ_iff]
        at hω
      obtain ⟨η, hη⟩ := hω
      change ∫ t in (0 : ℝ)..(2 * Real.pi),
        realFormOneCoeff (DifferentialForm.pullback dSmooth_circleExp ω.1) t = 0
      rw [← hη]
      exact circleFormIntegral_extDeriv η

private lemma circlePeriod_mk (ω : DifferentialForm.closedForms 1 Circle ℝ) :
    circlePeriod (DeRhamCohomology.mk ω) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        realFormOneCoeff (DifferentialForm.pullback dSmooth_circleExp ω.1) t := by
  rw [DeRhamCohomology.mk_def]
  exact Submodule.liftQ_apply _ _ _

/-- The period of `[circleVol]` is `2π`. -/
theorem circlePeriod_circleVol :
    circlePeriod (DeRhamCohomology.mk ⟨circleVol, circleVol_mem_closedForms⟩) = 2 * Real.pi := by
  rw [circlePeriod_mk, pullback_circleExp_circleVol, realFormOneCoeff_dx]
  simp

/-- The cohomology class `[circleVol] ∈ H^1(Circle)` is nonzero. -/
theorem circleVol_cohom_ne_zero :
    DeRhamCohomology.mk ⟨circleVol, circleVol_mem_closedForms⟩ ≠ 0 := by
  intro h
  have h0 := congrArg circlePeriod h
  rw [circlePeriod_circleVol, map_zero] at h0
  linarith [Real.pi_pos]

/-- `H^1(Circle) ≃ₗ[ℝ] ℝ` via the period functional `circlePeriod`. -/
def circleCohomOneEquiv : RealDeRhamCohomology 1 Circle ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective circlePeriod ⟨by
    intro c₁ c₂ h
    rw [← sub_eq_zero]
    have h0 : circlePeriod (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨ω, hω⟩ := DeRhamCohomology.mk_surjective (c₁ - c₂)
    rw [← hω] at h0 ⊢
    rw [DeRhamCohomology.mk_eq_zero_iff, DifferentialForm.mem_exactForms_succ_iff]
    let f : ℝ → ℝ := realFormOneCoeff (DifferentialForm.pullback dSmooth_circleExp ω.1)
    have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_realFormOneCoeff _
    have hf_cont : Continuous f := hf_cd.continuous
    have hf_per : Function.Periodic f (2 * Real.pi) :=
      realFormOneCoeff_pullback_circleExp_periodic ω.1
    let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, f t
    have hF_deriv : ∀ x, HasDerivAt F (f x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
        hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
    have hF_diff : Differentiable ℝ F := fun x ↦ (hF_deriv x).differentiableAt
    have hderiv_F : deriv F = f := funext fun x ↦ (hF_deriv x).deriv
    have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_infty_iff_deriv.mpr ⟨hF_diff, hderiv_F ▸ hf_cd⟩
    have hF_per : Function.Periodic F (2 * Real.pi) := by
      intro x
      have hG_diff : Differentiable ℝ (fun y ↦ F (y + 2 * Real.pi) - F y) :=
        (hF_diff.comp (differentiable_id.add (differentiable_const _))).sub hF_diff
      have hG_deriv : ∀ y, deriv (fun y ↦ F (y + 2 * Real.pi) - F y) y = 0 := fun y ↦ by
        have h1 : HasDerivAt (fun y ↦ F (y + 2 * Real.pi)) (f (y + 2 * Real.pi)) y := by
          have hc := (hF_deriv (y + 2 * Real.pi)).comp y
            ((hasDerivAt_id' y).add_const (2 * Real.pi))
          simpa only [Function.comp_def, mul_one] using hc
        exact (h1.sub (hF_deriv y)).deriv.trans (by rw [hf_per y, sub_self])
      have hconst := is_const_of_deriv_eq_zero hG_diff hG_deriv x 0
      have hF0 : F 0 = 0 := intervalIntegral.integral_same
      have hF2π : F (2 * Real.pi) = 0 := by rw [circlePeriod_mk] at h0; exact h0
      simp only [zero_add, hF2π, hF0, sub_zero] at hconst
      linarith
    let η₀ : RealDifferentialForm 0 ℝ :=
      (DifferentialForm.zeroFormLinearEquiv ℝ ℝ).symm ⟨F, hF_cd.dSmooth⟩
    have hη₀_horiz : η₀ ∈ horizForms 0 Circle.exp := by
      intro m p₁ p₂ hp₁ hp₂ hcomp
      ext z v
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (congrFun hcomp z)
      have hFn : F (p₁ z) = F (p₂ z) := by
        have hpeq : p₁ z = p₂ z + (n : ℝ) * (2 * Real.pi) := by linarith
        rw [hpeq]
        exact hF_per.int_mul n (p₂ z)
      simp [η₀, hFn]
    obtain ⟨η, hη⟩ :=
      (DifferentialForm.mem_range_pullback_iff_of_isSubduction isSubduction_circleExp η₀).mpr
        hη₀_horiz
    refine ⟨η, DifferentialForm.pullback_injective_of_isSubduction isSubduction_circleExp ?_⟩
    apply realFormOneCoeff_injective
    rw [DifferentialForm.pullback_extDeriv, hη, realFormOneCoeff_extDeriv]
    exact hderiv_F,
    fun r ↦ ⟨(r / (2 * Real.pi)) • DeRhamCohomology.mk ⟨circleVol, circleVol_mem_closedForms⟩, by
      rw [map_smul, circlePeriod_circleVol, smul_eq_mul,
        div_mul_cancel₀ r (mul_ne_zero two_ne_zero Real.pi_ne_zero)]⟩⟩

/-- Forward map of `circleCohomOneEquiv` is `circlePeriod`. -/
@[simp]
theorem circleCohomOneEquiv_apply (c : RealDeRhamCohomology 1 Circle) :
    circleCohomOneEquiv c = circlePeriod c := by
  rfl

/-- `H^0(Circle) ≃ₗ[ℝ] ℝ` via evaluation of a closed (hence constant) 0-form at `1 : Circle`. -/
def circleCohomZeroEquiv : RealDeRhamCohomology 0 Circle ≃ₗ[ℝ] ℝ :=
  let eval : RealDeRhamCohomology 0 Circle →ₗ[ℝ] ℝ :=
    Submodule.liftQ
      ((DifferentialForm.exactForms 0 Circle ℝ).comap
        (DifferentialForm.closedForms 0 Circle ℝ).subtype)
      { toFun := fun ω ↦ DifferentialForm.zeroFormLinearEquiv Circle ℝ ω.1 1
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      fun ω hω ↦ by
        rw [Submodule.mem_comap, Submodule.coe_subtype, DifferentialForm.mem_exactForms_zero_iff]
          at hω
        simp [LinearMap.mem_ker, hω]
  LinearEquiv.ofBijective eval ⟨by
    intro c₁ c₂ h
    rw [← sub_eq_zero]
    have h0 : eval (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨ω, hω⟩ := DeRhamCohomology.mk_surjective (c₁ - c₂)
    rw [← hω] at h0 ⊢
    rw [DeRhamCohomology.mk_eq_zero_iff, DifferentialForm.mem_exactForms_zero_iff]
    let f : DSmoothMap ℝ ℝ :=
      DifferentialForm.zeroFormLinearEquiv ℝ ℝ (DifferentialForm.pullback dSmooth_circleExp ω.1)
    have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (⇑f) := by
      let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
      let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      have heq : (⇑f) = (⇑f ∘ ⇑proj₀) ∘ ⇑L := funext fun x ↦ by simp [proj₀, L]
      rw [heq]
      exact (isPlot_iff_contDiff.mp (f.dSmooth 1 proj₀ proj₀.contDiff.isPlot)).comp L.contDiff
    have hderiv_zero : ∀ t, deriv (⇑f) t = 0 := fun t ↦ by
      have hd : DifferentialForm.extDeriv ((DifferentialForm.zeroFormLinearEquiv ℝ ℝ).symm f) =
          0 := by
        rw [LinearEquiv.symm_apply_apply, ← DifferentialForm.pullback_extDeriv,
          DifferentialForm.mem_closedForms_iff.mp ω.2, map_zero]
      have h1 := congrFun (realFormOneCoeff_extDeriv f) t
      rw [hd, map_zero] at h1
      exact h1.symm
    have hf_const : ∀ t, f t = f 0 := fun t ↦
      is_const_of_deriv_eq_zero (hf_cd.differentiable (by simp)) hderiv_zero t 0
    have hf0 : f 0 = 0 := by
      change (ω.1.evalPlot (Circle.exp ∘ fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : ℝ))
        (isPlot_const.dSmooth_comp dSmooth_circleExp) 0) ![] = 0
      have hcomp : Circle.exp ∘ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : ℝ)) =
          fun _ ↦ (1 : Circle) := funext fun _ ↦ Circle.exp_zero
      rw [ω.1.evalPlot_congr (hp₂ := isPlot_const) hcomp]
      exact h0
    apply (DifferentialForm.zeroFormLinearEquiv Circle ℝ).injective
    ext u
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    change ω.1.evalPlot (fun _ : EuclideanSpace ℝ (Fin 0) ↦ Circle.exp t) isPlot_const 0 ![] = 0
    have hft : f t = ω.1.evalPlot (fun _ : EuclideanSpace ℝ (Fin 0) ↦ Circle.exp t)
        isPlot_const 0 ![] := rfl
    rw [← hft, hf_const t, hf0],
    fun r ↦ ⟨r • DeRhamCohomology.one Circle, by
      rw [map_smul, smul_eq_mul]
      change r * (1 : ℝ) = r
      ring⟩⟩

end Papers.arxiv_2306_06478
