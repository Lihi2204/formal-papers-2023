module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Bernhard Farquhar,
   Martin Fuchs, "A small remark on Bernstein's theorem", arXiv:2303.09380 (v1),
   https://arxiv.org/abs/2303.09380. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Pullback
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Splitting-Type Variational Densities, Euler–Lagrange Equations, and Balanced Functions

Variational densities, Euler–Lagrange operators, affine functions, balanced and $\mu$-balanced
gradient growth conditions, and canonical witnesses from Section 1 of Michael Bildhauer, Bernhard
Farquhar, and Martin Fuchs, *A small remark on Bernstein's theorem* (`arXiv:2303.09380v1`).

## Main declarations

* **Coordinate helpers**: `coordPt`, `norm_sq_coordPt`, `norm_coordPt`, `contDiff_coordPt`,
  `contDiff_coordPt_comp`, `eq_coordPt`, `gradient_apply_eq_partialDeriv`.
* **Variational densities**: `minimalSurfaceDensity`, `contDiff_minimalSurfaceDensity`,
  `gradient_minimalSurfaceDensity`, `splittingDensity`, `contDiff_splittingDensity`,
  `partialDeriv_splittingDensity_zero`, `partialDeriv_splittingDensity_one`,
  `gradient_splittingDensity_zero`, `gradient_splittingDensity_one`,
  `iteratedFDeriv_two_splittingDensity_apply`, `strictMono_deriv_of_second_deriv_pos`,
  `strictConvexOn_splittingDensity`, `exists_deriv_bound_of_second_deriv_decay`,
  `memLp_top_deriv_of_second_deriv_decay`, `exists_linear_growth_of_second_deriv_decay`,
  `exists_linear_growth_splittingDensity`.
* **Euler–Lagrange equation and affine functions**: `IsEulerLagrangeSolOn`, `IsEulerLagrangeSol`,
  `divergence_gradient_splittingDensity`, `isEulerLagrangeSol_splittingDensity_iff`,
  `isEulerLagrangeSolOn_splittingDensity_iff`, `IsAffineFun`, `isAffineFun_iff_exists_coords`,
  `IsAffineFun.contDiff`, `IsAffineFun.isEulerLagrangeSol`,
  `IsAffineFun.isEulerLagrangeSol_splittingDensity`.
* **Balanced/unbalanced conditions and bilinear counterexample**: `partialRatio`,
  `partialRatio_nonneg`, `IsUnbalanced`, `IsBalanced`, `limsup_partialRatio_eq_top_iff_exists_seq`,
  `limsup_partialRatio_ne_top_iff_exterior_bound`, `limsup_partialRatio_ne_top_iff_linear_bound`,
  `isBalanced_iff_linear_bound`, `bilinearSolution`, `contDiff_bilinearSolution`,
  `isEulerLagrangeSol_bilinearSolution`, `isAffineFun_bilinearSolution_iff`,
  `isUnbalanced_bilinearSolution_of_ne_zero`.
* **$\mu$-balanced condition, separation witness, and 1D area density**:
  `IsMuBalanced`, `IsBalanced.isMuBalanced`, `arctanQuadWitness`, `contDiff_arctanQuadWitness`,
  `isMuBalanced_arctanQuadWitness`, `isUnbalanced_arctanQuadWitness`, `oneDimAreaDensity`,
  `contDiff_oneDimAreaDensity`, `deriv_oneDimAreaDensity`, `deriv_deriv_oneDimAreaDensity`,
  `deriv_deriv_oneDimAreaDensity_pos`, `deriv_deriv_oneDimAreaDensity_le`,
  `memLp_top_deriv_oneDimAreaDensity`.

## Source correspondence

* `SmallRemarkBernstein.tex`, Section 1 (lines 123–232):
  `\label{1}`, line 142 (`minimalSurfaceDensity`, `oneDimAreaDensity`);
  `\label{3}`, `\label{5}` (`splittingDensity`, `strictConvexOn_splittingDensity`,
  `memLp_top_deriv_of_second_deriv_decay`, `exists_linear_growth_splittingDensity`);
  `\label{6}`, `\label{21}` (`IsEulerLagrangeSolOn`, `IsEulerLagrangeSol`,
  `IsAffineFun`, `bilinearSolution`); `\label{7}`, `\label{9}` (`partialRatio`,
  `IsUnbalanced`, `IsBalanced`, `isBalanced_iff_linear_bound`); `\label{24}`,
  line 231 (`IsMuBalanced`, `IsBalanced.isMuBalanced`, `arctanQuadWitness`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09380

open Filter InnerProductSpace MeasureTheory PaperLib Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Part 1: 2D Coordinate and Gradient Helpers -/

/-- Constructs the point `(x₀, x₁)` in `TauCeti.CoordinateSpace 2 = EuclideanSpace ℝ (Fin 2)`. -/
def coordPt (x₀ x₁ : ℝ) : TauCeti.CoordinateSpace 2 := WithLp.toLp 2 ![x₀, x₁]
theorem coordPt_def (x₀ x₁ : ℝ) : coordPt x₀ x₁ = WithLp.toLp 2 ![x₀, x₁] := by rfl
@[simp, grind =] theorem coordPt_zero (x₀ x₁ : ℝ) : coordPt x₀ x₁ 0 = x₀ := by rfl
@[simp, grind =] theorem coordPt_one (x₀ x₁ : ℝ) : coordPt x₀ x₁ 1 = x₁ := by rfl

/-- Squared Euclidean norm of `coordPt x₀ x₁`. -/
theorem norm_sq_coordPt (x₀ x₁ : ℝ) : ‖coordPt x₀ x₁‖ ^ 2 = x₀ ^ 2 + x₁ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, coordPt_zero, coordPt_one]

/-- Euclidean norm of `coordPt x₀ x₁`. -/
theorem norm_coordPt (x₀ x₁ : ℝ) : ‖coordPt x₀ x₁‖ = Real.sqrt (x₀ ^ 2 + x₁ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (coordPt x₀ x₁)), norm_sq_coordPt]

private theorem coordPt_eq_smul_single (x₀ x₁ : ℝ) :
    coordPt x₀ x₁ = x₀ • EuclideanSpace.single 0 1 + x₁ • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- `C^n` smoothness of the coordinate constructor `(p.1, p.2) ↦ coordPt p.1 p.2`. -/
theorem contDiff_coordPt {n : WithTop ℕ∞} : ContDiff ℝ n (fun p : ℝ × ℝ ↦ coordPt p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ coordPt p.1 p.2) = fun p ↦ p.1 • EuclideanSpace.single 0 (1 : ℝ) +
    p.2 • EuclideanSpace.single 1 (1 : ℝ) from funext fun p ↦ coordPt_eq_smul_single p.1 p.2]
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

/-- `C^n` smoothness of `x ↦ coordPt (f x) (g x)` for `C^n` component functions `f` and `g`. -/
theorem contDiff_coordPt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ coordPt (f x) (g x)) :=
  contDiff_coordPt.comp (hf.prodMk hg)

/-- Every vector `x : TauCeti.CoordinateSpace 2` equals `coordPt (x 0) (x 1)`. -/
theorem eq_coordPt (x : TauCeti.CoordinateSpace 2) : x = coordPt (x 0) (x 1) := by
  ext i; fin_cases i <;> simp

/-- The `i`-th component of `∇ g P` equals `Curvilinear.partialDeriv i g P`. -/
theorem gradient_apply_eq_partialDeriv (g : TauCeti.CoordinateSpace 2 → ℝ)
    (P : TauCeti.CoordinateSpace 2) (i : Fin 2) :
    (∇ g P) i = Curvilinear.partialDeriv i g P := by
  have hinner : ⟪∇ g P, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      fderiv ℝ g P (EuclideanSpace.single i (1 : ℝ)) := inner_gradient_left
  rw [Curvilinear.partialDeriv_eq_fderiv, ← hinner, EuclideanSpace.inner_single_right]; simp

/-! ### Part 2: Minimal-Surface and Splitting Variational Densities -/

/-- Non-parametric minimal-surface area integrand `f₀(P) = √(1 + ‖P‖²)` on `ℝ²`. -/
def minimalSurfaceDensity (P : TauCeti.CoordinateSpace 2) : ℝ := Real.sqrt (1 + ‖P‖ ^ 2)
theorem minimalSurfaceDensity_def (P : TauCeti.CoordinateSpace 2) :
    minimalSurfaceDensity P = Real.sqrt (1 + ‖P‖ ^ 2) := by rfl
@[simp, grind =] theorem minimalSurfaceDensity_apply (P : TauCeti.CoordinateSpace 2) :
    minimalSurfaceDensity P = Real.sqrt (1 + ‖P‖ ^ 2) := by rfl

/-- Real-analytic (`C^ω`) smoothness of `minimalSurfaceDensity`. -/
theorem contDiff_minimalSurfaceDensity : ContDiff ℝ ⊤ minimalSurfaceDensity :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ ↦ by positivity

/-- Gradient formula `∇ f₀(P) = (1 / √(1 + ‖P‖²)) • P` for `minimalSurfaceDensity`. -/
theorem gradient_minimalSurfaceDensity (P : TauCeti.CoordinateSpace 2) :
    ∇ minimalSurfaceDensity P = (1 / Real.sqrt (1 + ‖P‖ ^ 2)) • P := by
  have hquad : HasGradientAt (fun Q : TauCeti.CoordinateSpace 2 ↦ 1 + ‖Q‖ ^ 2)
      ((2 : ℝ) • P) P := by
    convert TauCeti.hasGradientAt_mul_norm_sq_add (2 : ℝ) 1 P using 2 with Q; ring
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 + ‖P‖ ^ 2))) (1 + ‖P‖ ^ 2) :=
    Real.hasDerivAt_sqrt (by positivity)
  have hcomp := HasDerivAt.comp_hasGradientAt
    (g := fun Q : TauCeti.CoordinateSpace 2 ↦ 1 + ‖Q‖ ^ 2) (x := P) hsqrt hquad
  rw [show minimalSurfaceDensity = Real.sqrt ∘ fun Q ↦ 1 + ‖Q‖ ^ 2 from rfl,
    hcomp.gradient, smul_smul]
  congr 1; ring

/-- Splitting-type variational energy density `f(P) = f₁(P 0) + f₂(P 1)` on `ℝ²`. -/
def splittingDensity (f₁ f₂ : ℝ → ℝ) (P : TauCeti.CoordinateSpace 2) : ℝ := f₁ (P 0) + f₂ (P 1)
theorem splittingDensity_def (f₁ f₂ : ℝ → ℝ) (P : TauCeti.CoordinateSpace 2) :
    splittingDensity f₁ f₂ P = f₁ (P 0) + f₂ (P 1) := by rfl
@[simp, grind =] theorem splittingDensity_apply (f₁ f₂ : ℝ → ℝ) (P : TauCeti.CoordinateSpace 2) :
    splittingDensity f₁ f₂ P = f₁ (P 0) + f₂ (P 1) := by rfl

/-- `C^n` regularity of `splittingDensity f₁ f₂` from `C^n` regularity of `f₁, f₂`. -/
theorem contDiff_splittingDensity {n : WithTop ℕ∞} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ n f₁) (hf₂ : ContDiff ℝ n f₂) :
    ContDiff ℝ n (splittingDensity f₁ f₂) :=
  (hf₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
    (hf₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma hasFDerivAt_splittingDensity {f₁ f₂ : ℝ → ℝ} {P : TauCeti.CoordinateSpace 2}
    (hf₁ : DifferentiableAt ℝ f₁ (P 0)) (hf₂ : DifferentiableAt ℝ f₂ (P 1)) :
    HasFDerivAt (splittingDensity f₁ f₂)
      (deriv f₁ (P 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        deriv f₂ (P 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) P :=
  (hf₁.hasDerivAt.comp_hasFDerivAt P
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).fun_add
      (hf₂.hasDerivAt.comp_hasFDerivAt P (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt)

/-- Zeroth partial derivative of `splittingDensity f₁ f₂` at `P`. -/
theorem partialDeriv_splittingDensity_zero {f₁ f₂ : ℝ → ℝ} {P : TauCeti.CoordinateSpace 2}
    (hf₁ : DifferentiableAt ℝ f₁ (P 0)) (hf₂ : DifferentiableAt ℝ f₂ (P 1)) :
    Curvilinear.partialDeriv 0 (splittingDensity f₁ f₂) P = deriv f₁ (P 0) := by
  rw [Curvilinear.partialDeriv_eq_fderiv, (hasFDerivAt_splittingDensity hf₁ hf₂).fderiv]; simp

/-- First partial derivative of `splittingDensity f₁ f₂` at `P`. -/
theorem partialDeriv_splittingDensity_one {f₁ f₂ : ℝ → ℝ} {P : TauCeti.CoordinateSpace 2}
    (hf₁ : DifferentiableAt ℝ f₁ (P 0)) (hf₂ : DifferentiableAt ℝ f₂ (P 1)) :
    Curvilinear.partialDeriv 1 (splittingDensity f₁ f₂) P = deriv f₂ (P 1) := by
  rw [Curvilinear.partialDeriv_eq_fderiv, (hasFDerivAt_splittingDensity hf₁ hf₂).fderiv]; simp

/-- Zeroth component of `∇ (splittingDensity f₁ f₂) P`. -/
theorem gradient_splittingDensity_zero {f₁ f₂ : ℝ → ℝ} {P : TauCeti.CoordinateSpace 2}
    (hf₁ : DifferentiableAt ℝ f₁ (P 0)) (hf₂ : DifferentiableAt ℝ f₂ (P 1)) :
    (∇ (splittingDensity f₁ f₂) P) 0 = deriv f₁ (P 0) := by
  rw [gradient_apply_eq_partialDeriv, partialDeriv_splittingDensity_zero hf₁ hf₂]

/-- First component of `∇ (splittingDensity f₁ f₂) P`. -/
theorem gradient_splittingDensity_one {f₁ f₂ : ℝ → ℝ} {P : TauCeti.CoordinateSpace 2}
    (hf₁ : DifferentiableAt ℝ f₁ (P 0)) (hf₂ : DifferentiableAt ℝ f₂ (P 1)) :
    (∇ (splittingDensity f₁ f₂) P) 1 = deriv f₂ (P 1) := by
  rw [gradient_apply_eq_partialDeriv, partialDeriv_splittingDensity_one hf₁ hf₂]

/-- Second Fréchet derivative of `splittingDensity f₁ f₂` evaluated on `![v, w]`. -/
theorem iteratedFDeriv_two_splittingDensity_apply {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (P v w : TauCeti.CoordinateSpace 2) :
    iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) P ![v, w] =
      deriv (deriv f₁) (P 0) * (v 0 * w 0) + deriv (deriv f₂) (P 1) * (v 1 * w 1) := by
  let π₀ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hdf₁ := (hf₁ : ContDiff ℝ (1 + 1) f₁).deriv'.differentiable one_ne_zero (P 0)
  have hdf₂ := (hf₂ : ContDiff ℝ (1 + 1) f₂).deriv'.differentiable one_ne_zero (P 1)
  have hfderiv_eq : fderiv ℝ (splittingDensity f₁ f₂) =
      fun Q ↦ deriv f₁ (π₀ Q) • π₀ + deriv f₂ (π₁ Q) • π₁ := funext fun Q ↦
    (hasFDerivAt_splittingDensity (hf₁.differentiable (by norm_num) (Q 0))
      (hf₂.differentiable (by norm_num) (Q 1))).fderiv
  have h2 : HasFDerivAt (fderiv ℝ (splittingDensity f₁ f₂))
      ((deriv (deriv f₁) (P 0) • π₀).smulRight π₀ +
        (deriv (deriv f₂) (P 1) • π₁).smulRight π₁) P := by
    rw [hfderiv_eq]
    exact ((hdf₁.hasDerivAt.comp_hasFDerivAt P π₀.hasFDerivAt).smul_const π₀).fun_add
      ((hdf₂.hasDerivAt.comp_hasFDerivAt P π₁.hasFDerivAt).smul_const π₁)
  rw [iteratedFDeriv_two_apply, h2.fderiv]; simp [π₀, π₁, mul_assoc]

/-- If `g : ℝ → ℝ` is `C²` with `g''(t) > 0` everywhere, then `g'` is strictly increasing. -/
theorem strictMono_deriv_of_second_deriv_pos {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hpos : ∀ t, 0 < deriv (deriv g) t) : StrictMono (deriv g) :=
  strictMonoOn_univ.mp <|
    strictMonoOn_of_deriv_pos convex_univ (hg.continuous_deriv (by norm_num)).continuousOn
      fun t _ ↦ hpos t

/-- Strict convexity of `splittingDensity f₁ f₂` when `f₁'' > 0` and `f₂'' > 0`. -/
theorem strictConvexOn_splittingDensity {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hpos₁ : ∀ t, 0 < deriv (deriv f₁) t) (hpos₂ : ∀ t, 0 < deriv (deriv f₂) t) :
    StrictConvexOn ℝ Set.univ (splittingDensity f₁ f₂) := by
  have hsc₁ := (strictMono_deriv_of_second_deriv_pos hf₁ hpos₁).strictConvexOn_univ_of_deriv
    hf₁.continuous
  have hsc₂ := (strictMono_deriv_of_second_deriv_pos hf₂ hpos₂).strictConvexOn_univ_of_deriv
    hf₂.continuous
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [splittingDensity_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h0 : x 0 = y 0
  · have h1 : x 1 ≠ y 1 := fun h1 ↦ hxy ((eq_coordPt x).trans (by rw [h0, h1, ← eq_coordPt y]))
    have hle₁ := hsc₁.convexOn.2 trivial trivial ha.le hb.le hab (x := x 0) (y := y 0)
    have hlt₂ := hsc₂.2 trivial trivial h1 ha hb hab
    simp only [smul_eq_mul] at hle₁ hlt₂; linarith
  · have hlt₁ := hsc₁.2 trivial trivial h0 ha hb hab
    have hle₂ := hsc₂.convexOn.2 trivial trivial ha.le hb.le hab (x := x 1) (y := y 1)
    simp only [smul_eq_mul] at hlt₁ hle₂; linarith

private lemma integral_rpow_decay_le {h : ℝ → ℝ} {C μ R : ℝ} (hh : Continuous h) (hC : 0 < C)
    (hμ : 1 < μ) (hR : 0 ≤ R) (hbound : ∀ u, 0 ≤ h u ∧ h u ≤ C * (1 + u ^ 2) ^ (-μ / 2)) :
    ∫ u in (0 : ℝ)..R, h u ≤ C * (1 + 1 / (μ - 1)) := by
  have hμ_neg : -μ / 2 ≤ 0 := by linarith
  have hle_const : ∀ u : ℝ, h u ≤ C := fun u ↦ by
    have hrp := Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith : (1 : ℝ) ≤ 1 + u ^ 2) hμ_neg
    rw [Real.one_rpow] at hrp; exact (hbound u).2.trans (by nlinarith)
  rcases le_or_gt R 1 with hR1 | hR1
  · have hint : ∫ u in (0 : ℝ)..R, h u ≤ ∫ _ in (0 : ℝ)..R, C :=
      intervalIntegral.integral_mono_on hR (hh.intervalIntegrable 0 R) intervalIntegrable_const
        fun u _ ↦ hle_const u
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    nlinarith [div_nonneg zero_le_one (by linarith : 0 ≤ μ - 1)]
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable (μ := volume) 0 1) (hh.intervalIntegrable (μ := volume) 1 R)]
    have hint01 : ∫ u in (0 : ℝ)..1, h u ≤ C := by
      simpa using intervalIntegral.integral_mono_on zero_le_one
        (hh.intervalIntegrable (μ := volume) 0 1) intervalIntegrable_const fun u _ ↦ hle_const u
    have hpow_int : IntervalIntegrable (fun u : ℝ ↦ C * u ^ (-μ)) volume 1 R := by
      refine (ContinuousOn.intervalIntegrable (μ := volume) ?_).const_mul C
      rw [uIcc_of_le hR1.le]
      exact continuousOn_id.rpow_const fun u hu ↦ Or.inl fun h0 ↦ by
        simp only [id_eq] at h0; linarith [hu.1]
    have hint1R : ∫ u in (1 : ℝ)..R, h u ≤ ∫ u in (1 : ℝ)..R, C * u ^ (-μ) := by
      refine intervalIntegral.integral_mono_on hR1.le (hh.intervalIntegrable 1 R) hpow_int
        fun u hu ↦ ?_
      have hu_pos : 0 < u := by linarith [hu.1]
      have hrp := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu_pos)
        (by linarith : u ^ 2 ≤ 1 + u ^ 2) hμ_neg
      have hsq : (u ^ 2) ^ (-μ / 2) = u ^ (-μ) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; congr 1; push_cast; ring
      exact (hbound u).2.trans (mul_le_mul_of_nonneg_left (hsq ▸ hrp) hC.le)
    have heval : ∫ u in (1 : ℝ)..R, C * u ^ (-μ) =
        C * ((R ^ (-μ + 1) - 1 ^ (-μ + 1)) / (-μ + 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
      rw [uIcc_of_le hR1.le]; intro h0; linarith [h0.1]
    have hR_pow : 0 ≤ R ^ (-μ + 1) := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ R) _
    have htail : C * ((R ^ (-μ + 1) - 1 ^ (-μ + 1)) / (-μ + 1)) ≤ C * (1 / (μ - 1)) := by
      rw [Real.one_rpow, show (R ^ (-μ + 1) - 1) / (-μ + 1) = (1 - R ^ (-μ + 1)) / (μ - 1) by
        have : -μ + 1 ≠ 0 := by linarith
        have : μ - 1 ≠ 0 := by linarith
        field_simp; ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith) (by linarith)) hC.le
    linarith

/-- Uniform slope bound `|g'(t)| ≤ M` for a `C²` profile `g` with `0 < g''(t) ≤ C(1 + t²)^(-μ/2)`.
-/
theorem exists_deriv_bound_of_second_deriv_decay {g : ℝ → ℝ} {C μ : ℝ}
    (hg : ContDiff ℝ 2 g) (hC : 0 < C) (hμ : 1 < μ)
    (hdecay : ∀ t : ℝ, 0 < deriv (deriv g) t ∧ deriv (deriv g) t ≤ C * (1 + t ^ 2) ^ (-μ / 2)) :
    ∃ M > 0, ∀ t : ℝ, |deriv g t| ≤ M := by
  have h1 : ContDiff ℝ 1 (deriv g) := (hg : ContDiff ℝ (1 + 1) g).deriv'
  have hcont2 : Continuous (deriv (deriv g)) := h1.continuous_deriv_one
  have hdiff1 : ∀ x : ℝ, DifferentiableAt ℝ (deriv g) x := fun x ↦ h1.differentiable one_ne_zero x
  have hdiv : 0 < 1 / (μ - 1) := div_pos one_pos (by linarith)
  refine ⟨|deriv g 0| + C * (1 + 1 / (μ - 1)), by nlinarith [abs_nonneg (deriv g 0)], fun t ↦ ?_⟩
  have h0 := le_abs_self (deriv g 0); have h0' := neg_abs_le (deriv g 0)
  rcases le_or_gt 0 t with ht | ht
  · have hftc := intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hdiff1 x)
      (hcont2.intervalIntegrable (μ := volume) 0 t)
    have hnn := intervalIntegral.integral_nonneg (μ := volume) ht fun s _ ↦ (hdecay s).1.le
    have hup := integral_rpow_decay_le hcont2 hC hμ ht fun s ↦ ⟨(hdecay s).1.le, (hdecay s).2⟩
    rw [abs_le]; constructor <;> linarith
  · have hftc := intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hdiff1 x)
      (hcont2.intervalIntegrable (μ := volume) t 0)
    have hneg_eq : ∫ s in t..(0 : ℝ), deriv (deriv g) s =
        ∫ u in (0 : ℝ)..(-t), deriv (deriv g) (-u) := by simp
    have hnn := intervalIntegral.integral_nonneg (μ := volume) ht.le fun s _ ↦ (hdecay s).1.le
    have hup : ∫ u in (0 : ℝ)..(-t), deriv (deriv g) (-u) ≤ C * (1 + 1 / (μ - 1)) :=
      integral_rpow_decay_le (h := fun u ↦ deriv (deriv g) (-u)) (hcont2.comp continuous_neg)
        hC hμ (by linarith : 0 ≤ -t)
        fun u ↦ ⟨(hdecay (-u)).1.le, by simpa [neg_sq] using (hdecay (-u)).2⟩
    rw [abs_le]; constructor <;> linarith

/-- Membership `g' ∈ L^∞(ℝ)` for a `C²` profile `g` with `0 < g''(t) ≤ C(1 + t²)^(-μ/2)`. -/
theorem memLp_top_deriv_of_second_deriv_decay {g : ℝ → ℝ} {C μ : ℝ}
    (hg : ContDiff ℝ 2 g) (hC : 0 < C) (hμ : 1 < μ)
    (hdecay : ∀ t : ℝ, 0 < deriv (deriv g) t ∧ deriv (deriv g) t ≤ C * (1 + t ^ 2) ^ (-μ / 2)) :
    MemLp (deriv g) ⊤ volume := by
  obtain ⟨M, _, hM⟩ := exists_deriv_bound_of_second_deriv_decay hg hC hμ hdecay
  exact memLp_top_of_bound (hg.continuous_deriv (by norm_num)).aestronglyMeasurable M
    (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hM t)

/-- Linear growth `|g(t)| ≤ a |t| + b` from `0 < g''(t) ≤ C(1 + t²)^(-μ/2)` with `μ > 1`. -/
theorem exists_linear_growth_of_second_deriv_decay {g : ℝ → ℝ} {C μ : ℝ}
    (hg : ContDiff ℝ 2 g) (hC : 0 < C) (hμ : 1 < μ)
    (hdecay : ∀ t : ℝ, 0 < deriv (deriv g) t ∧ deriv (deriv g) t ≤ C * (1 + t ^ 2) ^ (-μ / 2)) :
    ∃ a > 0, ∃ b > 0, ∀ t : ℝ, |g t| ≤ a * |t| + b := by
  obtain ⟨M, hM_pos, hM⟩ := exists_deriv_bound_of_second_deriv_decay hg hC hμ hdecay
  refine ⟨M, hM_pos, |g 0| + 1, by positivity, fun t ↦ ?_⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ hg.differentiable (by norm_num) s)
    (fun s _ ↦ by simpa [Real.norm_eq_abs] using hM s) trivial (x := 0) trivial (y := t)
  simp only [Real.norm_eq_abs, sub_zero] at hmvt
  linarith [show |g t| ≤ |g t - g 0| + |g 0| by simpa using abs_add_le (g t - g 0) (g 0)]

/-- Linear growth `|splittingDensity f₁ f₂ P| ≤ a ‖P‖ + b` under power-decaying `fᵢ'' > 0`. -/
theorem exists_linear_growth_splittingDensity {f₁ f₂ : ℝ → ℝ} {C₁ C₂ μ₁ μ₂ : ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 1 < μ₁) (hμ₂ : 1 < μ₂)
    (hdecay₁ : ∀ t, 0 < deriv (deriv f₁) t ∧ deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∀ t, 0 < deriv (deriv f₂) t ∧ deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2)) :
    ∃ a > 0, ∃ b > 0, ∀ P : TauCeti.CoordinateSpace 2,
      |splittingDensity f₁ f₂ P| ≤ a * ‖P‖ + b := by
  obtain ⟨a₁, ha₁, b₁, hb₁, hg₁⟩ := exists_linear_growth_of_second_deriv_decay hf₁ hC₁ hμ₁ hdecay₁
  obtain ⟨a₂, ha₂, b₂, hb₂, hg₂⟩ := exists_linear_growth_of_second_deriv_decay hf₂ hC₂ hμ₂ hdecay₂
  refine ⟨a₁ + a₂, by positivity, b₁ + b₂, by positivity, fun P ↦ ?_⟩
  have hP0 : |P 0| ≤ ‖P‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le P 0
  have hP1 : |P 1| ≤ ‖P‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le P 1
  rw [splittingDensity_apply]
  nlinarith [abs_add_le (f₁ (P 0)) (f₂ (P 1)), hg₁ (P 0), hg₂ (P 1)]

/-! ### Part 3: Euler–Lagrange Equation and Affine Functions -/

/-- Pointwise classical solution of `div(Df(∇u)) = 0` on `Ω ⊆ ℝ²`. -/
def IsEulerLagrangeSolOn (Ω : Set (TauCeti.CoordinateSpace 2))
    (f u : TauCeti.CoordinateSpace 2 → ℝ) : Prop :=
  ∀ x ∈ Ω, Curvilinear.divergence (fun i y ↦ (∇ f (∇ u y)) i) x = 0
theorem isEulerLagrangeSolOn_def (Ω : Set (TauCeti.CoordinateSpace 2))
    (f u : TauCeti.CoordinateSpace 2 → ℝ) :
    IsEulerLagrangeSolOn Ω f u =
      (∀ x ∈ Ω, Curvilinear.divergence (fun i y ↦ (∇ f (∇ u y)) i) x = 0) := by rfl

/-- Entire classical solution of `div(Df(∇u)) = 0` on all of `ℝ²`. -/
def IsEulerLagrangeSol (f u : TauCeti.CoordinateSpace 2 → ℝ) : Prop :=
  ∀ x, Curvilinear.divergence (fun i y ↦ (∇ f (∇ u y)) i) x = 0
theorem isEulerLagrangeSol_def (f u : TauCeti.CoordinateSpace 2 → ℝ) :
    IsEulerLagrangeSol f u =
      (∀ x, Curvilinear.divergence (fun i y ↦ (∇ f (∇ u y)) i) x = 0) := by rfl

@[simp, grind =]
theorem isEulerLagrangeSolOn_univ (f u : TauCeti.CoordinateSpace 2 → ℝ) :
    IsEulerLagrangeSolOn Set.univ f u ↔ IsEulerLagrangeSol f u := by
  simp [IsEulerLagrangeSolOn, IsEulerLagrangeSol]

/-- Explicit expansion `div(D(splittingDensity f₁ f₂)(∇u))(x) = f₁''(∂₀ u) ∂₀∂₀ u +
f₂''(∂₁ u) ∂₁∂₁ u` for `C²` functions `f₁, f₂, u`. -/
theorem divergence_gradient_splittingDensity {f₁ f₂ : ℝ → ℝ}
    {u : TauCeti.CoordinateSpace 2 → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hu : ContDiff ℝ 2 u) (x : TauCeti.CoordinateSpace 2) :
    Curvilinear.divergence (fun i y ↦ (∇ (splittingDensity f₁ f₂) (∇ u y)) i) x =
      deriv (deriv f₁) (Curvilinear.partialDeriv 0 u x) *
        Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 u) x +
      deriv (deriv f₂) (Curvilinear.partialDeriv 1 u x) *
        Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 u) x := by
  have hcomp0 : (fun y ↦ (∇ (splittingDensity f₁ f₂) (∇ u y)) 0) =
      deriv f₁ ∘ Curvilinear.partialDeriv 0 u := funext fun y ↦ by
    rw [Function.comp_apply, gradient_splittingDensity_zero
      (hf₁.differentiable (by norm_num) ((∇ u y) 0))
      (hf₂.differentiable (by norm_num) ((∇ u y) 1)), gradient_apply_eq_partialDeriv]
  have hcomp1 : (fun y ↦ (∇ (splittingDensity f₁ f₂) (∇ u y)) 1) =
      deriv f₂ ∘ Curvilinear.partialDeriv 1 u := funext fun y ↦ by
    rw [Function.comp_apply, gradient_splittingDensity_one
      (hf₁.differentiable (by norm_num) ((∇ u y) 0))
      (hf₂.differentiable (by norm_num) ((∇ u y) 1)), gradient_apply_eq_partialDeriv]
  have hdf₁ := (hf₁ : ContDiff ℝ (1 + 1) f₁).deriv'.differentiable one_ne_zero
    (Curvilinear.partialDeriv 0 u x)
  have hdf₂ := (hf₂ : ContDiff ℝ (1 + 1) f₂).deriv'.differentiable one_ne_zero
    (Curvilinear.partialDeriv 1 u x)
  have hpdu₀ := Curvilinear.differentiableAt_partialDeriv (hu.contDiffAt (x := x)) 0
  have hpdu₁ := Curvilinear.differentiableAt_partialDeriv (hu.contDiffAt (x := x)) 1
  have hchain₀ := (hdf₁.hasDerivAt.comp_hasFDerivAt x hpdu₀.hasFDerivAt).fderiv
  have hchain₁ := (hdf₂.hasDerivAt.comp_hasFDerivAt x hpdu₁.hasFDerivAt).fderiv
  rw [Curvilinear.divergence_def, Fin.sum_univ_two, hcomp0, hcomp1,
    Curvilinear.partialDeriv_eq_fderiv, Curvilinear.partialDeriv_eq_fderiv, hchain₀, hchain₁]
  simp [Curvilinear.partialDeriv_eq_fderiv]

/-- Non-divergence characterization of entire `C²` solutions to the splitting Euler–Lagrange PDE. -/
theorem isEulerLagrangeSol_splittingDensity_iff {f₁ f₂ : ℝ → ℝ}
    {u : TauCeti.CoordinateSpace 2 → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hu : ContDiff ℝ 2 u) :
    IsEulerLagrangeSol (splittingDensity f₁ f₂) u ↔
      ∀ x : TauCeti.CoordinateSpace 2,
        deriv (deriv f₁) (Curvilinear.partialDeriv 0 u x) *
          Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 u) x +
        deriv (deriv f₂) (Curvilinear.partialDeriv 1 u x) *
          Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 u) x = 0 := by
  simp_rw [isEulerLagrangeSol_def, divergence_gradient_splittingDensity hf₁ hf₂ hu]

/-- Non-divergence characterization of `C²` solutions on `Ω` to the splitting Euler–Lagrange PDE. -/
theorem isEulerLagrangeSolOn_splittingDensity_iff {Ω : Set (TauCeti.CoordinateSpace 2)}
    {f₁ f₂ : ℝ → ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hu : ContDiff ℝ 2 u) :
    IsEulerLagrangeSolOn Ω (splittingDensity f₁ f₂) u ↔
      ∀ x ∈ Ω,
        deriv (deriv f₁) (Curvilinear.partialDeriv 0 u x) *
          Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 u) x +
        deriv (deriv f₂) (Curvilinear.partialDeriv 1 u x) *
          Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 u) x = 0 := by
  simp_rw [isEulerLagrangeSolOn_def, divergence_gradient_splittingDensity hf₁ hf₂ hu]

/-- Predicate asserting that `u : ℝ² → ℝ` is a real-affine function `u = ⇑φ`. -/
def IsAffineFun (u : TauCeti.CoordinateSpace 2 → ℝ) : Prop :=
  ∃ φ : TauCeti.CoordinateSpace 2 →ᵃ[ℝ] ℝ, u = ⇑φ
theorem isAffineFun_def (u : TauCeti.CoordinateSpace 2 → ℝ) :
    IsAffineFun u = ∃ φ : TauCeti.CoordinateSpace 2 →ᵃ[ℝ] ℝ, u = ⇑φ := by rfl

/-- Coordinate characterization `u(x) = a x₀ + b x₁ + c` of real-affine functions on `ℝ²`. -/
@[simp, grind =]
theorem isAffineFun_iff_exists_coords {u : TauCeti.CoordinateSpace 2 → ℝ} :
    IsAffineFun u ↔ ∃ a b c : ℝ, ∀ x : TauCeti.CoordinateSpace 2, u x = a * x 0 + b * x 1 + c := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.linear (EuclideanSpace.single 0 1), φ.linear (EuclideanSpace.single 1 1), φ 0,
      fun x ↦ ?_⟩
    have hvadd : φ x = φ.linear x + φ 0 := by
      simpa [vadd_eq_add] using φ.map_vadd (0 : TauCeti.CoordinateSpace 2) x
    have hx : x = x 0 • EuclideanSpace.single 0 (1 : ℝ) +
        x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      conv_lhs => rw [eq_coordPt x, coordPt_eq_smul_single]
    rw [hvadd, congrArg φ.linear hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  · rintro ⟨a, b, c, hu⟩
    let L : TauCeti.CoordinateSpace 2 →ₗ[ℝ] ℝ :=
      a • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap +
        b • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
    exact ⟨L.toAffineMap + AffineMap.const ℝ (TauCeti.CoordinateSpace 2) c,
      funext fun x ↦ by rw [hu x]; simp [L]⟩

/-- Every affine function on `TauCeti.CoordinateSpace 2` is `C^n` for every smoothness order `n`. -/
theorem IsAffineFun.contDiff {n : WithTop ℕ∞} {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hu : IsAffineFun u) : ContDiff ℝ n u := by
  obtain ⟨a, b, c, h⟩ := isAffineFun_iff_exists_coords.mp hu
  let π₀ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  rw [show u = fun x ↦ a * π₀ x + b * π₁ x + c from funext h]
  exact (((contDiff_const.mul π₀.contDiff).add (contDiff_const.mul π₁.contDiff)).add
    contDiff_const)

/-- Every affine function solves `div(Df(∇u)) = 0` for any density `f : ℝ² → ℝ`. -/
theorem IsAffineFun.isEulerLagrangeSol {f u : TauCeti.CoordinateSpace 2 → ℝ}
    (hu : IsAffineFun u) : IsEulerLagrangeSol f u := by
  obtain ⟨a, b, c, h⟩ := isAffineFun_iff_exists_coords.mp hu
  let π₀ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hgrad : ∀ y : TauCeti.CoordinateSpace 2, ∇ u y = coordPt a b := fun y ↦ by
    have hfd : HasFDerivAt u (a • π₀ + b • π₁) y := by
      rw [show u = fun z ↦ a * π₀ z + b * π₁ z + c from funext h]
      exact (((π₀.hasFDerivAt.const_mul a).add (π₁.hasFDerivAt.const_mul b)).add_const
        c).congr_fderiv (by ext v; simp)
    ext i
    rw [gradient_apply_eq_partialDeriv, Curvilinear.partialDeriv_eq_fderiv, hfd.fderiv]
    fin_cases i <;> simp [π₀, π₁]
  intro x; rw [Curvilinear.divergence_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [show (fun y ↦ (∇ f (∇ u y)) i) = fun _ ↦ (∇ f (coordPt a b)) i from
    funext fun y ↦ by rw [hgrad y], Curvilinear.partialDeriv_const]

/-- Every affine function is an entire solution of the splitting Euler–Lagrange equation. -/
theorem IsAffineFun.isEulerLagrangeSol_splittingDensity {f₁ f₂ : ℝ → ℝ}
    {u : TauCeti.CoordinateSpace 2 → ℝ} (hu : IsAffineFun u) :
    IsEulerLagrangeSol (splittingDensity f₁ f₂) u :=
  hu.isEulerLagrangeSol

/-! ### Part 4: Unbalanced and Balanced Functions, Characterizations, and Counterexample -/

/-- Partial-derivative ratio `|∂ᵢ u(x)| / (1 + |∂ⱼ u(x)|)` at `x ∈ ℝ²`. -/
def partialRatio (i j : Fin 2) (u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) : ℝ :=
  |Curvilinear.partialDeriv i u x| / (1 + |Curvilinear.partialDeriv j u x|)
theorem partialRatio_def (i j : Fin 2) (u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) : partialRatio i j u x =
      |Curvilinear.partialDeriv i u x| / (1 + |Curvilinear.partialDeriv j u x|) := by rfl
@[simp, grind =] theorem partialRatio_apply (i j : Fin 2) (u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) : partialRatio i j u x =
      |Curvilinear.partialDeriv i u x| / (1 + |Curvilinear.partialDeriv j u x|) := by rfl

/-- Nonnegativity of `partialRatio i j u x`. -/
theorem partialRatio_nonneg (i j : Fin 2) (u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) : 0 ≤ partialRatio i j u x :=
  div_nonneg (abs_nonneg _) (by positivity)

/-- `u : ℝ² → ℝ` is *unbalanced* if both partial ratios have `EReal` `limsup = ⊤` at infinity. -/
def IsUnbalanced (u : TauCeti.CoordinateSpace 2 → ℝ) : Prop :=
  Filter.limsup (fun x ↦ (partialRatio 0 1 u x : EReal))
      (Bornology.cobounded (TauCeti.CoordinateSpace 2)) = ⊤ ∧
    Filter.limsup (fun x ↦ (partialRatio 1 0 u x : EReal))
      (Bornology.cobounded (TauCeti.CoordinateSpace 2)) = ⊤
theorem isUnbalanced_def (u : TauCeti.CoordinateSpace 2 → ℝ) : IsUnbalanced u =
    (Filter.limsup (fun x ↦ (partialRatio 0 1 u x : EReal))
        (Bornology.cobounded (TauCeti.CoordinateSpace 2)) = ⊤ ∧
      Filter.limsup (fun x ↦ (partialRatio 1 0 u x : EReal))
        (Bornology.cobounded (TauCeti.CoordinateSpace 2)) = ⊤) := by rfl

/-- A function `u : ℝ² → ℝ` is *balanced* if it is not unbalanced. -/
def IsBalanced (u : TauCeti.CoordinateSpace 2 → ℝ) : Prop := ¬ IsUnbalanced u
theorem isBalanced_def (u : TauCeti.CoordinateSpace 2 → ℝ) :
    IsBalanced u = ¬ IsUnbalanced u := by rfl
@[simp, grind =] theorem isBalanced_iff_not_isUnbalanced {u : TauCeti.CoordinateSpace 2 → ℝ} :
    IsBalanced u ↔ ¬ IsUnbalanced u := by rfl

/-- Sequential characterization of `limsup_{|x| → ∞} (partialRatio i j u x : EReal) = ⊤`. -/
theorem limsup_partialRatio_eq_top_iff_exists_seq (i j : Fin 2)
    (u : TauCeti.CoordinateSpace 2 → ℝ) :
    Filter.limsup (fun x ↦ (partialRatio i j u x : EReal))
        (Bornology.cobounded (TauCeti.CoordinateSpace 2)) = ⊤ ↔
      ∃ x : ℕ → TauCeti.CoordinateSpace 2,
        Tendsto (fun n ↦ ‖x n‖) atTop atTop ∧
          Tendsto (fun n ↦ partialRatio i j u (x n)) atTop atTop := by
  let F := Bornology.cobounded (TauCeti.CoordinateSpace 2)
  constructor
  · intro htop
    have hex : ∀ n : ℕ, ∃ x : TauCeti.CoordinateSpace 2,
        (n : ℝ) ≤ ‖x‖ ∧ (n : ℝ) ≤ partialRatio i j u x := fun n ↦ by
      have hfreq := Filter.frequently_lt_of_lt_limsup (hu := by isBoundedDefault)
        (htop ▸ EReal.coe_lt_top (n : ℝ) :
          ((n : ℝ) : EReal) < Filter.limsup (fun x ↦ (partialRatio i j u x : EReal)) F)
      have hev : ∀ᶠ x in F, (n : ℝ) ≤ ‖x‖ :=
        tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (n : ℝ))
      obtain ⟨x, hx_r, hx_n⟩ := (hfreq.and_eventually hev).exists
      exact ⟨x, hx_n, (EReal.coe_lt_coe_iff.mp hx_r).le⟩
    choose x hx using hex
    exact ⟨x, tendsto_atTop_mono (fun n ↦ (hx n).1) tendsto_natCast_atTop_atTop,
      tendsto_atTop_mono (fun n ↦ (hx n).2) tendsto_natCast_atTop_atTop⟩
  · rintro ⟨x, hx_norm, hx_ratio⟩
    rw [← top_le_iff, Filter.le_limsup_iff]; intro y hy_lt
    have hx_cob : Tendsto x atTop F := tendsto_norm_atTop_iff_cobounded.mp hx_norm
    obtain ⟨B, hB⟩ : ∃ B : ℝ, y ≤ (B : EReal) := by
      induction y using EReal.rec with
      | bot => exact ⟨0, bot_le⟩ | coe r => exact ⟨r, le_rfl⟩ | top => exact absurd hy_lt (by simp)
    rw [Filter.Frequently]; intro hev_not
    have hev_le : ∀ᶠ n in atTop, partialRatio i j u (x n) ≤ B :=
      (hx_cob.eventually hev_not).mono fun _ hn ↦ EReal.coe_le_coe_iff.mp ((not_lt.mp hn).trans hB)
    obtain ⟨n, hn1, hn2⟩ := (hev_le.and (hx_ratio.eventually (eventually_ge_atTop (B + 1)))).exists
    linarith

/-- Exterior characterization of `limsup_{|x| → ∞} (partialRatio i j u x : EReal) ≠ ⊤`. -/
theorem limsup_partialRatio_ne_top_iff_exterior_bound (i j : Fin 2)
    (u : TauCeti.CoordinateSpace 2 → ℝ) :
    Filter.limsup (fun x ↦ (partialRatio i j u x : EReal))
        (Bornology.cobounded (TauCeti.CoordinateSpace 2)) ≠ ⊤ ↔
      ∃ R > 0, ∃ M > 0, ∀ x : TauCeti.CoordinateSpace 2, R ≤ ‖x‖ →
        |Curvilinear.partialDeriv i u x| ≤ M * (1 + |Curvilinear.partialDeriv j u x|) := by
  let F := Bornology.cobounded (TauCeti.CoordinateSpace 2)
  constructor
  · intro hne
    have hlt_top := lt_top_iff_ne_top.mpr hne
    obtain ⟨M, hM_pos, hM_gt⟩ : ∃ M : ℝ, 0 < M ∧
        Filter.limsup (fun x ↦ (partialRatio i j u x : EReal)) F < (M : EReal) := by
      generalize hL : Filter.limsup (fun x ↦ (partialRatio i j u x : EReal)) F = L at hlt_top
      induction L using EReal.rec with
      | bot => exact ⟨1, one_pos, EReal.bot_lt_coe 1⟩
      | coe r => exact ⟨max r 0 + 1, by positivity,
          EReal.coe_lt_coe_iff.mpr (lt_of_le_of_lt (le_max_left r 0) (lt_add_one _))⟩
      | top => exact absurd hlt_top (lt_irrefl ⊤)
    have hev := Filter.eventually_lt_of_limsup_lt hM_gt
    rw [atTop_basis_Ioi.cobounded_of_norm.eventually_iff] at hev
    obtain ⟨R₀, -, hR₀⟩ := hev
    refine ⟨max R₀ 0 + 1, by positivity, M, hM_pos, fun x hx ↦ ?_⟩
    have hx_gt : R₀ < ‖x‖ := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left R₀ 0) (lt_add_one _)) hx
    exact (div_le_iff₀ (by positivity)).mp (EReal.coe_lt_coe_iff.mp (hR₀ hx_gt)).le
  · rintro ⟨R, _, M, _, hbound⟩ htop
    obtain ⟨x, hx_norm, hx_ratio⟩ := (limsup_partialRatio_eq_top_iff_exists_seq i j u).mp htop
    obtain ⟨n, hnR, hnM⟩ := ((hx_norm.eventually (eventually_ge_atTop R)).and
      (hx_ratio.eventually (eventually_ge_atTop (M + 1)))).exists
    have hle : partialRatio i j u (x n) ≤ M := (div_le_iff₀ (by positivity)).mpr (hbound (x n) hnR)
    linarith

/-- Global linear partial-derivative bound characterization of `limsup ≠ ⊤` for `C¹` `u`. -/
theorem limsup_partialRatio_ne_top_iff_linear_bound {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hu : ContDiff ℝ 1 u) (i j : Fin 2) :
    Filter.limsup (fun x ↦ (partialRatio i j u x : EReal))
        (Bornology.cobounded (TauCeti.CoordinateSpace 2)) ≠ ⊤ ↔
      ∃ m > 0, ∃ M > 0, ∀ x : TauCeti.CoordinateSpace 2,
        |Curvilinear.partialDeriv i u x| ≤ m * |Curvilinear.partialDeriv j u x| + M := by
  rw [limsup_partialRatio_ne_top_iff_exterior_bound]
  constructor
  · rintro ⟨R, hR_pos, M₁, hM₁_pos, hext⟩
    have hcont_pd : Continuous (fun x ↦ |Curvilinear.partialDeriv i u x|) := by
      refine Continuous.abs ?_
      rw [show Curvilinear.partialDeriv i u = fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1)
        from funext fun x ↦ Curvilinear.partialDeriv_eq_fderiv i u x]
      exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    let K : Set (TauCeti.CoordinateSpace 2) := Metric.closedBall 0 R
    obtain ⟨x₀, _, hx₀_max⟩ := (isCompact_closedBall 0 R).exists_isMaxOn
      (f := fun x ↦ |Curvilinear.partialDeriv i u x|) (s := K)
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hcont_pd.continuousOn
    let B : ℝ := |Curvilinear.partialDeriv i u x₀|
    have hB_nn : 0 ≤ B := abs_nonneg _
    refine ⟨M₁, hM₁_pos, M₁ + B, by positivity, fun x ↦ ?_⟩
    rcases le_or_gt R ‖x‖ with hx | hx
    · linarith [hext x hx]
    · have hxK : x ∈ K := by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.le
      have hleB : |Curvilinear.partialDeriv i u x| ≤ B := hx₀_max hxK
      linarith [mul_nonneg hM₁_pos.le (abs_nonneg (Curvilinear.partialDeriv j u x))]
  · rintro ⟨m, hm_pos, M, _, hglob⟩
    refine ⟨1, one_pos, max m M, lt_max_of_lt_left hm_pos, fun x _ ↦ ?_⟩
    nlinarith [hglob x, le_max_left m M, le_max_right m M,
      abs_nonneg (Curvilinear.partialDeriv j u x)]

/-- Characterization of balanced `C¹` functions via a global linear partial-derivative bound. -/
theorem isBalanced_iff_linear_bound {u : TauCeti.CoordinateSpace 2 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsBalanced u ↔
      (∃ m > 0, ∃ M > 0, ∀ x,
        |Curvilinear.partialDeriv 0 u x| ≤ m * |Curvilinear.partialDeriv 1 u x| + M) ∨
      (∃ m > 0, ∃ M > 0, ∀ x,
        |Curvilinear.partialDeriv 1 u x| ≤ m * |Curvilinear.partialDeriv 0 u x| + M) := by
  rw [isBalanced_def, isUnbalanced_def, not_and_or, ← ne_eq, ← ne_eq,
    limsup_partialRatio_ne_top_iff_linear_bound hu 0 1,
    limsup_partialRatio_ne_top_iff_linear_bound hu 1 0]

/-- The bilinear counterexample `w(x₀, x₁) = α x₀ x₁ + β x₀ + γ x₁ + δ` on `ℝ²`. -/
def bilinearSolution (α β γ δ : ℝ) (x : TauCeti.CoordinateSpace 2) : ℝ :=
  α * x 0 * x 1 + β * x 0 + γ * x 1 + δ
theorem bilinearSolution_def (α β γ δ : ℝ) (x : TauCeti.CoordinateSpace 2) :
    bilinearSolution α β γ δ x = α * x 0 * x 1 + β * x 0 + γ * x 1 + δ := by rfl
@[simp, grind =] theorem bilinearSolution_apply (α β γ δ : ℝ) (x : TauCeti.CoordinateSpace 2) :
    bilinearSolution α β γ δ x = α * x 0 * x 1 + β * x 0 + γ * x 1 + δ := by rfl

/-- `C^n` smoothness of `bilinearSolution α β γ δ`. -/
theorem contDiff_bilinearSolution {n : WithTop ℕ∞} (α β γ δ : ℝ) :
    ContDiff ℝ n (bilinearSolution α β γ δ) := by
  let π₀ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  change ContDiff ℝ n (fun x ↦ α * π₀ x * π₁ x + β * π₀ x + γ * π₁ x + δ)
  exact (((((contDiff_const.mul π₀.contDiff).mul π₁.contDiff).add
    (contDiff_const.mul π₀.contDiff)).add (contDiff_const.mul π₁.contDiff)).add contDiff_const)

private lemma hasFDerivAt_bilinearSolution (α β γ δ : ℝ) (x : TauCeti.CoordinateSpace 2) :
    HasFDerivAt (bilinearSolution α β γ δ)
      ((α * x 1 + β) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (α * x 0 + γ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  let π₀ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  change HasFDerivAt (fun y ↦ (α * π₀ y) * π₁ y + β * π₀ y + γ * π₁ y + δ) _ x
  refine (((((π₀.hasFDerivAt.const_mul α).mul π₁.hasFDerivAt).add
    (π₀.hasFDerivAt.const_mul β)).add (π₁.hasFDerivAt.const_mul γ)).add_const δ).congr_fderiv ?_
  ext v; simp [π₀, π₁]; ring

/-- Zeroth partial derivative `α x₁ + β` of `bilinearSolution α β γ δ`. -/
theorem partialDeriv_bilinearSolution_zero (α β γ δ : ℝ)
    (x : TauCeti.CoordinateSpace 2) :
    Curvilinear.partialDeriv 0 (bilinearSolution α β γ δ) x = α * x 1 + β := by
  rw [Curvilinear.partialDeriv_eq_fderiv, (hasFDerivAt_bilinearSolution α β γ δ x).fderiv]; simp

/-- First partial derivative `α x₀ + γ` of `bilinearSolution α β γ δ`. -/
theorem partialDeriv_bilinearSolution_one (α β γ δ : ℝ)
    (x : TauCeti.CoordinateSpace 2) :
    Curvilinear.partialDeriv 1 (bilinearSolution α β γ δ) x = α * x 0 + γ := by
  rw [Curvilinear.partialDeriv_eq_fderiv, (hasFDerivAt_bilinearSolution α β γ δ x).fderiv]; simp

/-- For any `C²` profiles `f₁, f₂`, `bilinearSolution α β γ δ` solves the splitting Euler–Lagrange
equation on `ℝ²`. -/
theorem isEulerLagrangeSol_bilinearSolution {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (α β γ δ : ℝ) :
    IsEulerLagrangeSol (splittingDensity f₁ f₂) (bilinearSolution α β γ δ) := by
  rw [isEulerLagrangeSol_splittingDensity_iff hf₁ hf₂ (contDiff_bilinearSolution α β γ δ)]; intro x
  have hdiff1 : DifferentiableAt ℝ (fun y : TauCeti.CoordinateSpace 2 ↦ α * y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.const_mul α
  have hdiff0 : DifferentiableAt ℝ (fun y : TauCeti.CoordinateSpace 2 ↦ α * y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.const_mul α
  have hd0 : Curvilinear.partialDeriv 0 (fun y ↦ α * y 1 + β) x = 0 := by
    rw [Curvilinear.partialDeriv_add hdiff1 (differentiableAt_const β) 0,
      Curvilinear.partialDeriv_const_mul, Curvilinear.partialDeriv_coord,
      Curvilinear.partialDeriv_const]; simp
  have hd1 : Curvilinear.partialDeriv 1 (fun y ↦ α * y 0 + γ) x = 0 := by
    rw [Curvilinear.partialDeriv_add hdiff0 (differentiableAt_const γ) 1,
      Curvilinear.partialDeriv_const_mul, Curvilinear.partialDeriv_coord,
      Curvilinear.partialDeriv_const]; simp
  rw [show Curvilinear.partialDeriv 0 (bilinearSolution α β γ δ) = fun y ↦ α * y 1 + β from
      funext (partialDeriv_bilinearSolution_zero α β γ δ),
    show Curvilinear.partialDeriv 1 (bilinearSolution α β γ δ) = fun y ↦ α * y 0 + γ from
      funext (partialDeriv_bilinearSolution_one α β γ δ), hd0, hd1, mul_zero, mul_zero, add_zero]

/-- `bilinearSolution α β γ δ` is affine if and only if `α = 0`. -/
@[grind =] theorem isAffineFun_bilinearSolution_iff {α β γ δ : ℝ} :
    IsAffineFun (bilinearSolution α β γ δ) ↔ α = 0 := by
  rw [isAffineFun_iff_exists_coords]
  refine ⟨fun ⟨a, b, c, h⟩ ↦ ?_, fun h ↦ h ▸ ⟨β, γ, δ, fun _ ↦ by simp⟩⟩
  have h00 := h (coordPt 0 0); have h10 := h (coordPt 1 0)
  have h01 := h (coordPt 0 1); have h11 := h (coordPt 1 1)
  simp only [bilinearSolution_apply, coordPt_zero, coordPt_one] at h00 h10 h01 h11; linarith

private lemma tendsto_norm_coordPt_snd (f : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ ‖coordPt (f n) (n : ℝ)‖) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
      PiLp.norm_apply_le (coordPt (f n) (n : ℝ)) 1) tendsto_natCast_atTop_atTop

private lemma tendsto_norm_coordPt_fst (f : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ ‖coordPt (n : ℝ) (f n)‖) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
      PiLp.norm_apply_le (coordPt (n : ℝ) (f n)) 0) tendsto_natCast_atTop_atTop

private lemma tendsto_abs_linear_natCast_atTop {α : ℝ} (hα : α ≠ 0) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ |α * (n : ℝ) + c|) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) ((Tendsto.const_mul_atTop (abs_pos.mpr hα)
    tendsto_natCast_atTop_atTop).atTop_add (tendsto_const_nhds (x := -|c|)))
  have h1 : |α * (n : ℝ)| - |c| ≤ |α * (n : ℝ) + c| := by
    simpa using abs_add_le (α * (n : ℝ) + c) (-c)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h1
  exact sub_eq_add_neg (|α| * (n : ℝ)) |c| ▸ h1

/-- Whenever `α ≠ 0`, `bilinearSolution α β γ δ` is unbalanced. -/
theorem isUnbalanced_bilinearSolution_of_ne_zero {α β γ δ : ℝ} (hα : α ≠ 0) :
    IsUnbalanced (bilinearSolution α β γ δ) := by
  rw [isUnbalanced_def, limsup_partialRatio_eq_top_iff_exists_seq,
    limsup_partialRatio_eq_top_iff_exists_seq]
  refine ⟨⟨fun n ↦ coordPt (-γ / α) (n : ℝ), tendsto_norm_coordPt_snd _, ?_⟩,
    ⟨fun n ↦ coordPt (n : ℝ) (-β / α), tendsto_norm_coordPt_fst _, ?_⟩⟩
  · refine (show (fun n : ℕ ↦ partialRatio 0 1 (bilinearSolution α β γ δ)
        (coordPt (-γ / α) (n : ℝ))) = fun n : ℕ ↦ |α * (n : ℝ) + β| from funext fun n ↦ ?_) ▸
      tendsto_abs_linear_natCast_atTop hα β
    rw [partialRatio_apply, partialDeriv_bilinearSolution_zero, partialDeriv_bilinearSolution_one,
      coordPt_zero, coordPt_one, show α * (-γ / α) + γ = 0 by field_simp [hα]; ring,
      abs_zero, add_zero, div_one]
  · refine (show (fun n : ℕ ↦ partialRatio 1 0 (bilinearSolution α β γ δ)
        (coordPt (n : ℝ) (-β / α))) = fun n : ℕ ↦ |α * (n : ℝ) + γ| from funext fun n ↦ ?_) ▸
      tendsto_abs_linear_natCast_atTop hα γ
    rw [partialRatio_apply, partialDeriv_bilinearSolution_zero, partialDeriv_bilinearSolution_one,
      coordPt_zero, coordPt_one, show α * (-β / α) + β = 0 by field_simp [hα]; ring,
      abs_zero, add_zero, div_one]

/-! ### Part 5: `μ`-Balanced Functions, Strict Separation Witness, and 1D Area Density -/

/-- A function `u : ℝ² → ℝ` is `(μ₁, μ₂)`-*balanced* if `|∂₀ u| ≤ c(|∂₁ u|^(ρ μ₂) + 1)` for some
`c > 0`, `ρ ∈ (1/μ₂, 1)` or `|∂₁ u| ≤ c(|∂₀ u|^(ρ μ₁) + 1)` for some `c > 0`, `ρ ∈ (1/μ₁, 1)`. -/
def IsMuBalanced (μ₁ μ₂ : ℝ) (u : TauCeti.CoordinateSpace 2 → ℝ) : Prop :=
  (∃ c > 0, ∃ ρ ∈ Set.Ioo (1 / μ₂) 1, ∀ x : TauCeti.CoordinateSpace 2,
    |Curvilinear.partialDeriv 0 u x| ≤ c * (|Curvilinear.partialDeriv 1 u x| ^ (ρ * μ₂) + 1)) ∨
  (∃ c > 0, ∃ ρ ∈ Set.Ioo (1 / μ₁) 1, ∀ x : TauCeti.CoordinateSpace 2,
    |Curvilinear.partialDeriv 1 u x| ≤ c * (|Curvilinear.partialDeriv 0 u x| ^ (ρ * μ₁) + 1))
theorem isMuBalanced_def (μ₁ μ₂ : ℝ) (u : TauCeti.CoordinateSpace 2 → ℝ) :
    IsMuBalanced μ₁ μ₂ u =
      ((∃ c > 0, ∃ ρ ∈ Set.Ioo (1 / μ₂) 1, ∀ x : TauCeti.CoordinateSpace 2,
        |Curvilinear.partialDeriv 0 u x| ≤ c * (|Curvilinear.partialDeriv 1 u x| ^ (ρ * μ₂) + 1)) ∨
      (∃ c > 0, ∃ ρ ∈ Set.Ioo (1 / μ₁) 1, ∀ x : TauCeti.CoordinateSpace 2,
        |Curvilinear.partialDeriv 1 u x| ≤
          c * (|Curvilinear.partialDeriv 0 u x| ^ (ρ * μ₁) + 1))) := by rfl

private lemma exists_rpow_bound_of_linear_bound {μ m M : ℝ} (hμ : 1 < μ) (hm : 0 < m)
    (hM : 0 < M) {A B : TauCeti.CoordinateSpace 2 → ℝ} (hB : ∀ x, 0 ≤ B x)
    (hlin : ∀ x, A x ≤ m * B x + M) :
    ∃ c > 0, ∃ ρ ∈ Set.Ioo (1 / μ) 1, ∀ x, A x ≤ c * (B x ^ (ρ * μ) + 1) := by
  have hμ_pos : 0 < μ := by linarith
  have hinv_lt : 1 / μ < 1 := (div_lt_one hμ_pos).mpr hμ
  let ρ : ℝ := (1 / μ + 1) / 2
  have hexp : 1 ≤ ρ * μ := by
    have : ρ * μ = (1 + μ) / 2 := by dsimp [ρ]; field_simp [hμ_pos.ne']
    linarith
  refine ⟨m + M, by positivity, ρ, ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩, fun x ↦ ?_⟩
  have hrp_nn : 0 ≤ B x ^ (ρ * μ) := Real.rpow_nonneg (hB x) _
  have hBx_le : B x ≤ B x ^ (ρ * μ) + 1 := by
    rcases le_or_gt (B x) 1 with hle1 | hgt1
    · linarith
    · linarith [show B x ≤ B x ^ (ρ * μ) by
        simpa using Real.rpow_le_rpow_of_exponent_le hgt1.le hexp]
  nlinarith [hlin x]

/-- Every balanced `C¹` function `u : ℝ² → ℝ` is `(μ₁, μ₂)`-balanced when `1 < μ₁` and `1 < μ₂`. -/
theorem IsBalanced.isMuBalanced {μ₁ μ₂ : ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hbal : IsBalanced u) (hμ₁ : 1 < μ₁) (hμ₂ : 1 < μ₂) (hu : ContDiff ℝ 1 u) :
    IsMuBalanced μ₁ μ₂ u := by
  rcases (isBalanced_iff_linear_bound hu).mp hbal with
    ⟨m, hm, M, hM, h01⟩ | ⟨m, hm, M, hM, h10⟩
  · exact Or.inl (exists_rpow_bound_of_linear_bound hμ₂ hm hM (fun _ ↦ abs_nonneg _) h01)
  · exact Or.inr (exists_rpow_bound_of_linear_bound hμ₁ hm hM (fun _ ↦ abs_nonneg _) h10)

/-- Smooth witness `(x₀, x₁) ↦ (arctan x₀ + 2) x₁²` separating `(3, 3)`-balanced from balanced. -/
def arctanQuadWitness (x : TauCeti.CoordinateSpace 2) : ℝ := (Real.arctan (x 0) + 2) * (x 1) ^ 2
theorem arctanQuadWitness_def (x : TauCeti.CoordinateSpace 2) :
    arctanQuadWitness x = (Real.arctan (x 0) + 2) * (x 1) ^ 2 := by rfl
@[simp, grind =] theorem arctanQuadWitness_apply (x : TauCeti.CoordinateSpace 2) :
    arctanQuadWitness x = (Real.arctan (x 0) + 2) * (x 1) ^ 2 := by rfl

/-- Real-analytic (`C^ω`) smoothness of `arctanQuadWitness`. -/
theorem contDiff_arctanQuadWitness : ContDiff ℝ ⊤ arctanQuadWitness :=
  ((Real.contDiff_arctan.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
    contDiff_const).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

private lemma hasFDerivAt_arctanQuadWitness (x : TauCeti.CoordinateSpace 2) :
    HasFDerivAt arctanQuadWitness
      (((x 1) ^ 2 / (1 + (x 0) ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * (Real.arctan (x 0) + 2) * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  let π₀ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hatan := ((Real.hasDerivAt_arctan (π₀ x)).comp_hasFDerivAt x π₀.hasFDerivAt).add_const 2
  have hsq := (π₁.hasFDerivAt (x := x)).pow 2
  change HasFDerivAt (fun y ↦ ((Real.arctan ∘ π₀) y + 2) * (π₁ y) ^ 2) _ x
  refine (hatan.mul hsq).congr_fderiv ?_
  ext v; simp [π₀, π₁]; ring

private lemma partialDeriv_arctanQuadWitness_zero (x : TauCeti.CoordinateSpace 2) :
    Curvilinear.partialDeriv 0 arctanQuadWitness x = (x 1) ^ 2 / (1 + (x 0) ^ 2) := by
  rw [Curvilinear.partialDeriv_eq_fderiv, (hasFDerivAt_arctanQuadWitness x).fderiv]; simp

private lemma partialDeriv_arctanQuadWitness_one (x : TauCeti.CoordinateSpace 2) :
    Curvilinear.partialDeriv 1 arctanQuadWitness x = 2 * (Real.arctan (x 0) + 2) * x 1 := by
  rw [Curvilinear.partialDeriv_eq_fderiv, (hasFDerivAt_arctanQuadWitness x).fderiv]; simp

/-- `arctanQuadWitness` is `(3, 3)`-balanced (choosing `ρ = 2 / 3 ∈ (1 / 3, 1)`). -/
theorem isMuBalanced_arctanQuadWitness : IsMuBalanced 3 3 arctanQuadWitness := by
  refine Or.inl ⟨4, by norm_num, 2 / 3, ⟨by norm_num, by norm_num⟩, fun x ↦ ?_⟩
  rw [partialDeriv_arctanQuadWitness_zero, partialDeriv_arctanQuadWitness_one,
    show (2 / 3 : ℝ) * 3 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hatan_lb : (1 : ℝ) / 4 ≤ Real.arctan (x 0) + 2 := by
    linarith [Real.neg_pi_div_two_lt_arctan (x 0), Real.pi_lt_d2]
  have h0_le : |(x 1) ^ 2 / (1 + (x 0) ^ 2)| ≤ (x 1) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; exact div_le_self (sq_nonneg (x 1)) (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_right
    (by nlinarith : (1 / 2) ^ 2 ≤ (2 * (Real.arctan (x 0) + 2)) ^ 2) (sq_nonneg (x 1))]

/-- `arctanQuadWitness` is unbalanced. -/
theorem isUnbalanced_arctanQuadWitness : IsUnbalanced arctanQuadWitness := by
  rw [isUnbalanced_def, limsup_partialRatio_eq_top_iff_exists_seq,
    limsup_partialRatio_eq_top_iff_exists_seq]
  refine ⟨⟨fun n ↦ coordPt 0 (n : ℝ), tendsto_norm_coordPt_snd _, ?_⟩,
    ⟨fun n ↦ coordPt ((n : ℝ) ^ 2) (n : ℝ), tendsto_norm_coordPt_snd _, ?_⟩⟩
  · refine tendsto_atTop_mono (fun n ↦ ?_)
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const
        (by positivity : (0 : ℝ) < 5))
    rw [partialRatio_apply, partialDeriv_arctanQuadWitness_zero,
      partialDeriv_arctanQuadWitness_one, coordPt_zero, coordPt_one, Real.arctan_zero]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [show |((n : ℝ) ^ 2) / (1 + (0 : ℝ) ^ 2)| = (n : ℝ) ^ 2 by
        simp [abs_of_nonneg (sq_nonneg (n : ℝ))],
      show 1 + |2 * ((0 : ℝ) + 2) * (n : ℝ)| = 1 + 4 * (n : ℝ) by
        rw [abs_of_nonneg (by positivity)]; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    rw [partialRatio_apply, partialDeriv_arctanQuadWitness_zero,
      partialDeriv_arctanQuadWitness_one, coordPt_zero, coordPt_one, le_div_iff₀ (by positivity)]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hatan_nn : 0 ≤ Real.arctan ((n : ℝ) ^ 2) := Real.arctan_nonneg.mpr (sq_nonneg _)
    have hnum : 4 * (n : ℝ) ≤ |2 * (Real.arctan ((n : ℝ) ^ 2) + 2) * (n : ℝ)| := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    have hden : 1 + |(n : ℝ) ^ 2 / (1 + ((n : ℝ) ^ 2) ^ 2)| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      linarith [show (n : ℝ) ^ 2 / (1 + ((n : ℝ) ^ 2) ^ 2) ≤ 1 by
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 1)]]
    nlinarith

/-- Canonical one-dimensional area profile `t ↦ √(1 + t²)`. -/
def oneDimAreaDensity (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2)
theorem oneDimAreaDensity_def (t : ℝ) : oneDimAreaDensity t = Real.sqrt (1 + t ^ 2) := by rfl
@[simp, grind =] theorem oneDimAreaDensity_apply (t : ℝ) :
    oneDimAreaDensity t = Real.sqrt (1 + t ^ 2) := by rfl

/-- `C^n` smoothness of `oneDimAreaDensity` for every smoothness order `n`. -/
theorem contDiff_oneDimAreaDensity {n : WithTop ℕ∞} : ContDiff ℝ n oneDimAreaDensity :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ ↦ by positivity

private lemma hasDerivAt_oneDimAreaDensity (t : ℝ) :
    HasDerivAt oneDimAreaDensity (t / Real.sqrt (1 + t ^ 2)) t := by
  have hquad : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  refine ((Real.hasDerivAt_sqrt (x := 1 + t ^ 2) (by positivity)).comp t hquad).congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2)).ne']

/-- First derivative `t / √(1 + t²)` of `oneDimAreaDensity`. -/
theorem deriv_oneDimAreaDensity (t : ℝ) :
    deriv oneDimAreaDensity t = t / Real.sqrt (1 + t ^ 2) :=
  (hasDerivAt_oneDimAreaDensity t).deriv

/-- Second derivative `(1 + t²)^(-3 / 2)` of `oneDimAreaDensity`. -/
theorem deriv_deriv_oneDimAreaDensity (t : ℝ) :
    deriv (deriv oneDimAreaDensity) t = (1 + t ^ 2) ^ (-(3 : ℝ) / 2) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hpos
  have hquot : HasDerivAt (fun s : ℝ ↦ s / Real.sqrt (1 + s ^ 2))
      ((1 * Real.sqrt (1 + t ^ 2) - t * (t / Real.sqrt (1 + t ^ 2))) /
        (Real.sqrt (1 + t ^ 2)) ^ 2) t :=
    (hasDerivAt_id t).div (hasDerivAt_oneDimAreaDensity t) hsqrt_pos.ne'
  rw [show deriv oneDimAreaDensity = fun s ↦ s / Real.sqrt (1 + s ^ 2) from
    funext deriv_oneDimAreaDensity, hquot.deriv, Real.sq_sqrt hpos.le]
  have halg : (1 * Real.sqrt (1 + t ^ 2) - t * (t / Real.sqrt (1 + t ^ 2))) / (1 + t ^ 2) =
      ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))⁻¹ := by
    field_simp [hpos.ne', hsqrt_pos.ne']; nlinarith [Real.mul_self_sqrt hpos.le]
  have hrpow : (1 + t ^ 2) * (1 + t ^ 2) ^ ((1 : ℝ) / 2) = (1 + t ^ 2) ^ ((3 : ℝ) / 2) := by
    have h1 := Real.rpow_add hpos 1 (1 / 2); rw [Real.rpow_one] at h1; norm_num at h1; exact h1.symm
  rw [halg, Real.sqrt_eq_rpow, hrpow, ← Real.rpow_neg hpos.le, neg_div]

/-- Strict positivity of the second derivative of `oneDimAreaDensity`. -/
theorem deriv_deriv_oneDimAreaDensity_pos (t : ℝ) : 0 < deriv (deriv oneDimAreaDensity) t := by
  rw [deriv_deriv_oneDimAreaDensity]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Second-derivative decay `f''(t) ≤ 1 * (1 + t²)^(-3 / 2)` for `oneDimAreaDensity`. -/
theorem deriv_deriv_oneDimAreaDensity_le (t : ℝ) :
    deriv (deriv oneDimAreaDensity) t ≤ 1 * (1 + t ^ 2) ^ (-(3 : ℝ) / 2) := by
  rw [deriv_deriv_oneDimAreaDensity, one_mul]

/-- The first derivative of `oneDimAreaDensity` belongs to `L^∞(ℝ)`. -/
theorem memLp_top_deriv_oneDimAreaDensity : MemLp (deriv oneDimAreaDensity) ⊤ volume :=
  memLp_top_deriv_of_second_deriv_decay contDiff_oneDimAreaDensity zero_lt_one (by norm_num)
    fun t ↦ ⟨deriv_deriv_oneDimAreaDensity_pos t, deriv_deriv_oneDimAreaDensity_le t⟩

end Papers.arxiv_2303_09380

end
