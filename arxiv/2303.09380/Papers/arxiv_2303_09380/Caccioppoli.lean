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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2303_09380.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Caccioppoli Inequality with Negative Exponents and Affine Rigidity

Section 2 (lines 292–413) of Michael Bildhauer, Bernhard Farquhar, and Martin Fuchs, *A small
remark on Bernstein's theorem* (`arXiv:2303.09380v1`): directional weights, splitting Hessian
positivity and Cauchy–Schwarz bounds, weak differentiated Euler–Lagrange identity for $C^2$
solutions, negative-exponent Caccioppoli estimates, counterexample to the unscaled display, affine
rigidity, and homothetic smooth radial ball cutoffs.

## Main declarations
* `directionalEnergyWeight`, `one_le_directionalEnergyWeight`, `directionalEnergyWeight_pos`,
  `contDiff_directionalEnergyWeight`, `iteratedFDeriv_two_splittingDensity_self_nonneg`,
  `iteratedFDeriv_two_splittingDensity_self_eq_zero_iff`,
  `abs_iteratedFDeriv_two_splittingDensity_le_sqrt`.
* `integral_iteratedFDeriv_two_splittingDensity_grad_partialDeriv_eq_zero`,
  `integral_iteratedFDeriv_two_splittingDensity_grad_partialDeriv_eq_zero_univ`.
* `caccioppoliConst`, `caccioppoliConst_pos`, `caccioppoli_cauchy_schwarz_support_grad`,
  `caccioppoli_ineq`, `caccioppoli_ineq_entire`, `exists_counterexample_unscaled_caccioppoli`.
* `isAffineFun_of_gradient_partialDeriv_eq_zero`,
  `isAffineFun_of_setIntegral_ball_hessian_nonpos`, `radialBallCutoff`, `radialBallCutoffGradConst`,
  `radialBallCutoffGradConst_pos`, `contDiff_radialBallCutoff`,
  `hasCompactSupport_radialBallCutoff`, `tsupport_radialBallCutoff_subset_ball`,
  `radialBallCutoff_mem_Icc`, `radialBallCutoff_eq_one_of_mem_closedBall`,
  `support_gradient_radialBallCutoff_subset_annulus`, `norm_gradient_radialBallCutoff_le`.

## Source correspondence
* `SmallRemarkBernstein.tex`, Section 2 (lines 292–413): `\label{22}`
  (`directionalEnergyWeight`, `caccioppoliConst`, `caccioppoli_ineq`, `caccioppoli_ineq_entire`,
  `exists_counterexample_unscaled_caccioppoli`); line 316 (`radialBallCutoff`,
  `radialBallCutoffGradConst`, `norm_gradient_radialBallCutoff_le`); `\label{14}`
  (`caccioppoli_cauchy_schwarz_support_grad`); `\label{15}`–`\label{20}`
  (`isAffineFun_of_gradient_partialDeriv_eq_zero`,
  `isAffineFun_of_setIntegral_ball_hessian_nonpos`).

## Formalization Notes
* In Lemma 2.1 (`SmallRemarkBernstein.tex`, lines 299–308, display `\eqref{22}` of
  `arXiv:2303.09380v1`), the positive constant $c = c(l, \alpha)$ on the right-hand side is omitted
  in the printed display (noted on lines 310–311 and restored on line 320), and $l \in \mathbb{N}$
  means $1 \le l$. `exists_counterexample_unscaled_caccioppoli` refutes the unscaled inequality on
  $B_3(0)$ for $f_1 = f_2 = \mathrm{oneDimAreaDensity}$ and $u(x_0, x_1) = x_0 x_1$, while
  `caccioppoli_ineq` and `caccioppoli_ineq_entire` prove the sharp bound with `caccioppoliConst`.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_09380

open Filter InnerProductSpace MeasureTheory PaperLib Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Part 1: Directional Energy Weight and Splitting Hessian Positivity -/

/-- Directional energy weight `Γᵢ(x) = 1 + |∂ᵢ u(x)|²` associated with `u : ℝ² → ℝ`. -/
def directionalEnergyWeight (i : Fin 2) (u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) : ℝ := 1 + |Curvilinear.partialDeriv i u x| ^ 2
/-- Definitional unfolding of `directionalEnergyWeight`. -/
theorem directionalEnergyWeight_def (i : Fin 2) (u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) :
    directionalEnergyWeight i u x = 1 + |Curvilinear.partialDeriv i u x| ^ 2 := by rfl
@[simp, grind =] theorem directionalEnergyWeight_apply (i : Fin 2)
    (u : TauCeti.CoordinateSpace 2 → ℝ) (x : TauCeti.CoordinateSpace 2) :
    directionalEnergyWeight i u x = 1 + |Curvilinear.partialDeriv i u x| ^ 2 := by rfl

/-- The directional energy weight `directionalEnergyWeight i u x` is bounded below by `1`. -/
theorem one_le_directionalEnergyWeight (i : Fin 2) (u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) : 1 ≤ directionalEnergyWeight i u x := by
  rw [directionalEnergyWeight_apply]; linarith [sq_nonneg |Curvilinear.partialDeriv i u x|]
/-- Strict positivity of `directionalEnergyWeight i u x`. -/
theorem directionalEnergyWeight_pos (i : Fin 2) (u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) : 0 < directionalEnergyWeight i u x :=
  lt_of_lt_of_le zero_lt_one (one_le_directionalEnergyWeight i u x)
private lemma contDiff_one_partialDeriv {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin 2) : ContDiff ℝ 1 (Curvilinear.partialDeriv i u) := by
  rw [show Curvilinear.partialDeriv i u = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ (∇ u) from
    funext fun x ↦ (gradient_apply_eq_partialDeriv u x i).symm]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hu.gradient_right (m := 1) (by norm_num))
private lemma continuous_partialDeriv {φ : TauCeti.CoordinateSpace 2 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (k : Fin 2) : Continuous (Curvilinear.partialDeriv k φ) := by
  rw [show Curvilinear.partialDeriv k φ = (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ (∇ φ) from
    funext fun x ↦ (gradient_apply_eq_partialDeriv φ x k).symm]
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hφ.continuous_gradient one_ne_zero)
private lemma hasCompactSupport_partialDeriv {φ : TauCeti.CoordinateSpace 2 → ℝ}
    (hφ_cpt : HasCompactSupport φ) (k : Fin 2) : HasCompactSupport (Curvilinear.partialDeriv k φ) :=
  hφ_cpt.gradient.mono fun x hx h0 ↦ hx (by rw [← gradient_apply_eq_partialDeriv, h0]; simp)
/-- `C¹` smoothness of `directionalEnergyWeight i u` for a `C²` function `u`. -/
theorem contDiff_directionalEnergyWeight {i : Fin 2}
    {u : TauCeti.CoordinateSpace 2 → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (directionalEnergyWeight i u) := by
  rw [show directionalEnergyWeight i u =
    fun x ↦ 1 + (Curvilinear.partialDeriv i u x) ^ 2 from funext fun x ↦ by simp [sq_abs]]
  exact contDiff_const.add ((contDiff_one_partialDeriv hu i).pow 2)
/-- Nonnegativity of `v ↦ D²(splittingDensity f₁ f₂)(P)[v, v]` when `f₁'' > 0` and `f₂'' > 0`. -/
theorem iteratedFDeriv_two_splittingDensity_self_nonneg {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hpos₁ : ∀ t, 0 < deriv (deriv f₁) t)
    (hpos₂ : ∀ t, 0 < deriv (deriv f₂) t) (P v : TauCeti.CoordinateSpace 2) :
    0 ≤ iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) P ![v, v] := by
  rw [iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]
  exact add_nonneg (mul_nonneg (hpos₁ (P 0)).le (mul_self_nonneg (v 0)))
    (mul_nonneg (hpos₂ (P 1)).le (mul_self_nonneg (v 1)))
/-- Positive-definiteness `D²(splittingDensity f₁ f₂)(P)[v, v] = 0 ↔ v = 0` for `f₁'', f₂'' > 0`. -/
theorem iteratedFDeriv_two_splittingDensity_self_eq_zero_iff {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hpos₁ : ∀ t, 0 < deriv (deriv f₁) t)
    (hpos₂ : ∀ t, 0 < deriv (deriv f₂) t) (P v : TauCeti.CoordinateSpace 2) :
    iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) P ![v, v] = 0 ↔ v = 0 := by
  rw [iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]
  have ha₁ := hpos₁ (P 0); have ha₂ := hpos₂ (P 1)
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have ht0 := mul_nonneg ha₁.le (mul_self_nonneg (v 0))
  have ht1 := mul_nonneg ha₂.le (mul_self_nonneg (v 1))
  have hv0 := mul_self_eq_zero.mp ((mul_eq_zero.mp
    (by linarith : deriv (deriv f₁) (P 0) * (v 0 * v 0) = 0)).resolve_left ha₁.ne')
  have hv1 := mul_self_eq_zero.mp ((mul_eq_zero.mp
    (by linarith : deriv (deriv f₂) (P 1) * (v 1 * v 1) = 0)).resolve_left ha₂.ne')
  rw [eq_coordPt v, hv0, hv1]; ext j; fin_cases j <;> simp

/-- Pointwise Cauchy–Schwarz inequality for `D²(splittingDensity f₁ f₂)(P)[v, w]`. -/
theorem abs_iteratedFDeriv_two_splittingDensity_le_sqrt {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hpos₁ : ∀ t, 0 < deriv (deriv f₁) t)
    (hpos₂ : ∀ t, 0 < deriv (deriv f₂) t) (P v w : TauCeti.CoordinateSpace 2) :
    |iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) P ![v, w]| ≤
      Real.sqrt (iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) P ![v, v]) *
        Real.sqrt (iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) P ![w, w]) := by
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs,
    ← Real.sqrt_mul (iteratedFDeriv_two_splittingDensity_self_nonneg hf₁ hf₂ hpos₁ hpos₂ P v)]
  refine Real.sqrt_le_sqrt ?_
  rw [iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂ P v w,
    iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂ P v v,
    iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂ P w w]
  nlinarith [sq_nonneg (v 0 * w 1 - v 1 * w 0), mul_pos (hpos₁ (P 0)) (hpos₂ (P 1))]

private abbrev caccTerm (f₁ f₂ : ℝ → ℝ) (u η : TauCeti.CoordinateSpace 2 → ℝ)
    (g : TauCeti.CoordinateSpace 2 → TauCeti.CoordinateSpace 2) (k : ℕ) (i : Fin 2) (β : ℝ)
    (x : TauCeti.CoordinateSpace 2) : ℝ :=
  iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![g x, g x] * η x ^ k *
    directionalEnergyWeight i u x ^ β
section WeightedHessianHelpers
variable {f₁ f₂ : ℝ → ℝ} {u η : TauCeti.CoordinateSpace 2 → ℝ}
private lemma continuous_hessian_splittingDensity
    {g₁ g₂ : TauCeti.CoordinateSpace 2 → TauCeti.CoordinateSpace 2}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hu : ContDiff ℝ 2 u)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    Continuous (fun x ↦ iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![g₁ x, g₂ x]) := by
  simp_rw [iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]
  let π₀ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hgu := hu.continuous_gradient (by norm_num)
  exact (((hf₁ : ContDiff ℝ (1 + 1) f₁).deriv'.continuous_deriv_one.comp (π₀.continuous.comp
    hgu)).mul ((π₀.continuous.comp hg₁).mul (π₀.continuous.comp hg₂))).add (((hf₂ : ContDiff ℝ
    (1 + 1) f₂).deriv'.continuous_deriv_one.comp (π₁.continuous.comp hgu)).mul
    ((π₁.continuous.comp hg₁).mul (π₁.continuous.comp hg₂)))
private lemma continuous_caccTerm {g : TauCeti.CoordinateSpace 2 → TauCeti.CoordinateSpace 2}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hu : ContDiff ℝ 2 u)
    (hg : Continuous g) (hη : Continuous η) (k : ℕ) (i : Fin 2) (β : ℝ) :
    Continuous (caccTerm f₁ f₂ u η g k i β) :=
  ((continuous_hessian_splittingDensity hf₁ hf₂ hu hg hg).mul (hη.pow k)).mul
    ((contDiff_directionalEnergyWeight hu).continuous.rpow_const fun x ↦
      Or.inl (directionalEnergyWeight_pos i u x).ne')
private lemma nonneg_caccTerm (u : TauCeti.CoordinateSpace 2 → ℝ)
    (g : TauCeti.CoordinateSpace 2 → TauCeti.CoordinateSpace 2)
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hpos₁ : ∀ t, 0 < deriv (deriv f₁) t)
    (hpos₂ : ∀ t, 0 < deriv (deriv f₂) t) (hη_nn : ∀ x, 0 ≤ η x) (k : ℕ) (i : Fin 2) (β : ℝ)
    (x : TauCeti.CoordinateSpace 2) : 0 ≤ caccTerm f₁ f₂ u η g k i β x :=
  mul_nonneg (mul_nonneg (iteratedFDeriv_two_splittingDensity_self_nonneg hf₁ hf₂ hpos₁ hpos₂
    (∇ u x) (g x)) (pow_nonneg (hη_nn x) k))
    (Real.rpow_nonneg (directionalEnergyWeight_pos i u x).le β)
private lemma integrable_caccDiag (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    {k : ℕ} (hk : k ≠ 0) (i : Fin 2) (β : ℝ) :
    Integrable (caccTerm f₁ f₂ u η (∇ (Curvilinear.partialDeriv i u)) k i β) volume :=
  (continuous_caccTerm hf₁ hf₂ hu
    ((contDiff_one_partialDeriv hu i).continuous_gradient one_ne_zero) hη.continuous k i
    β).integrable_of_hasCompactSupport
    (hη_cpt.mono fun x hx h0 ↦ hx (by dsimp only [caccTerm]; rw [h0, zero_pow hk]; ring))
private lemma integrable_caccGrad (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (k : ℕ) (i : Fin 2) (β : ℝ) :
    Integrable (caccTerm f₁ f₂ u η (∇ η) k i β) volume :=
  (continuous_caccTerm hf₁ hf₂ hu (hη.continuous_gradient (by simp)) hη.continuous k i
    β).integrable_of_hasCompactSupport (hη_cpt.gradient.mono fun x hx h0 ↦ hx <| by
      dsimp only [caccTerm]; rw [h0, iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]; simp)
end WeightedHessianHelpers

/-! ### Part 2: Weak Differentiated Euler–Lagrange Equation for `C²` Solutions -/

private lemma norm_single_one (i : Fin 2) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; fin_cases i <;> simp
private def diffQuot (i : Fin 2) (h : ℝ) (g : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) : ℝ := (g (x + h • EuclideanSpace.single i (1 : ℝ)) - g x) / h
private lemma contDiff_one_diffQuot {g : TauCeti.CoordinateSpace 2 → ℝ} (hg : ContDiff ℝ 1 g)
    (i : Fin 2) (h : ℝ) : ContDiff ℝ 1 (diffQuot i h g) :=
  ((hg.comp (contDiff_id.add contDiff_const)).sub hg).div_const h

private lemma integral_diffQuot_ibp_single {g φ : TauCeti.CoordinateSpace 2 → ℝ}
    (hg : ContDiff ℝ 1 g) (hφ : ContDiff ℝ 1 φ) (hφ_cpt : HasCompactSupport φ) (i k : Fin 2)
    (h : ℝ) :
    Integrable (fun x ↦ diffQuot i h g x * Curvilinear.partialDeriv k φ x) volume ∧
      Integrable (fun x ↦ ((Curvilinear.partialDeriv k g
        (x + h • EuclideanSpace.single i (1 : ℝ)) - Curvilinear.partialDeriv k g x) / h) * φ x)
        volume ∧
      ∫ x, diffQuot i h g x * Curvilinear.partialDeriv k φ x =
        -∫ x, ((Curvilinear.partialDeriv k g (x + h • EuclideanSpace.single i (1 : ℝ)) -
            Curvilinear.partialDeriv k g x) / h) * φ x := by
  let dq := diffQuot i h g; let e_k := EuclideanSpace.single k (1 : ℝ)
  let v := h • EuclideanSpace.single i (1 : ℝ); have hdq : ContDiff ℝ 1 dq :=
    contDiff_one_diffQuot hg i h
  have hφ'_cpt : HasCompactSupport (fun x ↦ fderiv ℝ φ x e_k) := by
    simpa only [e_k, ← Curvilinear.partialDeriv_eq_fderiv] using
      hasCompactSupport_partialDeriv hφ_cpt k
  have hint1 : Integrable (fun x ↦ fderiv ℝ dq x e_k * φ x) volume :=
    (((hdq.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := e_k))).mul
      hφ.continuous).integrable_of_hasCompactSupport hφ_cpt.mul_left
  have hint2 : Integrable (fun x ↦ dq x * fderiv ℝ φ x e_k) volume :=
    (hdq.continuous.mul ((hφ.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := e_k)))).integrable_of_hasCompactSupport hφ'_cpt.mul_left
  have hfd : ∀ x, fderiv ℝ dq x e_k =
      (Curvilinear.partialDeriv k g (x + v) - Curvilinear.partialDeriv k g x) / h := fun x ↦ by
    have hd_shift : HasFDerivAt (fun y ↦ g (y + v)) (fderiv ℝ g (x + v)) x := by
      change HasFDerivAt (g ∘ fun y ↦ y + v) (fderiv ℝ g (x + v)) x
      exact ((hg.differentiable one_ne_zero (x + v)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const v)).congr_fderiv (ContinuousLinearMap.comp_id _)
    have heq : dq = h⁻¹ • ((fun z ↦ g (z + v)) - g) := funext fun _ ↦ div_eq_inv_mul _ _
    dsimp only [e_k]
    rw [heq, ((hd_shift.sub (hg.differentiable one_ne_zero x).hasFDerivAt).const_smul h⁻¹).fderiv]
    simp [v, div_eq_inv_mul]
  have hl_eq : (fun x ↦ diffQuot i h g x * Curvilinear.partialDeriv k φ x) =
      fun x ↦ dq x * fderiv ℝ φ x e_k := funext fun x ↦ by rw [Curvilinear.partialDeriv_eq_fderiv]
  have hr_eq : (fun x ↦ ((Curvilinear.partialDeriv k g (x + v) -
      Curvilinear.partialDeriv k g x) / h) * φ x) = fun x ↦ fderiv ℝ dq x e_k * φ x :=
    funext fun x ↦ by rw [hfd x]
  refine ⟨hl_eq ▸ hint2, hr_eq ▸ hint1, ?_⟩
  rw [hl_eq, hr_eq, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint1 hint2
    ((hdq.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ_cpt.mul_left)
    (fun x _ ↦ hdq.differentiable one_ne_zero x) (fun x _ ↦ hφ.differentiable one_ne_zero x)]
private lemma exists_diffQuot_bound_on_compact {g : TauCeti.CoordinateSpace 2 → ℝ}
    {K : Set (TauCeti.CoordinateSpace 2)} (hg : ContDiff ℝ 1 g) (hK : IsCompact K) {δ : ℝ}
    (hδ : 0 < δ) (i : Fin 2) :
    ∃ M ≥ 0, ∀ x ∈ K, ∀ h : ℝ, 0 < h → h < δ → |diffQuot i h g x| ≤ M := by
  obtain ⟨R, hK_sub⟩ := hK.isBounded.subset_closedBall (0 : TauCeti.CoordinateSpace 2)
  let R₁ := max R 0 + δ
  obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall (0 : TauCeti.CoordinateSpace 2) R₁).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (hg.continuous_fderiv one_ne_zero).norm.continuousOn
  refine ⟨‖fderiv ℝ g y₀‖, norm_nonneg _, fun x hx h hh_pos hh_lt ↦ ?_⟩
  have hxR : ‖x‖ ≤ max R 0 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (Metric.mem_closedBall.mp (hK_sub hx)).trans (le_max_left R 0)
  have hne : ‖h • EuclideanSpace.single i (1 : ℝ)‖ = h := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos, norm_single_one, mul_one]
  have hxB : x ∈ Metric.closedBall 0 R₁ := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hshB : x + h • EuclideanSpace.single i (1 : ℝ) ∈ Metric.closedBall 0 R₁ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_add_le x (h • EuclideanSpace.single i (1 : ℝ))]
  have hmvt := (convex_closedBall (0 : TauCeti.CoordinateSpace 2)
    R₁).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun y _ ↦ hg.differentiable one_ne_zero y) (fun y hy ↦ hy₀ hy) hxB hshB
  rw [add_sub_cancel_left, hne, Real.norm_eq_abs] at hmvt
  rwa [diffQuot, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
private lemma partialDeriv_comp_deriv {f : ℝ → ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u) (i k : Fin 2) (x : TauCeti.CoordinateSpace 2) :
    Curvilinear.partialDeriv i (fun y ↦ deriv f (Curvilinear.partialDeriv k u y)) x =
      deriv (deriv f) ((∇ u x) k) * (∇ (Curvilinear.partialDeriv i u) x) k := by
  have hc := (((hf : ContDiff ℝ (1 + 1) f).deriv'.differentiable one_ne_zero
    (Curvilinear.partialDeriv k u x)).hasDerivAt.comp_hasFDerivAt x
    (Curvilinear.differentiableAt_partialDeriv (hu.contDiffAt (x := x)) k).hasFDerivAt).fderiv
  rw [Curvilinear.partialDeriv_eq_fderiv]
  change fderiv ℝ (deriv f ∘ Curvilinear.partialDeriv k u) x _ = _; rw [hc]
  change deriv (deriv f) (Curvilinear.partialDeriv k u x) *
    fderiv ℝ (Curvilinear.partialDeriv k u) x (EuclideanSpace.single i 1) = _
  rw [← Curvilinear.partialDeriv_eq_fderiv, Curvilinear.partialDeriv_comm (hu.contDiffAt (x := x))
    i k, ← gradient_apply_eq_partialDeriv, ← gradient_apply_eq_partialDeriv]

/-- Weak differentiated Euler–Lagrange equation on an open set `Ω ⊆ ℝ²` for `C²` solutions `u`
and `C¹` test functions `φ` compactly supported in `Ω`. -/
theorem integral_iteratedFDeriv_two_splittingDensity_grad_partialDeriv_eq_zero
    {Ω : Set (TauCeti.CoordinateSpace 2)} {f₁ f₂ : ℝ → ℝ} {u φ : TauCeti.CoordinateSpace 2 → ℝ}
    (hΩ : IsOpen Ω) (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hu : ContDiff ℝ 2 u)
    (hsol : IsEulerLagrangeSolOn Ω (splittingDensity f₁ f₂) u) (i : Fin 2) (hφ : ContDiff ℝ 1 φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    ∫ x, iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
      ![∇ (Curvilinear.partialDeriv i u) x, ∇ φ x] = 0 := by
  let w₀ : TauCeti.CoordinateSpace 2 → ℝ := fun y ↦ deriv f₁ (Curvilinear.partialDeriv 0 u y)
  let w₁ : TauCeti.CoordinateSpace 2 → ℝ := fun y ↦ deriv f₂ (Curvilinear.partialDeriv 1 u y)
  have hw₀ : ContDiff ℝ 1 w₀ :=
    (hf₁ : ContDiff ℝ (1 + 1) f₁).deriv'.comp (contDiff_one_partialDeriv hu 0)
  have hw₁ : ContDiff ℝ 1 w₁ :=
    (hf₂ : ContDiff ℝ (1 + 1) f₂).deriv'.comp (contDiff_one_partialDeriv hu 1)
  have hdiv_w : ∀ y ∈ Ω, Curvilinear.partialDeriv 0 w₀ y + Curvilinear.partialDeriv 1 w₁ y = 0 :=
    fun y hy ↦ by
      rw [partialDeriv_comp_deriv hf₁ hu 0 0 y, partialDeriv_comp_deriv hf₂ hu 1 1 y,
        gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv,
        gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv]
      exact (isEulerLagrangeSolOn_splittingDensity_iff hf₁ hf₂ hu).mp hsol y hy
  obtain ⟨δ, hδ_pos, hthick⟩ := hφ_cpt.exists_thickening_subset_open hΩ hφ_sub
  let h : ℕ → ℝ := fun n ↦ δ / (2 * ((n : ℝ) + 1))
  have hh_pos : ∀ n, 0 < h n := fun n ↦ by dsimp [h]; positivity
  have hh_lt : ∀ n, h n < δ := fun n ↦ by
    dsimp [h]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hh_tendsto : Tendsto h atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop zero_lt_two (tendsto_natCast_atTop_atTop.atTop_add
        tendsto_const_nhds))) (Eventually.of_forall fun n ↦ (hh_pos n).ne')
  let F : ℕ → TauCeti.CoordinateSpace 2 → ℝ := fun n x ↦
    diffQuot i (h n) w₀ x * Curvilinear.partialDeriv 0 φ x +
      diffQuot i (h n) w₁ x * Curvilinear.partialDeriv 1 φ x
  have hint_zero : ∀ n, ∫ x, F n x = 0 := fun n ↦ by
    obtain ⟨hl₀, hr₀, hibp₀⟩ := integral_diffQuot_ibp_single hw₀ hφ hφ_cpt i 0 (h n)
    obtain ⟨hl₁, hr₁, hibp₁⟩ := integral_diffQuot_ibp_single hw₁ hφ hφ_cpt i 1 (h n)
    dsimp only [F]
    rw [integral_add hl₀ hl₁, hibp₀, hibp₁, ← neg_add, ← integral_add hr₀ hr₁, neg_eq_zero]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_); dsimp only [Pi.zero_apply]
    by_cases hx : x ∈ tsupport φ
    · have hsh : x + h n • EuclideanSpace.single i (1 : ℝ) ∈ Ω := hthick <|
        Metric.mem_thickening_iff.mpr ⟨x, hx, by rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos (hh_pos n), norm_single_one, mul_one]; exact hh_lt n⟩
      rw [show (Curvilinear.partialDeriv 0 w₀ (x + h n • EuclideanSpace.single i (1 : ℝ)) -
          Curvilinear.partialDeriv 0 w₀ x) / h n * φ x + (Curvilinear.partialDeriv 1 w₁
          (x + h n • EuclideanSpace.single i (1 : ℝ)) - Curvilinear.partialDeriv 1 w₁ x) / h n *
          φ x = ((Curvilinear.partialDeriv 0 w₀ (x + h n • EuclideanSpace.single i (1 : ℝ)) +
          Curvilinear.partialDeriv 1 w₁ (x + h n • EuclideanSpace.single i (1 : ℝ))) -
          (Curvilinear.partialDeriv 0 w₀ x + Curvilinear.partialDeriv 1 w₁ x)) / h n * φ x by ring,
        hdiv_w _ hsh, hdiv_w x (hφ_sub hx), sub_zero, zero_div, zero_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨M₀, _, hM₀⟩ := exists_diffQuot_bound_on_compact hw₀ hφ_cpt hδ_pos i
  obtain ⟨M₁, _, hM₁⟩ := exists_diffQuot_bound_on_compact hw₁ hφ_cpt hδ_pos i
  let bound : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
    M₀ * |Curvilinear.partialDeriv 0 φ x| + M₁ * |Curvilinear.partialDeriv 1 φ x|
  have hbound_int : Integrable bound volume :=
    (((continuous_partialDeriv hφ 0).abs.integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv hφ_cpt 0).abs).const_mul M₀).add
      (((continuous_partialDeriv hφ 1).abs.integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv hφ_cpt 1).abs).const_mul M₁)
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n ↦
    (((contDiff_one_diffQuot hw₀ i (h n)).continuous.mul (continuous_partialDeriv hφ 0)).add
      ((contDiff_one_diffQuot hw₁ i (h n)).continuous.mul
        (continuous_partialDeriv hφ 1))).aestronglyMeasurable
  have hF_le : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := fun n ↦ Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport φ
    · exact (abs_add_le _ _).trans <| by
        rw [abs_mul, abs_mul]; exact add_le_add
          (mul_le_mul_of_nonneg_right (hM₀ x hx (h n) (hh_pos n) (hh_lt n)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hM₁ x hx (h n) (hh_pos n) (hh_lt n)) (abs_nonneg _))
    · have hp : ∀ k, Curvilinear.partialDeriv k φ x = 0 := fun k ↦ by
        rw [← gradient_apply_eq_partialDeriv, TauCeti.gradient_of_notMem_tsupport hx]; simp
      dsimp only [F, bound]; rw [hp 0, hp 1]; simp
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F n x) atTop (𝓝 (iteratedFDeriv ℝ 2
      (splittingDensity f₁ f₂) (∇ u x) ![∇ (Curvilinear.partialDeriv i u) x, ∇ φ x])) :=
    Eventually.of_forall fun x ↦ by
      have hlim : ∀ (w : TauCeti.CoordinateSpace 2 → ℝ), ContDiff ℝ 1 w →
          Tendsto (fun n ↦ diffQuot i (h n) w x) atTop (𝓝 (Curvilinear.partialDeriv i w x)) :=
        fun w hw ↦ by
          simpa [diffQuot, Function.comp_def, div_eq_inv_mul, Curvilinear.partialDeriv_eq_fderiv]
            using ((hw.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt
              (EuclideanSpace.single i (1 : ℝ))).tendsto_slope_zero.comp hh_tendsto
      rw [show iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
          ![∇ (Curvilinear.partialDeriv i u) x, ∇ φ x] = Curvilinear.partialDeriv i w₀ x *
          Curvilinear.partialDeriv 0 φ x + Curvilinear.partialDeriv i w₁ x *
          Curvilinear.partialDeriv 1 φ x by
        rw [partialDeriv_comp_deriv hf₁ hu i 0 x, partialDeriv_comp_deriv hf₂ hu i 1 x,
          iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂,
          ← gradient_apply_eq_partialDeriv φ x 0, ← gradient_apply_eq_partialDeriv φ x 1]; ring]
      exact ((hlim w₀ hw₀).mul tendsto_const_nhds).add ((hlim w₁ hw₁).mul tendsto_const_nhds)
  have hdct := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_le hF_lim
  simp_rw [hint_zero] at hdct; exact tendsto_nhds_unique hdct tendsto_const_nhds
/-- Global weak differentiated Euler–Lagrange equation on `ℝ²` for entire `C²` solutions `u`. -/
theorem integral_iteratedFDeriv_two_splittingDensity_grad_partialDeriv_eq_zero_univ
    {f₁ f₂ : ℝ → ℝ} {u φ : TauCeti.CoordinateSpace 2 → ℝ} (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) (hu : ContDiff ℝ 2 u)
    (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u) (i : Fin 2) (hφ : ContDiff ℝ 1 φ)
    (hφ_cpt : HasCompactSupport φ) :
    ∫ x, iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
      ![∇ (Curvilinear.partialDeriv i u) x, ∇ φ x] = 0 :=
  integral_iteratedFDeriv_two_splittingDensity_grad_partialDeriv_eq_zero isOpen_univ hf₁ hf₂ hu
    ((isEulerLagrangeSolOn_univ _ _).mpr hsol) i hφ hφ_cpt (subset_univ _)
/-! ### Part 3: Caccioppoli Inequality with Negative Exponents -/
/-- Explicit constant `4 l² max(1, 1 / (2 α + 1))²` in the Caccioppoli inequality. -/
def caccioppoliConst (l : ℕ) (α : ℝ) : ℝ := 4 * (l : ℝ) ^ 2 * max 1 (1 / (2 * α + 1)) ^ 2
/-- Definitional unfolding of `caccioppoliConst`. -/
theorem caccioppoliConst_def (l : ℕ) (α : ℝ) :
    caccioppoliConst l α = 4 * (l : ℝ) ^ 2 * max 1 (1 / (2 * α + 1)) ^ 2 := by rfl
/-- Strict positivity of `caccioppoliConst l α` for `1 ≤ l` and `-1 / 2 < α`. -/
theorem caccioppoliConst_pos {l : ℕ} {α : ℝ} (hl : 1 ≤ l) (hα : -1 / 2 < α) :
    0 < caccioppoliConst l α := by
  rw [caccioppoliConst_def]
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have : (0 : ℝ) < max 1 (1 / (2 * α + 1)) :=
    lt_of_lt_of_le (div_pos one_pos (by linarith)) (le_max_right _ _)
  positivity
private def caccAuxProfile (α s : ℝ) : ℝ := ∫ τ in (0 : ℝ)..s, (1 + τ ^ 2) ^ α
private lemma continuous_weightPow (α : ℝ) : Continuous (fun τ : ℝ ↦ (1 + τ ^ 2) ^ α) :=
  (continuous_const.add (continuous_id.pow 2)).rpow_const fun _ ↦ Or.inl (by dsimp; positivity)
private lemma hasDerivAt_caccAuxProfile (α s : ℝ) :
    HasDerivAt (caccAuxProfile α) ((1 + s ^ 2) ^ α) s := by
  have hcont := continuous_weightPow α
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
private lemma contDiff_one_caccAuxProfile (α : ℝ) : ContDiff ℝ 1 (caccAuxProfile α) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_caccAuxProfile α s).differentiableAt, ?_⟩
  rw [show deriv (caccAuxProfile α) = fun s ↦ (1 + s ^ 2) ^ α from
    funext fun s ↦ (hasDerivAt_caccAuxProfile α s).deriv]; exact continuous_weightPow α
private lemma caccAuxProfile_neg (α s : ℝ) : caccAuxProfile α (-s) = -caccAuxProfile α s := by
  dsimp only [caccAuxProfile]
  rw [← intervalIntegral.integral_symm, ← neg_zero,
    ← intervalIntegral.integral_comp_neg (f := fun τ ↦ (1 + τ ^ 2) ^ α)]; simp
private lemma abs_caccAuxProfile_le {α : ℝ} (hα : -1 / 2 < α) (s : ℝ) :
    |caccAuxProfile α s| ≤ max 1 (1 / (2 * α + 1)) * (1 + s ^ 2) ^ (α + 1 / 2) := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t →
      |caccAuxProfile α t| ≤ max 1 (1 / (2 * α + 1)) * (1 + t ^ 2) ^ (α + 1 / 2) by
    rcases le_or_gt 0 s with hs | hs
    · exact hnonneg s hs
    · simpa [caccAuxProfile_neg, neg_sq] using hnonneg (-s) (by linarith)
  intro t ht
  have hcacc_nn : 0 ≤ caccAuxProfile α t :=
    intervalIntegral.integral_nonneg ht fun τ _ ↦ Real.rpow_nonneg (by positivity) α
  rw [abs_of_nonneg hcacc_nn]
  rcases le_or_gt 0 α with hα0 | hα_neg
  · have hint : caccAuxProfile α t ≤ ∫ _ in (0 : ℝ)..t, (1 + t ^ 2) ^ α :=
      intervalIntegral.integral_mono_on ht ((continuous_weightPow α).intervalIntegrable 0 t)
        intervalIntegrable_const fun τ hτ ↦
          Real.rpow_le_rpow (by positivity) (by nlinarith [hτ.1, hτ.2]) hα0
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    have ht_le : t ≤ (1 + t ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
    refine (hint.trans (mul_le_mul_of_nonneg_right ht_le
      (Real.rpow_nonneg (by positivity) _))).trans ?_
    rw [← Real.rpow_add (by positivity : 0 < 1 + t ^ 2), show (1 : ℝ) / 2 + α = α + 1 / 2 by ring]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
  · have h2α : 0 < 2 * α + 1 := by linarith
    have hint : caccAuxProfile α t ≤ ∫ u in (0 : ℝ)..t, u ^ (2 * α) :=
      intervalIntegral.integral_mono_on_of_le_Ioo ht
        ((continuous_weightPow α).intervalIntegrable 0 t)
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun u hu ↦ by
          have hrp := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu.1)
            (by linarith : u ^ 2 ≤ 1 + u ^ 2) hα_neg.le
          have hsq : (u ^ 2) ^ α = u ^ (2 * α) := by
            rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.1.le]; push_cast; rfl
          rwa [hsq] at hrp
    rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow h2α.ne', sub_zero] at hint
    have hpow_le : t ^ (2 * α + 1) ≤ (1 + t ^ 2) ^ (α + 1 / 2) := by
      rw [show t ^ (2 * α + 1) = (t ^ 2) ^ (α + 1 / 2) by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht]; congr 1; push_cast; ring]
      exact Real.rpow_le_rpow (sq_nonneg t) (by linarith) (by linarith)
    exact (by linarith [show t ^ (2 * α + 1) / (2 * α + 1) =
        (1 / (2 * α + 1)) * t ^ (2 * α + 1) by ring] :
        caccAuxProfile α t ≤ (1 / (2 * α + 1)) * t ^ (2 * α + 1)).trans
      ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)))
private lemma pointwise_caccCrossBound {f₁ f₂ : ℝ → ℝ} {u η : TauCeti.CoordinateSpace 2 → ℝ}
    {l : ℕ} {α : ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hpos₁ : ∀ t, 0 < deriv (deriv f₁) t) (hpos₂ : ∀ t, 0 < deriv (deriv f₂) t)
    (hl : 1 ≤ l) (hα : -1 / 2 < α) (i : Fin 2) (hη_nn : ∀ x, 0 ≤ η x)
    (x : TauCeti.CoordinateSpace 2) :
    |2 * (l : ℝ) * η x ^ (2 * l - 1) * caccAuxProfile α (Curvilinear.partialDeriv i u x) *
        iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
          ![∇ (Curvilinear.partialDeriv i u) x, ∇ η x]| ≤
      (2 * (l : ℝ) * max 1 (1 / (2 * α + 1))) *
        (Real.sqrt (caccTerm f₁ f₂ u η (∇ (Curvilinear.partialDeriv i u)) (2 * l) i α x) *
          Real.sqrt (caccTerm f₁ f₂ u η (∇ η) (2 * l - 2) i (α + 1) x)) := by
  let p := Curvilinear.partialDeriv i u; let w := directionalEnergyWeight i u x
  let hp_v := iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ p x, ∇ p x]
  let hη_v := iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ η x, ∇ η x]
  have hp_nn := iteratedFDeriv_two_splittingDensity_self_nonneg hf₁ hf₂ hpos₁ hpos₂ (∇ u x) (∇ p x)
  have hη_v_nn := iteratedFDeriv_two_splittingDensity_self_nonneg hf₁ hf₂ hpos₁ hpos₂
    (∇ u x) (∇ η x)
  have hw_pos := directionalEnergyWeight_pos i u x
  have hcs := abs_iteratedFDeriv_two_splittingDensity_le_sqrt hf₁ hf₂ hpos₁ hpos₂
    (∇ u x) (∇ p x) (∇ η x)
  have hprof := abs_caccAuxProfile_le hα (p x)
  rw [show 1 + p x ^ 2 = w by dsimp only [w]; rw [directionalEnergyWeight_apply, sq_abs]] at hprof
  have hAB : η x ^ (2 * l - 1) * w ^ (α + 1 / 2) * (Real.sqrt hp_v * Real.sqrt hη_v) =
      Real.sqrt (caccTerm f₁ f₂ u η (∇ p) (2 * l) i α x) *
        Real.sqrt (caccTerm f₁ f₂ u η (∇ η) (2 * l - 2) i (α + 1) x) := by
    rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (pow_nonneg (hη_nn x) _)
        (Real.rpow_nonneg hw_pos.le _)) (by positivity)),
      ← Real.sqrt_mul (nonneg_caccTerm u (∇ p) hf₁ hf₂ hpos₁ hpos₂ hη_nn (2 * l) i α x)]
    congr 1
    have hpow_η : (η x ^ (2 * l - 1)) ^ 2 = η x ^ (2 * l) * η x ^ (2 * l - 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hpow_w : (w ^ (α + 1 / 2)) ^ 2 = w ^ α * w ^ (α + 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hw_pos.le, ← Real.rpow_add hw_pos]
      congr 1; push_cast; ring
    rw [mul_pow, mul_pow, mul_pow, hpow_η, hpow_w, Real.sq_sqrt hp_nn, Real.sq_sqrt hη_v_nn]
    dsimp only [caccTerm, hp_v, hη_v, w]; ring
  rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (hη_nn x) _))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hprof (mul_nonneg (by positivity) (pow_nonneg
    (hη_nn x) _))) hcs (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg
    (hη_nn x) _)) (mul_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
    (Real.rpow_nonneg hw_pos.le _)))).trans_eq (by rw [← hAB]; ring)
/-- Negative-exponent Caccioppoli Cauchy–Schwarz inequality on `Ω ∩ Function.support (∇ η)` for
`C²` solutions of the splitting Euler–Lagrange equation. -/
theorem caccioppoli_cauchy_schwarz_support_grad {Ω : Set (TauCeti.CoordinateSpace 2)}
    {f₁ f₂ : ℝ → ℝ} {u η : TauCeti.CoordinateSpace 2 → ℝ} {l : ℕ} {α : ℝ} (hΩ : IsOpen Ω)
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hpos₁ : ∀ t, 0 < deriv (deriv f₁) t)
    (hpos₂ : ∀ t, 0 < deriv (deriv f₂) t) (hu : ContDiff ℝ 2 u)
    (hsol : IsEulerLagrangeSolOn Ω (splittingDensity f₁ f₂) u) (hl : 1 ≤ l) (hα : -1 / 2 < α)
    (i : Fin 2) (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η) (hη_sub : tsupport η ⊆ Ω)
    (hη_Icc : ∀ x, 0 ≤ η x ∧ η x ≤ 1) :
    ∫ x in Ω, iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
        ![∇ (Curvilinear.partialDeriv i u) x, ∇ (Curvilinear.partialDeriv i u) x] *
        η x ^ (2 * l) * directionalEnergyWeight i u x ^ α ≤
      (2 * (l : ℝ) * max 1 (1 / (2 * α + 1))) *
        Real.sqrt (∫ x in Ω ∩ Function.support (∇ η),
          iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
            ![∇ (Curvilinear.partialDeriv i u) x, ∇ (Curvilinear.partialDeriv i u) x] *
            η x ^ (2 * l) * directionalEnergyWeight i u x ^ α) *
        Real.sqrt (∫ x in Ω ∩ Function.support (∇ η),
          iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ η x, ∇ η x] *
            η x ^ (2 * l - 2) * directionalEnergyWeight i u x ^ (α + 1)) := by
  let p := Curvilinear.partialDeriv i u; have hp_cd := contDiff_one_partialDeriv hu i
  let φ : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦ η x ^ (2 * l) * caccAuxProfile α (p x)
  have h2l_ne : 2 * l ≠ 0 := by omega
  have hφ_cd : ContDiff ℝ 1 φ :=
    ((hη.of_le (by simp)).pow (2 * l)).mul ((contDiff_one_caccAuxProfile α).comp hp_cd)
  have hφ_supp : Function.support φ ⊆ Function.support η :=
    fun x hx hη0 ↦ hx (by simp [φ, zero_pow h2l_ne, hη0])
  have hgrad_φ : ∀ x, ∇ φ x = (η x ^ (2 * l) * directionalEnergyWeight i u x ^ α) • ∇ p x +
      (2 * (l : ℝ) * η x ^ (2 * l - 1) * caccAuxProfile α (p x)) • ∇ η x := fun x ↦ by
    have hd_pow : HasGradientAt (fun y ↦ η y ^ (2 * l))
        ((((2 * l : ℕ) : ℝ) * η x ^ (2 * l - 1)) • ∇ η x) x :=
      HasDerivAt.comp_hasGradientAt (hasDerivAt_pow (2 * l) (η x))
        (hη.differentiable (by simp) x).hasGradientAt
    have hd_prof : HasGradientAt (fun y ↦ caccAuxProfile α (p y))
        (directionalEnergyWeight i u x ^ α • ∇ p x) x := by
      rw [show directionalEnergyWeight i u x = 1 + p x ^ 2 by
        rw [directionalEnergyWeight_apply, sq_abs]]
      exact HasDerivAt.comp_hasGradientAt (hasDerivAt_caccAuxProfile α (p x))
        (hp_cd.differentiable one_ne_zero x).hasGradientAt
    have hd_mul := (hasGradientAt_iff_hasFDerivAt.mp hd_pow).mul
      (hasGradientAt_iff_hasFDerivAt.mp hd_prof)
    apply (toDual ℝ (TauCeti.CoordinateSpace 2)).injective; rw [toDual_gradient]
    change fderiv ℝ ((fun y ↦ η y ^ (2 * l)) * fun y ↦ caccAuxProfile α (p y)) x = _
    rw [hd_mul.fderiv, map_add, map_smul, map_smul]; ext v; simp [p]; ring
  have hweak := integral_iteratedFDeriv_two_splittingDensity_grad_partialDeriv_eq_zero hΩ hf₁ hf₂
    hu hsol i hφ_cd (hη_cpt.mono hφ_supp) ((closure_mono hφ_supp).trans hη_sub)
  let I₁ := caccTerm f₁ f₂ u η (∇ p) (2 * l) i α
  let J₂ := caccTerm f₁ f₂ u η (∇ η) (2 * l - 2) i (α + 1)
  let I₂ : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦ 2 * (l : ℝ) * η x ^ (2 * l - 1) *
    caccAuxProfile α (p x) * iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ p x, ∇ η x]
  have hsplit : ∀ x, iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ p x, ∇ φ x] =
      I₁ x + I₂ x := fun x ↦ by
    rw [hgrad_φ x, iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]; dsimp only [I₁, I₂, caccTerm]
    rw [iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂,
      iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]
    change deriv (deriv f₁) ((∇ u x) 0) * ((∇ p x) 0 * ((η x ^ (2 * l) *
        directionalEnergyWeight i u x ^ α) * (∇ p x) 0 + (2 * (l : ℝ) * η x ^ (2 * l - 1) *
        caccAuxProfile α (p x)) * (∇ η x) 0)) + deriv (deriv f₂) ((∇ u x) 1) * ((∇ p x) 1 *
        ((η x ^ (2 * l) * directionalEnergyWeight i u x ^ α) * (∇ p x) 1 + (2 * (l : ℝ) *
        η x ^ (2 * l - 1) * caccAuxProfile α (p x)) * (∇ η x) 1)) = _; ring
  have hI₁_int : Integrable I₁ volume := integrable_caccDiag hf₁ hf₂ hu hη hη_cpt h2l_ne i α
  have hI₂_int : Integrable I₂ volume := ((((continuous_const.mul (hη.continuous.pow
      (2 * l - 1))).mul ((contDiff_one_caccAuxProfile α).continuous.comp hp_cd.continuous)).mul
    (continuous_hessian_splittingDensity hf₁ hf₂ hu (hp_cd.continuous_gradient one_ne_zero)
      (hη.continuous_gradient (by simp))))).integrable_of_hasCompactSupport
    (hη_cpt.gradient.mono fun x hx h0 ↦ hx <| by
      change I₂ x = 0; dsimp only [I₂]
      rw [h0, iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]; simp)
  rw [show (fun x ↦ iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
      ![∇ (Curvilinear.partialDeriv i u) x, ∇ φ x]) = fun x ↦ I₁ x + I₂ x from funext hsplit,
    integral_add hI₁_int hI₂_int] at hweak
  let S := Ω ∩ Function.support (∇ η); let K := 2 * (l : ℝ) * max 1 (1 / (2 * α + 1))
  have hstep1 : ∫ x in Ω, I₁ x ≤ ∫ x in S, |I₂ x| := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [I₁, caccTerm,
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hη_sub hm)), zero_pow h2l_ne],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        by_cases hg0 : ∇ η x = 0
        · simp [I₂, hg0, iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]
        · exact absurd (TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx ⟨hη_sub hm, hg0⟩) hg0,
      show ∫ x, I₁ x = ∫ x, -I₂ x by rw [integral_neg]; linarith]
    exact integral_mono hI₂_int.neg hI₂_int.abs fun x ↦ neg_le_abs (I₂ x)
  let A := fun x ↦ Real.sqrt (I₁ x); let B := fun x ↦ Real.sqrt (J₂ x)
  have hI₁_cont := continuous_caccTerm hf₁ hf₂ hu (hp_cd.continuous_gradient one_ne_zero)
    hη.continuous (2 * l) i α
  have hJ₂_cont := continuous_caccTerm hf₁ hf₂ hu (hη.continuous_gradient (by simp))
    hη.continuous (2 * l - 2) i (α + 1)
  have hA_cpt : HasCompactSupport A := hη_cpt.mono fun x hx h0 ↦ hx <| by
    change Real.sqrt (I₁ x) = 0; dsimp only [I₁, caccTerm]; rw [h0, zero_pow h2l_ne]; simp
  have hB_cpt : HasCompactSupport B := hη_cpt.gradient.mono fun x hx h0 ↦ hx <| by
    change Real.sqrt (J₂ x) = 0; dsimp only [J₂, caccTerm]
    rw [h0, iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]; simp
  have hAB_int : IntegrableOn (fun x ↦ A x * B x) S volume :=
    ((hI₁_cont.sqrt.mul hJ₂_cont.sqrt).integrable_of_hasCompactSupport
      hA_cpt.mul_right).integrableOn
  have hstep2 : ∫ x in S, |I₂ x| ≤ K * ∫ x in S, A x * B x := by
    rw [← integral_const_mul]; exact integral_mono hI₂_int.abs.integrableOn (hAB_int.const_mul K)
      (pointwise_caccCrossBound hf₁ hf₂ hpos₁ hpos₂ hl hα i fun x ↦ (hη_Icc x).1)
  have hstep3 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict S) (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (hI₁_cont.sqrt.memLp_of_hasCompactSupport hA_cpt)
    (hJ₂_cont.sqrt.memLp_of_hasCompactSupport hB_cpt)
  rw [show (fun x ↦ A x ^ (2 : ℝ)) = I₁ from funext fun x ↦ (Real.rpow_two _).trans (Real.sq_sqrt
      (nonneg_caccTerm u (∇ p) hf₁ hf₂ hpos₁ hpos₂ (fun y ↦ (hη_Icc y).1) (2 * l) i α x)),
    show (fun x ↦ B x ^ (2 : ℝ)) = J₂ from funext fun x ↦ (Real.rpow_two _).trans (Real.sq_sqrt
      (nonneg_caccTerm u (∇ η) hf₁ hf₂ hpos₁ hpos₂ (fun y ↦ (hη_Icc y).1) (2 * l - 2) i
        (α + 1) x)), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hstep3
  have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
  exact hstep1.trans <| hstep2.trans <| (mul_le_mul_of_nonneg_left hstep3 hK_nn).trans_eq (by ring)
/-- Negative-exponent Caccioppoli inequality on an open set `Ω ⊆ ℝ²` for `C²` solutions `u` of the
splitting Euler–Lagrange equation with explicit constant `caccioppoliConst l α`. -/
theorem caccioppoli_ineq {Ω : Set (TauCeti.CoordinateSpace 2)} {f₁ f₂ : ℝ → ℝ}
    {u η : TauCeti.CoordinateSpace 2 → ℝ} {l : ℕ} {α : ℝ} (hΩ : IsOpen Ω)
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hpos₁ : ∀ t, 0 < deriv (deriv f₁) t)
    (hpos₂ : ∀ t, 0 < deriv (deriv f₂) t) (hu : ContDiff ℝ 2 u)
    (hsol : IsEulerLagrangeSolOn Ω (splittingDensity f₁ f₂) u) (hl : 1 ≤ l) (hα : -1 / 2 < α)
    (i : Fin 2) (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η) (hη_sub : tsupport η ⊆ Ω)
    (hη_Icc : ∀ x, 0 ≤ η x ∧ η x ≤ 1) :
    ∫ x in Ω, iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
        ![∇ (Curvilinear.partialDeriv i u) x, ∇ (Curvilinear.partialDeriv i u) x] *
        η x ^ (2 * l) * directionalEnergyWeight i u x ^ α ≤
      caccioppoliConst l α *
        ∫ x in Ω, iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ η x, ∇ η x] *
          η x ^ (2 * l - 2) * directionalEnergyWeight i u x ^ (α + 1) := by
  have hcs := caccioppoli_cauchy_schwarz_support_grad hΩ hf₁ hf₂ hpos₁ hpos₂ hu hsol hl hα i
    hη hη_cpt hη_sub hη_Icc
  let p := Curvilinear.partialDeriv i u; let I₁ := caccTerm f₁ f₂ u η (∇ p) (2 * l) i α
  let J₂ := caccTerm f₁ f₂ u η (∇ η) (2 * l - 2) i (α + 1)
  have hI₁_nn := nonneg_caccTerm u (∇ p) hf₁ hf₂ hpos₁ hpos₂ (fun x ↦ (hη_Icc x).1) (2 * l) i α
  have hJ₂_nn := nonneg_caccTerm u (∇ η) hf₁ hf₂ hpos₁ hpos₂ (fun x ↦ (hη_Icc x).1)
    (2 * l - 2) i (α + 1)
  have hmono₁ := setIntegral_mono_set (integrable_caccDiag hf₁ hf₂ hu hη hη_cpt (by omega)
    i α).integrableOn (Eventually.of_forall hI₁_nn)
    (Eventually.of_forall (Set.inter_subset_left : Ω ∩ Function.support (∇ η) ⊆ Ω))
  have hmono₂ := setIntegral_mono_set (integrable_caccGrad hf₁ hf₂ hu hη hη_cpt (2 * l - 2)
    i (α + 1)).integrableOn (Eventually.of_forall hJ₂_nn)
    (Eventually.of_forall (Set.inter_subset_left : Ω ∩ Function.support (∇ η) ⊆ Ω))
  let L := ∫ x in Ω, I₁ x; let R := ∫ x in Ω, J₂ x; let K := 2 * (l : ℝ) * max 1 (1 / (2 * α + 1))
  have hL_nn : 0 ≤ L := setIntegral_nonneg hΩ.measurableSet fun x _ ↦ hI₁_nn x
  have hR_nn : 0 ≤ R := setIntegral_nonneg hΩ.measurableSet fun x _ ↦ hJ₂_nn x
  have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
  have hle : L ≤ K * Real.sqrt L * Real.sqrt R :=
    hcs.trans <| mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono₁) hK_nn)
      (Real.sqrt_le_sqrt hmono₂) (Real.sqrt_nonneg _) (mul_nonneg hK_nn (Real.sqrt_nonneg _))
  rw [show caccioppoliConst l α = K ^ 2 by dsimp only [K]; rw [caccioppoliConst_def]; ring]
  nlinarith [sq_nonneg (Real.sqrt L - K * Real.sqrt R), Real.sq_sqrt hL_nn, Real.sq_sqrt hR_nn]

/-- Negative-exponent Caccioppoli inequality on an open domain `Ω ⊆ ℝ²` for entire `C²` solutions
under power-decaying strictly positive second derivatives `0 < fᵢ''(t) ≤ Cᵢ (1 + t²)^(-μᵢ / 2)`
with `Cᵢ > 0` and `μᵢ > 1`. -/
theorem caccioppoli_ineq_entire {Ω : Set (TauCeti.CoordinateSpace 2)} {f₁ f₂ : ℝ → ℝ}
    {u η : TauCeti.CoordinateSpace 2 → ℝ} {l : ℕ} {α : ℝ} (hΩ : IsOpen Ω)
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hdecay₁ : ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ μ₁ : ℝ, 1 < μ₁ ∧
      ∀ t, 0 < deriv (deriv f₁) t ∧ deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ μ₂ : ℝ, 1 < μ₂ ∧
      ∀ t, 0 < deriv (deriv f₂) t ∧ deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2))
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u) (hl : 1 ≤ l)
    (hα : -1 / 2 < α) (i : Fin 2) (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω) (hη_Icc : ∀ x, 0 ≤ η x ∧ η x ≤ 1) :
    ∫ x in Ω, iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
        ![∇ (Curvilinear.partialDeriv i u) x, ∇ (Curvilinear.partialDeriv i u) x] *
        η x ^ (2 * l) * directionalEnergyWeight i u x ^ α ≤
      caccioppoliConst l α *
        ∫ x in Ω, iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ η x, ∇ η x] *
          η x ^ (2 * l - 2) * directionalEnergyWeight i u x ^ (α + 1) := by
  obtain ⟨_, _, _, _, hd₁⟩ := hdecay₁; obtain ⟨_, _, _, _, hd₂⟩ := hdecay₂
  exact caccioppoli_ineq hΩ hf₁ hf₂ (fun t ↦ (hd₁ t).1) (fun t ↦ (hd₂ t).1) hu
    (by rw [isEulerLagrangeSolOn_def]; rw [isEulerLagrangeSol_def] at hsol; exact fun x _ ↦ hsol x)
    hl hα i hη hη_cpt hη_sub hη_Icc
/-! ### Part 4: Counterexample to the Unscaled Caccioppoli Inequality -/
/-- Genuine-carrier counterexample showing that without a positive constant `c(l, α)` on the
right-hand side, the Caccioppoli inequality fails on `Ω = B₃(0)` for `f₁ = f₂ = oneDimAreaDensity`,
`u(x₀, x₁) = x₀ x₁`, `α = 0`, `i = 0`, a radial `C_c^∞(Ω)` bump `η`, and large `l ≥ 1`. -/
theorem exists_counterexample_unscaled_caccioppoli :
    let Ω : Set (TauCeti.CoordinateSpace 2) := Metric.ball 0 3
    let u : TauCeti.CoordinateSpace 2 → ℝ := bilinearSolution 1 0 0 0
    IsOpen Ω ∧ IsConnected Ω ∧ Ω.Nonempty ∧ ContDiff ℝ 2 oneDimAreaDensity ∧
    (∀ t, 0 < deriv (deriv oneDimAreaDensity) t ∧
      deriv (deriv oneDimAreaDensity) t ≤ 1 * (1 + t ^ 2) ^ (-(3 : ℝ) / 2)) ∧
    ContDiff ℝ ∞ u ∧ IsEulerLagrangeSol (splittingDensity oneDimAreaDensity oneDimAreaDensity) u ∧
    ∃ l : ℕ, 1 ≤ l ∧ ∃ η : TauCeti.CoordinateSpace 2 → ℝ,
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      ∫ x in Ω, iteratedFDeriv ℝ 2 (splittingDensity oneDimAreaDensity oneDimAreaDensity)
          (∇ u x) ![∇ η x, ∇ η x] * η x ^ (2 * l - 2) *
          directionalEnergyWeight 0 u x ^ ((0 : ℝ) + 1) <
        ∫ x in Ω, iteratedFDeriv ℝ 2 (splittingDensity oneDimAreaDensity oneDimAreaDensity)
          (∇ u x) ![∇ (Curvilinear.partialDeriv 0 u) x, ∇ (Curvilinear.partialDeriv 0 u) x] *
          η x ^ (2 * l) * directionalEnergyWeight 0 u x ^ (0 : ℝ) := by
  dsimp only
  let Ω : Set (TauCeti.CoordinateSpace 2) := Metric.ball 0 3
  let u : TauCeti.CoordinateSpace 2 → ℝ := bilinearSolution 1 0 0 0
  have hΩ_ne : Ω.Nonempty := Metric.nonempty_ball.mpr (by norm_num)
  refine ⟨Metric.isOpen_ball, (convex_ball 0 3).isConnected hΩ_ne, hΩ_ne,
    contDiff_oneDimAreaDensity, fun t ↦ ⟨deriv_deriv_oneDimAreaDensity_pos t,
      deriv_deriv_oneDimAreaDensity_le t⟩, contDiff_bilinearSolution 1 0 0 0,
    isEulerLagrangeSol_bilinearSolution contDiff_oneDimAreaDensity contDiff_oneDimAreaDensity
      1 0 0 0, ?_⟩
  let b : ContDiffBump (0 : TauCeti.CoordinateSpace 2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let η : TauCeti.CoordinateSpace 2 → ℝ := ⇑b
  have hη_cd : ContDiff ℝ ∞ η := b.contDiff (n := ⊤)
  have hη_cpt : HasCompactSupport η := b.hasCompactSupport
  have hη_sub : tsupport η ⊆ Ω := b.tsupport_eq.trans_subset
    (Metric.closedBall_subset_ball (by norm_num))
  have hη_Icc : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x ↦ ⟨b.nonneg, b.le_one⟩
  have hp0_eq : Curvilinear.partialDeriv 0 u = fun x ↦ x 1 :=
    funext fun x ↦ by simpa [u] using partialDeriv_bilinearSolution_zero 1 0 0 0 x
  let g₀ : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦ (1 + (x 0) ^ 2) ^ (-(3 : ℝ) / 2)
  have hhess_u : ∀ x, iteratedFDeriv ℝ 2 (splittingDensity oneDimAreaDensity oneDimAreaDensity)
      (∇ u x) ![∇ (Curvilinear.partialDeriv 0 u) x, ∇ (Curvilinear.partialDeriv 0 u) x] = g₀ x :=
    fun x ↦ by
      have hg0 : (∇ (Curvilinear.partialDeriv 0 u) x) 0 = 0 ∧
          (∇ (Curvilinear.partialDeriv 0 u) x) 1 = 1 := by
        rw [hp0_eq, gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv,
          Curvilinear.partialDeriv_coord, Curvilinear.partialDeriv_coord]; simp
      rw [iteratedFDeriv_two_splittingDensity_apply contDiff_oneDimAreaDensity
        contDiff_oneDimAreaDensity, hg0.1, hg0.2, mul_zero, mul_zero, zero_add, mul_one, mul_one,
        gradient_apply_eq_partialDeriv u x 1, partialDeriv_bilinearSolution_one, one_mul, add_zero,
        deriv_deriv_oneDimAreaDensity]
  have hg₀_cont : Continuous g₀ :=
    (continuous_weightPow (-(3 : ℝ) / 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have hg₀_pos : ∀ x, 0 < g₀ x := fun _ ↦ Real.rpow_pos_of_pos (by positivity) _
  have hI₀_pos : 0 < ∫ x in Metric.ball (0 : TauCeti.CoordinateSpace 2) 1, g₀ x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ (hg₀_pos x).le)
      ((hg₀_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        Metric.ball_subset_closedBall),
      show Function.support g₀ = Set.univ from Set.eq_univ_of_forall fun x ↦ (hg₀_pos x).ne',
      Set.univ_inter]
    exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  let G := caccTerm oneDimAreaDensity oneDimAreaDensity u η (∇ η) 0 0 ((0 : ℝ) + 1)
  have hG_nn := nonneg_caccTerm u (∇ η) contDiff_oneDimAreaDensity contDiff_oneDimAreaDensity
    deriv_deriv_oneDimAreaDensity_pos deriv_deriv_oneDimAreaDensity_pos (fun y ↦ (hη_Icc y).1)
    0 0 ((0 : ℝ) + 1)
  have hG_cont := continuous_caccTerm contDiff_oneDimAreaDensity contDiff_oneDimAreaDensity
    (contDiff_bilinearSolution 1 0 0 0) (hη_cd.continuous_gradient (by simp)) hη_cd.continuous
    0 0 ((0 : ℝ) + 1)
  have hG_int := (integrable_caccGrad contDiff_oneDimAreaDensity contDiff_oneDimAreaDensity
    (contDiff_bilinearSolution 1 0 0 0) hη_cd hη_cpt 0 0 ((0 : ℝ) + 1)).integrableOn (s := Ω)
  let F : ℕ → TauCeti.CoordinateSpace 2 → ℝ := fun n x ↦ G x * η x ^ (2 * n)
  have hF_lim : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ F n x) atTop (𝓝 (0 : ℝ)) :=
    Eventually.of_forall fun x ↦ by
      rcases eq_or_lt_of_le (hη_Icc x).2 with h1 | hlt
      · have hg0 : ∇ η x = 0 := TauCeti.gradient_eq_zero_iff.mpr <| ((show IsMaxOn η Set.univ x
            from fun y _ ↦ show η y ≤ η x by rw [h1]; exact (hη_Icc y).2).isLocalMax
            univ_mem).fderiv_eq_zero
        simp [F, G, caccTerm, hg0, iteratedFDeriv_two_splittingDensity_apply
          contDiff_oneDimAreaDensity contDiff_oneDimAreaDensity]
      · simpa [F, mul_zero] using tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one
          (hη_Icc x).1 hlt).comp (tendsto_id.nsmul_atTop (by positivity : 0 < 2)))
  have hdct := tendsto_integral_of_dominated_convergence (F := F) G
    (fun n ↦ (hG_cont.mul (hη_cd.continuous.pow (2 * n))).aestronglyMeasurable) hG_int
    (fun n ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG_nn x) (pow_nonneg (hη_Icc x).1 _))]
      exact mul_le_of_le_one_right (hG_nn x) (pow_le_one₀ (hη_Icc x).1 (hη_Icc x).2)) hF_lim
  rw [integral_zero] at hdct; obtain ⟨n, hn⟩ := (hdct.eventually (gt_mem_nhds hI₀_pos)).exists
  refine ⟨n + 1, by omega, η, hη_cd, hη_cpt, hη_sub, hη_Icc, ?_⟩
  have hrhs_eq : ∫ x in Ω, iteratedFDeriv ℝ 2 (splittingDensity oneDimAreaDensity oneDimAreaDensity)
      (∇ u x) ![∇ η x, ∇ η x] * η x ^ (2 * (n + 1) - 2) *
      directionalEnergyWeight 0 u x ^ ((0 : ℝ) + 1) = ∫ x in Ω, F n x :=
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by
      rw [show 2 * (n + 1) - 2 = 2 * n by omega]; dsimp only [F, G, caccTerm]; ring
  let H : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦ g₀ x * η x ^ (2 * (n + 1))
  have hlhs_ge : ∫ x in Metric.ball (0 : TauCeti.CoordinateSpace 2) 1, g₀ x ≤
      ∫ x in Ω, iteratedFDeriv ℝ 2 (splittingDensity oneDimAreaDensity oneDimAreaDensity)
        (∇ u x) ![∇ (Curvilinear.partialDeriv 0 u) x, ∇ (Curvilinear.partialDeriv 0 u) x] *
        η x ^ (2 * (n + 1)) * directionalEnergyWeight 0 u x ^ (0 : ℝ) := by
    simp_rw [hhess_u, Real.rpow_zero, mul_one]
    rw [show ∫ x in Metric.ball (0 : TauCeti.CoordinateSpace 2) 1, g₀ x =
        ∫ x in Metric.ball (0 : TauCeti.CoordinateSpace 2) 1, H x from
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ by
        have hη1 : η x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
        dsimp only [H]; rw [hη1, one_pow, mul_one]]
    exact setIntegral_mono_set (((hg₀_cont.mul
        (hη_cd.continuous.pow _)).integrable_of_hasCompactSupport <| hη_cpt.mono fun x hx h0 ↦
        hx <| by change H x = 0; dsimp only [H]; rw [h0, zero_pow (by omega : 2 * (n + 1) ≠ 0),
          mul_zero]).integrableOn)
      (Eventually.of_forall fun x ↦ mul_nonneg (hg₀_pos x).le (pow_nonneg (hη_Icc x).1 _))
      (Eventually.of_forall (Metric.ball_subset_ball (by norm_num)))
  exact hrhs_eq ▸ hn.trans_le hlhs_ge
/-! ### Part 5: Affine Rigidity and Homothetic Radial Smooth Cutoffs -/
private lemma eq_const_of_gradient_eq_zero {g : TauCeti.CoordinateSpace 2 → ℝ}
    (hg : Differentiable ℝ g) (hgrad : ∀ x, ∇ g x = 0) (x : TauCeti.CoordinateSpace 2) :
    g x = g 0 :=
  convex_univ.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) hg.differentiableOn
    (fun y _ ↦ by rw [fderivWithin_univ]; exact TauCeti.gradient_eq_zero_iff.mp (hgrad y))
    trivial trivial
/-- An entire `C²` solution `u` of `div(D(splittingDensity f₁ f₂)(∇ u)) = 0` with `f₁'' > 0`,
`f₂'' > 0`, and `∇ (∂ᵢ u) ≡ 0` for some coordinate direction `i : Fin 2` is affine. -/
theorem isAffineFun_of_gradient_partialDeriv_eq_zero {f₁ f₂ : ℝ → ℝ}
    {u : TauCeti.CoordinateSpace 2 → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hpos₁ : ∀ t, 0 < deriv (deriv f₁) t) (hpos₂ : ∀ t, 0 < deriv (deriv f₂) t)
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u)
    (i : Fin 2) (hgrad : ∀ x : TauCeti.CoordinateSpace 2, ∇ (Curvilinear.partialDeriv i u) x = 0) :
    IsAffineFun u := by
  have hp_diff : ∀ j : Fin 2, Differentiable ℝ (Curvilinear.partialDeriv j u) :=
    fun j x ↦ Curvilinear.differentiableAt_partialDeriv (hu.contDiffAt (x := x)) j
  have hel := (isEulerLagrangeSol_splittingDensity_iff hf₁ hf₂ hu).mp hsol
  have hg_all : ∀ k : Fin 2, ∀ x, ∇ (Curvilinear.partialDeriv k u) x = 0 := fun k x ↦ by
    by_cases hki : k = i
    · exact hki ▸ hgrad x
    · ext j; rw [gradient_apply_eq_partialDeriv]
      by_cases hji : j = i
      · rw [hji, Curvilinear.partialDeriv_comm (hu.contDiffAt (x := x)) i k,
          ← gradient_apply_eq_partialDeriv, hgrad x]; simp
      · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
        all_goals try contradiction
        · have hx := hel x
          rw [show Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 u) x = 0 by
            rw [← gradient_apply_eq_partialDeriv, hgrad x]; simp, mul_zero, zero_add] at hx
          simpa using (mul_eq_zero.mp hx).resolve_left (hpos₂ _).ne'
        · have hx := hel x
          rw [show Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 u) x = 0 by
            rw [← gradient_apply_eq_partialDeriv, hgrad x]; simp, mul_zero, add_zero] at hx
          simpa using (mul_eq_zero.mp hx).resolve_left (hpos₁ _).ne'
  let a := Curvilinear.partialDeriv 0 u 0; let b := Curvilinear.partialDeriv 1 u 0
  let v : TauCeti.CoordinateSpace 2 → ℝ := bilinearSolution 0 a b (u 0)
  have hdiff_sub : Differentiable ℝ (fun x ↦ u x - v x) := (hu.differentiable (by norm_num)).sub
    ((contDiff_bilinearSolution 0 a b (u 0)).differentiable one_ne_zero)
  have hgrad_sub : ∀ x, ∇ (fun y ↦ u y - v y) x = 0 := fun x ↦ by
    ext j; rw [gradient_apply_eq_partialDeriv, Curvilinear.partialDeriv_sub
      (hu.differentiable (by norm_num) x)
      ((contDiff_bilinearSolution 0 a b (u 0)).differentiable one_ne_zero x) j]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [eq_const_of_gradient_eq_zero (hp_diff 0) (hg_all 0) x, partialDeriv_bilinearSolution_zero]
      dsimp only [a]; simp
    · rw [eq_const_of_gradient_eq_zero (hp_diff 1) (hg_all 1) x, partialDeriv_bilinearSolution_one]
      dsimp only [b]; simp
  rw [isAffineFun_iff_exists_coords]; refine ⟨a, b, u 0, fun x ↦ ?_⟩
  have heq := eq_const_of_gradient_eq_zero hdiff_sub hgrad_sub x
  simp only [v, bilinearSolution_apply, zero_mul, zero_add, PiLp.zero_apply, mul_zero] at heq
  linarith

/-- If an entire `C²` solution `u` of the splitting Euler–Lagrange equation with `f₁'' > 0` and
`f₂'' > 0` has nonpositive weighted Hessian energy on every centered ball `Bᵣ(0)`, then `u` is
affine. -/
theorem isAffineFun_of_setIntegral_ball_hessian_nonpos {f₁ f₂ : ℝ → ℝ}
    {u : TauCeti.CoordinateSpace 2 → ℝ} {α : ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hpos₁ : ∀ t, 0 < deriv (deriv f₁) t) (hpos₂ : ∀ t, 0 < deriv (deriv f₂) t)
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u) (i : Fin 2)
    (hball : ∀ r > 0, ∫ x in Metric.ball 0 r,
      iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
        ![∇ (Curvilinear.partialDeriv i u) x, ∇ (Curvilinear.partialDeriv i u) x] *
        directionalEnergyWeight i u x ^ α ≤ 0) : IsAffineFun u := by
  refine isAffineFun_of_gradient_partialDeriv_eq_zero hf₁ hf₂ hpos₁ hpos₂ hu hsol i fun x₀ ↦ ?_
  by_contra hne; let p := Curvilinear.partialDeriv i u; let r := ‖x₀‖ + 1
  let F : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
    iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ p x, ∇ p x] *
      directionalEnergyWeight i u x ^ α
  have hF_cont : Continuous F := by
    rw [show F = caccTerm f₁ f₂ u (fun _ ↦ 1) (∇ p) 0 i α from
      funext fun _ ↦ by dsimp only [F, caccTerm]; ring]
    exact continuous_caccTerm hf₁ hf₂ hu
      ((contDiff_one_partialDeriv hu i).continuous_gradient one_ne_zero) continuous_const 0 i α
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦ mul_nonneg (iteratedFDeriv_two_splittingDensity_self_nonneg
    hf₁ hf₂ hpos₁ hpos₂ (∇ u x) (∇ p x)) (Real.rpow_nonneg (directionalEnergyWeight_pos i u x).le _)
  have hFx₀_pos : 0 < F x₀ := mul_pos (lt_of_le_of_ne
    (iteratedFDeriv_two_splittingDensity_self_nonneg hf₁ hf₂ hpos₁ hpos₂ (∇ u x₀) (∇ p x₀))
    (fun h0 ↦ hne ((iteratedFDeriv_two_splittingDensity_self_eq_zero_iff hf₁ hf₂ hpos₁ hpos₂
      (∇ u x₀) (∇ p x₀)).mp h0.symm)))
    (Real.rpow_pos_of_pos (directionalEnergyWeight_pos i u x₀) α)
  have hint_pos : 0 < ∫ x in Metric.ball 0 r, F x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hF_nn)
      ((hF_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        Metric.ball_subset_closedBall)]
    exact (hF_cont.isOpen_support.inter Metric.isOpen_ball).measure_pos volume
      ⟨x₀, hFx₀_pos.ne', by rw [Metric.mem_ball, dist_zero_right]; dsimp only [r]; linarith⟩
  linarith [hball r (by dsimp only [r]; positivity)]

private def unitBallBump : ContDiffBump (0 : TauCeti.CoordinateSpace 2) where
  rIn := 1; rOut := 3 / 2; rIn_pos := zero_lt_one; rIn_lt_rOut := by norm_num
/-- Homothetically rescaled smooth radial cutoff on `ℝ²` equal to `1` on `closedBall 0 R` and
compactly supported inside `ball 0 (2 * R)` for `0 < R`. -/
def radialBallCutoff (R : ℝ) (x : TauCeti.CoordinateSpace 2) : ℝ := unitBallBump (R⁻¹ • x)
private lemma bddAbove_range_norm_grad_unitBallBump :
    BddAbove (Set.range fun y : TauCeti.CoordinateSpace 2 ↦ ‖∇ (⇑unitBallBump) y‖) :=
  ((unitBallBump.contDiff (n := ⊤)).continuous_gradient
    (by simp)).norm.bddAbove_range_of_hasCompactSupport unitBallBump.hasCompactSupport.gradient.norm
/-- Universal positive gradient constant for `radialBallCutoff`. -/
def radialBallCutoffGradConst : ℝ :=
  sSup (Set.range fun y : TauCeti.CoordinateSpace 2 ↦ ‖∇ (⇑unitBallBump) y‖) + 1
/-- Strict positivity of `radialBallCutoffGradConst`. -/
theorem radialBallCutoffGradConst_pos : 0 < radialBallCutoffGradConst := by
  rw [radialBallCutoffGradConst]; linarith [le_trans (norm_nonneg (∇ (⇑unitBallBump) 0))
    (le_csSup bddAbove_range_norm_grad_unitBallBump ⟨0, rfl⟩)]
/-- Smoothness (`C^∞`) of `radialBallCutoff R`. -/
theorem contDiff_radialBallCutoff (R : ℝ) : ContDiff ℝ ∞ (radialBallCutoff R) :=
  (unitBallBump.contDiff (n := ⊤)).comp (contDiff_id.const_smul R⁻¹)
private lemma support_radialBallCutoff_subset_closedBall {R : ℝ} (hR : 0 < R) :
    Function.support (radialBallCutoff R) ⊆
      Metric.closedBall (0 : TauCeti.CoordinateSpace 2) ((3 / 2) * R) := by
  intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; by_contra! hgt
  refine hx (unitBallBump.zero_of_le_dist ?_)
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, unitBallBump]
  dsimp; rw [le_inv_mul_iff₀ hR]; linarith
/-- Compact support of `radialBallCutoff R` for `0 < R`. -/
theorem hasCompactSupport_radialBallCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialBallCutoff R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((3 / 2) * R))
    (support_radialBallCutoff_subset_closedBall hR)
/-- For `0 < R`, `tsupport (radialBallCutoff R)` is contained in `Metric.ball 0 (2 * R)`. -/
theorem tsupport_radialBallCutoff_subset_ball {R : ℝ} (hR : 0 < R) :
    tsupport (radialBallCutoff R) ⊆ Metric.ball 0 (2 * R) :=
  (closure_minimal (support_radialBallCutoff_subset_closedBall hR)
    Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by linarith))
/-- Values of `radialBallCutoff R` lie in `[0, 1]`. -/
theorem radialBallCutoff_mem_Icc (R : ℝ) (x : TauCeti.CoordinateSpace 2) :
    0 ≤ radialBallCutoff R x ∧ radialBallCutoff R x ≤ 1 :=
  ⟨unitBallBump.nonneg, unitBallBump.le_one⟩
/-- For `0 < R`, `radialBallCutoff R` equals `1` on `Metric.closedBall 0 R`. -/
theorem radialBallCutoff_eq_one_of_mem_closedBall {R : ℝ} (hR : 0 < R)
    {x : TauCeti.CoordinateSpace 2} (hx : x ∈ Metric.closedBall 0 R) :
    radialBallCutoff R x = 1 := by
  apply unitBallBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  change R⁻¹ * ‖x‖ ≤ 1; rwa [inv_mul_le_iff₀ hR, mul_one]
/-- For `0 < R`, `∇ (radialBallCutoff R)` is supported in `Metric.ball 0 (2 * R) \ Metric.ball 0 R`.
-/
theorem support_gradient_radialBallCutoff_subset_annulus {R : ℝ} (hR : 0 < R) :
    Function.support (∇ (radialBallCutoff R)) ⊆ Metric.ball 0 (2 * R) \ Metric.ball 0 R := by
  intro x hx; rw [Function.mem_support] at hx
  refine ⟨tsupport_radialBallCutoff_subset_ball hR
    (by_contra fun hnot ↦ hx (TauCeti.gradient_of_notMem_tsupport hnot)), fun hx_in ↦ ?_⟩
  have hev : radialBallCutoff R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx_in) fun _ hy ↦
      radialBallCutoff_eq_one_of_mem_closedBall hR (Metric.ball_subset_closedBall hy)
  exact hx (TauCeti.gradient_eq_zero_iff.mpr (by rw [hev.fderiv_eq]; simp))
/-- Uniform `O(1 / R)` gradient norm bound for `radialBallCutoff R` when `0 < R`. -/
theorem norm_gradient_radialBallCutoff_le {R : ℝ} (hR : 0 < R) (x : TauCeti.CoordinateSpace 2) :
    ‖∇ (radialBallCutoff R) x‖ ≤ radialBallCutoffGradConst / R := by
  let L : TauCeti.CoordinateSpace 2 →L[ℝ] TauCeti.CoordinateSpace 2 :=
    R⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace 2)
  have hhd : HasFDerivAt (radialBallCutoff R) ((fderiv ℝ (⇑unitBallBump) (R⁻¹ • x)).comp L) x :=
    ((unitBallBump.contDiff (n := ⊤)).differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
      L.hasFDerivAt
  have hfd_eq : fderiv ℝ (radialBallCutoff R) x = R⁻¹ • fderiv ℝ (⇑unitBallBump) (R⁻¹ • x) := by
    rw [hhd.fderiv]; ext v; simp [L]
  rw [TauCeti.norm_gradient_eq_norm_fderiv, hfd_eq, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hR, ← TauCeti.norm_gradient_eq_norm_fderiv, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR.le)
  rw [radialBallCutoffGradConst]
  linarith [le_csSup bddAbove_range_norm_grad_unitBallBump ⟨R⁻¹ • x, rfl⟩]
end Papers.arxiv_2303_09380
end
