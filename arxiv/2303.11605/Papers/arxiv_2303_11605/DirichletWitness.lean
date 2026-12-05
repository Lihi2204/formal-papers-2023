module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "2-Radical Laplace
   Operators", arXiv:2303.11605, https://arxiv.org/abs/2303.11605. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11605.NonlinearSpectrum
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Explicit Smooth 1D Dirichlet 2-Radical Eigenpairs and Complete Dirichlet Spectrum

Constructs an explicit, globally $C^2$ 1D Dirichlet 2-radical eigenpair on every nondegenerate
interval $[a, b]$ ($a < b$) and proves that the 1D Dirichlet 2-radical spectrum equals $(0,
\infty)$.
Using the odd strictly increasing quadrature
$X(t) = \int_0^t \sqrt{6} / \sqrt{3 - 3 s^2 + s^4}\,ds$ with half-period $R := X(1) > 0$,
inverting $X$ on $(-X(2), X(2))$ yields $T = X^{-1}$ such that $\varphi_0(\xi) := T(\xi)^2 - 1$
solves $\varphi_0'' = \varphi_0^2$ with $\varphi_0(\pm R) = 0$, $\varphi_0(0) = -1$, and
$\varphi_0 < 0$ on $(-R, R)$. Multiplying by a smooth bump cutoff supported in $(-X(2), X(2))$ and
affinely rescaling $[-R, R]$ onto $[a, b]$ produces a globally $C^2$ Dirichlet 2-radical eigenpair
with eigenvalue $\mu = 2 R / (b - a) > 0$. All results use standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2303_11605.dirichletCone1D`,
  `Papers.arxiv_2303_11605.isPositiveCone_dirichletCone1D`
* `Papers.arxiv_2303_11605.dirichletHalfPeriod`,
  `Papers.arxiv_2303_11605.dirichletHalfPeriod_pos`
* `Papers.arxiv_2303_11605.dirichletRadicalWitness`,
  `Papers.arxiv_2303_11605.contDiff_dirichletRadicalWitness`
* `Papers.arxiv_2303_11605.isDirichletRadicalEigenpair1D_dirichletRadicalWitness`
* `Papers.arxiv_2303_11605.dirichletRadicalSpectrum1D_eq_Ioi_zero`
* `Papers.arxiv_2303_11605.isRadicalEigenpairOn_dirichletRadicalWitness_unit`
* `Papers.arxiv_2303_11605.dirichletRadicalWitness_unit_neg`,
  `Papers.arxiv_2303_11605.dirichletRadicalWitness_unit_ne_zero`
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11605

open MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

/-! ### 1. One-Dimensional Dirichlet Boundary-Condition Cone -/

/-- The 1D Dirichlet boundary-condition cone on $[a, b]$: functions vanishing at $a$ and $b$. -/
def dirichletCone1D (a b : ℝ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | f a = 0 ∧ f b = 0}

/-- Membership characterization for `dirichletCone1D`. -/
@[simp]
theorem mem_dirichletCone1D_iff {a b : ℝ} {f : ℝ → ℝ} :
    f ∈ dirichletCone1D a b ↔ f a = 0 ∧ f b = 0 := by rfl

/-- The 1D Dirichlet boundary-condition family is a positive cone. -/
theorem isPositiveCone_dirichletCone1D (a b : ℝ) : IsPositiveCone (dirichletCone1D a b) := by
  rw [isPositiveCone_iff]
  intro c _ f hf
  rw [mem_dirichletCone1D_iff] at hf ⊢
  exact ⟨by simp [hf.1], by simp [hf.2]⟩

/-! ### 2. Weierstrass-Type Parametric Inverse Solving $\varphi'' = \varphi^2$ -/

private def dirichletPoly (s : ℝ) : ℝ := 3 - 3 * s ^ 2 + s ^ 4

private theorem dirichletPoly_pos (s : ℝ) : 0 < dirichletPoly s := by
  have h : dirichletPoly s = (s ^ 2 - 3 / 2) ^ 2 + 3 / 4 := by dsimp [dirichletPoly]; ring
  rw [h]; positivity

private theorem contDiff_dirichletPoly {n : WithTop ℕ∞} : ContDiff ℝ n dirichletPoly :=
  (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_id.pow 4)

private def dirichletIntegrand (s : ℝ) : ℝ := Real.sqrt 6 / Real.sqrt (dirichletPoly s)

private theorem dirichletIntegrand_pos (s : ℝ) : 0 < dirichletIntegrand s :=
  div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (dirichletPoly_pos s))

private theorem continuous_dirichletIntegrand : Continuous dirichletIntegrand :=
  continuous_const.div (contDiff_dirichletPoly (n := 0)).continuous.sqrt
    fun s ↦ ne_of_gt (Real.sqrt_pos.mpr (dirichletPoly_pos s))

private def dirichletParamX (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, dirichletIntegrand s

private theorem hasStrictDerivAt_dirichletParamX (t : ℝ) :
    HasStrictDerivAt dirichletParamX (dirichletIntegrand t) t :=
  intervalIntegral.integral_hasStrictDerivAt_right
    (continuous_dirichletIntegrand.intervalIntegrable 0 t)
    (continuous_dirichletIntegrand.stronglyMeasurableAtFilter volume (𝓝 t))
    continuous_dirichletIntegrand.continuousAt

private theorem strictMono_dirichletParamX : StrictMono dirichletParamX :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasStrictDerivAt_dirichletParamX t).hasDerivAt.deriv]; exact dirichletIntegrand_pos t

private theorem dirichletParamX_neg (t : ℝ) : dirichletParamX (-t) = -dirichletParamX t := by
  dsimp [dirichletParamX]
  have heven (s : ℝ) : dirichletIntegrand (-s) = dirichletIntegrand s := by
    dsimp [dirichletIntegrand, dirichletPoly]; congr 2; ring
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) dirichletIntegrand
  simp only [neg_zero] at h1
  rw [intervalIntegral.integral_symm (-t) 0, ← h1]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ heven s

/-- Half-period $R = \int_0^1 \sqrt{6 / (3 - 3 s^2 + s^4)}\,ds > 0$ of the normalized 1D
Dirichlet 2-radical eigenfunction on $[-R, R]$. -/
def dirichletHalfPeriod : ℝ := dirichletParamX 1

/-- Strict positivity of the half-period `dirichletHalfPeriod`. -/
theorem dirichletHalfPeriod_pos : 0 < dirichletHalfPeriod := by
  have h0 : dirichletParamX 0 = 0 := by simp [dirichletParamX]
  unfold dirichletHalfPeriod; rw [← h0]; exact strictMono_dirichletParamX zero_lt_one

private theorem dirichletHalfPeriod_lt_two : dirichletHalfPeriod < dirichletParamX 2 :=
  strictMono_dirichletParamX (by norm_num)

private def dirichletParamT (ξ : ℝ) : ℝ := Function.invFun dirichletParamX ξ

private theorem dirichletParamT_paramX (t : ℝ) : dirichletParamT (dirichletParamX t) = t :=
  Function.leftInverse_invFun strictMono_dirichletParamX.injective t

private theorem dirichletParamX_paramT_of_mem_Ioo {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (-dirichletParamX 2) (dirichletParamX 2)) :
    dirichletParamX (dirichletParamT ξ) = ξ := by
  have hcont : Continuous dirichletParamX :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasStrictDerivAt_dirichletParamX t).hasDerivAt.continuousAt
  have hmem : ξ ∈ Set.Icc (dirichletParamX (-2)) (dirichletParamX 2) := by
    rw [dirichletParamX_neg]; exact Set.Ioo_subset_Icc_self hξ
  rcases intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2) hcont.continuousOn hmem with
    ⟨t, _, ht⟩
  exact Function.invFun_eq ⟨t, ht⟩

private theorem hasDerivAt_dirichletParamT {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (-dirichletParamX 2) (dirichletParamX 2)) :
    HasDerivAt dirichletParamT
      (Real.sqrt (dirichletPoly (dirichletParamT ξ)) / Real.sqrt 6) ξ := by
  set t₀ : ℝ := dirichletParamT ξ
  have ht₀ : dirichletParamX t₀ = ξ := dirichletParamX_paramT_of_mem_Ioo hξ
  have hf := hasStrictDerivAt_dirichletParamX t₀
  have hf' : dirichletIntegrand t₀ ≠ 0 := ne_of_gt (dirichletIntegrand_pos t₀)
  have hloc := hf.to_localInverse (hf' := hf')
  rw [ht₀] at hloc
  have hev : hf.localInverse dirichletParamX _ t₀ hf' =ᶠ[𝓝 ξ] dirichletParamT := by
    have hri := hf.eventually_right_inverse (hf' := hf')
    rw [ht₀] at hri
    filter_upwards [hri] with y hy
    exact (dirichletParamT_paramX _).symm.trans (congrArg dirichletParamT hy)
  have hinv : (dirichletIntegrand t₀)⁻¹ = Real.sqrt (dirichletPoly t₀) / Real.sqrt 6 := by
    dsimp [dirichletIntegrand]; rw [inv_div]
  rw [hinv] at hloc
  exact (hloc.congr_of_eventuallyEq hev).hasDerivAt

private theorem contDiffOn_two_dirichletParamT :
    ContDiffOn ℝ 2 dirichletParamT (Set.Ioo (-dirichletParamX 2) (dirichletParamX 2)) := by
  let U : Set ℝ := Set.Ioo (-dirichletParamX 2) (dirichletParamX 2)
  let F : ℝ → ℝ := fun s ↦ Real.sqrt (dirichletPoly s) / Real.sqrt 6
  have hF_cd : ContDiff ℝ 1 F :=
    ((contDiff_dirichletPoly (n := 1)).sqrt fun s ↦ ne_of_gt (dirichletPoly_pos s)).div_const _
  have hdiff : DifferentiableOn ℝ dirichletParamT U :=
    fun ξ hξ ↦ (hasDerivAt_dirichletParamT hξ).differentiableAt.differentiableWithinAt
  have hderiv_eq : Set.EqOn (deriv dirichletParamT) (F ∘ dirichletParamT) U :=
    fun ξ hξ ↦ (hasDerivAt_dirichletParamT hξ).deriv
  have hT_c1 : ContDiffOn ℝ 1 dirichletParamT U := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hdiff, by simp,
      (contDiffOn_zero.mpr (hF_cd.continuous.comp_continuousOn hdiff.continuousOn)).congr hderiv_eq⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨hdiff, by simp, (hF_cd.contDiffOn.comp hT_c1 (mapsTo_univ _ _)).congr hderiv_eq⟩

private def dirichletBump : ContDiffBump (0 : ℝ) :=
  ⟨(2 * dirichletHalfPeriod + dirichletParamX 2) / 3,
   (dirichletHalfPeriod + 2 * dirichletParamX 2) / 3,
   by linarith [dirichletHalfPeriod_pos, dirichletHalfPeriod_lt_two],
   by linarith [dirichletHalfPeriod_lt_two]⟩

private def dirichletBaseWitness (ξ : ℝ) : ℝ :=
  dirichletBump ξ * (dirichletParamT ξ ^ 2 - 1)

private theorem contDiff_dirichletBaseWitness : ContDiff ℝ 2 dirichletBaseWitness := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : |ξ| < dirichletParamX 2
  · have hT := contDiffOn_two_dirichletParamT.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hξ))
    exact (dirichletBump.contDiff (n := 2)).contDiffAt.mul ((hT.pow 2).sub contDiffAt_const)
  · push Not at hξ
    have hgt : dirichletBump.rOut < |ξ| := by
      change (dirichletHalfPeriod + 2 * dirichletParamX 2) / 3 < |ξ|
      linarith [dirichletHalfPeriod_lt_two]
    have hev : dirichletBaseWitness =ᶠ[𝓝 ξ] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y hy
      have hz : dirichletBump y = 0 := dirichletBump.zero_of_le_dist <| by
        rw [Real.dist_eq, sub_zero]; exact le_of_lt hy
      simp [dirichletBaseWitness, hz]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private theorem dirichletBaseWitness_eq_on_Ioo {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (-dirichletBump.rIn) dirichletBump.rIn) :
    dirichletBaseWitness ξ = dirichletParamT ξ ^ 2 - 1 := by
  have hmem : ξ ∈ closedBall (0 : ℝ) dirichletBump.rIn := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ⟨hξ.1.le, hξ.2.le⟩
  rw [dirichletBaseWitness, dirichletBump.one_of_mem_closedBall hmem, one_mul]

private theorem rIn_bounds :
    dirichletHalfPeriod < dirichletBump.rIn ∧ dirichletBump.rIn < dirichletParamX 2 := by
  change dirichletHalfPeriod < (2 * dirichletHalfPeriod + dirichletParamX 2) / 3 ∧
    (2 * dirichletHalfPeriod + dirichletParamX 2) / 3 < dirichletParamX 2
  exact ⟨by linarith [dirichletHalfPeriod_lt_two], by linarith [dirichletHalfPeriod_lt_two]⟩

private theorem iteratedDeriv_two_dirichletBaseWitness_on_Ioo {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (-dirichletBump.rIn) dirichletBump.rIn) :
    iteratedDeriv 2 dirichletBaseWitness ξ = dirichletBaseWitness ξ ^ 2 := by
  have hd1 {y : ℝ} (hy : y ∈ Set.Ioo (-dirichletBump.rIn) dirichletBump.rIn) :
      HasDerivAt dirichletBaseWitness
        (2 / Real.sqrt 6 * (dirichletParamT y * Real.sqrt (dirichletPoly (dirichletParamT y))))
        y := by
    have hy2 : y ∈ Set.Ioo (-dirichletParamX 2) (dirichletParamX 2) :=
      ⟨by linarith [hy.1, rIn_bounds.2], by linarith [hy.2, rIn_bounds.2]⟩
    have hsub : HasDerivAt (fun z ↦ dirichletParamT z ^ 2 - 1)
        (2 / Real.sqrt 6 * (dirichletParamT y * Real.sqrt (dirichletPoly (dirichletParamT y))))
        y := by
      convert ((hasDerivAt_dirichletParamT hy2).fun_pow 2).sub_const 1 using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    exact hsub.congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz; exact dirichletBaseWitness_eq_on_Ioo hz
  have hξ2 : ξ ∈ Set.Ioo (-dirichletParamX 2) (dirichletParamX 2) :=
    ⟨by linarith [hξ.1, rIn_bounds.2], by linarith [hξ.2, rIn_bounds.2]⟩
  set t : ℝ := dirichletParamT ξ
  have hP_pos := dirichletPoly_pos t
  have hsP_ne : Real.sqrt (dirichletPoly t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hP_pos)
  have hs6_ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hdP : HasDerivAt dirichletPoly (-6 * t + 4 * t ^ 3) t := by
    unfold dirichletPoly
    convert ((hasDerivAt_const t (3 : ℝ)).sub
      (((hasDerivAt_id' t).pow 2).const_mul 3)).add ((hasDerivAt_id' t).pow 4) using 1
    simp; ring
  have hd_psi : HasDerivAt (fun s ↦ s * Real.sqrt (dirichletPoly s))
      (3 * (t ^ 2 - 1) ^ 2 / Real.sqrt (dirichletPoly t)) t := by
    convert (hasDerivAt_id' t).mul (hdP.sqrt (ne_of_gt hP_pos)) using 1
    have hsq : Real.sqrt (dirichletPoly t) ^ 2 = dirichletPoly t := Real.sq_sqrt hP_pos.le
    field_simp [hsP_ne]
    nlinarith [show dirichletPoly t = 3 - 3 * t ^ 2 + t ^ 4 from rfl]
  have hmul : 2 / Real.sqrt 6 * (3 * (t ^ 2 - 1) ^ 2 / Real.sqrt (dirichletPoly t) *
      (Real.sqrt (dirichletPoly t) / Real.sqrt 6)) = (t ^ 2 - 1) ^ 2 := by
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    field_simp [hsP_ne, hs6_ne]; rw [hsq6]; ring
  have hd_comp : HasDerivAt
      (fun y ↦ 2 / Real.sqrt 6 *
        (dirichletParamT y * Real.sqrt (dirichletPoly (dirichletParamT y))))
      ((t ^ 2 - 1) ^ 2) ξ := by
    have hc : HasDerivAt
        (fun y ↦ 2 / Real.sqrt 6 *
          (dirichletParamT y * Real.sqrt (dirichletPoly (dirichletParamT y))))
        (2 / Real.sqrt 6 * (3 * (t ^ 2 - 1) ^ 2 / Real.sqrt (dirichletPoly t) *
          (Real.sqrt (dirichletPoly t) / Real.sqrt 6))) ξ :=
      (hd_psi.comp ξ (hasDerivAt_dirichletParamT hξ2)).const_mul (2 / Real.sqrt 6)
    rwa [hmul] at hc
  have hev : deriv dirichletBaseWitness =ᶠ[𝓝 ξ]
      fun y ↦ 2 / Real.sqrt 6 *
        (dirichletParamT y * Real.sqrt (dirichletPoly (dirichletParamT y))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with y hy; exact (hd1 hy).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd_comp.deriv,
    dirichletBaseWitness_eq_on_Ioo hξ]

private theorem dirichletBaseWitness_nonpos_on_Icc {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (-dirichletHalfPeriod) dirichletHalfPeriod) :
    dirichletBaseWitness ξ ≤ 0 := by
  have hξ_in : ξ ∈ Set.Ioo (-dirichletBump.rIn) dirichletBump.rIn :=
    ⟨by linarith [hξ.1, rIn_bounds.1], by linarith [hξ.2, rIn_bounds.1]⟩
  have hXt := dirichletParamX_paramT_of_mem_Ioo (ξ := ξ)
    ⟨by linarith [hξ_in.1, rIn_bounds.2], by linarith [hξ_in.2, rIn_bounds.2]⟩
  have ht_ge : -1 ≤ dirichletParamT ξ :=
    strictMono_dirichletParamX.le_iff_le.mp <| by rw [hXt, dirichletParamX_neg]; exact hξ.1
  have ht_le : dirichletParamT ξ ≤ 1 :=
    strictMono_dirichletParamX.le_iff_le.mp <| by rw [hXt]; exact hξ.2
  rw [dirichletBaseWitness_eq_on_Ioo hξ_in]; nlinarith

private theorem dirichletBaseWitness_paramX {t : ℝ} (ht : |t| ≤ 1) :
    dirichletBaseWitness (dirichletParamX t) = t ^ 2 - 1 := by
  have hle : dirichletParamX t ≤ dirichletHalfPeriod :=
    strictMono_dirichletParamX.monotone (abs_le.mp ht).2
  have hge : -dirichletHalfPeriod ≤ dirichletParamX t := by
    change -dirichletParamX 1 ≤ dirichletParamX t
    rw [← dirichletParamX_neg]
    exact strictMono_dirichletParamX.monotone (abs_le.mp ht).1
  have hmem : dirichletParamX t ∈ Set.Ioo (-dirichletBump.rIn) dirichletBump.rIn :=
    ⟨by linarith [rIn_bounds.1], by linarith [rIn_bounds.1]⟩
  rw [dirichletBaseWitness_eq_on_Ioo hmem, dirichletParamT_paramX]

private theorem iteratedDeriv_two_comp_affine {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (α β x : ℝ) :
    iteratedDeriv 2 (fun y ↦ f (α * y + β)) x = α ^ 2 * iteratedDeriv 2 f (α * x + β) := by
  have haff (y : ℝ) : HasDerivAt (fun z ↦ α * z + β) α y := by
    simpa using ((hasDerivAt_id' y).const_mul α).add_const β
  have hd1 (y : ℝ) : deriv (fun z ↦ f (α * z + β)) y = deriv f (α * y + β) * α :=
    ((((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
      (α * y + β)).hasDerivAt).comp y (haff y)).deriv
  have hdf_d :=
    (((show ContDiff ℝ (1 + 1) f from hf).deriv'.differentiable one_ne_zero
      (α * x + β)).hasDerivAt)
  have hd2 : HasDerivAt (fun y ↦ deriv f (α * y + β) * α)
      ((deriv (deriv f) (α * x + β) * α) * α) x := by
    simpa only [Function.comp_def] using (hdf_d.comp x (haff x)).mul_const α
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1, hd2.deriv,
    iteratedDeriv_succ, iteratedDeriv_one]
  ring

/-! ### 3. Affine Rescaling to Arbitrary Intervals $[a, b]$ and Complete 1D Dirichlet Spectrum -/

/-- Explicit globally $C^2$ 1D Dirichlet 2-radical eigenfunction on $[a, b]$, obtained by
affinely mapping $[a, b]$ onto $[-R, R]$ where $R = \mathrm{dirichletHalfPeriod}$. -/
def dirichletRadicalWitness (a b : ℝ) (x : ℝ) : ℝ :=
  dirichletBaseWitness (dirichletHalfPeriod * (2 * x - (a + b)) / (b - a))

/-- Global $C^2$ regularity of `dirichletRadicalWitness a b` on all of $\mathbb{R}$. -/
theorem contDiff_dirichletRadicalWitness (a b : ℝ) :
    ContDiff ℝ 2 (dirichletRadicalWitness a b) :=
  contDiff_dirichletBaseWitness.comp
    ((contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _)

/-- **Explicit 1D Dirichlet 2-radical eigenpair on $[a, b]$ ($a < b$)**:
`dirichletRadicalWitness a b` is a genuine globally $C^2$ Dirichlet 2-radical eigenfunction on
$[a, b]$ with strictly positive eigenvalue $\mu = 2 R / (b - a)$. -/
theorem isDirichletRadicalEigenpair1D_dirichletRadicalWitness {a b : ℝ} (hab : a < b) :
    IsDirichletRadicalEigenpair1D a b (2 * dirichletHalfPeriod / (b - a))
      (dirichletRadicalWitness a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := ne_of_gt hba
  let α : ℝ := 2 * dirichletHalfPeriod / (b - a)
  let β : ℝ := -dirichletHalfPeriod * (a + b) / (b - a)
  have hα_pos : 0 < α := div_pos (by linarith [dirichletHalfPeriod_pos]) hba
  have hfun_eq : dirichletRadicalWitness a b = fun y ↦ dirichletBaseWitness (α * y + β) := by
    ext y; dsimp [dirichletRadicalWitness, α, β]; congr 1; ring
  rw [isDirichletRadicalEigenpair1D_iff]
  refine ⟨hα_pos.le, contDiff_dirichletRadicalWitness a b, ?_, ?_, ?_, ?_⟩
  · dsimp [dirichletRadicalWitness]
    rw [show dirichletHalfPeriod * (2 * a - (a + b)) / (b - a) = dirichletParamX (-1) by
      rw [dirichletParamX_neg]; change _ = -dirichletHalfPeriod; field_simp [hba_ne]; ring,
      dirichletBaseWitness_paramX (by norm_num)]
    norm_num
  · dsimp [dirichletRadicalWitness]
    rw [show dirichletHalfPeriod * (2 * b - (a + b)) / (b - a) = dirichletParamX 1 by
      change _ = dirichletHalfPeriod; field_simp [hba_ne]; ring,
      dirichletBaseWitness_paramX (by norm_num)]
    norm_num
  · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp [dirichletRadicalWitness]
    rw [show dirichletHalfPeriod * (2 * ((a + b) / 2) - (a + b)) / (b - a) = dirichletParamX 0 by
      rw [show dirichletParamX 0 = 0 by simp [dirichletParamX]]; ring,
      dirichletBaseWitness_paramX (by norm_num)]
    norm_num
  · intro x hx
    set ξ : ℝ := α * x + β
    have hξ_eq : dirichletHalfPeriod * (2 * x - (a + b)) / (b - a) = ξ := by dsimp [ξ, α, β]; ring
    have hξ_Icc : ξ ∈ Set.Icc (-dirichletHalfPeriod) dirichletHalfPeriod := by
      rw [← hξ_eq]
      exact ⟨(le_div_iff₀ hba).mpr (by nlinarith [hx.1, dirichletHalfPeriod_pos]),
        (div_le_iff₀ hba).mpr (by nlinarith [hx.2, dirichletHalfPeriod_pos])⟩
    have hξ_in : ξ ∈ Set.Ioo (-dirichletBump.rIn) dirichletBump.rIn :=
      ⟨by linarith [hξ_Icc.1, rIn_bounds.1], by linarith [hξ_Icc.2, rIn_bounds.1]⟩
    have hdd : iteratedDeriv 2 (dirichletRadicalWitness a b) x =
        (α * dirichletBaseWitness ξ) ^ 2 := by
      rw [hfun_eq, iteratedDeriv_two_comp_affine contDiff_dirichletBaseWitness α β x,
        iteratedDeriv_two_dirichletBaseWitness_on_Ioo hξ_in]
      ring
    have hnonpos : α * dirichletBaseWitness ξ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα_pos.le (dirichletBaseWitness_nonpos_on_Icc hξ_Icc)
    rw [radicalLaplacian1D_def, hdd, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_nonpos hnonpos, show dirichletRadicalWitness a b x = dirichletBaseWitness ξ by
        rw [hfun_eq]]
    change -(α * dirichletBaseWitness ξ) + α * dirichletBaseWitness ξ = 0
    ring

/-- **Complete 1D Dirichlet 2-radical spectrum on $[a, b]$ ($a < b$)**: the Dirichlet 2-radical
spectrum equals the entire open half-line $(0, \infty)$. -/
theorem dirichletRadicalSpectrum1D_eq_Ioi_zero {a b : ℝ} (hab : a < b) :
    dirichletRadicalSpectrum1D a b = Set.Ioi 0 := by
  ext ν
  simp only [Set.mem_Ioi, mem_dirichletRadicalSpectrum1D_iff]
  constructor
  · rintro ⟨φ, hpair⟩; exact pos_of_isDirichletRadicalEigenpair1D hab hpair
  · intro hν
    let μ₀ : ℝ := 2 * dirichletHalfPeriod / (b - a)
    have hμ₀_pos : 0 < μ₀ := div_pos (by linarith [dirichletHalfPeriod_pos]) (sub_pos.mpr hab)
    let c : ℝ := (μ₀ / ν) ^ 2
    have hc_pos : 0 < c := sq_pos_of_pos (div_pos hμ₀_pos hν)
    rcases isDirichletRadicalEigenpair1D_iff.mp
      (isDirichletRadicalEigenpair1D_dirichletRadicalWitness hab) with
      ⟨_, hφ_cd, hφa, hφb, ⟨x₀, hx₀_in, hx₀_ne⟩, heq⟩
    refine ⟨c • dirichletRadicalWitness a b, isDirichletRadicalEigenpair1D_iff.mpr
      ⟨hν.le, contDiff_const.smul hφ_cd, by simp [hφa], by simp [hφb],
        ⟨x₀, hx₀_in, mul_ne_zero (ne_of_gt hc_pos) hx₀_ne⟩, fun x hx ↦ ?_⟩⟩
    rw [radicalLaplacian1D_smul, abs_of_pos hc_pos, Real.sqrt_sq (div_pos hμ₀_pos hν).le,
      Pi.smul_apply, smul_eq_mul]
    have hmul : ν * (c * dirichletRadicalWitness a b x) =
        (μ₀ / ν) * (μ₀ * dirichletRadicalWitness a b x) := by
      dsimp [c]; field_simp [ne_of_gt hν]
    rw [hmul, ← mul_add, heq x hx, mul_zero]

/-- **Explicit unit-interval Dirichlet 2-radical eigenpair** in the abstract manifold-cone
framework `IsRadicalEigenpairOn` on $(0, 1) \subseteq \mathbb{R}$ with cone `dirichletCone1D 0 1`.
-/
theorem isRadicalEigenpairOn_dirichletRadicalWitness_unit :
    IsRadicalEigenpairOn 𝓘(ℝ, ℝ) (Set.Ioo (0 : ℝ) 1) (dirichletCone1D 0 1)
      (2 * dirichletHalfPeriod) (dirichletRadicalWitness 0 1) := by
  have hpair := isDirichletRadicalEigenpair1D_dirichletRadicalWitness (a := 0) (b := 1) zero_lt_one
  rw [show 2 * dirichletHalfPeriod / (1 - 0 : ℝ) = 2 * dirichletHalfPeriod by ring] at hpair
  rcases isDirichletRadicalEigenpair1D_iff.mp hpair with ⟨hμ0, hcd2, h0, h1, hnz, heq⟩
  refine (isRadicalEigenpairOn_iff 𝓘(ℝ, ℝ)).mpr
    ⟨hμ0, ⟨h0, h1⟩, contMDiff_iff_contDiff.mpr hcd2, hnz, fun x hx ↦ ?_⟩
  rw [radicalLaplaceBeltrami_modelSpace_eq hcd2 x, radicalLaplacian_real_eq_1D]
  exact heq x (Set.Ioo_subset_Icc_self hx)

/-- Strict interior negativity of the unit-interval Dirichlet witness on $(0, 1)$. -/
theorem dirichletRadicalWitness_unit_neg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    dirichletRadicalWitness 0 1 x < 0 :=
  dirichlet_radical_eigenfunction_strict_neg_1D zero_lt_one
    (isDirichletRadicalEigenpair1D_dirichletRadicalWitness zero_lt_one) x hx

/-- Nonvanishing of the unit-interval Dirichlet witness at every interior point of $(0, 1)$. -/
theorem dirichletRadicalWitness_unit_ne_zero {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    dirichletRadicalWitness 0 1 x ≠ 0 :=
  ne_of_lt (dirichletRadicalWitness_unit_neg hx)

end Papers.arxiv_2303_11605
