module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mobin Ahmad, Gazala, Mohd Bila, "A note on
   $LP$-Kenmotsu manifolds admitting Ricci-Yamabe solitons", arXiv:2301.02632 (v1),
   https://arxiv.org/abs/2301.02632. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Papers.arxiv_2301_02632.Defs
public import Papers.arxiv_2301_02632.Example5D
public import Papers.arxiv_2301_02632.Preliminaries
public import Papers.arxiv_2301_02632.RicciYamabeSolitons
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Compiling Counterexamples for Source Discrepancies (`arXiv:2301.02632v1`)

This module formalizes two compiling counterexamples on genuine 5-dimensional $LP$-Kenmotsu
manifolds satisfying all standing assumptions of M. Ahmad, Gazala, and M. Bilal,
*A note on $LP$-Kenmotsu manifolds admitting Ricci-Yamabe solitons*, `arXiv:2301.02632v1`:

1. **Corollary 3.3 (`main.tex`, lines 300–303)**: for a Yamabe soliton (`σ = 0`, `ρ = 1`) on an
   $n$-dimensional $LP$-Kenmotsu manifold with constant scalar curvature, the paper computes
   `Λ = n(n-1)/2` from `(3.15)` yet concludes that the soliton is shrinking (`Λ < 0`). On the
   paper's own 5-dimensional $LP$-Kenmotsu manifold `(halfSpace5, metric5, lpStructure5)` (`n = 5`,
   constant scalar curvature `r = 20`, canonical Ricci form), the Yamabe soliton (`σ = 0`, `ρ = 1`,
   `K = 0`) has `Λ = 10 > 0`, which is expanding (`IsExpandingSoliton 10`) and not shrinking
   (`¬ IsShrinkingSoliton 10`).
2. **Remark 2.3 `(2.19)` (`main.tex`, lines 157–162)**: the paper asserts that every $n$-dimensional
   $LP$-Kenmotsu manifold automatically has Ricci tensor
   `S(E, F) = (r / (n - 1) - 1) g(E, F) + (r / (n - 1) - n) ν(E) ν(F)` (`HasCanonicalRicciForm`).
   On `halfSpace5`, the warped-product Lorentzian metric
   `g_ex(u, w) = e^{-2 x_4}(u_0 w_0 + e^{2 x_0} u_1 w_1 + u_2 w_2 + u_3 w_3) - u_4 w_4` with
   `φ_ex(u) = (u_0, u_1, -u_2, -u_3, 0)`, `ζ = ∂_4`, and `ν(u) = -u_4` satisfies `IsLPKenmotsu`
   (`∇_E ζ = -E - ν(E) ζ` and `(∇_E φ)F = -g(φ E, F) ζ - ν(F) φ E`), yet its Ricci tensor at
   `basePoint5` takes distinct values `4 e^{-2} - 1` on `∂_0` and `4 e^{-2}` on `∂_2`, disproving
   `HasCanonicalRicciForm`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Finset Filter Set TauCeti.Manifold Topology
  VectorField
open scoped ContDiff Manifold TauCeti

namespace Papers.arxiv_2301_02632

private abbrev cast5W (x : halfSpace5) : TangentSpace (𝓡 5) x ≃L[ℝ] E5 :=
  tangentSpaceCastModel (𝓡 5) x

/-! ### 1. Counterexample to Corollary 3.3 (`main.tex:300–303`) -/

/-- **Counterexample to Corollary 3.3 (`arXiv:2301.02632v1`, lines 300–303)**: for any `ρ > 0`
and `Λ = 10 * ρ`, the 5-dimensional $LP$-Kenmotsu manifold `(halfSpace5, metric5, lpStructure5)`
(which has constant scalar curvature `r = 20` and canonical Ricci form) admits a Yamabe soliton
(`σ = 0`, `K = 0`) with `Λ = 10 * ρ > 0`, so the soliton is expanding and not shrinking. -/
theorem yamabeSoliton_example5D_expanding {ρ : ℝ} (hρ : 0 < ρ) :
    IsRicciYamabeSoliton metric5
      (0 : Π x : halfSpace5, TangentSpace (𝓡 5) x) (10 * ρ) 0 ρ ∧
    IsExpandingSoliton (10 * ρ) ∧ ¬ IsShrinkingSoliton (10 * ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hgrad := isGradientRicciYamabeSoliton_metric5 0 (10 * ρ) 0 ρ (by ring)
    have hsol :=
      (isGradientRicciYamabeSoliton_iff_isRicciYamabeSoliton_lorentzGrad
        metric5 contMDiff_const (10 * ρ) 0 ρ).mp hgrad
    have hzero : lorentzGrad metric5 (fun _ : halfSpace5 ↦ (0 : ℝ)) = 0 := by
      funext y
      apply (metric5.nondegenerate y).1
      intro z
      change metric5 y (lorentzGrad metric5 (fun _ : halfSpace5 ↦ (0 : ℝ)) y) z = 0
      rw [apply_lorentzGrad_apply, mvfderiv_const, zero_apply]
    rwa [hzero] at hsol
  · rw [isExpandingSoliton_iff]
    linarith
  · rw [isShrinkingSoliton_iff]
    linarith

/-- Specialization of `yamabeSoliton_example5D_expanding` at `ρ = 1, Λ = 10`. -/
theorem not_isShrinkingSoliton_of_yamabeSoliton_example5D :
    IsRicciYamabeSoliton metric5
      (0 : Π x : halfSpace5, TangentSpace (𝓡 5) x) 10 0 1 ∧
    IsExpandingSoliton 10 ∧ ¬ IsShrinkingSoliton 10 := by
  simpa using yamabeSoliton_example5D_expanding (ρ := 1) zero_lt_one

/-! ### 2. Counterexample to Remark 2.3 `(2.19)` (`main.tex:157–162`) -/

private def bilin5Warped (y : E5) : E5 →L[ℝ] E5 →L[ℝ] ℝ :=
  let p : Fin 5 → (E5 →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  Real.exp (-2 * y 4) •
      ((p 0).smulRight (p 0) +
       Real.exp (2 * y 0) • ((p 1).smulRight (p 1)) +
       (p 2).smulRight (p 2) +
       (p 3).smulRight (p 3)) -
    (p 4).smulRight (p 4)

private lemma bilin5Warped_apply (y u w : E5) :
    bilin5Warped y u w =
      Real.exp (-2 * y 4) *
        (u 0 * w 0 + Real.exp (2 * y 0) * u 1 * w 1 + u 2 * w 2 + u 3 * w 3) -
      u 4 * w 4 := by
  simp only [bilin5Warped, sub_apply, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  ring

private lemma contDiff_bilin5Warped : ContDiff ℝ ∞ bilin5Warped := by
  let p : Fin 5 → (E5 →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hexp4 : ContDiff ℝ ∞ (fun y : E5 ↦ Real.exp (-2 * y 4)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (p 4).contDiff)
  have hexp0 : ContDiff ℝ ∞ (fun y : E5 ↦ Real.exp (2 * y 0)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (p 0).contDiff)
  have hinner : ContDiff ℝ ∞ (fun y : E5 ↦
      (p 0).smulRight (p 0) +
      Real.exp (2 * y 0) • ((p 1).smulRight (p 1)) +
      (p 2).smulRight (p 2) +
      (p 3).smulRight (p 3)) :=
    ((contDiff_const.add (hexp0.smul contDiff_const)).add contDiff_const).add contDiff_const
  exact (hexp4.smul hinner).sub contDiff_const

/-- Warped-product Lorentzian metric
`g_ex(u, w) = e^{-2 x_4}(u_0 w_0 + e^{2 x_0} u_1 w_1 + u_2 w_2 + u_3 w_3) - u_4 w_4` on
`halfSpace5`. -/
def metric5Warped : ContMDiffNondegenerateMetric (I := 𝓡 5) (M := halfSpace5) where
  toContMDiffSection := contMDiffBilinSectionOfContDiff contDiff_bilin5Warped
  symm x := ⟨fun u w ↦ by
    change contMDiffBilinSectionOfContDiff contDiff_bilin5Warped x u w =
      contMDiffBilinSectionOfContDiff contDiff_bilin5Warped x w u
    rw [contMDiffBilinSectionOfContDiff_apply, contMDiffBilinSectionOfContDiff_apply,
      bilin5Warped_apply, bilin5Warped_apply]
    ring⟩
  nondegenerate x := by
    have hleft : ∀ u : TangentSpace (𝓡 5) x,
        (∀ w : TangentSpace (𝓡 5) x,
          (contMDiffBilinSectionOfContDiff contDiff_bilin5Warped x).toBilinForm u w = 0) →
          u = 0 := by
      intro u hu
      apply (cast5W x).injective
      ext i
      fin_cases i
      · have h0 := hu ((cast5W x).symm (EuclideanSpace.single 0 1))
        change contMDiffBilinSectionOfContDiff contDiff_bilin5Warped x u
          ((cast5W x).symm (EuclideanSpace.single 0 1)) = 0 at h0
        rw [contMDiffBilinSectionOfContDiff_apply, bilin5Warped_apply] at h0
        simp only [Fin.zero_eta, Fin.isValue, map_zero, PiLp.zero_apply, cast5W,
          ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single, PiLp.single_apply,
          Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero] at h0 ⊢
        exact (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
      · have h1 := hu ((cast5W x).symm (EuclideanSpace.single 1 1))
        change contMDiffBilinSectionOfContDiff contDiff_bilin5Warped x u
          ((cast5W x).symm (EuclideanSpace.single 1 1)) = 0 at h1
        rw [contMDiffBilinSectionOfContDiff_apply, bilin5Warped_apply] at h1
        simp only [Fin.mk_one, Fin.isValue, map_zero, PiLp.zero_apply, cast5W,
          ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single, PiLp.single_apply,
          Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_zero] at h1 ⊢
        have h1' := (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
        exact (mul_eq_zero.mp h1').resolve_left (Real.exp_pos _).ne'
      · have h2 := hu ((cast5W x).symm (EuclideanSpace.single 2 1))
        change contMDiffBilinSectionOfContDiff contDiff_bilin5Warped x u
          ((cast5W x).symm (EuclideanSpace.single 2 1)) = 0 at h2
        rw [contMDiffBilinSectionOfContDiff_apply, bilin5Warped_apply] at h2
        simp only [Fin.reduceFinMk, Fin.isValue, map_zero, PiLp.zero_apply, cast5W,
          ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single, PiLp.single_apply,
          Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_zero] at h2 ⊢
        exact (mul_eq_zero.mp h2).resolve_left (Real.exp_pos _).ne'
      · have h3 := hu ((cast5W x).symm (EuclideanSpace.single 3 1))
        change contMDiffBilinSectionOfContDiff contDiff_bilin5Warped x u
          ((cast5W x).symm (EuclideanSpace.single 3 1)) = 0 at h3
        rw [contMDiffBilinSectionOfContDiff_apply, bilin5Warped_apply] at h3
        simp only [Fin.reduceFinMk, Fin.isValue, map_zero, PiLp.zero_apply, cast5W,
          ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single, PiLp.single_apply,
          Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_zero] at h3 ⊢
        exact (mul_eq_zero.mp h3).resolve_left (Real.exp_pos _).ne'
      · have h4 := hu ((cast5W x).symm (EuclideanSpace.single 4 1))
        change contMDiffBilinSectionOfContDiff contDiff_bilin5Warped x u
          ((cast5W x).symm (EuclideanSpace.single 4 1)) = 0 at h4
        rw [contMDiffBilinSectionOfContDiff_apply, bilin5Warped_apply] at h4
        simp only [Fin.reduceFinMk, Fin.isValue, map_zero, PiLp.zero_apply, cast5W,
          ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single, PiLp.single_apply,
          Fin.reduceEq, ↓reduceIte] at h4 ⊢
        linarith
    exact ⟨hleft, fun u hu ↦ hleft u fun w ↦ by
      have hcomm : (contMDiffBilinSectionOfContDiff contDiff_bilin5Warped x).toBilinForm u w =
          (contMDiffBilinSectionOfContDiff contDiff_bilin5Warped x).toBilinForm w u := by
        change contMDiffBilinSectionOfContDiff contDiff_bilin5Warped x u w =
          contMDiffBilinSectionOfContDiff contDiff_bilin5Warped x w u
        rw [contMDiffBilinSectionOfContDiff_apply, contMDiffBilinSectionOfContDiff_apply,
          bilin5Warped_apply, bilin5Warped_apply]
        ring
      rw [hcomm]
      exact hu w⟩

/-- Coordinate evaluation of `metric5Warped` at `x : halfSpace5`. -/
@[simp, grind =]
theorem metric5Warped_apply (x : halfSpace5) (u w : TangentSpace (𝓡 5) x) :
    metric5Warped x u w =
      Real.exp (-2 * x.1 4) *
        (tangentSpaceCastModel (𝓡 5) x u 0 * tangentSpaceCastModel (𝓡 5) x w 0 +
         Real.exp (2 * x.1 0) *
           tangentSpaceCastModel (𝓡 5) x u 1 * tangentSpaceCastModel (𝓡 5) x w 1 +
         tangentSpaceCastModel (𝓡 5) x u 2 * tangentSpaceCastModel (𝓡 5) x w 2 +
         tangentSpaceCastModel (𝓡 5) x u 3 * tangentSpaceCastModel (𝓡 5) x w 3) -
      tangentSpaceCastModel (𝓡 5) x u 4 * tangentSpaceCastModel (𝓡 5) x w 4 :=
  (contMDiffBilinSectionOfContDiff_apply contDiff_bilin5Warped x u w).trans
    (bilin5Warped_apply x.1 (cast5W x u) (cast5W x w))

private lemma metric5Warped_basePoint5_eq :
    metric5Warped basePoint5 = metric5 basePoint5 := by
  ext u w
  rw [metric5Warped_apply, metric5_apply]
  have h0 : basePoint5.1 0 = 0 := by simp [EuclideanSpace.single]
  rw [h0]
  norm_num

/-- `metric5Warped` is a Lorentzian metric of spatial dimension `4` (signature `(4, 1)`). -/
theorem isLorentzianMetric_metric5Warped : IsLorentzianMetric 4 metric5Warped := by
  refine isLorentzianMetric_of_signature_eq (x₀ := basePoint5) ?_
  have hsig : metric5Warped.signature basePoint5 = metric5.signature basePoint5 := by
    refine Prod.ext ?_ ?_
    · rw [ContMDiffNondegenerateMetric.signature_fst, ContMDiffNondegenerateMetric.signature_fst,
        metric5Warped_basePoint5_eq]
    · rw [ContMDiffNondegenerateMetric.signature_snd, ContMDiffNondegenerateMetric.signature_snd,
        metric5Warped_basePoint5_eq]
  rw [hsig]
  exact (isLorentzianMetric_def 4 metric5).mp isLorentzianMetric_metric5 basePoint5

private def phi5WarpedCLM : E5 →L[ℝ] E5 :=
  let p : Fin 5 → (E5 →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  (p 0).smulRight (EuclideanSpace.single 0 1) +
    (p 1).smulRight (EuclideanSpace.single 1 1) +
    (-p 2).smulRight (EuclideanSpace.single 2 1) +
    (-p 3).smulRight (EuclideanSpace.single 3 1)

private lemma phi5WarpedCLM_apply (u : E5) (i : Fin 5) :
    phi5WarpedCLM u i =
      match i with
      | 0 => u 0
      | 1 => u 1
      | 2 => -u 2
      | 3 => -u 3
      | 4 => 0 := by
  fin_cases i <;>
    simp [phi5WarpedCLM, add_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.single]

private def nu5WarpedCLM : E5 →L[ℝ] ℝ := -EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)

/-- The warped-product $LP$-Kenmotsu structure `(φ_ex, ζ, ν, metric5Warped)` on `halfSpace5`. -/
def lpStructure5Warped :
    LorentzianAlmostParacontactMetric metric5Warped isLorentzianMetric_metric5Warped where
  φ x := (cast5W x).symm.toContinuousLinearMap.comp
    (phi5WarpedCLM.comp (cast5W x).toContinuousLinearMap)
  contMDiff_φ := contMDiff_endSection_of_contDiff contDiff_const
  ζ := frame5 4
  contMDiff_ζ := by
    have hsec : (T% (frame5 4)) =
        (T% (fun y : halfSpace5 ↦
          (tangentSpaceCastModel (𝓡 5) y).symm (EuclideanSpace.single 4 1))) := by
      funext y
      exact TotalSpace.ext rfl (heq_of_eq (frame5_four y))
    rw [hsec]
    exact contMDiff_tangentSection_of_contDiff contDiff_const
  ν x := nu5WarpedCLM.comp (cast5W x).toContinuousLinearMap
  contMDiff_ν := contMDiff_dualSection_of_contDiff contDiff_const
  nu_zeta_add_one x := by
    change nu5WarpedCLM (cast5W x (frame5 4 x)) + 1 = 0
    simp [nu5WarpedCLM, frame5_four, cast5W, EuclideanSpace.single]
  phi_phi x u := by
    apply (cast5W x).injective
    ext i
    change phi5WarpedCLM (phi5WarpedCLM (cast5W x u)) i =
      cast5W x (u + nu5WarpedCLM (cast5W x u) • frame5 4 x) i
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;>
      simp [phi5WarpedCLM_apply, nu5WarpedCLM, frame5_four, cast5W, EuclideanSpace.single]
  phi_zeta x := by
    apply (cast5W x).injective
    ext i
    change phi5WarpedCLM (cast5W x (frame5 4 x)) i = 0
    fin_cases i <;>
      simp [phi5WarpedCLM_apply, frame5_four, cast5W, EuclideanSpace.single]
  nu_phi x u := by
    change nu5WarpedCLM (phi5WarpedCLM (cast5W x u)) = 0
    simp [nu5WarpedCLM, phi5WarpedCLM_apply]
  g_phi_phi x u w := by
    change metric5Warped x ((cast5W x).symm (phi5WarpedCLM (cast5W x u)))
      ((cast5W x).symm (phi5WarpedCLM (cast5W x w))) =
      metric5Warped x u w + nu5WarpedCLM (cast5W x u) * nu5WarpedCLM (cast5W x w)
    rw [metric5Warped_apply, metric5Warped_apply]
    simp only [cast5W, ContinuousLinearEquiv.apply_symm_apply, phi5WarpedCLM_apply,
      nu5WarpedCLM, neg_apply, EuclideanSpace.coe_proj]
    ring
  g_zeta_right x u := by
    change metric5Warped x u (frame5 4 x) = nu5WarpedCLM (cast5W x u)
    rw [metric5Warped_apply]
    simp [frame5_four, nu5WarpedCLM, cast5W, EuclideanSpace.single]
  g_phi_comm x u w := by
    change metric5Warped x u ((cast5W x).symm (phi5WarpedCLM (cast5W x w))) =
      metric5Warped x w ((cast5W x).symm (phi5WarpedCLM (cast5W x u)))
    rw [metric5Warped_apply, metric5Warped_apply]
    simp only [cast5W, ContinuousLinearEquiv.apply_symm_apply, phi5WarpedCLM_apply]
    ring

@[simp]
theorem lpStructure5Warped_zeta (x : halfSpace5) : lpStructure5Warped.ζ x = frame5 4 x := by
  simp [lpStructure5Warped]

@[simp]
theorem lpStructure5Warped_nu_apply (x : halfSpace5) (u : TangentSpace (𝓡 5) x) :
    lpStructure5Warped.ν x u = -tangentSpaceCastModel (𝓡 5) x u 4 := by
  simp [lpStructure5Warped, nu5WarpedCLM, cast5W]

private theorem lpStructure5Warped_phi_apply (x : halfSpace5) (u : TangentSpace (𝓡 5) x)
    (i : Fin 5) :
    tangentSpaceCastModel (𝓡 5) x (lpStructure5Warped.φ x u) i =
      match i with
      | 0 => tangentSpaceCastModel (𝓡 5) x u 0
      | 1 => tangentSpaceCastModel (𝓡 5) x u 1
      | 2 => -tangentSpaceCastModel (𝓡 5) x u 2
      | 3 => -tangentSpaceCastModel (𝓡 5) x u 3
      | 4 => 0 := by
  simp only [lpStructure5Warped, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  exact phi5WarpedCLM_apply (cast5W x u) i

private def christoffel5WarpedModel (y : E5) : E5 →L[ℝ] E5 →L[ℝ] E5 :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u w ↦
      (-Real.exp (2 * y 0) * u 1 * w 1 - u 0 * w 4 - u 4 * w 0) • EuclideanSpace.single 0 1 +
      (u 0 * w 1 + u 1 * w 0 - u 1 * w 4 - u 4 * w 1) • EuclideanSpace.single 1 1 +
      (-u 2 * w 4 - u 4 * w 2) • EuclideanSpace.single 2 1 +
      (-u 3 * w 4 - u 4 * w 3) • EuclideanSpace.single 3 1 +
      (-Real.exp (-2 * y 4) *
        (u 0 * w 0 + Real.exp (2 * y 0) * u 1 * w 1 + u 2 * w 2 + u 3 * w 3)) •
        EuclideanSpace.single 4 1)
    (fun u₁ u₂ w ↦ by
      ext i; fin_cases i <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply, Fin.isValue] <;> ring)
    (fun c u w ↦ by
      ext i; fin_cases i <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply, Fin.isValue] <;> ring)
    (fun u w₁ w₂ ↦ by
      ext i; fin_cases i <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply, Fin.isValue] <;> ring)
    (fun c u w ↦ by
      ext i; fin_cases i <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply, Fin.isValue] <;> ring)

private def christoffel5Warped (x : halfSpace5) :
    TangentSpace (𝓡 5) x →L[ℝ] TangentSpace (𝓡 5) x →L[ℝ] TangentSpace (𝓡 5) x :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u w ↦ (cast5W x).symm (christoffel5WarpedModel x.1 (cast5W x u) (cast5W x w)))
    (fun u₁ u₂ w ↦ by simp)
    (fun c u w ↦ by simp)
    (fun u w₁ w₂ ↦ by simp)
    (fun c u w ↦ by simp)

private lemma christoffel5WarpedModel_apply (y u w : E5) (i : Fin 5) :
    christoffel5WarpedModel y u w i =
      match i with
      | 0 => -Real.exp (2 * y 0) * u 1 * w 1 - u 0 * w 4 - u 4 * w 0
      | 1 => u 0 * w 1 + u 1 * w 0 - u 1 * w 4 - u 4 * w 1
      | 2 => -u 2 * w 4 - u 4 * w 2
      | 3 => -u 3 * w 4 - u 4 * w 3
      | 4 => -Real.exp (-2 * y 4) *
          (u 0 * w 0 + Real.exp (2 * y 0) * u 1 * w 1 + u 2 * w 2 + u 3 * w 3) := by
  fin_cases i <;>
    simp [christoffel5WarpedModel, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply,
      EuclideanSpace.single]

private lemma christoffel5Warped_apply (x : halfSpace5) (u w : TangentSpace (𝓡 5) x) (i : Fin 5) :
    cast5W x (christoffel5Warped x u w) i =
      christoffel5WarpedModel x.1 (cast5W x u) (cast5W x w) i := rfl

private lemma christoffel5Warped_comm (x : halfSpace5) (u w : TangentSpace (𝓡 5) x) :
    christoffel5Warped x u w = christoffel5Warped x w u := by
  apply (cast5W x).injective
  ext i
  rw [christoffel5Warped_apply, christoffel5Warped_apply]
  fin_cases i <;> simp only [christoffel5WarpedModel_apply] <;> ring

private def conn5Warped :
    CovariantDerivative (𝓡 5) E5 (fun x : halfSpace5 ↦ TangentSpace (𝓡 5) x) :=
  flatConn5.addOneForm christoffel5Warped

private lemma conn5Warped_apply (Y : Π x : halfSpace5, TangentSpace (𝓡 5) x) (x : halfSpace5)
    (v : TangentSpace (𝓡 5) x) :
    conn5Warped Y x v = flatConn5 Y x v + christoffel5Warped x (Y x) v := by
  rw [conn5Warped, addOneForm_apply, add_apply]

private lemma isLeviCivitaConnection_conn5Warped :
    metric5Warped.IsLeviCivitaConnection conn5Warped := by
  refine ⟨?_, ?_⟩
  · rw [metric5Warped.isMetricCompatible_def]
    intro x Y Z hY hZ v
    have hYc (i : Fin 5) := mdifferentiableAt_coord_halfSpace5 (x := x) hY i
    have hZc (i : Fin 5) := mdifferentiableAt_coord_halfSpace5 (x := x) hZ i
    have he4 : MDifferentiableAt (𝓡 5) 𝓘(ℝ) (fun y : halfSpace5 ↦ Real.exp (-2 * y.1 4)) x :=
      ((contMDiff_iff_contDiff.mpr
        (Real.contDiff_exp.comp
          (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).contDiff))
        x.1).comp x
        (contMDiff_subtype_val (I := 𝓡 5) (U := halfSpace5) x)).mdifferentiableAt (n := ∞) (by simp)
    have hde4 : mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ Real.exp (-2 * y.1 4)) x v =
        -2 * Real.exp (-2 * x.1 4) * cast5W x v 4 := by
      have hfd : HasFDerivAt (fun y : E5 ↦ Real.exp (-2 * y 4))
          ((-2 * Real.exp (-2 * x.1 4)) • EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)) x.1 := by
        have h1 :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).hasFDerivAt (x := x.1)).const_mul (-2)
        have h2 := HasDerivAt.comp_hasFDerivAt x.1 (Real.hasDerivAt_exp (-2 * x.1 4)) h1
        rw [smul_smul, mul_comm (Real.exp _)] at h2
        exact h2
      rw [mvfderiv_halfSpace5_of_fderiv hfd v]
      simp [cast5W]
    have he0 : MDifferentiableAt (𝓡 5) 𝓘(ℝ) (fun y : halfSpace5 ↦ Real.exp (2 * y.1 0)) x :=
      ((contMDiff_iff_contDiff.mpr
        (Real.contDiff_exp.comp
          (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).contDiff))
        x.1).comp x
        (contMDiff_subtype_val (I := 𝓡 5) (U := halfSpace5) x)).mdifferentiableAt (n := ∞) (by simp)
    have hde0 : mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ Real.exp (2 * y.1 0)) x v =
        2 * Real.exp (2 * x.1 0) * cast5W x v 0 := by
      have hfd : HasFDerivAt (fun y : E5 ↦ Real.exp (2 * y 0))
          ((2 * Real.exp (2 * x.1 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)) x.1 := by
        have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).hasFDerivAt (x := x.1)).const_mul 2
        have h2 := HasDerivAt.comp_hasFDerivAt x.1 (Real.hasDerivAt_exp (2 * x.1 0)) h1
        rw [smul_smul, mul_comm (Real.exp _)] at h2
        exact h2
      rw [mvfderiv_halfSpace5_of_fderiv hfd v]
      simp [cast5W]
    have hprod (i : Fin 5) :
        MDifferentiableAt (𝓡 5) 𝓘(ℝ) (fun y : halfSpace5 ↦ cast5W y (Y y) i * cast5W y (Z y) i) x ∧
          mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5W y (Y y) i * cast5W y (Z y) i) x v =
            cast5W x (flatConn5 Y x v) i * cast5W x (Z x) i +
              cast5W x (Y x) i * cast5W x (flatConn5 Z x v) i := by
      refine ⟨(hYc i).1.mul (hZc i).1, ?_⟩
      calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5W y (Y y) i * cast5W y (Z y) i) x v
          = (cast5W x (Y x) i • mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5W y (Z y) i) x +
              cast5W x (Z x) i • mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5W y (Y y) i) x) v :=
            congrFun (congrArg DFunLike.coe (mvfderiv_fun_mul (hYc i).1 (hZc i).1)) v
        _ = cast5W x (flatConn5 Y x v) i * cast5W x (Z x) i +
              cast5W x (Y x) i * cast5W x (flatConn5 Z x v) i := by
            simp only [add_apply, smul_apply, smul_eq_mul, (hYc i).2 v, (hZc i).2 v]
            ring
    have he0_prod :
        MDifferentiableAt (𝓡 5) 𝓘(ℝ) (fun y : halfSpace5 ↦
          Real.exp (2 * y.1 0) * (cast5W y (Y y) 1 * cast5W y (Z y) 1)) x ∧
        mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
          Real.exp (2 * y.1 0) * (cast5W y (Y y) 1 * cast5W y (Z y) 1)) x v =
          2 * Real.exp (2 * x.1 0) * cast5W x v 0 * (cast5W x (Y x) 1 * cast5W x (Z x) 1) +
            Real.exp (2 * x.1 0) *
              (cast5W x (flatConn5 Y x v) 1 * cast5W x (Z x) 1 +
                cast5W x (Y x) 1 * cast5W x (flatConn5 Z x v) 1) := by
      refine ⟨he0.mul (hprod 1).1, ?_⟩
      calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            Real.exp (2 * y.1 0) * (cast5W y (Y y) 1 * cast5W y (Z y) 1)) x v
          = (Real.exp (2 * x.1 0) •
              mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5W y (Y y) 1 * cast5W y (Z y) 1) x +
              (cast5W x (Y x) 1 * cast5W x (Z x) 1) •
              mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ Real.exp (2 * y.1 0)) x) v :=
            congrFun (congrArg DFunLike.coe (mvfderiv_fun_mul he0 (hprod 1).1)) v
        _ = _ := by
            simp only [add_apply, smul_apply, smul_eq_mul, hde0, (hprod 1).2]
            ring
    have hsum_d :
        MDifferentiableAt (𝓡 5) 𝓘(ℝ) (fun y : halfSpace5 ↦
          cast5W y (Y y) 0 * cast5W y (Z y) 0 +
          Real.exp (2 * y.1 0) * cast5W y (Y y) 1 * cast5W y (Z y) 1 +
          cast5W y (Y y) 2 * cast5W y (Z y) 2 + cast5W y (Y y) 3 * cast5W y (Z y) 3) x ∧
        mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
          cast5W y (Y y) 0 * cast5W y (Z y) 0 +
          Real.exp (2 * y.1 0) * cast5W y (Y y) 1 * cast5W y (Z y) 1 +
          cast5W y (Y y) 2 * cast5W y (Z y) 2 + cast5W y (Y y) 3 * cast5W y (Z y) 3) x v =
          (cast5W x (flatConn5 Y x v) 0 * cast5W x (Z x) 0 +
            cast5W x (Y x) 0 * cast5W x (flatConn5 Z x v) 0) +
          (2 * Real.exp (2 * x.1 0) * cast5W x v 0 * (cast5W x (Y x) 1 * cast5W x (Z x) 1) +
            Real.exp (2 * x.1 0) *
              (cast5W x (flatConn5 Y x v) 1 * cast5W x (Z x) 1 +
                cast5W x (Y x) 1 * cast5W x (flatConn5 Z x v) 1)) +
          (cast5W x (flatConn5 Y x v) 2 * cast5W x (Z x) 2 +
            cast5W x (Y x) 2 * cast5W x (flatConn5 Z x v) 2) +
          (cast5W x (flatConn5 Y x v) 3 * cast5W x (Z x) 3 +
            cast5W x (Y x) 3 * cast5W x (flatConn5 Z x v) 3) := by
      have heq_assoc : (fun y : halfSpace5 ↦
          cast5W y (Y y) 0 * cast5W y (Z y) 0 +
          Real.exp (2 * y.1 0) * cast5W y (Y y) 1 * cast5W y (Z y) 1 +
          cast5W y (Y y) 2 * cast5W y (Z y) 2 + cast5W y (Y y) 3 * cast5W y (Z y) 3) =
          fun y : halfSpace5 ↦
            cast5W y (Y y) 0 * cast5W y (Z y) 0 +
            Real.exp (2 * y.1 0) * (cast5W y (Y y) 1 * cast5W y (Z y) 1) +
            cast5W y (Y y) 2 * cast5W y (Z y) 2 + cast5W y (Y y) 3 * cast5W y (Z y) 3 := by
        funext y; ring
      rw [heq_assoc]
      have h01 := (hprod 0).1.add he0_prod.1
      have h012 := h01.add (hprod 2).1
      refine ⟨h012.add (hprod 3).1, ?_⟩
      have hd01 : mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            cast5W y (Y y) 0 * cast5W y (Z y) 0 +
            Real.exp (2 * y.1 0) * (cast5W y (Y y) 1 * cast5W y (Z y) 1)) x v =
          (cast5W x (flatConn5 Y x v) 0 * cast5W x (Z x) 0 +
            cast5W x (Y x) 0 * cast5W x (flatConn5 Z x v) 0) +
          (2 * Real.exp (2 * x.1 0) * cast5W x v 0 * (cast5W x (Y x) 1 * cast5W x (Z x) 1) +
            Real.exp (2 * x.1 0) *
              (cast5W x (flatConn5 Y x v) 1 * cast5W x (Z x) 1 +
                cast5W x (Y x) 1 * cast5W x (flatConn5 Z x v) 1)) := by
        calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
              cast5W y (Y y) 0 * cast5W y (Z y) 0 +
              Real.exp (2 * y.1 0) * (cast5W y (Y y) 1 * cast5W y (Z y) 1)) x v
            = (mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5W y (Y y) 0 * cast5W y (Z y) 0) x +
                mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
                  Real.exp (2 * y.1 0) * (cast5W y (Y y) 1 * cast5W y (Z y) 1)) x) v :=
              congrFun (congrArg DFunLike.coe (mvfderiv_fun_add (hprod 0).1 he0_prod.1)) v
          _ = _ := by simp only [add_apply, (hprod 0).2, he0_prod.2]
      have hd012 : mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            cast5W y (Y y) 0 * cast5W y (Z y) 0 +
            Real.exp (2 * y.1 0) * (cast5W y (Y y) 1 * cast5W y (Z y) 1) +
            cast5W y (Y y) 2 * cast5W y (Z y) 2) x v =
          (cast5W x (flatConn5 Y x v) 0 * cast5W x (Z x) 0 +
            cast5W x (Y x) 0 * cast5W x (flatConn5 Z x v) 0) +
          (2 * Real.exp (2 * x.1 0) * cast5W x v 0 * (cast5W x (Y x) 1 * cast5W x (Z x) 1) +
            Real.exp (2 * x.1 0) *
              (cast5W x (flatConn5 Y x v) 1 * cast5W x (Z x) 1 +
                cast5W x (Y x) 1 * cast5W x (flatConn5 Z x v) 1)) +
          (cast5W x (flatConn5 Y x v) 2 * cast5W x (Z x) 2 +
            cast5W x (Y x) 2 * cast5W x (flatConn5 Z x v) 2) := by
        calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
              cast5W y (Y y) 0 * cast5W y (Z y) 0 +
              Real.exp (2 * y.1 0) * (cast5W y (Y y) 1 * cast5W y (Z y) 1) +
              cast5W y (Y y) 2 * cast5W y (Z y) 2) x v
            = (mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
                cast5W y (Y y) 0 * cast5W y (Z y) 0 +
                Real.exp (2 * y.1 0) * (cast5W y (Y y) 1 * cast5W y (Z y) 1)) x +
                mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5W y (Y y) 2 * cast5W y (Z y) 2) x) v :=
              congrFun (congrArg DFunLike.coe (mvfderiv_fun_add h01 (hprod 2).1)) v
          _ = _ := by simp only [add_apply, hd01, (hprod 2).2]
      calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            cast5W y (Y y) 0 * cast5W y (Z y) 0 +
            Real.exp (2 * y.1 0) * (cast5W y (Y y) 1 * cast5W y (Z y) 1) +
            cast5W y (Y y) 2 * cast5W y (Z y) 2 + cast5W y (Y y) 3 * cast5W y (Z y) 3) x v
          = (mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
              cast5W y (Y y) 0 * cast5W y (Z y) 0 +
              Real.exp (2 * y.1 0) * (cast5W y (Y y) 1 * cast5W y (Z y) 1) +
              cast5W y (Y y) 2 * cast5W y (Z y) 2) x +
              mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5W y (Y y) 3 * cast5W y (Z y) 3) x) v :=
            congrFun (congrArg DFunLike.coe (mvfderiv_fun_add h012 (hprod 3).1)) v
        _ = _ := by simp only [add_apply, hd012, (hprod 3).2]
    have hfun : (fun y : halfSpace5 ↦ metric5Warped y (Y y) (Z y)) =
        fun y : halfSpace5 ↦
          Real.exp (-2 * y.1 4) *
            (cast5W y (Y y) 0 * cast5W y (Z y) 0 +
             Real.exp (2 * y.1 0) * cast5W y (Y y) 1 * cast5W y (Z y) 1 +
             cast5W y (Y y) 2 * cast5W y (Z y) 2 + cast5W y (Y y) 3 * cast5W y (Z y) 3) -
          cast5W y (Y y) 4 * cast5W y (Z y) 4 := funext fun y ↦ metric5Warped_apply y (Y y) (Z y)
    have hdmul : mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
          Real.exp (-2 * y.1 4) *
            (cast5W y (Y y) 0 * cast5W y (Z y) 0 +
             Real.exp (2 * y.1 0) * cast5W y (Y y) 1 * cast5W y (Z y) 1 +
             cast5W y (Y y) 2 * cast5W y (Z y) 2 + cast5W y (Y y) 3 * cast5W y (Z y) 3)) x v =
        Real.exp (-2 * x.1 4) *
          mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            cast5W y (Y y) 0 * cast5W y (Z y) 0 +
            Real.exp (2 * y.1 0) * cast5W y (Y y) 1 * cast5W y (Z y) 1 +
            cast5W y (Y y) 2 * cast5W y (Z y) 2 + cast5W y (Y y) 3 * cast5W y (Z y) 3) x v +
        (cast5W x (Y x) 0 * cast5W x (Z x) 0 +
         Real.exp (2 * x.1 0) * cast5W x (Y x) 1 * cast5W x (Z x) 1 +
         cast5W x (Y x) 2 * cast5W x (Z x) 2 + cast5W x (Y x) 3 * cast5W x (Z x) 3) *
          mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ Real.exp (-2 * y.1 4)) x v := by
      calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            Real.exp (-2 * y.1 4) *
              (cast5W y (Y y) 0 * cast5W y (Z y) 0 +
               Real.exp (2 * y.1 0) * cast5W y (Y y) 1 * cast5W y (Z y) 1 +
               cast5W y (Y y) 2 * cast5W y (Z y) 2 + cast5W y (Y y) 3 * cast5W y (Z y) 3)) x v
          = (Real.exp (-2 * x.1 4) •
              mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
                cast5W y (Y y) 0 * cast5W y (Z y) 0 +
                Real.exp (2 * y.1 0) * cast5W y (Y y) 1 * cast5W y (Z y) 1 +
                cast5W y (Y y) 2 * cast5W y (Z y) 2 + cast5W y (Y y) 3 * cast5W y (Z y) 3) x +
              (cast5W x (Y x) 0 * cast5W x (Z x) 0 +
               Real.exp (2 * x.1 0) * cast5W x (Y x) 1 * cast5W x (Z x) 1 +
               cast5W x (Y x) 2 * cast5W x (Z x) 2 + cast5W x (Y x) 3 * cast5W x (Z x) 3) •
              mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ Real.exp (-2 * y.1 4)) x) v :=
            congrFun (congrArg DFunLike.coe (mvfderiv_fun_mul he4 hsum_d.1)) v
        _ = _ := by simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hfun]
    calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
          Real.exp (-2 * y.1 4) *
            (cast5W y (Y y) 0 * cast5W y (Z y) 0 +
             Real.exp (2 * y.1 0) * cast5W y (Y y) 1 * cast5W y (Z y) 1 +
             cast5W y (Y y) 2 * cast5W y (Z y) 2 + cast5W y (Y y) 3 * cast5W y (Z y) 3) -
          cast5W y (Y y) 4 * cast5W y (Z y) 4) x v
        = (mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
              Real.exp (-2 * y.1 4) *
                (cast5W y (Y y) 0 * cast5W y (Z y) 0 +
                 Real.exp (2 * y.1 0) * cast5W y (Y y) 1 * cast5W y (Z y) 1 +
                 cast5W y (Y y) 2 * cast5W y (Z y) 2 + cast5W y (Y y) 3 * cast5W y (Z y) 3)) x -
            mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5W y (Y y) 4 * cast5W y (Z y) 4) x) v :=
          congrFun (congrArg DFunLike.coe (mvfderiv_fun_sub (he4.mul hsum_d.1) (hprod 4).1)) v
      _ = metric5Warped x (conn5Warped Y x v) (Z x) +
            metric5Warped x (Y x) (conn5Warped Z x v) := by
          rw [sub_apply, conn5Warped_apply, conn5Warped_apply, map_add, add_apply]
          change _ = metric5Warped x (flatConn5 Y x v) (Z x) +
            metric5Warped x (christoffel5Warped x (Y x) v) (Z x) +
            metric5Warped x (Y x) (flatConn5 Z x v + christoffel5Warped x (Z x) v)
          rw [metric5Warped_apply, metric5Warped_apply, metric5Warped_apply]
          simp only [hdmul, hde4, hsum_d.2, (hprod 4).2, map_add, PiLp.add_apply,
            christoffel5Warped_apply, christoffel5WarpedModel_apply]
          ring
  · rw [conn5Warped, ← CovariantDerivative.isTorsionFree_iff_torsion_eq_zero]
    exact isTorsionFree_addOneForm isTorsionFree_flatConn5
      (fun x v w ↦ christoffel5Warped_comm x v w)

private lemma leviCivitaConnection_metric5Warped_apply
    {Y : Π x : halfSpace5, TangentSpace (𝓡 5) x}
    (hY : ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (T% Y))
    (x : halfSpace5) (v : TangentSpace (𝓡 5) x) :
    metric5Warped.leviCivitaConnection Y x v =
      flatConn5 Y x v + christoffel5Warped x (Y x) v :=
  (metric5Warped.isLeviCivitaConnection_leviCivitaConnection.uniqueness
    isLeviCivitaConnection_conn5Warped ((hY x).mdifferentiableAt (n := ∞) (by simp)) v).trans
    (conn5Warped_apply Y x v)

/-- `lpStructure5Warped` is a genuine $LP$-Kenmotsu structure on `halfSpace5`. -/
theorem isLPKenmotsu_lpStructure5Warped : lpStructure5Warped.IsLPKenmotsu := by
  refine (lpStructure5Warped.isLPKenmotsu_iff).mpr fun x u w ↦ ?_
  let C (a : E5) : Π y : halfSpace5, TangentSpace (𝓡 5) y := fun y ↦ (cast5W y).symm a
  have hC (a : E5) : ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (T% (C a)) :=
    contMDiff_tangentSection_of_contDiff contDiff_const
  have hCw : ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (T% (C (cast5W x w))) := hC (cast5W x w)
  have hφCw_eq :
      (fun y ↦ lpStructure5Warped.φ y (C (cast5W x w) y)) = C (phi5WarpedCLM (cast5W x w)) := by
    funext y
    apply (cast5W y).injective
    ext i
    simp [lpStructure5Warped_phi_apply, phi5WarpedCLM_apply, C, cast5W]
  have hφCw : ContMDiff (𝓡 5) (𝓡 5).tangent ∞
      (T% (fun y ↦ lpStructure5Warped.φ y (C (cast5W x w) y))) := by
    have hsec :
        (T% (fun y ↦ lpStructure5Warped.φ y (C (cast5W x w) y))) =
          (T% (C (phi5WarpedCLM (cast5W x w)))) := by
      funext y
      exact TotalSpace.ext rfl (heq_of_eq (congrFun hφCw_eq y))
    rw [hsec]
    exact hC (phi5WarpedCLM (cast5W x w))
  have hpar (a : E5) : flatConn5 (C a) x u = 0 := by
    rw [flatConn5_const a x, zero_apply]
  have hpar_φ : flatConn5 (fun y ↦ lpStructure5Warped.φ y (C (cast5W x w) y)) x u = 0 := by
    rw [hφCw_eq, hpar]
  have hcw_eq : C (cast5W x w) x = w := (cast5W x).symm_apply_apply w
  have h1 := leviCivitaConnection_metric5Warped_apply hφCw x u
  have h2 := leviCivitaConnection_metric5Warped_apply hCw x u
  rw [hpar_φ, zero_add, hcw_eq] at h1
  rw [hpar (cast5W x w), zero_add, hcw_eq] at h2
  have hφd := (lpStructure5Warped.contMDiff_φ x).mdifferentiableAt (n := ∞) (by simp)
  have hCwd := (hCw x).mdifferentiableAt (n := ∞) (by simp)
  have hhom :=
    metric5Warped.leviCivitaConnection.hom_apply metric5Warped.leviCivitaConnection hφd hCwd u
  rw [hcw_eq, h1, h2] at hhom
  rw [hhom]
  apply (cast5W x).injective
  ext i
  fin_cases i
  · simp [lpStructure5Warped_phi_apply, lpStructure5Warped_zeta, lpStructure5Warped_nu_apply,
      frame5_four, metric5Warped_apply, christoffel5Warped_apply, christoffel5WarpedModel_apply,
      cast5W, EuclideanSpace.single]
  · simp [lpStructure5Warped_phi_apply, lpStructure5Warped_zeta, lpStructure5Warped_nu_apply,
      frame5_four, metric5Warped_apply, christoffel5Warped_apply, christoffel5WarpedModel_apply,
      cast5W, EuclideanSpace.single]
  · simp [lpStructure5Warped_phi_apply, lpStructure5Warped_zeta, lpStructure5Warped_nu_apply,
      frame5_four, metric5Warped_apply, christoffel5Warped_apply, christoffel5WarpedModel_apply,
      cast5W, EuclideanSpace.single]
  · simp [lpStructure5Warped_phi_apply, lpStructure5Warped_zeta, lpStructure5Warped_nu_apply,
      frame5_four, metric5Warped_apply, christoffel5Warped_apply, christoffel5WarpedModel_apply,
      cast5W, EuclideanSpace.single]
  · simp [lpStructure5Warped_phi_apply, lpStructure5Warped_zeta, lpStructure5Warped_nu_apply,
      frame5_four, metric5Warped_apply, christoffel5Warped_apply, christoffel5WarpedModel_apply,
      cast5W, EuclideanSpace.single]
    ring

private lemma christoffel5WarpedModel_fderiv (x : halfSpace5) (z w : E5) :
    HasFDerivAt (fun y : E5 ↦ christoffel5WarpedModel y z w)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).smulRight
          ((-2 * Real.exp (2 * x.1 0) * z 1 * w 1) •
            EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) +
       (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).smulRight
          ((-Real.exp (-2 * x.1 4) * (2 * Real.exp (2 * x.1 0) * z 1 * w 1)) •
            EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) +
       (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).smulRight
          ((2 * Real.exp (-2 * x.1 4) *
            (z 0 * w 0 + Real.exp (2 * x.1 0) * z 1 * w 1 + z 2 * w 2 + z 3 * w 3)) •
            EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) x.1 := by
  let a₀ : ℝ := z 1 * w 1
  let b₀ : ℝ := z 0 * w 0 + z 2 * w 2 + z 3 * w 3
  let v₀ : E5 :=
    (-z 0 * w 4 - z 4 * w 0) • EuclideanSpace.single 0 1 +
    (z 0 * w 1 + z 1 * w 0 - z 1 * w 4 - z 4 * w 1) • EuclideanSpace.single 1 1 +
    (-z 2 * w 4 - z 4 * w 2) • EuclideanSpace.single 2 1 +
    (-z 3 * w 4 - z 4 * w 3) • EuclideanSpace.single 3 1
  have hfun : (fun y : E5 ↦ christoffel5WarpedModel y z w) =
      fun y : E5 ↦
        v₀ +
        ((-Real.exp (2 * y 0) * a₀) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
         ((-Real.exp (-2 * y 4) * b₀) • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) +
          (-(Real.exp (-2 * y 4) * Real.exp (2 * y 0)) * a₀) •
            EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) := by
    funext y
    ext i
    fin_cases i <;>
      simp only [christoffel5WarpedModel_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        v₀, a₀, b₀, EuclideanSpace.single, PiLp.single_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      ring
  rw [hfun]
  have hd0 : HasFDerivAt (fun y : E5 ↦ Real.exp (2 * y 0))
      ((2 * Real.exp (2 * x.1 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)) x.1 := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).hasFDerivAt (x := x.1)).const_mul 2
    have h2 := HasDerivAt.comp_hasFDerivAt x.1 (Real.hasDerivAt_exp (2 * x.1 0)) h1
    rw [smul_smul, mul_comm (Real.exp _)] at h2
    exact h2
  have hd4 : HasFDerivAt (fun y : E5 ↦ Real.exp (-2 * y 4))
      ((-2 * Real.exp (-2 * x.1 4)) • EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)) x.1 := by
    have h1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).hasFDerivAt (x := x.1)).const_mul (-2)
    have h2 := HasDerivAt.comp_hasFDerivAt x.1 (Real.hasDerivAt_exp (-2 * x.1 4)) h1
    rw [smul_smul, mul_comm (Real.exp _)] at h2
    exact h2
  have ht1 := ((hd0.neg.mul_const a₀).smul_const (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))
  have ht2 := ((hd4.neg.mul_const b₀).smul_const (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)))
  have hprod40 := hd4.mul hd0
  have ht3 := ((hprod40.neg.mul_const a₀).smul_const (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)))
  have hsum := (ht1.add (ht2.add ht3)).const_add v₀
  have heq_fderiv :
      ((a₀ • -((2 * Real.exp (2 * x.1 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5))).smulRight
          (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) +
       ((b₀ • -((-2 * Real.exp (-2 * x.1 4)) • EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5))).smulRight
            (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) +
        (a₀ • -(Real.exp (-2 * x.1 4) • (2 * Real.exp (2 * x.1 0)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5) +
          Real.exp (2 * x.1 0) • (-2 * Real.exp (-2 * x.1 4)) •
            EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5))).smulRight
          (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)))) =
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).smulRight
          ((-2 * Real.exp (2 * x.1 0) * z 1 * w 1) •
            EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) +
       (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).smulRight
          ((-Real.exp (-2 * x.1 4) * (2 * Real.exp (2 * x.1 0) * z 1 * w 1)) •
            EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) +
       (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).smulRight
          ((2 * Real.exp (-2 * x.1 4) *
            (z 0 * w 0 + Real.exp (2 * x.1 0) * z 1 * w 1 + z 2 * w 2 + z 3 * w 3)) •
            EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) := by
    ext u i
    fin_cases i <;>
      simp only [add_apply, neg_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, a₀, b₀,
        EuclideanSpace.single, PiLp.single_apply, Fin.isValue] <;>
      ring
  rw [← heq_fderiv]
  exact hsum

private lemma contDiff_christoffel5WarpedModel_const (z w : E5) :
    ContDiff ℝ ∞ (fun y : E5 ↦ christoffel5WarpedModel y z w) := by
  let a₀ : ℝ := z 1 * w 1
  let b₀ : ℝ := z 0 * w 0 + z 2 * w 2 + z 3 * w 3
  let v₀ : E5 :=
    (-z 0 * w 4 - z 4 * w 0) • EuclideanSpace.single 0 1 +
    (z 0 * w 1 + z 1 * w 0 - z 1 * w 4 - z 4 * w 1) • EuclideanSpace.single 1 1 +
    (-z 2 * w 4 - z 4 * w 2) • EuclideanSpace.single 2 1 +
    (-z 3 * w 4 - z 4 * w 3) • EuclideanSpace.single 3 1
  have hfun : (fun y : E5 ↦ christoffel5WarpedModel y z w) =
      fun y : E5 ↦
        v₀ +
        ((-Real.exp (2 * y 0) * a₀) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
         ((-Real.exp (-2 * y 4) * b₀) • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) +
          (-(Real.exp (-2 * y 4) * Real.exp (2 * y 0)) * a₀) •
            EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) := by
    funext y; ext i; fin_cases i <;>
      simp only [christoffel5WarpedModel_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        v₀, a₀, b₀, EuclideanSpace.single, PiLp.single_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring
  rw [hfun]
  have hd0 : ContDiff ℝ ∞ (fun y : E5 ↦ Real.exp (2 * y 0)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).contDiff)
  have hd4 : ContDiff ℝ ∞ (fun y : E5 ↦ Real.exp (-2 * y 4)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).contDiff)
  exact contDiff_const.add
    (((hd0.neg.mul contDiff_const).smul contDiff_const).add
      (((hd4.neg.mul contDiff_const).smul contDiff_const).add
        (((hd4.mul hd0).neg.mul contDiff_const).smul contDiff_const)))

private lemma curvatureTensor_metric5Warped_apply (x : halfSpace5) (u w z : TangentSpace (𝓡 5) x) :
    metric5Warped.leviCivitaConnection.curvatureTensor x u w z =
      (flatConn5
        (fun y : halfSpace5 ↦ christoffel5Warped y ((cast5W y).symm (cast5W x z))
          ((cast5W y).symm (cast5W x w))) x u -
       flatConn5
        (fun y : halfSpace5 ↦ christoffel5Warped y ((cast5W y).symm (cast5W x z))
          ((cast5W y).symm (cast5W x u))) x w) +
      (christoffel5Warped x (christoffel5Warped x z w) u -
       christoffel5Warped x (christoffel5Warped x z u) w) := by
  let u₀ := cast5W x u
  let w₀ := cast5W x w
  let z₀ := cast5W x z
  let C (a : E5) : Π y : halfSpace5, TangentSpace (𝓡 5) y := fun y ↦ (cast5W y).symm a
  have hC (a : E5) : ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (T% (C a)) :=
    contMDiff_tangentSection_of_contDiff contDiff_const
  have hu : C u₀ x = u := (cast5W x).symm_apply_apply u
  have hw : C w₀ x = w := (cast5W x).symm_apply_apply w
  have hz : C z₀ x = z := (cast5W x).symm_apply_apply z
  rw [← hu, ← hw, ← hz,
    metric5Warped.leviCivitaConnection.curvatureTensor_apply x (hC u₀) (hC w₀) (hC z₀)]
  have hA_smooth (a b : E5) :
      ContMDiff (𝓡 5) (𝓡 5).tangent ∞
        (T% (fun y : halfSpace5 ↦ (cast5W y).symm (christoffel5WarpedModel y.1 a b))) :=
    contMDiff_tangentSection_of_contDiff (contDiff_christoffel5WarpedModel_const a b)
  have hbr_pt (y : halfSpace5) : mlieBracket (𝓡 5) (C u₀) (C w₀) y = 0 := by
    rw [← (isTorsionFree_iff flatConn5).mp isTorsionFree_flatConn5
      ((hC u₀ y).mdifferentiableAt (by simp)) ((hC w₀ y).mdifferentiableAt (by simp)),
      flatConn5_const, flatConn5_const, zero_apply, zero_apply, sub_self]
  have heq_op : metric5Warped.leviCivitaConnection.curvatureOperator (C u₀) (C w₀) (C z₀) x =
      conn5Warped.curvatureOperator (C u₀) (C w₀) (C z₀) x := by
    have hfun_eq {A : Π y : halfSpace5, TangentSpace (𝓡 5) y}
        (hA : ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (T% A)) :
        metric5Warped.leviCivitaConnection A = conn5Warped A := by
      funext y; ext v
      exact (leviCivitaConnection_metric5Warped_apply hA y v).trans (conn5Warped_apply A y v).symm
    have hbr : mlieBracket (𝓡 5) (C u₀) (C w₀) = 0 := funext hbr_pt
    have h1 : (fun y : halfSpace5 ↦ conn5Warped (C z₀) y (C w₀ y)) =
        fun y ↦ (cast5W y).symm (christoffel5WarpedModel y.1 z₀ w₀) := by
      funext y
      rw [conn5Warped_apply, flatConn5_const, zero_apply, zero_add]
      rfl
    have h2 : (fun y : halfSpace5 ↦ conn5Warped (C z₀) y (C u₀ y)) =
        fun y ↦ (cast5W y).symm (christoffel5WarpedModel y.1 z₀ u₀) := by
      funext y
      rw [conn5Warped_apply, flatConn5_const, zero_apply, zero_add]
      rfl
    rw [curvatureOperator_apply, curvatureOperator_apply,
      hfun_eq (hC z₀), hbr, h1, h2,
      hfun_eq (hA_smooth z₀ w₀), hfun_eq (hA_smooth z₀ u₀)]
  have hflat_zero (a b : E5) :
      MDifferentiableAt (𝓡 5) (𝓡 5).tangent
        (T% (fun y : halfSpace5 ↦ flatConn5 (C a) y (C b y))) x := by
    have hsec0 : (T% (fun y : halfSpace5 ↦ flatConn5 (C a) y (C b y))) = (T% (C 0)) := by
      funext y
      exact TotalSpace.ext rfl (by rw [flatConn5_const, zero_apply]; rfl)
    rw [hsec0]
    exact (hC 0 x).mdifferentiableAt (n := ∞) (by simp)
  have hadd := curvatureOperator_addOneForm flatConn5 christoffel5Warped
    (X := C u₀) (Y := C w₀) (σ := C z₀)
    (hflat_zero z₀ u₀)
    (hflat_zero z₀ w₀)
    ((hA_smooth z₀ u₀ x).mdifferentiableAt (n := ∞) (by simp))
    ((hA_smooth z₀ w₀ x).mdifferentiableAt (n := ∞) (by simp))
  rw [heq_op, conn5Warped, hadd]
  rw [curvatureOperator_flatConn5_const u₀ w₀ z₀ x, flatConn5_const z₀ x, hbr_pt x]
  have hcastC (a : E5) : cast5W x (C a x) = a := (cast5W x).apply_symm_apply a
  simp only [zero_apply, map_zero, sub_zero, zero_add, add_zero, hcastC]
  rfl

private lemma deriv_christoffel5Warped_apply (x : halfSpace5) (a b v : E5) (i : Fin 5) :
    cast5W x (flatConn5
      (fun y : halfSpace5 ↦ christoffel5Warped y ((cast5W y).symm a) ((cast5W y).symm b))
      x ((cast5W x).symm v)) i =
      match i with
      | 0 => (-2 * Real.exp (2 * x.1 0) * a 1 * b 1) * v 0
      | 1 => 0
      | 2 => 0
      | 3 => 0
      | 4 => (-Real.exp (-2 * x.1 4) * (2 * Real.exp (2 * x.1 0) * a 1 * b 1)) * v 0 +
          (2 * Real.exp (-2 * x.1 4) *
            (a 0 * b 0 + Real.exp (2 * x.1 0) * a 1 * b 1 + a 2 * b 2 + a 3 * b 3)) * v 4 := by
  have hA_smooth : ContMDiff (𝓡 5) (𝓡 5).tangent ∞
      (T% (fun y : halfSpace5 ↦ (cast5W y).symm (christoffel5WarpedModel y.1 a b))) :=
    contMDiff_tangentSection_of_contDiff (contDiff_christoffel5WarpedModel_const a b)
  have hsec_eq :
      (fun y : halfSpace5 ↦ christoffel5Warped y ((cast5W y).symm a) ((cast5W y).symm b)) =
      fun y : halfSpace5 ↦ (cast5W y).symm (christoffel5WarpedModel y.1 a b) := rfl
  rw [hsec_eq]
  have hcd := mdifferentiableAt_coord_halfSpace5
    ((hA_smooth x).mdifferentiableAt (n := ∞) (by simp)) i
  rw [← hcd.2 ((cast5W x).symm v)]
  have hfd_i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x.1 (christoffel5WarpedModel_fderiv x a b)
  calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
          tangentSpaceCastModel (𝓡 5) y ((cast5W y).symm (christoffel5WarpedModel y.1 a b)) i) x
        ((cast5W x).symm v)
      = mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
          (EuclideanSpace.proj (𝕜 := ℝ) i ∘ fun z ↦ christoffel5WarpedModel z a b) y.1) x
        ((cast5W x).symm v) := rfl
    _ = _ := by
        rw [mvfderiv_halfSpace5_of_fderiv hfd_i ((cast5W x).symm v)]
        fin_cases i
        · simp [cast5W, add_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]
          ring
        · simp [cast5W, add_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]
        · simp [cast5W, add_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]
        · simp [cast5W, add_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]
        · simp [cast5W, add_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]
          ring

/-- At `basePoint5`, the Ricci tensor of `metric5Warped` evaluates to `4 e^{-2} - 1` on
`∂_0` and `4 e^{-2}` on `∂_2`. -/
theorem ricciTensor_metric5Warped_basePoint5_e0_e2 :
    metric5Warped.leviCivitaConnection.ricciTensor basePoint5
        ((tangentSpaceCastModel (𝓡 5) basePoint5).symm (EuclideanSpace.single 0 1))
        ((tangentSpaceCastModel (𝓡 5) basePoint5).symm (EuclideanSpace.single 0 1)) =
      4 * Real.exp (-2) - 1 ∧
    metric5Warped.leviCivitaConnection.ricciTensor basePoint5
        ((tangentSpaceCastModel (𝓡 5) basePoint5).symm (EuclideanSpace.single 2 1))
        ((tangentSpaceCastModel (𝓡 5) basePoint5).symm (EuclideanSpace.single 2 1)) =
      4 * Real.exp (-2) := by
  let b : Module.Basis (Fin 5) ℝ (TangentSpace (𝓡 5) basePoint5) :=
    (PiLp.basisFun 2 ℝ (Fin 5)).map (tangentSpaceCastModel (𝓡 5) basePoint5).toLinearEquiv.symm
  have hb_apply (i : Fin 5) :
      b i = (cast5W basePoint5).symm (EuclideanSpace.single i 1) := by
    simp [b, cast5W, PiLp.basisFun_apply]
  have hb_repr (v : TangentSpace (𝓡 5) basePoint5) (i : Fin 5) :
      b.repr v i = cast5W basePoint5 v i := by
    simp [b, cast5W, PiLp.basisFun_repr]
  have hsum_coord (u w : TangentSpace (𝓡 5) basePoint5) :
      metric5Warped.leviCivitaConnection.ricciTensor basePoint5 u w =
      ∑ i : Fin 5, cast5W basePoint5
        (metric5Warped.leviCivitaConnection.curvatureTensor basePoint5
          ((cast5W basePoint5).symm (EuclideanSpace.single i 1)) u w) i := by
    rw [metric5Warped.leviCivitaConnection.ricciTensor_apply,
      LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb_repr]
    change cast5W basePoint5
      (metric5Warped.leviCivitaConnection.curvatureTensor basePoint5 (b i) u w) i = _
    rw [hb_apply]
  have hbp0 : basePoint5.1 0 = 0 := by simp [EuclideanSpace.single]
  have hbp4 : basePoint5.1 4 = 1 := by simp [EuclideanSpace.single]
  refine ⟨?_, ?_⟩
  · rw [hsum_coord]
    simp only [Fin.sum_univ_five, curvatureTensor_metric5Warped_apply,
      map_add, map_sub, PiLp.add_apply, PiLp.sub_apply,
      deriv_christoffel5Warped_apply, christoffel5Warped_apply, christoffel5WarpedModel_apply,
      cast5W, ContinuousLinearEquiv.apply_symm_apply,
      hbp0, hbp4, EuclideanSpace.single, PiLp.single_apply, Fin.isValue, ↓reduceIte]
    norm_num
    ring
  · rw [hsum_coord]
    simp only [Fin.sum_univ_five, curvatureTensor_metric5Warped_apply,
      map_add, map_sub, PiLp.add_apply, PiLp.sub_apply,
      deriv_christoffel5Warped_apply, christoffel5Warped_apply, christoffel5WarpedModel_apply,
      cast5W, ContinuousLinearEquiv.apply_symm_apply,
      hbp0, hbp4, EuclideanSpace.single, PiLp.single_apply, Fin.isValue, ↓reduceIte]
    norm_num
    ring

/-- **Counterexample to Remark 2.3 `(2.19)` (`arXiv:2301.02632v1`, lines 157–162)**: the
5-dimensional $LP$-Kenmotsu manifold `(halfSpace5, metric5Warped, lpStructure5Warped)` does not
satisfy `HasCanonicalRicciForm`. -/
theorem not_hasCanonicalRicciForm_lpStructure5Warped :
    ¬ lpStructure5Warped.HasCanonicalRicciForm := by
  intro hcanon
  rw [LorentzianAlmostParacontactMetric.hasCanonicalRicciForm_def] at hcanon
  let e₀ : TangentSpace (𝓡 5) basePoint5 :=
    (tangentSpaceCastModel (𝓡 5) basePoint5).symm (EuclideanSpace.single 0 1)
  let e₂ : TangentSpace (𝓡 5) basePoint5 :=
    (tangentSpaceCastModel (𝓡 5) basePoint5).symm (EuclideanSpace.single 2 1)
  have h0 := hcanon basePoint5 e₀ e₀
  have h2 := hcanon basePoint5 e₂ e₂
  have hbp4 : basePoint5.1 4 = 1 := by simp [EuclideanSpace.single]
  have hg0 : metric5Warped basePoint5 e₀ e₀ = Real.exp (-2) := by
    rw [metric5Warped_apply]
    simp [e₀, EuclideanSpace.single]
  have hg2 : metric5Warped basePoint5 e₂ e₂ = Real.exp (-2) := by
    rw [metric5Warped_apply]
    simp [e₂, EuclideanSpace.single]
  have hν0 : lpStructure5Warped.ν basePoint5 e₀ = 0 := by
    simp [e₀, EuclideanSpace.single]
  have hν2 : lpStructure5Warped.ν basePoint5 e₂ = 0 := by
    simp [e₂, EuclideanSpace.single]
  rw [hg0, hν0, ricciTensor_metric5Warped_basePoint5_e0_e2.1] at h0
  rw [hg2, hν2, ricciTensor_metric5Warped_basePoint5_e0_e2.2] at h2
  linarith

end Papers.arxiv_2301_02632

end
