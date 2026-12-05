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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2301_02632.Defs
public import Papers.arxiv_2301_02632.GradientSolitons
public import Papers.arxiv_2301_02632.HalfSpace5
public import Papers.arxiv_2301_02632.Preliminaries
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Five-Dimensional $LP$-Kenmotsu Example (Section 4)

This module formalizes the explicit 5-dimensional $LP$-Kenmotsu example from Section 4 of
M. Ahmad, Gazala, and M. Bilal, *A note on $LP$-Kenmotsu manifolds admitting Ricci-Yamabe solitons*,
`arXiv:2301.02632v1`:

* The Lorentzian metric `metric5` of signature `(4, 1)` on `halfSpace5` given by
  `g(u, w) = e^{-2 x_4} (u_0 w_0 + u_1 w_1 + u_2 w_2 + u_3 w_3) - u_4 w_4`, orthonormalizing the
  frame `ϱ_i = e^{x_4} ∂_i` (`0 ≤ i ≤ 3`) and `ϱ_4 = ∂_4 = ζ`.
* The $LP$-Kenmotsu structure `lpStructure5 = (φ, ζ, ν, metric5)` with
  `φ ϱ_0 = -ϱ_1`, `φ ϱ_1 = -ϱ_0`, `φ ϱ_2 = -ϱ_3`, `φ ϱ_3 = -ϱ_2`, `φ ϱ_4 = 0`, and
  `ν(u) = g(u, ζ) = -u_4`.
* Verification of `IsLPKenmotsu`, constant sectional curvature `R(u, w)z = g(w, z) u - g(u, z) w`,
  Einstein Ricci tensor `Ric(u, w) = 4 g(u, w)` (`S(ϱ_i, ϱ_i) = 4` for `i ≤ 3`, `S(ϱ_4, ϱ_4) = -4`),
  constant scalar curvature `r = 20`, `HasCanonicalRicciForm`, and the trivial gradient
  Ricci-Yamabe soliton `(v = const, Λ = -4 σ + 10 ρ)` verifying Theorem 4.1.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Finset Filter Set TauCeti.Manifold Topology
  VectorField
open scoped ContDiff Manifold TauCeti

namespace Papers.arxiv_2301_02632

private abbrev cast5 (x : halfSpace5) : TangentSpace (𝓡 5) x ≃L[ℝ] E5 :=
  tangentSpaceCastModel (𝓡 5) x

/-! ### 1. Lorentzian Metric `g_5` on `halfSpace5` -/

private def bilin5 (y : E5) : E5 →L[ℝ] E5 →L[ℝ] ℝ :=
  let p : Fin 5 → (E5 →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  Real.exp (-2 * y 4) •
      ((p 0).smulRight (p 0) + (p 1).smulRight (p 1) +
       (p 2).smulRight (p 2) + (p 3).smulRight (p 3)) -
    (p 4).smulRight (p 4)

private lemma bilin5_apply (y u w : E5) :
    bilin5 y u w =
      Real.exp (-2 * y 4) * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3) - u 4 * w 4 := by
  simp only [bilin5, sub_apply, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]

private lemma contDiff_bilin5 : ContDiff ℝ ∞ bilin5 := by
  let p : Fin 5 → (E5 →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hexp : ContDiff ℝ ∞ (fun y : E5 ↦ Real.exp (-2 * y 4)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (p 4).contDiff)
  exact (hexp.smul contDiff_const).sub contDiff_const

/-- The 5-dimensional Lorentzian metric
`g(u, w) = e^{-2 x_4}(u_0 w_0 + u_1 w_1 + u_2 w_2 + u_3 w_3) - u_4 w_4` on `halfSpace5`. -/
def metric5 : ContMDiffNondegenerateMetric (I := 𝓡 5) (M := halfSpace5) where
  toContMDiffSection := contMDiffBilinSectionOfContDiff contDiff_bilin5
  symm x := ⟨fun u w ↦ by
    change contMDiffBilinSectionOfContDiff contDiff_bilin5 x u w =
      contMDiffBilinSectionOfContDiff contDiff_bilin5 x w u
    rw [contMDiffBilinSectionOfContDiff_apply, contMDiffBilinSectionOfContDiff_apply,
      bilin5_apply, bilin5_apply]
    ring⟩
  nondegenerate x := by
    have hleft : ∀ u : TangentSpace (𝓡 5) x,
        (∀ w : TangentSpace (𝓡 5) x,
          (contMDiffBilinSectionOfContDiff contDiff_bilin5 x).toBilinForm u w = 0) → u = 0 := by
      intro u hu
      apply (cast5 x).injective
      ext i
      fin_cases i
      · have h0 := hu ((cast5 x).symm (EuclideanSpace.single 0 1))
        change contMDiffBilinSectionOfContDiff contDiff_bilin5 x u
          ((cast5 x).symm (EuclideanSpace.single 0 1)) = 0 at h0
        rw [contMDiffBilinSectionOfContDiff_apply, bilin5_apply] at h0
        simp only [Fin.zero_eta, Fin.isValue, map_zero, PiLp.zero_apply, cast5,
          ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single, PiLp.single_apply,
          Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero] at h0 ⊢
        exact (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
      · have h1 := hu ((cast5 x).symm (EuclideanSpace.single 1 1))
        change contMDiffBilinSectionOfContDiff contDiff_bilin5 x u
          ((cast5 x).symm (EuclideanSpace.single 1 1)) = 0 at h1
        rw [contMDiffBilinSectionOfContDiff_apply, bilin5_apply] at h1
        simp only [Fin.mk_one, Fin.isValue, map_zero, PiLp.zero_apply, cast5,
          ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single, PiLp.single_apply,
          Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_zero] at h1 ⊢
        exact (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
      · have h2 := hu ((cast5 x).symm (EuclideanSpace.single 2 1))
        change contMDiffBilinSectionOfContDiff contDiff_bilin5 x u
          ((cast5 x).symm (EuclideanSpace.single 2 1)) = 0 at h2
        rw [contMDiffBilinSectionOfContDiff_apply, bilin5_apply] at h2
        simp only [Fin.reduceFinMk, Fin.isValue, map_zero, PiLp.zero_apply, cast5,
          ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single, PiLp.single_apply,
          Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_zero] at h2 ⊢
        exact (mul_eq_zero.mp h2).resolve_left (Real.exp_pos _).ne'
      · have h3 := hu ((cast5 x).symm (EuclideanSpace.single 3 1))
        change contMDiffBilinSectionOfContDiff contDiff_bilin5 x u
          ((cast5 x).symm (EuclideanSpace.single 3 1)) = 0 at h3
        rw [contMDiffBilinSectionOfContDiff_apply, bilin5_apply] at h3
        simp only [Fin.reduceFinMk, Fin.isValue, map_zero, PiLp.zero_apply, cast5,
          ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single, PiLp.single_apply,
          Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_zero] at h3 ⊢
        exact (mul_eq_zero.mp h3).resolve_left (Real.exp_pos _).ne'
      · have h4 := hu ((cast5 x).symm (EuclideanSpace.single 4 1))
        change contMDiffBilinSectionOfContDiff contDiff_bilin5 x u
          ((cast5 x).symm (EuclideanSpace.single 4 1)) = 0 at h4
        rw [contMDiffBilinSectionOfContDiff_apply, bilin5_apply] at h4
        simp only [Fin.reduceFinMk, Fin.isValue, map_zero, PiLp.zero_apply, cast5,
          ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single, PiLp.single_apply,
          Fin.reduceEq, ↓reduceIte] at h4 ⊢
        linarith
    exact ⟨hleft, fun u hu ↦ hleft u fun w ↦ by
      have hcomm : (contMDiffBilinSectionOfContDiff contDiff_bilin5 x).toBilinForm u w =
          (contMDiffBilinSectionOfContDiff contDiff_bilin5 x).toBilinForm w u := by
        change contMDiffBilinSectionOfContDiff contDiff_bilin5 x u w =
          contMDiffBilinSectionOfContDiff contDiff_bilin5 x w u
        rw [contMDiffBilinSectionOfContDiff_apply, contMDiffBilinSectionOfContDiff_apply,
          bilin5_apply, bilin5_apply]
        ring
      rw [hcomm]
      exact hu w⟩

/-- Coordinate evaluation of `metric5` at `x : halfSpace5`. -/
@[simp, grind =]
theorem metric5_apply (x : halfSpace5) (u w : TangentSpace (𝓡 5) x) :
    metric5 x u w =
      Real.exp (-2 * x.1 4) *
        (tangentSpaceCastModel (𝓡 5) x u 0 * tangentSpaceCastModel (𝓡 5) x w 0 +
         tangentSpaceCastModel (𝓡 5) x u 1 * tangentSpaceCastModel (𝓡 5) x w 1 +
         tangentSpaceCastModel (𝓡 5) x u 2 * tangentSpaceCastModel (𝓡 5) x w 2 +
         tangentSpaceCastModel (𝓡 5) x u 3 * tangentSpaceCastModel (𝓡 5) x w 3) -
      tangentSpaceCastModel (𝓡 5) x u 4 * tangentSpaceCastModel (𝓡 5) x w 4 :=
  (contMDiffBilinSectionOfContDiff_apply contDiff_bilin5 x u w).trans
    (bilin5_apply x.1 (cast5 x u) (cast5 x w))

/-- `metric5` is a Lorentzian metric of spatial dimension `4` (signature `(4, 1)`). -/
theorem isLorentzianMetric_metric5 : IsLorentzianMetric 4 metric5 := by
  refine isLorentzianMetric_of_signature_eq (x₀ := basePoint5) ?_
  let B := (metric5 basePoint5).toBilinForm
  let Q := B.toQuadraticMap
  let vpos : Fin 4 → TangentSpace (𝓡 5) basePoint5 :=
    fun i ↦ (cast5 basePoint5).symm (EuclideanSpace.single i.castSucc 1)
  have hpos_card : 4 ≤ _root_.sigPos Q := by
    have h := LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B
      (v := vpos)
      (fun i j hij ↦ by
        change metric5 basePoint5 (vpos i) (vpos j) = 0
        rw [metric5_apply]
        fin_cases i <;> fin_cases j <;>
          simp_all [vpos, cast5, EuclideanSpace.single])
      (fun i ↦ by
        change 0 < metric5 basePoint5 (vpos i) (vpos i)
        rw [metric5_apply]
        fin_cases i <;>
          simp [vpos, cast5, EuclideanSpace.single, Real.exp_pos])
    simpa using h
  let vneg : Fin 1 → TangentSpace (𝓡 5) basePoint5 :=
    fun _ ↦ (cast5 basePoint5).symm (EuclideanSpace.single 4 1)
  have hneg_card : 1 ≤ _root_.sigNeg Q := by
    have h := LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B
      (v := vneg)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
      (fun _ ↦ by
        change metric5 basePoint5 (vneg 0) (vneg 0) < 0
        rw [metric5_apply]
        simp [vneg, cast5, EuclideanSpace.single])
    simpa using h
  have hndQ : Q.Nondegenerate := by
    apply QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
    rw [Submodule.eq_bot_iff]
    intro v hv
    refine (metric5.nondegenerate basePoint5).1 v fun w ↦ ?_
    have hw := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w
    rw [LinearMap.BilinMap.polarBilin_toQuadraticMap] at hw
    have hsym : B v w = B w v := (metric5.symm basePoint5).eq v w
    change B v w + B w v = 0 at hw
    linarith
  have hsum := _root_.QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hndQ
  have hrank : Module.finrank ℝ (TangentSpace (𝓡 5) basePoint5) = 5 := finrank_euclideanSpace_fin
  rw [hrank] at hsum
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]; change _root_.sigPos Q = 4; omega
  · rw [ContMDiffNondegenerateMetric.signature_snd]; change _root_.sigNeg Q = 1; omega

/-! ### 2. Orthonormal Frame and $LP$-Kenmotsu Structure on `halfSpace5` -/

/-- The frame `ϱ_0, …, ϱ_4` on `halfSpace5`: `ϱ_i = e^{x_4} ∂_i` (`i ≤ 3`) and `ϱ_4 = ∂_4`. -/
def frame5 (i : Fin 5) (x : halfSpace5) : TangentSpace (𝓡 5) x :=
  (tangentSpaceCastModel (𝓡 5) x).symm
    (if i = 4 then EuclideanSpace.single 4 1 else EuclideanSpace.single i (Real.exp (x.1 4)))

@[simp]
theorem frame5_four (x : halfSpace5) :
    frame5 4 x = (tangentSpaceCastModel (𝓡 5) x).symm (EuclideanSpace.single 4 1) := by
  simp [frame5]

theorem frame5_of_ne_four {i : Fin 5} (hi : i ≠ 4) (x : halfSpace5) :
    frame5 i x =
      (tangentSpaceCastModel (𝓡 5) x).symm (EuclideanSpace.single i (Real.exp (x.1 4))) := by
  simp [frame5, hi]

theorem metric5_frame5_spatial {i : Fin 5} (hi : i ≠ 4) (x : halfSpace5) :
    metric5 x (frame5 i x) (frame5 i x) = 1 := by
  rw [frame5_of_ne_four hi, metric5_apply]
  fin_cases i <;>
    simp_all [EuclideanSpace.single, ← Real.exp_add] <;>
    ring

theorem metric5_frame5_four (x : halfSpace5) :
    metric5 x (frame5 4 x) (frame5 4 x) = -1 := by
  rw [frame5_four, metric5_apply]
  simp [EuclideanSpace.single]

theorem metric5_frame5_of_ne {i j : Fin 5} (hij : i ≠ j) (x : halfSpace5) :
    metric5 x (frame5 i x) (frame5 j x) = 0 := by
  rw [metric5_apply]
  fin_cases i <;> fin_cases j <;>
    simp_all [frame5, EuclideanSpace.single]

private def phi5CLM : E5 →L[ℝ] E5 :=
  let p : Fin 5 → (E5 →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  (-p 1).smulRight (EuclideanSpace.single 0 1) +
    (-p 0).smulRight (EuclideanSpace.single 1 1) +
    (-p 3).smulRight (EuclideanSpace.single 2 1) +
    (-p 2).smulRight (EuclideanSpace.single 3 1)

private lemma phi5CLM_apply (u : E5) (i : Fin 5) :
    phi5CLM u i =
      match i with
      | 0 => -u 1
      | 1 => -u 0
      | 2 => -u 3
      | 3 => -u 2
      | 4 => 0 := by
  fin_cases i <;>
    simp [phi5CLM, add_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.single]

private def nu5CLM : E5 →L[ℝ] ℝ := -EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)

/-- The 5-dimensional Lorentzian almost paracontact metric structure `(φ, ζ, ν, metric5)` on
`halfSpace5`. -/
def lpStructure5 :
    LorentzianAlmostParacontactMetric metric5 isLorentzianMetric_metric5 where
  φ x := (cast5 x).symm.toContinuousLinearMap.comp
    (phi5CLM.comp (cast5 x).toContinuousLinearMap)
  contMDiff_φ := contMDiff_endSection_of_contDiff contDiff_const
  ζ := frame5 4
  contMDiff_ζ := contMDiff_tangentSection_of_contDiff contDiff_const
  ν x := nu5CLM.comp (cast5 x).toContinuousLinearMap
  contMDiff_ν := contMDiff_dualSection_of_contDiff contDiff_const
  nu_zeta_add_one x := by
    change nu5CLM (cast5 x (frame5 4 x)) + 1 = 0
    simp [nu5CLM, frame5_four, cast5, EuclideanSpace.single]
  phi_phi x u := by
    apply (cast5 x).injective
    ext i
    change phi5CLM (phi5CLM (cast5 x u)) i =
      cast5 x (u + nu5CLM (cast5 x u) • frame5 4 x) i
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;>
      simp [phi5CLM_apply, nu5CLM, frame5_four, cast5, EuclideanSpace.single]
  phi_zeta x := by
    apply (cast5 x).injective
    ext i
    change phi5CLM (cast5 x (frame5 4 x)) i = 0
    fin_cases i <;>
      simp [phi5CLM_apply, frame5_four, cast5, EuclideanSpace.single]
  nu_phi x u := by
    change nu5CLM (phi5CLM (cast5 x u)) = 0
    simp [nu5CLM, phi5CLM_apply]
  g_phi_phi x u w := by
    change metric5 x ((cast5 x).symm (phi5CLM (cast5 x u)))
      ((cast5 x).symm (phi5CLM (cast5 x w))) =
      metric5 x u w + nu5CLM (cast5 x u) * nu5CLM (cast5 x w)
    rw [metric5_apply, metric5_apply]
    simp only [cast5, ContinuousLinearEquiv.apply_symm_apply, phi5CLM_apply, nu5CLM, neg_apply,
      EuclideanSpace.coe_proj]
    ring
  g_zeta_right x u := by
    change metric5 x u (frame5 4 x) = nu5CLM (cast5 x u)
    rw [metric5_apply]
    simp [frame5_four, nu5CLM, cast5, EuclideanSpace.single]
  g_phi_comm x u w := by
    change metric5 x u ((cast5 x).symm (phi5CLM (cast5 x w))) =
      metric5 x w ((cast5 x).symm (phi5CLM (cast5 x u)))
    rw [metric5_apply, metric5_apply]
    simp only [cast5, ContinuousLinearEquiv.apply_symm_apply, phi5CLM_apply]
    ring

@[simp]
theorem lpStructure5_zeta (x : halfSpace5) : lpStructure5.ζ x = frame5 4 x := by
  simp [lpStructure5]

@[simp]
theorem lpStructure5_nu_apply (x : halfSpace5) (u : TangentSpace (𝓡 5) x) :
    lpStructure5.ν x u = -tangentSpaceCastModel (𝓡 5) x u 4 := by
  simp [lpStructure5, nu5CLM, cast5]

theorem lpStructure5_phi_apply (x : halfSpace5) (u : TangentSpace (𝓡 5) x) (i : Fin 5) :
    tangentSpaceCastModel (𝓡 5) x (lpStructure5.φ x u) i =
      match i with
      | 0 => -tangentSpaceCastModel (𝓡 5) x u 1
      | 1 => -tangentSpaceCastModel (𝓡 5) x u 0
      | 2 => -tangentSpaceCastModel (𝓡 5) x u 3
      | 3 => -tangentSpaceCastModel (𝓡 5) x u 2
      | 4 => 0 :=
  phi5CLM_apply (cast5 x u) i

/-- Action of `φ` on the frame `ϱ_0, …, ϱ_4` (`φ ϱ_0 = -ϱ_1`, `φ ϱ_1 = -ϱ_0`, `φ ϱ_2 = -ϱ_3`,
`φ ϱ_3 = -ϱ_2`, `φ ϱ_4 = 0`). -/
theorem lpStructure5_phi_frame5 (x : halfSpace5) :
    lpStructure5.φ x (frame5 0 x) = -frame5 1 x ∧
    lpStructure5.φ x (frame5 1 x) = -frame5 0 x ∧
    lpStructure5.φ x (frame5 2 x) = -frame5 3 x ∧
    lpStructure5.φ x (frame5 3 x) = -frame5 2 x ∧
    lpStructure5.φ x (frame5 4 x) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply (cast5 x).injective <;> ext i <;>
    simp only [map_neg, map_zero, PiLp.neg_apply, PiLp.zero_apply] <;> fin_cases i <;>
    simp [lpStructure5_phi_apply, frame5, cast5, EuclideanSpace.single]

/-! ### 3. Levi-Civita Connection of `metric5` and $LP$-Kenmotsu Property -/

private def christoffel5Model (y : E5) : E5 →L[ℝ] E5 →L[ℝ] E5 :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u w ↦
      (-u 0 * w 4 - u 4 * w 0) • EuclideanSpace.single 0 1 +
      (-u 1 * w 4 - u 4 * w 1) • EuclideanSpace.single 1 1 +
      (-u 2 * w 4 - u 4 * w 2) • EuclideanSpace.single 2 1 +
      (-u 3 * w 4 - u 4 * w 3) • EuclideanSpace.single 3 1 +
      (-Real.exp (-2 * y 4) * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3)) •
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

/-- Christoffel bilinear map `(u, w) ↦ ∇_u w - ∂_u w` of `metric5` on `halfSpace5`. -/
def christoffel5 (x : halfSpace5) :
    TangentSpace (𝓡 5) x →L[ℝ] TangentSpace (𝓡 5) x →L[ℝ] TangentSpace (𝓡 5) x :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u w ↦ (cast5 x).symm (christoffel5Model x.1 (cast5 x u) (cast5 x w)))
    (fun u₁ u₂ w ↦ by simp)
    (fun c u w ↦ by simp)
    (fun u w₁ w₂ ↦ by simp)
    (fun c u w ↦ by simp)

private lemma christoffel5Model_apply (y u w : E5) (i : Fin 5) :
    christoffel5Model y u w i =
      match i with
      | 0 => -u 0 * w 4 - u 4 * w 0
      | 1 => -u 1 * w 4 - u 4 * w 1
      | 2 => -u 2 * w 4 - u 4 * w 2
      | 3 => -u 3 * w 4 - u 4 * w 3
      | 4 => -Real.exp (-2 * y 4) * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3) := by
  fin_cases i <;>
    simp [christoffel5Model, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply,
      EuclideanSpace.single]

private lemma christoffel5_apply (x : halfSpace5) (u w : TangentSpace (𝓡 5) x) (i : Fin 5) :
    cast5 x (christoffel5 x u w) i =
      christoffel5Model x.1 (cast5 x u) (cast5 x w) i := rfl

private lemma christoffel5_comm (x : halfSpace5) (u w : TangentSpace (𝓡 5) x) :
    christoffel5 x u w = christoffel5 x w u := by
  apply (cast5 x).injective
  ext i
  rw [christoffel5_apply, christoffel5_apply]
  fin_cases i <;> simp only [christoffel5Model_apply] <;> ring

private def conn5 : CovariantDerivative (𝓡 5) E5 (fun x : halfSpace5 ↦ TangentSpace (𝓡 5) x) :=
  flatConn5.addOneForm christoffel5

private lemma conn5_apply (Y : Π x : halfSpace5, TangentSpace (𝓡 5) x) (x : halfSpace5)
    (v : TangentSpace (𝓡 5) x) :
    conn5 Y x v = flatConn5 Y x v + christoffel5 x (Y x) v := by
  rw [conn5, addOneForm_apply, add_apply]

private lemma isLeviCivitaConnection_conn5 : metric5.IsLeviCivitaConnection conn5 := by
  refine ⟨?_, ?_⟩
  · rw [metric5.isMetricCompatible_def]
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
        -2 * Real.exp (-2 * x.1 4) * cast5 x v 4 := by
      have hfd : HasFDerivAt (fun y : E5 ↦ Real.exp (-2 * y 4))
          ((-2 * Real.exp (-2 * x.1 4)) • EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)) x.1 := by
        have h1 :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).hasFDerivAt (x := x.1)).const_mul (-2)
        have h2 := HasDerivAt.comp_hasFDerivAt x.1 (Real.hasDerivAt_exp (-2 * x.1 4)) h1
        rw [smul_smul, mul_comm (Real.exp _)] at h2
        exact h2
      rw [mvfderiv_halfSpace5_of_fderiv hfd v]
      simp [cast5]
    have hprod (i : Fin 5) :
        MDifferentiableAt (𝓡 5) 𝓘(ℝ) (fun y : halfSpace5 ↦ cast5 y (Y y) i * cast5 y (Z y) i) x ∧
          mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5 y (Y y) i * cast5 y (Z y) i) x v =
            cast5 x (flatConn5 Y x v) i * cast5 x (Z x) i +
              cast5 x (Y x) i * cast5 x (flatConn5 Z x v) i := by
      refine ⟨(hYc i).1.mul (hZc i).1, ?_⟩
      calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5 y (Y y) i * cast5 y (Z y) i) x v
          = (cast5 x (Y x) i • mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5 y (Z y) i) x +
              cast5 x (Z x) i • mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5 y (Y y) i) x) v :=
            congrFun (congrArg DFunLike.coe (mvfderiv_fun_mul (hYc i).1 (hZc i).1)) v
        _ = cast5 x (flatConn5 Y x v) i * cast5 x (Z x) i +
              cast5 x (Y x) i * cast5 x (flatConn5 Z x v) i := by
            simp only [add_apply, smul_apply, smul_eq_mul, (hYc i).2 v, (hZc i).2 v]
            ring
    have hsum_d :
        MDifferentiableAt (𝓡 5) 𝓘(ℝ) (fun y : halfSpace5 ↦
          cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
          cast5 y (Y y) 2 * cast5 y (Z y) 2 + cast5 y (Y y) 3 * cast5 y (Z y) 3) x ∧
        mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
          cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
          cast5 y (Y y) 2 * cast5 y (Z y) 2 + cast5 y (Y y) 3 * cast5 y (Z y) 3) x v =
          (cast5 x (flatConn5 Y x v) 0 * cast5 x (Z x) 0 +
            cast5 x (Y x) 0 * cast5 x (flatConn5 Z x v) 0) +
          (cast5 x (flatConn5 Y x v) 1 * cast5 x (Z x) 1 +
            cast5 x (Y x) 1 * cast5 x (flatConn5 Z x v) 1) +
          (cast5 x (flatConn5 Y x v) 2 * cast5 x (Z x) 2 +
            cast5 x (Y x) 2 * cast5 x (flatConn5 Z x v) 2) +
          (cast5 x (flatConn5 Y x v) 3 * cast5 x (Z x) 3 +
            cast5 x (Y x) 3 * cast5 x (flatConn5 Z x v) 3) := by
      have h01 := (hprod 0).1.add (hprod 1).1
      have h012 := h01.add (hprod 2).1
      refine ⟨h012.add (hprod 3).1, ?_⟩
      have hd01 : mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1) x v =
          (cast5 x (flatConn5 Y x v) 0 * cast5 x (Z x) 0 +
            cast5 x (Y x) 0 * cast5 x (flatConn5 Z x v) 0) +
          (cast5 x (flatConn5 Y x v) 1 * cast5 x (Z x) 1 +
            cast5 x (Y x) 1 * cast5 x (flatConn5 Z x v) 1) := by
        calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
              cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1) x v
            = (mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5 y (Y y) 0 * cast5 y (Z y) 0) x +
                mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5 y (Y y) 1 * cast5 y (Z y) 1) x) v :=
              congrFun (congrArg DFunLike.coe (mvfderiv_fun_add (hprod 0).1 (hprod 1).1)) v
          _ = _ := by simp only [add_apply, (hprod 0).2, (hprod 1).2]
      have hd012 : mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
            cast5 y (Y y) 2 * cast5 y (Z y) 2) x v =
          (cast5 x (flatConn5 Y x v) 0 * cast5 x (Z x) 0 +
            cast5 x (Y x) 0 * cast5 x (flatConn5 Z x v) 0) +
          (cast5 x (flatConn5 Y x v) 1 * cast5 x (Z x) 1 +
            cast5 x (Y x) 1 * cast5 x (flatConn5 Z x v) 1) +
          (cast5 x (flatConn5 Y x v) 2 * cast5 x (Z x) 2 +
            cast5 x (Y x) 2 * cast5 x (flatConn5 Z x v) 2) := by
        calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
              cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
              cast5 y (Y y) 2 * cast5 y (Z y) 2) x v
            = (mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
                cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1) x +
                mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5 y (Y y) 2 * cast5 y (Z y) 2) x) v :=
              congrFun (congrArg DFunLike.coe (mvfderiv_fun_add h01 (hprod 2).1)) v
          _ = _ := by simp only [add_apply, hd01, (hprod 2).2]
      calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
            cast5 y (Y y) 2 * cast5 y (Z y) 2 + cast5 y (Y y) 3 * cast5 y (Z y) 3) x v
          = (mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
              cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
              cast5 y (Y y) 2 * cast5 y (Z y) 2) x +
              mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5 y (Y y) 3 * cast5 y (Z y) 3) x) v :=
            congrFun (congrArg DFunLike.coe (mvfderiv_fun_add h012 (hprod 3).1)) v
        _ = _ := by simp only [add_apply, hd012, (hprod 3).2]
    have hfun : (fun y : halfSpace5 ↦ metric5 y (Y y) (Z y)) =
        fun y : halfSpace5 ↦
          Real.exp (-2 * y.1 4) *
            (cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
             cast5 y (Y y) 2 * cast5 y (Z y) 2 + cast5 y (Y y) 3 * cast5 y (Z y) 3) -
          cast5 y (Y y) 4 * cast5 y (Z y) 4 := funext fun y ↦ metric5_apply y (Y y) (Z y)
    have hdmul : mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
          Real.exp (-2 * y.1 4) *
            (cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
             cast5 y (Y y) 2 * cast5 y (Z y) 2 + cast5 y (Y y) 3 * cast5 y (Z y) 3)) x v =
        Real.exp (-2 * x.1 4) *
          mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
            cast5 y (Y y) 2 * cast5 y (Z y) 2 + cast5 y (Y y) 3 * cast5 y (Z y) 3) x v +
        (cast5 x (Y x) 0 * cast5 x (Z x) 0 + cast5 x (Y x) 1 * cast5 x (Z x) 1 +
         cast5 x (Y x) 2 * cast5 x (Z x) 2 + cast5 x (Y x) 3 * cast5 x (Z x) 3) *
          mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ Real.exp (-2 * y.1 4)) x v := by
      calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            Real.exp (-2 * y.1 4) *
              (cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
               cast5 y (Y y) 2 * cast5 y (Z y) 2 + cast5 y (Y y) 3 * cast5 y (Z y) 3)) x v
          = (Real.exp (-2 * x.1 4) •
              mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
                cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
                cast5 y (Y y) 2 * cast5 y (Z y) 2 + cast5 y (Y y) 3 * cast5 y (Z y) 3) x +
              (cast5 x (Y x) 0 * cast5 x (Z x) 0 + cast5 x (Y x) 1 * cast5 x (Z x) 1 +
               cast5 x (Y x) 2 * cast5 x (Z x) 2 + cast5 x (Y x) 3 * cast5 x (Z x) 3) •
              mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ Real.exp (-2 * y.1 4)) x) v :=
            congrFun (congrArg DFunLike.coe (mvfderiv_fun_mul he4 hsum_d.1)) v
        _ = _ := by simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hfun]
    calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
          Real.exp (-2 * y.1 4) *
            (cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
             cast5 y (Y y) 2 * cast5 y (Z y) 2 + cast5 y (Y y) 3 * cast5 y (Z y) 3) -
          cast5 y (Y y) 4 * cast5 y (Z y) 4) x v
        = (mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
              Real.exp (-2 * y.1 4) *
                (cast5 y (Y y) 0 * cast5 y (Z y) 0 + cast5 y (Y y) 1 * cast5 y (Z y) 1 +
                 cast5 y (Y y) 2 * cast5 y (Z y) 2 + cast5 y (Y y) 3 * cast5 y (Z y) 3)) x -
            mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ cast5 y (Y y) 4 * cast5 y (Z y) 4) x) v :=
          congrFun (congrArg DFunLike.coe (mvfderiv_fun_sub (he4.mul hsum_d.1) (hprod 4).1)) v
      _ = metric5 x (conn5 Y x v) (Z x) + metric5 x (Y x) (conn5 Z x v) := by
          rw [sub_apply, conn5_apply, conn5_apply, map_add, add_apply]
          change _ = metric5 x (flatConn5 Y x v) (Z x) + metric5 x (christoffel5 x (Y x) v) (Z x) +
            metric5 x (Y x) (flatConn5 Z x v + christoffel5 x (Z x) v)
          rw [metric5_apply, metric5_apply, metric5_apply]
          simp only [hdmul, hde4, hsum_d.2, (hprod 4).2, map_add, PiLp.add_apply,
            christoffel5_apply, christoffel5Model_apply]
          ring
  · rw [conn5, ← CovariantDerivative.isTorsionFree_iff_torsion_eq_zero]
    exact isTorsionFree_addOneForm isTorsionFree_flatConn5 (fun x v w ↦ christoffel5_comm x v w)

/-- Explicit formula for the Levi-Civita covariant derivative of `metric5` on smooth vector
fields. -/
theorem leviCivitaConnection_metric5_apply
    {Y : Π x : halfSpace5, TangentSpace (𝓡 5) x}
    (hY : ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (T% Y))
    (x : halfSpace5) (v : TangentSpace (𝓡 5) x) :
    metric5.leviCivitaConnection Y x v =
      flatConn5 Y x v + christoffel5 x (Y x) v :=
  (metric5.isLeviCivitaConnection_leviCivitaConnection.uniqueness isLeviCivitaConnection_conn5
    ((hY x).mdifferentiableAt (n := ∞) (by simp)) v).trans (conn5_apply Y x v)

/-- `lpStructure5` is an $LP$-Kenmotsu structure on `halfSpace5`. -/
theorem isLPKenmotsu_lpStructure5 : lpStructure5.IsLPKenmotsu := by
  refine (lpStructure5.isLPKenmotsu_iff).mpr fun x u w ↦ ?_
  let C (a : E5) : Π y : halfSpace5, TangentSpace (𝓡 5) y := fun y ↦ (cast5 y).symm a
  have hC (a : E5) : ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (T% (C a)) :=
    contMDiff_tangentSection_of_contDiff contDiff_const
  have hCw : ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (T% (C (cast5 x w))) := hC (cast5 x w)
  have hφCw_eq : (fun y ↦ lpStructure5.φ y (C (cast5 x w) y)) = C (phi5CLM (cast5 x w)) := rfl
  have hφCw : ContMDiff (𝓡 5) (𝓡 5).tangent ∞
      (T% (fun y ↦ lpStructure5.φ y (C (cast5 x w) y))) := by
    change ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (T% (C (phi5CLM (cast5 x w))))
    exact hC (phi5CLM (cast5 x w))
  have hpar (a : E5) : flatConn5 (C a) x u = 0 := by
    rw [flatConn5_const a x, zero_apply]
  have hpar_φ : flatConn5 (fun y ↦ lpStructure5.φ y (C (cast5 x w) y)) x u = 0 := by
    rw [hφCw_eq, hpar]
  have hcw_eq : C (cast5 x w) x = w := (cast5 x).symm_apply_apply w
  have h1 := leviCivitaConnection_metric5_apply hφCw x u
  have h2 := leviCivitaConnection_metric5_apply hCw x u
  rw [hpar_φ, zero_add, hcw_eq] at h1
  rw [hpar (cast5 x w), zero_add, hcw_eq] at h2
  have hφd := (lpStructure5.contMDiff_φ x).mdifferentiableAt (n := ∞) (by simp)
  have hCwd := (hCw x).mdifferentiableAt (n := ∞) (by simp)
  have hhom := metric5.leviCivitaConnection.hom_apply metric5.leviCivitaConnection hφd hCwd u
  rw [hcw_eq, h1, h2] at hhom
  rw [hhom]
  apply (cast5 x).injective
  ext i
  fin_cases i
  · simp [lpStructure5_phi_apply, lpStructure5_zeta, lpStructure5_nu_apply, frame5_four,
      metric5_apply, christoffel5_apply, christoffel5Model_apply, cast5, EuclideanSpace.single]
  · simp [lpStructure5_phi_apply, lpStructure5_zeta, lpStructure5_nu_apply, frame5_four,
      metric5_apply, christoffel5_apply, christoffel5Model_apply, cast5, EuclideanSpace.single]
  · simp [lpStructure5_phi_apply, lpStructure5_zeta, lpStructure5_nu_apply, frame5_four,
      metric5_apply, christoffel5_apply, christoffel5Model_apply, cast5, EuclideanSpace.single]
  · simp [lpStructure5_phi_apply, lpStructure5_zeta, lpStructure5_nu_apply, frame5_four,
      metric5_apply, christoffel5_apply, christoffel5Model_apply, cast5, EuclideanSpace.single]
  · simp [lpStructure5_phi_apply, lpStructure5_zeta, lpStructure5_nu_apply, frame5_four,
      metric5_apply, christoffel5_apply, christoffel5Model_apply, cast5, EuclideanSpace.single]
    ring

/-! ### 4. Curvature, Ricci Tensor, Scalar Curvature, and Gradient Soliton -/

private lemma christoffel5Model_fderiv (x : halfSpace5) (z w : E5) :
    HasFDerivAt (fun y : E5 ↦ christoffel5Model y z w)
      ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).smulRight
        ((-2 * (-Real.exp (-2 * x.1 4) * (z 0 * w 0 + z 1 * w 1 + z 2 * w 2 + z 3 * w 3))) •
          EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) x.1 := by
  let c₀ : ℝ := z 0 * w 0 + z 1 * w 1 + z 2 * w 2 + z 3 * w 3
  let v₀ : E5 :=
    (-z 0 * w 4 - z 4 * w 0) • EuclideanSpace.single 0 1 +
    (-z 1 * w 4 - z 4 * w 1) • EuclideanSpace.single 1 1 +
    (-z 2 * w 4 - z 4 * w 2) • EuclideanSpace.single 2 1 +
    (-z 3 * w 4 - z 4 * w 3) • EuclideanSpace.single 3 1
  have hfun : (fun y : E5 ↦ christoffel5Model y z w) =
      fun y : E5 ↦
        v₀ + (-Real.exp (-2 * y 4) * c₀) • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
    funext y
    simp [christoffel5Model, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply, v₀, c₀]
  rw [hfun]
  have h1 : HasFDerivAt (fun y : E5 ↦ -2 * y 4)
      ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)) x.1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).hasFDerivAt.const_mul (-2)
  have h2 :=
    (HasDerivAt.comp_hasFDerivAt x.1 (Real.hasDerivAt_exp (-2 * x.1 4)) h1).neg.mul_const c₀
  have h3 := (h2.smul_const (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).const_add v₀
  have heq_fderiv :
      ((c₀ • -(Real.exp (-2 * x.1 4) • (-2 : ℝ) •
          EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5))).smulRight
        (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) =
      ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).smulRight
        ((-2 * (-Real.exp (-2 * x.1 4) * c₀)) •
          EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) := by
    ext u i
    simp [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring_nf
  rwa [← heq_fderiv]

private lemma contDiff_christoffel5Model_const (z w : E5) :
    ContDiff ℝ ∞ (fun y : E5 ↦ christoffel5Model y z w) := by
  let c₀ : ℝ := z 0 * w 0 + z 1 * w 1 + z 2 * w 2 + z 3 * w 3
  let v₀ : E5 :=
    (-z 0 * w 4 - z 4 * w 0) • EuclideanSpace.single 0 1 +
    (-z 1 * w 4 - z 4 * w 1) • EuclideanSpace.single 1 1 +
    (-z 2 * w 4 - z 4 * w 2) • EuclideanSpace.single 2 1 +
    (-z 3 * w 4 - z 4 * w 3) • EuclideanSpace.single 3 1
  have heq : (fun y : E5 ↦ christoffel5Model y z w) =
      fun y ↦ v₀ + (-Real.exp (-2 * y 4) * c₀) • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
    funext y
    simp [christoffel5Model, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply, v₀, c₀]
  rw [heq]
  exact contDiff_const.add
    (((Real.contDiff_exp.comp (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).contDiff)).neg.mul contDiff_const).smul
      contDiff_const)

/-- Constant sectional curvature `-1` (Lorentzian convention):
`R(u, w)z = g(w, z) u - g(u, z) w` for all tangent vectors `u, w, z`. -/
theorem curvatureTensor_metric5_apply (x : halfSpace5) (u w z : TangentSpace (𝓡 5) x) :
    metric5.leviCivitaConnection.curvatureTensor x u w z =
      metric5 x w z • u - metric5 x u z • w := by
  let u₀ := cast5 x u
  let w₀ := cast5 x w
  let z₀ := cast5 x z
  let C (a : E5) : Π y : halfSpace5, TangentSpace (𝓡 5) y := fun y ↦ (cast5 y).symm a
  have hC (a : E5) : ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (T% (C a)) :=
    contMDiff_tangentSection_of_contDiff contDiff_const
  have hu : C u₀ x = u := (cast5 x).symm_apply_apply u
  have hw : C w₀ x = w := (cast5 x).symm_apply_apply w
  have hz : C z₀ x = z := (cast5 x).symm_apply_apply z
  rw [← hu, ← hw, ← hz,
    metric5.leviCivitaConnection.curvatureTensor_apply x (hC u₀) (hC w₀) (hC z₀)]
  have hA_smooth (a b : E5) :
      ContMDiff (𝓡 5) (𝓡 5).tangent ∞
        (T% (fun y : halfSpace5 ↦ (cast5 y).symm (christoffel5Model y.1 a b))) :=
    contMDiff_tangentSection_of_contDiff (contDiff_christoffel5Model_const a b)
  have hbr_pt (y : halfSpace5) : mlieBracket (𝓡 5) (C u₀) (C w₀) y = 0 := by
    rw [← (isTorsionFree_iff flatConn5).mp isTorsionFree_flatConn5
      ((hC u₀ y).mdifferentiableAt (by simp)) ((hC w₀ y).mdifferentiableAt (by simp)),
      flatConn5_const, flatConn5_const, zero_apply, zero_apply, sub_self]
  have heq_op : metric5.leviCivitaConnection.curvatureOperator (C u₀) (C w₀) (C z₀) x =
      conn5.curvatureOperator (C u₀) (C w₀) (C z₀) x := by
    have hfun_eq {A : Π y : halfSpace5, TangentSpace (𝓡 5) y}
        (hA : ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (T% A)) :
        metric5.leviCivitaConnection A = conn5 A := by
      funext y; ext v
      exact (leviCivitaConnection_metric5_apply hA y v).trans (conn5_apply A y v).symm
    have hbr : mlieBracket (𝓡 5) (C u₀) (C w₀) = 0 := funext hbr_pt
    have h1 : (fun y : halfSpace5 ↦ conn5 (C z₀) y (C w₀ y)) =
        fun y ↦ (cast5 y).symm (christoffel5Model y.1 z₀ w₀) := by
      funext y
      rw [conn5_apply, flatConn5_const, zero_apply, zero_add]
      rfl
    have h2 : (fun y : halfSpace5 ↦ conn5 (C z₀) y (C u₀ y)) =
        fun y ↦ (cast5 y).symm (christoffel5Model y.1 z₀ u₀) := by
      funext y
      rw [conn5_apply, flatConn5_const, zero_apply, zero_add]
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
  have hadd := curvatureOperator_addOneForm flatConn5 christoffel5
    (X := C u₀) (Y := C w₀) (σ := C z₀)
    (hflat_zero z₀ u₀)
    (hflat_zero z₀ w₀)
    ((hA_smooth z₀ u₀ x).mdifferentiableAt (n := ∞) (by simp))
    ((hA_smooth z₀ w₀ x).mdifferentiableAt (n := ∞) (by simp))
  rw [heq_op, conn5, hadd]
  rw [curvatureOperator_flatConn5_const u₀ w₀ z₀ x, flatConn5_const z₀ x, hbr_pt x]
  simp only [zero_apply, map_zero, sub_zero, zero_add]
  have hderiv_chr (a b v : E5) :
      cast5 x (flatConn5 (fun y : halfSpace5 ↦ christoffel5 y (C a y) (C b y)) x (C v x)) =
      ((-2 * (-Real.exp (-2 * x.1 4) * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3)) * v 4) •
        EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) := by
    have hsec_eq : (fun y : halfSpace5 ↦ christoffel5 y (C a y) (C b y)) =
        fun y : halfSpace5 ↦ (cast5 y).symm (christoffel5Model y.1 a b) := rfl
    rw [hsec_eq]
    have hcd := mdifferentiableAt_coord_halfSpace5
      ((hA_smooth a b x).mdifferentiableAt (n := ∞) (by simp))
    ext i
    rw [← (hcd i).2 (C v x)]
    have hfd_i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x.1 (christoffel5Model_fderiv x a b)
    calc mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            tangentSpaceCastModel (𝓡 5) y ((cast5 y).symm (christoffel5Model y.1 a b)) i) x
          (C v x)
        = mvfderiv (𝓡 5) (fun y : halfSpace5 ↦
            (EuclideanSpace.proj (𝕜 := ℝ) i ∘ fun z ↦ christoffel5Model z a b) y.1) x
          (C v x) := rfl
      _ = _ := by
          rw [mvfderiv_halfSpace5_of_fderiv hfd_i (C v x)]
          fin_cases i
          · simp [C, cast5, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]
          · simp [C, cast5, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]
          · simp [C, cast5, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]
          · simp [C, cast5, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]
          · simp [C, cast5, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]
            ring
  have hcastC (a : E5) : tangentSpaceCastModel (𝓡 5) x (C a x) = a :=
    (cast5 x).apply_symm_apply a
  clear_value u₀ w₀ z₀
  apply (cast5 x).injective
  ext i
  have hrhs : cast5 x (metric5 x (C w₀ x) (C z₀ x) • C u₀ x -
      metric5 x (C u₀ x) (C z₀ x) • C w₀ x) i =
      metric5 x (C w₀ x) (C z₀ x) * u₀ i - metric5 x (C u₀ x) (C z₀ x) * w₀ i := by
    simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      cast5, hcastC]
  rw [hrhs]
  have hchrC2 (u' v' : TangentSpace (𝓡 5) x) :
      tangentSpaceCastModel (𝓡 5) x (christoffel5 x u' v') =
        christoffel5Model x.1 (tangentSpaceCastModel (𝓡 5) x u')
          (tangentSpaceCastModel (𝓡 5) x v') := rfl
  simp only [map_sub, map_add, map_zero, PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply,
    PiLp.smul_apply, smul_eq_mul, hderiv_chr z₀ w₀ u₀, hderiv_chr z₀ u₀ w₀, cast5]
  rw [hchrC2, hchrC2, hchrC2, hchrC2, hcastC, hcastC, metric5_apply, metric5_apply]
  simp only [hcastC]
  fin_cases i <;>
    simp [christoffel5Model_apply, EuclideanSpace.single] <;>
    ring

private lemma cast5_frame5_apply (x : halfSpace5) (i j : Fin 5) :
    (tangentSpaceCastModel (𝓡 5) x (frame5 i x)).ofLp j =
      if i = j then (if i = 4 then 1 else Real.exp (x.1 4)) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [frame5, EuclideanSpace.single]

private lemma hli_frame5 (x : halfSpace5) :
    LinearIndependent ℝ (fun i : Fin 5 ↦ frame5 i x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hci := congrArg (fun v : TangentSpace (𝓡 5) x ↦ cast5 x v i) hc
  simp only [map_zero, map_add, map_smul, Fin.sum_univ_five, PiLp.zero_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hci
  rw [cast5_frame5_apply, cast5_frame5_apply, cast5_frame5_apply, cast5_frame5_apply,
    cast5_frame5_apply] at hci
  fin_cases i
  · norm_num at hci; exact hci
  · norm_num at hci; exact hci
  · norm_num at hci; exact hci
  · norm_num at hci; exact hci
  · norm_num at hci; exact hci

private lemma hsp_frame5 (x : halfSpace5) :
    ⊤ ≤ Submodule.span ℝ (Set.range (fun i : Fin 5 ↦ frame5 i x)) := by
  intro v _
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun i : Fin 5 ↦ if i = 4 then cast5 x v 4 else Real.exp (-x.1 4) * cast5 x v i, ?_⟩
  apply (cast5 x).injective
  ext j
  simp only [Fin.sum_univ_five, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  rw [cast5_frame5_apply, cast5_frame5_apply, cast5_frame5_apply, cast5_frame5_apply,
    cast5_frame5_apply]
  have hexp_cancel (k : Fin 5) :
      Real.exp (-x.1 4) * tangentSpaceCastModel (𝓡 5) x v k * Real.exp (x.1 4) =
      tangentSpaceCastModel (𝓡 5) x v k := by
    calc Real.exp (-x.1 4) * tangentSpaceCastModel (𝓡 5) x v k * Real.exp (x.1 4)
        = (Real.exp (-x.1 4) * Real.exp (x.1 4)) *
            tangentSpaceCastModel (𝓡 5) x v k := by ring
      _ = Real.exp (-x.1 4 + x.1 4) * tangentSpaceCastModel (𝓡 5) x v k := by
          rw [← Real.exp_add]
      _ = tangentSpaceCastModel (𝓡 5) x v k := by simp
  fin_cases j
  · norm_num; exact hexp_cancel 0
  · norm_num; exact hexp_cancel 1
  · norm_num; exact hexp_cancel 2
  · norm_num; exact hexp_cancel 3
  · norm_num

private def frame5Basis (x : halfSpace5) : Module.Basis (Fin 5) ℝ (TangentSpace (𝓡 5) x) :=
  Module.Basis.mk (hli_frame5 x) (hsp_frame5 x)

private lemma frame5Basis_apply (x : halfSpace5) (i : Fin 5) :
    frame5Basis x i = frame5 i x :=
  Module.Basis.mk_apply (hli_frame5 x) (hsp_frame5 x) i

/-- The Ricci tensor of `metric5` is `Ric(u, w) = 4 g_5(u, w)`. -/
theorem ricciTensor_metric5_apply (x : halfSpace5) (u w : TangentSpace (𝓡 5) x) :
    metric5.leviCivitaConnection.ricciTensor x u w = 4 * metric5 x u w := by
  rw [metric5.leviCivitaConnection.ricciTensor_apply,
    LinearMap.trace_eq_matrix_trace ℝ (frame5Basis x), Matrix.trace]
  have hdiag (i : Fin 5) :
      Matrix.diag (LinearMap.toMatrix (frame5Basis x) (frame5Basis x)
        (((metric5.leviCivitaConnection.curvatureTensor x).flip u).flip w)) i =
      metric5 x u w - (frame5Basis x).repr u i * metric5 x (frame5Basis x i) w := by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change (frame5Basis x).repr
      (metric5.leviCivitaConnection.curvatureTensor x (frame5Basis x i) u w) i = _
    rw [frame5Basis_apply, curvatureTensor_metric5_apply, ← frame5Basis_apply]
    simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    ring
  simp only [hdiag, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  have hsum_u :
      (∑ i : Fin 5, (frame5Basis x).repr u i * metric5 x (frame5Basis x i) w) =
      metric5 x u w := by
    have hlin :
        metric5 x (∑ i : Fin 5, (frame5Basis x).repr u i • frame5Basis x i) w =
        ∑ i : Fin 5, (frame5Basis x).repr u i * metric5 x (frame5Basis x i) w := by
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hlin, (frame5Basis x).sum_repr u]
  rw [hsum_u]
  ring

/-- Frame Ricci components: `S(ϱ_i, ϱ_i) = 4` for `0 ≤ i ≤ 3` and `S(ϱ_4, ϱ_4) = -4`. -/
theorem ricciTensor_frame5_diag (x : halfSpace5) :
    metric5.leviCivitaConnection.ricciTensor x (frame5 0 x) (frame5 0 x) = 4 ∧
    metric5.leviCivitaConnection.ricciTensor x (frame5 1 x) (frame5 1 x) = 4 ∧
    metric5.leviCivitaConnection.ricciTensor x (frame5 2 x) (frame5 2 x) = 4 ∧
    metric5.leviCivitaConnection.ricciTensor x (frame5 3 x) (frame5 3 x) = 4 ∧
    metric5.leviCivitaConnection.ricciTensor x (frame5 4 x) (frame5 4 x) = -4 := by
  simp only [ricciTensor_metric5_apply]
  rw [metric5_frame5_spatial (i := 0) (by decide) x,
    metric5_frame5_spatial (i := 1) (by decide) x,
    metric5_frame5_spatial (i := 2) (by decide) x,
    metric5_frame5_spatial (i := 3) (by decide) x,
    metric5_frame5_four x]
  norm_num

/-- Constant scalar curvature `r = 20` of `metric5`. -/
theorem scalarCurvature_metric5 (x : halfSpace5) :
    metric5.scalarCurvature metric5.leviCivitaConnection x = 20 := by
  rw [metric5.scalarCurvature_def,
    show metric5.leviCivitaConnection.ricciTensor x = (4 : ℝ) • (metric5 x).toBilinForm from by
      ext u w; exact ricciTensor_metric5_apply x u w,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self]
  have hrank : Module.finrank ℝ (TangentSpace (𝓡 5) x) = 5 := finrank_euclideanSpace_fin
  rw [hrank]
  norm_num

/-- `lpStructure5` satisfies `HasCanonicalRicciForm`. -/
theorem hasCanonicalRicciForm_lpStructure5 : lpStructure5.HasCanonicalRicciForm := by
  rw [LorentzianAlmostParacontactMetric.hasCanonicalRicciForm_def]
  dsimp only
  intro x u w
  rw [ricciTensor_metric5_apply, scalarCurvature_metric5]
  have hrank : (Module.finrank ℝ E5 : ℝ) = 5 := by simp
  rw [hrank]
  ring

/-- For any constant potential `v(x) = c` and `Λ = -4 σ + 10 ρ`, `(metric5, v, Λ, σ, ρ)` is a
trivial gradient Ricci-Yamabe soliton on `halfSpace5` (verifying Section 4 and Theorem 4.1). -/
theorem isGradientRicciYamabeSoliton_metric5 (c Λ σ ρ : ℝ) (hΛ : Λ = -4 * σ + 10 * ρ) :
    IsGradientRicciYamabeSoliton metric5 (fun _ : halfSpace5 ↦ c) Λ σ ρ := by
  rw [isGradientRicciYamabeSoliton_iff]
  refine ⟨contMDiff_const, fun x u w ↦ ?_⟩
  have hgrad : lorentzGrad metric5 (fun _ : halfSpace5 ↦ c) = 0 := by
    funext y
    apply (metric5.nondegenerate y).1
    intro z
    simp
  have hhess : metric5.hessian (fun _ : halfSpace5 ↦ c) x u w = 0 := by
    rw [metric5.hessian_apply, hgrad]
    have h0 :
        metric5.leviCivitaConnection (0 : Π y : halfSpace5, TangentSpace (𝓡 5) y) x u = 0 := by
      rw [metric5.leviCivitaConnection.zero]; rfl
    rw [h0, map_zero, zero_apply]
  rw [hhess, ricciTensor_metric5_apply, scalarCurvature_metric5, hΛ]
  ring

end Papers.arxiv_2301_02632

end
