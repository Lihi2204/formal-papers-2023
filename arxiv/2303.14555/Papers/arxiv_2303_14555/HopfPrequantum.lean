module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chern, Sadashige Ishida, "Area
   formula for spherical polygons via prequantization", arXiv:2303.14555,
   https://arxiv.org/abs/2303.14555, DOI: https://doi.org/10.1137/23m1565255. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
public import PaperLib.Geometry.Lie.SpinorCover
public import Papers.arxiv_2303_14555.Dihedral
public import Papers.arxiv_2303_14555.PrequantumBundle

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Instances.Sphere
import PaperLib.Geometry.Symplectic.Cohomology

/-!
# The Hopf Prequantum Bundle over the Unit Sphere

This file formalizes the prequantum circle bundle structure of the Hopf fibration `π : S³ → S²`
over the unit sphere equipped with its standard area `2`-form `TauCeti.sphereAreaForm`, following
Albert Chern and Sadashige Ishida, *Area formula for spherical polygons via prequantization*
(`arXiv:2303.14555`). All proofs rely exclusively on standard Lean axioms.

## Main declarations

- **Spherical area `2`-form and non-exactness**:
  `eval₂_sphereAreaForm_eq_det3`, `eval₂_sphereAreaForm_eq_quat`,
  `not_exists_mextDeriv_eq_sphereAreaForm`.
- **Smooth principal `Circle`-bundle structure of `hopfMap`**:
  `contMDiff_hopfMap`, `contMDiff_quatOfCircle`, `contMDiff_mul_sphereQuat`,
  `contMDiff_fiberRatio_comp`, `isSmoothPrincipalCircleBundle_hopfMap`.
- **Hopf prequantum `1`-form and connection/curvature identities**:
  `hopfAmbientOneForm`, `hopfOneForm`, `hopfOneForm_apply`, `hopfOneForm_apply_eq_neg_star_dq`,
  `hopfOneForm_apply_eq_dq_mul_i_star_q`, `hopfOneForm_apply_eq_neg_q_mul_i_star_dq`,
  `isCircleConnectionOneForm_half_hopfOneForm`, `mextDeriv_hopfOneForm`, `isPrequantumBundle_hopf`.
- **Circle angular fundamental theorem of calculus and gauge transformation**:
  `circleExp_pathIntegral_circleAngularForm`, `exists_int_pathIntegral_circleAngularForm_of_eq`,
  `pathIntegral_circleAngularForm_eq_arg`, `pathIntegral_hopfOneForm_smul`.

## Source correspondence

- Spherical area `2`-form and non-exactness (`main.tex:316–318, 344–345, 1258–1261`):
  `eval₂_sphereAreaForm_eq_det3`, `eval₂_sphereAreaForm_eq_quat`,
  `not_exists_mextDeriv_eq_sphereAreaForm`.
- Hopf principal circle bundle (`\label{sec:HopfFibration}`, `main.tex:415–426`):
  `contMDiff_hopfMap`, `contMDiff_quatOfCircle`, `isSmoothPrincipalCircleBundle_hopfMap`.
- Hopf prequantum `1`-form (`\label{eq:Hopf1Form}`, `main.tex:431–443`): `hopfOneForm`,
  `hopfOneForm_apply`, `hopfOneForm_apply_eq_neg_star_dq`,
  `hopfOneForm_apply_eq_dq_mul_i_star_q`, `hopfOneForm_apply_eq_neg_q_mul_i_star_dq`,
  `isCircleConnectionOneForm_half_hopfOneForm`.
- Prequantum curvature identity `dα = π^* σ` (`\label{prop:HopfPrequantum}`,
  `main.tex:449–454, 1256–1297`): `mextDeriv_hopfOneForm`, `isPrequantumBundle_hopf`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_14555

open Metric Quaternion Set TauCeti TopologicalSpace MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

attribute [local instance] finrank_real_complex_fact'
  Quaternion.fact_finrank_real_eq_three_add_one

private local instance instFactFinrankEuclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "S³" => Metric.sphere (0 : ℍ[ℝ]) 1

/-! ### 1. Spherical area `2`-form in quaternion coordinates and non-exactness -/

/-- Evaluation of `TauCeti.sphereAreaForm` at `p ∈ S²` agrees with the scalar triple product
`det3` applied to `p` and the ambient differentials of `v` and `w`. -/
theorem eval₂_sphereAreaForm_eq_det3 (p : S²) (v w : TangentSpace (𝓡 2) p) :
    SmoothBundleForm.eval₂ TauCeti.sphereAreaForm p v w =
      det3 p.1 (mvfderiv (𝓡 2) Subtype.val p v) (mvfderiv (𝓡 2) Subtype.val p w) := by
  rw [TauCeti.eval₂_sphereAreaForm, det3_def, PiLp.inner_apply, Fin.sum_univ_three,
    Matrix.vec3_dotProduct]
  simp [mul_comm, add_assoc]

/-- Pure-quaternion expression `σ_p(v, w) = -(1 / 2) Re(p Im(dp(v) dp(w) - dp(w) dp(v)))` for
the standard spherical area `2`-form `TauCeti.sphereAreaForm`. -/
theorem eval₂_sphereAreaForm_eq_quat (p : S²) (v w : TangentSpace (𝓡 2) p) :
    SmoothBundleForm.eval₂ TauCeti.sphereAreaForm p v w =
      -(1 / 2 : ℝ) * (vecToImQuat p.1 *
        (vecToImQuat (mvfderiv (𝓡 2) Subtype.val p v) *
          vecToImQuat (mvfderiv (𝓡 2) Subtype.val p w) -
        vecToImQuat (mvfderiv (𝓡 2) Subtype.val p w) *
          vecToImQuat (mvfderiv (𝓡 2) Subtype.val p v)).im).re := by
  rw [eval₂_sphereAreaForm_eq_det3]
  set dv : EuclideanSpace ℝ (Fin 3) := mvfderiv (𝓡 2) Subtype.val p v
  set dw : EuclideanSpace ℝ (Fin 3) := mvfderiv (𝓡 2) Subtype.val p w
  rw [det3_def, PiLp.inner_apply, Fin.sum_univ_three]
  simp [vecToImQuat_apply, cross_apply]
  ring

/-- The standard area `2`-form `TauCeti.sphereAreaForm` on `S²` is not the exterior derivative
of any global smooth `1`-form on `S²`. -/
theorem not_exists_mextDeriv_eq_sphereAreaForm :
    ¬ ∃ α : SmoothForm (𝓡 2) S² ℝ 1,
      TauCeti.mextDeriv α.1 = TauCeti.sphereAreaForm.1 := by
  rintro ⟨α, hα⟩
  apply TauCeti.sphereAreaForm_notMem_exactForms
  rw [exactForms_succ, LinearMap.mem_range]
  exact ⟨α, Subtype.ext ((mextDerivₗ_apply (𝓡 2) 1 α).trans hα)⟩

/-! ### 2. Smoothness and `IsSmoothPrincipalCircleBundle` for the Hopf fibration -/

private def starQuatCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := Quaternion.star_smul }

private lemma starQuatCLM_apply (q : ℍ[ℝ]) : starQuatCLM q = star q := rfl

private def imQuatToVecCLM : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  imQuatToVec.toContinuousLinearMap

private lemma imQuatToVecCLM_apply (q : ℍ[ℝ]) : imQuatToVecCLM q = imQuatToVec q := rfl

private def ofComplexQuatCLM : ℂ →L[ℝ] ℍ[ℝ] :=
  Quaternion.ofComplex.toLinearMap.toContinuousLinearMap

private lemma ofComplexQuatCLM_apply (z : ℂ) : ofComplexQuatCLM z = Quaternion.ofComplex z :=
  rfl

private def quatToComplexCLM : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun q := (q.re : ℂ) + (q.imI : ℂ) * Complex.I
      map_add' p q := by simp; ring
      map_smul' r q := by simp; ring }

private lemma quatToComplexCLM_apply (q : ℍ[ℝ]) :
    quatToComplexCLM q = (q.re : ℂ) + (q.imI : ℂ) * Complex.I := rfl

/-- The Hopf bundle projection `hopfMap : S³ → S²` is `C^k` for every smoothness `k`. -/
theorem contMDiff_hopfMap {k : ℕ∞ω} : ContMDiff (𝓡 3) (𝓡 2) k hopfMap := by
  let F : ℍ[ℝ] → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ imQuatToVecCLM (q * ⟨0, 1, 0, 0⟩ * starQuatCLM q)
  have hF : ContDiff ℝ k F :=
    imQuatToVecCLM.contDiff.comp ((contDiff_id.mul contDiff_const).mul starQuatCLM.contDiff)
  have hmem (q : S³) : F q.1 ∈ S² := by
    dsimp only [F, imQuatToVecCLM_apply, starQuatCLM_apply]
    rw [← coe_hopfMap]
    exact (hopfMap q).2
  have hcod : hopfMap = Set.codRestrict (fun q : S³ ↦ F q.1) S² hmem :=
    funext fun q ↦ Subtype.ext (coe_hopfMap q)
  rw [hcod]
  exact ContMDiff.codRestrict_sphere (n := 2)
    (hF.contMDiff.comp (contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3))) hmem

/-- The embedding `quatOfCircle : Circle → S³` is `C^k` for every smoothness `k`. -/
theorem contMDiff_quatOfCircle {k : ℕ∞ω} : ContMDiff (𝓡 1) (𝓡 3) k quatOfCircle := by
  have hmem (u : Circle) : ofComplexQuatCLM (u : ℂ) ∈ S³ := by
    rw [ofComplexQuatCLM_apply, ← coe_quatOfCircle]
    exact (quatOfCircle u).2
  have hcod : quatOfCircle = Set.codRestrict (fun u : Circle ↦ ofComplexQuatCLM (u : ℂ)) S³ hmem :=
    funext fun u ↦ Subtype.ext (coe_quatOfCircle u)
  rw [hcod]
  exact ContMDiff.codRestrict_sphere (n := 3)
    (ofComplexQuatCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))) hmem

/-- Group multiplication on the unit quaternion sphere `S³` is `C^k` for every smoothness `k`. -/
theorem contMDiff_mul_sphereQuat {k : ℕ∞ω} :
    ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) k (fun p : S³ × S³ ↦ p.1 * p.2) := by
  let mulQ : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] := fun p ↦ p.1 * p.2
  have hmulQ : ContDiff ℝ k mulQ := contDiff_fst.mul contDiff_snd
  have hamb : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) k (fun p : S³ × S³ ↦ p.1.1 * p.2.1) :=
    hmulQ.contMDiff.comp
      (((contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3)).comp contMDiff_fst).prodMk_space
        ((contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3)).comp contMDiff_snd))
  have hmem (p : S³ × S³) : p.1.1 * p.2.1 ∈ S³ := by
    rw [← Metric.unitSphere.coe_mul]
    exact (p.1 * p.2).2
  have hcod : (fun p : S³ × S³ ↦ p.1 * p.2) =
      Set.codRestrict (fun p : S³ × S³ ↦ p.1.1 * p.2.1) S³ hmem :=
    funext fun p ↦ Subtype.ext (Metric.unitSphere.coe_mul p.1 p.2)
  rw [hcod]
  exact ContMDiff.codRestrict_sphere (n := 3) hamb hmem

/-- Smoothness of `fiberRatio (f₁ x) (f₂ x)` for two `C^k` maps into `S³` projecting to the same
base map in `S²`. -/
theorem contMDiff_fiberRatio_comp
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {k : ℕ∞ω} [IsManifold IM k M] {f₁ f₂ : M → S³}
    (hf₁ : ContMDiff IM (𝓡 3) k f₁) (hf₂ : ContMDiff IM (𝓡 3) k f₂)
    (hπ : ∀ x, hopfMap (f₁ x) = hopfMap (f₂ x)) :
    ContMDiff IM (𝓡 1) k (fun x ↦ fiberRatio (f₁ x) (f₂ x) (hπ x)) := by
  let mulQ : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] := fun p ↦ p.1 * p.2
  have hmulQ : ContDiff ℝ k mulQ := contDiff_fst.mul contDiff_snd
  let g : M → ℂ := fun x ↦ quatToComplexCLM (starQuatCLM (f₂ x).1 * (f₁ x).1)
  have hg : ContMDiff IM 𝓘(ℝ, ℂ) k g :=
    quatToComplexCLM.contDiff.contMDiff.comp (hmulQ.contMDiff.comp
      ((starQuatCLM.contDiff.contMDiff.comp
        ((contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3)).comp hf₂)).prodMk_space
        ((contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3)).comp hf₁)))
  have hmem (x : M) : g x ∈ sphere (0 : ℂ) 1 := by
    simpa [g, quatToComplexCLM_apply, starQuatCLM_apply] using
      star_mul_re_add_imI_mem_sphere_of_hopfMap_eq (hπ x)
  have hcod : (fun x ↦ fiberRatio (f₁ x) (f₂ x) (hπ x)) =
      Set.codRestrict g (sphere (0 : ℂ) 1) hmem :=
    funext fun x ↦ Subtype.ext (coe_fiberRatio (f₁ x) (f₂ x) (hπ x))
  rw [hcod]
  exact ContMDiff.codRestrict_sphere (n := 1) hg hmem

private lemma contMDiffOn_sphere_of_smul_eq
    {EM HM M E : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {U : Set M} {s : M → sphere (0 : E) 1} {g : M → E}
    (hg : ContMDiffOn IM 𝓘(ℝ, E) ∞ g U)
    (hscale : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ g x = r • (s x : E)) :
    ContMDiffOn IM (𝓡 n) ∞ s U := by
  classical
  let O : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let gO : M → O := fun x ↦
    if hx : g x ≠ 0 then ⟨g x, hx⟩ else ⟨(s x : E), ne_zero_of_mem_unit_sphere (s x)⟩
  have hg_ne : ∀ x ∈ U, g x ≠ 0 := fun x hx ↦ by
    obtain ⟨r, hr, hgx⟩ := hscale x hx
    rw [hgx]
    exact smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere (s x))
  have hgO_val : ∀ x ∈ U, (gO x : E) = g x := fun x hx ↦ by
    dsimp only [gO]
    rw [dite_eq_left_of_eq_true (eq_true (hg_ne x hx))]
  have hgO_coe : ContMDiffOn IM 𝓘(ℝ, E) ∞ (Subtype.val ∘ gO) U :=
    hg.congr fun x hx ↦ hgO_val x hx
  have hgO : ContMDiffOn IM 𝓘(ℝ, E) ∞ gO U :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff O gO U).mp hgO_coe
  refine ((TauCeti.contMDiff_normalize_sphere (E := E) (n := n) (m := ∞)).comp_contMDiffOn
    hgO).congr fun x hx ↦ ?_
  obtain ⟨r, hr, hgx⟩ := hscale x hx
  apply Subtype.ext
  change (s x : E) = NormedSpace.normalize (gO x : E)
  rw [hgO_val x hx, hgx, NormedSpace.normalize_smul_of_pos hr,
    NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (s x).2)]

private lemma contMDiff_hopfCircleAction_smul {k : ℕ∞ω} :
    ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) k
      (fun p : Circle × S³ ↦ hopfCircleAction.smul p.1 p.2) := by
  have heq : (fun p : Circle × S³ ↦ hopfCircleAction.smul p.1 p.2) =
      fun p : Circle × S³ ↦ p.2 * quatOfCircle p.1⁻¹ :=
    funext fun p ↦ hopfCircleAction_smul_def p.1 p.2
  have hinv : ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 1) k (fun p : Circle × S³ ↦ p.1⁻¹) :=
    (contMDiff_inv (I := 𝓡 1) (G := Circle) (n := k)).comp contMDiff_fst
  rw [heq]
  exact contMDiff_mul_sphereQuat.comp (contMDiff_snd.prodMk (contMDiff_quatOfCircle.comp hinv))

/-- The Hopf fibration `hopfMap : S³ → S²` with action `hopfCircleAction` is a smooth principal
`Circle`-bundle. -/
theorem isSmoothPrincipalCircleBundle_hopfMap :
    IsSmoothPrincipalCircleBundle (𝓡 3) (𝓡 2) hopfCircleAction hopfMap where
  contMDiff_proj := contMDiff_hopfMap
  contMDiff_smul := contMDiff_hopfCircleAction_smul
  proj_smul := hopfMap_smul
  fiber_iff _ _ := hopfMap_eq_iff
  smul_eq_self _ _ h := hopfCircleAction_smul_eq_self.mp h
  exists_local_section x := by
    classical
    by_cases hx : sphereI ≠ -x
    · refine ⟨{-sphereI}ᶜ, isOpen_compl_singleton, ?_,
        fun y ↦ if hy : sphereI ≠ -y then dihedralSphere sphereI y hy else 1, ?_, ?_⟩
      · intro hxeq
        rw [Set.mem_singleton_iff] at hxeq
        exact hx (by rw [hxeq, neg_neg])
      · let g : S² → ℍ[ℝ] := fun y ↦ 1 - vecToImQuat y.1 * vecToImQuat sphereI.1
        have hg : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ g {-sphereI}ᶜ := by
          have hDiff : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) ↦
              (1 : ℍ[ℝ]) - vecToImQuat.toContinuousLinearMap v * vecToImQuat sphereI.1) :=
            contDiff_const.sub (vecToImQuat.toContinuousLinearMap.contDiff.mul contDiff_const)
          exact (hDiff.contMDiff.comp (contMDiff_coe_sphere (n := 2))).contMDiffOn
        refine contMDiffOn_sphere_of_smul_eq hg fun y hy ↦ ?_
        have hy' : sphereI ≠ -y :=
          fun h ↦ hy (Set.mem_singleton_iff.mpr (by rw [h, neg_neg]))
        refine ⟨Real.sqrt (2 * (1 + ⟪sphereI.1, y.1⟫_ℝ)),
          Real.sqrt_pos.mpr (by linarith [one_add_inner_pos_of_ne_neg hy']), ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true hy')]
        exact (sqrt_two_mul_dihedralSphere hy').symm
      · intro y hy
        have hy' : sphereI ≠ -y :=
          fun h ↦ hy (Set.mem_singleton_iff.mpr (by rw [h, neg_neg]))
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hy')]
        simpa using hopfMap_dihedralSphere_mul hy' hopfMap_one
    · push Not at hx
      refine ⟨{sphereI}ᶜ, isOpen_compl_singleton, ?_,
        fun y ↦ if hy : -sphereI ≠ -y then dihedralSphere (-sphereI) y hy * quatJSphere else 1,
        ?_, ?_⟩
      · intro hxeq
        rw [Set.mem_singleton_iff] at hxeq
        exact self_ne_neg sphereI (hx.trans (congrArg Neg.neg hxeq))
      · let g : S² → ℍ[ℝ] :=
          fun y ↦ (1 - vecToImQuat y.1 * vecToImQuat (-sphereI).1) * quatJSphere.1
        have hg : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ g {sphereI}ᶜ := by
          have hDiff : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) ↦
              ((1 : ℍ[ℝ]) - vecToImQuat.toContinuousLinearMap v *
                vecToImQuat (-sphereI).1) * quatJSphere.1) :=
            (contDiff_const.sub
              (vecToImQuat.toContinuousLinearMap.contDiff.mul contDiff_const)).mul contDiff_const
          exact (hDiff.contMDiff.comp (contMDiff_coe_sphere (n := 2))).contMDiffOn
        refine contMDiffOn_sphere_of_smul_eq hg fun y hy ↦ ?_
        have hy' : -sphereI ≠ -y :=
          fun h ↦ hy (Set.mem_singleton_iff.mpr (neg_injective h).symm)
        refine ⟨Real.sqrt (2 * (1 + ⟪(-sphereI).1, y.1⟫_ℝ)),
          Real.sqrt_pos.mpr (by linarith [one_add_inner_pos_of_ne_neg hy']), ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true hy'), Metric.unitSphere.coe_mul, ← smul_mul_assoc,
          sqrt_two_mul_dihedralSphere hy']
      · intro y hy
        have hy' : -sphereI ≠ -y :=
          fun h ↦ hy (Set.mem_singleton_iff.mpr (neg_injective h).symm)
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hy')]
        exact hopfMap_dihedralSphere_mul hy' hopfMap_quatJSphere
  exists_divMap U _ s hs hπs := by
    classical
    let f : S³ → ℂ := fun q ↦ quatToComplexCLM (starQuatCLM q.1 * (s (hopfMap q)).1)
    let d : S³ → Circle := fun q ↦ if hq : f q ∈ sphere (0 : ℂ) 1 then ⟨f q, hq⟩ else 1
    have hf_mem : ∀ q ∈ hopfMap ⁻¹' U, f q ∈ sphere (0 : ℂ) 1 := fun q hq ↦ by
      simpa [f, quatToComplexCLM_apply, starQuatCLM_apply] using
        star_mul_re_add_imI_mem_sphere_of_hopfMap_eq (hπs (hopfMap q) hq)
    have hd_val : ∀ q ∈ hopfMap ⁻¹' U, (d q : ℂ) = f q := fun q hq ↦ by
      have hd_sub : d q = ⟨f q, hf_mem q hq⟩ :=
        dite_eq_left_of_eq_true (eq_true (hf_mem q hq))
      exact congrArg Subtype.val hd_sub
    refine ⟨d, ?_, fun q hq ↦ ?_⟩
    · let mulQ : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] := fun p ↦ p.1 * p.2
      have hmulQ : ContDiff ℝ ∞ mulQ := contDiff_fst.mul contDiff_snd
      have hs_comp : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (s ∘ hopfMap) (hopfMap ⁻¹' U) :=
        hs.comp contMDiff_hopfMap.contMDiffOn (fun _ hq ↦ hq)
      have hprod : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
          (fun q : S³ ↦ starQuatCLM q.1 * (s (hopfMap q)).1) (hopfMap ⁻¹' U) :=
        hmulQ.contMDiff.comp_contMDiffOn
          (((starQuatCLM.contDiff.contMDiff.comp
            (contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3))).contMDiffOn).prodMk_space
            ((contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3)).comp_contMDiffOn hs_comp))
      have hf_smooth : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f (hopfMap ⁻¹' U) :=
        quatToComplexCLM.contDiff.contMDiff.comp_contMDiffOn hprod
      exact contMDiffOn_sphere_of_smul_eq (n := 1) hf_smooth fun q hq ↦
        ⟨1, one_pos, by rw [hd_val q hq, one_smul]⟩
    · have hd_eq : d q = fiberRatio (s (hopfMap q)) q (hπs (hopfMap q) hq) :=
        Subtype.ext ((hd_val q hq).trans (coe_fiberRatio _ _ _).symm)
      rw [hd_eq, hopfCircleAction_smul_fiberRatio]

/-! ### 3. The Hopf `1`-form `hopfOneForm` and its four quaternion expressions -/

private def hopfAmbientLinear : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun q :=
    { toFun v := 2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star q * v).re
      map_add' u v := by simp [mul_add]
      map_smul' r v := by simp; ring }
  map_add' p q := by ext v; simp [star_add, mul_add, add_mul]
  map_smul' r q := by ext v; simp; ring

private def hopfAmbientCLM : ℍ[ℝ] →L[ℝ] (ℍ[ℝ] [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun q := ContinuousAlternatingMap.ofSubsingleton ℝ ℍ[ℝ] ℝ (0 : Fin 1)
        (hopfAmbientLinear q).toContinuousLinearMap
      map_add' p q := by ext v; simp [hopfAmbientLinear]; ring
      map_smul' r q := by ext v; simp [hopfAmbientLinear] }

private lemma hopfAmbientCLM_apply (q : ℍ[ℝ]) (v : Fin 1 → ℍ[ℝ]) :
    hopfAmbientCLM q v = 2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star q * v 0).re := rfl

/-- The linear ambient `1`-form `(q, v) ↦ 2 Re(i q̄ v)` on `ℍ[ℝ]` whose pullback to `S³` is
`hopfOneForm`. -/
def hopfAmbientOneForm : SmoothForm 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ] ℝ 1 :=
  ⟨hopfAmbientCLM,
    ((isSmoothForm_modelSpace_iff (E := ℍ[ℝ]) (F := ℝ) (n := ∞) (k := 1)).mpr
      hopfAmbientCLM.contDiff).mem_smoothBundleForms⟩

/-- The Hopf prequantum `1`-form `α = 2 Re(i q̄ dq)` on `S³`, defined as the smooth pullback of
`hopfAmbientOneForm` along `Subtype.val : S³ → ℍ[ℝ]`. -/
def hopfOneForm : SmoothForm (𝓡 3) S³ ℝ 1 :=
  SmoothForm.mpullback Subtype.val contMDiff_coe_sphere hopfAmbientOneForm

/-- Unfolding identity for `hopfOneForm`. -/
theorem hopfOneForm_def :
    hopfOneForm = SmoothForm.mpullback Subtype.val contMDiff_coe_sphere hopfAmbientOneForm := by
  rfl

/-- First quaternion formula `α = 2 Re(i q̄ dq)` for `hopfOneForm`. -/
@[simp]
theorem hopfOneForm_apply (q : S³) (v : Fin 1 → TangentSpace (𝓡 3) q) :
    hopfOneForm.1 q v =
      2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star q.1 * mvfderiv (𝓡 3) Subtype.val q (v 0)).re := by
  rw [hopfOneForm_def, SmoothForm.mpullback_apply]
  rfl

private lemma re_mul_comm_quat (x y : ℍ[ℝ]) : (x * y).re = (y * x).re := by
  simp only [Quaternion.re_mul]; ring

/-- Second quaternion formula `α = -2 Re(dq̄ q i)` for `hopfOneForm` on `S³`. -/
theorem hopfOneForm_apply_eq_neg_star_dq (q : S³) (v : Fin 1 → TangentSpace (𝓡 3) q) :
    hopfOneForm.1 q v =
      -2 * (star (mvfderiv (𝓡 3) Subtype.val q (v 0)) * q.1 * (⟨0, 1, 0, 0⟩ : ℍ[ℝ])).re := by
  set dq := mvfderiv (𝓡 3) Subtype.val q (v 0)
  have hskew : star q.1 * dq = -(star dq * q.1) := by
    have hst := Quaternion.star_eq_neg.mpr
      (Quaternion.re_star_mul_mvfderiv_subtypeVal_sphere q (v 0))
    rw [star_mul, star_star] at hst
    exact neg_eq_iff_eq_neg.mp hst.symm
  rw [hopfOneForm_apply, mul_assoc, re_mul_comm_quat (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) (star q.1 * dq),
    hskew, neg_mul, Quaternion.re_neg]
  ring

/-- Third quaternion formula `α = 2 Re(dq i q̄)` for `hopfOneForm` on `S³`. -/
theorem hopfOneForm_apply_eq_dq_mul_i_star_q (q : S³) (v : Fin 1 → TangentSpace (𝓡 3) q) :
    hopfOneForm.1 q v =
      2 * (mvfderiv (𝓡 3) Subtype.val q (v 0) * (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star q.1).re := by
  rw [hopfOneForm_apply, re_mul_comm_quat, mul_assoc]

/-- Fourth quaternion formula `α = -2 Re(q i dq̄)` for `hopfOneForm` on `S³`. -/
theorem hopfOneForm_apply_eq_neg_q_mul_i_star_dq (q : S³) (v : Fin 1 → TangentSpace (𝓡 3) q) :
    hopfOneForm.1 q v =
      -2 * (q.1 * (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star (mvfderiv (𝓡 3) Subtype.val q (v 0))).re := by
  rw [hopfOneForm_apply_eq_neg_star_dq, mul_assoc, re_mul_comm_quat]

/-! ### 4. Connection `1`-form property and prequantum curvature `dα = π^* σ` -/

private lemma mpullback_smul_hopfOneForm (u : Circle) :
    SmoothForm.mpullback (fun q : S³ ↦ hopfCircleAction.smul u q)
      (isSmoothPrincipalCircleBundle_hopfMap.contMDiff_smul.comp
        (contMDiff_const.prodMk contMDiff_id)) hopfOneForm = hopfOneForm := by
  apply Subtype.ext; ext q v
  rw [SmoothForm.mpullback_apply, hopfOneForm_apply, hopfOneForm_apply]
  set w : ℍ[ℝ] := (quatOfCircle u⁻¹).1
  let Rw : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip w
  have hcomp_eq : Subtype.val ∘ (fun x : S³ ↦ hopfCircleAction.smul u x) = Rw ∘ Subtype.val :=
    funext fun x ↦ by simp [Rw, w, hopfCircleAction_smul_def]
  have hsmul_diff : MDifferentiableAt (𝓡 3) (𝓡 3) (fun x : S³ ↦ hopfCircleAction.smul u x) q :=
    ((isSmoothPrincipalCircleBundle_hopfMap.contMDiff_smul.comp
      (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)).mdifferentiableAt one_ne_zero
  have hcoe_diff (x : S³) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) Subtype.val x :=
    (contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3) (m := 1)).mdifferentiableAt one_ne_zero
  have hd : mvfderiv (𝓡 3) Subtype.val (hopfCircleAction.smul u q)
      (mfderiv (𝓡 3) (𝓡 3) (fun x : S³ ↦ hopfCircleAction.smul u x) q (v 0)) =
      mvfderiv (𝓡 3) Subtype.val q (v 0) * w := by
    rw [← mvfderiv_comp_apply q (hcoe_diff _) hsmul_diff, hcomp_eq,
      ContinuousLinearMap.mvfderiv_comp_apply Rw (hcoe_diff q)]
    rfl
  rw [hd, hopfCircleAction_smul_def, Metric.unitSphere.coe_mul, star_mul]
  have hw_sq : (u⁻¹ : ℂ).re ^ 2 + (u⁻¹ : ℂ).im ^ 2 = 1 := Circle.re_sq_add_im_sq u⁻¹
  have hw_mk : (quatOfCircle u⁻¹).1 = ⟨(u⁻¹ : ℂ).re, (u⁻¹ : ℂ).im, 0, 0⟩ := coe_quatOfCircle_mk u⁻¹
  set dq := mvfderiv (𝓡 3) Subtype.val q (v 0)
  change 2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * (star (quatOfCircle u⁻¹).1 * star q.1) *
      (dq * (quatOfCircle u⁻¹).1)).re =
    2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star q.1 * dq).re
  rw [hw_mk]
  simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  linear_combination
    2 * (-(q.1.re * dq.imI) + q.1.imI * dq.re + q.1.imJ * dq.imK - q.1.imK * dq.imJ) * hw_sq

private lemma mvfderiv_circleFundamentalField_hopf (q : S³) :
    mvfderiv (𝓡 3) Subtype.val q (circleFundamentalField (𝓡 3) hopfCircleAction q) =
      -(q.1 * (⟨0, 1, 0, 0⟩ : ℍ[ℝ])) := by
  let γ : ℝ → S³ := fun θ ↦ hopfCircleAction.smul (Circle.exp θ) q
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 :=
    ((contMDiff_circleExp_smul isSmoothPrincipalCircleBundle_hopfMap.contMDiff_smul q).of_le
      (by simp)).mdifferentiableAt one_ne_zero
  have hγ0 : γ 0 = q := by
    dsimp only [γ]
    rw [Circle.exp_zero]
    exact hopfCircleAction.one_smul q
  have hcast {q₁ q₂ : S³} (hq : q₁ = q₂) (v₁ : TangentSpace (𝓡 3) q₁)
      (v₂ : TangentSpace (𝓡 3) q₂) (hv : (v₁ : EuclideanSpace ℝ (Fin 3)) = v₂) :
      mvfderiv (𝓡 3) Subtype.val q₁ v₁ = mvfderiv (𝓡 3) Subtype.val q₂ v₂ := by
    subst hq; subst hv; rfl
  have hd₁ : HasDerivAt (Subtype.val ∘ γ)
      (mvfderiv (𝓡 3) Subtype.val (γ 0) (Manifold.curveVelocity (𝓡 3) γ 0)) 0 :=
    Manifold.hasDerivAt_comp_curve
      ((contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3) (m := 1)).mdifferentiableAt one_ne_zero)
      (Manifold.hasMFDerivAt_curveVelocity hγ_diff)
  have hfun : Subtype.val ∘ γ =
      fun θ : ℝ ↦ Real.cos θ • q.1 - Real.sin θ • (q.1 * (⟨0, 1, 0, 0⟩ : ℍ[ℝ])) := by
    funext θ
    change (hopfCircleAction.smul (Circle.exp θ) q).1 = _
    rw [coe_hopfCircleAction_smul_exp]
    ext <;> simp <;> ring
  have hd₂ : HasDerivAt (Subtype.val ∘ γ) (-(q.1 * (⟨0, 1, 0, 0⟩ : ℍ[ℝ]))) 0 := by
    rw [hfun]
    have hc : HasDerivAt (fun θ : ℝ ↦ Real.cos θ • q.1) ((-Real.sin 0) • q.1) 0 :=
      (Real.hasDerivAt_cos 0).smul_const q.1
    have hs : HasDerivAt (fun θ : ℝ ↦ Real.sin θ • (q.1 * (⟨0, 1, 0, 0⟩ : ℍ[ℝ])))
        (Real.cos 0 • (q.1 * (⟨0, 1, 0, 0⟩ : ℍ[ℝ]))) 0 :=
      (Real.hasDerivAt_sin 0).smul_const (q.1 * (⟨0, 1, 0, 0⟩ : ℍ[ℝ]))
    exact (hc.fun_sub hs).congr_deriv (by simp)
  exact (hcast hγ0.symm _ _ (circleFundamentalField_def (𝓡 3) hopfCircleAction q)).trans
    (hd₁.unique hd₂)

/-- Half the Hopf `1`-form `(1 / 2) • hopfOneForm` is a `Circle`-connection `1`-form on `S³`
for `hopfCircleAction`. -/
theorem isCircleConnectionOneForm_half_hopfOneForm :
    IsCircleConnectionOneForm (𝓡 3) isSmoothPrincipalCircleBundle_hopfMap.contMDiff_smul
      ((1 / 2 : ℝ) • hopfOneForm) where
  mpullback_smul u := by rw [map_smul, mpullback_smul_hopfOneForm]
  apply_circleFundamentalField q := by
    change ((1 / 2 : ℝ) • hopfOneForm).1 q
        ![circleFundamentalField (𝓡 3) hopfCircleAction q] = 1
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, hopfOneForm_apply]
    simp only [Matrix.cons_val_zero, mvfderiv_circleFundamentalField_hopf]
    have hnorm : q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp q.2
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, h, mul_one]
    simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg]
    linear_combination hnorm

private lemma vecToImQuat_mvfderiv_hopfMap (q : S³) (u : TangentSpace (𝓡 3) q) :
    vecToImQuat (mvfderiv (𝓡 2) Subtype.val (hopfMap q) (mfderiv (𝓡 3) (𝓡 2) hopfMap q u)) =
      mvfderiv (𝓡 3) Subtype.val q u * (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star q.1 +
        q.1 * (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star (mvfderiv (𝓡 3) Subtype.val q u) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] := vecToImQuat.toContinuousLinearMap
  let hopfConj : ℍ[ℝ] → ℍ[ℝ] :=
    ((fun y : ℍ[ℝ] ↦ y) * fun _ ↦ (⟨0, 1, 0, 0⟩ : ℍ[ℝ])) * ⇑starQuatCLM
  have hd_id : HasFDerivAt (fun y : ℍ[ℝ] ↦ y) (ContinuousLinearMap.id ℝ ℍ[ℝ]) q.1 :=
    hasFDerivAt_id q.1
  have hd_cst : HasFDerivAt (fun _ : ℍ[ℝ] ↦ (⟨0, 1, 0, 0⟩ : ℍ[ℝ]))
      (0 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) q.1 := hasFDerivAt_const (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) q.1
  have hd_conj : HasFDerivAt hopfConj _ q.1 :=
    (hd_id.mul' hd_cst).mul' (starQuatCLM.hasFDerivAt (x := q.1))
  have hhopf : MDifferentiableAt (𝓡 3) (𝓡 2) hopfMap q :=
    (contMDiff_hopfMap (k := 1)).mdifferentiableAt one_ne_zero
  have hcoe₂ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val (hopfMap q) :=
    (contMDiff_coe_sphere (n := 2) (m := 1)).mdifferentiableAt one_ne_zero
  have hcoe₃ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) Subtype.val q :=
    (contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3) (m := 1)).mdifferentiableAt one_ne_zero
  have hcomp_eq : L ∘ Subtype.val ∘ hopfMap = hopfConj ∘ Subtype.val :=
    funext fun x ↦ vecToImQuat_hopfMap x
  change L (mvfderiv (𝓡 2) Subtype.val (hopfMap q) (mfderiv (𝓡 3) (𝓡 2) hopfMap q u)) = _
  rw [← ContinuousLinearMap.mvfderiv_comp_apply L hcoe₂,
    ← mvfderiv_comp_apply q (L.differentiableAt.mdifferentiableAt.comp _ hcoe₂) hhopf,
    show (L ∘ Subtype.val) ∘ hopfMap = L ∘ Subtype.val ∘ hopfMap from rfl, hcomp_eq,
    mvfderiv_comp_apply q hd_conj.differentiableAt.mdifferentiableAt hcoe₃,
    mvfderiv_eq_fderiv, hd_conj.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    Pi.mul_apply, smul_zero, zero_add, smul_eq_mul, starQuatCLM_apply]
  exact add_comm _ _

/-- Exterior derivative identity `dα = π^* σ` for `hopfOneForm` and `TauCeti.sphereAreaForm`. -/
theorem mextDeriv_hopfOneForm :
    TauCeti.mextDeriv hopfOneForm.1 =
      (SmoothForm.mpullback hopfMap contMDiff_hopfMap TauCeti.sphereAreaForm).1 := by
  rw [← mextDerivₗ_apply (𝓡 3) 1 hopfOneForm, hopfOneForm_def, SmoothForm.mextDerivₗ_mpullback]
  ext q v
  have hv_pair : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv_pair, SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
  have hlhs_eval : (mextDerivₗ 𝓘(ℝ, ℍ[ℝ]) 1 hopfAmbientOneForm).1 q.1
      (fun i ↦ mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) Subtype.val q (![v 0, v 1] i)) =
      2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star (mvfderiv (𝓡 3) Subtype.val q (v 0)) *
          mvfderiv (𝓡 3) Subtype.val q (v 1)).re -
        2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star (mvfderiv (𝓡 3) Subtype.val q (v 1)) *
          mvfderiv (𝓡 3) Subtype.val q (v 0)).re := by
    rw [mextDerivₗ_apply, TauCeti.mextDeriv_eq_extDeriv]
    change extDeriv hopfAmbientCLM q.1
      (fun i : Fin 2 ↦ mvfderiv (𝓡 3) Subtype.val q (![v 0, v 1] i)) = _
    rw [show (fun i : Fin 2 ↦ mvfderiv (𝓡 3) Subtype.val q (![v 0, v 1] i)) =
        ![mvfderiv (𝓡 3) Subtype.val q (v 0), mvfderiv (𝓡 3) Subtype.val q (v 1)] from
      funext fun i ↦ by fin_cases i <;> rfl]
    rw [ContinuousLinearMap.extDeriv_eq, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair,
      hopfAmbientCLM_apply, hopfAmbientCLM_apply]
  have hrhs_eval : TauCeti.sphereAreaForm.1 (hopfMap q)
      (fun i ↦ mfderiv (𝓡 3) (𝓡 2) hopfMap q (![v 0, v 1] i)) =
      SmoothBundleForm.eval₂ TauCeti.sphereAreaForm (hopfMap q)
        (mfderiv (𝓡 3) (𝓡 2) hopfMap q (v 0)) (mfderiv (𝓡 3) (𝓡 2) hopfMap q (v 1)) := by
    rw [SmoothBundleForm.eval₂_apply]
    exact congrArg (TauCeti.sphereAreaForm.1 (hopfMap q)) (funext fun i ↦ by fin_cases i <;> rfl)
  rw [hlhs_eval, hrhs_eval, eval₂_sphereAreaForm_eq_quat, vecToImQuat_hopfMap,
    vecToImQuat_mvfderiv_hopfMap, vecToImQuat_mvfderiv_hopfMap]
  set ξ := star q.1 * mvfderiv (𝓡 3) Subtype.val q (v 0)
  set η := star q.1 * mvfderiv (𝓡 3) Subtype.val q (v 1)
  have hξ_re : ξ.re = 0 := Quaternion.re_star_mul_mvfderiv_subtypeVal_sphere q (v 0)
  have hη_re : η.re = 0 := Quaternion.re_star_mul_mvfderiv_subtypeVal_sphere q (v 1)
  have hdq₀ : mvfderiv (𝓡 3) Subtype.val q (v 0) = q.1 * ξ :=
    (Quaternion.mul_star_mul_mvfderiv_subtypeVal_sphere q (v 0)).symm
  have hdq₁ : mvfderiv (𝓡 3) Subtype.val q (v 1) = q.1 * η :=
    (Quaternion.mul_star_mul_mvfderiv_subtypeVal_sphere q (v 1)).symm
  have hstar_mul : star q.1 * q.1 = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      mem_sphere_zero_iff_norm.mp q.2, mul_one, Quaternion.coe_one]
  have hmul_star : q.1 * star q.1 = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      mem_sphere_zero_iff_norm.mp q.2, mul_one, Quaternion.coe_one]
  rw [hdq₀, hdq₁]
  have hlhs : 2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star (q.1 * ξ) * (q.1 * η)).re -
      2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star (q.1 * η) * (q.1 * ξ)).re =
      2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * (star ξ * η)).re -
        2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * (star η * ξ)).re := by
    have h₁ : star (q.1 * ξ) * (q.1 * η) = star ξ * η := by
      rw [star_mul]
      calc star ξ * star q.1 * (q.1 * η)
          = star ξ * (star q.1 * q.1) * η := by simp [mul_assoc]
        _ = star ξ * η := by rw [hstar_mul, mul_one]
    have h₂ : star (q.1 * η) * (q.1 * ξ) = star η * ξ := by
      rw [star_mul]
      calc star η * star q.1 * (q.1 * ξ)
          = star η * (star q.1 * q.1) * ξ := by simp [mul_assoc]
        _ = star η * ξ := by rw [hstar_mul, mul_one]
    simp only [mul_assoc, h₁, h₂]
  have hvec (ζ : ℍ[ℝ]) :
      q.1 * ζ * ⟨0, 1, 0, 0⟩ * star q.1 + q.1 * ⟨0, 1, 0, 0⟩ * star (q.1 * ζ) =
        q.1 * (ζ * ⟨0, 1, 0, 0⟩ + ⟨0, 1, 0, 0⟩ * star ζ) * star q.1 := by
    rw [star_mul]; noncomm_ring
  have hcomm_im (x : ℍ[ℝ]) : (q.1 * x * star q.1).im = q.1 * x.im * star q.1 := by
    conv_lhs => rw [(Quaternion.re_add_im x).symm]
    rw [mul_add, add_mul, Quaternion.mul_coe_eq_smul, smul_mul_assoc, hmul_star]
    ext <;> simp; ring
  rw [hlhs, hvec ξ, hvec η]
  set A := ξ * ⟨0, 1, 0, 0⟩ + ⟨0, 1, 0, 0⟩ * star ξ
  set B := η * ⟨0, 1, 0, 0⟩ + ⟨0, 1, 0, 0⟩ * star η
  have hprod_diff :
      (q.1 * A * star q.1) * (q.1 * B * star q.1) -
        (q.1 * B * star q.1) * (q.1 * A * star q.1) =
        q.1 * (A * B - B * A) * star q.1 := by
    calc (q.1 * A * star q.1) * (q.1 * B * star q.1) -
          (q.1 * B * star q.1) * (q.1 * A * star q.1)
        = q.1 * A * (star q.1 * q.1) * B * star q.1 -
            q.1 * B * (star q.1 * q.1) * A * star q.1 := by simp only [mul_assoc]
      _ = q.1 * (A * B - B * A) * star q.1 := by rw [hstar_mul]; noncomm_ring
  have hrhs_re : (q.1 * ⟨0, 1, 0, 0⟩ * star q.1 * (q.1 * (A * B - B * A).im * star q.1)).re =
      ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * (A * B - B * A).im).re := by
    calc (q.1 * ⟨0, 1, 0, 0⟩ * star q.1 * (q.1 * (A * B - B * A).im * star q.1)).re
        = (q.1 * (⟨0, 1, 0, 0⟩ * (star q.1 * q.1) * (A * B - B * A).im) * star q.1).re := by
          simp only [mul_assoc]
      _ = (star q.1 * (q.1 * (⟨0, 1, 0, 0⟩ * (A * B - B * A).im))).re := by
          rw [hstar_mul, mul_one, re_mul_comm_quat]
      _ = ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * (A * B - B * A).im).re := by
          rw [← mul_assoc, hstar_mul, one_mul]
  rw [hprod_diff, hcomm_im, hrhs_re]
  simp [A, B, hξ_re, hη_re]
  ring

/-- **Hopf prequantum bundle theorem**: `(S³, hopfOneForm)` over `(S², TauCeti.sphereAreaForm)`
with `Circle`-action `hopfCircleAction` and projection `hopfMap` is a prequantum circle bundle. -/
theorem isPrequantumBundle_hopf :
    IsPrequantumBundle (𝓡 3) (𝓡 2) hopfCircleAction hopfMap hopfOneForm TauCeti.sphereAreaForm
    where
  isClosed_base := TauCeti.isSymplectic_sphereAreaForm.isClosed
  principal := isSmoothPrincipalCircleBundle_hopfMap
  exists_connection_smul := ⟨1 / 2, isCircleConnectionOneForm_half_hopfOneForm⟩
  mextDeriv_eq_mpullback := mextDeriv_hopfOneForm

/-! ### 5. Circle angular FTC and gauge transformation of `hopfOneForm` -/

private lemma circleAngularForm_curveVelocity_eq {u : ℝ → Circle}
    (hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u) (t : ℝ) :
    TauCeti.circleAngularForm (u t) (fun _ ↦ Manifold.curveVelocity (𝓡 1) u t) =
      (u t : ℂ).re * (deriv (fun s ↦ (u s : ℂ)) t).im -
        (u t : ℂ).im * (deriv (fun s ↦ (u s : ℂ)) t).re := by
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun z : Circle ↦ (z : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)
  have hd : HasDerivAt (fun s ↦ (u s : ℂ))
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (u t)
        (Manifold.curveVelocity (𝓡 1) u t)) t :=
    Manifold.hasDerivAt_comp_curve (hcoe.mdifferentiableAt one_ne_zero)
      (Manifold.hasMFDerivAt_curveVelocity (hu.mdifferentiableAt one_ne_zero))
  rw [circleAngularForm_def, TauCeti.mpullback_apply,
    show (fun _ : Fin 1 ↦ mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (u t)
        (Manifold.curveVelocity (𝓡 1) u t)) = fun _ ↦ deriv (fun s ↦ (u s : ℂ)) t from
      funext fun _ ↦ hd.deriv.symm,
    planeAngularForm_apply]

private lemma re_mul_deriv_re_add_im_mul_deriv_im_circle {u : ℝ → Circle}
    (hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u) (t : ℝ) :
    (u t : ℂ).re * (deriv (fun s ↦ (u s : ℂ)) t).re +
      (u t : ℂ).im * (deriv (fun s ↦ (u s : ℂ)) t).im = 0 := by
  let z : ℝ → ℂ := fun s ↦ (u s : ℂ)
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun w : Circle ↦ (w : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)
  have hz : DifferentiableAt ℝ z t :=
    ((contMDiff_iff_contDiff.mp (hcoe.comp hu)).differentiable one_ne_zero) t
  have hre : HasDerivAt (fun s ↦ (z s).re) (deriv z t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz.hasDerivAt
  have him : HasDerivAt (fun s ↦ (z s).im) (deriv z t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz.hasDerivAt
  have hsq : HasDerivAt (fun s ↦ (z s).re * (z s).re + (z s).im * (z s).im)
      ((deriv z t).re * (z t).re + (z t).re * (deriv z t).re +
        ((deriv z t).im * (z t).im + (z t).im * (deriv z t).im)) t :=
    (hre.mul hre).add (him.mul him)
  have hconst : (fun s ↦ (z s).re * (z s).re + (z s).im * (z s).im) = fun _ ↦ (1 : ℝ) :=
    funext fun s ↦ by simpa [z, sq] using Circle.re_sq_add_im_sq (u s)
  rw [hconst] at hsq
  have hzero := hsq.unique (hasDerivAt_const t (1 : ℝ))
  dsimp only [z] at hzero
  linarith

private lemma hasDerivAt_pathIntegral_circleAngularForm {u : ℝ → Circle}
    (hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u) (a t : ℝ) :
    HasDerivAt (fun s ↦ TauCeti.pathIntegral TauCeti.circleAngularForm u a s)
      (TauCeti.circleAngularForm (u t) (fun _ ↦ Manifold.curveVelocity (𝓡 1) u t)) t := by
  let g : ℝ → ℝ := fun s ↦
    TauCeti.circleAngularForm (u s) (fun _ ↦ Manifold.curveVelocity (𝓡 1) u s)
  let I : ℝ → ℝ := fun s ↦ TauCeti.pathIntegral TauCeti.circleAngularForm u a s
  have hg_cont : Continuous g :=
    (TauCeti.isSmoothForm_circleAngularForm.of_le zero_le).continuous_apply_curveVelocity hu
  change HasDerivAt I (g t) t
  simpa only [I, pathIntegral_def] using
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable a t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt

/-- Exponential fundamental theorem of calculus for `TauCeti.circleAngularForm` along any `C¹`
curve `u : ℝ → Circle`: `Circle.exp (∫_a^b u^* dθ) = (u a)⁻¹ * u b`. -/
theorem circleExp_pathIntegral_circleAngularForm {u : ℝ → Circle}
    (hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u) (a b : ℝ) :
    Circle.exp (TauCeti.pathIntegral TauCeti.circleAngularForm u a b) = (u a)⁻¹ * u b := by
  let g : ℝ → ℝ := fun t ↦
    TauCeti.circleAngularForm (u t) (fun _ ↦ Manifold.curveVelocity (𝓡 1) u t)
  let I : ℝ → ℝ := fun t ↦ TauCeti.pathIntegral TauCeti.circleAngularForm u a t
  let z : ℝ → ℂ := fun t ↦ (u t : ℂ)
  have hI_deriv (t : ℝ) : HasDerivAt I (g t) t :=
    hasDerivAt_pathIntegral_circleAngularForm hu a t
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun w : Circle ↦ (w : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)
  have hz_diff (t : ℝ) : DifferentiableAt ℝ z t :=
    ((contMDiff_iff_contDiff.mp (hcoe.comp hu)).differentiable one_ne_zero) t
  have hz_eq (t : ℝ) : deriv z t = z t * ((g t : ℂ) * Complex.I) := by
    have hnorm : (z t).re ^ 2 + (z t).im ^ 2 = 1 := Circle.re_sq_add_im_sq (u t)
    have horth : (z t).re * (deriv z t).re + (z t).im * (deriv z t).im = 0 :=
      re_mul_deriv_re_add_im_mul_deriv_im_circle hu t
    have hg_eq : g t = (z t).re * (deriv z t).im - (z t).im * (deriv z t).re :=
      circleAngularForm_curveVelocity_eq hu t
    apply Complex.ext
    · simp [hg_eq]
      linear_combination -(deriv z t).re * hnorm + (z t).re * horth
    · simp [hg_eq]
      linear_combination -(deriv z t).im * hnorm + (z t).im * horth
  let F : ℝ → ℂ := fun t ↦ z t * Complex.exp (-((I t : ℂ) * Complex.I))
  have hF_deriv (t : ℝ) : HasDerivAt F 0 t := by
    have hexp : HasDerivAt (fun s ↦ Complex.exp (-((I s : ℂ) * Complex.I)))
        (Complex.exp (-((I t : ℂ) * Complex.I)) * -((g t : ℂ) * Complex.I)) t :=
      (((hI_deriv t).ofReal_comp.mul_const Complex.I).neg).cexp
    refine ((hz_diff t).hasDerivAt.mul hexp).congr_deriv ?_
    rw [hz_eq t]
    ring
  have hFb : F b = F a := is_const_of_deriv_eq_zero
    (fun t ↦ (hF_deriv t).differentiableAt) (fun t ↦ (hF_deriv t).deriv) b a
  have hFa : F a = z a := by simp [F, I]
  rw [hFa] at hFb
  dsimp only [F] at hFb
  apply Subtype.ext
  rw [Circle.coe_exp, Circle.coe_mul, Circle.coe_inv]
  have hza_ne : z a ≠ 0 := ne_zero_of_mem_unit_sphere (u a)
  calc Complex.exp ((I b : ℂ) * Complex.I)
      = (z a)⁻¹ * (z b * Complex.exp (-((I b : ℂ) * Complex.I))) *
          Complex.exp ((I b : ℂ) * Complex.I) := by
        rw [hFb, inv_mul_cancel₀ hza_ne, one_mul]
    _ = (z a)⁻¹ * z b := by
        rw [mul_assoc (z a)⁻¹, mul_assoc (z b), ← Complex.exp_add, neg_add_cancel,
          Complex.exp_zero, mul_one]

/-- Along any closed `C¹` curve `u : ℝ → Circle` with `u b = u a`, the integral of
`TauCeti.circleAngularForm` is an integer multiple of `2π`. -/
theorem exists_int_pathIntegral_circleAngularForm_of_eq {u : ℝ → Circle}
    (hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u) {a b : ℝ} (hab : u b = u a) :
    ∃ k : ℤ, TauCeti.pathIntegral TauCeti.circleAngularForm u a b = k * (2 * Real.pi) := by
  have hexp := circleExp_pathIntegral_circleAngularForm hu a b
  rw [hab, inv_mul_cancel] at hexp
  exact Circle.exp_eq_one.mp hexp

private lemma coe_circle_mem_slitPlane_of_ne_neg_one {w : Circle} (hw : w ≠ -1) :
    (w : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union, Set.mem_union, Set.mem_ofPred, Set.mem_ofPred]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hre, him⟩
  have hsq := Circle.re_sq_add_im_sq w
  rw [him] at hsq
  have hre_eq : (w : ℂ).re = (-1 : ℂ).re := by simp; nlinarith
  have him_eq : (w : ℂ).im = (-1 : ℂ).im := by simp [him]
  exact hw (Subtype.ext (Complex.ext hre_eq him_eq))

/-- When the relative curve `t ↦ (u a)⁻¹ * u t` avoids the branch cut `-1` on `Set.uIcc a b`,
the integral of `TauCeti.circleAngularForm` equals `Complex.arg (((u a)⁻¹ * u b : Circle) : ℂ)`. -/
theorem pathIntegral_circleAngularForm_eq_arg {u : ℝ → Circle}
    (hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u) {a b : ℝ}
    (hcut : ∀ t ∈ Set.uIcc a b, (u a)⁻¹ * u t ≠ -1) :
    TauCeti.pathIntegral TauCeti.circleAngularForm u a b =
      Complex.arg ((((u a)⁻¹ * u b : Circle) : ℂ)) := by
  have hI_cont : Continuous (fun t ↦ TauCeti.pathIntegral TauCeti.circleAngularForm u a t) :=
    Differentiable.continuous fun t ↦
      (hasDerivAt_pathIntegral_circleAngularForm hu a t).differentiableAt
  let D : ℝ → ℝ := fun t ↦
    TauCeti.pathIntegral TauCeti.circleAngularForm u a t -
      Complex.arg ((((u a)⁻¹ * u t : Circle) : ℂ))
  have hD_cont : ContinuousOn D (Set.uIcc a b) := by
    refine hI_cont.continuousOn.sub ?_
    let wC : ℝ → ℂ := fun s ↦ (((u a)⁻¹ * u s : Circle) : ℂ)
    have hwC : Continuous wC := continuous_subtype_val.comp (continuous_const.mul hu.continuous)
    intro t ht
    exact (ContinuousAt.comp (g := Complex.arg) (f := wC)
      (Complex.continuousAt_arg (coe_circle_mem_slitPlane_of_ne_neg_one (hcut t ht)))
      hwC.continuousAt).continuousWithinAt
  have hD_int (t : ℝ) : ∃ m : ℤ, D t = m * (2 * Real.pi) := by
    have hexp : Circle.exp (TauCeti.pathIntegral TauCeti.circleAngularForm u a t) =
        Circle.exp (Complex.arg ((((u a)⁻¹ * u t : Circle) : ℂ))) := by
      rw [circleExp_pathIntegral_circleAngularForm hu a t, Circle.exp_arg]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
    exact ⟨m, by dsimp only [D]; linarith⟩
  have hDa : D a = 0 := by simp [D]
  suffices hDb : D b = 0 by dsimp only [D] at hDb; linarith
  obtain ⟨m, hm⟩ := hD_int b
  by_cases hm0 : m = 0
  · simp [hm, hm0]
  · exfalso
    have hpi := Real.pi_pos
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have hDb_le : D b ≤ -(2 * Real.pi) := by rw [hm]; nlinarith
      have hmem : -Real.pi ∈ Set.uIcc (D a) (D b) :=
        Set.mem_uIcc.mpr (.inr ⟨by linarith, by rw [hDa]; linarith⟩)
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hD_cont hmem
      obtain ⟨k, hk⟩ := hD_int t
      have hk_int : 2 * k = -1 := by
        exact_mod_cast mul_right_cancel₀ hpi.ne'
          (by linarith : (2 * k : ℝ) * Real.pi = -1 * Real.pi)
      omega
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
      have hDb_ge : 2 * Real.pi ≤ D b := by rw [hm]; nlinarith
      have hmem : Real.pi ∈ Set.uIcc (D a) (D b) :=
        Set.mem_uIcc.mpr (.inl ⟨by rw [hDa]; linarith, by linarith⟩)
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hD_cont hmem
      obtain ⟨k, hk⟩ := hD_int t
      have hk_int : 2 * k = 1 := by
        exact_mod_cast mul_right_cancel₀ hpi.ne'
          (by linarith : (2 * k : ℝ) * Real.pi = 1 * Real.pi)
      omega

/-- **Gauge transformation of `hopfOneForm`**: transforming a `C¹` curve `γ : ℝ → S³` by a `C¹`
gauge curve `u : ℝ → Circle` via `hopfCircleAction` adds `2 * ∫ u^* dθ` to `∫ γ^* hopfOneForm`. -/
theorem pathIntegral_hopfOneForm_smul {u : ℝ → Circle} {γ : ℝ → S³}
    (hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ) (a b : ℝ) :
    TauCeti.pathIntegral hopfOneForm.1 (fun t ↦ hopfCircleAction.smul (u t) (γ t)) a b =
      TauCeti.pathIntegral hopfOneForm.1 γ a b +
        2 * TauCeti.pathIntegral TauCeti.circleAngularForm u a b := by
  let γu : ℝ → S³ := fun t ↦ hopfCircleAction.smul (u t) (γ t)
  have hpt (t : ℝ) :
      (hopfOneForm.1 (γu t) (fun _ ↦ Manifold.curveVelocity (𝓡 3) γu t) : ℝ) =
        (hopfOneForm.1 (γ t) (fun _ ↦ Manifold.curveVelocity (𝓡 3) γ t) : ℝ) +
          2 * (TauCeti.circleAngularForm (u t) (fun _ ↦ Manifold.curveVelocity (𝓡 1) u t) : ℝ) := by
    let q : ℝ → ℍ[ℝ] := fun s ↦ (γ s).1
    let z : ℝ → ℂ := fun s ↦ (u s : ℂ)
    let invC : ℂ →L[ℝ] ℍ[ℝ] := ofComplexQuatCLM.comp Complex.conjCLE.toContinuousLinearMap
    let w : ℝ → ℍ[ℝ] := fun s ↦ invC (z s)
    have hγu_diff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γu t :=
      (isSmoothPrincipalCircleBundle_hopfMap.contMDiff_smul_comp hu hγ
        (by simp)).mdifferentiableAt one_ne_zero
    have hq_hd : HasDerivAt q (mvfderiv (𝓡 3) Subtype.val (γ t)
        (Manifold.curveVelocity (𝓡 3) γ t)) t :=
      Manifold.hasDerivAt_comp_curve
        ((contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3) (m := 1)).mdifferentiableAt one_ne_zero)
        (Manifold.hasMFDerivAt_curveVelocity (hγ.mdifferentiableAt one_ne_zero))
    have hcoe₁ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun x : Circle ↦ (x : ℂ)) :=
      contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)
    have hz_diff : DifferentiableAt ℝ z t :=
      ((contMDiff_iff_contDiff.mp (hcoe₁.comp hu)).differentiable one_ne_zero) t
    have hw_eq (s : ℝ) : (quatOfCircle (u s)⁻¹).1 = w s := by
      dsimp only [w, z, invC]
      rw [← star_coe_quatOfCircle, coe_quatOfCircle]
      ext <;> simp [ofComplexQuatCLM_apply]
    have hγu_coe : Subtype.val ∘ γu = fun s ↦ q s * w s :=
      funext fun s ↦ by
        rw [Function.comp_apply]
        dsimp only [γu, q]
        rw [hopfCircleAction_smul_def, Metric.unitSphere.coe_mul, hw_eq]
    have hγu_hd₁ : HasDerivAt (Subtype.val ∘ γu)
        (mvfderiv (𝓡 3) Subtype.val (γu t) (Manifold.curveVelocity (𝓡 3) γu t)) t :=
      Manifold.hasDerivAt_comp_curve
        ((contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3) (m := 1)).mdifferentiableAt one_ne_zero)
        (Manifold.hasMFDerivAt_curveVelocity hγu_diff)
    have hw_hd : HasDerivAt w (invC (deriv z t)) t :=
      invC.hasFDerivAt.comp_hasDerivAt t hz_diff.hasDerivAt
    have hγu_hd₂ : HasDerivAt (Subtype.val ∘ γu)
        (mvfderiv (𝓡 3) Subtype.val (γ t) (Manifold.curveVelocity (𝓡 3) γ t) * w t +
          q t * invC (deriv z t)) t := by
      rw [hγu_coe]; exact hq_hd.mul hw_hd
    rw [hopfOneForm_apply, hopfOneForm_apply, circleAngularForm_curveVelocity_eq hu t,
      hγu_hd₁.unique hγu_hd₂]
    have hγu_val : (γu t).1 = q t * w t := congrFun hγu_coe t
    rw [hγu_val]
    have hq_norm : (q t).re ^ 2 + (q t).imI ^ 2 + (q t).imJ ^ 2 + (q t).imK ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp (γ t).2
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, h, mul_one]
    have hz_norm : (z t).re ^ 2 + (z t).im ^ 2 = 1 := Circle.re_sq_add_im_sq (u t)
    set dq := mvfderiv (𝓡 3) Subtype.val (γ t) (Manifold.curveVelocity (𝓡 3) γ t)
    have hw_mk : w t = ⟨(z t).re, -(z t).im, 0, 0⟩ := by
      ext <;> simp [w, invC, ofComplexQuatCLM_apply]
    have hdw_mk : invC (deriv z t) = ⟨(deriv z t).re, -(deriv z t).im, 0, 0⟩ := by
      ext <;> simp [invC, ofComplexQuatCLM_apply]
    rw [hw_mk, hdw_mk]
    have hterm1 : 2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star (q t * ⟨(z t).re, -(z t).im, 0, 0⟩) *
        (dq * ⟨(z t).re, -(z t).im, 0, 0⟩)).re =
        2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star (q t) * dq).re := by
      simp only [star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, neg_neg]
      linear_combination
        2 * (-(q t).re * dq.imI + (q t).imI * dq.re + (q t).imJ * dq.imK -
          (q t).imK * dq.imJ) * hz_norm
    have hstar_q : star (q t) * q t = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_def', hq_norm, Quaternion.coe_one]
    have hterm2 : 2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star (q t * ⟨(z t).re, -(z t).im, 0, 0⟩) *
        (q t * ⟨(deriv z t).re, -(deriv z t).im, 0, 0⟩)).re =
        2 * ((z t).re * (deriv z t).im - (z t).im * (deriv z t).re) := by
      have hmid : star (q t * ⟨(z t).re, -(z t).im, 0, 0⟩) *
          (q t * ⟨(deriv z t).re, -(deriv z t).im, 0, 0⟩) =
          star (⟨(z t).re, -(z t).im, 0, 0⟩ : ℍ[ℝ]) *
            ⟨(deriv z t).re, -(deriv z t).im, 0, 0⟩ := by
        rw [star_mul]
        calc star (⟨(z t).re, -(z t).im, 0, 0⟩ : ℍ[ℝ]) * star (q t) *
              (q t * ⟨(deriv z t).re, -(deriv z t).im, 0, 0⟩)
            = star (⟨(z t).re, -(z t).im, 0, 0⟩ : ℍ[ℝ]) * (star (q t) * q t) *
                ⟨(deriv z t).re, -(deriv z t).im, 0, 0⟩ := by simp [mul_assoc]
          _ = _ := by rw [hstar_q, mul_one]
      rw [mul_assoc, hmid]
      simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, neg_neg]
      ring
    rw [mul_add, Quaternion.re_add, mul_add, hterm1, hterm2]
  have hint_γ : IntervalIntegrable
      (fun t ↦ hopfOneForm.1 (γ t) (fun _ ↦ Manifold.curveVelocity (𝓡 3) γ t)) volume a b :=
    (hopfOneForm.isSmoothForm.of_le zero_le).intervalIntegrable_apply_curveVelocity hγ a b
  have hint_u : IntervalIntegrable
      (fun t ↦ TauCeti.circleAngularForm (u t) (fun _ ↦ Manifold.curveVelocity (𝓡 1) u t))
      volume a b :=
    (TauCeti.isSmoothForm_circleAngularForm.of_le zero_le).intervalIntegrable_apply_curveVelocity
      hu a b
  rw [pathIntegral_def, pathIntegral_def, pathIntegral_def,
    intervalIntegral.integral_congr fun t _ ↦ hpt t,
    intervalIntegral.integral_add hint_γ (hint_u.const_mul 2),
    intervalIntegral.integral_const_mul]

end Papers.arxiv_2303_14555
