module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Raffaelli, "Total torsion of
   three-dimensional lines of curvature", arXiv:2308.12684, https://arxiv.org/abs/2308.12684,
   DOI: https://doi.org/10.1007/s10711-023-00833-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12684.EuclideanThreeSpace
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Curved Convex Sphere Witnesses in Euclidean Three-Space

This module constructs genuine curved convex surfaces on the unit sphere $\mathbb{S}^2 \subset
\mathbb{R}^3$ (`sphereOrientedHypersurface` and `hemisphereOrientedHypersurface`) and a closed
unit-speed latitude circle (`sphereLatitudeCurve`) at latitude $v = \pi/4$ with non-degenerate
tilted normal ($N_S \neq \pm P$), jointly witnessing all main predicates of `arXiv:2308.12684`
under standard Lean axioms:

- `spherePatchDomain`, `spherePatch`, `sphereOrientedHypersurface`,
  `inner_manifoldSecondFundamentalForm_sphereOrientedHypersurface`,
  `isConvexHypersurface_sphereOrientedHypersurface`: geographic spherical patch on
  $\mathbb{R} \times (-\pi/2, \pi/2)$ with inward unit normal and strictly positive-definite
  second fundamental form $\langle \mathrm{II}(w, w), N\rangle = w_1^2 \cos^2 v + w_2^2 > 0$.
- `hemisphereDomain`, `hemispherePatch`, `hemisphereOrientedHypersurface`,
  `isConvexHypersurface_hemisphereOrientedHypersurface`, `sphereLatitudeCurve`,
  `hemisphereLatitudeCurveIn`, `sphereLatitudeCurveIn`, `convex_sphere_joint_witness`: northern
  hemisphere graph patch with the closed latitude circle at $v = \pi/4$ (where $N_S \neq \pm P$),
  jointly witnessing `OrientedHypersurface`, `IsConvexHypersurface`, `IsUnitSpeedCurve`,
  `Function.Periodic`, `HasNonvanishingCurvature`, `IsFrenetCurveWith`,
  `IsThreeDimensionalCurveWith`, `IsWellPositioned`, `IsLineOfCurvature`, and vanishing total
  torsion.

## Main declarations

* `SphereModel`, `spherePatchDomain`, `spherePatch`, `sphereOrientedHypersurface`,
  `inner_manifoldSecondFundamentalForm_sphereOrientedHypersurface`,
  `isConvexHypersurface_sphereOrientedHypersurface`: geographic spherical patch and convexity.
* `hemisphereDomain`, `hemispherePatch`, `hemisphereOrientedHypersurface`,
  `isConvexHypersurface_hemisphereOrientedHypersurface`: northern hemisphere graph patch.
* `sphereLatitudeCurve`, `hemisphereLatitudeCurveIn`, `sphereLatitudeCurveIn`,
  `convex_sphere_joint_witness`: closed latitude circle and joint non-vacuity witness.

## Source correspondence

* Supports Theorem 1.2, Theorem 1.3, and Corollary 1.4
  (`arXiv:2308.12684`) with explicit curved convex sphere witnesses on $\mathbb{S}^2 \subset
  \mathbb{R}^3$.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative Filter Function Metric Module Set TauCeti TauCeti.Manifold WithLp
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2308_12684

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

section ConvexSphereWitness

private lemma inner_tangentSpaceCastModel_sphere {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {x : F} (u v : TangentSpace 𝓘(ℝ, F) x) :
    ⟪u, v⟫_ℝ = ⟪tangentSpaceCastModel 𝓘(ℝ, F) x u, tangentSpaceCastModel 𝓘(ℝ, F) x v⟫_ℝ :=
  TauCeti.Manifold.inner_tangentSpace_vectorSpace u v

private lemma norm_tangentSpaceCastModel_sphere {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {x : F} (u : TangentSpace 𝓘(ℝ, F) x) :
    ‖u‖ = ‖tangentSpaceCastModel 𝓘(ℝ, F) x u‖ :=
  norm_tangentSpace_vectorSpace

private lemma contMDiff_mk_model_space_sphere
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
    [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS}
    [TopologicalSpace S] [ChartedSpace HS S]
    {f g : S → F} (hf : ContMDiff IS 𝓘(ℝ, F) ∞ f) (hg : ContMDiff IS 𝓘(ℝ, F) ∞ g) :
    ContMDiff IS 𝓘(ℝ, F).tangent ∞
      (fun x ↦ TotalSpace.mk' F (f x) ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (g x))) := by
  have hfun : (fun x ↦ TotalSpace.mk' F (f x)
      ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (g x))) =
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm ∘ fun x ↦ (f x, g x) := by
    funext x
    rfl
  rw [hfun]
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, F))).comp (hf.prodMk_space hg)

private lemma curveNormalAccel_eq_deriv_deriv_sphere {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ)
    (hspeed : ∀ t, ‖deriv γ t‖ = 1) (t : ℝ) :
    InnerProductGeometry.curveNormalAccel γ t = deriv (deriv γ) t :=
  InnerProductGeometry.curveNormalAccel_of_unitSpeed (hγ.of_le (by simp)).contDiffAt
    (Filter.Eventually.of_forall hspeed)

/-- Product model with corners on `ℝ × ℝ` carrying `TauCeti`'s canonical Euclidean product
Riemannian bundle. -/
abbrev SphereModel := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)

private lemma contMDiffAt_sphereModel_iff_contDiffAt {f : ℝ × ℝ → ℝ³} {r : ℝ × ℝ} :
    ContMDiffAt SphereModel I3 ∞ f r ↔ ContDiffAt ℝ ∞ f r := by
  have hrng : Set.range SphereModel = Set.univ := by
    rw [SphereModel, ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ,
      Set.univ_prod_univ]
  have h1 : (⇑(extChartAt SphereModel r).symm : ℝ × ℝ → ℝ × ℝ) = id := by
    funext p
    simp [SphereModel]
  have h2 : extChartAt SphereModel r r = r := by
    simp [SphereModel]
  have h3 : (extChartAt I3 (f r) : ℝ³ → ℝ³) = id := by
    funext p
    simp
  rw [contMDiffAt_iff]
  simp only [h1, h2, h3, hrng, Function.comp_id, Function.id_comp, contDiffWithinAt_univ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.continuousAt, h⟩⟩

private lemma contMDiff_sphereModel_of_contDiff {f : ℝ × ℝ → ℝ³} (hf : ContDiff ℝ ∞ f) :
    ContMDiff SphereModel I3 ∞ f :=
  fun _ ↦ contMDiffAt_sphereModel_iff_contDiffAt.mpr hf.contDiffAt

private lemma contMDiff_to_sphereModel_of_contDiff {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ) SphereModel ∞ f :=
  (contDiff_fst.comp hf).contMDiff.prodMk (contDiff_snd.comp hf).contMDiff

private lemma mfderiv_sphereModel_eq_fderiv {f : ℝ × ℝ → ℝ³} {r : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f r) (v : TangentSpace SphereModel r) :
    tangentSpaceCastModel I3 (f r) (mfderiv SphereModel I3 f r v) =
      fderiv ℝ f r (tangentSpaceCastModel SphereModel r v) := by
  have hhas : HasMFDerivAt SphereModel I3 f r (fderiv ℝ f r) := by
    refine ⟨hf.continuousAt, ?_⟩
    have hwritten : writtenInExtChartAt SphereModel I3 r f = f := by
      funext p
      simp [writtenInExtChartAt, SphereModel]
    have hpt : extChartAt SphereModel r r = r := by
      simp [SphereModel]
    have hrng : Set.range SphereModel = Set.univ := by
      rw [SphereModel, ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ,
        Set.univ_prod_univ]
    rw [hwritten, hpt, hrng]
    exact hf.hasFDerivAt.hasFDerivWithinAt
  rw [hhas.mfderiv]
  rfl

private lemma tangentSpaceCastModel_mfderiv_to_sphereModel {c : ℝ → ℝ × ℝ} {t : ℝ} {v : ℝ × ℝ}
    (hc : HasDerivAt c v t) :
    tangentSpaceCastModel SphereModel (c t) (mfderiv 𝓘(ℝ, ℝ) SphereModel c t 1) = v := by
  have hhas : HasMFDerivAt 𝓘(ℝ, ℝ) SphereModel c t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) := by
    refine ⟨hc.continuousAt, ?_⟩
    have hwritten : writtenInExtChartAt 𝓘(ℝ, ℝ) SphereModel t c = c := by
      funext s
      simp [writtenInExtChartAt, SphereModel]
    have hpt : extChartAt 𝓘(ℝ, ℝ) t t = t := by simp
    have hrng : Set.range 𝓘(ℝ, ℝ) = Set.univ := ModelWithCorners.range_eq_univ _
    rw [hwritten, hpt, hrng]
    exact hc.hasFDerivAt.hasFDerivWithinAt
  rw [hhas.mfderiv]
  change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) 1 = v
  simp

/-- Open latitude-longitude strip $\mathbb{R} \times (-\pi/2, \pi/2) \subset \mathbb{R}^2$. -/
def spherePatchDomain : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨Set.univ ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), isOpen_univ.prod isOpen_Ioo⟩

/-- Geographic sphere parameterization $(u, v) \mapsto (\cos v \cos u, \cos v \sin u, \sin v)$
into $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
def spherePatch (p : ℝ × ℝ) : ℝ³ :=
  toLp 2 ![Real.cos p.2 * Real.cos p.1, Real.cos p.2 * Real.sin p.1, Real.sin p.2]

theorem spherePatch_def (p : ℝ × ℝ) :
    spherePatch p =
      toLp 2 ![Real.cos p.2 * Real.cos p.1, Real.cos p.2 * Real.sin p.1, Real.sin p.2] := by
  rfl

private lemma mk3_inner (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪(toLp 2 ![a₁, b₁, c₁] : ℝ³), toLp 2 ![a₂, b₂, c₂]⟫_ℝ =
      a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

private lemma mk3_norm_sq (a b c : ℝ) :
    ‖(toLp 2 ![a, b, c] : ℝ³)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, mk3_inner]
  ring

private lemma norm_spherePatch (p : ℝ × ℝ) : ‖spherePatch p‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [spherePatch_def, mk3_norm_sq, one_pow]
  have h1 := Real.sin_sq_add_cos_sq p.1
  have h2 := Real.sin_sq_add_cos_sq p.2
  nlinarith [sq_nonneg (Real.cos p.2)]

/-- Explicit Fréchet derivative of `spherePatch`. -/
private lemma hasFDerivAt_spherePatch (p : ℝ × ℝ) :
    HasFDerivAt spherePatch
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (toLp 2 ![-(Real.cos p.2 * Real.sin p.1), Real.cos p.2 * Real.cos p.1, 0]) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (toLp 2 ![-(Real.sin p.2 * Real.cos p.1), -(Real.sin p.2 * Real.sin p.1),
            Real.cos p.2])) p := by
  let toPi := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have h0 : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos q.2 * Real.cos q.1)
      ((Real.cos p.2 * -Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Real.sin p.2 * Real.cos p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ha := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ))
    have hb := (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
    refine (ha.mul hb).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨w₁, w₂⟩
    simp
    ring
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos q.2 * Real.sin q.1)
      ((Real.cos p.2 * Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Real.sin p.2 * Real.sin p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ha := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ))
    have hb := (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
    refine (ha.mul hb).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨w₁, w₂⟩
    simp
    ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin q.2)
      (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ))
  have hpi : HasFDerivAt
      (fun q : ℝ × ℝ ↦ ![Real.cos q.2 * Real.cos q.1, Real.cos q.2 * Real.sin q.1, Real.sin q.2])
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => (Real.cos p.2 * -Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-Real.sin p.2 * Real.cos p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ
        | 1 => (Real.cos p.2 * Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-Real.sin p.2 * Real.sin p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ
        | 2 => Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine (toPi.hasFDerivAt.comp p hpi).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨w₁, w₂⟩
  ext i
  fin_cases i <;> simp [toPi] <;> ring

private lemma contDiff_spherePatch : ContDiff ℝ ∞ spherePatch := by
  let toPi := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  refine toPi.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (Real.contDiff_cos.comp contDiff_snd).mul (Real.contDiff_cos.comp contDiff_fst)
  · exact (Real.contDiff_cos.comp contDiff_snd).mul (Real.contDiff_sin.comp contDiff_fst)
  · exact Real.contDiff_sin.comp contDiff_snd

private lemma tangentSpaceCastModel_mfderiv_open_prod {Ω : TopologicalSpace.Opens (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ³} (x : Ω) (hf : DifferentiableAt ℝ f x.1)
    (w : TangentSpace SphereModel x) :
    tangentSpaceCastModel I3 (f x.1)
        (mfderiv SphereModel I3 (fun y : Ω ↦ f y.1) x w) =
      fderiv ℝ f x.1 (tangentSpaceCastModel SphereModel x w) := by
  change tangentSpaceCastModel I3 (f x.1)
      (mfderiv SphereModel I3 (f ∘ (Subtype.val : Ω → ℝ × ℝ)) x w) = _
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
  exact mfderiv_sphereModel_eq_fderiv hf w

/-- General sphere convexity identity: for any smooth immersion `σ : Ω → S² ⊂ ℝ³` from an open
subset `Ω ⊆ ℝ × ℝ` with inward unit normal `N = -σ`, the scalar second fundamental form satisfies
`⟪II_σ(x)(w, w), N(x)⟫ = ‖dσ_x(w)‖²`. -/
private lemma inner_manifoldSecondFundamentalForm_eq_norm_sq_of_unitSphere
    {Ω : TopologicalSpace.Opens (ℝ × ℝ)}
    (σ : OrientedHypersurface SphereModel Ω I3 ℝ³)
    (hsph : ∀ x : Ω, ‖σ.toFun x‖ = 1)
    (hN : ∀ x : Ω, tangentSpaceCastModel I3 (σ.toFun x) (σ.unitNormal x) = -σ.toFun x)
    (x : Ω) (w : TangentSpace SphereModel x) :
    ⟪manifoldSecondFundamentalForm SphereModel I3 σ.toFun x w w, σ.unitNormal x⟫_ℝ =
      ‖mfderiv SphereModel I3 σ.toFun x w‖ ^ 2 := by
  let v : ℝ × ℝ := tangentSpaceCastModel SphereModel x w
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x.1 x.2
  let δ : ℝ := r / (2 * (‖v‖ + 1))
  have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  let c : ℝ → ℝ × ℝ := fun t ↦ x.1 + (δ * Real.sin (t / δ)) • v
  have hc_mem (t : ℝ) : c t ∈ Ω := by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm, show c t - x.1 = (δ * Real.sin (t / δ)) • v by simp [c],
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
    have hsin : |Real.sin (t / δ)| ≤ 1 := Real.abs_sin_le_one _
    have h1 : δ * |Real.sin (t / δ)| * ‖v‖ ≤ δ * 1 * ‖v‖ := by gcongr
    have h2 : δ * 1 * ‖v‖ < r := by
      dsimp only [δ]
      have hv1 : (0 : ℝ) < ‖v‖ + 1 := by positivity
      rw [mul_one, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    exact h1.trans_lt h2
  let cΩ : ℝ → Ω := fun t ↦ ⟨c t, hc_mem t⟩
  have hc_cd : ContDiff ℝ ∞ c :=
    contDiff_const.add ((contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_id.div_const δ))).smul contDiff_const)
  have hcΩ_sm : ContMDiff 𝓘(ℝ, ℝ) SphereModel ∞ cΩ :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff Ω cΩ).mp (contMDiff_to_sphereModel_of_contDiff hc_cd)
  have hcΩ0 : cΩ 0 = x := Subtype.ext (by dsimp only [cΩ, c]; simp)
  have hc_hd0 : HasDerivAt c v 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ δ * Real.sin (t / δ)) 1 0 := by
      have hdiv : HasDerivAt (fun t : ℝ ↦ t / δ) (1 / δ) 0 := (hasDerivAt_id 0).div_const δ
      have hsin := (Real.hasDerivAt_sin (0 / δ)).comp 0 hdiv
      have hmul := hsin.const_mul δ
      refine hmul.congr_deriv ?_
      simp [hδ_pos.ne']
    simpa only [one_smul] using (h1.smul_const v).const_add x.1
  have hvel0 : HEq (curveVelocity SphereModel cΩ 0) w := by
    have hval : tangentSpaceCastModel SphereModel (cΩ 0) (curveVelocity SphereModel cΩ 0) = v := by
      have hsub := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := SphereModel)
        (J := 𝓘(ℝ, ℝ)) (f := cΩ) (x := (0 : ℝ)) (1 : ℝ)
      have hcomp : (Subtype.val : Ω → ℝ × ℝ) ∘ cΩ = c := rfl
      rw [hcomp] at hsub
      rw [curveVelocity_apply]
      have hcast : tangentSpaceCastModel SphereModel (cΩ 0)
            (mfderiv 𝓘(ℝ, ℝ) SphereModel cΩ 0 1) =
          tangentSpaceCastModel SphereModel (c 0) (mfderiv 𝓘(ℝ, ℝ) SphereModel c 0 1) :=
        hsub.symm
      exact hcast.trans (tangentSpaceCastModel_mfderiv_to_sphereModel hc_hd0)
    have hsub : ∀ (y : Ω) (hy : y = x) (u : TangentSpace SphereModel y),
        tangentSpaceCastModel SphereModel y u = tangentSpaceCastModel SphereModel x w →
          HEq u w := by
      rintro y rfl u hu
      exact heq_of_eq ((tangentSpaceCastModel SphereModel y).injective hu)
    exact hsub (cΩ 0) hcΩ0 _ hval
  have hnc_eq :
      ⟪manifoldSecondFundamentalForm SphereModel I3 σ.toFun x w w, σ.unitNormal x⟫_ℝ =
        normalCurvature I3 (σ.toFun ∘ cΩ) (σ.alongCurve cΩ hcΩ_sm).unitNormalAlong 0 := by
    have h := normalCurvature_eq_inner_manifoldSecondFundamentalForm σ hcΩ_sm 0
    have hsub : ∀ (y : Ω) (hy : y = x) (u : TangentSpace SphereModel y), HEq u w →
        ⟪manifoldSecondFundamentalForm SphereModel I3 σ.toFun y u u, σ.unitNormal y⟫_ℝ =
          ⟪manifoldSecondFundamentalForm SphereModel I3 σ.toFun x w w, σ.unitNormal x⟫_ℝ := by
      rintro y rfl u hu; cases eq_of_heq hu; rfl
    exact (hsub (cΩ 0) hcΩ0 _ hvel0).symm.trans h.symm
  let f : ℝ → ℝ³ := σ.toFun ∘ cΩ
  have hf_cd : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp (σ.contMDiff_toFun.comp hcΩ_sm)
  have hf_norm (t : ℝ) : ⟪f t, f t⟫_ℝ = 1 := by
    simp only [f, Function.comp_apply, real_inner_self_eq_norm_sq, hsph (cΩ t), one_pow]
  have hf_orth (t : ℝ) : ⟪deriv f t, f t⟫_ℝ = 0 := by
    have hd := (hf_cd.differentiable (by simp) t).hasDerivAt
    have h1 := (hd.inner ℝ hd).unique
      ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hf_norm))
    rw [real_inner_comm (f t) (deriv f t)] at h1
    rw [real_inner_comm]
    linarith
  have hf_acc : ⟪deriv (deriv f) 0, -f 0⟫_ℝ = ‖deriv f 0‖ ^ 2 := by
    have hd1 := (hf_cd.differentiable (by simp) 0).hasDerivAt
    have hd2 := (((contDiff_infty_iff_deriv.mp hf_cd).2).differentiable (by simp) 0).hasDerivAt
    have h1 := (hd2.inner ℝ hd1).unique
      ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hf_orth))
    rw [real_inner_self_eq_norm_sq] at h1
    rw [inner_neg_right]
    linarith
  have hnc_val : normalCurvature I3 f (σ.alongCurve cΩ hcΩ_sm).unitNormalAlong 0 =
      ‖deriv f 0‖ ^ 2 := by
    have hN0 : tangentSpaceCastModel I3 (f 0) (σ.unitNormal (cΩ 0)) = -f 0 := hN (cΩ 0)
    rw [normalCurvature_def, inner_tangentSpaceCastModel_sphere,
      tangentSpaceCastModel_alongCurve_model_space,
      σ.alongCurve_unitNormalAlong cΩ hcΩ_sm 0, hN0]
    have hvel_f : (fun s ↦ tangentSpaceCastModel I3 (f s) (curveVelocity I3 f s)) = deriv f :=
      funext fun s ↦ tangentSpaceCastModel_curveVelocity_model_space f s
    rw [hvel_f]
    exact hf_acc
  have hderiv0 : ‖deriv f 0‖ = ‖mfderiv SphereModel I3 σ.toFun x w‖ := by
    have h1 := mfderiv_comp (0 : ℝ) (σ.contMDiff_toFun.mdifferentiable (by simp) (cΩ 0))
      (hcΩ_sm.mdifferentiable (by simp) 0)
    have hv_eq : mfderiv 𝓘(ℝ, ℝ) I3 f 0 1 =
        mfderiv SphereModel I3 σ.toFun (cΩ 0) (curveVelocity SphereModel cΩ 0) := by
      rw [curveVelocity_apply]
      exact DFunLike.congr_fun h1 (1 : ℝ)
    have hsub : ∀ (y : Ω) (hy : y = x) (u : TangentSpace SphereModel y), HEq u w →
        ‖mfderiv SphereModel I3 σ.toFun y u‖ = ‖mfderiv SphereModel I3 σ.toFun x w‖ := by
      rintro y rfl u hu; cases eq_of_heq hu; rfl
    rw [← hsub (cΩ 0) hcΩ0 _ hvel0, ← tangentSpaceCastModel_curveVelocity_model_space f 0,
      ← norm_tangentSpaceCastModel_sphere, curveVelocity_apply]
    exact congrArg norm hv_eq
  rw [hnc_eq, hnc_val, hderiv0]

private lemma spherePatch_fderiv_norm_sq (p d : ℝ × ℝ) :
    ‖(d.1 • toLp 2 ![-(Real.cos p.2 * Real.sin p.1), Real.cos p.2 * Real.cos p.1, 0] +
      d.2 • toLp 2 ![-(Real.sin p.2 * Real.cos p.1), -(Real.sin p.2 * Real.sin p.1),
        Real.cos p.2] : ℝ³)‖ ^ 2 =
      d.1 ^ 2 * Real.cos p.2 ^ 2 + d.2 ^ 2 := by
  have hsc1 := Real.sin_sq_add_cos_sq p.1
  have hsc2 := Real.sin_sq_add_cos_sq p.2
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    mk3_inner, mk3_inner, mk3_inner, mk3_inner]
  linear_combination (d.1 ^ 2 * Real.cos p.2 ^ 2 + d.2 ^ 2 * Real.sin p.2 ^ 2) * hsc1 +
    d.2 ^ 2 * hsc2

/-- The geographic spherical patch on `spherePatchDomain` as a genuine `OrientedHypersurface`
in `ℝ³` with inward unit normal `N(u, v) = -spherePatch (u, v)`. -/
def sphereOrientedHypersurface :
    OrientedHypersurface SphereModel spherePatchDomain I3 ℝ³ where
  toFun x := spherePatch x.1
  contMDiff_toFun :=
    (contMDiff_sphereModel_of_contDiff contDiff_spherePatch).comp contMDiff_subtype_val
  injective_mfderiv x := by
    intro w₁ w₂ hw
    have h0 : mfderiv SphereModel I3 (fun y : spherePatchDomain ↦ spherePatch y.1) x (w₁ - w₂) =
        0 := by
      rw [map_sub, hw, sub_self]
    have hcast := congrArg (tangentSpaceCastModel I3 (spherePatch x.1)) h0
    rw [map_zero,
      tangentSpaceCastModel_mfderiv_open_prod x (contDiff_spherePatch.differentiable (by simp) x.1),
      (hasFDerivAt_spherePatch x.1).fderiv] at hcast
    set d : ℝ × ℝ := tangentSpaceCastModel SphereModel x (w₁ - w₂)
    have hnorm := congrArg (fun z : ℝ³ ↦ ‖z‖ ^ 2) hcast
    rw [norm_zero, zero_pow two_ne_zero] at hnorm
    have hsum : d.1 ^ 2 * Real.cos x.1.2 ^ 2 + d.2 ^ 2 = 0 := by
      simpa only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', spherePatch_fderiv_norm_sq] using hnorm
    have hcos_pos : 0 < Real.cos x.1.2 := Real.cos_pos_of_mem_Ioo x.2.2
    have hd1 : d.1 = 0 := by
      have : d.1 ^ 2 * Real.cos x.1.2 ^ 2 = 0 := by nlinarith [sq_nonneg d.2, sq_nonneg d.1]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hcos_pos.ne'))
    have hd2 : d.2 = 0 := by
      have : d.2 ^ 2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg (Real.cos x.1.2)]
      exact sq_eq_zero_iff.mp this
    have hd0 : tangentSpaceCastModel SphereModel x (w₁ - w₂) = 0 := Prod.ext hd1 hd2
    exact sub_eq_zero.mp
      ((tangentSpaceCastModel SphereModel x).injective (hd0.trans (map_zero _).symm))
  finrank_add_one := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  unitNormal x := (tangentSpaceCastModel I3 (spherePatch x.1)).symm (-spherePatch x.1)
  contMDiff_unitNormal :=
    contMDiff_mk_model_space_sphere
      ((contMDiff_sphereModel_of_contDiff contDiff_spherePatch).comp contMDiff_subtype_val)
      ((contMDiff_sphereModel_of_contDiff contDiff_spherePatch.neg).comp contMDiff_subtype_val)
  norm_unitNormal x := by
    rw [norm_tangentSpaceCastModel_sphere, ContinuousLinearEquiv.apply_symm_apply, norm_neg,
      norm_spherePatch]
  inner_unitNormal_mfderiv x w := by
    rw [inner_tangentSpaceCastModel_sphere, ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceCastModel_mfderiv_open_prod x (contDiff_spherePatch.differentiable (by simp) x.1),
      (hasFDerivAt_spherePatch x.1).fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', inner_neg_left, inner_add_right, real_inner_smul_right,
      spherePatch_def, mk3_inner]
    linear_combination
      (Real.cos x.1.2 * Real.sin x.1.2 * (tangentSpaceCastModel SphereModel x w).2) *
        Real.sin_sq_add_cos_sq x.1.1

theorem sphereOrientedHypersurface_toFun (x : spherePatchDomain) :
    sphereOrientedHypersurface.toFun x = spherePatch x.1 := by
  rfl

theorem tangentSpaceCastModel_sphereOrientedHypersurface_unitNormal (x : spherePatchDomain) :
    tangentSpaceCastModel I3 (sphereOrientedHypersurface.toFun x)
      (sphereOrientedHypersurface.unitNormal x) = -sphereOrientedHypersurface.toFun x := by
  change tangentSpaceCastModel I3 (spherePatch x.1)
      ((tangentSpaceCastModel I3 (spherePatch x.1)).symm (-spherePatch x.1)) = -spherePatch x.1
  exact ContinuousLinearEquiv.apply_symm_apply _ _

/-- Explicit second fundamental form of `sphereOrientedHypersurface`:
$\langle \mathrm{II}(w, w), N\rangle = w_1^2 \cos^2 v + w_2^2$. -/
theorem inner_manifoldSecondFundamentalForm_sphereOrientedHypersurface
    (x : spherePatchDomain) (w : TangentSpace SphereModel x) :
    ⟪manifoldSecondFundamentalForm SphereModel I3 sphereOrientedHypersurface.toFun x w w,
        sphereOrientedHypersurface.unitNormal x⟫_ℝ =
      (tangentSpaceCastModel SphereModel x w).1 ^ 2 * Real.cos x.1.2 ^ 2 +
        (tangentSpaceCastModel SphereModel x w).2 ^ 2 := by
  rw [inner_manifoldSecondFundamentalForm_eq_norm_sq_of_unitSphere sphereOrientedHypersurface
    (fun y ↦ norm_spherePatch y.1) tangentSpaceCastModel_sphereOrientedHypersurface_unitNormal,
    norm_tangentSpaceCastModel_sphere]
  change ‖tangentSpaceCastModel I3 (spherePatch x.1)
      (mfderiv SphereModel I3 (fun y : spherePatchDomain ↦ spherePatch y.1) x w)‖ ^ 2 = _
  rw [tangentSpaceCastModel_mfderiv_open_prod x (contDiff_spherePatch.differentiable (by simp) x.1),
    (hasFDerivAt_spherePatch x.1).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', spherePatch_fderiv_norm_sq]

/-- `sphereOrientedHypersurface` is strictly convex (`IsConvexHypersurface`). -/
theorem isConvexHypersurface_sphereOrientedHypersurface :
    IsConvexHypersurface sphereOrientedHypersurface := by
  rw [isConvexHypersurface_def]
  intro x w hw
  rw [inner_manifoldSecondFundamentalForm_eq_norm_sq_of_unitSphere sphereOrientedHypersurface
    (fun y ↦ norm_spherePatch y.1) tangentSpaceCastModel_sphereOrientedHypersurface_unitNormal]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ hw
    (sphereOrientedHypersurface.injective_mfderiv x (h0.trans (map_zero _).symm)))

/-- Open unit disk $\{(x, y) \in \mathbb{R}^2 : x^2 + y^2 < 1\}$ parametrizing the northern
hemisphere of $\mathbb{S}^2$. -/
def hemisphereDomain : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1},
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const⟩

/-- Northern hemisphere graph map $(x, y) \mapsto (x, y, \sqrt{1 - x^2 - y^2})$ into
$\mathbb{S}^2$. -/
def hemispherePatch (p : ℝ × ℝ) : ℝ³ :=
  toLp 2 ![p.1, p.2, Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)]

private lemma norm_hemispherePatch {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 < 1) :
    ‖hemispherePatch p‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [hemispherePatch, mk3_norm_sq, Real.sq_sqrt (by linarith), one_pow]
  ring

private lemma contDiffAt_hemispherePatch {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 < 1) :
    ContDiffAt ℝ ∞ hemispherePatch p := by
  let toPi := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  refine toPi.contDiff.contDiffAt.comp p (contDiffAt_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiffAt_fst
  · exact contDiffAt_snd
  · exact ((contDiffAt_const.sub (contDiffAt_fst.pow 2)).sub (contDiffAt_snd.pow 2)).sqrt
      (by linarith)

private lemma hasFDerivAt_hemispherePatch {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 < 1) :
    let z := Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)
    HasFDerivAt hemispherePatch
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (toLp 2 ![1, 0, -p.1 / z]) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (toLp 2 ![0, 1, -p.2 / z])) p := by
  intro z
  have hz_pos : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by linarith
  have hz_ne : z ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
  let toPi := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have hg : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1 ^ 2 - q.2 ^ 2)
      ((-2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 :
        HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2) ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      refine ((hasDerivAt_pow 2 p.1).comp_hasFDerivAt p
        (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨w₁, w₂⟩
      simp
    have h2 :
        HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2) ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      refine ((hasDerivAt_pow 2 p.2).comp_hasFDerivAt p
        (hasFDerivAt_snd (𝕜 := ℝ))).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨w₁, w₂⟩
      simp
    refine (((hasFDerivAt_const (1 : ℝ) p).sub h1).sub h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨w₁, w₂⟩
    simp
    ring
  have hsqrt : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2))
      ((-p.1 / z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-p.2 / z) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((Real.hasDerivAt_sqrt hz_pos.ne').comp_hasFDerivAt p hg).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨w₁, w₂⟩
    simp [z]
    field_simp [hz_ne]
  have hpi : HasFDerivAt (fun q : ℝ × ℝ ↦ ![q.1, q.2, Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2)])
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ
        | 1 => ContinuousLinearMap.snd ℝ ℝ ℝ
        | 2 => (-p.1 / z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-p.2 / z) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact hasFDerivAt_fst
    · exact hasFDerivAt_snd
    · exact hsqrt
  refine (toPi.hasFDerivAt.comp p hpi).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨w₁, w₂⟩
  ext i
  fin_cases i
  · simp [toPi]
  · simp [toPi]
  · simp [toPi]
    ring

/-- The northern hemisphere graph patch as a genuine `OrientedHypersurface` in `ℝ³`. -/
def hemisphereOrientedHypersurface :
    OrientedHypersurface SphereModel hemisphereDomain I3 ℝ³ where
  toFun x := hemispherePatch x.1
  contMDiff_toFun x :=
    (contMDiffAt_sphereModel_iff_contDiffAt.mpr (contDiffAt_hemispherePatch x.2)).comp x
      contMDiff_subtype_val.contMDiffAt
  injective_mfderiv x := by
    intro w₁ w₂ hw
    have h0 : mfderiv SphereModel I3 (fun y : hemisphereDomain ↦ hemispherePatch y.1) x (w₁ - w₂) =
        0 := by
      rw [map_sub, hw, sub_self]
    have hcast := congrArg (tangentSpaceCastModel I3 (hemispherePatch x.1)) h0
    rw [map_zero,
      tangentSpaceCastModel_mfderiv_open_prod x ((contDiffAt_hemispherePatch x.2).differentiableAt
        (by simp)),
      (hasFDerivAt_hemispherePatch x.2).fderiv] at hcast
    have h1 := congrArg (fun z : ℝ³ ↦ z.ofLp 0) hcast
    have h2 := congrArg (fun z : ℝ³ ↦ z.ofLp 1) hcast
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ofLp_add, ofLp_smul, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_add, ofLp_zero, Pi.zero_apply] at h1 h2
    have hd0 : tangentSpaceCastModel SphereModel x (w₁ - w₂) = 0 := Prod.ext h1 h2
    exact sub_eq_zero.mp
      ((tangentSpaceCastModel SphereModel x).injective (hd0.trans (map_zero _).symm))
  finrank_add_one := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  unitNormal x := (tangentSpaceCastModel I3 (hemispherePatch x.1)).symm (-hemispherePatch x.1)
  contMDiff_unitNormal :=
    contMDiff_mk_model_space_sphere
      (fun x ↦ (contMDiffAt_sphereModel_iff_contDiffAt.mpr (contDiffAt_hemispherePatch x.2)).comp x
        contMDiff_subtype_val.contMDiffAt)
      (fun x ↦
        (contMDiffAt_sphereModel_iff_contDiffAt.mpr (contDiffAt_hemispherePatch x.2).neg).comp x
          contMDiff_subtype_val.contMDiffAt)
  norm_unitNormal x := by
    rw [norm_tangentSpaceCastModel_sphere, ContinuousLinearEquiv.apply_symm_apply, norm_neg,
      norm_hemispherePatch x.2]
  inner_unitNormal_mfderiv x w := by
    have hz_pos : 0 < 1 - x.1.1 ^ 2 - x.1.2 ^ 2 := by
      linarith [show x.1.1 ^ 2 + x.1.2 ^ 2 < 1 from x.2]
    have hz_ne : Real.sqrt (1 - x.1.1 ^ 2 - x.1.2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
    rw [inner_tangentSpaceCastModel_sphere, ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceCastModel_mfderiv_open_prod x ((contDiffAt_hemispherePatch x.2).differentiableAt
        (by simp)),
      (hasFDerivAt_hemispherePatch x.2).fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', inner_neg_left, inner_add_right, real_inner_smul_right,
      hemispherePatch, mk3_inner]
    field_simp [hz_ne]
    ring

theorem hemisphereOrientedHypersurface_toFun (x : hemisphereDomain) :
    hemisphereOrientedHypersurface.toFun x = hemispherePatch x.1 := by
  rfl

theorem tangentSpaceCastModel_hemisphereOrientedHypersurface_unitNormal (x : hemisphereDomain) :
    tangentSpaceCastModel I3 (hemisphereOrientedHypersurface.toFun x)
      (hemisphereOrientedHypersurface.unitNormal x) = -hemisphereOrientedHypersurface.toFun x := by
  change tangentSpaceCastModel I3 (hemispherePatch x.1)
      ((tangentSpaceCastModel I3 (hemispherePatch x.1)).symm (-hemispherePatch x.1)) =
      -hemispherePatch x.1
  exact ContinuousLinearEquiv.apply_symm_apply _ _

/-- `hemisphereOrientedHypersurface` is strictly convex (`IsConvexHypersurface`). -/
theorem isConvexHypersurface_hemisphereOrientedHypersurface :
    IsConvexHypersurface hemisphereOrientedHypersurface := by
  rw [isConvexHypersurface_def]
  intro x w hw
  rw [inner_manifoldSecondFundamentalForm_eq_norm_sq_of_unitSphere hemisphereOrientedHypersurface
    (fun y ↦ norm_hemispherePatch y.2)
    tangentSpaceCastModel_hemisphereOrientedHypersurface_unitNormal]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ hw
    (hemisphereOrientedHypersurface.injective_mfderiv x (h0.trans (map_zero _).symm)))

/-- Unit-speed latitude circle at $v = \pi/4$ on $\mathbb{S}^2 \subset \mathbb{R}^3$, with period
$\ell = \sqrt{2}\pi$, curvature $\kappa = \sqrt{2}$, torsion $\tau = 0$, and tilted surface
normal ($\langle N_S, P\rangle = \sqrt{2}/2$, so $N_S \neq \pm P$). -/
def sphereLatitudeCurve (t : ℝ) : ℝ³ :=
  toLp 2 ![(Real.sqrt 2 / 2) * Real.cos (Real.sqrt 2 * t),
    (Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * t), Real.sqrt 2 / 2]

/-- Closed lift of `sphereLatitudeCurve` into `hemisphereDomain`. -/
def hemisphereLatitudeCurveIn (t : ℝ) : hemisphereDomain :=
  ⟨((Real.sqrt 2 / 2) * Real.cos (Real.sqrt 2 * t),
    (Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * t)), by
    change ((Real.sqrt 2 / 2) * Real.cos (Real.sqrt 2 * t)) ^ 2 +
      ((Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * t)) ^ 2 < 1
    have hsc := Real.sin_sq_add_cos_sq (Real.sqrt 2 * t)
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith⟩

/-- Lift of `sphereLatitudeCurve` into `spherePatchDomain` at constant latitude $v = \pi/4$. -/
def sphereLatitudeCurveIn (t : ℝ) : spherePatchDomain :=
  ⟨(Real.sqrt 2 * t, Real.pi / 4), ⟨trivial, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

private lemma spherePatch_comp_latitude :
    sphereOrientedHypersurface.toFun ∘ sphereLatitudeCurveIn = sphereLatitudeCurve := by
  funext t
  simp [sphereOrientedHypersurface_toFun, spherePatch, sphereLatitudeCurveIn, sphereLatitudeCurve,
    Real.cos_pi_div_four, Real.sin_pi_div_four]

private lemma hemispherePatch_comp_latitude :
    hemisphereOrientedHypersurface.toFun ∘ hemisphereLatitudeCurveIn = sphereLatitudeCurve := by
  funext t
  have hsc := Real.sin_sq_add_cos_sq (Real.sqrt 2 * t)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hval : 1 - ((Real.sqrt 2 / 2) * Real.cos (Real.sqrt 2 * t)) ^ 2 -
      ((Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * t)) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
    nlinarith
  simp only [Function.comp_apply, hemisphereOrientedHypersurface_toFun, hemispherePatch,
    hemisphereLatitudeCurveIn, sphereLatitudeCurve, hval,
    Real.sqrt_sq (show (0 : ℝ) ≤ Real.sqrt 2 / 2 by positivity)]

/-- **Intended-domain non-vacuity witness (curved convex sphere $S^2 \subset \mathbb{R}^3$)**:
along the closed latitude circle `sphereLatitudeCurve` at $v = \pi/4$ on the strictly convex
northern hemisphere `hemisphereOrientedHypersurface` (whose curve also lifts to
`sphereOrientedHypersurface`), all main hypotheses of the paper hold jointly with non-degenerate
tilted normal $N_S \neq \pm P$, and the total torsion vanishes. -/
theorem convex_sphere_joint_witness :
    let ℓ := Real.sqrt 2 * Real.pi
    ∃ (hγ_S : ContMDiff 𝓘(ℝ, ℝ) SphereModel ∞ hemisphereLatitudeCurveIn),
      IsConvexHypersurface sphereOrientedHypersurface ∧
      IsConvexHypersurface hemisphereOrientedHypersurface ∧
      hemisphereOrientedHypersurface.toFun ∘ hemisphereLatitudeCurveIn = sphereLatitudeCurve ∧
      Function.Periodic hemisphereLatitudeCurveIn ℓ ∧
      Function.Periodic sphereLatitudeCurve ℓ ∧
      IsUnitSpeedCurve I3 sphereLatitudeCurve ∧
      HasNonvanishingCurvature I3 sphereLatitudeCurve ∧
      IsFrenetCurveWith I3 sphereLatitudeCurve (negBinormalSection sphereLatitudeCurve) ∧
      IsThreeDimensionalCurveWith I3 sphereLatitudeCurve (negBinormalSection sphereLatitudeCurve) ∧
      IsWellPositioned I3 sphereLatitudeCurve
        (hemisphereOrientedHypersurface.alongCurve hemisphereLatitudeCurveIn hγ_S).unitNormalAlong
        (negBinormalSection sphereLatitudeCurve) ∧
      IsLineOfCurvature
        (hemisphereOrientedHypersurface.alongCurve hemisphereLatitudeCurveIn hγ_S) ∧
      (∀ t, (hemisphereOrientedHypersurface.alongCurve hemisphereLatitudeCurveIn
          hγ_S).unitNormalAlong t ≠
        frenetPrincipalNormal I3 (hemisphereOrientedHypersurface.toFun ∘
          hemisphereLatitudeCurveIn) t) ∧
      ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I3 sphereLatitudeCurve
        (negBinormalSection sphereLatitudeCurve) t = 0 ∧
      ∫ t in (0 : ℝ)..ℓ, InnerProductGeometry.frenetTorsion sphereLatitudeCurve t = 0 := by
  intro ℓ
  have hγ_S : ContMDiff 𝓘(ℝ, ℝ) SphereModel ∞ hemisphereLatitudeCurveIn :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff hemisphereDomain hemisphereLatitudeCurveIn).mp <|
      contMDiff_to_sphereModel_of_contDiff <|
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).prodMk
          (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hcomp : hemisphereOrientedHypersurface.toFun ∘ hemisphereLatitudeCurveIn =
      sphereLatitudeCurve := hemispherePatch_comp_latitude
  have hγ_cd : ContDiff ℝ ∞ sphereLatitudeCurve := by
    rw [← hcomp]
    exact contMDiff_iff_contDiff.mp (hemisphereOrientedHypersurface.contMDiff_toFun.comp hγ_S)
  have hd1 (t : ℝ) : deriv sphereLatitudeCurve t =
      toLp 2 ![-Real.sin (Real.sqrt 2 * t), Real.cos (Real.sqrt 2 * t), 0] := by
    let toPi := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
    have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); linarith
    have hpi : HasDerivAt (fun s : ℝ ↦ ![(Real.sqrt 2 / 2) * Real.cos (Real.sqrt 2 * s),
        (Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * s), Real.sqrt 2 / 2])
        ![-Real.sin (Real.sqrt 2 * t), Real.cos (Real.sqrt 2 * t), 0] t := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · have := ((Real.hasDerivAt_cos (Real.sqrt 2 * t)).comp t
          ((hasDerivAt_id t).const_mul (Real.sqrt 2))).const_mul (Real.sqrt 2 / 2)
        refine this.congr_deriv ?_
        change Real.sqrt 2 / 2 * (-Real.sin (Real.sqrt 2 * t) * (Real.sqrt 2 * 1)) =
          -Real.sin (Real.sqrt 2 * t)
        linear_combination -Real.sin (Real.sqrt 2 * t) * hsq
      · have := ((Real.hasDerivAt_sin (Real.sqrt 2 * t)).comp t
          ((hasDerivAt_id t).const_mul (Real.sqrt 2))).const_mul (Real.sqrt 2 / 2)
        refine this.congr_deriv ?_
        change Real.sqrt 2 / 2 * (Real.cos (Real.sqrt 2 * t) * (Real.sqrt 2 * 1)) =
          Real.cos (Real.sqrt 2 * t)
        linear_combination Real.cos (Real.sqrt 2 * t) * hsq
      · exact hasDerivAt_const t _
    exact (toPi.hasFDerivAt.comp_hasDerivAt t hpi).deriv
  have hd2 (t : ℝ) : deriv (deriv sphereLatitudeCurve) t =
      toLp 2 ![-(Real.sqrt 2 * Real.cos (Real.sqrt 2 * t)),
        -(Real.sqrt 2 * Real.sin (Real.sqrt 2 * t)), 0] := by
    have hfun : deriv sphereLatitudeCurve = fun s ↦
        toLp 2 ![-Real.sin (Real.sqrt 2 * s), Real.cos (Real.sqrt 2 * s), 0] := funext hd1
    rw [hfun]
    let toPi := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
    have hpi : HasDerivAt (fun s : ℝ ↦ ![-Real.sin (Real.sqrt 2 * s),
        Real.cos (Real.sqrt 2 * s), (0 : ℝ)])
        ![-(Real.sqrt 2 * Real.cos (Real.sqrt 2 * t)),
          -(Real.sqrt 2 * Real.sin (Real.sqrt 2 * t)), 0] t := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · have := ((Real.hasDerivAt_sin (Real.sqrt 2 * t)).comp t
          ((hasDerivAt_id t).const_mul (Real.sqrt 2))).neg
        refine this.congr_deriv ?_; simp [mul_comm]
      · have := (Real.hasDerivAt_cos (Real.sqrt 2 * t)).comp t
          ((hasDerivAt_id t).const_mul (Real.sqrt 2))
        refine this.congr_deriv ?_; simp [mul_comm]
      · exact hasDerivAt_const t (0 : ℝ)
    exact (toPi.hasFDerivAt.comp_hasDerivAt t hpi).deriv
  have hspeed (t : ℝ) : ‖deriv sphereLatitudeCurve t‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [hd1 t, mk3_norm_sq, one_pow]
    have hsc := Real.sin_sq_add_cos_sq (Real.sqrt 2 * t)
    linarith
  have hacc (t : ℝ) : deriv (deriv sphereLatitudeCurve) t ≠ 0 := fun h0 ↦ by
    have hn := congrArg (fun z : ℝ³ ↦ ‖z‖ ^ 2) h0
    rw [hd2 t, mk3_norm_sq, norm_zero, zero_pow two_ne_zero] at hn
    have hsc := Real.sin_sq_add_cos_sq (Real.sqrt 2 * t)
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hper_S : Function.Periodic hemisphereLatitudeCurveIn ℓ := fun t ↦ Subtype.ext <| by
    have harg : Real.sqrt 2 * (t + ℓ) = Real.sqrt 2 * t + 2 * Real.pi := by
      dsimp only [ℓ]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination Real.pi * hsq
    simp [hemisphereLatitudeCurveIn, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hper : Function.Periodic sphereLatitudeCurve ℓ := fun t ↦ by
    rw [← hcomp]; exact congrArg hemisphereOrientedHypersurface.toFun (hper_S t)
  have hloc : IsLineOfCurvature
      (hemisphereOrientedHypersurface.alongCurve hemisphereLatitudeCurveIn hγ_S) := by
    rw [isLineOfCurvature_def]
    intro t
    refine ⟨1, ?_⟩
    let σc := hemisphereOrientedHypersurface.alongCurve hemisphereLatitudeCurveIn hγ_S
    change shapeOpCurveVelocity σc t = (1 : ℝ) •
      curveVelocity I3 (hemisphereOrientedHypersurface.toFun ∘ hemisphereLatitudeCurveIn) t
    rw [one_smul, shapeOpCurveVelocity_def]
    have hN1 : ∀ s, Orthonormal ℝ (fun i : Fin 1 ↦ (![σc.unitNormalAlong] : Fin 1 → _) i s) :=
      fun s ↦ by
        rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j
        simp [σc.norm_unitNormalAlong s]
    rw [tangentialProj_orthoComplSpan hN1, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, σc.isUnitNormalAlong.inner_alongCurve_self t, zero_smul,
      sub_zero]
    apply (tangentSpaceCastModel I3 ((hemisphereOrientedHypersurface.toFun ∘
      hemisphereLatitudeCurveIn) t)).injective
    rw [map_neg, tangentSpaceCastModel_alongCurve_model_space,
      tangentSpaceCastModel_curveVelocity_model_space]
    have hfun : (fun s ↦ tangentSpaceCastModel I3 ((hemisphereOrientedHypersurface.toFun ∘
        hemisphereLatitudeCurveIn) s) (σc.unitNormalAlong s)) =
        -(hemisphereOrientedHypersurface.toFun ∘ hemisphereLatitudeCurveIn) := by
      funext s
      dsimp only [σc, Pi.neg_apply, Function.comp_apply]
      rw [OrientedHypersurface.alongCurve_unitNormalAlong]
      exact tangentSpaceCastModel_hemisphereOrientedHypersurface_unitNormal
        (hemisphereLatitudeCurveIn s)
    rw [hfun, deriv.neg', neg_neg]
  have hF := isFrenetCurveWith_negBinormalSection hγ_cd hspeed hacc
  have h3d := isThreeDimensionalCurveWith_negBinormalSection hγ_cd hspeed hacc
  have hσ_N_ne_P (t : ℝ) :
      (hemisphereOrientedHypersurface.alongCurve hemisphereLatitudeCurveIn hγ_S).unitNormalAlong
          t ≠
        frenetPrincipalNormal I3 (hemisphereOrientedHypersurface.toFun ∘
          hemisphereLatitudeCurveIn) t := by
    intro heq
    have hcast := congrArg (tangentSpaceCastModel I3 ((hemisphereOrientedHypersurface.toFun ∘
      hemisphereLatitudeCurveIn) t)) heq
    have hlhs : tangentSpaceCastModel I3 ((hemisphereOrientedHypersurface.toFun ∘
        hemisphereLatitudeCurveIn) t)
        ((hemisphereOrientedHypersurface.alongCurve hemisphereLatitudeCurveIn hγ_S).unitNormalAlong
          t) = -sphereLatitudeCurve t := by
      rw [OrientedHypersurface.alongCurve_unitNormalAlong, Function.comp_apply,
        tangentSpaceCastModel_hemisphereOrientedHypersurface_unitNormal]
      have ht := congrFun hcomp t
      simpa only [Function.comp_apply] using congrArg Neg.neg ht
    have hrhs : tangentSpaceCastModel I3 ((hemisphereOrientedHypersurface.toFun ∘
        hemisphereLatitudeCurveIn) t)
        (frenetPrincipalNormal I3 (hemisphereOrientedHypersurface.toFun ∘
          hemisphereLatitudeCurveIn) t) =
        ‖deriv (deriv sphereLatitudeCurve) t‖⁻¹ • deriv (deriv sphereLatitudeCurve) t := by
      have hγ_cd' : ContDiff ℝ ∞ (hemisphereOrientedHypersurface.toFun ∘
          hemisphereLatitudeCurveIn) := hcomp.symm ▸ hγ_cd
      have hspeed' : ∀ s, ‖deriv (hemisphereOrientedHypersurface.toFun ∘
          hemisphereLatitudeCurveIn) s‖ = 1 := hcomp.symm ▸ hspeed
      rw [frenetPrincipalNormal_eq_principalNormal hγ_cd' hspeed' t,
        InnerProductGeometry.principalNormal_def,
        curveNormalAccel_eq_deriv_deriv_sphere hγ_cd' hspeed' t, hcomp]
    have heq' : -sphereLatitudeCurve t =
        ‖deriv (deriv sphereLatitudeCurve) t‖⁻¹ • deriv (deriv sphereLatitudeCurve) t :=
      hlhs.symm.trans (hcast.trans hrhs)
    rw [hd2 t] at heq'
    have hz := congrArg (fun z : ℝ³ ↦ z.ofLp 2) heq'
    simp only [sphereLatitudeCurve, ofLp_neg, ofLp_smul, Pi.neg_apply, Pi.smul_apply,
      Matrix.cons_val, smul_eq_mul, mul_zero] at hz
    have hpos : 0 < Real.sqrt 2 / 2 := by positivity
    linarith
  have hτ_zero :
      ∫ t in (0 : ℝ)..ℓ, InnerProductGeometry.frenetTorsion sphereLatitudeCurve t = 0 := by
    rw [← hcomp]
    exact totalFrenetTorsion_eq_zero_of_convex_orientedSurface_euclidean3
      hemisphereOrientedHypersurface isConvexHypersurface_hemisphereOrientedHypersurface
      (by positivity) hγ_S hper_S (hcomp.symm ▸ hspeed) (hcomp.symm ▸ hacc) hloc
  have hτ_int_zero : ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I3 sphereLatitudeCurve
      (negBinormalSection sphereLatitudeCurve) t = 0 := by
    calc ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I3 sphereLatitudeCurve
          (negBinormalSection sphereLatitudeCurve) t
        = ∫ t in (0 : ℝ)..ℓ, InnerProductGeometry.frenetTorsion sphereLatitudeCurve t :=
          intervalIntegral.integral_congr fun t _ ↦
            frenetCurveTorsion_negBinormalSection hγ_cd hspeed hacc t
      _ = 0 := hτ_zero
  have hwp : IsWellPositioned I3 sphereLatitudeCurve
      (hemisphereOrientedHypersurface.alongCurve hemisphereLatitudeCurveIn hγ_S).unitNormalAlong
      (negBinormalSection sphereLatitudeCurve) := by
    have hN_un : IsUnitNormalAlong I3 sphereLatitudeCurve
        (hemisphereOrientedHypersurface.alongCurve hemisphereLatitudeCurveIn
          hγ_S).unitNormalAlong := by
      have h := (hemisphereOrientedHypersurface.alongCurve hemisphereLatitudeCurveIn
        hγ_S).isUnitNormalAlong
      have htr : ∀ {γ₁ γ₂ : ℝ → ℝ³} (heq : γ₁ = γ₂) (N : ∀ t, TangentSpace I3 (γ₁ t)),
          IsUnitNormalAlong I3 γ₁ N → IsUnitNormalAlong I3 γ₂ N := by
        rintro γ₁ _ rfl N hN; exact hN
      exact htr hcomp _ h
    exact isWellPositioned_of_finrank_eq_three finrank_euclideanSpace_fin hF hN_un
  exact ⟨hγ_S, isConvexHypersurface_sphereOrientedHypersurface,
    isConvexHypersurface_hemisphereOrientedHypersurface, hcomp, hper_S, hper,
    isUnitSpeedCurve_euclidean3 hγ_cd hspeed, hasNonvanishingCurvature_euclidean3 hγ_cd hspeed hacc,
    hF, h3d, hwp, hloc, hσ_N_ne_P, hτ_int_zero, hτ_zero⟩

end ConvexSphereWitness

end Papers.arxiv_2308_12684
