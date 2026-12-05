module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Pairs of associated Yamabe
   almost solitons with vertical potential on almost contact complex Riemannian manifolds",
   arXiv:2305.17508 (v1), https://arxiv.org/abs/2305.17508, DOI:
   https://doi.org/10.3390/math11132870. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17508.ConeGeometry

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Conformal 2-Dimensional Almost Complex Norden Surface Family on `ℝ × ℝ`

Coordinate construction and curvature formulas for the 2-dimensional conformal almost complex
Norden surface family `(ℝ², J_std, e^{2 u} (dx² - dy²))` used in the Section 6 examples of
Mancho Manev, *Pairs of associated Yamabe almost solitons with vertical potential on almost contact
complex Riemannian manifolds* (`arXiv:2305.17508v1`).

## Main declarations

- **Metric and Norden structure**:
  `conformalNordenMetric`, `conformalNordenMetric_apply`, `conformalNordenSurface`,
  `conformalNordenSurface_metric`, `conformalNordenSurface_J_apply`,
  `conformalNordenSurface_associatedMetric_apply`.
- **Levi-Civita connections**:
  `conformalNordenSurface_leviCivitaConnection` (`∇'`),
  `conformalNordenSurface_twin_leviCivitaConnection` (`∇̃'`).
- **Sectional curvatures and coordinate criterion**:
  `constFieldR2`, `constFieldR2_def`, `constFieldR2_apply`, `contMDiff_constFieldR2`,
  `conformalNordenSurface_sectionalCurvature` (`K'(x, y) = -e^{-2 u} (u_{xx} - u_{yy})`),
  `conformalNordenSurface_twin_sectionalCurvature` (`K̃'(x, y) = 2 e^{-2 u} u_{xy}`),
  `hasConstSectionalCurvature_of_coord_r2`, `conformalNordenSurface_isNonDegeneratePlane_std`.

## Source correspondence

- `main.tex` (`arXiv:2305.17508v1`), Section 6:
  2-dimensional almost complex Norden base manifolds `(N, J, g')` and associated structures
  `(N, J, g̃')` supporting the warped-cone construction.

## Formalization notes

None; concrete conformal surface examples and Section 6 discrepancies built from
`conformalNordenSurface` are documented in `Papers/arxiv_2305_17508/README.md` (`## Formalization
Notes`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_17508

/-! ### Conformal 2D Norden Surface Family on `ℝ × ℝ` -/

section ConformalNordenSurface

private def stdNordenBilin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma stdNordenBilin_apply (v w : ℝ × ℝ) :
    stdNordenBilin v w = v.1 * w.1 - v.2 * w.2 := by
  simp [stdNordenBilin]

private lemma stdNordenBilin_nondegenerate : stdNordenBilin.toBilinForm.Nondegenerate := by
  have hleft : ∀ v : ℝ × ℝ, (∀ w : ℝ × ℝ, stdNordenBilin v w = 0) → v = 0 := fun v hv ↦ by
    have h1 := hv (1, 0); have h2 := hv (0, 1)
    simp only [stdNordenBilin_apply, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    exact Prod.ext h1 h2
  refine ⟨hleft, fun w hw ↦ hleft w fun v ↦ ?_⟩
  rw [show stdNordenBilin w v = stdNordenBilin v w by simp [stdNordenBilin_apply]; ring]
  exact hw v

private lemma contMDiff_stdNordenBilin :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × ℝ ↦ TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
        (E := fun q : ℝ × ℝ ↦
          TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] ℝ)
        p (stdNordenBilin :
          TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ)) := by
  have : ∀ q : ℝ × ℝ, ContinuousAdd (TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] ℝ) := fun _ ↦ inferInstance
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (F₁ := ℝ × ℝ) (V := TangentSpace 𝓘(ℝ, ℝ × ℝ))
    (F₂ := (ℝ × ℝ) →L[ℝ] ℝ) (W := fun y : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] ℝ)
    (c := fun _ ↦ stdNordenBilin) fun a x _ hx₂ ↦ ?_
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space]
  let L : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ := stdNordenBilin u
  change ((trivializationAt ((ℝ × ℝ) →L[ℝ] ℝ)
    (fun y : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
  dsimp only
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl

private def expStdNordenBilin (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ :=
  Real.exp (2 * u p) • stdNordenBilin

private lemma expStdNordenBilin_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    expStdNordenBilin u p v w =
      Real.exp (2 * u p) *
        ((NormedSpace.fromTangentSpace p v).1 * (NormedSpace.fromTangentSpace p w).1 -
          (NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p w).2) := by
  change Real.exp (2 * u p) *
      stdNordenBilin (NormedSpace.fromTangentSpace p v) (NormedSpace.fromTangentSpace p w) = _
  rw [stdNordenBilin_apply]

private lemma contMDiff_exp_smul_stdNordenBilin {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × ℝ ↦ TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
        (E := fun q : ℝ × ℝ ↦
          TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] ℝ)
        p (expStdNordenBilin u p)) := by
  have hexp : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ Real.exp (2 * u p)) :=
    (contMDiff_iff_contDiff (𝕜 := ℝ) (E := ℝ × ℝ) (E' := ℝ) (n := ∞)).mpr
      ((contDiff_const.mul hu).exp)
  exact ContMDiff.smul_section (I := 𝓘(ℝ, ℝ × ℝ)) hexp contMDiff_stdNordenBilin

/-- The conformal 2-dimensional almost complex Norden metric
`g'_p(v, w) = e^{2 u(p)} (v₁ w₁ - v₂ w₂)` on `ℝ × ℝ`. -/
def conformalNordenMetric (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) where
  toContMDiffSection := ⟨expStdNordenBilin u, contMDiff_exp_smul_stdNordenBilin hu⟩
  symm p := ⟨fun v w ↦ by
    change expStdNordenBilin u p v w = expStdNordenBilin u p w v
    simp only [expStdNordenBilin_apply]; ring⟩
  nondegenerate p := by
    have hexp : Real.exp (2 * u p) ≠ 0 := (Real.exp_pos _).ne'
    refine ⟨fun v hv ↦ (NormedSpace.fromTangentSpace p).injective
        (stdNordenBilin_nondegenerate.1 (NormedSpace.fromTangentSpace p v) fun w ↦ ?_),
      fun w hw ↦ (NormedSpace.fromTangentSpace p).injective
        (stdNordenBilin_nondegenerate.2 (NormedSpace.fromTangentSpace p w) fun v ↦ ?_)⟩
    · have h := hv ((NormedSpace.fromTangentSpace p).symm w)
      change expStdNordenBilin u p v ((NormedSpace.fromTangentSpace p).symm w) = 0 at h
      rw [expStdNordenBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
        ← stdNordenBilin_apply] at h
      exact (mul_eq_zero.mp h).resolve_left hexp
    · have h := hw ((NormedSpace.fromTangentSpace p).symm v)
      change expStdNordenBilin u p ((NormedSpace.fromTangentSpace p).symm v) w = 0 at h
      rw [expStdNordenBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
        ← stdNordenBilin_apply] at h
      exact (mul_eq_zero.mp h).resolve_left hexp

@[simp] theorem conformalNordenMetric_apply (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (p : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalNordenMetric u hu p v w =
      Real.exp (2 * u p) *
        ((NormedSpace.fromTangentSpace p v).1 * (NormedSpace.fromTangentSpace p w).1 -
          (NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p w).2) := by
  exact expStdNordenBilin_apply u p v w

/-- The 2-dimensional conformal almost complex Norden surface
`(ℝ², J_std, e^{2 u} (dx² - dy²))`. -/
def conformalNordenSurface (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u) :
    Manifold.NordenStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  toAlmostComplex := TauCeti.SmoothAlmostComplexStructure.product ℝ
  metric := conformalNordenMetric u hu
  metric_apply_J_J p v w := by
    rw [conformalNordenMetric_apply, conformalNordenMetric_apply]
    have hJv : NormedSpace.fromTangentSpace p
          (TauCeti.SmoothAlmostComplexStructure.product ℝ p v) =
        (-(NormedSpace.fromTangentSpace p v).2, (NormedSpace.fromTangentSpace p v).1) :=
      TauCeti.SmoothAlmostComplexStructure.product_apply p (NormedSpace.fromTangentSpace p v)
    have hJw : NormedSpace.fromTangentSpace p
          (TauCeti.SmoothAlmostComplexStructure.product ℝ p w) =
        (-(NormedSpace.fromTangentSpace p w).2, (NormedSpace.fromTangentSpace p w).1) :=
      TauCeti.SmoothAlmostComplexStructure.product_apply p (NormedSpace.fromTangentSpace p w)
    change Real.exp (2 * u p) *
        ((NormedSpace.fromTangentSpace p
            (TauCeti.SmoothAlmostComplexStructure.product ℝ p v)).1 *
          (NormedSpace.fromTangentSpace p
            (TauCeti.SmoothAlmostComplexStructure.product ℝ p w)).1 -
        (NormedSpace.fromTangentSpace p
            (TauCeti.SmoothAlmostComplexStructure.product ℝ p v)).2 *
          (NormedSpace.fromTangentSpace p
            (TauCeti.SmoothAlmostComplexStructure.product ℝ p w)).2) = _
    rw [hJv, hJw]; ring

@[simp] theorem conformalNordenSurface_metric (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u) :
    (conformalNordenSurface u hu).metric = conformalNordenMetric u hu := by rfl

@[simp] theorem conformalNordenSurface_J_apply (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    NormedSpace.fromTangentSpace p ((conformalNordenSurface u hu).J p v) =
      (-(NormedSpace.fromTangentSpace p v).2, (NormedSpace.fromTangentSpace p v).1) :=
  TauCeti.SmoothAlmostComplexStructure.product_apply p (NormedSpace.fromTangentSpace p v)

theorem conformalNordenSurface_associatedMetric_apply (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (p : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (conformalNordenSurface u hu).associatedMetric p v w =
      -Real.exp (2 * u p) *
        ((NormedSpace.fromTangentSpace p v).1 * (NormedSpace.fromTangentSpace p w).2 +
          (NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p w).1) := by
  rw [Manifold.NordenStructure.associatedMetric_apply, conformalNordenSurface_metric,
    conformalNordenMetric_apply, conformalNordenSurface_J_apply]
  ring

private lemma differentiableAt_fromTangentSpace {V : Π q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    {q : ℝ × ℝ} (hV : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (T% V) q) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ NormedSpace.fromTangentSpace z (V z)) q :=
  (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ) (E := ℝ × ℝ)).mp hV

private def flatR2Cov :
    CovariantDerivative 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (fun x : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x) where
  toFun Y p :=
    (NormedSpace.fromTangentSpace p).symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun q : ℝ × ℝ ↦ NormedSpace.fromTangentSpace q (Y q)) p).comp
        (NormedSpace.fromTangentSpace p).toContinuousLinearMap)
  isCovariantDerivativeOnUniv := by
    refine ⟨fun {σ σ' x} hσ hσ' _ ↦ ?_, fun {σ g x} hσ hg _ ↦ ?_⟩
    · have hfσ := differentiableAt_fromTangentSpace hσ
      have hfσ' := differentiableAt_fromTangentSpace hσ'
      refine ContinuousLinearMap.ext fun v ↦ (NormedSpace.fromTangentSpace x).injective ?_
      change fderiv ℝ (fun q : ℝ × ℝ ↦
            NormedSpace.fromTangentSpace q (σ q) + NormedSpace.fromTangentSpace q (σ' q)) x
          (NormedSpace.fromTangentSpace x v) =
        fderiv ℝ (fun q ↦ NormedSpace.fromTangentSpace q (σ q)) x
            (NormedSpace.fromTangentSpace x v) +
          fderiv ℝ (fun q ↦ NormedSpace.fromTangentSpace q (σ' q)) x
            (NormedSpace.fromTangentSpace x v)
      rw [fderiv_fun_add hfσ hfσ', add_apply]
    · have hfσ := differentiableAt_fromTangentSpace hσ
      have hfg : DifferentiableAt ℝ g x := mdifferentiableAt_iff_differentiableAt.mp hg
      refine ContinuousLinearMap.ext fun v ↦ (NormedSpace.fromTangentSpace x).injective ?_
      change fderiv ℝ (fun q : ℝ × ℝ ↦ g q • NormedSpace.fromTangentSpace q (σ q)) x
          (NormedSpace.fromTangentSpace x v) =
        g x • fderiv ℝ (fun q ↦ NormedSpace.fromTangentSpace q (σ q)) x
            (NormedSpace.fromTangentSpace x v) +
          mvfderiv 𝓘(ℝ, ℝ × ℝ) g x v • NormedSpace.fromTangentSpace x (σ x)
      rw [fderiv_fun_smul hfg hfσ, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        TauCeti.mvfderiv_eq_fderiv_apply]; rfl

private lemma flatR2Cov_apply (Y : Π q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q)
    (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    NormedSpace.fromTangentSpace p (flatR2Cov Y p v) =
      fderiv ℝ (fun q : ℝ × ℝ ↦ NormedSpace.fromTangentSpace q (Y q)) p
        (NormedSpace.fromTangentSpace p v) := rfl

private lemma torsion_addOneForm_flatR2Cov
    (A : Π p : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    (hAsymm : ∀ p v w, A p v w = A p w v) :
    (flatR2Cov.addOneForm A).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y p _ _
  apply (NormedSpace.fromTangentSpace p).injective
  have hbr : NormedSpace.fromTangentSpace p (mlieBracket 𝓘(ℝ, ℝ × ℝ) X Y p) =
      fderiv ℝ (fun q : ℝ × ℝ ↦ NormedSpace.fromTangentSpace q (Y q)) p
          (NormedSpace.fromTangentSpace p (X p)) -
        fderiv ℝ (fun q : ℝ × ℝ ↦ NormedSpace.fromTangentSpace q (X q)) p
          (NormedSpace.fromTangentSpace p (Y p)) := by
    have hm := congrFun (VectorField.mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := ℝ × ℝ)
      (V := fun q : ℝ × ℝ ↦ (NormedSpace.fromTangentSpace q (X q) : TangentSpace 𝓘(ℝ, ℝ × ℝ) q))
      (W := fun q : ℝ × ℝ ↦ (NormedSpace.fromTangentSpace q (Y q) : TangentSpace 𝓘(ℝ, ℝ × ℝ) q))) p
    rwa [VectorField.lieBracket_eq] at hm
  rw [CovariantDerivative.addOneForm_apply, CovariantDerivative.addOneForm_apply,
    add_apply, add_apply, map_sub, map_add, map_add, flatR2Cov_apply, flatR2Cov_apply,
    hAsymm p (X p) (Y p), hbr]
  abel

private def conformalChristoffelCLM (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let ux := fderiv ℝ u p (1, 0)
  let uy := fderiv ℝ u p (0, 1)
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let α := ux • (π₁.smulRight π₁ + π₂.smulRight π₂) + uy • (π₁.smulRight π₂ + π₂.smulRight π₁)
  let β := uy • (π₁.smulRight π₁ + π₂.smulRight π₂) + ux • (π₁.smulRight π₂ + π₂.smulRight π₁)
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (α w).prod (β w)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
        Prod.ext (by simp [map_add]) (by simp [map_add])
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
        Prod.ext (by simp [map_smul]) (by simp [map_smul]) }

private def conformalChristoffel (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  conformalChristoffelCLM u p

private lemma conformalChristoffel_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (w v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    NormedSpace.fromTangentSpace p (conformalChristoffel u p w v) =
      (fderiv ℝ u p (1, 0) * ((NormedSpace.fromTangentSpace p v).1 *
            (NormedSpace.fromTangentSpace p w).1 +
          (NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p w).2) +
          fderiv ℝ u p (0, 1) * ((NormedSpace.fromTangentSpace p v).1 *
            (NormedSpace.fromTangentSpace p w).2 +
          (NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p w).1),
        fderiv ℝ u p (0, 1) * ((NormedSpace.fromTangentSpace p v).1 *
            (NormedSpace.fromTangentSpace p w).1 +
          (NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p w).2) +
          fderiv ℝ u p (1, 0) * ((NormedSpace.fromTangentSpace p v).1 *
            (NormedSpace.fromTangentSpace p w).2 +
          (NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p w).1)) := by
  change conformalChristoffelCLM u p
      (NormedSpace.fromTangentSpace p w) (NormedSpace.fromTangentSpace p v) = _
  refine Prod.ext ?_ ?_ <;>
    (simp only [conformalChristoffelCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; ring)

private def conformalTwinChristoffelCLM (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ((2 * fderiv ℝ u p (1, 0)) • (π₁.smulRight π₁) w).prod
        ((2 * fderiv ℝ u p (0, 1)) • (π₂.smulRight π₂) w)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
        Prod.ext (by simp [map_add]) (by simp [map_add])
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
        Prod.ext (by simp [map_smul]; ring) (by simp [map_smul]; ring) }

private def conformalTwinChristoffel (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  conformalTwinChristoffelCLM u p

private lemma conformalTwinChristoffel_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (w v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    NormedSpace.fromTangentSpace p (conformalTwinChristoffel u p w v) =
      (2 * fderiv ℝ u p (1, 0) *
          ((NormedSpace.fromTangentSpace p v).1 * (NormedSpace.fromTangentSpace p w).1),
        2 * fderiv ℝ u p (0, 1) *
          ((NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p w).2)) := by
  change conformalTwinChristoffelCLM u p
      (NormedSpace.fromTangentSpace p w) (NormedSpace.fromTangentSpace p v) = _
  refine Prod.ext ?_ ?_ <;>
    (simp only [conformalTwinChristoffelCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; ring)

private lemma fderiv_apply_r2 (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

private lemma fderiv_fst_comp_r2 {f : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f q) (w : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ ↦ (f z).1) q w = (fderiv ℝ f q w).1 := by
  change fderiv ℝ (Prod.fst ∘ f) q w = _
  rw [(hasFDerivAt_fst.comp q hf.hasFDerivAt).fderiv]; rfl

private lemma fderiv_snd_comp_r2 {f : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f q) (w : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ ↦ (f z).2) q w = (fderiv ℝ f q w).2 := by
  change fderiv ℝ (Prod.snd ∘ f) q w = _
  rw [(hasFDerivAt_snd.comp q hf.hasFDerivAt).fderiv]; rfl

private lemma fderiv_exp_two_mul {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u q) (w : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ ↦ Real.exp (2 * u z)) q w =
      Real.exp (2 * u q) * (2 * fderiv ℝ u q w) := by
  have h := (Real.hasDerivAt_exp (2 * u q)).hasFDerivAt.comp q (hu.hasFDerivAt.const_mul 2)
  change fderiv ℝ (Real.exp ∘ fun z ↦ 2 * u z) q w = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, smul_eq_mul]
  ring

/-- Explicit Levi-Civita connection of `conformalNordenSurface u hu`:
`∇'_v Y = D_v Y + Γ_u(Y, v)`. -/
theorem conformalNordenSurface_leviCivitaConnection (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    {Y : Π q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q} {p : ℝ × ℝ}
    (hY : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (T% Y) p)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    NormedSpace.fromTangentSpace p
        ((conformalNordenSurface u hu).metric.leviCivitaConnection Y p v) =
      fderiv ℝ (fun q : ℝ × ℝ ↦ NormedSpace.fromTangentSpace q (Y q)) p
          (NormedSpace.fromTangentSpace p v) +
        (fderiv ℝ u p (1, 0) * ((NormedSpace.fromTangentSpace p v).1 *
              (NormedSpace.fromTangentSpace p (Y p)).1 +
            (NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p (Y p)).2) +
            fderiv ℝ u p (0, 1) * ((NormedSpace.fromTangentSpace p v).1 *
              (NormedSpace.fromTangentSpace p (Y p)).2 +
            (NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p (Y p)).1),
          fderiv ℝ u p (0, 1) * ((NormedSpace.fromTangentSpace p v).1 *
              (NormedSpace.fromTangentSpace p (Y p)).1 +
            (NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p (Y p)).2) +
            fderiv ℝ u p (1, 0) * ((NormedSpace.fromTangentSpace p v).1 *
              (NormedSpace.fromTangentSpace p (Y p)).2 +
            (NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p (Y p)).1)) := by
  let cov := flatR2Cov.addOneForm (conformalChristoffel u)
  have hlc : (conformalNordenSurface u hu).metric.IsLeviCivitaConnection cov := by
    refine ⟨?_, torsion_addOneForm_flatR2Cov _ fun q _ _ ↦
      (NormedSpace.fromTangentSpace q).injective (by
        ext <;> (simp only [conformalChristoffel_apply]; ring))⟩
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro q A B hA hB w
    let Af : ℝ × ℝ → ℝ × ℝ := fun z ↦ NormedSpace.fromTangentSpace z (A z)
    let Bf : ℝ × ℝ → ℝ × ℝ := fun z ↦ NormedSpace.fromTangentSpace z (B z)
    have hfA := differentiableAt_fromTangentSpace hA
    have hfB := differentiableAt_fromTangentSpace hB
    have hfu : DifferentiableAt ℝ u q := (hu.differentiable (by simp)) q
    have hA1 : DifferentiableAt ℝ (fun z ↦ (Af z).1) q := differentiableAt_fst.comp q hfA
    have hA2 : DifferentiableAt ℝ (fun z ↦ (Af z).2) q := differentiableAt_snd.comp q hfA
    have hB1 : DifferentiableAt ℝ (fun z ↦ (Bf z).1) q := differentiableAt_fst.comp q hfB
    have hB2 : DifferentiableAt ℝ (fun z ↦ (Bf z).2) q := differentiableAt_snd.comp q hfB
    have hexp : DifferentiableAt ℝ (fun z ↦ Real.exp (2 * u z)) q := (hfu.const_mul 2).exp
    have hpair : DifferentiableAt ℝ (fun z ↦ (Af z).1 * (Bf z).1 - (Af z).2 * (Bf z).2) q :=
      (hA1.fun_mul hB1).fun_sub (hA2.fun_mul hB2)
    have hfun : (fun z : ℝ × ℝ ↦ (conformalNordenSurface u hu).metric z (A z) (B z)) =
        fun z : ℝ × ℝ ↦ Real.exp (2 * u z) * ((Af z).1 * (Bf z).1 - (Af z).2 * (Bf z).2) :=
      funext fun z ↦ conformalNordenMetric_apply u hu z (A z) (B z)
    let wf : ℝ × ℝ := NormedSpace.fromTangentSpace q w
    have hmw : mvfderiv 𝓘(ℝ, ℝ × ℝ)
          (fun z ↦ (conformalNordenSurface u hu).metric z (A z) (B z)) q w =
        fderiv ℝ (fun z : ℝ × ℝ ↦
          Real.exp (2 * u z) * ((Af z).1 * (Bf z).1 - (Af z).2 * (Bf z).2)) q wf := by
      rw [hfun, TauCeti.mvfderiv_eq_fderiv_apply]; rfl
    rw [hmw, fderiv_fun_mul hexp hpair, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_exp_two_mul hfu wf, fderiv_fun_sub (hA1.fun_mul hB1) (hA2.fun_mul hB2),
      fderiv_fun_mul hA1 hB1, fderiv_fun_mul hA2 hB2]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    dsimp only [Af, Bf, wf]
    rw [fderiv_fst_comp_r2 hfA, fderiv_snd_comp_r2 hfA, fderiv_fst_comp_r2 hfB,
      fderiv_snd_comp_r2 hfB, fderiv_apply_r2 (fderiv ℝ u q), conformalNordenSurface_metric,
      conformalNordenMetric_apply, conformalNordenMetric_apply]
    simp only [cov, CovariantDerivative.addOneForm_apply, add_apply, map_add, flatR2Cov_apply,
      conformalChristoffel_apply, Prod.fst_add, Prod.snd_add]
    ring
  rw [(conformalNordenSurface u hu).metric.isLeviCivitaConnection_leviCivitaConnection.uniqueness
    hlc hY v]
  simp only [cov, CovariantDerivative.addOneForm_apply, add_apply, map_add, flatR2Cov_apply,
    conformalChristoffel_apply]

/-- Explicit Levi-Civita connection of the associated metric
`(conformalNordenSurface u hu).associatedMetric`: `∇̃'_v Y = D_v Y + (2 u_x v₁ Y₁, 2 u_y v₂ Y₂)`. -/
theorem conformalNordenSurface_twin_leviCivitaConnection (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    {Y : Π q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q} {p : ℝ × ℝ}
    (hY : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (T% Y) p)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    NormedSpace.fromTangentSpace p
        ((conformalNordenSurface u hu).associatedMetric.leviCivitaConnection Y p v) =
      fderiv ℝ (fun q : ℝ × ℝ ↦ NormedSpace.fromTangentSpace q (Y q)) p
          (NormedSpace.fromTangentSpace p v) +
        (2 * fderiv ℝ u p (1, 0) *
            ((NormedSpace.fromTangentSpace p v).1 * (NormedSpace.fromTangentSpace p (Y p)).1),
          2 * fderiv ℝ u p (0, 1) *
            ((NormedSpace.fromTangentSpace p v).2 * (NormedSpace.fromTangentSpace p (Y p)).2)) := by
  let cov := flatR2Cov.addOneForm (conformalTwinChristoffel u)
  have hlc : (conformalNordenSurface u hu).associatedMetric.IsLeviCivitaConnection cov := by
    refine ⟨?_, torsion_addOneForm_flatR2Cov _ fun q _ _ ↦
      (NormedSpace.fromTangentSpace q).injective (by
        ext <;> (simp only [conformalTwinChristoffel_apply]; ring))⟩
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro q A B hA hB w
    let Af : ℝ × ℝ → ℝ × ℝ := fun z ↦ NormedSpace.fromTangentSpace z (A z)
    let Bf : ℝ × ℝ → ℝ × ℝ := fun z ↦ NormedSpace.fromTangentSpace z (B z)
    have hfA := differentiableAt_fromTangentSpace hA
    have hfB := differentiableAt_fromTangentSpace hB
    have hfu : DifferentiableAt ℝ u q := (hu.differentiable (by simp)) q
    have hA1 : DifferentiableAt ℝ (fun z ↦ (Af z).1) q := differentiableAt_fst.comp q hfA
    have hA2 : DifferentiableAt ℝ (fun z ↦ (Af z).2) q := differentiableAt_snd.comp q hfA
    have hB1 : DifferentiableAt ℝ (fun z ↦ (Bf z).1) q := differentiableAt_fst.comp q hfB
    have hB2 : DifferentiableAt ℝ (fun z ↦ (Bf z).2) q := differentiableAt_snd.comp q hfB
    have hexp : DifferentiableAt ℝ (fun z ↦ Real.exp (2 * u z)) q := (hfu.const_mul 2).exp
    have hpair : DifferentiableAt ℝ (fun z ↦ (Af z).1 * (Bf z).2 + (Af z).2 * (Bf z).1) q :=
      (hA1.fun_mul hB2).fun_add (hA2.fun_mul hB1)
    have hfun : (fun z : ℝ × ℝ ↦ (conformalNordenSurface u hu).associatedMetric z (A z) (B z)) =
        fun z : ℝ × ℝ ↦ -(Real.exp (2 * u z) * ((Af z).1 * (Bf z).2 + (Af z).2 * (Bf z).1)) :=
      funext fun z ↦ by rw [conformalNordenSurface_associatedMetric_apply]; ring
    let wf : ℝ × ℝ := NormedSpace.fromTangentSpace q w
    have hmw : mvfderiv 𝓘(ℝ, ℝ × ℝ)
          (fun z ↦ (conformalNordenSurface u hu).associatedMetric z (A z) (B z)) q w =
        fderiv ℝ (fun z : ℝ × ℝ ↦
          -(Real.exp (2 * u z) * ((Af z).1 * (Bf z).2 + (Af z).2 * (Bf z).1))) q wf := by
      rw [hfun, TauCeti.mvfderiv_eq_fderiv_apply]; rfl
    rw [hmw, fderiv_fun_neg, neg_apply, fderiv_fun_mul hexp hpair, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, fderiv_exp_two_mul hfu wf,
      fderiv_fun_add (hA1.fun_mul hB2) (hA2.fun_mul hB1),
      fderiv_fun_mul hA1 hB2, fderiv_fun_mul hA2 hB1]
    simp only [add_apply, smul_apply, smul_eq_mul]
    dsimp only [Af, Bf, wf]
    rw [fderiv_fst_comp_r2 hfA, fderiv_snd_comp_r2 hfA, fderiv_fst_comp_r2 hfB,
      fderiv_snd_comp_r2 hfB, fderiv_apply_r2 (fderiv ℝ u q),
      conformalNordenSurface_associatedMetric_apply, conformalNordenSurface_associatedMetric_apply]
    simp only [cov, CovariantDerivative.addOneForm_apply, add_apply, map_add, flatR2Cov_apply,
      conformalTwinChristoffel_apply, Prod.fst_add, Prod.snd_add]
    ring
  rw [(conformalNordenSurface u hu).associatedMetric.isLeviCivitaConnection_leviCivitaConnection
      |>.uniqueness hlc hY v]
  simp only [cov, CovariantDerivative.addOneForm_apply, add_apply, map_add, flatR2Cov_apply,
    conformalTwinChristoffel_apply]

/-- Constant coordinate vector field on `ℝ × ℝ` with model vector `v : ℝ × ℝ`. -/
@[expose] def constFieldR2 (v : ℝ × ℝ) : Π q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
  fun q ↦ (NormedSpace.fromTangentSpace q).symm v

theorem constFieldR2_def (v : ℝ × ℝ) :
    constFieldR2 v = fun q ↦ (NormedSpace.fromTangentSpace q).symm v := by rfl

@[simp] theorem constFieldR2_apply (v q : ℝ × ℝ) :
    constFieldR2 v q = (NormedSpace.fromTangentSpace q).symm v := by rfl

/-- Any constant coordinate vector field `constFieldR2 v` on `ℝ × ℝ` is smooth. -/
theorem contMDiff_constFieldR2 (v : ℝ × ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (T% (constFieldR2 v)) :=
  (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := ℝ × ℝ) (n := ∞) (V := constFieldR2 v)).2
    contDiff_const

private lemma mdifferentiableAt_symm_r2 {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (T% (fun q : ℝ × ℝ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm (f q))) p := by
  refine (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ) (E := ℝ × ℝ)
    (V := fun q : ℝ × ℝ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm (f q))).2 ?_
  simpa only [NormedSpace.fromTangentSpace_symm_apply] using hf

private lemma mlieBracket_constFieldR2 (a b p : ℝ × ℝ) :
    mlieBracket 𝓘(ℝ, ℝ × ℝ) (constFieldR2 a) (constFieldR2 b) p = 0 :=
  VectorField.mlieBracket_const_model_space a b p

private lemma fderiv_prodMk_r2 {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ (f q, g q)) p v = (fderiv ℝ f p v, fderiv ℝ g p v) := by
  rw [(hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv, ContinuousLinearMap.prod_apply]

/-- Sectional curvature of `conformalNordenSurface u hu` on the coordinate frame `(e₁, e₂)`:
`K'(p) = -e^{-2 u(p)} (u_{xx}(p) - u_{yy}(p))`. -/
theorem conformalNordenSurface_sectionalCurvature (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (p : ℝ × ℝ) :
    (conformalNordenSurface u hu).metric.sectionalCurvature
        (conformalNordenSurface u hu).cov p
        ((NormedSpace.fromTangentSpace p).symm (1, 0))
        ((NormedSpace.fromTangentSpace p).symm (0, 1)) =
      -Real.exp (-2 * u p) *
        (fderiv ℝ (fun q ↦ fderiv ℝ u q (1, 0)) p (1, 0) -
          fderiv ℝ (fun q ↦ fderiv ℝ u q (0, 1)) p (0, 1)) := by
  set S := conformalNordenSurface u hu
  set D := S.metric.leviCivitaConnection
  let ux : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ u q (1, 0)
  let uy : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ u q (0, 1)
  have hux_diff : DifferentiableAt ℝ ux p :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hu.fderiv_right (m := ∞) (by simp))).differentiable (by simp) p
  have huy_diff : DifferentiableAt ℝ uy p :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hu.fderiv_right (m := ∞) (by simp))).differentiable (by simp) p
  let E1 := constFieldR2 (1, 0)
  let E2 := constFieldR2 (0, 1)
  have hE1 := contMDiff_constFieldR2 (1, 0)
  have hE2 := contMDiff_constFieldR2 (0, 1)
  let F22 : Π q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
    fun q ↦ (NormedSpace.fromTangentSpace q).symm (ux q, uy q)
  let F12 : Π q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
    fun q ↦ (NormedSpace.fromTangentSpace q).symm (uy q, ux q)
  have hD22 : (fun q ↦ D E2 q (E2 q)) = F22 := funext fun q ↦
    (NormedSpace.fromTangentSpace q).injective (by
      rw [conformalNordenSurface_leviCivitaConnection u hu
        ((hE2 q).mdifferentiableAt (by simp)) (E2 q)]
      simp only [E2, F22, constFieldR2, ContinuousLinearEquiv.apply_symm_apply,
        fderiv_const_apply, ux, uy]
      ext <;> simp)
  have hD12 : (fun q ↦ D E2 q (E1 q)) = F12 := funext fun q ↦
    (NormedSpace.fromTangentSpace q).injective (by
      rw [conformalNordenSurface_leviCivitaConnection u hu
        ((hE2 q).mdifferentiableAt (by simp)) (E1 q)]
      simp only [E1, F12, constFieldR2, ContinuousLinearEquiv.apply_symm_apply,
        fderiv_const_apply, ux, uy]
      ext <;> simp)
  have hR : NormedSpace.fromTangentSpace p (D.curvatureTensor p (E1 p) (E2 p) (E2 p)) =
      (fderiv ℝ ux p (1, 0) - fderiv ℝ uy p (0, 1),
        fderiv ℝ uy p (1, 0) - fderiv ℝ ux p (0, 1)) := by
    rw [D.curvatureTensor_apply p hE1 hE2 hE2, CovariantDerivative.curvatureOperator_apply,
      mlieBracket_constFieldR2 (1, 0) (0, 1) p, map_zero, sub_zero, hD22, hD12, map_sub,
      conformalNordenSurface_leviCivitaConnection u hu
        (mdifferentiableAt_symm_r2 (hux_diff.prodMk huy_diff)) (E1 p),
      conformalNordenSurface_leviCivitaConnection u hu
        (mdifferentiableAt_symm_r2 (huy_diff.prodMk hux_diff)) (E2 p)]
    simp only [E1, E2, constFieldR2, ContinuousLinearEquiv.apply_symm_apply]
    rw [fderiv_prodMk_r2 hux_diff huy_diff (1, 0), fderiv_prodMk_r2 huy_diff hux_diff (0, 1)]
    refine Prod.ext ?_ ?_ <;>
      (simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; dsimp [ux, uy]; ring)
  have hdisc : S.metric.planeDisc p (E1 p) (E2 p) = -Real.exp (2 * u p) ^ 2 := by
    rw [ContMDiffNondegenerateMetric.planeDisc_def, conformalNordenSurface_metric,
      conformalNordenMetric_apply, conformalNordenMetric_apply, conformalNordenMetric_apply]
    simp only [E1, E2, constFieldR2, ContinuousLinearEquiv.apply_symm_apply]; ring
  change S.metric.sectionalCurvature S.cov p (E1 p) (E2 p) = _
  rw [ContMDiffNondegenerateMetric.sectionalCurvature_def,
    S.cov.curvatureTensor_congr (cov' := D) (fun _ _ _ ↦ by rw [S.cov_def]) p, hdisc]
  change conformalNordenMetric u hu p _ (E1 p) / _ = _
  rw [conformalNordenMetric_apply, hR]
  simp only [E1, constFieldR2, ContinuousLinearEquiv.apply_symm_apply]
  have hexp : Real.exp (2 * u p) ≠ 0 := (Real.exp_pos _).ne'
  rw [show Real.exp (-2 * u p) = (Real.exp (2 * u p))⁻¹ by rw [← Real.exp_neg]; ring_nf]
  field_simp [hexp]; ring

/-- Sectional curvature of `(conformalNordenSurface u hu).toAssociatedStructure` on the
coordinate frame `(e₁, e₂)`: `K̃'(p) = 2 e^{-2 u(p)} u_{xy}(p)`. -/
theorem conformalNordenSurface_twin_sectionalCurvature (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (p : ℝ × ℝ) :
    (conformalNordenSurface u hu).toAssociatedStructure.metric.sectionalCurvature
        (conformalNordenSurface u hu).toAssociatedStructure.cov p
        ((NormedSpace.fromTangentSpace p).symm (1, 0))
        ((NormedSpace.fromTangentSpace p).symm (0, 1)) =
      2 * Real.exp (-2 * u p) * fderiv ℝ (fun q ↦ fderiv ℝ u q (0, 1)) p (1, 0) := by
  set S := conformalNordenSurface u hu
  set D := S.associatedMetric.leviCivitaConnection
  let uy : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ u q (0, 1)
  have huy_diff : DifferentiableAt ℝ uy p :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hu.fderiv_right (m := ∞) (by simp))).differentiable (by simp) p
  let E1 := constFieldR2 (1, 0)
  let E2 := constFieldR2 (0, 1)
  have hE1 := contMDiff_constFieldR2 (1, 0)
  have hE2 := contMDiff_constFieldR2 (0, 1)
  let F22 : Π q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
    fun q ↦ (NormedSpace.fromTangentSpace q).symm (0, 2 * uy q)
  have hD22 : (fun q ↦ D E2 q (E2 q)) = F22 := funext fun q ↦
    (NormedSpace.fromTangentSpace q).injective (by
      rw [conformalNordenSurface_twin_leviCivitaConnection u hu
        ((hE2 q).mdifferentiableAt (by simp)) (E2 q)]
      simp only [E2, F22, constFieldR2, ContinuousLinearEquiv.apply_symm_apply,
        fderiv_const_apply, uy]
      ext <;> simp)
  have hD12 : (fun q ↦ D E2 q (E1 q)) = 0 := funext fun q ↦
    (NormedSpace.fromTangentSpace q).injective (by
      rw [conformalNordenSurface_twin_leviCivitaConnection u hu
        ((hE2 q).mdifferentiableAt (by simp)) (E1 q)]
      simp only [E1, constFieldR2, ContinuousLinearEquiv.apply_symm_apply,
        fderiv_const_apply, Pi.zero_apply, map_zero]
      ext <;> simp)
  have hR : NormedSpace.fromTangentSpace p (D.curvatureTensor p (E1 p) (E2 p) (E2 p)) =
      (0, 2 * fderiv ℝ uy p (1, 0)) := by
    rw [D.curvatureTensor_apply p hE1 hE2 hE2, CovariantDerivative.curvatureOperator_apply,
      mlieBracket_constFieldR2 (1, 0) (0, 1) p, map_zero, sub_zero,
      hD22, hD12, D.isCovariantDerivativeOnUniv.zero, zero_apply, sub_zero,
      conformalNordenSurface_twin_leviCivitaConnection u hu
        (mdifferentiableAt_symm_r2 ((differentiableAt_const (0 : ℝ)).prodMk (huy_diff.const_mul 2)))
        (E1 p)]
    simp only [E1, constFieldR2, ContinuousLinearEquiv.apply_symm_apply]
    rw [fderiv_prodMk_r2 (differentiableAt_const (0 : ℝ)) (huy_diff.const_mul 2) (1, 0),
      fderiv_const_apply, fderiv_const_mul huy_diff]
    ext <;> simp [smul_apply]
  have hdisc : S.associatedMetric.planeDisc p (E1 p) (E2 p) = -Real.exp (2 * u p) ^ 2 := by
    rw [ContMDiffNondegenerateMetric.planeDisc_def, conformalNordenSurface_associatedMetric_apply,
      conformalNordenSurface_associatedMetric_apply, conformalNordenSurface_associatedMetric_apply]
    simp only [E1, E2, constFieldR2, ContinuousLinearEquiv.apply_symm_apply]; ring
  rw [toAssociatedStructure_norden_metric]
  change S.associatedMetric.sectionalCurvature S.toAssociatedStructure.cov p (E1 p) (E2 p) = _
  rw [ContMDiffNondegenerateMetric.sectionalCurvature_def,
    S.toAssociatedStructure.cov.curvatureTensor_congr (cov' := D)
      (fun _ _ _ ↦ by rw [toAssociatedStructure_norden_cov]) p,
    hdisc, conformalNordenSurface_associatedMetric_apply, hR]
  simp only [E1, constFieldR2, ContinuousLinearEquiv.apply_symm_apply]
  have hexp : Real.exp (2 * u p) ≠ 0 := (Real.exp_pos _).ne'
  rw [show Real.exp (-2 * u p) = (Real.exp (2 * u p))⁻¹ by rw [← Real.exp_neg]; ring_nf]
  field_simp [hexp]; ring

/-- On any 2-dimensional almost complex Norden surface over `ℝ × ℝ`, constant sectional curvature
`κ` on all non-degenerate tangent 2-planes follows from sectional curvature `κ` on the standard
coordinate frame `((1, 0), (0, 1))`. -/
theorem hasConstSectionalCurvature_of_coord_r2
    (S2 : Manifold.NordenStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (κ : ℝ)
    (hsec : ∀ p : ℝ × ℝ,
      S2.metric.sectionalCurvature S2.cov p
        ((NormedSpace.fromTangentSpace p).symm (1, 0))
        ((NormedSpace.fromTangentSpace p).symm (0, 1)) = κ) :
    HasConstSectionalCurvature S2 κ := by
  rw [hasConstSectionalCurvature_iff]
  intro p v w hvw
  rw [S2.sectionalCurv_def]
  let e1 : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (NormedSpace.fromTangentSpace p).symm (1, 0)
  let e2 : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (NormedSpace.fromTangentSpace p).symm (0, 1)
  let vf := NormedSpace.fromTangentSpace p v
  let wf := NormedSpace.fromTangentSpace p w
  have hv : vf.1 • e1 + vf.2 • e2 = v := (NormedSpace.fromTangentSpace p).injective (by
    simp only [map_add, map_smul, e1, e2, ContinuousLinearEquiv.apply_symm_apply, vf]
    ext <;> simp)
  have hw : wf.1 • e1 + wf.2 • e2 = w := (NormedSpace.fromTangentSpace p).injective (by
    simp only [map_add, map_smul, e1, e2, ContinuousLinearEquiv.apply_symm_apply, wf]
    ext <;> simp)
  have hmc := S2.isMetricCompatible
  have hdet : vf.1 * wf.2 - vf.2 * wf.1 ≠ 0 := fun h0 ↦ by
    have hdisc := S2.metric.planeDisc_linear_comb p e1 e2 vf.1 vf.2 wf.1 wf.2
    rw [hv, hw, h0, zero_pow two_ne_zero, zero_mul] at hdisc
    exact (S2.metric.isNonDegeneratePlane_iff p v w).1 hvw hdisc
  have hlin : ∀ (a b c d : ℝ), a * d - b * c ≠ 0 →
      S2.metric.sectionalCurvature S2.cov p (a • e1 + b • e2) (c • e1 + d • e2) = κ := by
    intro a b c d hadbc
    by_cases ha : a ≠ 0
    · have h1 : c • e1 + d • e2 =
          ((a * d - b * c) / a) • e2 + (c / a) • (a • e1 + b • e2) :=
        (NormedSpace.fromTangentSpace p).injective (by
          simp only [map_add, map_smul, e1, e2, ContinuousLinearEquiv.apply_symm_apply]
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero,
              zero_add]
            field_simp [ha]
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, zero_add]
            field_simp [ha]; ring)
      rw [h1, hmc.sectionalCurvature_add_smul_right p (c / a),
        hmc.sectionalCurvature_smul_right p (div_ne_zero hadbc ha),
        hmc.sectionalCurvature_add_smul_left p b,
        S2.metric.sectionalCurvature_smul_left _ p ha, hsec p]
    · push Not at ha; subst ha
      have hb : b ≠ 0 := fun h ↦ hadbc (by simp [h])
      have hc : c ≠ 0 := fun h ↦ hadbc (by simp [h])
      rw [zero_smul, zero_add, S2.metric.sectionalCurvature_smul_left _ p hb,
        hmc.sectionalCurvature_comm p, hmc.sectionalCurvature_add_smul_left p d,
        S2.metric.sectionalCurvature_smul_left _ p hc, hsec p]
  rw [← hv, ← hw]
  exact hlin vf.1 vf.2 wf.1 wf.2 hdet

/-- The standard coordinate plane `((1, 0), (0, 1))` is non-degenerate at every point of
`conformalNordenSurface u hu`. -/
theorem conformalNordenSurface_isNonDegeneratePlane_std (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (p : ℝ × ℝ) :
    (conformalNordenSurface u hu).metric.IsNonDegeneratePlane p
      ((NormedSpace.fromTangentSpace p).symm (1, 0))
      ((NormedSpace.fromTangentSpace p).symm (0, 1)) := by
  rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff,
    ContMDiffNondegenerateMetric.planeDisc_def, conformalNordenSurface_metric,
    conformalNordenMetric_apply, conformalNordenMetric_apply, conformalNordenMetric_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hexp : Real.exp (2 * u p) ≠ 0 := (Real.exp_pos _).ne'
  rw [show Real.exp (2 * u p) * (1 * 1 - 0 * 0) * (Real.exp (2 * u p) * (0 * 0 - 1 * 1)) -
      (Real.exp (2 * u p) * (1 * 0 - 0 * 1)) ^ 2 = -(Real.exp (2 * u p) ^ 2) by ring]
  exact neg_ne_zero.mpr (pow_ne_zero 2 hexp)

end ConformalNordenSurface

end Papers.arxiv_2305_17508

end
