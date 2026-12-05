module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radek Suchánek, Stanislav Hronek,
   "Pseudo-Riemannian and Hessian Geometry Related to Monge-Amp\`ere Structures",
   arXiv:2305.03579, https://arxiv.org/abs/2305.03579, DOI:
   https://doi.org/10.5817/AM2022-5-329. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2305_03579.HessianKoszul
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Shima Tangent-Bundle Kähler Metric, Complex Structure, and Closed Fundamental Form

Formalizes the Kähler / pseudo-Kähler tangent-bundle structure induced by a Hessian metric in
Section 3.2.1 (lines 363–366) of `main.tex` (`arXiv:2305.03579`)
under standard Lean axioms: for `V : Opens E2` and smooth `f` with `det Hess(f) ≠ 0`, the tangent
manifold `TV ≅ V × E2`, bundle projection `π : TV → V`, holomorphic coordinates
`z^j = x^j + i ξ^j` with complex structure `J(u, w) = (-w, u)` (Nijenhuis-integrable, `N_J = 0`),
Shima's tangent metric `g^T = Re((g_{ij} ∘ π) dz^i d\bar{z}^j)`, `J`-Hermiticity, Kähler closedness
`dω^T = 0`, and Riemannian Kähler compatibility and symplecticity when `Hess(f)` is positive
definite.

## Main declarations

- `Papers.arxiv_2305_03579.shimaTangentOpen`, `Papers.arxiv_2305_03579.shimaProj`,
  `Papers.arxiv_2305_03579.contMDiff_shimaProj`: tangent manifold `TV` and `π : TV → V`.
- `Papers.arxiv_2305_03579.shimaComplexCoord`,
  `Papers.arxiv_2305_03579.shimaComplexStructure`,
  `Papers.arxiv_2305_03579.shimaComplexCoord_complexStructure`,
  `Papers.arxiv_2305_03579.shimaComplexStructure_nijenhuis_eq_zero`: holomorphic coordinates
  `z^j = x^j + i ξ^j`, integrable complex structure `J`, and `N_J = 0`.
- `Papers.arxiv_2305_03579.shimaTangentMetric`,
  `Papers.arxiv_2305_03579.shimaTangentMetric_complex_coord`,
  `Papers.arxiv_2305_03579.shimaTangentMetric_J_invariant`,
  `Papers.arxiv_2305_03579.shimaFundamentalForm`,
  `Papers.arxiv_2305_03579.mextDeriv_shimaFundamentalForm_eq_zero`,
  `Papers.arxiv_2305_03579.shimaFundamentalForm_isClosed`,
  `Papers.arxiv_2305_03579.shimaFundamentalForm_invariant`,
  `Papers.arxiv_2305_03579.shimaTangentMetric_pos_of_posDef`,
  `Papers.arxiv_2305_03579.shimaFundamentalForm_tames_of_posDef`,
  `Papers.arxiv_2305_03579.shimaFundamentalForm_compatible_of_posDef`,
  `Papers.arxiv_2305_03579.shimaFundamentalForm_isSymplectic_of_posDef`: metric `g^T`,
  Hermitian identity, `ω^T`, closedness `dω^T = 0`, and Riemannian Kähler properties.

## Source correspondence

- `main.tex` (`arXiv:2305.03579`), Section 3.2.1 (lines 363–366):
  `shimaTangentOpen`, `shimaProj`, `shimaComplexCoord`, `shimaComplexStructure`,
  `shimaComplexStructure_nijenhuis_eq_zero`, `shimaTangentMetric`,
  `shimaTangentMetric_complex_coord`, `shimaFundamentalForm`,
  `mextDeriv_shimaFundamentalForm_eq_zero`, `shimaFundamentalForm_isClosed`,
  `shimaFundamentalForm_compatible_of_posDef`, `shimaFundamentalForm_isSymplectic_of_posDef`,
  `shimaTangentMetric_pos_of_posDef`.

## Formalization Notes

None for lines 363–366.
-/

public section

open Bundle FiberBundle Filter Manifold TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_03579

noncomputable section

/-! ### 0. Internal Open-Submanifold, Hessian Smoothness, and Scoped Instances -/

private theorem opens_trivializationAt_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Opens F) (x₀ y : W) (v : F) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).symm y v =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm v) := by
  have hyb : y ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
  have hye : y ∈ (extChartAt 𝓘(ℝ, F) x₀).source := by
    simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
  rw [← (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).symmL_apply (R := ℝ) hyb v]
  let w : TangentSpace 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀ y) := v
  have h1 : (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).symmL ℝ y v =
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀) y).inverse w :=
    (DFunLike.congr_fun (TauCeti.Manifold.inverse_mfderiv_extChartAt (I := 𝓘(ℝ, F)) x₀ hye)
      w).symm
  have hev : (extChartAt 𝓘(ℝ, F) x₀ : W → F) = Subtype.val := funext fun z ↦ by
    simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
  have hmf : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀) y
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm v)) = w := by
    change _ = (v : TangentSpace 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀ y))
    have hcomp : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀) y =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (extChartAt 𝓘(ℝ, F) x₀ y)).symm.toContinuousLinearMap.comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).toContinuousLinearMap.comp
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).toContinuousLinearMap) := by
      ext u; have h' := congrArg (fun φ : W → F ↦ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) φ y u) hev
      rwa [TauCeti.Manifold.mfderiv_subtype_val] at h'
    rw [hcomp]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply]; rfl
  exact h1.trans ((isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, F)) hye).inverse_apply_eq.mpr
    hmf.symm)

private theorem opens_trivializationAt_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Opens F) (x₀ y : W) (v : TangentSpace 𝓘(ℝ, F) y) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀ ⟨y, v⟩).2 =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y v) := by
  have hyb : y ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
  set e := trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀
  have h1 : e.symm y (e ⟨y, v⟩).2 = v := e.symm_apply_apply_mk hyb v
  rw [opens_trivializationAt_symm] at h1
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using congrArg
    (fun w : TangentSpace 𝓘(ℝ, F) y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y w)) h1

private def liftBilin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) (y : F) :
    TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ :=
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (B y)

private theorem liftBilin_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) (y : F) (u v : TangentSpace 𝓘(ℝ, F) y) :
    liftBilin B y u v =
      B y (NormedSpace.fromTangentSpace (𝕜 := ℝ) y u)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y v) := rfl

private theorem contMDiff_liftBilin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) (hB : ContDiff ℝ ∞ B) :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x : F ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (liftBilin B x)) := by
  intro x₀; rw [Bundle.contMDiffAt_section_iff]
  have htriv : (fun x : F ↦ (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
      (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ) x₀
      (TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (liftBilin B x))).2) = B := by
    funext x
    rw [hom_trivializationAt_apply, ← TauCeti.Manifold.tangentBilinFormInCoordinates_def]
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    rw [TauCeti.Manifold.tangentBilinFormInCoordinates_apply x₀ (by simp), liftBilin_apply]
    have hsymm (w : F) : NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        ((trivializationAt F (TangentSpace 𝓘(ℝ, F) : F → Type _) x₀).symm x w) = w := by
      rw [← (trivializationAt F (TangentSpace 𝓘(ℝ, F) : F → Type _) x₀).symmL_apply (R := ℝ)
        (by rw [TangentBundle.trivializationAt_baseSet]; simp) w,
        TangentBundle.symmL_model_space]; rfl
    rw [hsymm u, hsymm v]
  rw [htriv]; exact (contMDiff_iff_contDiff.mpr hB).contMDiffAt

private theorem contDiff_hessBilin (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    ContDiff ℝ ∞ (TauCeti.Manifold.hessianMetricBilin (E := E2) f) := by
  rw [show TauCeti.Manifold.hessianMetricBilin (E := E2) f = fderiv ℝ (fderiv ℝ (f : E2 → ℝ))
    from funext fun x ↦ TauCeti.Manifold.hessianMetricBilin_def f x]
  exact (((contMDiff_iff_contDiff.mp f.contMDiff).fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp))

private theorem fderiv_hessBilin_symm_three (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x u v w : E2) :
    fderiv ℝ (fun y : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f y v w) x u =
      fderiv ℝ (fun y : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f y u w) x v := by
  let φ : E2 → ℝ := fun y ↦ fderiv ℝ (f : E2 → ℝ) y w
  have hφ : ContDiff ℝ ∞ φ :=
    ((contMDiff_iff_contDiff.mp f.contMDiff).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have happ (a b : E2) :
      fderiv ℝ (fun y : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f y a w) x b =
        fderiv ℝ (fderiv ℝ φ) x b a := by
    rw [show (fun y : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f y a w) =
        fun y ↦ fderiv ℝ φ y a from funext fun y ↦ by
      rw [TauCeti.Manifold.hessianMetricBilin_def]; exact (fderiv_apply_fderiv_eq f y a w).symm]
    exact congrArg (fun L : E2 →L[ℝ] ℝ ↦ L b)
      ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [happ v u, happ u v]; exact (hφ.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq u v

/-- Total-space topology on the tangent endomorphism bundle over open sets in `E2 × E2`. -/
scoped instance instTopTangentEndE2Prod {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (E2 × E2) M'] [IsManifold 𝓘(ℝ, E2 × E2) 1 M'] :
    TopologicalSpace (TotalSpace ((E2 × E2) →L[ℝ] (E2 × E2))
      fun x : M' ↦ TangentSpace 𝓘(ℝ, E2 × E2) x →L[ℝ] TangentSpace 𝓘(ℝ, E2 × E2) x) :=
  ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (E2 × E2) (TangentSpace 𝓘(ℝ, E2 × E2)) (E2 × E2) (TangentSpace 𝓘(ℝ, E2 × E2))

/-- Fiber-bundle structure on the tangent endomorphism bundle over open sets in `E2 × E2`. -/
scoped instance instFiberBundleTangentEndE2Prod {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (E2 × E2) M'] [IsManifold 𝓘(ℝ, E2 × E2) 1 M'] :
    FiberBundle ((E2 × E2) →L[ℝ] (E2 × E2))
      (fun x : M' ↦ TangentSpace 𝓘(ℝ, E2 × E2) x →L[ℝ] TangentSpace 𝓘(ℝ, E2 × E2) x) :=
  ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    (E2 × E2) (TangentSpace 𝓘(ℝ, E2 × E2)) (E2 × E2) (TangentSpace 𝓘(ℝ, E2 × E2))

/-- Vector-bundle structure on the tangent endomorphism bundle over open sets in `E2 × E2`. -/
scoped instance instVectorBundleTangentEndE2Prod {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (E2 × E2) M'] [IsManifold 𝓘(ℝ, E2 × E2) 1 M'] :
    VectorBundle ℝ ((E2 × E2) →L[ℝ] (E2 × E2))
      (fun x : M' ↦ TangentSpace 𝓘(ℝ, E2 × E2) x →L[ℝ] TangentSpace 𝓘(ℝ, E2 × E2) x) :=
  ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    (E2 × E2) (TangentSpace 𝓘(ℝ, E2 × E2)) (E2 × E2) (TangentSpace 𝓘(ℝ, E2 × E2))

/-! ### 1. Tangent-Bundle Open Manifold, Complex Coordinates, and Complex Structure -/

/-- The tangent manifold `TV ≅ V × E2` over an open subset `V : Opens E2`. -/
def shimaTangentOpen (V : Opens E2) : Opens (E2 × E2) :=
  ⟨(V : Set E2) ×ˢ Set.univ, V.isOpen.prod isOpen_univ⟩

@[simp]
theorem mem_shimaTangentOpen_iff (V : Opens E2) (p : E2 × E2) :
    p ∈ shimaTangentOpen V ↔ p.1 ∈ V := by
  simp [shimaTangentOpen]

/-- Smooth bundle projection `π : shimaTangentOpen V → V` sending `(x, ξ)` to `x`. -/
def shimaProj (V : Opens E2) (p : shimaTangentOpen V) : V := ⟨p.1.1, p.2.1⟩

@[simp]
theorem shimaProj_coe (V : Opens E2) (p : shimaTangentOpen V) :
    (shimaProj V p : E2) = p.1.1 := by rfl

/-- Smoothness of the bundle projection `shimaProj V : shimaTangentOpen V → V`. -/
theorem contMDiff_shimaProj (V : Opens E2) :
    ContMDiff 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ (shimaProj V) := by
  rw [← ContMDiff.subtypeVal_comp_iff V (shimaProj V)]
  exact (ContinuousLinearMap.fst ℝ E2 E2).contMDiff.comp contMDiff_subtype_val

/-- Holomorphic coordinate map `z^j = x^j + i ξ^j` identifying `E2 × E2` with `Fin 2 → ℂ`
as a real continuous linear equivalence. -/
def shimaComplexCoord : (E2 × E2) ≃L[ℝ] (Fin 2 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p j ↦ (p.1.ofLp j : ℂ) + Complex.I * (p.2.ofLp j : ℂ)
      invFun := fun z ↦ (WithLp.toLp 2 (fun j ↦ (z j).re), WithLp.toLp 2 (fun j ↦ (z j).im))
      left_inv := fun _ ↦ Prod.ext (PiLp.ext fun _ ↦ by simp) (PiLp.ext fun _ ↦ by simp)
      right_inv := fun _ ↦ by ext j; simp [Complex.ext_iff]
      map_add' := fun _ _ ↦ by
        ext j; simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Complex.ofReal_add,
          Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext j; simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, RingHom.id_apply, Pi.smul_apply, Complex.real_smul]; ring }

@[simp]
theorem shimaComplexCoord_apply (p : E2 × E2) (j : Fin 2) :
    shimaComplexCoord p j = (p.1.ofLp j : ℂ) + Complex.I * (p.2.ofLp j : ℂ) := by rfl

private def shimaJModel : (E2 × E2) →L[ℝ] (E2 × E2) :=
  (-ContinuousLinearMap.snd ℝ E2 E2).prod (ContinuousLinearMap.fst ℝ E2 E2)

private theorem shimaJModel_apply (v : E2 × E2) : shimaJModel v = (-v.2, v.1) := rfl

private def shimaJAt (V : Opens E2) (p : shimaTangentOpen V) :
    TangentSpace 𝓘(ℝ, E2 × E2) p →L[ℝ] TangentSpace 𝓘(ℝ, E2 × E2) p :=
  let e := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1)
  e.symm.arrowCongr e.symm shimaJModel

/-- Canonical complex structure `J(u, w) = (-w, u)` on `shimaTangentOpen V` corresponding to
multiplication by `i` in the holomorphic coordinates `z^j = x^j + i ξ^j`. -/
def shimaComplexStructure (V : Opens E2) :
    TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E2 × E2) (shimaTangentOpen V) where
  toEndomorphism := ⟨shimaJAt V, by
    refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (c := fun _ ↦ shimaJModel) fun a x ha hx ↦ ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.inCoordinates_eq ha hx]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      Trivialization.continuousLinearEquivAt_apply,
      Trivialization.continuousLinearEquivAt_symm_apply]
    rw [opens_trivializationAt_symm, opens_trivializationAt_snd]
    simp only [shimaJAt, ContinuousLinearEquiv.arrowCongr_apply,
      ContinuousLinearEquiv.symm_symm_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.apply_symm_apply]⟩
  square_neg p := by
    ext v; change shimaJAt V p (shimaJAt V p v) = -v
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p).injective
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective
    simp only [shimaJAt, ContinuousLinearEquiv.arrowCongr_apply,
      ContinuousLinearEquiv.symm_symm_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.apply_symm_apply, map_neg]
    simp only [shimaJModel_apply]; rfl

/-- Coordinate action of `shimaComplexStructure` on tangent vectors in `shimaTangentOpen V`. -/
theorem shimaComplexStructure_apply (V : Opens E2) (p : shimaTangentOpen V)
    (v : TangentSpace 𝓘(ℝ, E2 × E2) p) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p
          (shimaComplexStructure V p v)) =
      (-(NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p v)).2,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p v)).1) := by
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p (shimaJAt V p v)) = _
  simp only [shimaJAt, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.symm_symm_apply, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- In holomorphic coordinates `z^j = x^j + i ξ^j`, applying `shimaComplexStructure` corresponds
to multiplication by `Complex.I`. -/
theorem shimaComplexCoord_complexStructure (V : Opens E2) (p : shimaTangentOpen V)
    (v : TangentSpace 𝓘(ℝ, E2 × E2) p) :
    shimaComplexCoord (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p
          (shimaComplexStructure V p v))) =
      Complex.I • shimaComplexCoord (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p v)) := by
  rw [shimaComplexStructure_apply]; ext j
  simp only [shimaComplexCoord_apply, Pi.smul_apply, smul_eq_mul, PiLp.neg_apply,
    Complex.ofReal_neg]
  calc -((_ : E2 × E2).2.ofLp j : ℂ) + Complex.I * ((_ : E2 × E2).1.ofLp j : ℂ)
    _ = Complex.I * Complex.I * ((_ : E2 × E2).2.ofLp j : ℂ) +
          Complex.I * ((_ : E2 × E2).1.ofLp j : ℂ) := by rw [Complex.I_mul_I]; ring
    _ = _ := by ring

/-- **Integrability of `shimaComplexStructure`**: the Nijenhuis tensor of `shimaComplexStructure V`
vanishes identically on `shimaTangentOpen V`. -/
theorem shimaComplexStructure_nijenhuis_eq_zero (V : Opens E2) :
    (shimaComplexStructure V).nijenhuis = 0 := by
  funext p; ext v w
  rw [TauCeti.SmoothAlmostComplexStructure.nijenhuis_apply_eq_fderivWithin_inChart]
  have hev : (shimaComplexStructure V).inChart p =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2 × E2) p p)]
      fun _ ↦ shimaJModel := by
    have hp_ext : extChartAt 𝓘(ℝ, E2 × E2) p p = p.1 := by
      simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
    rw [hp_ext]
    filter_upwards [(shimaTangentOpen V).isOpen.mem_nhds p.2] with z hz
    have hzt : z ∈ (extChartAt 𝓘(ℝ, E2 × E2) p).target := by
      rw [Opens.extChartAt_opens_target]; exact hz
    let y : shimaTangentOpen V := (extChartAt 𝓘(ℝ, E2 × E2) p).symm z
    have hy_base : y ∈ (trivializationAt (E2 × E2) (TangentSpace 𝓘(ℝ, E2 × E2)) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
    rw [TauCeti.SmoothAlmostComplexStructure.inChart_def]
    change ContinuousLinearMap.inCoordinates (E2 × E2) (TangentSpace 𝓘(ℝ, E2 × E2))
        (E2 × E2) (TangentSpace 𝓘(ℝ, E2 × E2)) p y p y (shimaJAt V y) = shimaJModel
    rw [ContinuousLinearMap.inCoordinates_eq hy_base hy_base]
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      Trivialization.continuousLinearEquivAt_apply,
      Trivialization.continuousLinearEquivAt_symm_apply]
    rw [opens_trivializationAt_symm, opens_trivializationAt_snd]
    simp only [shimaJAt, ContinuousLinearEquiv.arrowCongr_apply,
      ContinuousLinearEquiv.symm_symm_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hfderiv (a b : TangentSpace 𝓘(ℝ, E2 × E2) p) :
      fderiv ℝ ((shimaComplexStructure V).inChart p)
        (extChartAt 𝓘(ℝ, E2 × E2) p p) a b = 0 := by
    have h0 : fderiv ℝ ((shimaComplexStructure V).inChart p)
        (extChartAt 𝓘(ℝ, E2 × E2) p p) = 0 := by
      rw [hev.fderiv_eq]; simp
    rw [h0]
    rfl
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rw [hfderiv, hfderiv, hfderiv, hfderiv]
  simp
  rfl

/-! ### 2. Shima Tangent-Bundle Metric, Fundamental Two-Form, and Kähler Closedness -/

private def shimaModelBilin (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (p : E2 × E2) :
    (E2 × E2) →L[ℝ] (E2 × E2) →L[ℝ] ℝ :=
  (TauCeti.Manifold.hessianMetricBilin (E := E2) f p.1).bilinearComp
    (ContinuousLinearMap.fst ℝ E2 E2) (ContinuousLinearMap.fst ℝ E2 E2) +
  (TauCeti.Manifold.hessianMetricBilin (E := E2) f p.1).bilinearComp
    (ContinuousLinearMap.snd ℝ E2 E2) (ContinuousLinearMap.snd ℝ E2 E2)

private theorem shimaModelBilin_apply (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (p u v : E2 × E2) :
    shimaModelBilin f p u v =
      TauCeti.Manifold.hessianMetricBilin (E := E2) f p.1 u.1 v.1 +
        TauCeti.Manifold.hessianMetricBilin (E := E2) f p.1 u.2 v.2 := by simp [shimaModelBilin]

private theorem contDiff_shimaModelBilin (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    ContDiff ℝ ∞ (shimaModelBilin f) := by
  refine contDiff_clm_apply_iff.2 fun u ↦ contDiff_clm_apply_iff.2 fun v ↦ ?_
  rw [show (fun p : E2 × E2 ↦ shimaModelBilin f p u v) = fun p ↦
      TauCeti.Manifold.hessianMetricBilin (E := E2) f p.1 u.1 v.1 +
      TauCeti.Manifold.hessianMetricBilin (E := E2) f p.1 u.2 v.2
    from funext fun p ↦ shimaModelBilin_apply f p u v]
  have hH := (contDiff_hessBilin f).comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : E2 × E2 → E2))
  exact ((hH.clm_apply contDiff_const).clm_apply contDiff_const).add
    ((hH.clm_apply contDiff_const).clm_apply contDiff_const)

private theorem shimaModelBilin_symm (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (p : E2 × E2) :
    (shimaModelBilin f p).toBilinForm.IsSymm := ⟨fun u v ↦ by
  have hf_cd : ContDiffAt ℝ 2 (f : E2 → ℝ) p.1 :=
    (contMDiff_iff_contDiff.mp f.contMDiff).contDiffAt.of_le (by simp)
  simp only [ContinuousLinearMap.toBilinForm_apply, shimaModelBilin_apply,
    TauCeti.Manifold.hessianMetricBilin_apply,
    TauCeti.Manifold.hessianMetricForm_comm hf_cd u.1 v.1,
    TauCeti.Manifold.hessianMetricForm_comm hf_cd u.2 v.2]⟩

private theorem hessianMetricBilin_nondegenerate (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) {x : E2}
    (hdet : (hessianMatrix2D f x).det ≠ 0) :
    (TauCeti.Manifold.hessianMetricBilin (E := E2) f x).toBilinForm.Nondegenerate := by
  rw [← LinearMap.BilinForm.nondegenerate_toMatrix_iff e2Basis.toBasis]
  have hmat : LinearMap.BilinForm.toMatrix e2Basis.toBasis
      (TauCeti.Manifold.hessianMetricBilin (E := E2) f x).toBilinForm = hessianMatrix2D f x := by
    ext i j; simpa [LinearMap.BilinForm.toMatrix_apply] using hessianMetricBilin_e2Basis f x i j
  rwa [hmat, Matrix.nondegenerate_iff_det_ne_zero]

/-- Shima's tangent-bundle Kähler / pseudo-Kähler metric
`g^T = Re((g_{ij} ∘ π) dz^i d\bar{z}^j)` on `shimaTangentOpen V`, packaged as a
`TauCeti.Manifold.ContMDiffNondegenerateMetric`. -/
def shimaTangentMetric (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, E2 × E2)) (M := shimaTangentOpen V) where
  toContMDiffSection :=
    ⟨TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (liftBilin (shimaModelBilin f)) (shimaTangentOpen V),
      fun p ↦ TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
        (contMDiff_liftBilin _ (contDiff_shimaModelBilin f) p.1)⟩
  symm p := ⟨fun u v ↦ by
    change TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (liftBilin (shimaModelBilin f)) (shimaTangentOpen V) p u v =
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (liftBilin (shimaModelBilin f)) (shimaTangentOpen V) p v u
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, liftBilin_apply, liftBilin_apply]
    exact (shimaModelBilin_symm f p.1).eq _ _⟩
  nondegenerate p := by
    have hnd1 := hessianMetricBilin_nondegenerate f (hdet (shimaProj V p))
    have hsep : (shimaModelBilin f p.1).toBilinForm.SeparatingLeft := fun u hu ↦ Prod.ext
      (hnd1.1 u.1 fun v1 ↦ by
        have h := hu (v1, 0); simp only [ContinuousLinearMap.toBilinForm_apply,
          shimaModelBilin_apply, map_zero, add_zero] at h; exact h)
      (hnd1.1 u.2 fun v2 ↦ by
        have h := hu (0, v2); simp only [ContinuousLinearMap.toBilinForm_apply,
          shimaModelBilin_apply, map_zero, zero_add] at h; exact h)
    have hnd : (shimaModelBilin f p.1).toBilinForm.Nondegenerate :=
      ⟨hsep, fun u hu ↦ hsep u fun w ↦ ((shimaModelBilin_symm f p.1).eq u w).trans (hu w)⟩
    let e := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1)
    have key : (TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (liftBilin (shimaModelBilin f)) (shimaTangentOpen V) p).toBilinForm.Nondegenerate := by
      convert hnd.congr e.symm.toLinearEquiv using 1
      ext u v
      simp only [ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.congr_apply,
        ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm,
        ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.trans_apply, e]
      rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, liftBilin_apply]
    exact key

/-- Evaluation of `shimaTangentMetric V f hdet` in coordinates `(u.1, u.2)` and `(v.1, v.2)`:
`g^T_{(x, ξ)}(u, v) = Hess(f)(x)(u₁, v₁) + Hess(f)(x)(u₂, v₂)`. -/
@[simp]
theorem shimaTangentMetric_apply (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (p : shimaTangentOpen V)
    (u v : TangentSpace 𝓘(ℝ, E2 × E2) p) :
    shimaTangentMetric V f hdet p u v =
      TauCeti.Manifold.hessianMetricBilin (E := E2) f (shimaProj V p).1
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p u)).1
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p v)).1 +
      TauCeti.Manifold.hessianMetricBilin (E := E2) f (shimaProj V p).1
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p u)).2
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p v)).2 :=
  (TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply (I := 𝓘(ℝ, E2 × E2))
    (liftBilin (shimaModelBilin f)) (shimaTangentOpen V) p u v).trans
    (shimaModelBilin_apply f p.1 _ _)

private theorem hessianMetricBilin_expand_e2 (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x u v : E2) :
    TauCeti.Manifold.hessianMetricBilin (E := E2) f x u v =
      ∑ i : Fin 2, ∑ j : Fin 2, hessianMatrix2D f x i j * (u.ofLp i * v.ofLp j) := by
  have hu : u = u.ofLp 0 • e2Basis 0 + u.ofLp 1 • e2Basis 1 := by ext i; fin_cases i <;> simp
  have hv : v = v.ofLp 0 • e2Basis 0 + v.ofLp 1 • e2Basis 1 := by ext i; fin_cases i <;> simp
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hessianMetricBilin_e2Basis,
    Fin.sum_univ_two, Fin.isValue]; ring

/-- Complex Hermitian coordinate identity for `g^T = (g_{ij} ∘ π) dz^i d\bar{z}^j`:
`∑_{i,j} (g_{ij} ∘ π)(p) dz^i(u) \overline{dz^j(v)} = g^T_p(u, v) - i g^T_p(J_p u, v)`. -/
theorem shimaTangentMetric_complex_coord (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (p : shimaTangentOpen V)
    (u v : TangentSpace 𝓘(ℝ, E2 × E2) p) :
    let u₀ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p u)
    let v₀ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p v)
    ∑ i : Fin 2, ∑ j : Fin 2,
        (hessianMatrix2D f (shimaProj V p).1 i j : ℂ) *
          shimaComplexCoord u₀ i * starRingEnd ℂ (shimaComplexCoord v₀ j) =
      (shimaTangentMetric V f hdet p u v : ℂ) -
        Complex.I * (shimaTangentMetric V f hdet p (shimaComplexStructure V p u) v : ℂ) := by
  intro u₀ v₀
  simp only [shimaTangentMetric_apply, shimaComplexStructure_apply,
    hessianMetricBilin_expand_e2, shimaComplexCoord_apply, Complex.ofReal_mul, Complex.ofReal_add,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Fin.sum_univ_two, Fin.isValue,
    PiLp.neg_apply, Complex.ofReal_neg]
  ring_nf; simp only [Complex.I_sq]; ring

/-- `J`-Hermiticity of Shima's tangent metric: `g^T(J u, J v) = g^T(u, v)`. -/
theorem shimaTangentMetric_J_invariant (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (p : shimaTangentOpen V)
    (u v : TangentSpace 𝓘(ℝ, E2 × E2) p) :
    shimaTangentMetric V f hdet p (shimaComplexStructure V p u) (shimaComplexStructure V p v) =
      shimaTangentMetric V f hdet p u v := by
  simp only [shimaTangentMetric_apply, shimaComplexStructure_apply, map_neg, neg_apply, neg_neg]
  ring

private def shimaOmegaModelAlt (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (z : E2 × E2) :
    (E2 × E2) [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap <| LinearMap.IsAlt.toAlternatingMap
    (show ((shimaModelBilin f z).comp shimaJModel).toLinearMap₁₂.IsAlt from fun u ↦ by
      change TauCeti.Manifold.hessianMetricBilin (E := E2) f z.1 (-u.2) u.1 +
        TauCeti.Manifold.hessianMetricBilin (E := E2) f z.1 u.1 u.2 = 0
      rw [map_neg, neg_apply, TauCeti.Manifold.hessianMetricBilin_apply,
        TauCeti.Manifold.hessianMetricBilin_apply, TauCeti.Manifold.hessianMetricForm_comm
          ((contMDiff_iff_contDiff.mp f.contMDiff).contDiffAt.of_le (by simp)) u.2 u.1]
      ring)

private theorem shimaOmegaModelAlt_apply (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (z : E2 × E2)
    (v : Fin 2 → E2 × E2) :
    shimaOmegaModelAlt f z v =
      TauCeti.Manifold.hessianMetricBilin (E := E2) f z.1 (-(v 0).2) (v 1).1 +
        TauCeti.Manifold.hessianMetricBilin (E := E2) f z.1 (v 0).1 (v 1).2 := by
  simp [shimaOmegaModelAlt, shimaModelBilin_apply, shimaJModel]

private def shimaFundamentalRough (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) :
    TauCeti.RoughForm 𝓘(ℝ, E2 × E2) (shimaTangentOpen V) ℝ 2 :=
  fun p ↦ AlternatingMap.toContinuousAlternatingMap <| LinearMap.IsAlt.toAlternatingMap
    (show ((shimaTangentMetric V f hdet p).comp
        ((shimaComplexStructure V).toEndomorphism p)).toLinearMap₁₂.IsAlt from fun u ↦ by
      change shimaTangentMetric V f hdet p (shimaComplexStructure V p u) u = 0
      rw [shimaTangentMetric_apply, shimaComplexStructure_apply, map_neg, neg_apply,
        TauCeti.Manifold.hessianMetricBilin_apply, TauCeti.Manifold.hessianMetricBilin_apply,
        TauCeti.Manifold.hessianMetricForm_comm
          ((contMDiff_iff_contDiff.mp f.contMDiff).contDiffAt.of_le (by simp))]
      ring)

private def shimaFundamentalSection (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) :
    ContMDiffSection 𝓘(ℝ, E2 × E2) ((E2 × E2) [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (fun p : shimaTangentOpen V ↦ TangentSpace 𝓘(ℝ, E2 × E2) p [⋀^Fin 2]→L[ℝ] ℝ) :=
  ⟨shimaFundamentalRough V f hdet, fun p₀ ↦ by
    let β (p : shimaTangentOpen V) :=
      (shimaTangentMetric V f hdet p).comp ((shimaComplexStructure V).toEndomorphism p)
    have hβ_model : ContDiff ℝ ∞ (fun z : E2 × E2 ↦ (shimaModelBilin f z).comp shimaJModel) :=
      contDiff_clm_apply_iff.2 fun u ↦ contDiff_clm_apply_iff.2 fun v ↦
        ((contDiff_shimaModelBilin f).clm_apply contDiff_const).clm_apply contDiff_const
    have hβ : ContMDiff 𝓘(ℝ, E2 × E2)
        (𝓘(ℝ, E2 × E2).prod 𝓘(ℝ, (E2 × E2) →L[ℝ] (E2 × E2) →L[ℝ] ℝ)) ∞
        (fun p : shimaTangentOpen V ↦
          TotalSpace.mk' ((E2 × E2) →L[ℝ] (E2 × E2) →L[ℝ] ℝ) p (β p)) := by
      have heq : (fun p : shimaTangentOpen V ↦
          TotalSpace.mk' ((E2 × E2) →L[ℝ] (E2 × E2) →L[ℝ] ℝ) p (β p)) =
          fun p ↦ TotalSpace.mk' ((E2 × E2) →L[ℝ] (E2 × E2) →L[ℝ] ℝ)
            (E := fun q : shimaTangentOpen V ↦
              TangentSpace 𝓘(ℝ, E2 × E2) q →L[ℝ] TangentSpace 𝓘(ℝ, E2 × E2) q →L[ℝ] ℝ) p
            (TauCeti.Manifold.restrictOpenTangentSpaceBilinear
              (liftBilin (fun z ↦ (shimaModelBilin f z).comp shimaJModel))
              (shimaTangentOpen V) p) := by
        funext p; congr 1; ext u v
        change shimaTangentMetric V f hdet p (shimaComplexStructure V p u) v = _
        rw [shimaTangentMetric_apply, shimaComplexStructure_apply,
          TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, liftBilin_apply,
          ContinuousLinearMap.comp_apply, shimaModelBilin_apply]; rfl
      rw [heq]
      exact fun p ↦ TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
        (contMDiff_liftBilin _ hβ_model p.1)
    exact TauCeti.contMDiffAt_continuousAlternatingMap_bundle_of_bilinear
      (β := β) (hβ p₀) fun p v ↦ by
        simp [shimaFundamentalRough, LinearMap.IsAlt.toAlternatingMap_apply, β]⟩

/-- The fundamental Kähler `2`-form `ω^T_p(u, v) = g^T_p(J_p u, v)` on `shimaTangentOpen V`. -/
def shimaFundamentalForm (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, E2 × E2) (shimaTangentOpen V) :=
  TauCeti.SmoothForm.ofContMDiffSection (shimaFundamentalSection V f hdet)

@[simp]
theorem shimaFundamentalForm_apply (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (p : shimaTangentOpen V)
    (u v : TangentSpace 𝓘(ℝ, E2 × E2) p) :
    (shimaFundamentalForm V f hdet).1 p ![u, v] =
      shimaTangentMetric V f hdet p (shimaComplexStructure V p u) v := by
  have h1 : (shimaFundamentalForm V f hdet).1 p = shimaFundamentalRough V f hdet p := by
    rw [← TauCeti.SmoothForm.toContMDiffSection_apply]
    change (TauCeti.SmoothForm.ofContMDiffSection
      (shimaFundamentalSection V f hdet)).toContMDiffSection p = _
    rw [TauCeti.SmoothForm.toContMDiffSection_ofContMDiffSection]; rfl
  rw [h1]; simp [shimaFundamentalRough, LinearMap.IsAlt.toAlternatingMap_apply]

/-- **Kähler closedness**: the fundamental `2`-form `ω^T` of Shima's tangent-bundle metric is
closed (`dω^T = 0`), by symmetry of third derivatives `∂_k g_{ij} = ∂_i g_{kj}`. -/
theorem mextDeriv_shimaFundamentalForm_eq_zero (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) :
    TauCeti.mextDeriv (shimaFundamentalForm V f hdet).1 = 0 := by
  funext p
  rw [TauCeti.mextDeriv_def, modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ]
  have hz_eq : extChartAt 𝓘(ℝ, E2 × E2) p p = p.1 := by
    simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
  have hev : TauCeti.RoughForm.inChartAt (shimaFundamentalForm V f hdet).1 p =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, E2 × E2) p p)] shimaOmegaModelAlt f := by
    rw [hz_eq]
    filter_upwards [(shimaTangentOpen V).isOpen.mem_nhds p.2] with z hz
    ext v
    have hz_tgt : z ∈ (extChartAt 𝓘(ℝ, E2 × E2) p).target := by
      rw [Opens.extChartAt_opens_target]; exact hz
    rw [TauCeti.RoughForm.inChartAt_apply]
    simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
    let y₀ : shimaTangentOpen V := (extChartAt 𝓘(ℝ, E2 × E2) p).symm z
    have hcoe : (y₀ : E2 × E2) = z :=
      (Opens.coe_extChartAt_symm_apply (shimaTangentOpen V) p hz_tgt).trans (by simp)
    have hmfi (w : E2 × E2) :
        NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) y₀
            (mfderiv 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (extChartAt 𝓘(ℝ, E2 × E2) p).symm z w)) = w := by
      have hmd_s : MDifferentiableAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2)
          (extChartAt 𝓘(ℝ, E2 × E2) p).symm z :=
        (mdifferentiableOn_extChartAt_symm (I := 𝓘(ℝ, E2 × E2)) (x := p)).mdifferentiableAt
          (by rw [Opens.extChartAt_opens_target]; exact (shimaTangentOpen V).isOpen.mem_nhds hz)
      have hev_id : (Subtype.val ∘ (extChartAt 𝓘(ℝ, E2 × E2) p).symm) =ᶠ[𝓝 z] id := by
        filter_upwards [(shimaTangentOpen V).isOpen.mem_nhds hz] with u hu
        exact (Opens.coe_extChartAt_symm_apply (shimaTangentOpen V) p
          (by rw [Opens.extChartAt_opens_target]; exact hu)).trans (by simp)
      let vₜ : TangentSpace 𝓘(ℝ, E2 × E2) z := w
      have hcomp := congrArg (fun L : TangentSpace 𝓘(ℝ, E2 × E2) z →L[ℝ]
          TangentSpace 𝓘(ℝ, E2 × E2) (y₀ : E2 × E2) ↦ L vₜ)
        (mfderiv_comp z (contMDiff_subtype_val.mdifferentiable one_ne_zero y₀) hmd_s)
      rw [TauCeti.Manifold.mfderiv_subtype_val, hev_id.mfderiv_eq, mfderiv_id] at hcomp
      change NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀.1
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) y₀).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (extChartAt 𝓘(ℝ, E2 × E2) p).symm z) vₜ) = w
      rw [← hcomp]; rfl
    have hv_eq : (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2)
        (extChartAt 𝓘(ℝ, E2 × E2) p).symm z (v i)) =
        ![mfderiv 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (extChartAt 𝓘(ℝ, E2 × E2) p).symm z (v 0),
          mfderiv 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (extChartAt 𝓘(ℝ, E2 × E2) p).symm z (v 1)] := by
      funext i; fin_cases i <;> rfl
    change (shimaFundamentalForm V f hdet).1 y₀ _ = _
    rw [hv_eq, shimaFundamentalForm_apply, shimaTangentMetric_apply, shimaComplexStructure_apply,
      hmfi (v 0), hmfi (v 1), show (shimaProj V y₀).1 = z.1 from by simp [shimaProj, hcoe],
      shimaOmegaModelAlt_apply]
  have hH : ContDiff ℝ ∞ (fun z : E2 × E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f z.1) :=
    (contDiff_hessBilin f).comp contDiff_fst
  have hdiff : DifferentiableAt ℝ (shimaOmegaModelAlt f) p.1 := by
    have hcd : ContDiff ℝ ∞ (shimaOmegaModelAlt f) := by
      rw [← contMDiff_iff_contDiff]; intro y
      rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]; intro v
      rw [show (fun z : E2 × E2 ↦ shimaOmegaModelAlt f z v) = fun z ↦
          TauCeti.Manifold.hessianMetricBilin (E := E2) f z.1 (-(v 0).2) (v 1).1 +
          TauCeti.Manifold.hessianMetricBilin (E := E2) f z.1 (v 0).1 (v 1).2
        from funext fun z ↦ shimaOmegaModelAlt_apply f z v, contMDiffAt_iff_contDiffAt]
      exact (((hH.clm_apply contDiff_const).clm_apply contDiff_const).add
        ((hH.clm_apply contDiff_const).clm_apply contDiff_const)).contDiffAt
    exact hcd.differentiable (by simp) p.1
  rw [hev.extDeriv_eq, hz_eq]; ext v
  change extDeriv (shimaOmegaModelAlt f) p.1 v = 0
  rw [extDeriv_apply hdiff v, Fin.sum_univ_three]
  simp only [Fin.isValue, neg_one_pow_eq_ite]
  have hr0 : (0 : Fin 3).removeNth v = ![v 1, v 2] := by funext i; fin_cases i <;> rfl
  have hr1 : (1 : Fin 3).removeNth v = ![v 0, v 2] := by funext i; fin_cases i <;> rfl
  have hr2 : (2 : Fin 3).removeNth v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  have hcomp (u₁ u₂ : E2) (w : E2 × E2) :
      fderiv ℝ (fun y : E2 × E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f y.1 u₁ u₂)
          p.1 w =
        fderiv ℝ (fun x : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f x u₁ u₂) p.1.1 w.1 :=
    congrArg (fun L : (E2 × E2) →L[ℝ] ℝ ↦ L w)
      ((((contDiff_hessBilin f).clm_apply (contDiff_const (c := u₁))).clm_apply
        (contDiff_const (c := u₂))).differentiable (by simp) p.1.1 |>.hasFDerivAt.comp p.1
          (ContinuousLinearMap.fst ℝ E2 E2).hasFDerivAt).fderiv
  have hfderiv_omega (a b w : E2 × E2) :
      fderiv ℝ (fun y : E2 × E2 ↦ shimaOmegaModelAlt f y ![a, b]) p.1 w =
        fderiv ℝ (fun x : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f x (-a.2) b.1)
          p.1.1 w.1 +
        fderiv ℝ (fun x : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f x a.1 b.2)
          p.1.1 w.1 := by
    have hd1 := ((hH.clm_apply (contDiff_const (c := -a.2))).clm_apply
      (contDiff_const (c := b.1))).differentiable (by simp) p.1 |>.hasFDerivAt
    have hd2 := ((hH.clm_apply (contDiff_const (c := a.1))).clm_apply
      (contDiff_const (c := b.2))).differentiable (by simp) p.1 |>.hasFDerivAt
    rw [show (fun y : E2 × E2 ↦ shimaOmegaModelAlt f y ![a, b]) =
        (fun y ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f y.1 (-a.2) b.1) +
        (fun y ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f y.1 a.1 b.2)
      from funext fun y ↦ shimaOmegaModelAlt_apply f y ![a, b], (hd1.add hd2).fderiv,
      add_apply, hcomp, hcomp]
  have hneg (a b c : E2) :
      fderiv ℝ (fun x : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f x (-a) b) p.1.1 c =
        -fderiv ℝ (fun x : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f x a b) p.1.1 c := by
    rw [show (fun x : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f x (-a) b) =
      -fun x : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f x a b from funext fun x ↦ by
      simp, fderiv_neg, neg_apply]
  have hswap (a b c : E2) :
      fderiv ℝ (fun x : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f x a b) p.1.1 c =
        fderiv ℝ (fun x : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f x b a) p.1.1 c := by
    rw [show (fun x : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f x a b) =
      fun x ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f x b a from funext fun x ↦ by
      simp only [TauCeti.Manifold.hessianMetricBilin_apply]
      exact TauCeti.Manifold.hessianMetricForm_comm
        ((contMDiff_iff_contDiff.mp f.contMDiff).contDiffAt.of_le (by simp)) a b]
  rw [hr0, hr1, hr2, hfderiv_omega, hfderiv_omega, hfderiv_omega]
  simp only [hneg]
  rw [hswap (v 1).2 (v 2).1 (v 0).1, hswap (v 0).2 (v 2).1 (v 1).1,
    hswap (v 0).2 (v 1).1 (v 2).1,
    fderiv_hessBilin_symm_three f p.1.1 (v 1).1 (v 0).1 (v 2).2,
    fderiv_hessBilin_symm_three f p.1.1 (v 2).1 (v 0).1 (v 1).2,
    fderiv_hessBilin_symm_three f p.1.1 (v 2).1 (v 1).1 (v 0).2]
  simp only [Fin.val_zero, even_two, Even.zero, ↓reduceIte, one_smul,
    Fin.val_one, Nat.not_even_one, neg_smul, Fin.val_two]; ring

/-- Closedness of `shimaFundamentalForm` as a `TauCeti.SmoothForm.IsClosed` statement. -/
theorem shimaFundamentalForm_isClosed (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) :
    (shimaFundamentalForm V f hdet).IsClosed :=
  (TauCeti.SmoothForm.isClosed_def _).mpr (mextDeriv_shimaFundamentalForm_eq_zero V f hdet)

/-- `J`-invariance of the fundamental Kähler `2`-form `ω^T`: `ω^T(J u, J v) = ω^T(u, v)`. -/
theorem shimaFundamentalForm_invariant (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) :
    (shimaFundamentalForm V f hdet).Invariant (shimaComplexStructure V) := by
  rw [TauCeti.SmoothTwoForm.invariant_iff]
  intro p u v
  rw [TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothBundleForm.eval₂_apply,
    shimaFundamentalForm_apply, shimaFundamentalForm_apply]
  exact shimaTangentMetric_J_invariant V f hdet p (shimaComplexStructure V p u) v

/-- **Riemannian Kähler positive-definiteness**: when `hessianMatrix2D f x` is positive definite
everywhere on `V`, `shimaTangentMetric V f hdet` is strictly positive definite everywhere on
`shimaTangentOpen V`. -/
theorem shimaTangentMetric_pos_of_posDef (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hpos : ∀ x : V, (hessianMatrix2D f x.1).PosDef)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0 := fun x ↦ (hpos x).det_pos.ne')
    (p : shimaTangentOpen V) (v : TangentSpace 𝓘(ℝ, E2 × E2) p) (hv : v ≠ 0) :
    0 < shimaTangentMetric V f hdet p v v := by
  let v₀ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p v)
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ hv <| by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2 × E2)) p).injective
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective; rw [map_zero]; exact h0
  have hbilin (w : E2) :
      TauCeti.Manifold.hessianMetricBilin (E := E2) f (shimaProj V p).1 w w =
        w.ofLp ⬝ᵥ (hessianMatrix2D f (shimaProj V p).1).mulVec w.ofLp := by
    rw [hessianMetricBilin_expand_e2]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hpos_of (w : E2) (hw : w ≠ 0) :
      0 < TauCeti.Manifold.hessianMetricBilin (E := E2) f (shimaProj V p).1 w w := by
    simpa only [star_trivial, hbilin] using Matrix.PosDef.dotProduct_mulVec_pos
      (hpos (shimaProj V p)) fun h ↦ hw (PiLp.ext fun i ↦ congrFun h i)
  have hnn (w : E2) :
      0 ≤ TauCeti.Manifold.hessianMetricBilin (E := E2) f (shimaProj V p).1 w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hpos_of w hw).le
  rw [shimaTangentMetric_apply]
  change 0 < TauCeti.Manifold.hessianMetricBilin (E := E2) f (shimaProj V p).1 v₀.1 v₀.1 +
    TauCeti.Manifold.hessianMetricBilin (E := E2) f (shimaProj V p).1 v₀.2 v₀.2
  rcases not_and_or.mp (fun ⟨h1, h2⟩ ↦ hv₀ (Prod.ext h1 h2)) with h1 | h2
  · exact add_pos_of_pos_of_nonneg (hpos_of v₀.1 h1) (hnn v₀.2)
  · exact add_pos_of_nonneg_of_pos (hnn v₀.1) (hpos_of v₀.2 h2)

/-- Tameness of `shimaFundamentalForm` by `shimaComplexStructure` when `hessianMatrix2D f` is
positive definite on `V`. -/
theorem shimaFundamentalForm_tames_of_posDef (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hpos : ∀ x : V, (hessianMatrix2D f x.1).PosDef)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0 := fun x ↦ (hpos x).det_pos.ne') :
    (shimaFundamentalForm V f hdet).Tames (shimaComplexStructure V) := by
  rw [TauCeti.SmoothTwoForm.tames_iff]
  intro p v hv
  rw [TauCeti.SmoothBundleForm.eval₂_apply, shimaFundamentalForm_apply,
    shimaTangentMetric_J_invariant]
  exact shimaTangentMetric_pos_of_posDef V f hpos hdet p v hv

/-- Compatibility of `shimaFundamentalForm` and `shimaComplexStructure` when `hessianMatrix2D f` is
positive definite on `V`. -/
theorem shimaFundamentalForm_compatible_of_posDef (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hpos : ∀ x : V, (hessianMatrix2D f x.1).PosDef)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0 := fun x ↦ (hpos x).det_pos.ne') :
    (shimaFundamentalForm V f hdet).Compatible (shimaComplexStructure V) :=
  ⟨shimaFundamentalForm_invariant V f hdet, shimaFundamentalForm_tames_of_posDef V f hpos hdet⟩

/-- Symplecticity (`IsClosed` and fiberwise `IsNondegenerate`) of `shimaFundamentalForm` when
`hessianMatrix2D f` is positive definite on `V`. -/
theorem shimaFundamentalForm_isSymplectic_of_posDef (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hpos : ∀ x : V, (hessianMatrix2D f x.1).PosDef)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0 := fun x ↦ (hpos x).det_pos.ne') :
    (shimaFundamentalForm V f hdet).IsSymplectic :=
  ⟨shimaFundamentalForm_isClosed V f hdet,
    (shimaFundamentalForm_tames_of_posDef V f hpos hdet).isNondegenerate⟩

end

end Papers.arxiv_2305_03579
