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

public import PaperLib.Geometry.AffineDifferentialGeometry.DuallyFlat
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2305_03579.DarbouxMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

/-!
# Hessian Structures, First and Second Koszul Forms, and Monge-Ampère Specialization

Formalizes the Hessian-structure and Koszul-form part of Section 3.2.1
(`\subsubsection{Hessian structures}`, lines 337–362) of
`main.tex` (`arXiv:2305.03579`) under standard Lean axioms:
the specialization $A = B = C = 0$, $D = \frac{1}{2}$ identifying the Lychagin-Rubtsov section
pullback $(\mathrm{d}f)^* g_\alpha$ with the Hessian bilinear form $\mathrm{Hess}(f)$, the smooth
nondegenerate Hessian metric $g_H = \mathrm{Hess}(f)$ on open subsets $V \subseteq \mathbb{R}^2$
where $\det\mathrm{Hess}(f) \neq 0$, the first and second Koszul forms $a_i = \Gamma^k_{ki}$ and
$b_{ij} = \partial_j a_i$ of its Levi-Civita connection, their Jacobi logarithmic-determinant
identities, and their Monge-Ampère specialization.

## Main declarations

- `Papers.arxiv_2305_03579.halfCoeff`,
  `Papers.arxiv_2305_03579.hessianMetricBilin_e2Basis`,
  `Papers.arxiv_2305_03579.pullbackLRBilin_zeroABC_half_eq_hessianMetricBilin`:
  identification of $(\mathrm{d}f)^* g_\alpha$ for $A = B = C = 0$, $D = \frac{1}{2}$ with
  `TauCeti.Manifold.hessianMetricBilin`.
- `Papers.arxiv_2305_03579.hessianPullbackMetric`,
  `Papers.arxiv_2305_03579.hessianPullbackMetric_apply`,
  `Papers.arxiv_2305_03579.hessianPullbackMetric_apply_eq_pullbackLRBilin`:
  packaging of $\mathrm{Hess}(f)$ on $V \subseteq \mathbb{R}^2$ with $\det\mathrm{Hess}(f) \neq 0$
  as a `TauCeti.Manifold.ContMDiffNondegenerateMetric`.
- `Papers.arxiv_2305_03579.firstKoszulForm`,
  `Papers.arxiv_2305_03579.secondKoszulForm`,
  `Papers.arxiv_2305_03579.firstKoszulForm_eq_half_trace_inv_fderiv`,
  `Papers.arxiv_2305_03579.firstKoszulForm_eq_half_fderiv_det_div`,
  `Papers.arxiv_2305_03579.firstKoszulForm_eq_half_fderiv_log_abs_det`,
  `Papers.arxiv_2305_03579.firstKoszulForm_eq_half_fderiv_log_det_of_pos`,
  `Papers.arxiv_2305_03579.secondKoszulForm_eq_half_fderiv_log_abs_det`,
  `Papers.arxiv_2305_03579.secondKoszulForm_symm`:
  Levi-Civita Christoffel trace $a_i = \Gamma^k_{ki}$, directional derivative
  $b_{ij} = \partial_j a_i$, Jacobi logarithmic-determinant identities, and symmetry
  $b_{ij} = b_{ji}$.
- `Papers.arxiv_2305_03579.det_hessianMatrix2D_eq_neg_two_mul_E`,
  `Papers.arxiv_2305_03579.erratum3_det_hessianMatrix2D_ne_neg_E`,
  `Papers.arxiv_2305_03579.firstKoszulForm_eq_half_fderiv_log_abs_E`,
  `Papers.arxiv_2305_03579.secondKoszulForm_eq_half_fderiv_log_abs_E`:
  Monge-Ampère specialization $\det G^*_\alpha = -2 E$ and logarithmic-$|E|$ formulas for $a_i$
  and $b_{ij}$.

## Source correspondence

- `main.tex` (`arXiv:2305.03579`):
  - Section 3.2.1 (lines 340–345, $G^*_\alpha = \mathrm{Hess}(f)$):
    `pullbackLRBilin_zeroABC_half_eq_hessianMetricBilin`, `hessianPullbackMetric`,
    `hessianPullbackMetric_apply_eq_pullbackLRBilin`.
  - Section 3.2.1 (`\label{eq: first and second Koszul forms}`, lines 346–361):
    `firstKoszulForm`, `secondKoszulForm`, `firstKoszulForm_eq_half_fderiv_log_abs_det`,
    `firstKoszulForm_eq_half_fderiv_log_det_of_pos`,
    `secondKoszulForm_eq_half_fderiv_log_abs_det`, `det_hessianMatrix2D_eq_neg_two_mul_E`,
    `firstKoszulForm_eq_half_fderiv_log_abs_E`, `secondKoszulForm_eq_half_fderiv_log_abs_E`.

## Formalization Notes

In Section 3.2.1 (line 353 of `main.tex`, `arXiv:2305.03579`), for
$A = B = C = 0$ and $D = \frac{1}{2}$ the coordinate Monge-Ampère equation
$\frac{1}{2}\det\mathrm{Hess}(f) + E = 0$ gives $\det G^*_\alpha = -2 E$ rather than
$\det G^*_\alpha = -E$ (`det_hessianMatrix2D_eq_neg_two_mul_E` and counterexample
`erratum3_det_hessianMatrix2D_ne_neg_E`). Because $\ln\lvert -2 E\rvert = \ln 2 + \ln\lvert E\rvert$
differs from $\ln\lvert E\rvert$ by the constant $\ln 2$, differentiating annihilates $\ln 2$ and
both Koszul form simplifications $a_i = \frac{1}{2}\partial_i \ln\lvert E\rvert$ and
$b_{ij} = \frac{1}{2}\partial_j\partial_i \ln\lvert E\rvert$ hold verbatim
(`firstKoszulForm_eq_half_fderiv_log_abs_E`, `secondKoszulForm_eq_half_fderiv_log_abs_E`).
-/

public section

open Bundle Filter Manifold TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_03579

noncomputable section

/-! ### 0. Internal Open-Submanifold Trivialization and Jet Helpers -/

section OpenSubmanifoldHelpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
private theorem opens_mem_chartAt_source (W : Opens F) (x₀ y : W) :
    y ∈ (chartAt F x₀).source := by
  simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

private theorem opens_mem_extChartAt_source (W : Opens F) (x₀ y : W) :
    y ∈ (extChartAt 𝓘(ℝ, F) x₀).source := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

private theorem opens_extChartAt_apply (W : Opens F) (x₀ y : W) :
    extChartAt 𝓘(ℝ, F) x₀ y = y.1 := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

private theorem opens_extChartAt_mem_interior_range (W : Opens F) (x₀ y : W) :
    extChartAt 𝓘(ℝ, F) x₀ y ∈ interior (Set.range 𝓘(ℝ, F)) := by
  simp

private theorem opens_mem_baseSet_trivializationAt (W : Opens F) (x₀ y : W) :
    y ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]
  exact opens_mem_chartAt_source W x₀ y

private theorem opens_trivializationAt_symm (W : Opens F) (x₀ y : W) (v : F) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).symm y v =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm v) := by
  have hy_base := opens_mem_baseSet_trivializationAt W x₀ y
  have hy_ext := opens_mem_extChartAt_source W x₀ y
  rw [← (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).symmL_apply (R := ℝ)
    hy_base v]
  let w : TangentSpace 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀ y) := v
  have h1 : (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).symmL ℝ y v =
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀) y).inverse w :=
    (DFunLike.congr_fun (TauCeti.Manifold.inverse_mfderiv_extChartAt (I := 𝓘(ℝ, F)) x₀ hy_ext)
      w).symm
  have hev : (extChartAt 𝓘(ℝ, F) x₀ : W → F) = Subtype.val :=
    funext fun z ↦ opens_extChartAt_apply W x₀ z
  have hmf : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀) y
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm v)) = w := by
    change _ = (v : TangentSpace 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀ y))
    have hcomp : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀) y =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (extChartAt 𝓘(ℝ, F) x₀ y)).symm.toContinuousLinearMap.comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).toContinuousLinearMap.comp
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).toContinuousLinearMap) := by
      ext u
      have h' := congrArg (fun φ : W → F ↦ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) φ y u) hev
      rw [TauCeti.Manifold.mfderiv_subtype_val] at h'
      exact h'
    rw [hcomp]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  exact h1.trans ((isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, F)) hy_ext).inverse_apply_eq.mpr
    hmf.symm)

private theorem opens_localFrame_apply {ι : Type*} (b : Module.Basis ι ℝ F)
    (W : Opens F) (x₀ y : W) (i : ι) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).localFrame b i y =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm (b i)) := by
  rw [(trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).localFrame_apply_of_mem_baseSet
    b (opens_mem_baseSet_trivializationAt W x₀ y)]
  exact opens_trivializationAt_symm W x₀ y (b i)

private theorem opens_localFrameCoeff_apply {ι : Type*} (b : Module.Basis ι ℝ F)
    (W : Opens F) (x₀ y : W) (i : ι) (v : TangentSpace 𝓘(ℝ, F) y) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).localFrameCoeff 𝓘(ℝ, F) b i y v =
      b.repr (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y v)) i := by
  classical
  let s : (z : W) → TangentSpace 𝓘(ℝ, F) z := fun z ↦ if h : z = y then h ▸ v else 0
  have hsy : s y = v := by simp [s]
  rw [← hsy,
    (trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀).localFrameCoeff_apply_of_mem_baseSet
      (I := 𝓘(ℝ, F)) b (opens_mem_baseSet_trivializationAt W x₀ y) s i, hsy]
  set e := trivializationAt F (TangentSpace 𝓘(ℝ, F) : W → Type _) x₀
  have h1 : e.symm y (e ⟨y, v⟩).2 = v :=
    e.symm_apply_apply_mk (opens_mem_baseSet_trivializationAt W x₀ y) v
  rw [opens_trivializationAt_symm] at h1
  have h2 : (e ⟨y, v⟩).2 = NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y v) := by
    have h3 := congrArg (fun w : TangentSpace 𝓘(ℝ, F) y ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y w)) h1
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h3
  change b.repr (e ⟨y, v⟩).2 i = _
  rw [h2]

private def liftModelBilin (B : F → F →L[ℝ] F →L[ℝ] ℝ) (y : F) :
    TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ :=
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (B y)

private theorem liftModelBilin_apply (B : F → F →L[ℝ] F →L[ℝ] ℝ) (y : F)
    (u v : TangentSpace 𝓘(ℝ, F) y) :
    liftModelBilin B y u v =
      B y (NormedSpace.fromTangentSpace (𝕜 := ℝ) y u)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y v) := rfl

private theorem contMDiff_modelBilinSection
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) (hB : ContDiff ℝ ∞ B) :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x : F ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (liftModelBilin B x)) := by
  intro x₀
  rw [Bundle.contMDiffAt_section_iff]
  have htriv : (fun x : F ↦
      (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
        (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ) x₀
        (TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (liftModelBilin B x))).2) = B := by
    funext x
    rw [hom_trivializationAt_apply, ← TauCeti.Manifold.tangentBilinFormInCoordinates_def]
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    rw [TauCeti.Manifold.tangentBilinFormInCoordinates_apply x₀ (by simp), liftModelBilin_apply]
    have hsymm (w : F) :
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x
          ((trivializationAt F (TangentSpace 𝓘(ℝ, F) : F → Type _) x₀).symm x w) = w := by
      rw [← (trivializationAt F (TangentSpace 𝓘(ℝ, F) : F → Type _) x₀).symmL_apply (R := ℝ)
        (by rw [TangentBundle.trivializationAt_baseSet]; simp) w,
        TangentBundle.symmL_model_space]
      rfl
    rw [hsymm u, hsymm v]
  rw [htriv]
  exact (contMDiff_iff_contDiff.mpr hB).contMDiffAt

private theorem chartMetric_restrictOpen_eventuallyEq
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) (W : Opens F)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := W))
    (hg : ∀ y : W, ∀ u v : TangentSpace 𝓘(ℝ, F) y,
      g y u v = B y.1
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y u))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y v)))
    (x₀ : W) {w : F} (hw : w ∈ (W : Set F)) :
    g.chartMetric x₀ =ᶠ[𝓝 w] B := by
  filter_upwards [W.isOpen.mem_nhds hw] with z hz
  have hz_tgt : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target := by
    rw [Opens.extChartAt_opens_target]; exact hz
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [g.chartMetric_apply hz_tgt u v, hg, opens_trivializationAt_symm, opens_trivializationAt_symm]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hcoe : ((extChartAt 𝓘(ℝ, F) x₀).symm z : F) = z :=
    (Opens.coe_extChartAt_symm_apply W x₀ hz_tgt).trans (by simp)
  rw [hcoe]

private theorem mvfderiv_comp_subtype_val (W : Opens F) {G : F → ℝ} (x : W)
    (hG : DifferentiableAt ℝ G x.1) (v : F) :
    mvfderiv 𝓘(ℝ, F) (fun y : W ↦ G y.1) x
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) x).symm
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm v)) =
      fderiv ℝ G x.1 v := by
  have hcomp : (fun y : W ↦ G y.1) = G ∘ (Subtype.val : W → F) := rfl
  rw [hcomp, TauCeti.mvfderiv_comp_apply_of_differentiableAt hG
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    TauCeti.Manifold.mvfderiv_subtype_val_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply,
    NormedSpace.fromTangentSpace_symm_apply]

end OpenSubmanifoldHelpers

/-! ### 1. Hessian Structures from `A = B = C = 0, D = 1/2` -/

/-- Constant smooth Monge-Ampère coefficient `D = 1 / 2` on `CotangentE2`. -/
def halfCoeff : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ :=
  ContMDiffMap.const (1 / 2 : ℝ)

/-- Definitional unfolding of `halfCoeff`. -/
theorem halfCoeff_def : halfCoeff = ContMDiffMap.const (1 / 2 : ℝ) := by rfl

/-- Evaluation of `halfCoeff` at any point of `CotangentE2`. -/
@[simp]
theorem halfCoeff_apply (z : CotangentE2) : halfCoeff z = 1 / 2 := by rfl

/-- In the standard orthonormal basis `e2Basis`, `TauCeti.Manifold.hessianMetricBilin f x`
evaluates to the `(i, j)` entry of `hessianMatrix2D f x`. -/
theorem hessianMetricBilin_e2Basis (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) (i j : Fin 2) :
    TauCeti.Manifold.hessianMetricBilin (E := E2) f x (e2Basis i) (e2Basis j) =
      hessianMatrix2D f x i j := by
  rw [TauCeti.Manifold.hessianMetricBilin_def, hessianMatrix2D_apply,
    fderiv_apply_fderiv_eq f x (e2Basis i) (e2Basis j)]

/-- For `A = B = C = 0` and `D = 1 / 2`, the intrinsic pullback bilinear form
`pullbackLRBilin finrank_e2 (maTwoForm 0 0 0 halfCoeff E) volXY f x` agrees pointwise with the
Hessian bilinear form `TauCeti.Manifold.hessianMetricBilin f x`, and on `(e2Basis i, e2Basis j)`
evaluates to `hessianMatrix2D f x i j`. -/
theorem pullbackLRBilin_zeroABC_half_eq_hessianMetricBilin
    (E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    (∀ u v : TangentSpace 𝓘(ℝ, E2) x,
        pullbackLRBilin finrank_e2 (maTwoForm 0 0 0 halfCoeff E) volXY f x u v =
          TauCeti.Manifold.hessianMetricBilin (E := E2) f x
            (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v)) ∧
      ∀ i j : Fin 2,
        pullbackLRBilin finrank_e2 (maTwoForm 0 0 0 halfCoeff E) volXY f x
          ((NormedSpace.fromTangentSpace x).symm (e2Basis i))
          ((NormedSpace.fromTangentSpace x).symm (e2Basis j)) = hessianMatrix2D f x i j := by
  have hf_cd : ContDiff ℝ ∞ (f : E2 → ℝ) := contMDiff_iff_contDiff.mp f.contMDiff
  have heq : ∀ u v : TangentSpace 𝓘(ℝ, E2) x,
      pullbackLRBilin finrank_e2 (maTwoForm 0 0 0 halfCoeff E) volXY f x u v =
        TauCeti.Manifold.hessianMetricBilin (E := E2) f x
          (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v) := by
    intro u v
    let u₀ : E2 := NormedSpace.fromTangentSpace x u
    let v₀ : E2 := NormedSpace.fromTangentSpace x v
    let uₜ : TangentSpace 𝓘(ℝ, E2) x := (NormedSpace.fromTangentSpace x).symm u₀
    let vₜ : TangentSpace 𝓘(ℝ, E2) x := (NormedSpace.fromTangentSpace x).symm v₀
    have hu : u = uₜ := by simp [uₜ, u₀]
    have hv : v = vₜ := by simp [vₜ, v₀]
    rw [hu, hv, pullbackLRBilin_apply]
    let p₀ : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f x) :=
      (u₀, fderiv ℝ (fderiv ℝ (f : E2 → ℝ)) x u₀)
    let q₀ : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f x) :=
      (v₀, fderiv ℝ (fderiv ℝ (f : E2 → ℝ)) x v₀)
    have hp : mfderiv 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f) x uₜ = p₀ :=
      mfderiv_dfSection_apply f x u₀
    have hq : mfderiv 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (dfSection f) x vₜ = q₀ :=
      mfderiv_dfSection_apply f x v₀
    rw [hp, hq, lychaginRubtsovBilin_maTwoForm_apply]
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply, halfCoeff_apply, mul_zero, zero_mul,
      sub_zero, add_zero, zero_add, TauCeti.Manifold.hessianMetricBilin_def]
    have hvu := clm_e2_apply (fderiv ℝ (fderiv ℝ (f : E2 → ℝ)) x v₀) u₀
    have huv := clm_e2_apply (fderiv ℝ (fderiv ℝ (f : E2 → ℝ)) x u₀) v₀
    have hsymm : fderiv ℝ (fderiv ℝ (f : E2 → ℝ)) x v₀ u₀ =
        fderiv ℝ (fderiv ℝ (f : E2 → ℝ)) x u₀ v₀ :=
      (hf_cd.contDiffAt.isSymmSndFDerivAt (by simp)).eq v₀ u₀
    change 1 / 2 * (u₀.ofLp 0 * fderiv ℝ (fderiv ℝ (f : E2 → ℝ)) x v₀ (e2Basis 0) +
        fderiv ℝ (fderiv ℝ (f : E2 → ℝ)) x u₀ (e2Basis 0) * v₀.ofLp 0 +
        u₀.ofLp 1 * fderiv ℝ (fderiv ℝ (f : E2 → ℝ)) x v₀ (e2Basis 1) +
        fderiv ℝ (fderiv ℝ (f : E2 → ℝ)) x u₀ (e2Basis 1) * v₀.ofLp 1) =
      fderiv ℝ (fderiv ℝ (f : E2 → ℝ)) x u₀ v₀
    linarith
  refine ⟨heq, fun i j ↦ ?_⟩
  rw [heq]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact hessianMetricBilin_e2Basis f x i j

private theorem toMatrix₂_hessianMetricBilin (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    LinearMap.toMatrix₂ e2Basis.toBasis e2Basis.toBasis
      (TauCeti.Manifold.hessianMetricBilin (E := E2) f x).toBilinForm =
        hessianMatrix2D f x := by
  ext i j
  simpa [LinearMap.toMatrix₂_apply] using hessianMetricBilin_e2Basis f x i j

private theorem contDiff_hessianMetricBilin (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    ContDiff ℝ ∞ (TauCeti.Manifold.hessianMetricBilin (E := E2) f) := by
  have hfun : TauCeti.Manifold.hessianMetricBilin (E := E2) f =
      fderiv ℝ (fderiv ℝ (f : E2 → ℝ)) :=
    funext fun x ↦ TauCeti.Manifold.hessianMetricBilin_def f x
  rw [hfun]
  have hf : ContDiff ℝ ∞ (f : E2 → ℝ) := contMDiff_iff_contDiff.mp f.contMDiff
  exact (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)

private theorem nondegenerate_hessianMetricBilin_of_det_ne_zero
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) {x : E2} (hdet : (hessianMatrix2D f x).det ≠ 0) :
    (TauCeti.Manifold.hessianMetricBilin (E := E2) f x).toBilinForm.Nondegenerate := by
  rw [← LinearMap.BilinForm.nondegenerate_toMatrix_iff e2Basis.toBasis]
  have hmat : LinearMap.BilinForm.toMatrix e2Basis.toBasis
      (TauCeti.Manifold.hessianMetricBilin (E := E2) f x).toBilinForm =
        hessianMatrix2D f x := by
    ext i j
    simpa [LinearMap.BilinForm.toMatrix_apply] using hessianMetricBilin_e2Basis f x i j
  rw [hmat, Matrix.nondegenerate_iff_det_ne_zero]
  exact hdet

/-- Smooth nondegenerate Hessian metric `g_H = Hess(f)` on an open domain `V ⊆ E2` where
`det(Hess(f)) ≠ 0`, packaged as a `TauCeti.Manifold.ContMDiffNondegenerateMetric`. -/
def hessianPullbackMetric (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E2)) (M := V) where
  toContMDiffSection :=
    ⟨TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (liftModelBilin (TauCeti.Manifold.hessianMetricBilin (E := E2) f)) V,
      fun x ↦ TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
        (contMDiff_modelBilinSection _ (contDiff_hessianMetricBilin f) x.1)⟩
  symm x := by
    have key : (TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (liftModelBilin (TauCeti.Manifold.hessianMetricBilin (E := E2) f)) V
        x).toBilinForm.IsSymm :=
      ⟨fun u v ↦ by
        simp only [ContinuousLinearMap.toBilinForm_apply,
          TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, liftModelBilin_apply,
          TauCeti.Manifold.hessianMetricBilin_apply]
        exact TauCeti.Manifold.hessianMetricForm_comm
          ((contMDiff_iff_contDiff.mp f.contMDiff).contDiffAt.of_le (by simp)) _ _⟩
    exact key
  nondegenerate x := by
    have hnd := nondegenerate_hessianMetricBilin_of_det_ne_zero f (hdet x)
    let e := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) x).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)
    have key : (TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (liftModelBilin (TauCeti.Manifold.hessianMetricBilin (E := E2) f)) V
        x).toBilinForm.Nondegenerate := by
      convert hnd.congr e.symm.toLinearEquiv using 1
      ext u v
      simp only [ContinuousLinearMap.toBilinForm_apply,
        TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, liftModelBilin_apply,
        LinearMap.BilinForm.congr_apply, ContinuousLinearEquiv.toLinearEquiv_symm,
        LinearEquiv.symm_symm, ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearEquiv.trans_apply, e]
    exact key

/-- Evaluation of `hessianPullbackMetric` via `TauCeti.Manifold.hessianMetricBilin`. -/
@[simp]
theorem hessianPullbackMetric_apply (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (x : V)
    (u v : TangentSpace 𝓘(ℝ, E2) x) :
    hessianPullbackMetric V f hdet x u v =
      TauCeti.Manifold.hessianMetricBilin (E := E2) f x.1
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) x u))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) x v)) :=
  TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply (I := 𝓘(ℝ, E2))
    (liftModelBilin (TauCeti.Manifold.hessianMetricBilin (E := E2) f)) V x u v

/-- Fibrewise agreement of `hessianPullbackMetric` with the intrinsic Lychagin-Rubtsov pullback
`pullbackLRBilin` for `A = B = C = 0` and `D = 1 / 2`. -/
theorem hessianPullbackMetric_apply_eq_pullbackLRBilin
    (V : Opens E2) (E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (x : V) (u v : TangentSpace 𝓘(ℝ, E2) x) :
    hessianPullbackMetric V f hdet x u v =
      pullbackLRBilin finrank_e2 (maTwoForm 0 0 0 halfCoeff E) volXY f x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) x u)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) x v) := by
  rw [hessianPullbackMetric_apply,
    (pullbackLRBilin_zeroABC_half_eq_hessianMetricBilin E f x.1).1]

/-! ### 2. First and Second Koszul Forms and Monge-Ampère Specialization -/

/-- **First Koszul form** `a_i = Γ^k_{ki}` of the Hessian structure `hessianPullbackMetric V f hdet`
defined directly from the Levi-Civita `christoffelSymbol` in the standard frame `e2Basis`. -/
def firstKoszulForm (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (i : Fin 2) (x : V) : ℝ :=
  ∑ k : Fin 2, TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, E2) e2Basis.toBasis
    (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x)
    (hessianPullbackMetric V f hdet).leviCivitaConnection k i k x

/-- Definitional unfolding of `firstKoszulForm`. -/
theorem firstKoszulForm_def (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (i : Fin 2) (x : V) :
    firstKoszulForm V f hdet i x =
      ∑ k : Fin 2, TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, E2) e2Basis.toBasis
        (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x)
        (hessianPullbackMetric V f hdet).leviCivitaConnection k i k x := by
  rfl

/-- Basepoint-independence of the Christoffel symbols on `V : Opens E2`: for any chart basepoint
`x₀ : V`, the Christoffel symbols read in `trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x₀` at `y`
agree with those read in `trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) y`. -/
theorem christoffelSymbol_opens_basepoint_indep (V : Opens E2)
    (cov : (Π x : V, TangentSpace 𝓘(ℝ, E2) x) →
      Π x : V, TangentSpace 𝓘(ℝ, E2) x →L[ℝ] TangentSpace 𝓘(ℝ, E2) x)
    (x₀ y : V) (i j k : Fin 2) :
    TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, E2) e2Basis.toBasis
        (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x₀) cov i j k y =
      TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, E2) e2Basis.toBasis
        (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) y) cov i j k y := by
  have hframe (m : Fin 2) :
      (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2) : V → Type _) x₀).localFrame
        e2Basis.toBasis m =
      (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2) : V → Type _) y).localFrame
        e2Basis.toBasis m := by
    funext z
    rw [opens_localFrame_apply, opens_localFrame_apply]
  simp only [TauCeti.Manifold.christoffelSymbol_apply, hframe, opens_localFrameCoeff_apply]

/-- **Second Koszul form** `b_{ij} = ∂_j a_i` of the Hessian structure
`hessianPullbackMetric V f hdet`, defined as the directional manifold derivative of
`firstKoszulForm V f hdet i` along the `j`-th coordinate frame vector. -/
def secondKoszulForm (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (i j : Fin 2) (x : V) : ℝ :=
  mvfderiv 𝓘(ℝ, E2) (firstKoszulForm V f hdet i) x
    ((trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x).localFrame e2Basis.toBasis j x)

/-- Definitional unfolding of `secondKoszulForm`. -/
theorem secondKoszulForm_def (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (i j : Fin 2) (x : V) :
    secondKoszulForm V f hdet i j x =
      mvfderiv 𝓘(ℝ, E2) (firstKoszulForm V f hdet i) x
        ((trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x).localFrame e2Basis.toBasis j x) := by
  rfl

private theorem contDiff_hessianMatrix2D_entry (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun y : E2 ↦ hessianMatrix2D f y i j) := by
  have hfun : (fun y : E2 ↦ hessianMatrix2D f y i j) =
      fun y : E2 ↦ TauCeti.Manifold.hessianMetricBilin (E := E2) f y (e2Basis i) (e2Basis j) :=
    funext fun y ↦ (hessianMetricBilin_e2Basis f y i j).symm
  rw [hfun]
  exact ((contDiff_hessianMetricBilin f).clm_apply contDiff_const).clm_apply contDiff_const

private theorem fderiv_hessianMatrix2D_swap_first_second (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (x : E2) (k i j : Fin 2) :
    fderiv ℝ (fun y ↦ hessianMatrix2D f y i j) x (e2Basis k) =
      fderiv ℝ (fun y ↦ hessianMatrix2D f y k j) x (e2Basis i) := by
  let φ : E2 → ℝ := fun y ↦ fderiv ℝ (f : E2 → ℝ) y (e2Basis j)
  have hφ : ContDiff ℝ ∞ φ :=
    ((contMDiff_iff_contDiff.mp f.contMDiff).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have happ (a b : Fin 2) :
      fderiv ℝ (fun y ↦ hessianMatrix2D f y a j) x (e2Basis b) =
        fderiv ℝ (fderiv ℝ φ) x (e2Basis b) (e2Basis a) := by
    have hfun : (fun y ↦ hessianMatrix2D f y a j) =
        (ContinuousLinearMap.apply ℝ ℝ (e2Basis a)) ∘ fderiv ℝ φ :=
      funext fun y ↦ hessianMatrix2D_apply f y a j
    rw [hfun]
    exact congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (e2Basis b))
      ((ContinuousLinearMap.apply ℝ ℝ (e2Basis a)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [happ i k, happ k i]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (e2Basis k) (e2Basis i)

private theorem fderiv_hessianMatrix2D_swap_second_third (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (x : E2) (k i j : Fin 2) :
    fderiv ℝ (fun y ↦ hessianMatrix2D f y i j) x (e2Basis k) =
      fderiv ℝ (fun y ↦ hessianMatrix2D f y j i) x (e2Basis k) := by
  have heq : (fun y ↦ hessianMatrix2D f y i j) = fun y ↦ hessianMatrix2D f y j i :=
    funext fun y ↦ (hessianMatrix2D_isSymm f y).apply j i
  rw [heq]

private theorem christoffelSymbol_hessianPullbackMetric_eq (V : Opens E2)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (x₀ y : V) (a b c : Fin 2) :
    TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, E2) e2Basis.toBasis
        (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x₀)
        (hessianPullbackMetric V f hdet).leviCivitaConnection a b c y =
      2⁻¹ * ∑ l : Fin 2, (hessianMatrix2D f y.1)⁻¹ c l *
        fderiv ℝ (fun z ↦ hessianMatrix2D f z a b) y.1 (e2Basis l) := by
  have hlc := (hessianPullbackMetric V f hdet).isLeviCivitaConnection_leviCivitaConnection
  rw [hlc.christoffelSymbol_eq_christoffelOfJet e2Basis.toBasis
    (opens_mem_extChartAt_source V x₀ y) (opens_extChartAt_mem_interior_range V x₀ y)]
  have hjet := chartMetric_restrictOpen_eventuallyEq
    (TauCeti.Manifold.hessianMetricBilin (E := E2) f) V (hessianPullbackMetric V f hdet)
    (hessianPullbackMetric_apply V f hdet) x₀ y.2
  rw [opens_extChartAt_apply, hjet.self_of_nhds, toMatrix₂_hessianMetricBilin,
    TauCeti.Manifold.christoffelOfJet_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hd (p q r : Fin 2) :
      fderiv ℝ (fun z ↦ (hessianPullbackMetric V f hdet).chartMetric x₀ z
        (e2Basis.toBasis q) (e2Basis.toBasis r)) y.1 (e2Basis.toBasis p) =
      fderiv ℝ (fun z ↦ hessianMatrix2D f z q r) y.1 (e2Basis p) := by
    have hev : (fun z ↦ (hessianPullbackMetric V f hdet).chartMetric x₀ z
        (e2Basis.toBasis q) (e2Basis.toBasis r)) =ᶠ[𝓝 y.1]
        fun z ↦ hessianMatrix2D f z q r :=
      hjet.mono fun z hz ↦ by
        have hval := congrFun (congrArg DFunLike.coe
          (congrFun (congrArg DFunLike.coe hz) (e2Basis.toBasis q))) (e2Basis.toBasis r)
        simpa [OrthonormalBasis.coe_toBasis] using hval.trans (hessianMetricBilin_e2Basis f z q r)
    simpa [OrthonormalBasis.coe_toBasis] using congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (e2Basis p))
      hev.fderiv_eq
  rw [hd a b l, hd b a l, hd l a b]
  have hs1 : fderiv ℝ (fun z ↦ hessianMatrix2D f z a l) y.1 (e2Basis b) =
      fderiv ℝ (fun z ↦ hessianMatrix2D f z a b) y.1 (e2Basis l) := by
    calc fderiv ℝ (fun z ↦ hessianMatrix2D f z a l) y.1 (e2Basis b)
      _ = fderiv ℝ (fun z ↦ hessianMatrix2D f z l a) y.1 (e2Basis b) :=
          fderiv_hessianMatrix2D_swap_second_third f y.1 b a l
      _ = fderiv ℝ (fun z ↦ hessianMatrix2D f z b a) y.1 (e2Basis l) :=
          fderiv_hessianMatrix2D_swap_first_second f y.1 b l a
      _ = fderiv ℝ (fun z ↦ hessianMatrix2D f z a b) y.1 (e2Basis l) :=
          fderiv_hessianMatrix2D_swap_second_third f y.1 l b a
  have hs2 : fderiv ℝ (fun z ↦ hessianMatrix2D f z b l) y.1 (e2Basis a) =
      fderiv ℝ (fun z ↦ hessianMatrix2D f z a b) y.1 (e2Basis l) :=
    (fderiv_hessianMatrix2D_swap_first_second f y.1 a b l).trans hs1
  rw [hs1, hs2]
  ring

/-- Matrix trace expression for `firstKoszulForm`: cancellation of symmetric third Fréchet
derivatives reduces `a_i = Γ^k_{ki}` to `(1 / 2) ∑_{k,l} H(x)⁻¹_{kl} ∂_i H(x)_{kl}`. -/
theorem firstKoszulForm_eq_half_trace_inv_fderiv (V : Opens E2)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (i : Fin 2) (x : V) :
    firstKoszulForm V f hdet i x =
      (1 / 2 : ℝ) * ∑ k : Fin 2, ∑ l : Fin 2,
        (hessianMatrix2D f x.1)⁻¹ k l *
          fderiv ℝ (fun y ↦ hessianMatrix2D f y k l) x.1 (e2Basis i) := by
  rw [firstKoszulForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [christoffelSymbol_hessianPullbackMetric_eq V f hdet x x k i k]
  have one_div : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
  rw [one_div]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hs1 := fderiv_hessianMatrix2D_swap_first_second f x.1 l k i
  have hs2 := fderiv_hessianMatrix2D_swap_second_third f x.1 k l i
  have hs3 := fderiv_hessianMatrix2D_swap_first_second f x.1 k i l
  rw [hs1, hs2, hs3]

private theorem det_hessianMatrix2D_eq_entries (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (y : E2) :
    (hessianMatrix2D f y).det =
      hessianMatrix2D f y 0 0 * hessianMatrix2D f y 1 1 -
        hessianMatrix2D f y 0 1 * hessianMatrix2D f y 0 1 := by
  rw [det_hessianMatrix2D, sq, partialXX_def, partialXY_def, partialYY_def,
    ← hessianMatrix2D_apply f y 0 0, ← hessianMatrix2D_apply f y 1 0,
    ← hessianMatrix2D_apply f y 1 1, (hessianMatrix2D_isSymm f y).apply 0 1]

private theorem contDiff_det_hessianMatrix2D (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) :
    ContDiff ℝ ∞ (fun y : E2 ↦ (hessianMatrix2D f y).det) := by
  have hfun : (fun y : E2 ↦ (hessianMatrix2D f y).det) =
      fun y ↦ hessianMatrix2D f y 0 0 * hessianMatrix2D f y 1 1 -
        hessianMatrix2D f y 0 1 * hessianMatrix2D f y 0 1 :=
    funext (det_hessianMatrix2D_eq_entries f)
  rw [hfun]
  exact ((contDiff_hessianMatrix2D_entry f 0 0).mul
    (contDiff_hessianMatrix2D_entry f 1 1)).sub
      ((contDiff_hessianMatrix2D_entry f 0 1).mul (contDiff_hessianMatrix2D_entry f 0 1))

private theorem sum_inv_mul_fderiv_hessianMatrix2D_eq_fderiv_det_div
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) {x : E2} (hdet : (hessianMatrix2D f x).det ≠ 0) (i : Fin 2) :
    (∑ k : Fin 2, ∑ l : Fin 2,
        (hessianMatrix2D f x)⁻¹ k l *
          fderiv ℝ (fun y ↦ hessianMatrix2D f y k l) x (e2Basis i)) =
      fderiv ℝ (fun y ↦ (hessianMatrix2D f y).det) x (e2Basis i) /
        (hessianMatrix2D f x).det := by
  have hd00 := (contDiff_hessianMatrix2D_entry f 0 0).differentiable (by simp) x |>.hasFDerivAt
  have hd01 := (contDiff_hessianMatrix2D_entry f 0 1).differentiable (by simp) x |>.hasFDerivAt
  have hd11 := (contDiff_hessianMatrix2D_entry f 1 1).differentiable (by simp) x |>.hasFDerivAt
  have hdet_eq : (fun y : E2 ↦ (hessianMatrix2D f y).det) =
      ((fun y ↦ hessianMatrix2D f y 0 0) * (fun y ↦ hessianMatrix2D f y 1 1) -
        (fun y ↦ hessianMatrix2D f y 0 1) * (fun y ↦ hessianMatrix2D f y 0 1)) :=
    funext (det_hessianMatrix2D_eq_entries f)
  have hdet_fd : fderiv ℝ (fun y ↦ (hessianMatrix2D f y).det) x (e2Basis i) =
      hessianMatrix2D f x 0 0 * fderiv ℝ (fun y ↦ hessianMatrix2D f y 1 1) x (e2Basis i) +
      fderiv ℝ (fun y ↦ hessianMatrix2D f y 0 0) x (e2Basis i) * hessianMatrix2D f x 1 1 -
      (hessianMatrix2D f x 0 1 * fderiv ℝ (fun y ↦ hessianMatrix2D f y 0 1) x (e2Basis i) +
       fderiv ℝ (fun y ↦ hessianMatrix2D f y 0 1) x (e2Basis i) * hessianMatrix2D f x 0 1) := by
    rw [hdet_eq, ((hd00.mul hd11).sub (hd01.mul hd01)).fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hs10 : hessianMatrix2D f x 1 0 = hessianMatrix2D f x 0 1 :=
    (hessianMatrix2D_isSymm f x).apply 0 1
  have hds10 : fderiv ℝ (fun y ↦ hessianMatrix2D f y 1 0) x (e2Basis i) =
      fderiv ℝ (fun y ↦ hessianMatrix2D f y 0 1) x (e2Basis i) :=
    fderiv_hessianMatrix2D_swap_second_third f x i 1 0
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.inv_def, Matrix.adjugate_fin_two,
    Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, hs10, hds10, hdet_fd]
  field_simp [hdet]
  ring

/-- Jacobi logarithmic-derivative identity for `firstKoszulForm`:
`a_i(x) = (1 / 2) * (∂_i det(Hess(f))(x)) / det(Hess(f))(x)`. -/
theorem firstKoszulForm_eq_half_fderiv_det_div (V : Opens E2)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (i : Fin 2) (x : V) :
    firstKoszulForm V f hdet i x =
      (1 / 2 : ℝ) * (fderiv ℝ (fun y ↦ (hessianMatrix2D f y).det) x.1 (e2Basis i)) /
        (hessianMatrix2D f x.1).det := by
  rw [firstKoszulForm_eq_half_trace_inv_fderiv,
    sum_inv_mul_fderiv_hessianMatrix2D_eq_fderiv_det_div f (hdet x) i, mul_div_assoc]

/-- Logarithmic-determinant formula for `firstKoszulForm` valid for both positive and negative
determinant branches: `a_i(x) = (1 / 2) ∂_i (log |det Hess(f)|)(x)`. -/
theorem firstKoszulForm_eq_half_fderiv_log_abs_det (V : Opens E2)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (i : Fin 2) (x : V) :
    firstKoszulForm V f hdet i x =
      (1 / 2 : ℝ) *
        fderiv ℝ (fun y ↦ Real.log |(hessianMatrix2D f y).det|) x.1 (e2Basis i) := by
  rw [firstKoszulForm_eq_half_fderiv_det_div]
  have hlog : (fun y : E2 ↦ Real.log |(hessianMatrix2D f y).det|) =
      fun y ↦ Real.log ((hessianMatrix2D f y).det) :=
    funext fun y ↦ Real.log_abs _
  have hfd := (((contDiff_det_hessianMatrix2D f).differentiable (by simp) x.1).hasFDerivAt.log
    (hdet x)).fderiv
  rw [hlog, hfd, smul_apply, smul_eq_mul]
  ring

/-- Positive-determinant specialization of `firstKoszulForm`: when `0 < det(Hess(f)(x))`,
`a_i(x) = (1 / 2) ∂_i (log det Hess(f))(x)`. -/
theorem firstKoszulForm_eq_half_fderiv_log_det_of_pos (V : Opens E2)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (i : Fin 2) {x : V} (hpos : 0 < (hessianMatrix2D f x.1).det) :
    firstKoszulForm V f hdet i x =
      (1 / 2 : ℝ) *
        fderiv ℝ (fun y ↦ Real.log ((hessianMatrix2D f y).det)) x.1 (e2Basis i) := by
  have hev : (fun y : E2 ↦ Real.log |(hessianMatrix2D f y).det|) =ᶠ[𝓝 x.1]
      fun y ↦ Real.log ((hessianMatrix2D f y).det) := by
    have hcont : ContinuousAt (fun y : E2 ↦ (hessianMatrix2D f y).det) x.1 :=
      (contDiff_det_hessianMatrix2D f).continuous.continuousAt
    filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with y hy
    rw [abs_of_pos hy]
  rw [firstKoszulForm_eq_half_fderiv_log_abs_det, hev.fderiv_eq]

private theorem contDiffAt_fderiv_log_abs_det (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    {w : E2} (hdet : (hessianMatrix2D f w).det ≠ 0) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ (fun y ↦ Real.log |(hessianMatrix2D f y).det|) z (e2Basis i))
      w := by
  have hlog_eq : (fun y : E2 ↦ Real.log |(hessianMatrix2D f y).det|) =
      Real.log ∘ fun y ↦ (hessianMatrix2D f y).det :=
    funext fun y ↦ Real.log_abs _
  rw [hlog_eq]
  have hcd : ContDiffAt ℝ ∞ (Real.log ∘ fun y ↦ (hessianMatrix2D f y).det) w :=
    ((Real.contDiffAt_log (n := ∞)).mpr hdet).comp w
      (contDiff_det_hessianMatrix2D f).contDiffAt
  exact (hcd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- Logarithmic-determinant Hessian formula for `secondKoszulForm`:
`b_{ij}(x) = (1 / 2) ∂_j ∂_i (log |det Hess(f)|)(x)`. -/
theorem secondKoszulForm_eq_half_fderiv_log_abs_det (V : Opens E2)
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (i j : Fin 2) (x : V) :
    secondKoszulForm V f hdet i j x =
      (1 / 2 : ℝ) *
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ Real.log |(hessianMatrix2D f y).det|) z (e2Basis i))
          x.1 (e2Basis j) := by
  rw [secondKoszulForm_def, opens_localFrame_apply]
  have hfun : firstKoszulForm V f hdet i =
      fun y : V ↦ (1 / 2 : ℝ) *
        fderiv ℝ (fun w ↦ Real.log |(hessianMatrix2D f w).det|) y.1 (e2Basis i) :=
    funext fun y ↦ firstKoszulForm_eq_half_fderiv_log_abs_det V f hdet i y
  have hd : DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (fun w ↦ Real.log |(hessianMatrix2D f w).det|) z (e2Basis i)) x.1 :=
    (contDiffAt_fderiv_log_abs_det f (hdet x) i).differentiableAt (by simp)
  rw [hfun, OrthonormalBasis.coe_toBasis,
    mvfderiv_comp_subtype_val V x (hd.const_mul (1 / 2 : ℝ)) (e2Basis j),
    (hd.hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv]
  simp

/-- Symmetry of the second Koszul form: `b_{ij}(x) = b_{ji}(x)`. -/
theorem secondKoszulForm_symm (V : Opens E2) (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0) (i j : Fin 2) (x : V) :
    secondKoszulForm V f hdet i j x = secondKoszulForm V f hdet j i x := by
  rw [secondKoszulForm_eq_half_fderiv_log_abs_det, secondKoszulForm_eq_half_fderiv_log_abs_det]
  congr 1
  let L : E2 → ℝ := fun y ↦ Real.log |(hessianMatrix2D f y).det|
  have hL_eq : L = Real.log ∘ fun y ↦ (hessianMatrix2D f y).det :=
    funext fun y ↦ Real.log_abs _
  have hL_cd : ContDiffAt ℝ ∞ L x.1 := by
    rw [hL_eq]
    exact ((Real.contDiffAt_log (n := ∞)).mpr (hdet x)).comp x.1
      (contDiff_det_hessianMatrix2D f).contDiffAt
  have hd : DifferentiableAt ℝ (fderiv ℝ L) x.1 :=
    (hL_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have happ (a b : Fin 2) :
      fderiv ℝ (fun z ↦ fderiv ℝ L z (e2Basis a)) x.1 (e2Basis b) =
        fderiv ℝ (fderiv ℝ L) x.1 (e2Basis b) (e2Basis a) :=
    congrArg (fun M : E2 →L[ℝ] ℝ ↦ M (e2Basis b))
      ((ContinuousLinearMap.apply ℝ ℝ (e2Basis a)).hasFDerivAt.comp x.1 hd.hasFDerivAt).fderiv
  rw [happ i j, happ j i]
  exact (hL_cd.isSymmSndFDerivAt (by simp)).eq (e2Basis j) (e2Basis i)

/-- Under the Monge-Ampère equation `(df)^* α = 0` with `A = B = C = 0` and `D = 1 / 2`,
the Hessian determinant satisfies `det(Hess(f)(x)) = -2 * E(df(x))` (reflecting the factor `1 / 2`
in `(1 / 2) det(Hess(f)) + E = 0`). -/
theorem det_hessianMatrix2D_eq_neg_two_mul_E
    {E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq (maTwoForm 0 0 0 halfCoeff E) f) (x : E2) :
    (hessianMatrix2D f x).det = -2 * E (dfSection f x) := by
  have h := (satisfiesMongeAmpereEq_zeroABC_iff halfCoeff E f).mp hMA x
  simp only [halfCoeff_apply] at h
  linarith

/-- Quadratic potential `f(x, y) = (1 / 2)(x² + y²)` used as a genuine-carrier witness for the
factor `-2` in `det(Hess(f)) = -2 E`. -/
def erratum3QuadPotential : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯ :=
  ⟨fun x ↦ (1 / 2 : ℝ) * (coordXBase x ^ 2 + coordYBase x ^ 2),
    contMDiff_iff_contDiff.mpr <| contDiff_const.mul <|
      (coordXBase.contDiff.pow 2).add (coordYBase.contDiff.pow 2)⟩

/-- Evaluation of `erratum3QuadPotential`. -/
@[simp]
theorem erratum3QuadPotential_apply (x : E2) :
    erratum3QuadPotential x = (1 / 2 : ℝ) * (coordXBase x ^ 2 + coordYBase x ^ 2) := by rfl

/-- Constant coefficient `E = -1 / 2` paired with `erratum3QuadPotential`. -/
def erratum3CoeffE : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ :=
  ContMDiffMap.const (-1 / 2 : ℝ)

/-- Evaluation of `erratum3CoeffE`. -/
@[simp]
theorem erratum3CoeffE_apply (z : CotangentE2) : erratum3CoeffE z = -1 / 2 := by rfl

/-- Genuine-carrier counterexample showing that for `A = B = C = 0`, `D = 1 / 2`, `E = -1 / 2`,
and `f(x, y) = (1 / 2)(x² + y²)`, the Monge-Ampère equation `(df)^* α = 0` holds globally while
`det(Hess(f)(0)) = 1 = -2 * E(df(0)) ≠ -E(df(0)) = 1 / 2`. -/
theorem erratum3_det_hessianMatrix2D_ne_neg_E :
    SatisfiesMongeAmpereEq (maTwoForm 0 0 0 halfCoeff erratum3CoeffE) erratum3QuadPotential ∧
      (hessianMatrix2D erratum3QuadPotential 0).det = 1 ∧
      (hessianMatrix2D erratum3QuadPotential 0).det =
        -2 * erratum3CoeffE (dfSection erratum3QuadPotential 0) ∧
      (hessianMatrix2D erratum3QuadPotential 0).det ≠
        -erratum3CoeffE (dfSection erratum3QuadPotential 0) := by
  have hhas : ∀ y : E2, HasFDerivAt (erratum3QuadPotential : E2 → ℝ)
      ((1 / 2 : ℝ) • ((2 * coordXBase y) • coordXBase + (2 * coordYBase y) • coordYBase)) y := by
    intro y
    change HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * (coordXBase w ^ 2 + coordYBase w ^ 2)) _ y
    simpa [pow_one] using (((coordXBase.hasFDerivAt.pow 2).add
      (coordYBase.hasFDerivAt.pow 2)).const_mul (1 / 2 : ℝ))
  have hfx : ∀ y : E2, fderiv ℝ (erratum3QuadPotential : E2 → ℝ) y (e2Basis 0) = coordXBase y := by
    intro y
    rw [(hhas y).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, coordXBase_apply, coordYBase_apply,
      e2Basis_zero_ofLp, ↓reduceIte]
    norm_num
    ring
  have hfy : ∀ y : E2, fderiv ℝ (erratum3QuadPotential : E2 → ℝ) y (e2Basis 1) = coordYBase y := by
    intro y
    rw [(hhas y).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, coordXBase_apply, coordYBase_apply,
      e2Basis_one_ofLp, ↓reduceIte]
    norm_num
    ring
  have hdet_all : ∀ x : E2, (hessianMatrix2D erratum3QuadPotential x).det = 1 := by
    intro x
    rw [det_hessianMatrix2D, partialXX_def, partialXY_def, partialYY_def,
      show (fun y ↦ fderiv ℝ (erratum3QuadPotential : E2 → ℝ) y (e2Basis 0)) = coordXBase from
        funext hfx,
      show (fun y ↦ fderiv ℝ (erratum3QuadPotential : E2 → ℝ) y (e2Basis 1)) = coordYBase from
        funext hfy,
      coordXBase.fderiv, coordYBase.fderiv]
    simp only [coordXBase_apply, coordYBase_apply, e2Basis_zero_ofLp, e2Basis_one_ofLp,
      ↓reduceIte]
    norm_num
  have hMA : SatisfiesMongeAmpereEq (maTwoForm 0 0 0 halfCoeff erratum3CoeffE)
      erratum3QuadPotential := by
    rw [satisfiesMongeAmpereEq_zeroABC_iff]
    intro x
    rw [hdet_all x, halfCoeff_apply, erratum3CoeffE_apply]
    norm_num
  refine ⟨hMA, hdet_all 0, ?_, ?_⟩ <;> rw [hdet_all 0, erratum3CoeffE_apply] <;> norm_num

private theorem fderiv_log_abs_det_eq_fderiv_log_abs_E_on
    {V : Opens E2} {E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (hMA : SatisfiesMongeAmpereEq (maTwoForm 0 0 0 halfCoeff E) f)
    (i : Fin 2) {w : E2} (hw : w ∈ (V : Set E2)) :
    fderiv ℝ (fun y ↦ Real.log |(hessianMatrix2D f y).det|) w (e2Basis i) =
      fderiv ℝ (fun y ↦ Real.log |E (dfSection f y)|) w (e2Basis i) := by
  have hev : (fun y : E2 ↦ Real.log |(hessianMatrix2D f y).det|) =ᶠ[𝓝 w]
      fun y ↦ Real.log 2 + Real.log |E (dfSection f y)| := by
    filter_upwards [V.isOpen.mem_nhds hw] with y hy
    have hdet_y := hdet ⟨y, hy⟩
    have hrel := det_hessianMatrix2D_eq_neg_two_mul_E hMA y
    have hEy : E (dfSection f y) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hrel; exact hdet_y hrel
    rw [hrel, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
      Real.log_mul (by norm_num) (abs_ne_zero.mpr hEy)]
  rw [hev.fderiv_eq]
  have hEdiff : DifferentiableAt ℝ (fun y ↦ Real.log |E (dfSection f y)|) w := by
    have hcomp : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun y ↦ E (dfSection f y)) :=
      E.contMDiff.comp (contMDiff_dfSection f)
    have hcd : ContDiff ℝ ∞ (fun y ↦ E (dfSection f y)) := contMDiff_iff_contDiff.mp hcomp
    have hrel := det_hessianMatrix2D_eq_neg_two_mul_E hMA w
    have hEw : E (dfSection f w) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hrel; exact hdet ⟨w, hw⟩ hrel
    have hlog_eq : (fun y ↦ Real.log |E (dfSection f y)|) =
        fun y ↦ Real.log (E (dfSection f y)) :=
      funext fun y ↦ Real.log_abs _
    rw [hlog_eq]
    exact ((hcd.differentiable (by simp) w).hasFDerivAt.log hEw).differentiableAt
  rw [((hEdiff.hasFDerivAt.const_add (Real.log 2))).fderiv]

/-- Under the Monge-Ampère equation `(df)^* α = 0` (`A = B = C = 0`, `D = 1 / 2`), the first
Koszul form simplifies to `a_i(x) = (1 / 2) ∂_i (log |E ∘ df|)(x)` because the constant `log 2`
from `det(Hess(f)) = -2 E` has zero derivative. -/
theorem firstKoszulForm_eq_half_fderiv_log_abs_E (V : Opens E2)
    {E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (hMA : SatisfiesMongeAmpereEq (maTwoForm 0 0 0 halfCoeff E) f) (i : Fin 2) (x : V) :
    firstKoszulForm V f hdet i x =
      (1 / 2 : ℝ) * fderiv ℝ (fun y ↦ Real.log |E (dfSection f y)|) x.1 (e2Basis i) := by
  rw [firstKoszulForm_eq_half_fderiv_log_abs_det,
    fderiv_log_abs_det_eq_fderiv_log_abs_E_on hdet hMA i x.2]

/-- Under the Monge-Ampère equation `(df)^* α = 0` (`A = B = C = 0`, `D = 1 / 2`), the second
Koszul form simplifies to `b_{ij}(x) = (1 / 2) ∂_j ∂_i (log |E ∘ df|)(x)`. -/
theorem secondKoszulForm_eq_half_fderiv_log_abs_E (V : Opens E2)
    {E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    (f : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (hdet : ∀ x : V, (hessianMatrix2D f x.1).det ≠ 0)
    (hMA : SatisfiesMongeAmpereEq (maTwoForm 0 0 0 halfCoeff E) f) (i j : Fin 2) (x : V) :
    secondKoszulForm V f hdet i j x =
      (1 / 2 : ℝ) *
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ Real.log |E (dfSection f y)|) z (e2Basis i))
          x.1 (e2Basis j) := by
  rw [secondKoszulForm_eq_half_fderiv_log_abs_det]
  congr 1
  have hev : (fun z ↦ fderiv ℝ (fun y ↦ Real.log |(hessianMatrix2D f y).det|) z (e2Basis i)) =ᶠ[
      𝓝 x.1] fun z ↦ fderiv ℝ (fun y ↦ Real.log |E (dfSection f y)|) z (e2Basis i) := by
    filter_upwards [V.isOpen.mem_nhds x.2] with z hz
    exact fderiv_log_abs_det_eq_fderiv_log_abs_E_on hdet hMA i hz
  exact congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (e2Basis j)) hev.fderiv_eq

end

end Papers.arxiv_2305_03579
