module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Tan, Ming Xu, "Cyclic Finser metrics on
   homogeneous spaces", arXiv:2304.01034, https://arxiv.org/abs/2304.01034. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01034.FlatRegularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Berwald Curvature, Landsberg Tensor, and Flatness Rigidity on Finsler Lie Algebras

Formalization of the Berwald curvature tensor, Berwald Riemann curvature tensor, Landsberg tensor,
covariant derivative of the Cartan tensor, and the differential identities along parallel flows used
in the flatness rigidity step (Section 3, Claim I) of Ju Tan and Ming Xu, "Cyclic Finser metrics on
homogeneous spaces" (`arXiv:2304.01034`), verified under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2304_01034.berwaldCurvLie`: the Lie-algebra Berwald curvature tensor
  $B_y = D_y \Gamma_y$ as a continuous trilinear map $\mathfrak{g}^3 \to \mathfrak{g}$.
* `Papers.arxiv_2304_01034.berwaldRiemCurvLie`: the Berwald Riemann curvature $R^B_y(p, q, r)$.
* `Papers.arxiv_2304_01034.landsbergLie`: the Lie-algebra Landsberg tensor $L_y(l, u, v)$.
* `Papers.arxiv_2304_01034.covDerivCartanLie`: the horizontal covariant derivative
  $C_{y;l}(u, v, w)$ of the Cartan tensor.

## Main results

* `Papers.arxiv_2304_01034.contDiffOn_berwaldCurvLie`,
  `Papers.arxiv_2304_01034.berwaldCurvLie_symm_12`,
  `Papers.arxiv_2304_01034.berwaldCurvLie_symm_23`,
  `Papers.arxiv_2304_01034.berwaldCurvLie_symm_13`,
  `Papers.arxiv_2304_01034.berwaldCurvLie_apply_self_1`,
  `Papers.arxiv_2304_01034.berwaldCurvLie_apply_self_2`,
  `Papers.arxiv_2304_01034.berwaldCurvLie_apply_self_3`: smoothness, total symmetry, and radial
  vanishing of `berwaldCurvLie` on $\mathfrak{g} \setminus \{0\}$.
* `Papers.arxiv_2304_01034.berwaldRiemCurvLie_apply_self`,
  `Papers.arxiv_2304_01034.three_smul_berwaldRiemCurvLie_apply_self`,
  `Papers.arxiv_2304_01034.fderiv_berwaldRiemCurvLie_apply_self`,
  `Papers.arxiv_2304_01034.berwaldRiemCurvLie_eq_zero_of_flat`: flatness of `riemannCurvature`
  forces `berwaldRiemCurvLie` to vanish identically off the origin.
* `Papers.arxiv_2304_01034.two_mul_landsbergLie_eq`,
  `Papers.arxiv_2304_01034.hasDerivAt_cartanTensor_along`,
  `Papers.arxiv_2304_01034.hasDerivAt_landsbergLie_eq_zero_of_flat`,
  `Papers.arxiv_2304_01034.berwaldCurvLie_eq_zero_of_landsberg_of_covDerivCartanLie`: Landsberg
  identities, constancy of `landsbergLie` along parallel flows in flat Finsler Lie algebras, and
  vanishing of `berwaldCurvLie` when `landsbergLie` and `covDerivCartanLie` vanish.

## Source correspondence

* Section 3 (`arXiv:2304.01034`, lines 542–551): Berwald and Landsberg curvature machinery
  supporting the flatness theorem (`\label{main-thm-2}`, Claim I).
-/

namespace Papers.arxiv_2304_01034

public section

open Filter Set Topology
open scoped ContDiff

/-! ### 1. Differential Calculus Helpers on Normed Lie Algebras -/

section Helpers

private noncomputable def lieBracketCLM (𝔤 : Type*) [PaperLib.NormedLieRing 𝔤]
    [PaperLib.NormedLieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap
        { toFun := fun y ↦ ⁅x, y⁆
          map_add' := fun _ _ ↦ lie_add _ _ _
          map_smul' := fun _ _ ↦ by simp [lie_smul] }
      map_add' := fun _ _ ↦ by ext y; simp [add_lie]
      map_smul' := fun _ _ ↦ by ext y; simp [smul_lie] }

private lemma lieBracketCLM_apply {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤]
    [PaperLib.NormedLieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (x y : 𝔤) :
    lieBracketCLM 𝔤 x y = ⁅x, y⁆ := rfl

private lemma differentiableAt_clm_apply_const {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {B : E → F →L[ℝ] G} {y : E} (hB : DifferentiableAt ℝ B y) (u : F) :
    DifferentiableAt ℝ (fun z ↦ B z u) y :=
  ((ContinuousLinearMap.apply ℝ G u).hasFDerivAt.comp y hB.hasFDerivAt).differentiableAt

private lemma differentiableAt_clm_apply2_const {E F₁ F₂ G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E → F₁ →L[ℝ] F₂ →L[ℝ] G} {y : E} (hB : DifferentiableAt ℝ B y) (u : F₁) (v : F₂) :
    DifferentiableAt ℝ (fun z ↦ B z u v) y :=
  differentiableAt_clm_apply_const (differentiableAt_clm_apply_const hB u) v

private lemma differentiableAt_clm_apply_eval {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {B : E → F →L[ℝ] G} {u : E → F} {y : E}
    (hB : DifferentiableAt ℝ B y) (hu : DifferentiableAt ℝ u y) :
    DifferentiableAt ℝ (fun z ↦ B z (u z)) y :=
  (hB.hasFDerivAt.clm_apply hu.hasFDerivAt).differentiableAt

private lemma differentiableAt_clm_apply2_eval {E F₁ F₂ G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E → F₁ →L[ℝ] F₂ →L[ℝ] G} {u : E → F₁} {v : E → F₂} {y : E}
    (hB : DifferentiableAt ℝ B y) (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    DifferentiableAt ℝ (fun z ↦ B z (u z) (v z)) y :=
  ((hB.hasFDerivAt.clm_apply hu.hasFDerivAt).clm_apply hv.hasFDerivAt).differentiableAt

private lemma fderiv_clm_apply_const {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E → F →L[ℝ] G} {y : E} (hB : DifferentiableAt ℝ B y) (u : F) (w : E) :
    fderiv ℝ (fun z ↦ B z u) y w = fderiv ℝ B y w u :=
  DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ G u).hasFDerivAt.comp y hB.hasFDerivAt).fderiv w

private lemma fderiv_clm_apply2_const {E F₁ F₂ G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E → F₁ →L[ℝ] F₂ →L[ℝ] G} {y : E} (hB : DifferentiableAt ℝ B y)
    (u : F₁) (v : F₂) (w : E) :
    fderiv ℝ (fun z ↦ B z u v) y w = fderiv ℝ B y w u v :=
  DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ G v).comp
    (ContinuousLinearMap.apply ℝ (F₂ →L[ℝ] G) u)).hasFDerivAt.comp y hB.hasFDerivAt).fderiv w

private lemma fderiv_clm_apply3_const {E F₁ F₂ F₃ G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {T : E → F₁ →L[ℝ] F₂ →L[ℝ] F₃ →L[ℝ] G} {y : E}
    (hT : DifferentiableAt ℝ T y) (u : F₁) (v : F₂) (l : F₃) (w : E) :
    fderiv ℝ (fun z ↦ T z u v l) y w = fderiv ℝ T y w u v l :=
  DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ G l).comp
    ((ContinuousLinearMap.apply ℝ (F₃ →L[ℝ] G) v).comp
      (ContinuousLinearMap.apply ℝ (F₂ →L[ℝ] F₃ →L[ℝ] G) u))).hasFDerivAt.comp y
    hT.hasFDerivAt).fderiv w

private lemma fderiv_clm_apply_eval {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E → F →L[ℝ] G} {u : E → F} {y : E} (hB : DifferentiableAt ℝ B y)
    (hu : DifferentiableAt ℝ u y) (w : E) :
    fderiv ℝ (fun z ↦ B z (u z)) y w = fderiv ℝ B y w (u y) + B y (fderiv ℝ u y w) := by
  have hval := DFunLike.congr_fun (hB.hasFDerivAt.clm_apply hu.hasFDerivAt).fderiv w
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_comm] using hval

private lemma fderiv_clm_apply2_eval {E F₁ F₂ G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E → F₁ →L[ℝ] F₂ →L[ℝ] G} {u : E → F₁} {v : E → F₂} {y : E}
    (hB : DifferentiableAt ℝ B y) (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y)
    (w : E) :
    fderiv ℝ (fun z ↦ B z (u z) (v z)) y w =
      fderiv ℝ B y w (u y) (v y) + B y (fderiv ℝ u y w) (v y) + B y (u y) (fderiv ℝ v y w) := by
  have hfd := ((hB.hasFDerivAt.clm_apply hu.hasFDerivAt).clm_apply hv.hasFDerivAt).fderiv
  have hval := DFunLike.congr_fun hfd w
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at hval
  rw [hval]
  abel

private lemma hasDerivAt_comp_clm_apply1 {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E → F →L[ℝ] G} {y₀ : ℝ → E} {u₀ : ℝ → F} {t : ℝ} {y' : E} {u' : F}
    (hB : DifferentiableAt ℝ B (y₀ t)) (hy : HasDerivAt y₀ y' t) (hu : HasDerivAt u₀ u' t) :
    HasDerivAt (fun s ↦ B (y₀ s) (u₀ s)) (fderiv ℝ B (y₀ t) y' (u₀ t) + B (y₀ t) u') t :=
  (hB.hasFDerivAt.comp_hasDerivAt t hy).clm_apply hu

private lemma hasDerivAt_comp_clm_apply2 {E F₁ F₂ G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E → F₁ →L[ℝ] F₂ →L[ℝ] G} {y₀ : ℝ → E} {u₀ : ℝ → F₁} {v₀ : ℝ → F₂} {t : ℝ}
    {y' : E} {u' : F₁} {v' : F₂} (hB : DifferentiableAt ℝ B (y₀ t)) (hy : HasDerivAt y₀ y' t)
    (hu : HasDerivAt u₀ u' t) (hv : HasDerivAt v₀ v' t) :
    HasDerivAt (fun s ↦ B (y₀ s) (u₀ s) (v₀ s))
      (fderiv ℝ B (y₀ t) y' (u₀ t) (v₀ t) + B (y₀ t) u' (v₀ t) + B (y₀ t) (u₀ t) v') t := by
  simpa only [add_apply, Function.comp_apply] using
    ((hB.hasFDerivAt.comp_hasDerivAt t hy).clm_apply hu).clm_apply hv

private lemma hasDerivAt_comp_clm_apply3 {E F₁ F₂ F₃ G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {T : E → F₁ →L[ℝ] F₂ →L[ℝ] F₃ →L[ℝ] G} {y₀ : ℝ → E}
    {u₀ : ℝ → F₁} {v₀ : ℝ → F₂} {l₀ : ℝ → F₃} {t : ℝ} {y' : E} {u' : F₁} {v' : F₂} {l' : F₃}
    (hT : DifferentiableAt ℝ T (y₀ t)) (hy : HasDerivAt y₀ y' t) (hu : HasDerivAt u₀ u' t)
    (hv : HasDerivAt v₀ v' t) (hl : HasDerivAt l₀ l' t) :
    HasDerivAt (fun s ↦ T (y₀ s) (u₀ s) (v₀ s) (l₀ s))
      (fderiv ℝ T (y₀ t) y' (u₀ t) (v₀ t) (l₀ t) + T (y₀ t) u' (v₀ t) (l₀ t) +
        T (y₀ t) (u₀ t) v' (l₀ t) + T (y₀ t) (u₀ t) (v₀ t) l') t := by
  simpa only [add_apply, Function.comp_apply] using
    (((hT.hasFDerivAt.comp_hasDerivAt t hy).clm_apply hu).clm_apply hv).clm_apply hl

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

omit [FiniteDimensional ℝ 𝔤] in
private lemma contDiffOn_cartanTensor {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (FinslerGeometry.cartanTensor F) ({(0 : 𝔤)}ᶜ : Set 𝔤) := by
  have heq : FinslerGeometry.cartanTensor F =
      fun y ↦ (1 / 2 : ℝ) • fderiv ℝ (FinslerGeometry.fundamentalTensor F) y :=
    funext (FinslerGeometry.cartanTensor_def F)
  rw [heq]
  exact (hF.contDiffOn_fundamentalTensor.fderiv_of_isOpen isOpen_compl_singleton (m := ∞)
    (by simp)).const_smul (1 / 2 : ℝ)

omit [FiniteDimensional ℝ 𝔤] in
private lemma differentiableAt_fundamentalTensor {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy : y ≠ 0) :
    DifferentiableAt ℝ (FinslerGeometry.fundamentalTensor F) y :=
  (hF.contDiffOn_fundamentalTensor.contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)

omit [FiniteDimensional ℝ 𝔤] in
private lemma differentiableAt_cartanTensor {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy : y ≠ 0) :
    DifferentiableAt ℝ (FinslerGeometry.cartanTensor F) y :=
  ((contDiffOn_cartanTensor hF).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)

private lemma differentiableAt_connectionCLM {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy : y ≠ 0) :
    DifferentiableAt ℝ (connectionCLM F) y :=
  ((contDiffOn_connectionCLM hF).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)

private lemma differentiableAt_sprayVector {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy : y ≠ 0) :
    DifferentiableAt ℝ (fun z : 𝔤 ↦
      (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F z : 𝔤))
      y :=
  ((contDiffOn_sprayVector hF).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)

private lemma differentiableAt_berwaldConnLie {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy : y ≠ 0) :
    DifferentiableAt ℝ (berwaldConnLie F) y :=
  ((contDiffOn_berwaldConnLie hF).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)

omit [FiniteDimensional ℝ 𝔤] in
private lemma fderiv_fundamentalTensor_apply {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy : y ≠ 0) (w u v : 𝔤) :
    fderiv ℝ (FinslerGeometry.fundamentalTensor F) y w u v =
      2 * FinslerGeometry.cartanTensor F y u v w := by
  have hc := FinslerGeometry.cartanTensor_apply F y w u v
  rw [hF.cartanTensor_symm_12 hy, hF.cartanTensor_symm_23 hy] at hc
  linarith

omit [FiniteDimensional ℝ 𝔤] in
private lemma fderiv_cartanTensor_symm_14 {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy : y ≠ 0) (a b c d : 𝔤) :
    fderiv ℝ (FinslerGeometry.cartanTensor F) y a b c d =
      fderiv ℝ (FinslerGeometry.cartanTensor F) y d b c a := by
  have hy_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy
  have hg_cd : ContDiffAt ℝ 2 (FinslerGeometry.fundamentalTensor F) y :=
    (hF.contDiffOn_fundamentalTensor.contDiffAt hy_nhds).of_le (by simp)
  have hg_diff : DifferentiableAt ℝ (fderiv ℝ (FinslerGeometry.fundamentalTensor F)) y :=
    (hg_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hC_diff := differentiableAt_cartanTensor hF hy
  have h12 (x y₁ y₂ y₃ : 𝔤) :
      fderiv ℝ (FinslerGeometry.cartanTensor F) y x y₁ y₂ y₃ =
        fderiv ℝ (FinslerGeometry.cartanTensor F) y y₁ x y₂ y₃ := by
    have heq : FinslerGeometry.cartanTensor F =
        (1 / 2 : ℝ) • fderiv ℝ (FinslerGeometry.fundamentalTensor F) :=
      funext (FinslerGeometry.cartanTensor_def F)
    have hfd : fderiv ℝ (FinslerGeometry.cartanTensor F) y =
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (FinslerGeometry.fundamentalTensor F)) y := by
      rw [heq, fderiv_const_smul hg_diff]
    rw [hfd]
    simp only [smul_apply]
    rw [(hg_cd.isSymmSndFDerivAt (by simp)).eq x y₁]
  have h24 (x y₁ y₂ y₃ : 𝔤) :
      fderiv ℝ (FinslerGeometry.cartanTensor F) y x y₁ y₂ y₃ =
        fderiv ℝ (FinslerGeometry.cartanTensor F) y x y₃ y₂ y₁ := by
    have hev : (fun z ↦ FinslerGeometry.cartanTensor F z y₁ y₂ y₃) =ᶠ[𝓝 y]
        fun z ↦ FinslerGeometry.cartanTensor F z y₃ y₂ y₁ := by
      filter_upwards [hy_nhds] with z hz
      exact hF.cartanTensor_symm_13 hz y₁ y₂ y₃
    rw [← fderiv_clm_apply3_const hC_diff y₁ y₂ y₃ x,
      ← fderiv_clm_apply3_const hC_diff y₃ y₂ y₁ x, hev.fderiv_eq]
  rw [h12 a b c d, h24 b a c d, h12 b d c a]

private lemma fderiv_connectionCLM_eq_berwaldConnLie_swap {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy : y ≠ 0) (l u : 𝔤) :
    fderiv ℝ (connectionCLM F) y l u = berwaldConnLie F y u l := by
  have h1 := berwaldConnLie_apply F y l u
  have h2 := berwaldConnLie_sub_swap hF hy l u
  rw [h1] at h2
  calc fderiv ℝ (connectionCLM F) y l u
      = (fderiv ℝ (connectionCLM F) y l u + ⁅l, u⁆ - berwaldConnLie F y u l) +
          berwaldConnLie F y u l - ⁅l, u⁆ := by abel
    _ = berwaldConnLie F y u l := by rw [h2]; abel

end Helpers

/-! ### 2. Berwald Curvature Tensor -/

section BerwaldCurvature

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

/-- The Lie-algebra Berwald curvature tensor `B_y = D_y Γ_y` as a continuous trilinear map
`𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤`. -/
noncomputable def berwaldCurvLie (F : 𝔤 → ℝ) (y : 𝔤) : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 :=
  fderiv ℝ (berwaldConnLie F) y

/-- Evaluation of `berwaldCurvLie`. -/
@[simp, grind =]
theorem berwaldCurvLie_apply (F : 𝔤 → ℝ) (y z₀ p u : 𝔤) :
    berwaldCurvLie F y z₀ p u = fderiv ℝ (berwaldConnLie F) y z₀ p u := by
  unfold berwaldCurvLie
  rfl

/-- `berwaldCurvLie F` is `C^∞` on `{0}ᶜ`. -/
theorem contDiffOn_berwaldCurvLie {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (berwaldCurvLie F) ({(0 : 𝔤)}ᶜ : Set 𝔤) := by
  have heq : berwaldCurvLie F = fun y ↦ fderiv ℝ (berwaldConnLie F) y := rfl
  rw [heq]
  exact (contDiffOn_berwaldConnLie hF).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)

/-- Symmetry of `berwaldCurvLie F y` in its first and second arguments for `y ≠ 0`. -/
theorem berwaldCurvLie_symm_12 {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤}
    (hy : y ≠ 0) (z₀ p u : 𝔤) :
    berwaldCurvLie F y z₀ p u = berwaldCurvLie F y p z₀ u := by
  have hN_cd : ContDiffAt ℝ 2 (connectionCLM F) y :=
    ((contDiffOn_connectionCLM hF).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have hB_eq : berwaldConnLie F = fun z ↦ fderiv ℝ (connectionCLM F) z + lieBracketCLM 𝔤 := by
    ext z l w
    simp [berwaldConnLie_apply, lieBracketCLM_apply]
  have hfd : fderiv ℝ (berwaldConnLie F) y = fderiv ℝ (fderiv ℝ (connectionCLM F)) y := by
    rw [hB_eq, fderiv_add_const]
  rw [berwaldCurvLie_apply, berwaldCurvLie_apply, hfd,
    (hN_cd.isSymmSndFDerivAt (by simp)).eq z₀ p]

/-- Symmetry of `berwaldCurvLie F y` in its second and third arguments for `y ≠ 0`. -/
theorem berwaldCurvLie_symm_23 {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤}
    (hy : y ≠ 0) (z₀ p u : 𝔤) :
    berwaldCurvLie F y z₀ p u = berwaldCurvLie F y z₀ u p := by
  have hB_diff := differentiableAt_berwaldConnLie hF hy
  have hev : (fun z ↦ berwaldConnLie F z p u) =ᶠ[𝓝 y]
      fun z ↦ berwaldConnLie F z u p + ⁅p, u⁆ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    have hs := berwaldConnLie_sub_swap hF hz p u
    rw [← hs]
    abel
  rw [berwaldCurvLie_apply, berwaldCurvLie_apply, ← fderiv_clm_apply2_const hB_diff p u z₀,
    ← fderiv_clm_apply2_const hB_diff u p z₀, hev.fderiv_eq, fderiv_add_const]

/-- Symmetry of `berwaldCurvLie F y` in its first and third arguments for `y ≠ 0`. -/
theorem berwaldCurvLie_symm_13 {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤}
    (hy : y ≠ 0) (z₀ p u : 𝔤) :
    berwaldCurvLie F y z₀ p u = berwaldCurvLie F y u p z₀ := by
  rw [berwaldCurvLie_symm_12 hF hy, berwaldCurvLie_symm_23 hF hy, berwaldCurvLie_symm_12 hF hy]

/-- Left radial vanishing of `berwaldCurvLie`: `berwaldCurvLie F y y p u = 0` for `y ≠ 0`. -/
theorem berwaldCurvLie_apply_self_1 {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤}
    (hy : y ≠ 0) (p u : 𝔤) :
    berwaldCurvLie F y y p u = 0 := by
  have heul := (isPosHomogeneousOn_berwaldConnLie hF).fderiv_apply_self hy
    (differentiableAt_berwaldConnLie hF hy)
  rw [zero_smul] at heul
  rw [berwaldCurvLie_apply, heul]
  simp

/-- Middle radial vanishing of `berwaldCurvLie`: `berwaldCurvLie F y z₀ y u = 0` for `y ≠ 0`. -/
theorem berwaldCurvLie_apply_self_2 {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤}
    (hy : y ≠ 0) (z₀ u : 𝔤) :
    berwaldCurvLie F y z₀ y u = 0 := by
  rw [berwaldCurvLie_symm_12 hF hy, berwaldCurvLie_apply_self_1 hF hy]

/-- Right radial vanishing of `berwaldCurvLie`: `berwaldCurvLie F y z₀ p y = 0` for `y ≠ 0`. -/
theorem berwaldCurvLie_apply_self_3 {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤}
    (hy : y ≠ 0) (z₀ p : 𝔤) :
    berwaldCurvLie F y z₀ p y = 0 := by
  rw [berwaldCurvLie_symm_13 hF hy, berwaldCurvLie_apply_self_1 hF hy]

end BerwaldCurvature

/-! ### 3. Berwald Riemann Curvature and Flatness Identity -/

section BerwaldRiemannCurvature

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

/-- The Lie-algebra Berwald Riemann curvature `R^B_y(p, q, r)` associated with `berwaldConnLie`. -/
noncomputable def berwaldRiemCurvLie (F : 𝔤 → ℝ) (y p q r : 𝔤) : 𝔤 :=
  berwaldCurvLie F y (connectionCLM F y q) p r -
    berwaldCurvLie F y (connectionCLM F y p) q r +
    berwaldConnLie F y p (berwaldConnLie F y q r) -
    berwaldConnLie F y q (berwaldConnLie F y p r) -
    berwaldConnLie F y ⁅p, q⁆ r

/-- Evaluation of `berwaldRiemCurvLie`. -/
theorem berwaldRiemCurvLie_apply (F : 𝔤 → ℝ) (y p q r : 𝔤) :
    berwaldRiemCurvLie F y p q r =
      berwaldCurvLie F y (connectionCLM F y q) p r -
        berwaldCurvLie F y (connectionCLM F y p) q r +
        berwaldConnLie F y p (berwaldConnLie F y q r) -
        berwaldConnLie F y q (berwaldConnLie F y p r) -
        berwaldConnLie F y ⁅p, q⁆ r := by
  unfold berwaldRiemCurvLie
  rfl

/-- Radial evaluation `berwaldRiemCurvLie F y p q y` for `y ≠ 0`. -/
theorem berwaldRiemCurvLie_apply_self {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy : y ≠ 0) (p q : 𝔤) :
    berwaldRiemCurvLie F y p q y =
      berwaldConnLie F y p (connectionCLM F y q) -
        berwaldConnLie F y q (connectionCLM F y p) -
        connectionCLM F y ⁅p, q⁆ := by
  rw [berwaldRiemCurvLie_apply, berwaldCurvLie_apply_self_3 hF hy,
    berwaldCurvLie_apply_self_3 hF hy, berwaldConnLie_apply_self_right hF hy q,
    berwaldConnLie_apply_self_right hF hy p, berwaldConnLie_apply_self_right hF hy ⁅p, q⁆,
    sub_self, zero_add]

private lemma fderiv_riemannCurvature_apply {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy : y ≠ 0) (p q : 𝔤) :
    fderiv ℝ (fun z ↦ riemannCurvature F z p) y q =
      berwaldCurvLie F y q
          (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤)
          p +
        2 • berwaldConnLie F y p (connectionCLM F y q) + berwaldConnLie F y p ⁅y, q⁆ -
        (berwaldConnLie F y q (connectionCLM F y p) - ⁅q, connectionCLM F y p⁆) -
        connectionCLM F y (berwaldConnLie F y p q) + berwaldConnLie F y ⁅y, p⁆ q +
        connectionCLM F y ⁅q, p⁆ - ⁅q, connectionCLM F y p⁆ - ⁅y, berwaldConnLie F y p q⁆ := by
  let η : 𝔤 → 𝔤 := fun z ↦
    (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F z : 𝔤)
  have hy_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy
  have hN_cd : ContDiffAt ℝ ∞ (connectionCLM F) y :=
    (contDiffOn_connectionCLM hF).contDiffAt hy_nhds
  have hN_diff := differentiableAt_connectionCLM hF hy
  have hN1_diff : DifferentiableAt ℝ (fderiv ℝ (connectionCLM F)) y :=
    (hN_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hη_diff := differentiableAt_sprayVector hF hy
  have heq : (fun z ↦ riemannCurvature F z p) =ᶠ[𝓝 y] fun z ↦
      fderiv ℝ (connectionCLM F) z (η z) p - connectionCLM F z (connectionCLM F z p) +
        connectionCLM F z ⁅z, p⁆ - ⁅z, connectionCLM F z p⁆ := by
    filter_upwards [hy_nhds] with z hz
    rw [riemannCurvature_eq_connectionCLM hF hz p,
      fderiv_clm_apply_const (differentiableAt_connectionCLM hF hz) p (η z)]
  have hp_diff := differentiableAt_clm_apply_const hN_diff p
  have hbr_diff : DifferentiableAt ℝ (fun z ↦ ⁅z, p⁆) y :=
    ((lieBracketCLM 𝔤).flip p).differentiableAt
  have h1_diff :=
    differentiableAt_clm_apply_const (differentiableAt_clm_apply_eval hN1_diff hη_diff) p
  have h2_diff := differentiableAt_clm_apply_eval hN_diff hp_diff
  have h3_diff := differentiableAt_clm_apply_eval hN_diff hbr_diff
  have h4_diff : DifferentiableAt ℝ (fun z ↦ ⁅z, connectionCLM F z p⁆) y :=
    differentiableAt_clm_apply_eval (lieBracketCLM 𝔤).differentiableAt hp_diff
  have hfd := DFunLike.congr_fun (heq.fderiv_eq.trans
    (((h1_diff.hasFDerivAt.sub h2_diff.hasFDerivAt).add h3_diff.hasFDerivAt).sub
      h4_diff.hasFDerivAt).fderiv) q
  simp only [sub_apply, add_apply] at hfd
  have hd1 : fderiv ℝ (fun z ↦ fderiv ℝ (connectionCLM F) z (η z) p) y q =
      berwaldCurvLie F y q (η y) p + 2 • berwaldConnLie F y p (connectionCLM F y q) +
        berwaldConnLie F y p ⁅y, q⁆ := by
    have hB_eq : berwaldConnLie F = fun z ↦ fderiv ℝ (connectionCLM F) z + lieBracketCLM 𝔤 := by
      ext z l w
      simp [berwaldConnLie_apply, lieBracketCLM_apply]
    rw [fderiv_clm_apply_const (differentiableAt_clm_apply_eval hN1_diff hη_diff) p q,
      fderiv_clm_apply_eval hN1_diff hη_diff q]
    change fderiv ℝ (fderiv ℝ (connectionCLM F)) y q (η y) p +
        fderiv ℝ (connectionCLM F) y (fderiv ℝ η y q) p = _
    rw [show fderiv ℝ (fderiv ℝ (connectionCLM F)) y = berwaldCurvLie F y from by
        rw [← fderiv_add_const (lieBracketCLM 𝔤), ← hB_eq]; rfl,
      fderiv_sprayVector_apply hF hy q, map_add, map_smul, add_apply, smul_apply,
      fderiv_connectionCLM_eq_berwaldConnLie_swap hF hy _ p,
      fderiv_connectionCLM_eq_berwaldConnLie_swap hF hy _ p]
    module
  have hd2 : fderiv ℝ (fun z ↦ connectionCLM F z (connectionCLM F z p)) y q =
      (berwaldConnLie F y q (connectionCLM F y p) - ⁅q, connectionCLM F y p⁆) +
        connectionCLM F y (berwaldConnLie F y p q) := by
    have ha : fderiv ℝ (connectionCLM F) y q (connectionCLM F y p) =
        berwaldConnLie F y q (connectionCLM F y p) - ⁅q, connectionCLM F y p⁆ := by
      rw [berwaldConnLie_apply]
      abel
    rw [fderiv_clm_apply_eval hN_diff hp_diff q, fderiv_clm_apply_const hN_diff p q, ha,
      fderiv_connectionCLM_eq_berwaldConnLie_swap hF hy q p]
  have hd3 : fderiv ℝ (fun z ↦ connectionCLM F z ⁅z, p⁆) y q =
      berwaldConnLie F y ⁅y, p⁆ q + connectionCLM F y ⁅q, p⁆ := by
    have hbr_fd : fderiv ℝ (fun z ↦ ⁅z, p⁆) y q = ⁅q, p⁆ :=
      DFunLike.congr_fun ((lieBracketCLM 𝔤).flip p).hasFDerivAt.fderiv q
    rw [fderiv_clm_apply_eval hN_diff hbr_diff q, hbr_fd,
      fderiv_connectionCLM_eq_berwaldConnLie_swap hF hy q ⁅y, p⁆]
  have hd4 : fderiv ℝ (fun z ↦ ⁅z, connectionCLM F z p⁆) y q =
      ⁅q, connectionCLM F y p⁆ + ⁅y, berwaldConnLie F y p q⁆ := by
    rw [show (fun z ↦ ⁅z, connectionCLM F z p⁆) = fun z ↦ lieBracketCLM 𝔤 z (connectionCLM F z p)
        from rfl,
      fderiv_clm_apply_eval (lieBracketCLM 𝔤).differentiableAt hp_diff q,
      (lieBracketCLM 𝔤).hasFDerivAt.fderiv, fderiv_clm_apply_const hN_diff p q,
      fderiv_connectionCLM_eq_berwaldConnLie_swap hF hy q p, lieBracketCLM_apply,
      lieBracketCLM_apply]
  rw [hfd, hd1, hd2, hd3, hd4]
  abel

/-- Radial derivative identity relating `berwaldRiemCurvLie F y p q y` to the difference of first
directional derivatives of `riemannCurvature`. -/
theorem three_smul_berwaldRiemCurvLie_apply_self {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy : y ≠ 0) (p q : 𝔤) :
    (3 : ℝ) • berwaldRiemCurvLie F y p q y =
      fderiv ℝ (fun z ↦ riemannCurvature F z p) y q -
        fderiv ℝ (fun z ↦ riemannCurvature F z q) y p := by
  let η : 𝔤 :=
    (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤)
  have hcurv_symm : berwaldCurvLie F y q η p = berwaldCurvLie F y p η q :=
    berwaldCurvLie_symm_13 hF hy q η p
  have hswap1 := berwaldConnLie_sub_swap hF hy p ⁅y, q⁆
  have hswap2 := berwaldConnLie_sub_swap hF hy q ⁅y, p⁆
  have hswap3 := berwaldConnLie_sub_swap hF hy p q
  have hjac : ⁅p, ⁅y, q⁆⁆ - ⁅q, ⁅y, p⁆⁆ - ⁅y, ⁅p, q⁆⁆ = 0 := by
    have hj := lie_jacobi p y q
    have h1 : ⁅q, ⁅p, y⁆⁆ = -⁅q, ⁅y, p⁆⁆ := by rw [← lie_skew p y, lie_neg]
    have h2 : ⁅y, ⁅q, p⁆⁆ = -⁅y, ⁅p, q⁆⁆ := by rw [← lie_skew q p, lie_neg]
    rw [h1, h2] at hj
    calc ⁅p, ⁅y, q⁆⁆ - ⁅q, ⁅y, p⁆⁆ - ⁅y, ⁅p, q⁆⁆
        = ⁅p, ⁅y, q⁆⁆ + -⁅y, ⁅p, q⁆⁆ + -⁅q, ⁅y, p⁆⁆ := by abel
      _ = 0 := hj
  have h1 : berwaldConnLie F y p ⁅y, q⁆ = berwaldConnLie F y ⁅y, q⁆ p + ⁅p, ⁅y, q⁆⁆ := by
    rw [← hswap1]
    abel
  have h2 : berwaldConnLie F y q ⁅y, p⁆ = berwaldConnLie F y ⁅y, p⁆ q + ⁅q, ⁅y, p⁆⁆ := by
    rw [← hswap2]
    abel
  have h3 : connectionCLM F y (berwaldConnLie F y q p) =
      connectionCLM F y (berwaldConnLie F y p q) - connectionCLM F y ⁅p, q⁆ := by
    rw [← hswap3, map_sub]
    abel
  have h4 : ⁅y, berwaldConnLie F y q p⁆ = ⁅y, berwaldConnLie F y p q⁆ - ⁅y, ⁅p, q⁆⁆ := by
    rw [← hswap3, lie_sub]
    abel
  have h5 : ⁅p, ⁅y, q⁆⁆ = ⁅q, ⁅y, p⁆⁆ + ⁅y, ⁅p, q⁆⁆ := by
    rw [← add_zero (⁅q, ⁅y, p⁆⁆ + ⁅y, ⁅p, q⁆⁆), ← hjac]
    abel
  have h6 : connectionCLM F y ⁅q, p⁆ = -connectionCLM F y ⁅p, q⁆ := by
    rw [← lie_skew q p, map_neg]
  rw [fderiv_riemannCurvature_apply hF hy p q, fderiv_riemannCurvature_apply hF hy q p,
    berwaldRiemCurvLie_apply_self hF hy p q, hcurv_symm, h1, h2, h3, h4, h5, h6]
  module

/-- Differentiating `z ↦ berwaldRiemCurvLie F z p q z` recovers `berwaldRiemCurvLie F y p q u`. -/
theorem fderiv_berwaldRiemCurvLie_apply_self {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy : y ≠ 0) (p q u : 𝔤) :
    fderiv ℝ (fun z ↦ berwaldRiemCurvLie F z p q z) y u = berwaldRiemCurvLie F y p q u := by
  have hy_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy
  have hN_diff := differentiableAt_connectionCLM hF hy
  have hB_diff := differentiableAt_berwaldConnLie hF hy
  have heq : (fun z ↦ berwaldRiemCurvLie F z p q z) =ᶠ[𝓝 y] fun z ↦
      berwaldConnLie F z p (connectionCLM F z q) -
        berwaldConnLie F z q (connectionCLM F z p) -
        connectionCLM F z ⁅p, q⁆ := by
    filter_upwards [hy_nhds] with z hz
    exact berwaldRiemCurvLie_apply_self hF hz p q
  have hBp_diff := differentiableAt_clm_apply_const hB_diff p
  have hBq_diff := differentiableAt_clm_apply_const hB_diff q
  have hNp_diff := differentiableAt_clm_apply_const hN_diff p
  have hNq_diff := differentiableAt_clm_apply_const hN_diff q
  have h1_diff := differentiableAt_clm_apply_eval hBp_diff hNq_diff
  have h2_diff := differentiableAt_clm_apply_eval hBq_diff hNp_diff
  have h3_diff := differentiableAt_clm_apply_const hN_diff ⁅p, q⁆
  have hfd := DFunLike.congr_fun (heq.fderiv_eq.trans
    ((h1_diff.hasFDerivAt.sub h2_diff.hasFDerivAt).sub h3_diff.hasFDerivAt).fderiv) u
  simp only [sub_apply] at hfd
  rw [hfd, fderiv_clm_apply_eval hBp_diff hNq_diff u, fderiv_clm_apply_const hB_diff p u,
    fderiv_clm_apply_const hN_diff q u, fderiv_connectionCLM_eq_berwaldConnLie_swap hF hy u q,
    fderiv_clm_apply_eval hBq_diff hNp_diff u, fderiv_clm_apply_const hB_diff q u,
    fderiv_clm_apply_const hN_diff p u, fderiv_connectionCLM_eq_berwaldConnLie_swap hF hy u p,
    fderiv_clm_apply_const hN_diff ⁅p, q⁆ u,
    fderiv_connectionCLM_eq_berwaldConnLie_swap hF hy u ⁅p, q⁆,
    ← berwaldCurvLie_apply, ← berwaldCurvLie_apply,
    berwaldCurvLie_symm_13 hF hy u p (connectionCLM F y q),
    berwaldCurvLie_symm_13 hF hy u q (connectionCLM F y p), berwaldRiemCurvLie_apply]
  abel

/-- Flatness of `riemannCurvature` off the origin implies vanishing of `berwaldRiemCurvLie`
identically on `{0}ᶜ`. -/
theorem berwaldRiemCurvLie_eq_zero_of_flat {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0) {y : 𝔤} (hy : y ≠ 0) (p q r : 𝔤) :
    berwaldRiemCurvLie F y p q r = 0 := by
  have hself (z : 𝔤) (hz : z ≠ 0) (a b : 𝔤) : berwaldRiemCurvLie F z a b z = 0 := by
    have hz_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hz
    have heqa : (fun w ↦ riemannCurvature F w a) =ᶠ[𝓝 z] fun _ ↦ (0 : 𝔤) := by
      filter_upwards [hz_nhds] with w hw
      simp [hflat w hw]
    have heqb : (fun w ↦ riemannCurvature F w b) =ᶠ[𝓝 z] fun _ ↦ (0 : 𝔤) := by
      filter_upwards [hz_nhds] with w hw
      simp [hflat w hw]
    have h3 := three_smul_berwaldRiemCurvLie_apply_self hF hz a b
    rw [heqa.fderiv_eq, heqb.fderiv_eq, fderiv_const_apply] at h3
    simp only [zero_apply, sub_self] at h3
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have heq : (fun z ↦ berwaldRiemCurvLie F z p q z) =ᶠ[𝓝 y] fun _ ↦ (0 : 𝔤) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact hself z hz p q
  rw [← fderiv_berwaldRiemCurvLie_apply_self hF hy p q r, heq.fderiv_eq, fderiv_const_apply,
    zero_apply]

end BerwaldRiemannCurvature

/-! ### 4. Landsberg Tensor, Parallel Flow, and Vanishing Criterion -/

section LandsbergAndCovDeriv

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

/-- The Lie-algebra Landsberg tensor `L_y(l, u, v)`. -/
noncomputable def landsbergLie (F : 𝔤 → ℝ) (y l u v : 𝔤) : ℝ :=
  fderiv ℝ (FinslerGeometry.cartanTensor F) y
      (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤)
      u v l +
    FinslerGeometry.cartanTensor F y (berwaldConnLie F y y u) v l +
    FinslerGeometry.cartanTensor F y u (berwaldConnLie F y y v) l +
    FinslerGeometry.cartanTensor F y u v (berwaldConnLie F y y l)

/-- Evaluation of `landsbergLie`. -/
theorem landsbergLie_apply (F : 𝔤 → ℝ) (y l u v : 𝔤) :
    landsbergLie F y l u v =
      fderiv ℝ (FinslerGeometry.cartanTensor F) y
          (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤)
          u v l +
        FinslerGeometry.cartanTensor F y (berwaldConnLie F y y u) v l +
        FinslerGeometry.cartanTensor F y u (berwaldConnLie F y y v) l +
        FinslerGeometry.cartanTensor F y u v (berwaldConnLie F y y l) := by
  unfold landsbergLie
  rfl

private lemma connection_bilin_sum_eq_cartan_spray {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {z : 𝔤} (hz : z ≠ 0) (u v : 𝔤) :
    2 * FinslerGeometry.fundamentalTensor F z (connectionCLM F z u + ⁅z, u⁆) v +
        2 * FinslerGeometry.fundamentalTensor F z u (connectionCLM F z v + ⁅z, v⁆) =
      -4 * FinslerGeometry.cartanTensor F z u v
        (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F z : 𝔤) := by
  have hinv := fundamentalTensor_isInvertible hF hz
  have hid (a b : 𝔤) : 2 * FinslerGeometry.fundamentalTensor F z (connectionCLM F z a) b =
      FinslerGeometry.fundamentalTensor F z ⁅b, a⁆ z +
        FinslerGeometry.fundamentalTensor F z ⁅b, z⁆ a +
        FinslerGeometry.fundamentalTensor F z ⁅a, z⁆ b -
        2 * FinslerGeometry.cartanTensor F z b a
          (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L :=
            𝔤)) F z : 𝔤) := by
    have h1 := congrArg (fun φ : 𝔤 →L[ℝ] ℝ ↦ φ b)
      (by rw [connectionCLM_apply, hinv.self_apply_inverse] :
        FinslerGeometry.fundamentalTensor F z (connectionCLM F z a) = connectionRHSCLM F z a)
    change FinslerGeometry.fundamentalTensor F z (connectionCLM F z a) b =
      connectionRHSCLM F z a b at h1
    rw [connectionRHSCLM_apply] at h1
    linarith
  have h1 := hid u v
  have h2 := hid v u
  rw [← lie_skew u v, map_neg, neg_apply] at h2
  rw [hF.cartanTensor_symm_12 hz v u] at h1
  rw [map_add, map_add, add_apply,
    hF.fundamentalTensor_symm hz u (connectionCLM F z v),
    hF.fundamentalTensor_symm hz u ⁅z, v⁆, ← lie_skew z v, ← lie_skew z u, map_neg, map_neg,
    neg_apply, neg_apply]
  linarith

/-- Fundamental metric expression for `2 * landsbergLie F y l u v` at `y ≠ 0`. -/
theorem two_mul_landsbergLie_eq {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤}
    (hy : y ≠ 0) (l u v : 𝔤) :
    2 * landsbergLie F y l u v =
      -(FinslerGeometry.fundamentalTensor F y (berwaldConnLie F y l u) v +
        FinslerGeometry.fundamentalTensor F y u (berwaldConnLie F y l v) +
        2 * FinslerGeometry.cartanTensor F y u v (connectionCLM F y l)) := by
  let η : 𝔤 → 𝔤 := fun z ↦
    (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F z : 𝔤)
  have hy_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy
  have hg_diff := differentiableAt_fundamentalTensor hF hy
  have hC_diff := differentiableAt_cartanTensor hF hy
  have hN_diff := differentiableAt_connectionCLM hF hy
  have hη_diff := differentiableAt_sprayVector hF hy
  let W : 𝔤 → 𝔤 → 𝔤 := fun z x ↦ connectionCLM F z x + ⁅z, x⁆
  have hW_diff (x : 𝔤) : DifferentiableAt ℝ (fun z ↦ W z x) y :=
    (differentiableAt_clm_apply_const hN_diff x).add ((lieBracketCLM 𝔤).flip x).differentiableAt
  have hW_fd (x : 𝔤) : fderiv ℝ (fun z ↦ W z x) y l = berwaldConnLie F y l x := by
    have hfd := DFunLike.congr_fun ((differentiableAt_clm_apply_const hN_diff x).hasFDerivAt.add
      ((lieBracketCLM 𝔤).flip x).hasFDerivAt).fderiv l
    change fderiv ℝ (fun z ↦ W z x) y l = _ at hfd
    simp only [add_apply, fderiv_clm_apply_const hN_diff x l, ContinuousLinearMap.flip_apply,
      lieBracketCLM_apply] at hfd
    rw [berwaldConnLie_apply]
    exact hfd
  have hW_val (x : 𝔤) : W y x = berwaldConnLie F y y x :=
    (berwaldConnLie_apply_self_left hF hy x).symm
  have heq : (fun z ↦ 2 * FinslerGeometry.fundamentalTensor F z (W z u) v +
        2 * FinslerGeometry.fundamentalTensor F z u (W z v)) =ᶠ[𝓝 y]
      fun z ↦ -4 * FinslerGeometry.cartanTensor F z u v (η z) := by
    filter_upwards [hy_nhds] with z hz
    exact connection_bilin_sum_eq_cartan_spray hF hz u v
  have h1_diff :=
    differentiableAt_clm_apply2_eval hg_diff (hW_diff u) (differentiableAt_const (c := v))
  have h2_diff :=
    differentiableAt_clm_apply2_eval hg_diff (differentiableAt_const (c := u)) (hW_diff v)
  let C₂ : 𝔤 → 𝔤 →L[ℝ] ℝ := fun z ↦ FinslerGeometry.cartanTensor F z u v
  have hC₂_diff := differentiableAt_clm_apply2_const hC_diff u v
  have hC₃_diff := differentiableAt_clm_apply_eval hC₂_diff hη_diff
  have hfd_eq := DFunLike.congr_fun (heq.fderiv_eq.trans
    ((hC₃_diff.hasFDerivAt.const_smul (-4 : ℝ)).fderiv)) l
  have hlhs_fd := DFunLike.congr_fun
    (((h1_diff.hasFDerivAt.const_smul (2 : ℝ)).add
      (h2_diff.hasFDerivAt.const_smul (2 : ℝ))).fderiv) l
  have hcomb := hlhs_fd.symm.trans hfd_eq
  simp only [add_apply, smul_apply, smul_eq_mul] at hcomb
  rw [fderiv_clm_apply2_eval hg_diff (hW_diff u) (differentiableAt_const (c := v)) l,
    fderiv_clm_apply2_eval hg_diff (differentiableAt_const (c := u)) (hW_diff v) l] at hcomb
  simp only [fderiv_const_apply, zero_apply, map_zero, add_zero] at hcomb
  rw [fderiv_fundamentalTensor_apply hF hy, fderiv_fundamentalTensor_apply hF hy,
    hW_val u, hW_val v, hW_fd u, hW_fd v,
    show (fun z ↦ FinslerGeometry.cartanTensor F z u v (η z)) = fun z ↦ C₂ z (η z) from rfl,
    fderiv_clm_apply_eval hC₂_diff hη_diff l, fderiv_clm_apply2_const hC_diff u v l,
    fderiv_cartanTensor_symm_14 hF hy l u v (η y), fderiv_sprayVector_apply hF hy l,
    show (2 : ℝ) • connectionCLM F y l + ⁅y, l⁆ = connectionCLM F y l + berwaldConnLie F y y l
      from by rw [berwaldConnLie_apply_self_left hF hy l, two_smul]; abel,
    map_add] at hcomb
  rw [landsbergLie_apply]
  linarith

/-- Derivative of `FinslerGeometry.cartanTensor` along a geodesic-and-parallel flow equals
`-landsbergLie`. -/
theorem hasDerivAt_cartanTensor_along {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y₀ u₀ v₀ l₀ : ℝ → 𝔤} {t : ℝ} (hy : y₀ t ≠ 0)
    (hy' : HasDerivAt y₀
      (-(sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F
        (y₀ t) : 𝔤)) t)
    (hu' : HasDerivAt u₀ (-berwaldConnLie F (y₀ t) (y₀ t) (u₀ t)) t)
    (hv' : HasDerivAt v₀ (-berwaldConnLie F (y₀ t) (y₀ t) (v₀ t)) t)
    (hl' : HasDerivAt l₀ (-berwaldConnLie F (y₀ t) (y₀ t) (l₀ t)) t) :
    HasDerivAt (fun s ↦ FinslerGeometry.cartanTensor F (y₀ s) (u₀ s) (v₀ s) (l₀ s))
      (-landsbergLie F (y₀ t) (l₀ t) (u₀ t) (v₀ t)) t := by
  have hd := hasDerivAt_comp_clm_apply3 (differentiableAt_cartanTensor hF hy) hy' hu' hv' hl'
  have hval :
      fderiv ℝ (FinslerGeometry.cartanTensor F) (y₀ t)
          (-(sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F
            (y₀ t) : 𝔤))
          (u₀ t) (v₀ t) (l₀ t) +
        FinslerGeometry.cartanTensor F (y₀ t) (-berwaldConnLie F (y₀ t) (y₀ t) (u₀ t))
          (v₀ t) (l₀ t) +
        FinslerGeometry.cartanTensor F (y₀ t) (u₀ t)
          (-berwaldConnLie F (y₀ t) (y₀ t) (v₀ t)) (l₀ t) +
        FinslerGeometry.cartanTensor F (y₀ t) (u₀ t) (v₀ t)
          (-berwaldConnLie F (y₀ t) (y₀ t) (l₀ t)) =
      -landsbergLie F (y₀ t) (l₀ t) (u₀ t) (v₀ t) := by
    simp only [map_neg, neg_apply, landsbergLie_apply]
    ring
  rwa [hval] at hd

private lemma landsbergLie_apply_self_1 {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy : y ≠ 0) (u v : 𝔤) :
    landsbergLie F y y u v = 0 := by
  let η : 𝔤 :=
    (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤)
  have hy_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy
  have hC_diff := differentiableAt_cartanTensor hF hy
  have heq : (fun z ↦ FinslerGeometry.cartanTensor F z u v z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hy_nhds] with z hz
    exact hF.cartanTensor_apply_self_3 hz u v
  let C₂ : 𝔤 → 𝔤 →L[ℝ] ℝ := fun z ↦ FinslerGeometry.cartanTensor F z u v
  have hC₂_diff := differentiableAt_clm_apply2_const hC_diff u v
  have hfd0 : fderiv ℝ (fun z ↦ C₂ z z) y η = 0 := by
    rw [heq.fderiv_eq, fderiv_const_apply, zero_apply]
  have hid_diff : DifferentiableAt ℝ (fun z : 𝔤 ↦ z) y := differentiableAt_id
  have hid_fd : fderiv ℝ (fun z : 𝔤 ↦ z) y η = η :=
    DFunLike.congr_fun (hasFDerivAt_id y).fderiv η
  rw [fderiv_clm_apply_eval hC₂_diff hid_diff η,
    fderiv_clm_apply2_const hC_diff u v η, hid_fd] at hfd0
  have hBy : berwaldConnLie F y y y = η := by
    rw [berwaldConnLie_apply_self_left hF hy y, lie_self, add_zero, connectionCLM_apply_self hF hy]
  rw [landsbergLie_apply, hF.cartanTensor_apply_self_3 hy, hF.cartanTensor_apply_self_3 hy, hBy]
  linarith

private lemma fundamentalTensor_berwaldConnLie_self_add {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy : y ≠ 0) (a b : 𝔤) :
    FinslerGeometry.fundamentalTensor F y (berwaldConnLie F y y a) b +
        FinslerGeometry.fundamentalTensor F y a (berwaldConnLie F y y b) +
        2 * FinslerGeometry.cartanTensor F y a b
          (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤) =
      0 := by
  have h2 := two_mul_landsbergLie_eq hF hy y a b
  rw [landsbergLie_apply_self_1 hF hy a b, mul_zero, connectionCLM_apply_self hF hy] at h2
  linarith

/-- In a flat Finsler Lie algebra (`riemannCurvature F y = 0` for `y ≠ 0`), `landsbergLie` has
derivative `0` along geodesic-and-parallel flows. -/
theorem hasDerivAt_landsbergLie_eq_zero_of_flat {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0)
    {y₀ u₀ v₀ l₀ : ℝ → 𝔤} {t : ℝ} (hy : y₀ t ≠ 0)
    (hy' : HasDerivAt y₀
      (-(sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F
        (y₀ t) : 𝔤)) t)
    (hu' : HasDerivAt u₀ (-berwaldConnLie F (y₀ t) (y₀ t) (u₀ t)) t)
    (hv' : HasDerivAt v₀ (-berwaldConnLie F (y₀ t) (y₀ t) (v₀ t)) t)
    (hl' : HasDerivAt l₀ (-berwaldConnLie F (y₀ t) (y₀ t) (l₀ t)) t) :
    HasDerivAt (fun s ↦ landsbergLie F (y₀ s) (l₀ s) (u₀ s) (v₀ s)) 0 t := by
  let y := y₀ t; let u := u₀ t; let v := v₀ t; let l := l₀ t
  let η := (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤)
  let g := FinslerGeometry.fundamentalTensor F y; let C := FinslerGeometry.cartanTensor F y
  let N := connectionCLM F y; let B := berwaldConnLie F y; let B' := berwaldCurvLie F y
  have hy_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy
  have hg_diff := differentiableAt_fundamentalTensor hF hy
  have hC_diff := differentiableAt_cartanTensor hF hy
  have hN_diff := differentiableAt_connectionCLM hF hy
  have hB_diff := differentiableAt_berwaldConnLie hF hy
  have hbr : ⁅y, l⁆ = B y l - N l := by
    change ⁅y, l⁆ = berwaldConnLie F y y l - connectionCLM F y l
    rw [berwaldConnLie_apply_self_left hF hy l]; abel
  have hflat_B' (a : 𝔤) :
      B' η l a + B (B y l) a + B l (B y a) = B y (B l a) + B (N l) a := by
    have h0 := berwaldRiemCurvLie_eq_zero_of_flat hF hflat hy y l a
    rw [berwaldRiemCurvLie_apply, berwaldCurvLie_apply_self_2 hF hy, zero_sub,
      connectionCLM_apply_self hF hy] at h0
    change -B' η l a + B y (B l a) - B l (B y a) - berwaldConnLie F y ⁅y, l⁆ a = 0 at h0
    rw [hbr, map_sub, sub_apply] at h0
    calc B' η l a + B (B y l) a + B l (B y a)
        = (B y (B l a) + B (N l) a) -
            (-B' η l a + B y (B l a) - B l (B y a) - (B (B y l) a - B (N l) a)) := by abel
      _ = B y (B l a) + B (N l) a := by rw [h0, sub_zero]
  have hB_deriv (x₀ : ℝ → 𝔤) (hx' : HasDerivAt x₀ (-B y (x₀ t)) t) :
      HasDerivAt (fun s ↦ berwaldConnLie F (y₀ s) (l₀ s) (x₀ s))
        (-(B y (B l (x₀ t)) + B (N l) (x₀ t))) t := by
    have hd := hasDerivAt_comp_clm_apply2 hB_diff hy' hl' hx'
    have hval :
        fderiv ℝ (berwaldConnLie F) y (-η) l (x₀ t) + B (-B y l) (x₀ t) + B l (-B y (x₀ t)) =
        -(B y (B l (x₀ t)) + B (N l) (x₀ t)) := by
      simp only [map_neg, neg_apply, ← berwaldCurvLie_apply, ← neg_add, neg_inj]
      exact hflat_B' (x₀ t)
    rwa [hval] at hd
  have h1_deriv :
      HasDerivAt (fun s ↦ FinslerGeometry.fundamentalTensor F (y₀ s)
          (berwaldConnLie F (y₀ s) (l₀ s) (u₀ s)) (v₀ s))
        (-(2 * C (B l u) v η + g (B y (B l u)) v + g (B (N l) u) v + g (B l u) (B y v))) t := by
    have hd := hasDerivAt_comp_clm_apply2 hg_diff hy' (hB_deriv u₀ hu') hv'
    have hval :
        fderiv ℝ (FinslerGeometry.fundamentalTensor F) y (-η) (B l u) v +
          g (-(B y (B l u) + B (N l) u)) v + g (B l u) (-B y v) =
        -(2 * C (B l u) v η + g (B y (B l u)) v + g (B (N l) u) v + g (B l u) (B y v)) := by
      rw [map_neg, neg_apply, neg_apply, fderiv_fundamentalTensor_apply hF hy, map_neg, neg_apply,
        map_add, add_apply, map_neg]
      ring
    rwa [hval] at hd
  have h2_deriv :
      HasDerivAt (fun s ↦ FinslerGeometry.fundamentalTensor F (y₀ s) (u₀ s)
          (berwaldConnLie F (y₀ s) (l₀ s) (v₀ s)))
        (-(2 * C u (B l v) η + g (B y u) (B l v) + g u (B y (B l v)) + g u (B (N l) v))) t := by
    have hd := hasDerivAt_comp_clm_apply2 hg_diff hy' hu' (hB_deriv v₀ hv')
    have hval :
        fderiv ℝ (FinslerGeometry.fundamentalTensor F) y (-η) u (B l v) +
          g (-B y u) (B l v) + g u (-(B y (B l v) + B (N l) v)) =
        -(2 * C u (B l v) η + g (B y u) (B l v) + g u (B y (B l v)) + g u (B (N l) v)) := by
      rw [map_neg, neg_apply, neg_apply, fderiv_fundamentalTensor_apply hF hy, map_neg, neg_apply,
        map_neg, map_add]
      ring
    rwa [hval] at hd
  have hNl_deriv : HasDerivAt (fun s ↦ connectionCLM F (y₀ s) (l₀ s))
      (-(B y (N l) + N (N l))) t := by
    have h0 := berwaldRiemCurvLie_eq_zero_of_flat hF hflat hy y l y
    rw [berwaldRiemCurvLie_apply_self hF hy y l, connectionCLM_apply_self hF hy] at h0
    change B y (N l) - B l η - connectionCLM F y ⁅y, l⁆ = 0 at h0
    rw [hbr, map_sub] at h0
    have hd := hasDerivAt_comp_clm_apply1 hN_diff hy' hl'
    have hval : fderiv ℝ (connectionCLM F) y (-η) l + N (-B y l) = -(B y (N l) + N (N l)) := by
      rw [map_neg, neg_apply, map_neg, fderiv_connectionCLM_eq_berwaldConnLie_swap hF hy η l]
      change -(B l η) + -(N (B y l)) = _
      calc -(B l η) + -(N (B y l))
          = -(B y (N l) + N (N l)) + (B y (N l) - B l η - (N (B y l) - N (N l))) := by abel
        _ = -(B y (N l) + N (N l)) := by rw [h0, add_zero]
    rwa [hval] at hd
  have h3_deriv :
      HasDerivAt (fun s ↦ 2 * FinslerGeometry.cartanTensor F (y₀ s) (u₀ s) (v₀ s)
          (connectionCLM F (y₀ s) (l₀ s))) (g (B (N l) u) v + g u (B (N l) v)) t := by
    have hd := (hasDerivAt_comp_clm_apply3 hC_diff hy' hu' hv' hNl_deriv).const_mul (2 : ℝ)
    have hval :
        2 * (fderiv ℝ (FinslerGeometry.cartanTensor F) y (-η) u v (N l) +
          C (-B y u) v (N l) + C u (-B y v) (N l) + C u v (-(B y (N l) + N (N l)))) =
        g (B (N l) u) v + g u (B (N l) v) := by
      have h2L := two_mul_landsbergLie_eq hF hy (N l) u v
      rw [landsbergLie_apply] at h2L
      simp only [map_neg, neg_apply, map_add]
      linarith
    rwa [hval] at hd
  have hsum_deriv :
      HasDerivAt (fun s ↦ -(FinslerGeometry.fundamentalTensor F (y₀ s)
            (berwaldConnLie F (y₀ s) (l₀ s) (u₀ s)) (v₀ s) +
          FinslerGeometry.fundamentalTensor F (y₀ s) (u₀ s)
            (berwaldConnLie F (y₀ s) (l₀ s) (v₀ s)) +
          2 * FinslerGeometry.cartanTensor F (y₀ s) (u₀ s) (v₀ s)
            (connectionCLM F (y₀ s) (l₀ s)))) 0 t := by
    have hd := ((h1_deriv.add h2_deriv).add h3_deriv).neg
    have hzero :
        -(-(2 * C (B l u) v η + g (B y (B l u)) v + g (B (N l) u) v + g (B l u) (B y v)) +
          -(2 * C u (B l v) η + g (B y u) (B l v) + g u (B y (B l v)) + g u (B (N l) v)) +
          (g (B (N l) u) v + g u (B (N l) v))) = 0 := by
      have hA := fundamentalTensor_berwaldConnLie_self_add hF hy (B l u) v
      have hB := fundamentalTensor_berwaldConnLie_self_add hF hy u (B l v)
      linarith
    rwa [hzero] at hd
  have hev : (fun s ↦ 2 * landsbergLie F (y₀ s) (l₀ s) (u₀ s) (v₀ s)) =ᶠ[𝓝 t]
      fun s ↦ -(FinslerGeometry.fundamentalTensor F (y₀ s)
          (berwaldConnLie F (y₀ s) (l₀ s) (u₀ s)) (v₀ s) +
        FinslerGeometry.fundamentalTensor F (y₀ s) (u₀ s)
          (berwaldConnLie F (y₀ s) (l₀ s) (v₀ s)) +
        2 * FinslerGeometry.cartanTensor F (y₀ s) (u₀ s) (v₀ s)
          (connectionCLM F (y₀ s) (l₀ s))) := by
    filter_upwards [hy'.continuousAt.eventually hy_nhds] with s hs
    exact two_mul_landsbergLie_eq hF hs (l₀ s) (u₀ s) (v₀ s)
  have h2L := (hsum_deriv.congr_of_eventuallyEq hev).const_mul (1 / 2 : ℝ)
  simpa only [mul_zero, ← mul_assoc, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    one_mul] using h2L

/-- The horizontal covariant derivative of the Cartan tensor in the Lie-algebra frame. -/
noncomputable def covDerivCartanLie (F : 𝔤 → ℝ) (y l u v w : 𝔤) : ℝ :=
  -(fderiv ℝ (FinslerGeometry.cartanTensor F) y (connectionCLM F y l) u v w +
    FinslerGeometry.cartanTensor F y (berwaldConnLie F y l u) v w +
    FinslerGeometry.cartanTensor F y u (berwaldConnLie F y l v) w +
    FinslerGeometry.cartanTensor F y u v (berwaldConnLie F y l w))

/-- Evaluation of `covDerivCartanLie`. -/
theorem covDerivCartanLie_apply (F : 𝔤 → ℝ) (y l u v w : 𝔤) :
    covDerivCartanLie F y l u v w =
      -(fderiv ℝ (FinslerGeometry.cartanTensor F) y (connectionCLM F y l) u v w +
        FinslerGeometry.cartanTensor F y (berwaldConnLie F y l u) v w +
        FinslerGeometry.cartanTensor F y u (berwaldConnLie F y l v) w +
        FinslerGeometry.cartanTensor F y u v (berwaldConnLie F y l w)) := by
  unfold covDerivCartanLie
  rfl

/-- If `landsbergLie` vanishes identically off `0` and `covDerivCartanLie F y` vanishes at `y ≠ 0`,
then `berwaldCurvLie F y = 0`. -/
theorem berwaldCurvLie_eq_zero_of_landsberg_of_covDerivCartanLie {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hL : ∀ z : 𝔤, z ≠ 0 → ∀ a b c : 𝔤, landsbergLie F z a b c = 0)
    {y : 𝔤} (hy : y ≠ 0)
    (hDC : ∀ l u v w : 𝔤, covDerivCartanLie F y l u v w = 0) :
    berwaldCurvLie F y = 0 := by
  have hy_nhds : ({(0 : 𝔤)}ᶜ : Set 𝔤) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy
  have hg_diff := differentiableAt_fundamentalTensor hF hy
  have hC_diff := differentiableAt_cartanTensor hF hy
  have hN_diff := differentiableAt_connectionCLM hF hy
  have hB_diff := differentiableAt_berwaldConnLie hF hy
  have hbilin (w l u v : 𝔤) :
      FinslerGeometry.fundamentalTensor F y (berwaldCurvLie F y w l u) v +
        FinslerGeometry.fundamentalTensor F y u (berwaldCurvLie F y w l v) = 0 := by
    have heq : (fun z ↦
        FinslerGeometry.fundamentalTensor F z (berwaldConnLie F z l u) v +
          FinslerGeometry.fundamentalTensor F z u (berwaldConnLie F z l v) +
          2 * FinslerGeometry.cartanTensor F z u v (connectionCLM F z l)) =ᶠ[𝓝 y]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hy_nhds] with z hz
      have h2 := two_mul_landsbergLie_eq hF hz l u v
      rw [hL z hz l u v, mul_zero] at h2
      linarith
    have hBlu_diff := differentiableAt_clm_apply2_const hB_diff l u
    have hBlv_diff := differentiableAt_clm_apply2_const hB_diff l v
    have hNl_diff := differentiableAt_clm_apply_const hN_diff l
    have h1_diff :=
      differentiableAt_clm_apply2_eval hg_diff hBlu_diff (differentiableAt_const (c := v))
    have h2_diff :=
      differentiableAt_clm_apply2_eval hg_diff (differentiableAt_const (c := u)) hBlv_diff
    let C₂ : 𝔤 → 𝔤 →L[ℝ] ℝ := fun z ↦ FinslerGeometry.cartanTensor F z u v
    have hC₂_diff := differentiableAt_clm_apply2_const hC_diff u v
    have h3_diff := differentiableAt_clm_apply_eval hC₂_diff hNl_diff
    have hfd0 := DFunLike.congr_fun (heq.symm.fderiv_eq.trans
      ((h1_diff.hasFDerivAt.add h2_diff.hasFDerivAt).add
        (h3_diff.hasFDerivAt.const_smul (2 : ℝ))).fderiv) w
    simp only [add_apply, smul_apply, smul_eq_mul, fderiv_const_apply, zero_apply] at hfd0
    rw [fderiv_clm_apply2_eval hg_diff hBlu_diff (differentiableAt_const (c := v)) w,
      fderiv_clm_apply2_eval hg_diff (differentiableAt_const (c := u)) hBlv_diff w] at hfd0
    simp only [fderiv_const_apply, zero_apply, map_zero, add_zero] at hfd0
    rw [fderiv_fundamentalTensor_apply hF hy, fderiv_fundamentalTensor_apply hF hy,
      fderiv_clm_apply2_const hB_diff l u w, fderiv_clm_apply2_const hB_diff l v w,
      ← berwaldCurvLie_apply, ← berwaldCurvLie_apply,
      show (fun z ↦ FinslerGeometry.cartanTensor F z u v (connectionCLM F z l)) =
        fun z ↦ C₂ z (connectionCLM F z l) from rfl,
      fderiv_clm_apply_eval hC₂_diff hNl_diff w, fderiv_clm_apply2_const hC_diff u v w,
      fderiv_cartanTensor_symm_14 hF hy w u v (connectionCLM F y l),
      fderiv_clm_apply_const hN_diff l w,
      fderiv_connectionCLM_eq_berwaldConnLie_swap hF hy w l] at hfd0
    have hdc := hDC l u v w
    rw [covDerivCartanLie_apply] at hdc
    linarith
  ext w l u
  let z := berwaldCurvLie F y w l u
  have h1 := hbilin w l u z
  have h2 := hbilin u l z w
  have h3 := hbilin z l w u
  change FinslerGeometry.fundamentalTensor F y z z +
      FinslerGeometry.fundamentalTensor F y u (berwaldCurvLie F y w l z) = 0 at h1
  rw [berwaldCurvLie_symm_13 hF hy u l z, berwaldCurvLie_symm_13 hF hy u l w] at h2
  rw [berwaldCurvLie_symm_13 hF hy z l w] at h3
  rw [hF.fundamentalTensor_symm hy u (berwaldCurvLie F y w l z)] at h1
  rw [hF.fundamentalTensor_symm hy w (berwaldCurvLie F y z l u)] at h3
  have hzero : FinslerGeometry.fundamentalTensor F y z z = 0 := by linarith
  by_contra hne
  exact (hF.fundamentalTensor_pos hy hne).ne' hzero

end LandsbergAndCovDeriv

end

end Papers.arxiv_2304_01034
