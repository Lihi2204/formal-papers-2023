module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Giorgi, Federico Zullo, "Nonlinear
   and nonlocal models of heat conduction in continuum thermodynamics", arXiv:2312.09892 (v1),
   https://arxiv.org/abs/2312.09892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09892.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Continuum Balance Laws, Nanson Divergence Relations, and Second Law Principles

Section 2 material and spatial kinematics, Piola and Nanson divergence identities, Cauchy momentum
and energy balances, First Law total energy conservation, local and nonlocal formulations of the
Second Law on Gauss--Green domains, and the spatial/material Clausius--Duhem dissipation identities
for Claudio Giorgi and Federico Zullo's *Nonlinear and nonlocal models of heat conduction in
continuum thermodynamics* (`arXiv:2312.09892v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_09892.materialTimeDeriv_comp_motion`: chain rule along $\mathbf{x} =
  \boldsymbol{\chi}(\mathbf{X}, t)$ relating reference and Eulerian material time derivatives.
* `Papers.arxiv_2312_09892.vecGrad3_material_pullback`,
  `Papers.arxiv_2312_09892.gradScalar3_material_pullback`,
  `Papers.arxiv_2312_09892.velocity_gradient_eq`: $\nabla_{\mathrm{R}} \hat{\mathbf{w}} =
  \nabla \mathbf{w}\,\mathbf{F}$, $\nabla_{\mathrm{R}} \hat{f} = \mathbf{F}^T \nabla f$, and
  $\mathbf{L} = \dot{\mathbf{F}} \mathbf{F}^{-1}$ (`\eqref{vel_grad}`).
* `Papers.arxiv_2312_09892.piola_identity`,
  `Papers.arxiv_2312_09892.nanson_divergence_pullback`,
  `Papers.arxiv_2312_09892.nanson_divergence_pushforward`: cofactor divergence identity and
  Nanson's divergence pullback/pushforward formulas (`\eqref{nabla_rel}`).
* `Papers.arxiv_2312_09892.first_law_total_energy`: First Law total energy balance from Cauchy
  momentum (`\eqref{eq:1motion}`) and internal energy (`\eqref{eq:en}`) balances.
* `Papers.arxiv_2312_09892.nonlocal_strong_implies_weak_second_law`: nonlocal strong Second Law
  (`\eqref{strong_II_law}`) implies zero net boundary extra-entropy flow and the nonlocal weak
  Second Law (`\eqref{II_law}`, `\eqref{zeta_k}`) via Gauss--Green integration.
* `Papers.arxiv_2312_09892.spatial_dissipation_identity`,
  `Papers.arxiv_2312_09892.material_dissipation_identity`,
  `Papers.arxiv_2312_09892.local_material_clausius_duhem`: reduced dissipation equations in
  spatial (`\eqref{eq:CD0}`) and material (`\eqref{basic_ent_ineq}`, `\eqref{eq:CD}`) descriptions.

## Source correspondence

* `main.tex` (`arXiv:2312.09892v1`):
  * Section 2 (`main.tex:384-516`): `\eqref{nabla_rel}`, `\eqref{vel_grad}`, `\eqref{eq:1motion}`,
    `\eqref{eq:en}`, `\eqref{loc_eta_ineq}`, `\eqref{strong_ineq}`, `\eqref{II_law}`,
    `\eqref{zeta_k}`, `\eqref{strong_II_law}`, `\eqref{eta_ineq_extra}`, `\eqref{eq:CD0}`,
    `\eqref{basic_ent_ineq}`.
  * Section 3 (`main.tex:520-526`): `\eqref{eq:CD}`.
-/

public section

namespace Papers.arxiv_2312_09892

open MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

/-! ### Section 2 Kinematic Identities (`main.tex:390-403`) -/

/-- Chain rule along a motion $\mathbf{x} = \boldsymbol{\chi}(\mathbf{X}, t)$ (`main.tex:399`):
the reference time derivative of $g(\boldsymbol{\chi}(\mathbf{X}, t), t)$ equals the spatial
material derivative $\partial_t g + (\mathbf{v} \cdot \nabla) g$. -/
theorem materialTimeDeriv_comp_motion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : Vec3 → ℝ → Vec3} {v : Vec3 → ℝ → Vec3} {g : Vec3 → ℝ → E} {X : Vec3} {t : ℝ}
    (hg : DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ g p.1 p.2) (χ X t, t))
    (hχ : DifferentiableAt ℝ (fun s ↦ χ X s) t)
    (hv : v (χ X t) t = deriv (fun s ↦ χ X s) t) :
    deriv (fun s ↦ g (χ X s) s) t = materialTimeDeriv v g (χ X t) t := by
  let G : Vec3 × ℝ → E := fun p ↦ g p.1 p.2
  let γ : ℝ → Vec3 × ℝ := fun s ↦ (χ X s, s)
  have hγ : HasDerivAt γ (deriv (fun s ↦ χ X s) t, 1) t :=
    hχ.hasDerivAt.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (G ∘ γ) (fderiv ℝ G (χ X t, t) (deriv (fun s ↦ χ X s) t, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t hg.hasFDerivAt hγ
  have hg_x : HasFDerivAt (G ∘ fun y : Vec3 ↦ (y, t))
      ((fderiv ℝ G (χ X t, t)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)) (χ X t) :=
    HasFDerivAt.comp (χ X t) hg.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) (χ X t) t)
  have hg_t : HasDerivAt (fun s ↦ g (χ X t) s) (fderiv ℝ G (χ X t, t) (0, 1)) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (χ X t, s)) (0, 1) t :=
      (hasDerivAt_const t (χ X t)).prodMk (hasDerivAt_id t)
    exact HasFDerivAt.comp_hasDerivAt t hg.hasFDerivAt hp
  rw [materialTimeDeriv_def]
  change deriv (G ∘ γ) t = deriv (fun s ↦ g (χ X t) s) t +
    fderiv ℝ (G ∘ fun y : Vec3 ↦ (y, t)) (χ X t) (v (χ X t) t)
  rw [hcomp.deriv, hg_t.deriv, hg_x.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, hv]
  have hsplit : (deriv (fun s ↦ χ X s) t, (1 : ℝ)) =
      (0, (1 : ℝ)) + (deriv (fun s ↦ χ X s) t, (0 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add]

/-- Reference-to-spatial gradient transformation (`main.tex:393`, $\nabla_{\mathrm{R}}
\hat{\mathbf{w}} = \nabla \mathbf{w}\,\mathbf{F}$ and $\nabla \mathbf{w} = \nabla_{\mathrm{R}}
\hat{\mathbf{w}}\,\mathbf{F}^{-1}$ when $\det \mathbf{F} > 0$). -/
theorem vecGrad3_material_pullback {w : Vec3 → Vec3} {χ : Vec3 → Vec3} {X : Vec3}
    (hw : DifferentiableAt ℝ w (χ X)) (hχ : DifferentiableAt ℝ χ X) :
    let F := vecGrad3 χ X
    vecGrad3 (fun Y ↦ w (χ Y)) X = vecGrad3 w (χ X) * F ∧
      (0 < F.det → vecGrad3 w (χ X) = vecGrad3 (fun Y ↦ w (χ Y)) X * F⁻¹) := by
  have h1 : vecGrad3 (fun Y ↦ w (χ Y)) X = vecGrad3 w (χ X) * vecGrad3 χ X := by
    ext i K
    rw [vecGrad3_apply, Matrix.mul_apply]
    have hwi : DifferentiableAt ℝ (fun x ↦ w x i) (χ X) :=
      (differentiableAt_coord3 i (w (χ X))).comp (χ X) hw
    rw [partialScalar3_comp_vec3 hwi hχ K]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vecGrad3_apply w]
  refine ⟨h1, fun hJ ↦ ?_⟩
  have hunit : IsUnit (vecGrad3 χ X).det := (ne_of_gt hJ).isUnit
  rw [h1, mul_assoc, Matrix.mul_nonsing_inv (vecGrad3 χ X) hunit, mul_one]

/-- Scalar gradient pullback $\nabla_{\mathrm{R}}(f \circ \boldsymbol{\chi}) =
\mathbf{F}^T \nabla f$ (`main.tex:512`). -/
theorem gradScalar3_material_pullback {f : Vec3 → ℝ} {χ : Vec3 → Vec3} {X : Vec3}
    (hf : DifferentiableAt ℝ f (χ X)) (hχ : DifferentiableAt ℝ χ X) :
    gradScalar3 (fun Y ↦ f (χ Y)) X = matAct (vecGrad3 χ X)ᵀ (gradScalar3 f (χ X)) := by
  ext K
  rw [gradScalar3_apply, partialScalar3_comp_vec3 hf hχ K, matAct_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, gradScalar3_apply, mul_comm]

/-- Velocity gradient relation $\mathbf{L} = \dot{\mathbf{F}} \mathbf{F}^{-1}$ (`main.tex:401`,
`\eqref{vel_grad}`): when $\mathbf{v}(\boldsymbol{\chi}(\mathbf{X}, t), t) = \partial_t
\boldsymbol{\chi}(\mathbf{X}, t)$, $\nabla \mathbf{v} = \dot{\mathbf{F}} \mathbf{F}^{-1}$. -/
theorem velocity_gradient_eq {χ : Vec3 → ℝ → Vec3} {v : Vec3 → ℝ → Vec3} {X : Vec3} {t : ℝ}
    (hχ_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ χ p.1 p.2) (X, t))
    (hv_diff : DifferentiableAt ℝ (fun x ↦ v x t) (χ X t))
    (hv_eq : ∀ Y, v (χ Y t) t = deriv (fun s ↦ χ Y s) t)
    (hJ : 0 < (vecGrad3 (fun Y ↦ χ Y t) X).det) :
    let F := fun s ↦ vecGrad3 (fun Y ↦ χ Y s) X
    let Fdot := Matrix.of fun i K ↦ deriv (fun s ↦ F s i K) t
    vecGrad3 (fun x ↦ v x t) (χ X t) = Fdot * (F t)⁻¹ := by
  let C : Vec3 × ℝ → Vec3 := fun p ↦ χ p.1 p.2
  have h1 : DifferentiableAt ℝ C (X, t) := hχ_C2.differentiableAt (by simp)
  have hχ_X : DifferentiableAt ℝ (fun Y ↦ χ Y t) X := by
    have hcomp : HasFDerivAt (C ∘ fun Y : Vec3 ↦ (Y, t))
        ((fderiv ℝ C (X, t)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)) X :=
      HasFDerivAt.comp X h1.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) X t)
    exact hcomp.differentiableAt
  have hchain := (vecGrad3_material_pullback hv_diff hχ_X).2 hJ
  rw [hchain]
  congr 1
  ext i K
  rw [vecGrad3_apply]
  have hopen : ∀ᶠ p in nhds (X, t), DifferentiableAt ℝ C p :=
    (hχ_C2.eventually (by simp)).mp
      (Filter.Eventually.of_forall fun p hp ↦ hp.differentiableAt (by simp))
  have hnhds : ∀ᶠ Y in nhds X, DifferentiableAt ℝ C (Y, t) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hopen
  have hev : (fun Y ↦ v (χ Y t) t i) =ᶠ[nhds X] fun Y ↦ deriv (fun s ↦ χ Y s i) t := by
    filter_upwards [hnhds] with Y hY
    rw [hv_eq Y]
    have hYt : DifferentiableAt ℝ (fun s ↦ χ Y s) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (Y, s)) (0, 1) t :=
        (hasDerivAt_const t Y).prodMk (hasDerivAt_id t)
      exact (HasFDerivAt.comp_hasDerivAt t hY.hasFDerivAt hp).differentiableAt
    have hcoord : HasDerivAt (fun s ↦ χ Y s i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i) (deriv (fun s ↦ χ Y s) t)) t :=
      (hasFDerivAt_coord3 i (χ Y t)).comp_hasDerivAt t hYt.hasDerivAt
    exact hcoord.deriv.symm
  rw [partialScalar3_def, hev.fderiv_eq, ← partialScalar3_def]
  have hχi_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ χ p.1 p.2 i) (X, t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (X, t) hχ_C2
  have hcomm := @partialScalar3_deriv_comm (fun Y s ↦ χ Y s i) X t hχi_C2 K
  simpa only [Matrix.of_apply, vecGrad3_apply] using hcomm

private lemma partialScalar3_cross_det {a b : Vec3 → ℝ} {X : Vec3}
    (ha : ∀ K : Fin 3, DifferentiableAt ℝ (partialScalar3 K a) X)
    (hb : ∀ K : Fin 3, DifferentiableAt ℝ (partialScalar3 K b) X)
    (hca : ∀ K L : Fin 3, partialScalar3 K (partialScalar3 L a) X =
      partialScalar3 L (partialScalar3 K a) X)
    (hcb : ∀ K L : Fin 3, partialScalar3 K (partialScalar3 L b) X =
      partialScalar3 L (partialScalar3 K b) X) :
    partialScalar3 0 (fun Y ↦ partialScalar3 1 a Y * partialScalar3 2 b Y -
        partialScalar3 2 a Y * partialScalar3 1 b Y) X +
      partialScalar3 1 (fun Y ↦ partialScalar3 2 a Y * partialScalar3 0 b Y -
        partialScalar3 0 a Y * partialScalar3 2 b Y) X +
      partialScalar3 2 (fun Y ↦ partialScalar3 0 a Y * partialScalar3 1 b Y -
        partialScalar3 1 a Y * partialScalar3 0 b Y) X = 0 := by
  have sub_mul_deriv : ∀ K L M : Fin 3,
      partialScalar3 K (fun Y ↦ partialScalar3 L a Y * partialScalar3 M b Y -
        partialScalar3 M a Y * partialScalar3 L b Y) X =
        (partialScalar3 K (partialScalar3 L a) X * partialScalar3 M b X +
          partialScalar3 L a X * partialScalar3 K (partialScalar3 M b) X) -
        (partialScalar3 K (partialScalar3 M a) X * partialScalar3 L b X +
          partialScalar3 M a X * partialScalar3 K (partialScalar3 L b) X) := by
    intro K L M
    have h1 := partialScalar3_sub K
      (f := fun Y ↦ partialScalar3 L a Y * partialScalar3 M b Y)
      (g := fun Y ↦ partialScalar3 M a Y * partialScalar3 L b Y)
      ((ha L).mul (hb M)) ((ha M).mul (hb L))
    rw [h1, partialScalar3_mul K (ha L) (hb M), partialScalar3_mul K (ha M) (hb L)]
  rw [sub_mul_deriv 0 1 2, sub_mul_deriv 1 2 0, sub_mul_deriv 2 0 1,
    hca 1 0, hca 2 0, hca 2 1, hcb 1 0, hcb 2 0, hcb 2 1]
  ring

private lemma adjugate_vecGrad3_entries (χ : Vec3 → Vec3) (Y : Vec3) :
    (vecGrad3 χ Y).adjugate 0 0 =
      partialScalar3 1 (fun Z ↦ χ Z 1) Y * partialScalar3 2 (fun Z ↦ χ Z 2) Y -
        partialScalar3 2 (fun Z ↦ χ Z 1) Y * partialScalar3 1 (fun Z ↦ χ Z 2) Y ∧
    (vecGrad3 χ Y).adjugate 1 0 =
      partialScalar3 2 (fun Z ↦ χ Z 1) Y * partialScalar3 0 (fun Z ↦ χ Z 2) Y -
        partialScalar3 0 (fun Z ↦ χ Z 1) Y * partialScalar3 2 (fun Z ↦ χ Z 2) Y ∧
    (vecGrad3 χ Y).adjugate 2 0 =
      partialScalar3 0 (fun Z ↦ χ Z 1) Y * partialScalar3 1 (fun Z ↦ χ Z 2) Y -
        partialScalar3 1 (fun Z ↦ χ Z 1) Y * partialScalar3 0 (fun Z ↦ χ Z 2) Y ∧
    (vecGrad3 χ Y).adjugate 0 1 =
      partialScalar3 1 (fun Z ↦ χ Z 2) Y * partialScalar3 2 (fun Z ↦ χ Z 0) Y -
        partialScalar3 2 (fun Z ↦ χ Z 2) Y * partialScalar3 1 (fun Z ↦ χ Z 0) Y ∧
    (vecGrad3 χ Y).adjugate 1 1 =
      partialScalar3 2 (fun Z ↦ χ Z 2) Y * partialScalar3 0 (fun Z ↦ χ Z 0) Y -
        partialScalar3 0 (fun Z ↦ χ Z 2) Y * partialScalar3 2 (fun Z ↦ χ Z 0) Y ∧
    (vecGrad3 χ Y).adjugate 2 1 =
      partialScalar3 0 (fun Z ↦ χ Z 2) Y * partialScalar3 1 (fun Z ↦ χ Z 0) Y -
        partialScalar3 1 (fun Z ↦ χ Z 2) Y * partialScalar3 0 (fun Z ↦ χ Z 0) Y ∧
    (vecGrad3 χ Y).adjugate 0 2 =
      partialScalar3 1 (fun Z ↦ χ Z 0) Y * partialScalar3 2 (fun Z ↦ χ Z 1) Y -
        partialScalar3 2 (fun Z ↦ χ Z 0) Y * partialScalar3 1 (fun Z ↦ χ Z 1) Y ∧
    (vecGrad3 χ Y).adjugate 1 2 =
      partialScalar3 2 (fun Z ↦ χ Z 0) Y * partialScalar3 0 (fun Z ↦ χ Z 1) Y -
        partialScalar3 0 (fun Z ↦ χ Z 0) Y * partialScalar3 2 (fun Z ↦ χ Z 1) Y ∧
    (vecGrad3 χ Y).adjugate 2 2 =
      partialScalar3 0 (fun Z ↦ χ Z 0) Y * partialScalar3 1 (fun Z ↦ χ Z 1) Y -
        partialScalar3 1 (fun Z ↦ χ Z 0) Y * partialScalar3 0 (fun Z ↦ χ Z 1) Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.adjugate_fin_three]
  · simp [Matrix.adjugate_fin_three]; ring
  · simp [Matrix.adjugate_fin_three]
  · simp [Matrix.adjugate_fin_three]; ring
  · simp [Matrix.adjugate_fin_three]; ring
  · simp [Matrix.adjugate_fin_three]; ring
  · simp [Matrix.adjugate_fin_three]
  · simp [Matrix.adjugate_fin_three]; ring
  · simp [Matrix.adjugate_fin_three]

/-- **Piola identity** $\sum_{K=0}^2 \partial_{X_K} (\mathrm{adj}(\mathbf{F})_{Ki}) = 0$ for any
$C^2$ deformation $\boldsymbol{\chi}$: the reference divergence of the cofactor matrix vanishes
identically. -/
theorem piola_identity {χ : Vec3 → Vec3} {X : Vec3} (hχ : ContDiffAt ℝ 2 χ X) (i : Fin 3) :
    ∑ K : Fin 3, partialScalar3 K (fun Y ↦ (vecGrad3 χ Y).adjugate K i) X = 0 := by
  have hcoord : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun Y ↦ χ Y j) X := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp X hχ
  have hp_diff : ∀ j K : Fin 3, DifferentiableAt ℝ (partialScalar3 K (fun Y ↦ χ Y j)) X := by
    intro j K
    rw [funext (partialScalar3_def K (fun Y ↦ χ Y j))]
    exact ((hcoord j).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single K 1)).differentiableAt
  have hcomm : ∀ j K L : Fin 3,
      partialScalar3 K (partialScalar3 L (fun Y ↦ χ Y j)) X =
        partialScalar3 L (partialScalar3 K (fun Y ↦ χ Y j)) X :=
    fun j K L ↦ partialScalar3_comm (hcoord j) K L
  fin_cases i
  · rw [Fin.sum_univ_three]
    change partialScalar3 0 (fun Y ↦ (vecGrad3 χ Y).adjugate 0 0) X +
      partialScalar3 1 (fun Y ↦ (vecGrad3 χ Y).adjugate 1 0) X +
      partialScalar3 2 (fun Y ↦ (vecGrad3 χ Y).adjugate 2 0) X = 0
    rw [show (fun Y ↦ (vecGrad3 χ Y).adjugate 0 0) = _ from
          funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).1,
        show (fun Y ↦ (vecGrad3 χ Y).adjugate 1 0) = _ from
          funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.1,
        show (fun Y ↦ (vecGrad3 χ Y).adjugate 2 0) = _ from
          funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.1]
    exact partialScalar3_cross_det (hp_diff 1) (hp_diff 2) (hcomm 1) (hcomm 2)
  · rw [Fin.sum_univ_three]
    change partialScalar3 0 (fun Y ↦ (vecGrad3 χ Y).adjugate 0 1) X +
      partialScalar3 1 (fun Y ↦ (vecGrad3 χ Y).adjugate 1 1) X +
      partialScalar3 2 (fun Y ↦ (vecGrad3 χ Y).adjugate 2 1) X = 0
    rw [show (fun Y ↦ (vecGrad3 χ Y).adjugate 0 1) = _ from
          funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.2.1,
        show (fun Y ↦ (vecGrad3 χ Y).adjugate 1 1) = _ from
          funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.2.2.1,
        show (fun Y ↦ (vecGrad3 χ Y).adjugate 2 1) = _ from
          funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.2.2.2.1]
    exact partialScalar3_cross_det (hp_diff 2) (hp_diff 0) (hcomm 2) (hcomm 0)
  · rw [Fin.sum_univ_three]
    change partialScalar3 0 (fun Y ↦ (vecGrad3 χ Y).adjugate 0 2) X +
      partialScalar3 1 (fun Y ↦ (vecGrad3 χ Y).adjugate 1 2) X +
      partialScalar3 2 (fun Y ↦ (vecGrad3 χ Y).adjugate 2 2) X = 0
    rw [show (fun Y ↦ (vecGrad3 χ Y).adjugate 0 2) = _ from
          funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.2.2.2.2.1,
        show (fun Y ↦ (vecGrad3 χ Y).adjugate 1 2) = _ from
          funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.2.2.2.2.2.1,
        show (fun Y ↦ (vecGrad3 χ Y).adjugate 2 2) = _ from
          funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.2.2.2.2.2.2]
    exact partialScalar3_cross_det (hp_diff 0) (hp_diff 1) (hcomm 0) (hcomm 1)

private lemma continuousAt_det_vecGrad3 {χ : Vec3 → Vec3} {X : Vec3} (hχ : ContDiffAt ℝ 2 χ X) :
    ContinuousAt (fun Y ↦ (vecGrad3 χ Y).det) X := by
  have hcoord : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun Y ↦ χ Y j) X := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp X hχ
  have hp_cont : ∀ j K : Fin 3, ContinuousAt (fun Y ↦ vecGrad3 χ Y j K) X := by
    intro j K
    have hfn : (fun Y ↦ vecGrad3 χ Y j K) =
        fun Y ↦ fderiv ℝ (fun Z ↦ χ Z j) Y (EuclideanSpace.single K 1) := by
      ext Y; rw [vecGrad3_apply, partialScalar3_def]
    rw [hfn]
    exact ((hcoord j).hasFDerivAt_fderiv_apply le_rfl
      (EuclideanSpace.single K 1)).differentiableAt.continuousAt
  have hdet_eq : (fun Y ↦ (vecGrad3 χ Y).det) = fun Y ↦
      vecGrad3 χ Y 0 0 * (vecGrad3 χ Y 1 1 * vecGrad3 χ Y 2 2 -
        vecGrad3 χ Y 1 2 * vecGrad3 χ Y 2 1) -
      vecGrad3 χ Y 0 1 * (vecGrad3 χ Y 1 0 * vecGrad3 χ Y 2 2 -
        vecGrad3 χ Y 1 2 * vecGrad3 χ Y 2 0) +
      vecGrad3 χ Y 0 2 * (vecGrad3 χ Y 1 0 * vecGrad3 χ Y 2 1 -
        vecGrad3 χ Y 1 1 * vecGrad3 χ Y 2 0) := by
    ext Y
    rw [Matrix.det_fin_three]
    ring
  rw [hdet_eq]
  fun_prop (disch := solve | exact hp_cont _ _)

/-- **Nanson divergence pullback** (`main.tex:396`, `\eqref{nabla_rel}`$_2$): for any $C^2$
deformation $\boldsymbol{\chi}$ with $J = \det \mathbf{F} > 0$ at $\mathbf{X}$ and differentiable
spatial vector field $\mathbf{w}$, $\nabla \cdot \mathbf{w}(\boldsymbol{\chi}(\mathbf{X})) =
J^{-1} \nabla_{\mathrm{R}} \cdot (J \mathbf{F}^{-1} \hat{\mathbf{w}})(\mathbf{X})$. -/
theorem nanson_divergence_pullback {χ : Vec3 → Vec3} {w : Vec3 → Vec3} {X : Vec3}
    (hχ : ContDiffAt ℝ 2 χ X)
    (hw : DifferentiableAt ℝ w (χ X))
    (hJ : 0 < (vecGrad3 χ X).det) :
    let J := fun Y ↦ (vecGrad3 χ Y).det
    divVec3 w (χ X) =
      (J X)⁻¹ * divVec3 (fun Y ↦ piolaPullback (vecGrad3 χ Y) (w (χ Y))) X := by
  intro J
  have hχ1 : DifferentiableAt ℝ χ X := hχ.differentiableAt (by simp)
  have hcoord : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun Y ↦ χ Y j) X := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp X hχ
  have hp_diff : ∀ j K : Fin 3, DifferentiableAt ℝ (partialScalar3 K (fun Y ↦ χ Y j)) X := by
    intro j K
    rw [funext (partialScalar3_def K (fun Y ↦ χ Y j))]
    exact ((hcoord j).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single K 1)).differentiableAt
  have hadj_diff : ∀ K i : Fin 3, DifferentiableAt ℝ (fun Y ↦ (vecGrad3 χ Y).adjugate K i) X := by
    have h00 : DifferentiableAt ℝ (fun Y ↦ (vecGrad3 χ Y).adjugate 0 0) X := by
      rw [funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).1]
      exact ((hp_diff 1 1).mul (hp_diff 2 2)).sub ((hp_diff 1 2).mul (hp_diff 2 1))
    have h10 : DifferentiableAt ℝ (fun Y ↦ (vecGrad3 χ Y).adjugate 1 0) X := by
      rw [funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.1]
      exact ((hp_diff 1 2).mul (hp_diff 2 0)).sub ((hp_diff 1 0).mul (hp_diff 2 2))
    have h20 : DifferentiableAt ℝ (fun Y ↦ (vecGrad3 χ Y).adjugate 2 0) X := by
      rw [funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.1]
      exact ((hp_diff 1 0).mul (hp_diff 2 1)).sub ((hp_diff 1 1).mul (hp_diff 2 0))
    have h01 : DifferentiableAt ℝ (fun Y ↦ (vecGrad3 χ Y).adjugate 0 1) X := by
      rw [funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.2.1]
      exact ((hp_diff 2 1).mul (hp_diff 0 2)).sub ((hp_diff 2 2).mul (hp_diff 0 1))
    have h11 : DifferentiableAt ℝ (fun Y ↦ (vecGrad3 χ Y).adjugate 1 1) X := by
      rw [funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.2.2.1]
      exact ((hp_diff 2 2).mul (hp_diff 0 0)).sub ((hp_diff 2 0).mul (hp_diff 0 2))
    have h21 : DifferentiableAt ℝ (fun Y ↦ (vecGrad3 χ Y).adjugate 2 1) X := by
      rw [funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.2.2.2.1]
      exact ((hp_diff 2 0).mul (hp_diff 0 1)).sub ((hp_diff 2 1).mul (hp_diff 0 0))
    have h02 : DifferentiableAt ℝ (fun Y ↦ (vecGrad3 χ Y).adjugate 0 2) X := by
      rw [funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.2.2.2.2.1]
      exact ((hp_diff 0 1).mul (hp_diff 1 2)).sub ((hp_diff 0 2).mul (hp_diff 1 1))
    have h12 : DifferentiableAt ℝ (fun Y ↦ (vecGrad3 χ Y).adjugate 1 2) X := by
      rw [funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.2.2.2.2.2.1]
      exact ((hp_diff 0 2).mul (hp_diff 1 0)).sub ((hp_diff 0 0).mul (hp_diff 1 2))
    have h22 : DifferentiableAt ℝ (fun Y ↦ (vecGrad3 χ Y).adjugate 2 2) X := by
      rw [funext fun Y ↦ (adjugate_vecGrad3_entries χ Y).2.2.2.2.2.2.2.2]
      exact ((hp_diff 0 0).mul (hp_diff 1 1)).sub ((hp_diff 0 1).mul (hp_diff 1 0))
    intro K i
    fin_cases K <;> fin_cases i
    · exact h00
    · exact h01
    · exact h02
    · exact h10
    · exact h11
    · exact h12
    · exact h20
    · exact h21
    · exact h22
  have hF_pos : ∀ᶠ Y in nhds X, (vecGrad3 χ Y).det ≠ 0 :=
    (continuousAt_det_vecGrad3 hχ).eventually_ne (ne_of_gt hJ)
  have hpiola_eq : ∀ K : Fin 3,
      (fun Y ↦ piolaPullback (vecGrad3 χ Y) (w (χ Y)) K) =ᶠ[nhds X]
        fun Y ↦ ∑ i : Fin 3, (vecGrad3 χ Y).adjugate K i * w (χ Y) i := by
    intro K
    filter_upwards [hF_pos] with Y hY
    rw [piolaPullback_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    field_simp [hY]
  have hw_comp_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun Y ↦ w (χ Y) i) X := fun i ↦
    ((differentiableAt_coord3 i (w (χ X))).comp (χ X) hw).comp X hχ1
  have hdiv_rhs :
      divVec3 (fun Y ↦ piolaPullback (vecGrad3 χ Y) (w (χ Y))) X =
        ∑ K : Fin 3, ∑ i : Fin 3,
          (partialScalar3 K (fun Y ↦ (vecGrad3 χ Y).adjugate K i) X * w (χ X) i +
            (vecGrad3 χ X).adjugate K i * partialScalar3 K (fun Y ↦ w (χ Y) i) X) := by
    rw [divVec3_apply]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [partialScalar3_def, (hpiola_eq K).fderiv_eq, ← partialScalar3_def]
    have hsum := partialScalar3_sum Finset.univ
      (f := fun i Y ↦ (vecGrad3 χ Y).adjugate K i * w (χ Y) i)
      K (fun i _ ↦ (hadj_diff K i).mul (hw_comp_diff i))
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact partialScalar3_mul K (hadj_diff K i) (hw_comp_diff i)
  rw [hdiv_rhs, Finset.sum_comm]
  have hsum_split :
      (∑ i : Fin 3, ∑ K : Fin 3,
        (partialScalar3 K (fun Y ↦ (vecGrad3 χ Y).adjugate K i) X * w (χ X) i +
          (vecGrad3 χ X).adjugate K i * partialScalar3 K (fun Y ↦ w (χ Y) i) X)) =
      (∑ i : Fin 3, (∑ K : Fin 3,
          partialScalar3 K (fun Y ↦ (vecGrad3 χ Y).adjugate K i) X) * w (χ X) i) +
      (∑ i : Fin 3, ∑ K : Fin 3,
          (vecGrad3 χ X).adjugate K i * partialScalar3 K (fun Y ↦ w (χ Y) i) X) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  rw [hsum_split]
  simp only [piola_identity hχ, zero_mul, Finset.sum_const_zero, zero_add]
  have hchain : ∀ i K : Fin 3,
      partialScalar3 K (fun Y ↦ w (χ Y) i) X =
        ∑ j : Fin 3, partialScalar3 j (fun x ↦ w x i) (χ X) * vecGrad3 χ X j K :=
    fun i K ↦ partialScalar3_comp_vec3 ((differentiableAt_coord3 i (w (χ X))).comp (χ X) hw) hχ1 K
  have hadj_mul : vecGrad3 χ X * (vecGrad3 χ X).adjugate = (J X) • (1 : Mat3) :=
    Matrix.mul_adjugate (vecGrad3 χ X)
  have hcalc :
      (∑ i : Fin 3, ∑ K : Fin 3,
        (vecGrad3 χ X).adjugate K i * partialScalar3 K (fun Y ↦ w (χ Y) i) X) =
      J X * divVec3 w (χ X) := by
    simp_rw [hchain, Finset.mul_sum]
    have hswap :
        (∑ i : Fin 3, ∑ K : Fin 3, ∑ j : Fin 3,
          (vecGrad3 χ X).adjugate K i *
            (partialScalar3 j (fun x ↦ w x i) (χ X) * vecGrad3 χ X j K)) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          partialScalar3 j (fun x ↦ w x i) (χ X) *
            (∑ K : Fin 3, vecGrad3 χ X j K * (vecGrad3 χ X).adjugate K i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      ring
    rw [hswap]
    have hentry : ∀ j i : Fin 3,
        (∑ K : Fin 3, vecGrad3 χ X j K * (vecGrad3 χ X).adjugate K i) =
          if j = i then J X else 0 := by
      intro j i
      have := congrArg (fun M : Mat3 ↦ M j i) hadj_mul
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    simp_rw [hentry]
    simp [divVec3_apply, Finset.mul_sum, mul_comm]
  rw [hcalc]
  have hJne : J X ≠ 0 := ne_of_gt hJ
  field_simp [hJne]

/-- **Nanson divergence pushforward** (`main.tex:396`, `\eqref{nabla_rel}`$_1$): for any $C^2$
deformation $\boldsymbol{\chi}$ with $J = \det \mathbf{F} > 0$ at $\mathbf{X}$ and local inverse
$\boldsymbol{\chi}^{-1}$ satisfying $\boldsymbol{\chi}^{-1}(\boldsymbol{\chi}(\mathbf{Y})) =
\mathbf{Y}$ near $\mathbf{X}$, $\nabla_{\mathrm{R}} \cdot \hat{\mathbf{w}}(\mathbf{X}) =
J \nabla \cdot (J^{-1} \mathbf{F} \mathbf{w})(\boldsymbol{\chi}(\mathbf{X}))$. -/
theorem nanson_divergence_pushforward {χ χ_inv : Vec3 → Vec3} {w : Vec3 → Vec3} {X : Vec3}
    (hχ : ContDiffAt ℝ 2 χ X)
    (hleft_inv : ∀ᶠ Y in nhds X, χ_inv (χ Y) = Y)
    (hpush_diff : DifferentiableAt ℝ
      (fun x ↦ ((vecGrad3 χ (χ_inv x)).det)⁻¹ • matAct (vecGrad3 χ (χ_inv x)) (w x)) (χ X))
    (hJ : 0 < (vecGrad3 χ X).det) :
    let F := fun Y ↦ vecGrad3 χ Y
    let J := fun Y ↦ (F Y).det
    divVec3 (fun Y ↦ w (χ Y)) X =
      J X * divVec3 (fun x ↦ (J (χ_inv x))⁻¹ • matAct (F (χ_inv x)) (w x)) (χ X) := by
  have hnanson := nanson_divergence_pullback hχ hpush_diff hJ
  have hJne : (vecGrad3 χ X).det ≠ 0 := ne_of_gt hJ
  have hF_pos : ∀ᶠ Y in nhds X, (vecGrad3 χ Y).det ≠ 0 :=
    (continuousAt_det_vecGrad3 hχ).eventually_ne hJne
  have hev : ∀ K : Fin 3,
      (fun Y ↦ piolaPullback (vecGrad3 χ Y)
        (((vecGrad3 χ (χ_inv (χ Y))).det)⁻¹ •
          matAct (vecGrad3 χ (χ_inv (χ Y))) (w (χ Y))) K) =ᶠ[nhds X]
      fun Y ↦ w (χ Y) K := by
    intro K
    filter_upwards [hF_pos, hleft_inv] with Y hY hinv
    rw [hinv, piolaPullback_def, matAct_smul_right, smul_smul, mul_inv_cancel₀ hY, one_smul,
      ← matAct_mul, Matrix.nonsing_inv_mul (vecGrad3 χ Y) hY.isUnit, matAct_one]
  have hdiv_eq :
      divVec3 (fun Y ↦ piolaPullback (vecGrad3 χ Y)
        (((vecGrad3 χ (χ_inv (χ Y))).det)⁻¹ •
          matAct (vecGrad3 χ (χ_inv (χ Y))) (w (χ Y)))) X =
      divVec3 (fun Y ↦ w (χ Y)) X := by
    rw [divVec3_apply, divVec3_apply]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [partialScalar3_def, (hev K).fderiv_eq, ← partialScalar3_def]
  change divVec3 (fun Y ↦ w (χ Y)) X = (vecGrad3 χ X).det *
    divVec3 (fun x ↦ ((vecGrad3 χ (χ_inv x)).det)⁻¹ •
      matAct (vecGrad3 χ (χ_inv x)) (w x)) (χ X)
  rw [hnanson, hdiv_eq, ← mul_assoc, mul_inv_cancel₀ hJne, one_mul]

/-! ### Section 2 Thermodynamic Balance Laws and Second Law Identities (`main.tex:406-516`) -/

/-- Product rule $\nabla \cdot (\mathbf{T}^T \mathbf{v}) = (\nabla \cdot \mathbf{T}) \cdot
\mathbf{v} + \mathbf{T} \cdot \nabla \mathbf{v}$ used in deriving the First Law total energy
balance (`main.tex:414`). -/
lemma divVec3_matAct_transpose {T : Vec3 → Mat3} {v : Vec3 → Vec3} {x : Vec3}
    (hT : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ T y i j) x)
    (hv : DifferentiableAt ℝ v x) :
    divVec3 (fun y ↦ matAct (T y)ᵀ (v y)) x =
      ⟪divMat3 T x, v x⟫_ℝ + frobeniusInner (T x) (vecGrad3 v x) := by
  have hvi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ v y i) x := fun i ↦
    (differentiableAt_coord3 i (v x)).comp x hv
  rw [divVec3_apply]
  have hterm : ∀ j : Fin 3,
      partialScalar3 j (fun y ↦ matAct (T y)ᵀ (v y) j) x =
        ∑ i : Fin 3, (partialScalar3 j (fun y ↦ T y i j) x * v x i +
          T x i j * partialScalar3 j (fun y ↦ v y i) x) := by
    intro j
    have hfn : (fun y ↦ matAct (T y)ᵀ (v y) j) = fun y ↦ ∑ i : Fin 3, T y i j * v y i := by
      ext y; simp [matAct_apply, Matrix.transpose_apply]
    rw [hfn, partialScalar3_sum Finset.univ
      (f := fun i y ↦ T y i j * v y i) j (fun i _ ↦ (hT i j).mul (hvi i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact partialScalar3_mul j (hT i j) (hvi i)
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, divMat3_apply,
    frobeniusInner_eq_sum, vecGrad3_apply, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **First Law of continuum thermodynamics (total energy balance)** (`main.tex:408-415`):
combining Cauchy's linear momentum balance $\rho \dot{\mathbf{v}} = \nabla \cdot \mathbf{T} +
\rho \mathbf{b}$ (`\eqref{eq:1motion}`), symmetric Cauchy stress $\mathbf{T}^T = \mathbf{T}$, and
the internal energy balance $\rho \dot{\varepsilon} = \mathbf{T} \cdot \mathbf{L} - \nabla \cdot
\mathbf{q} + \rho r$ (`\eqref{eq:en}`) yields
$\rho (\tfrac{1}{2} |\mathbf{v}|^2 + \varepsilon)^{\cdot} = -\nabla \cdot (\mathbf{q} - \mathbf{T}
\mathbf{v}) + \rho (\mathbf{b} \cdot \mathbf{v} + r)$. -/
theorem first_law_total_energy {ρ : Vec3 → ℝ → ℝ} {v q b : Vec3 → ℝ → Vec3}
    {T : Vec3 → ℝ → Mat3} {ε r : Vec3 → ℝ → ℝ} {x : Vec3} {t : ℝ}
    (hv_t : DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hv_x : DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hε_t : DifferentiableAt ℝ (fun s ↦ ε x s) t)
    (hε_x : DifferentiableAt ℝ (fun y ↦ ε y t) x)
    (hT_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ T y t i j) x)
    (hq_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ q y t j) x)
    (hT_symm : ∀ y, (T y t).IsSymm)
    (hmom : ρ x t • materialTimeDeriv v v x t = divMat3 (fun y ↦ T y t) x + ρ x t • b x t)
    (hen : ρ x t * materialTimeDeriv v ε x t =
      frobeniusInner (T x t) (vecGrad3 (fun y ↦ v y t) x) -
        divVec3 (fun y ↦ q y t) x + ρ x t * r x t) :
    ρ x t * materialTimeDeriv v (fun y s ↦ (2 : ℝ)⁻¹ * ‖v y s‖ ^ 2 + ε y s) x t =
      -divVec3 (fun y ↦ q y t - matAct (T y t) (v y t)) x +
        ρ x t * (⟪b x t, v x t⟫_ℝ + r x t) := by
  have hke_t : HasDerivAt (fun s ↦ (2 : ℝ)⁻¹ * ‖v x s‖ ^ 2)
      ⟪v x t, deriv (fun s ↦ v x s) t⟫_ℝ t := by
    have hnorm : (fun s ↦ (2 : ℝ)⁻¹ * ‖v x s‖ ^ 2) = fun s ↦ (2 : ℝ)⁻¹ * ⟪v x s, v x s⟫_ℝ := by
      ext s; rw [real_inner_self_eq_norm_sq]
    rw [hnorm]
    have hinner := hv_t.hasDerivAt.inner ℝ hv_t.hasDerivAt
    have hmul := hinner.const_mul (2 : ℝ)⁻¹
    convert hmul using 1
    rw [real_inner_comm (deriv (fun s ↦ v x s) t) (v x t)]
    ring
  have hke_x_fderiv :
      fderiv ℝ (fun y ↦ (2 : ℝ)⁻¹ * ‖v y t‖ ^ 2) x (v x t) =
        ⟪v x t, fderiv ℝ (fun y ↦ v y t) x (v x t)⟫_ℝ := by
    have hnorm : (fun y ↦ (2 : ℝ)⁻¹ * ‖v y t‖ ^ 2) = fun y ↦ (2 : ℝ)⁻¹ * ⟪v y t, v y t⟫_ℝ := by
      ext y; rw [real_inner_self_eq_norm_sq]
    rw [hnorm]
    have hmul := (hv_x.hasFDerivAt.inner ℝ hv_x.hasFDerivAt).const_mul (2 : ℝ)⁻¹
    rw [hmul.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, smul_eq_mul]
    rw [real_inner_comm (fderiv ℝ (fun y ↦ v y t) x (v x t)) (v x t)]
    ring
  have hmat_sum :
      materialTimeDeriv v (fun y s ↦ (2 : ℝ)⁻¹ * ‖v y s‖ ^ 2 + ε y s) x t =
        ⟪materialTimeDeriv v v x t, v x t⟫_ℝ + materialTimeDeriv v ε x t := by
    have hd_sum : HasDerivAt (fun s ↦ (2 : ℝ)⁻¹ * ‖v x s‖ ^ 2 + ε x s)
        (⟪v x t, deriv (fun s ↦ v x s) t⟫_ℝ + deriv (fun s ↦ ε x s) t) t :=
      hke_t.add hε_t.hasDerivAt
    have hke_diff : DifferentiableAt ℝ (fun y ↦ (2 : ℝ)⁻¹ * ‖v y t‖ ^ 2) x := by
      have hnorm : (fun y ↦ (2 : ℝ)⁻¹ * ‖v y t‖ ^ 2) =
          fun y ↦ (2 : ℝ)⁻¹ * ⟪v y t, v y t⟫_ℝ := by
        ext y; rw [real_inner_self_eq_norm_sq]
      rw [hnorm]
      exact ((hv_x.hasFDerivAt.inner ℝ hv_x.hasFDerivAt).const_mul (2 : ℝ)⁻¹).differentiableAt
    have hfd_sum : HasFDerivAt (fun y ↦ (2 : ℝ)⁻¹ * ‖v y t‖ ^ 2 + ε y t)
        (fderiv ℝ (fun y ↦ (2 : ℝ)⁻¹ * ‖v y t‖ ^ 2) x + fderiv ℝ (fun y ↦ ε y t) x) x :=
      hke_diff.hasFDerivAt.add hε_x.hasFDerivAt
    rw [materialTimeDeriv_def, hd_sum.deriv, hfd_sum.fderiv, add_apply, hke_x_fderiv,
      materialTimeDeriv_def, materialTimeDeriv_def, inner_add_left]
    rw [real_inner_comm (v x t) (deriv (fun s ↦ v x s) t),
      real_inner_comm (v x t) (fderiv ℝ (fun y ↦ v y t) x (v x t))]
    ring
  have hmom_dot : ρ x t * ⟪materialTimeDeriv v v x t, v x t⟫_ℝ =
      ⟪divMat3 (fun y ↦ T y t) x, v x t⟫_ℝ + ρ x t * ⟪b x t, v x t⟫_ℝ := by
    have := congrArg (fun u ↦ ⟪u, v x t⟫_ℝ) hmom
    simpa [inner_add_left, real_inner_smul_left] using this
  have hvk_diff : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ v y t k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x hv_x
  have hdiv_sub :
      divVec3 (fun y ↦ q y t - matAct (T y t) (v y t)) x =
        divVec3 (fun y ↦ q y t) x -
          (⟪divMat3 (fun y ↦ T y t) x, v x t⟫_ℝ +
            frobeniusInner (T x t) (vecGrad3 (fun y ↦ v y t) x)) := by
    have hTv_eq : (fun y ↦ matAct (T y t) (v y t)) = fun y ↦ matAct (T y t)ᵀ (v y t) := by
      ext y i; rw [(hT_symm y).eq]
    have hTv_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ matAct (T y t) (v y t) j) x := by
      intro j
      have hfn : (fun y ↦ matAct (T y t) (v y t) j) =
          fun y ↦ ∑ k ∈ (Finset.univ : Finset (Fin 3)), T y t j k * v y t k := by
        ext y; simp [matAct_apply]
      rw [hfn]
      exact DifferentiableAt.fun_sum fun k _ ↦ (hT_diff j k).mul (hvk_diff k)
    rw [divVec3_apply]
    have hsub : ∀ j : Fin 3,
        partialScalar3 j (fun y ↦ (q y t - matAct (T y t) (v y t)) j) x =
          partialScalar3 j (fun y ↦ q y t j) x -
            partialScalar3 j (fun y ↦ matAct (T y t) (v y t) j) x :=
      fun j ↦ partialScalar3_sub j (hq_diff j) (hTv_diff j)
    simp_rw [hsub, Finset.sum_sub_distrib, ← divVec3_apply, hTv_eq]
    rw [divVec3_matAct_transpose hT_diff hv_x]
  rw [hmat_sum, mul_add, hmom_dot, hen, hdiv_sub]
  ring

/-- **Nonlocal strong Second Law implies nonlocal weak Second Law** (`main.tex:454-488`,
`\eqref{II_law}`--`\eqref{eta_ineq_extra}`): on any three-dimensional Gauss--Green domain
$\Omega$ (`MeasureTheory.IsGaussGreenBoundaryDomain Ω D`), if $\rho \sigma = \rho \zeta -
\nabla \cdot \mathbf{k}$ with $\mathbf{k} \in C^1$, $\mathbf{k} \cdot \mathbf{n} = 0$ on
$\partial \Omega$, and $\rho \ge 0$, $\zeta \ge 0$ in $\Omega$, then $\int_\Omega \nabla \cdot
\mathbf{k} = 0$ and $\int_\Omega \rho \sigma = \int_\Omega \rho \zeta \ge 0$. -/
theorem nonlocal_strong_implies_weak_second_law
    {Ω : Set Vec3} {D : MeasureTheory.GaussGreenBundle 3}
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (hΩ_meas : MeasurableSet Ω)
    {ρ σ ζ : Vec3 → ℝ} {k : Vec3 → Vec3}
    (hk : ContDiff ℝ 1 k)
    (hρζ_int : IntegrableOn (fun x ↦ ρ x * ζ x) Ω volume)
    (hdecomp : ∀ x ∈ Ω, ρ x * σ x = ρ x * ζ x - divVec3 k x)
    (hbc : ∀ x ∈ D.boundarySet, ⟪k x, D.outwardNormal x⟫_ℝ = 0)
    (hρ : ∀ x ∈ Ω, 0 ≤ ρ x)
    (hζ : ∀ x ∈ Ω, 0 ≤ ζ x) :
    (∫ x in Ω, divVec3 k x ∂volume) = 0 ∧
      (∫ x in Ω, ρ x * σ x ∂volume) = (∫ x in Ω, ρ x * ζ x ∂volume) ∧
      0 ≤ ∫ x in Ω, ρ x * σ x ∂volume := by
  rcases MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD with
    ⟨_, hBdySet, _, _, _, _, _, hGG⟩
  rcases hGG k hk with ⟨hk_int0, _, hFormula⟩
  have hdiv_zero : (∫ x in Ω, divVec3 k x ∂volume) = 0 := by
    rw [funext (divVec3_def k), hFormula]
    have h0 : ∀ x ∈ frontier Ω, ⟪k x, D.outwardNormal x⟫_ℝ = (0 : Vec3 → ℝ) x := by
      intro x hx
      exact hbc x (hBdySet.symm ▸ hx)
    rw [MeasureTheory.setIntegral_congr_fun isClosed_frontier.measurableSet h0]
    simp
  have hk_int : IntegrableOn (divVec3 k) Ω volume := by
    rw [funext (divVec3_def k)]
    exact hk_int0
  have hcongr : Set.EqOn (fun x ↦ ρ x * σ x) (fun x ↦ ρ x * ζ x - divVec3 k x) Ω := hdecomp
  have hint_eq : (∫ x in Ω, ρ x * σ x ∂volume) = (∫ x in Ω, ρ x * ζ x ∂volume) := by
    rw [MeasureTheory.setIntegral_congr_fun hΩ_meas hcongr,
      MeasureTheory.integral_sub hρζ_int hk_int, hdiv_zero, sub_zero]
  have hnonneg : 0 ≤ ∫ x in Ω, ρ x * ζ x ∂volume :=
    MeasureTheory.setIntegral_nonneg hΩ_meas fun x hx ↦ mul_nonneg (hρ x hx) (hζ x hx)
  exact ⟨hdiv_zero, hint_eq, hint_eq ▸ hnonneg⟩

/-- Spatial quotient rule $\nabla \cdot (\mathbf{q} / \theta) = \theta^{-1} \nabla \cdot \mathbf{q}
- \theta^{-2} \mathbf{q} \cdot \nabla \theta$ when $\theta(\mathbf{x}) \neq 0$. -/
lemma divVec3_div_scalar {q : Vec3 → Vec3} {θ : Vec3 → ℝ} {x : Vec3}
    (hq : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ q y j) x)
    (hθ : DifferentiableAt ℝ θ x) (hθ0 : θ x ≠ 0) :
    divVec3 (fun y ↦ (θ y)⁻¹ • q y) x =
      (θ x)⁻¹ * divVec3 q x - (θ x ^ 2)⁻¹ * ⟪q x, gradScalar3 θ x⟫_ℝ := by
  rw [divVec3_apply]
  have hinv_diff : DifferentiableAt ℝ (fun y ↦ (θ y)⁻¹) x := hθ.inv hθ0
  have hinv_deriv : ∀ j : Fin 3,
      partialScalar3 j (fun y ↦ (θ y)⁻¹) x = -(partialScalar3 j θ x / θ x ^ 2) := by
    intro j
    have hcomp : HasFDerivAt ((fun z : ℝ ↦ z⁻¹) ∘ θ)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(θ x ^ 2)⁻¹)).comp (fderiv ℝ θ x)) x :=
      HasFDerivAt.comp x (hasFDerivAt_inv hθ0) hθ.hasFDerivAt
    rw [partialScalar3_def]
    change fderiv ℝ ((fun z : ℝ ↦ z⁻¹) ∘ θ) x (EuclideanSpace.single j 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ← partialScalar3_def]
    ring
  have hterm : ∀ j : Fin 3,
      partialScalar3 j (fun y ↦ ((θ y)⁻¹ • q y) j) x =
        (θ x)⁻¹ * partialScalar3 j (fun y ↦ q y j) x -
          (θ x ^ 2)⁻¹ * (q x j * gradScalar3 θ x j) := by
    intro j
    have hfn : (fun y ↦ ((θ y)⁻¹ • q y) j) = fun y ↦ (θ y)⁻¹ * q y j := by
      ext y; simp
    rw [hfn, partialScalar3_mul j hinv_diff (hq j), hinv_deriv j, gradScalar3_apply]
    field_simp [hθ0]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← divVec3_apply]
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Basic spatial thermodynamic relation** (`main.tex:496-498`, `\eqref{eq:CD0}`): substituting
the internal energy balance $\rho \dot{\varepsilon} = \mathbf{T} \cdot \mathbf{L} - \nabla \cdot
\mathbf{q} + \rho r$ and Helmholtz free energy $\psi = \varepsilon - \theta \eta$ into the nonlocal
entropy balance $\rho \dot{\eta} + \nabla \cdot (\mathbf{q}/\theta + \mathbf{k}) - \rho r/\theta =
\rho \zeta$ yields $-\rho (\dot{\psi} + \eta \dot{\theta}) + \mathbf{T} \cdot \mathbf{L} -
\theta^{-1} \mathbf{q} \cdot \nabla \theta + \theta \nabla \cdot \mathbf{k} = \rho \theta \zeta$. -/
theorem spatial_dissipation_identity
    {ρ ε η θ r ζ : Vec3 → ℝ → ℝ} {v q k : Vec3 → ℝ → Vec3} {T : Vec3 → ℝ → Mat3}
    {x : Vec3} {t : ℝ}
    (hθ_pos : 0 < θ x t)
    (hε_t : DifferentiableAt ℝ (fun s ↦ ε x s) t)
    (hε_x : DifferentiableAt ℝ (fun y ↦ ε y t) x)
    (hθ_t : DifferentiableAt ℝ (fun s ↦ θ x s) t)
    (hθ_x : DifferentiableAt ℝ (fun y ↦ θ y t) x)
    (hη_t : DifferentiableAt ℝ (fun s ↦ η x s) t)
    (hη_x : DifferentiableAt ℝ (fun y ↦ η y t) x)
    (hq_x : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ q y t j) x)
    (hk_x : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ k y t j) x)
    (hen : ρ x t * materialTimeDeriv v ε x t =
      frobeniusInner (T x t) (vecGrad3 (fun y ↦ v y t) x) -
        divVec3 (fun y ↦ q y t) x + ρ x t * r x t)
    (hent : ρ x t * materialTimeDeriv v η x t +
      divVec3 (fun y ↦ (θ y t)⁻¹ • q y t + k y t) x - ρ x t * r x t / θ x t =
        ρ x t * ζ x t) :
    let ψ := fun y s ↦ ε y s - θ y s * η y s
    (-ρ x t * (materialTimeDeriv v ψ x t + η x t * materialTimeDeriv v θ x t) +
      frobeniusInner (T x t) (vecGrad3 (fun y ↦ v y t) x) -
      (θ x t)⁻¹ * ⟪q x t, gradScalar3 (fun y ↦ θ y t) x⟫_ℝ +
      θ x t * divVec3 (fun y ↦ k y t) x = ρ x t * θ x t * ζ x t) := by
  intro ψ
  have hθ0 : θ x t ≠ 0 := ne_of_gt hθ_pos
  have hψ_mat : materialTimeDeriv v ψ x t =
      materialTimeDeriv v ε x t - θ x t * materialTimeDeriv v η x t -
        η x t * materialTimeDeriv v θ x t := by
    have ht_prod := hθ_t.hasDerivAt.mul hη_t.hasDerivAt
    have hx_prod := hθ_x.hasFDerivAt.mul hη_x.hasFDerivAt
    have ht_ψ : HasDerivAt (fun s ↦ ε x s - θ x s * η x s)
        (deriv (fun s ↦ ε x s) t -
          (deriv (fun s ↦ θ x s) t * η x t + θ x t * deriv (fun s ↦ η x s) t)) t :=
      hε_t.hasDerivAt.sub ht_prod
    have hx_ψ : HasFDerivAt (fun y ↦ ε y t - θ y t * η y t)
        (fderiv ℝ (fun y ↦ ε y t) x -
          (θ x t • fderiv ℝ (fun y ↦ η y t) x + η x t • fderiv ℝ (fun y ↦ θ y t) x)) x :=
      hε_x.hasFDerivAt.sub hx_prod
    rw [materialTimeDeriv_def, ht_ψ.deriv, hx_ψ.fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, materialTimeDeriv_def]
    ring
  have hdiv_add :
      divVec3 (fun y ↦ (θ y t)⁻¹ • q y t + k y t) x =
        divVec3 (fun y ↦ (θ y t)⁻¹ • q y t) x + divVec3 (fun y ↦ k y t) x := by
    rw [divVec3_apply, divVec3_apply, divVec3_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hqj : DifferentiableAt ℝ (fun y ↦ ((θ y t)⁻¹ • q y t) j) x := by
      have hfn : (fun y ↦ ((θ y t)⁻¹ • q y t) j) = fun y ↦ (θ y t)⁻¹ * q y t j := by
        ext y; simp
      rw [hfn]
      exact (hθ_x.inv hθ0).mul (hq_x j)
    exact partialScalar3_add j hqj (hk_x j)
  rw [hdiv_add, divVec3_div_scalar hq_x hθ_x hθ0] at hent
  rw [hψ_mat]
  have hent_mul : θ x t * (ρ x t * materialTimeDeriv v η x t +
      ((θ x t)⁻¹ * divVec3 (fun y ↦ q y t) x -
        (θ x t ^ 2)⁻¹ * ⟪q x t, gradScalar3 (fun y ↦ θ y t) x⟫_ℝ +
        divVec3 (fun y ↦ k y t) x) - ρ x t * r x t / θ x t) =
      θ x t * (ρ x t * ζ x t) := congrArg (fun z ↦ θ x t * z) hent
  have hq_sub : divVec3 (fun y ↦ q y t) x - ρ x t * r x t =
      frobeniusInner (T x t) (vecGrad3 (fun y ↦ v y t) x) -
        ρ x t * materialTimeDeriv v ε x t := by
    linarith [hen]
  have hsimp : θ x t * (ρ x t * materialTimeDeriv v η x t +
      ((θ x t)⁻¹ * divVec3 (fun y ↦ q y t) x -
        (θ x t ^ 2)⁻¹ * ⟪q x t, gradScalar3 (fun y ↦ θ y t) x⟫_ℝ +
        divVec3 (fun y ↦ k y t) x) - ρ x t * r x t / θ x t) =
      ρ x t * θ x t * materialTimeDeriv v η x t +
        (divVec3 (fun y ↦ q y t) x - ρ x t * r x t) -
        (θ x t)⁻¹ * ⟪q x t, gradScalar3 (fun y ↦ θ y t) x⟫_ℝ +
        θ x t * divVec3 (fun y ↦ k y t) x := by
    field_simp [hθ0]
    ring
  rw [hsimp, hq_sub] at hent_mul
  linarith [hent_mul]

/-- Mechanical power conjugacy $\mathbf{T}_{\mathrm{RR}} \cdot \dot{\mathbf{E}} =
J (\mathbf{T} \cdot \mathbf{L})$ (`main.tex:507-513`). -/
lemma secondPiolaStress_inner_strainRate {F : ℝ → Mat3} {T : Mat3} {t : ℝ}
    (hF_diff : ∀ i K : Fin 3, DifferentiableAt ℝ (fun s ↦ F s i K) t)
    (hJ : (F t).det ≠ 0)
    (hT_symm : T.IsSymm) :
    let Fdot := Matrix.of fun i K ↦ deriv (fun s ↦ F s i K) t
    let Edot := Matrix.of fun K M ↦ deriv (fun s ↦ greenLagrangeStrain (F s) K M) t
    let L := Fdot * (F t)⁻¹
    frobeniusInner (secondPiolaStress (F t) T) Edot =
      (F t).det * frobeniusInner T L := by
  intro Fdot Edot L
  have hEdot : Edot = (2 : ℝ)⁻¹ • ((F t)ᵀ * Fdot + Fdotᵀ * F t) := by
    ext K M
    have hfn : (fun s ↦ greenLagrangeStrain (F s) K M) =
        fun s ↦ (2 : ℝ)⁻¹ * ((∑ i : Fin 3, F s i K * F s i M) - if K = M then 1 else 0) := by
      ext s
      simp [greenLagrangeStrain_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hsum0 := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun i s ↦ F s i K * F s i M)
      fun i _ ↦ (hF_diff i K).hasDerivAt.mul (hF_diff i M).hasDerivAt
    have hsum_deriv : HasDerivAt (fun s ↦ ∑ i : Fin 3, F s i K * F s i M)
        (∑ i : Fin 3, (deriv (fun s ↦ F s i K) t * F t i M +
          F t i K * deriv (fun s ↦ F s i M) t)) t := by
      convert hsum0 using 1
      ext s; simp
    have hfull := (hsum_deriv.sub_const (if K = M then (1 : ℝ) else 0)).const_mul (2 : ℝ)⁻¹
    change deriv (fun s ↦ greenLagrangeStrain (F s) K M) t = _
    rw [hfn, hfull.deriv]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul, Fdot, Matrix.of_apply, Finset.sum_add_distrib]
    ring
  have hunit : IsUnit (F t).det := hJ.isUnit
  have hFFinv : F t * (F t)⁻¹ = 1 := Matrix.mul_nonsing_inv (F t) hunit
  have hFinvT_FT : ((F t)⁻¹)ᵀ * (F t)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hFFinv, Matrix.transpose_one]
  have hT_piola_symm : (secondPiolaStress (F t) T).IsSymm := by
    rw [secondPiolaStress_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hT_symm.eq, mul_assoc]
  rw [hEdot, frobeniusInner_def, hT_piola_symm.eq, secondPiolaStress_def, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_add,
    Matrix.trace_add]
  have htr1 : ((F t)⁻¹ * T * ((F t)⁻¹)ᵀ * ((F t)ᵀ * Fdot)).trace = (Tᵀ * L).trace := by
    calc ((F t)⁻¹ * T * ((F t)⁻¹)ᵀ * ((F t)ᵀ * Fdot)).trace
        = ((F t)⁻¹ * T * (((F t)⁻¹)ᵀ * (F t)ᵀ) * Fdot).trace := by simp only [mul_assoc]
      _ = ((F t)⁻¹ * T * Fdot).trace := by rw [hFinvT_FT, mul_one]
      _ = (T * (Fdot * (F t)⁻¹)).trace := by
          rw [Matrix.trace_mul_comm ((F t)⁻¹ * T) Fdot, ← mul_assoc,
            Matrix.trace_mul_comm (Fdot * (F t)⁻¹) T]
      _ = (Tᵀ * L).trace := by rw [hT_symm.eq]
  have htr2 : ((F t)⁻¹ * T * ((F t)⁻¹)ᵀ * (Fdotᵀ * F t)).trace = (Tᵀ * L).trace := by
    have htrans := Matrix.trace_transpose ((F t)⁻¹ * T * ((F t)⁻¹)ᵀ * (Fdotᵀ * F t))
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hT_symm.eq] at htrans
    rw [← htrans]
    calc ((F t)ᵀ * Fdot * ((F t)⁻¹ * (T * ((F t)⁻¹)ᵀ))).trace
        = ((((F t)ᵀ * Fdot * ((F t)⁻¹ * T)) * ((F t)⁻¹)ᵀ)).trace := by simp only [mul_assoc]
      _ = ((((F t)⁻¹)ᵀ * (F t)ᵀ) * Fdot * (F t)⁻¹ * T).trace := by
          rw [Matrix.trace_mul_comm ((F t)ᵀ * Fdot * ((F t)⁻¹ * T)) ((F t)⁻¹)ᵀ]
          simp only [mul_assoc]
      _ = (Fdot * (F t)⁻¹ * T).trace := by rw [hFinvT_FT, one_mul]
      _ = (Tᵀ * L).trace := by
          rw [Matrix.trace_mul_comm (Fdot * (F t)⁻¹) T, hT_symm.eq]
  rw [htr1, htr2, frobeniusInner_def]
  ring

/-- **Basic thermodynamic inequality in the material description** (`main.tex:504-515`,
`\eqref{basic_ent_ineq}`): multiplying the spatial dissipation identity `\eqref{eq:CD0}` by
$J = \det \mathbf{F} > 0$ and applying $\rho_{\mathrm{R}} = J \rho$, $\mathbf{T}_{\mathrm{RR}}
\cdot \dot{\mathbf{E}} = J \mathbf{T} \cdot \mathbf{L}$, $\mathbf{q}_{\mathrm{R}} \cdot
\nabla_{\mathrm{R}} \hat{\theta} = J \mathbf{q} \cdot \nabla \theta$, and Nanson's formula
$\nabla_{\mathrm{R}} \cdot \mathbf{k}_{\mathrm{R}} = J \nabla \cdot \mathbf{k}$ yields
$-\rho_{\mathrm{R}} (\dot{\hat{\psi}} + \hat{\eta} \dot{\hat{\theta}}) +
\mathbf{T}_{\mathrm{RR}} \cdot \dot{\mathbf{E}} - \hat{\theta}^{-1} \mathbf{q}_{\mathrm{R}} \cdot
\nabla_{\mathrm{R}} \hat{\theta} + \hat{\theta} \nabla_{\mathrm{R}} \cdot \mathbf{k}_{\mathrm{R}}
= \rho_{\mathrm{R}} \hat{\theta} \hat{\zeta}$. -/
theorem material_dissipation_identity
    {χ : Vec3 → ℝ → Vec3} {v q k : Vec3 → ℝ → Vec3} {T : Vec3 → ℝ → Mat3}
    {ρ ψ η θ ζ : Vec3 → ℝ → ℝ} {X : Vec3} {t : ℝ}
    (hχ_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ χ p.1 p.2) (X, t))
    (hv_diff : DifferentiableAt ℝ (fun x ↦ v x t) (χ X t))
    (hv_eq : ∀ Y, v (χ Y t) t = deriv (fun s ↦ χ Y s) t)
    (hψ_diff : DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ ψ p.1 p.2) (χ X t, t))
    (hθ_diff : DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ θ p.1 p.2) (χ X t, t))
    (hk_diff : DifferentiableAt ℝ (fun x ↦ k x t) (χ X t))
    (hT_symm : (T (χ X t) t).IsSymm)
    (hJ : 0 < (vecGrad3 (fun Y ↦ χ Y t) X).det)
    (hθ_pos : 0 < θ (χ X t) t)
    (hCD0 :
      -ρ (χ X t) t *
          (materialTimeDeriv v ψ (χ X t) t + η (χ X t) t * materialTimeDeriv v θ (χ X t) t) +
        frobeniusInner (T (χ X t) t) (vecGrad3 (fun x ↦ v x t) (χ X t)) -
        (θ (χ X t) t)⁻¹ * ⟪q (χ X t) t, gradScalar3 (fun x ↦ θ x t) (χ X t)⟫_ℝ +
        θ (χ X t) t * divVec3 (fun x ↦ k x t) (χ X t) =
        ρ (χ X t) t * θ (χ X t) t * ζ (χ X t) t) :
    let F := fun s ↦ vecGrad3 (fun Y ↦ χ Y s) X
    let J := (F t).det
    let ρR := J * ρ (χ X t) t
    let ψ_hat := fun s ↦ ψ (χ X s) s
    let θ_hat := fun Y s ↦ θ (χ Y s) s
    let η_hat := η (χ X t) t
    let ζ_hat := ζ (χ X t) t
    let TRR := secondPiolaStress (F t) (T (χ X t) t)
    let Edot := Matrix.of fun K M ↦ deriv (fun s ↦ greenLagrangeStrain (F s) K M) t
    let qR := piolaPullback (F t) (q (χ X t) t)
    let kR := fun Y ↦ piolaPullback (vecGrad3 (fun Z ↦ χ Z t) Y) (k (χ Y t) t)
    (-ρR * (deriv ψ_hat t + η_hat * deriv (fun s ↦ θ_hat X s) t) +
        frobeniusInner TRR Edot -
        (θ_hat X t)⁻¹ * ⟪qR, gradScalar3 (fun Y ↦ θ_hat Y t) X⟫_ℝ +
        θ_hat X t * divVec3 kR X = ρR * θ_hat X t * ζ_hat) ∧
      (0 ≤ ρR → 0 ≤ ζ_hat → 0 ≤ ρR * θ_hat X t * ζ_hat) := by
  intro F J ρR ψ_hat θ_hat η_hat ζ_hat TRR Edot qR kR
  let C : Vec3 × ℝ → Vec3 := fun p ↦ χ p.1 p.2
  have hC1 : DifferentiableAt ℝ C (X, t) := hχ_C2.differentiableAt (by simp)
  have hχ_t : DifferentiableAt ℝ (fun s ↦ χ X s) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (X, s)) (0, 1) t :=
      (hasDerivAt_const t X).prodMk (hasDerivAt_id t)
    exact (HasFDerivAt.comp_hasDerivAt t hC1.hasFDerivAt hp).differentiableAt
  have hχ_C2_X : ContDiffAt ℝ 2 (fun Y ↦ χ Y t) X := by
    have hinl : ContDiffAt ℝ 2 (fun Y : Vec3 ↦ (Y, t)) X :=
      contDiffAt_id.prodMk contDiffAt_const
    exact hχ_C2.comp X hinl
  have hχ_X : DifferentiableAt ℝ (fun Y ↦ χ Y t) X := hχ_C2_X.differentiableAt (by simp)
  have hθ_x : DifferentiableAt ℝ (fun x ↦ θ x t) (χ X t) := by
    let Θ : Vec3 × ℝ → ℝ := fun p ↦ θ p.1 p.2
    have hΘ : DifferentiableAt ℝ Θ (χ X t, t) := hθ_diff
    have hcomp := HasFDerivAt.comp (χ X t) hΘ.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (χ X t) t)
    exact hcomp.differentiableAt
  have hψ_dot : deriv ψ_hat t = materialTimeDeriv v ψ (χ X t) t :=
    materialTimeDeriv_comp_motion hψ_diff hχ_t (hv_eq X)
  have hθ_dot : deriv (fun s ↦ θ_hat X s) t = materialTimeDeriv v θ (χ X t) t :=
    materialTimeDeriv_comp_motion hθ_diff hχ_t (hv_eq X)
  have hF_diff : ∀ i K : Fin 3, DifferentiableAt ℝ (fun s ↦ F s i K) t := by
    intro i K
    have hχi_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ χ p.1 p.2 i) (X, t) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (X, t) hχ_C2
    let Gi : Vec3 × ℝ → ℝ := fun p ↦ χ p.1 p.2 i
    let eK : Vec3 × ℝ := (EuclideanSpace.single K 1, 0)
    have hopen : ∀ᶠ p in nhds (X, t), DifferentiableAt ℝ Gi p :=
      (hχi_C2.eventually (by simp)).mp
        (Filter.Eventually.of_forall fun p hp ↦ hp.differentiableAt (by simp))
    have ht : ∀ᶠ s in nhds t, DifferentiableAt ℝ Gi (X, s) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hopen
    have hev : (fun s ↦ F s i K) =ᶠ[nhds t] fun s ↦ fderiv ℝ Gi (X, s) eK := by
      filter_upwards [ht] with s hs
      have h1 : HasFDerivAt (Gi ∘ fun Y : Vec3 ↦ (Y, s))
          ((fderiv ℝ Gi (X, s)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)) X :=
        HasFDerivAt.comp X hs.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) X s)
      dsimp only [F]
      rw [vecGrad3_apply, partialScalar3_def]
      change fderiv ℝ (Gi ∘ fun Y : Vec3 ↦ (Y, s)) X (EuclideanSpace.single K 1) = _
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have hd : HasDerivAt (fun s ↦ fderiv ℝ Gi (X, s) eK)
        (fderiv ℝ (fderiv ℝ Gi) (X, t) (0, 1) eK) t := by
      have h2 := hχi_C2.hasFDerivAt_fderiv_apply le_rfl eK
      have hp : HasDerivAt (fun s : ℝ ↦ (X, s)) (0, 1) t :=
        (hasDerivAt_const t X).prodMk (hasDerivAt_id t)
      exact h2.comp_hasDerivAt t hp
    exact (hd.congr_of_eventuallyEq hev).differentiableAt
  have hJne : J ≠ 0 := ne_of_gt hJ
  have hvel := velocity_gradient_eq hχ_C2 hv_diff hv_eq hJ
  have hpower : frobeniusInner TRR Edot =
      J * frobeniusInner (T (χ X t) t) (vecGrad3 (fun x ↦ v x t) (χ X t)) := by
    rw [hvel]
    exact secondPiolaStress_inner_strainRate hF_diff hJne hT_symm
  have hq_inner : ⟪qR, gradScalar3 (fun Y ↦ θ_hat Y t) X⟫_ℝ =
      J * ⟪q (χ X t) t, gradScalar3 (fun x ↦ θ x t) (χ X t)⟫_ℝ := by
    rw [gradScalar3_material_pullback hθ_x hχ_X]
    dsimp only [qR, F, J]
    rw [piolaPullback_def, real_inner_smul_left, inner_matAct_left, ← matAct_mul,
      Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_mul (vecGrad3 (fun Y ↦ χ Y t) X)ᵀ
        (by rw [Matrix.det_transpose]; exact hJne.isUnit), matAct_one]
  have hk_div : divVec3 kR X = J * divVec3 (fun x ↦ k x t) (χ X t) := by
    have hn := nanson_divergence_pullback hχ_C2_X hk_diff hJ
    dsimp only at hn
    rw [hn, ← mul_assoc, mul_inv_cancel₀ hJne, one_mul]
  refine ⟨?_, fun hρR hζ_nn ↦ mul_nonneg (mul_nonneg hρR (le_of_lt hθ_pos)) hζ_nn⟩
  rw [hψ_dot, hθ_dot, hpower, hq_inner, hk_div]
  have hmul := congrArg (fun z ↦ J * z) hCD0
  dsimp only [ρR, η_hat, ζ_hat, θ_hat] at hmul ⊢
  linarith [hmul]

/-- **Local material Clausius--Duhem reduction** (`main.tex:522-526`, `\eqref{eq:CD}`): when the
extra entropy flux vanishes ($\mathbf{k}_{\mathrm{R}} = \mathbf{0}$) and $\sigma = \zeta \ge 0$,
the material dissipation equation `\eqref{basic_ent_ineq}` reduces to
$-\rho_{\mathrm{R}} (\dot{\psi} + \eta \dot{\theta}) + \mathbf{T}_{\mathrm{RR}} \cdot
\dot{\mathbf{E}} - \theta^{-1} \mathbf{q}_{\mathrm{R}} \cdot \nabla_{\mathrm{R}} \theta =
\rho_{\mathrm{R}} \theta \sigma \ge 0$. -/
theorem local_material_clausius_duhem
    {ρR η θ σ : ℝ} {ψ_dot θ_dot : ℝ} {TRR Edot : Mat3} {qR gradθ : Vec3} {X : Vec3}
    (hρR : 0 ≤ ρR) (hθ : 0 < θ) (hσ : 0 ≤ σ)
    (hbasic :
      -ρR * (ψ_dot + η * θ_dot) + frobeniusInner TRR Edot - (θ)⁻¹ * ⟪qR, gradθ⟫_ℝ +
        θ * divVec3 (fun _ ↦ (0 : Vec3)) X = ρR * θ * σ) :
    -ρR * (ψ_dot + η * θ_dot) + frobeniusInner TRR Edot - (θ)⁻¹ * ⟪qR, gradθ⟫_ℝ =
        ρR * θ * σ ∧
      0 ≤ ρR * θ * σ := by
  have hdiv0 : divVec3 (fun _ ↦ (0 : Vec3)) X = 0 := by
    simp [divVec3_apply, partialScalar3_const]
  rw [hdiv0, mul_zero, add_zero] at hbasic
  exact ⟨hbasic, mul_nonneg (mul_nonneg hρR (le_of_lt hθ)) hσ⟩

end Papers.arxiv_2312_09892
