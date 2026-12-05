module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Tammaro, Hunter Angle, Edmund
   Mbadu, "Considering a superposition of classical reference frames", arXiv:2312.13540 (v1),
   https://arxiv.org/abs/2312.13540v1, DOI: https://doi.org/10.1063/5.0144924. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13540.WavefunctionTransform
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Spatial Partial Derivatives, Jacobian Orthogonality, and Single-Frame Chain Rules

This module formalizes the single-frame spatial differential calculus underlying Section IV of
Elliott Tammaro, Hunter Angle, and Edmund Mbadu, *"Considering a
Superposition of Classical Reference Frames"*, `arXiv:2312.13540v1` (*Journal of Mathematical
Physics* 64(12), 2023), under standard Lean axioms.

Specifically, for $N$-particle spatial configurations `Config3 N` and rigid Euclidean motions
$g \in E(3)$, we establish:

- Spatial first partial derivatives `particlePartial`, second partial derivatives
  `particleSecondPartial`, and particle-$I$ Laplacians `particleLaplacian`, together with the
  Cartesian expansion $\nabla_I^2 \psi = \sum_{i=1}^3 \partial^2\psi / (\partial x_I^i)^2$;
- Row and column Jacobian orthogonality (`rigidEuclidean_jacobian_orthogonal` and
  `rigidEuclidean_jacobian_col_orthogonal`) for the linear orthogonal part of $g \in E(3)$;
- Fréchet derivative building blocks (`update_hasFDerivAt`, `rigidEuclidean_hasFDerivAt`),
  the single-frame chain rules for first and second particle partials
  (`particlePartial_comp_diagEuclideanAction`, `particleSecondPartial_comp_diagEuclideanAction`),
  single-frame invariance of `particleLaplacian` and its contraction via Jacobian orthogonality,
  and one-particle specializations.

## Source correspondence

- Source file: `SuperpositionofReferenceFrames.tex`
  (`arXiv:2312.13540v1`, Section IV, lines 189–202):
  - `\label{derivativetransform}` and `\label{laplacetrans}` (lines 189–202):
    `particlePartial`, `particleSecondPartial`, `particleLaplacian`,
    `rigidEuclidean_jacobian_orthogonal`, `fderiv_comp_rigidEuclidean_single`,
    `particlePartial_comp_diagEuclideanAction`, `particleSecondPartial_comp_diagEuclideanAction`,
    `particleLaplacian_comp_diagEuclideanAction`,
    `particleLaplacian_comp_diagEuclideanAction_via_secondPartial`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_13540

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Matrix Real
open scoped TauCeti.LinearIsometryEquivOperatorNorm AffineIsometryEquiv.OperatorNorm

/-! ### 1. Spatial Partial Derivatives, Laplacian, and Jacobian Orthogonality -/

/-- Spatial partial derivative $\partial \psi / \partial x_I^i$. -/
def particlePartial {N : ℕ} (ψ : Config3 N → ℝ → ℂ) (I : Fin N) (i : Fin 3)
    (x : Config3 N) (t : ℝ) : ℂ :=
  fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ψ (Function.update x I y) t) (x I)
    (EuclideanSpace.single i 1)

theorem particlePartial_def {N : ℕ} (ψ : Config3 N → ℝ → ℂ) (I : Fin N) (i : Fin 3)
    (x : Config3 N) (t : ℝ) :
    particlePartial ψ I i x t =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ψ (Function.update x I y) t) (x I)
        (EuclideanSpace.single i 1) := by
  rfl

/-- Second spatial partial derivative $\partial^2 \psi / (\partial x_I^j \partial x_I^i)$. -/
def particleSecondPartial {N : ℕ} (ψ : Config3 N → ℝ → ℂ) (I : Fin N) (j i : Fin 3)
    (x : Config3 N) (t : ℝ) : ℂ :=
  fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ particlePartial ψ I i (Function.update x I y) t)
    (x I) (EuclideanSpace.single j 1)

theorem particleSecondPartial_def {N : ℕ} (ψ : Config3 N → ℝ → ℂ) (I : Fin N) (j i : Fin 3)
    (x : Config3 N) (t : ℝ) :
    particleSecondPartial ψ I j i x t =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        particlePartial ψ I i (Function.update x I y) t) (x I) (EuclideanSpace.single j 1) := by
  rfl

/-- Particle-$I$ spatial Laplacian $\nabla_I^2 \psi(x, t)$. -/
def particleLaplacian {N : ℕ} (ψ : Config3 N → ℝ → ℂ) (I : Fin N)
    (x : Config3 N) (t : ℝ) : ℂ :=
  Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ψ (Function.update x I y) t) (x I)

theorem particleLaplacian_def {N : ℕ} (ψ : Config3 N → ℝ → ℂ) (I : Fin N)
    (x : Config3 N) (t : ℝ) :
    particleLaplacian ψ I x t =
      Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ψ (Function.update x I y) t) (x I) := by
  rfl

/-- Expansion $\nabla_I^2 \psi = \sum_{i=1}^3 \partial^2 \psi / (\partial x_I^i)^2$. -/
theorem particleLaplacian_eq_sum_secondPartial {N : ℕ} {ψ : Config3 N → ℝ → ℂ}
    {I : Fin N} {x : Config3 N} {t : ℝ}
    (hf : DifferentiableAt ℝ
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ψ (Function.update x I y) t)) (x I)) :
    particleLaplacian ψ I x t = ∑ i : Fin 3, particleSecondPartial ψ I i i x t := by
  rw [particleLaplacian_def,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [particleSecondPartial_def, EuclideanSpace.basisFun_apply]
  simp_rw [particlePartial_def, Function.update_idem, Function.update_self]

/-- **Jacobian orthogonality** (`L Lᵀ = I`):
$\sum_{i=1}^3 (\partial X^n / \partial x'^i)(\partial X^m / \partial x'^i) = \delta_{nm}$. -/
theorem rigidEuclidean_jacobian_orthogonal (g : RigidEuclidean3) (n m : Fin 3) :
    ∑ i : Fin 3,
      (g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp n *
        (g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp m =
      if n = m then 1 else 0 := by
  set L := g.linearIsometryEquiv
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).map L
  have hsum := b.sum_inner_mul_inner (EuclideanSpace.single n 1) (EuclideanSpace.single m 1)
  have hinner : ∀ i : Fin 3,
      ⟪EuclideanSpace.single n 1, b i⟫_ℝ * ⟪b i, EuclideanSpace.single m 1⟫_ℝ =
        (L (EuclideanSpace.single i 1)).ofLp n *
          (L (EuclideanSpace.single i 1)).ofLp m := fun i ↦ by
    simp [b, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, PiLp.inner_apply,
      EuclideanSpace.single]
  simp_rw [← hinner]
  rw [hsum]
  simp [PiLp.inner_apply, EuclideanSpace.single, eq_comm]

/-- **Dual Jacobian orthogonality** (`Lᵀ L = I`):
$\sum_{n=1}^3 (\partial X^n / \partial x'^i)(\partial X^n / \partial x'^j) = \delta_{ij}$. -/
theorem rigidEuclidean_jacobian_col_orthogonal (g : RigidEuclidean3) (i j : Fin 3) :
    ∑ n : Fin 3,
      (g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp n *
        (g.linearIsometryEquiv (EuclideanSpace.single j 1)).ofLp n =
      if i = j then 1 else 0 := by
  have h := g.linearIsometryEquiv.inner_map_map
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hlhs :
      ⟪g.linearIsometryEquiv (EuclideanSpace.single i 1),
        g.linearIsometryEquiv (EuclideanSpace.single j 1)⟫_ℝ =
        ∑ n : Fin 3,
          (g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp n *
            (g.linearIsometryEquiv (EuclideanSpace.single j 1)).ofLp n := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [mul_comm]
  have hrhs :
      ⟪(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3)),
        EuclideanSpace.single j 1⟫_ℝ = if i = j then 1 else 0 := by
    rw [PiLp.inner_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  exact hlhs.symm.trans (h.trans hrhs)

/-! ### 2. Fréchet Derivative Helpers for Coordinate Updates and Rigid Motions -/

private abbrev singleCLM (N : ℕ) (I : Fin N) : EuclideanSpace ℝ (Fin 3) →L[ℝ] Config3 N :=
  ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) I

private lemma singleCLM_apply {N : ℕ} (I : Fin N) (y : EuclideanSpace ℝ (Fin 3)) :
    singleCLM N I y = Pi.single I y := rfl

private lemma update_eq_add_singleCLM {N : ℕ} (x : Config3 N) (I : Fin N) :
    (fun z : EuclideanSpace ℝ (Fin 3) ↦ Function.update x I z) =
      fun z ↦ Function.update x I 0 + singleCLM N I z := by
  ext z J k
  by_cases hJ : J = I
  · subst hJ; simp [singleCLM_apply]
  · simp [singleCLM_apply, hJ]

/-- Fréchet derivative of updating the $I$-th particle coordinate in `Config3 N`. -/
theorem update_hasFDerivAt {N : ℕ} (x : Config3 N) (I : Fin N)
    (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ Function.update x I z)
      (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) I) y := by
  rw [update_eq_add_singleCLM]
  simpa [singleCLM] using
    (hasFDerivAt_const (Function.update x I 0) y).fun_add (singleCLM N I).hasFDerivAt

private lemma update_contDiff {N : ℕ} (x : Config3 N) (I : Fin N) :
    ContDiff ℝ (2 : WithTop ℕ∞) (fun z : EuclideanSpace ℝ (Fin 3) ↦ Function.update x I z) := by
  rw [update_eq_add_singleCLM]
  exact contDiff_const.add (singleCLM N I).contDiff

private lemma rigidEuclidean_eq_add_linear (g : RigidEuclidean3)
    (z : EuclideanSpace ℝ (Fin 3)) :
    g z = g 0 + g.linearIsometryEquiv z := by
  rw [add_comm]
  simpa using g.map_vadd (0 : EuclideanSpace ℝ (Fin 3)) z

/-- Fréchet derivative of a rigid Euclidean motion $g \in E(3)$. -/
theorem rigidEuclidean_hasFDerivAt (g : RigidEuclidean3)
    (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt g (g.linearIsometryEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) y := by
  have hfun : (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      fun z ↦ g 0 + (g.linearIsometryEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) z := by
    ext z i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp i)
      (rigidEuclidean_eq_add_linear g z)
  rw [hfun]
  simpa using (hasFDerivAt_const (g 0) y).fun_add
    (g.linearIsometryEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt

private def diagLinearCLM {N : ℕ} (g : RigidEuclidean3) : Config3 N →L[ℝ] Config3 N :=
  ContinuousLinearMap.pi fun I ↦
    (g.linearIsometryEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (ContinuousLinearMap.proj I)

private lemma diagLinearCLM_single {N : ℕ} (g : RigidEuclidean3) (I : Fin N)
    (v : EuclideanSpace ℝ (Fin 3)) :
    diagLinearCLM g (Pi.single I v) = Pi.single I (g.linearIsometryEquiv v) := by
  ext J k
  by_cases hJ : J = I
  · subst hJ; simp [diagLinearCLM]
  · simp [diagLinearCLM, hJ]

private lemma diagEuclideanAction_hasFDerivAt {N : ℕ} (g : RigidEuclidean3) (x : Config3 N) :
    HasFDerivAt (diagEuclideanAction g : Config3 N → Config3 N) (diagLinearCLM g) x := by
  have hfun : (diagEuclideanAction g : Config3 N → Config3 N) =
      fun z ↦ (fun _ : Fin N ↦ g 0) + diagLinearCLM g z := by
    ext z I k
    rw [diagEuclideanAction_apply]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp k)
      (rigidEuclidean_eq_add_linear g (z I))
  rw [hfun]
  simpa using (hasFDerivAt_const (fun _ : Fin N ↦ g 0) x).fun_add (diagLinearCLM g).hasFDerivAt

private lemma diagEuclideanAction_contDiff {N : ℕ} (g : RigidEuclidean3) :
    ContDiff ℝ (2 : WithTop ℕ∞) (diagEuclideanAction g : Config3 N → Config3 N) := by
  have hfun : (diagEuclideanAction g : Config3 N → Config3 N) =
      fun z ↦ (fun _ : Fin N ↦ g 0) + diagLinearCLM g z := by
    ext z I k
    rw [diagEuclideanAction_apply]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp k)
      (rigidEuclidean_eq_add_linear g (z I))
  rw [hfun]
  exact contDiff_const.add (diagLinearCLM g).contDiff

/-- Expansion of a vector in `EuclideanSpace ℝ (Fin 3)` in the standard orthonormal basis. -/
theorem euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin 3)) :
    v = ∑ j : Fin 3, (v.ofLp j) • (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 3)) := by
  ext k
  simp [Finset.sum_apply, PiLp.ofLp_single, Pi.single_apply]

/-- Expressing `particlePartial` as a directional Fréchet derivative on `Config3 N`. -/
theorem particlePartial_eq_fderiv_single {N : ℕ} {ψ : Config3 N → ℝ → ℂ}
    {I : Fin N} {i : Fin 3} {x : Config3 N} {t : ℝ}
    (hd : DifferentiableAt ℝ (fun z ↦ ψ z t) x) :
    particlePartial ψ I i x t =
      fderiv ℝ (fun z ↦ ψ z t) x (Pi.single I (EuclideanSpace.single i 1)) := by
  have hd_upd : DifferentiableAt ℝ (fun z ↦ ψ z t) (Function.update x I (x I)) := by
    rwa [Function.update_eq_self]
  have hcomp : fderiv ℝ (fun y ↦ ψ (Function.update x I y) t) (x I) =
      (fderiv ℝ (fun z ↦ ψ z t) (Function.update x I (x I))).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) I) :=
    (hd_upd.hasFDerivAt.comp (x I) (update_hasFDerivAt x I (x I))).fderiv
  rw [particlePartial_def, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
  simp [Function.update_eq_self]

private lemma particleSecondPartial_eq_fderiv2 {N : ℕ} {ψ : Config3 N → ℝ → ℂ}
    {I : Fin N} {j i : Fin 3} {x : Config3 N} {t : ℝ}
    (hcd : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t) x) :
    particleSecondPartial ψ I j i x t =
      fderiv ℝ (fderiv ℝ (fun z ↦ ψ z t)) x
        (Pi.single I (EuclideanSpace.single j 1)) (Pi.single I (EuclideanSpace.single i 1)) := by
  have hev_z := hcd.eventually (by simp)
  have hupd_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Function.update x I y) (x I) :=
    (continuous_const.update I continuous_id).continuousAt
  have hev_y : ∀ᶠ y in 𝓝 (x I),
      ContDiffAt ℝ (2 : WithTop ℕ∞) (fun w ↦ ψ w t) (Function.update x I y) :=
    hupd_cont.eventually (by simpa [Function.update_eq_self] using hev_z)
  have hp_ev : (fun y ↦ particlePartial ψ I i (Function.update x I y) t) =ᶠ[𝓝 (x I)]
      fun y ↦ fderiv ℝ (fun w ↦ ψ w t) (Function.update x I y)
        (Pi.single I (EuclideanSpace.single i 1)) := by
    filter_upwards [hev_y] with y hy
    exact particlePartial_eq_fderiv_single (hy.differentiableAt (by norm_num))
  have hfd_upd : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ ψ w t)) (Function.update x I (x I)) := by
    rw [Function.update_eq_self]
    exact (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let evalCLM : (Config3 N →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (Pi.single I (EuclideanSpace.single i 1))
  have hfd2 : fderiv ℝ (fun y ↦ evalCLM (fderiv ℝ (fun w ↦ ψ w t) (Function.update x I y)))
        (x I) =
      evalCLM.comp ((fderiv ℝ (fderiv ℝ (fun w ↦ ψ w t)) (Function.update x I (x I))).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) I)) :=
    (evalCLM.hasFDerivAt.comp (x I)
      (hfd_upd.hasFDerivAt.comp (x I) (update_hasFDerivAt x I (x I)))).fderiv
  rw [particleSecondPartial_def, hp_ev.fderiv_eq]
  change (fderiv ℝ (fun y ↦ evalCLM (fderiv ℝ (fun w ↦ ψ w t) (Function.update x I y))) (x I))
    (EuclideanSpace.single j 1) = _
  rw [hfd2]
  simp [evalCLM, Function.update_eq_self]

/-! ### 3. Single-Frame Spatial Chain Rules and Laplacian Invariance -/

/-- Single-frame chain rule for first spatial partial derivatives. -/
theorem particlePartial_comp_diagEuclideanAction {N : ℕ} (g : RigidEuclidean3)
    {ψ : Config3 N → ℝ → ℂ} {I : Fin N} (i : Fin 3) {x' : Config3 N} {t : ℝ}
    (hdiff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ψ (Function.update (diagEuclideanAction g x') I y) t) (g (x' I))) :
    particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i x' t =
      ∑ j : Fin 3,
        ((g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp j : ℂ) *
          particlePartial ψ I j (diagEuclideanAction g x') t := by
  have hcomp_fun :
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ψ (diagEuclideanAction g (Function.update x' I y)) t) =
        (fun z : EuclideanSpace ℝ (Fin 3) ↦
          ψ (Function.update (diagEuclideanAction g x') I z) t) ∘ g := by
    ext y; rw [Function.comp_apply, diagEuclideanAction_update]
  have hfd := (hdiff.hasFDerivAt.comp (x' I) (rigidEuclidean_hasFDerivAt g (x' I))).fderiv
  rw [particlePartial_def, hcomp_fun, hfd, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ (fun z ↦ ψ (Function.update (diagEuclideanAction g x') I z) t) (g (x' I)))
    (g.linearIsometryEquiv (EuclideanSpace.single i 1)) = _
  conv_lhs =>
    arg 2; rw [euclideanSpace_eq_sum_single (g.linearIsometryEquiv (EuclideanSpace.single i 1))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Complex.real_smul, particlePartial_def, diagEuclideanAction_apply]

/-- Single-frame chain rule for second spatial partial derivatives. -/
theorem particleSecondPartial_comp_diagEuclideanAction {N : ℕ} (g : RigidEuclidean3)
    {ψ : Config3 N → ℝ → ℂ} {I : Fin N} (j i : Fin 3) {x' : Config3 N} {t : ℝ}
    (hcd : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t) (diagEuclideanAction g x')) :
    particleSecondPartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I j i x' t =
      ∑ n : Fin 3, ∑ m : Fin 3,
        ((g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp m : ℂ) *
          ((g.linearIsometryEquiv (EuclideanSpace.single j 1)).ofLp n : ℂ) *
          particleSecondPartial ψ I n m (diagEuclideanAction g x') t := by
  have hcd_comp : ContDiffAt ℝ (2 : WithTop ℕ∞)
      (fun z ↦ ψ (diagEuclideanAction g z) t) x' :=
    hcd.comp x' (diagEuclideanAction_contDiff g).contDiffAt
  rw [particleSecondPartial_eq_fderiv2 hcd_comp]
  have hev_z := hcd.eventually (by simp)
  have hev_x : ∀ᶠ z in 𝓝 x',
      DifferentiableAt ℝ (fun w ↦ ψ w t) (diagEuclideanAction g z) :=
    ((continuous_diagEuclideanAction_right g).continuousAt.eventually hev_z).mono fun _ h ↦
      h.differentiableAt (by norm_num)
  have hfd_ev : fderiv ℝ (fun z ↦ ψ (diagEuclideanAction g z) t) =ᶠ[𝓝 x']
      fun z ↦ (fderiv ℝ (fun w ↦ ψ w t) (diagEuclideanAction g z)).comp (diagLinearCLM g) := by
    filter_upwards [hev_x] with z hz
    exact (hz.hasFDerivAt.comp z (diagEuclideanAction_hasFDerivAt g z)).fderiv
  let precompL : (Config3 N →L[ℝ] ℂ) →L[ℝ] (Config3 N →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ (Config3 N) (Config3 N) ℂ).flip (diagLinearCLM g)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ ψ w t))
      (diagEuclideanAction g x') :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd2 : fderiv ℝ (fun z ↦ (fderiv ℝ (fun w ↦ ψ w t) (diagEuclideanAction g z)).comp
        (diagLinearCLM g)) x' =
      (precompL.comp ((fderiv ℝ (fderiv ℝ (fun w ↦ ψ w t)) (diagEuclideanAction g x')).comp
        (diagLinearCLM g))) :=
    (precompL.hasFDerivAt.comp x'
      (hfderiv_diff.hasFDerivAt.comp x' (diagEuclideanAction_hasFDerivAt g x'))).fderiv
  rw [hfd_ev.fderiv_eq, hfd2]
  simp only [ContinuousLinearMap.comp_apply, precompL, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, diagLinearCLM_single]
  have hleft : (Pi.single I (g.linearIsometryEquiv (EuclideanSpace.single j 1)) : Config3 N) =
      ∑ n : Fin 3, (g.linearIsometryEquiv (EuclideanSpace.single j 1)).ofLp n •
        (Pi.single I (EuclideanSpace.single n (1 : ℝ)) : Config3 N) := by
    conv_lhs =>
      arg 2; rw [euclideanSpace_eq_sum_single (g.linearIsometryEquiv (EuclideanSpace.single j 1))]
    simp only [← singleCLM_apply, map_sum, map_smul]
  have hright : (Pi.single I (g.linearIsometryEquiv (EuclideanSpace.single i 1)) : Config3 N) =
      ∑ m : Fin 3, (g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp m •
        (Pi.single I (EuclideanSpace.single m (1 : ℝ)) : Config3 N) := by
    conv_lhs =>
      arg 2; rw [euclideanSpace_eq_sum_single (g.linearIsometryEquiv (EuclideanSpace.single i 1))]
    simp only [← singleCLM_apply, map_sum, map_smul]
  rw [hleft, map_sum]
  simp only [sum_apply, map_smul, smul_apply, Complex.real_smul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hright, map_sum]
  simp only [map_smul, Complex.real_smul, Finset.mul_sum, ← particleSecondPartial_eq_fderiv2 hcd]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Single-frame invariance of the particle Laplacian under a rigid Euclidean motion. -/
theorem particleLaplacian_comp_diagEuclideanAction {N : ℕ} (g : RigidEuclidean3)
    (ψ : Config3 N → ℝ → ℂ) (I : Fin N) (x' : Config3 N) (t : ℝ) :
    particleLaplacian (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I x' t =
      particleLaplacian ψ I (diagEuclideanAction g x') t := by
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ψ (diagEuclideanAction g (Function.update x' I y)) t) =
        (fun z : EuclideanSpace ℝ (Fin 3) ↦
          ψ (Function.update (diagEuclideanAction g x') I z) t) ∘ g := by
    ext y; rw [Function.comp_apply, diagEuclideanAction_update]
  rw [particleLaplacian_def, hfun, TauCeti.laplacian_comp_affineIsometryEquiv_right,
    Function.comp_apply, particleLaplacian_def, diagEuclideanAction_apply]

/-- Contracting `particleSecondPartial_comp_diagEuclideanAction` via Jacobian orthogonality
agrees with `particleLaplacian_comp_diagEuclideanAction`. -/
theorem particleLaplacian_comp_diagEuclideanAction_via_secondPartial {N : ℕ} (g : RigidEuclidean3)
    {ψ : Config3 N → ℝ → ℂ} {I : Fin N} {x' : Config3 N} {t : ℝ}
    (hcd : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t) (diagEuclideanAction g x')) :
    ∑ i : Fin 3, particleSecondPartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i i x' t =
      particleLaplacian ψ I (diagEuclideanAction g x') t := by
  simp_rw [particleSecondPartial_comp_diagEuclideanAction g _ _ hcd]
  rw [Finset.sum_comm]
  have h1 : ∀ n : Fin 3,
      ∑ i : Fin 3, ∑ m : Fin 3,
        ((g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp m : ℂ) *
          ((g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp n : ℂ) *
          particleSecondPartial ψ I n m (diagEuclideanAction g x') t =
        particleSecondPartial ψ I n n (diagEuclideanAction g x') t := by
    intro n
    rw [Finset.sum_comm]
    have hinner : ∀ m : Fin 3,
        ∑ i : Fin 3,
          ((g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp m : ℂ) *
            ((g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp n : ℂ) *
            particleSecondPartial ψ I n m (diagEuclideanAction g x') t =
          (if m = n then (1 : ℂ) else 0) *
            particleSecondPartial ψ I n m (diagEuclideanAction g x') t := fun m ↦ by
      rw [← Finset.sum_mul]
      congr 1
      have horth := congrArg (fun r : ℝ ↦ (r : ℂ)) (rigidEuclidean_jacobian_orthogonal g m n)
      push_cast at horth
      convert horth using 1
      split_ifs <;> simp
    simp_rw [hinner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [h1]
  have hcd' : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t)
      (Function.update (diagEuclideanAction g x') I (diagEuclideanAction g x' I)) := by
    simpa only [Function.update_eq_self] using hcd
  have hcd_slot : ContDiffAt ℝ (2 : WithTop ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ψ (Function.update (diagEuclideanAction g x') I y) t)
      (diagEuclideanAction g x' I) :=
    hcd'.comp (diagEuclideanAction g x' I)
      (update_contDiff (diagEuclideanAction g x') I).contDiffAt
  exact (particleLaplacian_eq_sum_secondPartial
    ((hcd_slot.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))).symm

/-- Single-frame 1-particle spatial partial derivative chain rule. -/
theorem fderiv_comp_rigidEuclidean_single (g : RigidEuclidean3)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ} (i : Fin 3)
    {x' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (fun y ↦ ψ y t) (g x')) :
    fderiv ℝ (fun y ↦ ψ (g y) t) x' (EuclideanSpace.single i 1) =
      ∑ j : Fin 3,
        ((g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp j : ℂ) *
          fderiv ℝ (fun y ↦ ψ y t) (g x') (EuclideanSpace.single j 1) := by
  have hfd : fderiv ℝ (fun y ↦ ψ (g y) t) x' =
      (fderiv ℝ (fun y ↦ ψ y t) (g x')).comp (g.linearIsometryEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    (hdiff.hasFDerivAt.comp x' (rigidEuclidean_hasFDerivAt g x')).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ (fun y ↦ ψ y t) (g x'))
    (g.linearIsometryEquiv (EuclideanSpace.single i 1)) = _
  conv_lhs =>
    arg 2; rw [euclideanSpace_eq_sum_single (g.linearIsometryEquiv (EuclideanSpace.single i 1))]
  simp only [map_sum, map_smul, Complex.real_smul]

/-- Single-frame 1-particle Laplacian invariance under a rigid Euclidean motion. -/
theorem particleLaplacian_one_comp_rigidEuclidean (g : RigidEuclidean3)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    particleLaplacian (fun (x : Config3 1) τ ↦ ψ (g (x 0)) τ) 0 (fun _ ↦ x') t =
      Δ (fun y ↦ ψ y t) (g x') := by
  have h := particleLaplacian_comp_diagEuclideanAction g
    (fun (x : Config3 1) τ ↦ ψ (x 0) τ) 0 (fun _ ↦ x') t
  have hfun : (fun (x : Config3 1) τ ↦ ψ (g (x 0)) τ) =
      (fun x τ ↦ ψ ((diagEuclideanAction g x) 0) τ) := by
    ext x τ; rw [diagEuclideanAction_apply]
  rw [hfun, h, particleLaplacian_def]
  simp only [diagEuclideanAction_apply, Function.update_self]

end Papers.arxiv_2312_13540
