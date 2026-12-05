module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Determinant
public import Papers.arxiv_2307_12044.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Binary Collision Velocity Map Jacobians and Follower Inverse (`arXiv:2307.12044`)

Block-triangular determinant theorem, Fréchet derivatives, smoothness, exact Jacobian determinants
for follower (`lam = 0`) and leader (`lam = 1`) binary collision maps, global affine follower
inverse (`binaryPreVelZero`, `binaryVelMap_zero_bijective`), and 2D determinant witnesses
(`AF_arxiv.tex`: 289–315).
-/

public section

namespace Papers.arxiv_2307_12044

open Filter
open scoped RealInnerProductSpace Topology

local notation:max "Vel " d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Phase " d:max => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-! ### Block-triangular determinant and binary collision map Jacobians -/

section VelocityJacobian
variable {d nSrc : ℕ}

/-- Upper block-triangular determinant theorem on a product of finite free real vector spaces. -/
theorem det_linearMap_prod_upperTriangular {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [Module.Free ℝ E] [Module.Finite ℝ E]
    [AddCommGroup F] [Module ℝ F] [Module.Free ℝ F] [Module.Finite ℝ F]
    (D : (E × F) →ₗ[ℝ] (E × F)) (L : E →ₗ[ℝ] E)
    (hFst : ∀ v, (D (v, 0)).1 = L v) (hSnd : ∀ v w, (D (v, w)).2 = w) :
    LinearMap.det D = LinearMap.det L := by
  classical
  let b₁ := Module.Free.chooseBasis ℝ E; let b₂ := Module.Free.chooseBasis ℝ F
  have hmat : LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂) D = Matrix.fromBlocks
      (LinearMap.toMatrix b₁ b₁ L) (LinearMap.toMatrix b₂ b₁
        ((LinearMap.fst ℝ E F).comp (D.comp (LinearMap.inr ℝ E F)))) 0 (1 : Matrix _ _ ℝ) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [LinearMap.toMatrix_apply,
      Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr, hFst, hSnd, Matrix.one_apply,
      b₂.repr_self, Finsupp.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix (b₁.prod b₂), hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one, LinearMap.det_toMatrix]

/-- Block-triangular Jacobian determinant for `φ(v, w) = (ψ v w, w)` via `HasFDerivAt`. -/
theorem det_hasFDerivAt_prod_snd_fixed {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {ψ : E → F → E} {D : (E × F) →L[ℝ] (E × F)} {L : E →L[ℝ] E} {v : E} {w : F}
    (hD : HasFDerivAt (fun p : E × F ↦ (ψ p.1 p.2, p.2)) D (v, w))
    (hL : HasFDerivAt (fun u : E ↦ ψ u w) L v) : D.det = L.det := by
  have hSnd := (hasFDerivAt_snd.comp (v, w) hD).unique hasFDerivAt_snd
  have hComp : HasFDerivAt (fun u : E ↦ (ψ u w, w)) (D.comp ((ContinuousLinearMap.id ℝ E).prod
    0)) v := hD.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hasFDerivAt_const (𝕜 := ℝ) w v))
  exact det_linearMap_prod_upperTriangular (D : (E × F) →ₗ[ℝ] (E × F)) (L : E →ₗ[ℝ] E)
    (fun u ↦ by simpa using congrArg (fun f : E →L[ℝ] E ↦ f u) (hComp.fst.unique hL))
    (fun u y ↦ by simpa using congrArg (fun f : E × F →L[ℝ] F ↦ f (u, y)) hSnd)

/-- Determinant of a scalar multiple of the identity on `EuclideanSpace ℝ (Fin d)`. -/
theorem det_smul_id (c : ℝ) : (c • ContinuousLinearMap.id ℝ (Vel d)).det = c ^ d := by
  change LinearMap.det (c • (1 : Vel d →ₗ[ℝ] Vel d)) = _; rw [LinearMap.det_smul, map_one,
    mul_one, finrank_euclideanSpace_fin]

section FollowerMap
variable (P : SwarmParams d nSrc) (α : ℝ) (x xStar : Vel d)
/-- Affine form of the follower post-interaction velocity (`lam = 0`). -/
theorem binaryPostVel_zero_eq_affine (v vStar : Vel d) :
    binaryPostVel P α 0 x xStar v vStar = (1 - α * P.cAli) • v + (α * P.cAli) • vStar +
      α • (repulsionForce P.cRep x xStar + attractionForce P.cAtt x xStar) := by
  rw [binaryPostVel_zero, alignmentForce_def]; module
/-- Fréchet derivative of `v ↦ binaryPostVel P α 0 x xStar v vStar`. -/
theorem hasFDerivAt_binaryPostVel_zero (v vStar : Vel d) :
    HasFDerivAt (fun u ↦ binaryPostVel P α 0 x xStar u vStar)
      ((1 - α * P.cAli) • ContinuousLinearMap.id ℝ (Vel d)) v := by
  simp_rw [binaryPostVel_zero_eq_affine]
  exact (((hasFDerivAt_id v).const_smul (1 - α * P.cAli)).add_const _).add_const _
/-- Fréchet derivative of `binaryVelMap P α 0 x xStar`. -/
theorem hasFDerivAt_binaryVelMap_zero (vv : Phase d) :
    HasFDerivAt (binaryVelMap P α 0 x xStar) (ContinuousLinearMap.prod ((1 - α * P.cAli) •
      ContinuousLinearMap.fst ℝ _ _ + (α * P.cAli) • ContinuousLinearMap.snd ℝ _ _)
      (ContinuousLinearMap.snd ℝ _ _)) vv :=
  ((((hasFDerivAt_fst.const_smul (1 - α * P.cAli)).add (hasFDerivAt_snd.const_smul
    (α * P.cAli))).add_const (α • (repulsionForce P.cRep x xStar + attractionForce P.cAtt x
    xStar))).prodMk hasFDerivAt_snd).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      simp [binaryVelMap_def, binaryPostVel_zero_eq_affine])
/-- Smoothness (`ContDiff ℝ ⊤`) of `binaryVelMap P α 0 x xStar`. -/
theorem contDiff_binaryVelMap_zero : ContDiff ℝ ⊤ (binaryVelMap P α 0 x xStar) := by
  rw [show binaryVelMap P α 0 x xStar = fun p ↦ ((1 - α * P.cAli) • p.1 + (α * P.cAli) • p.2 +
      α • (repulsionForce P.cRep x xStar + attractionForce P.cAtt x xStar), p.2) by
    ext p i <;> simp [binaryVelMap_def, binaryPostVel_zero_eq_affine]]
  exact (((contDiff_fst.const_smul _).add (contDiff_snd.const_smul _)).add
    contDiff_const).prodMk contDiff_snd
/-- Exact Jacobian determinant `(1 - α * P.cAli) ^ d` for `binaryVelMap P α 0 x xStar`. -/
theorem det_fderiv_binaryVelMap_zero (vv : Phase d) :
    (fderiv ℝ (binaryVelMap P α 0 x xStar) vv).det = (1 - α * P.cAli) ^ d := by
  have hD := hasFDerivAt_binaryVelMap_zero P α x xStar vv; rw [hD.fderiv]
  exact (det_hasFDerivAt_prod_snd_fixed (hD.congr_of_eventuallyEq (Eventually.of_forall fun p ↦
    (binaryVelMap_def P α 0 x xStar p).symm)) (hasFDerivAt_binaryPostVel_zero P α x xStar
    vv.1 vv.2)).trans (det_smul_id _)
/-- Absolute Jacobian determinant `|1 - α * P.cAli| ^ d` for `binaryVelMap P α 0 x xStar`. -/
theorem abs_det_fderiv_binaryVelMap_zero (vv : Phase d) :
    |(fderiv ℝ (binaryVelMap P α 0 x xStar) vv).det| = |1 - α * P.cAli| ^ d := by
  rw [det_fderiv_binaryVelMap_zero, abs_pow]
/-- Explicit inverse velocity map for follower binary interactions when `1 - α * P.cAli ≠ 0`. -/
noncomputable def binaryPreVelZero (ww : Phase d) : Phase d :=
  ((1 - α * P.cAli)⁻¹ • (ww.1 - (α * P.cAli) • ww.2 -
    α • (repulsionForce P.cRep x xStar + attractionForce P.cAtt x xStar)), ww.2)
/-- Unfolding lemma for `binaryPreVelZero`. -/
theorem binaryPreVelZero_def (ww : Phase d) :
    binaryPreVelZero P α x xStar ww = ((1 - α * P.cAli)⁻¹ • (ww.1 - (α * P.cAli) • ww.2 -
      α • (repulsionForce P.cRep x xStar + attractionForce P.cAtt x xStar)), ww.2) := by rfl
@[simp, grind =] theorem binaryPreVelZero_snd (ww : Phase d) :
    (binaryPreVelZero P α x xStar ww).2 = ww.2 := by rfl
end FollowerMap

section FollowerInverse
variable {P : SwarmParams d nSrc} {α : ℝ}
/-- Left-inverse property `binaryPreVelZero (binaryVelMap P α 0 x xStar vv) = vv`. -/
theorem binaryPreVelZero_binaryVelMap (hα : 1 - α * P.cAli ≠ 0) (x xStar : Vel d)
    (vv : Phase d) : binaryPreVelZero P α x xStar (binaryVelMap P α 0 x xStar vv) = vv := by
  ext i <;> simp [binaryPreVelZero_def, binaryVelMap_def, binaryPostVel_zero_eq_affine]
  field_simp [hα]; ring
/-- Right-inverse property `binaryVelMap P α 0 x xStar (binaryPreVelZero ww) = ww`. -/
theorem binaryVelMap_binaryPreVelZero (hα : 1 - α * P.cAli ≠ 0) (x xStar : Vel d)
    (ww : Phase d) : binaryVelMap P α 0 x xStar (binaryPreVelZero P α x xStar ww) = ww := by
  ext i <;> simp [binaryPreVelZero_def, binaryVelMap_def, binaryPostVel_zero_eq_affine]
  field_simp [hα]; ring
/-- Explicit equivalence for `binaryVelMap P α 0 x xStar` whenever `1 - α * P.cAli ≠ 0`. -/
noncomputable def binaryVelMapZeroEquiv (hα : 1 - α * P.cAli ≠ 0) (x xStar : Vel d) :
    Phase d ≃ Phase d :=
  ⟨binaryVelMap P α 0 x xStar, binaryPreVelZero P α x xStar,
    binaryPreVelZero_binaryVelMap hα x xStar, binaryVelMap_binaryPreVelZero hα x xStar⟩
/-- Bijectivity of `binaryVelMap P α 0 x xStar` when `1 - α * P.cAli ≠ 0`. -/
theorem binaryVelMap_zero_bijective (hα : 1 - α * P.cAli ≠ 0) (x xStar : Vel d) :
    Function.Bijective (binaryVelMap P α 0 x xStar) := (binaryVelMapZeroEquiv hα x xStar).bijective
/-- Global injectivity of `binaryVelMap P α 0 x xStar` when `1 - α * P.cAli ≠ 0`. -/
theorem binaryVelMap_zero_injOn (hα : 1 - α * P.cAli ≠ 0) (x xStar : Vel d) :
    Set.InjOn (binaryVelMap P α 0 x xStar) Set.univ :=
  (binaryVelMap_zero_bijective hα x xStar).injective.injOn
end FollowerInverse

/-- Fréchet derivative of `selfPropulsion cV s` at `v`. -/
noncomputable def selfPropulsionFDeriv (cV s : ℝ) (v : Vel d) : Vel d →L[ℝ] Vel d :=
  (cV * (s - ‖v‖ ^ 2)) • ContinuousLinearMap.id ℝ (Vel d) - (2 * cV) • (innerSL ℝ v).smulRight v
/-- Unfolding lemma for `selfPropulsionFDeriv`. -/
theorem selfPropulsionFDeriv_def (cV s : ℝ) (v : Vel d) :
    selfPropulsionFDeriv cV s v = (cV * (s - ‖v‖ ^ 2)) • ContinuousLinearMap.id ℝ (Vel d) -
      (2 * cV) • (innerSL ℝ v).smulRight v := by rfl
@[simp, grind =] theorem selfPropulsionFDeriv_apply (cV s : ℝ) (v h : Vel d) :
    selfPropulsionFDeriv cV s v h = (cV * (s - ‖v‖ ^ 2)) • h - (2 * cV * ⟪v, h⟫) • v := by
  simp [selfPropulsionFDeriv_def, smul_smul]
/-- `HasFDerivAt` for `selfPropulsion cV s`. -/
theorem hasFDerivAt_selfPropulsion (cV s : ℝ) (v : Vel d) :
    HasFDerivAt (selfPropulsion cV s) (selfPropulsionFDeriv cV s v) v := by
  have hc : HasFDerivAt (fun u : Vel d ↦ cV * (s - ‖u‖ ^ 2)) ((-2 * cV) • innerSL ℝ v) v :=
    (((hasFDerivAt_const s v).sub (hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_mul
      cV).congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp; ring)
  exact ((hc.smul (hasFDerivAt_id v)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦
    selfPropulsion_def cV s u)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ by
      simp [selfPropulsionFDeriv_apply, sub_eq_add_neg, add_comm])
/-- Smoothness (`ContDiff ℝ ⊤`) of `selfPropulsion cV s`. -/
theorem contDiff_selfPropulsion (cV s : ℝ) :
    ContDiff ℝ ⊤ (selfPropulsion cV s : Vel d → Vel d) := by
  rw [show (selfPropulsion cV s : Vel d → Vel d) = fun v ↦ (cV * (s - ‖v‖ ^ 2)) • v by
    ext v i; simp [selfPropulsion_def]]
  exact (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).smul contDiff_id
/-- Fréchet derivative of `v ↦ binaryPostVel P α 1 x xStar v vStar`. -/
noncomputable def binaryPostVelOneFDeriv (P : SwarmParams d nSrc) (α : ℝ) (v : Vel d) :
    Vel d →L[ℝ] Vel d :=
  ContinuousLinearMap.id ℝ (Vel d) + α • selfPropulsionFDeriv P.cV P.s v
/-- Unfolding lemma for `binaryPostVelOneFDeriv`. -/
theorem binaryPostVelOneFDeriv_def (P : SwarmParams d nSrc) (α : ℝ) (v : Vel d) :
    binaryPostVelOneFDeriv P α v =
      ContinuousLinearMap.id ℝ (Vel d) + α • selfPropulsionFDeriv P.cV P.s v := by rfl
@[simp, grind =] theorem binaryPostVelOneFDeriv_apply (P : SwarmParams d nSrc) (α : ℝ)
    (v h : Vel d) : binaryPostVelOneFDeriv P α v h =
      (1 + α * P.cV * (P.s - ‖v‖ ^ 2)) • h - (2 * α * P.cV * ⟪v, h⟫) • v := by
  rw [binaryPostVelOneFDeriv_def]; simp [add_smul, smul_smul, sub_eq_add_neg]; module
/-- `HasFDerivAt` for `v ↦ binaryPostVel P α 1 x xStar v vStar`. -/
theorem hasFDerivAt_binaryPostVel_one (P : SwarmParams d nSrc) (α : ℝ) (x xStar v vStar : Vel d) :
    HasFDerivAt (fun u ↦ binaryPostVel P α 1 x xStar u vStar) (binaryPostVelOneFDeriv P α v) v := by
  have hc : HasFDerivAt (fun u ↦ α • (repulsionForce P.cRep x xStar + (sourceForce P.cSrc P.rBar
      P.eps P.sources x + centreForce P.cCtr P.rUnder P.eps P.xCenter x +
      selfPropulsion P.cV P.s u))) (α • selfPropulsionFDeriv P.cV P.s v) v :=
    (((hasFDerivAt_selfPropulsion P.cV P.s v).const_add _).const_add _).const_smul α
  rw [binaryPostVelOneFDeriv_def]; exact ((hasFDerivAt_id v).add hc).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ binaryPostVel_one P α x xStar u vStar)
/-- `HasFDerivAt` for `binaryVelMap P α 1 x xStar`. -/
theorem hasFDerivAt_binaryVelMap_one (P : SwarmParams d nSrc) (α : ℝ) (x xStar : Vel d)
    (vv : Phase d) : HasFDerivAt (binaryVelMap P α 1 x xStar)
      ((binaryPostVelOneFDeriv P α vv.1).prodMap (ContinuousLinearMap.id ℝ (Vel d))) vv :=
  ((((hasFDerivAt_binaryPostVel_one P α x xStar vv.1 vv.2).comp vv hasFDerivAt_fst).prodMk
    hasFDerivAt_snd).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      simp [binaryVelMap_def, binaryPostVel_one])).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)
/-- Smoothness (`ContDiff ℝ ⊤`) of `binaryVelMap P α 1 x xStar`. -/
theorem contDiff_binaryVelMap_one (P : SwarmParams d nSrc) (α : ℝ) (x xStar : Vel d) :
    ContDiff ℝ ⊤ (binaryVelMap P α 1 x xStar) := by
  rw [show binaryVelMap P α 1 x xStar = fun p ↦ (p.1 + α • (repulsionForce P.cRep x xStar +
      (sourceForce P.cSrc P.rBar P.eps P.sources x + centreForce P.cCtr P.rUnder P.eps P.xCenter x
      + selfPropulsion P.cV P.s p.1)), p.2) by
    ext p i <;> simp [binaryVelMap_def, binaryPostVel_one]]
  exact (contDiff_fst.add ((contDiff_const.add (contDiff_const.add ((contDiff_selfPropulsion P.cV
    P.s).comp (contDiff_fst (E := Vel d) (F := Vel d))))).const_smul α)).prodMk contDiff_snd

private lemma det_smul_id_add_smul_rankOne (hd : 1 ≤ d) (c k : ℝ) (v : Vel d) :
    (c • ContinuousLinearMap.id ℝ (Vel d) + k • (innerSL ℝ v).smulRight v).det =
      c ^ (d - 1) * (c + k * ‖v‖ ^ 2) := by
  let idE := ContinuousLinearMap.id ℝ (Vel d)
  have hEq : Set.EqOn (fun t : ℝ ↦ (t • idE + k • (innerSL ℝ v).smulRight v).det)
      (fun t ↦ t ^ (d - 1) * (t + k * ‖v‖ ^ 2)) {(0 : ℝ)}ᶜ := by
    intro t ht0; have ht : t ≠ 0 := ht0; let w := (t⁻¹ * k) • v
    have hfac : t • idE + k • (innerSL ℝ v).smulRight v = t • (idE + (innerSL ℝ v).smulRight w) :=
      ContinuousLinearMap.ext fun x ↦ by
        simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, idE, w,
          ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, smul_add, smul_smul,
            add_right_inj]
        congr 1; field_simp [ht]
    have hdet1 : ((idE + (innerSL ℝ v).smulRight w : Vel d →L[ℝ] Vel d) :
        Vel d →ₗ[ℝ] Vel d).det = 1 + ⟪v, w⟫ := by
      let f₁ := LinearMap.toSpanSingleton ℝ (Vel d) w
      let g₁ : Vel d →ₗ[ℝ] ℝ := (innerSL ℝ v : _ →ₗ[ℝ] ℝ)
      let bE := Module.finBasis ℝ (Vel d); let bR := Module.Basis.singleton Unit ℝ
      rw [show ((idE + (innerSL ℝ v).smulRight w : Vel d →L[ℝ] Vel d) : Vel d →ₗ[ℝ] Vel d) =
          1 + f₁.comp g₁ from
          LinearMap.ext fun x ↦ by simp [idE, f₁, g₁, LinearMap.toSpanSingleton_apply],
        ← LinearMap.det_toMatrix bE, map_add, LinearMap.toMatrix_one,
        LinearMap.toMatrix_comp bE bR bE f₁ g₁, Matrix.det_one_add_mul_comm,
        ← LinearMap.toMatrix_comp bR bE bR g₁ f₁, ← LinearMap.toMatrix_one bR, ← map_add,
        LinearMap.det_toMatrix bR, show (1 + g₁.comp f₁ : ℝ →ₗ[ℝ] ℝ) = (1 + ⟪v, w⟫) • 1 from
          LinearMap.ext fun x ↦ by simp [f₁, g₁, smul_eq_mul, real_inner_smul_right]; ring,
        LinearMap.det_smul, map_one, mul_one, Module.finrank_self, pow_one]
    dsimp only; rw [hfac, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.det_smul, finrank_euclideanSpace_fin, hdet1, show ⟪v, w⟫ = t⁻¹ * k * ‖v‖ ^ 2 by
      simp [w, inner_smul_right, mul_assoc], show t ^ d = t ^ (d - 1) * t by
      nth_rw 1 [← Nat.sub_add_cancel hd]; rw [pow_succ]]; field_simp [ht]
  exact congrArg (fun h : ℝ → ℝ ↦ h c) ((ContinuousLinearMap.continuous_det.comp
    ((continuous_id.smul continuous_const).add continuous_const)).ext_on
    (dense_compl_singleton 0) (by fun_prop) hEq)

/-- Exact Jacobian determinant of `binaryVelMap P α 1 x xStar` for `1 ≤ d`. -/
theorem det_fderiv_binaryVelMap_one (hd : 1 ≤ d) (P : SwarmParams d nSrc) (α : ℝ)
    (x xStar : Vel d) (vv : Phase d) : (fderiv ℝ (binaryVelMap P α 1 x xStar) vv).det =
      (1 + α * P.cV * (P.s - ‖vv.1‖ ^ 2)) ^ (d - 1) *
        (1 + α * P.cV * (P.s - 3 * ‖vv.1‖ ^ 2)) := by
  have hD := hasFDerivAt_binaryVelMap_one P α x xStar vv
  rw [hD.fderiv, det_hasFDerivAt_prod_snd_fixed (hD.congr_of_eventuallyEq (Eventually.of_forall
    fun p ↦ (binaryVelMap_def P α 1 x xStar p).symm))
    (hasFDerivAt_binaryPostVel_one P α x xStar vv.1 vv.2), show binaryPostVelOneFDeriv P α vv.1 =
      (1 + α * P.cV * (P.s - ‖vv.1‖ ^ 2)) • ContinuousLinearMap.id ℝ (Vel d) +
        (-(2 * α * P.cV)) • (innerSL ℝ vv.1).smulRight vv.1 from
      ContinuousLinearMap.ext fun h ↦ by simp [sub_eq_add_neg, add_smul, smul_smul],
    det_smul_id_add_smul_rankOne hd]; ring

/-- Global smoothness (`ContDiff ℝ ⊤`) of `binaryVelMap P α lam x xStar` for both labels. -/
theorem contDiff_binaryVelMap (P : SwarmParams d nSrc) (α : ℝ) (lam : Fin 2) (x xStar : Vel d) :
    ContDiff ℝ ⊤ (binaryVelMap P α lam x xStar) := by
  fin_cases lam
  exacts [contDiff_binaryVelMap_zero P α x xStar, contDiff_binaryVelMap_one P α x xStar]
/-- Global differentiability of `binaryVelMap P α lam x xStar` for both labels. -/
theorem differentiable_binaryVelMap (P : SwarmParams d nSrc) (α : ℝ) (lam : Fin 2)
    (x xStar : Vel d) : Differentiable ℝ (binaryVelMap P α lam x xStar) :=
  (contDiff_binaryVelMap P α lam x xStar).differentiable (by simp)

/-- Nonzero follower Jacobian determinant witness on `params2D` at `α = 0.01`. -/
theorem det_fderiv_binaryVelMap_zero_params2D_witness (x xStar : Vel 2) (vv : Phase 2) :
    (fderiv ℝ (binaryVelMap params2D (1 / 100) 0 x xStar) vv).det = (22 / 25 : ℝ) ^ 2 ∧
      (fderiv ℝ (binaryVelMap params2D (1 / 100) 0 x xStar) vv).det ≠ 0 := by
  rw [det_fderiv_binaryVelMap_zero]; simp only [params2D_def]; norm_num

/-- Nonzero leader Jacobian determinant witness on `params2D` at `α = 0.01`, `v = 0`. -/
theorem det_fderiv_binaryVelMap_one_params2D_witness (x xStar vStar : Vel 2) :
    (fderiv ℝ (binaryVelMap params2D (1 / 100) 1 x xStar) (0, vStar)).det = (9 / 4 : ℝ) ∧
      (fderiv ℝ (binaryVelMap params2D (1 / 100) 1 x xStar) (0, vStar)).det ≠ 0 := by
  rw [det_fderiv_binaryVelMap_one (by decide)]; simp only [params2D_def, norm_zero]; norm_num
end VelocityJacobian

end Papers.arxiv_2307_12044
