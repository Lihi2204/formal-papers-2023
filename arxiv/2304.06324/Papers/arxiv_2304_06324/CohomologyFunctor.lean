module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Zhao, Senrong Xu, Yu Qiao, "Post
   Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero weights, and their
   deformations", arXiv:2304.06324v1, https://arxiv.org/abs/2304.06324v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06324.Cohomology

/-!
# Functoriality of Cohomology of Relative Rota–Baxter Operators of Weight One

Continuation of Section 5.1 of Jia Zhao, Senrong Xu, and Yu Qiao, *"Post Lie-Yamaguti algebras,
relative Rota-Baxter operators of nonzero weights, and their deformations"* (`arXiv:2304.06324v1`):

- **Functoriality (`\label{pro1}`, `\label{w1}`, `\label{w2}`)**: `rboHomToRepHom`,
  `rboHom_descent_and_rep_intertwine`, `rboHomDescentEquiv`, `rboCochainMap`,
  `rboCoboundary_comp_rboCochainMap`, `rboCohomologyMap`, `rboCohomologyEquiv`.
- **Non-vacuity witnesses**: `fourDimCohomology_witness`, `fourDimFullRankCohomology_witness`.
-/

public section

namespace Papers.arxiv_2304_06324

universe u v w

/-! ### 5. Functoriality of representations, cochains, and cohomology -/

section Functoriality

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}
variable {act : LieYamaguti.Action LYG LYH} {T' T : H →ₗ[R] G}
variable (hT' : LieYamaguti.IsRelativeRotaBaxterOp act 1 T')
variable (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T)

/-- Pointwise intertwining `ψ_G (ρ_{T'}(u) x) = ρ_T(ψ_H u) (ψ_G x)`. -/
theorem psiG_rboRep_rho_apply (φ : LieYamaguti.RBOHom act T' T) (u : H) (x : G) :
    φ.psiG ((rboRep act T' hT').rho u x) = (rboRep act T hT).rho (φ.psiH u) (φ.psiG x) := by
  simp only [rboRep_rho, rboRho_apply, map_add, φ.psiG.map_bracket, φ.comm_op_apply, φ.map_rho]

/-- Operator intertwining `ψ_G ∘ₗ ρ_{T'}(u) = ρ_T(ψ_H u) ∘ₗ ψ_G`. -/
theorem rboRep_rho_comp_psiG (φ : LieYamaguti.RBOHom act T' T) (u : H) :
    φ.psiG.toLinearMap ∘ₗ (rboRep act T' hT').rho u =
      (rboRep act T hT).rho (φ.psiH u) ∘ₗ φ.psiG.toLinearMap :=
  LinearMap.ext (psiG_rboRep_rho_apply hT' hT φ u)

/-- Pointwise intertwining `ψ_G (μ_{T'}(u, v) x) = μ_T(ψ_H u, ψ_H v) (ψ_G x)`. -/
theorem psiG_rboRep_mu_apply (φ : LieYamaguti.RBOHom act T' T) (u v : H) (x : G) :
    φ.psiG ((rboRep act T' hT').theta u v x) =
      (rboRep act T hT).theta (φ.psiH u) (φ.psiH v) (φ.psiG x) := by
  simp only [rboRep_theta, rboMu_apply, map_sub, φ.psiG.map_triple, φ.comm_op_apply,
    φ.map_derivOp, φ.map_theta]

/-- Operator intertwining `ψ_G ∘ₗ μ_{T'}(u, v) = μ_T(ψ_H u, ψ_H v) ∘ₗ ψ_G`. -/
theorem rboRep_mu_comp_psiG (φ : LieYamaguti.RBOHom act T' T) (u v : H) :
    φ.psiG.toLinearMap ∘ₗ (rboRep act T' hT').theta u v =
      (rboRep act T hT).theta (φ.psiH u) (φ.psiH v) ∘ₗ φ.psiG.toLinearMap :=
  LinearMap.ext (psiG_rboRep_mu_apply hT' hT φ u v)

/-- Pointwise intertwining `ψ_G (D_{T'}(u, v) x) = D_T(ψ_H u, ψ_H v) (ψ_G x)`. -/
theorem psiG_rboRep_derivOp_apply (φ : LieYamaguti.RBOHom act T' T) (u v : H) (x : G) :
    φ.psiG ((rboRep act T' hT').derivOp u v x) =
      (rboRep act T hT).derivOp (φ.psiH u) (φ.psiH v) (φ.psiG x) := by
  simp only [rboRep_derivOp, rboDT_apply, map_sub, φ.psiG.map_triple, φ.comm_op_apply,
    φ.map_theta]

/-- Operator intertwining `ψ_G ∘ₗ D_{T'}(u, v) = D_T(ψ_H u, ψ_H v) ∘ₗ ψ_G`. -/
theorem rboRep_derivOp_comp_psiG (φ : LieYamaguti.RBOHom act T' T) (u v : H) :
    φ.psiG.toLinearMap ∘ₗ (rboRep act T' hT').derivOp u v =
      (rboRep act T hT).derivOp (φ.psiH u) (φ.psiH v) ∘ₗ φ.psiG.toLinearMap :=
  LinearMap.ext (psiG_rboRep_derivOp_apply hT' hT φ u v)

/-- Representation morphism `rboRep act T' hT' → (rboRep act T hT).comap (φ.toDescentHom ...)`. -/
def rboHomToRepHom (φ : LieYamaguti.RBOHom act T' T) :
    LieYamaguti.Representation.Hom (rboRep act T' hT')
      ((rboRep act T hT).comap (φ.toDescentHom hT' hT)) where
  toLinearMap := φ.psiG.toLinearMap
  map_rho' u x := by
    rw [(rboRep act T hT).comap_rho_apply, φ.toDescentHom_apply]
    exact psiG_rboRep_rho_apply hT' hT φ u x
  map_theta' u v x := by
    rw [(rboRep act T hT).comap_theta_apply, φ.toDescentHom_apply, φ.toDescentHom_apply]
    exact psiG_rboRep_mu_apply hT' hT φ u v x

/-- Pointwise evaluation of `rboHomToRepHom`. -/
@[simp] theorem rboHomToRepHom_apply (φ : LieYamaguti.RBOHom act T' T) (x : G) :
    rboHomToRepHom hT' hT φ x = φ.psiG x := by rfl

/-- **Proposition 5.6 (`\label{pro1}`, `main.tex:1087-1105`)**: combined functoriality theorem. -/
theorem rboHom_descent_and_rep_intertwine (φ : LieYamaguti.RBOHom act T' T) :
    (∀ u : H, φ.toDescentHom hT' hT u = φ.psiH u) ∧
    (∀ u : H,
      φ.psiG.toLinearMap ∘ₗ (rboRep act T' hT').rho u =
        (rboRep act T hT).rho (φ.toDescentHom hT' hT u) ∘ₗ φ.psiG.toLinearMap) ∧
    (∀ u v : H,
      φ.psiG.toLinearMap ∘ₗ (rboRep act T' hT').theta u v =
        (rboRep act T hT).theta (φ.toDescentHom hT' hT u) (φ.toDescentHom hT' hT v) ∘ₗ
          φ.psiG.toLinearMap) ∧
    (∀ u v : H,
      φ.psiG.toLinearMap ∘ₗ (rboRep act T' hT').derivOp u v =
        (rboRep act T hT).derivOp (φ.toDescentHom hT' hT u) (φ.toDescentHom hT' hT v) ∘ₗ
          φ.psiG.toLinearMap) := by
  refine ⟨φ.toDescentHom_apply hT' hT, fun u ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · rw [φ.toDescentHom_apply]; exact rboRep_rho_comp_psiG hT' hT φ u
  · rw [φ.toDescentHom_apply, φ.toDescentHom_apply]; exact rboRep_mu_comp_psiG hT' hT φ u v
  · rw [φ.toDescentHom_apply, φ.toDescentHom_apply]; exact rboRep_derivOp_comp_psiG hT' hT φ u v

/-- Lie–Yamaguti isomorphism on descent algebras when `φ.psiH` is bijective. -/
noncomputable def rboHomDescentEquiv (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) :
    LieYamaguti.Equiv (act.descentAlgebra T' hT') (act.descentAlgebra T hT) where
  toLinearEquiv := LinearEquiv.ofBijective (φ.toDescentHom hT' hT).toLinearMap (by
    have hfn : (⇑(φ.toDescentHom hT' hT).toLinearMap : H → H) = φ.psiH :=
      funext (φ.toDescentHom_apply hT' hT)
    rwa [hfn])
  map_bracket' := (φ.toDescentHom hT' hT).map_bracket
  map_triple' := (φ.toDescentHom hT' hT).map_triple

/-- Pointwise evaluation of `rboHomDescentEquiv`. -/
@[simp] theorem rboHomDescentEquiv_apply (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (u : H) :
    rboHomDescentEquiv hT' hT φ hψH u = φ.psiH u := φ.toDescentHom_apply hT' hT u

/-- Right-inverse cancellation `φ.psiH ((rboHomDescentEquiv hT' hT φ hψH).symm v) = v`. -/
theorem psiH_rboHomDescentEquiv_symm (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (v : H) :
    φ.psiH ((rboHomDescentEquiv hT' hT φ hψH).symm v) = v := by
  have h := (rboHomDescentEquiv hT' hT φ hψH).apply_symm_apply v
  rwa [rboHomDescentEquiv_apply] at h

private theorem psiG_rboRep_rho_symm (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (u : H) (x : G) :
    (rboRep act T hT).rho u (φ.psiG x) =
      φ.psiG ((rboRep act T' hT').rho ((rboHomDescentEquiv hT' hT φ hψH).symm u) x) := by
  conv_lhs => rw [← psiH_rboHomDescentEquiv_symm hT' hT φ hψH u]
  exact (psiG_rboRep_rho_apply hT' hT φ _ x).symm

private theorem psiG_rboRep_mu_symm (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (u v : H) (x : G) :
    (rboRep act T hT).theta u v (φ.psiG x) =
      φ.psiG ((rboRep act T' hT').theta ((rboHomDescentEquiv hT' hT φ hψH).symm u)
        ((rboHomDescentEquiv hT' hT φ hψH).symm v) x) := by
  conv_lhs =>
    rw [← psiH_rboHomDescentEquiv_symm hT' hT φ hψH u,
      ← psiH_rboHomDescentEquiv_symm hT' hT φ hψH v]
  exact (psiG_rboRep_mu_apply hT' hT φ _ _ x).symm

private theorem psiG_rboRep_derivOp_symm (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (u v : H) (x : G) :
    (rboRep act T hT).derivOp u v (φ.psiG x) =
      φ.psiG ((rboRep act T' hT').derivOp ((rboHomDescentEquiv hT' hT φ hψH).symm u)
        ((rboHomDescentEquiv hT' hT φ hψH).symm v) x) := by
  conv_lhs =>
    rw [← psiH_rboHomDescentEquiv_symm hT' hT φ hψH u,
      ← psiH_rboHomDescentEquiv_symm hT' hT φ hψH v]
  exact (psiG_rboRep_derivOp_apply hT' hT φ _ _ x).symm

private noncomputable def homPushforward (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) : (H →ₗ[R] G) →ₗ[R] (H →ₗ[R] G) where
  toFun α := φ.psiG.toLinearMap ∘ₗ α ∘ₗ
    ((rboHomDescentEquiv hT' hT φ hψH).symm : H ≃ₗ[R] H).toLinearMap
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

private theorem homPushforward_apply (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (α : H →ₗ[R] G) (w : H) :
    homPushforward hT' hT φ hψH α w =
      φ.psiG (α ((rboHomDescentEquiv hT' hT φ hψH).symm w)) := rfl

private noncomputable def multilinearPushforward {L₁ L₂ M₁ M₂ : Type*}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (σ : L₂ →ₗ[R] L₁) (τ : M₁ →ₗ[R] M₂) (k : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L₁) M₁ →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L₂) M₂ where
  toFun f := τ.compMultilinearMap (f.compLinearMap fun _ ↦ σ)
  map_add' _ _ := MultilinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := MultilinearMap.ext fun _ ↦ by simp

private theorem exteriorPower_map_wedgePair {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (f : M₁ →ₗ[R] M₂) (x y : M₁) :
    exteriorPower.map 2 f (LieYamaguti.wedgePair R x y) =
      LieYamaguti.wedgePair R (f x) (f y) := by
  rw [LieYamaguti.wedgePair_def, LieYamaguti.wedgePair_def, exteriorPower.map_apply_ιMulti]
  exact congrArg (exteriorPower.ιMulti R 2) (FinVec.map_eq (⇑f) ![x, y]).symm

private theorem mapLeftLeibnizWedge_symm_val [Invertible (2 : R)]
    (φ : LieYamaguti.RBOHom act T' T) (hψH : Function.Bijective φ.psiH)
    (U : LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT)) :
    ((rboHomDescentEquiv hT' hT φ hψH).symm.toHom.mapLeftLeibnizWedge U).val =
      exteriorPower.map 2
        (((rboHomDescentEquiv hT' hT φ hψH).symm : H ≃ₗ[R] H) : H →ₗ[R] H) U.val := by
  let e := rboHomDescentEquiv hT' hT φ hψH
  let lhs : LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT) →ₗ[R] ⋀[R]^2 H :=
    (LieYamaguti.LeftLeibnizWedge.linearEquiv (act.descentAlgebra T' hT')).toLinearMap ∘ₗ
      e.symm.toHom.mapLeftLeibnizWedge.toLinearMap
  let rhs : LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT) →ₗ[R] ⋀[R]^2 H :=
    exteriorPower.map 2 ((e.symm : H ≃ₗ[R] H) : H →ₗ[R] H) ∘ₗ
      (LieYamaguti.LeftLeibnizWedge.linearEquiv (act.descentAlgebra T hT)).toLinearMap
  have hEq : lhs = rhs := LieYamaguti.LeftLeibnizWedge.linearMap_ext_mkPair fun u v ↦ by
    simp only [lhs, rhs, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LeibnizHom.coe_toLinearMap, LieYamaguti.Hom.mapLeftLeibnizWedge_mkPair,
      LieYamaguti.LeftLeibnizWedge.linearEquiv_apply, LieYamaguti.LeftLeibnizWedge.mkPair_val,
      exteriorPower_map_wedgePair, LieYamaguti.Equiv.toHom_apply]; rfl
  simpa only [lhs, rhs, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LeibnizHom.coe_toLinearMap, LieYamaguti.LeftLeibnizWedge.linearEquiv_apply] using
    DFunLike.congr_fun hEq U

private theorem wedge_ext_apply {M : Type*} [AddCommGroup M] [Module R M]
    (f g : LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT) →ₗ[R] M)
    (h : ∀ u v : H, f (LieYamaguti.LeftLeibnizWedge.mkPair _ u v) =
      g (LieYamaguti.LeftLeibnizWedge.mkPair _ u v))
    (U : LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT)) : f U = g U :=
  DFunLike.congr_fun (LieYamaguti.LeftLeibnizWedge.linearMap_ext_mkPair h) U

private theorem liftDerivOp_intertwine [Invertible (2 : R)] (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH)
    (U : LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT)) (x : G) :
    (rboRep act T hT).liftDerivOp U (φ.psiG x) =
      φ.psiG ((rboRep act T' hT').liftDerivOp
        ((rboHomDescentEquiv hT' hT φ hψH).symm.toHom.mapLeftLeibnizWedge U) x) :=
  wedge_ext_apply hT ((rboRep act T hT).liftDerivOp.flip (φ.psiG x))
    (φ.psiG.toLinearMap ∘ₗ (rboRep act T' hT').liftDerivOp.flip x ∘ₗ
      (rboHomDescentEquiv hT' hT φ hψH).symm.toHom.mapLeftLeibnizWedge.toLinearMap)
    (fun u v ↦ by
      simp only [LinearMap.flip_apply, LinearMap.comp_apply, LeibnizHom.coe_toLinearMap,
        LieYamaguti.Hom.mapLeftLeibnizWedge_mkPair, LieYamaguti.Representation.liftDerivOp_mkPair,
        LieYamaguti.Equiv.toHom_apply, LieYamaguti.Hom.coe_toLinearMap,
        psiG_rboRep_derivOp_symm hT' hT φ hψH]) U

private theorem coboundaryIZero_intertwine [Invertible (2 : R)]
    (φ : LieYamaguti.RBOHom act T' T) (hψH : Function.Bijective φ.psiH) (α : H →ₗ[R] G)
    (U : LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT)) :
    (rboRep act T hT).coboundaryIZero (homPushforward hT' hT φ hψH α) U =
      φ.psiG ((rboRep act T' hT').coboundaryIZero α
        ((rboHomDescentEquiv hT' hT φ hψH).symm.toHom.mapLeftLeibnizWedge U)) :=
  wedge_ext_apply hT ((rboRep act T hT).coboundaryIZero (homPushforward hT' hT φ hψH α))
    (φ.psiG.toLinearMap ∘ₗ (rboRep act T' hT').coboundaryIZero α ∘ₗ
      (rboHomDescentEquiv hT' hT φ hψH).symm.toHom.mapLeftLeibnizWedge.toLinearMap)
    (fun u v ↦ by
      simp only [LinearMap.comp_apply, LeibnizHom.coe_toLinearMap,
        LieYamaguti.Hom.mapLeftLeibnizWedge_mkPair,
        LieYamaguti.Representation.coboundaryIZero_mkPair, homPushforward_apply,
        LieYamaguti.Equiv.toHom_apply, psiG_rboRep_rho_symm hT' hT φ hψH,
        ← (rboHomDescentEquiv hT' hT φ hψH).symm.map_bracket u v, ← map_sub]; rfl) U

private theorem homBimodule_lact_intertwine [Invertible (2 : R)]
    (φ : LieYamaguti.RBOHom act T' T) (hψH : Function.Bijective φ.psiH)
    (U : LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT)) (α : H →ₗ[R] G) :
    (rboRep act T hT).homBimodule.lact U (homPushforward hT' hT φ hψH α) =
      homPushforward hT' hT φ hψH ((rboRep act T' hT').homBimodule.lact
        ((rboHomDescentEquiv hT' hT φ hψH).symm.toHom.mapLeftLeibnizWedge U) α) :=
  wedge_ext_apply hT ((rboRep act T hT).homBimodule.lact.flip (homPushforward hT' hT φ hψH α))
    (homPushforward hT' hT φ hψH ∘ₗ (rboRep act T' hT').homBimodule.lact.flip α ∘ₗ
      (rboHomDescentEquiv hT' hT φ hψH).symm.toHom.mapLeftLeibnizWedge.toLinearMap)
    (fun u v ↦ LinearMap.ext fun w ↦ by
      simp only [LinearMap.flip_apply, LinearMap.comp_apply, LeibnizHom.coe_toLinearMap,
        LieYamaguti.Hom.mapLeftLeibnizWedge_mkPair,
        LieYamaguti.Representation.homBimodule_lact_mkPair, homPushforward_apply,
        LieYamaguti.Equiv.toHom_apply, psiG_rboRep_derivOp_symm hT' hT φ hψH,
        ← (rboHomDescentEquiv hT' hT φ hψH).symm.map_triple u v w, ← map_sub]) U

private theorem homBimodule_ract_intertwine [Invertible (2 : R)]
    (φ : LieYamaguti.RBOHom act T' T) (hψH : Function.Bijective φ.psiH) (α : H →ₗ[R] G)
    (U : LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT)) :
    (rboRep act T hT).homBimodule.ract (homPushforward hT' hT φ hψH α) U =
      homPushforward hT' hT φ hψH ((rboRep act T' hT').homBimodule.ract α
        ((rboHomDescentEquiv hT' hT φ hψH).symm.toHom.mapLeftLeibnizWedge U)) :=
  wedge_ext_apply hT ((rboRep act T hT).homBimodule.ract (homPushforward hT' hT φ hψH α))
    (homPushforward hT' hT φ hψH ∘ₗ (rboRep act T' hT').homBimodule.ract α ∘ₗ
      (rboHomDescentEquiv hT' hT φ hψH).symm.toHom.mapLeftLeibnizWedge.toLinearMap)
    (fun u v ↦ LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, LeibnizHom.coe_toLinearMap,
        LieYamaguti.Hom.mapLeftLeibnizWedge_mkPair,
        LieYamaguti.Representation.homBimodule_ract_mkPair, homPushforward_apply,
        LieYamaguti.Equiv.toHom_apply, psiG_rboRep_mu_symm hT' hT φ hψH,
        psiG_rboRep_derivOp_symm hT' hT φ hψH,
        ← (rboHomDescentEquiv hT' hT φ hψH).symm.map_triple u v w, ← map_sub, ← map_add]) U

/-- **Theorem 5.7 (`\label{w1}`, `\label{w2}`)**: cochain map `p : ℭ_{T'}^n →ₗ[R] ℭ_T^n`. -/
noncomputable def rboCochainMap (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) :
    (n : ℕ) → RBOCochain act T' hT' n →ₗ[R] RBOCochain act T hT n
  | 0 => (RBOCochain.zeroEquiv act T hT).symm.toLinearMap ∘ₗ
      exteriorPower.map 2 φ.psiG.toLinearMap ∘ₗ (RBOCochain.zeroEquiv act T' hT').toLinearMap
  | 1 => (RBOCochain.oneEquiv act T hT).symm.toLinearMap ∘ₗ
      homPushforward hT' hT φ hψH ∘ₗ (RBOCochain.oneEquiv act T' hT').toLinearMap
  | n + 2 =>
      let wMap := exteriorPower.map 2
        (((rboHomDescentEquiv hT' hT φ hψH).symm : H ≃ₗ[R] H) : H →ₗ[R] H)
      (RBOCochain.succSuccEquiv act T hT n).symm.toLinearMap ∘ₗ
        (((multilinearPushforward wMap φ.psiG.toLinearMap (n + 1)).comp (LinearMap.fst R _ _)).prod
          ((multilinearPushforward wMap (homPushforward hT' hT φ hψH) (n + 1)).comp
            (LinearMap.snd R _ _))) ∘ₗ
        (RBOCochain.succSuccEquiv act T' hT' n).toLinearMap

/-- Explicit degree-`0` evaluation formula for `rboCochainMap`. -/
theorem zeroEquiv_rboCochainMap_zero_apply (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (c : RBOCochain act T' hT' 0) :
    RBOCochain.zeroEquiv act T hT (rboCochainMap hT' hT φ hψH 0 c) =
      exteriorPower.map 2 φ.psiG.toLinearMap (RBOCochain.zeroEquiv act T' hT' c) := by
  rw [rboCochainMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- Explicit degree-`1` evaluation formula for `rboCochainMap`: `(p f)(v) = ψ_G (f (ψ_H⁻¹ v))`. -/
theorem oneEquiv_rboCochainMap_one_apply (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (c : RBOCochain act T' hT' 1) (v : H) :
    RBOCochain.oneEquiv act T hT (rboCochainMap hT' hT φ hψH 1 c) v =
      φ.psiG (RBOCochain.oneEquiv act T' hT' c
        ((rboHomDescentEquiv hT' hT φ hψH).symm v)) := by
  rw [rboCochainMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]; rfl

/-- Explicit first-component (`p_I`) evaluation formula for `rboCochainMap` in degree `n + 2`. -/
@[simp] theorem rboCochainMap_succ_succ_fst_apply (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (n : ℕ) (fg : RBOCochain act T' hT' (n + 2))
    (U : Fin (n + 1) → ⋀[R]^2 H) :
    (RBOCochain.succSuccEquiv act T hT n (rboCochainMap hT' hT φ hψH (n + 2) fg)).1 U =
      φ.psiG ((RBOCochain.succSuccEquiv act T' hT' n fg).1 fun k ↦
        exteriorPower.map 2
          (((rboHomDescentEquiv hT' hT φ hψH).symm : H ≃ₗ[R] H) : H →ₗ[R] H) (U k)) := by
  rw [rboCochainMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]; rfl

/-- Explicit second-component (`p_II`) evaluation formula for `rboCochainMap` in degree `n + 2`. -/
@[simp] theorem rboCochainMap_succ_succ_snd_apply (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (n : ℕ) (fg : RBOCochain act T' hT' (n + 2))
    (U : Fin (n + 1) → ⋀[R]^2 H) (v : H) :
    (RBOCochain.succSuccEquiv act T hT n (rboCochainMap hT' hT φ hψH (n + 2) fg)).2 U v =
      φ.psiG ((RBOCochain.succSuccEquiv act T' hT' n fg).2
        (fun k ↦ exteriorPower.map 2
          (((rboHomDescentEquiv hT' hT φ hψH).symm : H ≃ₗ[R] H) : H →ₗ[R] H) (U k))
        ((rboHomDescentEquiv hT' hT φ hψH).symm v)) := by
  rw [rboCochainMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]; rfl

private theorem homPushforward_succSucc_snd (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (m : ℕ) (fg : RBOCochain act T' hT' (m + 2))
    (U : Fin (m + 1) → ⋀[R]^2 H) :
    (LieYamaguti.Cochain.succSuccEquiv R H G m
      (RBOCochain.succEquiv act T hT (m + 1) (rboCochainMap hT' hT φ hψH (m + 2) fg))).2 U =
      homPushforward hT' hT φ hψH
        ((LieYamaguti.Cochain.succSuccEquiv R H G m
          (RBOCochain.succEquiv act T' hT' (m + 1) fg)).2
          (fun i ↦ exteriorPower.map 2
            (((rboHomDescentEquiv hT' hT φ hψH).symm : H ≃ₗ[R] H) : H →ₗ[R] H) (U i))) :=
  LinearMap.ext fun u ↦ by
    rw [← RBOCochain.succSuccEquiv_apply, ← RBOCochain.succSuccEquiv_apply]
    exact rboCochainMap_succ_succ_snd_apply hT' hT φ hψH m fg U u

private theorem rboCoboundary_rboCochainMap_succ_succ [Invertible (2 : R)]
    (φ : LieYamaguti.RBOHom act T' T) (hψH : Function.Bijective φ.psiH) (m : ℕ)
    (fg : RBOCochain act T' hT' (m + 2)) :
    rboCoboundary act T hT (m + 2) (rboCochainMap hT' hT φ hψH (m + 2) fg) =
      rboCochainMap hT' hT φ hψH (m + 2 + 1) (rboCoboundary act T' hT' (m + 2) fg) := by
  let e := rboHomDescentEquiv hT' hT φ hψH
  let σ := e.symm.toHom.mapLeftLeibnizWedge
  let wMap := exteriorPower.map 2 ((e.symm : H ≃ₗ[R] H) : H →ₗ[R] H)
  have hval : ∀ {k : ℕ} (f : Fin k → LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT)),
      (fun i ↦ wMap (f i).val) = fun i ↦ (σ (f i)).val :=
    fun f ↦ funext fun i ↦ (mapLeftLeibnizWedge_symm_val hT' hT φ hψH (f i)).symm
  have hinit : ∀ (X : Fin (m + 2) → LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT)),
      (fun i : Fin (m + 1) ↦ (Fin.init (fun l ↦ σ (X l)) i).val) =
        fun i ↦ wMap (Fin.init X i).val :=
    fun X ↦ (hval (Fin.init X)).symm
  have hrem : ∀ (X : Fin (m + 2) → LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT))
      (i : Fin (m + 1)),
      (fun k : Fin (m + 1) ↦ (i.castSucc.removeNth (fun l ↦ σ (X l)) k).val) =
        fun k ↦ wMap (i.castSucc.removeNth X k).val :=
    fun X i ↦ (hval (i.castSucc.removeNth X)).symm
  have hupd : ∀ (X : Fin (m + 2) → LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT))
      (i j : Fin (m + 1)),
      (fun k : Fin (m + 1) ↦
        (Function.update (i.castSucc.removeNth (fun l ↦ σ (X l))) j
          ⁅σ (X i.castSucc), σ (X (Fin.succ j))⁆ k).val) =
      fun k ↦ wMap (Function.update (i.castSucc.removeNth X) j
        ⁅X i.castSucc, X (Fin.succ j)⁆ k).val := fun X i j ↦ funext fun k ↦ by
    rcases eq_or_ne j k with rfl | hne
    · simp only [Function.update_self, ← σ.map_lie]
      exact mapLeftLeibnizWedge_symm_val hT' hT φ hψH ⁅X i.castSucc, X (Fin.succ j)⁆
    · simp only [Function.update_of_ne hne.symm]
      exact mapLeftLeibnizWedge_symm_val hT' hT φ hψH (i.castSucc.removeNth X k)
  apply (RBOCochain.succSuccEquiv act T hT (m + 1)).injective
  refine Prod.ext (MultilinearMap.ext fun w ↦ ?_)
    (MultilinearMap.ext fun w ↦ LinearMap.ext fun z ↦ ?_)
  · let X : Fin (m + 2) → LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT) := fun i ↦ ⟨w i⟩
    rw [RBOCochain.succSuccEquiv_apply, succEquiv_rboCoboundary_succ,
      (rboRep act T hT).coboundary_succ_succ_fst m _ X, rboCochainMap_succ_succ_fst_apply,
      hval X, RBOCochain.succSuccEquiv_apply, succEquiv_rboCoboundary_succ,
      (rboRep act T' hT').coboundary_succ_succ_fst m _ (fun i ↦ σ (X i)),
      homPushforward_succSucc_snd hT' hT φ hψH m fg (fun i ↦ (Fin.init X i).val)]
    simp_rw [← RBOCochain.succSuccEquiv_apply,
      rboCochainMap_succ_succ_fst_apply hT' hT φ hψH m fg,
      coboundaryIZero_intertwine hT' hT φ hψH, liftDerivOp_intertwine hT' hT φ hψH,
      hinit X, hrem X, hupd X]
    simp only [map_add, map_sum, map_zsmul]; rfl
  · let X : Fin (m + 2) → LieYamaguti.LeftLeibnizWedge (act.descentAlgebra T hT) := fun i ↦ ⟨w i⟩
    rw [RBOCochain.succSuccEquiv_apply, succEquiv_rboCoboundary_succ,
      (rboRep act T hT).coboundary_succ_succ_snd m _ X z, rboCochainMap_succ_succ_snd_apply,
      hval X, RBOCochain.succSuccEquiv_apply, succEquiv_rboCoboundary_succ,
      (rboRep act T' hT').coboundary_succ_succ_snd m _ (fun i ↦ σ (X i)) (e.symm z)]
    simp_rw [homPushforward_succSucc_snd hT' hT φ hψH m fg,
      homBimodule_lact_intertwine hT' hT φ hψH, homBimodule_ract_intertwine hT' hT φ hψH,
      hinit X, hrem X, hupd X]
    simp only [homPushforward_apply, map_add, map_sum, map_zsmul]; rfl

/-- Pointwise cochain-map theorem: `rboCochainMap hT' hT φ hψH` commutes with `rboCoboundary`. -/
@[simp] theorem rboCoboundary_rboCochainMap_apply [Invertible (2 : R)]
    (φ : LieYamaguti.RBOHom act T' T) (hψH : Function.Bijective φ.psiH) :
    ∀ (n : ℕ) (c : RBOCochain act T' hT' n),
      rboCoboundary act T hT n (rboCochainMap hT' hT φ hψH n c) =
        rboCochainMap hT' hT φ hψH (n + 1) (rboCoboundary act T' hT' n c)
  | 0, c => by
      apply (RBOCochain.oneEquiv act T hT).injective; ext v
      let lhs : ⋀[R]^2 G →ₗ[R] (H →ₗ[R] G) :=
        (RBOCochain.oneEquiv act T hT).toLinearMap ∘ₗ rboCoboundary act T hT 0 ∘ₗ
          (RBOCochain.zeroEquiv act T hT).symm.toLinearMap ∘ₗ exteriorPower.map 2 φ.psiG.toLinearMap
      let rhs : ⋀[R]^2 G →ₗ[R] (H →ₗ[R] G) :=
        (RBOCochain.oneEquiv act T hT).toLinearMap ∘ₗ rboCochainMap hT' hT φ hψH 1 ∘ₗ
          (RBOCochain.succEquiv act T' hT' 0).symm.toLinearMap ∘ₗ rboZeroCoboundary act T'
      have hEq : lhs = rhs := LieYamaguti.linearMap_ext_wedgePair fun x y ↦
        LinearMap.ext fun u ↦ by
          dsimp only [lhs, rhs, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [exteriorPower_map_wedgePair, rboOneEquiv_rboCoboundary_zero_wedgePair_apply,
            oneEquiv_rboCochainMap_one_apply, RBOCochain.oneEquiv_apply,
            LinearEquiv.apply_symm_apply, oneEquiv_rboZeroCoboundary_wedgePair,
            rboZeroCoboundaryPair_apply, LieYamaguti.Hom.coe_toLinearMap]; symm
          rw [map_sub, φ.psiG.map_triple, φ.comm_op_apply, φ.comm_op_apply,
            psiH_rboHomDescentEquiv_symm hT' hT φ hψH u, φ.map_derivOp,
            psiH_rboHomDescentEquiv_symm hT' hT φ hψH u]
      have h0 : rboCochainMap hT' hT φ hψH 0 c =
          (RBOCochain.zeroEquiv act T hT).symm
            (exteriorPower.map 2 φ.psiG.toLinearMap (RBOCochain.zeroEquiv act T' hT' c)) := by
        rw [← zeroEquiv_rboCochainMap_zero_apply, LinearEquiv.symm_apply_apply]
      have h1 : rboCoboundary act T' hT' 0 c =
          (RBOCochain.succEquiv act T' hT' 0).symm
            (rboZeroCoboundary act T' (RBOCochain.zeroEquiv act T' hT' c)) := by
        rw [← succEquiv_rboCoboundary_zero, LinearEquiv.symm_apply_apply]
      rw [h0, h1]
      exact DFunLike.congr_fun (DFunLike.congr_fun hEq (RBOCochain.zeroEquiv act T' hT' c)) v
  | 1, c => by
      have hwp : ∀ u v : H, (fun k : Fin 1 ↦
          exteriorPower.map 2
            (((rboHomDescentEquiv hT' hT φ hψH).symm : H ≃ₗ[R] H) : H →ₗ[R] H)
            (![LieYamaguti.wedgePair R u v] k)) =
          ![LieYamaguti.wedgePair R ((rboHomDescentEquiv hT' hT φ hψH).symm u)
            ((rboHomDescentEquiv hT' hT φ hψH).symm v)] := fun u v ↦ by
        funext i; rw [Subsingleton.elim i 0]
        exact exteriorPower_map_wedgePair
          (((rboHomDescentEquiv hT' hT φ hψH).symm : H ≃ₗ[R] H) : H →ₗ[R] H) u v
      refine rboCochain_two_ext (fun u v ↦ ?_) (fun u v w ↦ ?_)
      · rw [RBOCochain.succSuccEquiv_apply, succEquiv_rboCoboundary_succ,
          (rboRep act T hT).coboundary_one_fst, rboCochainMap_succ_succ_fst_apply, hwp,
          RBOCochain.succSuccEquiv_apply, succEquiv_rboCoboundary_succ,
          (rboRep act T' hT').coboundary_one_fst]
        simp only [← RBOCochain.oneEquiv_apply, oneEquiv_rboCochainMap_one_apply,
          psiG_rboRep_rho_apply hT' hT φ, ← (rboHomDescentEquiv hT' hT φ hψH).symm.map_bracket u v,
          psiH_rboHomDescentEquiv_symm hT' hT φ hψH, map_sub]
      · rw [RBOCochain.succSuccEquiv_apply, succEquiv_rboCoboundary_succ,
          (rboRep act T hT).coboundary_one_snd, rboCochainMap_succ_succ_snd_apply, hwp,
          RBOCochain.succSuccEquiv_apply, succEquiv_rboCoboundary_succ,
          (rboRep act T' hT').coboundary_one_snd]
        simp only [← RBOCochain.oneEquiv_apply, oneEquiv_rboCochainMap_one_apply,
          psiG_rboRep_derivOp_apply hT' hT φ, psiG_rboRep_mu_apply hT' hT φ,
          ← (rboHomDescentEquiv hT' hT φ hψH).symm.map_triple u v w,
          psiH_rboHomDescentEquiv_symm hT' hT φ hψH, map_add, map_sub]
  | m + 2, fg => rboCoboundary_rboCochainMap_succ_succ hT' hT φ hψH m fg

/-- Operator cochain-map equation `(∂^n).comp p^n = p^{n+1}.comp (∂'^n)` in all degrees `n`. -/
theorem rboCoboundary_comp_rboCochainMap [Invertible (2 : R)] (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (n : ℕ) :
    (rboCoboundary act T hT n).comp (rboCochainMap hT' hT φ hψH n) =
      (rboCochainMap hT' hT φ hψH (n + 1)).comp (rboCoboundary act T' hT' n) :=
  LinearMap.ext (rboCoboundary_rboCochainMap_apply hT' hT φ hψH n)

/-- `rboCochainMap` maps cocycles in `rboCocycles act T' hT' n` into `rboCocycles act T hT n`. -/
theorem rboCochainMap_mem_rboCocycles [Invertible (2 : R)] (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) {n : ℕ} {c : RBOCochain act T' hT' n}
    (hc : c ∈ rboCocycles act T' hT' n) :
    rboCochainMap hT' hT φ hψH n c ∈ rboCocycles act T hT n := by
  rw [mem_rboCocycles_iff] at hc ⊢; rw [rboCoboundary_rboCochainMap_apply, hc, map_zero]

/-- `rboCochainMap` maps coboundaries into `rboCoboundaries act T hT n`. -/
theorem rboCochainMap_mem_rboCoboundaries [Invertible (2 : R)]
    (φ : LieYamaguti.RBOHom act T' T) (hψH : Function.Bijective φ.psiH) :
    ∀ {n : ℕ} {c : RBOCochain act T' hT' n},
      c ∈ rboCoboundaries act T' hT' n →
        rboCochainMap hT' hT φ hψH n c ∈ rboCoboundaries act T hT n
  | 0, _, hc => by rw [rboCoboundaries_zero, Submodule.mem_bot] at hc ⊢; rw [hc, map_zero]
  | n + 1, _, hc => by
      rw [mem_rboCoboundaries_succ_iff] at hc ⊢
      rcases hc with ⟨b, rfl⟩
      exact ⟨rboCochainMap hT' hT φ hψH n b, rboCoboundary_rboCochainMap_apply hT' hT φ hψH n b⟩

/-- **Theorem 5.7 (cohomology map)**: induced `R`-linear map `p_* : ℋ_{T'}^n →ₗ[R] ℋ_T^n`. -/
noncomputable def rboCohomologyMap [Invertible (2 : R)] (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (n : ℕ) :
    RBOCohomology act T' hT' n →ₗ[R] RBOCohomology act T hT n :=
  Submodule.mapQ
    ((rboCoboundaries act T' hT' n).comap (rboCocycles act T' hT' n).subtype)
    ((rboCoboundaries act T hT n).comap (rboCocycles act T hT n).subtype)
    ((rboCochainMap hT' hT φ hψH n).restrict fun _ hc ↦
      rboCochainMap_mem_rboCocycles hT' hT φ hψH hc)
    (fun _ hz ↦ rboCochainMap_mem_rboCoboundaries hT' hT φ hψH hz)

/-- Evaluating `rboCohomologyMap` on a cohomology class `mkRBOCohomology act T' hT' n z`. -/
@[simp] theorem rboCohomologyMap_mk [Invertible (2 : R)] (φ : LieYamaguti.RBOHom act T' T)
    (hψH : Function.Bijective φ.psiH) (n : ℕ) (z : rboCocycles act T' hT' n) :
    rboCohomologyMap hT' hT φ hψH n (mkRBOCohomology act T' hT' n z) =
      mkRBOCohomology act T hT n ⟨rboCochainMap hT' hT φ hψH n z.1,
        rboCochainMap_mem_rboCocycles hT' hT φ hψH z.2⟩ := by
  rw [rboCohomologyMap, mkRBOCohomology_def, mkRBOCohomology_def]; rfl

/-- Functoriality on identity: `rboCochainMap` of `LieYamaguti.RBOHom.id` is `LinearMap.id`. -/
@[simp] theorem rboCochainMap_id
    (hψH : Function.Bijective (LieYamaguti.RBOHom.id act T).psiH) (n : ℕ) :
    rboCochainMap hT hT (LieYamaguti.RBOHom.id act T) hψH n = LinearMap.id := by
  let d₀ := rboHomDescentEquiv hT hT (LieYamaguti.RBOHom.id act T) hψH
  have heD : d₀.symm = LieYamaguti.Equiv.refl := by
    apply LieYamaguti.Equiv.ext; intro u; apply EquivLike.injective d₀
    rw [d₀.apply_symm_apply, LieYamaguti.Equiv.refl_apply, rboHomDescentEquiv_apply,
      LieYamaguti.RBOHom.id_psiH, LieYamaguti.Hom.id_apply]
  have hwMap : exteriorPower.map 2 ((d₀.symm : H ≃ₗ[R] H) : H →ₗ[R] H) = LinearMap.id := by
    rw [show (((d₀.symm : H ≃ₗ[R] H) : H →ₗ[R] H)) = LinearMap.id from
      LinearMap.ext fun u ↦ by change d₀.symm u = u; rw [heD, LieYamaguti.Equiv.refl_apply],
      exteriorPower.map_id]
  have hτ : homPushforward hT hT (LieYamaguti.RBOHom.id act T) hψH = LinearMap.id := by
    ext α v; change (LieYamaguti.RBOHom.id act T).psiG (α (d₀.symm v)) = α v
    rw [heD, LieYamaguti.Equiv.refl_apply, LieYamaguti.RBOHom.id_psiG, LieYamaguti.Hom.id_apply]
  rcases n with _ | _ | n
  · refine LinearMap.ext fun c ↦ EquivLike.injective (RBOCochain.zeroEquiv act T hT) ?_
    rw [zeroEquiv_rboCochainMap_zero_apply, LieYamaguti.RBOHom.id_psiG,
      LieYamaguti.Hom.toLinearMap_id, exteriorPower.map_id, LinearMap.id_apply, LinearMap.id_apply]
  · refine LinearMap.ext fun c ↦ ?_
    rw [rboCochainMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, hτ, LinearMap.id_apply, LinearEquiv.symm_apply_apply,
      LinearMap.id_apply]
  · refine LinearMap.ext fun fg ↦ (RBOCochain.succSuccEquiv act T hT n).injective ?_
    refine Prod.ext (MultilinearMap.ext fun U ↦ ?_)
      (MultilinearMap.ext fun U ↦ LinearMap.ext fun w ↦ ?_)
    · rw [rboCochainMap_succ_succ_fst_apply]
      change (LieYamaguti.RBOHom.id act T).psiG
        ((RBOCochain.succSuccEquiv act T hT n fg).1
          (fun k ↦ exteriorPower.map 2 ((d₀.symm : H ≃ₗ[R] H) : H →ₗ[R] H) (U k))) = _
      rw [hwMap, LieYamaguti.RBOHom.id_psiG, LieYamaguti.Hom.id_apply]; simp
    · rw [rboCochainMap_succ_succ_snd_apply]
      change (LieYamaguti.RBOHom.id act T).psiG
        ((RBOCochain.succSuccEquiv act T hT n fg).2
          (fun k ↦ exteriorPower.map 2 ((d₀.symm : H ≃ₗ[R] H) : H →ₗ[R] H) (U k))
          (d₀.symm w)) = _
      rw [hwMap, heD, LieYamaguti.RBOHom.id_psiG, LieYamaguti.Hom.id_apply]; simp

/-- Functoriality on identity: `rboCohomologyMap` of `LieYamaguti.RBOHom.id` is `LinearMap.id`. -/
@[simp] theorem rboCohomologyMap_id [Invertible (2 : R)]
    (hψH : Function.Bijective (LieYamaguti.RBOHom.id act T).psiH) (n : ℕ) :
    rboCohomologyMap hT hT (LieYamaguti.RBOHom.id act T) hψH n = LinearMap.id := by
  ext x; obtain ⟨z, rfl⟩ := mkRBOCohomology_surjective act T hT n x
  rw [rboCohomologyMap_mk, LinearMap.id_apply]
  exact congrArg (mkRBOCohomology act T hT n)
    (Subtype.ext (DFunLike.congr_fun (rboCochainMap_id hT hψH n) z.1))

private theorem rboEquiv_bijective_psiH {T₁ T₂ : H →ₗ[R] G}
    (e₀ : LieYamaguti.RBOEquiv act T₁ T₂) : Function.Bijective e₀.toRBOHom.psiH := by
  rw [e₀.toRBOHom_psiH, e₀.psiH.coe_toHom]; exact (e₀.psiH : H ≃ₗ[R] H).bijective

private theorem rboCochainMap_equiv_left_inv {T₁ T₂ : H →ₗ[R] G}
    (hT₁ : LieYamaguti.IsRelativeRotaBaxterOp act 1 T₁)
    (hT₂ : LieYamaguti.IsRelativeRotaBaxterOp act 1 T₂)
    (e₀ : LieYamaguti.RBOEquiv act T₁ T₂) (n : ℕ) (c : RBOCochain act T₁ hT₁ n) :
    rboCochainMap hT₂ hT₁ e₀.symm.toRBOHom (rboEquiv_bijective_psiH e₀.symm) n
      (rboCochainMap hT₁ hT₂ e₀.toRBOHom (rboEquiv_bijective_psiH e₀) n c) = c := by
  let d₁ := rboHomDescentEquiv hT₁ hT₂ e₀.toRBOHom (rboEquiv_bijective_psiH e₀)
  let d₂ := rboHomDescentEquiv hT₂ hT₁ e₀.symm.toRBOHom (rboEquiv_bijective_psiH e₀.symm)
  have hpsiG : ∀ x : G, e₀.symm.toRBOHom.psiG (e₀.toRBOHom.psiG x) = x := fun x ↦ by
    simp only [e₀.toRBOHom_psiG, e₀.symm.toRBOHom_psiG, LieYamaguti.Equiv.toHom_apply,
      e₀.symm_psiG, e₀.psiG.symm_apply_apply]
  have hev : ∀ u : H, d₁.symm (d₂.symm u) = u := fun u ↦ by
    have hsym := d₂.apply_symm_apply u
    rw [rboHomDescentEquiv_apply, e₀.symm.toRBOHom_psiH, e₀.symm_psiH,
      LieYamaguti.Equiv.toHom_apply] at hsym
    have h1 : d₂.symm u = e₀.psiH u := by simpa using congrArg e₀.psiH hsym
    have h2 : e₀.psiH u = d₁ u := by
      rw [rboHomDescentEquiv_apply, e₀.toRBOHom_psiH, LieYamaguti.Equiv.toHom_apply]
    rw [h1, h2, d₁.symm_apply_apply]
  have hwComp : exteriorPower.map 2 ((d₁.symm : H ≃ₗ[R] H) : H →ₗ[R] H) ∘ₗ
      exteriorPower.map 2 ((d₂.symm : H ≃ₗ[R] H) : H →ₗ[R] H) = LinearMap.id := by
    rw [← exteriorPower.map_comp, show (((d₁.symm : H ≃ₗ[R] H) : H →ₗ[R] H) ∘ₗ
      ((d₂.symm : H ≃ₗ[R] H) : H →ₗ[R] H)) = LinearMap.id from LinearMap.ext hev,
      exteriorPower.map_id]
  rcases n with _ | _ | k
  · apply EquivLike.injective (RBOCochain.zeroEquiv act T₁ hT₁)
    rw [zeroEquiv_rboCochainMap_zero_apply, zeroEquiv_rboCochainMap_zero_apply,
      ← LinearMap.comp_apply, ← exteriorPower.map_comp,
      show e₀.symm.toRBOHom.psiG.toLinearMap ∘ₗ e₀.toRBOHom.psiG.toLinearMap = LinearMap.id from
        LinearMap.ext fun x ↦ hpsiG x, exteriorPower.map_id, LinearMap.id_apply]
  · apply (RBOCochain.oneEquiv act T₁ hT₁).injective; ext u
    rw [oneEquiv_rboCochainMap_one_apply, oneEquiv_rboCochainMap_one_apply, hpsiG, hev]
  · apply (RBOCochain.succSuccEquiv act T₁ hT₁ k).injective
    have hU : ∀ U : Fin (k + 1) → ⋀[R]^2 H,
        (fun l ↦ exteriorPower.map 2 ((d₁.symm : H ≃ₗ[R] H) : H →ₗ[R] H)
          (exteriorPower.map 2 ((d₂.symm : H ≃ₗ[R] H) : H →ₗ[R] H) (U l))) = U :=
      fun U ↦ funext fun l ↦ DFunLike.congr_fun hwComp (U l)
    refine Prod.ext (MultilinearMap.ext fun U ↦ ?_)
      (MultilinearMap.ext fun U ↦ LinearMap.ext fun u ↦ ?_)
    · rw [rboCochainMap_succ_succ_fst_apply, rboCochainMap_succ_succ_fst_apply, hpsiG]
      exact congrArg (RBOCochain.succSuccEquiv act T₁ hT₁ k c).1 (hU U)
    · rw [rboCochainMap_succ_succ_snd_apply, rboCochainMap_succ_succ_snd_apply, hpsiG]
      change (RBOCochain.succSuccEquiv act T₁ hT₁ k c).2
          (fun l ↦ exteriorPower.map 2 ((d₁.symm : H ≃ₗ[R] H) : H →ₗ[R] H)
            (exteriorPower.map 2 ((d₂.symm : H ≃ₗ[R] H) : H →ₗ[R] H) (U l)))
          (d₁.symm (d₂.symm u)) = _
      rw [hU U, hev u]

/-- Isomorphisms `e : LieYamaguti.RBOEquiv act T' T` induce cohomology isomorphisms. -/
noncomputable def rboCohomologyEquiv [Invertible (2 : R)]
    (e : LieYamaguti.RBOEquiv act T' T) (n : ℕ) :
    RBOCohomology act T' hT' n ≃ₗ[R] RBOCohomology act T hT n := by
  refine LinearEquiv.ofLinearMap
    (rboCohomologyMap hT' hT e.toRBOHom (rboEquiv_bijective_psiH e) n)
    (rboCohomologyMap hT hT' e.symm.toRBOHom (rboEquiv_bijective_psiH e.symm) n)
    (LinearMap.ext fun y ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · obtain ⟨z, rfl⟩ := mkRBOCohomology_surjective act T hT n y
    rw [LinearMap.comp_apply, rboCohomologyMap_mk, rboCohomologyMap_mk, LinearMap.id_apply]
    exact congrArg (mkRBOCohomology act T hT n)
      (Subtype.ext (by simpa using rboCochainMap_equiv_left_inv hT hT' e.symm n z.1))
  · obtain ⟨z, rfl⟩ := mkRBOCohomology_surjective act T' hT' n x
    rw [LinearMap.comp_apply, rboCohomologyMap_mk, rboCohomologyMap_mk, LinearMap.id_apply]
    exact congrArg (mkRBOCohomology act T' hT' n)
      (Subtype.ext (rboCochainMap_equiv_left_inv hT' hT e n z.1))

end Functoriality

/-! ### 6. Non-vacuity witnesses on `LieYamaguti.FourDimNonLie` -/

section NonVacuityWitness

open LieYamaguti (FourDimNonLie)
open LieYamaguti.FourDimNonLie (e₁ e₂ e₃ e₄)

private def diag4 {R : Type u} [CommRing R] (a b c d : R) :
    FourDimNonLie R →ₗ[R] FourDimNonLie R where
  toFun x := ⟨a * x.c₁, b * x.c₂, c * x.c₃, d * x.c₄⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
@[simp] private theorem diag4_apply {R : Type u} [CommRing R] (a b c d : R) (x : FourDimNonLie R) :
    diag4 a b c d x = ⟨a * x.c₁, b * x.c₂, c * x.c₃, d * x.c₄⟩ := rfl
private theorem witnessProjRBO_isRBO (R : Type u) [CommRing R] :
    LieYamaguti.IsRelativeRotaBaxterOp
      (LieYamaguti.Action.adjointAction (FourDimNonLie.derived_le_center (R := R)))
      1 (diag4 (1 : R) 0 1 0) := by
  rw [LieYamaguti.isRelativeRotaBaxterOp_iff]
  refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩ <;> (ext <;> simp)
private def c3Coord (R : Type u) [CommRing R] : FourDimNonLie R →ₗ[R] R where
  toFun := FourDimNonLie.c₃; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] private theorem c3Coord_apply {R : Type u} [CommRing R] (x : FourDimNonLie R) :
    c3Coord R x = x.c₃ := rfl
private def witnessTwoCocycleBilin (R : Type u) [CommRing R] :
    FourDimNonLie R →ₗ[R] FourDimNonLie R →ₗ[R] FourDimNonLie R :=
  LinearMap.mk₂ R (fun u v ↦ ⟨u.c₁ * v.c₃ - u.c₃ * v.c₁, 0, 0, 0⟩)
    (fun _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ ↦ by ext <;> simp; ring)
    (fun _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ ↦ by ext <;> simp; ring)
@[simp] private theorem witnessTwoCocycleBilin_apply {R : Type u} [CommRing R]
    (u v : FourDimNonLie R) :
    witnessTwoCocycleBilin R u v = ⟨u.c₁ * v.c₃ - u.c₃ * v.c₁, 0, 0, 0⟩ := rfl
private theorem witnessTwoCocycleBilin_self {R : Type u} [CommRing R] (u : FourDimNonLie R) :
    witnessTwoCocycleBilin R u u = 0 := by ext <;> simp [mul_comm]

/-- Non-vacuity witness on `FourDimNonLie R` with nontrivial `RBOCohomology 1` and `2`. -/
theorem fourDimCohomology_witness (R : Type u) [CommRing R] [Invertible (2 : R)] [Nontrivial R] :
    ∃ (T : FourDimNonLie R →ₗ[R] FourDimNonLie R)
      (hT : LieYamaguti.IsRelativeRotaBaxterOp
        (LieYamaguti.Action.adjointAction (FourDimNonLie.derived_le_center (R := R))) 1 T),
      let act := LieYamaguti.Action.adjointAction (FourDimNonLie.derived_le_center (R := R))
      rboRho act T ≠ 0 ∧ rboMu act T ≠ 0 ∧ rboZeroCoboundary act T ≠ 0 ∧
      Nontrivial (RBOCohomology act T hT 1) ∧ Nontrivial (RBOCohomology act T hT 2) := by
  let act := LieYamaguti.Action.adjointAction (FourDimNonLie.derived_le_center (R := R))
  let T := diag4 (1 : R) 0 1 0
  have hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T := witnessProjRBO_isRBO R
  refine ⟨T, hT, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have he := congrArg (fun x : FourDimNonLie R ↦ x.c₄)
      (LinearMap.congr_fun (LinearMap.congr_fun h0 e₁) e₂)
    simp only [rboRho_apply, T, diag4_apply, LieYamaguti.Action.adjointAction_rho_apply,
      FourDimNonLie.add_c₄, FourDimNonLie.algebra_bracket_apply, FourDimNonLie.e₁_c₁,
      FourDimNonLie.e₁_c₂, FourDimNonLie.e₂_c₁, FourDimNonLie.e₂_c₂, one_mul, zero_mul, mul_one,
      mul_zero, sub_zero, add_zero] at he
    exact two_ne_zero he
  · intro h0; have he := congrArg (fun x : FourDimNonLie R ↦ x.c₄)
      (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h0 e₁) e₁) e₂)
    simp only [rboMu_apply, T, diag4_apply, LieYamaguti.Action.adjointAction_theta_apply,
      LieYamaguti.Action.adjointAction_derivOp_apply] at he; simp at he
  · intro h0; have he := congrArg (fun f : FourDimNonLie R →ₗ[R] FourDimNonLie R ↦ (f e₁).c₄)
      (congrArg (LieYamaguti.Cochain.oneEquiv R (FourDimNonLie R) (FourDimNonLie R))
        (LinearMap.congr_fun h0 (LieYamaguti.wedgePair R e₁ e₂)))
    simp only [oneEquiv_rboZeroCoboundary_wedgePair, rboZeroCoboundaryPair_apply, T, diag4_apply,
      LieYamaguti.Action.adjointAction_derivOp_apply] at he; simp at he
  · let c₁ : RBOCochain act T hT 1 := (RBOCochain.oneEquiv act T hT).symm (diag4 (0 : R) 0 1 0)
    have hc₁ : c₁ ∈ rboCocycles act T hT 1 := by
      rw [mem_rboCocycles_one_iff_expanded]
      refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩ <;> (ext <;> simp [c₁, act, T])
    have hnz : mkRBOCohomology act T hT 1 ⟨c₁, hc₁⟩ ≠ 0 := by
      rw [ne_eq, mkRBOCohomology_eq_zero_iff, mem_rboCoboundaries_succ_iff]
      rintro ⟨c₀, hc₀⟩
      have he3 := congrArg (fun c : RBOCochain act T hT 1 ↦
        (RBOCochain.oneEquiv act T hT c e₃).c₃) hc₀
      rw [show c₀ = (RBOCochain.zeroEquiv act T hT).symm (RBOCochain.zeroEquiv act T hT c₀) from
          ((RBOCochain.zeroEquiv act T hT).symm_apply_apply c₀).symm,
        rboOneEquiv_rboCoboundary_zero_apply] at he3
      set X : LieYamaguti.LeftLeibnizWedge (FourDimNonLie.algebra R) :=
        ⟨RBOCochain.zeroEquiv act T hT c₀⟩
      have h1 : T (act.toRepresentation.liftDerivOp X e₃) = 0 :=
        DFunLike.congr_fun (LieYamaguti.LeftLeibnizWedge.linearMap_ext_mkPair
          (f := T.comp (act.toRepresentation.liftDerivOp.flip e₃)) (g := 0) fun x y ↦ by
            ext <;> simp [act, T, LieYamaguti.Action.adjointAction_toRepresentation]) X
      have h2 : ((FourDimNonLie.algebra R).liftLeftDeriv X (T e₃)).c₃ = 0 :=
        DFunLike.congr_fun (LieYamaguti.LeftLeibnizWedge.linearMap_ext_mkPair
          (f := (c3Coord R).comp ((FourDimNonLie.algebra R).liftLeftDeriv.flip (T e₃))) (g := 0)
          fun x y ↦ by simp [T]) X
      have hc1_e3 : (RBOCochain.oneEquiv act T hT c₁ e₃).c₃ = 1 := by dsimp only [c₁]; simp
      rw [FourDimNonLie.sub_c₃, h1, FourDimNonLie.zero_c₃, h2, sub_self, hc1_e3] at he3
      exact zero_ne_one he3
    exact ⟨⟨mkRBOCohomology act T hT 1 ⟨c₁, hc₁⟩, 0, hnz⟩⟩
  · let fg : RBOCochain act T hT 2 :=
      mkRBOCochainTwo act T hT (witnessTwoCocycleBilin R) witnessTwoCocycleBilin_self 0
        (fun _ _ ↦ rfl)
    have hfg : fg ∈ rboCocycles act T hT 2 := by
      rw [mem_rboCocycles_two_iff]
      refine ⟨fun u₁ v₁ u₂ v₂ ↦ ?_, fun u₁ v₁ u₂ v₂ w ↦ ?_⟩
      · rw [rboCoboundary_two_fst_wedgePair]
        simp only [fg, mkRBOCochainTwo_fst_wedgePair, mkRBOCochainTwo_snd_wedgePair]
        ext <;> simp [act, T]
      · rw [rboCoboundary_two_snd_wedgePair]
        simp only [fg, mkRBOCochainTwo_snd_wedgePair, LinearMap.zero_apply, map_zero, sub_zero,
          add_zero]
    have hnz : mkRBOCohomology act T hT 2 ⟨fg, hfg⟩ ≠ 0 := by
      rw [ne_eq, mkRBOCohomology_eq_zero_iff, mem_rboCoboundaries_succ_iff]
      rintro ⟨c₁, hc₁⟩
      have he13 := congrArg (fun c : RBOCochain act T hT 2 ↦
        ((RBOCochain.succSuccEquiv act T hT 0 c).1 ![LieYamaguti.wedgePair R e₁ e₃]).c₁) hc₁
      rw [rboCoboundary_one_fst_wedgePair_expanded] at he13
      have hbr : act.rho (T e₁) e₃ - act.rho (T e₃) e₁ +
          (FourDimNonLie.algebra R).bracket e₁ e₃ = 0 := by ext <;> simp [act, T]
      rw [hbr, map_zero, sub_zero] at he13
      simp only [fg, mkRBOCochainTwo_fst_wedgePair, FourDimNonLie.add_c₁, FourDimNonLie.sub_c₁,
        FourDimNonLie.algebra_bracket_apply, diag4_apply, act,
        LieYamaguti.Action.adjointAction_rho_apply, witnessTwoCocycleBilin_apply,
        FourDimNonLie.e₁_c₁, FourDimNonLie.e₃_c₃, FourDimNonLie.e₁_c₃, FourDimNonLie.e₃_c₁,
        one_mul, zero_mul, mul_one, mul_zero, sub_zero, add_zero, T] at he13
      exact zero_ne_one he13
    exact ⟨⟨mkRBOCohomology act T hT 2 ⟨fg, hfg⟩, 0, hnz⟩⟩

private def mkTrilinear {R A B C D : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (f : A → B → C → D) (ha₁ : ∀ a₁ a₂ b c, f (a₁ + a₂) b c = f a₁ b c + f a₂ b c)
    (hs₁ : ∀ (r : R) a b c, f (r • a) b c = r • f a b c)
    (ha₂ : ∀ a b₁ b₂ c, f a (b₁ + b₂) c = f a b₁ c + f a b₂ c)
    (hs₂ : ∀ (r : R) a b c, f a (r • b) c = r • f a b c)
    (ha₃ : ∀ a b c₁ c₂, f a b (c₁ + c₂) = f a b c₁ + f a b c₂)
    (hs₃ : ∀ (r : R) a b c, f a b (r • c) = r • f a b c) : A →ₗ[R] B →ₗ[R] (C →ₗ[R] D) :=
  LinearMap.mk₂ R (fun a b ↦
    ({ toFun := f a b, map_add' := ha₃ a b, map_smul' := fun r ↦ hs₃ r a b } : C →ₗ[R] D))
    (fun a₁ a₂ b ↦ LinearMap.ext (ha₁ a₁ a₂ b)) (fun r a b ↦ LinearMap.ext (hs₁ r a b))
    (fun a b₁ b₂ ↦ LinearMap.ext (ha₂ a b₁ b₂)) (fun r a b ↦ LinearMap.ext (hs₂ r a b))

private def fullRho : FourDimNonLie ℚ →ₗ[ℚ] Module.End ℚ (FourDimNonLie ℚ) :=
  LinearMap.mk₂ ℚ (fun x u ↦ ⟨0, 0, 0, 9 * (x.c₁ * u.c₂ - x.c₂ * u.c₁)⟩)
    (fun _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ ↦ by ext <;> simp; ring)
    (fun _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ ↦ by ext <;> simp; ring)
@[simp] private theorem fullRho_apply (x u : FourDimNonLie ℚ) :
    fullRho x u = ⟨0, 0, 0, 9 * (x.c₁ * u.c₂ - x.c₂ * u.c₁)⟩ := rfl
private def fullTheta :
    FourDimNonLie ℚ →ₗ[ℚ] FourDimNonLie ℚ →ₗ[ℚ] Module.End ℚ (FourDimNonLie ℚ) :=
  mkTrilinear (fun x y u ↦ ⟨0, 0, 0, 3 * (u.c₁ * x.c₂ - u.c₂ * x.c₁) * y.c₁⟩)
    (fun _ _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ _ ↦ by ext <;> simp; ring)
    (fun _ _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ _ ↦ by ext <;> simp; ring)
    (fun _ _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ _ ↦ by ext <;> simp; ring)
@[simp] private theorem fullTheta_apply (x y u : FourDimNonLie ℚ) :
    fullTheta x y u = ⟨0, 0, 0, 3 * (u.c₁ * x.c₂ - u.c₂ * x.c₁) * y.c₁⟩ := rfl
private def fullDerivOp :
    FourDimNonLie ℚ →ₗ[ℚ] FourDimNonLie ℚ →ₗ[ℚ] Module.End ℚ (FourDimNonLie ℚ) :=
  mkTrilinear (fun x y u ↦ ⟨0, 0, 0, 3 * (x.c₁ * y.c₂ - x.c₂ * y.c₁) * u.c₁⟩)
    (fun _ _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ _ ↦ by ext <;> simp; ring)
    (fun _ _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ _ ↦ by ext <;> simp; ring)
    (fun _ _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ _ ↦ by ext <;> simp; ring)
@[simp] private theorem fullDerivOp_apply (x y u : FourDimNonLie ℚ) :
    fullDerivOp x y u = ⟨0, 0, 0, 3 * (x.c₁ * y.c₂ - x.c₂ * y.c₁) * u.c₁⟩ := rfl
private theorem mem_center_trivial (x : FourDimNonLie ℚ) :
    x ∈ (LieYamaguti.Algebra.trivial ℚ (FourDimNonLie ℚ)).center :=
  (LieYamaguti.Algebra.trivial ℚ (FourDimNonLie ℚ)).mem_center_iff.mpr
    ⟨fun _ ↦ LieYamaguti.Algebra.trivial_bracket_apply _ _,
     fun _ _ ↦ LieYamaguti.Algebra.trivial_triple_apply _ _ _,
     fun _ _ ↦ LieYamaguti.Algebra.trivial_triple_apply _ _ _⟩
private def witnessFullAction :
    LieYamaguti.Action (FourDimNonLie.algebra ℚ) (LieYamaguti.Algebra.trivial ℚ (FourDimNonLie ℚ))
    where
  rho := fullRho; theta := fullTheta; derivOp := fullDerivOp
  r1 _ _ := LinearMap.ext fun _ ↦ by ext <;> simp; ring
  r2 _ _ _ := LinearMap.ext fun _ ↦ by ext <;> simp
  r3 _ _ _ := LinearMap.ext fun _ ↦ by ext <;> simp
  r4 _ _ _ := LinearMap.ext fun _ ↦ by ext <;> simp
  r5 _ _ _ := LinearMap.ext fun _ ↦ by ext <;> simp
  r6 _ _ _ _ := LinearMap.ext fun _ ↦ by ext <;> simp
  r7 _ _ _ _ := LinearMap.ext fun _ ↦ by ext <;> simp
  rho_mem_center' _ _ := mem_center_trivial _
  theta_mem_center' _ _ _ := mem_center_trivial _
  rho_bracket_eq_zero' _ _ _ := by ext <;> simp [LieYamaguti.Algebra.trivial_bracket_apply]
  theta_bracket_eq_zero' _ _ _ _ := by ext <;> simp [LieYamaguti.Algebra.trivial_bracket_apply]
  rho_triple_eq_zero' _ _ _ _ := by ext <;> simp [LieYamaguti.Algebra.trivial_triple_apply]
  theta_triple_eq_zero' _ _ _ _ _ := by ext <;> simp [LieYamaguti.Algebra.trivial_triple_apply]
@[simp] private theorem witnessFullAction_rho : witnessFullAction.rho = fullRho := rfl
@[simp] private theorem witnessFullAction_theta : witnessFullAction.theta = fullTheta := rfl
@[simp] private theorem witnessFullAction_derivOp : witnessFullAction.derivOp = fullDerivOp := rfl

/-- Full-rank non-vacuity witness on `FourDimNonLie ℚ` where all induced maps are nonzero. -/
theorem fourDimFullRankCohomology_witness :
    ∃ (act : LieYamaguti.Action (FourDimNonLie.algebra ℚ)
        (LieYamaguti.Algebra.trivial ℚ (FourDimNonLie ℚ)))
      (T : FourDimNonLie ℚ →ₗ[ℚ] FourDimNonLie ℚ),
      act.rho ≠ 0 ∧ act.theta ≠ 0 ∧ act.derivOp ≠ 0 ∧
        LieYamaguti.IsRelativeRotaBaxterOp act 1 T ∧
        rboRho act T ≠ 0 ∧ rboMu act T ≠ 0 ∧ rboDT act T ≠ 0 ∧
        rboZeroCoboundary act T ≠ 0 := by
  refine ⟨witnessFullAction, diag4 (1 : ℚ) 1 0 (1 / 9), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have he := congrArg (fun x : FourDimNonLie ℚ ↦ x.c₄)
      (LinearMap.congr_fun (LinearMap.congr_fun h0 e₁) e₂); simp at he
  · intro h0; have he := congrArg (fun x : FourDimNonLie ℚ ↦ x.c₄)
      (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h0 e₂) e₁) e₁); simp at he
  · intro h0; have he := congrArg (fun x : FourDimNonLie ℚ ↦ x.c₄)
      (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h0 e₁) e₂) e₁); simp at he
  · rw [LieYamaguti.isRelativeRotaBaxterOp_iff]
    refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
    · ext <;> simp [LieYamaguti.Algebra.trivial_bracket_apply]; ring
    · ext <;> simp [LieYamaguti.Algebra.trivial_triple_apply]; ring
  · intro h0; have he := congrArg (fun x : FourDimNonLie ℚ ↦ x.c₄)
      (LinearMap.congr_fun (LinearMap.congr_fun h0 e₁) e₂); simp at he; norm_num at he
  · intro h0; have he := congrArg (fun x : FourDimNonLie ℚ ↦ x.c₄)
      (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h0 e₁) e₁) e₂)
    simp at he; norm_num at he
  · intro h0; have he := congrArg (fun x : FourDimNonLie ℚ ↦ x.c₄)
      (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h0 e₁) e₂) e₁)
    simp at he; norm_num at he
  · intro h0; have he := congrArg (fun f : FourDimNonLie ℚ →ₗ[ℚ] FourDimNonLie ℚ ↦ (f e₁).c₄)
      (congrArg (LieYamaguti.Cochain.oneEquiv ℚ (FourDimNonLie ℚ) (FourDimNonLie ℚ))
        (LinearMap.congr_fun h0 (LieYamaguti.wedgePair ℚ e₁ e₂)))
    simp at he; norm_num at he

end NonVacuityWitness

end Papers.arxiv_2304_06324
