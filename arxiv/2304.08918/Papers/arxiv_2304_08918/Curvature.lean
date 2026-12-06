module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwalombota Ilwale, "Symmetric
   $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology", arXiv:2304.08918v1,
   https://arxiv.org/abs/2304.08918v1. Original paper copyright (c) 2023 Kwalombota Ilwale,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2304_08918.Connections

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Curvature of $(\sigma,\tau)$-connections and twisted linearity

This file formalizes Section 5 (up through Worked Example 1) of Kwalombota Ilwale,
*Symmetric $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology*
(arXiv:2304.08918).

## Main declarations

* `SigmaTauAlgebra.compMap`, `SigmaTauLieAlgebra`, `SigmaTauLieAlgebra.bracket`,
  `SigmaTauLieAlgebra.tensorFlip`, `SigmaTauLieAlgebra.ofComm`: $(\sigma,\tau)$-Lie algebra
  structures $(T\Sigma, R)$ on a $(\sigma,\tau)$-algebra (Definition 5.1).
* `LeftConnection.connCompMap`, `LeftConnection.curvature`,
  `LeftConnection.curvature_tangentVec_eq_sum`: curvature of a left $(\sigma,\tau)$-connection
  and its finite-index component expansion (Definition 5.2).
* `LeftConnection.curvature_twistedLinear`, `LeftConnection.curvature_twistedLinear_all`:
  twisted linearity of curvature under commuting twists and $\hat{\tau}_a$ (Proposition 5.3).
* `LeftConnection.curvature_twistedLinear_of_tauHat_eq_id`: universal twisted linearity when
  `MS.tauHat a = LinearMap.id` (generalizing Corollary 5.4).
* `workedExample1_der_comm`, `workedExample1_sigma_der_comm`, `workedExample1_curvature_apply`,
  `workedExample1_curvature_of_isSymmetric`, `workedExample1_curvature_twistedLinear`,
  `workedExample1_nonzero_curvature`: Worked Example 1 on inner derivations
  $X_a = f_a(\mathrm{id} - \sigma_a)$ and a concrete non-vanishing curvature witness on
  $\mathbb{Q}[X]$ with module $(\mathbb{Q}[X])^2$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_08918

open scoped TensorProduct

/-! ### $(\sigma,\tau)$-Lie algebras (Definition 5.1) -/

section SigmaTauLieAlgebras

/-- The composition map $m : T\Sigma \otimes_K T\Sigma \to \mathrm{End}_K(A)$ sending
$X \otimes_K Y \mapsto X \circ Y$ (Definition 5.1). -/
def SigmaTauAlgebra.compMap {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) :
    (S.tangentSpace ⊗[K] S.tangentSpace) →ₗ[K] (A →ₗ[K] A) :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun X Y : S.tangentSpace ↦ (X : A →ₗ[K] A).comp (Y : A →ₗ[K] A))
    (fun _ _ _ ↦ by ext f; simp) (fun _ _ _ ↦ by ext f; simp)
    (fun _ _ _ ↦ by ext f; simp) (fun _ _ _ ↦ by ext f; simp)

/-- Evaluating `S.compMap` on a pure tensor `X ⊗ₜ[K] Y` yields the composition `X ∘ Y`. -/
@[simp] theorem SigmaTauAlgebra.compMap_tmul {K A I : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] (S : SigmaTauAlgebra K A I) (X Y : S.tangentSpace) :
    S.compMap (X ⊗ₜ[K] Y) = (X : A →ₗ[K] A).comp (Y : A →ₗ[K] A) :=
  show S.compMap (X ⊗ₜ[K] Y) = (X : A →ₗ[K] A).comp (Y : A →ₗ[K] A) from by
    rw [SigmaTauAlgebra.compMap, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- Evaluating `S.compMap (S.tangentVec a ⊗ₜ[K] S.tangentVec b)` at `f : A` yields
`S.der a (S.der b f)`. -/
theorem SigmaTauAlgebra.compMap_tangentVec_tmul {K A I : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] (S : SigmaTauAlgebra K A I) (a b : I) (f : A) :
    S.compMap (S.tangentVec a ⊗ₜ[K] S.tangentVec b) f = S.der a (S.der b f) := by
  rw [S.compMap_tmul, LinearMap.comp_apply, S.coe_tangentVec, S.coe_tangentVec,
    SigmaTauDerivation.toLinearMap_apply, SigmaTauDerivation.toLinearMap_apply]

/-- `AddCommGroup` structure on `S.tangentSpace` over a `CommRing K`, extending
`Submodule.addCommMonoid` via `(-1 : K) • ·` without `fast_instance%` mismatch. -/
scoped instance instAddCommGroupTangentSpace {K A I : Type*} [CommRing K] [Semiring A]
    [Algebra K A] (S : SigmaTauAlgebra K A I) : AddCommGroup S.tangentSpace :=
  Module.addCommMonoidToAddCommGroup K

/-- A $(\sigma,\tau)$-Lie algebra structure $(T\Sigma, R)$ on a $(\sigma,\tau)$-algebra `S`:
an involutive $K$-linear endomorphism $R$ on $T\Sigma \otimes_K T\Sigma$
such that $m(X_a \otimes_K X_b - R(X_a \otimes_K X_b)) \in T\Sigma$ for all $a, b : I$
(Definition 5.1). -/
structure SigmaTauLieAlgebra {K A I : Type*} [CommRing K] [Ring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) where
  /-- The $K$-linear involution $R$ on $T\Sigma \otimes_K T\Sigma$. -/
  R : (S.tangentSpace ⊗[K] S.tangentSpace) →ₗ[K] (S.tangentSpace ⊗[K] S.tangentSpace)
  /-- Involutivity axiom $R^2 = \mathrm{id}_{T\Sigma \otimes_K T\Sigma}$. -/
  R_involutive : R.comp R = LinearMap.id
  /-- Closure condition $m(X_a \otimes_K X_b - R(X_a \otimes_K X_b)) \in T\Sigma$ on
  generators. -/
  mem_tangentSpace' (a b : I) :
    S.compMap (S.tangentVec a ⊗ₜ[K] S.tangentVec b -
      R (S.tangentVec a ⊗ₜ[K] S.tangentVec b)) ∈ S.tangentSpace

namespace SigmaTauLieAlgebra

section Basic
variable {K A I : Type*} [CommRing K] [Ring A] [Algebra K A] {S : SigmaTauAlgebra K A I}

/-- Two $(\sigma,\tau)$-Lie algebra structures on `S` are equal iff their `R` maps agree. -/
@[ext] theorem ext {L₁ L₂ : SigmaTauLieAlgebra S} (h : L₁.R = L₂.R) : L₁ = L₂ := by
  cases L₁; cases L₂; subst h; rfl

/-- Applying `L.R` twice returns the identity on `S.tangentSpace ⊗[K] S.tangentSpace`. -/
@[simp] theorem R_R (L : SigmaTauLieAlgebra S) (z : S.tangentSpace ⊗[K] S.tangentSpace) :
    L.R (L.R z) = z :=
  LinearMap.congr_fun L.R_involutive z

/-- On generators `a, b : I`, `S.compMap (X_a ⊗ₜ X_b - L.R (X_a ⊗ₜ X_b))` lies in
`S.tangentSpace`. -/
theorem mem_tangentSpace (L : SigmaTauLieAlgebra S) (a b : I) :
    S.compMap (S.tangentVec a ⊗ₜ[K] S.tangentVec b -
      L.R (S.tangentVec a ⊗ₜ[K] S.tangentVec b)) ∈ S.tangentSpace :=
  L.mem_tangentSpace' a b

private theorem compMap_sub_R_add_mem (L : SigmaTauLieAlgebra S) {z₁ z₂}
    (h₁ : S.compMap (z₁ - L.R z₁) ∈ S.tangentSpace)
    (h₂ : S.compMap (z₂ - L.R z₂) ∈ S.tangentSpace) :
    S.compMap ((z₁ + z₂) - L.R (z₁ + z₂)) ∈ S.tangentSpace := by
  have h : S.compMap ((z₁ + z₂) - L.R (z₁ + z₂)) =
      S.compMap (z₁ - L.R z₁) + S.compMap (z₂ - L.R z₂) := by
    simp only [map_add, map_sub]; abel
  exact h ▸ S.tangentSpace.add_mem h₁ h₂

private theorem compMap_sub_R_smul_mem (L : SigmaTauLieAlgebra S) (r : K) {z}
    (h : S.compMap (z - L.R z) ∈ S.tangentSpace) :
    S.compMap (r • z - L.R (r • z)) ∈ S.tangentSpace := by
  have h' : S.compMap (r • z - L.R (r • z)) = r • S.compMap (z - L.R z) := by
    simp only [map_sub, map_smul, smul_sub]
  exact h' ▸ S.tangentSpace.smul_mem r h

private theorem compMap_sub_R_mem_tmul (L : SigmaTauLieAlgebra S) (X Y : S.tangentSpace) :
    S.compMap (X ⊗ₜ[K] Y - L.R (X ⊗ₜ[K] Y)) ∈ S.tangentSpace := by
  refine S.tangentSpace_induction (p := fun u ↦
      S.compMap (u ⊗ₜ[K] Y - L.R (u ⊗ₜ[K] Y)) ∈ S.tangentSpace)
    (by simp) (fun a ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_) (fun r _ h₁ ↦ ?_) X
  · refine S.tangentSpace_induction (p := fun v ↦
        S.compMap (S.tangentVec a ⊗ₜ[K] v - L.R (S.tangentVec a ⊗ₜ[K] v)) ∈ S.tangentSpace)
      (by simp) (fun b ↦ L.mem_tangentSpace' a b) (fun _ _ h₁ h₂ ↦ ?_) (fun r _ h₁ ↦ ?_) Y
    · rw [TensorProduct.tmul_add]; exact compMap_sub_R_add_mem L h₁ h₂
    · rw [TensorProduct.tmul_smul]; exact compMap_sub_R_smul_mem L r h₁
  · rw [TensorProduct.add_tmul]; exact compMap_sub_R_add_mem L h₁ h₂
  · rw [← TensorProduct.smul_tmul']; exact compMap_sub_R_smul_mem L r h₁

/-- By bilinearity, `S.compMap (z - L.R z) ∈ S.tangentSpace` for every element `z` of
`S.tangentSpace ⊗[K] S.tangentSpace`. -/
theorem compMap_sub_R_mem (L : SigmaTauLieAlgebra S)
    (z : S.tangentSpace ⊗[K] S.tangentSpace) :
    S.compMap (z - L.R z) ∈ S.tangentSpace := by
  induction z using TensorProduct.inductionOn with
  | tmul X Y => exact L.compMap_sub_R_mem_tmul X Y
  | add _ _ h₁ h₂ => exact compMap_sub_R_add_mem L h₁ h₂

/-- The $(\sigma,\tau)$-Lie bracket $[X, Y]_R = m(X \otimes_K Y - R(X \otimes_K Y))$ on
`S.tangentSpace` (Definition 5.1). -/
def bracket (L : SigmaTauLieAlgebra S) :
    S.tangentSpace →ₗ[K] S.tangentSpace →ₗ[K] S.tangentSpace :=
  LinearMap.mk₂ K
    (fun X Y ↦ ⟨S.compMap (X ⊗ₜ[K] Y - L.R (X ⊗ₜ[K] Y)), L.compMap_sub_R_mem (X ⊗ₜ[K] Y)⟩)
    (fun _ _ _ ↦ Subtype.ext (by
      simp only [TensorProduct.add_tmul, map_add, map_sub, Submodule.coe_add]; abel))
    (fun _ _ _ ↦ Subtype.ext (by
      simp only [SetLike.val_smul, ← TensorProduct.smul_tmul', map_sub, map_smul, smul_sub]))
    (fun _ _ _ ↦ Subtype.ext (by
      simp only [TensorProduct.tmul_add, map_add, map_sub, Submodule.coe_add]; abel))
    (fun _ _ _ ↦ Subtype.ext (by
      simp only [SetLike.val_smul, TensorProduct.tmul_smul, map_sub, map_smul, smul_sub]))

/-- Definitional formula for `L.bracket X Y` as a subtype element of `S.tangentSpace`. -/
theorem bracket_apply (L : SigmaTauLieAlgebra S) (X Y : S.tangentSpace) :
    L.bracket X Y =
      ⟨S.compMap (X ⊗ₜ[K] Y - L.R (X ⊗ₜ[K] Y)), L.compMap_sub_R_mem (X ⊗ₜ[K] Y)⟩ :=
  show L.bracket X Y =
    ⟨S.compMap (X ⊗ₜ[K] Y - L.R (X ⊗ₜ[K] Y)), L.compMap_sub_R_mem (X ⊗ₜ[K] Y)⟩ from by
    rw [bracket, LinearMap.mk₂_apply]

/-- Coercing `L.bracket X Y` to `A →ₗ[K] A` yields
`S.compMap (X ⊗ₜ[K] Y - L.R (X ⊗ₜ[K] Y))`. -/
@[simp] theorem coe_bracket_apply (L : SigmaTauLieAlgebra S) (X Y : S.tangentSpace) :
    ((L.bracket X Y : S.tangentSpace) : A →ₗ[K] A) =
      S.compMap (X ⊗ₜ[K] Y - L.R (X ⊗ₜ[K] Y)) := by
  rw [L.bracket_apply]

/-- Evaluating the linear map underlying `L.bracket (S.tangentVec a) (S.tangentVec b)` at `f`
when `L.R (S.tangentVec a ⊗ₜ[K] S.tangentVec b) = S.tangentVec b ⊗ₜ[K] S.tangentVec a`. -/
theorem coe_bracket_tangentVec_of_R_eq_flip (L : SigmaTauLieAlgebra S) {a b : I}
    (hR : L.R (S.tangentVec a ⊗ₜ[K] S.tangentVec b) = S.tangentVec b ⊗ₜ[K] S.tangentVec a)
    (f : A) :
    ((L.bracket (S.tangentVec a) (S.tangentVec b) : S.tangentSpace) : A →ₗ[K] A) f =
      S.der a (S.der b f) - S.der b (S.der a f) := by
  rw [coe_bracket_apply, hR, map_sub, LinearMap.sub_apply,
    S.compMap_tangentVec_tmul, S.compMap_tangentVec_tmul]

/-- If `L.R (X_a ⊗ₜ X_b) = X_b ⊗ₜ X_a` and `[X_a, X_b]_R = 0`, then `S.der a` and `S.der b`
commute under composition. -/
theorem der_comm_of_R_eq_flip_of_bracket_eq_zero (L : SigmaTauLieAlgebra S) {a b : I}
    (hR : L.R (S.tangentVec a ⊗ₜ[K] S.tangentVec b) = S.tangentVec b ⊗ₜ[K] S.tangentVec a)
    (hbr : L.bracket (S.tangentVec a) (S.tangentVec b) = 0) (f : A) :
    S.der a (S.der b f) = S.der b (S.der a f) := by
  have h0 :
      ((L.bracket (S.tangentVec a) (S.tangentVec b) : S.tangentSpace) : A →ₗ[K] A) f = 0 := by
    rw [hbr, ZeroMemClass.coe_zero, LinearMap.zero_apply]
  rw [L.coe_bracket_tangentVec_of_R_eq_flip hR f] at h0
  exact sub_eq_zero.mp h0

end Basic

section TensorFlipAndComm
variable {K A I : Type*}

/-- The canonical tensor flip $X \otimes_K Y \mapsto Y \otimes_K X$ on
$T\Sigma \otimes_K T\Sigma$. -/
def tensorFlip [CommSemiring K] [Semiring A] [Algebra K A] (S : SigmaTauAlgebra K A I) :
    (S.tangentSpace ⊗[K] S.tangentSpace) →ₗ[K] (S.tangentSpace ⊗[K] S.tangentSpace) :=
  (TensorProduct.comm K S.tangentSpace S.tangentSpace).toLinearMap

/-- Evaluating `tensorFlip S` on `X ⊗ₜ[K] Y` produces `Y ⊗ₜ[K] X`. -/
@[simp] theorem tensorFlip_tmul [CommSemiring K] [Semiring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) (X Y : S.tangentSpace) :
    tensorFlip S (X ⊗ₜ[K] Y) = Y ⊗ₜ[K] X :=
  show tensorFlip S (X ⊗ₜ[K] Y) = Y ⊗ₜ[K] X from by
    rw [tensorFlip, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]

/-- `tensorFlip S` squares to the identity linear map on `S.tangentSpace ⊗[K] S.tangentSpace`. -/
@[simp] theorem tensorFlip_comp_tensorFlip [CommSemiring K] [Semiring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) :
    (tensorFlip S).comp (tensorFlip S) = LinearMap.id := by
  apply TensorProduct.ext'
  intro X Y
  simp only [LinearMap.comp_apply, LinearMap.id_apply, tensorFlip_tmul S]

/-- Applying `tensorFlip S` twice returns the original element. -/
@[simp] theorem tensorFlip_tensorFlip [CommSemiring K] [Semiring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) (z : S.tangentSpace ⊗[K] S.tangentSpace) :
    tensorFlip S (tensorFlip S z) = z :=
  LinearMap.congr_fun (tensorFlip_comp_tensorFlip S) z

private theorem tangentSpace_comm_of_der_comm [CommRing K] [Ring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I)
    (hcomm : ∀ (a b : I) (f : A), S.der a (S.der b f) = S.der b (S.der a f))
    (X Y : S.tangentSpace) :
    (X : A →ₗ[K] A).comp (Y : A →ₗ[K] A) = (Y : A →ₗ[K] A).comp (X : A →ₗ[K] A) := by
  refine S.tangentSpace_induction
    (p := fun v ↦ (v : A →ₗ[K] A).comp (Y : A →ₗ[K] A) = (Y : A →ₗ[K] A).comp (v : A →ₗ[K] A))
    (by ext; simp) (fun a ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by
      rw [Submodule.coe_add, LinearMap.add_comp, LinearMap.comp_add, h₁, h₂])
    (fun _ _ h₁ ↦ by rw [SetLike.val_smul, LinearMap.smul_comp, LinearMap.comp_smul, h₁]) X
  refine S.tangentSpace_induction
    (p := fun w ↦ ((S.tangentVec a : S.tangentSpace) : A →ₗ[K] A).comp (w : A →ₗ[K] A) =
      (w : A →ₗ[K] A).comp ((S.tangentVec a : S.tangentSpace) : A →ₗ[K] A))
    (by ext; simp) (fun b ↦ LinearMap.ext fun f ↦ by
      simp only [LinearMap.comp_apply, SigmaTauAlgebra.coe_tangentVec,
        SigmaTauDerivation.toLinearMap_apply]
      exact hcomm a b f)
    (fun _ _ h₁ h₂ ↦ by
      rw [Submodule.coe_add, LinearMap.comp_add, LinearMap.add_comp, h₁, h₂])
    (fun _ _ h₁ ↦ by rw [SetLike.val_smul, LinearMap.comp_smul, LinearMap.smul_comp, h₁]) Y

/-- When all generator derivations `{S.der a}` pairwise commute under composition, the tensor
flip `tensorFlip S` defines a $(\sigma,\tau)$-Lie algebra structure on `S` with identically
zero bracket. -/
def ofComm [CommRing K] [Ring A] [Algebra K A] (S : SigmaTauAlgebra K A I)
    (hcomm : ∀ (a b : I) (f : A), S.der a (S.der b f) = S.der b (S.der a f)) :
    SigmaTauLieAlgebra S where
  R := tensorFlip S
  R_involutive := tensorFlip_comp_tensorFlip S
  mem_tangentSpace' a b := by
    have h0 : S.compMap (S.tangentVec a ⊗ₜ[K] S.tangentVec b -
        tensorFlip S (S.tangentVec a ⊗ₜ[K] S.tangentVec b)) = 0 := by
      ext f
      simp only [tensorFlip_tmul, map_sub, SigmaTauAlgebra.compMap_tmul, LinearMap.sub_apply,
        LinearMap.comp_apply, SigmaTauAlgebra.coe_tangentVec,
        SigmaTauDerivation.toLinearMap_apply, LinearMap.zero_apply, sub_eq_zero]
      exact hcomm a b f
    rw [h0]
    exact S.tangentSpace.zero_mem

/-- The `R` map of `ofComm S hcomm` is `tensorFlip S`. -/
@[simp] theorem ofComm_R [CommRing K] [Ring A] [Algebra K A] (S : SigmaTauAlgebra K A I)
    (hcomm : ∀ (a b : I) (f : A), S.der a (S.der b f) = S.der b (S.der a f)) :
    (ofComm S hcomm).R = tensorFlip S := by rfl

/-- The bracket of `ofComm S hcomm` vanishes identically on `S.tangentSpace`. -/
@[simp] theorem ofComm_bracket_eq_zero [CommRing K] [Ring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I)
    (hcomm : ∀ (a b : I) (f : A), S.der a (S.der b f) = S.der b (S.der a f))
    (X Y : S.tangentSpace) :
    (ofComm S hcomm).bracket X Y = 0 := by
  refine Subtype.ext ?_
  rw [coe_bracket_apply, ofComm_R, tensorFlip_tmul, map_sub, SigmaTauAlgebra.compMap_tmul,
    SigmaTauAlgebra.compMap_tmul, tangentSpace_comm_of_der_comm S hcomm X Y, sub_self,
    ZeroMemClass.coe_zero]

end TensorFlipAndComm
end SigmaTauLieAlgebra
end SigmaTauLieAlgebras

/-! ### Curvature of a left $(\sigma,\tau)$-connection (Definition 5.2) -/

namespace LeftConnection

section ConnCompMap
variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  {S : SigmaTauAlgebra K A I} {M : Type*} [AddCommMonoid M] [Module K M] [Module A M]
  {MS : LeftSigmaModule S M}

/-- A left connection commutes with finite sums in `S.tangentSpace`. -/
theorem map_sum {ι : Type*} (conn : LeftConnection S MS) (s : Finset ι)
    (X : ι → S.tangentSpace) :
    conn (∑ i ∈ s, X i) = ∑ i ∈ s, conn (X i) := by
  rw [← conn.toLinearMap_apply, _root_.map_sum]; rfl

/-- The connection composition map $m_\nabla : T\Sigma \otimes_K T\Sigma \to \mathrm{End}_K(M)$
sending $X \otimes_K Y \mapsto \nabla_X \circ \nabla_Y$ (Definition 5.2). -/
def connCompMap (conn : LeftConnection S MS) :
    (S.tangentSpace ⊗[K] S.tangentSpace) →ₗ[K] (M →ₗ[K] M) :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun X Y : S.tangentSpace ↦ (conn X).comp (conn Y))
    (fun _ _ _ ↦ by ext m; simp) (fun _ _ _ ↦ by ext m; simp)
    (fun _ _ _ ↦ by ext m; simp) (fun _ _ _ ↦ by ext m; simp)

/-- Evaluating `conn.connCompMap` on `X ⊗ₜ[K] Y` yields `(conn X).comp (conn Y)`. -/
@[simp] theorem connCompMap_tmul (conn : LeftConnection S MS) (X Y : S.tangentSpace) :
    conn.connCompMap (X ⊗ₜ[K] Y) = (conn X).comp (conn Y) := by
  rw [connCompMap, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- Evaluating `conn.connCompMap (X ⊗ₜ[K] Y)` at `m : M` yields `conn X (conn Y m)`. -/
theorem connCompMap_tmul_apply (conn : LeftConnection S MS) (X Y : S.tangentSpace) (m : M) :
    conn.connCompMap (X ⊗ₜ[K] Y) m = conn X (conn Y m) := by
  rw [connCompMap_tmul, LinearMap.comp_apply]

end ConnCompMap

section Curvature
variable {K A I : Type*} [CommRing K] [Ring A] [Algebra K A]
  {S : SigmaTauAlgebra K A I} {M : Type*} [AddCommGroup M] [Module K M] [Module A M]
  {MS : LeftSigmaModule S M}

/-- The curvature of a left $(\sigma,\tau)$-connection `conn` with respect to a
$(\sigma,\tau)$-Lie algebra `L`, given by
$\mathrm{Curv}(X, Y) = m_\nabla(X \otimes_K Y - R(X \otimes_K Y)) - \nabla_{[X, Y]_R}$
(Definition 5.2). -/
def curvature (L : SigmaTauLieAlgebra S) (conn : LeftConnection S MS) :
    S.tangentSpace →ₗ[K] S.tangentSpace →ₗ[K] (M →ₗ[K] M) :=
  LinearMap.mk₂ K
    (fun X Y ↦ conn.connCompMap (X ⊗ₜ[K] Y - L.R (X ⊗ₜ[K] Y)) - conn (L.bracket X Y))
    (fun _ _ _ ↦ by
      simp only [TensorProduct.add_tmul, _root_.map_add, map_sub, LinearMap.add_apply,
        conn.map_add]; abel)
    (fun _ _ _ ↦ by
      simp only [← TensorProduct.smul_tmul', _root_.map_smul, map_sub, LinearMap.smul_apply,
        conn.map_smul, smul_sub])
    (fun _ _ _ ↦ by
      simp only [TensorProduct.tmul_add, _root_.map_add, map_sub, conn.map_add]; abel)
    (fun _ _ _ ↦ by
      simp only [TensorProduct.tmul_smul, _root_.map_smul, map_sub, conn.map_smul, smul_sub])

/-- Definitional characterization of `LeftConnection.curvature`. -/
theorem curvature_def (L : SigmaTauLieAlgebra S) (conn : LeftConnection S MS) :
    (fun X Y ↦ conn.curvature L X Y) =
      fun X Y ↦ conn.connCompMap (X ⊗ₜ[K] Y - L.R (X ⊗ₜ[K] Y)) - conn (L.bracket X Y) := by
  funext X Y
  exact show conn.curvature L X Y =
    conn.connCompMap (X ⊗ₜ[K] Y - L.R (X ⊗ₜ[K] Y)) - conn (L.bracket X Y) from by
    rw [curvature, LinearMap.mk₂_apply]

/-- Evaluating `conn.curvature L` on `(X, Y)` gives
`conn.connCompMap (X ⊗ₜ[K] Y - L.R (X ⊗ₜ[K] Y)) - conn (L.bracket X Y)`. -/
@[simp] theorem curvature_apply (L : SigmaTauLieAlgebra S) (conn : LeftConnection S MS)
    (X Y : S.tangentSpace) :
    conn.curvature L X Y =
      conn.connCompMap (X ⊗ₜ[K] Y - L.R (X ⊗ₜ[K] Y)) - conn (L.bracket X Y) :=
  show conn.curvature L X Y =
    conn.connCompMap (X ⊗ₜ[K] Y - L.R (X ⊗ₜ[K] Y)) - conn (L.bracket X Y) from by
    rw [curvature, LinearMap.mk₂_apply]

/-- Expanded form `∇_X ∘ ∇_Y - m_∇(R(X ⊗ₜ Y)) - ∇_{[X, Y]_R}` of curvature. -/
theorem curvature_tmul_sub (L : SigmaTauLieAlgebra S) (conn : LeftConnection S MS)
    (X Y : S.tangentSpace) :
    conn.curvature L X Y =
      (conn X).comp (conn Y) - conn.connCompMap (L.R (X ⊗ₜ[K] Y)) - conn (L.bracket X Y) := by
  rw [conn.curvature_apply L, map_sub, connCompMap_tmul]

/-- When `L.R (X ⊗ₜ Y) = Y ⊗ₜ X` and `L.bracket X Y = 0`, curvature reduces to the
commutator `∇_X ∘ ∇_Y - ∇_Y ∘ ∇_X`. -/
theorem curvature_of_R_eq_flip_of_bracket_eq_zero (L : SigmaTauLieAlgebra S)
    (conn : LeftConnection S MS) {X Y : S.tangentSpace}
    (hR : L.R (X ⊗ₜ[K] Y) = Y ⊗ₜ[K] X) (hbr : L.bracket X Y = 0) :
    conn.curvature L X Y = (conn X).comp (conn Y) - (conn Y).comp (conn X) := by
  rw [curvature_tmul_sub, hR, connCompMap_tmul, hbr, conn.map_zero, sub_zero]

/-- Pointwise commutator form of `curvature_of_R_eq_flip_of_bracket_eq_zero`. -/
theorem curvature_of_R_eq_flip_of_bracket_eq_zero_apply (L : SigmaTauLieAlgebra S)
    (conn : LeftConnection S MS) {X Y : S.tangentSpace}
    (hR : L.R (X ⊗ₜ[K] Y) = Y ⊗ₜ[K] X) (hbr : L.bracket X Y = 0) (m : M) :
    conn.curvature L X Y m = conn X (conn Y m) - conn Y (conn X m) := by
  rw [curvature_of_R_eq_flip_of_bracket_eq_zero L conn hR hbr, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]

/-- Curvature with respect to `SigmaTauLieAlgebra.ofComm S hcomm` is always the commutator
`∇_X ∘ ∇_Y - ∇_Y ∘ ∇_X`. -/
theorem curvature_ofComm (conn : LeftConnection S MS)
    (hcomm : ∀ (a b : I) (f : A), S.der a (S.der b f) = S.der b (S.der a f))
    (X Y : S.tangentSpace) :
    conn.curvature (SigmaTauLieAlgebra.ofComm S hcomm) X Y =
      (conn X).comp (conn Y) - (conn Y).comp (conn X) :=
  conn.curvature_of_R_eq_flip_of_bracket_eq_zero (SigmaTauLieAlgebra.ofComm S hcomm)
    (SigmaTauLieAlgebra.tensorFlip_tmul S X Y)
    (SigmaTauLieAlgebra.ofComm_bracket_eq_zero S hcomm X Y)

/-- Finite-index component formula for curvature (Definition 5.2): if
$R(X_a \otimes X_b) = \sum_{p, q} R_{ab}^{pq} X_p \otimes X_q$ and
$[X_a, X_b]_R = \sum_p C_{ab}^p X_p$, then
$\mathrm{Curv}(X_a, X_b) = \nabla_{X_a} \circ \nabla_{X_b} -
\sum_{p, q} R_{ab}^{pq} \nabla_{X_p} \circ \nabla_{X_q} - \sum_p C_{ab}^p \nabla_{X_p}$. -/
theorem curvature_tangentVec_eq_sum [Fintype I] (L : SigmaTauLieAlgebra S)
    (conn : LeftConnection S MS) (a b : I)
    (R_comp : I → I → I → I → K) (C : I → I → I → K)
    (hR : L.R (S.tangentVec a ⊗ₜ[K] S.tangentVec b) =
      ∑ p : I, ∑ q : I, R_comp a b p q • (S.tangentVec p ⊗ₜ[K] S.tangentVec q))
    (hC : L.bracket (S.tangentVec a) (S.tangentVec b) =
      ∑ p : I, C a b p • S.tangentVec p) :
    conn.curvature L (S.tangentVec a) (S.tangentVec b) =
      (conn (S.tangentVec a)).comp (conn (S.tangentVec b)) -
        (∑ p : I, ∑ q : I,
          R_comp a b p q • (conn (S.tangentVec p)).comp (conn (S.tangentVec q))) -
        ∑ p : I, C a b p • conn (S.tangentVec p) := by
  rw [curvature_tmul_sub, hR, hC, conn.map_sum]
  simp only [_root_.map_sum, _root_.map_smul, connCompMap_tmul, conn.map_smul]

end Curvature
end LeftConnection

/-! ### Twisted linearity of curvature (Proposition 5.3 & Corollary 5.4) -/

private theorem leibniz_comp_apply {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    {S : SigmaTauAlgebra K A I} {M : Type*} [AddCommMonoid M] [Module K M] [Module A M]
    {MS : LeftSigmaModule S M} (conn : LeftConnection S MS) (a b : I) (f : A) (m : M) :
    conn (S.tangentVec a) (conn (S.tangentVec b) (f • m)) =
      S.sigma a (S.sigma b f) • conn (S.tangentVec a) (conn (S.tangentVec b) m) +
        S.der a (S.sigma b f) • MS.tauHat a (conn (S.tangentVec b) m) +
        S.sigma a (S.der b f) • conn (S.tangentVec a) (MS.tauHat b m) +
        S.der a (S.der b f) • MS.tauHat a (MS.tauHat b m) := by
  rw [conn.leibniz b f m, conn.apply_add, conn.leibniz a, conn.leibniz a]; abel

namespace LeftConnection
variable {K A I : Type*} [CommRing K] [Ring A] [Algebra K A] {S : SigmaTauAlgebra K A I}
  {M : Type*} [AddCommGroup M] [Module K M] [Module A M] {MS : LeftSigmaModule S M}

/-- Proposition 5.3 (`prop twisted lin curv`): when `L.R (X_a ⊗ₜ X_b) = X_b ⊗ₜ X_a`,
`[X_a, X_b]_R = 0`, `σ_a` and `σ_b` commute with each other and with `X_b`, `X_a`, and
`τ̂_a`, `τ̂_b` commute with each other and with `∇_{X_b}`, `∇_{X_a}`, the curvature satisfies
`Curv(X_a, X_b)(f • m) = σ_a(σ_b(f)) • Curv(X_a, X_b) m`. -/
theorem curvature_twistedLinear (L : SigmaTauLieAlgebra S) (conn : LeftConnection S MS)
    {a b : I}
    (hR : L.R (S.tangentVec a ⊗ₜ[K] S.tangentVec b) = S.tangentVec b ⊗ₜ[K] S.tangentVec a)
    (hbr : L.bracket (S.tangentVec a) (S.tangentVec b) = 0)
    (hσσ : ∀ f : A, S.sigma a (S.sigma b f) = S.sigma b (S.sigma a f))
    (hσXab : ∀ f : A, S.sigma a (S.der b f) = S.der b (S.sigma a f))
    (hσXba : ∀ f : A, S.sigma b (S.der a f) = S.der a (S.sigma b f))
    (hττ : ∀ m : M, MS.tauHat a (MS.tauHat b m) = MS.tauHat b (MS.tauHat a m))
    (hτConnAb : ∀ m : M,
      MS.tauHat a (conn (S.tangentVec b) m) = conn (S.tangentVec b) (MS.tauHat a m))
    (hτConnBa : ∀ m : M,
      MS.tauHat b (conn (S.tangentVec a) m) = conn (S.tangentVec a) (MS.tauHat b m))
    (f : A) (m : M) :
    conn.curvature L (S.tangentVec a) (S.tangentVec b) (f • m) =
      S.sigma a (S.sigma b f) • conn.curvature L (S.tangentVec a) (S.tangentVec b) m := by
  have hXab : S.der a (S.der b f) = S.der b (S.der a f) :=
    L.der_comm_of_R_eq_flip_of_bracket_eq_zero hR hbr f
  rw [curvature_of_R_eq_flip_of_bracket_eq_zero_apply L conn hR hbr (f • m),
    curvature_of_R_eq_flip_of_bracket_eq_zero_apply L conn hR hbr m,
    leibniz_comp_apply conn a b f m, leibniz_comp_apply conn b a f m,
    ← hσσ f, ← hσXab f, ← hσXba f, ← hXab, ← hττ m, ← hτConnAb m, ← hτConnBa m, smul_sub]
  abel_nf

/-- Universal version of Proposition 5.3 across all pairs `a, b : I`. -/
theorem curvature_twistedLinear_all (L : SigmaTauLieAlgebra S) (conn : LeftConnection S MS)
    (hR : ∀ a b : I,
      L.R (S.tangentVec a ⊗ₜ[K] S.tangentVec b) = S.tangentVec b ⊗ₜ[K] S.tangentVec a)
    (hbr : ∀ a b : I, L.bracket (S.tangentVec a) (S.tangentVec b) = 0)
    (hσσ : ∀ (a b : I) (f : A), S.sigma a (S.sigma b f) = S.sigma b (S.sigma a f))
    (hσX : ∀ (a b : I) (f : A), S.sigma a (S.der b f) = S.der b (S.sigma a f))
    (hττ : ∀ (a b : I) (m : M), MS.tauHat a (MS.tauHat b m) = MS.tauHat b (MS.tauHat a m))
    (hτConn : ∀ (a b : I) (m : M),
      MS.tauHat a (conn (S.tangentVec b) m) = conn (S.tangentVec b) (MS.tauHat a m))
    (a b : I) (f : A) (m : M) :
    conn.curvature L (S.tangentVec a) (S.tangentVec b) (f • m) =
      S.sigma a (S.sigma b f) • conn.curvature L (S.tangentVec a) (S.tangentVec b) m :=
  conn.curvature_twistedLinear L (hR a b) (hbr a b) (hσσ a b) (hσX a b) (hσX b a)
    (hττ a b) (hτConn a b) (hτConn b a) f m

/-- Corollary 5.4 (`cor twisted lin curv`, sharp form): when `MS.tauHat a = LinearMap.id`,
`L.R (X_a ⊗ₜ X_b) = X_b ⊗ₜ X_a`, `[X_a, X_b]_R = 0`, and `[σ_a, σ_b] = 0 = [σ_a, X_b]`,
every left connection on `MS` has twisted-linear curvature (strictly generalizing the
$(\sigma,\mathrm{id})$ case `S.tau a = AlgHom.id K A`). -/
theorem curvature_twistedLinear_of_tauHat_eq_id (L : SigmaTauLieAlgebra S)
    (conn : LeftConnection S MS)
    (hτHat : ∀ a : I, MS.tauHat a = LinearMap.id)
    (hR : ∀ a b : I,
      L.R (S.tangentVec a ⊗ₜ[K] S.tangentVec b) = S.tangentVec b ⊗ₜ[K] S.tangentVec a)
    (hbr : ∀ a b : I, L.bracket (S.tangentVec a) (S.tangentVec b) = 0)
    (hσσ : ∀ (a b : I) (f : A), S.sigma a (S.sigma b f) = S.sigma b (S.sigma a f))
    (hσX : ∀ (a b : I) (f : A), S.sigma a (S.der b f) = S.der b (S.sigma a f))
    (a b : I) (f : A) (m : M) :
    conn.curvature L (S.tangentVec a) (S.tangentVec b) (f • m) =
      S.sigma a (S.sigma b f) • conn.curvature L (S.tangentVec a) (S.tangentVec b) m :=
  conn.curvature_twistedLinear_all L hR hbr hσσ hσX
    (fun x y n ↦ by simp only [hτHat x, hτHat y, LinearMap.id_apply])
    (fun x y n ↦ by simp only [hτHat x, LinearMap.id_apply]) a b f m

end LeftConnection

/-! ### Worked Example 1 (Section 5, L1422–1464) -/

private theorem workedExample1_der_apply {K A I : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) (hτ : ∀ a : I, S.tau a = AlgHom.id K A) (f : I → K)
    (hder : ∀ a : I, S.der a = f a • deltaDerivation (S.sigma a) (S.tau a)) (x : I) (h : A) :
    S.der x h = f x • (h - S.sigma x h) := by
  rw [hder x]
  change f x • deltaDerivation (S.sigma x) (S.tau x) h = f x • (h - S.sigma x h)
  rw [deltaDerivation_apply, hτ x, AlgHom.coe_id, id_eq]

/-- In Worked Example 1, where $\tau_a = \mathrm{id}$, $X_a = f_a(\mathrm{id} - \sigma_a)$
with $f_a \in K$, and $[\sigma_a, \sigma_b] = 0$, the derivations $X_a$ and $X_b$ commute under
composition. -/
theorem workedExample1_der_comm {K A I : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) (hτ : ∀ a : I, S.tau a = AlgHom.id K A) (f : I → K)
    (hder : ∀ a : I, S.der a = f a • deltaDerivation (S.sigma a) (S.tau a))
    (hσσ : ∀ (a b : I) (g : A), S.sigma a (S.sigma b g) = S.sigma b (S.sigma a g))
    (a b : I) (g : A) :
    S.der a (S.der b g) = S.der b (S.der a g) := by
  have heval := workedExample1_der_apply S hτ f hder
  rw [heval b g, SigmaTauDerivation.map_smul, heval a (g - S.sigma b g), heval a g,
    SigmaTauDerivation.map_smul, heval b (g - S.sigma a g)]
  simp only [smul_smul, map_sub, hσσ a b g, mul_comm (f a) (f b)]; abel_nf

/-- In Worked Example 1, each twist $\sigma_a$ commutes with each derivation $X_b$. -/
theorem workedExample1_sigma_der_comm {K A I : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) (hτ : ∀ a : I, S.tau a = AlgHom.id K A) (f : I → K)
    (hder : ∀ a : I, S.der a = f a • deltaDerivation (S.sigma a) (S.tau a))
    (hσσ : ∀ (a b : I) (g : A), S.sigma a (S.sigma b g) = S.sigma b (S.sigma a g))
    (a b : I) (g : A) :
    S.sigma a (S.der b g) = S.der b (S.sigma a g) := by
  have heval := workedExample1_der_apply S hτ f hder
  rw [heval b g, heval b (S.sigma a g), map_smul, map_sub, hσσ a b g]

section CurvatureWorkedExample1
variable {K A I M : Type*} [CommRing K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M]

/-- Curvature formula in Worked Example 1 for any left connection satisfying
$\nabla_{X_a}(m) = f_a \hat{\delta}_a(m)$:
$\mathrm{Curv}(X_a, X_b)m = f_a f_b (\hat{\delta}_a \circ \hat{\delta}_b -
\hat{\delta}_b \circ \hat{\delta}_a)(m)$. -/
theorem workedExample1_curvature_apply (S : SigmaTauAlgebra K A I)
    (hτ : ∀ a : I, S.tau a = AlgHom.id K A) (f : I → K)
    (hder : ∀ a : I, S.der a = f a • deltaDerivation (S.sigma a) (S.tau a))
    (hσσ : ∀ (a b : I) (g : A), S.sigma a (S.sigma b g) = S.sigma b (S.sigma a g))
    {MS : LeftSigmaModule S M} (conn : LeftConnection S MS)
    (hconn : ∀ (a : I) (m : M), conn (S.tangentVec a) m = f a • MS.deltaHat a m)
    (a b : I) (m : M) :
    conn.curvature (SigmaTauLieAlgebra.ofComm S (workedExample1_der_comm S hτ f hder hσσ))
        (S.tangentVec a) (S.tangentVec b) m =
      (f a * f b) • (MS.deltaHat a (MS.deltaHat b m) - MS.deltaHat b (MS.deltaHat a m)) := by
  rw [conn.curvature_ofComm, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    hconn b m, hconn a (f b • MS.deltaHat b m), hconn a m, hconn b (f a • MS.deltaHat a m),
    map_smul, map_smul, smul_smul, smul_smul, mul_comm (f b) (f a), ← smul_sub]

/-- On a strongly regular Worked Example 1 $(\sigma,\mathrm{id})$-algebra, the curvature of any
symmetric left connection satisfies
$\mathrm{Curv}(X_a, X_b)m = f_a f_b (\hat{\delta}_a \circ \hat{\delta}_b -
\hat{\delta}_b \circ \hat{\delta}_a)(m)$. -/
theorem workedExample1_curvature_of_isSymmetric [IsScalarTower K A M]
    (S : SigmaTauAlgebra K A I) (hreg : S.IsStronglyRegular)
    (hτ : ∀ a : I, S.tau a = AlgHom.id K A) (f : I → K)
    (hder : ∀ a : I, S.der a = f a • deltaDerivation (S.sigma a) (S.tau a))
    (hσσ : ∀ (a b : I) (g : A), S.sigma a (S.sigma b g) = S.sigma b (S.sigma a g))
    {MS : LeftSigmaModule S M} (conn : LeftConnection S MS) (hsymm : conn.IsSymmetric)
    (a b : I) (m : M) :
    conn.curvature (SigmaTauLieAlgebra.ofComm S (workedExample1_der_comm S hτ f hder hσσ))
        (S.tangentVec a) (S.tangentVec b) m =
      (f a * f b) • (MS.deltaHat a (MS.deltaHat b m) - MS.deltaHat b (MS.deltaHat a m)) := by
  have hf : ∀ (x : I) (g : A), S.der x g = algebraMap K A (f x) * (S.tau x g - S.sigma x g) := by
    intro x g
    rw [hder x]
    change f x • deltaDerivation (S.sigma x) (S.tau x) g =
      algebraMap K A (f x) * (S.tau x g - S.sigma x g)
    rw [deltaDerivation_apply, Algebra.smul_def]
  have hcomm : ∀ (x : I) (g : A),
      Commute (algebraMap K A (f x)) (S.tau x g) ∧
        Commute (algebraMap K A (f x)) (S.sigma x g) :=
    fun x g ↦ ⟨Algebra.commutes (f x) (S.tau x g), Algebra.commutes (f x) (S.sigma x g)⟩
  have hconn : ∀ (x : I) (n : M), conn (S.tangentVec x) n = f x • MS.deltaHat x n := by
    intro x n; rw [conn.eq_smul_deltaHat_of_isSymmetric hreg hf hcomm hsymm x n, algebraMap_smul]
  exact workedExample1_curvature_apply S hτ f hder hσσ conn hconn a b m

/-- In Worked Example 1, when $\hat{\tau}_a = \mathrm{id}$, the curvature of every left
$(\sigma,\mathrm{id})$-connection satisfies the twisted linearity property. -/
theorem workedExample1_curvature_twistedLinear (S : SigmaTauAlgebra K A I)
    (hτ : ∀ a : I, S.tau a = AlgHom.id K A) (f : I → K)
    (hder : ∀ a : I, S.der a = f a • deltaDerivation (S.sigma a) (S.tau a))
    (hσσ : ∀ (a b : I) (g : A), S.sigma a (S.sigma b g) = S.sigma b (S.sigma a g))
    {MS : LeftSigmaModule S M} (hτHat : ∀ a : I, MS.tauHat a = LinearMap.id)
    (conn : LeftConnection S MS) (a b : I) (g : A) (m : M) :
    conn.curvature (SigmaTauLieAlgebra.ofComm S (workedExample1_der_comm S hτ f hder hσσ))
        (S.tangentVec a) (S.tangentVec b) (g • m) =
      S.sigma a (S.sigma b g) •
        conn.curvature (SigmaTauLieAlgebra.ofComm S (workedExample1_der_comm S hτ f hder hσσ))
          (S.tangentVec a) (S.tangentVec b) m :=
  conn.curvature_twistedLinear_of_tauHat_eq_id
    (SigmaTauLieAlgebra.ofComm S (workedExample1_der_comm S hτ f hder hσσ))
    hτHat
    (fun x y ↦ SigmaTauLieAlgebra.tensorFlip_tmul S (S.tangentVec x) (S.tangentVec y))
    (fun x y ↦ SigmaTauLieAlgebra.ofComm_bracket_eq_zero S _ (S.tangentVec x) (S.tangentVec y))
    hσσ (workedExample1_sigma_der_comm S hτ f hder hσσ) a b g m

end CurvatureWorkedExample1

section WitnessWorkedExample1

/-- Shift endomorphisms on `Polynomial K` commute for arbitrary shifts `h₁, h₂ : K`. -/
theorem shiftAlgHom_comm {K : Type*} [CommRing K] (h₁ h₂ : K) (g : Polynomial K) :
    shiftAlgHom h₁ (shiftAlgHom h₂ g) = shiftAlgHom h₂ (shiftAlgHom h₁ g) := by
  have hcomp : (shiftAlgHom h₁).comp (shiftAlgHom h₂) =
      (shiftAlgHom h₂).comp (shiftAlgHom h₁) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, shiftAlgHom_X, map_sub, shiftAlgHom_C]
    exact sub_right_comm Polynomial.X (Polynomial.C h₁) (Polynomial.C h₂)
  exact AlgHom.congr_fun hcomp g

private noncomputable def we1Sigma : Fin 2 → (Polynomial ℚ →ₐ[ℚ] Polynomial ℚ)
  | ⟨0, _⟩ => shiftAlgHom (1 : ℚ)
  | ⟨1, _⟩ => shiftAlgHom (2 : ℚ)

private noncomputable def we1Alg : SigmaTauAlgebra ℚ (Polynomial ℚ) (Fin 2) where
  sigma := we1Sigma
  tau _ := AlgHom.id ℚ (Polynomial ℚ)
  der a := deltaDerivation (we1Sigma a) (AlgHom.id ℚ (Polynomial ℚ))

private theorem we1Alg_sigma_comm (a b : Fin 2) (g : Polynomial ℚ) :
    we1Alg.sigma a (we1Alg.sigma b g) = we1Alg.sigma b (we1Alg.sigma a g) := by
  fin_cases a <;> fin_cases b <;> exact shiftAlgHom_comm _ _ g

private theorem we1Alg_stronglyRegular : we1Alg.IsStronglyRegular := by
  rw [SigmaTauAlgebra.isStronglyRegular_iff]
  intro a; fin_cases a
  · exact isStronglyRegularPair_shift_id (one_ne_zero : (1 : ℚ) ≠ 0)
  · exact isStronglyRegularPair_shift_id (two_ne_zero : (2 : ℚ) ≠ 0)

private theorem we1Alg_der_linearIndependent :
    LinearIndependent ℚ (fun a : Fin 2 ↦ (we1Alg.der a : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hX := congrArg (fun (φ : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ) ↦ (φ Polynomial.X).eval 0) hc
  have hX2 := congrArg
    (fun (φ : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ) ↦ (φ (Polynomial.X ^ 2)).eval 0) hc
  simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply,
    SigmaTauDerivation.toLinearMap_apply, we1Alg, deltaDerivation_apply, AlgHom.coe_id, id_eq,
    we1Sigma, shiftAlgHom_X, map_pow, Polynomial.smul_eq_C_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_zero, LinearMap.zero_apply] at hX hX2
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  intro a; fin_cases a <;> assumption

private def we1Mat : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ
  | ⟨0, _⟩ => Matrix.of ![![0, 1], ![0, 0]]
  | ⟨1, _⟩ => Matrix.of ![![0, 0], ![1, 0]]

private noncomputable def we1SigmaHat (a : Fin 2) :
    (Fin 2 → Polynomial ℚ) →ₗ[ℚ] (Fin 2 → Polynomial ℚ) where
  toFun v i := ∑ j : Fin 2, we1Mat a i j • we1Alg.sigma a (v j)
  map_add' _ _ := funext fun _ ↦ by
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r _ := funext fun i ↦ by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_comm (we1Mat a i _) r,
      Finset.smul_sum]

private noncomputable def we1Module : LeftSigmaModule we1Alg (Fin 2 → Polynomial ℚ) where
  sigmaHat := we1SigmaHat
  tauHat _ := LinearMap.id
  sigmaHat_smul a g v := funext fun i ↦ by
    simp only [we1SigmaHat, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, map_mul,
      Algebra.mul_smul_comm, Finset.mul_sum]
  tauHat_smul _ _ _ := by simp only [LinearMap.id_apply, we1Alg, AlgHom.coe_id, id_eq]

/-- Concrete non-vanishing curvature witness for Worked Example 1 (Section 5, L1457–1459):
on `ℚ[X]` with commuting shifts `σ_0(p)(X) = p(X - 1)`, `σ_1(p)(X) = p(X - 2)`, `τ_a = id`,
`X_a = id - σ_a`, and the module `(ℚ[X])^2` with `σ̂_a(v) = B_a (σ_a ∘ v)` for non-commuting
`2 × 2` matrices `B_0, B_1` and `τ̂_a = id`, the unique symmetric left `(σ, id)`-connection
exists, its curvature satisfies twisted linearity, and `Curv(X_0, X_1) ≠ 0`. -/
theorem workedExample1_nonzero_curvature :
    ∃ (S : SigmaTauAlgebra ℚ (Polynomial ℚ) (Fin 2)) (L : SigmaTauLieAlgebra S)
      (MS : LeftSigmaModule S (Fin 2 → Polynomial ℚ)) (conn : LeftConnection S MS),
      S.IsStronglyRegular ∧ S.IsSymmetric ∧
      (∀ a : Fin 2, S.tau a = AlgHom.id ℚ (Polynomial ℚ)) ∧
      (∀ (a b : Fin 2) (g : Polynomial ℚ),
        S.sigma a (S.sigma b g) = S.sigma b (S.sigma a g)) ∧
      (∀ a : Fin 2, MS.tauHat a = LinearMap.id) ∧
      (∀ a b : Fin 2, L.R (S.tangentVec a ⊗ₜ[ℚ] S.tangentVec b) =
        S.tangentVec b ⊗ₜ[ℚ] S.tangentVec a) ∧
      (∀ a b : Fin 2, L.bracket (S.tangentVec a) (S.tangentVec b) = 0) ∧
      conn.IsSymmetric ∧ (∀ conn' : LeftConnection S MS, conn'.IsSymmetric → conn' = conn) ∧
      (∀ (a b : Fin 2) (g : Polynomial ℚ) (m : Fin 2 → Polynomial ℚ),
        conn.curvature L (S.tangentVec a) (S.tangentVec b) (g • m) =
          S.sigma a (S.sigma b g) • conn.curvature L (S.tangentVec a) (S.tangentVec b) m) ∧
      conn.curvature L (S.tangentVec 0) (S.tangentVec 1) ≠ 0 := by
  have htau : ∀ a : Fin 2, we1Alg.tau a = AlgHom.id ℚ (Polynomial ℚ) := fun _ ↦ rfl
  have hder : ∀ a : Fin 2,
      we1Alg.der a = (1 : ℚ) • deltaDerivation (we1Alg.sigma a) (we1Alg.tau a) :=
    fun _ ↦ by rw [one_smul]; rfl
  have htauHat : ∀ a : Fin 2, we1Module.tauHat a = LinearMap.id := fun _ ↦ rfl
  have hder_comm := workedExample1_der_comm we1Alg htau (fun _ ↦ 1) hder we1Alg_sigma_comm
  let L := SigmaTauLieAlgebra.ofComm we1Alg hder_comm
  have hsymm : we1Alg.IsSymmetric := SigmaTauAlgebra.isSymmetric_of_commSemiring we1Alg
  rcases existsUnique_symmetric_leftConnection_of_linearIndependent we1Module
      we1Alg_stronglyRegular hsymm we1Alg_der_linearIndependent with
    ⟨conn, hconn_symm, hconn_uniq⟩
  refine ⟨we1Alg, L, we1Module, conn, we1Alg_stronglyRegular, hsymm, htau, we1Alg_sigma_comm,
    htauHat, fun a b ↦ SigmaTauLieAlgebra.tensorFlip_tmul we1Alg _ _,
    fun a b ↦ SigmaTauLieAlgebra.ofComm_bracket_eq_zero we1Alg hder_comm _ _, hconn_symm,
    hconn_uniq, fun a b g m ↦ workedExample1_curvature_twistedLinear we1Alg htau (fun _ ↦ 1)
      hder we1Alg_sigma_comm htauHat conn a b g m, ?_⟩
  intro hzero
  let m₀ : Fin 2 → Polynomial ℚ := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  have hcurv := workedExample1_curvature_of_isSymmetric we1Alg we1Alg_stronglyRegular htau
    (fun _ ↦ 1) hder we1Alg_sigma_comm conn hconn_symm 0 1 m₀
  have h0 : conn.curvature L (we1Alg.tangentVec 0) (we1Alg.tangentVec 1) m₀ 0 = 0 := by
    rw [hzero, LinearMap.zero_apply, Pi.zero_apply]
  rw [hcurv, one_mul, one_smul] at h0
  have hdelta (a : Fin 2) (v : Fin 2 → Polynomial ℚ) :
      we1Module.deltaHat a v = v - we1SigmaHat a v := by
    rw [LeftSigmaModule.deltaHat_apply, htauHat a, LinearMap.id_apply]; rfl
  have hcomm : we1Module.deltaHat 0 (we1Module.deltaHat 1 m₀) -
      we1Module.deltaHat 1 (we1Module.deltaHat 0 m₀) =
      we1SigmaHat 0 (we1SigmaHat 1 m₀) - we1SigmaHat 1 (we1SigmaHat 0 m₀) := by
    rw [hdelta 1 m₀, hdelta 0 (m₀ - we1SigmaHat 1 m₀), hdelta 0 m₀,
      hdelta 1 (m₀ - we1SigmaHat 0 m₀), map_sub, map_sub]; abel
  rw [hcomm] at h0
  have hval0 : (we1SigmaHat 0 (we1SigmaHat 1 m₀) - we1SigmaHat 1 (we1SigmaHat 0 m₀)) 0 =
      (1 : Polynomial ℚ) := by
    simp [we1SigmaHat, Fin.sum_univ_two, we1Mat, we1Alg, we1Sigma, m₀]
  exact one_ne_zero (hval0 ▸ h0)

end WitnessWorkedExample1
end Papers.arxiv_2304_08918
