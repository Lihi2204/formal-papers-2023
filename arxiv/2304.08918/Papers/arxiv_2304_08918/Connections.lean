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

public import Papers.arxiv_2304_08918.SigmaTauAlgebras

/-!
# $(\sigma,\tau)$-connections and symmetric $(\sigma,\tau)$-connections

This file formalizes Section 4.3 of Kwalombota Ilwale,
*Symmetric $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology*
(arXiv:2304.08918).

## Main declarations

* `LeftConnection`, `RightConnection`, `BimoduleConnection`: left, right, and bimodule
  $(\sigma,\tau)$-connections on $\Sigma$-modules and $\Sigma$-bimodules (Definition 4.8).
* `LeftConnection.IsSymmetric`: symmetric left $(\sigma,\tau)$-connections (Definition 4.9).
* `linearMapOfGens`, `linearMapOfGensOfLinearIndependent`, `innerConnOp`,
  `innerBimoduleConnection`, `innerBimoduleConnectionOfLinearIndependent`,
  `prop410_counterexample`: repaired Proposition 4.10 and counterexample on $\mathbb{Q}[X]$.
* `LeftConnection.eq_smul_deltaHat_of_isSymmetric`, `SigmaTauAlgebra.innerSymmCoeff`,
  `LeftConnection.subsingleton_isSymmetric`: Proposition 4.11 formula and uniqueness.
* `symmInnerConnOp`, `existsUnique_symmetric_leftConnection`,
  `existsUnique_symmetric_leftConnection_of_linearIndependent`, `cor412_counterexample`:
  repaired Corollary 4.12 and counterexample on $\mathbb{Q}[X]$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_08918

open MulOpposite

/-! ### Left, right, and bimodule $(\sigma,\tau)$-connections (Definition 4.8) -/

section Connections

/-- A left $(\sigma,\tau)$-connection on a left $\Sigma$-module `MS` (Definition 4.8). -/
structure LeftConnection {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) {M : Type*} [AddCommMonoid M] [Module K M] [Module A M]
    (MS : LeftSigmaModule S M) where
  /-- The underlying `K`-bilinear action `TΣ →ₗ[K] End_K(M)`. -/
  toLinearMap : S.tangentSpace →ₗ[K] (M →ₗ[K] M)
  /-- The left twisted Leibniz rule on generators `S.tangentVec a`. -/
  leibniz' (a : I) (f : A) (m : M) :
    toLinearMap (S.tangentVec a) (f • m) =
      S.sigma a f • toLinearMap (S.tangentVec a) m + S.der a f • MS.tauHat a m

namespace LeftConnection
variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  {S : SigmaTauAlgebra K A I} {M : Type*} [AddCommMonoid M] [Module K M] [Module A M]
  {MS : LeftSigmaModule S M}

instance instFunLike : FunLike (LeftConnection S MS) S.tangentSpace (M →ₗ[K] M) where
  coe conn := conn.toLinearMap
  coe_injective conn₁ conn₂ h := by
    cases conn₁; cases conn₂; congr; exact LinearMap.ext fun X ↦ congrFun h X

instance instCoeOutLinearMap :
    CoeOut (LeftConnection S MS) (S.tangentSpace →ₗ[K] (M →ₗ[K] M)) := ⟨fun c ↦ c.toLinearMap⟩

/-- Coercing a `LeftConnection` to `S.tangentSpace →ₗ[K] (M →ₗ[K] M)` preserves values. -/
@[simp] theorem coe_toLinearMap (conn : LeftConnection S MS) :
    ⇑(conn : S.tangentSpace →ₗ[K] (M →ₗ[K] M)) = conn := rfl
/-- Evaluating `conn.toLinearMap` at `X` equals `conn X`. -/
@[simp] theorem toLinearMap_apply (conn : LeftConnection S MS) (X : S.tangentSpace) :
    conn.toLinearMap X = conn X := rfl
/-- Two left connections are equal iff they agree on every tangent vector. -/
@[ext] theorem ext {conn₁ conn₂ : LeftConnection S MS}
    (h : ∀ X : S.tangentSpace, conn₁ X = conn₂ X) : conn₁ = conn₂ :=
  DFunLike.ext conn₁ conn₂ h
/-- The left twisted Leibniz rule for a `LeftConnection` on `S.tangentVec a`. -/
@[simp] theorem leibniz (conn : LeftConnection S MS) (a : I) (f : A) (m : M) :
    conn (S.tangentVec a) (f • m) =
      S.sigma a f • conn (S.tangentVec a) m + S.der a f • MS.tauHat a m := conn.leibniz' a f m
/-- A left connection sends `0` in `S.tangentSpace` to `0`. -/
@[simp] theorem map_zero (conn : LeftConnection S MS) : conn 0 = 0 := conn.toLinearMap.map_zero
/-- Additivity of a left connection in the tangent vector slot. -/
@[simp] theorem map_add (conn : LeftConnection S MS) (X Y : S.tangentSpace) :
    conn (X + Y) = conn X + conn Y := conn.toLinearMap.map_add X Y
/-- `K`-linearity of a left connection in the tangent vector slot. -/
@[simp] theorem map_smul (conn : LeftConnection S MS) (r : K) (X : S.tangentSpace) :
    conn (r • X) = r • conn X := conn.toLinearMap.map_smul r X
/-- A left connection sends `0 : M` to `0`. -/
theorem apply_zero (conn : LeftConnection S MS) (X : S.tangentSpace) : conn X 0 = 0 :=
  (conn X).map_zero
/-- Additivity of a left connection in the module slot. -/
theorem apply_add (conn : LeftConnection S MS) (X : S.tangentSpace) (m₁ m₂ : M) :
    conn X (m₁ + m₂) = conn X m₁ + conn X m₂ := (conn X).map_add m₁ m₂
/-- `K`-linearity of a left connection in the module slot. -/
theorem apply_smul (conn : LeftConnection S MS) (X : S.tangentSpace) (r : K) (m : M) :
    conn X (r • m) = r • conn X m := (conn X).map_smul r m

/-- Left connections are uniquely determined by their action on `S.tangentVec a`. -/
theorem ext_gen {conn₁ conn₂ : LeftConnection S MS}
    (h : ∀ a : I, conn₁ (S.tangentVec a) = conn₂ (S.tangentVec a)) : conn₁ = conn₂ :=
  ext fun X ↦ S.tangentSpace_induction (p := fun v ↦ conn₁ v = conn₂ v)
    (by rw [map_zero, map_zero]) h (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun _ _ hx ↦ by rw [map_smul, map_smul, hx]) X

end LeftConnection

/-- A right $(\sigma,\tau)$-connection on a right $\Sigma$-module `MS` (Definition 4.8). -/
structure RightConnection {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) {M : Type*} [AddCommMonoid M] [Module K M] [Module Aᵐᵒᵖ M]
    (MS : RightSigmaModule S M) where
  /-- The underlying `K`-bilinear action `TΣ →ₗ[K] End_K(M)`. -/
  toLinearMap : S.tangentSpace →ₗ[K] (M →ₗ[K] M)
  /-- The right twisted Leibniz rule on generators `S.tangentVec a`. -/
  rightLeibniz' (a : I) (f : A) (m : M) :
    toLinearMap (S.tangentVec a) (op f • m) =
      op (S.der a f) • MS.sigmaHat a m + op (S.tau a f) • toLinearMap (S.tangentVec a) m

namespace RightConnection
variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  {S : SigmaTauAlgebra K A I} {M : Type*} [AddCommMonoid M] [Module K M] [Module Aᵐᵒᵖ M]
  {MS : RightSigmaModule S M}

instance instFunLike : FunLike (RightConnection S MS) S.tangentSpace (M →ₗ[K] M) where
  coe conn := conn.toLinearMap
  coe_injective conn₁ conn₂ h := by
    cases conn₁; cases conn₂; congr; exact LinearMap.ext fun X ↦ congrFun h X

instance instCoeOutLinearMap :
    CoeOut (RightConnection S MS) (S.tangentSpace →ₗ[K] (M →ₗ[K] M)) := ⟨fun c ↦ c.toLinearMap⟩

/-- Coercing a `RightConnection` to `S.tangentSpace →ₗ[K] (M →ₗ[K] M)` preserves values. -/
@[simp] theorem coe_toLinearMap (conn : RightConnection S MS) :
    ⇑(conn : S.tangentSpace →ₗ[K] (M →ₗ[K] M)) = conn := rfl
/-- Evaluating `conn.toLinearMap` at `X` equals `conn X`. -/
@[simp] theorem toLinearMap_apply (conn : RightConnection S MS) (X : S.tangentSpace) :
    conn.toLinearMap X = conn X := rfl
/-- Two right connections are equal iff they agree on every tangent vector. -/
@[ext] theorem ext {conn₁ conn₂ : RightConnection S MS}
    (h : ∀ X : S.tangentSpace, conn₁ X = conn₂ X) : conn₁ = conn₂ :=
  DFunLike.ext conn₁ conn₂ h
/-- The right twisted Leibniz rule for a `RightConnection` on `S.tangentVec a`. -/
@[simp] theorem rightLeibniz (conn : RightConnection S MS) (a : I) (f : A) (m : M) :
    conn (S.tangentVec a) (op f • m) =
      op (S.der a f) • MS.sigmaHat a m + op (S.tau a f) • conn (S.tangentVec a) m :=
  conn.rightLeibniz' a f m
/-- A right connection sends `0` in `S.tangentSpace` to `0`. -/
@[simp] theorem map_zero (conn : RightConnection S MS) : conn 0 = 0 := conn.toLinearMap.map_zero
/-- Additivity of a right connection in the tangent vector slot. -/
@[simp] theorem map_add (conn : RightConnection S MS) (X Y : S.tangentSpace) :
    conn (X + Y) = conn X + conn Y := conn.toLinearMap.map_add X Y
/-- `K`-linearity of a right connection in the tangent vector slot. -/
@[simp] theorem map_smul (conn : RightConnection S MS) (r : K) (X : S.tangentSpace) :
    conn (r • X) = r • conn X := conn.toLinearMap.map_smul r X
/-- A right connection sends `0 : M` to `0`. -/
theorem apply_zero (conn : RightConnection S MS) (X : S.tangentSpace) : conn X 0 = 0 :=
  (conn X).map_zero
/-- Additivity of a right connection in the module slot. -/
theorem apply_add (conn : RightConnection S MS) (X : S.tangentSpace) (m₁ m₂ : M) :
    conn X (m₁ + m₂) = conn X m₁ + conn X m₂ := (conn X).map_add m₁ m₂
/-- `K`-linearity of a right connection in the module slot. -/
theorem apply_smul (conn : RightConnection S MS) (X : S.tangentSpace) (r : K) (m : M) :
    conn X (r • m) = r • conn X m := (conn X).map_smul r m

/-- Right connections are uniquely determined by their action on `S.tangentVec a`. -/
theorem ext_gen {conn₁ conn₂ : RightConnection S MS}
    (h : ∀ a : I, conn₁ (S.tangentVec a) = conn₂ (S.tangentVec a)) : conn₁ = conn₂ :=
  ext fun X ↦ S.tangentSpace_induction (p := fun v ↦ conn₁ v = conn₂ v)
    (by rw [map_zero, map_zero]) h (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun _ _ hx ↦ by rw [map_smul, map_smul, hx]) X

end RightConnection

/-- A $(\sigma,\tau)$-bimodule connection on a $\Sigma$-bimodule `MS` (Definition 4.8). -/
structure BimoduleConnection {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) {M : Type*} [AddCommMonoid M] [Module K M] [Module A M]
    [Module Aᵐᵒᵖ M] (MS : SigmaBimodule S M) extends LeftConnection S MS.toLeftSigmaModule where
  /-- The right twisted Leibniz rule on generators `S.tangentVec a`. -/
  rightLeibniz' (a : I) (f : A) (m : M) :
    toLinearMap (S.tangentVec a) (op f • m) =
      op (S.der a f) • MS.sigmaHat a m + op (S.tau a f) • toLinearMap (S.tangentVec a) m

namespace BimoduleConnection
variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  {S : SigmaTauAlgebra K A I} {M : Type*} [AddCommMonoid M] [Module K M] [Module A M]
  [Module Aᵐᵒᵖ M] {MS : SigmaBimodule S M}

/-- View a `BimoduleConnection` as a `RightConnection` on `MS.toRightSigmaModule`. -/
def toRightConnection (conn : BimoduleConnection S MS) :
    RightConnection S MS.toRightSigmaModule where
  toLinearMap := conn.toLinearMap
  rightLeibniz' a f m := by
    simp only [SigmaBimodule.toRightSigmaModule_sigmaHat]; exact conn.rightLeibniz' a f m

instance instFunLike : FunLike (BimoduleConnection S MS) S.tangentSpace (M →ₗ[K] M) where
  coe conn := conn.toLinearMap
  coe_injective conn₁ conn₂ h := by
    cases conn₁ with | mk L₁ _ => cases conn₂ with | mk L₂ _ =>
      have hL : L₁ = L₂ := LeftConnection.ext fun X ↦ LinearMap.ext fun m ↦
        congrArg (fun φ ↦ φ m) (congrFun h X)
      subst hL; rfl

instance instCoeOutLinearMap :
    CoeOut (BimoduleConnection S MS) (S.tangentSpace →ₗ[K] (M →ₗ[K] M)) := ⟨fun c ↦ c.toLinearMap⟩

/-- Coercing a `BimoduleConnection` to `S.tangentSpace →ₗ[K] (M →ₗ[K] M)` preserves values. -/
theorem coe_toLinearMap (conn : BimoduleConnection S MS) :
    ⇑(conn : S.tangentSpace →ₗ[K] (M →ₗ[K] M)) = conn := rfl
/-- Evaluating `conn.toLinearMap` at `X` equals `conn X`. -/
theorem toLinearMap_apply (conn : BimoduleConnection S MS) (X : S.tangentSpace) :
    conn.toLinearMap X = conn X := rfl
/-- Evaluating `conn.toLeftConnection` agrees with `conn`. -/
@[simp] theorem toLeftConnection_apply (conn : BimoduleConnection S MS) (X : S.tangentSpace) :
    conn.toLeftConnection X = conn X := by rfl
/-- Evaluating `conn.toRightConnection` agrees with `conn`. -/
@[simp] theorem toRightConnection_apply (conn : BimoduleConnection S MS) (X : S.tangentSpace) :
    conn.toRightConnection X = conn X := by rfl
/-- Two bimodule connections are equal iff they agree on every tangent vector. -/
@[ext] theorem ext {conn₁ conn₂ : BimoduleConnection S MS}
    (h : ∀ X : S.tangentSpace, conn₁ X = conn₂ X) : conn₁ = conn₂ :=
  DFunLike.ext conn₁ conn₂ h
/-- Bimodule connections are uniquely determined by their action on `S.tangentVec a`. -/
theorem ext_gen {conn₁ conn₂ : BimoduleConnection S MS}
    (h : ∀ a : I, conn₁ (S.tangentVec a) = conn₂ (S.tangentVec a)) : conn₁ = conn₂ :=
  ext fun X ↦ congrArg (fun L ↦ L X) (LeftConnection.ext_gen h)
/-- The left twisted Leibniz rule for a `BimoduleConnection`. -/
@[simp] theorem leibniz (conn : BimoduleConnection S MS) (a : I) (f : A) (m : M) :
    conn (S.tangentVec a) (f • m) =
      S.sigma a f • conn (S.tangentVec a) m + S.der a f • MS.tauHat a m := conn.leibniz' a f m
/-- The right twisted Leibniz rule for a `BimoduleConnection`. -/
@[simp] theorem rightLeibniz (conn : BimoduleConnection S MS) (a : I) (f : A) (m : M) :
    conn (S.tangentVec a) (op f • m) =
      op (S.der a f) • MS.sigmaHat a m + op (S.tau a f) • conn (S.tangentVec a) m :=
  conn.rightLeibniz' a f m
/-- A bimodule connection sends `0` in `S.tangentSpace` to `0`. -/
@[simp] theorem map_zero (conn : BimoduleConnection S MS) : conn 0 = 0 :=
  conn.toLinearMap.map_zero
/-- Additivity of a bimodule connection in the tangent vector slot. -/
@[simp] theorem map_add (conn : BimoduleConnection S MS) (X Y : S.tangentSpace) :
    conn (X + Y) = conn X + conn Y := conn.toLinearMap.map_add X Y
/-- `K`-linearity of a bimodule connection in the tangent vector slot. -/
@[simp] theorem map_smul (conn : BimoduleConnection S MS) (r : K) (X : S.tangentSpace) :
    conn (r • X) = r • conn X := conn.toLinearMap.map_smul r X
/-- A bimodule connection sends `0 : M` to `0`. -/
theorem apply_zero (conn : BimoduleConnection S MS) (X : S.tangentSpace) : conn X 0 = 0 :=
  (conn X).map_zero
/-- Additivity of a bimodule connection in the module slot. -/
theorem apply_add (conn : BimoduleConnection S MS) (X : S.tangentSpace) (m₁ m₂ : M) :
    conn X (m₁ + m₂) = conn X m₁ + conn X m₂ := (conn X).map_add m₁ m₂
/-- `K`-linearity of a bimodule connection in the module slot. -/
theorem apply_smul (conn : BimoduleConnection S MS) (X : S.tangentSpace) (r : K) (m : M) :
    conn X (r • m) = r • conn X m := (conn X).map_smul r m

end BimoduleConnection

end Connections

/-! ### Symmetric left $(\sigma,\tau)$-connections (Definition 4.9) -/

section SymmetricConnections
variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  {S : SigmaTauAlgebra K A I} {M : Type*} [AddCommMonoid M] [Module K M] [Module A M]
  {MS : LeftSigmaModule S M}

/-- A left $(\sigma,\tau)$-connection `conn` is *symmetric* if it also satisfies the
$(\tau,\sigma)$-twisted Leibniz rule on generators `S.tangentVec a` (Definition 4.9). -/
def LeftConnection.IsSymmetric (conn : LeftConnection S MS) : Prop :=
  ∀ (a : I) (f : A) (m : M), conn (S.tangentVec a) (f • m) =
    S.tau a f • conn (S.tangentVec a) m + S.der a f • MS.sigmaHat a m

/-- Definitional characterization of `LeftConnection.IsSymmetric`. -/
theorem LeftConnection.isSymmetric_def (conn : LeftConnection S MS) :
    conn.IsSymmetric ↔ ∀ (a : I) (f : A) (m : M), conn (S.tangentVec a) (f • m) =
      S.tau a f • conn (S.tangentVec a) m + S.der a f • MS.sigmaHat a m := Iff.rfl

/-- Characterization of `LeftConnection.IsSymmetric`. -/
@[simp] theorem LeftConnection.isSymmetric_iff (conn : LeftConnection S MS) :
    conn.IsSymmetric ↔ ∀ (a : I) (f : A) (m : M), conn (S.tangentVec a) (f • m) =
      S.tau a f • conn (S.tangentVec a) m + S.der a f • MS.sigmaHat a m := Iff.rfl

end SymmetricConnections

/-! ### Inner $(\sigma,\tau)$-bimodule connections (Prop. 4.10, repaired & counterexample) -/

section GeneratorLinearMaps

private theorem tangentVec_linearCombination_surjective {K A I : Type*} [CommSemiring K]
    [Semiring A] [Algebra K A] (S : SigmaTauAlgebra K A I) :
    Function.Surjective (Finsupp.linearCombination K S.tangentVec) := by
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, S.tangentVec_span]

private theorem linearMapOfGens_wd {K A I M : Type*} [CommRing K] [Semiring A] [Algebra K A]
    [AddCommMonoid M] [Module K M] {S : SigmaTauAlgebra K A I} {T : I → (M →ₗ[K] M)}
    (hcompat : ∀ c : I →₀ K,
      Finsupp.linearCombination K S.tangentVec c = 0 → c.sum (fun a r ↦ r • T a) = 0)
    {c d : I →₀ K} (hcd : Finsupp.linearCombination K S.tangentVec c =
      Finsupp.linearCombination K S.tangentVec d) :
    Finsupp.linearCombination K T c = Finsupp.linearCombination K T d := by
  have h0 : Finsupp.linearCombination K S.tangentVec (c - d) = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul K d, map_add, map_smul, hcd]
    nth_rw 1 [← one_smul K (Finsupp.linearCombination K S.tangentVec d)]
    rw [← add_smul, add_neg_cancel, zero_smul]
  have hψ0 : Finsupp.linearCombination K T (c - d) = 0 := hcompat (c - d) h0
  rw [← add_sub_cancel d c, map_add, hψ0, add_zero]

/-- Lift `T : I → (M →ₗ[K] M)` to `S.tangentSpace →ₗ[K] (M →ₗ[K] M)` sending
`S.tangentVec a ↦ T a` when `T` respects all `K`-linear relations among `S.tangentVec`. -/
noncomputable def linearMapOfGens {K A I M : Type*} [CommRing K] [Semiring A] [Algebra K A]
    [AddCommMonoid M] [Module K M] (S : SigmaTauAlgebra K A I) (T : I → (M →ₗ[K] M))
    (hcompat : ∀ c : I →₀ K,
      Finsupp.linearCombination K S.tangentVec c = 0 → c.sum (fun a r ↦ r • T a) = 0) :
    S.tangentSpace →ₗ[K] (M →ₗ[K] M) :=
  let φ := Finsupp.linearCombination K S.tangentVec
  let ψ := Finsupp.linearCombination K T
  let s := Function.surjInv (tangentVec_linearCombination_surjective S)
  have hs : ∀ X : S.tangentSpace, φ (s X) = X :=
    Function.surjInv_eq (tangentVec_linearCombination_surjective S)
  { toFun := fun X ↦ ψ (s X)
    map_add' := fun X Y ↦ (linearMapOfGens_wd hcompat
      (by rw [map_add, hs, hs, hs])).trans (map_add ψ _ _)
    map_smul' := fun r X ↦ by
      change ψ (s (r • X)) = r • ψ (s X)
      exact (linearMapOfGens_wd hcompat (by rw [map_smul, hs, hs])).trans (map_smul ψ r (s X)) }

/-- Evaluating `linearMapOfGens S T hcompat` at `S.tangentVec a` yields `T a`. -/
@[simp] theorem linearMapOfGens_tangentVec {K A I M : Type*} [CommRing K] [Semiring A]
    [Algebra K A] [AddCommMonoid M] [Module K M] (S : SigmaTauAlgebra K A I)
    (T : I → (M →ₗ[K] M)) (hcompat : ∀ c : I →₀ K,
      Finsupp.linearCombination K S.tangentVec c = 0 → c.sum (fun a r ↦ r • T a) = 0)
    (a : I) : linearMapOfGens S T hcompat (S.tangentVec a) = T a := by
  let s := Function.surjInv (tangentVec_linearCombination_surjective S)
  change Finsupp.linearCombination K T (s (S.tangentVec a)) = T a
  have h0 : Finsupp.linearCombination K S.tangentVec (s (S.tangentVec a)) =
      Finsupp.linearCombination K S.tangentVec (Finsupp.single a 1) := by
    rw [Function.surjInv_eq (tangentVec_linearCombination_surjective S),
      Finsupp.linearCombination_single, one_smul]
  exact (linearMapOfGens_wd hcompat h0).trans (by rw [Finsupp.linearCombination_single, one_smul])

/-- Any two `K`-linear maps from `S.tangentSpace` agreeing on all `S.tangentVec a` are equal. -/
theorem linearMapOfGens_unique {K A I M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [AddCommMonoid M] [Module K M] {S : SigmaTauAlgebra K A I}
    {Φ₁ Φ₂ : S.tangentSpace →ₗ[K] (M →ₗ[K] M)}
    (h : ∀ a : I, Φ₁ (S.tangentVec a) = Φ₂ (S.tangentVec a)) : Φ₁ = Φ₂ :=
  LinearMap.ext fun X ↦ S.tangentSpace_induction (p := fun v ↦ Φ₁ v = Φ₂ v)
    (by rw [map_zero, map_zero]) h (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun _ _ hx ↦ by rw [map_smul, map_smul, hx]) X

private noncomputable def tangentSpaceFinsuppEquiv {K A I : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] (S : SigmaTauAlgebra K A I)
    (hli : LinearIndependent K (fun a : I ↦ (S.der a : A →ₗ[K] A))) :
    (I →₀ K) ≃ₗ[K] S.tangentSpace :=
  have hli' : LinearIndependent K S.tangentVec := by
    have heq : S.tangentSpace.subtype ∘ S.tangentVec = fun a : I ↦ (S.der a : A →ₗ[K] A) :=
      funext fun a ↦ S.coe_tangentVec a
    rw [← heq] at hli; exact hli.of_comp S.tangentSpace.subtype
  LinearEquiv.ofBijective (Finsupp.linearCombination K S.tangentVec)
    ⟨linearIndependent_iff_injective_finsuppLinearCombination.mp hli',
      tangentVec_linearCombination_surjective S⟩

/-- Specialization of generator lifting when `{S.der a}` is `K`-linearly independent. -/
noncomputable def linearMapOfGensOfLinearIndependent {K A I M : Type*} [CommSemiring K]
    [Semiring A] [Algebra K A] [AddCommMonoid M] [Module K M] (S : SigmaTauAlgebra K A I)
    (hli : LinearIndependent K (fun a : I ↦ (S.der a : A →ₗ[K] A)))
    (T : I → (M →ₗ[K] M)) : S.tangentSpace →ₗ[K] (M →ₗ[K] M) :=
  (Finsupp.linearCombination K T).comp (tangentSpaceFinsuppEquiv S hli).symm.toLinearMap

/-- Evaluating `linearMapOfGensOfLinearIndependent S hli T` at `S.tangentVec a` gives `T a`. -/
@[simp] theorem linearMapOfGensOfLinearIndependent_tangentVec {K A I M : Type*} [CommSemiring K]
    [Semiring A] [Algebra K A] [AddCommMonoid M] [Module K M] (S : SigmaTauAlgebra K A I)
    (hli : LinearIndependent K (fun a : I ↦ (S.der a : A →ₗ[K] A)))
    (T : I → (M →ₗ[K] M)) (a : I) :
    linearMapOfGensOfLinearIndependent S hli T (S.tangentVec a) = T a := by
  have he : tangentSpaceFinsuppEquiv S hli (Finsupp.single a 1) = S.tangentVec a := by
    change Finsupp.linearCombination K S.tangentVec (Finsupp.single a 1) = S.tangentVec a
    rw [Finsupp.linearCombination_single, one_smul]
  change (Finsupp.linearCombination K T)
    ((tangentSpaceFinsuppEquiv S hli).symm (S.tangentVec a)) = T a
  rw [← he, LinearEquiv.symm_apply_apply, Finsupp.linearCombination_single, one_smul]

end GeneratorLinearMaps

section InnerBimoduleConnection
variable {K A I M : Type*} [CommSemiring K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M]

/-- Pointwise inner bimodule connection operator `m ↦ f a • τ̂_a(m) - op (f a) • σ̂_a(m)`
(Proposition 4.10). -/
def innerConnOp {S : SigmaTauAlgebra K A I} (f : I → A) (MS : SigmaBimodule S M) (a : I) :
    M →ₗ[K] M where
  toFun m := f a • MS.tauHat a m - op (f a) • MS.sigmaHat a m
  map_add' m₁ m₂ := by simp only [map_add, smul_add]; abel
  map_smul' r m := by simp only [map_smul, RingHom.id_apply, smul_sub, smul_algebra_smul_comm]

/-- Definitional formula for `innerConnOp`. -/
theorem innerConnOp_def {S : SigmaTauAlgebra K A I} (f : I → A) (MS : SigmaBimodule S M)
    (a : I) : (innerConnOp f MS a : M → M) =
      fun m ↦ f a • MS.tauHat a m - op (f a) • MS.sigmaHat a m := by rfl

/-- Evaluating `innerConnOp f MS a` at `m`. -/
@[simp] theorem innerConnOp_apply {S : SigmaTauAlgebra K A I} (f : I → A)
    (MS : SigmaBimodule S M) (a : I) (m : M) :
    innerConnOp f MS a m = f a • MS.tauHat a m - op (f a) • MS.sigmaHat a m := by rfl

/-- Pointwise left twisted Leibniz rule for `innerConnOp` (Proposition 4.10). -/
theorem innerConnOp_leibniz [SMulCommClass A Aᵐᵒᵖ M] {S : SigmaTauAlgebra K A I}
    {f : I → A} (MS : SigmaBimodule S M) {a : I}
    (hder : S.der a = SigmaTauDerivation.innerDerivation (S.sigma a) (S.tau a) (f a))
    (g : A) (m : M) : innerConnOp f MS a (g • m) =
      S.sigma a g • innerConnOp f MS a m + S.der a g • MS.tauHat a m := by
  have hdg : S.der a g = f a * S.tau a g - S.sigma a g * f a := by
    rw [hder, SigmaTauDerivation.innerDerivation_self_apply]
  rw [innerConnOp_apply, innerConnOp_apply, MS.tauHat_smul, MS.sigmaHat_smul, hdg, ← mul_smul,
    ← smul_comm (S.sigma a g) (op (f a)) (MS.sigmaHat a m), smul_sub, ← mul_smul, sub_smul]
  abel

/-- Pointwise right twisted Leibniz rule for `innerConnOp` (Proposition 4.10). -/
theorem innerConnOp_rightLeibniz [SMulCommClass A Aᵐᵒᵖ M] {S : SigmaTauAlgebra K A I}
    {f : I → A} (MS : SigmaBimodule S M) {a : I}
    (hder : S.der a = SigmaTauDerivation.innerDerivation (S.sigma a) (S.tau a) (f a))
    (g : A) (m : M) : innerConnOp f MS a (op g • m) =
      op (S.der a g) • MS.sigmaHat a m + op (S.tau a g) • innerConnOp f MS a m := by
  have hdg : S.der a g = f a * S.tau a g - S.sigma a g * f a := by
    rw [hder, SigmaTauDerivation.innerDerivation_self_apply]
  rw [innerConnOp_apply, innerConnOp_apply, MS.tauHat_op_smul, MS.sigmaHat_op_smul, hdg, op_sub,
    sub_smul, op_mul, op_mul, smul_sub, smul_comm (f a) (op (S.tau a g)), ← mul_smul, ← mul_smul]
  abel

section InnerBimoduleRing
variable {K A I M : Type*} [CommRing K] [Ring A] [Algebra K A] [AddCommGroup M]
  [Module K M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] {S : SigmaTauAlgebra K A I} (MS : SigmaBimodule S M) (f : I → A)
  (hder : ∀ a : I, S.der a = SigmaTauDerivation.innerDerivation (S.sigma a) (S.tau a) (f a))
  (hcompat : ∀ c : I →₀ K, Finsupp.linearCombination K S.tangentVec c = 0 →
    c.sum (fun a r ↦ r • innerConnOp f MS a) = 0)

/-- Repaired Proposition 4.10: if each `S.der a` is inner with witness `f a` and
`innerConnOp f MS` respects all `K`-linear relations among `{S.tangentVec a}`, then they
assemble into a `BimoduleConnection S MS`. -/
noncomputable def innerBimoduleConnection : BimoduleConnection S MS where
  toLinearMap := linearMapOfGens S (innerConnOp f MS) hcompat
  leibniz' a g m := by rw [linearMapOfGens_tangentVec]; exact innerConnOp_leibniz MS (hder a) g m
  rightLeibniz' a g m := by
    rw [linearMapOfGens_tangentVec]; exact innerConnOp_rightLeibniz MS (hder a) g m

/-- Evaluating `innerBimoduleConnection` on `S.tangentVec a` yields `innerConnOp f MS a`. -/
@[simp] theorem innerBimoduleConnection_tangentVec (a : I) :
    innerBimoduleConnection MS f hder hcompat (S.tangentVec a) = innerConnOp f MS a := by
  rw [← BimoduleConnection.toLinearMap_apply]
  exact linearMapOfGens_tangentVec S (innerConnOp f MS) hcompat a

end InnerBimoduleRing

section InnerBimoduleLI
variable [SMulCommClass A Aᵐᵒᵖ M] {S : SigmaTauAlgebra K A I} (MS : SigmaBimodule S M)
  (f : I → A)
  (hder : ∀ a : I, S.der a = SigmaTauDerivation.innerDerivation (S.sigma a) (S.tau a) (f a))
  (hli : LinearIndependent K (fun a : I ↦ (S.der a : A →ₗ[K] A)))

/-- Repaired Proposition 4.10 when `{S.der a}` is `K`-linearly independent. -/
noncomputable def innerBimoduleConnectionOfLinearIndependent : BimoduleConnection S MS where
  toLinearMap := linearMapOfGensOfLinearIndependent S hli (innerConnOp f MS)
  leibniz' a g m := by
    rw [linearMapOfGensOfLinearIndependent_tangentVec]; exact innerConnOp_leibniz MS (hder a) g m
  rightLeibniz' a g m := by
    rw [linearMapOfGensOfLinearIndependent_tangentVec]
    exact innerConnOp_rightLeibniz MS (hder a) g m

/-- Evaluating `innerBimoduleConnectionOfLinearIndependent` at `S.tangentVec a`. -/
@[simp] theorem innerBimoduleConnectionOfLinearIndependent_tangentVec (a : I) :
    innerBimoduleConnectionOfLinearIndependent MS f hder hli (S.tangentVec a) =
      innerConnOp f MS a := by
  rw [← BimoduleConnection.toLinearMap_apply]
  exact linearMapOfGensOfLinearIndependent_tangentVec S hli (innerConnOp f MS) a

end InnerBimoduleLI

end InnerBimoduleConnection

section CounterexampleSetup

private noncomputable def shiftCounterexampleDer :
    Fin 2 → SigmaTauDerivation ℚ (Polynomial ℚ) (Polynomial ℚ)
      (shiftAlgHom (1 : ℚ)) (AlgHom.id ℚ (Polynomial ℚ))
  | ⟨0, _⟩ => deltaDerivation (shiftAlgHom (1 : ℚ)) (AlgHom.id ℚ (Polynomial ℚ))
  | ⟨1, _⟩ => (2 : ℚ) • deltaDerivation (shiftAlgHom (1 : ℚ)) (AlgHom.id ℚ (Polynomial ℚ))

private noncomputable def shiftCounterexampleAlg : SigmaTauAlgebra ℚ (Polynomial ℚ) (Fin 2) :=
  polynomialShiftSigmaTauAlgebra (1 : ℚ) shiftCounterexampleDer

private theorem shiftCounterexample_tangentVec_one :
    shiftCounterexampleAlg.tangentVec 1 = (2 : ℚ) • shiftCounterexampleAlg.tangentVec 0 := by
  apply Subtype.ext; apply LinearMap.ext; intro g
  change ((shiftCounterexampleAlg.tangentVec 1 : _) : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ) g =
    (2 : ℚ) • ((shiftCounterexampleAlg.tangentVec 0 : _) : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ) g
  rw [SigmaTauAlgebra.coe_tangentVec, SigmaTauAlgebra.coe_tangentVec]
  simp only [shiftCounterexampleAlg, SigmaTauDerivation.toLinearMap_apply,
    polynomialShiftSigmaTauAlgebra_der_apply]; rfl

private noncomputable def shiftCounterexampleBimodule :
    SigmaBimodule shiftCounterexampleAlg (Polynomial ℚ) where
  sigmaHat _ := (shiftAlgHom (1 : ℚ)).toLinearMap
  tauHat | ⟨0, _⟩ => LinearMap.id | ⟨1, _⟩ => (2 : ℚ) • LinearMap.id
  sigmaHat_smul _ f m := by
    rw [smul_eq_mul, smul_eq_mul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      shiftCounterexampleAlg, polynomialShiftSigmaTauAlgebra_sigma, map_mul]
  tauHat_smul
    | ⟨0, _⟩, f, m => by simp [shiftCounterexampleAlg, polynomialShiftSigmaTauAlgebra_tau]
    | ⟨1, _⟩, f, m => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
        shiftCounterexampleAlg, polynomialShiftSigmaTauAlgebra_tau, AlgHom.coe_id, id_eq]
      exact (Algebra.mul_smul_comm (2 : ℚ) f m).symm
  sigmaHat_op_smul _ f m := by
    rw [op_smul_eq_mul, op_smul_eq_mul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      shiftCounterexampleAlg, polynomialShiftSigmaTauAlgebra_sigma, map_mul]
  tauHat_op_smul
    | ⟨0, _⟩, f, m => by simp [shiftCounterexampleAlg, polynomialShiftSigmaTauAlgebra_tau]
    | ⟨1, _⟩, f, m => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, op_smul_eq_mul,
        shiftCounterexampleAlg, polynomialShiftSigmaTauAlgebra_tau, AlgHom.coe_id, id_eq]
      exact (Algebra.smul_mul_assoc (2 : ℚ) m f).symm

private noncomputable def shiftCounterexampleCoeff : Fin 2 → Polynomial ℚ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2

private theorem shiftCounterexample_der_eq_inner (a : Fin 2) :
    shiftCounterexampleAlg.der a = SigmaTauDerivation.innerDerivation
      (shiftCounterexampleAlg.sigma a) (shiftCounterexampleAlg.tau a)
      (shiftCounterexampleCoeff a) := by
  refine SigmaTauDerivation.ext fun g ↦ ?_
  rw [shiftCounterexampleAlg, polynomialShiftSigmaTauAlgebra_der_apply,
    polynomialShiftSigmaTauAlgebra_sigma, polynomialShiftSigmaTauAlgebra_tau]
  rcases a with ⟨_ | n, ha⟩
  · change deltaDerivation (shiftAlgHom (1 : ℚ)) (AlgHom.id ℚ (Polynomial ℚ)) g =
      SigmaTauDerivation.innerDerivation (shiftAlgHom (1 : ℚ)) (AlgHom.id ℚ (Polynomial ℚ)) 1 g
    rw [deltaDerivation_eq_innerDerivation_one]
  · rcases (by omega : n = 0) with rfl
    change (2 : ℚ) • deltaDerivation (shiftAlgHom (1 : ℚ)) (AlgHom.id ℚ (Polynomial ℚ)) g =
      SigmaTauDerivation.innerDerivation (shiftAlgHom (1 : ℚ)) (AlgHom.id ℚ (Polynomial ℚ)) 2 g
    rw [deltaDerivation_apply, SigmaTauDerivation.innerDerivation_self_apply, AlgHom.coe_id,
      id_eq, mul_comm (shiftAlgHom (1 : ℚ) g) 2, ← mul_sub, Polynomial.smul_eq_C_mul]
    congr 1

private theorem shiftCounterexample_der_eq_mul_delta (a : Fin 2) (g : Polynomial ℚ) :
    shiftCounterexampleAlg.der a g = shiftCounterexampleCoeff a *
      (shiftCounterexampleAlg.tau a g - shiftCounterexampleAlg.sigma a g) := by
  rw [shiftCounterexample_der_eq_inner a, SigmaTauDerivation.innerDerivation_self_apply,
    mul_comm (shiftCounterexampleAlg.sigma a g), mul_sub]

private theorem shiftCounterexample_comm (a : Fin 2) (g : Polynomial ℚ) :
    Commute (shiftCounterexampleCoeff a) (shiftCounterexampleAlg.tau a g) ∧
      Commute (shiftCounterexampleCoeff a) (shiftCounterexampleAlg.sigma a g) :=
  ⟨mul_comm _ _, mul_comm _ _⟩

end CounterexampleSetup

/-- Counterexample to the unconditioned statement of Proposition 4.10: on `Polynomial ℚ` with
`I = Fin 2`, `X_0 = δ`, `X_1 = 2 • X_0`, `f_0 = 1`, `f_1 = 2`, `σ̂_a = σ`, `τ̂_0 = id`,
`τ̂_1 = 2 • id`, every `X_a` is inner with witness `f_a`, yet no bimodule connection satisfies
`∇_{X_a}(m) = f_a τ̂_a(m) - σ̂_a(m) f_a`. -/
theorem prop410_counterexample :
    ∃ (S : SigmaTauAlgebra ℚ (Polynomial ℚ) (Fin 2))
      (MS : SigmaBimodule S (Polynomial ℚ)) (f : Fin 2 → Polynomial ℚ),
      (∀ a : Fin 2,
        S.der a = SigmaTauDerivation.innerDerivation (S.sigma a) (S.tau a) (f a)) ∧
      ¬ ∃ conn : BimoduleConnection S MS, ∀ (a : Fin 2) (m : Polynomial ℚ),
        conn (S.tangentVec a) m = f a • MS.tauHat a m - op (f a) • MS.sigmaHat a m := by
  refine ⟨shiftCounterexampleAlg, shiftCounterexampleBimodule, shiftCounterexampleCoeff,
    shiftCounterexample_der_eq_inner, ?_⟩
  rintro ⟨conn, hconn⟩
  have h0 : conn (shiftCounterexampleAlg.tangentVec 0) 1 = 0 := by
    rw [hconn 0 1]
    change (1 : Polynomial ℚ) • (1 : Polynomial ℚ) -
      op (1 : Polynomial ℚ) • (shiftAlgHom (1 : ℚ)) 1 = 0
    simp
  have h1_lin : conn (shiftCounterexampleAlg.tangentVec 1) 1 = 0 := by
    rw [shiftCounterexample_tangentVec_one, conn.map_smul, LinearMap.smul_apply, h0, smul_zero]
  have h1_formula : conn (shiftCounterexampleAlg.tangentVec 1) 1 = (2 : Polynomial ℚ) := by
    rw [hconn 1 1]
    change (2 : Polynomial ℚ) • ((2 : ℚ) • (1 : Polynomial ℚ)) -
      op (2 : Polynomial ℚ) • (shiftAlgHom (1 : ℚ)) 1 = 2
    rw [Polynomial.smul_eq_C_mul, smul_eq_mul, op_smul_eq_mul, map_one, map_ofNat]; norm_num
  exact two_ne_zero (h1_formula.symm.trans h1_lin)

/-! ### Unconditional formula and uniqueness for symmetric left connections (Prop. 4.11) -/

section Proposition411

/-- Any $(\sigma,\tau)$-algebra with `S.der a g = f a * (τ_a g - σ_a g)` where `f a` commutes
with all `τ_a g` and `σ_a g` is automatically symmetric. -/
theorem SigmaTauAlgebra.isSymmetric_of_eq_mul_delta {K A I : Type*} [CommSemiring K] [Ring A]
    [Algebra K A] {S : SigmaTauAlgebra K A I} {f : I → A}
    (hf : ∀ (a : I) (g : A), S.der a g = f a * (S.tau a g - S.sigma a g))
    (hcomm : ∀ (a : I) (g : A), Commute (f a) (S.tau a g) ∧ Commute (f a) (S.sigma a g)) :
    S.IsSymmetric := by
  rw [SigmaTauAlgebra.isSymmetric_iff]; intro a
  have hinner : S.der a = SigmaTauDerivation.innerDerivation (S.sigma a) (S.tau a) (f a) := by
    ext g; rw [hf a g, mul_sub, SigmaTauDerivation.innerDerivation_self_apply, (hcomm a g).2.eq]
  rw [hinner]
  refine isSymmetric_innerDerivation_of_comm (fun g ↦ ?_) (fun g ↦ ?_)
  · rw [op_smul_eq_mul, smul_eq_mul]; exact (hcomm a g).1.eq
  · rw [op_smul_eq_mul, smul_eq_mul]; exact (hcomm a g).2.eq

/-- Proposition 4.11 (`gen conn`): on a strongly regular $(\sigma,\tau)$-algebra with
`S.der a g = f a * (S.tau a g - S.sigma a g)` where `f a` commutes with `S.tau a g` and
`S.sigma a g`, every symmetric left connection satisfies
`conn (S.tangentVec a) m = f a • MS.deltaHat a m`. -/
theorem LeftConnection.eq_smul_deltaHat_of_isSymmetric {K A I M : Type*} [CommSemiring K]
    [Ring A] [Algebra K A] [AddCommGroup M] [Module K M] [Module A M]
    {S : SigmaTauAlgebra K A I} {MS : LeftSigmaModule S M}
    (hreg : S.IsStronglyRegular) {f : I → A}
    (hf : ∀ (a : I) (g : A), S.der a g = f a * (S.tau a g - S.sigma a g))
    (hcomm : ∀ (a : I) (g : A), Commute (f a) (S.tau a g) ∧ Commute (f a) (S.sigma a g))
    {conn : LeftConnection S MS} (hconn : conn.IsSymmetric) (a : I) (m : M) :
    conn (S.tangentVec a) m = f a • MS.deltaHat a m := by
  rcases (isStronglyRegularPair_iff _ _).mp (S.isStronglyRegular_iff.mp hreg a) with ⟨g, u, hu⟩
  have h1 := conn.leibniz a g m; have h2 := hconn a g m
  have hdiff :
      S.der a g • MS.deltaHat a m = (S.tau a g - S.sigma a g) • conn (S.tangentVec a) m := by
    rw [MS.deltaHat_apply, smul_sub, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm]
    exact h1.symm.trans h2
  have hu_eq : (u : A) • (f a • MS.deltaHat a m) = (u : A) • conn (S.tangentVec a) m := by
    calc (u : A) • (f a • MS.deltaHat a m)
        = ((S.tau a g - S.sigma a g) * f a) • MS.deltaHat a m := by rw [hu, mul_smul]
      _ = (f a * (S.tau a g - S.sigma a g)) • MS.deltaHat a m := by
          rw [((hcomm a g).1.sub_right (hcomm a g).2).symm.eq]
      _ = (u : A) • conn (S.tangentVec a) m := by rw [← hf a g, hdiff, hu]
  have hcancel := congrArg (fun x : M ↦ (↑u⁻¹ : A) • x) hu_eq
  rw [← mul_smul (↑u⁻¹ : A) (u : A) (f a • MS.deltaHat a m),
    ← mul_smul (↑u⁻¹ : A) (u : A) (conn (S.tangentVec a) m),
    Units.inv_mul, one_smul, one_smul] at hcancel
  exact hcancel.symm

section InnerSymmCoeff
variable {K A I : Type*} [CommSemiring K] [Ring A] [Algebra K A] {S : SigmaTauAlgebra K A I}
  (hreg : S.IsStronglyRegular) (hSsymm : S.IsSymmetric)

/-- Canonical central-twist coefficients `f_a : A` representing `S.der a` on a strongly regular
symmetric $(\sigma,\tau)$-algebra (Proposition 2.8). -/
noncomputable def SigmaTauAlgebra.innerSymmCoeff (a : I) : A :=
  Classical.choose (existsUnique_inner_comm_of_stronglyRegular
    (S.isStronglyRegular_iff.mp hreg a) (S.isSymmetric_iff.mp hSsymm a)).exists

/-- On a strongly regular symmetric $(\sigma,\tau)$-algebra, `S.der a` is inner with
coefficient `S.innerSymmCoeff hreg hSsymm a`. -/
theorem SigmaTauAlgebra.der_eq_inner_innerSymmCoeff (a : I) :
    S.der a = SigmaTauDerivation.innerDerivation (S.sigma a) (S.tau a)
      (S.innerSymmCoeff hreg hSsymm a) := by
  ext g; rw [SigmaTauDerivation.innerDerivation_apply]
  exact (Classical.choose_spec (existsUnique_inner_comm_of_stronglyRegular
    (S.isStronglyRegular_iff.mp hreg a) (S.isSymmetric_iff.mp hSsymm a)).exists).1 g

/-- `S.innerSymmCoeff hreg hSsymm a` commutes with all `S.tau a g` and `S.sigma a g`. -/
theorem SigmaTauAlgebra.commute_innerSymmCoeff (a : I) (g : A) :
    Commute (S.innerSymmCoeff hreg hSsymm a) (S.tau a g) ∧
      Commute (S.innerSymmCoeff hreg hSsymm a) (S.sigma a g) := by
  have hspec := (Classical.choose_spec (existsUnique_inner_comm_of_stronglyRegular
    (S.isStronglyRegular_iff.mp hreg a) (S.isSymmetric_iff.mp hSsymm a)).exists).2 g
  simpa only [Commute, SemiconjBy, op_smul_eq_mul, smul_eq_mul] using ⟨hspec.1, hspec.2⟩

/-- On a strongly regular symmetric $(\sigma,\tau)$-algebra,
`S.der a g = S.innerSymmCoeff hreg hSsymm a * (S.tau a g - S.sigma a g)`. -/
theorem SigmaTauAlgebra.der_eq_innerSymmCoeff_mul_delta (a : I) (g : A) :
    S.der a g = S.innerSymmCoeff hreg hSsymm a * (S.tau a g - S.sigma a g) := by
  rw [S.der_eq_inner_innerSymmCoeff hreg hSsymm a, SigmaTauDerivation.innerDerivation_self_apply,
    (S.commute_innerSymmCoeff hreg hSsymm a g).2.symm.eq, mul_sub]

/-- Any `f₀ : A` satisfying `S.der a g = f₀ * (S.tau a g - S.sigma a g)` and commuting with
all `S.tau a g` and `S.sigma a g` equals `S.innerSymmCoeff hreg hSsymm a`. -/
theorem SigmaTauAlgebra.innerSymmCoeff_unique (a : I) {f₀ : A}
    (hf : ∀ g : A, S.der a g = f₀ * (S.tau a g - S.sigma a g))
    (hcomm : ∀ g : A, Commute f₀ (S.tau a g) ∧ Commute f₀ (S.sigma a g)) :
    f₀ = S.innerSymmCoeff hreg hSsymm a := by
  have hu := existsUnique_inner_comm_of_stronglyRegular
    (S.isStronglyRegular_iff.mp hreg a) (S.isSymmetric_iff.mp hSsymm a)
  refine hu.unique ⟨fun g ↦ ?_, fun g ↦ ?_⟩ (Classical.choose_spec hu.exists)
  · rw [hf g, mul_sub, op_smul_eq_mul, smul_eq_mul, (hcomm g).2.eq]
  · simp only [op_smul_eq_mul, smul_eq_mul]; exact ⟨(hcomm g).1.eq, (hcomm g).2.eq⟩

end InnerSymmCoeff

/-- Formula of Proposition 4.11 expressed directly in terms of `S.innerSymmCoeff`. -/
theorem LeftConnection.eq_innerSymmCoeff_deltaHat_of_isSymmetric {K A I M : Type*}
    [CommSemiring K] [Ring A] [Algebra K A] [AddCommGroup M] [Module K M] [Module A M]
    {S : SigmaTauAlgebra K A I} {MS : LeftSigmaModule S M}
    (hreg : S.IsStronglyRegular) (hSsymm : S.IsSymmetric)
    {conn : LeftConnection S MS} (hconn : conn.IsSymmetric) (a : I) (m : M) :
    conn (S.tangentVec a) m = S.innerSymmCoeff hreg hSsymm a • MS.deltaHat a m :=
  conn.eq_smul_deltaHat_of_isSymmetric hreg (S.der_eq_innerSymmCoeff_mul_delta hreg hSsymm)
    (S.commute_innerSymmCoeff hreg hSsymm) hconn a m

/-- Proposition 4.11 (uniqueness): on a strongly regular symmetric $(\sigma,\tau)$-algebra,
any two symmetric left connections on `MS` are equal. -/
theorem LeftConnection.subsingleton_isSymmetric {K A I M : Type*} [CommSemiring K] [Ring A]
    [Algebra K A] [AddCommGroup M] [Module K M] [Module A M]
    {S : SigmaTauAlgebra K A I} {MS : LeftSigmaModule S M}
    (hreg : S.IsStronglyRegular) (hSsymm : S.IsSymmetric)
    {conn₁ conn₂ : LeftConnection S MS} (h₁ : conn₁.IsSymmetric) (h₂ : conn₂.IsSymmetric) :
    conn₁ = conn₂ := by
  refine LeftConnection.ext_gen fun a ↦ LinearMap.ext fun m ↦ ?_
  rw [conn₁.eq_innerSymmCoeff_deltaHat_of_isSymmetric hreg hSsymm h₁ a m,
    conn₂.eq_innerSymmCoeff_deltaHat_of_isSymmetric hreg hSsymm h₂ a m]

end Proposition411

/-! ### Existence and uniqueness of symmetric left connections (Corollary 4.12) -/

section Corollary412

section SymmConnOp
variable {K A I M : Type*} [CommSemiring K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]

/-- The pointwise symmetric inner left connection operator `m ↦ f a • MS.deltaHat a m`. -/
def symmInnerConnOp {S : SigmaTauAlgebra K A I} (f : I → A) (MS : LeftSigmaModule S M)
    (a : I) : M →ₗ[K] M where
  toFun m := f a • MS.deltaHat a m
  map_add' m₁ m₂ := by rw [map_add, smul_add]
  map_smul' r m := by rw [map_smul, RingHom.id_apply, smul_algebra_smul_comm]

/-- Definitional formula for `symmInnerConnOp`. -/
theorem symmInnerConnOp_def {S : SigmaTauAlgebra K A I} (f : I → A)
    (MS : LeftSigmaModule S M) (a : I) :
    (symmInnerConnOp f MS a : M → M) = fun m ↦ f a • MS.deltaHat a m := by rfl

/-- Evaluating `symmInnerConnOp f MS a` at `m`. -/
@[simp] theorem symmInnerConnOp_apply {S : SigmaTauAlgebra K A I} (f : I → A)
    (MS : LeftSigmaModule S M) (a : I) (m : M) :
    symmInnerConnOp f MS a m = f a • MS.deltaHat a m := by rfl

/-- Pointwise left twisted Leibniz rule for `symmInnerConnOp`. -/
theorem symmInnerConnOp_leibniz {S : SigmaTauAlgebra K A I} {f : I → A}
    (MS : LeftSigmaModule S M) {a : I}
    (hf : ∀ g : A, S.der a g = f a * (S.tau a g - S.sigma a g))
    (hcomm : ∀ g : A, Commute (f a) (S.sigma a g)) (g : A) (m : M) :
    symmInnerConnOp f MS a (g • m) =
      S.sigma a g • symmInnerConnOp f MS a m + S.der a g • MS.tauHat a m := by
  rw [symmInnerConnOp_apply, symmInnerConnOp_apply, MS.deltaHat_apply, MS.deltaHat_apply,
    MS.tauHat_smul, MS.sigmaHat_smul, hf g, smul_sub, smul_sub, smul_sub, mul_sub, sub_smul]
  simp only [← mul_smul, (hcomm g).eq]; abel

/-- Pointwise symmetric $(\tau,\sigma)$-twisted Leibniz rule for `symmInnerConnOp`. -/
theorem symmInnerConnOp_isSymmetric {S : SigmaTauAlgebra K A I} {f : I → A}
    (MS : LeftSigmaModule S M) {a : I}
    (hf : ∀ g : A, S.der a g = f a * (S.tau a g - S.sigma a g))
    (hcomm : ∀ g : A, Commute (f a) (S.tau a g)) (g : A) (m : M) :
    symmInnerConnOp f MS a (g • m) =
      S.tau a g • symmInnerConnOp f MS a m + S.der a g • MS.sigmaHat a m := by
  rw [symmInnerConnOp_apply, symmInnerConnOp_apply, MS.deltaHat_apply, MS.deltaHat_apply,
    MS.tauHat_smul, MS.sigmaHat_smul, hf g, smul_sub, smul_sub, smul_sub, mul_sub, sub_smul]
  simp only [← mul_smul, (hcomm g).eq]; abel

end SymmConnOp

/-- Repaired Corollary 4.12: on a strongly regular symmetric $(\sigma,\tau)$-algebra, if
`symmInnerConnOp (S.innerSymmCoeff hreg hSsymm) MS` respects all `K`-linear relations on
`S.tangentSpace`, then there exists a unique symmetric left $(\sigma,\tau)$-connection. -/
theorem existsUnique_symmetric_leftConnection {K A I M : Type*} [CommRing K] [Ring A]
    [Algebra K A] [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    {S : SigmaTauAlgebra K A I} (MS : LeftSigmaModule S M)
    (hreg : S.IsStronglyRegular) (hSsymm : S.IsSymmetric)
    (hcompat : ∀ c : I →₀ K, Finsupp.linearCombination K S.tangentVec c = 0 →
      c.sum (fun a r ↦ r • symmInnerConnOp (S.innerSymmCoeff hreg hSsymm) MS a) = 0) :
    ∃! conn : LeftConnection S MS, conn.IsSymmetric := by
  let f := S.innerSymmCoeff hreg hSsymm
  let conn₀ : LeftConnection S MS :=
    { toLinearMap := linearMapOfGens S (symmInnerConnOp f MS) hcompat
      leibniz' := fun a g m ↦ by
        rw [linearMapOfGens_tangentVec]
        exact symmInnerConnOp_leibniz MS (S.der_eq_innerSymmCoeff_mul_delta hreg hSsymm a)
          (fun h ↦ (S.commute_innerSymmCoeff hreg hSsymm a h).2) g m }
  have hconn₀ : conn₀.IsSymmetric := fun a g m ↦ by
    rw [← LeftConnection.toLinearMap_apply]
    change linearMapOfGens S (symmInnerConnOp f MS) hcompat (S.tangentVec a) (g • m) =
      S.tau a g • (linearMapOfGens S (symmInnerConnOp f MS) hcompat (S.tangentVec a) m) +
        S.der a g • MS.sigmaHat a m
    rw [linearMapOfGens_tangentVec]
    exact symmInnerConnOp_isSymmetric MS (S.der_eq_innerSymmCoeff_mul_delta hreg hSsymm a)
      (fun h ↦ (S.commute_innerSymmCoeff hreg hSsymm a h).1) g m
  exact ⟨conn₀, hconn₀, fun conn hconn ↦
    LeftConnection.subsingleton_isSymmetric hreg hSsymm hconn hconn₀⟩

/-- Repaired Corollary 4.12 under linear independence of `{S.der a}`: on a strongly regular
symmetric $(\sigma,\tau)$-algebra with `K`-linearly independent `{S.der a}`, every left
$\Sigma$-module admits a unique symmetric left $(\sigma,\tau)$-connection. -/
theorem existsUnique_symmetric_leftConnection_of_linearIndependent {K A I M : Type*}
    [CommSemiring K] [Ring A] [Algebra K A] [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] {S : SigmaTauAlgebra K A I} (MS : LeftSigmaModule S M)
    (hreg : S.IsStronglyRegular) (hSsymm : S.IsSymmetric)
    (hli : LinearIndependent K (fun a : I ↦ (S.der a : A →ₗ[K] A))) :
    ∃! conn : LeftConnection S MS, conn.IsSymmetric := by
  let f := S.innerSymmCoeff hreg hSsymm
  let conn₀ : LeftConnection S MS :=
    { toLinearMap := linearMapOfGensOfLinearIndependent S hli (symmInnerConnOp f MS)
      leibniz' := fun a g m ↦ by
        rw [linearMapOfGensOfLinearIndependent_tangentVec]
        exact symmInnerConnOp_leibniz MS (S.der_eq_innerSymmCoeff_mul_delta hreg hSsymm a)
          (fun h ↦ (S.commute_innerSymmCoeff hreg hSsymm a h).2) g m }
  have hconn₀ : conn₀.IsSymmetric := fun a g m ↦ by
    rw [← LeftConnection.toLinearMap_apply]
    change linearMapOfGensOfLinearIndependent S hli (symmInnerConnOp f MS)
        (S.tangentVec a) (g • m) =
      S.tau a g • (linearMapOfGensOfLinearIndependent S hli (symmInnerConnOp f MS)
        (S.tangentVec a) m) + S.der a g • MS.sigmaHat a m
    rw [linearMapOfGensOfLinearIndependent_tangentVec]
    exact symmInnerConnOp_isSymmetric MS (S.der_eq_innerSymmCoeff_mul_delta hreg hSsymm a)
      (fun h ↦ (S.commute_innerSymmCoeff hreg hSsymm a h).1) g m
  exact ⟨conn₀, hconn₀, fun conn hconn ↦
    LeftConnection.subsingleton_isSymmetric hreg hSsymm hconn hconn₀⟩

/-- Counterexample to the unconditioned statement of Corollary 4.12: using the same strongly
regular symmetric $(\sigma,\tau)$-algebra on `Polynomial ℚ` with `X_0 = δ`, `X_1 = 2 • X_0`,
and left $\Sigma$-module `(τ̂_0, τ̂_1) = (id, 2 • id)`, `σ̂_a = σ`, no symmetric left
$(\sigma,\tau)$-connection exists. -/
theorem cor412_counterexample :
    ∃ (S : SigmaTauAlgebra ℚ (Polynomial ℚ) (Fin 2))
      (MS : LeftSigmaModule S (Polynomial ℚ)),
      S.IsStronglyRegular ∧ S.IsSymmetric ∧
        ¬ ∃ conn : LeftConnection S MS, conn.IsSymmetric := by
  have hreg : shiftCounterexampleAlg.IsStronglyRegular :=
    isStronglyRegular_polynomialShiftSigmaTauAlgebra (one_ne_zero : (1 : ℚ) ≠ 0)
      shiftCounterexampleDer
  have hSsymm : shiftCounterexampleAlg.IsSymmetric :=
    isSymmetric_polynomialShiftSigmaTauAlgebra (1 : ℚ) shiftCounterexampleDer
  refine ⟨shiftCounterexampleAlg, shiftCounterexampleBimodule.toLeftSigmaModule, hreg,
    hSsymm, ?_⟩
  rintro ⟨conn, hconn⟩
  have hformula := conn.eq_smul_deltaHat_of_isSymmetric hreg
    shiftCounterexample_der_eq_mul_delta shiftCounterexample_comm hconn
  have h0 : conn (shiftCounterexampleAlg.tangentVec 0) 1 = 0 := by
    rw [hformula 0 1, LeftSigmaModule.deltaHat_apply]
    change (1 : Polynomial ℚ) • ((1 : Polynomial ℚ) - (shiftAlgHom (1 : ℚ)) 1) = 0; simp
  have h1_lin : conn (shiftCounterexampleAlg.tangentVec 1) 1 = 0 := by
    rw [shiftCounterexample_tangentVec_one, conn.map_smul, LinearMap.smul_apply, h0, smul_zero]
  have h1_formula : conn (shiftCounterexampleAlg.tangentVec 1) 1 = (2 : Polynomial ℚ) := by
    rw [hformula 1 1, LeftSigmaModule.deltaHat_apply]
    change (2 : Polynomial ℚ) • ((2 : ℚ) • (1 : Polynomial ℚ) - (shiftAlgHom (1 : ℚ)) 1) = 2
    rw [Polynomial.smul_eq_C_mul, smul_eq_mul, map_one, map_ofNat]; norm_num
  exact two_ne_zero (h1_formula.symm.trans h1_lin)

end Corollary412

end Papers.arxiv_2304_08918
