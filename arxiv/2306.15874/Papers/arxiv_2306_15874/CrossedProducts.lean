module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-song Peng, Yi Zhang, "Extending
   structures of Rota-Baxter Lie algebras", arXiv:2306.15874, https://arxiv.org/abs/2306.15874.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15874.Extensions
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Crossed Products and Non-Abelian Extensions of Rota–Baxter Lie Algebras

This module formalizes Section 3.1 of Xiao-song Peng and Yi Zhang, *"Extending structures of
Rota-Baxter Lie algebras"* (`arXiv:2306.15874v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). It characterizes crossed products ($\triangleleft = 0$),
proves the Rota–Baxter ideal property of the kernel inclusion, establishes both forms of Corollary
3.2, proves equivalence with non-abelian extensions
(`[MDH23, Definition 3.1]`), and constructs non-abelian witnesses on `TauCeti.heisenberg ℚ`
and `TauCeti.LieAlgebra.AffineLine ℚ`.

## Main declarations

* Crossed extending systems: `bracketLinearMap`, `crossedExtendingMaps`,
  `IsCrossedSystemConditions`, `IsCrossedSystem`, `isExtendingStructure_crossedExtendingMaps_iff`,
  `swapDiag_crossedConditions_not_extending`.
* Crossed products & ideal exactness: `CrossedSystem`, `CrossedSystem.toExtendingStructure`,
  `CrossedProduct`, `crossedOp`, `isRotaBaxterLieOperator_crossedOp`, `crossedInl`, `crossedSnd`,
  `range_crossedInl_eq_ker_crossedSnd`, `crossedInl_range_isIdeal`, `crossedInlIdeal`,
  `crossedInlIdeal_isRotaBaxterClosed`, `crossedInlIdealEquiv`.
* Corollary 3.2 & non-abelian extensions: `cor_crossed_complement`,
  `cor_crossed_quotient`, `NonAbelianRBExtension`, `crossedProductNonAbelianExtension`,
  `exists_crossedSystem_equiv_of_nonAbelianExtension`.
* Concrete realizations: `heisenbergCenterIdeal`, `heisenbergCocycle`, `heisenbergCrossedSystem`,
  `heisenbergCrossedProductEquiv`, `heisenbergCrossedProduct_nonabelian`,
  `affineLineQuotAction`, `affineLineCrossedSystem`, `affineLineLiftProj`,
  `affineLineCrossedProductEquiv`, `affineLineCrossedSystem_trir_ne_zero`.

## Source correspondence (`main.tex`, lines 633–695)

* Lines 640–667: `crossedExtendingMaps`, `IsCrossedSystemConditions`, `IsCrossedSystem`,
  `isExtendingStructure_crossedExtendingMaps_iff`, `CrossedSystem`, `CrossedProduct`,
  `crossedOp`, `crossedInl_range_isIdeal`, `crossedInlIdeal`, `crossedInlIdealEquiv`.
* Lines 669–695: `cor_crossed_complement`, `cor_crossed_quotient`, `NonAbelianRBExtension`,
  `crossedProductNonAbelianExtension`, `exists_crossedSystem_equiv_of_nonAbelianExtension`.
-/

public section

namespace Papers.arxiv_2306_15874

/-! ### 1. Crossed Extending Data and Crossed Systems -/

section CrossedSystems

/-- The Lie bracket of `V` packaged as a `k`-bilinear map `V →ₗ[k] V →ₗ[k] V`. -/
def bracketLinearMap (k V : Type*) [CommRing k] [LieRing V] [LieAlgebra k V] :
    V →ₗ[k] V →ₗ[k] V :=
  LinearMap.mk₂' k k (fun x y : V ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul

/-- Definitional unfolding of `bracketLinearMap`. -/
theorem bracketLinearMap_def (k V : Type*) [CommRing k] [LieRing V] [LieAlgebra k V] :
    bracketLinearMap k V =
      LinearMap.mk₂' k k (fun x y : V ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul := by rfl

/-- Pointwise evaluation of `bracketLinearMap`. -/
@[simp, grind =] theorem bracketLinearMap_apply (k V : Type*) [CommRing k] [LieRing V]
    [LieAlgebra k V] (x y : V) : bracketLinearMap k V x y = ⁅x, y⁆ := by rfl

section CrossedExtendingMaps

variable {k : Type*} [CommRing k] {g V : Type*}
  [AddCommGroup g] [Module k g] [LieRing V] [LieAlgebra k V]
  (trir : V →ₗ[k] g →ₗ[k] g) (f : V →ₗ[k] V →ₗ[k] g) (P1 : V →ₗ[k] g) (P2 : V →ₗ[k] V)

/-- Extending datum associated to `(trir, f, P1, P2)` with `tril = 0` and Lie bracket on `V`. -/
def crossedExtendingMaps : ExtendingMaps k g V where
  tril := 0; trir := trir; f := f; bracketV := bracketLinearMap k V; P1 := P1; P2 := P2

/-- Definitional unfolding of `crossedExtendingMaps`. -/
theorem crossedExtendingMaps_def : crossedExtendingMaps trir f P1 P2 =
    { tril := 0, trir := trir, f := f,
      bracketV := bracketLinearMap k V, P1 := P1, P2 := P2 } := by rfl

/-- The right action component `tril` of `crossedExtendingMaps` vanishes. -/
@[simp, grind =] theorem crossedExtendingMaps_tril :
    (crossedExtendingMaps trir f P1 P2).tril = 0 := by rfl
/-- The action component `trir` of `crossedExtendingMaps`. -/
@[simp, grind =] theorem crossedExtendingMaps_trir :
    (crossedExtendingMaps trir f P1 P2).trir = trir := by rfl
/-- The cocycle component `f` of `crossedExtendingMaps`. -/
@[simp, grind =] theorem crossedExtendingMaps_f :
    (crossedExtendingMaps trir f P1 P2).f = f := by rfl
/-- The bracket component `bracketV` of `crossedExtendingMaps`. -/
@[simp, grind =] theorem crossedExtendingMaps_bracketV :
    (crossedExtendingMaps trir f P1 P2).bracketV = bracketLinearMap k V := by rfl
/-- The crossed operator component `P1` of `crossedExtendingMaps`. -/
@[simp, grind =] theorem crossedExtendingMaps_P1 :
    (crossedExtendingMaps trir f P1 P2).P1 = P1 := by rfl
/-- The complement operator component `P2` of `crossedExtendingMaps`. -/
@[simp, grind =] theorem crossedExtendingMaps_P2 :
    (crossedExtendingMaps trir f P1 P2).P2 = P2 := by rfl

end CrossedExtendingMaps

section CrossedConditions

variable {k : Type*} [CommRing k] {g V : Type*}
  [LieRing g] [LieAlgebra k g] [LieRing V] [LieAlgebra k V]

/-- The six compatibility equations for a crossed product of weight `lam`. -/
def IsCrossedSystemConditions (lam : k) (P_g : g →ₗ[k] g) (P2 : V →ₗ[k] V)
    (trir : V →ₗ[k] g →ₗ[k] g) (f : V →ₗ[k] V →ₗ[k] g) (P1 : V →ₗ[k] g) : Prop :=
  (∀ x : V, f x x = 0) ∧
  (∀ (x : V) (a b : g), trir x ⁅a, b⁆ = ⁅trir x a, b⁆ + ⁅a, trir x b⁆) ∧
  (∀ (x y : V) (a : g), trir ⁅x, y⁆ a = trir x (trir y a) - trir y (trir x a) + ⁅a, f x y⁆) ∧
  (∀ x y z : V, f x ⁅y, z⁆ + f y ⁅z, x⁆ + f z ⁅x, y⁆ +
    trir x (f y z) + trir y (f z x) + trir z (f x y) = 0) ∧
  (∀ (a : g) (y : V), ⁅P_g a, P1 y⁆ - trir (P2 y) (P_g a) + P_g (trir y (P_g a)) -
    P_g ⁅a, P1 y⁆ + P_g (trir (P2 y) a) + lam • P_g (trir y a) = 0) ∧
  (∀ x y : V, ⁅P1 x, P1 y⁆ + trir (P2 x) (P1 y) - trir (P2 y) (P1 x) + f (P2 x) (P2 y) +
    P_g (trir y (P1 x)) - P_g (f (P2 x) y) - P1 ⁅P2 x, y⁆ - P_g (trir x (P1 y)) -
    P_g (f x (P2 y)) - P1 ⁅x, P2 y⁆ - lam • P_g (f x y) - lam • P1 ⁅x, y⁆ = 0)

/-- Definitional unfolding of `IsCrossedSystemConditions`. -/
theorem isCrossedSystemConditions_def (lam : k) (P_g : g →ₗ[k] g) (P2 : V →ₗ[k] V)
    (trir : V →ₗ[k] g →ₗ[k] g) (f : V →ₗ[k] V →ₗ[k] g) (P1 : V →ₗ[k] g) :
    IsCrossedSystemConditions lam P_g P2 trir f P1 = ((∀ x : V, f x x = 0) ∧
      (∀ (x : V) (a b : g), trir x ⁅a, b⁆ = ⁅trir x a, b⁆ + ⁅a, trir x b⁆) ∧
      (∀ (x y : V) (a : g), trir ⁅x, y⁆ a = trir x (trir y a) - trir y (trir x a) + ⁅a, f x y⁆) ∧
      (∀ x y z : V, f x ⁅y, z⁆ + f y ⁅z, x⁆ + f z ⁅x, y⁆ +
        trir x (f y z) + trir y (f z x) + trir z (f x y) = 0) ∧
      (∀ (a : g) (y : V), ⁅P_g a, P1 y⁆ - trir (P2 y) (P_g a) + P_g (trir y (P_g a)) -
        P_g ⁅a, P1 y⁆ + P_g (trir (P2 y) a) + lam • P_g (trir y a) = 0) ∧
      (∀ x y : V, ⁅P1 x, P1 y⁆ + trir (P2 x) (P1 y) - trir (P2 y) (P1 x) + f (P2 x) (P2 y) +
        P_g (trir y (P1 x)) - P_g (f (P2 x) y) - P1 ⁅P2 x, y⁆ - P_g (trir x (P1 y)) -
        P_g (f x (P2 y)) - P1 ⁅x, P2 y⁆ - lam • P_g (f x y) - lam • P1 ⁅x, y⁆ = 0)) := by rfl

/-- Componentwise characterization of `IsCrossedSystemConditions`. -/
@[simp, grind =] theorem isCrossedSystemConditions_iff (lam : k) (P_g : g →ₗ[k] g)
    (P2 : V →ₗ[k] V) (trir : V →ₗ[k] g →ₗ[k] g) (f : V →ₗ[k] V →ₗ[k] g) (P1 : V →ₗ[k] g) :
    IsCrossedSystemConditions lam P_g P2 trir f P1 ↔ (∀ x : V, f x x = 0) ∧
      (∀ (x : V) (a b : g), trir x ⁅a, b⁆ = ⁅trir x a, b⁆ + ⁅a, trir x b⁆) ∧
      (∀ (x y : V) (a : g), trir ⁅x, y⁆ a = trir x (trir y a) - trir y (trir x a) + ⁅a, f x y⁆) ∧
      (∀ x y z : V, f x ⁅y, z⁆ + f y ⁅z, x⁆ + f z ⁅x, y⁆ +
        trir x (f y z) + trir y (f z x) + trir z (f x y) = 0) ∧
      (∀ (a : g) (y : V), ⁅P_g a, P1 y⁆ - trir (P2 y) (P_g a) + P_g (trir y (P_g a)) -
        P_g ⁅a, P1 y⁆ + P_g (trir (P2 y) a) + lam • P_g (trir y a) = 0) ∧
      (∀ x y : V, ⁅P1 x, P1 y⁆ + trir (P2 x) (P1 y) - trir (P2 y) (P1 x) + f (P2 x) (P2 y) +
        P_g (trir y (P1 x)) - P_g (f (P2 x) y) - P1 ⁅P2 x, y⁆ - P_g (trir x (P1 y)) -
        P_g (f x (P2 y)) - P1 ⁅x, P2 y⁆ - lam • P_g (f x y) - lam • P1 ⁅x, y⁆ = 0) :=
  Iff.rfl

/-- Predicate stating that `P2` is a weight-`lam` Rota–Baxter Lie operator and `(trir, f, P1)`
satisfies the six crossed-system equations. -/
def IsCrossedSystem (lam : k) (P_g : g →ₗ[k] g) (P2 : V →ₗ[k] V)
    (trir : V →ₗ[k] g →ₗ[k] g) (f : V →ₗ[k] V →ₗ[k] g) (P1 : V →ₗ[k] g) : Prop :=
  LieAlgebra.IsRotaBaxterLieOperator lam P2 ∧ IsCrossedSystemConditions lam P_g P2 trir f P1

/-- Definitional unfolding of `IsCrossedSystem`. -/
theorem isCrossedSystem_def (lam : k) (P_g : g →ₗ[k] g) (P2 : V →ₗ[k] V)
    (trir : V →ₗ[k] g →ₗ[k] g) (f : V →ₗ[k] V →ₗ[k] g) (P1 : V →ₗ[k] g) :
    IsCrossedSystem lam P_g P2 trir f P1 = (LieAlgebra.IsRotaBaxterLieOperator lam P2 ∧
      IsCrossedSystemConditions lam P_g P2 trir f P1) := by rfl

/-- Componentwise characterization of `IsCrossedSystem`. -/
@[simp, grind =] theorem isCrossedSystem_iff (lam : k) (P_g : g →ₗ[k] g) (P2 : V →ₗ[k] V)
    (trir : V →ₗ[k] g →ₗ[k] g) (f : V →ₗ[k] V →ₗ[k] g) (P1 : V →ₗ[k] g) :
    IsCrossedSystem lam P_g P2 trir f P1 ↔ LieAlgebra.IsRotaBaxterLieOperator lam P2 ∧
      IsCrossedSystemConditions lam P_g P2 trir f P1 := Iff.rfl

/-- Characterization of crossed extending structures: `crossedExtendingMaps trir f P1 P2` is a
weighted Rota–Baxter Lie extending structure iff `IsCrossedSystem lam P_g P2 trir f P1` holds. -/
theorem isExtendingStructure_crossedExtendingMaps_iff (lam : k) (P_g : g →ₗ[k] g) (P2 : V →ₗ[k] V)
    (trir : V →ₗ[k] g →ₗ[k] g) (f : V →ₗ[k] V →ₗ[k] g) (P1 : V →ₗ[k] g) :
    IsExtendingStructure lam P_g (crossedExtendingMaps trir f P1 P2) ↔
      IsCrossedSystem lam P_g P2 trir f P1 := by
  rw [isCrossedSystem_iff, isCrossedSystemConditions_iff]; constructor
  · intro h
    refine ⟨fun x y ↦ ?_, h.cond1.1, fun x a b ↦ by simpa using h.cond3 x a b,
      fun x y a ↦ by simpa using h.cond5 x y a, fun x y z ↦ by simpa using h.cond6 x y z,
      fun a y ↦ by simpa using h.cond8 a y, fun x y ↦ by simpa using h.cond10 x y⟩
    have h11 := h.cond11 x y
    simp only [crossedExtendingMaps_tril, crossedExtendingMaps_bracketV, crossedExtendingMaps_P2,
      bracketLinearMap_apply, LinearMap.zero_apply, add_zero, sub_zero, map_zero] at h11
    rw [map_add, map_add, map_smul, ← sub_eq_zero, ← h11]; abel
  · rintro ⟨hP2, h1, h3, h5, h6, h8, h10⟩
    rw [isExtendingStructure_iff, isLieExtendingStructure_iff,
      isRotaBaxterExtendingCompatibility_iff]
    refine ⟨⟨⟨h1, fun _ ↦ lie_self _⟩, fun _ _ _ ↦ by simp, fun x a b ↦ by simpa using h3 x a b,
      fun _ _ _ ↦ by simp, fun x y a ↦ by simpa using h5 x y a, fun x y z ↦ by simpa using h6 x y z,
      fun x y z ↦ by simpa using lie_jacobi x y z⟩, fun a y ↦ by simpa using h8 a y,
      fun _ _ ↦ by simp, fun x y ↦ by simpa using h10 x y, fun x y ↦ ?_⟩
    simp only [crossedExtendingMaps_tril, crossedExtendingMaps_bracketV, crossedExtendingMaps_P2,
      bracketLinearMap_apply, LinearMap.zero_apply, add_zero, sub_zero, map_zero]
    have hxy := hP2.map_lie_map x y; simp only [map_add, map_smul] at hxy; rw [hxy]; abel

end CrossedConditions

/-- Counterexample on `TauCeti.LieAlgebra.AffineLine ℚ`: `AffineLine.swapDiagOp ℚ` with trivial
`P_g = 0`, `trir = 0`, `f = 0`, `P1 = 0` at weight `0` satisfies `IsCrossedSystemConditions`, yet
fails `IsExtendingStructure` because `swapDiagOp ℚ` is not a Rota–Baxter Lie operator. -/
theorem swapDiag_crossedConditions_not_extending :
    IsCrossedSystemConditions (0 : ℚ)
      (0 : TauCeti.LieAlgebra.AffineLine ℚ →ₗ[ℚ] TauCeti.LieAlgebra.AffineLine ℚ)
      (TauCeti.LieAlgebra.AffineLine.swapDiagOp ℚ) 0 0 0 ∧
    ¬ IsExtendingStructure (0 : ℚ)
      (0 : TauCeti.LieAlgebra.AffineLine ℚ →ₗ[ℚ] TauCeti.LieAlgebra.AffineLine ℚ)
      (crossedExtendingMaps (0 : TauCeti.LieAlgebra.AffineLine ℚ →ₗ[ℚ]
        TauCeti.LieAlgebra.AffineLine ℚ →ₗ[ℚ] TauCeti.LieAlgebra.AffineLine ℚ)
        0 0 (TauCeti.LieAlgebra.AffineLine.swapDiagOp ℚ)) := by
  refine ⟨by simp, fun h ↦ ?_⟩
  rw [isExtendingStructure_crossedExtendingMaps_iff] at h
  exact TauCeti.LieAlgebra.AffineLine.not_isRotaBaxterLieOperator_swapDiagOp (R := ℚ) h.1

end CrossedSystems

/-! ### 2. Crossed Products and the Rota–Baxter Ideal Property -/

section CrossedProducts

/-- Bundled crossed system `(trir, f, P1)` of weight `lam` over `(g, P_g)` and `(V, P2)`. -/
@[ext] structure CrossedSystem {k : Type*} [CommRing k] {g V : Type*} [LieRing g] [LieAlgebra k g]
    [LieRing V] [LieAlgebra k V] (lam : k) (P_g : g →ₗ[k] g) (P2 : V →ₗ[k] V) where
  /-- Left-like bilinear map `▷ : V × g → g`. -/
  trir : V →ₗ[k] g →ₗ[k] g
  /-- Cocycle bilinear map `f : V × V → g`. -/
  f : V →ₗ[k] V →ₗ[k] g
  /-- Crossed operator component `P1 : V → g`. -/
  P1 : V →ₗ[k] g
  /-- Proof that `(P2, trir, f, P1)` forms a crossed system of weight `lam`. -/
  isCrossed : IsCrossedSystem lam P_g P2 trir f P1

variable {k : Type*} [CommRing k] {lam : k} {g V : Type*}
  [LieRing g] [LieAlgebra k g] [LieRing V] [LieAlgebra k V] {P_g : g →ₗ[k] g} {P2 : V →ₗ[k] V}

/-- View a `CrossedSystem` as a bundled `ExtendingStructure`. -/
def CrossedSystem.toExtendingStructure (C : CrossedSystem lam P_g P2) :
    ExtendingStructure lam P_g V :=
  ⟨crossedExtendingMaps C.trir C.f C.P1 P2,
    (isExtendingStructure_crossedExtendingMaps_iff lam P_g P2 C.trir C.f C.P1).2 C.isCrossed⟩

/-- Definitional unfolding of `CrossedSystem.toExtendingStructure`. -/
theorem CrossedSystem.toExtendingStructure_def (C : CrossedSystem lam P_g P2) :
    C.toExtendingStructure = ⟨crossedExtendingMaps C.trir C.f C.P1 P2,
      (isExtendingStructure_crossedExtendingMaps_iff lam P_g P2 C.trir C.f C.P1).2
        C.isCrossed⟩ := by rfl

/-- Underlying extending maps of `C.toExtendingStructure`. -/
@[simp, grind =] theorem CrossedSystem.toExtendingStructure_val (C : CrossedSystem lam P_g P2) :
    C.toExtendingStructure.1 = crossedExtendingMaps C.trir C.f C.P1 P2 := by rfl

/-- Bundled crossed product Rota–Baxter Lie algebra `g ⋊ V` associated to `C`. -/
abbrev CrossedProduct (C : CrossedSystem lam P_g P2) : Type _ :=
  UnifiedProduct C.toExtendingStructure

/-- First component of the Lie bracket in `CrossedProduct C`. -/
theorem crossedProduct_fst_bracket (C : CrossedSystem lam P_g P2) (u v : CrossedProduct C) :
    ⁅u, v⁆.fst = ⁅u.fst, v.fst⁆ + C.trir u.snd v.fst - C.trir v.snd u.fst + C.f u.snd v.snd := by
  simp

/-- Second component of the Lie bracket in `CrossedProduct C`. -/
theorem crossedProduct_snd_bracket (C : CrossedSystem lam P_g P2) (u v : CrossedProduct C) :
    ⁅u, v⁆.snd = ⁅u.snd, v.snd⁆ := by simp

/-- The Rota–Baxter linear operator `P(a, x) = (P_g a + P1 x, P2 x)` on `CrossedProduct C`. -/
def crossedOp (C : CrossedSystem lam P_g P2) : CrossedProduct C →ₗ[k] CrossedProduct C :=
  unifiedOp C.toExtendingStructure

/-- Definitional unfolding of `crossedOp`. -/
theorem crossedOp_def (C : CrossedSystem lam P_g P2) :
    crossedOp C = unifiedOp C.toExtendingStructure := by rfl

/-- First component of `crossedOp C u`. -/
@[simp, grind =] theorem crossedOp_fst (C : CrossedSystem lam P_g P2) (u : CrossedProduct C) :
    (crossedOp C u).fst = P_g u.fst + C.P1 u.snd := by rfl
/-- Second component of `crossedOp C u`. -/
@[simp, grind =] theorem crossedOp_snd (C : CrossedSystem lam P_g P2) (u : CrossedProduct C) :
    (crossedOp C u).snd = P2 u.snd := by rfl

/-- `crossedOp C` is a Rota–Baxter Lie operator of weight `lam` whenever `P_g` is. -/
theorem isRotaBaxterLieOperator_crossedOp
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g) (C : CrossedSystem lam P_g P2) :
    LieAlgebra.IsRotaBaxterLieOperator lam (crossedOp C) := by
  rw [crossedOp_def]; exact isRotaBaxterLieOperator_unifiedOp hP_g C.toExtendingStructure

/-- Canonical inclusion `(g, P_g) → (CrossedProduct C, crossedOp C)` sending `a ↦ (a, 0)`. -/
def crossedInl (C : CrossedSystem lam P_g P2) :
    LieAlgebra.RotaBaxterLieHom P_g (crossedOp C) where
  toLieHom := (inlRotaBaxterHom C.toExtendingStructure).toLieHom
  map_rb' a := by ext <;> simp

/-- Definitional unfolding of `crossedInl`. -/
theorem crossedInl_def (C : CrossedSystem lam P_g P2) : crossedInl C =
    { toLieHom := (inlRotaBaxterHom C.toExtendingStructure).toLieHom
      map_rb' := fun a ↦ by ext <;> simp } := by rfl

/-- First component of `crossedInl C a`. -/
@[simp, grind =] theorem crossedInl_fst (C : CrossedSystem lam P_g P2) (a : g) :
    (crossedInl C a).fst = a := by rfl
/-- Second component of `crossedInl C a`. -/
@[simp, grind =] theorem crossedInl_snd (C : CrossedSystem lam P_g P2) (a : g) :
    (crossedInl C a).snd = 0 := by rfl
/-- Pointwise evaluation of `crossedInl C`. -/
theorem crossedInl_apply (C : CrossedSystem lam P_g P2) (a : g) : crossedInl C a = ⟨a, 0⟩ := by rfl

/-- The canonical inclusion `crossedInl C` is injective. -/
theorem crossedInl_injective (C : CrossedSystem lam P_g P2) : Function.Injective (crossedInl C) :=
  fun _ _ h ↦ congrArg UnifiedProduct.fst h

/-- Lie bracket `[(a, 0), (b, y)] = ([a, b] - y ▷ a, 0)` in `CrossedProduct C`. -/
theorem crossedInl_bracket (C : CrossedSystem lam P_g P2) (a : g) (u : CrossedProduct C) :
    ⁅crossedInl C a, u⁆ = crossedInl C (⁅a, u.fst⁆ - C.trir u.snd a) := by
  ext <;> simp [sub_eq_add_neg]

/-- Canonical projection `(CrossedProduct C, crossedOp C) → (V, P2)` sending `(a, x) ↦ x`. -/
def crossedSnd (C : CrossedSystem lam P_g P2) :
    LieAlgebra.RotaBaxterLieHom (crossedOp C) P2 where
  toLinearMap := sndLinearMap C.toExtendingStructure; map_lie' := by simp;
  map_rb' _ := by simp

/-- Definitional unfolding of `crossedSnd`. -/
theorem crossedSnd_def (C : CrossedSystem lam P_g P2) : crossedSnd C =
    { toLinearMap := sndLinearMap C.toExtendingStructure
      map_lie' := by simp
      map_rb' := fun _ ↦ by simp } := by rfl

/-- Pointwise evaluation of `crossedSnd C`. -/
@[simp, grind =] theorem crossedSnd_apply (C : CrossedSystem lam P_g P2) (u : CrossedProduct C) :
    crossedSnd C u = u.snd := by rfl
/-- Underlying linear map of `crossedSnd C`. -/
theorem crossedSnd_toLinearMap (C : CrossedSystem lam P_g P2) :
    (crossedSnd C : CrossedProduct C →ₗ[k] V) = sndLinearMap C.toExtendingStructure := by rfl
/-- `crossedSnd C` vanishes on the image of `crossedInl C`. -/
@[grind =] theorem crossedSnd_crossedInl (C : CrossedSystem lam P_g P2) (a : g) :
    crossedSnd C (crossedInl C a) = 0 := by rfl

/-- The canonical projection `crossedSnd C` is surjective. -/
theorem crossedSnd_surjective (C : CrossedSystem lam P_g P2) : Function.Surjective (crossedSnd C) :=
  fun x ↦ ⟨⟨0, x⟩, rfl⟩

/-- Exactness of `0 → g → CrossedProduct C → V → 0`. -/
theorem range_crossedInl_eq_ker_crossedSnd (C : CrossedSystem lam P_g P2) :
    LinearMap.range (crossedInl C).toLinearMap = LinearMap.ker (crossedSnd C).toLinearMap := by
  ext u
  simp only [LinearMap.mem_range, LieHom.coe_toLinearMap, LinearMap.mem_ker,
    LieAlgebra.RotaBaxterLieHom.coe_toLieHom, crossedSnd_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ by rw [← ha]; rfl, fun hu ↦ ⟨u.fst, UnifiedProduct.ext rfl hu.symm⟩⟩

/-- `(crossedInl C).range` is closed under bracketing with ambient elements. -/
theorem crossedInl_range_isIdeal (C : CrossedSystem lam P_g P2) (a : g) (u : CrossedProduct C) :
    ⁅crossedInl C a, u⁆ ∈ (crossedInl C).range := by
  rw [crossedInl_bracket]
  exact (LieAlgebra.RotaBaxterLieHom.mem_range _).2 ⟨⁅a, u.fst⁆ - C.trir u.snd a, rfl⟩

/-- The canonical inclusion image `g × {0}` as a Lie ideal of `CrossedProduct C`. -/
def crossedInlIdeal (C : CrossedSystem lam P_g P2) : LieIdeal k (CrossedProduct C) where
  __ := (crossedInl C).range.toSubmodule
  lie_mem {u v} hv := by
    obtain ⟨a, rfl⟩ := (LieAlgebra.RotaBaxterLieHom.mem_range _).1
      (show v ∈ (crossedInl C).range from hv)
    change ⁅u, crossedInl C a⁆ ∈ (crossedInl C).range
    rw [← lie_skew]; exact neg_mem (crossedInl_range_isIdeal C a u)

/-- Definitional unfolding of `crossedInlIdeal`. -/
theorem crossedInlIdeal_def (C : CrossedSystem lam P_g P2) : crossedInlIdeal C =
    { __ := (crossedInl C).range.toSubmodule
      lie_mem := fun hv ↦ by exact (crossedInlIdeal C).lie_mem hv } := by rfl

/-- Membership characterization for `crossedInlIdeal C`. -/
@[simp, grind =] theorem mem_crossedInlIdeal_iff (C : CrossedSystem lam P_g P2)
    (u : CrossedProduct C) : u ∈ crossedInlIdeal C ↔ u.snd = 0 := by
  change u ∈ (crossedInl C).range ↔ u.snd = 0
  rw [LieAlgebra.RotaBaxterLieHom.mem_range]
  exact ⟨fun ⟨_, ha⟩ ↦ by rw [← ha]; simp, fun hu ↦ ⟨u.fst, UnifiedProduct.ext rfl hu.symm⟩⟩

/-- `crossedInlIdeal C` is Rota–Baxter closed with respect to `crossedOp C`. -/
theorem crossedInlIdeal_isRotaBaxterClosed (C : CrossedSystem lam P_g P2) :
    (crossedInlIdeal C).IsRotaBaxterClosed (crossedOp C) := by
  intro u hu; rw [mem_crossedInlIdeal_iff] at hu ⊢; simp [hu]

/-- `(crossedInlIdeal C).toLieSubalgebra` is Rota–Baxter closed under `crossedOp C`. -/
theorem crossedInlIdeal_toLieSubalgebra_isRotaBaxterClosed (C : CrossedSystem lam P_g P2) :
    LieSubalgebra.IsRotaBaxterClosed (crossedOp C) (crossedInlIdeal C).toLieSubalgebra :=
  (LieSubalgebra.isRotaBaxterClosed_iff _ _).mpr fun _ hu ↦
    crossedInlIdeal_isRotaBaxterClosed C ((LieIdeal.mem_toLieSubalgebra _ _ _ _).mp hu)

/-- Canonical Rota–Baxter Lie isomorphism `(g, P_g) ≃ (crossedInlIdeal C, crossedOp C)`. -/
def crossedInlIdealEquiv (C : CrossedSystem lam P_g P2) :
    LieAlgebra.RotaBaxterLieEquiv P_g
      (LieSubalgebra.rotaBaxterOp (crossedOp C) (crossedInlIdeal C).toLieSubalgebra
        (crossedInlIdeal_toLieSubalgebra_isRotaBaxterClosed C)) where
  toFun a := ⟨crossedInl C a, (LieIdeal.mem_toLieSubalgebra _ _ _ _).mpr
    ((mem_crossedInlIdeal_iff C _).2 (crossedInl_snd C a))⟩
  invFun w := w.1.fst
  left_inv _ := rfl
  right_inv w := Subtype.ext (UnifiedProduct.ext (crossedInl_fst C w.1.fst)
    ((crossedInl_snd C w.1.fst).trans ((mem_crossedInlIdeal_iff C w.1).1
      ((LieIdeal.mem_toLieSubalgebra _ _ _ _).mp w.2)).symm))
  map_add' a b := Subtype.ext (map_add (crossedInl C) a b)
  map_smul' c a := Subtype.ext (map_smul (crossedInl C) c a)
  map_lie' {a b} := Subtype.ext ((crossedInl C).map_lie a b)
  map_rb' a := Subtype.ext ((crossedInl C).map_rb a)

/-- Definitional unfolding of `crossedInlIdealEquiv`. -/
theorem crossedInlIdealEquiv_def (C : CrossedSystem lam P_g P2) : crossedInlIdealEquiv C =
    { toFun := fun a ↦ ⟨crossedInl C a, (LieIdeal.mem_toLieSubalgebra _ _ _ _).mpr
        ((mem_crossedInlIdeal_iff C _).2 (crossedInl_snd C a))⟩
      invFun := fun w ↦ w.1.fst
      left_inv := fun a ↦ by exact (crossedInlIdealEquiv C).symm_apply_apply a
      right_inv := fun w ↦ by exact (crossedInlIdealEquiv C).apply_symm_apply w
      map_add' := fun a b ↦ by exact map_add (crossedInlIdealEquiv C) a b
      map_smul' := fun c a ↦ by exact map_smul (crossedInlIdealEquiv C) c a
      map_lie' := fun {a b} ↦ by exact (crossedInlIdealEquiv C).map_lie a b
      map_rb' := fun a ↦ by exact (crossedInlIdealEquiv C).map_rb a } := by rfl

/-- Underlying `CrossedProduct C` element of `crossedInlIdealEquiv C a`. -/
@[simp, grind =] theorem crossedInlIdealEquiv_coe (C : CrossedSystem lam P_g P2) (a : g) :
    ((crossedInlIdealEquiv C a : (crossedInlIdeal C).toLieSubalgebra) : CrossedProduct C) =
      crossedInl C a := by rfl

/-- Inverse evaluation of `crossedInlIdealEquiv`. -/
@[simp, grind =] theorem crossedInlIdealEquiv_symm_apply (C : CrossedSystem lam P_g P2)
    (w : (crossedInlIdeal C).toLieSubalgebra) :
    (crossedInlIdealEquiv C).symm w = w.1.fst := by rfl

end CrossedProducts

/-! ### 3. Ideal Characterization and Non-Abelian Extensions -/

section NonAbelianExtensions

private noncomputable def crossedSystemOfSection {k : Type*} [CommRing k] {lam : k}
    {g V E : Type*} [LieRing g] [LieAlgebra k g] [LieRing V] [LieAlgebra k V]
    [LieRing E] [LieAlgebra k E] {P_g : g →ₗ[k] g} {P_V : V →ₗ[k] V} {P_E : E →ₗ[k] E}
    (hP_E : LieAlgebra.IsRotaBaxterLieOperator lam P_E)
    (i : LieAlgebra.RotaBaxterLieHom P_g P_E) (π : LieAlgebra.RotaBaxterLieHom P_E P_V)
    (hi : Function.Injective i)
    (hexact : LinearMap.range i.toLinearMap = LinearMap.ker π.toLinearMap)
    (s : V →ₗ[k] E) (hs : π.toLinearMap.comp s = LinearMap.id) :
    { C : CrossedSystem lam P_g P_V //
      ∃ φ : LieAlgebra.RotaBaxterLieEquiv (crossedOp C) P_E,
        (∀ a : g, φ (crossedInl C a) = i a) ∧ (∀ u : CrossedProduct C, π (φ u) = u.snd) } := by
  have hs_app : ∀ x : V, π (s x) = x := fun x ↦ LinearMap.congr_fun hs x
  have hπi : ∀ a : g, π (i a) = 0 := fun a ↦
    (LinearMap.mem_ker (f := π.toLinearMap)).mp (hexact ▸ LinearMap.mem_range_self i.toLinearMap a)
  let e_i := LinearEquiv.ofInjective i.toLinearMap hi
  have mem_i : ∀ z : E, π z = 0 → z ∈ LinearMap.range i.toLinearMap :=
    fun z hz ↦ hexact ▸ LinearMap.mem_ker.mpr hz
  let trir : V →ₗ[k] g →ₗ[k] g := LinearMap.mk₂' k k
    (fun x a ↦ e_i.symm ⟨⁅s x, i a⁆, mem_i _ (by rw [π.map_lie, hπi, lie_zero])⟩)
    (fun _ _ _ ↦ e_i.injective (Subtype.ext (by simp [add_lie])))
    (fun _ _ _ ↦ e_i.injective (Subtype.ext (by simp [smul_lie])))
    (fun _ _ _ ↦ e_i.injective (Subtype.ext (by simp [lie_add])))
    (fun _ _ _ ↦ e_i.injective (Subtype.ext (by simp [lie_smul])))
  let f : V →ₗ[k] V →ₗ[k] g := LinearMap.mk₂' k k
    (fun x y ↦ e_i.symm ⟨⁅s x, s y⁆ - s ⁅x, y⁆, mem_i _
      (by rw [map_sub, π.map_lie, hs_app, hs_app, hs_app, sub_self])⟩)
    (fun _ _ _ ↦ e_i.injective (Subtype.ext (by simp [add_lie]; abel)))
    (fun _ _ _ ↦ e_i.injective (Subtype.ext (by simp [smul_lie, smul_sub])))
    (fun _ _ _ ↦ e_i.injective (Subtype.ext (by simp [lie_add]; abel)))
    (fun _ _ _ ↦ e_i.injective (Subtype.ext (by simp [lie_smul, smul_sub])))
  let P1 : V →ₗ[k] g :=
    { toFun := fun x ↦ e_i.symm ⟨P_E (s x) - s (P_V x), mem_i _
        (by rw [map_sub, π.map_rb, hs_app, hs_app, sub_self])⟩
      map_add' := fun _ _ ↦ e_i.injective (Subtype.ext (by simp; abel))
      map_smul' := fun _ _ ↦ e_i.injective (Subtype.ext (by simp [smul_sub])) }
  have hi_trir (x : V) (a : g) : i (trir x a) = ⁅s x, i a⁆ :=
    congrArg Subtype.val (e_i.apply_symm_apply _)
  have hi_f (x y : V) : i (f x y) = ⁅s x, s y⁆ - s ⁅x, y⁆ :=
    congrArg Subtype.val (e_i.apply_symm_apply _)
  have hi_P1 (x : V) : i (P1 x) = P_E (s x) - s (P_V x) :=
    congrArg Subtype.val (e_i.apply_symm_apply _)
  let ret : E → g := fun z ↦ e_i.symm ⟨z - s (π z), mem_i _ (by rw [map_sub, hs_app, sub_self])⟩
  have hi_ret (z : E) : i (ret z) = z - s (π z) := congrArg Subtype.val (e_i.apply_symm_apply _)
  let Ω₀ := crossedExtendingMaps trir f P1 P_V
  let e_lin : (g × V) ≃ₗ[k] E :=
    { toFun := fun u ↦ i u.1 + s u.2, invFun := fun z ↦ (ret z, π z)
      left_inv := fun u ↦ Prod.ext
        (hi (by dsimp; rw [hi_ret, map_add, hπi, zero_add, hs_app, add_sub_cancel_right]))
        (by dsimp; rw [map_add, hπi, zero_add, hs_app])
      right_inv := fun z ↦ by dsimp; rw [hi_ret, sub_add_cancel]
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add] }
  have he_br (u v : g × V) : e_lin (unifiedCoreBracket Ω₀ u v) = ⁅e_lin u, e_lin v⁆ := by
    change i (unifiedCoreBracket Ω₀ u v).1 + s (unifiedCoreBracket Ω₀ u v).2 =
      ⁅i u.1 + s u.2, i v.1 + s v.2⁆
    simp only [unifiedCoreBracket_fst, unifiedCoreBracket_snd, Ω₀, crossedExtendingMaps_trir,
      crossedExtendingMaps_f, crossedExtendingMaps_bracketV, crossedExtendingMaps_tril,
      bracketLinearMap_apply, LinearMap.zero_apply, add_zero, sub_zero, map_add, map_sub,
      i.map_lie, hi_trir, hi_f, add_lie, lie_add]
    rw [← lie_skew (s v.2) (i u.1)]; abel
  have he_op (u : g × V) : e_lin (unifiedCoreOp P_g Ω₀ u) = P_E (e_lin u) := by
    change i (unifiedCoreOp P_g Ω₀ u).1 + s (unifiedCoreOp P_g Ω₀ u).2 = P_E (i u.1 + s u.2)
    simp only [unifiedCoreOp_fst, unifiedCoreOp_snd, Ω₀, crossedExtendingMaps_P1,
      crossedExtendingMaps_P2, map_add, i.map_rb, hi_P1]; abel
  have hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g := fun a b ↦ hi (by
    simp only [i.map_lie, i.map_rb, map_add, map_smul]
    exact (hP_E.map_lie_map (i a) (i b)).trans (by simp only [map_add, map_smul]))
  have hExt : IsExtendingStructure lam P_g Ω₀ :=
    (isUnifiedProduct_iff_isExtendingStructure hP_g Ω₀).1
      ⟨fun _ ↦ e_lin.injective (by rw [map_zero, he_br, lie_self]),
       fun _ _ _ ↦ e_lin.injective (by simp only [map_add, he_br]; exact leibniz_lie _ _ _),
       fun _ _ ↦ e_lin.injective (by
         rw [he_br, he_op, he_op, he_op]; simp only [map_add, map_smul, he_br, he_op]
         exact (hP_E.map_lie_map _ _).trans (by simp only [map_add, map_smul]))⟩
  let C : CrossedSystem lam P_g P_V :=
    ⟨trir, f, P1, (isExtendingStructure_crossedExtendingMaps_iff lam P_g P_V trir f P1).1 hExt⟩
  let φ : LieAlgebra.RotaBaxterLieEquiv (crossedOp C) P_E :=
    { toFun := fun u ↦ e_lin (u.fst, u.snd), invFun := fun z ↦ ⟨(e_lin.symm z).1, (e_lin.symm z).2⟩
      left_inv := fun u ↦ UnifiedProduct.ext (congrArg Prod.fst (e_lin.symm_apply_apply _))
        (congrArg Prod.snd (e_lin.symm_apply_apply _))
      right_inv := e_lin.apply_symm_apply
      map_add' := fun u v ↦ e_lin.map_add (u.fst, u.snd) (v.fst, v.snd)
      map_smul' := fun c u ↦ e_lin.map_smul c (u.fst, u.snd)
      map_lie' := fun {u v} ↦ he_br (u.fst, u.snd) (v.fst, v.snd)
      map_rb' := fun u ↦ he_op (u.fst, u.snd) }
  refine ⟨C, φ, fun a ↦ by change i a + s 0 = i a; simp, fun u ↦ ?_⟩
  change π (i u.fst + s u.snd) = u.snd; rw [map_add, hπi, zero_add, hs_app]

/-- Subspace-complement version of Corollary 3.2: over a field `k`, any
`(E, P_E)` containing a Rota–Baxter closed Lie ideal `K` is isomorphic to a crossed product
`K ⋊ V` over a complement subspace `V` of `K`, stabilizing `K` and co-stabilizing `V`. -/
theorem cor_crossed_complement {k : Type*} [Field k] {E : Type*}
    [LieRing E] [LieAlgebra k E] {lam : k} {P_E : E →ₗ[k] E}
    (hP_E : LieAlgebra.IsRotaBaxterLieOperator lam P_E)
    (K : LieIdeal k E) (hK : K.IsRotaBaxterClosed P_E) :
    let hK_sub : LieSubalgebra.IsRotaBaxterClosed P_E K.toLieSubalgebra :=
      (LieSubalgebra.isRotaBaxterClosed_iff P_E K.toLieSubalgebra).mpr fun _ hx ↦
        hK ((LieIdeal.mem_toLieSubalgebra k E K _).mp hx)
    ∃ (V : Submodule k E) (hKV : IsCompl K.toSubmodule V)
      (S_V : RotaBaxterLieOn k lam V)
      (C : CrossedSystem lam (K.toLieSubalgebra.rotaBaxterOp P_E hK_sub)
        (RotaBaxterLieOn.Space.op S_V))
      (φ : LieAlgebra.RotaBaxterLieEquiv (crossedOp C) P_E),
      Stabilizes (crossedInl C) K.toLieSubalgebra.incl φ ∧
      Costabilizes (crossedSnd C) (fun z ↦ (⟨complProj hKV z⟩ : S_V.Space)) φ := by
  intro hK_sub
  obtain ⟨V, hKV, Ω, φ, hstab, hcostab⟩ :=
    exists_extendingStructure_iso_of_lieSubalgebra hP_E K.toLieSubalgebra hK_sub
  have htril_eq : Ω.1.tril = 0 := LinearMap.ext fun x ↦ LinearMap.ext fun a ↦ by
    have h_snd : Ω.1.tril x a = sndLinearMap Ω ⁅(⟨0, x⟩ : UnifiedProduct Ω),
        inlRotaBaxterHom Ω a⁆ := by simp
    rw [h_snd, ← hcostab _, φ.map_lie, hstab a]
    exact complProj_apply_left hKV ⟨⁅φ ⟨0, x⟩, (a : E)⁆, (LieSubmodule.mem_toSubmodule K).mpr
      (K.lie_mem ((LieIdeal.mem_toLieSubalgebra k E K _).mp a.2))⟩
  let L_V : LieAlgebraOps k V :=
    { bracket := Ω.1.bracketV, lie_self := Ω.2.cond1.2
      leibniz_lie := fun x y z ↦ by
        have hskew : ∀ u v : V, Ω.1.bracketV u v = -Ω.1.bracketV v u := fun u v ↦
          eq_neg_of_add_eq_zero_left (by simpa [Ω.2.cond1.2] using Ω.2.cond1.2 (u + v))
        have h7 := Ω.2.cond7 x y z; simp only [htril_eq, LinearMap.zero_apply, add_zero] at h7
        rw [hskew z (Ω.1.bracketV x y), hskew z x, map_neg] at h7
        rw [← sub_eq_zero, ← h7]; abel }
  let S_V : RotaBaxterLieOn k lam V := ⟨L_V, Ω.1.P2, fun x y ↦ by
    have h11 := Ω.2.cond11 x y
    simp only [htril_eq, LinearMap.zero_apply, map_zero, add_zero, sub_zero] at h11
    change Ω.1.bracketV (Ω.1.P2 x) (Ω.1.P2 y) =
      Ω.1.P2 (Ω.1.bracketV (Ω.1.P2 x) y + Ω.1.bracketV x (Ω.1.P2 y) + lam • Ω.1.bracketV x y)
    simp only [map_add, map_smul]; rw [← sub_eq_zero, ← h11]; abel⟩
  let toV : S_V.Space →ₗ[k] V :=
    { toFun := RotaBaxterLieOn.Space.toCarrier, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let trir := Ω.1.trir.comp toV; let P1 := Ω.1.P1.comp toV
  let f : S_V.Space →ₗ[k] S_V.Space →ₗ[k] K.toLieSubalgebra :=
    { toFun := fun x ↦ (Ω.1.f x.toCarrier).comp toV
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [toV, map_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [toV, map_smul] }
  have hC : IsCrossedSystem lam (K.toLieSubalgebra.rotaBaxterOp P_E hK_sub)
      (RotaBaxterLieOn.Space.op S_V) trir f P1 := by
    rw [isCrossedSystem_iff, isCrossedSystemConditions_iff]
    refine ⟨RotaBaxterLieOn.Space.isRotaBaxterLieOperator S_V, fun x ↦ Ω.2.cond1.1 x.toCarrier,
      fun x a b ↦ by simpa [trir, toV, htril_eq] using Ω.2.cond3 x.toCarrier a b,
      fun x y a ↦ by simpa [trir, f, toV, htril_eq, L_V] using Ω.2.cond5 x.toCarrier y.toCarrier a,
      fun x y z ↦ by
        simpa [trir, f, toV, L_V] using Ω.2.cond6 x.toCarrier y.toCarrier z.toCarrier,
      fun a y ↦ by simpa [trir, P1, toV, htril_eq, S_V] using Ω.2.cond8 a y.toCarrier,
      fun x y ↦ by
        simpa [trir, f, P1, toV, htril_eq, L_V, S_V] using Ω.2.cond10 x.toCarrier y.toCarrier⟩
  let C : CrossedSystem lam (K.toLieSubalgebra.rotaBaxterOp P_E hK_sub)
      (RotaBaxterLieOn.Space.op S_V) := ⟨trir, f, P1, hC⟩
  let ψ : LieAlgebra.RotaBaxterLieEquiv (crossedOp C) (unifiedOp Ω) :=
    { toFun := fun u ↦ ⟨u.fst, u.snd.toCarrier⟩, invFun := fun u ↦ ⟨u.fst, ⟨u.snd⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {u v} ↦ UnifiedProduct.ext (by simp [CrossedSystem.toExtendingStructure_val,
        crossedExtendingMaps_trir, crossedExtendingMaps_f]; rfl) (by simp [htril_eq, S_V, L_V])
      map_rb' := fun _ ↦ UnifiedProduct.ext
        (by simp only [unifiedOp_fst, crossedOp_fst]; rfl) (by simp [S_V]) }
  refine ⟨V, hKV, S_V, C, ψ.trans φ, fun a ↦ hstab a, fun u ↦ ?_⟩
  change (⟨complProj hKV (φ (ψ u))⟩ : S_V.Space) = crossedSnd C u; rw [hcostab (ψ u)]; rfl

/-- Canonical quotient version of Corollary 3.2: over a field `k`, any `(E, P_E)`
containing a Rota–Baxter closed Lie ideal `K` is isomorphic to a crossed product `K ⋊ (E ⧸ K)`,
stabilizing `K` and co-stabilizing `K.mkQ`. -/
theorem cor_crossed_quotient {k : Type*} [Field k] {E : Type*}
    [LieRing E] [LieAlgebra k E] {lam : k} {P_E : E →ₗ[k] E}
    (hP_E : LieAlgebra.IsRotaBaxterLieOperator lam P_E)
    (K : LieIdeal k E) (hK : K.IsRotaBaxterClosed P_E) :
    let hK_sub : LieSubalgebra.IsRotaBaxterClosed P_E K.toLieSubalgebra :=
      (LieSubalgebra.isRotaBaxterClosed_iff P_E K.toLieSubalgebra).mpr fun _ hx ↦
        hK ((LieIdeal.mem_toLieSubalgebra k E K _).mp hx)
    ∃ (C : CrossedSystem lam (K.toLieSubalgebra.rotaBaxterOp P_E hK_sub)
        (K.quotientRotaBaxterOp P_E hK))
      (φ : LieAlgebra.RotaBaxterLieEquiv (crossedOp C) P_E),
      Stabilizes (crossedInl C) K.toLieSubalgebra.incl φ ∧ Costabilizes (crossedSnd C) K.mkQ φ := by
  intro hK_sub
  let i := K.toLieSubalgebra.rotaBaxterIncl P_E hK_sub
  let π := K.mkQRotaBaxterHom P_E hK
  have hexact : LinearMap.range i.toLinearMap = LinearMap.ker π.toLinearMap := by
    change LinearMap.range K.toSubmodule.subtype = LinearMap.ker K.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective π.toLinearMap
    (LinearMap.range_eq_top.mpr (by change Function.Surjective K.mkQ; exact K.surjective_mkQ))
  obtain ⟨C, φ, h⟩ := crossedSystemOfSection hP_E i π Subtype.val_injective hexact s hs
  exact ⟨C, φ, h⟩

/-- A *non-abelian extension* of `(G, P_G)` by `(H, P_H)` of weight `lam` is a Rota–Baxter Lie
algebra `(E, P_E)` equipped with a short exact sequence `0 → H → E → G → 0` of morphisms. -/
@[ext] structure NonAbelianRBExtension {k : Type*} [CommRing k] (lam : k)
    {H G E : Type*} [LieRing H] [LieAlgebra k H] [LieRing G] [LieAlgebra k G]
    [LieRing E] [LieAlgebra k E] (P_H : H →ₗ[k] H) (P_G : G →ₗ[k] G) (P_E : E →ₗ[k] E) where
  /-- Injective Rota–Baxter Lie morphism `H → E`. -/
  i : LieAlgebra.RotaBaxterLieHom P_H P_E
  /-- Surjective Rota–Baxter Lie morphism `E → G`. -/
  π : LieAlgebra.RotaBaxterLieHom P_E P_G
  /-- Injectivity of `i`. -/
  inj : Function.Injective i
  /-- Surjectivity of `π`. -/
  surj : Function.Surjective π
  /-- Exactness at `E`: the range of `i` equals the kernel of `π`. -/
  exact : LinearMap.range i.toLinearMap = LinearMap.ker π.toLinearMap
  /-- Weight-`lam` Rota–Baxter Lie condition on `P_H`. -/
  isRB_H : LieAlgebra.IsRotaBaxterLieOperator lam P_H
  /-- Weight-`lam` Rota–Baxter Lie condition on `P_G`. -/
  isRB_G : LieAlgebra.IsRotaBaxterLieOperator lam P_G
  /-- Weight-`lam` Rota–Baxter Lie condition on `P_E`. -/
  isRB_E : LieAlgebra.IsRotaBaxterLieOperator lam P_E

section CrossedProductExtension

variable {k : Type*} [CommRing k] {lam : k} {g V : Type*}
  [LieRing g] [LieAlgebra k g] [LieRing V] [LieAlgebra k V]
  {P_g : g →ₗ[k] g} (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
  {P2 : V →ₗ[k] V} (C : CrossedSystem lam P_g P2)

/-- Every crossed product `CrossedProduct C` fits into a canonical non-abelian extension
`0 → g → CrossedProduct C → V → 0` of weighted Rota–Baxter Lie algebras. -/
def crossedProductNonAbelianExtension : NonAbelianRBExtension lam P_g P2 (crossedOp C) where
  i := crossedInl C; π := crossedSnd C
  inj := crossedInl_injective C; surj := crossedSnd_surjective C
  exact := range_crossedInl_eq_ker_crossedSnd C
  isRB_H := hP_g; isRB_G := ((isCrossedSystem_iff lam P_g P2 C.trir C.f C.P1).mp C.isCrossed).1
  isRB_E := isRotaBaxterLieOperator_crossedOp hP_g C

/-- Definitional unfolding of `crossedProductNonAbelianExtension`. -/
theorem crossedProductNonAbelianExtension_def : crossedProductNonAbelianExtension hP_g C =
    { i := crossedInl C, π := crossedSnd C, inj := crossedInl_injective C
      surj := crossedSnd_surjective C, exact := range_crossedInl_eq_ker_crossedSnd C
      isRB_H := hP_g, isRB_G := ((isCrossedSystem_iff lam P_g P2 C.trir C.f C.P1).mp C.isCrossed).1
      isRB_E := isRotaBaxterLieOperator_crossedOp hP_g C } := by rfl

/-- Inclusion morphism of `crossedProductNonAbelianExtension`. -/
@[simp, grind =] theorem crossedProductNonAbelianExtension_i :
    (crossedProductNonAbelianExtension hP_g C).i = crossedInl C := by rfl
/-- Quotient morphism of `crossedProductNonAbelianExtension`. -/
@[simp, grind =] theorem crossedProductNonAbelianExtension_π :
    (crossedProductNonAbelianExtension hP_g C).π = crossedSnd C := by rfl

end CrossedProductExtension

/-- Equivalence of non-abelian extensions and crossed products: over a field `k`, any non-abelian
extension `0 → g --i--> E --π--> V → 0` is isomorphic to a crossed product `CrossedProduct C`
commuting with both `i` and `π`. -/
theorem exists_crossedSystem_equiv_of_nonAbelianExtension {k : Type*} [Field k] {lam : k}
    {g V E : Type*} [LieRing g] [LieAlgebra k g] [LieRing V] [LieAlgebra k V]
    [LieRing E] [LieAlgebra k E] {P_g : g →ₗ[k] g} {P_V : V →ₗ[k] V} {P_E : E →ₗ[k] E}
    (ext : NonAbelianRBExtension lam P_g P_V P_E) :
    ∃ (C : CrossedSystem lam P_g P_V)
      (φ : LieAlgebra.RotaBaxterLieEquiv (crossedOp C) P_E),
      (∀ a : g, φ (crossedInl C a) = ext.i a) ∧ (∀ u : CrossedProduct C, ext.π (φ u) = u.snd) := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective ext.π.toLinearMap
    (LinearMap.range_eq_top.mpr ext.surj)
  obtain ⟨C, φ, h⟩ := crossedSystemOfSection ext.isRB_E ext.i ext.π ext.inj ext.exact s hs
  exact ⟨C, φ, h⟩

end NonAbelianExtensions

/-! ### 4. Non-Abelian Cocycle and Realization Witnesses -/

section Examples

section HeisenbergExample

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The center `R ∙ heisenbergZ R` of the three-dimensional Heisenberg Lie algebra. -/
def heisenbergCenterIdeal (R : Type*) [CommRing R] : LieIdeal R (TauCeti.heisenberg R) :=
  LieAlgebra.center R (TauCeti.heisenberg R)

/-- Definitional unfolding of `heisenbergCenterIdeal`. -/
theorem heisenbergCenterIdeal_def (R : Type*) [CommRing R] :
    heisenbergCenterIdeal R = LieAlgebra.center R (TauCeti.heisenberg R) := by rfl

/-- Membership characterization for `heisenbergCenterIdeal`. -/
@[simp, grind =] theorem mem_heisenbergCenterIdeal_iff {R : Type*} [CommRing R]
    (A : TauCeti.heisenberg R) : A ∈ heisenbergCenterIdeal R ↔ A ∈ (R ∙ TauCeti.heisenbergZ R) := by
  rw [heisenbergCenterIdeal_def, ← LieSubmodule.mem_toSubmodule,
    TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]

/-- The central generator `TauCeti.heisenbergZ R` lies in `heisenbergCenterIdeal R`. -/
theorem heisenbergZ_mem_heisenbergCenterIdeal (R : Type*) [CommRing R] :
    TauCeti.heisenbergZ R ∈ heisenbergCenterIdeal R := by
  rw [mem_heisenbergCenterIdeal_iff]; exact Submodule.subset_span rfl

/-- `heisenbergCenterIdeal R` is Rota–Baxter closed under the zero operator `0`. -/
theorem heisenbergCenter_isRotaBaxterClosed_zero (R : Type*) [CommRing R] :
    (heisenbergCenterIdeal R).IsRotaBaxterClosed
      (0 : TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R) := fun _ _ ↦ zero_mem _

/-- Symplectic 2-cocycle `(x, y) ↦ (x 0 * y 1 - x 1 * y 0) • z` on `Fin 2 → ℚ` taking values in
`heisenbergCenterIdeal ℚ`. -/
def heisenbergCocycle :
    (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (heisenbergCenterIdeal ℚ).toLieSubalgebra :=
  LinearMap.mk₂' ℚ ℚ
    (fun x y : Fin 2 → ℚ ↦ (x 0 * y 1 - x 1 * y 0) • ⟨TauCeti.heisenbergZ ℚ,
      (LieIdeal.mem_toLieSubalgebra ℚ _ _ _).mpr (heisenbergZ_mem_heisenbergCenterIdeal ℚ)⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp [← add_smul]; congr 1; ring))
    (fun _ _ _ ↦ Subtype.ext (by simp [smul_smul]; congr 1; ring))
    (fun _ _ _ ↦ Subtype.ext (by simp [← add_smul]; congr 1; ring))
    (fun _ _ _ ↦ Subtype.ext (by simp [smul_smul]; congr 1; ring))

/-- Definitional unfolding of `heisenbergCocycle`. -/
theorem heisenbergCocycle_def : heisenbergCocycle = LinearMap.mk₂' ℚ ℚ
    (fun x y : Fin 2 → ℚ ↦ (x 0 * y 1 - x 1 * y 0) • ⟨TauCeti.heisenbergZ ℚ,
      (LieIdeal.mem_toLieSubalgebra ℚ _ _ _).mpr (heisenbergZ_mem_heisenbergCenterIdeal ℚ)⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp [← add_smul]; congr 1; ring))
    (fun _ _ _ ↦ Subtype.ext (by simp [smul_smul]; congr 1; ring))
    (fun _ _ _ ↦ Subtype.ext (by simp [← add_smul]; congr 1; ring))
    (fun _ _ _ ↦ Subtype.ext (by simp [smul_smul]; congr 1; ring)) := by rfl

/-- Pointwise evaluation of `heisenbergCocycle`. -/
@[simp, grind =] theorem heisenbergCocycle_apply (x y : Fin 2 → ℚ) :
    (heisenbergCocycle x y : TauCeti.heisenberg ℚ) =
      (x 0 * y 1 - x 1 * y 0) • TauCeti.heisenbergZ ℚ := by rfl

/-- The symplectic 2-cocycle `heisenbergCocycle` forms a weight-`0` crossed system. -/
theorem isCrossedSystem_heisenbergCocycle :
    IsCrossedSystem (0 : ℚ) (0 : (heisenbergCenterIdeal ℚ).toLieSubalgebra →ₗ[ℚ]
      (heisenbergCenterIdeal ℚ).toLieSubalgebra)
      (0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) 0 heisenbergCocycle 0 := by
  rw [isCrossedSystem_iff, isCrossedSystemConditions_iff]
  refine ⟨LieAlgebra.isRotaBaxterLieOperator_zero 0, fun x ↦ Subtype.ext ?_, by simp,
    fun x y a ↦ ?_, fun x y z ↦ ?_, by simp, by simp⟩
  · rw [heisenbergCocycle_apply, mul_comm (x 0) (x 1), sub_self, zero_smul]; rfl
  · simp only [LinearMap.zero_apply, sub_zero, zero_add]; symm; apply Subtype.ext
    change ⁅(a : TauCeti.heisenberg ℚ), (heisenbergCocycle x y : TauCeti.heisenberg ℚ)⁆ = 0; simp
  · have hbr : ∀ u v : Fin 2 → ℚ, ⁅u, v⁆ = 0 := fun u v ↦ by
      rw [LieRing.of_associative_ring_bracket, mul_comm u v, sub_self]
    apply Subtype.ext; simp [hbr]

/-- Explicit crossed system realizing `(TauCeti.heisenberg ℚ, 0)` as a crossed product of
`heisenbergCenterIdeal ℚ` by `Fin 2 → ℚ` via `heisenbergCocycle`. -/
def heisenbergCrossedSystem : CrossedSystem (0 : ℚ)
    (0 : (heisenbergCenterIdeal ℚ).toLieSubalgebra →ₗ[ℚ]
      (heisenbergCenterIdeal ℚ).toLieSubalgebra) (0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) :=
  ⟨0, heisenbergCocycle, 0, isCrossedSystem_heisenbergCocycle⟩

/-- Definitional unfolding of `heisenbergCrossedSystem`. -/
theorem heisenbergCrossedSystem_def : heisenbergCrossedSystem =
    ⟨0, heisenbergCocycle, 0, isCrossedSystem_heisenbergCocycle⟩ := by rfl

/-- `trir` component of `heisenbergCrossedSystem`. -/
@[simp, grind =] theorem heisenbergCrossedSystem_trir : heisenbergCrossedSystem.trir = 0 := by rfl
/-- `f` component of `heisenbergCrossedSystem`. -/
@[simp, grind =] theorem heisenbergCrossedSystem_f :
    heisenbergCrossedSystem.f = heisenbergCocycle := by rfl
/-- `P1` component of `heisenbergCrossedSystem`. -/
@[simp, grind =] theorem heisenbergCrossedSystem_P1 : heisenbergCrossedSystem.P1 = 0 := by rfl

/-- Explicit Rota–Baxter Lie algebra isomorphism between `CrossedProduct heisenbergCrossedSystem`
and `(TauCeti.heisenberg ℚ, 0)`. -/
def heisenbergCrossedProductEquiv :
    LieAlgebra.RotaBaxterLieEquiv (crossedOp heisenbergCrossedSystem)
      (0 : TauCeti.heisenberg ℚ →ₗ[ℚ] TauCeti.heisenberg ℚ) where
  toFun u := (u.fst : TauCeti.heisenberg ℚ) +
    u.snd 0 • TauCeti.heisenbergX ℚ + u.snd 1 • TauCeti.heisenbergY ℚ
  invFun A :=
    ⟨⟨(A : Matrix (Fin 3) (Fin 3) ℚ) 0 2 • TauCeti.heisenbergZ ℚ,
        (LieIdeal.mem_toLieSubalgebra ℚ _ _ _).mpr ((mem_heisenbergCenterIdeal_iff _).2
          (Submodule.mem_span_singleton.2 ⟨_, rfl⟩))⟩,
      ![(A : Matrix (Fin 3) (Fin 3) ℚ) 0 1, (A : Matrix (Fin 3) (Fin 3) ℚ) 1 2]⟩
  left_inv u := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      ((mem_heisenbergCenterIdeal_iff _).1 ((LieIdeal.mem_toLieSubalgebra ℚ _ _ _).mp u.fst.2))
    refine UnifiedProduct.ext (Subtype.ext ?_) (funext fun i ↦ ?_)
    · dsimp only; rw [← hc]; simp [Matrix.add_apply]
    · fin_cases i <;> dsimp only <;> rw [← hc] <;> simp [Matrix.add_apply]
  right_inv A := by
    change ((A : Matrix (Fin 3) (Fin 3) ℚ) 0 2 • TauCeti.heisenbergZ ℚ +
        (A : Matrix (Fin 3) (Fin 3) ℚ) 0 1 • TauCeti.heisenbergX ℚ +
        (A : Matrix (Fin 3) (Fin 3) ℚ) 1 2 • TauCeti.heisenbergY ℚ) = A
    conv_rhs => rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
    rw [add_assoc, add_comm (_ • TauCeti.heisenbergZ ℚ)]
  map_add' u v := by
    simp only [UnifiedProduct.fst_add, UnifiedProduct.snd_add, AddMemClass.coe_add,
      Pi.add_apply, add_smul]; abel
  map_smul' c u := by
    simp only [UnifiedProduct.fst_smul, UnifiedProduct.snd_smul, SetLike.val_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
  map_lie' {u v} := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      ((mem_heisenbergCenterIdeal_iff _).1 ((LieIdeal.mem_toLieSubalgebra ℚ _ _ _).mp u.fst.2))
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
      ((mem_heisenbergCenterIdeal_iff _).1 ((LieIdeal.mem_toLieSubalgebra ℚ _ _ _).mp v.fst.2))
    have hbr : ⁅u.snd, v.snd⁆ = 0 := by
      rw [LieRing.of_associative_ring_bracket, mul_comm u.snd v.snd, sub_self]
    have hlie : (⁅u.fst, v.fst⁆ : (heisenbergCenterIdeal ℚ).toLieSubalgebra).1 = 0 := by
      change ⁅(u.fst : TauCeti.heisenberg ℚ), (v.fst : TauCeti.heisenberg ℚ)⁆ = 0
      rw [← ha, ← hb]; simp
    simp only [UnifiedProduct.fst_bracket, UnifiedProduct.snd_bracket,
      CrossedSystem.toExtendingStructure_val, crossedExtendingMaps_trir, crossedExtendingMaps_f,
      crossedExtendingMaps_bracketV, crossedExtendingMaps_tril, bracketLinearMap_apply,
      heisenbergCrossedSystem_trir, LinearMap.zero_apply, add_zero, sub_zero, AddMemClass.coe_add,
      heisenbergCrossedSystem_f, heisenbergCocycle_apply, hlie, zero_add, hbr, Pi.zero_apply,
      zero_smul]
    rw [← ha, ← hb]
    simp only [add_lie, lie_add, smul_lie, lie_smul, TauCeti.heisenbergZ_lie,
      TauCeti.lie_heisenbergZ, smul_zero, zero_add, add_zero, lie_self,
      TauCeti.lie_heisenbergX_heisenbergY, TauCeti.lie_heisenbergY_heisenbergX, smul_neg,
      smul_smul, ← neg_smul, ← add_smul]
    congr 1; ring
  map_rb' _ := by simp

/-- Pointwise evaluation of `heisenbergCrossedProductEquiv`. -/
@[simp, grind =]
theorem heisenbergCrossedProductEquiv_apply (u : CrossedProduct heisenbergCrossedSystem) :
    heisenbergCrossedProductEquiv u = (u.fst : TauCeti.heisenberg ℚ) +
      u.snd 0 • TauCeti.heisenbergX ℚ + u.snd 1 • TauCeti.heisenbergY ℚ := by rfl

/-- Pointwise evaluation of `heisenbergCrossedProductEquiv.symm`. -/
@[simp, grind =]
theorem heisenbergCrossedProductEquiv_symm_apply (A : TauCeti.heisenberg ℚ) :
    heisenbergCrossedProductEquiv.symm A =
      ⟨⟨(A : Matrix (Fin 3) (Fin 3) ℚ) 0 2 • TauCeti.heisenbergZ ℚ,
          (LieIdeal.mem_toLieSubalgebra ℚ _ _ _).mpr ((mem_heisenbergCenterIdeal_iff _).2
            (Submodule.mem_span_singleton.2 ⟨_, rfl⟩))⟩,
        ![(A : Matrix (Fin 3) (Fin 3) ℚ) 0 1, (A : Matrix (Fin 3) (Fin 3) ℚ) 1 2]⟩ := by rfl

/-- Definitional unfolding of `heisenbergCrossedProductEquiv`. -/
theorem heisenbergCrossedProductEquiv_def : heisenbergCrossedProductEquiv =
    { toFun := fun u ↦ (u.fst : TauCeti.heisenberg ℚ) +
        u.snd 0 • TauCeti.heisenbergX ℚ + u.snd 1 • TauCeti.heisenbergY ℚ
      invFun := fun A ↦
        ⟨⟨(A : Matrix (Fin 3) (Fin 3) ℚ) 0 2 • TauCeti.heisenbergZ ℚ,
            (LieIdeal.mem_toLieSubalgebra ℚ _ _ _).mpr ((mem_heisenbergCenterIdeal_iff _).2
              (Submodule.mem_span_singleton.2 ⟨_, rfl⟩))⟩,
          ![(A : Matrix (Fin 3) (Fin 3) ℚ) 0 1, (A : Matrix (Fin 3) (Fin 3) ℚ) 1 2]⟩
      left_inv := fun u ↦ by exact heisenbergCrossedProductEquiv.symm_apply_apply u
      right_inv := fun A ↦ by exact heisenbergCrossedProductEquiv.apply_symm_apply A
      map_add' := fun u v ↦ by exact map_add heisenbergCrossedProductEquiv u v
      map_smul' := fun c u ↦ by exact map_smul heisenbergCrossedProductEquiv c u
      map_lie' := fun {u v} ↦ by exact heisenbergCrossedProductEquiv.map_lie u v
      map_rb' := fun u ↦ by exact heisenbergCrossedProductEquiv.map_rb u } := by rfl

/-- `CrossedProduct heisenbergCrossedSystem` is non-abelian. -/
theorem heisenbergCrossedProduct_nonabelian :
    ¬ IsLieAbelian (CrossedProduct heisenbergCrossedSystem) := fun hab ↦
  TauCeti.not_isLieAbelian_heisenberg (R := ℚ) ((lie_abelian_iff_equiv_lie_abelian
    (heisenbergCrossedProductEquiv : CrossedProduct heisenbergCrossedSystem ≃ₗ⁅ℚ⁆
      TauCeti.heisenberg ℚ)).1 hab)

end HeisenbergExample

section AffineLineExample

open TauCeti.LieAlgebra

/-- `AffineLine.translationIdeal ℚ` is Rota–Baxter closed under `AffineLine.projOp ℚ`. -/
theorem affineLineTranslationIdeal_isRotaBaxterClosed :
    (AffineLine.translationIdeal ℚ).IsRotaBaxterClosed (AffineLine.projOp ℚ) := by
  intro u hu; rw [AffineLine.mem_translationIdeal] at hu ⊢; simp [hu]

/-- Quotient-induced left action on `affineLineTranslationSubalgebra` by dilation coordinate. -/
noncomputable def affineLineQuotAction :
    (AffineLine ℚ ⧸ AffineLine.translationIdeal ℚ) →ₗ[ℚ]
      affineLineTranslationSubalgebra →ₗ[ℚ] affineLineTranslationSubalgebra :=
  (AffineLine.translationIdeal ℚ).toSubmodule.liftQ
    (LinearMap.mk₂' ℚ ℚ (fun (u : AffineLine ℚ) (a : affineLineTranslationSubalgebra) ↦ u.1 • a)
      (fun _ _ _ ↦ add_smul _ _ _) (fun _ _ _ ↦ mul_smul _ _ _)
      (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _))
    (fun u hu ↦ LinearMap.mem_ker.mpr (LinearMap.ext fun _ ↦ by
      simp [(AffineLine.mem_translationIdeal (u := u)).mp hu]))

/-- Definitional unfolding of `affineLineQuotAction`. -/
theorem affineLineQuotAction_def :
    affineLineQuotAction = (AffineLine.translationIdeal ℚ).toSubmodule.liftQ
      (LinearMap.mk₂' ℚ ℚ (fun (u : AffineLine ℚ) (a : affineLineTranslationSubalgebra) ↦ u.1 • a)
        (fun _ _ _ ↦ add_smul _ _ _) (fun _ _ _ ↦ mul_smul _ _ _)
        (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _))
      (fun u hu ↦ LinearMap.mem_ker.mpr (LinearMap.ext fun _ ↦ by
        simp [(AffineLine.mem_translationIdeal (u := u)).mp hu])) := by rfl

/-- Evaluation of `affineLineQuotAction` on quotient classes. -/
@[simp, grind =] theorem affineLineQuotAction_mk (u : AffineLine ℚ)
    (a : affineLineTranslationSubalgebra) :
    affineLineQuotAction (LieSubmodule.Quotient.mk u) a = u.1 • a := by rfl

/-- The quotient dilation action `affineLineQuotAction` forms a weight-`(-1)` crossed system. -/
theorem isCrossedSystem_affineLineQuotAction :
    IsCrossedSystem (-1 : ℚ)
      (0 : affineLineTranslationSubalgebra →ₗ[ℚ] affineLineTranslationSubalgebra)
      (LinearMap.id : (AffineLine ℚ ⧸ AffineLine.translationIdeal ℚ) →ₗ[ℚ]
        (AffineLine ℚ ⧸ AffineLine.translationIdeal ℚ)) affineLineQuotAction 0 0 := by
  have hq_abel : ∀ x y : AffineLine ℚ ⧸ AffineLine.translationIdeal ℚ, ⁅x, y⁆ = 0 := by
    intro x y; induction x using Submodule.Quotient.induction_on with | _ u
    induction y using Submodule.Quotient.induction_on with | _ v
    rw [← LieSubmodule.Quotient.mk_bracket, LieSubmodule.Quotient.mk_eq_zero',
      AffineLine.mem_translationIdeal, AffineLine.fst_lie]
  rw [isCrossedSystem_iff, isCrossedSystemConditions_iff]
  refine ⟨fun x y ↦ by simp [hq_abel], fun _ ↦ rfl, ?_, ?_, fun _ _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp [hq_abel]⟩
  · intro x a b
    have h_triv : ∀ c d : affineLineTranslationSubalgebra, ⁅c, d⁆ = 0 := fun c d ↦
      Subtype.ext (AffineLine.ext (by simp) (by
        simp [AffineLine.snd_lie, (AffineLine.mem_translationIdeal).mp c.2,
          (AffineLine.mem_translationIdeal).mp d.2]))
    rw [h_triv a b, h_triv _ b, h_triv a _, map_zero, add_zero]
  · intro x y a; induction x using Submodule.Quotient.induction_on with | _ u
    induction y using Submodule.Quotient.induction_on with | _ v
    simp only [hq_abel, map_zero, LinearMap.zero_apply, affineLineQuotAction_mk,
      smul_smul, lie_zero, add_zero]; rw [mul_comm u.1 v.1, sub_self]

/-- Explicit weight-`(-1)` crossed system realizing `(AffineLine ℚ, AffineLine.projOp ℚ)` with
`P_g = 0`, `P_2 = id`, `f = 0`, `P_1 = 0`, and nonzero `trir`. -/
noncomputable def affineLineCrossedSystem :
    CrossedSystem (-1 : ℚ)
      (0 : affineLineTranslationSubalgebra →ₗ[ℚ] affineLineTranslationSubalgebra)
      (LinearMap.id : (AffineLine ℚ ⧸ AffineLine.translationIdeal ℚ) →ₗ[ℚ]
        (AffineLine ℚ ⧸ AffineLine.translationIdeal ℚ)) :=
  ⟨affineLineQuotAction, 0, 0, isCrossedSystem_affineLineQuotAction⟩

/-- Definitional unfolding of `affineLineCrossedSystem`. -/
theorem affineLineCrossedSystem_def : affineLineCrossedSystem =
    ⟨affineLineQuotAction, 0, 0, isCrossedSystem_affineLineQuotAction⟩ := by rfl

/-- `trir` component of `affineLineCrossedSystem`. -/
@[simp, grind =] theorem affineLineCrossedSystem_trir :
    affineLineCrossedSystem.trir = affineLineQuotAction := by rfl
/-- `f` component of `affineLineCrossedSystem`. -/
@[simp, grind =] theorem affineLineCrossedSystem_f : affineLineCrossedSystem.f = 0 := by rfl
/-- `P1` component of `affineLineCrossedSystem`. -/
@[simp, grind =] theorem affineLineCrossedSystem_P1 : affineLineCrossedSystem.P1 = 0 := by rfl

/-- Section `(AffineLine ℚ ⧸ translationIdeal ℚ) →ₗ[ℚ] AffineLine ℚ` lifting `projOp ℚ`. -/
noncomputable def affineLineLiftProj :
    (AffineLine ℚ ⧸ AffineLine.translationIdeal ℚ) →ₗ[ℚ] AffineLine ℚ :=
  (AffineLine.translationIdeal ℚ).toSubmodule.liftQ (AffineLine.projOp ℚ)
    (fun x hx ↦ LinearMap.mem_ker.mpr (AffineLine.ext
      (by simp [(AffineLine.mem_translationIdeal (u := x)).mp hx]) (by simp)))

/-- Definitional unfolding of `affineLineLiftProj`. -/
theorem affineLineLiftProj_def : affineLineLiftProj =
    (AffineLine.translationIdeal ℚ).toSubmodule.liftQ (AffineLine.projOp ℚ)
      (fun x hx ↦ LinearMap.mem_ker.mpr (AffineLine.ext
        (by simp [(AffineLine.mem_translationIdeal (u := x)).mp hx]) (by simp))) := by rfl

/-- Evaluation of `affineLineLiftProj` on quotient classes. -/
@[simp, grind =] theorem affineLineLiftProj_mk (x : AffineLine ℚ) :
    affineLineLiftProj (LieSubmodule.Quotient.mk x) = AffineLine.projOp ℚ x := by rfl

/-- Explicit Rota–Baxter Lie algebra isomorphism between `CrossedProduct affineLineCrossedSystem`
and `(AffineLine ℚ, AffineLine.projOp ℚ)`. -/
noncomputable def affineLineCrossedProductEquiv :
    LieAlgebra.RotaBaxterLieEquiv (crossedOp affineLineCrossedSystem) (AffineLine.projOp ℚ) where
  toFun u := (u.fst : AffineLine ℚ) + affineLineLiftProj u.snd
  invFun z :=
    ⟨⟨(0, z.2), (LieIdeal.mem_toLieSubalgebra ℚ _ _ _).mpr
      ((AffineLine.mem_translationIdeal).2 rfl)⟩, LieSubmodule.Quotient.mk z⟩
  left_inv u := by
    rcases u with ⟨a, q⟩
    have ha : (a : AffineLine ℚ).1 = 0 := (AffineLine.mem_translationIdeal).mp a.2
    induction q using Submodule.Quotient.induction_on with | _ x
    dsimp only; rw [affineLineLiftProj_mk]
    refine UnifiedProduct.ext (Subtype.ext (AffineLine.ext ha.symm (by simp)))
      ((Submodule.Quotient.eq _).mpr ?_)
    rw [LieSubmodule.mem_toSubmodule, AffineLine.mem_translationIdeal]; simp [ha]
  right_inv z := by
    change ((0, z.2) : AffineLine ℚ) + AffineLine.projOp ℚ z = z
    exact AffineLine.ext (by simp) (by simp)
  map_add' u v := by
    simp only [UnifiedProduct.fst_add, UnifiedProduct.snd_add, AddMemClass.coe_add, map_add]; abel
  map_smul' c u := by
    simp only [UnifiedProduct.fst_smul, UnifiedProduct.snd_smul, SetLike.val_smul, map_smul,
      RingHom.id_apply, smul_add]
  map_lie' {u v} := by
    rcases u with ⟨a, q₁⟩; rcases v with ⟨b, q₂⟩
    induction q₁ using Submodule.Quotient.induction_on with | _ x
    induction q₂ using Submodule.Quotient.induction_on with | _ y
    have hbr : ⁅(LieSubmodule.Quotient.mk (N := AffineLine.translationIdeal ℚ) x),
        (LieSubmodule.Quotient.mk (N := AffineLine.translationIdeal ℚ) y)⁆ = 0 := by
      rw [← LieSubmodule.Quotient.mk_bracket, LieSubmodule.Quotient.mk_eq_zero',
        AffineLine.mem_translationIdeal, AffineLine.fst_lie]
    simp only [UnifiedProduct.fst_bracket, UnifiedProduct.snd_bracket,
      CrossedSystem.toExtendingStructure_val, crossedExtendingMaps_trir, crossedExtendingMaps_f,
      crossedExtendingMaps_bracketV, crossedExtendingMaps_tril, bracketLinearMap_apply,
      affineLineCrossedSystem_f, LinearMap.zero_apply, add_zero, hbr, affineLineCrossedSystem_trir,
      sub_eq_add_neg, AddMemClass.coe_add, NegMemClass.coe_neg, LieSubalgebra.coe_bracket]
    rw [affineLineQuotAction_mk, affineLineQuotAction_mk, affineLineLiftProj_mk,
      affineLineLiftProj_mk]
    apply AffineLine.ext <;> simp [AffineLine.fst_lie, AffineLine.snd_lie,
      (AffineLine.mem_translationIdeal).mp a.2, (AffineLine.mem_translationIdeal).mp b.2]; ring
  map_rb' u := by
    rcases u with ⟨a, q⟩
    induction q using Submodule.Quotient.induction_on with | _ x
    simp only [crossedOp_fst, crossedOp_snd, LinearMap.zero_apply, affineLineCrossedSystem_P1,
      add_zero, LinearMap.id_apply]
    change (0 : AffineLine ℚ) + affineLineLiftProj (LieSubmodule.Quotient.mk x) =
      AffineLine.projOp ℚ ((a : AffineLine ℚ) + affineLineLiftProj (LieSubmodule.Quotient.mk x))
    rw [affineLineLiftProj_mk]
    apply AffineLine.ext <;> simp [(AffineLine.mem_translationIdeal).mp a.2]

/-- Pointwise evaluation of `affineLineCrossedProductEquiv`. -/
@[simp, grind =] theorem affineLineCrossedProductEquiv_apply
    (u : CrossedProduct affineLineCrossedSystem) :
    affineLineCrossedProductEquiv u = (u.fst : AffineLine ℚ) + affineLineLiftProj u.snd := by rfl

/-- Pointwise evaluation of `affineLineCrossedProductEquiv` on `(a, mk x)`. -/
@[grind =] theorem affineLineCrossedProductEquiv_apply_mk
    (a : affineLineTranslationSubalgebra) (x : AffineLine ℚ) :
    affineLineCrossedProductEquiv ⟨a, LieSubmodule.Quotient.mk x⟩ =
      (a : AffineLine ℚ) + AffineLine.projOp ℚ x := by rfl

/-- Pointwise evaluation of `affineLineCrossedProductEquiv.symm`. -/
@[simp, grind =] theorem affineLineCrossedProductEquiv_symm_apply (z : AffineLine ℚ) :
    affineLineCrossedProductEquiv.symm z =
      ⟨⟨(0, z.2), (LieIdeal.mem_toLieSubalgebra ℚ _ _ _).mpr
        ((AffineLine.mem_translationIdeal).2 rfl)⟩, LieSubmodule.Quotient.mk z⟩ := by rfl

/-- Definitional unfolding of `affineLineCrossedProductEquiv`. -/
theorem affineLineCrossedProductEquiv_def : affineLineCrossedProductEquiv =
    { toFun := fun u ↦ (u.fst : AffineLine ℚ) + affineLineLiftProj u.snd
      invFun := fun z ↦
        ⟨⟨(0, z.2), (LieIdeal.mem_toLieSubalgebra ℚ _ _ _).mpr
          ((AffineLine.mem_translationIdeal).2 rfl)⟩, LieSubmodule.Quotient.mk z⟩
      left_inv := fun u ↦ by exact affineLineCrossedProductEquiv.symm_apply_apply u
      right_inv := fun z ↦ by exact affineLineCrossedProductEquiv.apply_symm_apply z
      map_add' := fun u v ↦ by exact map_add affineLineCrossedProductEquiv u v
      map_smul' := fun c u ↦ by exact map_smul affineLineCrossedProductEquiv c u
      map_lie' := fun {u v} ↦ by exact affineLineCrossedProductEquiv.map_lie u v
      map_rb' := fun u ↦ by exact affineLineCrossedProductEquiv.map_rb u } := by rfl

/-- The action `trir` in `affineLineCrossedSystem` is nonzero, and the restricted/quotient
operators coincide with `0` and `id` respectively. -/
theorem affineLineCrossedSystem_trir_ne_zero :
    affineLineCrossedSystem.trir ≠ 0 ∧
      affineLineTranslationSubalgebra.rotaBaxterOp (AffineLine.projOp ℚ)
        affineLineTranslationSubalgebra_isRotaBaxterClosed = 0 ∧
      (AffineLine.translationIdeal ℚ).quotientRotaBaxterOp (AffineLine.projOp ℚ)
        affineLineTranslationIdeal_isRotaBaxterClosed = LinearMap.id := by
  refine ⟨fun h ↦ ?_, LinearMap.ext fun ⟨u, hu⟩ ↦ Subtype.ext (AffineLine.ext
      (by simp [(AffineLine.mem_translationIdeal (u := u)).mp hu]) (by simp)), ?_⟩
  · have ht_mem : AffineLine.translation ℚ ∈ affineLineTranslationSubalgebra :=
      (LieIdeal.mem_toLieSubalgebra ℚ _ _ _).mpr
        ((AffineLine.mem_translationIdeal).2 AffineLine.fst_translation)
    have h0 := congrArg (fun φ ↦ ((φ (LieSubmodule.Quotient.mk (AffineLine.dilation ℚ))
      ⟨AffineLine.translation ℚ, ht_mem⟩ : affineLineTranslationSubalgebra) : AffineLine ℚ)) h
    simp only [affineLineCrossedSystem_trir, affineLineQuotAction_mk, AffineLine.fst_dilation,
      one_smul, LinearMap.zero_apply, ZeroMemClass.coe_zero] at h0
    exact AffineLine.translation_ne_zero ℚ h0
  · refine LinearMap.ext fun q ↦ ?_
    induction q using Submodule.Quotient.induction_on with | _ x
    change (AffineLine.translationIdeal ℚ).quotientRotaBaxterOp (AffineLine.projOp ℚ)
        affineLineTranslationIdeal_isRotaBaxterClosed (LieSubmodule.Quotient.mk x) =
      LieSubmodule.Quotient.mk x
    rw [LieIdeal.quotientRotaBaxterOp_apply]; refine (Submodule.Quotient.eq _).mpr ?_
    rw [LieSubmodule.mem_toSubmodule, AffineLine.mem_translationIdeal]; simp

end AffineLineExample

end Examples

end Papers.arxiv_2306_15874
