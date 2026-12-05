module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, P. Niroomand, "On the
   Schur multipliers of Lie superalgebras of maximal class", arXiv:2309.05415v2,
   https://arxiv.org/abs/2309.05415v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05415/README.md.
-/

public import Papers.arxiv_2309_05415.Defs
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Direct Products, Special Heisenberg Superalgebras, and General Schur Multiplier Bounds

This module establishes graded dimension formulas for direct products, derived-submodule and
nilpotency properties of the `(3 | 0)`-dimensional special Heisenberg Lie superalgebra
`H(1, 0)` (`evenHeisenbergGrading K 1 0`) and `H(1, 0) ⊕ A(p | q)`, functoriality and quotient
kernel bounds for `SuperExteriorSquare`, and proves the general dimension upper bound and abelian
equality characterization for Schur multipliers of finite-dimensional Lie superalgebras.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations
- `finrank_directProdGrading`: dimension of each graded piece of a direct product.
- `superDim_evenHeisenberg_one_zero`, `derivedSubmodule_evenHeisenberg_one_zero`,
  `finrank_derivedSubmodule_evenHeisenberg_one_zero`, `hasNilpotencyClass_evenHeisenberg_one_zero`:
  superdimension, derived submodule, and nilpotency class `2` of `H(1, 0)`.
- `heisenbergPlusAbelianGrading`, `heisenbergPlusAbelianLieSuperalgebra`,
  `finrank_heisenbergPlusAbelian_zero`, `finrank_heisenbergPlusAbelian_one`,
  `derivedSubmodule_heisenbergPlusAbelian`, `finrank_derivedSubmodule_heisenbergPlusAbelian`,
  `hasNilpotencyClass_heisenbergPlusAbelian`: `H(1, 0) ⊕ A(p | q)`.
- `superExteriorMap`, `superExteriorEquiv`, `exteriorKappa_comp_superExteriorMap`,
  `schurEquiv`, `schurDim_eq_of_equiv_lie`: functoriality and equivalence invariance of
  `SuperExteriorSquare` and `SchurMultiplier`.
- `ker_superExteriorMap_mkQ_le`, `finrank_superExteriorSquare_le_quotient_add`: quotient kernel
  bound for `SuperExteriorSquare`.
- `range_exteriorKappa_eq_derivedSubmodule`, `finrank_derivedSubmodule_add_schurDim`: rank-nullity
  on `exteriorKappa`.
- `theorem_1_8`, `tInvariant_nonneg`: general upper bound `dim M(L) ≤ ((n + m)^2 + (n - m))/2`.
- `finrank_superExteriorSquare_of_abelian`, `theorem_1_9`, `tInvariant_eq_zero_iff`: equality
  holds iff `L` is abelian.

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): Theorem `t1.8` (L103-105),
  `t(L)` (L107-110), Theorem `t1.9` (L112-120), `H(1, 0) ⊕ A(m - 3 | n)` (L129).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra
open scoped TensorProduct LieSuperalgebra

/-! ### Direct product dimension formula -/

section DirectProdLie

/-- Dimension of each graded piece of a direct product is the sum of the component dimensions. -/
theorem finrank_directProdGrading {K L₁ L₂ : Type*} [Field K] [AddCommGroup L₁] [Module K L₁]
    [AddCommGroup L₂] [Module K L₂] [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    (ℒ₁ : ZMod 2 → Submodule K L₁) (ℒ₂ : ZMod 2 → Submodule K L₂) (i : ZMod 2) :
    Module.finrank K ↥(directProdGrading ℒ₁ ℒ₂ i) =
      Module.finrank K ↥(ℒ₁ i) + Module.finrank K ↥(ℒ₂ i) := by
  let e : ↥(directProdGrading ℒ₁ ℒ₂ i) ≃ₗ[K] ↥(ℒ₁ i) × ↥(ℒ₂ i) :=
    { toFun := fun x ↦
        (⟨x.1.1, (mem_directProdGrading_iff.mp x.2).1⟩,
         ⟨x.1.2, (mem_directProdGrading_iff.mp x.2).2⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), mem_directProdGrading_iff.mpr ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod]

end DirectProdLie

/-! ### Special Heisenberg Lie superalgebra `H(1, 0)` and `H(1, 0) ⊕ A(p | q)` -/

section SpecialHeisenberg

private lemma hasNilpotencyClass_two_of_isNilpotentOfClassTwo {K L : Type*} [Field K]
    [AddCommGroup L] [Module K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] (h : IsNilpotentOfClassTwo ℒ) :
    HasNilpotencyClass ℒ 2 := by
  rw [isNilpotentOfClassTwo_iff] at h
  rw [hasNilpotencyClass_iff]
  refine ⟨by decide, ?_, ?_⟩
  · rw [lowerCentralSeries_add_one _ 2 (by decide), lowerCentralSeries_two,
      eq_bot_iff, bracketSubmodule_le_iff]
    intro a ha b _
    exact (Submodule.mem_bot K).mpr ((mem_centerSubmodule_iff ℒ).mp (h.2 ha) b)
  · rw [lowerCentralSeries_two]
    exact h.1

/-- Superdimension of `H(1, 0)` (`evenHeisenbergGrading K 1 0`) is `(3, 0)`. -/
theorem superDim_evenHeisenberg_one_zero (K : Type*) [Field K] :
    superDim K (evenHeisenbergGrading K 1 0) = (3, 0) := by
  rw [superDim_def, finrank_evenHeisenbergGrading_zero, finrank_evenHeisenbergGrading_one]

/-- The derived submodule of `H(1, 0)` is spanned by `(((0, 0, 1)), 0)`. -/
theorem derivedSubmodule_evenHeisenberg_one_zero (K : Type*) [Field K] :
    let _ := evenHeisenbergModel K 1 0
    derivedSubmodule (evenHeisenbergGrading K 1 0) =
      Submodule.span K
        {((((0 : Fin 1 → K), (0 : Fin 1 → K), (1 : K))), (0 : Fin 0 → K))} := by
  let _ := evenHeisenbergModel K 1 0
  refine le_antisymm ?_ ?_
  · rw [derivedSubmodule_le_iff]
    intro u v
    rw [Submodule.mem_span_singleton]
    refine ⟨u.1.1 0 * v.1.2.1 0 - u.1.2.1 0 * v.1.1 0, ?_⟩
    change _ = (evenHeisenbergModel K 1 0).bracket u v
    rw [evenHeisenbergModel_bracket_apply]
    refine Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) ?_)) (funext fun j ↦ Fin.elim0 j)
    simp
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    let u : ((Fin 1 → K) × (Fin 1 → K) × K) × (Fin 0 → K) := (((fun _ ↦ 1, 0, 0)), 0)
    let v : ((Fin 1 → K) × (Fin 1 → K) × K) × (Fin 0 → K) := (((0, fun _ ↦ 1, 0)), 0)
    have hbr : (evenHeisenbergModel K 1 0).bracket u v =
        ((((0 : Fin 1 → K), (0 : Fin 1 → K), (1 : K))), (0 : Fin 0 → K)) := by
      rw [evenHeisenbergModel_bracket_apply]
      refine Prod.ext (Prod.ext rfl (Prod.ext rfl (by simp [u, v]))) (funext fun j ↦ Fin.elim0 j)
    rw [← hbr]
    exact bracket_mem_derivedSubmodule (evenHeisenbergGrading K 1 0) u v

/-- The derived submodule of `H(1, 0)` has dimension `1`. -/
theorem finrank_derivedSubmodule_evenHeisenberg_one_zero (K : Type*) [Field K] :
    let _ := evenHeisenbergModel K 1 0
    Module.finrank K ↥(derivedSubmodule (evenHeisenbergGrading K 1 0)) = 1 :=
  let _ := evenHeisenbergModel K 1 0
  ((isEvenCenterHeisenberg_iff _).mp
    (isEvenCenterHeisenberg_evenHeisenbergModel K (m := 1) (n := 0)
      (by decide))).1.finrank_derivedSubmodule

/-- `H(1, 0)` is nilpotent of exact class `2`. -/
theorem hasNilpotencyClass_evenHeisenberg_one_zero (K : Type*) [Field K] :
    let _ := evenHeisenbergModel K 1 0
    HasNilpotencyClass (evenHeisenbergGrading K 1 0) 2 :=
  let _ := evenHeisenbergModel K 1 0
  hasNilpotencyClass_two_of_isNilpotentOfClassTwo (evenHeisenbergGrading K 1 0)
    ((isEvenCenterHeisenberg_iff _).mp
      (isEvenCenterHeisenberg_evenHeisenbergModel K (m := 1) (n := 0)
        (by decide))).1.isNilpotentOfClassTwo

/-- Grading of the direct sum `H(1, 0) ⊕ A(p | q)` on the canonical `evenHeisenbergGrading K 1 0`
and `abelianGrading K p q`. -/
@[expose] def heisenbergPlusAbelianGrading (K : Type*) [Field K] (p q : ℕ) :
    ZMod 2 → Submodule K
      ((((Fin 1 → K) × (Fin 1 → K) × K) × (Fin 0 → K)) × ((Fin p → K) × (Fin q → K))) :=
  directProdGrading (evenHeisenbergGrading K 1 0) (abelianGrading K p q)

theorem heisenbergPlusAbelianGrading_def (K : Type*) [Field K] (p q : ℕ) :
    heisenbergPlusAbelianGrading K p q =
      directProdGrading (evenHeisenbergGrading K 1 0) (abelianGrading K p q) := by rfl

/-- Computable internal `ZMod 2`-decomposition on `heisenbergPlusAbelianGrading K p q`. -/
instance instDecompositionHeisenbergPlusAbelianGrading (K : Type*) [Field K] (p q : ℕ) :
    DirectSum.Decomposition (heisenbergPlusAbelianGrading K p q) :=
  decompositionDirectProdGrading (evenHeisenbergGrading K 1 0) (abelianGrading K p q)

/-- Lie superalgebra structure on `H(1, 0) ⊕ A(p | q)`. -/
instance heisenbergPlusAbelianLieSuperalgebra (K : Type*) [Field K] (p q : ℕ) :
    LieSuperalgebra K (heisenbergPlusAbelianGrading K p q) :=
  let _ := evenHeisenbergModel K 1 0
  let _ := abelianModel K p q
  LieSuperalgebra.prod (evenHeisenbergGrading K 1 0) (abelianGrading K p q)

@[simp]
theorem heisenbergPlusAbelianLieSuperalgebra_bracket (K : Type*) [Field K] (p q : ℕ)
    (x y : (((Fin 1 → K) × (Fin 1 → K) × K) × (Fin 0 → K)) × ((Fin p → K) × (Fin q → K))) :
    LieSuperalgebra.bracket (heisenbergPlusAbelianGrading K p q) x y =
      ((((0, 0, x.1.1.1 0 * y.1.1.2.1 0 - x.1.1.2.1 0 * y.1.1.1 0)), 0), 0) := by
  let _ := evenHeisenbergModel K 1 0
  let _ := abelianModel K p q
  change (LieSuperalgebra.prod (evenHeisenbergGrading K 1 0) (abelianGrading K p q)).bracket x y =
    _
  rw [LieSuperalgebra.prod_bracket_apply, evenHeisenbergModel_bracket_apply,
    abelianModel_bracket_apply]
  simp

/-- Even dimension of `H(1, 0) ⊕ A(p | q)` equals `3 + p`. -/
theorem finrank_heisenbergPlusAbelian_zero (K : Type*) [Field K] (p q : ℕ) :
    Module.finrank K ↥(heisenbergPlusAbelianGrading K p q 0) = 3 + p := by
  rw [heisenbergPlusAbelianGrading_def, finrank_directProdGrading,
    finrank_evenHeisenbergGrading_zero, finrank_abelianGrading_zero]

/-- Odd dimension of `H(1, 0) ⊕ A(p | q)` equals `q`. -/
theorem finrank_heisenbergPlusAbelian_one (K : Type*) [Field K] (p q : ℕ) :
    Module.finrank K ↥(heisenbergPlusAbelianGrading K p q 1) = q := by
  rw [heisenbergPlusAbelianGrading_def, finrank_directProdGrading,
    finrank_evenHeisenbergGrading_one, finrank_abelianGrading_one, zero_add]

/-- The derived submodule of `H(1, 0) ⊕ A(p | q)` is `1`-dimensional, spanned by
`((((0, 0, 1)), 0), 0)`. -/
theorem derivedSubmodule_heisenbergPlusAbelian (K : Type*) [Field K] (p q : ℕ) :
    derivedSubmodule (heisenbergPlusAbelianGrading K p q) =
      Submodule.span K
        {(((((0 : Fin 1 → K), (0 : Fin 1 → K), (1 : K))), (0 : Fin 0 → K)),
          (0 : (Fin p → K) × (Fin q → K)))} := by
  refine le_antisymm ?_ ?_
  · rw [derivedSubmodule_le_iff]
    intro x y
    rw [Submodule.mem_span_singleton]
    refine ⟨x.1.1.1 0 * y.1.1.2.1 0 - x.1.1.2.1 0 * y.1.1.1 0, ?_⟩
    rw [heisenbergPlusAbelianLieSuperalgebra_bracket]
    refine Prod.ext (Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
      (funext fun j ↦ Fin.elim0 j)) (by simp)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    let u : (((Fin 1 → K) × (Fin 1 → K) × K) × (Fin 0 → K)) × ((Fin p → K) × (Fin q → K)) :=
      ((((fun _ ↦ 1, 0, 0)), 0), 0)
    let v : (((Fin 1 → K) × (Fin 1 → K) × K) × (Fin 0 → K)) × ((Fin p → K) × (Fin q → K)) :=
      ((((0, fun _ ↦ 1, 0)), 0), 0)
    have hbr : LieSuperalgebra.bracket (heisenbergPlusAbelianGrading K p q) u v =
        (((((0 : Fin 1 → K), (0 : Fin 1 → K), (1 : K))), (0 : Fin 0 → K)),
          (0 : (Fin p → K) × (Fin q → K))) := by
      rw [heisenbergPlusAbelianLieSuperalgebra_bracket]
      refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (by simp [u, v])))
        (funext fun j ↦ Fin.elim0 j)) rfl
    rw [← hbr]
    exact bracket_mem_derivedSubmodule (heisenbergPlusAbelianGrading K p q) u v

/-- The derived submodule of `H(1, 0) ⊕ A(p | q)` has dimension `1`. -/
theorem finrank_derivedSubmodule_heisenbergPlusAbelian (K : Type*) [Field K] (p q : ℕ) :
    Module.finrank K ↥(derivedSubmodule (heisenbergPlusAbelianGrading K p q)) = 1 := by
  rw [derivedSubmodule_heisenbergPlusAbelian]
  exact finrank_span_singleton (by
    intro h
    exact one_ne_zero (congrArg (fun t ↦ t.1.1.2.2) h))

/-- `H(1, 0) ⊕ A(p | q)` is nilpotent of exact class `2`. -/
theorem hasNilpotencyClass_heisenbergPlusAbelian (K : Type*) [Field K] (p q : ℕ) :
    HasNilpotencyClass (heisenbergPlusAbelianGrading K p q) 2 := by
  rw [hasNilpotencyClass_iff]
  refine ⟨by decide, ?_, ?_⟩
  · rw [lowerCentralSeries_add_one _ 2 (by decide), lowerCentralSeries_two,
      derivedSubmodule_heisenbergPlusAbelian, eq_bot_iff, bracketSubmodule_le_iff]
    intro a ha b _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [Submodule.mem_bot, heisenbergPlusAbelianLieSuperalgebra_bracket]
    refine Prod.ext (Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
      (funext fun j ↦ Fin.elim0 j)) rfl
  · rw [lowerCentralSeries_two]
    intro hbot
    have h1 := finrank_derivedSubmodule_heisenbergPlusAbelian K p q
    rw [hbot, finrank_bot] at h1
    omega

end SpecialHeisenberg

/-! ### Functoriality and quotient kernel bounds on `SuperExteriorSquare` -/

section ExteriorSquareAPI

private noncomputable def superExteriorBilin {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : ℒ₁ →ₗₛ[R] ℒ₂) :
    L₁ →ₗ[R] L₁ →ₗ[R] SuperExteriorSquare R ℒ₂ :=
  LinearMap.mk₂ R (fun x y ↦ superWedge ℒ₂ (f x) (f y))
    (fun _ _ _ ↦ by rw [map_add f, map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by rw [map_smul f, map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by rw [map_add f, map_add])
    (fun _ _ _ ↦ by rw [map_smul f, map_smul])

private lemma superExteriorBilin_apply {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : ℒ₁ →ₗₛ[R] ℒ₂) (x y : L₁) :
    superExteriorBilin f x y = superWedge ℒ₂ (f x) (f y) := by
  simp [superExteriorBilin]

private lemma superExteriorBilin_skew {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : ℒ₁ →ₗₛ[R] ℒ₂)
    ⦃i j : ZMod 2⦄ ⦃x y : L₁⦄ (hx : x ∈ ℒ₁ i) (hy : y ∈ ℒ₁ j) :
    superExteriorBilin f x y = -(koszulSign i j • superExteriorBilin f y x) := by
  simp only [superExteriorBilin_apply]
  exact superWedge_skew ℒ₂ (f.map_mem hx) (f.map_mem hy)

private lemma superExteriorBilin_self {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : ℒ₁ →ₗₛ[R] ℒ₂)
    ⦃x : L₁⦄ (hx : x ∈ ℒ₁ 0) :
    superExteriorBilin f x x = 0 := by
  simp only [superExteriorBilin_apply]
  exact superWedge_self_even ℒ₂ (f.map_mem hx)

private lemma superExteriorBilin_jacobi {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : ℒ₁ →ₗₛ[R] ℒ₂)
    ⦃i j : ZMod 2⦄ ⦃x y : L₁⦄ (w : L₁) (hx : x ∈ ℒ₁ i) (hy : y ∈ ℒ₁ j) :
    superExteriorBilin f (LieSuperalgebra.bracket ℒ₁ x y) w =
      superExteriorBilin f x (LieSuperalgebra.bracket ℒ₁ y w) -
        koszulSign i j • superExteriorBilin f y (LieSuperalgebra.bracket ℒ₁ x w) := by
  simp only [superExteriorBilin_apply, f.map_bracket]
  exact superWedge_jacobi ℒ₂ (f w) (f.map_mem hx) (f.map_mem hy)

/-- Functorial induced map `L₁ ∧ L₁ →ₗ[R] L₂ ∧ L₂` associated to a `LieSuperalgebra.Hom`. -/
noncomputable def superExteriorMap {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : ℒ₁ →ₗₛ[R] ℒ₂) :
    SuperExteriorSquare R ℒ₁ →ₗ[R] SuperExteriorSquare R ℒ₂ :=
  SuperExteriorSquare.lift ℒ₁ (superExteriorBilin f)
    (superExteriorBilin_skew f) (superExteriorBilin_self f) (superExteriorBilin_jacobi f)

@[simp]
theorem superExteriorMap_superWedge {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : ℒ₁ →ₗₛ[R] ℒ₂) (x y : L₁) :
    superExteriorMap f (superWedge ℒ₁ x y) = superWedge ℒ₂ (f x) (f y) := by
  dsimp only [superExteriorMap]
  rw [SuperExteriorSquare.lift_superWedge, superExteriorBilin_apply]

@[simp]
theorem superExteriorMap_id {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    superExteriorMap (LieSuperalgebra.Hom.id R ℒ) = LinearMap.id :=
  SuperExteriorSquare.ext fun x y ↦ by
    simp only [superExteriorMap_superWedge, LieSuperalgebra.Hom.id_apply, LinearMap.id_apply]

@[simp]
theorem superExteriorMap_comp {R L₁ L₂ L₃ : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] [AddCommGroup L₃] [Module R L₃]
    {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂} {ℒ₃ : ZMod 2 → Submodule R L₃}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂] [DirectSum.Decomposition ℒ₃]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] [LieSuperalgebra R ℒ₃]
    (g : ℒ₂ →ₗₛ[R] ℒ₃) (f : ℒ₁ →ₗₛ[R] ℒ₂) :
    superExteriorMap (g.comp f) = (superExteriorMap g).comp (superExteriorMap f) :=
  SuperExteriorSquare.ext fun x y ↦ by
    simp only [superExteriorMap_superWedge, LieSuperalgebra.Hom.comp_apply, LinearMap.comp_apply]

/-- A surjective `LieSuperalgebra.Hom` induces a surjective map on `SuperExteriorSquare`. -/
theorem superExteriorMap_surjective {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : ℒ₁ →ₗₛ[R] ℒ₂)
    (hf : Function.Surjective f) :
    Function.Surjective (superExteriorMap f) := by
  intro q
  obtain ⟨t, rfl⟩ := (superWedgeRel ℒ₂).mkQ_surjective q
  induction t using TensorProduct.inductionOn with
  | tmul x₂ y₂ =>
    obtain ⟨x₁, rfl⟩ := hf x₂
    obtain ⟨y₁, rfl⟩ := hf y₂
    refine ⟨superWedge ℒ₁ x₁ y₁, ?_⟩
    rw [superExteriorMap_superWedge, superWedge_apply]
  | add a b ha hb =>
    obtain ⟨ua, hua⟩ := ha
    obtain ⟨ub, hub⟩ := hb
    exact ⟨ua + ub, by rw [map_add, hua, hub, map_add]⟩

/-- Linear equivalence on `SuperExteriorSquare` induced by a `LieSuperalgebra.Equiv`. -/
noncomputable def superExteriorEquiv {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (e : ℒ₁ ≃ₗₛ[R] ℒ₂) :
    SuperExteriorSquare R ℒ₁ ≃ₗ[R] SuperExteriorSquare R ℒ₂ :=
  LinearEquiv.ofLinearMap (superExteriorMap e.toHom) (superExteriorMap e.symm.toHom)
    (SuperExteriorSquare.ext fun x y ↦ by
      simp only [LinearMap.comp_apply, superExteriorMap_superWedge,
        LieSuperalgebra.Equiv.coe_toHom, LieSuperalgebra.Equiv.apply_symm_apply,
        LinearMap.id_apply])
    (SuperExteriorSquare.ext fun x y ↦ by
      simp only [LinearMap.comp_apply, superExteriorMap_superWedge,
        LieSuperalgebra.Equiv.coe_toHom, LieSuperalgebra.Equiv.symm_apply_apply,
        LinearMap.id_apply])

@[simp]
theorem superExteriorEquiv_superWedge {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (e : ℒ₁ ≃ₗₛ[R] ℒ₂) (x y : L₁) :
    superExteriorEquiv e (superWedge ℒ₁ x y) = superWedge ℒ₂ (e x) (e y) := by
  change superExteriorMap e.toHom (superWedge ℒ₁ x y) = _
  rw [superExteriorMap_superWedge, LieSuperalgebra.Equiv.coe_toHom,
    LieSuperalgebra.Equiv.coe_toHom]

/-- Naturality of `exteriorKappa` under `LieSuperalgebra.Hom`. -/
theorem exteriorKappa_comp_superExteriorMap {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] [Invertible (2 : R)]
    (f : ℒ₁ →ₗₛ[R] ℒ₂) (u : SuperExteriorSquare R ℒ₁) :
    exteriorKappa ℒ₂ (superExteriorMap f u) = f (exteriorKappa ℒ₁ u) := by
  obtain ⟨t, rfl⟩ := (superWedgeRel ℒ₁).mkQ_surjective u
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [← superWedge_apply, superExteriorMap_superWedge,
      exteriorKappa_superWedge, exteriorKappa_superWedge, f.map_bracket]
  | add a b ha hb =>
    simp only [map_add] at ha hb ⊢
    rw [ha, hb]

/-- Equivalence of Schur multipliers induced by a `LieSuperalgebra.Equiv`. -/
noncomputable def schurEquiv {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] [Invertible (2 : R)]
    (e : ℒ₁ ≃ₗₛ[R] ℒ₂) :
    ↥(SchurMultiplier R ℒ₁) ≃ₗ[R] ↥(SchurMultiplier R ℒ₂) :=
  LinearEquiv.ofLinearMap
    ((superExteriorMap e.toHom).restrict fun _ hx ↦ by
      rw [mem_schurMultiplier_iff] at hx ⊢
      rw [exteriorKappa_comp_superExteriorMap, hx, map_zero])
    ((superExteriorMap e.symm.toHom).restrict fun _ hy ↦ by
      rw [mem_schurMultiplier_iff] at hy ⊢
      rw [exteriorKappa_comp_superExteriorMap, hy, map_zero])
    (LinearMap.ext fun y ↦ Subtype.ext <| by
      change superExteriorMap e.toHom (superExteriorMap e.symm.toHom y.1) = y.1
      rw [← LinearMap.comp_apply, ← superExteriorMap_comp]
      have hid : e.toHom.comp e.symm.toHom = LieSuperalgebra.Hom.id R ℒ₂ :=
        LieSuperalgebra.Hom.ext fun z ↦ by simp
      rw [hid, superExteriorMap_id, LinearMap.id_apply])
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      change superExteriorMap e.symm.toHom (superExteriorMap e.toHom x.1) = x.1
      rw [← LinearMap.comp_apply, ← superExteriorMap_comp]
      have hid : e.symm.toHom.comp e.toHom = LieSuperalgebra.Hom.id R ℒ₁ :=
        LieSuperalgebra.Hom.ext fun z ↦ by simp
      rw [hid, superExteriorMap_id, LinearMap.id_apply])

/-- Equivalent Lie superalgebras have equal Schur multiplier dimensions. -/
theorem schurDim_eq_of_equiv_lie {K L₁ L₂ : Type*} [Field K] [AddCommGroup L₁] [Module K L₁]
    [AddCommGroup L₂] [Module K L₂] {ℒ₁ : ZMod 2 → Submodule K L₁}
    {ℒ₂ : ZMod 2 → Submodule K L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra K ℒ₁] [LieSuperalgebra K ℒ₂] [Invertible (2 : K)]
    (e : ℒ₁ ≃ₗₛ[K] ℒ₂) :
    schurDim ℒ₁ = schurDim ℒ₂ := by
  rw [schurDim_def, schurDim_def, (schurEquiv e).finrank_eq]

/-- The image of `exteriorKappa ℒ` equals `derivedSubmodule ℒ`. -/
theorem range_exteriorKappa_eq_derivedSubmodule {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] :
    LinearMap.range (exteriorKappa ℒ) = derivedSubmodule ℒ := by
  refine le_antisymm ?_ ?_
  · rintro z ⟨u, rfl⟩
    obtain ⟨t, rfl⟩ := (superWedgeRel ℒ).mkQ_surjective u
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      rw [← superWedge_apply, exteriorKappa_superWedge]
      exact bracket_mem_derivedSubmodule ℒ x y
    | add a b ha hb =>
      rw [map_add, map_add]
      exact add_mem ha hb
  · rw [derivedSubmodule_le_iff]
    intro x y
    exact ⟨superWedge ℒ x y, exteriorKappa_superWedge ℒ x y⟩

/-- Rank-nullity on `exteriorKappa ℒ`: `dim L² + dim M(L) = dim (L ∧ L)`. -/
theorem finrank_derivedSubmodule_add_schurDim {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [Invertible (2 : K)] :
    Module.finrank K ↥(derivedSubmodule ℒ) + schurDim ℒ =
      Module.finrank K (SuperExteriorSquare K ℒ) := by
  rw [← range_exteriorKappa_eq_derivedSubmodule ℒ, schurDim_def, schurMultiplier_def]
  exact LinearMap.finrank_range_add_finrank_ker (exteriorKappa ℒ)

/-- Kernel of `L ∧ L → (L ⧸ I) ∧ (L ⧸ I)` is contained in `span {x ∧ z | x ∈ L, z ∈ I}`. -/
theorem ker_superExteriorMap_mkQ_le {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {I : Submodule R L} (hI : LieSuperalgebra.IsGradedIdeal ℒ I) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    LinearMap.ker (superExteriorMap (LieSuperalgebra.mkQ ℒ hI)) ≤
      Submodule.span R {u | ∃ x : L, ∃ z ∈ I, u = superWedge ℒ x z} := by
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  dsimp only
  let J : Submodule R (SuperExteriorSquare R ℒ) :=
    Submodule.span R {u | ∃ x : L, ∃ z ∈ I, u = superWedge ℒ x z}
  have hmem_left : ∀ x ∈ I, ∀ y : L, superWedge ℒ x y ∈ J := by
    intro x hx y
    have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j → a ∈ I →
        superWedge ℒ a b ∈ J := fun {i j a b} ha hb haI ↦ by
      rw [superWedge_skew ℒ ha hb]
      have hba : superWedge ℒ b a ∈ J := Submodule.subset_span ⟨b, a, haI, rfl⟩
      rcases Int.units_eq_one_or (koszulSign i j) with h | h
      · simpa [h] using neg_mem hba
      · simpa [h] using hba
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · exact hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (hI.isGradedSubmodule 0 x hx)
    · exact hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (hI.isGradedSubmodule 1 x hx)
    · exact hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (hI.isGradedSubmodule 0 x hx)
    · exact hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (hI.isGradedSubmodule 1 x hx)
  let bil : (L ⧸ I) →ₗ[R] (L ⧸ I) →ₗ[R] (SuperExteriorSquare R ℒ ⧸ J) :=
    I.liftQ
      { toFun := fun x ↦
          I.liftQ (J.mkQ.comp (superWedge ℒ x)) fun y hy ↦ by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero]
            exact Submodule.subset_span ⟨x, y, hy, rfl⟩
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I q
          change J.mkQ (superWedge ℒ (x₁ + x₂) y) =
            J.mkQ (superWedge ℒ x₁ y) + J.mkQ (superWedge ℒ x₂ y)
          rw [map_add, LinearMap.add_apply, map_add]
        map_smul' := fun r x ↦ LinearMap.ext fun q ↦ by
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I q
          change J.mkQ (superWedge ℒ (r • x) y) = r • J.mkQ (superWedge ℒ x y)
          rw [map_smul, LinearMap.smul_apply, map_smul] }
      fun x hx ↦ by
        rw [LinearMap.mem_ker]
        refine LinearMap.ext fun q ↦ ?_
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I q
        change J.mkQ (superWedge ℒ x y) = 0
        exact (Submodule.mkQ_apply _ _).trans ((Submodule.Quotient.mk_eq_zero _).mpr
          (hmem_left x hx y))
  have hbil : ∀ x y : L, bil (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      J.mkQ (superWedge ℒ x y) := fun _ _ ↦ rfl
  let ψ : SuperExteriorSquare R (quotientGrading ℒ I) →ₗ[R] (SuperExteriorSquare R ℒ ⧸ J) :=
    SuperExteriorSquare.lift (quotientGrading ℒ I) bil
      (fun {i j q₁ q₂} hq₁ hq₂ ↦ by
        obtain ⟨x₁, hx₁, rfl⟩ := mem_quotientGrading_iff.mp hq₁
        obtain ⟨x₂, hx₂, rfl⟩ := mem_quotientGrading_iff.mp hq₂
        rw [hbil, hbil, superWedge_skew ℒ hx₁ hx₂, map_neg]
        rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h])
      (fun {q} hq ↦ by
        obtain ⟨x, hx, rfl⟩ := mem_quotientGrading_iff.mp hq
        rw [hbil, superWedge_self_even ℒ hx, map_zero])
      (fun {i j q₁ q₂} w hq₁ hq₂ ↦ by
        obtain ⟨x₁, hx₁, rfl⟩ := mem_quotientGrading_iff.mp hq₁
        obtain ⟨x₂, hx₂, rfl⟩ := mem_quotientGrading_iff.mp hq₂
        obtain ⟨x₃, hx₃⟩ := Submodule.mkQ_surjective I w
        rw [← hx₃, Submodule.mkQ_apply, quotientLieSuperalgebra_bracket_mk,
          quotientLieSuperalgebra_bracket_mk, quotientLieSuperalgebra_bracket_mk, hbil, hbil,
          hbil, superWedge_jacobi ℒ x₃ hx₁ hx₂, map_sub]
        rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h])
  have hcomp : ψ.comp (superExteriorMap (LieSuperalgebra.mkQ ℒ hI)) = J.mkQ := by
    refine SuperExteriorSquare.ext fun x y ↦ ?_
    rw [LinearMap.comp_apply, superExteriorMap_superWedge, LieSuperalgebra.mkQ_apply,
      LieSuperalgebra.mkQ_apply]
    dsimp only [ψ]
    rw [SuperExteriorSquare.lift_superWedge]
    exact hbil x y
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have hq : J.mkQ u = 0 := by
    rw [← LinearMap.congr_fun hcomp u, LinearMap.comp_apply, hu, map_zero]
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq

/-- Upper bound `dim (L ∧ L) ≤ dim ((L ⧸ I) ∧ (L ⧸ I)) + dim span {x ∧ z | z ∈ I}`. -/
theorem finrank_superExteriorSquare_le_quotient_add {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] {I : Submodule K L}
    (hI : LieSuperalgebra.IsGradedIdeal ℒ I) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    Module.finrank K (SuperExteriorSquare K ℒ) ≤
      Module.finrank K (SuperExteriorSquare K (quotientGrading ℒ I)) +
        Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ z ∈ I, u = superWedge ℒ x z}) := by
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  dsimp only
  have hsurj : Function.Surjective (superExteriorMap (LieSuperalgebra.mkQ ℒ hI)) :=
    superExteriorMap_surjective (LieSuperalgebra.mkQ ℒ hI) (LieSuperalgebra.mkQ_surjective ℒ hI)
  have hrk := LinearMap.finrank_range_add_finrank_ker (superExteriorMap (LieSuperalgebra.mkQ ℒ hI))
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
  have hker := Submodule.finrank_mono (ker_superExteriorMap_mkQ_le ℒ hI)
  omega

end ExteriorSquareAPI

/-! ### Theorems `t1.8` and `t1.9` (`main.tex:103-120`) -/

section Theorems18And19

private lemma finrank_le_of_surjective {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (hf : Function.Surjective f) : Module.finrank K W ≤ Module.finrank K V := by
  have hrk := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at hrk
  omega

private abbrev PairIndex (m n : ℕ) : Type :=
  {p : Fin m × Fin m // p.1 < p.2} ⊕ {q : Fin n × Fin n // q.1 ≤ q.2} ⊕ (Fin m × Fin n)

private lemma two_mul_card_fin_lt (m : ℕ) :
    2 * Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    let e : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} ≃
        {p : Fin k × Fin k // p.1 < p.2} ⊕ Fin k :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          if hj : j = Fin.last k then
            Sum.inr ⟨i.val, by
              have hij' : i.val < j.val := hij
              rw [hj, Fin.val_last] at hij'
              exact hij'⟩
          else
            Sum.inl ⟨(⟨i.val, by
                have hjk : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
                  (fun h ↦ hj (Fin.ext h))
                exact Nat.lt_trans hij hjk⟩,
              ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
                (fun h ↦ hj (Fin.ext h))⟩), hij⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
          | Sum.inr i => ⟨(i.castSucc, Fin.last k), by simp [Fin.lt_def]⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          dsimp
          split_ifs with hj
          · subst hj; rfl
          · rfl
        right_inv := fun s ↦ by
          rcases s with ⟨⟨i, j⟩, hij⟩ | i
          · dsimp
            have hne : j.castSucc ≠ Fin.last k := fun h ↦
              (Nat.ne_of_lt j.isLt) (by simpa using congrArg Fin.val h)
            simp [hne]
          · dsimp; simp }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, mul_add, ih]
    cases k <;> simp
    ring

private lemma two_mul_card_fin_le (n : ℕ) :
    2 * Fintype.card {q : Fin n × Fin n // q.1 ≤ q.2} = n * (n + 1) := by
  let e : {q : Fin n × Fin n // q.1 ≤ q.2} ≃
      {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} :=
    { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨(a.castSucc, b.succ), Nat.lt_succ_of_le hab⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ ↦
        ⟨(⟨a.val, Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)⟩,
          ⟨b.val - 1, by omega⟩), Nat.le_sub_one_of_lt hab⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by ext <;> simp
      right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
        have hbpos : 0 < b.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hab
        ext <;> simp; omega }
  rw [Fintype.card_congr e, two_mul_card_fin_lt]
  simp [Nat.mul_comm]

private lemma card_pairIndex (m n : ℕ) :
    (Fintype.card (PairIndex m n) : ℤ) = (((n : ℤ) + m) ^ 2 + ((n : ℤ) - m)) / 2 := by
  have h2 : (2 : ℤ) * (Fintype.card (PairIndex m n) : ℤ) =
      ((n : ℤ) + m) ^ 2 + ((n : ℤ) - m) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hm := two_mul_card_fin_lt m
    have hn := two_mul_card_fin_le n
    have hmZ : (2 : ℤ) * (Fintype.card {p : Fin m × Fin m // p.1 < p.2} : ℤ) =
        (m : ℤ) * ((m : ℤ) - 1) := by
      cases m with
      | zero => simp
      | succ k => zify at hm; simpa using hm
    have hnZ : (2 : ℤ) * (Fintype.card {q : Fin n × Fin n // q.1 ≤ q.2} : ℤ) =
        (n : ℤ) * ((n : ℤ) + 1) := by
      zify at hn; exact hn
    push_cast
    linarith [show ((n : ℤ) + m) ^ 2 + ((n : ℤ) - m) =
      (m : ℤ) * ((m : ℤ) - 1) + (n : ℤ) * ((n : ℤ) + 1) + 2 * ((m : ℤ) * n) by ring]
  rw [← h2, Int.mul_ediv_cancel_left _ (by decide)]

/-- Every `SuperExteriorSquare K ℒ` over a finite-dimensional superspace of superdimension `(m | n)`
has dimension at most `((n + m)^2 + (n - m))/2`. -/
theorem finrank_superExteriorSquare_le {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] :
    (Module.finrank K (SuperExteriorSquare K ℒ) : ℤ) ≤
      (((Module.finrank K ↥(ℒ 1) : ℤ) + (Module.finrank K ↥(ℒ 0) : ℤ)) ^ 2 +
        ((Module.finrank K ↥(ℒ 1) : ℤ) - (Module.finrank K ↥(ℒ 0) : ℤ))) / 2 := by
  let m := Module.finrank K ↥(ℒ 0)
  let n := Module.finrank K ↥(ℒ 1)
  let b₀ : Module.Basis (Fin m) K ↥(ℒ 0) := Module.finBasis K ↥(ℒ 0)
  let b₁ : Module.Basis (Fin n) K ↥(ℒ 1) := Module.finBasis K ↥(ℒ 1)
  let g : PairIndex m n → SuperExteriorSquare K ℒ
    | Sum.inl ⟨p, _⟩ => superWedge ℒ (b₀ p.1 : L) (b₀ p.2 : L)
    | Sum.inr (Sum.inl ⟨q, _⟩) => superWedge ℒ (b₁ q.1 : L) (b₁ q.2 : L)
    | Sum.inr (Sum.inr p) => superWedge ℒ (b₀ p.1 : L) (b₁ p.2 : L)
  let f : (PairIndex m n → K) →ₗ[K] SuperExteriorSquare K ℒ := Fintype.linearCombination K g
  have hsurj : Function.Surjective f := by
    have hrange : LinearMap.range f = Submodule.span K (Set.range g) :=
      Fintype.range_linearCombination K g
    intro u
    change u ∈ LinearMap.range f
    rw [hrange]
    have hwedge : ∀ x y : L, superWedge ℒ x y ∈ Submodule.span K (Set.range g) := by
      have h00 : ∀ i j : Fin m,
          superWedge ℒ (b₀ i : L) (b₀ j : L) ∈ Submodule.span K (Set.range g) := by
        intro i j
        rcases lt_trichotomy i j with hij | rfl | hij
        · exact Submodule.subset_span ⟨Sum.inl ⟨(i, j), hij⟩, rfl⟩
        · rw [superWedge_self_even ℒ (b₀ i).2]; exact zero_mem _
        · rw [superWedge_skew ℒ (b₀ i).2 (b₀ j).2, koszulSign_zero_left, one_smul]
          exact neg_mem (Submodule.subset_span ⟨Sum.inl ⟨(j, i), hij⟩, rfl⟩)
      have h11 : ∀ a b : Fin n,
          superWedge ℒ (b₁ a : L) (b₁ b : L) ∈ Submodule.span K (Set.range g) := by
        intro a b
        rcases le_or_gt a b with hab | hba
        · exact Submodule.subset_span ⟨Sum.inr (Sum.inl ⟨(a, b), hab⟩), rfl⟩
        · rw [superWedge_skew ℒ (b₁ a).2 (b₁ b).2, koszulSign_one_one, Units.neg_smul,
            one_smul, neg_neg]
          exact Submodule.subset_span ⟨Sum.inr (Sum.inl ⟨(b, a), hba.le⟩), rfl⟩
      have h01 : ∀ i : Fin m, ∀ a : Fin n,
          superWedge ℒ (b₀ i : L) (b₁ a : L) ∈ Submodule.span K (Set.range g) := fun i a ↦
        Submodule.subset_span ⟨Sum.inr (Sum.inr (i, a)), rfl⟩
      have h10 : ∀ a : Fin n, ∀ i : Fin m,
          superWedge ℒ (b₁ a : L) (b₀ i : L) ∈ Submodule.span K (Set.range g) := fun a i ↦ by
        rw [superWedge_skew ℒ (b₁ a).2 (b₀ i).2, koszulSign_zero_right, one_smul]
        exact neg_mem (h01 i a)
      have hright : ∀ {x : L}, (∀ j : Fin m, superWedge ℒ x (b₀ j : L) ∈
            Submodule.span K (Set.range g)) →
          (∀ b : Fin n, superWedge ℒ x (b₁ b : L) ∈ Submodule.span K (Set.range g)) →
          ∀ y : L, superWedge ℒ x y ∈ Submodule.span K (Set.range g) := by
        intro x hx0 hx1 y
        rw [← proj_zero_add_proj_one ℒ y, map_add]
        have py0 : proj ℒ 0 y =
            ∑ j : Fin m, b₀.repr ⟨proj ℒ 0 y, proj_mem ℒ 0 y⟩ j • (b₀ j : L) := by
          have hy0 : (⟨proj ℒ 0 y, proj_mem ℒ 0 y⟩ : ↥(ℒ 0)) =
              ∑ j : Fin m, b₀.repr ⟨proj ℒ 0 y, proj_mem ℒ 0 y⟩ j • b₀ j :=
            (b₀.sum_repr _).symm
          simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hy0
        have py1 : proj ℒ 1 y =
            ∑ b : Fin n, b₁.repr ⟨proj ℒ 1 y, proj_mem ℒ 1 y⟩ b • (b₁ b : L) := by
          have hy1 : (⟨proj ℒ 1 y, proj_mem ℒ 1 y⟩ : ↥(ℒ 1)) =
              ∑ b : Fin n, b₁.repr ⟨proj ℒ 1 y, proj_mem ℒ 1 y⟩ b • b₁ b :=
            (b₁.sum_repr _).symm
          simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hy1
        rw [py0, py1, map_sum, map_sum]
        refine add_mem (Submodule.sum_mem _ fun j _ ↦ ?_) (Submodule.sum_mem _ fun b _ ↦ ?_)
        · rw [map_smul]; exact Submodule.smul_mem _ _ (hx0 j)
        · rw [map_smul]; exact Submodule.smul_mem _ _ (hx1 b)
      intro x y
      rw [← proj_zero_add_proj_one ℒ x, map_add, LinearMap.add_apply]
      have px0 : proj ℒ 0 x =
          ∑ i : Fin m, b₀.repr ⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩ i • (b₀ i : L) := by
        have hx0 : (⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩ : ↥(ℒ 0)) =
            ∑ i : Fin m, b₀.repr ⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩ i • b₀ i :=
          (b₀.sum_repr _).symm
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hx0
      have px1 : proj ℒ 1 x =
          ∑ a : Fin n, b₁.repr ⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩ a • (b₁ a : L) := by
        have hx1 : (⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩ : ↥(ℒ 1)) =
            ∑ a : Fin n, b₁.repr ⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩ a • b₁ a :=
          (b₁.sum_repr _).symm
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hx1
      rw [px0, px1, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
      refine add_mem (Submodule.sum_mem _ fun i _ ↦ ?_) (Submodule.sum_mem _ fun a _ ↦ ?_)
      · rw [map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (hright (h00 i) (h01 i) y)
      · rw [map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (hright (h10 a) (h11 a) y)
    obtain ⟨t, rfl⟩ := (superWedgeRel ℒ).mkQ_surjective u
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      rw [← superWedge_apply]
      exact hwedge x y
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  have hle := finrank_le_of_surjective f hsurj
  rw [Module.finrank_fintype_fun_eq_card] at hle
  exact (Int.ofNat_le.mpr hle).trans_eq (card_pairIndex m n)

/-- Theorem `t1.8` (`main.tex:103-105`, Nayak [11, Theorem 3.3]): for any finite-dimensional Lie
superalgebra `L` of superdimension `(m | n)`, `dim M(L) ≤ ((n + m)^2 + (n - m))/2`. -/
theorem theorem_1_8 {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] :
    (schurDim ℒ : ℤ) ≤
      (((Module.finrank K ↥(ℒ 1) : ℤ) + (Module.finrank K ↥(ℒ 0) : ℤ)) ^ 2 +
        ((Module.finrank K ↥(ℒ 1) : ℤ) - (Module.finrank K ↥(ℒ 0) : ℤ))) / 2 := by
  have h1 : (schurDim ℒ : ℤ) ≤ (Module.finrank K (SuperExteriorSquare K ℒ) : ℤ) := by
    rw [schurDim_def]
    exact Int.ofNat_le.mpr (Submodule.finrank_le _)
  exact h1.trans (finrank_superExteriorSquare_le ℒ)

/-- Non-negativity of `t(L)` (`main.tex:107-110`). -/
theorem tInvariant_nonneg {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] :
    0 ≤ tInvariant ℒ := by
  rw [tInvariant_def]
  linarith [theorem_1_8 ℒ]

/-- For an abelian Lie superalgebra of superdimension `(m | n)`, `SuperExteriorSquare K ℒ` has
dimension `((n + m)^2 + (n - m))/2`. -/
theorem finrank_superExteriorSquare_of_abelian {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] (hab : IsAbelianSubalgebra ℒ ⊤) :
    (Module.finrank K (SuperExteriorSquare K ℒ) : ℤ) =
      (((Module.finrank K ↥(ℒ 1) : ℤ) + (Module.finrank K ↥(ℒ 0) : ℤ)) ^ 2 +
        ((Module.finrank K ↥(ℒ 1) : ℤ) - (Module.finrank K ↥(ℒ 0) : ℤ))) / 2 := by
  refine le_antisymm (finrank_superExteriorSquare_le ℒ) ?_
  let m := Module.finrank K ↥(ℒ 0)
  let n := Module.finrank K ↥(ℒ 1)
  let b₀ : Module.Basis (Fin m) K ↥(ℒ 0) := Module.finBasis K ↥(ℒ 0)
  let b₁ : Module.Basis (Fin n) K ↥(ℒ 1) := Module.finBasis K ↥(ℒ 1)
  let c₀ : L →ₗ[K] (Fin m → K) :=
    b₀.equivFun.toLinearMap.comp ((proj ℒ 0).codRestrict (ℒ 0) fun x ↦ proj_mem ℒ 0 x)
  let c₁ : L →ₗ[K] (Fin n → K) :=
    b₁.equivFun.toLinearMap.comp ((proj ℒ 1).codRestrict (ℒ 1) fun x ↦ proj_mem ℒ 1 x)
  have hc₀_zero : ∀ {x : L}, x ∈ ℒ 1 → c₀ x = 0 := fun {x} hx ↦ by
    have hsub : ((proj ℒ 0).codRestrict (ℒ 0) fun z ↦ proj_mem ℒ 0 z) x = 0 :=
      Subtype.ext (proj_of_mem_ne ℒ hx (by decide))
    simp [c₀, hsub]
  have hc₁_zero : ∀ {x : L}, x ∈ ℒ 0 → c₁ x = 0 := fun {x} hx ↦ by
    have hsub : ((proj ℒ 1).codRestrict (ℒ 1) fun z ↦ proj_mem ℒ 1 z) x = 0 :=
      Subtype.ext (proj_of_mem_ne ℒ hx (by decide))
    simp [c₁, hsub]
  have hc₀_basis : ∀ i j : Fin m, c₀ (b₀ i : L) j = if i = j then 1 else 0 := fun i j ↦ by
    have hsub : ((proj ℒ 0).codRestrict (ℒ 0) fun z ↦ proj_mem ℒ 0 z) (b₀ i : L) = b₀ i :=
      Subtype.ext (proj_of_mem_same ℒ (b₀ i).2)
    change b₀.equivFun (((proj ℒ 0).codRestrict (ℒ 0) _) (b₀ i : L)) j = _
    simp [hsub]
  have hc₁_basis : ∀ a b : Fin n, c₁ (b₁ a : L) b = if a = b then 1 else 0 := fun a b ↦ by
    have hsub : ((proj ℒ 1).codRestrict (ℒ 1) fun z ↦ proj_mem ℒ 1 z) (b₁ a : L) = b₁ a :=
      Subtype.ext (proj_of_mem_same ℒ (b₁ a).2)
    change b₁.equivFun (((proj ℒ 1).codRestrict (ℒ 1) _) (b₁ a : L)) b = _
    simp [hsub]
  let eval : L → L → PairIndex m n → K := fun x y idx ↦ match idx with
    | Sum.inl ⟨p, _⟩ => c₀ x p.1 * c₀ y p.2 - c₀ x p.2 * c₀ y p.1
    | Sum.inr (Sum.inl ⟨q, _⟩) =>
      if q.1 = q.2 then c₁ x q.1 * c₁ y q.1
      else c₁ x q.1 * c₁ y q.2 + c₁ x q.2 * c₁ y q.1
    | Sum.inr (Sum.inr p) => c₀ x p.1 * c₁ y p.2 - c₀ y p.1 * c₁ x p.2
  let φ : L →ₗ[K] L →ₗ[K] (PairIndex m n → K) := LinearMap.mk₂ K eval
    (fun _ _ _ ↦ funext fun idx ↦ by
      rcases idx with ⟨p, _⟩ | ⟨q, _⟩ | p
      · dsimp [eval]; simp only [map_add, Pi.add_apply]; ring
      · dsimp [eval]; split_ifs <;> simp only [map_add, Pi.add_apply] <;> ring
      · dsimp [eval]; simp only [map_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ funext fun idx ↦ by
      rcases idx with ⟨p, _⟩ | ⟨q, _⟩ | p
      · dsimp [eval]; simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring
      · dsimp [eval]; split_ifs <;> simp only [map_smul, Pi.smul_apply, smul_eq_mul] <;> ring
      · dsimp [eval]; simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ funext fun idx ↦ by
      rcases idx with ⟨p, _⟩ | ⟨q, _⟩ | p
      · dsimp [eval]; simp only [map_add, Pi.add_apply]; ring
      · dsimp [eval]; split_ifs <;> simp only [map_add, Pi.add_apply] <;> ring
      · dsimp [eval]; simp only [map_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ funext fun idx ↦ by
      rcases idx with ⟨p, _⟩ | ⟨q, _⟩ | p
      · dsimp [eval]; simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring
      · dsimp [eval]; split_ifs <;> simp only [map_smul, Pi.smul_apply, smul_eq_mul] <;> ring
      · dsimp [eval]; simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring)
  have hskew : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
      φ x y = -(koszulSign i j • φ y x) := by
    intro i j x y hx hy
    ext idx
    change eval x y idx = -(koszulSign i j • eval y x idx)
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases idx with ⟨p, _⟩ | ⟨q, _⟩ | p
    · dsimp [eval]; simp only [koszulSign_zero_left, one_smul]; ring
    · dsimp [eval]; split_ifs <;> simp [hc₁_zero hx, hc₁_zero hy]
    · dsimp [eval]; simp [hc₁_zero hx, hc₁_zero hy]
    · dsimp [eval]; simp [hc₀_zero hy]
    · dsimp [eval]; split_ifs <;> simp [hc₁_zero hx]
    · dsimp [eval]; simp [hc₀_zero hy, hc₁_zero hx]
    · dsimp [eval]; simp [hc₀_zero hx]
    · dsimp [eval]; split_ifs <;> simp [hc₁_zero hy]
    · dsimp [eval]; simp [hc₀_zero hx, hc₁_zero hy]
    · dsimp [eval]; simp [hc₀_zero hx, hc₀_zero hy]
    · dsimp [eval]; split_ifs <;> simp [koszulSign_one_one, mul_comm]
    · dsimp [eval]; simp [hc₀_zero hx, hc₀_zero hy]
  have hself : ∀ ⦃x : L⦄, x ∈ ℒ 0 → φ x x = 0 := by
    intro x hx
    ext idx
    change eval x x idx = 0
    rcases idx with ⟨p, _⟩ | ⟨q, _⟩ | p
    · dsimp [eval]; ring
    · dsimp [eval]; split_ifs <;> simp [hc₁_zero hx]
    · dsimp [eval]; simp [hc₁_zero hx]
  have hjac : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄ (w : L), x ∈ ℒ i → y ∈ ℒ j →
      φ (LieSuperalgebra.bracket ℒ x y) w =
        φ x (LieSuperalgebra.bracket ℒ y w) -
          koszulSign i j • φ y (LieSuperalgebra.bracket ℒ x w) := by
    intro i j x y w _ _
    simp [hab x trivial y trivial, hab y trivial w trivial, hab x trivial w trivial]
  let ψ : SuperExteriorSquare K ℒ →ₗ[K] (PairIndex m n → K) :=
    SuperExteriorSquare.lift ℒ φ hskew hself hjac
  have hsurj : Function.Surjective ψ := by
    intro v
    have hbasis : ∀ idx : PairIndex m n, ∃ u : SuperExteriorSquare K ℒ,
        ψ u = Pi.single idx (1 : K) := by
      intro idx
      rcases idx with ⟨⟨i, j⟩, hij⟩ | ⟨⟨a, b⟩, hab'⟩ | ⟨i, a⟩
      · refine ⟨superWedge ℒ (b₀ i : L) (b₀ j : L), ?_⟩
        rw [SuperExteriorSquare.lift_superWedge]
        ext idx'
        change eval (b₀ i : L) (b₀ j : L) idx' =
          (Pi.single (Sum.inl ⟨(i, j), hij⟩) (1 : K) : PairIndex m n → K) idx'
        rcases idx' with ⟨⟨i', j'⟩, hij'⟩ | ⟨⟨a', b'⟩, _⟩ | ⟨i', a'⟩
        · dsimp [eval]
          rw [hc₀_basis i i', hc₀_basis j j', hc₀_basis i j', hc₀_basis j i']
          by_cases h1 : i = i' ∧ j = j'
          · rcases h1 with ⟨rfl, rfl⟩
            simp [ne_of_lt hij]
          · rw [Pi.single_eq_of_ne (by
              intro heq; apply h1
              have hpair := congrArg Subtype.val (Sum.inl.inj heq)
              exact ⟨(congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩)]
            have hfst : (if i = i' then (1 : K) else 0) * (if j = j' then 1 else 0) = 0 := by
              by_cases hi : i = i'
              · have hj : j ≠ j' := fun h ↦ h1 ⟨hi, h⟩
                simp [hj]
              · simp [hi]
            have hsnd : (if i = j' then (1 : K) else 0) * (if j = i' then 1 else 0) = 0 := by
              by_cases hij1 : i = j'
              · have hji1 : j ≠ i' := fun h ↦
                  lt_irrefl i (((hij.trans (h ▸ hij')).trans_eq hij1.symm))
                simp [hji1]
              · simp [hij1]
            rw [hfst, hsnd, sub_self]
        · dsimp [eval]; split_ifs <;> simp [hc₁_zero (b₀ i).2, hc₁_zero (b₀ j).2]
        · dsimp [eval]; simp [hc₁_zero (b₀ i).2, hc₁_zero (b₀ j).2]
      · refine ⟨superWedge ℒ (b₁ a : L) (b₁ b : L), ?_⟩
        rw [SuperExteriorSquare.lift_superWedge]
        ext idx'
        change eval (b₁ a : L) (b₁ b : L) idx' =
          (Pi.single (Sum.inr (Sum.inl ⟨(a, b), hab'⟩)) (1 : K) : PairIndex m n → K) idx'
        rcases idx' with ⟨⟨i', j'⟩, _⟩ | ⟨⟨a', b'⟩, ha'b'⟩ | ⟨i', a'⟩
        · dsimp [eval]; simp [hc₀_zero (b₁ a).2, hc₀_zero (b₁ b).2]
        · dsimp [eval]
          rw [hc₁_basis a a', hc₁_basis b b', hc₁_basis a b', hc₁_basis b a']
          by_cases h1 : a = a' ∧ b = b'
          · rcases h1 with ⟨rfl, rfl⟩
            simp only [Pi.single_eq_same]
            by_cases heq : a = b
            · subst heq; simp
            · have hne : b ≠ a := Ne.symm heq
              simp [heq, hne]
          · rw [Pi.single_eq_of_ne (by
              intro heq; apply h1
              have hpair := congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj heq))
              exact ⟨(congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩)]
            by_cases heq : a' = b'
            · subst heq
              simp only [↓reduceIte]
              by_cases ha : a = a'
              · have hb : b ≠ a' := fun h ↦ h1 ⟨ha, h⟩
                simp [ha, hb]
              · simp [ha]
            · simp only [heq, ↓reduceIte]
              have hlt : a' < b' := lt_of_le_of_ne ha'b' heq
              have hfst : (if a = a' then (1 : K) else 0) * (if b = b' then 1 else 0) = 0 := by
                by_cases ha : a = a'
                · have hb : b ≠ b' := fun h ↦ h1 ⟨ha, h⟩
                  simp [ha, hb]
                · simp [ha]
              have hsnd : (if a = b' then (1 : K) else 0) * (if b = a' then 1 else 0) = 0 := by
                by_cases hab1 : a = b'
                · have hba1 : b ≠ a' := fun h ↦
                    not_le_of_gt (hab1 ▸ hlt) (hab'.trans h.le)
                  simp [hab1, hba1]
                · simp [hab1]
              rw [hfst, hsnd, add_zero]
        · dsimp [eval]; simp [hc₀_zero (b₁ a).2, hc₀_zero (b₁ b).2]
      · refine ⟨superWedge ℒ (b₀ i : L) (b₁ a : L), ?_⟩
        rw [SuperExteriorSquare.lift_superWedge]
        ext idx'
        change eval (b₀ i : L) (b₁ a : L) idx' =
          (Pi.single (Sum.inr (Sum.inr (i, a))) (1 : K) : PairIndex m n → K) idx'
        rcases idx' with ⟨⟨i', j'⟩, _⟩ | ⟨⟨a', b'⟩, _⟩ | ⟨i', a'⟩
        · dsimp [eval]; simp [hc₀_zero (b₁ a).2]
        · dsimp [eval]; split_ifs <;> simp [hc₁_zero (b₀ i).2]
        · dsimp [eval]
          rw [hc₀_basis i i', hc₁_basis a a', hc₀_zero (b₁ a).2, hc₁_zero (b₀ i).2]
          by_cases h1 : i = i' ∧ a = a'
          · rcases h1 with ⟨rfl, rfl⟩; simp
          · rw [Pi.single_eq_of_ne (by
              intro heq; apply h1
              have hpair := Sum.inr.inj (Sum.inr.inj heq)
              exact ⟨(congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩)]
            by_cases hi : i = i'
            · have ha : a ≠ a' := fun h ↦ h1 ⟨hi, h⟩
              simp [ha]
            · simp [hi]
    choose u hu using hbasis
    refine ⟨∑ idx : PairIndex m n, v idx • u idx, ?_⟩
    rw [map_sum]
    ext idx
    simp only [map_smul, hu, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hge := finrank_le_of_surjective ψ hsurj
  rw [Module.finrank_fintype_fun_eq_card] at hge
  exact (card_pairIndex m n).symm.trans_le (Int.ofNat_le.mpr hge)

/-- Theorem `t1.9` (`main.tex:112-118`, Nayak [11, Theorem 3.4]): equality holds in `t1.8` iff
`L` is abelian. -/
theorem theorem_1_9 {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] :
    (schurDim ℒ : ℤ) =
        (((Module.finrank K ↥(ℒ 1) : ℤ) + (Module.finrank K ↥(ℒ 0) : ℤ)) ^ 2 +
          ((Module.finrank K ↥(ℒ 1) : ℤ) - (Module.finrank K ↥(ℒ 0) : ℤ))) / 2 ↔
      IsAbelianSubalgebra ℒ ⊤ := by
  constructor
  · intro heq
    have hsum := finrank_derivedSubmodule_add_schurDim ℒ
    have hle := finrank_superExteriorSquare_le ℒ
    have hder0 : Module.finrank K ↥(derivedSubmodule ℒ) = 0 := by
      omega
    have hbot : derivedSubmodule ℒ = ⊥ := Submodule.finrank_eq_zero.mp hder0
    intro x _ y _
    exact (Submodule.mem_bot K).mp (hbot ▸ bracket_mem_derivedSubmodule ℒ x y)
  · intro hab
    have hkap : exteriorKappa ℒ = 0 := SuperExteriorSquare.ext fun x y ↦ by
      rw [exteriorKappa_superWedge, hab x trivial y trivial, LinearMap.zero_apply]
    have hmul : SchurMultiplier K ℒ = ⊤ := by
      rw [schurMultiplier_def, hkap, LinearMap.ker_zero]
    rw [schurDim_def, hmul, finrank_top]
    exact finrank_superExteriorSquare_of_abelian ℒ hab

/-- Corollary to `t1.9` (`main.tex:120`): `t(L) = 0 ↔ L` is abelian. -/
theorem tInvariant_eq_zero_iff {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] :
    tInvariant ℒ = 0 ↔ IsAbelianSubalgebra ℒ ⊤ := by
  rw [tInvariant_def, sub_eq_zero, eq_comm]
  exact theorem_1_9 ℒ

end Theorems18And19

end Papers.arxiv_2309_05415
