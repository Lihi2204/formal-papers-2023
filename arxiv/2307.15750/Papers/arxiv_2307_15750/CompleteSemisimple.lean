module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Di Bartolo, Gianmarco La Rosa,
   "Biderivations of complete Lie algebras", arXiv:2307.15750, https://arxiv.org/abs/2307.15750,
   DOI: https://doi.org/10.1142/s0219498825500161. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15750.Defs
public import PaperLib.Algebra.Lie.SimpleBiderivation
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Biderivations of Complete and Complex Semisimple Lie Algebras

This module formalizes the characterization of Lie biderivations of complete Lie algebras via
pairs of endomorphisms, the uniqueness and scalar-multiple reduction lemmas, the classification of
biderivations of finite-dimensional complex simple and semisimple Lie algebras, the matricial
direct-sum decomposition `V = V⁺ ⊕ V⁻` for complete Lie algebras, and its specialization to
complex semisimple Lie algebras (`V⁺ = 0`, `BiDer(L) ≃ V⁻ ≃ ℂᵗ`), together with a concrete
non-vacuity witness on `sl₂(ℂ) × sl₂(ℂ)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_15750

open scoped Matrix

/-! ### Biderivations of Complete Lie Algebras -/

section CompleteBiderivations

private theorem lieDerivation_ad_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) :
    LieDerivation.ad R L x y = ⁅x, y⁆ := by
  simp

private theorem eq_zero_of_center_eq_bot_left {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (hZ : LieAlgebra.center R L = ⊥) {u : L} (hu : ∀ y : L, ⁅u, y⁆ = 0) :
    u = 0 := by
  have hmem : u ∈ LieAlgebra.center R L := by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro y
    rw [← lie_skew, hu y, neg_zero]
  rwa [hZ, LieSubmodule.mem_bot] at hmem

private theorem eq_zero_of_center_eq_bot_right {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (hZ : LieAlgebra.center R L = ⊥) {u : L} (hu : ∀ x : L, ⁅x, u⁆ = 0) :
    u = 0 := by
  have hmem : u ∈ LieAlgebra.center R L := by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    exact hu
  rwa [hZ, LieSubmodule.mem_bot] at hmem

/-- A bilinear map represented simultaneously by left and right brackets with linear endomorphisms
is a Lie biderivation. -/
theorem isBiderivation_of_end_pair {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {B : L →ₗ[R] L →ₗ[R] L} {φ ψ : L →ₗ[R] L}
    (h : ∀ x y : L, B x y = ⁅φ x, y⁆ ∧ B x y = ⁅x, ψ y⁆) :
    LieAlgebra.IsBiderivation B := by
  rw [LieAlgebra.isBiderivation_iff]
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [(h x ⁅y, z⁆).1, (h x y).1, (h x z).1, lie_lie, sub_add_cancel]
  · rw [(h ⁅x, y⁆ z).2, (h x z).2, (h y z).2]
    calc
      ⁅⁅x, y⁆, ψ z⁆ = ⁅x, ⁅y, ψ z⁆⁆ - ⁅y, ⁅x, ψ z⁆⁆ := lie_lie x y (ψ z)
      _ = ⁅x, ⁅y, ψ z⁆⁆ + ⁅⁅x, ψ z⁆, y⁆ := by rw [sub_eq_add_neg, lie_skew]
      _ = ⁅⁅x, ψ z⁆, y⁆ + ⁅x, ⁅y, ψ z⁆⁆ := add_comm _ _

/-- In a complete Lie algebra, a linear endomorphism `φ` is uniquely determined by the bilinear
map `(x, y) ↦ ⁅φ x, y⁆`. -/
theorem complete_end_unique_left {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (hcomp : LieAlgebra.IsComplete R L) {φ₁ φ₂ : L →ₗ[R] L}
    (h : ∀ x y : L, ⁅φ₁ x, y⁆ = ⁅φ₂ x, y⁆) :
    φ₁ = φ₂ := by
  ext x
  exact sub_eq_zero.mp <| eq_zero_of_center_eq_bot_left hcomp.center_eq_bot fun y ↦ by
    rw [sub_lie, h x y, sub_self]

/-- In a complete Lie algebra, a linear endomorphism `ψ` is uniquely determined by the bilinear
map `(x, y) ↦ ⁅x, ψ y⁆`. -/
theorem complete_end_unique_right {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (hcomp : LieAlgebra.IsComplete R L) {ψ₁ ψ₂ : L →ₗ[R] L}
    (h : ∀ x y : L, ⁅x, ψ₁ y⁆ = ⁅x, ψ₂ y⁆) :
    ψ₁ = ψ₂ := by
  ext y
  exact sub_eq_zero.mp <| eq_zero_of_center_eq_bot_right hcomp.center_eq_bot fun x ↦ by
    rw [lie_sub, h x y, sub_self]

/-- A bilinear map on a complete Lie algebra over a field is a Lie biderivation if and only if it
is represented by a pair of endomorphisms `(φ, ψ)` with `B x y = ⁅φ x, y⁆ = ⁅x, ψ y⁆`. -/
theorem prop_3_1_complete_biderivation_iff {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (hcomp : LieAlgebra.IsComplete F L) (B : L →ₗ[F] L →ₗ[F] L) :
    LieAlgebra.IsBiderivation B ↔
      ∃ φ ψ : L →ₗ[F] L, ∀ x y : L, B x y = ⁅φ x, y⁆ ∧ B x y = ⁅x, ψ y⁆ := by
  constructor
  · intro hB
    have hL : ∀ x : L, ∃ u : L, ∀ y : L, B x y = ⁅u, y⁆ := fun x ↦ by
      obtain ⟨u, hu⟩ := hcomp.ad_surjective (hB.toLieDerivationLeft x)
      refine ⟨u, fun y ↦ ?_⟩
      have hy := congrArg (fun D : LieDerivation F L L ↦ D y) hu
      rw [lieDerivation_ad_apply, LieAlgebra.IsBiderivation.toLieDerivationLeft_apply] at hy
      exact hy.symm
    have hR : ∀ y : L, ∃ v : L, ∀ x : L, B x y = ⁅x, v⁆ := fun y ↦ by
      obtain ⟨w, hw⟩ := hcomp.ad_surjective (toLieDerivationRight hB y)
      refine ⟨-w, fun x ↦ ?_⟩
      have hx := congrArg (fun D : LieDerivation F L L ↦ D x) hw
      rw [lieDerivation_ad_apply, toLieDerivationRight_apply] at hx
      rw [lie_neg, ← lie_skew, neg_neg, hx]
    let φFun : L → L := fun x ↦ Classical.choose (hL x)
    have hφFun : ∀ x y : L, B x y = ⁅φFun x, y⁆ := fun x ↦ Classical.choose_spec (hL x)
    let ψFun : L → L := fun y ↦ Classical.choose (hR y)
    have hψFun : ∀ x y : L, B x y = ⁅x, ψFun y⁆ := fun x y ↦ Classical.choose_spec (hR y) x
    let φ : L →ₗ[F] L :=
      { toFun := φFun
        map_add' := fun x₁ x₂ ↦ sub_eq_zero.mp <|
          eq_zero_of_center_eq_bot_left hcomp.center_eq_bot fun t ↦ by
            rw [sub_lie, add_lie, ← hφFun (x₁ + x₂) t, ← hφFun x₁ t, ← hφFun x₂ t, map_add,
              LinearMap.add_apply, sub_self]
        map_smul' := fun c x ↦ sub_eq_zero.mp <|
          eq_zero_of_center_eq_bot_left hcomp.center_eq_bot fun t ↦ by
            rw [sub_lie, smul_lie, ← hφFun (c • x) t, ← hφFun x t, map_smul,
              LinearMap.smul_apply, RingHom.id_apply, sub_self] }
    let ψ : L →ₗ[F] L :=
      { toFun := ψFun
        map_add' := fun y₁ y₂ ↦ sub_eq_zero.mp <|
          eq_zero_of_center_eq_bot_right hcomp.center_eq_bot fun t ↦ by
            rw [lie_sub, lie_add, ← hψFun t (y₁ + y₂), ← hψFun t y₁, ← hψFun t y₂, map_add,
              sub_self]
        map_smul' := fun c y ↦ sub_eq_zero.mp <|
          eq_zero_of_center_eq_bot_right hcomp.center_eq_bot fun t ↦ by
            rw [lie_sub, lie_smul, ← hψFun t (c • y), ← hψFun t y, map_smul,
              RingHom.id_apply, sub_self] }
    exact ⟨φ, ψ, fun x y ↦ ⟨hφFun x y, hψFun x y⟩⟩
  · rintro ⟨φ, ψ, h⟩
    exact isBiderivation_of_end_pair h

/-- If `(φ, ψ)` represents a biderivation of a complete Lie algebra and `φ` is a scalar multiple
of the identity, then `φ = ψ`. -/
theorem lem_3_2_complete_scalar_eq {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (hcomp : LieAlgebra.IsComplete F L) {φ ψ : L →ₗ[F] L} {lam : F}
    (hpair : ∀ x y : L, ⁅φ x, y⁆ = ⁅x, ψ y⁆) (hφ : φ = lam • LinearMap.id) :
    φ = ψ := by
  refine complete_end_unique_right hcomp fun x y ↦ ?_
  calc
    ⁅x, φ y⁆ = ⁅x, lam • y⁆ := by rw [hφ]; rfl
    _ = lam • ⁅x, y⁆ := lie_smul lam x y
    _ = ⁅lam • x, y⁆ := (smul_lie lam x y).symm
    _ = ⁅φ x, y⁆ := by rw [hφ]; rfl
    _ = ⁅x, ψ y⁆ := hpair x y

/-- Every Lie biderivation of a finite-dimensional complex simple Lie algebra is inner. -/
theorem thm_3_3_tang {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    [LieAlgebra.IsSimple ℂ L] (B : L →ₗ[ℂ] L →ₗ[ℂ] L) :
    LieAlgebra.IsBiderivation B ↔ ∃ lam : ℂ, ∀ x y : L, B x y = lam • ⁅x, y⁆ := by
  rw [LieAlgebra.IsSimple.isBiderivation_iff_exists_innerBiderivation]
  refine exists_congr fun lam ↦ ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · rw [h, LieAlgebra.innerBiderivation_apply]
  · ext x y
    rw [h x y, LieAlgebra.innerBiderivation_apply]

end CompleteBiderivations

/-! ### Matrix Bridge and Complex Semisimple Biderivations -/

section MatrixBridge

/-- The endomorphism-pair condition `⁅φ x, y⁆ = ⁅x, ψ y⁆` is equivalent in a finite basis to
the matrix intertwining equations `(toMatrix b b φ)ᵀ * A_k = A_k * toMatrix b b ψ`. -/
theorem end_pair_iff_matrix_comm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}
    (b : Module.Basis (Fin n) R L) (φ ψ : L →ₗ[R] L) :
    (∀ x y : L, ⁅φ x, y⁆ = ⁅x, ψ y⁆) ↔
      ∀ k : Fin n,
        (LinearMap.toMatrix b b φ)ᵀ * structureMatrix b k =
          structureMatrix b k * LinearMap.toMatrix b b ψ := by
  have hLHS : ∀ i j k : Fin n,
      b.repr ⁅φ (b i), b j⁆ k =
        ((LinearMap.toMatrix b b φ)ᵀ * structureMatrix b k) i j := fun i j k ↦ by
    have hφ : φ (b i) = ∑ l : Fin n, LinearMap.toMatrix b b φ l i • b l := by
      conv_lhs => rw [← b.sum_repr (φ (b i))]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [LinearMap.toMatrix_apply]
    change (b.coord k) ⁅φ (b i), b j⁆ = _
    rw [hφ, sum_lie, map_sum]
    simp only [smul_lie, map_smul, smul_eq_mul, Module.Basis.coord_apply,
      Matrix.mul_apply, Matrix.transpose_apply, structureMatrix_apply, structureConst_def]
  have hRHS : ∀ i j k : Fin n,
      b.repr ⁅b i, ψ (b j)⁆ k =
        (structureMatrix b k * LinearMap.toMatrix b b ψ) i j := fun i j k ↦ by
    have hψ : ψ (b j) = ∑ l : Fin n, LinearMap.toMatrix b b ψ l j • b l := by
      conv_lhs => rw [← b.sum_repr (ψ (b j))]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [LinearMap.toMatrix_apply]
    change (b.coord k) ⁅b i, ψ (b j)⁆ = _
    rw [hψ, lie_sum, map_sum]
    simp only [lie_smul, map_smul, smul_eq_mul, Module.Basis.coord_apply,
      Matrix.mul_apply, structureMatrix_apply, structureConst_def, mul_comm]
  constructor
  · intro h k
    ext i j
    rw [← hLHS i j k, ← hRHS i j k, h (b i) (b j)]
  · intro h x y
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, sum_lie, lie_sum, smul_lie, lie_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    apply b.repr.injective
    ext k
    rw [hLHS i j k, hRHS i j k, h k]

end MatrixBridge

section SemisimpleBiderivations

private theorem lie_eq_zero_of_isInternal_ne {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {t : ℕ} {I : Fin t → LieIdeal R L}
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule)) {i j : Fin t} (hij : i ≠ j)
    {x y : L} (hx : x ∈ I i) (hy : y ∈ I j) :
    ⁅x, y⁆ = 0 := by
  have hdisj : Disjoint (I i).toSubmodule (I j).toSubmodule :=
    hInt.submodule_iSupIndep.pairwiseDisjoint hij
  have hmemI : ⁅x, y⁆ ∈ (I i).toSubmodule := by
    rw [LieSubmodule.mem_toSubmodule, ← lie_skew]
    exact (I i).neg_mem ((I i).lie_mem hx)
  have hmemJ : ⁅x, y⁆ ∈ (I j).toSubmodule := (I j).lie_mem hy
  simpa using hdisj.le_bot ⟨hmemI, hmemJ⟩

private noncomputable def internalDirectSumEquivPi {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {t : ℕ} {I : Fin t → LieIdeal R L}
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule)) :
    L ≃ₗ[R] (∀ i : Fin t, I i) :=
  ((DirectSum.linearEquivFunOnFintype R (Fin t) (fun i ↦ I i)).symm.trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i ↦ (I i).toSubmodule)) hInt)).symm

private theorem internalDirectSumEquivPi_symm_apply {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {t : ℕ} {I : Fin t → LieIdeal R L}
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule)) (f : ∀ i : Fin t, I i) :
    (internalDirectSumEquivPi hInt).symm f = ∑ i : Fin t, (f i : L) := by
  change DirectSum.coeLinearMap (fun i ↦ (I i).toSubmodule)
      ((DirectSum.linearEquivFunOnFintype R (Fin t) (fun i ↦ I i)).symm f) =
    ∑ i : Fin t, (f i : L)
  have hsum : (DirectSum.linearEquivFunOnFintype R (Fin t) (fun i ↦ I i)).symm f =
      ∑ i : Fin t, DirectSum.of (fun i ↦ I i) i (f i) := by
    apply (DirectSum.linearEquivFunOnFintype R (Fin t) (fun i ↦ I i)).injective
    funext j
    rw [LinearEquiv.apply_symm_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact DirectSum.of_eq_of_ne (β := fun i ↦ I i) i j (f i) hij.symm
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    DirectSum.coeLinearMap_of (fun i ↦ (I i).toSubmodule) i (f i)

private theorem sum_internalDirectSumEquivPi {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {t : ℕ} {I : Fin t → LieIdeal R L}
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule)) (x : L) :
    ∑ i : Fin t, (internalDirectSumEquivPi hInt x i : L) = x := by
  rw [← internalDirectSumEquivPi_symm_apply hInt, LinearEquiv.symm_apply_apply]

private theorem internalDirectSumEquivPi_coe {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {t : ℕ} {I : Fin t → LieIdeal R L}
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule)) (i : Fin t) (x : I i) :
    internalDirectSumEquivPi hInt (x : L) = Pi.single i x := by
  apply (internalDirectSumEquivPi hInt).symm.injective
  rw [LinearEquiv.symm_apply_apply, internalDirectSumEquivPi_symm_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem isCharacteristic_of_isSimple_ideal {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (J : LieIdeal R L) (hJ : LieAlgebra.IsSimple R J) :
    J.IsCharacteristic := by
  have hder : LieAlgebra.derivedSeries R J 1 = ⊤ := by
    rcases hJ.eq_bot_or_eq_top (LieAlgebra.derivedSeries R J 1) with hbot | htop
    · exfalso
      apply hJ.non_abelian
      refine ⟨fun x y ↦ ?_⟩
      have hmem : ⁅x, y⁆ ∈ LieAlgebra.derivedSeries R J 1 := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie (by trivial) (by trivial)
      rwa [hbot, LieSubmodule.mem_bot] at hmem
    · exact htop
  rw [LieIdeal.isCharacteristic_iff]
  intro D x hx
  have hx' : (⟨x, hx⟩ : J) ∈ LieAlgebra.derivedSeries R J 1 := by
    rw [hder]
    trivial
  let S : LieIdeal R J :=
    { toSubmodule := Submodule.comap J.incl.toLinearMap
        (Submodule.comap D.toLinearMap J.toSubmodule)
      lie_mem := fun {a b} hb ↦ by
        change D ⁅(a : L), (b : L)⁆ ∈ J
        have hleib := D.leibniz' (a : L) (b : L)
        change D ⁅(a : L), (b : L)⁆ = ⁅(a : L), D (b : L)⁆ - ⁅(b : L), D (a : L)⁆ at hleib
        rw [hleib]
        exact J.sub_mem (J.lie_mem hb)
          (by rw [← lie_skew]; exact J.neg_mem (J.lie_mem b.2)) }
  have hle : LieAlgebra.derivedSeries R J 1 ≤ S := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro a _ b _
    change D ⁅(a : L), (b : L)⁆ ∈ J
    have hleib := D.leibniz' (a : L) (b : L)
    change D ⁅(a : L), (b : L)⁆ = ⁅(a : L), D (b : L)⁆ - ⁅(b : L), D (a : L)⁆ at hleib
    rw [hleib]
    exact J.sub_mem (by rw [← lie_skew]; exact J.neg_mem (J.lie_mem a.2))
      (by rw [← lie_skew]; exact J.neg_mem (J.lie_mem b.2))
  exact hle hx'

/-- A finite-dimensional complex Lie algebra decomposing as an internal direct sum of simple
ideals is complete. -/
theorem isComplete_of_internalDirectSum_isSimple {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] {t : ℕ} {I : Fin t → LieIdeal ℂ L}
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i)) :
    LieAlgebra.IsComplete ℂ L := by
  have hCompI : ∀ i : Fin t, LieAlgebra.IsComplete ℂ (I i) := fun i ↦ by
    have _ : LieAlgebra.IsSimple ℂ (I i) := hSimple i
    have _ : Module.Finite ℂ (I i) :=
      Module.Finite.of_injective (I i).incl.toLinearMap Subtype.val_injective
    exact LieAlgebra.IsComplete.of_isSemisimple
  rw [LieAlgebra.isComplete_iff]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro z hz
    rw [LieSubmodule.mem_bot, ← sum_internalDirectSumEquivPi hInt z]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hzi : internalDirectSumEquivPi hInt z i = 0 := by
      refine eq_zero_of_center_eq_bot_right (hCompI i).center_eq_bot fun y ↦ Subtype.ext ?_
      have hzy : ⁅(y : L), z⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℂ L L z).mp hz (y : L)
      rw [← sum_internalDirectSumEquivPi hInt z, lie_sum, Finset.sum_eq_single i] at hzy
      · exact hzy
      · intro j _ hji
        exact lie_eq_zero_of_isInternal_ne hInt hji.symm y.2
          (internalDirectSumEquivPi hInt z j).2
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp [hzi]
  · intro D
    have hChar : ∀ i : Fin t, (I i).IsCharacteristic := fun i ↦
      isCharacteristic_of_isSimple_ideal (I i) (hSimple i)
    have hExist : ∀ i : Fin t, ∃ u : I i,
        LieDerivation.ad ℂ (I i) u =
          @LieDerivation.restrictCharacteristic ℂ L _ _ _ (I i) (hChar i) D := fun i ↦
      (hCompI i).ad_surjective _
    let u : ∀ i : Fin t, I i := fun i ↦ Classical.choose (hExist i)
    have hu : ∀ i : Fin t, LieDerivation.ad ℂ (I i) (u i) =
        @LieDerivation.restrictCharacteristic ℂ L _ _ _ (I i) (hChar i) D := fun i ↦
      Classical.choose_spec (hExist i)
    refine ⟨∑ i : Fin t, (u i : L), ?_⟩
    ext x
    rw [lieDerivation_ad_apply]
    conv_lhs => rw [← sum_internalDirectSumEquivPi hInt x]
    conv_rhs => rw [← sum_internalDirectSumEquivPi hInt x]
    rw [sum_lie, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lie_sum, Finset.sum_eq_single i]
    · have h1 := congrArg (fun d : LieDerivation ℂ (I i) (I i) ↦
        ((d (internalDirectSumEquivPi hInt x i) : I i) : L)) (hu i)
      rw [lieDerivation_ad_apply, LieDerivation.coe_restrictCharacteristic_apply] at h1
      exact h1
    · intro j _ hji
      exact lie_eq_zero_of_isInternal_ne hInt hji.symm (u i).2
        (internalDirectSumEquivPi hInt x j).2
    · intro hi
      exact absurd (Finset.mem_univ i) hi

private theorem semisimple_end_pair_exists_scalars {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] {t : ℕ} {I : Fin t → LieIdeal ℂ L}
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i))
    {φ ψ : L →ₗ[ℂ] L} (hpair : ∀ x y : L, ⁅φ x, y⁆ = ⁅x, ψ y⁆) :
    ∃ lam : Fin t → ℂ,
      ∀ i : Fin t, ∀ x : I i, φ (x : L) = lam i • (x : L) ∧ ψ (x : L) = lam i • (x : L) := by
  have hCompI : ∀ i : Fin t, LieAlgebra.IsComplete ℂ (I i) := fun i ↦ by
    have _ : LieAlgebra.IsSimple ℂ (I i) := hSimple i
    have _ : Module.Finite ℂ (I i) :=
      Module.Finite.of_injective (I i).incl.toLinearMap Subtype.val_injective
    exact LieAlgebra.IsComplete.of_isSemisimple
  have hφ_mem : ∀ i : Fin t, ∀ x : I i, φ (x : L) ∈ I i := fun i x ↦ by
    rw [← sum_internalDirectSumEquivPi hInt (φ (x : L)), Finset.sum_eq_single i]
    · exact (internalDirectSumEquivPi hInt (φ (x : L)) i).2
    · intro j _ hji
      have hzero : internalDirectSumEquivPi hInt (φ (x : L)) j = 0 := by
        refine eq_zero_of_center_eq_bot_left (hCompI j).center_eq_bot fun y ↦ Subtype.ext ?_
        have hbr : ⁅φ (x : L), (y : L)⁆ = 0 := by
          have hI : ⁅φ (x : L), (y : L)⁆ ∈ (I i).toSubmodule := by
            rw [hpair, LieSubmodule.mem_toSubmodule, ← lie_skew]
            exact (I i).neg_mem ((I i).lie_mem x.2)
          have hJ : ⁅φ (x : L), (y : L)⁆ ∈ (I j).toSubmodule := (I j).lie_mem y.2
          simpa using (hInt.submodule_iSupIndep.pairwiseDisjoint hji.symm).le_bot ⟨hI, hJ⟩
        rw [← sum_internalDirectSumEquivPi hInt (φ (x : L)), sum_lie,
          Finset.sum_eq_single j] at hbr
        · exact hbr
        · intro k _ hkj
          exact lie_eq_zero_of_isInternal_ne hInt hkj
            (internalDirectSumEquivPi hInt (φ (x : L)) k).2 y.2
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      simp [hzero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hψ_mem : ∀ i : Fin t, ∀ y : I i, ψ (y : L) ∈ I i := fun i y ↦ by
    rw [← sum_internalDirectSumEquivPi hInt (ψ (y : L)), Finset.sum_eq_single i]
    · exact (internalDirectSumEquivPi hInt (ψ (y : L)) i).2
    · intro j _ hji
      have hzero : internalDirectSumEquivPi hInt (ψ (y : L)) j = 0 := by
        refine eq_zero_of_center_eq_bot_right (hCompI j).center_eq_bot fun x ↦ Subtype.ext ?_
        have hbr : ⁅(x : L), ψ (y : L)⁆ = 0 := by
          have hI : ⁅(x : L), ψ (y : L)⁆ ∈ (I i).toSubmodule := by
            rw [← hpair]
            exact (I i).lie_mem y.2
          have hJ : ⁅(x : L), ψ (y : L)⁆ ∈ (I j).toSubmodule := by
            rw [LieSubmodule.mem_toSubmodule, ← lie_skew]
            exact (I j).neg_mem ((I j).lie_mem x.2)
          simpa using (hInt.submodule_iSupIndep.pairwiseDisjoint hji.symm).le_bot ⟨hI, hJ⟩
        rw [← sum_internalDirectSumEquivPi hInt (ψ (y : L)), lie_sum,
          Finset.sum_eq_single j] at hbr
        · exact hbr
        · intro k _ hkj
          exact lie_eq_zero_of_isInternal_ne hInt hkj.symm x.2
            (internalDirectSumEquivPi hInt (ψ (y : L)) k).2
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      simp [hzero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hScalar : ∀ i : Fin t, ∃ lam : ℂ,
      ∀ x : I i, φ (x : L) = lam • (x : L) ∧ ψ (x : L) = lam • (x : L) := fun i ↦ by
    have _ : LieAlgebra.IsSimple ℂ (I i) := hSimple i
    have _ : Module.Finite ℂ (I i) :=
      Module.Finite.of_injective (I i).incl.toLinearMap Subtype.val_injective
    let φi : I i →ₗ[ℂ] I i :=
      { toFun := fun x ↦ ⟨φ (x : L), hφ_mem i x⟩
        map_add' := fun x y ↦ Subtype.ext (map_add φ _ _)
        map_smul' := fun c x ↦ Subtype.ext (map_smul φ c _) }
    let ψi : I i →ₗ[ℂ] I i :=
      { toFun := fun y ↦ ⟨ψ (y : L), hψ_mem i y⟩
        map_add' := fun x y ↦ Subtype.ext (map_add ψ _ _)
        map_smul' := fun c x ↦ Subtype.ext (map_smul ψ c _) }
    have hpair_i : ∀ x y : I i, ⁅φi x, y⁆ = ⁅x, ψi y⁆ := fun x y ↦
      Subtype.ext (hpair (x : L) (y : L))
    let Bi : I i →ₗ[ℂ] I i →ₗ[ℂ] I i :=
      LinearMap.mk₂ ℂ (fun x y ↦ ⁅φi x, y⁆)
        (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
        (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
    have hBi : LieAlgebra.IsBiderivation Bi :=
      isBiderivation_of_end_pair (φ := φi) (ψ := ψi) fun x y ↦
        ⟨rfl, by simpa [Bi] using hpair_i x y⟩
    obtain ⟨lam, hlam⟩ := (thm_3_3_tang Bi).mp hBi
    have hφi : φi = lam • LinearMap.id :=
      complete_end_unique_left (hCompI i) fun x y ↦ by
        change Bi x y = ⁅lam • x, y⁆
        rw [hlam x y, smul_lie]
    have hψi : φi = ψi := lem_3_2_complete_scalar_eq (hCompI i) hpair_i hφi
    exact ⟨lam, fun x ↦ ⟨congrArg (fun f : I i →ₗ[ℂ] I i ↦ (f x : L)) hφi,
      congrArg (fun f : I i →ₗ[ℂ] I i ↦ (f x : L)) (hψi.symm.trans hφi)⟩⟩
  exact ⟨fun i ↦ Classical.choose (hScalar i), fun i ↦ Classical.choose_spec (hScalar i)⟩

/-- Classification of biderivations on a finite-dimensional complex semisimple Lie algebra
decomposed as an internal direct sum of simple ideals: they are precisely the independent scalar
multiples of the bracket on each simple summand. -/
theorem thm_3_4_semisimple_biderivations {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] {t : ℕ} {I : Fin t → LieIdeal ℂ L}
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i))
    (B : L →ₗ[ℂ] L →ₗ[ℂ] L) :
    LieAlgebra.IsBiderivation B ↔
      ∃ lam : Fin t → ℂ, ∀ (x y : ∀ i : Fin t, I i),
        B (∑ i, (x i : L)) (∑ i, (y i : L)) = ∑ i, lam i • ⁅(x i : L), (y i : L)⁆ := by
  constructor
  · intro hB
    have hcomp := isComplete_of_internalDirectSum_isSimple hInt hSimple
    obtain ⟨φ, ψ, hφψ⟩ := (prop_3_1_complete_biderivation_iff hcomp B).mp hB
    obtain ⟨lam, hlam⟩ :=
      semisimple_end_pair_exists_scalars hInt hSimple fun x y ↦ (hφψ x y).1.symm.trans (hφψ x y).2
    refine ⟨lam, fun x y ↦ ?_⟩
    rw [(hφψ _ _).1, map_sum, sum_lie]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hlam i (x i)).1, smul_lie, lie_sum, Finset.sum_eq_single i]
    · intro j _ hji
      exact lie_eq_zero_of_isInternal_ne hInt hji.symm (x i).2 (y j).2
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rintro ⟨lam, hlam⟩
    let φ : L →ₗ[ℂ] L :=
      ∑ i : Fin t, lam i • ((I i).toSubmodule.subtype.comp
        ((LinearMap.proj i).comp (internalDirectSumEquivPi hInt).toLinearMap))
    refine isBiderivation_of_end_pair (φ := φ) (ψ := φ) fun x y ↦ ?_
    have hBxy : B x y =
        ∑ i : Fin t, lam i • ⁅(internalDirectSumEquivPi hInt x i : L),
          (internalDirectSumEquivPi hInt y i : L)⁆ := by
      conv_lhs =>
        rw [← sum_internalDirectSumEquivPi hInt x, ← sum_internalDirectSumEquivPi hInt y]
      exact hlam (internalDirectSumEquivPi hInt x) (internalDirectSumEquivPi hInt y)
    have hφa : ∀ z : L, φ z = ∑ i : Fin t, lam i • (internalDirectSumEquivPi hInt z i : L) :=
      fun z ↦ by simp [φ, LinearMap.sum_apply]
    refine ⟨?_, ?_⟩
    · rw [hBxy, hφa x]
      conv_rhs => rw [← sum_internalDirectSumEquivPi hInt y]
      rw [sum_lie]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_lie, lie_sum, Finset.sum_eq_single i]
      · intro j _ hji
        exact lie_eq_zero_of_isInternal_ne hInt hji.symm
          (internalDirectSumEquivPi hInt x i).2 (internalDirectSumEquivPi hInt y j).2
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [hBxy, hφa y]
      conv_rhs => rw [← sum_internalDirectSumEquivPi hInt x]
      rw [lie_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lie_smul, sum_lie, Finset.sum_eq_single i]
      · intro j _ hji
        exact lie_eq_zero_of_isInternal_ne hInt hji
          (internalDirectSumEquivPi hInt x j).2 (internalDirectSumEquivPi hInt y i).2
      · intro hi
        exact absurd (Finset.mem_univ i) hi

/-- Every finite-dimensional complex semisimple Lie algebra decomposes as an internal direct sum
of finitely many simple ideals. -/
theorem exists_internalDirectSum_isSimple_of_isSemisimple {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] [Module.Finite ℂ L] [LieAlgebra.IsSemisimple ℂ L] :
    ∃ (t : ℕ) (I : Fin t → LieIdeal ℂ L),
      DirectSum.IsInternal (fun i ↦ (I i).toSubmodule) ∧
        ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i) := by
  classical
  have _ : Finite {I : LieIdeal ℂ L // IsAtom I} :=
    (WellFoundedGT.finite_of_sSupIndep
      (LieAlgebra.IsSemisimple.sSupIndep_isAtom (R := ℂ) (L := L))).to_subtype
  obtain ⟨t, ⟨e⟩⟩ := Finite.exists_equiv_fin {I : LieIdeal ℂ L // IsAtom I}
  refine ⟨t, fun i ↦ (e.symm i).1, ?_, fun i ↦
    LieAlgebra.IsSemisimple.isSimple_of_isAtom (e.symm i).1 (e.symm i).2⟩
  have hind0 : iSupIndep (fun J : {I : LieIdeal ℂ L // IsAtom I} ↦ J.1.toSubmodule) := by
    rw [LieSubmodule.iSupIndep_toSubmodule]
    exact (sSupIndep_iff {I : LieIdeal ℂ L | IsAtom I}).mp
      (LieAlgebra.IsSemisimple.sSupIndep_isAtom (R := ℂ) (L := L))
  have htop0 : (⨆ J : {I : LieIdeal ℂ L // IsAtom I}, J.1.toSubmodule) = ⊤ := by
    rw [LieSubmodule.iSup_toSubmodule_eq_top]
    change (⨆ J : {I : LieIdeal ℂ L | IsAtom I}, (J : LieIdeal ℂ L)) = ⊤
    rw [← sSup_eq_iSup']
    exact LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := ℂ) (L := L)
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (hind0.comp e.symm.injective) ?_
  rw [e.symm.iSup_comp (g := fun J : {I : LieIdeal ℂ L // IsAtom I} ↦ J.1.toSubmodule)]
  exact htop0

end SemisimpleBiderivations

/-! ### Matricial Subspace Decomposition for Complete Lie Algebras -/

section MatrixSpaceDecomposition

section Submodules

/-- The submodule of endomorphisms `φ : L →ₗ[R] L` admitting a partner `ψ` with
`⁅φ x, y⁆ = ⁅x, ψ y⁆` for all `x, y : L`. -/
def biderEndSubmodule (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    Submodule R (L →ₗ[R] L) where
  carrier := {φ | ∃ ψ : L →ₗ[R] L, ∀ x y : L, ⁅φ x, y⁆ = ⁅x, ψ y⁆}
  add_mem' := fun ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩ ↦
    ⟨ψ₁ + ψ₂, fun x y ↦ by simp [add_lie, lie_add, h₁ x y, h₂ x y]⟩
  zero_mem' := ⟨0, fun x y ↦ by simp⟩
  smul_mem' := fun c _ ⟨ψ, h⟩ ↦ ⟨c • ψ, fun x y ↦ by simp [smul_lie, lie_smul, h x y]⟩

/-- Carrier unfolding of `biderEndSubmodule`. -/
theorem biderEndSubmodule_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (biderEndSubmodule R L : Set (L →ₗ[R] L)) =
      {φ | ∃ ψ : L →ₗ[R] L, ∀ x y : L, ⁅φ x, y⁆ = ⁅x, ψ y⁆} := (rfl)

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- Membership criterion for `biderEndSubmodule`. -/
@[simp]
theorem mem_biderEndSubmodule_iff {φ : L →ₗ[R] L} :
    φ ∈ biderEndSubmodule R L ↔ ∃ ψ : L →ₗ[R] L, ∀ x y : L, ⁅φ x, y⁆ = ⁅x, ψ y⁆ := Iff.rfl

/-- The matrix subspace `V` of matrices `P` admitting `Q` with `P * A_i = A_i * Q` for every
structure constant matrix `A_i` in basis `b`. -/
noncomputable def biderMatrixSpace (b : Module.Basis (Fin n) R L) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {P | ∃ Q : Matrix (Fin n) (Fin n) R,
    ∀ i : Fin n, P * structureMatrix b i = structureMatrix b i * Q}
  add_mem' := fun ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩ ↦ ⟨Q₁ + Q₂, fun i ↦ by rw [add_mul, mul_add, h₁ i, h₂ i]⟩
  zero_mem' := ⟨0, fun i ↦ by simp⟩
  smul_mem' := fun c _ ⟨Q, h⟩ ↦ ⟨c • Q, fun i ↦ by rw [Matrix.smul_mul, Matrix.mul_smul, h i]⟩

/-- Carrier unfolding of `biderMatrixSpace`. -/
theorem biderMatrixSpace_def (b : Module.Basis (Fin n) R L) :
    (biderMatrixSpace b : Set (Matrix (Fin n) (Fin n) R)) =
      {P | ∃ Q : Matrix (Fin n) (Fin n) R,
        ∀ i : Fin n, P * structureMatrix b i = structureMatrix b i * Q} := (rfl)

/-- Membership criterion for `biderMatrixSpace`. -/
@[simp]
theorem mem_biderMatrixSpace_iff (b : Module.Basis (Fin n) R L)
    {P : Matrix (Fin n) (Fin n) R} :
    P ∈ biderMatrixSpace b ↔
      ∃ Q : Matrix (Fin n) (Fin n) R,
        ∀ i : Fin n, P * structureMatrix b i = structureMatrix b i * Q := Iff.rfl

/-- The symmetric-product matrix subspace `V⁺ = {P | ∀ i, (P * A_i)ᵀ = P * A_i}`. -/
noncomputable def biderMatrixSpacePlus (b : Module.Basis (Fin n) R L) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {P | ∀ i : Fin n, (P * structureMatrix b i)ᵀ = P * structureMatrix b i}
  add_mem' := fun h₁ h₂ i ↦ by rw [add_mul, Matrix.transpose_add, h₁ i, h₂ i]
  zero_mem' := fun i ↦ by simp
  smul_mem' := fun c _ h i ↦ by rw [Matrix.smul_mul, Matrix.transpose_smul, h i]

/-- Carrier unfolding of `biderMatrixSpacePlus`. -/
theorem biderMatrixSpacePlus_def (b : Module.Basis (Fin n) R L) :
    (biderMatrixSpacePlus b : Set (Matrix (Fin n) (Fin n) R)) =
      {P | ∀ i : Fin n, (P * structureMatrix b i)ᵀ = P * structureMatrix b i} := (rfl)

/-- Membership criterion for `biderMatrixSpacePlus`. -/
@[simp]
theorem mem_biderMatrixSpacePlus_iff (b : Module.Basis (Fin n) R L)
    {P : Matrix (Fin n) (Fin n) R} :
    P ∈ biderMatrixSpacePlus b ↔
      ∀ i : Fin n, (P * structureMatrix b i)ᵀ = P * structureMatrix b i := Iff.rfl

/-- The skew-product matrix subspace `V⁻ = {P | ∀ i, (P * A_i)ᵀ = -(P * A_i)}`. -/
noncomputable def biderMatrixSpaceMinus (b : Module.Basis (Fin n) R L) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {P | ∀ i : Fin n, (P * structureMatrix b i)ᵀ = -(P * structureMatrix b i)}
  add_mem' := fun h₁ h₂ i ↦ by rw [add_mul, Matrix.transpose_add, h₁ i, h₂ i, neg_add]
  zero_mem' := fun i ↦ by simp
  smul_mem' := fun c _ h i ↦ by rw [Matrix.smul_mul, Matrix.transpose_smul, h i, smul_neg]

/-- Carrier unfolding of `biderMatrixSpaceMinus`. -/
theorem biderMatrixSpaceMinus_def (b : Module.Basis (Fin n) R L) :
    (biderMatrixSpaceMinus b : Set (Matrix (Fin n) (Fin n) R)) =
      {P | ∀ i : Fin n, (P * structureMatrix b i)ᵀ = -(P * structureMatrix b i)} := (rfl)

/-- Membership criterion for `biderMatrixSpaceMinus`. -/
@[simp]
theorem mem_biderMatrixSpaceMinus_iff (b : Module.Basis (Fin n) R L)
    {P : Matrix (Fin n) (Fin n) R} :
    P ∈ biderMatrixSpaceMinus b ↔
      ∀ i : Fin n, (P * structureMatrix b i)ᵀ = -(P * structureMatrix b i) := Iff.rfl

private def endToBiderMap :
    biderEndSubmodule R L →ₗ[R] biderivationSubmodule R L where
  toFun φ :=
    ⟨LinearMap.mk₂ R (fun x y ↦ ⁅φ.1 x, y⁆)
      (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
      (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul]),
      by
        rw [mem_biderivationSubmodule_iff]
        obtain ⟨ψ, hψ⟩ := φ.2
        exact isBiderivation_of_end_pair (φ := φ.1) (ψ := ψ) fun x y ↦
          ⟨rfl, by simpa using hψ x y⟩⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext; ext x y
    change ⁅φ₁.1 x + φ₂.1 x, y⁆ = ⁅φ₁.1 x, y⁆ + ⁅φ₂.1 x, y⁆
    exact add_lie _ _ _
  map_smul' c φ := by
    apply Subtype.ext; ext x y
    change ⁅c • φ.1 x, y⁆ = c • ⁅φ.1 x, y⁆
    exact smul_lie _ _ _

end Submodules

section EquivsAndDecomp

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] {n : ℕ}

/-- Linear isomorphism `BiDer(L) ≃ₗ[F] biderEndSubmodule F L` for any complete Lie algebra `L`. -/
noncomputable def biderEquivBiderEnd (hcomp : LieAlgebra.IsComplete F L) :
    biderivationSubmodule F L ≃ₗ[F] biderEndSubmodule F L :=
  (LinearEquiv.ofBijective (endToBiderMap (R := F) (L := L))
    ⟨fun φ₁ φ₂ h ↦ Subtype.ext <| complete_end_unique_left hcomp fun x y ↦
      congrArg (fun B : biderivationSubmodule F L ↦ B.1 x y) h,
    fun B ↦ by
      obtain ⟨φ, ψ, hφψ⟩ := (prop_3_1_complete_biderivation_iff hcomp B.1).mp
        ((mem_biderivationSubmodule_iff).mp B.2)
      refine ⟨⟨φ, ψ, fun x y ↦ (hφψ x y).1.symm.trans (hφψ x y).2⟩, Subtype.ext ?_⟩
      ext x y
      exact (hφψ x y).1.symm⟩).symm

/-- Inverse application formula for `biderEquivBiderEnd`. -/
@[simp]
theorem biderEquivBiderEnd_symm_apply (hcomp : LieAlgebra.IsComplete F L)
    (φ : biderEndSubmodule F L) (x y : L) :
    ((biderEquivBiderEnd hcomp).symm φ).1 x y = ⁅φ.1 x, y⁆ := (rfl)

/-- Specifying identity for `biderEquivBiderEnd`: `B x y = ⁅(biderEquivBiderEnd hcomp B) x, y⁆`. -/
theorem biderEquivBiderEnd_spec (hcomp : LieAlgebra.IsComplete F L)
    (B : biderivationSubmodule F L) (x y : L) :
    B.1 x y = ⁅(biderEquivBiderEnd hcomp B).1 x, y⁆ :=
  (congrArg (fun C : biderivationSubmodule F L ↦ C.1 x y)
    ((biderEquivBiderEnd hcomp).symm_apply_apply B)).symm

/-- Linear isomorphism `biderEndSubmodule F L ≃ₗ[F] biderMatrixSpace b` sending an endomorphism
`φ` to `(LinearMap.toMatrix b b φ)ᵀ`. -/
noncomputable def biderEndEquivMatrixSpace (b : Module.Basis (Fin n) F L) :
    biderEndSubmodule F L ≃ₗ[F] biderMatrixSpace b where
  toFun φ :=
    ⟨(LinearMap.toMatrix b b φ.1)ᵀ, by
      obtain ⟨ψ, hψ⟩ := φ.2
      exact ⟨LinearMap.toMatrix b b ψ, (end_pair_iff_matrix_comm b φ.1 ψ).mp hψ⟩⟩
  map_add' _ _ := Subtype.ext (by simp [Matrix.transpose_add])
  map_smul' _ _ := Subtype.ext (by simp [Matrix.transpose_smul])
  invFun P :=
    ⟨Matrix.toLin b b P.1ᵀ, by
      obtain ⟨Q, hQ⟩ := P.2
      refine ⟨Matrix.toLin b b Q, (end_pair_iff_matrix_comm b _ _).mpr fun k ↦ ?_⟩
      simpa [LinearMap.toMatrix_toLin] using hQ k⟩
  left_inv _ := Subtype.ext (by simp [Matrix.toLin_toMatrix])
  right_inv _ := Subtype.ext (by simp [LinearMap.toMatrix_toLin])

/-- Forward application formula for `biderEndEquivMatrixSpace`. -/
@[simp]
theorem biderEndEquivMatrixSpace_apply (b : Module.Basis (Fin n) F L)
    (φ : biderEndSubmodule F L) :
    (biderEndEquivMatrixSpace b φ).1 = (LinearMap.toMatrix b b φ.1)ᵀ := (rfl)

/-- Inverse application formula for `biderEndEquivMatrixSpace`. -/
@[simp]
theorem biderEndEquivMatrixSpace_symm_apply (b : Module.Basis (Fin n) F L)
    (P : biderMatrixSpace b) :
    ((biderEndEquivMatrixSpace b).symm P).1 = Matrix.toLin b b P.1ᵀ := (rfl)

/-- Linear isomorphism `BiDer(L) ≃ₗ[F] biderMatrixSpace b` for a complete Lie algebra `L` with
basis `b`. -/
noncomputable def biderEquivMatrixSpace (hcomp : LieAlgebra.IsComplete F L)
    (b : Module.Basis (Fin n) F L) :
    biderivationSubmodule F L ≃ₗ[F] biderMatrixSpace b :=
  (biderEquivBiderEnd hcomp).trans (biderEndEquivMatrixSpace b)

/-- Definitional unfolding of `biderEquivMatrixSpace`. -/
theorem biderEquivMatrixSpace_def (hcomp : LieAlgebra.IsComplete F L)
    (b : Module.Basis (Fin n) F L) :
    biderEquivMatrixSpace hcomp b =
      (biderEquivBiderEnd hcomp).trans (biderEndEquivMatrixSpace b) := (rfl)

/-- Application formula for `biderEquivMatrixSpace`. -/
@[simp]
theorem biderEquivMatrixSpace_apply (hcomp : LieAlgebra.IsComplete F L)
    (b : Module.Basis (Fin n) F L) (B : biderivationSubmodule F L) :
    (biderEquivMatrixSpace hcomp b B).1 =
      (LinearMap.toMatrix b b (biderEquivBiderEnd hcomp B).1)ᵀ := (rfl)

private theorem matrix_space_decomp_of_two_ne_zero (h2 : (2 : F) ≠ 0)
    (hcomp : LieAlgebra.IsComplete F L) (b : Module.Basis (Fin n) F L) :
    biderMatrixSpacePlus b ≤ biderMatrixSpace b ∧
      biderMatrixSpaceMinus b ≤ biderMatrixSpace b ∧
      biderMatrixSpacePlus b ⊔ biderMatrixSpaceMinus b = biderMatrixSpace b ∧
      Disjoint (biderMatrixSpacePlus b) (biderMatrixSpaceMinus b) := by
  have hPlus : biderMatrixSpacePlus b ≤ biderMatrixSpace b := fun P hP ↦
    ⟨-Pᵀ, fun i ↦ by
      rw [← hP i, Matrix.transpose_mul, structureMatrix_transpose, neg_mul, mul_neg]⟩
  have hMinus : biderMatrixSpaceMinus b ≤ biderMatrixSpace b := fun P hP ↦
    ⟨Pᵀ, fun i ↦ by
      have h1 : P * structureMatrix b i = -(P * structureMatrix b i)ᵀ := by
        rw [hP i, neg_neg]
      rw [h1, Matrix.transpose_mul, structureMatrix_transpose, neg_mul, neg_neg]⟩
  have hSup : biderMatrixSpacePlus b ⊔ biderMatrixSpaceMinus b = biderMatrixSpace b := by
    refine le_antisymm (sup_le hPlus hMinus) fun P ⟨Q, hQ⟩ ↦ ?_
    have hPmQ : P - Qᵀ ∈ biderMatrixSpacePlus b := fun i ↦ by
      rw [sub_mul, Matrix.transpose_sub, hQ i,
        Matrix.transpose_mul (structureMatrix b i) Q,
        Matrix.transpose_mul Qᵀ (structureMatrix b i),
        Matrix.transpose_transpose, structureMatrix_transpose, mul_neg, neg_mul,
        sub_neg_eq_add, add_comm, ← hQ i, sub_eq_add_neg]
    have hPpQ : P + Qᵀ ∈ biderMatrixSpaceMinus b := fun i ↦ by
      rw [add_mul, Matrix.transpose_add, hQ i,
        Matrix.transpose_mul (structureMatrix b i) Q,
        Matrix.transpose_mul Qᵀ (structureMatrix b i),
        Matrix.transpose_transpose, structureMatrix_transpose, mul_neg, neg_mul,
        ← hQ i, neg_add, add_comm]
    have hsplit : P = (2 : F)⁻¹ • (P - Qᵀ) + (2 : F)⁻¹ • (P + Qᵀ) := by
      ext r s
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        smul_eq_mul]
      field_simp [h2]
      ring
    rw [hsplit]
    exact Submodule.add_mem_sup
      ((biderMatrixSpacePlus b).smul_mem _ hPmQ)
      ((biderMatrixSpaceMinus b).smul_mem _ hPpQ)
  have hDisj : Disjoint (biderMatrixSpacePlus b) (biderMatrixSpaceMinus b) := by
    rw [Submodule.disjoint_def]
    intro P hP1 hP2
    have hPA : ∀ i : Fin n, P * structureMatrix b i = 0 := fun i ↦ by
      have heq : P * structureMatrix b i = -(P * structureMatrix b i) := (hP1 i).symm.trans (hP2 i)
      ext r s
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) F ↦ M r s) heq
      have h2m : (2 : F) * (P * structureMatrix b i) r s = 0 := by
        rw [two_mul]
        simpa [Matrix.neg_apply, eq_neg_iff_add_eq_zero] using h1
      exact (mul_eq_zero.mp h2m).resolve_left h2
    have hcomm : ∀ x y : L, ⁅Matrix.toLin b b Pᵀ x, y⁆ = ⁅x, (0 : L →ₗ[F] L) y⁆ :=
      (end_pair_iff_matrix_comm b (Matrix.toLin b b Pᵀ) 0).mpr fun k ↦ by
        simp [LinearMap.toMatrix_toLin, hPA k]
    have hlin0 : Matrix.toLin b b Pᵀ = 0 :=
      complete_end_unique_left hcomp fun x y ↦ by simpa using hcomm x y
    have hPT : Pᵀ = 0 := by
      simpa [LinearMap.toMatrix_toLin] using congrArg (LinearMap.toMatrix b b) hlin0
    simpa using congrArg Matrix.transpose hPT
  exact ⟨hPlus, hMinus, hSup, hDisj⟩

end EquivsAndDecomp

/-- For any finite-dimensional complete complex Lie algebra with basis `b`, the biderivation
matrix space decomposes as the internal direct sum `V = V⁺ ⊕ V⁻`. -/
theorem thm_3_5_matrix_space_decomp {L : Type*} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (hcomp : LieAlgebra.IsComplete ℂ L) (b : Module.Basis (Fin n) ℂ L) :
    biderMatrixSpacePlus b ≤ biderMatrixSpace b ∧
      biderMatrixSpaceMinus b ≤ biderMatrixSpace b ∧
      biderMatrixSpacePlus b ⊔ biderMatrixSpaceMinus b = biderMatrixSpace b ∧
      Disjoint (biderMatrixSpacePlus b) (biderMatrixSpaceMinus b) :=
  matrix_space_decomp_of_two_ne_zero (by norm_num) hcomp b

end MatrixSpaceDecomposition

/-! ### Specialization to Complex Semisimple Lie Algebras -/

section SemisimpleMatrixSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
  {t n : ℕ} {I : Fin t → LieIdeal ℂ L}

/-- For a finite-dimensional complex semisimple Lie algebra, the biderivation matrix space
coincides with the skew-product subspace `V⁻`. -/
theorem prop_3_6_matrix_space_eq_minus
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i))
    (b : Module.Basis (Fin n) ℂ L) :
    biderMatrixSpace b = biderMatrixSpaceMinus b := by
  have hcomp := isComplete_of_internalDirectSum_isSimple hInt hSimple
  refine le_antisymm ?_ (thm_3_5_matrix_space_decomp hcomp b).2.1
  intro P ⟨Q, hQ⟩
  let φ : L →ₗ[ℂ] L := Matrix.toLin b b Pᵀ
  let ψ : L →ₗ[ℂ] L := Matrix.toLin b b Q
  have hpair : ∀ x y : L, ⁅φ x, y⁆ = ⁅x, ψ y⁆ :=
    (end_pair_iff_matrix_comm b φ ψ).mpr fun k ↦ by
      simpa [φ, ψ, LinearMap.toMatrix_toLin] using hQ k
  obtain ⟨lam, hlam⟩ := semisimple_end_pair_exists_scalars hInt hSimple hpair
  have hφψ : φ = ψ := by
    ext x
    rw [← sum_internalDirectSumEquivPi hInt x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hlam i _).1, (hlam i _).2]
  have hPQ : ∀ k : Fin n, P * structureMatrix b k = structureMatrix b k * Pᵀ := fun k ↦ by
    have hcomm := (end_pair_iff_matrix_comm b φ φ).mp (fun x y ↦ hφψ ▸ hpair x y) k
    simpa [φ, LinearMap.toMatrix_toLin] using hcomm
  intro k
  rw [Matrix.transpose_mul, structureMatrix_transpose, neg_mul, hPQ k]

/-- For a finite-dimensional complex semisimple Lie algebra, the symmetric-product matrix
subspace `V⁺` is trivial. -/
theorem prop_3_6_matrix_space_plus_eq_bot
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i))
    (b : Module.Basis (Fin n) ℂ L) :
    biderMatrixSpacePlus b = ⊥ := by
  have hdecomp := thm_3_5_matrix_space_decomp
    (isComplete_of_internalDirectSum_isSimple hInt hSimple) b
  have heq := prop_3_6_matrix_space_eq_minus hInt hSimple b
  rw [eq_bot_iff]
  intro P hP
  exact hdecomp.2.2.2.le_bot ⟨hP, heq ▸ hdecomp.1 hP⟩

/-- Linear isomorphism `BiDer(L) ≃ₗ[ℂ] V⁻` for a complex semisimple Lie algebra. -/
noncomputable def semisimpleBiderEquivMatrixMinus
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i))
    (b : Module.Basis (Fin n) ℂ L) :
    biderivationSubmodule ℂ L ≃ₗ[ℂ] biderMatrixSpaceMinus b :=
  (biderEquivMatrixSpace (isComplete_of_internalDirectSum_isSimple hInt hSimple) b).trans
    (LinearEquiv.ofEq _ _ (prop_3_6_matrix_space_eq_minus hInt hSimple b))

/-- Definitional unfolding of `semisimpleBiderEquivMatrixMinus`. -/
theorem semisimpleBiderEquivMatrixMinus_def
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i))
    (b : Module.Basis (Fin n) ℂ L) :
    semisimpleBiderEquivMatrixMinus hInt hSimple b =
      (biderEquivMatrixSpace (isComplete_of_internalDirectSum_isSimple hInt hSimple) b).trans
        (LinearEquiv.ofEq _ _ (prop_3_6_matrix_space_eq_minus hInt hSimple b)) := (rfl)

/-- Application formula for `semisimpleBiderEquivMatrixMinus`. -/
@[simp]
theorem semisimpleBiderEquivMatrixMinus_apply
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i))
    (b : Module.Basis (Fin n) ℂ L) (B : biderivationSubmodule ℂ L) :
    (semisimpleBiderEquivMatrixMinus hInt hSimple b B).1 =
      (biderEquivMatrixSpace (isComplete_of_internalDirectSum_isSimple hInt hSimple) b B).1 :=
  (rfl)

private noncomputable def piToSemisimpleBider
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i)) :
    (Fin t → ℂ) →ₗ[ℂ] biderivationSubmodule ℂ L where
  toFun lam :=
    ⟨LinearMap.mk₂ ℂ
      (fun x y ↦ ∑ i : Fin t, lam i • ⁅(internalDirectSumEquivPi hInt x i : L),
        (internalDirectSumEquivPi hInt y i : L)⁆)
      (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, LieSubmodule.coe_add, add_lie,
        smul_add, Finset.sum_add_distrib])
      (fun c _ _ ↦ by simp only [map_smul, Pi.smul_apply, LieSubmodule.coe_smul, smul_lie,
        smul_comm c, Finset.smul_sum])
      (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, LieSubmodule.coe_add, lie_add,
        smul_add, Finset.sum_add_distrib])
      (fun c _ _ ↦ by simp only [map_smul, Pi.smul_apply, LieSubmodule.coe_smul, lie_smul,
        smul_comm c, Finset.smul_sum]),
      by
        rw [mem_biderivationSubmodule_iff, thm_3_4_semisimple_biderivations hInt hSimple]
        refine ⟨lam, fun x y ↦ ?_⟩
        change ∑ i : Fin t, lam i •
            ⁅(internalDirectSumEquivPi hInt (∑ j, (x j : L)) i : L),
              (internalDirectSumEquivPi hInt (∑ j, (y j : L)) i : L)⁆ =
          ∑ i : Fin t, lam i • ⁅(x i : L), (y i : L)⁆
        have hx : internalDirectSumEquivPi hInt (∑ j, (x j : L)) = x := by
          rw [← internalDirectSumEquivPi_symm_apply hInt, LinearEquiv.apply_symm_apply]
        have hy : internalDirectSumEquivPi hInt (∑ j, (y j : L)) = y := by
          rw [← internalDirectSumEquivPi_symm_apply hInt, LinearEquiv.apply_symm_apply]
        rw [hx, hy]⟩
  map_add' lam₁ lam₂ := by
    apply Subtype.ext; ext x y
    change ∑ i : Fin t, (lam₁ i + lam₂ i) •
        ⁅(internalDirectSumEquivPi hInt x i : L), (internalDirectSumEquivPi hInt y i : L)⁆ =
      (∑ i : Fin t, lam₁ i •
        ⁅(internalDirectSumEquivPi hInt x i : L), (internalDirectSumEquivPi hInt y i : L)⁆) +
      ∑ i : Fin t, lam₂ i •
        ⁅(internalDirectSumEquivPi hInt x i : L), (internalDirectSumEquivPi hInt y i : L)⁆
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c lam := by
    apply Subtype.ext; ext x y
    change ∑ i : Fin t, (c * lam i) •
        ⁅(internalDirectSumEquivPi hInt x i : L), (internalDirectSumEquivPi hInt y i : L)⁆ =
      c • ∑ i : Fin t, lam i •
        ⁅(internalDirectSumEquivPi hInt x i : L), (internalDirectSumEquivPi hInt y i : L)⁆
    simp [mul_smul, Finset.smul_sum]

/-- Linear isomorphism `BiDer(L) ≃ₗ[ℂ] (Fin t → ℂ)` for a finite-dimensional complex semisimple
Lie algebra with `t` simple summands. -/
noncomputable def semisimpleBiderEquivPi
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i)) :
    biderivationSubmodule ℂ L ≃ₗ[ℂ] (Fin t → ℂ) :=
  (LinearEquiv.ofBijective (piToSemisimpleBider hInt hSimple)
    ⟨fun lam₁ lam₂ h ↦ by
      ext i
      have hex : ∃ x y : I i, ⁅x, y⁆ ≠ 0 := by
        by_contra! hall
        exact (hSimple i).non_abelian ⟨hall⟩
      obtain ⟨x, y, hxy⟩ := hex
      have heval := congrArg (fun B : biderivationSubmodule ℂ L ↦ B.1 (x : L) (y : L)) h
      change ∑ j : Fin t, lam₁ j •
          ⁅(internalDirectSumEquivPi hInt (x : L) j : L),
            (internalDirectSumEquivPi hInt (y : L) j : L)⁆ =
        ∑ j : Fin t, lam₂ j •
          ⁅(internalDirectSumEquivPi hInt (x : L) j : L),
            (internalDirectSumEquivPi hInt (y : L) j : L)⁆ at heval
      rw [internalDirectSumEquivPi_coe hInt i x, internalDirectSumEquivPi_coe hInt i y] at heval
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at heval
      · simp only [Pi.single_eq_same] at heval
        have hsub : (lam₁ i - lam₂ i) • ⁅(x : L), (y : L)⁆ = 0 := by
          rw [sub_smul, heval, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right fun h0 ↦ hxy (Subtype.ext h0))
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi,
    fun B ↦ by
      obtain ⟨lam, hlam⟩ := (thm_3_4_semisimple_biderivations hInt hSimple B.1).mp
        ((mem_biderivationSubmodule_iff).mp B.2)
      refine ⟨lam, Subtype.ext ?_⟩
      ext x y
      conv_rhs =>
        rw [← sum_internalDirectSumEquivPi hInt x, ← sum_internalDirectSumEquivPi hInt y]
      exact (hlam (internalDirectSumEquivPi hInt x) (internalDirectSumEquivPi hInt y)).symm⟩).symm

/-- Inverse application formula for `semisimpleBiderEquivPi` on internal-sum decompositions. -/
theorem semisimpleBiderEquivPi_symm_apply
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i))
    (lam : Fin t → ℂ) (x y : ∀ i : Fin t, I i) :
    ((semisimpleBiderEquivPi hInt hSimple).symm lam).1 (∑ i, (x i : L)) (∑ i, (y i : L)) =
      ∑ i, lam i • ⁅(x i : L), (y i : L)⁆ := by
  change ∑ i : Fin t, lam i •
      ⁅(internalDirectSumEquivPi hInt (∑ j, (x j : L)) i : L),
        (internalDirectSumEquivPi hInt (∑ j, (y j : L)) i : L)⁆ =
    ∑ i, lam i • ⁅(x i : L), (y i : L)⁆
  have hx : internalDirectSumEquivPi hInt (∑ j, (x j : L)) = x := by
    rw [← internalDirectSumEquivPi_symm_apply hInt, LinearEquiv.apply_symm_apply]
  have hy : internalDirectSumEquivPi hInt (∑ j, (y j : L)) = y := by
    rw [← internalDirectSumEquivPi_symm_apply hInt, LinearEquiv.apply_symm_apply]
  rw [hx, hy]

/-- Linear isomorphism `V⁻ ≃ₗ[ℂ] (Fin t → ℂ)` for a complex semisimple Lie algebra with `t`
simple summands. -/
noncomputable def semisimpleMatrixMinusEquivPi
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i))
    (b : Module.Basis (Fin n) ℂ L) :
    biderMatrixSpaceMinus b ≃ₗ[ℂ] (Fin t → ℂ) :=
  (semisimpleBiderEquivMatrixMinus hInt hSimple b).symm.trans
    (semisimpleBiderEquivPi hInt hSimple)

/-- Definitional unfolding of `semisimpleMatrixMinusEquivPi`. -/
theorem semisimpleMatrixMinusEquivPi_def
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i))
    (b : Module.Basis (Fin n) ℂ L) :
    semisimpleMatrixMinusEquivPi hInt hSimple b =
      (semisimpleBiderEquivMatrixMinus hInt hSimple b).symm.trans
        (semisimpleBiderEquivPi hInt hSimple) := (rfl)

/-- Application formula for `semisimpleMatrixMinusEquivPi`. -/
@[simp]
theorem semisimpleMatrixMinusEquivPi_apply
    (hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule))
    (hSimple : ∀ i : Fin t, LieAlgebra.IsSimple ℂ (I i))
    (b : Module.Basis (Fin n) ℂ L) (P : biderMatrixSpaceMinus b) :
    semisimpleMatrixMinusEquivPi hInt hSimple b P =
      semisimpleBiderEquivPi hInt hSimple
        ((semisimpleBiderEquivMatrixMinus hInt hSimple b).symm P) := (rfl)

end SemisimpleMatrixSpace

/-! ### Concrete Non-Vacuity Witness on `sl₂(ℂ) × sl₂(ℂ)` -/

section NonVacuityWitness

/-- The complex special linear Lie algebra `sl₂(ℂ)` is simple. -/
theorem isSimple_slFinTwo : LieAlgebra.IsSimple ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  let b := TauCeti.slFinTwoBasis ℂ
  let e : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := b 0
  let f : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := b 1
  let h : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := b 2
  have hef : ⁅e, f⁆ = h := TauCeti.lie_slFinTwoBasis_zero_one ℂ
  have hhe : ⁅h, e⁆ = (2 : ℂ) • e := TauCeti.lie_slFinTwoBasis_two_zero ℂ
  have hhf : ⁅h, f⁆ = -((2 : ℂ) • f) := TauCeti.lie_slFinTwoBasis_two_one ℂ
  refine ⟨fun J ↦ ?_, fun hab ↦ b.ne_zero 2 (hef.symm.trans (hab.trivial e f))⟩
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  · right
    have hne : ∃ x : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ, x ∈ J ∧ x ≠ 0 := by
      by_contra! hall
      exact hJ ((LieSubmodule.eq_bot_iff J).mpr hall)
    obtain ⟨x, hxJ, hx0⟩ := hne
    let a0 : ℂ := b.repr x 0
    let a1 : ℂ := b.repr x 1
    let a2 : ℂ := b.repr x 2
    have hx_exp : x = a0 • e + a1 • f + a2 • h := by
      conv_lhs => rw [← b.sum_repr x]
      rw [Fin.sum_univ_three]
    have hx1 : (2 : ℂ) • (a0 • e) - (2 : ℂ) • (a1 • f) ∈ J := by
      have hcalc : ⁅h, x⁆ = (2 : ℂ) • (a0 • e) - (2 : ℂ) • (a1 • f) := by
        rw [hx_exp, lie_add, lie_add, lie_smul, lie_smul, lie_smul, hhe, hhf, lie_self,
          smul_zero, add_zero]
        module
      exact hcalc ▸ J.lie_mem hxJ
    have hx2 : (4 : ℂ) • (a0 • e) + (4 : ℂ) • (a1 • f) ∈ J := by
      have hcalc : ⁅h, (2 : ℂ) • (a0 • e) - (2 : ℂ) • (a1 • f)⁆ =
          (4 : ℂ) • (a0 • e) + (4 : ℂ) • (a1 • f) := by
        rw [lie_sub, lie_smul, lie_smul, lie_smul, lie_smul, hhe, hhf]
        module
      exact hcalc ▸ J.lie_mem hx1
    have ha0e : a0 • e ∈ J := by
      have hcomb := J.smul_mem ((8 : ℂ)⁻¹) (J.add_mem hx2 (J.smul_mem (2 : ℂ) hx1))
      have hcalc : ((8 : ℂ)⁻¹ : ℂ) • (((4 : ℂ) • (a0 • e) + (4 : ℂ) • (a1 • f)) +
          (2 : ℂ) • ((2 : ℂ) • (a0 • e) - (2 : ℂ) • (a1 • f))) = a0 • e := by
        module
      exact hcalc ▸ hcomb
    have ha1f : a1 • f ∈ J := by
      have hcomb := J.smul_mem ((8 : ℂ)⁻¹) (J.sub_mem hx2 (J.smul_mem (2 : ℂ) hx1))
      have hcalc : ((8 : ℂ)⁻¹ : ℂ) • (((4 : ℂ) • (a0 • e) + (4 : ℂ) • (a1 • f)) -
          (2 : ℂ) • ((2 : ℂ) • (a0 • e) - (2 : ℂ) • (a1 • f))) = a1 • f := by
        module
      exact hcalc ▸ hcomb
    have ha2h : a2 • h ∈ J := by
      have hcalc : x - a0 • e - a1 • f = a2 • h := by rw [hx_exp]; abel
      exact hcalc ▸ J.sub_mem (J.sub_mem hxJ ha0e) ha1f
    have h_mem_h : h ∈ J := by
      by_cases h0 : a0 ≠ 0
      · have heJ : e ∈ J := by
          simpa [smul_smul, inv_mul_cancel₀ h0] using J.smul_mem a0⁻¹ ha0e
        exact hef ▸ (by rw [← lie_skew]; exact J.neg_mem (J.lie_mem heJ))
      · by_cases h1 : a1 ≠ 0
        · have hfJ : f ∈ J := by
            simpa [smul_smul, inv_mul_cancel₀ h1] using J.smul_mem a1⁻¹ ha1f
          exact hef ▸ J.lie_mem hfJ
        · have h2 : a2 ≠ 0 := fun ha2 ↦ by
            push Not at h0 h1
            exact hx0 (by simp [hx_exp, h0, h1, ha2])
          simpa [smul_smul, inv_mul_cancel₀ h2] using J.smul_mem a2⁻¹ ha2h
    have heJ : e ∈ J := by
      have h1 : ((2 : ℂ)⁻¹ : ℂ) • ⁅h, e⁆ ∈ J := by
        rw [← lie_skew]
        exact J.smul_mem _ (J.neg_mem (J.lie_mem h_mem_h))
      rw [hhe, smul_smul] at h1
      norm_num at h1
      exact h1
    have hfJ : f ∈ J := by
      have h1 : (-(2 : ℂ)⁻¹ : ℂ) • ⁅h, f⁆ ∈ J := by
        rw [← lie_skew]
        exact J.smul_mem _ (J.neg_mem (J.lie_mem h_mem_h))
      rw [hhf, smul_neg, smul_smul] at h1
      norm_num at h1
      exact h1
    rw [eq_top_iff]
    intro y _
    rw [← b.sum_repr y, Fin.sum_univ_three]
    exact J.add_mem (J.add_mem (J.smul_mem _ heJ) (J.smul_mem _ hfJ)) (J.smul_mem _ h_mem_h)

private theorem isSimple_of_lieEquiv {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (e : L₁ ≃ₗ⁅R⁆ L₂) [hS : LieAlgebra.IsSimple R L₁] :
    LieAlgebra.IsSimple R L₂ where
  eq_bot_or_eq_top J := by
    let J₁ : LieIdeal R L₁ := J.comap e.toLieHom
    rcases hS.eq_bot_or_eq_top J₁ with hbot | htop
    · left
      rw [eq_bot_iff]
      intro x hx
      have hmem : e.symm x ∈ J₁ := by change e (e.symm x) ∈ J; simpa using hx
      rw [hbot, LieSubmodule.mem_bot] at hmem
      rw [LieSubmodule.mem_bot]
      simpa using congrArg e hmem
    · right
      rw [eq_top_iff]
      intro x _
      have hmem : e.symm x ∈ J₁ := by rw [htop]; trivial
      change e (e.symm x) ∈ J at hmem
      simpa using hmem
  non_abelian hab := by
    apply hS.non_abelian
    refine ⟨fun x y ↦ e.injective ?_⟩
    rw [LieHom.map_lie, map_zero]
    exact hab.trivial (e x) (e y)

/-- Concrete non-vacuity witness: `sl₂(ℂ) × sl₂(ℂ)` decomposes into two simple ideals with a
`Fin 6` basis, is complete, satisfies `V⁺ = ⊥` and `V = V⁻`, and has `BiDer ≃ₗ[ℂ] ℂ²`. -/
theorem sl2ProdWitness :
    ∃ (I : Fin 2 → LieIdeal ℂ
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
      (b : Module.Basis (Fin 6) ℂ
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)),
      DirectSum.IsInternal (fun i ↦ (I i).toSubmodule) ∧
        (∀ i : Fin 2, LieAlgebra.IsSimple ℂ (I i)) ∧
        LieAlgebra.IsComplete ℂ
          (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) ∧
        biderMatrixSpacePlus b = ⊥ ∧
        biderMatrixSpace b = biderMatrixSpaceMinus b ∧
        Nonempty (biderivationSubmodule ℂ
          (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) ≃ₗ[ℂ]
          (Fin 2 → ℂ)) := by
  let S := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  have _ : LieAlgebra.IsSimple ℂ S := isSimple_slFinTwo
  let I0 : LieIdeal ℂ (S × S) := (LieHom.snd ℂ S S).ker
  let I1 : LieIdeal ℂ (S × S) := (LieHom.fst ℂ S S).ker
  let I : Fin 2 → LieIdeal ℂ (S × S) := ![I0, I1]
  let b : Module.Basis (Fin 6) ℂ (S × S) :=
    ((TauCeti.slFinTwoBasis ℂ).prod (TauCeti.slFinTwoBasis ℂ)).reindex finSumFinEquiv
  have hInt : DirectSum.IsInternal (fun i ↦ (I i).toSubmodule) := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [iSupIndep_def]
      intro i
      rw [Submodule.disjoint_def]
      intro p hp1 hp2
      fin_cases i
      · have hsup : (⨆ j ≠ (0 : Fin 2), (I j).toSubmodule) = I1.toSubmodule :=
          le_antisymm (iSup₂_le fun j hj ↦ by fin_cases j <;> [exact absurd rfl hj; exact le_rfl])
            (le_iSup₂_of_le 1 (by decide) le_rfl)
        change p ∈ I0.toSubmodule at hp1
        change p ∈ (⨆ j ≠ (0 : Fin 2), (I j).toSubmodule) at hp2
        rw [hsup] at hp2
        exact Prod.ext hp2 hp1
      · have hsup : (⨆ j ≠ (1 : Fin 2), (I j).toSubmodule) = I0.toSubmodule :=
          le_antisymm (iSup₂_le fun j hj ↦ by fin_cases j <;> [exact le_rfl; exact absurd rfl hj])
            (le_iSup₂_of_le 0 (by decide) le_rfl)
        change p ∈ I1.toSubmodule at hp1
        change p ∈ (⨆ j ≠ (1 : Fin 2), (I j).toSubmodule) at hp2
        rw [hsup] at hp2
        exact Prod.ext hp1 hp2
    · rw [eq_top_iff]
      intro p _
      have hp : p = (p.1, (0 : S)) + ((0 : S), p.2) := by ext <;> simp
      rw [hp]
      exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 rfl)
        (Submodule.mem_iSup_of_mem 1 rfl)
  have hSimple : ∀ i : Fin 2, LieAlgebra.IsSimple ℂ (I i) := by
    intro i
    fin_cases i
    · exact isSimple_of_lieEquiv
        { toFun := fun x ↦ ⟨(x, 0), rfl⟩
          map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
          map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
          map_lie' := Subtype.ext (by ext <;> simp)
          invFun := fun p ↦ p.1.1
          left_inv := fun _ ↦ rfl
          right_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.2.symm) }
    · exact isSimple_of_lieEquiv
        { toFun := fun y ↦ ⟨(0, y), rfl⟩
          map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
          map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
          map_lie' := Subtype.ext (by ext <;> simp)
          invFun := fun p ↦ p.1.2
          left_inv := fun _ ↦ rfl
          right_inv := fun p ↦ Subtype.ext (Prod.ext p.2.symm rfl) }
  have _ : Module.Finite ℂ S := Module.Finite.of_basis (TauCeti.slFinTwoBasis ℂ)
  exact ⟨I, b, hInt, hSimple, isComplete_of_internalDirectSum_isSimple hInt hSimple,
    prop_3_6_matrix_space_plus_eq_bot hInt hSimple b,
    prop_3_6_matrix_space_eq_minus hInt hSimple b,
    ⟨semisimpleBiderEquivPi hInt hSimple⟩⟩

end NonVacuityWitness

end Papers.arxiv_2307_15750
