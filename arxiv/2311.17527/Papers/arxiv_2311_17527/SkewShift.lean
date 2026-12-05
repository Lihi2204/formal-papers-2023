module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Mustapha Najmeddine, Nuh
   Aydin, "On $(n,\sigma)-$equivalence relation between skew constacyclic codes",
   arXiv:2311.17527 (v1), https://arxiv.org/abs/2311.17527. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.17527/README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import TauCeti.InformationTheory.Coding.Equivalence
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Ring.Aut
import Mathlib.Data.Int.GCD

/-!
# Skew Constacyclic Shifts, Monomial Matrix Equivalence, and Quasi-Twisted Reduction

Foundational definitions and structural reduction theorems for skew $(\sigma, \lambda)$-constacyclic
linear codes of length $n$ over a ring or finite field, formalized under standard Lean axioms:

1. The $(\sigma, \lambda)$-constacyclic shift `skewConstacyclicShift` on `Fin n → F`, its
   $\sigma$-semilinearity over a commutative semiring, specialization to ordinary constacyclic
   and cyclic shifts when $\sigma = \mathrm{id}$, and the corresponding predicates
   `IsSkewConstacyclicCode`, `IsSkewCyclicCode`, and `IsSkewNegacyclicCode`.
2. Monomial matrices `IsMonomialMatrix` and equivalence with `TauCeti.IsMonomialEquivalent` via
   row-vector and column-vector multiplication, together with invariance of minimum Hamming
   distance and dimension.
3. The iterate commutation identity for `skewConstacyclicShift` when $\sigma(\lambda) = \lambda$,
   showing that any skew $(\sigma, \lambda)$-constacyclic code over a finite field with
   $\lambda \in \mathrm{Fix}_\sigma(F)$ is $\lambda$-quasi-twisted of index
   $\gcd(\mathrm{ord}(\sigma), n)$ and hence $\lambda$-constacyclic whenever
   $\gcd(\mathrm{ord}(\sigma), n) = 1$.

## Main declarations

* `skewConstacyclicShift`, `skewConstacyclicShift_def`, `skewConstacyclicShift_apply`,
  `skewConstacyclicShift_symm_apply`, `skewConstacyclicShift_apply_zero`,
  `skewConstacyclicShift_apply_succ`, `skewConstacyclicShift_smul`,
  `skewConstacyclicShift_refl`, `skewConstacyclicShift_eq_constacyclicShift_comp`,
  `skewConstacyclicShift_iterate`.
* `IsSkewConstacyclicCode`, `isSkewConstacyclicCode_iff`, `IsSkewCyclicCode`,
  `isSkewCyclicCode_iff`, `IsSkewNegacyclicCode`, `isSkewNegacyclicCode_iff`,
  `isSkewConstacyclicCode_refl_iff`, `isSkewCyclicCode_refl_iff`.
* `IsMonomialMatrix`, `isMonomialMatrix_iff`, `isMonomialMatrix_transpose`,
  `isMonomialEquivalent_iff_exists_monomialMatrix`,
  `isMonomialEquivalent_iff_exists_monomialMatrix_mulVec`,
  `monomialEquivalent_hammingMinDist_eq`, `monomialEquivalent_finrank_eq`.
* `isQuasiTwistedCode_of_isSkewConstacyclicCode`,
  `isConstacyclicCode_of_isSkewConstacyclicCode_of_coprime`.

## Source correspondence

* `main.tex` (`arXiv:2311.17527v1`, Section 2, `\label{S2}`):
  * Definition 1 (lines 145–151): `IsSkewConstacyclicCode`, `IsSkewCyclicCode`,
    `IsSkewNegacyclicCode`.
  * Remark 1 (`\label{remark1}`, lines 156–165): `skewConstacyclicShift`,
    `skewConstacyclicShift_smul`, `skewConstacyclicShift_refl`,
    `isSkewConstacyclicCode_refl_iff`, `isSkewCyclicCode_refl_iff`.
  * Definition 3 (lines 231–232): `IsMonomialMatrix`,
    `isMonomialEquivalent_iff_exists_monomialMatrix`,
    `isMonomialEquivalent_iff_exists_monomialMatrix_mulVec`.
  * Remark 2 (lines 234–236): `monomialEquivalent_hammingMinDist_eq`,
    `monomialEquivalent_finrank_eq`.
  * Theorem 2 (`\label{cyclic}`, lines 239–260):
    `isConstacyclicCode_of_isSkewConstacyclicCode_of_coprime`.
  * Theorem 3 (unlabelled theorem, lines 262–276): `skewConstacyclicShift_iterate`,
    `isQuasiTwistedCode_of_isSkewConstacyclicCode`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2311_17527

/-! ### Skew constacyclic shift and skew constacyclic codes -/

section SkewShift

/-- The `(σ, lam)`-constacyclic shift on `Fin n → F` over a semiring `F`, ring automorphism
`σ : F ≃+* F`, and unit `lam : Fˣ`, sending `(v_0, …, v_{n-1})` to
`(lam * σ (v_{n-1}), σ (v_0), …, σ (v_{n-2}))` (and the identity on `Fin 0`). -/
def skewConstacyclicShift (F : Type*) [Semiring F] (n : ℕ) (σ : F ≃+* F) (lam : Fˣ) :
    (Fin n → F) ≃+ (Fin n → F) where
  toFun v i :=
    if (i : ℕ) = 0 then (lam : F) * σ (v ((TauCeti.cyclicShiftPerm n).symm i))
    else σ (v ((TauCeti.cyclicShiftPerm n).symm i))
  invFun v j :=
    if (TauCeti.cyclicShiftPerm n j : ℕ) = 0 then
      σ.symm (((lam⁻¹ : Fˣ) : F) * v (TauCeti.cyclicShiftPerm n j))
    else σ.symm (v (TauCeti.cyclicShiftPerm n j))
  map_add' u v := funext fun i ↦ by
    simp only [Pi.add_apply, map_add]
    split_ifs
    · exact mul_add _ _ _
    · rfl
  left_inv v := funext fun j ↦ by
    dsimp only
    split_ifs
    · rw [Equiv.symm_apply_apply, ← mul_assoc, Units.inv_mul, one_mul, σ.symm_apply_apply]
    · rw [Equiv.symm_apply_apply, σ.symm_apply_apply]
  right_inv v := funext fun i ↦ by
    dsimp only
    rw [Equiv.apply_symm_apply]
    split_ifs
    · rw [σ.apply_symm_apply, ← mul_assoc, Units.mul_inv, one_mul]
    · exact σ.apply_symm_apply _

/-- Defining equation for `skewConstacyclicShift`. -/
theorem skewConstacyclicShift_def (F : Type*) [Semiring F] (n : ℕ) (σ : F ≃+* F) (lam : Fˣ) :
    skewConstacyclicShift F n σ lam =
      { toFun := fun v i ↦
          if (i : ℕ) = 0 then (lam : F) * σ (v ((TauCeti.cyclicShiftPerm n).symm i))
          else σ (v ((TauCeti.cyclicShiftPerm n).symm i))
        invFun := fun v j ↦
          if (TauCeti.cyclicShiftPerm n j : ℕ) = 0 then
            σ.symm (((lam⁻¹ : Fˣ) : F) * v (TauCeti.cyclicShiftPerm n j))
          else σ.symm (v (TauCeti.cyclicShiftPerm n j))
        map_add' := (skewConstacyclicShift F n σ lam).map_add'
        left_inv := (skewConstacyclicShift F n σ lam).left_inv
        right_inv := (skewConstacyclicShift F n σ lam).right_inv } := (rfl)

/-- Coordinate evaluation of `skewConstacyclicShift F n σ lam`. -/
@[simp, grind =]
theorem skewConstacyclicShift_apply {F : Type*} [Semiring F] (n : ℕ) (σ : F ≃+* F) (lam : Fˣ)
    (v : Fin n → F) (i : Fin n) :
    skewConstacyclicShift F n σ lam v i =
      if (i : ℕ) = 0 then (lam : F) * σ (v ((TauCeti.cyclicShiftPerm n).symm i))
      else σ (v ((TauCeti.cyclicShiftPerm n).symm i)) := (rfl)

/-- Coordinate evaluation of `(skewConstacyclicShift F n σ lam).symm`. -/
@[simp, grind =]
theorem skewConstacyclicShift_symm_apply {F : Type*} [Semiring F] (n : ℕ) (σ : F ≃+* F)
    (lam : Fˣ) (v : Fin n → F) (j : Fin n) :
    (skewConstacyclicShift F n σ lam).symm v j =
      if (TauCeti.cyclicShiftPerm n j : ℕ) = 0 then
        σ.symm (((lam⁻¹ : Fˣ) : F) * v (TauCeti.cyclicShiftPerm n j))
      else σ.symm (v (TauCeti.cyclicShiftPerm n j)) := (rfl)

/-- At coordinate `0`, `skewConstacyclicShift F (m + 1) σ lam v` equals `lam * σ (v (Fin.last m))`.
-/
theorem skewConstacyclicShift_apply_zero {F : Type*} [Semiring F] {m : ℕ} (σ : F ≃+* F)
    (lam : Fˣ) (v : Fin (m + 1) → F) :
    skewConstacyclicShift F (m + 1) σ lam v 0 = (lam : F) * σ (v (Fin.last m)) := by simp

/-- At coordinate `i.succ`, `skewConstacyclicShift F (m + 1) σ lam v` equals `σ (v i.castSucc)`. -/
theorem skewConstacyclicShift_apply_succ {F : Type*} [Semiring F] {m : ℕ} (σ : F ≃+* F)
    (lam : Fˣ) (v : Fin (m + 1) → F) (i : Fin m) :
    skewConstacyclicShift F (m + 1) σ lam v i.succ = σ (v i.castSucc) := by simp

/-- Over a commutative semiring `F`, `skewConstacyclicShift F n σ lam` is `σ`-semilinear. -/
theorem skewConstacyclicShift_smul {F : Type*} [CommSemiring F] {n : ℕ} (σ : F ≃+* F)
    (lam : Fˣ) (a : F) (v : Fin n → F) :
    skewConstacyclicShift F n σ lam (a • v) = σ a • skewConstacyclicShift F n σ lam v := by
  ext i
  simp only [skewConstacyclicShift_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  split_ifs
  · rw [← mul_assoc, mul_comm (lam : F) (σ a), mul_assoc]
  · rfl

/-- When `σ = RingEquiv.refl F` over a commutative semiring `F`, `skewConstacyclicShift` agrees
with `TauCeti.constacyclicShiftEquiv`. -/
theorem skewConstacyclicShift_refl {F : Type*} [CommSemiring F] {n : ℕ} (lam : Fˣ)
    (v : Fin n → F) :
    skewConstacyclicShift F n (RingEquiv.refl F) lam v =
      TauCeti.constacyclicShiftEquiv F n lam v := by
  ext i
  simp only [skewConstacyclicShift_apply, RingEquiv.refl_apply,
    TauCeti.constacyclicShiftEquiv_apply]
  split_ifs
  · exact mul_comm _ _
  · rfl

/-- Over a commutative semiring `F`, `skewConstacyclicShift F n σ lam v` factors as coordinatewise
application of `σ` followed by `TauCeti.constacyclicShiftEquiv F n lam`. -/
theorem skewConstacyclicShift_eq_constacyclicShift_comp {F : Type*} [CommSemiring F] {n : ℕ}
    (σ : F ≃+* F) (lam : Fˣ) (v : Fin n → F) :
    skewConstacyclicShift F n σ lam v =
      TauCeti.constacyclicShiftEquiv F n lam (fun i ↦ σ (v i)) := by
  ext i
  simp only [skewConstacyclicShift_apply, TauCeti.constacyclicShiftEquiv_apply]
  split_ifs
  · exact mul_comm _ _
  · rfl

/-- A linear code `C : TauCeti.LinearCode F (Fin n)` is **skew `(σ, lam)`-constacyclic** if it is
invariant under `skewConstacyclicShift F n σ lam`. -/
def IsSkewConstacyclicCode {F : Type*} [Semiring F] {n : ℕ} (σ : F ≃+* F) (lam : Fˣ)
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  ∀ v ∈ C, skewConstacyclicShift F n σ lam v ∈ C

/-- Unfolding `IsSkewConstacyclicCode` to pointwise closure under `skewConstacyclicShift`. -/
@[simp, grind =]
theorem isSkewConstacyclicCode_iff {F : Type*} [Semiring F] {n : ℕ} {σ : F ≃+* F} {lam : Fˣ}
    {C : TauCeti.LinearCode F (Fin n)} :
    IsSkewConstacyclicCode σ lam C ↔ ∀ v ∈ C, skewConstacyclicShift F n σ lam v ∈ C :=
  Iff.rfl

/-- A skew `(σ, lam)`-constacyclic code is closed under all iterates of
`skewConstacyclicShift F n σ lam`. -/
theorem IsSkewConstacyclicCode.iterate {F : Type*} [Semiring F] {n : ℕ} {σ : F ≃+* F}
    {lam : Fˣ} {C : TauCeti.LinearCode F (Fin n)} (hC : IsSkewConstacyclicCode σ lam C) (k : ℕ)
    {v : Fin n → F} (hv : v ∈ C) :
    ((skewConstacyclicShift F n σ lam)^[k]) v ∈ C := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hC _ ih

/-- A linear code `C : TauCeti.LinearCode F (Fin n)` is **skew `σ`-cyclic** if it is skew
`(σ, 1)`-constacyclic. -/
def IsSkewCyclicCode {F : Type*} [Semiring F] {n : ℕ} (σ : F ≃+* F)
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  IsSkewConstacyclicCode σ 1 C

/-- Unfolding `IsSkewCyclicCode` to `IsSkewConstacyclicCode σ 1 C`. -/
@[simp, grind =]
theorem isSkewCyclicCode_iff {F : Type*} [Semiring F] {n : ℕ} {σ : F ≃+* F}
    {C : TauCeti.LinearCode F (Fin n)} :
    IsSkewCyclicCode σ C ↔ IsSkewConstacyclicCode σ 1 C :=
  Iff.rfl

/-- A linear code `C : TauCeti.LinearCode F (Fin n)` is **skew `σ`-negacyclic** if it is skew
`(σ, -1)`-constacyclic. -/
def IsSkewNegacyclicCode {F : Type*} [Ring F] {n : ℕ} (σ : F ≃+* F)
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  IsSkewConstacyclicCode σ (-1) C

/-- Unfolding `IsSkewNegacyclicCode` to `IsSkewConstacyclicCode σ (-1) C`. -/
@[simp, grind =]
theorem isSkewNegacyclicCode_iff {F : Type*} [Ring F] {n : ℕ} {σ : F ≃+* F}
    {C : TauCeti.LinearCode F (Fin n)} :
    IsSkewNegacyclicCode σ C ↔ IsSkewConstacyclicCode σ (-1) C :=
  Iff.rfl

/-- Over a commutative semiring `F`, skew `(RingEquiv.refl F, lam)`-constacyclic codes coincide
with `lam`-constacyclic codes. -/
theorem isSkewConstacyclicCode_refl_iff {F : Type*} [CommSemiring F] {n : ℕ} {lam : Fˣ}
    {C : TauCeti.LinearCode F (Fin n)} :
    IsSkewConstacyclicCode (RingEquiv.refl F) lam C ↔ TauCeti.IsConstacyclicCode lam C := by
  simp only [isSkewConstacyclicCode_iff, TauCeti.isConstacyclicCode_iff,
    skewConstacyclicShift_refl]
  rfl

/-- Over a semiring `F`, skew `(RingEquiv.refl F)`-cyclic codes coincide with cyclic codes. -/
theorem isSkewCyclicCode_refl_iff {F : Type*} [Semiring F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} :
    IsSkewCyclicCode (RingEquiv.refl F) C ↔ TauCeti.IsCyclicCode C := by
  simp only [isSkewCyclicCode_iff, isSkewConstacyclicCode_iff, TauCeti.isCyclicCode_iff]
  refine forall₂_congr fun v _ ↦ ?_
  have h : skewConstacyclicShift F n (RingEquiv.refl F) 1 v = TauCeti.cyclicShift F n v := by
    ext i
    simp only [skewConstacyclicShift_apply, Units.val_one, one_mul, RingEquiv.refl_apply,
      TauCeti.cyclicShift_apply, ite_self]
  rw [h]

end SkewShift

/-! ### Monomial matrix equivalence and parameter invariance -/

section MonomialMatrix

/-- An `n × n` matrix `P` over a commutative ring `F` is a **monomial matrix** if it is the matrix
of a monomial linear equivalence `TauCeti.monomialEquiv u e` with respect to the standard basis of
`Fin n → F`. -/
def IsMonomialMatrix {F : Type*} [CommRing F] {n : ℕ} (P : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ (u : Fin n → Fˣ) (e : Equiv.Perm (Fin n)),
    P = LinearMap.toMatrix' (TauCeti.monomialEquiv u e : (Fin n → F) →ₗ[F] (Fin n → F))

/-- Unfolding `IsMonomialMatrix` to representation by `TauCeti.monomialEquiv`. -/
@[simp]
theorem isMonomialMatrix_iff {F : Type*} [CommRing F] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) F} :
    IsMonomialMatrix P ↔
      ∃ (u : Fin n → Fˣ) (e : Equiv.Perm (Fin n)),
        P = LinearMap.toMatrix' (TauCeti.monomialEquiv u e : (Fin n → F) →ₗ[F] (Fin n → F)) :=
  Iff.rfl

/-- The transpose of a monomial matrix is a monomial matrix. -/
theorem isMonomialMatrix_transpose {F : Type*} [CommRing F] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) F} (hP : IsMonomialMatrix P) :
    IsMonomialMatrix Pᵀ := by
  obtain ⟨u, e, rfl⟩ := hP
  refine ⟨fun k ↦ u (e.symm k), e.symm, ?_⟩
  ext i k
  rw [Matrix.transpose_apply, TauCeti.toMatrix'_monomialEquiv, TauCeti.toMatrix'_monomialEquiv]
  by_cases hik : e.symm k = i
  · have hki : e i = k := ((Equiv.symm_apply_eq e).mp hik).symm
    simp [hik, hki]
  · have hki : e i ≠ k := fun h ↦ hik ((Equiv.symm_apply_eq e).mpr h.symm)
    simp [hik, hki]

/-- Two linear codes `C` and `D` of length `n` over a commutative ring `F` are monomially
equivalent if and only if `D = C P` (via right multiplication `Matrix.vecMulLinear P`) for some
`n × n` monomial matrix `P`. -/
theorem isMonomialEquivalent_iff_exists_monomialMatrix {F : Type*} [CommRing F] {n : ℕ}
    {C D : TauCeti.LinearCode F (Fin n)} :
    TauCeti.IsMonomialEquivalent C D ↔
      ∃ P : Matrix (Fin n) (Fin n) F, IsMonomialMatrix P ∧ C.map (Matrix.vecMulLinear P) = D := by
  rw [TauCeti.isMonomialEquivalent_iff]
  constructor
  · rintro ⟨u, e, hCD⟩
    let Q : Matrix (Fin n) (Fin n) F :=
      LinearMap.toMatrix' (TauCeti.monomialEquiv u e : (Fin n → F) →ₗ[F] (Fin n → F))
    refine ⟨Qᵀ, isMonomialMatrix_transpose ⟨u, e, rfl⟩, ?_⟩
    rw [Matrix.vecMulLinear_transpose]
    have hmul : Matrix.mulVecLin Q = (TauCeti.monomialEquiv u e : (Fin n → F) →ₗ[F] (Fin n → F)) :=
      Matrix.toLin'_toMatrix' _
    rw [hmul, hCD]
  · rintro ⟨P, hP, hCD⟩
    obtain ⟨u, e, hQ⟩ := isMonomialMatrix_transpose hP
    refine ⟨u, e, ?_⟩
    have hmul :
        Matrix.mulVecLin Pᵀ = (TauCeti.monomialEquiv u e : (Fin n → F) →ₗ[F] (Fin n → F)) := by
      rw [hQ]
      exact Matrix.toLin'_toMatrix' _
    rw [← hmul, ← Matrix.vecMulLinear_transpose, Matrix.transpose_transpose, hCD]

/-- Column-vector form of `isMonomialEquivalent_iff_exists_monomialMatrix`: `C` and `D` are
monomially equivalent if and only if `C = P D` (via `Matrix.mulVecLin P`) for some `n × n`
monomial matrix `P`. -/
theorem isMonomialEquivalent_iff_exists_monomialMatrix_mulVec {F : Type*} [CommRing F] {n : ℕ}
    {C D : TauCeti.LinearCode F (Fin n)} :
    TauCeti.IsMonomialEquivalent C D ↔
      ∃ P : Matrix (Fin n) (Fin n) F, IsMonomialMatrix P ∧ D.map (Matrix.mulVecLin P) = C := by
  constructor
  · intro hCD
    obtain ⟨u, e, hDC⟩ := TauCeti.isMonomialEquivalent_iff.mp hCD.symm
    refine ⟨LinearMap.toMatrix' (TauCeti.monomialEquiv u e : (Fin n → F) →ₗ[F] (Fin n → F)),
      ⟨u, e, rfl⟩, ?_⟩
    have hmul :
        Matrix.mulVecLin
          (LinearMap.toMatrix' (TauCeti.monomialEquiv u e : (Fin n → F) →ₗ[F] (Fin n → F))) =
        (TauCeti.monomialEquiv u e : (Fin n → F) →ₗ[F] (Fin n → F)) :=
      Matrix.toLin'_toMatrix' _
    rw [hmul, hDC]
  · rintro ⟨P, ⟨u, e, rfl⟩, hDC⟩
    have hmul :
        Matrix.mulVecLin
          (LinearMap.toMatrix' (TauCeti.monomialEquiv u e : (Fin n → F) →ₗ[F] (Fin n → F))) =
        (TauCeti.monomialEquiv u e : (Fin n → F) →ₗ[F] (Fin n → F)) :=
      Matrix.toLin'_toMatrix' _
    rw [hmul] at hDC
    exact (TauCeti.isMonomialEquivalent_iff.mpr ⟨u, e, hDC⟩).symm

/-- Monomially equivalent linear codes have the same minimum Hamming distance. -/
theorem monomialEquivalent_hammingMinDist_eq {F : Type*} [CommSemiring F] [DecidableEq F]
    {n : ℕ} {C D : TauCeti.LinearCode F (Fin n)} (h : TauCeti.IsMonomialEquivalent C D) :
    (C : Set (Fin n → F)).hammingMinDist = (D : Set (Fin n → F)).hammingMinDist :=
  h.hammingMinDist_eq

/-- Monomially equivalent linear codes have the same dimension. -/
theorem monomialEquivalent_finrank_eq {F : Type*} [CommSemiring F] {n : ℕ}
    {C D : TauCeti.LinearCode F (Fin n)} (h : TauCeti.IsMonomialEquivalent C D) :
    Module.finrank F C = Module.finrank F D :=
  h.finrank_eq

end MonomialMatrix

/-! ### Quasi-twisted and constacyclic reduction for skew constacyclic codes -/

section QuasiTwistedReduction

private lemma map_constacyclicShiftEquiv {F : Type*} [Semiring F] {n : ℕ} {σ : F ≃+* F}
    {lam : Fˣ} (hlam : σ (lam : F) = lam) (u : Fin n → F) :
    (fun i ↦ σ (TauCeti.constacyclicShiftEquiv F n lam u i)) =
      TauCeti.constacyclicShiftEquiv F n lam (fun i ↦ σ (u i)) := by
  ext i
  simp only [TauCeti.constacyclicShiftEquiv_apply]
  split_ifs
  · rw [map_mul, hlam]
  · rfl

private lemma map_constacyclicShiftEquiv_pow {F : Type*} [Semiring F] {n : ℕ} {σ : F ≃+* F}
    {lam : Fˣ} (hlam : σ (lam : F) = lam) (k : ℕ) (u : Fin n → F) :
    (fun i ↦ σ (((TauCeti.constacyclicShiftEquiv F n lam) ^ k) u i)) =
      ((TauCeti.constacyclicShiftEquiv F n lam) ^ k) (fun i ↦ σ (u i)) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, map_constacyclicShiftEquiv hlam, ih]
    rfl

/-- When `σ (lam : F) = lam` over a commutative semiring `F`, the `k`-th iterate of
`skewConstacyclicShift F n σ lam` factors as coordinatewise application of `σ^[k]` followed by
`(TauCeti.constacyclicShiftEquiv F n lam) ^ k`. -/
theorem skewConstacyclicShift_iterate {F : Type*} [CommSemiring F] {n : ℕ} {σ : F ≃+* F}
    {lam : Fˣ} (hlam : σ (lam : F) = lam) (k : ℕ) (v : Fin n → F) :
    ((skewConstacyclicShift F n σ lam)^[k]) v =
      ((TauCeti.constacyclicShiftEquiv F n lam) ^ k) (fun i ↦ (σ^[k]) (v i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, skewConstacyclicShift_eq_constacyclicShift_comp,
      map_constacyclicShiftEquiv_pow hlam, pow_succ', mul_apply_eq_comp]
    simp_rw [Function.iterate_succ_apply']

private lemma exists_nat_mul_eq_gcd_add_mul {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∃ a b : ℕ, a * m = Nat.gcd m n + b * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 0, by simp⟩
  · let k : ℕ := (Nat.gcdA m n).natAbs + (Nat.gcdB m n).natAbs + 1
    let u : ℤ := Nat.gcdA m n + (k : ℤ) * (n : ℤ)
    let v : ℤ := (k : ℤ) * (m : ℤ) - Nat.gcdB m n
    have hn_ge : (1 : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
    have hm_ge : (1 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
    have hk_le_kn : (k : ℤ) ≤ (k : ℤ) * (n : ℤ) := by
      calc
        (k : ℤ) = (k : ℤ) * 1 := (mul_one _).symm
        _ ≤ (k : ℤ) * (n : ℤ) := mul_le_mul_of_nonneg_left hn_ge (Nat.cast_nonneg k)
    have hk_le_km : (k : ℤ) ≤ (k : ℤ) * (m : ℤ) := by
      calc
        (k : ℤ) = (k : ℤ) * 1 := (mul_one _).symm
        _ ≤ (k : ℤ) * (m : ℤ) := mul_le_mul_of_nonneg_left hm_ge (Nat.cast_nonneg k)
    have hu : 0 ≤ u := by
      have hneg : -(Nat.gcdA m n) ≤ ((Nat.gcdA m n).natAbs : ℤ) :=
        Int.abs_eq_natAbs _ ▸ neg_le_abs _
      dsimp only [u, k] at hk_le_kn ⊢
      omega
    have hv : 0 ≤ v := by
      have hpos : Nat.gcdB m n ≤ ((Nat.gcdB m n).natAbs : ℤ) :=
        Int.abs_eq_natAbs _ ▸ le_abs_self _
      dsimp only [v, k] at hk_le_km ⊢
      omega
    let a : ℕ := u.toNat
    let b : ℕ := v.toNat
    have ha : (a : ℤ) = u := Int.toNat_of_nonneg hu
    have hb : (b : ℤ) = v := Int.toNat_of_nonneg hv
    have heq : (a : ℤ) * (m : ℤ) = (Nat.gcd m n : ℤ) + (b : ℤ) * (n : ℤ) := by
      rw [ha, hb, Nat.gcd_eq_gcd_ab m n]
      dsimp only [u, v]
      ring
    exact ⟨a, b, by exact_mod_cast heq⟩

/-- Over a finite field `F`, any skew `(σ, lam)`-constacyclic code `C` of length `n` with
`σ (lam : F) = lam` is a `lam`-quasi-twisted code of index `Nat.gcd (orderOf σ) n`. -/
theorem isQuasiTwistedCode_of_isSkewConstacyclicCode {F : Type*} [Field F] [Finite F] {n : ℕ}
    {σ : F ≃+* F} {lam : Fˣ} {C : TauCeti.LinearCode F (Fin n)}
    (hC : IsSkewConstacyclicCode σ lam C) (hlam : σ (lam : F) = lam) :
    TauCeti.IsQuasiTwistedCode lam (Nat.gcd (orderOf σ) n) C := by
  have hfin : Finite (F ≃+* F) := Finite.of_injective _ DFunLike.coe_injective
  have hm : 0 < orderOf σ := orderOf_pos σ
  obtain ⟨a, b, hab⟩ := exists_nat_mul_eq_gcd_add_mul hm n
  rw [TauCeti.isQuasiTwistedCode_iff]
  intro v hv
  have hiter_mem : ((skewConstacyclicShift F n σ lam)^[a * orderOf σ]) v ∈ C :=
    hC.iterate (a * orderOf σ) hv
  rw [skewConstacyclicShift_iterate hlam] at hiter_mem
  have hfix : (fun i ↦ (σ^[a * orderOf σ]) (v i)) = v := by
    ext i
    rw [← RingAut.coe_pow, mul_comm a (orderOf σ), pow_mul, pow_orderOf_eq_one, one_pow,
      RingAut.one_apply]
  rw [hfix, hab, add_comm (Nat.gcd (orderOf σ) n) (b * n), pow_add, mul_apply_eq_comp]
    at hiter_mem
  set w : Fin n → F := ((TauCeti.constacyclicShiftEquiv F n lam) ^ Nat.gcd (orderOf σ) n) v
  have hscale :
      ((TauCeti.constacyclicShiftEquiv F n lam) ^ (b * n)) w = ((lam ^ b : Fˣ) : F) • w := by
    ext i
    rw [TauCeti.constacyclicShiftEquiv_pow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hscale] at hiter_mem
  have hinv_mem : (((lam⁻¹ : Fˣ) ^ b : Fˣ) : F) • (((lam ^ b : Fˣ) : F) • w) ∈ C :=
    C.smul_mem _ hiter_mem
  have hcancel : (((lam⁻¹ : Fˣ) ^ b : Fˣ) : F) • (((lam ^ b : Fˣ) : F) • w) = w := by
    rw [smul_smul, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one, one_smul]
  rwa [hcancel] at hinv_mem

/-- Over a finite field `F`, if `Nat.Coprime (orderOf σ) n` and `σ (lam : F) = lam`, then any
skew `(σ, lam)`-constacyclic code `C` of length `n` is a `lam`-constacyclic code. -/
theorem isConstacyclicCode_of_isSkewConstacyclicCode_of_coprime {F : Type*} [Field F] [Finite F]
    {n : ℕ} {σ : F ≃+* F} {lam : Fˣ} {C : TauCeti.LinearCode F (Fin n)}
    (hC : IsSkewConstacyclicCode σ lam C) (hlam : σ (lam : F) = lam)
    (hcop : Nat.Coprime (orderOf σ) n) :
    TauCeti.IsConstacyclicCode lam C := by
  have hqt := isQuasiTwistedCode_of_isSkewConstacyclicCode hC hlam
  rw [hcop.gcd_eq_one, TauCeti.isQuasiTwistedCode_one_right_iff_isConstacyclicCode] at hqt
  exact hqt

end QuasiTwistedReduction

end Papers.arxiv_2311_17527
