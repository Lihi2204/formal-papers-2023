module

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2305_04932.MMatrixPreliminaries

import PaperLib.Analysis.Matrix.HurwitzLyapunov

/-!
# Z-Operators, Lyapunov and Stein Operators, and Stability Characterizations

This module formalizes Section 2 (Preliminaries) of A. M. Encinas, Samir Mondal, and
K. C. Sivakumar, "On an Analogue of a Property of Singular $M$-matrices, for the Lyapunov and the
Stein Operators" (`arXiv:2305.04932v1`) under standard Lean axioms:

1. **Proper cones, dual cones, and self-duality**: regularity of the inner dual cone
   `ProperCone.IsRegular.innerDual` in a finite-dimensional real Hilbert space, alongside
   self-duality and regularity of `ProperCone.nonnegOrthant ι` in `EuclideanSpace ℝ ι` and of
   `ProperCone.psdCone ι` in `Matrix.SymmFrobenius ι`.
2. **Cone-orthogonality characterizations of $Z$-matrices**: equivalence of `Matrix.IsZMatrix`
   with `(A *ᵥ x) ⬝ᵥ y ≤ 0` for all `0 ≤ x`, `0 ≤ y` satisfying `x ⬝ᵥ y = 0`, and with its conic
   inner-product formulation on `ProperCone.nonnegOrthant ι` and its inner dual cone.
3. **$Z$-operators, Lyapunov and Stein operators, and positive-stable $Z$-operators**:
   `Matrix.SymmFrobenius.IsZOperator`, the symmetric Lyapunov operator `Matrix.lyapunovSymmMap A`
   ($L_A(X) = A X + X A^\top$), the symmetric Stein operator `Matrix.steinSymmMap A`
   ($S_A(X) = X - A X A^\top$), exact Frobenius orthogonality
   `Matrix.inner_lyapunovSymmMap_eq_zero_of_inner_eq_zero`, the $Z$-operator property for both
   $L_A$ and $S_A$, and `Matrix.SymmFrobenius.IsPositiveStableZOperator` together with its
   bijectivity and cone-preimage characterization.
4. **Continuous-time Lyapunov positive-definiteness equivalence (Gowda–Song)**:
   `Matrix.lyapunovSymmMap_posDef_tfae` and pairwise equivalences linking `∃ E ≻ 0, L_A(E) ≻ 0`,
   `∀ Q ≻ 0, ∃ X ≻ 0, L_A(X) = Q`, and `A.IsPositiveStable`.
5. **Discrete-time Stein positive-definiteness equivalence (Gowda–Parthasarathy)**:
   `Matrix.steinSymmMap_posDef_tfae` and pairwise equivalences linking `∃ E ≻ 0, S_A(E) ≻ 0`,
   `∀ Q ≻ 0, ∃ X ≻ 0, S_A(X) = Q`, `A.IsSchurStable`, and open-unit-disc spectral containment.
6. **Positive-stable $Z$-operator corollaries and equivalences**: surjectivity, bijectivity, and
   invertibility of any linear operator on `Matrix.SymmFrobenius ι` whose range contains all
   positive definite matrices, and the full equivalences
   `Matrix.isPositiveStableZOperator_lyapunovSymmMap_iff` and
   `Matrix.isPositiveStableZOperator_steinSymmMap_iff`.

## Main declarations

* `ProperCone.IsRegular.innerDual`.
* `Matrix.IsZMatrix.mulVec_single_dotProduct_single_nonpos`,
  `Matrix.isZMatrix_iff_forall_nonneg_dotProduct_eq_zero`,
  `Matrix.isZMatrix_iff_forall_nonnegOrthant_inner_eq_zero`.
* `Matrix.SymmFrobenius.IsZOperator`, `Matrix.SymmFrobenius.isZOperator_def`,
  `Matrix.SymmFrobenius.isZOperator_iff`, `Matrix.lyapunovSymmMap`, `Matrix.lyapunovSymmMap_def`,
  `Matrix.toMatrix_lyapunovSymmMap`, `Matrix.lyapunovSymmMap_add`, `Matrix.lyapunovSymmMap_smul`,
  `Matrix.lyapunovSymmMap_zero`, `Matrix.lyapunovSymmMap_neg`, `Matrix.lyapunovSymmMap_sub`,
  `Matrix.steinSymmMap`, `Matrix.steinSymmMap_def`, `Matrix.toMatrix_steinSymmMap`,
  `Matrix.toMatrix_steinSymmMap_eq_steinLinearMap_transpose`, `Matrix.steinSymmMap_zero`,
  `Matrix.steinSymmMap_neg`, `Matrix.inner_lyapunovSymmMap_eq_zero_of_inner_eq_zero`,
  `Matrix.isZOperator_lyapunovSymmMap`, `Matrix.isZOperator_steinSymmMap`,
  `Matrix.SymmFrobenius.IsPositiveStableZOperator`,
  `Matrix.SymmFrobenius.isPositiveStableZOperator_def`,
  `Matrix.SymmFrobenius.isPositiveStableZOperator_iff`,
  `Matrix.SymmFrobenius.isPositiveStableZOperator_iff_bijective_and_preimage`.
* `Matrix.isPositiveStable_transpose_iff`, `Matrix.lyapunovSymmMap_posDef_tfae`,
  `Matrix.isPositiveStable_iff_exists_posDef_lyapunovSymmMap`,
  `Matrix.isPositiveStable_iff_forall_posDef_exists_posDef_lyapunovSymmMap`.
* `Matrix.steinSymmMap_posDef_tfae`, `Matrix.isSchurStable_iff_exists_posDef_steinSymmMap`,
  `Matrix.isSchurStable_iff_forall_posDef_exists_posDef_steinSymmMap`.
* `Matrix.SymmFrobenius.surjective_of_interior_psdCone_subset_range`,
  `Matrix.SymmFrobenius.bijective_of_interior_psdCone_subset_range`,
  `Matrix.SymmFrobenius.isUnit_of_interior_psdCone_subset_range`,
  `Matrix.SymmFrobenius.IsZOperator.isPositiveStableZOperator_of_forall_posDef`,
  `Matrix.SymmFrobenius.IsPositiveStableZOperator.exists_posDef`,
  `Matrix.IsPositiveStable.isPositiveStableZOperator_lyapunovSymmMap`,
  `Matrix.isPositiveStableZOperator_lyapunovSymmMap_iff`,
  `Matrix.IsSchurStable.isPositiveStableZOperator_steinSymmMap`,
  `Matrix.isPositiveStableZOperator_steinSymmMap_iff`,
  `Matrix.exists_nonSymm_zMatrix_lyapunov_and_stein_positiveStableZOperator_fin_two`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (lines 352–405) of
`arXiv:2305.04932v1`:
* Proper cones, dual cones, and self-duality of $\mathbb{R}^n_+$ and $\mathcal{S}^n_+$
  (lines 352–356): `ProperCone.IsRegular.innerDual`, `ProperCone.isRegular_innerDual_iff`,
  `ProperCone.isSelfDual_nonnegOrthant`, `ProperCone.isRegular_nonnegOrthant`,
  `ProperCone.isSelfDual_psdCone`, `ProperCone.isRegular_psdCone`.
* Cone-orthogonality reformulations of $Z$-matrices (lines 358–366):
  `Matrix.IsZMatrix.mulVec_single_dotProduct_single_nonpos`,
  `Matrix.isZMatrix_iff_forall_nonneg_dotProduct_eq_zero`,
  `Matrix.isZMatrix_iff_forall_nonnegOrthant_inner_eq_zero`.
* $Z$-operators, Lyapunov operator $L_A$, Stein operator $S_A$, and positive-stable $Z$-operators
  (lines 367–385): `Matrix.SymmFrobenius.IsZOperator`, `Matrix.lyapunovSymmMap`,
  `Matrix.steinSymmMap`, `Matrix.inner_lyapunovSymmMap_eq_zero_of_inner_eq_zero`,
  `Matrix.isZOperator_lyapunovSymmMap`, `Matrix.isZOperator_steinSymmMap`,
  `Matrix.SymmFrobenius.IsPositiveStableZOperator`,
  `Matrix.SymmFrobenius.isPositiveStableZOperator_iff_bijective_and_preimage`.
* Theorem 2.1 (`\label{lyapunovcase}`, lines 388–393): `Matrix.lyapunovSymmMap_posDef_tfae`,
  `Matrix.isPositiveStable_iff_exists_posDef_lyapunovSymmMap`,
  `Matrix.isPositiveStable_iff_forall_posDef_exists_posDef_lyapunovSymmMap`.
* Theorem 2.2 (`\label{steincase}`, lines 395–402): `Matrix.steinSymmMap_posDef_tfae`,
  `Matrix.isSchurStable_iff_exists_posDef_steinSymmMap`,
  `Matrix.isSchurStable_iff_forall_posDef_exists_posDef_steinSymmMap`.
* Invertibility and positive-stable $Z$-operator corollaries for $L_A$ and $S_A$ (lines 404–405):
  `Matrix.SymmFrobenius.surjective_of_interior_psdCone_subset_range`,
  `Matrix.SymmFrobenius.bijective_of_interior_psdCone_subset_range`,
  `Matrix.SymmFrobenius.isUnit_of_interior_psdCone_subset_range`,
  `Matrix.IsPositiveStable.isPositiveStableZOperator_lyapunovSymmMap`,
  `Matrix.isPositiveStableZOperator_lyapunovSymmMap_iff`,
  `Matrix.IsSchurStable.isPositiveStableZOperator_steinSymmMap`,
  `Matrix.isPositiveStableZOperator_steinSymmMap_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2305_04932

open Filter
open scoped _root_.Matrix Topology

/-! ### 1. Dual cone regularity in finite-dimensional real Hilbert spaces -/

namespace ProperCone

open _root_.ProperCone

section DualRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real Hilbert space, the inner dual cone of a regular (salient and
solid) proper cone is again a regular proper cone. -/
theorem IsRegular.innerDual {K : ProperCone ℝ E} (hK : K.IsRegular) :
    (ProperCone.innerDual (K : Set E)).IsRegular :=
  isRegular_innerDual_iff.mpr hK

end DualRegularity

end ProperCone

namespace Matrix

open _root_.Matrix

/-! ### 2. Cone-orthogonality characterizations of Z-matrices -/

section ZMatrixOrthogonalityDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real $Z$-matrix `A` and distinct indices `i ≠ j`, pairing `A *ᵥ Pi.single j 1` against
`Pi.single i 1` recovers the nonpositive off-diagonal entry `A i j ≤ 0`. -/
theorem IsZMatrix.mulVec_single_dotProduct_single_nonpos {A : Matrix ι ι ℝ} (hA : A.IsZMatrix)
    {i j : ι} (hij : i ≠ j) :
    (A *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ Pi.single i (1 : ℝ) ≤ 0 := by
  simpa using hA.offDiag_nonpos hij

end ZMatrixOrthogonalityDecidable

section ZMatrixOrthogonality

variable {ι : Type*} [Fintype ι]

/-- **Orthogonal-nonnegative characterization of real $Z$-matrices**: a square matrix
`A : Matrix ι ι ℝ` is a $Z$-matrix if and only if `(A *ᵥ x) ⬝ᵥ y ≤ 0` for all entrywise
nonnegative vectors `x, y : ι → ℝ` satisfying `x ⬝ᵥ y = 0`. -/
theorem isZMatrix_iff_forall_nonneg_dotProduct_eq_zero {A : Matrix ι ι ℝ} :
    A.IsZMatrix ↔
      ∀ x y : ι → ℝ, 0 ≤ x → 0 ≤ y → x ⬝ᵥ y = 0 → (A *ᵥ x) ⬝ᵥ y ≤ 0 := by
  rw [isZMatrix_iff]
  constructor
  · intro hA x y hx hy hxy
    have hzero : ∀ i : ι, x i * y i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hx k) (hy k)).mp hxy i
        (Finset.mem_univ i)
    simp only [dotProduct, mulVec, Finset.sum_mul]
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [mul_assoc, hzero i, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hA hij) (hx j)) (hy i)
  · intro h i j hij
    classical
    have hx : (0 : ι → ℝ) ≤ Pi.single j 1 := fun k ↦ by
      rcases eq_or_ne k j with rfl | hkj <;> simp [*]
    have hy : (0 : ι → ℝ) ≤ Pi.single i 1 := fun k ↦ by
      rcases eq_or_ne k i with rfl | hki <;> simp [*]
    have hxy : Pi.single j (1 : ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 0 := by
      simp [hij.symm]
    simpa using h (Pi.single j 1) (Pi.single i 1) hx hy hxy

/-- **Conic inner-product characterization of real $Z$-matrices**: `A : Matrix ι ι ℝ` is a
$Z$-matrix if and only if `inner ℝ (WithLp.toLp 2 (A *ᵥ x.ofLp)) y ≤ 0` whenever
`x ∈ ProperCone.nonnegOrthant ι`, `y ∈ ProperCone.innerDual (ProperCone.nonnegOrthant ι)`, and
`inner ℝ x y = 0`. -/
theorem isZMatrix_iff_forall_nonnegOrthant_inner_eq_zero {A : Matrix ι ι ℝ} :
    A.IsZMatrix ↔
      ∀ x ∈ ProperCone.nonnegOrthant ι,
        ∀ y ∈ ProperCone.innerDual (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)),
          inner ℝ x y = 0 → inner ℝ (WithLp.toLp 2 (A *ᵥ x.ofLp)) y ≤ 0 := by
  have hinner : ∀ u v : EuclideanSpace ℝ ι, inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := fun u v ↦ by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [isZMatrix_iff_forall_nonneg_dotProduct_eq_zero,
    (ProperCone.isSelfDual_nonnegOrthant ι).innerDual_eq]
  refine ⟨fun h x hx y hy hxy ↦ ?_, fun h x y hx hy hxy ↦ ?_⟩
  · rw [hinner, WithLp.ofLp_toLp]
    exact h x.ofLp y.ofLp (ProperCone.mem_nonnegOrthant_iff.mp hx)
      (ProperCone.mem_nonnegOrthant_iff.mp hy) ((hinner x y).symm.trans hxy)
  · have hlp := h (WithLp.toLp 2 x) (ProperCone.mem_nonnegOrthant_iff.mpr hx)
      (WithLp.toLp 2 y) (ProperCone.mem_nonnegOrthant_iff.mpr hy)
      (by rw [hinner]; exact hxy)
    rwa [hinner, WithLp.ofLp_toLp, WithLp.ofLp_toLp] at hlp

end ZMatrixOrthogonality

/-! ### 3. Z-operators, Lyapunov operator, Stein operator, and positive-stable Z-operators -/

namespace SymmFrobenius

open _root_.Matrix.SymmFrobenius

section ZOperatorDefs

variable {ι : Type*} [Fintype ι]

/-- A linear endomorphism `T` on the Frobenius space `Matrix.SymmFrobenius ι` of real symmetric
matrices is a **$Z$-operator** if `inner ℝ (T X) Y ≤ 0` for all `X, Y ∈ ProperCone.psdCone ι`
satisfying `inner ℝ X Y = 0`. -/
def IsZOperator (T : Module.End ℝ (SymmFrobenius ι)) : Prop :=
  ∀ X Y : SymmFrobenius ι,
    X ∈ ProperCone.psdCone ι → Y ∈ ProperCone.psdCone ι → inner ℝ X Y = 0 →
      inner ℝ (T X) Y ≤ 0

/-- Definitional expansion of `Matrix.SymmFrobenius.IsZOperator`. -/
theorem isZOperator_def (T : Module.End ℝ (SymmFrobenius ι)) :
    IsZOperator T ↔
      ∀ X Y : SymmFrobenius ι,
        X ∈ ProperCone.psdCone ι → Y ∈ ProperCone.psdCone ι → inner ℝ X Y = 0 →
          inner ℝ (T X) Y ≤ 0 := Iff.rfl

@[simp, grind =]
theorem isZOperator_iff {T : Module.End ℝ (SymmFrobenius ι)} :
    IsZOperator T ↔
      ∀ X Y : SymmFrobenius ι,
        X ∈ ProperCone.psdCone ι → Y ∈ ProperCone.psdCone ι → inner ℝ X Y = 0 →
          inner ℝ (T X) Y ≤ 0 := Iff.rfl

/-- A linear endomorphism `T` on `Matrix.SymmFrobenius ι` is a **positive stable $Z$-operator** if
`T` is invertible (`IsUnit T`), is a $Z$-operator, and its inverse maps `ProperCone.psdCone ι`
into `ProperCone.psdCone ι`. -/
def IsPositiveStableZOperator (T : Module.End ℝ (SymmFrobenius ι)) : Prop :=
  IsUnit T ∧ IsZOperator T ∧ ∀ Q ∈ ProperCone.psdCone ι, Ring.inverse T Q ∈ ProperCone.psdCone ι

/-- Definitional expansion of `Matrix.SymmFrobenius.IsPositiveStableZOperator`. -/
theorem isPositiveStableZOperator_def (T : Module.End ℝ (SymmFrobenius ι)) :
    IsPositiveStableZOperator T ↔
      IsUnit T ∧ IsZOperator T ∧
        ∀ Q ∈ ProperCone.psdCone ι, Ring.inverse T Q ∈ ProperCone.psdCone ι := Iff.rfl

@[simp, grind =]
theorem isPositiveStableZOperator_iff {T : Module.End ℝ (SymmFrobenius ι)} :
    IsPositiveStableZOperator T ↔
      IsUnit T ∧ IsZOperator T ∧
        ∀ Q ∈ ProperCone.psdCone ι, Ring.inverse T Q ∈ ProperCone.psdCone ι := Iff.rfl

/-- Equivalence between `IsPositiveStableZOperator T` and the preimage formulation: `T` is
bijective, is a $Z$-operator, and satisfies `T X ∈ ProperCone.psdCone ι → X ∈ ProperCone.psdCone ι`
(i.e. $T^{-1}(\mathcal{S}^n_+) \subseteq \mathcal{S}^n_+$). -/
theorem isPositiveStableZOperator_iff_bijective_and_preimage
    {T : Module.End ℝ (SymmFrobenius ι)} :
    IsPositiveStableZOperator T ↔
      Function.Bijective T ∧ IsZOperator T ∧
        ∀ X : SymmFrobenius ι, T X ∈ ProperCone.psdCone ι → X ∈ ProperCone.psdCone ι := by
  rw [isPositiveStableZOperator_iff, Module.End.isUnit_iff]
  refine ⟨fun ⟨hbij, hZ, hinv⟩ ↦ ⟨hbij, hZ, fun X hTX ↦ ?_⟩,
    fun ⟨hbij, hZ, hpre⟩ ↦ ⟨hbij, hZ, fun Q hQ ↦ ?_⟩⟩
  · have hunit : IsUnit T := (Module.End.isUnit_iff T).mpr hbij
    have hcancel : Ring.inverse T (T X) = X := by
      change (Ring.inverse T * T) X = X
      rw [Ring.inverse_mul_cancel T hunit, one_apply_eq_self]
    exact hcancel ▸ hinv (T X) hTX
  · have hunit : IsUnit T := (Module.End.isUnit_iff T).mpr hbij
    apply hpre
    change (T * Ring.inverse T) Q ∈ ProperCone.psdCone ι
    rwa [Ring.mul_inverse_cancel T hunit, one_apply_eq_self]

end ZOperatorDefs

end SymmFrobenius

section LyapunovAndSteinOperators

variable {ι : Type*} [Fintype ι]

/-- The **Lyapunov operator** $L_A : \mathcal{S}^n \to \mathcal{S}^n$ associated with
`A : Matrix ι ι ℝ`, sending `X` to $A X + X A^\top$ on `Matrix.SymmFrobenius ι`. -/
def lyapunovSymmMap (A : Matrix ι ι ℝ) : Module.End ℝ (SymmFrobenius ι) where
  toFun X := SymmFrobenius.ofIsSymm (A * X.toMatrix + X.toMatrix * Aᵀ) (by
    rw [IsSymm, transpose_add, transpose_mul, transpose_mul, X.transpose_toMatrix,
      transpose_transpose, add_comm])
  map_add' X Y := by
    apply SymmFrobenius.toMatrix_injective
    simp only [SymmFrobenius.toMatrix_ofIsSymm, map_add, mul_add, add_mul]
    abel
  map_smul' c X := by
    apply SymmFrobenius.toMatrix_injective
    simp only [SymmFrobenius.toMatrix_ofIsSymm, map_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, RingHom.id_apply]

/-- Definitional formula for `Matrix.lyapunovSymmMap A X`. -/
theorem lyapunovSymmMap_def (A : Matrix ι ι ℝ) (X : SymmFrobenius ι) :
    lyapunovSymmMap A X =
      SymmFrobenius.ofIsSymm (A * X.toMatrix + X.toMatrix * Aᵀ) (by
        rw [IsSymm, transpose_add, transpose_mul, transpose_mul, X.transpose_toMatrix,
          transpose_transpose, add_comm]) := rfl

@[simp, grind =]
theorem toMatrix_lyapunovSymmMap (A : Matrix ι ι ℝ) (X : SymmFrobenius ι) :
    (lyapunovSymmMap A X).toMatrix = A * X.toMatrix + X.toMatrix * Aᵀ := rfl

/-- Additivity of `Matrix.lyapunovSymmMap` in the drift matrix `A`. -/
theorem lyapunovSymmMap_add (A B : Matrix ι ι ℝ) :
    lyapunovSymmMap (A + B) = lyapunovSymmMap A + lyapunovSymmMap B := by
  ext X i j
  simp only [LinearMap.add_apply, map_add, toMatrix_lyapunovSymmMap, add_mul, transpose_add,
    mul_add, Matrix.add_apply]
  abel

/-- Scalar homogeneity of `Matrix.lyapunovSymmMap` in the drift matrix `A`. -/
theorem lyapunovSymmMap_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    lyapunovSymmMap (c • A) = c • lyapunovSymmMap A := by
  ext X i j
  simp only [LinearMap.smul_apply, map_smul, toMatrix_lyapunovSymmMap, Matrix.smul_mul,
    transpose_smul, Matrix.mul_smul, smul_add]

@[simp]
theorem lyapunovSymmMap_zero : lyapunovSymmMap (0 : Matrix ι ι ℝ) = 0 := by
  ext X i j
  simp

@[simp]
theorem lyapunovSymmMap_neg (A : Matrix ι ι ℝ) :
    lyapunovSymmMap (-A) = -lyapunovSymmMap A := by
  simpa using lyapunovSymmMap_smul (-1 : ℝ) A

/-- Subtraction compatibility of `Matrix.lyapunovSymmMap` in the drift matrix `A`. -/
theorem lyapunovSymmMap_sub (A B : Matrix ι ι ℝ) :
    lyapunovSymmMap (A - B) = lyapunovSymmMap A - lyapunovSymmMap B := by
  rw [sub_eq_add_neg, lyapunovSymmMap_add, lyapunovSymmMap_neg, ← sub_eq_add_neg]

/-- The **Stein operator** $S_A : \mathcal{S}^n \to \mathcal{S}^n$ associated with
`A : Matrix ι ι ℝ`, sending `X` to $X - A X A^\top$ on `Matrix.SymmFrobenius ι`. -/
def steinSymmMap (A : Matrix ι ι ℝ) : Module.End ℝ (SymmFrobenius ι) where
  toFun X := SymmFrobenius.ofIsSymm (X.toMatrix - A * X.toMatrix * Aᵀ) (by
    rw [IsSymm, transpose_sub, transpose_mul, transpose_mul, transpose_transpose,
      X.transpose_toMatrix, Matrix.mul_assoc])
  map_add' X Y := by
    apply SymmFrobenius.toMatrix_injective
    simp only [SymmFrobenius.toMatrix_ofIsSymm, map_add, mul_add, add_mul]
    abel
  map_smul' c X := by
    apply SymmFrobenius.toMatrix_injective
    simp only [SymmFrobenius.toMatrix_ofIsSymm, map_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_sub, RingHom.id_apply]

/-- Definitional formula for `Matrix.steinSymmMap A X`. -/
theorem steinSymmMap_def (A : Matrix ι ι ℝ) (X : SymmFrobenius ι) :
    steinSymmMap A X =
      SymmFrobenius.ofIsSymm (X.toMatrix - A * X.toMatrix * Aᵀ) (by
        rw [IsSymm, transpose_sub, transpose_mul, transpose_mul, transpose_transpose,
          X.transpose_toMatrix, Matrix.mul_assoc]) := rfl

@[simp, grind =]
theorem toMatrix_steinSymmMap (A : Matrix ι ι ℝ) (X : SymmFrobenius ι) :
    (steinSymmMap A X).toMatrix = X.toMatrix - A * X.toMatrix * Aᵀ := rfl

/-- Bridge between `Matrix.steinSymmMap A` ($S_A(X) = X - A X A^\top$) and
`Matrix.steinLinearMap Aᵀ` ($\mathcal{L}_{A^\top}(X) = X - (A^\top)^\top X A^\top$). -/
theorem toMatrix_steinSymmMap_eq_steinLinearMap_transpose (A : Matrix ι ι ℝ)
    (X : SymmFrobenius ι) :
    (steinSymmMap A X).toMatrix = steinLinearMap Aᵀ X.toMatrix := by
  rw [toMatrix_steinSymmMap, steinLinearMap_apply, transpose_transpose]

@[simp]
theorem steinSymmMap_zero : steinSymmMap (0 : Matrix ι ι ℝ) = LinearMap.id := by
  ext X i j
  simp

@[simp]
theorem steinSymmMap_neg (A : Matrix ι ι ℝ) : steinSymmMap (-A) = steinSymmMap A := by
  ext X i j
  simp

/-- **Exact Frobenius orthogonality of the Lyapunov operator**: if `X, Y ∈ ProperCone.psdCone ι`
satisfy `inner ℝ X Y = 0`, then `inner ℝ (lyapunovSymmMap A X) Y = 0` for every
`A : Matrix ι ι ℝ`. -/
theorem inner_lyapunovSymmMap_eq_zero_of_inner_eq_zero (A : Matrix ι ι ℝ)
    {X Y : SymmFrobenius ι} (hX : X ∈ ProperCone.psdCone ι) (hY : Y ∈ ProperCone.psdCone ι)
    (hXY : inner ℝ X Y = 0) :
    inner ℝ (lyapunovSymmMap A X) Y = 0 := by
  have hmul : X.toMatrix * Y.toMatrix = 0 :=
    (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX hY).mp hXY
  have hmul' : Y.toMatrix * X.toMatrix = 0 :=
    (ProperCone.inner_eq_zero_iff_comm_mul_eq_zero_of_mem_psdCone hX hY).mp hXY
  rw [SymmFrobenius.inner_eq_trace_mul, toMatrix_lyapunovSymmMap, add_mul, trace_add,
    Matrix.mul_assoc A X.toMatrix Y.toMatrix, hmul, mul_zero, trace_zero, zero_add,
    trace_mul_comm (X.toMatrix * Aᵀ) Y.toMatrix, ← Matrix.mul_assoc Y.toMatrix X.toMatrix Aᵀ,
    hmul', zero_mul, trace_zero]

/-- For every real square matrix `A`, the Lyapunov operator `lyapunovSymmMap A` is a
$Z$-operator on `Matrix.SymmFrobenius ι`. -/
theorem isZOperator_lyapunovSymmMap (A : Matrix ι ι ℝ) :
    SymmFrobenius.IsZOperator (lyapunovSymmMap A) :=
  fun _ _ hX hY hXY ↦ (inner_lyapunovSymmMap_eq_zero_of_inner_eq_zero A hX hY hXY).le

/-- For every real square matrix `A`, the Stein operator `steinSymmMap A` is a $Z$-operator on
`Matrix.SymmFrobenius ι`. -/
theorem isZOperator_steinSymmMap (A : Matrix ι ι ℝ) :
    SymmFrobenius.IsZOperator (steinSymmMap A) := by
  rw [SymmFrobenius.isZOperator_iff]
  intro X Y hX hY hXY
  have hXY_tr : (X.toMatrix * Y.toMatrix).trace = 0 := by
    rwa [← SymmFrobenius.inner_eq_trace_mul]
  have hconj : (A * X.toMatrix * Aᵀ).PosSemidef := by
    have hX_psd : X.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hX
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hX_psd.mul_mul_conjTranspose_same A
  have hnn : 0 ≤ (A * X.toMatrix * Aᵀ * Y.toMatrix).trace :=
    hconj.trace_mul_nonneg (ProperCone.mem_psdCone_iff.mp hY)
  rw [SymmFrobenius.inner_eq_trace_mul, toMatrix_steinSymmMap, sub_mul, trace_sub, hXY_tr,
    zero_sub, neg_nonpos]
  exact hnn

end LyapunovAndSteinOperators

/-! ### 4. Gowda–Song continuous-time Lyapunov positive-definiteness equivalence -/

section LyapunovHelpers

variable {ι : Type*} [Fintype ι]

private lemma map_ofRealHom_mulVec_re_im (M : Matrix ι ι ℝ) (v : ι → ℂ) :
    (∀ i : ι, (((M.map Complex.ofRealHom) *ᵥ v) i).re = (M *ᵥ fun j ↦ (v j).re) i) ∧
      (∀ i : ι, (((M.map Complex.ofRealHom) *ᵥ v) i).im = (M *ᵥ fun j ↦ (v j).im) i) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [mulVec, dotProduct, Complex.re_sum]
  · simp [mulVec, dotProduct, Complex.im_sum]

private lemma dotProduct_lyapunov_eq_two_mul {A P : Matrix ι ι ℝ} (hP : P.IsSymm) (x : ι → ℝ) :
    x ⬝ᵥ ((A * P + P * Aᵀ) *ᵥ x) = 2 * ((Aᵀ *ᵥ x) ⬝ᵥ (P *ᵥ x)) := by
  have h1 : x ⬝ᵥ ((A * P) *ᵥ x) = (Aᵀ *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have h2 : x ⬝ᵥ ((P * Aᵀ) *ᵥ x) = (Aᵀ *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hP.eq, dotProduct_comm]
  rw [add_mulVec, dotProduct_add, h1, h2, two_mul]

end LyapunovHelpers

section LyapunovStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transposing a real square matrix preserves and reflects positive stability. -/
theorem isPositiveStable_transpose_iff {A : Matrix ι ι ℝ} :
    IsPositiveStable Aᵀ ↔ IsPositiveStable A := by
  rw [isPositiveStable_iff, isPositiveStable_iff, charpoly_transpose]

private lemma isPositiveStable_of_exists_posDef_lyapunovSymmMap {A : Matrix ι ι ℝ}
    (hex : ∃ E : SymmFrobenius ι, E.toMatrix.PosDef ∧ (lyapunovSymmMap A E).toMatrix.PosDef) :
    IsPositiveStable A := by
  obtain ⟨E, hE, hLE⟩ := hex
  set P : Matrix ι ι ℝ := E.toMatrix
  set Q : Matrix ι ι ℝ := (lyapunovSymmMap A E).toMatrix
  rw [← isPositiveStable_transpose_iff, isPositiveStable_iff_forall_eigenvector]
  intro z v hv hATv
  let u : ι → ℝ := fun i ↦ (v i).re
  let w : ι → ℝ := fun i ↦ (v i).im
  have huw_ne : u ≠ 0 ∨ w ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    by_contra hboth
    push Not at hboth
    exact hi (Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i))
  obtain ⟨hre, him⟩ := map_ofRealHom_mulVec_re_im Aᵀ v
  have hATu : Aᵀ *ᵥ u = z.re • u - z.im • w := by
    ext i
    have hi := congrArg Complex.re (congrFun hATv i)
    rw [hre i] at hi
    simpa [u, w, Complex.mul_re] using hi
  have hATw : Aᵀ *ᵥ w = z.re • w + z.im • u := by
    ext i
    have hi := congrArg Complex.im (congrFun hATv i)
    rw [him i] at hi
    simpa [u, w, Complex.mul_im, add_comm] using hi
  have hcross : w ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, E.isSymm_toMatrix.eq, dotProduct_comm]
  have hQu : u ⬝ᵥ (Q *ᵥ u) = 2 * (z.re * (u ⬝ᵥ (P *ᵥ u)) - z.im * (u ⬝ᵥ (P *ᵥ w))) := by
    change u ⬝ᵥ ((A * P + P * Aᵀ) *ᵥ u) = _
    rw [dotProduct_lyapunov_eq_two_mul E.isSymm_toMatrix u, hATu, sub_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hcross]
  have hQw : w ⬝ᵥ (Q *ᵥ w) = 2 * (z.re * (w ⬝ᵥ (P *ᵥ w)) + z.im * (u ⬝ᵥ (P *ᵥ w))) := by
    change w ⬝ᵥ ((A * P + P * Aᵀ) *ᵥ w) = _
    rw [dotProduct_lyapunov_eq_two_mul E.isSymm_toMatrix w, hATw, add_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hsum_eq : u ⬝ᵥ (Q *ᵥ u) + w ⬝ᵥ (Q *ᵥ w) = 2 * z.re * (u ⬝ᵥ (P *ᵥ u) + w ⬝ᵥ (P *ᵥ w)) := by
    rw [hQu, hQw]; ring
  have hP_pos : 0 < u ⬝ᵥ (P *ᵥ u) + w ⬝ᵥ (P *ᵥ w) := by
    rcases huw_ne with hu | hw
    · exact add_pos_of_pos_of_nonneg (by simpa using hE.dotProduct_mulVec_pos hu)
        (by simpa using hE.posSemidef.dotProduct_mulVec_nonneg w)
    · exact add_pos_of_nonneg_of_pos (by simpa using hE.posSemidef.dotProduct_mulVec_nonneg u)
        (by simpa using hE.dotProduct_mulVec_pos hw)
  have hQ_pos : 0 < u ⬝ᵥ (Q *ᵥ u) + w ⬝ᵥ (Q *ᵥ w) := by
    rcases huw_ne with hu | hw
    · exact add_pos_of_pos_of_nonneg (by simpa using hLE.dotProduct_mulVec_pos hu)
        (by simpa using hLE.posSemidef.dotProduct_mulVec_nonneg w)
    · exact add_pos_of_nonneg_of_pos (by simpa using hLE.posSemidef.dotProduct_mulVec_nonneg u)
        (by simpa using hLE.dotProduct_mulVec_pos hw)
  nlinarith

private lemma forall_posDef_exists_posDef_lyapunovSymmMap_of_isPositiveStable
    {A : Matrix ι ι ℝ} (hPos : IsPositiveStable A) :
    ∀ Q : SymmFrobenius ι, Q.toMatrix.PosDef →
      ∃ X : SymmFrobenius ι, X.toMatrix.PosDef ∧ lyapunovSymmMap A X = Q := by
  have hHurw : (-A).IsHurwitzStable := isPositiveStable_iff_neg_isHurwitzStable.mp hPos
  intro Q hQ
  open scoped MatrixOrder in
  let B : Matrix ι ι ℝ := CFC.sqrt Q.toMatrix
  have hB_symm : B.IsSymm := by
    open scoped MatrixOrder in
    exact isHermitian_iff_isSymm.mp
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q.toMatrix)).isHermitian
  have hBB : B * Bᵀ = Q.toMatrix := by
    open scoped MatrixOrder in
    rw [hB_symm.eq]
    exact CFC.sqrt_mul_sqrt_self Q.toMatrix hQ.posSemidef.nonneg
  have hctrl : (-A).IsControllable B := by
    rw [isControllable_iff, eq_top_iff]
    intro z _
    have hdet : IsUnit Q.toMatrix.det :=
      (isUnit_iff_isUnit_det Q.toMatrix).mp (isPMatrix_of_posDef hQ).isUnit
    have hz : B *ᵥ (Bᵀ *ᵥ (Q.toMatrix⁻¹ *ᵥ z)) = z := by
      rw [mulVec_mulVec, hBB, mulVec_mulVec, mul_nonsing_inv Q.toMatrix hdet, one_mulVec]
    rw [← hz]
    exact mulVec_mem_reachableSubmodule (-A) B _
  let G : Matrix ι ι ℝ := infiniteControllabilityGramian (-A) B
  refine ⟨SymmFrobenius.ofIsSymm G (isSymm_infiniteControllabilityGramian (-A) B),
    hHurw.posDef_infiniteControllabilityGramian hctrl, ?_⟩
  apply SymmFrobenius.toMatrix_injective
  have hlyap := hHurw.mul_infiniteControllabilityGramian_add_mul_transpose B
  rw [hBB, neg_mul, transpose_neg, mul_neg, ← neg_add, neg_inj] at hlyap
  simpa [toMatrix_lyapunovSymmMap, G] using hlyap

/-- **Gowda–Song continuous-time Lyapunov positive-definiteness theorem (`List.TFAE`)**: for any
real square matrix `A : Matrix ι ι ℝ`, the following conditions are equivalent:
1. there exists `E : Matrix.SymmFrobenius ι` with `E.toMatrix.PosDef` and
   `(lyapunovSymmMap A E).toMatrix.PosDef`;
2. for every `Q : Matrix.SymmFrobenius ι` with `Q.toMatrix.PosDef`, there exists
   `X : Matrix.SymmFrobenius ι` with `X.toMatrix.PosDef` and `lyapunovSymmMap A X = Q`;
3. `IsPositiveStable A`. -/
theorem lyapunovSymmMap_posDef_tfae (A : Matrix ι ι ℝ) :
    List.TFAE
      [ ∃ E : SymmFrobenius ι, E.toMatrix.PosDef ∧ (lyapunovSymmMap A E).toMatrix.PosDef,
        ∀ Q : SymmFrobenius ι, Q.toMatrix.PosDef →
          ∃ X : SymmFrobenius ι, X.toMatrix.PosDef ∧ lyapunovSymmMap A X = Q,
        IsPositiveStable A ] := by
  tfae_have 3 → 2 := forall_posDef_exists_posDef_lyapunovSymmMap_of_isPositiveStable
  tfae_have 2 → 1 := fun h2 ↦ by
    obtain ⟨X, hX, hLX⟩ := h2 (SymmFrobenius.ofIsSymm 1 isSymm_one) PosDef.one
    exact ⟨X, hX, by rw [hLX]; exact PosDef.one⟩
  tfae_have 1 → 3 := isPositiveStable_of_exists_posDef_lyapunovSymmMap
  tfae_finish

/-- A real square matrix `A` is positive stable if and only if there exists `E ≻ 0` in
`Matrix.SymmFrobenius ι` such that `lyapunovSymmMap A E ≻ 0`. -/
theorem isPositiveStable_iff_exists_posDef_lyapunovSymmMap {A : Matrix ι ι ℝ} :
    IsPositiveStable A ↔
      ∃ E : SymmFrobenius ι, E.toMatrix.PosDef ∧ (lyapunovSymmMap A E).toMatrix.PosDef :=
  (lyapunovSymmMap_posDef_tfae A).out 3 1

/-- A real square matrix `A` is positive stable if and only if every `Q ≻ 0` in
`Matrix.SymmFrobenius ι` lies in the image of `{X | X.toMatrix.PosDef}` under
`lyapunovSymmMap A`. -/
theorem isPositiveStable_iff_forall_posDef_exists_posDef_lyapunovSymmMap {A : Matrix ι ι ℝ} :
    IsPositiveStable A ↔
      ∀ Q : SymmFrobenius ι, Q.toMatrix.PosDef →
        ∃ X : SymmFrobenius ι, X.toMatrix.PosDef ∧ lyapunovSymmMap A X = Q :=
  (lyapunovSymmMap_posDef_tfae A).out 3 2

end LyapunovStability

/-! ### 5. Gowda–Parthasarathy discrete-time Stein positive-definiteness equivalence -/

section SteinStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gowda–Parthasarathy discrete-time Stein positive-definiteness theorem (`List.TFAE`)**: for
any real square matrix `A : Matrix ι ι ℝ`, the following conditions are equivalent:
1. there exists `E : Matrix.SymmFrobenius ι` with `E.toMatrix.PosDef` and
   `(steinSymmMap A E).toMatrix.PosDef`;
2. for every `Q : Matrix.SymmFrobenius ι` with `Q.toMatrix.PosDef`, there exists
   `X : Matrix.SymmFrobenius ι` with `X.toMatrix.PosDef` and `steinSymmMap A X = Q`;
3. `A.IsSchurStable`;
4. every complex eigenvalue `μ ∈ spectrum ℂ (A.map Complex.ofRealHom)` satisfies `‖μ‖ < 1`. -/
theorem steinSymmMap_posDef_tfae (A : Matrix ι ι ℝ) :
    List.TFAE
      [ ∃ E : SymmFrobenius ι, E.toMatrix.PosDef ∧ (steinSymmMap A E).toMatrix.PosDef,
        ∀ Q : SymmFrobenius ι, Q.toMatrix.PosDef →
          ∃ X : SymmFrobenius ι, X.toMatrix.PosDef ∧ steinSymmMap A X = Q,
        A.IsSchurStable,
        ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1 ] := by
  tfae_have 3 ↔ 4 := isSchurStable_iff_forall_mem_spectrum_norm_lt_one
  tfae_have 3 → 2 := fun hA Q hQ ↦ by
    have hAT : Aᵀ.IsSchurStable := hA.transpose
    refine ⟨SymmFrobenius.ofIsSymm (steinSeries Aᵀ Q.toMatrix)
        (hAT.isSymm_steinSeries Q.isSymm_toMatrix),
      hAT.posDef_steinSeries hQ, ?_⟩
    apply SymmFrobenius.toMatrix_injective
    rw [toMatrix_steinSymmMap_eq_steinLinearMap_transpose, SymmFrobenius.toMatrix_ofIsSymm,
      hAT.steinLinearMap_steinSeries]
  tfae_have 2 → 1 := fun h2 ↦ by
    obtain ⟨X, hX, hSX⟩ := h2 (SymmFrobenius.ofIsSymm 1 isSymm_one) PosDef.one
    exact ⟨X, hX, by rw [hSX]; exact PosDef.one⟩
  tfae_have 1 → 3 := fun ⟨E, hE, hSE⟩ ↦
    isSchurStable_transpose_iff.mp <|
      isSchurStable_iff_exists_posDef_steinLinearMap.mpr
        ⟨E.toMatrix, (steinSymmMap A E).toMatrix, hE, hSE,
          (toMatrix_steinSymmMap_eq_steinLinearMap_transpose A E).symm⟩
  tfae_finish

/-- A real square matrix `A` is Schur stable if and only if there exists `E ≻ 0` in
`Matrix.SymmFrobenius ι` such that `steinSymmMap A E ≻ 0`. -/
theorem isSchurStable_iff_exists_posDef_steinSymmMap {A : Matrix ι ι ℝ} :
    A.IsSchurStable ↔
      ∃ E : SymmFrobenius ι, E.toMatrix.PosDef ∧ (steinSymmMap A E).toMatrix.PosDef :=
  (steinSymmMap_posDef_tfae A).out 3 1

/-- A real square matrix `A` is Schur stable if and only if every `Q ≻ 0` in
`Matrix.SymmFrobenius ι` lies in the image of `{X | X.toMatrix.PosDef}` under `steinSymmMap A`. -/
theorem isSchurStable_iff_forall_posDef_exists_posDef_steinSymmMap {A : Matrix ι ι ℝ} :
    A.IsSchurStable ↔
      ∀ Q : SymmFrobenius ι, Q.toMatrix.PosDef →
        ∃ X : SymmFrobenius ι, X.toMatrix.PosDef ∧ steinSymmMap A X = Q :=
  (steinSymmMap_posDef_tfae A).out 3 2

end SteinStability

/-! ### 6. Invertibility and positive-stable Z-operator corollaries -/

namespace SymmFrobenius

section RangeInvertibility

variable {ι : Type*} [Finite ι]

/-- Any linear endomorphism `T` on `Matrix.SymmFrobenius ι` whose range contains the open cone
`{Q | Q.toMatrix.PosDef}` of positive definite symmetric matrices is surjective. -/
theorem surjective_of_interior_psdCone_subset_range
    {T : Module.End ℝ (SymmFrobenius ι)}
    (hT : {Q : SymmFrobenius ι | Q.toMatrix.PosDef} ⊆ Set.range T) :
    Function.Surjective T := by
  let _ := Fintype.ofFinite ι
  intro Z
  obtain ⟨U₀, hU₀⟩ := ProperCone.isSolid_psdCone ι
  obtain ⟨U, hU, W, hW, rfl⟩ := (ProperCone.isSolid_psdCone ι).exists_mem_interior_sub_mem Z
  have hU₀_pd : U₀.toMatrix.PosDef := ProperCone.mem_interior_psdCone_iff.mp hU₀
  have hU_pd : U.toMatrix.PosDef := ProperCone.mem_interior_psdCone_iff.mp hU
  have hW_psd : W.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hW
  have hU₁ : (U + U₀).toMatrix.PosDef := by
    rw [map_add]; exact hU_pd.add_posSemidef hU₀_pd.posSemidef
  have hW₁ : (U₀ + W).toMatrix.PosDef := by
    rw [map_add]; exact hU₀_pd.add_posSemidef hW_psd
  obtain ⟨X₁, hTX₁⟩ := hT hU₁
  obtain ⟨X₂, hTX₂⟩ := hT hW₁
  refine ⟨X₁ - X₂, ?_⟩
  rw [map_sub, hTX₁, hTX₂]
  abel

/-- Any linear endomorphism `T` on `Matrix.SymmFrobenius ι` whose range contains
`{Q | Q.toMatrix.PosDef}` is bijective (both injective and surjective). -/
theorem bijective_of_interior_psdCone_subset_range
    {T : Module.End ℝ (SymmFrobenius ι)}
    (hT : {Q : SymmFrobenius ι | Q.toMatrix.PosDef} ⊆ Set.range T) :
    Function.Bijective T := by
  have hsurj := surjective_of_interior_psdCone_subset_range hT
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- Any linear endomorphism `T` on `Matrix.SymmFrobenius ι` whose range contains
`{Q | Q.toMatrix.PosDef}` is an invertible unit in `Module.End ℝ (Matrix.SymmFrobenius ι)`. -/
theorem isUnit_of_interior_psdCone_subset_range
    {T : Module.End ℝ (SymmFrobenius ι)}
    (hT : {Q : SymmFrobenius ι | Q.toMatrix.PosDef} ⊆ Set.range T) :
    IsUnit T :=
  (Module.End.isUnit_iff T).mpr (bijective_of_interior_psdCone_subset_range hT)

end RangeInvertibility

section PositiveStableZOperatorCriteria

variable {ι : Type*} [Fintype ι]

/-- If a $Z$-operator `T` on `Matrix.SymmFrobenius ι` maps `{X | X.toMatrix.PosDef}` onto
`{Q | Q.toMatrix.PosDef}`, then `T` is a positive stable $Z$-operator. -/
theorem IsZOperator.isPositiveStableZOperator_of_forall_posDef
    {T : Module.End ℝ (SymmFrobenius ι)} (hZ : IsZOperator T)
    (hpos : ∀ Q : SymmFrobenius ι, Q.toMatrix.PosDef →
      ∃ X : SymmFrobenius ι, X.toMatrix.PosDef ∧ T X = Q) :
    IsPositiveStableZOperator T := by
  have hbij : Function.Bijective T :=
    bijective_of_interior_psdCone_subset_range fun Q hQ ↦
      let ⟨X, _, hTX⟩ := hpos Q hQ
      ⟨X, hTX⟩
  rw [isPositiveStableZOperator_iff_bijective_and_preimage]
  refine ⟨hbij, hZ, fun X hTX ↦ ?_⟩
  obtain ⟨Q₀, hQ₀⟩ := ProperCone.isSolid_psdCone ι
  have hQ₀_pd : Q₀.toMatrix.PosDef := ProperCone.mem_interior_psdCone_iff.mp hQ₀
  obtain ⟨X₀, _, hTX₀⟩ := hpos Q₀ hQ₀_pd
  have hTX_psd : (T X).toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hTX
  have hseq_mem : ∀ n : ℕ, X + ((n : ℝ) + 1)⁻¹ • X₀ ∈ ProperCone.psdCone ι := fun n ↦ by
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hQn_pd : (T X + ε • Q₀).toMatrix.PosDef := by
      rw [map_add, map_smul, add_comm]
      exact (hQ₀_pd.smul hε).add_posSemidef hTX_psd
    obtain ⟨Y, hY_pd, hTY⟩ := hpos (T X + ε • Q₀) hQn_pd
    have hXY : X + ε • X₀ = Y :=
      hbij.1 (by rw [map_add, map_smul, hTX₀, hTY])
    rw [hXY, ProperCone.mem_psdCone_iff]
    exact hY_pd.posSemidef
  have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ ↦ X + ((n : ℝ) + 1)⁻¹ • X₀) atTop (𝓝 X) := by
    simpa using tendsto_const_nhds.add (hinv_zero.smul_const X₀)
  exact (ProperCone.psdCone ι).isClosed.mem_of_tendsto hlim (Eventually.of_forall hseq_mem)

/-- Every positive stable $Z$-operator `T` on `Matrix.SymmFrobenius ι` admits `E ≻ 0` such that
`T E ≻ 0`. -/
theorem IsPositiveStableZOperator.exists_posDef
    {T : Module.End ℝ (SymmFrobenius ι)} (hT : IsPositiveStableZOperator T) :
    ∃ E : SymmFrobenius ι, E.toMatrix.PosDef ∧ (T E).toMatrix.PosDef := by
  obtain ⟨hbij, _, hpre⟩ := isPositiveStableZOperator_iff_bijective_and_preimage.mp hT
  obtain ⟨Q₀, hQ₀⟩ := ProperCone.isSolid_psdCone ι
  obtain ⟨E₀, hTE₀⟩ := hbij.2 Q₀
  let U : Set (SymmFrobenius ι) :=
    T ⁻¹' interior (ProperCone.psdCone ι : Set (SymmFrobenius ι))
  have hU_open : IsOpen U := isOpen_interior.preimage (LinearMap.continuous_of_finiteDimensional T)
  have hU_sub : U ⊆ (ProperCone.psdCone ι : Set (SymmFrobenius ι)) :=
    fun X hX ↦ hpre X (interior_subset hX)
  have hE₀_memU : E₀ ∈ U := by
    change T E₀ ∈ interior (ProperCone.psdCone ι : Set (SymmFrobenius ι))
    rwa [hTE₀]
  have hE₀_int : E₀ ∈ interior (ProperCone.psdCone ι : Set (SymmFrobenius ι)) :=
    interior_maximal hU_sub hU_open hE₀_memU
  exact ⟨E₀, ProperCone.mem_interior_psdCone_iff.mp hE₀_int,
    hTE₀ ▸ ProperCone.mem_interior_psdCone_iff.mp hQ₀⟩

end PositiveStableZOperatorCriteria

end SymmFrobenius

section PositiveStableZOperatorEquivalences

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `A : Matrix ι ι ℝ` is positive stable, then its Lyapunov operator `lyapunovSymmMap A` is a
positive stable $Z$-operator on `Matrix.SymmFrobenius ι`. -/
theorem IsPositiveStable.isPositiveStableZOperator_lyapunovSymmMap {A : Matrix ι ι ℝ}
    (hA : IsPositiveStable A) :
    SymmFrobenius.IsPositiveStableZOperator (lyapunovSymmMap A) :=
  (isZOperator_lyapunovSymmMap A).isPositiveStableZOperator_of_forall_posDef
    (isPositiveStable_iff_forall_posDef_exists_posDef_lyapunovSymmMap.mp hA)

/-- **Full characterization of positive-stable Lyapunov $Z$-operators**: `lyapunovSymmMap A` is a
positive stable $Z$-operator on `Matrix.SymmFrobenius ι` if and only if `A` is positive stable. -/
theorem isPositiveStableZOperator_lyapunovSymmMap_iff {A : Matrix ι ι ℝ} :
    SymmFrobenius.IsPositiveStableZOperator (lyapunovSymmMap A) ↔ IsPositiveStable A :=
  ⟨fun hT ↦ isPositiveStable_iff_exists_posDef_lyapunovSymmMap.mpr hT.exists_posDef,
    IsPositiveStable.isPositiveStableZOperator_lyapunovSymmMap⟩

/-- If `A : Matrix ι ι ℝ` is Schur stable, then its Stein operator `steinSymmMap A` is a positive
stable $Z$-operator on `Matrix.SymmFrobenius ι`. -/
theorem IsSchurStable.isPositiveStableZOperator_steinSymmMap {A : Matrix ι ι ℝ}
    (hA : A.IsSchurStable) :
    SymmFrobenius.IsPositiveStableZOperator (steinSymmMap A) :=
  (isZOperator_steinSymmMap A).isPositiveStableZOperator_of_forall_posDef
    (isSchurStable_iff_forall_posDef_exists_posDef_steinSymmMap.mp hA)

/-- **Full characterization of positive-stable Stein $Z$-operators**: `steinSymmMap A` is a
positive stable $Z$-operator on `Matrix.SymmFrobenius ι` if and only if `A` is Schur stable. -/
theorem isPositiveStableZOperator_steinSymmMap_iff {A : Matrix ι ι ℝ} :
    SymmFrobenius.IsPositiveStableZOperator (steinSymmMap A) ↔ A.IsSchurStable :=
  ⟨fun hT ↦ isSchurStable_iff_exists_posDef_steinSymmMap.mpr hT.exists_posDef,
    IsSchurStable.isPositiveStableZOperator_steinSymmMap⟩

/-- Non-vacuity benchmark on `Fin 2`: there exists a non-symmetric `2 × 2` real $Z$-matrix `A` that
is simultaneously positive stable and Schur stable, so both `lyapunovSymmMap A` and `steinSymmMap A`
are positive stable $Z$-operators on `Matrix.SymmFrobenius (Fin 2)`. -/
theorem exists_nonSymm_zMatrix_lyapunov_and_stein_positiveStableZOperator_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ A.IsSymm ∧ A.IsZMatrix ∧ IsPositiveStable A ∧ A.IsSchurStable ∧
        SymmFrobenius.IsPositiveStableZOperator (lyapunovSymmMap A) ∧
        SymmFrobenius.IsPositiveStableZOperator (steinSymmMap A) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 / 2 | 0, 1 => -1 / 4 | 1, 0 => 0 | 1, 1 => 1 / 2
  have hnotSymm : ¬ A.IsSymm := fun h ↦ by
    have h01 : Aᵀ 0 1 = A 0 1 := congrFun (congrFun h 0) 1
    simp only [A, transpose_apply, of_apply] at h01
    norm_num at h01
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢; norm_num
  have hPos : IsPositiveStable A := by
    rw [← IsZMatrix.isNonsingularMMatrix_iff_isPositiveStable hZ,
      IsZMatrix.isNonsingularMMatrix_iff_exists_pos_mulVec_pos hZ]
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i ↦ ?_⟩
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hSchur : A.IsSchurStable := by
    rw [isSchurStable_iff_exists_posDef_steinSymmMap]
    let E : SymmFrobenius (Fin 2) := SymmFrobenius.ofIsSymm 1 isSymm_one
    have hSE : (steinSymmMap A E).toMatrix =
        Matrix.of (fun | 0, 0 => 11 / 16 | 0, 1 => 1 / 8 | 1, 0 => 1 / 8 | 1, 1 => 3 / 4) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E, A, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
    refine ⟨E, PosDef.one, ?_⟩
    refine PosDef.of_dotProduct_mulVec_pos (steinSymmMap A E).isHermitian_toMatrix fun x hx ↦ ?_
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    have hquad : star x ⬝ᵥ ((steinSymmMap A E).toMatrix *ᵥ x) =
        (5 / 8 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + (x 0 / 4 + x 1 / 2) ^ 2 := by
      rw [star_trivial, hSE]
      simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply]
      ring
    rw [hquad]
    rcases hx_ne with hx0 | hx1
    · have h0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 / 4 + x 1 / 2)]
    · have h1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 / 4 + x 1 / 2)]
  exact ⟨A, hnotSymm, hZ, hPos, hSchur,
    IsPositiveStable.isPositiveStableZOperator_lyapunovSymmMap hPos,
    IsSchurStable.isPositiveStableZOperator_steinSymmMap hSchur⟩

end PositiveStableZOperatorEquivalences

end Matrix

end Papers.arxiv_2305_04932
