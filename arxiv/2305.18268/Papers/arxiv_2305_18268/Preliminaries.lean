module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford M. Neal, Jeffrey S. Rosenthal,
   "Efficiency of reversible MCMC methods: elementary derivations and applications to composite
   methods", arXiv:2305.18268, https://arxiv.org/abs/2305.18268, DOI:
   https://doi.org/10.1017/jpr.2024.48. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Preliminaries on Reversible Finite-State Markov Chains (`arXiv:2305.18268`, Section 2)

Foundational definitions and spectral properties for time-homogeneous reversible Markov chains on
a finite state space $S$ with strictly positive stationary distribution $\pi$:

- `Papers.arxiv_2305_18268.IsPosProbDist`: strictly positive probability distributions
  $\pi : S \to \mathbb{R}$ ($\pi(x) > 0$ for all $x \in S$ and $\sum_{x \in S} \pi(x) = 1$).
- `Papers.arxiv_2305_18268.IsTransitionMatrix`: row-stochastic transition matrices
  $P \in \mathrm{rowStochastic}\ \mathbb{R}\ S$.
- `Papers.arxiv_2305_18268.IsReversible`: detailed balance $\pi(x) P(x, y) = \pi(y) P(y, x)$,
  implying stationarity $\pi P = \pi$ and symmetry of $D P$ where $D = \mathrm{diag}(\pi)$.
- `Papers.arxiv_2305_18268.WeightedL2` and `Papers.arxiv_2305_18268.l2ZeroSubspace`: the
  weighted inner product space $L^2(\pi)$ with $\langle f, g \rangle_\pi = \sum_x f(x) g(x) \pi(x)$
  and the zero-mean subspace $L^2_0(\pi) = \{f : \sum_x f(x) \pi(x) = 0\}$.
- `Papers.arxiv_2305_18268.sqrtConjMatrix`: similarity conjugation $D^{1/2} A D^{-1/2}$
  turning $\pi$-self-adjoint matrices into Euclidean symmetric matrices.
- `Papers.arxiv_2305_18268.reversible_eigenvalue_real`,
  `Papers.arxiv_2305_18268.reversible_real_eigenvector`,
  `Papers.arxiv_2305_18268.reversible_eigenvector_orthogonal`,
  `Papers.arxiv_2305_18268.reversible_eigenvalue_mem_Icc`: the four spectral properties of
  reversible transition matrices (Lemma 1 of Section 2).
- `Papers.arxiv_2305_18268.period_eq_two_of_isReversible`,
  `Papers.arxiv_2305_18268.isAperiodicMatrix_iff_neg_one_not_eigenvalue`: period-2 dichotomy
  and spectral characterization of aperiodicity for irreducible reversible chains.
- `Papers.arxiv_2305_18268.iidMatrix`: the i.i.d. sampling transition matrix $\Pi(x, y) = \pi(y)$.

## Main declarations

- `Papers.arxiv_2305_18268.IsPosProbDist`, `Papers.arxiv_2305_18268.IsTransitionMatrix`,
  `Papers.arxiv_2305_18268.IsReversible`, `Papers.arxiv_2305_18268.l2Inner`,
  `Papers.arxiv_2305_18268.WeightedL2`, `Papers.arxiv_2305_18268.l2ZeroSubspace`,
  `Papers.arxiv_2305_18268.sqrtConjMatrix`,
  `Papers.arxiv_2305_18268.reversible_eigenvalue_real`,
  `Papers.arxiv_2305_18268.reversible_real_eigenvector`,
  `Papers.arxiv_2305_18268.reversible_eigenvector_orthogonal`,
  `Papers.arxiv_2305_18268.reversible_eigenvalue_mem_Icc`,
  `Papers.arxiv_2305_18268.eigenvalue_lt_one_on_l2Zero`,
  `Papers.arxiv_2305_18268.abs_eigenvalue_lt_one_on_l2Zero`,
  `Papers.arxiv_2305_18268.iidMatrix`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.18268`), Section 2
(`sec-prelim`, lines 193–420):
- Standing assumptions, $L^2(\pi)$ inner product, stationarity, and reversibility (lines 196–257):
  `IsPosProbDist`, `IsTransitionMatrix`, `IsReversible`, `l2Inner`, `WeightedL2`,
  `isStationary_of_isReversible`, `isHermitian_diag_mul_iff_isReversible`.
- Unlabelled Lemma (lines 261–270): `reversible_eigenvalue_real`, `reversible_real_eigenvector`,
  `reversible_eigenvector_orthogonal`, `reversible_eigenvalue_mem_Icc`.
- Orthonormal eigenbasis, irreducibility, periodicity, and $L^2_0(\pi)$ (lines 292–412):
  `l2ZeroSubspace`, `WeightedL2.matrixOpZero`, `eigenvalue_lt_one_on_l2Zero`,
  `IsPeriodicPartition`, `IsAperiodicMatrix`, `period_eq_two_of_isReversible`,
  `isAperiodicMatrix_iff_neg_one_not_eigenvalue`, `abs_eigenvalue_lt_one_on_l2Zero`.
- I.i.d. transition operator $\Pi$ (lines 414–419): `iidMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2305_18268

section ReversibilityBasic

variable {S : Type*}

/-- A transition matrix `P` is reversible with respect to `π` if `π x * P x y = π y * P y x`
for all `x, y ∈ S`. -/
def IsReversible (π : S → ℝ) (P : Matrix S S ℝ) : Prop :=
  ∀ x y, π x * P x y = π y * P y x

theorem isReversible_iff (π : S → ℝ) (P : Matrix S S ℝ) :
    IsReversible π P ↔ ∀ x y, π x * P x y = π y * P y x := Iff.rfl

theorem IsReversible.convexComb {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hP : IsReversible π P) (hQ : IsReversible π Q) (a b : ℝ) :
    IsReversible π (a • P + b • Q) := by
  intro x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc π x * (a * P x y + b * Q x y)
      = a * (π x * P x y) + b * (π x * Q x y) := by ring
    _ = a * (π y * P y x) + b * (π y * Q y x) := by rw [hP x y, hQ x y]
    _ = π y * (a * P y x + b * Q y x) := by ring

private noncomputable def mapQuiverPath {P Q : Matrix S S ℝ} (h : ∀ x y, 0 < P x y → 0 < Q x y)
    {x y : S} (p : @Quiver.Path S P.toQuiver x y) : @Quiver.Path S Q.toQuiver x y := by
  let : Quiver S := P.toQuiver
  induction p with
  | nil => exact @Quiver.Path.nil S Q.toQuiver x
  | @cons u v q e ih =>
    exact @Quiver.Path.cons S Q.toQuiver x u v ih (PLift.up (h u v e.down))

private theorem mapQuiverPath_length {P Q : Matrix S S ℝ} (h : ∀ x y, 0 < P x y → 0 < Q x y)
    {x y : S} (p : @Quiver.Path S P.toQuiver x y) :
    @Quiver.Path.length S Q.toQuiver x y (mapQuiverPath h p) =
      @Quiver.Path.length S P.toQuiver x y p := by
  let : Quiver S := P.toQuiver
  induction p with
  | nil => rfl
  | @cons u v q e ih =>
    change @Quiver.Path.length S Q.toQuiver x u (mapQuiverPath h q) + 1 = q.length + 1
    rw [ih]

/-- Convex combination of an irreducible matrix with a nonnegative matrix (with positive weight on
the irreducible matrix) remains irreducible. -/
theorem isIrreducible_convexComb_left {P Q : Matrix S S ℝ} (hP : P.IsIrreducible)
    (hQ : ∀ x y, 0 ≤ Q x y) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (a • P + b • Q).IsIrreducible := by
  have hpos : ∀ x y, 0 < P x y → 0 < (a • P + b • Q) x y := by
    intro x y hxy
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos ha hxy) (mul_nonneg hb (hQ x y))
  refine ⟨fun x y ↦ add_nonneg (mul_nonneg ha.le (hP.nonneg x y)) (mul_nonneg hb (hQ x y)), ?_⟩
  intro x y
  obtain ⟨p, hp⟩ := hP.connected x y
  rw [← mapQuiverPath_length hpos p] at hp
  exact ⟨mapQuiverPath hpos p, hp⟩

/-- A periodic partition of `S` with period `p > 1` for transition matrix `P` (Section 2,
lines 360–363). -/
def IsPeriodicPartition (P : Matrix S S ℝ) (p : ℕ) (part : S → Fin p) : Prop :=
  1 < p ∧ Function.Surjective part ∧ ∀ x y, 0 < P x y → (part y).val = ((part x).val + 1) % p

/-- A transition matrix `P` is aperiodic if it admits no periodic partition of period `p > 1`
(Section 2, lines 363–364). -/
def IsAperiodicMatrix (P : Matrix S S ℝ) : Prop :=
  ∀ (p : ℕ) (part : S → Fin p), ¬ IsPeriodicPartition P p part

/-- The transition matrix $\Pi(x, y) = \pi(y)$ corresponding to i.i.d. sampling from $\pi$
(Section 2, lines 414–419). -/
def iidMatrix (π : S → ℝ) : Matrix S S ℝ := fun _ y ↦ π y

@[simp] theorem iidMatrix_apply (π : S → ℝ) (x y : S) : iidMatrix π x y = π y := rfl

theorem iidMatrix_isReversible (π : S → ℝ) : IsReversible π (iidMatrix π) := by
  intro x y
  simp [iidMatrix, mul_comm]

theorem iidMatrix_isIrreducible {π : S → ℝ} (hπ_pos : ∀ x, 0 < π x) :
    (iidMatrix π).IsIrreducible := by
  refine ⟨fun _ y ↦ (hπ_pos y).le, fun x y ↦ ?_⟩
  let : Quiver S := Matrix.toQuiver (iidMatrix π)
  exact ⟨Quiver.Path.nil.cons (PLift.up (hπ_pos y)), by rw [Quiver.Path.length_cons]; omega⟩

end ReversibilityBasic

section DistributionsAndMatrices

variable {S : Type*} [Fintype S]

/-- A strictly positive probability distribution on a finite state space `S`:
`π x > 0` for all `x ∈ S` and `∑ x, π x = 1`. -/
def IsPosProbDist (π : S → ℝ) : Prop :=
  (∀ x, 0 < π x) ∧ ∑ x, π x = 1

theorem isPosProbDist_iff (π : S → ℝ) :
    IsPosProbDist π ↔ (∀ x, 0 < π x) ∧ ∑ x, π x = 1 := Iff.rfl

theorem IsPosProbDist.pos {π : S → ℝ} (hπ : IsPosProbDist π) (x : S) : 0 < π x := hπ.1 x

theorem IsPosProbDist.nonneg {π : S → ℝ} (hπ : IsPosProbDist π) (x : S) : 0 ≤ π x :=
  (hπ.1 x).le

theorem IsPosProbDist.sum_eq_one {π : S → ℝ} (hπ : IsPosProbDist π) : ∑ x, π x = 1 := hπ.2

theorem IsPosProbDist.nonempty {π : S → ℝ} (hπ : IsPosProbDist π) : Nonempty S := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum : ∑ x : S, π x = 0 := Finset.sum_eq_zero fun x _ ↦ (IsEmpty.false x).elim
  linarith [hπ.2]

theorem IsPosProbDist.le_one {π : S → ℝ} (hπ : IsPosProbDist π) (x : S) : π x ≤ 1 := by
  rw [← hπ.2]
  exact Finset.single_le_sum (fun y _ ↦ hπ.nonneg y) (Finset.mem_univ x)

/-- A Markov transition matrix on a finite state space `S` has nonnegative entries and row sums
equal to `1`. -/
def IsTransitionMatrix (P : Matrix S S ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

theorem isTransitionMatrix_iff (P : Matrix S S ℝ) :
    IsTransitionMatrix P ↔ (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1 := Iff.rfl

theorem isTransitionMatrix_iff_mem_rowStochastic [DecidableEq S] (P : Matrix S S ℝ) :
    IsTransitionMatrix P ↔ P ∈ Matrix.rowStochastic ℝ S :=
  Matrix.mem_rowStochastic_iff_sum.symm

theorem IsTransitionMatrix.nonneg {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (x y : S) : 0 ≤ P x y := hP.1 x y

theorem IsTransitionMatrix.row_sum {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (x : S) : ∑ y, P x y = 1 := hP.2 x

theorem IsTransitionMatrix.mulVec_one {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) : P *ᵥ 1 = 1 := by
  ext x
  simp [Matrix.mulVec, dotProduct, hP.2 x]

theorem IsTransitionMatrix.le_one {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (x y : S) : P x y ≤ 1 := by
  rw [← hP.2 x]
  exact Finset.single_le_sum (fun z _ ↦ hP.1 x z) (Finset.mem_univ y)

theorem IsTransitionMatrix.pow [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (k : ℕ) : IsTransitionMatrix (P ^ k) :=
  (isTransitionMatrix_iff_mem_rowStochastic _).mpr
    (pow_mem ((isTransitionMatrix_iff_mem_rowStochastic P).mp hP) k)

theorem IsTransitionMatrix.convexComb {P Q : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsTransitionMatrix (a • P + b • Q) := by
  refine ⟨fun x y ↦ add_nonneg (mul_nonneg ha (hP.1 x y)) (mul_nonneg hb (hQ.1 x y)), fun x ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hP.2 x, hQ.2 x, mul_one, hab]

theorem iidMatrix_isTransitionMatrix {π : S → ℝ} (hπ : IsPosProbDist π) :
    IsTransitionMatrix (iidMatrix π) :=
  ⟨fun _ y ↦ hπ.nonneg y, fun _ ↦ hπ.2⟩

/-- A distribution `π` is stationary (invariant) for a transition matrix `P` if `π ᵥ* P = π`. -/
def IsStationary (π : S → ℝ) (P : Matrix S S ℝ) : Prop :=
  ∀ y, ∑ x, π x * P x y = π y

theorem isStationary_iff (π : S → ℝ) (P : Matrix S S ℝ) :
    IsStationary π P ↔ ∀ y, ∑ x, π x * P x y = π y := Iff.rfl

theorem isStationary_iff_vecMul (π : S → ℝ) (P : Matrix S S ℝ) :
    IsStationary π P ↔ π ᵥ* P = π := by
  simp [IsStationary, funext_iff, Matrix.vecMul, dotProduct]

/-- Reversibility implies stationarity of `π`. -/
theorem isStationary_of_isReversible {π : S → ℝ} {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hrev : IsReversible π P) : IsStationary π P := by
  intro y
  calc ∑ x, π x * P x y
      = ∑ x, π y * P y x := Finset.sum_congr rfl fun x _ ↦ hrev x y
    _ = π y * ∑ x, P y x := (Finset.mul_sum ..).symm
    _ = π y * 1 := by rw [hP.row_sum y]
    _ = π y := mul_one _

/-- `P` is reversible with respect to `π` if and only if `diagonal π * P` is symmetric
(`IsHermitian`). -/
theorem isHermitian_diag_mul_iff_isReversible [DecidableEq S] (π : S → ℝ) (P : Matrix S S ℝ) :
    (Matrix.diagonal π * P).IsHermitian ↔ IsReversible π P := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.ext_iff]
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, IsReversible]
  exact forall₂_congr fun _ _ ↦ eq_comm

theorem IsReversible.diag_mul_isHermitian [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hrev : IsReversible π P) : (Matrix.diagonal π * P).IsHermitian :=
  (isHermitian_diag_mul_iff_isReversible π P).mpr hrev

/-- Similarity conjugation $D^{1/2} A D^{-1/2}$ where $D = \mathrm{diag}(\pi)$. -/
noncomputable def sqrtConjMatrix [DecidableEq S] (π : S → ℝ) (A : Matrix S S ℝ) :
    Matrix S S ℝ :=
  Matrix.diagonal (fun x ↦ Real.sqrt (π x)) * A * Matrix.diagonal (fun x ↦ (Real.sqrt (π x))⁻¹)

theorem sqrtConjMatrix_apply [DecidableEq S] (π : S → ℝ) (A : Matrix S S ℝ) (x y : S) :
    sqrtConjMatrix π A x y = Real.sqrt (π x) * A x y * (Real.sqrt (π y))⁻¹ := by
  simp [sqrtConjMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq',
    Finset.sum_ite_eq, mul_assoc]

theorem isHermitian_sqrtConjMatrix_iff [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (A : Matrix S S ℝ) :
    (sqrtConjMatrix π A).IsHermitian ↔ IsReversible π A := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.ext_iff]
  simp only [Matrix.transpose_apply, sqrtConjMatrix_apply, IsReversible]
  refine forall₂_congr fun x y ↦ ?_
  have hsx : Real.sqrt (π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
  have hsy : Real.sqrt (π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
  have hsqx : Real.sqrt (π x) * Real.sqrt (π x) = π x := Real.mul_self_sqrt (hπ x).le
  have hsqy : Real.sqrt (π y) * Real.sqrt (π y) = π y := Real.mul_self_sqrt (hπ y).le
  constructor
  · intro h
    have hmul := congrArg (fun t ↦ t * (Real.sqrt (π x) * Real.sqrt (π y))) h
    calc π x * A x y
        = (Real.sqrt (π x) * Real.sqrt (π x)) * A x y *
            ((Real.sqrt (π y))⁻¹ * Real.sqrt (π y)) := by
          rw [hsqx, inv_mul_cancel₀ hsy, mul_one]
      _ = Real.sqrt (π x) * A x y * (Real.sqrt (π y))⁻¹ *
            (Real.sqrt (π x) * Real.sqrt (π y)) := by ring
      _ = Real.sqrt (π y) * A y x * (Real.sqrt (π x))⁻¹ *
            (Real.sqrt (π x) * Real.sqrt (π y)) := hmul.symm
      _ = (Real.sqrt (π y) * Real.sqrt (π y)) * A y x *
            ((Real.sqrt (π x))⁻¹ * Real.sqrt (π x)) := by ring
      _ = π y * A y x := by rw [hsqy, inv_mul_cancel₀ hsx, mul_one]
  · intro h
    symm
    have hmul : (π x * A x y) * ((Real.sqrt (π x))⁻¹ * (Real.sqrt (π y))⁻¹) =
        (π y * A y x) * ((Real.sqrt (π x))⁻¹ * (Real.sqrt (π y))⁻¹) := by rw [h]
    have hlhs : (π x * A x y) * ((Real.sqrt (π x))⁻¹ * (Real.sqrt (π y))⁻¹) =
        Real.sqrt (π x) * A x y * (Real.sqrt (π y))⁻¹ := by
      calc (π x * A x y) * ((Real.sqrt (π x))⁻¹ * (Real.sqrt (π y))⁻¹)
          = ((Real.sqrt (π x) * Real.sqrt (π x)) * A x y) *
              ((Real.sqrt (π x))⁻¹ * (Real.sqrt (π y))⁻¹) := by rw [hsqx]
        _ = (Real.sqrt (π x) * (Real.sqrt (π x))⁻¹) *
              (Real.sqrt (π x) * A x y * (Real.sqrt (π y))⁻¹) := by ring
        _ = Real.sqrt (π x) * A x y * (Real.sqrt (π y))⁻¹ := by
            rw [mul_inv_cancel₀ hsx, one_mul]
    have hrhs : (π y * A y x) * ((Real.sqrt (π x))⁻¹ * (Real.sqrt (π y))⁻¹) =
        Real.sqrt (π y) * A y x * (Real.sqrt (π x))⁻¹ := by
      calc (π y * A y x) * ((Real.sqrt (π x))⁻¹ * (Real.sqrt (π y))⁻¹)
          = ((Real.sqrt (π y) * Real.sqrt (π y)) * A y x) *
              ((Real.sqrt (π x))⁻¹ * (Real.sqrt (π y))⁻¹) := by rw [hsqy]
        _ = (Real.sqrt (π y) * (Real.sqrt (π y))⁻¹) *
              (Real.sqrt (π y) * A y x * (Real.sqrt (π x))⁻¹) := by ring
        _ = Real.sqrt (π y) * A y x * (Real.sqrt (π x))⁻¹ := by
            rw [mul_inv_cancel₀ hsy, one_mul]
    linarith

theorem charpoly_sqrtConjMatrix [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (A : Matrix S S ℝ) :
    (sqrtConjMatrix π A).charpoly = A.charpoly := by
  let D₁ : Matrix S S ℝ := Matrix.diagonal (fun x ↦ Real.sqrt (π x))
  let D₂ : Matrix S S ℝ := Matrix.diagonal (fun x ↦ (Real.sqrt (π x))⁻¹)
  have hD₂₁ : D₂ * D₁ = 1 := by
    ext x y
    simp only [D₁, D₂, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp [(Real.sqrt_pos.mpr (hπ x)).ne']
    · simp [hxy]
  change (D₁ * A * D₂).charpoly = A.charpoly
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hD₂₁, Matrix.one_mul]

theorem trace_sqrtConjMatrix [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (A : Matrix S S ℝ) :
    (sqrtConjMatrix π A).trace = A.trace := by
  let D₁ : Matrix S S ℝ := Matrix.diagonal (fun x ↦ Real.sqrt (π x))
  let D₂ : Matrix S S ℝ := Matrix.diagonal (fun x ↦ (Real.sqrt (π x))⁻¹)
  have hD₂₁ : D₂ * D₁ = 1 := by
    ext x y
    simp only [D₁, D₂, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp [(Real.sqrt_pos.mpr (hπ x)).ne']
    · simp [hxy]
  change (D₁ * A * D₂).trace = A.trace
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hD₂₁, Matrix.one_mul]

theorem diag_mul_eq_sqrtConjMatrix [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (A : Matrix S S ℝ) :
    Matrix.diagonal π * A =
      Matrix.diagonal (fun x ↦ Real.sqrt (π x)) * sqrtConjMatrix π A *
        Matrix.diagonal (fun x ↦ Real.sqrt (π x)) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', sqrtConjMatrix_apply]
  have hsy : Real.sqrt (π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
  have hsqx : Real.sqrt (π x) * Real.sqrt (π x) = π x := Real.mul_self_sqrt (hπ x).le
  calc π x * A x y
      = (Real.sqrt (π x) * Real.sqrt (π x)) * A x y * ((Real.sqrt (π y))⁻¹ * Real.sqrt (π y)) := by
        rw [hsqx, inv_mul_cancel₀ hsy, mul_one]
    _ = Real.sqrt (π x) * (Real.sqrt (π x) * A x y * (Real.sqrt (π y))⁻¹) * Real.sqrt (π y) := by
        ring

end DistributionsAndMatrices

section WeightedL2Def

variable {S : Type*}

/-- The Hilbert space $L^2(\pi)$ of real-valued functions on `S` equipped with the weighted inner
product $\langle f, g \rangle_\pi = \sum_{x \in S} f(x) g(x) \pi(x)$. -/
@[ext]
structure WeightedL2 (π : S → ℝ) (hπ : ∀ x, 0 < π x) where
  /-- Underlying function on the finite state space `S`. -/
  toFun : S → ℝ

namespace WeightedL2

section ModuleStructure

variable {π : S → ℝ} {hπ : ∀ x, 0 < π x}

instance : AddCommGroup (WeightedL2 π hπ) where
  zero := ⟨0⟩
  add f g := ⟨f.toFun + g.toFun⟩
  neg f := ⟨-f.toFun⟩
  sub f g := ⟨f.toFun - g.toFun⟩
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  nsmul n a := ⟨n • a.toFun⟩
  nsmul_zero a := by ext x; exact zero_smul ℕ (a.toFun x)
  nsmul_succ n a := by ext x; exact succ_nsmul (a.toFun x) n
  zsmul z a := ⟨z • a.toFun⟩
  zsmul_zero' a := by ext x; exact zero_smul ℤ (a.toFun x)
  zsmul_succ' n a := by
    ext x
    change ((n.succ : ℤ) • a.toFun x) = (n : ℤ) • a.toFun x + a.toFun x
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n a := by
    ext x
    change (Int.negSucc n • a.toFun x) = -(((n + 1 : ℕ) : ℤ) • a.toFun x)
    rw [Int.negSucc_eq, Nat.cast_add, Nat.cast_one, neg_smul]
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  add_comm a b := by ext x; exact add_comm _ _
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg _ _

instance : Module ℝ (WeightedL2 π hπ) where
  smul r f := ⟨r • f.toFun⟩
  one_smul a := by ext x; exact one_smul ℝ (a.toFun x)
  mul_smul r s a := by ext x; exact mul_smul r s (a.toFun x)
  smul_zero r := by ext x; exact smul_zero r
  smul_add r a b := by ext x; exact smul_add r (a.toFun x) (b.toFun x)
  add_smul r s a := by ext x; exact add_smul r s (a.toFun x)
  zero_smul a := by ext x; exact zero_smul ℝ (a.toFun x)

@[simp] theorem zero_toFun : (0 : WeightedL2 π hπ).toFun = 0 := rfl
@[simp] theorem add_toFun (f g : WeightedL2 π hπ) : (f + g).toFun = f.toFun + g.toFun := rfl
@[simp] theorem neg_toFun (f : WeightedL2 π hπ) : (-f).toFun = -f.toFun := rfl
@[simp] theorem sub_toFun (f g : WeightedL2 π hπ) : (f - g).toFun = f.toFun - g.toFun := rfl
@[simp] theorem smul_toFun (r : ℝ) (f : WeightedL2 π hπ) : (r • f).toFun = r • f.toFun := rfl

/-- The constant-one function `1 : S → ℝ` in `WeightedL2 π hπ`. -/
def constOne (π : S → ℝ) (hπ : ∀ x, 0 < π x) : WeightedL2 π hπ := ⟨fun _ ↦ 1⟩

@[simp] theorem constOne_toFun (π : S → ℝ) (hπ : ∀ x, 0 < π x) (x : S) :
    (constOne π hπ).toFun x = 1 := rfl

/-- Linear equivalence between `WeightedL2 π hπ` and `S → ℝ`. -/
def toFunLinearEquiv (π : S → ℝ) (hπ : ∀ x, 0 < π x) : WeightedL2 π hπ ≃ₗ[ℝ] (S → ℝ) where
  toFun := WeightedL2.toFun
  invFun := WeightedL2.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Finite S] : FiniteDimensional ℝ (WeightedL2 π hπ) :=
  Module.Finite.equiv (toFunLinearEquiv π hπ).symm

end ModuleStructure

end WeightedL2

end WeightedL2Def

section WeightedInnerProduct

variable {S : Type*} [Fintype S]

/-- The $L^2(\pi)$ inner product $\langle f, g \rangle_\pi = \sum_{x \in S} f(x) g(x) \pi(x)$. -/
def l2Inner (π : S → ℝ) (f g : S → ℝ) : ℝ :=
  ∑ x, f x * g x * π x

theorem l2Inner_def (π : S → ℝ) (f g : S → ℝ) :
    l2Inner π f g = ∑ x, f x * g x * π x := rfl

theorem l2Inner_comm (π : S → ℝ) (f g : S → ℝ) :
    l2Inner π f g = l2Inner π g f :=
  Finset.sum_congr rfl fun x _ ↦ by ring

theorem l2Inner_eq_dotProduct_diag [DecidableEq S] (π : S → ℝ) (f g : S → ℝ) :
    l2Inner π f g = f ⬝ᵥ (Matrix.diagonal π *ᵥ g) := by
  simp [l2Inner, dotProduct, Matrix.mulVec_diagonal, mul_left_comm, mul_comm]

theorem l2Inner_mulVec_comm (π : S → ℝ) (P : Matrix S S ℝ) (hrev : IsReversible π P)
    (f g : S → ℝ) :
    l2Inner π f (P *ᵥ g) = l2Inner π (P *ᵥ f) g := by
  simp only [l2Inner, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  calc f x * (P x y * g y) * π x
      = f x * g y * (π x * P x y) := by ring
    _ = f x * g y * (π y * P y x) := by rw [hrev x y]
    _ = P y x * f x * g y * π y := by ring

namespace WeightedL2

section InnerProduct

variable {π : S → ℝ} {hπ : ∀ x, 0 < π x}

theorem finrank_eq : Module.finrank ℝ (WeightedL2 π hπ) = Fintype.card S := by
  rw [(toFunLinearEquiv π hπ).finrank_eq, Module.finrank_pi]

noncomputable instance instInnerProductSpaceCore :
    InnerProductSpace.Core ℝ (WeightedL2 π hπ) where
  inner f g := l2Inner π f.toFun g.toFun
  conj_inner_symm f g := by
    simp only [RCLike.conj_to_real]
    exact l2Inner_comm π g.toFun f.toFun
  add_left f g h := by
    simp only [l2Inner, add_toFun, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  smul_left f g r := by
    simp only [l2Inner, smul_toFun, Pi.smul_apply, smul_eq_mul, RCLike.conj_to_real,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real, l2Inner]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (mul_self_nonneg _) (hπ x).le
  definite f hf := by
    simp only [l2Inner] at hf
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (mul_self_nonneg (f.toFun x)) (hπ x).le).mp hf
    ext x
    have hx := h0 x (Finset.mem_univ x)
    rcases mul_eq_zero.mp hx with hsq | hπx
    · exact mul_self_eq_zero.mp hsq
    · exact absurd hπx (hπ x).ne'

noncomputable instance : NormedAddCommGroup (WeightedL2 π hπ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (WeightedL2 π hπ) :=
  InnerProductSpace.ofCore _

noncomputable instance : CompleteSpace (WeightedL2 π hπ) :=
  FiniteDimensional.completeSpace ℝ (WeightedL2 π hπ)

theorem inner_eq (f g : WeightedL2 π hπ) :
    ⟪f, g⟫_ℝ = l2Inner π f.toFun g.toFun := rfl

theorem inner_eq_sum (f g : WeightedL2 π hπ) :
    ⟪f, g⟫_ℝ = ∑ x, f.toFun x * g.toFun x * π x := rfl

theorem norm_sq_eq (f : WeightedL2 π hπ) :
    ‖f‖ ^ 2 = l2Inner π f.toFun f.toFun := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

theorem inner_constOne (f : WeightedL2 π hπ) :
    ⟪f, constOne π hπ⟫_ℝ = ∑ x, f.toFun x * π x := by
  simp [inner_eq_sum]

theorem inner_constOne_self (hsum : ∑ x, π x = 1) :
    ⟪constOne π hπ, constOne π hπ⟫_ℝ = 1 := by
  rw [inner_eq_sum]
  simp [hsum]

theorem norm_constOne (hsum : ∑ x, π x = 1) :
    ‖constOne π hπ‖ = 1 := by
  have hsq : ‖constOne π hπ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_constOne_self hsum]
  nlinarith [norm_nonneg (constOne π hπ)]

end InnerProduct

/-- Isometric linear equivalence from `WeightedL2 π hπ` to `EuclideanSpace ℝ S` given by
`f ↦ (√(π x) * f x)_x`. -/
noncomputable def toEuclideanIsometry (π : S → ℝ) (hπ : ∀ x, 0 < π x) :
    WeightedL2 π hπ ≃ₗᵢ[ℝ] EuclideanSpace ℝ S where
  toFun f := WithLp.toLp 2 (fun x ↦ Real.sqrt (π x) * f.toFun x)
  invFun v := ⟨fun x ↦ (Real.sqrt (π x))⁻¹ * v.ofLp x⟩
  left_inv f := by
    ext x
    have hsqrt : Real.sqrt (π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
    simp [hsqrt]
  right_inv v := by
    ext x
    have hsqrt : Real.sqrt (π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
    simp [hsqrt]
  map_add' f g := by
    ext x
    simp [mul_add]
  map_smul' r f := by
    ext x
    simp [mul_left_comm]
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, l2Inner]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc (Real.sqrt (π x) * f.toFun x) ^ 2
        = f.toFun x * f.toFun x * (Real.sqrt (π x) ^ 2) := by ring
      _ = f.toFun x * f.toFun x * π x := by rw [Real.sq_sqrt (hπ x).le]

@[simp] theorem toEuclideanIsometry_apply (π : S → ℝ) (hπ : ∀ x, 0 < π x)
    (f : WeightedL2 π hπ) (x : S) :
    (toEuclideanIsometry π hπ f).ofLp x = Real.sqrt (π x) * f.toFun x := rfl

@[simp] theorem toEuclideanIsometry_symm_toFun (π : S → ℝ) (hπ : ∀ x, 0 < π x)
    (v : EuclideanSpace ℝ S) (x : S) :
    ((toEuclideanIsometry π hπ).symm v).toFun x = (Real.sqrt (π x))⁻¹ * v.ofLp x := rfl

/-- The zero-mean subspace $L^2_0(\pi) = \{f \in L^2(\pi) : \sum_x f(x) \pi(x) = 0\}$. -/
noncomputable def l2ZeroSubspace (π : S → ℝ) (hπ : ∀ x, 0 < π x) : Submodule ℝ (WeightedL2 π hπ) :=
  (Submodule.span ℝ {constOne π hπ})ᗮ

theorem mem_l2ZeroSubspace_iff {π : S → ℝ} {hπ : ∀ x, 0 < π x} (f : WeightedL2 π hπ) :
    f ∈ l2ZeroSubspace π hπ ↔ ∑ x, f.toFun x * π x = 0 := by
  rw [l2ZeroSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_constOne]

/-- Centering a vector `f ∈ WeightedL2 π hπ` by subtracting its `π`-expectation. -/
noncomputable def center (π : S → ℝ) (hπ : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (f : WeightedL2 π hπ) : l2ZeroSubspace π hπ :=
  ⟨f - (∑ x, f.toFun x * π x) • constOne π hπ, by
    rw [mem_l2ZeroSubspace_iff]
    simp only [sub_toFun, smul_toFun, constOne_toFun, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one, sub_self]⟩

theorem eq_center_add_constOne {π : S → ℝ} {hπ : ∀ x, 0 < π x} (hsum : ∑ x, π x = 1)
    (f : WeightedL2 π hπ) :
    f = (center π hπ hsum f : WeightedL2 π hπ) + (∑ x, f.toFun x * π x) • constOne π hπ := by
  simp [center]

@[simp] theorem center_toFun {π : S → ℝ} {hπ : ∀ x, 0 < π x} (hsum : ∑ x, π x = 1)
    (f : WeightedL2 π hπ) :
    (center π hπ hsum f : WeightedL2 π hπ).toFun =
      fun x ↦ f.toFun x - ∑ y, f.toFun y * π y := by
  ext x
  simp [center]

theorem finrank_l2ZeroSubspace {π : S → ℝ} (hπ_dist : IsPosProbDist π) :
    Module.finrank ℝ (l2ZeroSubspace π hπ_dist.pos) = Fintype.card S - 1 := by
  have h1 : constOne π hπ_dist.pos ≠ 0 := by
    intro h0
    have hnorm := norm_constOne (hπ := hπ_dist.pos) hπ_dist.sum_eq_one
    rw [h0, norm_zero] at hnorm
    linarith
  have hspan : Module.finrank ℝ (Submodule.span ℝ {constOne π hπ_dist.pos}) = 1 :=
    finrank_span_singleton h1
  have horth :=
    Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {constOne π hπ_dist.pos})
  rw [hspan, finrank_eq] at horth
  change 1 + Module.finrank ℝ (l2ZeroSubspace π hπ_dist.pos) = Fintype.card S at horth
  omega

/-- The linear operator on `WeightedL2 π hπ` induced by a matrix `P : Matrix S S ℝ`. -/
def matrixOp (π : S → ℝ) (hπ : ∀ x, 0 < π x) (P : Matrix S S ℝ) :
    WeightedL2 π hπ →ₗ[ℝ] WeightedL2 π hπ where
  toFun f := ⟨P *ᵥ f.toFun⟩
  map_add' f g := by ext x; simp [Matrix.mulVec_add]
  map_smul' r f := by ext x; simp [Matrix.mulVec_smul]

section MatrixOpAPI

variable {π : S → ℝ} {hπ : ∀ x, 0 < π x}

@[simp] theorem matrixOp_toFun (P : Matrix S S ℝ) (f : WeightedL2 π hπ) :
    (matrixOp π hπ P f).toFun = P *ᵥ f.toFun := rfl

@[simp] theorem matrixOp_one [DecidableEq S] :
    matrixOp π hπ (1 : Matrix S S ℝ) = LinearMap.id := by
  ext f x; simp

@[simp] theorem matrixOp_mul (P Q : Matrix S S ℝ) :
    matrixOp π hπ (P * Q) = (matrixOp π hπ P).comp (matrixOp π hπ Q) := by
  ext f x; simp [Matrix.mulVec_mulVec]

@[simp] theorem matrixOp_pow [DecidableEq S] (P : Matrix S S ℝ) (k : ℕ) :
    matrixOp π hπ (P ^ k) = (matrixOp π hπ P) ^ k := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih => rw [pow_succ, matrixOp_mul, ih, pow_succ, Module.End.mul_eq_comp]

theorem matrixOp_add (P Q : Matrix S S ℝ) :
    matrixOp π hπ (P + Q) = matrixOp π hπ P + matrixOp π hπ Q := by
  ext f x; simp [Matrix.add_mulVec]

theorem matrixOp_sub (P Q : Matrix S S ℝ) :
    matrixOp π hπ (P - Q) = matrixOp π hπ P - matrixOp π hπ Q := by
  ext f x; simp [Matrix.sub_mulVec]

theorem matrixOp_smul (r : ℝ) (P : Matrix S S ℝ) :
    matrixOp π hπ (r • P) = r • matrixOp π hπ P := by
  ext f x; simp [Matrix.smul_mulVec]

theorem matrixOp_constOne {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) :
    matrixOp π hπ P (constOne π hπ) = constOne π hπ := by
  ext x
  exact congrFun hP.mulVec_one x

theorem isSymmetric_matrixOp_of_isReversible {P : Matrix S S ℝ} (hrev : IsReversible π P) :
    (matrixOp π hπ P).IsSymmetric := by
  intro f g
  exact (l2Inner_mulVec_comm π P hrev f.toFun g.toFun).symm

theorem isSymmetric_matrixOp_iff_isReversible (P : Matrix S S ℝ) :
    (matrixOp π hπ P).IsSymmetric ↔ IsReversible π P := by
  classical
  refine ⟨fun hsym x y ↦ ?_, isSymmetric_matrixOp_of_isReversible⟩
  have hxy := hsym ⟨Pi.single x 1⟩ ⟨Pi.single y 1⟩
  simp only [inner_eq_sum, matrixOp_toFun, Matrix.mulVec, dotProduct, Pi.single_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hxy
  linarith

/-- Conjugation by `toEuclideanIsometry π hπ` identifies `matrixOp π hπ A` with
`Matrix.toEuclideanLin (sqrtConjMatrix π A)`. -/
theorem toEuclideanIsometry_conj_matrixOp [DecidableEq S] (A : Matrix S S ℝ) :
    (toEuclideanIsometry π hπ).toLinearMap ∘ₗ matrixOp π hπ A ∘ₗ
      (toEuclideanIsometry π hπ).symm.toLinearMap =
      Matrix.toEuclideanLin (sqrtConjMatrix π A) := by
  ext v x
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    Function.comp_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, toEuclideanIsometry_apply,
    matrixOp_toFun, Matrix.mulVec, dotProduct, toEuclideanIsometry_symm_toFun,
    sqrtConjMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

theorem charpoly_matrixOp [DecidableEq S] (A : Matrix S S ℝ) :
    (matrixOp π hπ A).charpoly = A.charpoly := by
  let e : WeightedL2 π hπ ≃ₗ[ℝ] (S → ℝ) := toFunLinearEquiv π hπ
  have hconj : e.conj (matrixOp π hπ A) = Matrix.toLin' A := by
    ext f x
    simp [LinearEquiv.conj_apply, e, toFunLinearEquiv, matrixOp_toFun]
  rw [← e.charpoly_conj (matrixOp π hπ A), hconj, Matrix.charpoly_toLin']

/-- Invariance of `l2ZeroSubspace π hπ` under `matrixOp π hπ P` when `π` is stationary for `P`. -/
theorem mem_l2ZeroSubspace_matrixOp {P : Matrix S S ℝ} (hstat : IsStationary π P)
    {f : WeightedL2 π hπ} (hf : f ∈ l2ZeroSubspace π hπ) :
    matrixOp π hπ P f ∈ l2ZeroSubspace π hπ := by
  rw [mem_l2ZeroSubspace_iff] at hf ⊢
  simp only [matrixOp_toFun, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ y, ∑ x, P x y * f.toFun y * π x
      = ∑ y, f.toFun y * ∑ x, π x * P x y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ∑ y, f.toFun y * π y := Finset.sum_congr rfl fun y _ ↦ by rw [hstat y]
    _ = 0 := hf

/-- Restriction of `matrixOp π hπ P` to the zero-mean subspace `l2ZeroSubspace π hπ`. -/
noncomputable def matrixOpZero (π : S → ℝ) (hπ : ∀ x, 0 < π x) (P : Matrix S S ℝ)
    (hstat : IsStationary π P) : l2ZeroSubspace π hπ →ₗ[ℝ] l2ZeroSubspace π hπ :=
  (matrixOp π hπ P).restrict fun _ hf ↦ mem_l2ZeroSubspace_matrixOp hstat hf

@[simp] theorem coe_matrixOpZero {P : Matrix S S ℝ} (hstat : IsStationary π P)
    (f : l2ZeroSubspace π hπ) :
    (matrixOpZero π hπ P hstat f : WeightedL2 π hπ) = matrixOp π hπ P f := rfl

theorem isSymmetric_matrixOpZero {P : Matrix S S ℝ} (hstat : IsStationary π P)
    (hrev : IsReversible π P) :
    (matrixOpZero π hπ P hstat).IsSymmetric :=
  (isSymmetric_matrixOp_of_isReversible hrev).restrict_invariant
    fun _ hf ↦ mem_l2ZeroSubspace_matrixOp hstat hf

theorem matrixOpZero_iidMatrix_eq_zero {π : S → ℝ} (hπ : IsPosProbDist π) :
    matrixOpZero π hπ.pos (iidMatrix π)
      (isStationary_of_isReversible (iidMatrix_isTransitionMatrix hπ) (iidMatrix_isReversible π)) =
      0 := by
  ext ⟨f, hf⟩ x
  rw [mem_l2ZeroSubspace_iff] at hf
  simp only [coe_matrixOpZero, matrixOp_toFun, Matrix.mulVec, dotProduct, iidMatrix_apply]
  simpa [mul_comm] using hf

end MatrixOpAPI

end WeightedL2

end WeightedInnerProduct

section SelfAdjointHelpers

/-- If `A` and `B` are self-adjoint operators on a real inner product space, then `B ∘ₗ A ∘ₗ B`
is also self-adjoint (Section 2, line 345). -/
theorem isSymmetric_comp_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (B ∘ₗ A ∘ₗ B).IsSymmetric := by
  intro x y
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [hB (A (B x)) y, hA (B x) (B y), hB x (A (B y))]

/-- Quadratic-form expansion of a self-adjoint operator `A` in its orthonormal eigenbasis
(Section 2, lines 312–315). -/
theorem isSymmetric_inner_self_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n) {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (f : E) :
    ⟪f, A f⟫_ℝ = ∑ i : Fin n, hA.eigenvalues hn i * ((hA.eigenvectorBasis hn).repr f i) ^ 2 := by
  let b := hA.eigenvectorBasis hn
  have hrepr : b.repr (A f) = WithLp.toLp 2 (fun i ↦ hA.eigenvalues hn i * b.repr f i) := by
    ext i
    exact hA.eigenvectorBasis_apply_self_apply hn f i
  calc ⟪f, A f⟫_ℝ
      = ⟪b.repr f, b.repr (A f)⟫_ℝ := (b.repr.inner_map_map f (A f)).symm
    _ = ∑ i : Fin n, b.repr (A f) i * b.repr f i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct]
    _ = ∑ i : Fin n, hA.eigenvalues hn i * (b.repr f i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrepr]
        simp [sq, mul_left_comm, mul_comm]

/-- Any self-adjoint operator on a finite-dimensional real inner product space whose eigenvalues
are all zero is the zero operator (Section 2, lines 328–332). -/
theorem eq_zero_of_isSymmetric_of_eigenvalues_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hzero : ∀ ev : ℝ, Module.End.HasEigenvalue A ev → ev = 0) :
    A = 0 := by
  let hn : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  let b := hA.eigenvectorBasis hn
  ext f
  rw [← b.sum_repr f, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, hA.apply_eigenvectorBasis hn i]
  have hev : hA.eigenvalues hn i = 0 := hzero _ (hA.hasEigenvalue_eigenvalues hn i)
  simp [hev]

end SelfAdjointHelpers

section SpectralDirichlet

variable {S : Type*} [Fintype S]

/-- Dirichlet form identity on $L^2(\pi)$:
$\langle f, (I - P) f \rangle_\pi = \frac{1}{2} \sum_{x, y} \pi(x) P(x, y) (f(x) - f(y))^2$. -/
theorem l2Inner_sub_mulVec_eq_dirichlet {π : S → ℝ} {P : Matrix S S ℝ}
    (hstat : IsStationary π P) (hP : IsTransitionMatrix P) (f : S → ℝ) :
    l2Inner π f (f - P *ᵥ f) =
      (1 / 2 : ℝ) * ∑ x, ∑ y, π x * P x y * (f x - f y) ^ 2 := by
  have h1 : ∑ x, ∑ y, π x * P x y * (f x) ^ 2 = l2Inner π f f := by
    simp only [l2Inner]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc ∑ y, π x * P x y * (f x) ^ 2
        = f x * f x * π x * ∑ y, P x y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = f x * f x * π x * 1 := by rw [hP.row_sum x]
      _ = f x * f x * π x := mul_one _
  have h2 : ∑ x, ∑ y, π x * P x y * (f y) ^ 2 = l2Inner π f f := by
    rw [Finset.sum_comm]
    simp only [l2Inner]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc ∑ x, π x * P x y * (f y) ^ 2
        = (f y) ^ 2 * ∑ x, π x * P x y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (f y) ^ 2 * π y := by rw [hstat y]
      _ = f y * f y * π y := by ring
  have h3 : ∑ x, ∑ y, π x * P x y * (f x * f y) = l2Inner π f (P *ᵥ f) := by
    simp only [l2Inner, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hexp : ∑ x, ∑ y, π x * P x y * (f x - f y) ^ 2 =
      (∑ x, ∑ y, π x * P x y * (f x) ^ 2) - 2 * (∑ x, ∑ y, π x * P x y * (f x * f y)) +
        (∑ x, ∑ y, π x * P x y * (f y) ^ 2) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hlhs : l2Inner π f (f - P *ᵥ f) = l2Inner π f f - l2Inner π f (P *ᵥ f) := by
    simp only [l2Inner, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hlhs, hexp, h1, h2, h3]
  ring

/-- Sign-flipped Dirichlet form identity on $L^2(\pi)$:
$\langle f, (I + P) f \rangle_\pi = \frac{1}{2} \sum_{x, y} \pi(x) P(x, y) (f(x) + f(y))^2$. -/
theorem l2Inner_add_mulVec_eq {π : S → ℝ} {P : Matrix S S ℝ}
    (hstat : IsStationary π P) (hP : IsTransitionMatrix P) (f : S → ℝ) :
    l2Inner π f (f + P *ᵥ f) =
      (1 / 2 : ℝ) * ∑ x, ∑ y, π x * P x y * (f x + f y) ^ 2 := by
  have h1 : ∑ x, ∑ y, π x * P x y * (f x) ^ 2 = l2Inner π f f := by
    simp only [l2Inner]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc ∑ y, π x * P x y * (f x) ^ 2
        = f x * f x * π x * ∑ y, P x y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = f x * f x * π x * 1 := by rw [hP.row_sum x]
      _ = f x * f x * π x := mul_one _
  have h2 : ∑ x, ∑ y, π x * P x y * (f y) ^ 2 = l2Inner π f f := by
    rw [Finset.sum_comm]
    simp only [l2Inner]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc ∑ x, π x * P x y * (f y) ^ 2
        = (f y) ^ 2 * ∑ x, π x * P x y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (f y) ^ 2 * π y := by rw [hstat y]
      _ = f y * f y * π y := by ring
  have h3 : ∑ x, ∑ y, π x * P x y * (f x * f y) = l2Inner π f (P *ᵥ f) := by
    simp only [l2Inner, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hexp : ∑ x, ∑ y, π x * P x y * (f x + f y) ^ 2 =
      (∑ x, ∑ y, π x * P x y * (f x) ^ 2) + 2 * (∑ x, ∑ y, π x * P x y * (f x * f y)) +
        (∑ x, ∑ y, π x * P x y * (f y) ^ 2) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hlhs : l2Inner π f (f + P *ᵥ f) = l2Inner π f f + l2Inner π f (P *ᵥ f) := by
    simp only [l2Inner, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hlhs, hexp, h1, h2, h3]
  ring

/-- For an irreducible transition matrix `P` with positive stationary distribution `π`, any
harmonic vector `P *ᵥ f = f` is constant. -/
theorem eq_const_of_mulVec_eq_self {π : S → ℝ} (hπ : ∀ x, 0 < π x) {P : Matrix S S ℝ}
    (hstat : IsStationary π P) (hP : IsTransitionMatrix P) (hirr : P.IsIrreducible)
    {f : S → ℝ} (hf : P *ᵥ f = f) : ∀ x y, f x = f y := by
  have hdir := l2Inner_sub_mulVec_eq_dirichlet hstat hP f
  have hsub : f - P *ᵥ f = 0 := sub_eq_zero.mpr hf.symm
  rw [hsub] at hdir
  have hzero : l2Inner π f 0 = 0 := by simp [l2Inner]
  rw [hzero] at hdir
  have hsum_zero : ∑ x, ∑ y, π x * P x y * (f x - f y) ^ 2 = 0 := by linarith
  have hterm_nonneg : ∀ x : S, 0 ≤ ∑ y, π x * P x y * (f x - f y) ^ 2 := fun x ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (mul_nonneg (hπ x).le (hP.nonneg x y)) (sq_nonneg _)
  have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nonneg x).mp hsum_zero
  have hedge : ∀ x y : S, 0 < P x y → f x = f y := by
    intro x y hPxy
    have hy_zero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
      mul_nonneg (mul_nonneg (hπ x).le (hP.nonneg x z)) (sq_nonneg _)).mp
      (hx_zero x (Finset.mem_univ x)) y (Finset.mem_univ y)
    have hpos : 0 < π x * P x y := mul_pos (hπ x) hPxy
    have hsq : (f x - f y) ^ 2 = 0 := (mul_eq_zero.mp hy_zero).resolve_left hpos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  intro x y
  let _ : Quiver S := Matrix.toQuiver P
  obtain ⟨p, hp⟩ := hirr.connected x y
  clear hp
  induction p with
  | nil => rfl
  | @cons u v q e ih => exact ih.trans (hedge u v e.down)

/-- **Period-2 dichotomy** (Section 2, lines 364–365): An irreducible reversible periodic chain
must have period `p = 2`. -/
theorem period_eq_two_of_isReversible {π : S → ℝ} (hπ : ∀ x, 0 < π x) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hrev : IsReversible π P) {p : ℕ} {part : S → Fin p}
    (hper : IsPeriodicPartition P p part) : p = 2 := by
  rcases hper with ⟨hp1, hsurj, hstep⟩
  obtain ⟨x, hx⟩ := hsurj ⟨0, by omega⟩
  have hsum : ∑ y, P x y = 1 := hP.row_sum x
  obtain ⟨y, _, hy_pos⟩ : ∃ y ∈ Finset.univ, 0 < P x y := by
    by_contra hnone
    push Not at hnone
    have : ∑ y, P x y = 0 :=
      Finset.sum_eq_zero fun y _ ↦ le_antisymm (hnone y (Finset.mem_univ y)) (hP.nonneg x y)
    linarith
  have hyx_pos : 0 < P y x := by
    have hxy := hrev x y
    have h1 : 0 < π x * P x y := mul_pos (hπ x) hy_pos
    rw [hxy] at h1
    exact pos_of_mul_pos_right h1 (hπ y).le
  have h1 := hstep x y hy_pos
  have h2 := hstep y x hyx_pos
  rw [hx] at h1 h2
  simp only [zero_add, Nat.mod_eq_of_lt hp1] at h1
  rw [h1] at h2
  have hmod : 2 % p = 0 := by simpa using h2.symm
  have hdvd : p ∣ 2 := Nat.dvd_of_mod_eq_zero hmod
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

end SpectralDirichlet

section SpectralProperties

variable {S : Type*} [Fintype S]

/-- **Lemma 1(a)** (Section 2, lines 262–263): If `P` is reversible with respect to a positive
distribution `π`, every complex eigenvalue of `P` is real. -/
theorem reversible_eigenvalue_real [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    {P : Matrix S S ℝ} (hrev : IsReversible π P) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (P.map (algebraMap ℝ ℂ))) μ) :
    μ.im = 0 := by
  have hB_herm : (sqrtConjMatrix π P).IsHermitian :=
    (isHermitian_sqrtConjMatrix_iff hπ P).mpr hrev
  have hroot : (P.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_toLin']
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mp hμ
  rw [← charpoly_sqrtConjMatrix hπ P, hB_herm.charpoly_eq, Polynomial.IsRoot.def,
    Polynomial.map_prod] at hroot
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and] at hroot
  obtain ⟨i, hi⟩ := hroot
  have hμ_eq : μ = (hB_herm.eigenvalues i : ℂ) := sub_eq_zero.mp hi
  rw [hμ_eq]
  exact Complex.ofReal_im _

/-- **Lemma 1(b)** (Section 2, lines 263–264): Every real eigenvalue of a matrix `P` has a
nonzero real eigenvector. -/
theorem reversible_real_eigenvector [DecidableEq S] {P : Matrix S S ℝ} {ev : ℝ}
    (hev : Module.End.HasEigenvalue (Matrix.toLin' P) ev) :
    ∃ v : S → ℝ, v ≠ 0 ∧ P *ᵥ v = ev • v := by
  obtain ⟨v, hv_eig, hv_ne⟩ := hev.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
  exact ⟨v, hv_ne, hv_eig⟩

/-- **Lemma 1(c)** (Section 2, lines 264–269): Eigenvectors of a reversible matrix `P` corresponding
to distinct eigenvalues are orthogonal in $L^2(\pi)$ (`v₁ ⬝ᵥ (diagonal π *ᵥ v₂) = 0`). -/
theorem reversible_eigenvector_orthogonal [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    {P : Matrix S S ℝ} (hrev : IsReversible π P) {ev₁ ev₂ : ℝ} {v₁ v₂ : S → ℝ}
    (hv₁ : P *ᵥ v₁ = ev₁ • v₁) (hv₂ : P *ᵥ v₂ = ev₂ • v₂) (hne : ev₁ ≠ ev₂) :
    v₁ ⬝ᵥ (Matrix.diagonal π *ᵥ v₂) = 0 := by
  let f₁ : WeightedL2 π hπ := ⟨v₁⟩
  let f₂ : WeightedL2 π hπ := ⟨v₂⟩
  have hsym := WeightedL2.isSymmetric_matrixOp_of_isReversible (hπ := hπ) hrev
  have hf₁ : WeightedL2.matrixOp π hπ P f₁ = ev₁ • f₁ := by ext x; exact congrFun hv₁ x
  have hf₂ : WeightedL2.matrixOp π hπ P f₂ = ev₂ • f₂ := by ext x; exact congrFun hv₂ x
  have hinner : ev₁ * ⟪f₁, f₂⟫_ℝ = ev₂ * ⟪f₁, f₂⟫_ℝ := by
    have h := hsym f₁ f₂
    rw [hf₁, hf₂, inner_smul_left, inner_smul_right] at h
    simpa using h
  have hzero : ⟪f₁, f₂⟫_ℝ = 0 := by
    have : (ev₁ - ev₂) * ⟪f₁, f₂⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  simpa [WeightedL2.inner_eq, l2Inner_eq_dotProduct_diag] using hzero

/-- **Lemma 1(d)** (Section 2, lines 269–270): Every eigenvalue of a transition matrix `P` lies in
`[-1, 1]`. -/
theorem reversible_eigenvalue_mem_Icc [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) {ev : ℝ}
    (hev : Module.End.HasEigenvalue (Matrix.toLin' P) ev) :
    ev ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨v, hv_eig, hv_ne⟩ := hev.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
  have hnonempty : Nonempty S := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hv_ne (funext fun x ↦ (IsEmpty.false x).elim)
  obtain ⟨x₀, _, hx₀_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : S ↦ |v x|)
  have hx₀_pos : 0 < |v x₀| := by
    by_contra hle
    push Not at hle
    have hv0 : v = 0 := funext fun x ↦ by
      have h1 : |v x| ≤ |v x₀| :=
        hx₀_max ▸ Finset.le_sup' (fun y : S ↦ |v y|) (Finset.mem_univ x)
      exact abs_nonpos_iff.mp (h1.trans hle)
    exact hv_ne hv0
  have habs_le : |ev| * |v x₀| ≤ |v x₀| := by
    calc |ev| * |v x₀|
        = |ev * v x₀| := (abs_mul ev (v x₀)).symm
      _ = |(P *ᵥ v) x₀| := by rw [congrFun hv_eig x₀]; rfl
      _ = |∑ y, P x₀ y * v y| := rfl
      _ ≤ ∑ y, |P x₀ y * v y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, P x₀ y * |v y| := Finset.sum_congr rfl fun y _ ↦ by
        rw [abs_mul, abs_of_nonneg (hP.nonneg x₀ y)]
      _ ≤ ∑ y, P x₀ y * |v x₀| := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left
          (hx₀_max ▸ Finset.le_sup' (fun z : S ↦ |v z|) (Finset.mem_univ y)) (hP.nonneg x₀ y)
      _ = (∑ y, P x₀ y) * |v x₀| := (Finset.sum_mul ..).symm
      _ = 1 * |v x₀| := by rw [hP.row_sum x₀]
      _ = |v x₀| := one_mul _
  have habs : |ev| ≤ 1 := by
    nlinarith
  exact abs_le.mp habs

/-- On $L^2_0(\pi)$, every eigenvalue of an irreducible transition matrix is strictly less than
`1`. -/
theorem eigenvalue_lt_one_on_l2Zero {π : S → ℝ} (hπ : ∀ x, 0 < π x) {P : Matrix S S ℝ}
    (hstat : IsStationary π P) (hP : IsTransitionMatrix P) (hirr : P.IsIrreducible) {ev : ℝ}
    (hev : Module.End.HasEigenvalue (WeightedL2.matrixOpZero π hπ P hstat) ev) :
    ev < 1 := by
  classical
  obtain ⟨⟨f, hf_zero⟩, hf_eig, hf_ne⟩ := hev.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hf_eig
  have hf_full : P *ᵥ f.toFun = ev • f.toFun := by
    ext x
    exact congrFun (congrArg WeightedL2.toFun (congrArg Subtype.val hf_eig)) x
  have hle : ev ≤ 1 := by
    have hfull_eig : Module.End.HasEigenvalue (Matrix.toLin' P) ev := by
      refine Module.End.hasEigenvalue_of_hasEigenvector
        ⟨?_, fun h0 ↦ hf_ne (Subtype.ext (by ext x; exact congrFun h0 x))⟩
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact hf_full
    exact (reversible_eigenvalue_mem_Icc hP hfull_eig).2
  refine lt_of_le_of_ne hle fun h1 ↦ ?_
  rw [h1, one_smul] at hf_full
  have hconst := eq_const_of_mulVec_eq_self hπ hstat hP hirr hf_full
  rw [WeightedL2.mem_l2ZeroSubspace_iff] at hf_zero
  have hf0 : f = 0 := by
    ext x
    have hsum : (∑ y, π y) * f.toFun x = 0 := by
      rw [Finset.sum_mul, ← hf_zero]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [hconst y x, mul_comm]
    have hπsum : ∑ y, π y ≠ 0 :=
      (Finset.sum_pos (fun y _ ↦ hπ y) ⟨x, Finset.mem_univ x⟩).ne'
    exact (mul_eq_zero.mp hsum).resolve_left hπsum
  exact hf_ne (Subtype.ext hf0)

/-- Every eigenvalue of `matrixOpZero π hπ P hstat` lies in `[-1, 1]`. -/
theorem eigenvalue_mem_Icc_on_l2Zero {π : S → ℝ} (hπ : ∀ x, 0 < π x) {P : Matrix S S ℝ}
    (hstat : IsStationary π P) (hP : IsTransitionMatrix P) {ev : ℝ}
    (hev : Module.End.HasEigenvalue (WeightedL2.matrixOpZero π hπ P hstat) ev) :
    ev ∈ Set.Icc (-1 : ℝ) 1 := by
  classical
  obtain ⟨⟨f, _⟩, hf_eig, hf_ne⟩ := hev.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hf_eig
  have hf_full : Module.End.HasEigenvalue (Matrix.toLin' P) ev := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨?_, fun h0 ↦ hf_ne (Subtype.ext (by ext x; exact congrFun h0 x))⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    ext x
    exact congrFun (congrArg WeightedL2.toFun (congrArg Subtype.val hf_eig)) x
  exact reversible_eigenvalue_mem_Icc hP hf_full

/-- **Spectral characterization of aperiodicity** (Section 2, lines 364–367): For an irreducible
reversible transition matrix `P`, `P` is aperiodic if and only if `-1` is not an eigenvalue of
`P`. -/
theorem isAperiodicMatrix_iff_neg_one_not_eigenvalue [DecidableEq S] {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) {P : Matrix S S ℝ} (hstat : IsStationary π P) (hP : IsTransitionMatrix P)
    (hrev : IsReversible π P) (hirr : P.IsIrreducible) :
    IsAperiodicMatrix P ↔ ¬ Module.End.HasEigenvalue (Matrix.toLin' P) (-1) := by
  constructor
  · intro haper heig
    obtain ⟨g, hg_ne, hg_eig⟩ := reversible_real_eigenvector heig
    have hadd_zero : g + P *ᵥ g = 0 := by
      rw [hg_eig, neg_one_smul, add_neg_cancel]
    have hdir := l2Inner_add_mulVec_eq hstat hP g
    rw [hadd_zero] at hdir
    have hzero : l2Inner π g 0 = 0 := by simp [l2Inner]
    rw [hzero] at hdir
    have hsum_zero : ∑ x, ∑ y, π x * P x y * (g x + g y) ^ 2 = 0 := by linarith
    have hterm_nonneg : ∀ x : S, 0 ≤ ∑ y, π x * P x y * (g x + g y) ^ 2 := fun x ↦
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (mul_nonneg (hπ x).le (hP.nonneg x y)) (sq_nonneg _)
    have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nonneg x).mp hsum_zero
    have hedge : ∀ x y : S, 0 < P x y → g y = -g x := by
      intro x y hPxy
      have hy_zero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        mul_nonneg (mul_nonneg (hπ x).le (hP.nonneg x z)) (sq_nonneg _)).mp
        (hx_zero x (Finset.mem_univ x)) y (Finset.mem_univ y)
      have hpos : 0 < π x * P x y := mul_pos (hπ x) hPxy
      have hsq : (g x + g y) ^ 2 = 0 := (mul_eq_zero.mp hy_zero).resolve_left hpos.ne'
      linarith [sq_eq_zero_iff.mp hsq]
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hg_ne
    rw [Pi.zero_apply] at hx₀
    let : Quiver S := Matrix.toQuiver P
    have hpm : ∀ y : S, g y = g x₀ ∨ g y = -g x₀ := by
      intro y
      obtain ⟨p, hp⟩ := hirr.connected x₀ y
      clear hp
      induction p with
      | nil => exact Or.inl rfl
      | @cons u v q e ih =>
        rcases ih with hu | hu
        · exact Or.inr (by rw [hedge u v e.down, hu])
        · exact Or.inl (by rw [hedge u v e.down, hu, neg_neg])
    have hex_neg : ∃ x₁ : S, g x₁ = -g x₀ := by
      by_contra hno
      push Not at hno
      have hall : ∀ y : S, g y = g x₀ := fun y ↦ (hpm y).resolve_right (hno y)
      have hP1 : P *ᵥ g = g := by
        ext x
        simp only [Matrix.mulVec, dotProduct]
        calc ∑ y, P x y * g y
            = ∑ y, P x y * g x₀ := Finset.sum_congr rfl fun y _ ↦ by rw [hall y]
          _ = (∑ y, P x y) * g x₀ := (Finset.sum_mul ..).symm
          _ = 1 * g x₀ := by rw [hP.row_sum x]
          _ = g x := by rw [one_mul, hall x]
      have hge : (-1 : ℝ) • g = g := hg_eig.symm.trans hP1
      have : g x₀ = 0 := by
        have := congrFun hge x₀
        simp only [Pi.smul_apply, neg_one_smul] at this
        linarith
      exact hx₀ this
    let part : S → Fin 2 := fun y ↦ if g y = g x₀ then 0 else 1
    refine haper 2 part ⟨by omega, ?_, ?_⟩
    · intro b
      fin_cases b
      · exact ⟨x₀, by simp [part]⟩
      · obtain ⟨x₁, hx₁⟩ := hex_neg
        have hne : g x₁ ≠ g x₀ := fun h ↦ hx₀ (by linarith)
        exact ⟨x₁, by simp [part, hne]⟩
    · intro x y hPxy
      have hgy := hedge x y hPxy
      rcases hpm x with hx | hx
      · have hne : g y ≠ g x₀ := fun h ↦ hx₀ (by linarith)
        simp [part, hx, hne]
      · have hy : g y = g x₀ := by rw [hgy, hx, neg_neg]
        have hne : g x ≠ g x₀ := fun h ↦ hx₀ (by linarith)
        simp [part, hy, hne]
  · intro hno_eig p part hper
    have hp2 : p = 2 := period_eq_two_of_isReversible hπ hP hrev hper
    subst hp2
    rcases hper with ⟨_, hsurj, hstep⟩
    let g : S → ℝ := fun x ↦ if part x = 0 then 1 else -1
    have hg_ne : g ≠ 0 := by
      obtain ⟨x₀, hx₀⟩ := hsurj 0
      intro h0
      have := congrFun h0 x₀
      simp [g, hx₀] at this
    have hg_eig : P *ᵥ g = (-1 : ℝ) • g := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, neg_one_smul]
      have hval : part x = 0 ∨ part x = 1 := by
        have hlt := (part x).isLt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
        · left; exact Fin.ext (by omega)
        · right; exact Fin.ext (by omega)
      rcases hval with hpx | hpx
      · calc ∑ y, P x y * g y
            = ∑ y, P x y * (-1) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              by_cases hPxy : 0 < P x y
              · have hy := hstep x y hPxy
                rw [hpx] at hy
                have hy_ne : part y ≠ 0 := by
                  intro h0
                  rw [h0] at hy
                  simp at hy
                simp [g, hy_ne]
              · have h0 : P x y = 0 := le_antisymm (not_lt.mp hPxy) (hP.nonneg x y)
                simp [h0]
          _ = (∑ y, P x y) * (-1) := (Finset.sum_mul ..).symm
          _ = -1 := by rw [hP.row_sum x, one_mul]
          _ = -(g x) := by simp [g, hpx]
      · calc ∑ y, P x y * g y
            = ∑ y, P x y * 1 := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              by_cases hPxy : 0 < P x y
              · have hy := hstep x y hPxy
                rw [hpx] at hy
                have hy0 : part y = 0 := Fin.ext (by simpa using hy)
                simp [g, hy0]
              · have h0 : P x y = 0 := le_antisymm (not_lt.mp hPxy) (hP.nonneg x y)
                simp [h0]
          _ = (∑ y, P x y) * 1 := (Finset.sum_mul ..).symm
          _ = 1 := by rw [hP.row_sum x, one_mul]
          _ = -(g x) := by simp [g, hpx]
    exact hno_eig (Module.End.hasEigenvalue_of_hasEigenvector ⟨by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact hg_eig, hg_ne⟩)

/-- For an irreducible, aperiodic, reversible transition matrix `P`, every eigenvalue on
$L^2_0(\pi)$ has absolute value strictly less than `1`. -/
theorem abs_eigenvalue_lt_one_on_l2Zero {π : S → ℝ} (hπ : ∀ x, 0 < π x) {P : Matrix S S ℝ}
    (hstat : IsStationary π P) (hP : IsTransitionMatrix P) (hrev : IsReversible π P)
    (hirr : P.IsIrreducible) (haper : IsAperiodicMatrix P) {ev : ℝ}
    (hev : Module.End.HasEigenvalue (WeightedL2.matrixOpZero π hπ P hstat) ev) :
    |ev| < 1 := by
  classical
  have hlt1 := eigenvalue_lt_one_on_l2Zero hπ hstat hP hirr hev
  have hge := (eigenvalue_mem_Icc_on_l2Zero hπ hstat hP hev).1
  refine abs_lt.mpr ⟨lt_of_le_of_ne hge fun hneg ↦ ?_, hlt1⟩
  obtain ⟨⟨f, _⟩, hf_eig, hf_ne⟩ := hev.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hf_eig
  have hfull : Module.End.HasEigenvalue (Matrix.toLin' P) (-1) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨?_, fun h0 ↦ hf_ne (Subtype.ext (by ext x; exact congrFun h0 x))⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    ext x
    have := congrFun (congrArg WeightedL2.toFun (congrArg Subtype.val hf_eig)) x
    simpa [hneg] using this
  exact (isAperiodicMatrix_iff_neg_one_not_eigenvalue hπ hstat hP hrev hirr).mp haper hfull

end SpectralProperties

end Papers.arxiv_2305_18268
