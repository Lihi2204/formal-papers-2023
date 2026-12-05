module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Porumbel, "Semidefinite Programming
   by Projective Cutting Planes", arXiv:2311.09365 (v1), https://arxiv.org/abs/2311.09365.
   Original paper copyright (c) 2023 Daniel Porumbel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.ShapeDerivative
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Core Definitions for Semidefinite Programming by Projective Cutting Planes

This module defines the primal, cutting-plane, and dual semidefinite programming objects,
ray-projection step sets, and first-hit cut vectors from Daniel Porumbel, *Semidefinite
Programming by Projective Cutting Planes* (`arXiv:2311.09365v1`), strictly inside
`namespace Papers.arxiv_2311_09365` on canonical Mathlib and `Matrix.frobInner` carriers.

In `\eqref{sdp1a}` and `\eqref{sdp2a}`, the maximization domain subscript is printed as
`y ∈ ℝ^n`, whereas `y = (y_1, …, y_k)` has dimension `k` as stated below `\eqref{sdp1}`
(`\mathcal{A}^⊤ y = ∑_{i=1}^k A_i y_i`) and in Section 2 (`\mathbf{0}_k`); here `y` is
indexed by `k`.

## Main declarations

* `Papers.arxiv_2311_09365.pcpLinearMap`, `Papers.arxiv_2311_09365.pcpSlack`: primal linear
  matrix combination `∑ i, y i • A i` and slack matrix `C - ∑ i, y i • A i`.
* `Papers.arxiv_2311_09365.sdpCutVec`, `Papers.arxiv_2311_09365.sdpCutRhs`: rank-one
  semidefinite cutting-plane coefficient vector and right-hand side induced by `d`.
* `Papers.arxiv_2311_09365.IsLinearCutFeasible`, `Papers.arxiv_2311_09365.IsSdpProgramFeasible`,
  `Papers.arxiv_2311_09365.sdpFeasibleSet`, `Papers.arxiv_2311_09365.IsSdpLpCutFeasible`,
  `Papers.arxiv_2311_09365.sdpLpOuterSet`, `Papers.arxiv_2311_09365.IsDualSdpFeasible`:
  primal, semi-infinite outer LP relaxation, and dual SDP feasibility.
* `Papers.arxiv_2311_09365.sdpRaySet`, `Papers.arxiv_2311_09365.IsMaxSdpStep`,
  `Papers.arxiv_2311_09365.IsUnboundedSdpRay`, `Papers.arxiv_2311_09365.polytopeRayStepSet`,
  `Papers.arxiv_2311_09365.IsFirstHitVec`: ray step sets, maximum step, unbounded rays, and
  first-hit cut vectors.

## Source correspondence

* Section 1, `\eqref{sdp1}` (`\eqref{sdp1a}`–`\eqref{sdp1c}`): `pcpLinearMap`, `pcpSlack`,
  `IsLinearCutFeasible`, `IsSdpProgramFeasible`, `sdpFeasibleSet`.
* Section 1, `\eqref{sdp2}` (`\eqref{sdp2a}`–`\eqref{sdp2d}`) & Section 2: `frobInner_sum_left`,
  `frobInner_sum_right`, `frobInner_vecMulVec_self`, `sdpCutVec`, `sdpCutRhs`,
  `IsSdpLpCutFeasible`, `sdpLpOuterSet`, `IsDualSdpFeasible`, `polytopeRayStepSet`.
* Section 3, `\eqref{eqmaxt}` and first-hit condition: `sdpRaySet`, `IsMaxSdpStep`,
  `IsUnboundedSdpRay`, `IsFirstHitVec`.

## Formalization Notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2311_09365

open Matrix

/-! ### Finite-sum and rank-one Frobenius inner product identities -/

section FrobInner

variable {n : Type*} [Fintype n]

/-- Finite-sum linearity of `Matrix.frobInner` in its first argument. -/
theorem frobInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ)
    (Y : Matrix n n ℝ) :
    frobInner (∑ i ∈ s, f i) Y = ∑ i ∈ s, frobInner (f i) Y := by
  simp [frobInner_def, Finset.sum_mul]

/-- Finite-sum linearity of `Matrix.frobInner` in its second argument. -/
theorem frobInner_sum_right {ι : Type*} (X : Matrix n n ℝ) (s : Finset ι)
    (f : ι → Matrix n n ℝ) :
    frobInner X (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner X (f i) := by
  simp [frobInner_def, transpose_sum, Finset.mul_sum]

/-- Evaluating `Matrix.frobInner` against `vecMulVec d d` yields `d ⬝ᵥ (X *ᵥ d)`. -/
@[simp, grind =]
theorem frobInner_vecMulVec_self (X : Matrix n n ℝ) (d : n → ℝ) :
    frobInner X (vecMulVec d d) = d ⬝ᵥ (X *ᵥ d) :=
  frobInner_vecMulVec_right X d d

end FrobInner

/-! ### Primal SDP pencil, slack, and rank-one cutting planes -/

section PencilAndSlack

variable {k n : Type*}

section FintypeK

variable [Fintype k]

/-- The primal linear matrix combination `∑ i : k, y i • A i` associated with matrices `A` and
a decision vector `y : k → ℝ`. -/
def pcpLinearMap (A : k → Matrix n n ℝ) (y : k → ℝ) : Matrix n n ℝ :=
  ∑ i : k, y i • A i

theorem pcpLinearMap_def (A : k → Matrix n n ℝ) (y : k → ℝ) :
    pcpLinearMap A y = ∑ i : k, y i • A i :=
  rfl

@[simp, grind =]
theorem pcpLinearMap_apply (A : k → Matrix n n ℝ) (y : k → ℝ) (r s : n) :
    pcpLinearMap A y r s = ∑ i : k, y i * A i r s := by
  simp [pcpLinearMap, Matrix.sum_apply]

@[simp]
theorem pcpLinearMap_zero (A : k → Matrix n n ℝ) : pcpLinearMap A 0 = 0 := by
  simp [pcpLinearMap]

/-- Additivity of `pcpLinearMap` in the vector argument. -/
theorem pcpLinearMap_add (A : k → Matrix n n ℝ) (y₁ y₂ : k → ℝ) :
    pcpLinearMap A (y₁ + y₂) = pcpLinearMap A y₁ + pcpLinearMap A y₂ := by
  simp [pcpLinearMap, add_smul, Finset.sum_add_distrib]

/-- Compatibility of `pcpLinearMap` with vector subtraction. -/
theorem pcpLinearMap_sub (A : k → Matrix n n ℝ) (y₁ y₂ : k → ℝ) :
    pcpLinearMap A (y₁ - y₂) = pcpLinearMap A y₁ - pcpLinearMap A y₂ := by
  simp [pcpLinearMap, sub_smul, Finset.sum_sub_distrib]

/-- Compatibility of `pcpLinearMap` with vector negation. -/
theorem pcpLinearMap_neg (A : k → Matrix n n ℝ) (y : k → ℝ) :
    pcpLinearMap A (-y) = -pcpLinearMap A y := by
  simp [pcpLinearMap, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `pcpLinearMap` in the vector argument. -/
theorem pcpLinearMap_smul (A : k → Matrix n n ℝ) (c : ℝ) (y : k → ℝ) :
    pcpLinearMap A (c • y) = c • pcpLinearMap A y := by
  simp [pcpLinearMap, mul_smul, Finset.smul_sum]

/-- If every matrix `A i` is symmetric, then `pcpLinearMap A y` is symmetric. -/
theorem isSymm_pcpLinearMap {A : k → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm) (y : k → ℝ) :
    (pcpLinearMap A y).IsSymm := by
  rw [IsSymm, pcpLinearMap_def, transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hA i).smul (y i)

/-- If every matrix `A i` is Hermitian, then `pcpLinearMap A y` is Hermitian. -/
theorem isHermitian_pcpLinearMap {A : k → Matrix n n ℝ} (hA : ∀ i, (A i).IsHermitian)
    (y : k → ℝ) : (pcpLinearMap A y).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact isSymm_pcpLinearMap (fun i ↦ (hA i).isSymm) y

/-- Expansion of `Matrix.frobInner` with `pcpLinearMap A y` in the first argument. -/
theorem frobInner_pcpLinearMap_left [Fintype n] (A : k → Matrix n n ℝ) (y : k → ℝ)
    (Z : Matrix n n ℝ) :
    frobInner (pcpLinearMap A y) Z = ∑ i : k, y i * frobInner (A i) Z := by
  simp [pcpLinearMap, frobInner_sum_left]

/-- Expansion of `Matrix.frobInner` with `pcpLinearMap A y` in the second argument. -/
theorem frobInner_pcpLinearMap_right [Fintype n] (Z : Matrix n n ℝ) (A : k → Matrix n n ℝ)
    (y : k → ℝ) :
    frobInner Z (pcpLinearMap A y) = ∑ i : k, y i * frobInner Z (A i) := by
  simp [pcpLinearMap, frobInner_sum_right]

/-- The primal semidefinite programming slack matrix `C - pcpLinearMap A y`. -/
def pcpSlack (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (y : k → ℝ) : Matrix n n ℝ :=
  C - pcpLinearMap A y

theorem pcpSlack_def (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (y : k → ℝ) :
    pcpSlack A C y = C - pcpLinearMap A y :=
  rfl

@[simp, grind =]
theorem pcpSlack_apply (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (y : k → ℝ) (r s : n) :
    pcpSlack A C y r s = C r s - ∑ i : k, y i * A i r s := by
  simp [pcpSlack]

@[simp]
theorem pcpSlack_zero (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) : pcpSlack A C 0 = C := by
  simp [pcpSlack]

/-- Affine decomposition of `pcpSlack` along a ray `y + t • d`. -/
theorem pcpSlack_ray (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (y d : k → ℝ) (t : ℝ) :
    pcpSlack A C (y + t • d) = pcpSlack A C y + t • (-pcpLinearMap A d) := by
  rw [pcpSlack_def, pcpSlack_def, pcpLinearMap_add, pcpLinearMap_smul, smul_neg, sub_eq_add_neg,
    sub_eq_add_neg, neg_add, add_assoc]

/-- Difference of two primal slack matrices expressed via `pcpLinearMap`. -/
theorem pcpSlack_sub_pcpSlack (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (u v : k → ℝ) :
    pcpSlack A C u - pcpSlack A C v = pcpLinearMap A (v - u) := by
  rw [pcpSlack_def, pcpSlack_def, pcpLinearMap_sub]
  abel

/-- Preservation of affine combinations by `pcpSlack` whenever `a + b = 1`. -/
theorem pcpSlack_affine_combo (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (u v : k → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    pcpSlack A C (a • u + b • v) = a • pcpSlack A C u + b • pcpSlack A C v := by
  rw [pcpSlack_def, pcpSlack_def, pcpSlack_def, pcpLinearMap_add, pcpLinearMap_smul,
    pcpLinearMap_smul, smul_sub, smul_sub]
  calc
    C - (a • pcpLinearMap A u + b • pcpLinearMap A v)
        = (a + b) • C - (a • pcpLinearMap A u + b • pcpLinearMap A v) := by
          rw [hab, one_smul]
    _ = a • C - a • pcpLinearMap A u + (b • C - b • pcpLinearMap A v) := by
          rw [add_smul]; abel

/-- If every `A i` and `C` are symmetric, then `pcpSlack A C y` is symmetric. -/
theorem isSymm_pcpSlack {A : k → Matrix n n ℝ} {C : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (y : k → ℝ) :
    (pcpSlack A C y).IsSymm :=
  hC.sub (isSymm_pcpLinearMap hA y)

/-- If every `A i` and `C` are Hermitian, then `pcpSlack A C y` is Hermitian. -/
theorem isHermitian_pcpSlack {A : k → Matrix n n ℝ} {C : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsHermitian) (hC : C.IsHermitian) (y : k → ℝ) :
    (pcpSlack A C y).IsHermitian :=
  hC.sub (isHermitian_pcpLinearMap hA y)

/-- Expansion of `Matrix.frobInner` with `pcpSlack A C y` in the first argument. -/
theorem frobInner_pcpSlack_left [Fintype n] (A : k → Matrix n n ℝ) (C : Matrix n n ℝ)
    (y : k → ℝ) (Z : Matrix n n ℝ) :
    frobInner (pcpSlack A C y) Z = frobInner C Z - ∑ i : k, y i * frobInner (A i) Z := by
  rw [pcpSlack_def, frobInner_sub_left, frobInner_pcpLinearMap_left]

end FintypeK

section Cuts

variable [Fintype n]

/-- Coefficient vector `i ↦ frobInner (A i) (vecMulVec d d)` of the linear cutting plane induced
by a test vector `d : n → ℝ`. -/
def sdpCutVec (A : k → Matrix n n ℝ) (d : n → ℝ) : k → ℝ :=
  fun i ↦ frobInner (A i) (vecMulVec d d)

theorem sdpCutVec_def (A : k → Matrix n n ℝ) (d : n → ℝ) :
    sdpCutVec A d = fun i ↦ frobInner (A i) (vecMulVec d d) := rfl

@[simp, grind =]
theorem sdpCutVec_apply (A : k → Matrix n n ℝ) (d : n → ℝ) (i : k) :
    sdpCutVec A d i = frobInner (A i) (vecMulVec d d) := rfl

/-- Right-hand side scalar `frobInner C (vecMulVec d d)` of the linear cutting plane induced by a
test vector `d : n → ℝ`. -/
def sdpCutRhs (C : Matrix n n ℝ) (d : n → ℝ) : ℝ := frobInner C (vecMulVec d d)

theorem sdpCutRhs_def (C : Matrix n n ℝ) (d : n → ℝ) :
    sdpCutRhs C d = frobInner C (vecMulVec d d) := rfl

/-- Pairing `sdpCutVec A d` with `y` equals `frobInner (pcpLinearMap A y) (vecMulVec d d)`. -/
theorem sdpCutVec_dotProduct_eq [Fintype k] (A : k → Matrix n n ℝ) (d : n → ℝ) (y : k → ℝ) :
    sdpCutVec A d ⬝ᵥ y = frobInner (pcpLinearMap A y) (vecMulVec d d) := by
  rw [frobInner_pcpLinearMap_left]
  simp only [dotProduct, sdpCutVec_def, mul_comm]

@[simp, grind =]
theorem sdpCutVec_dotProduct_le_sdpCutRhs_iff [Fintype k] (A : k → Matrix n n ℝ)
    (C : Matrix n n ℝ) (d : n → ℝ) (y : k → ℝ) :
    sdpCutVec A d ⬝ᵥ y ≤ sdpCutRhs C d ↔
      0 ≤ frobInner (pcpSlack A C y) (vecMulVec d d) := by
  rw [sdpCutVec_dotProduct_eq, sdpCutRhs_def, pcpSlack_def, frobInner_sub_left, sub_nonneg]

/-- `sdpCutVec A d ⬝ᵥ y = sdpCutRhs C d` iff `frobInner (pcpSlack A C y) (vecMulVec d d) = 0`. -/
theorem sdpCutVec_dotProduct_eq_sdpCutRhs_iff [Fintype k] (A : k → Matrix n n ℝ)
    (C : Matrix n n ℝ) (d : n → ℝ) (y : k → ℝ) :
    sdpCutVec A d ⬝ᵥ y = sdpCutRhs C d ↔
      frobInner (pcpSlack A C y) (vecMulVec d d) = 0 := by
  rw [sdpCutVec_dotProduct_eq, sdpCutRhs_def, pcpSlack_def, frobInner_sub_left, sub_eq_zero,
    eq_comm]

end Cuts

end PencilAndSlack

/-! ### Primal, cutting-plane outer relaxation, and dual feasibility -/

section Feasibility

variable {k n : Type*}

section LinearAndPrimal

variable [Fintype k]

/-- Feasibility of `y : k → ℝ` with respect to a family `L` of linear inequality constraints
`(a, c_a)` encoding `a ⬝ᵥ y ≤ c_a`. -/
def IsLinearCutFeasible (L : Set ((k → ℝ) × ℝ)) (y : k → ℝ) : Prop := ∀ p ∈ L, p.1 ⬝ᵥ y ≤ p.2

theorem isLinearCutFeasible_def (L : Set ((k → ℝ) × ℝ)) (y : k → ℝ) :
    IsLinearCutFeasible L y = (∀ p ∈ L, p.1 ⬝ᵥ y ≤ p.2) := rfl

@[simp, grind =]
theorem isLinearCutFeasible_iff {L : Set ((k → ℝ) × ℝ)} {y : k → ℝ} :
    IsLinearCutFeasible L y ↔ ∀ p ∈ L, p.1 ⬝ᵥ y ≤ p.2 := Iff.rfl

/-- Every vector is feasible for the empty set of linear constraints. -/
theorem isLinearCutFeasible_empty (y : k → ℝ) : IsLinearCutFeasible ∅ y := fun _ hp ↦ False.elim hp

/-- Feasibility for `insert p L` splits into `p` and `IsLinearCutFeasible L`. -/
theorem isLinearCutFeasible_insert_iff {p : (k → ℝ) × ℝ} {L : Set ((k → ℝ) × ℝ)} {y : k → ℝ} :
    IsLinearCutFeasible (insert p L) y ↔ p.1 ⬝ᵥ y ≤ p.2 ∧ IsLinearCutFeasible L y :=
  Set.forall_mem_insert

/-- Antitonicity of `IsLinearCutFeasible` in the constraint set `L`. -/
theorem isLinearCutFeasible_anti {L₁ L₂ : Set ((k → ℝ) × ℝ)} (h : L₁ ⊆ L₂) {y : k → ℝ}
    (hy : IsLinearCutFeasible L₂ y) : IsLinearCutFeasible L₁ y :=
  fun p hp ↦ hy p (h hp)

/-- The set of points satisfying any collection `L` of linear cuts is convex. -/
theorem convex_isLinearCutFeasible (L : Set ((k → ℝ) × ℝ)) :
    Convex ℝ {y : k → ℝ | IsLinearCutFeasible L y} := by
  intro u hu v hv a b ha hb hab p hp
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc
    a * (p.1 ⬝ᵥ u) + b * (p.1 ⬝ᵥ v)
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hu p hp) ha)
            (mul_le_mul_of_nonneg_left (hv p hp) hb)
    _ = (a + b) * p.2 := by ring
    _ = p.2 := by rw [hab, one_mul]

/-- Primal feasibility of `y : k → ℝ` for `(SDP)`: positive semidefiniteness of the slack matrix
`pcpSlack A C y` together with the linear constraints `L`. -/
def IsSdpProgramFeasible (A : k → Matrix n n ℝ) (C : Matrix n n ℝ)
    (L : Set ((k → ℝ) × ℝ)) (y : k → ℝ) : Prop :=
  (pcpSlack A C y).PosSemidef ∧ IsLinearCutFeasible L y

theorem isSdpProgramFeasible_def (A : k → Matrix n n ℝ) (C : Matrix n n ℝ)
    (L : Set ((k → ℝ) × ℝ)) (y : k → ℝ) :
    IsSdpProgramFeasible A C L y = ((pcpSlack A C y).PosSemidef ∧ IsLinearCutFeasible L y) := rfl

@[simp, grind =]
theorem isSdpProgramFeasible_iff {A : k → Matrix n n ℝ} {C : Matrix n n ℝ}
    {L : Set ((k → ℝ) × ℝ)} {y : k → ℝ} :
    IsSdpProgramFeasible A C L y ↔ (pcpSlack A C y).PosSemidef ∧ IsLinearCutFeasible L y := Iff.rfl

/-- The primal feasible region `{y | IsSdpProgramFeasible A C L y}` of `(SDP)`. -/
def sdpFeasibleSet (A : k → Matrix n n ℝ) (C : Matrix n n ℝ)
    (L : Set ((k → ℝ) × ℝ)) : Set (k → ℝ) := {y | IsSdpProgramFeasible A C L y}

theorem sdpFeasibleSet_def (A : k → Matrix n n ℝ) (C : Matrix n n ℝ)
    (L : Set ((k → ℝ) × ℝ)) :
    sdpFeasibleSet A C L = {y | IsSdpProgramFeasible A C L y} := rfl

@[simp, grind =]
theorem mem_sdpFeasibleSet_iff {A : k → Matrix n n ℝ} {C : Matrix n n ℝ}
    {L : Set ((k → ℝ) × ℝ)} {y : k → ℝ} :
    y ∈ sdpFeasibleSet A C L ↔ IsSdpProgramFeasible A C L y := Iff.rfl

/-- Convexity of the primal semidefinite programming feasible set. -/
theorem convex_sdpFeasibleSet (A : k → Matrix n n ℝ) (C : Matrix n n ℝ)
    (L : Set ((k → ℝ) × ℝ)) : Convex ℝ (sdpFeasibleSet A C L) := by
  intro u hu v hv a b ha hb hab
  refine ⟨?_, convex_isLinearCutFeasible L hu.2 hv.2 ha hb hab⟩
  rw [pcpSlack_affine_combo A C u v hab]
  exact (hu.1.smul ha).add (hv.1.smul hb)

end LinearAndPrimal

section SdpLp

variable [Fintype k] [Fintype n]

/-- Feasibility of `y : k → ℝ` for the cutting-plane relaxation `(SDP-LP)` defined by linear
constraints `L` and rank-one semidefinite cuts indexed by `Dset ⊆ (n → ℝ)`. -/
def IsSdpLpCutFeasible (A : k → Matrix n n ℝ) (C : Matrix n n ℝ)
    (L : Set ((k → ℝ) × ℝ)) (Dset : Set (n → ℝ)) (y : k → ℝ) : Prop :=
  IsLinearCutFeasible L y ∧ ∀ d ∈ Dset, 0 ≤ frobInner (pcpSlack A C y) (vecMulVec d d)

theorem isSdpLpCutFeasible_def (A : k → Matrix n n ℝ) (C : Matrix n n ℝ)
    (L : Set ((k → ℝ) × ℝ)) (Dset : Set (n → ℝ)) (y : k → ℝ) :
    IsSdpLpCutFeasible A C L Dset y =
      (IsLinearCutFeasible L y ∧ ∀ d ∈ Dset, 0 ≤ frobInner (pcpSlack A C y) (vecMulVec d d)) := rfl

@[simp, grind =]
theorem isSdpLpCutFeasible_iff {A : k → Matrix n n ℝ} {C : Matrix n n ℝ}
    {L : Set ((k → ℝ) × ℝ)} {Dset : Set (n → ℝ)} {y : k → ℝ} :
    IsSdpLpCutFeasible A C L Dset y ↔
      IsLinearCutFeasible L y ∧ ∀ d ∈ Dset, 0 ≤ frobInner (pcpSlack A C y) (vecMulVec d d) :=
  Iff.rfl

/-- Outer cutting-plane approximation set `{y | IsSdpLpCutFeasible A C L Dset y}` associated with a
subset `Dset` of cut vectors. -/
def sdpLpOuterSet (A : k → Matrix n n ℝ) (C : Matrix n n ℝ)
    (L : Set ((k → ℝ) × ℝ)) (Dset : Set (n → ℝ)) : Set (k → ℝ) :=
  {y | IsSdpLpCutFeasible A C L Dset y}

theorem sdpLpOuterSet_def (A : k → Matrix n n ℝ) (C : Matrix n n ℝ)
    (L : Set ((k → ℝ) × ℝ)) (Dset : Set (n → ℝ)) :
    sdpLpOuterSet A C L Dset = {y | IsSdpLpCutFeasible A C L Dset y} := rfl

@[simp, grind =]
theorem mem_sdpLpOuterSet_iff {A : k → Matrix n n ℝ} {C : Matrix n n ℝ}
    {L : Set ((k → ℝ) × ℝ)} {Dset : Set (n → ℝ)} {y : k → ℝ} :
    y ∈ sdpLpOuterSet A C L Dset ↔ IsSdpLpCutFeasible A C L Dset y := Iff.rfl

/-- With an empty set of rank-one semidefinite cuts, `IsSdpLpCutFeasible` reduces to
`IsLinearCutFeasible`. -/
theorem isSdpLpCutFeasible_empty_right_iff {A : k → Matrix n n ℝ} {C : Matrix n n ℝ}
    {L : Set ((k → ℝ) × ℝ)} {y : k → ℝ} :
    IsSdpLpCutFeasible A C L ∅ y ↔ IsLinearCutFeasible L y := by
  simp

/-- Adding a cut vector `d` to `Dset` adjoins the corresponding rank-one slack inequality. -/
theorem isSdpLpCutFeasible_insert_iff {A : k → Matrix n n ℝ} {C : Matrix n n ℝ}
    {L : Set ((k → ℝ) × ℝ)} {d : n → ℝ} {Dset : Set (n → ℝ)} {y : k → ℝ} :
    IsSdpLpCutFeasible A C L (insert d Dset) y ↔
      0 ≤ frobInner (pcpSlack A C y) (vecMulVec d d) ∧ IsSdpLpCutFeasible A C L Dset y := by
  rw [isSdpLpCutFeasible_def, isSdpLpCutFeasible_def, Set.forall_mem_insert]
  tauto

/-- Every primal feasible solution belongs to every outer cutting-plane approximation. -/
theorem sdpFeasibleSet_subset_sdpLpOuterSet (A : k → Matrix n n ℝ)
    (C : Matrix n n ℝ) (L : Set ((k → ℝ) × ℝ)) (Dset : Set (n → ℝ)) :
    sdpFeasibleSet A C L ⊆ sdpLpOuterSet A C L Dset := by
  intro y hy
  refine ⟨hy.2, fun d _ ↦ ?_⟩
  rw [frobInner_vecMulVec_self]
  simpa using hy.1.dotProduct_mulVec_nonneg d

/-- Enlarging the set of rank-one cuts shrinks the outer approximation set. -/
theorem sdpLpOuterSet_anti (A : k → Matrix n n ℝ) (C : Matrix n n ℝ)
    (L : Set ((k → ℝ) × ℝ)) {D₁ D₂ : Set (n → ℝ)} (hD : D₁ ⊆ D₂) :
    sdpLpOuterSet A C L D₂ ⊆ sdpLpOuterSet A C L D₁ :=
  fun _ hy ↦ ⟨hy.1, fun d hd ↦ hy.2 d (hD hd)⟩

end SdpLp

section Dual

variable [Fintype n]

/-- Dual feasibility of `Z : Matrix n n ℝ` for the semidefinite program with constraint matrices `A`
and objective vector `b`: `Z` is positive semidefinite and `frobInner (A i) Z = b i` for all `i`. -/
def IsDualSdpFeasible (A : k → Matrix n n ℝ) (b : k → ℝ) (Z : Matrix n n ℝ) : Prop :=
  Z.PosSemidef ∧ ∀ i : k, frobInner (A i) Z = b i

theorem isDualSdpFeasible_def (A : k → Matrix n n ℝ) (b : k → ℝ) (Z : Matrix n n ℝ) :
    IsDualSdpFeasible A b Z = (Z.PosSemidef ∧ ∀ i : k, frobInner (A i) Z = b i) := rfl

@[simp, grind =]
theorem isDualSdpFeasible_iff {A : k → Matrix n n ℝ} {b : k → ℝ} {Z : Matrix n n ℝ} :
    IsDualSdpFeasible A b Z ↔ Z.PosSemidef ∧ ∀ i : k, frobInner (A i) Z = b i := Iff.rfl

end Dual

end Feasibility

/-! ### SDP ray projection and first-hit cuts -/

section RayProjection

variable {k n : Type*}

/-- The set `{t : ℝ | (X + t • D).PosSemidef}` of step lengths keeping `X + t • D` in the positive
semidefinite cone. -/
def sdpRaySet (X D : Matrix n n ℝ) : Set ℝ := {t : ℝ | (X + t • D).PosSemidef}

theorem sdpRaySet_def (X D : Matrix n n ℝ) :
    sdpRaySet X D = {t : ℝ | (X + t • D).PosSemidef} := rfl

@[simp, grind =]
theorem mem_sdpRaySet_iff {X D : Matrix n n ℝ} {t : ℝ} :
    t ∈ sdpRaySet X D ↔ (X + t • D).PosSemidef := Iff.rfl

/-- Zero belongs to `sdpRaySet X D` if and only if `X` is positive semidefinite. -/
theorem zero_mem_sdpRaySet_iff {X D : Matrix n n ℝ} :
    (0 : ℝ) ∈ sdpRaySet X D ↔ X.PosSemidef := by simp

/-- The step-length set `sdpRaySet X D` is a convex subset of `ℝ`. -/
theorem convex_sdpRaySet (X D : Matrix n n ℝ) : Convex ℝ (sdpRaySet X D) := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  rw [mem_sdpRaySet_iff] at ht₁ ht₂ ⊢
  have hlin : X + (a • t₁ + b • t₂) • D = a • (X + t₁ • D) + b • (X + t₂ • D) := by
    calc
      X + (a • t₁ + b • t₂) • D
          = (a + b) • X + (a • (t₁ • D) + b • (t₂ • D)) := by
            rw [hab, one_smul, add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul]
      _ = a • (X + t₁ • D) + b • (X + t₂ • D) := by
            rw [add_smul, smul_add, smul_add]; abel
  rw [hlin]
  exact (ht₁.smul ha).add (ht₂.smul hb)

/-- `tStar` is the maximum positive semidefinite step from `X` along `D` if it is the greatest
element of `sdpRaySet X D`. -/
def IsMaxSdpStep (X D : Matrix n n ℝ) (tStar : ℝ) : Prop := IsGreatest (sdpRaySet X D) tStar

theorem isMaxSdpStep_def (X D : Matrix n n ℝ) (tStar : ℝ) :
    IsMaxSdpStep X D tStar = IsGreatest (sdpRaySet X D) tStar := rfl

@[simp, grind =]
theorem isMaxSdpStep_iff {X D : Matrix n n ℝ} {tStar : ℝ} :
    IsMaxSdpStep X D tStar ↔
      (X + tStar • D).PosSemidef ∧ ∀ t : ℝ, (X + t • D).PosSemidef → t ≤ tStar := Iff.rfl

/-- At a maximum positive semidefinite step `tStar`, `X + tStar • D` is positive semidefinite. -/
theorem IsMaxSdpStep.posSemidef {X D : Matrix n n ℝ} {tStar : ℝ}
    (h : IsMaxSdpStep X D tStar) : (X + tStar • D).PosSemidef := h.1

/-- Any `t` keeping `X + t • D` positive semidefinite is bounded above by a maximum step `tStar`. -/
theorem IsMaxSdpStep.le_of_posSemidef {X D : Matrix n n ℝ} {tStar t : ℝ}
    (h : IsMaxSdpStep X D tStar) (ht : (X + t • D).PosSemidef) : t ≤ tStar := h.2 ht

/-- Advancing strictly beyond a maximum step `tStar` leaves the positive semidefinite cone. -/
theorem IsMaxSdpStep.not_posSemidef_of_gt {X D : Matrix n n ℝ} {tStar t : ℝ}
    (h : IsMaxSdpStep X D tStar) (ht : tStar < t) : ¬ (X + t • D).PosSemidef :=
  fun hpsd ↦ not_le_of_gt ht (h.le_of_posSemidef hpsd)

/-- When the base matrix `X` is positive semidefinite, any maximum step `tStar` is nonnegative. -/
theorem IsMaxSdpStep.nonneg {X D : Matrix n n ℝ} {tStar : ℝ}
    (h : IsMaxSdpStep X D tStar) (hX : X.PosSemidef) : 0 ≤ tStar :=
  h.le_of_posSemidef (by simpa using hX)

/-- Uniqueness of the maximum positive semidefinite step length. -/
theorem IsMaxSdpStep.unique {X D : Matrix n n ℝ} {t₁ t₂ : ℝ}
    (h₁ : IsMaxSdpStep X D t₁) (h₂ : IsMaxSdpStep X D t₂) : t₁ = t₂ :=
  IsGreatest.unique h₁ h₂

/-- The ray `t ↦ X + t • D` is unbounded in the positive semidefinite cone if `X + t • D` remains
positive semidefinite for all `t ≥ 0`. -/
def IsUnboundedSdpRay (X D : Matrix n n ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → (X + t • D).PosSemidef

theorem isUnboundedSdpRay_def (X D : Matrix n n ℝ) :
    IsUnboundedSdpRay X D = (∀ t : ℝ, 0 ≤ t → (X + t • D).PosSemidef) := rfl

@[simp, grind =]
theorem isUnboundedSdpRay_iff {X D : Matrix n n ℝ} :
    IsUnboundedSdpRay X D ↔ ∀ t : ℝ, 0 ≤ t → (X + t • D).PosSemidef := Iff.rfl

/-- An unbounded positive semidefinite ray has a step-length set that is not bounded above. -/
theorem IsUnboundedSdpRay.not_bddAbove_sdpRaySet {X D : Matrix n n ℝ}
    (h : IsUnboundedSdpRay X D) : ¬ BddAbove (sdpRaySet X D) := by
  rintro ⟨B, hB⟩
  have hmem : max B 0 + 1 ∈ sdpRaySet X D := h (max B 0 + 1) (by positivity)
  have hle : max B 0 + 1 ≤ B := hB hmem
  linarith [le_max_left B 0]

/-- An unbounded positive semidefinite ray admits no finite maximum step `tStar`. -/
theorem IsUnboundedSdpRay.not_isMaxSdpStep {X D : Matrix n n ℝ}
    (h : IsUnboundedSdpRay X D) (tStar : ℝ) : ¬ IsMaxSdpStep X D tStar :=
  fun hm ↦ h.not_bddAbove_sdpRaySet hm.bddAbove

/-- Nonnegative forward step lengths `t ≥ 0` keeping `y + t • d` inside a subset `P ⊆ (k → ℝ)`. -/
def polytopeRayStepSet (P : Set (k → ℝ)) (y d : k → ℝ) : Set ℝ := {t : ℝ | 0 ≤ t ∧ y + t • d ∈ P}

theorem polytopeRayStepSet_def (P : Set (k → ℝ)) (y d : k → ℝ) :
    polytopeRayStepSet P y d = {t : ℝ | 0 ≤ t ∧ y + t • d ∈ P} := rfl

@[simp, grind =]
theorem mem_polytopeRayStepSet_iff {P : Set (k → ℝ)} {y d : k → ℝ} {t : ℝ} :
    t ∈ polytopeRayStepSet P y d ↔ 0 ≤ t ∧ y + t • d ∈ P := Iff.rfl

/-- Reduction of ray membership in `sdpFeasibleSet A C L` to `sdpRaySet` and
`IsLinearCutFeasible`. -/
theorem mem_polytopeRayStepSet_sdpFeasibleSet_iff [Fintype k] {A : k → Matrix n n ℝ}
    {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)} {y d : k → ℝ} {t : ℝ} :
    t ∈ polytopeRayStepSet (sdpFeasibleSet A C L) y d ↔
      0 ≤ t ∧ t ∈ sdpRaySet (pcpSlack A C y) (-pcpLinearMap A d) ∧
        IsLinearCutFeasible L (y + t • d) := by
  simp only [mem_polytopeRayStepSet_iff, mem_sdpFeasibleSet_iff, isSdpProgramFeasible_def,
    mem_sdpRaySet_iff, pcpSlack_ray]

section FirstHit

variable [Fintype n]

/-- A vector `v : n → ℝ` is a first-hit cut vector at step `tStar` for `(X, D)` if `X + tStar • D`
annihilates `vecMulVec v v` under `frobInner` while `frobInner D (vecMulVec v v) < 0`. -/
def IsFirstHitVec (X D : Matrix n n ℝ) (tStar : ℝ) (v : n → ℝ) : Prop :=
  frobInner (X + tStar • D) (vecMulVec v v) = 0 ∧ frobInner D (vecMulVec v v) < 0

theorem isFirstHitVec_def (X D : Matrix n n ℝ) (tStar : ℝ) (v : n → ℝ) :
    IsFirstHitVec X D tStar v =
      (frobInner (X + tStar • D) (vecMulVec v v) = 0 ∧ frobInner D (vecMulVec v v) < 0) :=
  rfl

@[simp, grind =]
theorem isFirstHitVec_iff {X D : Matrix n n ℝ} {tStar : ℝ} {v : n → ℝ} :
    IsFirstHitVec X D tStar v ↔
      frobInner (X + tStar • D) (vecMulVec v v) = 0 ∧ frobInner D (vecMulVec v v) < 0 :=
  Iff.rfl

/-- Every first-hit vector `v` is nonzero. -/
theorem IsFirstHitVec.ne_zero {X D : Matrix n n ℝ} {tStar : ℝ} {v : n → ℝ}
    (hv : IsFirstHitVec X D tStar v) : v ≠ 0 := by
  rintro rfl
  have hlt := hv.2
  simp at hlt

/-- Advancing by any `ε > 0` past `tStar` makes `frobInner (X + (tStar + ε) • D) (vecMulVec v v)`
strictly negative. -/
theorem IsFirstHitVec.frobInner_add_pos_lt_zero {X D : Matrix n n ℝ} {tStar : ℝ} {v : n → ℝ}
    (hv : IsFirstHitVec X D tStar v) {ε : ℝ} (hε : 0 < ε) :
    frobInner (X + (tStar + ε) • D) (vecMulVec v v) < 0 := by
  have hexp : X + (tStar + ε) • D = (X + tStar • D) + ε • D := by
    rw [add_smul, add_assoc]
  rw [hexp, frobInner_add_left, frobInner_smul_left, hv.1, zero_add]
  exact mul_neg_of_pos_of_neg hε hv.2

/-- For every `t > tStar`, a first-hit vector `v` witnesses
`frobInner (X + t • D) (vecMulVec v v) < 0`. -/
theorem IsFirstHitVec.frobInner_gt_lt_zero {X D : Matrix n n ℝ} {tStar : ℝ} {v : n → ℝ}
    (hv : IsFirstHitVec X D tStar v) {t : ℝ} (ht : tStar < t) :
    frobInner (X + t • D) (vecMulVec v v) < 0 := by
  have heq : t = tStar + (t - tStar) := by ring
  rw [heq]
  exact hv.frobInner_add_pos_lt_zero (sub_pos.mpr ht)

/-- A first-hit vector `v` certifies that `X + t • D` is not positive semidefinite for any
`t > tStar`. -/
theorem IsFirstHitVec.not_posSemidef_of_gt {X D : Matrix n n ℝ} {tStar : ℝ} {v : n → ℝ}
    (hv : IsFirstHitVec X D tStar v) {t : ℝ} (ht : tStar < t) :
    ¬ (X + t • D).PosSemidef := by
  intro hpsd
  have hlt := hv.frobInner_gt_lt_zero ht
  rw [frobInner_vecMulVec_self] at hlt
  have hnn : 0 ≤ v ⬝ᵥ ((X + t • D) *ᵥ v) := by simpa using hpsd.dotProduct_mulVec_nonneg v
  linarith

/-- Any positive semidefinite pierce point `X + tStar • D` admitting a first-hit vector `v` achieves
the maximum positive semidefinite step `tStar`. -/
theorem IsFirstHitVec.isMaxSdpStep {X D : Matrix n n ℝ} {tStar : ℝ} {v : n → ℝ}
    (hv : IsFirstHitVec X D tStar v) (hpsd : (X + tStar • D).PosSemidef) :
    IsMaxSdpStep X D tStar := by
  refine ⟨hpsd, fun t ht ↦ ?_⟩
  by_contra! hgt
  exact hv.not_posSemidef_of_gt hgt ht

end FirstHit

end RayProjection

end Papers.arxiv_2311_09365
