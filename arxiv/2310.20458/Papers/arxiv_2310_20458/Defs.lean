module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Coates, Alexander M. Kasprzyk, Sara
   Veneziale, "Machine learning detects terminal singularities", arXiv:2310.20458 (v1),
   https://arxiv.org/abs/2310.20458. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weight Matrices, Admissibility Conditions, and Fan Polytopes

Core definitions and basic APIs for Picard-rank-two toric Fano varieties encoded by `2 × N`
integer weight matrices `W`, including conditions (0)–(4), `SL_2(ℤ)` invariance, standard form,
integral kernel bases `M`, the fan polytope `P = conv{e₁, ..., e_N}`, the omitted-vertex
simplices `Δ_i = conv{e_j | j ≠ i}`, and the mostly-empty lattice-point predicate.

## Main declarations

- `weightA`, `weightB`, `sumA`, `sumB`, `minor2`, `detColSum`, `sPos`, `sNeg`, `fanoIndex`:
  weight-matrix accessors, column-sum determinants, side partition `s_+` / `s_-`, and Fano index.
- `unstableSubspacePos`, `unstableSubspaceNeg`, `finrank_unstableSubspacePos`,
  `finrank_unstableSubspaceNeg`: the complex unstable linear subspaces `S_+`, `S_-` in `ℂ^N` and
  their dimensions.
- `HasStrictlyConvexColumns`, `HasNonzeroColumns`, `IsSimplicialWeight`, `HasPicardRankTwo`,
  `IsStandardWeight`, `IsWellFormedWeight`, `IsAdmissibleWeight`, `IsInStandardForm`:
  admissibility conditions (0)–(4) and standard form.
- `minor2_sl2_mul`, `detColSum_sl2_mul`, `sPos_sl2_mul`, `sNeg_sl2_mul`, `fanoIndex_sl2_mul`,
  `isAdmissibleWeight_sl2_mul_iff`: `SL_2(ℤ)` invariance of weight-matrix invariants.
- `IsKernelBasis`: predicate characterizing an `N × (N - 2)` integer matrix whose columns form a
  `ℤ`-basis of `ker W`.
- `intCastMap`, `rayVec`, `fanPolytope`, `deletedSimplex`, `IsMostlyEmpty`,
  `IsMostlyEmptyPolytope`, `IsMostlyEmptySimplex`: canonical lattice embedding, polytope `P`,
  simplices `Δ_i`, and mostly-empty predicates.

## Source correspondence

Formalizes definitions from `main.tex`
(`arXiv:2310.20458v1`):
- Section 2.
- Section 3 (`\label{sec:data_generation}`, `\label{item:zeros}`–`\label{item:well-formed}`).
- Section 5 (`\label{sec:algorithm}`, Definition of `Δ_i` and mostly empty, lines 284–286).
- Appendix A (`\label{sec:mathematical_background_supp}`,
  `\label{item:convex}`–`\label{item:rays_supp}`).

## Formalization Notes

None in the definitions formalized here; see `README.md#formalization-notes` for discrepancies
in Proposition 3, Algorithm 1, and Theorem 4 (citing Theorem 5.2 of
`[CoatesKasprzykVeneziale2022]`) formalized in subsequent modules.
-/

public section

namespace Papers.arxiv_2310_20458

open Matrix

/-! ### 1. Basic weight-matrix accessors and signed side partition -/

section WeightBasics

variable {N : ℕ}

/-- The first-row entry `a_j` of a `2 × N` weight matrix `W`. -/
def weightA (W : Matrix (Fin 2) (Fin N) ℤ) (j : Fin N) : ℤ := W 0 j

/-- The second-row entry `b_j` of a `2 × N` weight matrix `W`. -/
def weightB (W : Matrix (Fin 2) (Fin N) ℤ) (j : Fin N) : ℤ := W 1 j

@[simp]
theorem weightA_apply (W : Matrix (Fin 2) (Fin N) ℤ) (j : Fin N) :
    weightA W j = W 0 j := by rfl

@[simp]
theorem weightB_apply (W : Matrix (Fin 2) (Fin N) ℤ) (j : Fin N) :
    weightB W j = W 1 j := by rfl

/-- The first-row sum `a = ∑ j, a_j` of a `2 × N` weight matrix `W`. -/
def sumA (W : Matrix (Fin 2) (Fin N) ℤ) : ℤ := ∑ j : Fin N, W 0 j

/-- The second-row sum `b = ∑ j, b_j` of a `2 × N` weight matrix `W`. -/
def sumB (W : Matrix (Fin 2) (Fin N) ℤ) : ℤ := ∑ j : Fin N, W 1 j

theorem sumA_def (W : Matrix (Fin 2) (Fin N) ℤ) : sumA W = ∑ j : Fin N, W 0 j := by rfl

theorem sumB_def (W : Matrix (Fin 2) (Fin N) ℤ) : sumB W = ∑ j : Fin N, W 1 j := by rfl

/-- The `2 × 2` minor `a_i * b_j - b_i * a_j` of columns `i` and `j` of `W`. -/
def minor2 (W : Matrix (Fin 2) (Fin N) ℤ) (i j : Fin N) : ℤ :=
  W 0 i * W 1 j - W 1 i * W 0 j

theorem minor2_def (W : Matrix (Fin 2) (Fin N) ℤ) (i j : Fin N) :
    minor2 W i j = W 0 i * W 1 j - W 1 i * W 0 j := by rfl

/-- The signed determinant `a_i * b - b_i * a` of column `i` against the column sum `(a, b)`. -/
def detColSum (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) : ℤ :=
  W 0 i * sumB W - W 1 i * sumA W

theorem detColSum_def (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) :
    detColSum W i = W 0 i * sumB W - W 1 i * sumA W := by rfl

/-- The sum of all column-sum determinants vanishes identically: `∑ i, (a_i b - b_i a) = 0`. -/
@[simp]
theorem sum_detColSum (W : Matrix (Fin 2) (Fin N) ℤ) :
    ∑ i : Fin N, detColSum W i = 0 := by
  simp only [detColSum, sumA, sumB, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- The positive side `s_+ = {i | a_i b - b_i a > 0}`. -/
def sPos (W : Matrix (Fin 2) (Fin N) ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ 0 < detColSum W i

/-- The negative side `s_- = {i | a_i b - b_i a < 0}`. -/
def sNeg (W : Matrix (Fin 2) (Fin N) ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ detColSum W i < 0

@[simp]
theorem mem_sPos (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) :
    i ∈ sPos W ↔ 0 < detColSum W i := by
  simp [sPos]

@[simp]
theorem mem_sNeg (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) :
    i ∈ sNeg W ↔ detColSum W i < 0 := by
  simp [sNeg]

/-- `s_+` and `s_-` are disjoint. -/
theorem disjoint_sPos_sNeg (W : Matrix (Fin 2) (Fin N) ℤ) :
    Disjoint (sPos W) (sNeg W) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [mem_sPos] at h1
  rw [mem_sNeg] at h2
  omega

/-- The Fano index `ℓ = gcd(a, b)` of the weight matrix `W`. -/
def fanoIndex (W : Matrix (Fin 2) (Fin N) ℤ) : ℕ :=
  Int.gcd (sumA W) (sumB W)

theorem fanoIndex_def (W : Matrix (Fin 2) (Fin N) ℤ) :
    fanoIndex W = Int.gcd (sumA W) (sumB W) := by rfl

/-- The complex unstable subspace `S_+ = {z ∈ ℂ^N | z_i = 0 for i ∈ s_-}`. -/
def unstableSubspacePos (W : Matrix (Fin 2) (Fin N) ℤ) : Submodule ℂ (Fin N → ℂ) where
  carrier := {z | ∀ i ∈ sNeg W, z i = 0}
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' i _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

/-- The complex unstable subspace `S_- = {z ∈ ℂ^N | z_i = 0 for i ∈ s_+}`. -/
def unstableSubspaceNeg (W : Matrix (Fin 2) (Fin N) ℤ) : Submodule ℂ (Fin N → ℂ) where
  carrier := {z | ∀ i ∈ sPos W, z i = 0}
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' i _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

@[simp]
theorem mem_unstableSubspacePos (W : Matrix (Fin 2) (Fin N) ℤ) (z : Fin N → ℂ) :
    z ∈ unstableSubspacePos W ↔ ∀ i ∈ sNeg W, z i = 0 := by rfl

@[simp]
theorem mem_unstableSubspaceNeg (W : Matrix (Fin 2) (Fin N) ℤ) (z : Fin N → ℂ) :
    z ∈ unstableSubspaceNeg W ↔ ∀ i ∈ sPos W, z i = 0 := by rfl

end WeightBasics

/-! ### 2. Admissibility conditions (0)–(4) and standard form -/

section Conditions

variable {N : ℕ}

/-- Condition (0): all columns `(a_i, b_i)` lie in a strictly convex cone in `ℝ²`, equivalently
there is a real linear functional `(u, v) ↦ u x + v y` strictly positive on every column. -/
def HasStrictlyConvexColumns (W : Matrix (Fin 2) (Fin N) ℤ) : Prop :=
  ∃ u v : ℝ, ∀ j : Fin N, 0 < u * (W 0 j : ℝ) + v * (W 1 j : ℝ)

theorem hasStrictlyConvexColumns_iff (W : Matrix (Fin 2) (Fin N) ℤ) :
    HasStrictlyConvexColumns W ↔
      ∃ u v : ℝ, ∀ j : Fin N, 0 < u * (W 0 j : ℝ) + v * (W 1 j : ℝ) := by rfl

/-- Condition (1): no column of `W` is the zero vector. -/
def HasNonzeroColumns (W : Matrix (Fin 2) (Fin N) ℤ) : Prop :=
  ∀ j : Fin N, W 0 j ≠ 0 ∨ W 1 j ≠ 0

theorem hasNonzeroColumns_iff (W : Matrix (Fin 2) (Fin N) ℤ) :
    HasNonzeroColumns W ↔ ∀ j : Fin N, W 0 j ≠ 0 ∨ W 1 j ≠ 0 := by rfl

/-- Condition (0) implies Condition (1): columns in an open half-plane are nonzero. -/
theorem HasStrictlyConvexColumns.hasNonzeroColumns {W : Matrix (Fin 2) (Fin N) ℤ}
    (h : HasStrictlyConvexColumns W) : HasNonzeroColumns W := by
  obtain ⟨u, v, huv⟩ := h
  intro j
  by_contra h0
  push Not at h0
  have hj := huv j
  rw [h0.1, h0.2] at hj
  simp at hj

/-- Condition (2): the sum of columns `(a, b)` is not a scalar multiple of any column,
equivalently `a_j b - b_j a ≠ 0` for all `j`. -/
def IsSimplicialWeight (W : Matrix (Fin 2) (Fin N) ℤ) : Prop :=
  ∀ j : Fin N, detColSum W j ≠ 0

theorem isSimplicialWeight_iff (W : Matrix (Fin 2) (Fin N) ℤ) :
    IsSimplicialWeight W ↔ ∀ j : Fin N, detColSum W j ≠ 0 := by rfl

/-- Under `HasNonzeroColumns`, `IsSimplicialWeight` is equivalent to the column sum `(a, b)` not
being a real multiple of any column `(a_j, b_j)`. -/
theorem isSimplicialWeight_iff_not_exists_smul {W : Matrix (Fin 2) (Fin N) ℤ}
    (h1 : HasNonzeroColumns W) :
    IsSimplicialWeight W ↔
      ∀ j : Fin N, ¬ ∃ c : ℝ,
        (sumA W : ℝ) = c * (W 0 j : ℝ) ∧ (sumB W : ℝ) = c * (W 1 j : ℝ) := by
  constructor
  · intro h2 j ⟨c, hc1, hc2⟩
    apply h2 j
    have hR : (detColSum W j : ℝ) = 0 := by
      simp only [detColSum, Int.cast_sub, Int.cast_mul, hc1, hc2]
      ring
    exact_mod_cast hR
  · intro h j hdet
    have hdetR : (W 0 j : ℝ) * (sumB W : ℝ) = (W 1 j : ℝ) * (sumA W : ℝ) := by
      have h0 : (detColSum W j : ℝ) = 0 := by exact_mod_cast hdet
      simp only [detColSum, Int.cast_sub, Int.cast_mul] at h0
      linarith
    rcases h1 j with ha | hb
    · have haR : (W 0 j : ℝ) ≠ 0 := by exact_mod_cast ha
      refine h j ⟨(sumA W : ℝ) / (W 0 j : ℝ), ?_, ?_⟩
      · field_simp
      · field_simp; linarith
    · have hbR : (W 1 j : ℝ) ≠ 0 := by exact_mod_cast hb
      refine h j ⟨(sumB W : ℝ) / (W 1 j : ℝ), ?_, ?_⟩
      · field_simp; linarith
      · field_simp

/-- Under Condition (2), `s_+` and `s_-` partition `Finset.univ`. -/
theorem sPos_union_sNeg {W : Matrix (Fin 2) (Fin N) ℤ} (h2 : IsSimplicialWeight W) :
    sPos W ∪ sNeg W = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_sPos, mem_sNeg, Finset.mem_univ, iff_true]
  have hi := h2 i
  omega

/-- Under Condition (2), `|s_+| + |s_-| = N`. -/
theorem card_sPos_add_card_sNeg {W : Matrix (Fin 2) (Fin N) ℤ} (h2 : IsSimplicialWeight W) :
    (sPos W).card + (sNeg W).card = N := by
  rw [← Finset.card_union_of_disjoint (disjoint_sPos_sNeg W), sPos_union_sNeg h2,
    Finset.card_univ, Fintype.card_fin]

/-- Under Condition (2), the complex dimension of `S_+` equals `|s_+|`. -/
theorem finrank_unstableSubspacePos {W : Matrix (Fin 2) (Fin N) ℤ} (h2 : IsSimplicialWeight W) :
    Module.finrank ℂ (unstableSubspacePos W) = (sPos W).card := by
  classical
  let e : unstableSubspacePos W ≃ₗ[ℂ] ({i : Fin N // i ∈ sPos W} → ℂ) :=
    { toFun := fun z i ↦ z.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨fun i ↦ if hi : i ∈ sPos W then f ⟨i, hi⟩ else 0, by
          intro i hi
          have hnot : i ∉ sPos W := Finset.disjoint_right.mp (disjoint_sPos_sNeg W) hi
          simp [hnot]⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        ext i
        by_cases hi : i ∈ sPos W
        · simp [hi]
        · have hneg : i ∈ sNeg W := by
            have := h2 i
            rw [mem_sPos] at hi
            rw [mem_sNeg]
            omega
          simp [hi, z.2 i hneg]
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩
        simp [hi] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Under Condition (2), the complex dimension of `S_-` equals `|s_-|`. -/
theorem finrank_unstableSubspaceNeg {W : Matrix (Fin 2) (Fin N) ℤ} (h2 : IsSimplicialWeight W) :
    Module.finrank ℂ (unstableSubspaceNeg W) = (sNeg W).card := by
  classical
  let e : unstableSubspaceNeg W ≃ₗ[ℂ] ({i : Fin N // i ∈ sNeg W} → ℂ) :=
    { toFun := fun z i ↦ z.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨fun i ↦ if hi : i ∈ sNeg W then f ⟨i, hi⟩ else 0, by
          intro i hi
          have hnot : i ∉ sNeg W := Finset.disjoint_left.mp (disjoint_sPos_sNeg W) hi
          simp [hnot]⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        ext i
        by_cases hi : i ∈ sNeg W
        · simp [hi]
        · have hpos : i ∈ sPos W := by
            have := h2 i
            rw [mem_sNeg] at hi
            rw [mem_sPos]
            omega
          simp [hi, z.2 i hpos]
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩
        simp [hi] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Condition (3): both unstable subspaces `S_+` and `S_-` have dimension at least two,
equivalently `|s_+| ≥ 2` and `|s_-| ≥ 2`. -/
def HasPicardRankTwo (W : Matrix (Fin 2) (Fin N) ℤ) : Prop :=
  2 ≤ (sPos W).card ∧ 2 ≤ (sNeg W).card

theorem hasPicardRankTwo_iff (W : Matrix (Fin 2) (Fin N) ℤ) :
    HasPicardRankTwo W ↔ 2 ≤ (sPos W).card ∧ 2 ≤ (sNeg W).card := by rfl

/-- A `2 × N` weight matrix is *standard* if the gcd of its `2 × 2` minors is `1`. -/
def IsStandardWeight (W : Matrix (Fin 2) (Fin N) ℤ) : Prop :=
  (Finset.univ : Finset (Fin N × Fin N)).gcd (fun p ↦ (minor2 W p.1 p.2).natAbs) = 1

theorem isStandardWeight_def (W : Matrix (Fin 2) (Fin N) ℤ) :
    IsStandardWeight W ↔
      (Finset.univ : Finset (Fin N × Fin N)).gcd (fun p ↦ (minor2 W p.1 p.2).natAbs) = 1 := by
  rfl

/-- Condition (4): `W` is *well-formed* if deleting any single column leaves a standard
`2 × (N - 1)` weight matrix. -/
def IsWellFormedWeight (W : Matrix (Fin 2) (Fin N) ℤ) : Prop :=
  ∀ k : Fin N,
    ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ k ∧ p.2 ≠ k).gcd
      fun p ↦ (minor2 W p.1 p.2).natAbs) = 1

theorem isWellFormedWeight_def (W : Matrix (Fin 2) (Fin N) ℤ) :
    IsWellFormedWeight W ↔
      ∀ k : Fin N,
        ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ k ∧ p.2 ≠ k).gcd
          fun p ↦ (minor2 W p.1 p.2).natAbs) = 1 := by rfl

/-- Any well-formed weight matrix on a nonempty index set (`0 < N`) is standard. -/
theorem IsWellFormedWeight.isStandardWeight [NeZero N] {W : Matrix (Fin 2) (Fin N) ℤ}
    (h : IsWellFormedWeight W) : IsStandardWeight W := by
  have hk := h 0
  have hdvd :
      (Finset.univ : Finset (Fin N × Fin N)).gcd (fun p ↦ (minor2 W p.1 p.2).natAbs) ∣
        ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ 0 ∧ p.2 ≠ 0).gcd
          fun p ↦ (minor2 W p.1 p.2).natAbs) :=
    Finset.dvd_gcd fun p hp ↦ Finset.gcd_dvd (Finset.filter_subset _ _ hp)
  rw [hk] at hdvd
  exact Nat.eq_one_of_dvd_one hdvd

/-- A weight matrix `W : Matrix (Fin 2) (Fin N) ℤ` is *admissible* if its columns span a strictly
convex cone, the column sum is not a multiple of any column, both unstable subspaces have dimension
at least two, and `W` is well-formed. -/
structure IsAdmissibleWeight (W : Matrix (Fin 2) (Fin N) ℤ) : Prop where
  /-- Condition (0): columns lie in a strictly convex cone in `ℝ²`. -/
  strictlyConvex : HasStrictlyConvexColumns W
  /-- Condition (2): the column sum is not a multiple of any column. -/
  simplicial : IsSimplicialWeight W
  /-- Condition (3): both `S_+` and `S_-` have dimension at least `2`. -/
  picardRankTwo : HasPicardRankTwo W
  /-- Condition (4): every submatrix obtained by deleting a column has minor-gcd `1`. -/
  wellFormed : IsWellFormedWeight W

theorem isAdmissibleWeight_iff (W : Matrix (Fin 2) (Fin N) ℤ) :
    IsAdmissibleWeight W ↔
      HasStrictlyConvexColumns W ∧ IsSimplicialWeight W ∧
        HasPicardRankTwo W ∧ IsWellFormedWeight W :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- An admissible weight matrix has `4 ≤ N` (so the toric variety has dimension `N - 2 ≥ 2`). -/
theorem IsAdmissibleWeight.four_le {W : Matrix (Fin 2) (Fin N) ℤ}
    (h : IsAdmissibleWeight W) : 4 ≤ N := by
  have hsum := card_sPos_add_card_sNeg h.simplicial
  have h1 := h.picardRankTwo.1
  have h2 := h.picardRankTwo.2
  omega

/-- An admissible weight matrix has no zero columns (Condition 1). -/
theorem IsAdmissibleWeight.hasNonzeroColumns {W : Matrix (Fin 2) (Fin N) ℤ}
    (h : IsAdmissibleWeight W) : HasNonzeroColumns W :=
  h.strictlyConvex.hasNonzeroColumns

/-- An admissible weight matrix is standard. -/
theorem IsAdmissibleWeight.isStandardWeight {W : Matrix (Fin 2) (Fin N) ℤ}
    (h : IsAdmissibleWeight W) : IsStandardWeight W := by
  have : NeZero N := ⟨by have := h.four_le; omega⟩
  exact h.wellFormed.isStandardWeight

/-- The Fano index `gcd(a, b)` of an admissible weight matrix is strictly positive. -/
theorem IsAdmissibleWeight.fanoIndex_pos {W : Matrix (Fin 2) (Fin N) ℤ}
    (h : IsAdmissibleWeight W) : 0 < fanoIndex W := by
  have hN : 0 < N := by have := h.four_le; omega
  have h0 := h.simplicial ⟨0, hN⟩
  rw [fanoIndex_def, Int.gcd_pos_iff]
  by_contra hzero
  push Not at hzero
  apply h0
  simp [detColSum, hzero.1, hzero.2]

/-- A weight matrix is in *standard form* if `0 < N`, all entries are non-negative, `b_1 = 0`,
the columns are ordered anticlockwise (`a_i b_j - b_i a_j ≥ 0` for `i ≤ j`), and `a_N < b_N`. -/
structure IsInStandardForm (W : Matrix (Fin 2) (Fin N) ℤ) : Prop where
  /-- At least one column. -/
  pos_cols : 0 < N
  /-- All entries in row 0 are non-negative. -/
  nonneg_a : ∀ j : Fin N, 0 ≤ W 0 j
  /-- All entries in row 1 are non-negative. -/
  nonneg_b : ∀ j : Fin N, 0 ≤ W 1 j
  /-- The first column lies on the positive horizontal axis (`b_1 = 0`). -/
  first_b_zero : W 1 ⟨0, pos_cols⟩ = 0
  /-- Columns are ordered anticlockwise. -/
  anticlockwise : ∀ i j : Fin N, i ≤ j → 0 ≤ minor2 W i j
  /-- The last column satisfies `a_N < b_N`. -/
  last_a_lt_b : W 0 ⟨N - 1, Nat.sub_lt pos_cols Nat.one_pos⟩ <
    W 1 ⟨N - 1, Nat.sub_lt pos_cols Nat.one_pos⟩

end Conditions

/-! ### 3. `SL_2(ℤ)` invariance -/

section SL2Invariance

variable {N : ℕ}

private theorem sum_mul_sl2 (U : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (W : Matrix (Fin 2) (Fin N) ℤ) :
    sumA (U.1 * W) = U.1 0 0 * sumA W + U.1 0 1 * sumB W ∧
      sumB (U.1 * W) = U.1 1 0 * sumA W + U.1 1 1 * sumB W := by
  constructor <;>
    simp only [sumA, sumB, Matrix.mul_apply, Fin.sum_univ_two, Finset.sum_add_distrib,
      ← Finset.mul_sum]

/-- Every `2 × 2` minor is preserved by left multiplication by `U ∈ SL_2(ℤ)`. -/
@[simp]
theorem minor2_sl2_mul (U : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (W : Matrix (Fin 2) (Fin N) ℤ) (i j : Fin N) :
    minor2 (U.1 * W) i j = minor2 W i j := by
  have hdet : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
    have h := U.2
    rwa [Matrix.det_fin_two] at h
  simp only [minor2, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (W 0 i * W 1 j - W 1 i * W 0 j) * hdet

/-- The signed column-sum determinant `a_i b - b_i a` is `SL_2(ℤ)`-invariant. -/
@[simp]
theorem detColSum_sl2_mul (U : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) :
    detColSum (U.1 * W) i = detColSum W i := by
  have hdet : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
    have h := U.2
    rwa [Matrix.det_fin_two] at h
  obtain ⟨hA, hB⟩ := sum_mul_sl2 U W
  simp only [detColSum, hA, hB, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (W 0 i * sumB W - W 1 i * sumA W) * hdet

/-- The positive side `s_+` is `SL_2(ℤ)`-invariant. -/
@[simp]
theorem sPos_sl2_mul (U : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (W : Matrix (Fin 2) (Fin N) ℤ) : sPos (U.1 * W) = sPos W := by
  ext i; simp

/-- The negative side `s_-` is `SL_2(ℤ)`-invariant. -/
@[simp]
theorem sNeg_sl2_mul (U : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (W : Matrix (Fin 2) (Fin N) ℤ) : sNeg (U.1 * W) = sNeg W := by
  ext i; simp

/-- The Fano index `gcd(a, b)` is `SL_2(ℤ)`-invariant. -/
@[simp]
theorem fanoIndex_sl2_mul (U : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (W : Matrix (Fin 2) (Fin N) ℤ) : fanoIndex (U.1 * W) = fanoIndex W := by
  have hle : ∀ (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Matrix (Fin 2) (Fin N) ℤ),
      fanoIndex M ∣ fanoIndex (V.1 * M) := by
    intro V M
    obtain ⟨hA, hB⟩ := sum_mul_sl2 V M
    rw [fanoIndex_def, fanoIndex_def]
    refine Nat.dvd_gcd ?_ ?_
    · rw [← Int.natCast_dvd, hA]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    · rw [← Int.natCast_dvd, hB]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  refine Nat.dvd_antisymm ?_ (hle U W)
  have hback := hle U⁻¹ (U.1 * W)
  have hmul : (U⁻¹).1 * (U.1 * W) = W := by
    rw [← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_mul]
  rwa [hmul] at hback

/-- Admissibility is invariant under left multiplication by `SL_2(ℤ)`. -/
theorem isAdmissibleWeight_sl2_mul_iff (U : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (W : Matrix (Fin 2) (Fin N) ℤ) :
    IsAdmissibleWeight (U.1 * W) ↔ IsAdmissibleWeight W := by
  have hfwd : ∀ (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Matrix (Fin 2) (Fin N) ℤ),
      IsAdmissibleWeight M → IsAdmissibleWeight (V.1 * M) := by
    intro V M hM
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨u, v, huv⟩ := hM.strictlyConvex
      have hVinv : (V⁻¹).1 * V.1 = 1 := by
        rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
      let u' : ℝ := u * ((V⁻¹).1 0 0 : ℝ) + v * ((V⁻¹).1 1 0 : ℝ)
      let v' : ℝ := u * ((V⁻¹).1 0 1 : ℝ) + v * ((V⁻¹).1 1 1 : ℝ)
      refine ⟨u', v', fun j ↦ ?_⟩
      have h00 : ((V⁻¹).1 0 0 : ℝ) * (V.1 0 0 : ℝ) + ((V⁻¹).1 0 1 : ℝ) * (V.1 1 0 : ℝ) = 1 := by
        have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ (X 0 0 : ℝ)) hVinv
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
      have h01 : ((V⁻¹).1 0 0 : ℝ) * (V.1 0 1 : ℝ) + ((V⁻¹).1 0 1 : ℝ) * (V.1 1 1 : ℝ) = 0 := by
        have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ (X 0 1 : ℝ)) hVinv
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
      have h10 : ((V⁻¹).1 1 0 : ℝ) * (V.1 0 0 : ℝ) + ((V⁻¹).1 1 1 : ℝ) * (V.1 1 0 : ℝ) = 0 := by
        have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ (X 1 0 : ℝ)) hVinv
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
      have h11 : ((V⁻¹).1 1 0 : ℝ) * (V.1 0 1 : ℝ) + ((V⁻¹).1 1 1 : ℝ) * (V.1 1 1 : ℝ) = 1 := by
        have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ (X 1 1 : ℝ)) hVinv
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
      have heq : u' * ((V.1 * M) 0 j : ℝ) + v' * ((V.1 * M) 1 j : ℝ) =
          u * (M 0 j : ℝ) + v * (M 1 j : ℝ) := by
        simp only [u', v', Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
        linear_combination (u * (M 0 j : ℝ)) * h00 + (u * (M 1 j : ℝ)) * h01 +
          (v * (M 0 j : ℝ)) * h10 + (v * (M 1 j : ℝ)) * h11
      rw [heq]
      exact huv j
    · intro j; simpa using hM.simplicial j
    · simpa [HasPicardRankTwo] using hM.picardRankTwo
    · intro k; simp only [minor2_sl2_mul]; exact hM.wellFormed k
  refine ⟨fun h ↦ ?_, hfwd U W⟩
  have hback := hfwd U⁻¹ (U.1 * W) h
  have hmul : (U⁻¹).1 * (U.1 * W) = W := by
    rw [← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_mul]
  rwa [hmul] at hback

end SL2Invariance

/-! ### 4. Integral kernel basis, lattice embedding, polytope `P`, and simplices `Δ_i` -/

section PolytopeAndSimplices

variable {N : ℕ}

/-- An `N × (N - 2)` integer matrix `M` is a *kernel basis* for `W` if `M.mulVecLin` is an
injective map `(Fin (N - 2) → ℤ) →ₗ[ℤ] (Fin N → ℤ)` whose range equals `ker W.mulVecLin`.
Its rows `e_j := M j ∈ ℤ^{N-2}` are the ray vectors of the toric variety. -/
structure IsKernelBasis (W : Matrix (Fin 2) (Fin N) ℤ)
    (M : Matrix (Fin N) (Fin (N - 2)) ℤ) : Prop where
  /-- Columns of `M` are linearly independent over `ℤ`. -/
  injective : Function.Injective M.mulVecLin
  /-- Columns of `M` span `ker W` over `ℤ`. -/
  range_eq_ker : LinearMap.range M.mulVecLin = LinearMap.ker W.mulVecLin

theorem isKernelBasis_iff (W : Matrix (Fin 2) (Fin N) ℤ)
    (M : Matrix (Fin N) (Fin (N - 2)) ℤ) :
    IsKernelBasis W M ↔
      Function.Injective M.mulVecLin ∧ LinearMap.range M.mulVecLin = LinearMap.ker W.mulVecLin :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Matrix relation `W * M = 0` for any kernel basis `M` of `W`. -/
theorem IsKernelBasis.mul_eq_zero {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hM : IsKernelBasis W M) : W * M = 0 := by
  ext r c
  have hcol : M.mulVec (Pi.single c 1) ∈ LinearMap.ker W.mulVecLin := by
    rw [← hM.range_eq_ker]
    exact ⟨Pi.single c 1, rfl⟩
  have h0 := congrFun (LinearMap.mem_ker.mp hcol) r
  simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Pi.single_apply] using h0

/-- Row-weight linear relations `∑ j, a_j • e_j = 0` and `∑ j, b_j • e_j = 0`. -/
theorem IsKernelBasis.sum_weight_smul_row {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hM : IsKernelBasis W M) (r : Fin 2) :
    ∑ j : Fin N, W r j • M j = 0 := by
  ext c
  have h0 := congrFun (congrFun hM.mul_eq_zero r) c
  simpa [Matrix.mul_apply, Finset.sum_apply] using h0

/-- The canonical lattice embedding `ℤ^d →+ ℝ^d` used by `TauCeti.Toric.Fan`. -/
def intCastMap (d : ℕ) : (Fin d → ℤ) →+ (Fin d → ℝ) :=
  (Int.castAddHom ℝ).compLeft (Fin d)

@[simp]
theorem intCastMap_apply (d : ℕ) (v : Fin d → ℤ) (k : Fin d) :
    intCastMap d v k = (v k : ℝ) := by rfl

/-- `intCastMap d` is an integral lattice in the sense of `TauCeti.Toric.IsIntegralLattice`. -/
theorem isIntegralLattice_intCastMap (d : ℕ) :
    TauCeti.Toric.IsIntegralLattice (intCastMap d) :=
  TauCeti.Toric.isIntegralLattice_intCast d

/-- The real vector `e_j ∈ ℝ^{N-2}` corresponding to row `j` of `M`. -/
def rayVec (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (j : Fin N) : Fin (N - 2) → ℝ :=
  intCastMap (N - 2) (M j)

@[simp]
theorem rayVec_apply (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (j : Fin N) (c : Fin (N - 2)) :
    rayVec M j c = (M j c : ℝ) := by rfl

/-- The fan polytope `P = conv{e₁, ..., e_N} ⊂ ℝ^{N-2}`. -/
def fanPolytope (M : Matrix (Fin N) (Fin (N - 2)) ℤ) : Set (Fin (N - 2) → ℝ) :=
  convexHull ℝ (Set.range (rayVec M))

theorem fanPolytope_def (M : Matrix (Fin N) (Fin (N - 2)) ℤ) :
    fanPolytope M = convexHull ℝ (Set.range (rayVec M)) := by rfl

/-- The omitted-vertex simplex `Δ_i = conv{e₁, ..., ê_i, ..., e_N} ⊂ ℝ^{N-2}`. -/
def deletedSimplex (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (i : Fin N) : Set (Fin (N - 2) → ℝ) :=
  convexHull ℝ (rayVec M '' {j : Fin N | j ≠ i})

theorem deletedSimplex_def (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (i : Fin N) :
    deletedSimplex M i = convexHull ℝ (rayVec M '' {j : Fin N | j ≠ i}) := by rfl

/-- Every omitted-vertex simplex `Δ_i` is contained in the fan polytope `P`. -/
theorem deletedSimplex_subset_fanPolytope (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (i : Fin N) :
    deletedSimplex M i ⊆ fanPolytope M :=
  convexHull_mono (Set.image_subset_range _ _)

/-- A subset `S ⊆ ℝ^d` with designated vertex set `V ⊆ ℝ^d` is *mostly empty* if every lattice
point `intCastMap d z ∈ S` is either the origin `0` or lies in `V`. -/
def IsMostlyEmpty {d : ℕ} (S V : Set (Fin d → ℝ)) : Prop :=
  ∀ z : Fin d → ℤ, intCastMap d z ∈ S → intCastMap d z = 0 ∨ intCastMap d z ∈ V

theorem isMostlyEmpty_iff {d : ℕ} (S V : Set (Fin d → ℝ)) :
    IsMostlyEmpty S V ↔
      ∀ z : Fin d → ℤ, intCastMap d z ∈ S → intCastMap d z = 0 ∨ intCastMap d z ∈ V := by rfl

/-- Convenience predicate: the fan polytope `P` is mostly empty (its only lattice points are `0`
and the vertices `e₁, ..., e_N`). -/
def IsMostlyEmptyPolytope (M : Matrix (Fin N) (Fin (N - 2)) ℤ) : Prop :=
  IsMostlyEmpty (fanPolytope M) (Set.range (rayVec M))

theorem isMostlyEmptyPolytope_iff (M : Matrix (Fin N) (Fin (N - 2)) ℤ) :
    IsMostlyEmptyPolytope M ↔
      ∀ z : Fin (N - 2) → ℤ, intCastMap (N - 2) z ∈ fanPolytope M →
        z = 0 ∨ ∃ j : Fin N, z = M j := by
  have hinj := (isIntegralLattice_intCastMap (N - 2)).injective
  simp only [IsMostlyEmptyPolytope, IsMostlyEmpty, Set.mem_range, rayVec]
  refine forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro (h0 | ⟨j, hj⟩)
    · exact Or.inl (hinj (by simpa using h0))
    · exact Or.inr ⟨j, hinj hj.symm⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inl (map_zero _)
    · exact Or.inr ⟨j, rfl⟩

/-- Convenience predicate: the simplex `Δ_i` is mostly empty (its only lattice points are `0` and
its vertices `e_j` for `j ≠ i`). -/
def IsMostlyEmptySimplex (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (i : Fin N) : Prop :=
  IsMostlyEmpty (deletedSimplex M i) (rayVec M '' {j : Fin N | j ≠ i})

theorem isMostlyEmptySimplex_iff (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (i : Fin N) :
    IsMostlyEmptySimplex M i ↔
      ∀ z : Fin (N - 2) → ℤ, intCastMap (N - 2) z ∈ deletedSimplex M i →
        z = 0 ∨ ∃ j : Fin N, j ≠ i ∧ z = M j := by
  have hinj := (isIntegralLattice_intCastMap (N - 2)).injective
  simp only [IsMostlyEmptySimplex, IsMostlyEmpty, Set.mem_image, Set.mem_ofPred_eq, rayVec]
  refine forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro (h0 | ⟨j, hj, heq⟩)
    · exact Or.inl (hinj (by simpa using h0))
    · exact Or.inr ⟨j, hj, hinj heq.symm⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact Or.inl (map_zero _)
    · exact Or.inr ⟨j, hj, rfl⟩

end PolytopeAndSimplices

end Papers.arxiv_2310_20458
