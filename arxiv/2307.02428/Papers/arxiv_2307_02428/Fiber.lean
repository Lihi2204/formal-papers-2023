module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miles Bakenhus, Sonja Petrović, "Sampling
   lattice points in a polytope: a Bayesian biased algorithm with random updates",
   arXiv:2307.02428 (v1), https://arxiv.org/abs/2307.02428, DOI:
   https://doi.org/10.2140/astat.2024.15.61. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Order.Basic

/-!
# Polytopes, Integer Fibers, Lattice Bases, and Markov Bases

Under standard Lean axioms, this module formalizes the polyhedral and lattice-basis
foundations of fiber sampling from `arXiv:2307.02428v1` (*Sampling lattice points in a polytope: a
Bayesian biased algorithm with random updates*, by Miles Bakenhus and Sonja Petrović):

- **Feasible polytope and integer fiber**: `polytope` and `fiber` for an integer constraint matrix
  $A \in \mathbb{Z}^{m \times n}$ and right-hand side $u \in \mathbb{Z}^m$, convexity
  (`convex_polytope`) and closedness (`isClosed_polytope`) of `polytope A u`, lattice-point
  correspondence (`intCast_mem_polytope_iff`), and kernel membership of fiber differences
  (`sub_mem_ker_of_mem_fiber`).
- **Lattice bases and minimal lattice bases**: `IsLatticeBasis` and `IsMinimalLatticeBasis`,
  matrix-product annihilation (`mul_eq_zero_of_isLatticeBasis`), range-kernel equality
  (`isLatticeBasis_iff_range_eq_ker`), and existence and uniqueness of lattice-basis fiber
  representations (`exists_repr_of_mem_fiber`, `add_mulVec_mem_fiber_iff`,
  `existsUnique_repr_of_mem_fiber`).
- **Polytope boundedness and fiber finiteness**: finiteness of `fiber A u` from boundedness of
  `polytope A u` (`finite_fiber_of_isBounded_polytope`), boundedness of `polytope A u` from a
  positive row combination (`isBounded_polytope_of_pos_row_comb`), and unconditional finiteness
  when $\ker_{\mathbb{Z}}(A) \cap \mathbb{Z}_{\ge 0}^n = \{0\}$ via Dickson's lemma
  (`finite_fiber_of_ker_inter_nonneg_eq_zero`).
- **Fiber graphs, Markov bases, and twisted cubic separation**: `fiberGraph`, monotonicity under
  move enlargement (`fiberGraph_mono`, `fiberGraph_connected_mono`), `IsMarkovBasis` and its
  nonempty-fiber connectivity characterization (`isMarkovBasis_iff_connected`), and the explicit
  $2 \times 4$ twisted cubic witness `twistedCubic_latticeBasis_not_markovBasis` showing that a
  minimal lattice basis need not form a Markov basis until an additional move is adjoined.

## Main declarations

- `polytope`, `convex_polytope`, `isClosed_polytope`, `fiber`, `intCast_mem_polytope_iff`,
  `sub_mem_ker_of_mem_fiber`
- `IsLatticeBasis`, `mul_eq_zero_of_isLatticeBasis`, `mulVec_mem_ker_of_isLatticeBasis`,
  `isLatticeBasis_iff_range_eq_ker`, `exists_repr_of_mem_fiber`, `add_mulVec_mem_fiber_iff`,
  `IsMinimalLatticeBasis`, `existsUnique_repr_of_mem_fiber`
- `finite_fiber_of_isBounded_polytope`, `isBounded_polytope_of_pos_row_comb`,
  `finite_fiber_of_ker_inter_nonneg_eq_zero`
- `fiberGraph`, `fiberGraph_mono`, `fiberGraph_connected_mono`, `IsMarkovBasis`,
  `isMarkovBasis_iff_connected`, `twistedCubic_latticeBasis_not_markovBasis`

## Source correspondence

Formalizes the definitions, notation, and structural properties from the Introduction, Section 1
(Tradeoff between basis complexity and fiber connectivity), Section 2, and the Appendix
(Notation) of
`arXiv:2307.02428v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_02428

open Matrix

/-! ### Feasible polytope and integer fiber -/

/-- The feasible polytope $\{x \in \mathbb{R}^n \mid A x = u,\; x \ge 0\}$ associated with an
integer matrix `A : Matrix m n ℤ` and right-hand side `u : m → ℤ`. -/
def polytope {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (u : m → ℤ) : Set (n → ℝ) :=
  {x | (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = (fun i ↦ (u i : ℝ)) ∧ ∀ j, 0 ≤ x j}

/-- Definitional equality for `polytope`. -/
lemma polytope_def {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (u : m → ℤ) :
    polytope A u =
      {x | (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = (fun i ↦ (u i : ℝ)) ∧ ∀ j, 0 ≤ x j} :=
  rfl

/-- Membership characterization for `polytope`. -/
@[simp, grind =]
lemma mem_polytope_iff {m n : Type*} [Fintype n] {A : Matrix m n ℤ} {u : m → ℤ} {x : n → ℝ} :
    x ∈ polytope A u ↔
      (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = (fun i ↦ (u i : ℝ)) ∧ ∀ j, 0 ≤ x j :=
  Iff.rfl

/-- The feasible polytope `polytope A u` is convex over `ℝ`. -/
theorem convex_polytope {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (u : m → ℤ) :
    Convex ℝ (polytope A u) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_polytope_iff] at hx hy ⊢
  refine ⟨?_, fun j ↦ add_nonneg (mul_nonneg ha (hx.2 j)) (mul_nonneg hb (hy.2 j))⟩
  rw [mulVec_add, mulVec_smul, mulVec_smul, hx.1, hy.1]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← add_mul, hab, one_mul]

/-- The feasible polytope `polytope A u` is closed in `n → ℝ`. -/
theorem isClosed_polytope {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (u : m → ℤ) :
    IsClosed (polytope A u) := by
  have heq : polytope A u =
      (⋂ i : m, {x : n → ℝ | ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = (u i : ℝ)}) ∩
        (⋂ j : n, {x : n → ℝ | 0 ≤ x j}) := by
    ext x
    simp only [mem_polytope_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, funext_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) (isClosed_iInter fun j ↦ ?_)
  · have hcont : Continuous (fun x : n → ℝ ↦ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i) := by
      simp only [mulVec, dotProduct, map_apply]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_apply j)
    exact isClosed_eq hcont continuous_const
  · exact isClosed_le continuous_const (continuous_apply j)

/-- The integer fiber $\mathcal{F}_A(u) = \{x \in \mathbb{Z}_{\ge 0}^n \mid A x = u\}$ of `u`
under the integer matrix `A`. -/
def fiber {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (u : m → ℤ) : Set (n → ℤ) :=
  {x | A *ᵥ x = u ∧ ∀ j, 0 ≤ x j}

/-- Definitional equality for `fiber`. -/
lemma fiber_def {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (u : m → ℤ) :
    fiber A u = {x | A *ᵥ x = u ∧ ∀ j, 0 ≤ x j} :=
  rfl

/-- Membership characterization for `fiber`. -/
@[simp, grind =]
lemma mem_fiber_iff {m n : Type*} [Fintype n] {A : Matrix m n ℤ} {u : m → ℤ} {x : n → ℤ} :
    x ∈ fiber A u ↔ A *ᵥ x = u ∧ ∀ j, 0 ≤ x j :=
  Iff.rfl

/-- Pointwise order characterization of membership in `fiber`. -/
lemma mem_fiber_iff' {m n : Type*} [Fintype n] {A : Matrix m n ℤ} {u : m → ℤ} {x : n → ℤ} :
    x ∈ fiber A u ↔ A *ᵥ x = u ∧ 0 ≤ x := by
  simp [Pi.le_def]

/-- An integer vector `x : n → ℤ` embeds into `polytope A u` if and only if `x ∈ fiber A u`. -/
theorem intCast_mem_polytope_iff {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (u : m → ℤ)
    (x : n → ℤ) :
    (fun j ↦ (x j : ℝ)) ∈ polytope A u ↔ x ∈ fiber A u := by
  simp only [mem_polytope_iff, mem_fiber_iff]
  have hcast : (A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (x j : ℝ)) = fun i ↦ ((A *ᵥ x) i : ℝ) := by
    ext i
    simp [mulVec, dotProduct]
  rw [hcast, funext_iff, funext_iff]
  simp only [Int.cast_inj, Int.cast_nonneg_iff]

/-- The difference of any two elements in `fiber A u` lies in `LinearMap.ker A.mulVecLin`. -/
theorem sub_mem_ker_of_mem_fiber {m n : Type*} [Fintype n] {A : Matrix m n ℤ} {u : m → ℤ}
    {x y : n → ℤ} (hx : x ∈ fiber A u) (hy : y ∈ fiber A u) :
    x - y ∈ LinearMap.ker A.mulVecLin := by
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, hx.1, hy.1, sub_self]

/-! ### Lattice bases and minimal lattice bases -/

/-- A matrix `B : Matrix n k ℤ` is a lattice basis for `A : Matrix m n ℤ` if its columns lie in
`LinearMap.ker A.mulVecLin` and generate `LinearMap.ker A.mulVecLin` over `ℤ`. -/
def IsLatticeBasis {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (B : Matrix n k ℤ) : Prop :=
  (∀ r, (fun i ↦ B i r) ∈ LinearMap.ker A.mulVecLin) ∧
    ∀ z ∈ LinearMap.ker A.mulVecLin, ∃ y : k → ℤ, B *ᵥ y = z

/-- Definitional equality for `IsLatticeBasis`. -/
lemma isLatticeBasis_def {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (B : Matrix n k ℤ) :
    IsLatticeBasis A B =
      ((∀ r, (fun i ↦ B i r) ∈ LinearMap.ker A.mulVecLin) ∧
        ∀ z ∈ LinearMap.ker A.mulVecLin, ∃ y : k → ℤ, B *ᵥ y = z) :=
  rfl

/-- Equivalence unfolding `IsLatticeBasis`. -/
@[simp, grind =]
lemma isLatticeBasis_iff {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} :
    IsLatticeBasis A B ↔
      (∀ r, (fun i ↦ B i r) ∈ LinearMap.ker A.mulVecLin) ∧
        ∀ z ∈ LinearMap.ker A.mulVecLin, ∃ y : k → ℤ, B *ᵥ y = z :=
  Iff.rfl

/-- If `B` is a lattice basis for `A`, then `A * B = 0`. -/
theorem mul_eq_zero_of_isLatticeBasis {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} (hB : IsLatticeBasis A B) :
    A * B = 0 := by
  ext i r
  have hr := hB.1 r
  rw [LinearMap.mem_ker, mulVecLin_apply] at hr
  simpa [Matrix.mul_apply, mulVec, dotProduct] using congr_fun hr i

/-- Every integer linear combination `B *ᵥ y` of a lattice basis `B` for `A` lies in
`LinearMap.ker A.mulVecLin`. -/
theorem mulVec_mem_ker_of_isLatticeBasis {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} (hB : IsLatticeBasis A B) (y : k → ℤ) :
    B *ᵥ y ∈ LinearMap.ker A.mulVecLin := by
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, mul_eq_zero_of_isLatticeBasis hB,
    zero_mulVec]

/-- `IsLatticeBasis A B` holds if and only if the column space `LinearMap.range B.mulVecLin` equals
`LinearMap.ker A.mulVecLin`. -/
theorem isLatticeBasis_iff_range_eq_ker {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (B : Matrix n k ℤ) :
    IsLatticeBasis A B ↔ LinearMap.range B.mulVecLin = LinearMap.ker A.mulVecLin := by
  classical
  constructor
  · intro hB
    ext z
    simp only [LinearMap.mem_range, mulVecLin_apply]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ mulVec_mem_ker_of_isLatticeBasis hB y, hB.2 z⟩
  · intro h
    refine ⟨fun r ↦ ?_, fun z hz ↦ ?_⟩
    · have hcol : (fun i ↦ B i r) = B *ᵥ Pi.single r (1 : ℤ) := by
        ext i
        simp [mulVec, dotProduct, Pi.single_apply]
      rw [hcol, ← h]
      exact ⟨Pi.single r 1, rfl⟩
    · rw [← h] at hz
      exact hz

/-- Given a base point `x₀ ∈ fiber A u` and a lattice basis `B` for `A`, every `x ∈ fiber A u`
is of the form `x₀ + B *ᵥ y` for some integer vector `y : k → ℤ`. -/
theorem exists_repr_of_mem_fiber {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x₀ x : n → ℤ}
    (hB : IsLatticeBasis A B) (hx₀ : x₀ ∈ fiber A u) (hx : x ∈ fiber A u) :
    ∃ y : k → ℤ, x = x₀ + B *ᵥ y := by
  obtain ⟨y, hy⟩ := hB.2 (x - x₀) (sub_mem_ker_of_mem_fiber hx hx₀)
  exact ⟨y, by rw [hy, add_sub_cancel]⟩

/-- When `B` is a lattice basis for `A` and `x₀ ∈ fiber A u`, a lattice translate `x₀ + B *ᵥ y`
belongs to `fiber A u` if and only if all of its coordinates are nonnegative. -/
theorem add_mulVec_mem_fiber_iff {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x₀ : n → ℤ}
    (hB : IsLatticeBasis A B) (hx₀ : x₀ ∈ fiber A u) (y : k → ℤ) :
    x₀ + B *ᵥ y ∈ fiber A u ↔ ∀ j, 0 ≤ (x₀ + B *ᵥ y) j := by
  have hmul : A *ᵥ (x₀ + B *ᵥ y) = u := by
    rw [mulVec_add, hx₀.1, mulVec_mulVec, mul_eq_zero_of_isLatticeBasis hB, zero_mulVec, add_zero]
  simp [mem_fiber_iff, hmul]

/-- A matrix `B : Matrix n k ℤ` is a minimal lattice basis for `A` if it is a lattice basis with
`ℤ`-linearly independent columns (`Function.Injective B.mulVecLin`). -/
def IsMinimalLatticeBasis {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (B : Matrix n k ℤ) : Prop :=
  IsLatticeBasis A B ∧ Function.Injective B.mulVecLin

/-- Definitional equality for `IsMinimalLatticeBasis`. -/
lemma isMinimalLatticeBasis_def {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (B : Matrix n k ℤ) :
    IsMinimalLatticeBasis A B = (IsLatticeBasis A B ∧ Function.Injective B.mulVecLin) :=
  rfl

/-- Equivalence unfolding `IsMinimalLatticeBasis`. -/
@[simp, grind =]
lemma isMinimalLatticeBasis_iff {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} :
    IsMinimalLatticeBasis A B ↔ IsLatticeBasis A B ∧ Function.Injective B.mulVecLin :=
  Iff.rfl

/-- Given a base point `x₀ ∈ fiber A u` and a minimal lattice basis `B` for `A`, every
`x ∈ fiber A u` has a unique representation `x = x₀ + B *ᵥ y`. -/
theorem existsUnique_repr_of_mem_fiber {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x₀ x : n → ℤ}
    (hB : IsMinimalLatticeBasis A B) (hx₀ : x₀ ∈ fiber A u) (hx : x ∈ fiber A u) :
    ∃! y : k → ℤ, x = x₀ + B *ᵥ y := by
  obtain ⟨y, hy⟩ := exists_repr_of_mem_fiber hB.1 hx₀ hx
  refine ⟨y, hy, fun y' hy' ↦ hB.2 ?_⟩
  simp only [mulVecLin_apply]
  exact add_left_cancel (hy'.symm.trans hy)

/-! ### Polytope boundedness and fiber finiteness -/

/-- If the real feasible polytope `polytope A u` is bounded, then `fiber A u` is finite. -/
theorem finite_fiber_of_isBounded_polytope {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} {u : m → ℤ} (hbdd : Bornology.IsBounded (polytope A u)) :
    (fiber A u).Finite := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : n → ℝ)
  have hsub : fiber A u ⊆ Set.univ.pi fun _ : n ↦ Set.Icc (0 : ℤ) (Nat.ceil R : ℤ) := by
    intro x hx j _
    refine ⟨hx.2 j, ?_⟩
    have hz : (fun i ↦ (x i : ℝ)) ∈ Metric.closedBall (0 : n → ℝ) R :=
      hR ((intCast_mem_polytope_iff A u x).mpr hx)
    rw [Metric.mem_closedBall] at hz
    have hdist : dist (x j : ℝ) 0 ≤ R :=
      le_trans (dist_le_pi_dist (fun i ↦ (x i : ℝ)) 0 j) hz
    rw [Real.dist_eq, sub_zero] at hdist
    exact Int.cast_le.mp (le_trans (le_abs_self _) (le_trans hdist (Nat.le_ceil R)))
  exact (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).subset hsub

/-- If there exists a vector `w : m → ℝ` such that every entry of `Aᵀ *ᵥ w` is strictly positive,
then `polytope A u` is bounded. -/
theorem isBounded_polytope_of_pos_row_comb {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} {u : m → ℤ}
    (hw : ∃ w : m → ℝ, ∀ j, 0 < ((A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ w) j) :
    Bornology.IsBounded (polytope A u) := by
  obtain ⟨w, hwpos⟩ := hw
  let c : n → ℝ := (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ w
  let S : ℝ := ∑ i : m, w i * (u i : ℝ)
  let R : ℝ := ∑ j : n, |S / c j|
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcb : Bornology.IsBounded (Metric.closedBall (0 : n → ℝ) R) := Metric.isBounded_closedBall
  refine hcb.subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_pi_le_iff hR_nonneg]
  intro j
  have hdot : ∑ j' : n, c j' * x j' = S := by
    have h1 : w ⬝ᵥ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) = S := by
      rw [hx.1]
      rfl
    have h2 : w ⬝ᵥ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) = ∑ j' : n, c j' * x j' := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
      rfl
    exact h2.symm.trans h1
  have hterm : c j * x j ≤ S := by
    rw [← hdot]
    exact Finset.single_le_sum (fun j' _ ↦ mul_nonneg (le_of_lt (hwpos j')) (hx.2 j'))
      (Finset.mem_univ j)
  have hx_le : x j ≤ S / c j := (le_div_iff₀ (hwpos j)).mpr (by rw [mul_comm]; exact hterm)
  rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hx.2 j)]
  exact le_trans (le_trans hx_le (le_abs_self _))
    (Finset.single_le_sum (f := fun j' ↦ |S / c j'|) (fun j' _ ↦ abs_nonneg _)
      (Finset.mem_univ j))

/-- If the integer kernel of `A` contains no nonzero nonnegative vector, then `fiber A u` is
finite (by Dickson's lemma). -/
theorem finite_fiber_of_ker_inter_nonneg_eq_zero {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} {u : m → ℤ}
    (hker : ∀ z : n → ℤ, z ∈ LinearMap.ker A.mulVecLin → (∀ j, 0 ≤ z j) → z = 0) :
    (fiber A u).Finite := by
  have hanti : IsAntichain (· ≤ ·) (fiber A u) := by
    intro x hx y hy hne hle
    have hsub : y - x = 0 :=
      hker (y - x) (sub_mem_ker_of_mem_fiber hy hx) fun j ↦ sub_nonneg.mpr (hle j)
    exact hne (sub_eq_zero.mp hsub).symm
  have hIci_pwo : (Set.Ici (0 : ℤ)).IsPWO := by
    have himg : (Nat.cast : ℕ → ℤ) '' (Set.univ : Set ℕ) = Set.Ici (0 : ℤ) := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ici]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ Int.natCast_nonneg k, fun hz ↦ ⟨z.toNat, Int.toNat_of_nonneg hz⟩⟩
    rw [← himg]
    exact (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotoneOn
      fun _ _ _ _ h ↦ Int.ofNat_le.mpr h
  have hpwo : (fiber A u).IsPWO := by
    have hpi : (Set.univ.pi fun _ : n ↦ Set.Ici (0 : ℤ)).IsPWO :=
      Set.IsPWO.pi fun _ ↦ hIci_pwo
    refine hpi.mono fun x hx _ _ ↦ hx.2 _
  exact hanti.finite_of_partiallyWellOrderedOn hpwo

/-! ### Fiber graphs, Markov bases, and twisted cubic separation -/

/-- The fiber graph $G(\mathcal{F}_A(u), M)$ on `fiber A u`, where distinct fiber points `x` and
`y` are adjacent if and only if `x - y ∈ M` or `y - x ∈ M`. -/
def fiberGraph {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (u : m → ℤ) (M : Set (n → ℤ)) :
    SimpleGraph {x : n → ℤ // x ∈ fiber A u} where
  Adj x y := x ≠ y ∧ (x.1 - y.1 ∈ M ∨ y.1 - x.1 ∈ M)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `fiberGraph`. -/
@[simp, grind =]
lemma fiberGraph_adj_iff {m n : Type*} [Fintype n] {A : Matrix m n ℤ} {u : m → ℤ}
    {M : Set (n → ℤ)} {x y : {z : n → ℤ // z ∈ fiber A u}} :
    (fiberGraph A u M).Adj x y ↔ x ≠ y ∧ (x.1 - y.1 ∈ M ∨ y.1 - x.1 ∈ M) :=
  Iff.rfl

/-- Enlarging the move set `M` yields a supergraph of `fiberGraph A u M`. -/
theorem fiberGraph_mono {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (u : m → ℤ)
    {M₁ M₂ : Set (n → ℤ)} (hM : M₁ ⊆ M₂) :
    fiberGraph A u M₁ ≤ fiberGraph A u M₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.imp (fun hx ↦ hM hx) (fun hy ↦ hM hy)⟩

/-- Connectivity of `fiberGraph A u M` is monotone with respect to inclusion of move sets `M`. -/
theorem fiberGraph_connected_mono {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (u : m → ℤ)
    {M₁ M₂ : Set (n → ℤ)} (hM : M₁ ⊆ M₂) (hconn : (fiberGraph A u M₁).Connected) :
    (fiberGraph A u M₂).Connected :=
  hconn.mono (fiberGraph_mono A u hM)

/-- A finite subset `M ⊆ LinearMap.ker A.mulVecLin` is a Markov basis for `A` if `fiberGraph A u M`
is connected (all pairs of vertices are reachable) for every right-hand side `u : m → ℤ`. -/
def IsMarkovBasis {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (M : Set (n → ℤ)) : Prop :=
  M ⊆ LinearMap.ker A.mulVecLin ∧ M.Finite ∧
    ∀ u : m → ℤ, ∀ x y : {z : n → ℤ // z ∈ fiber A u}, (fiberGraph A u M).Reachable x y

/-- Definitional equality for `IsMarkovBasis`. -/
lemma isMarkovBasis_def {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (M : Set (n → ℤ)) :
    IsMarkovBasis A M =
      (M ⊆ LinearMap.ker A.mulVecLin ∧ M.Finite ∧
        ∀ u : m → ℤ, ∀ x y : {z : n → ℤ // z ∈ fiber A u}, (fiberGraph A u M).Reachable x y) :=
  rfl

/-- Equivalence unfolding `IsMarkovBasis`. -/
@[simp, grind =]
lemma isMarkovBasis_iff {m n : Type*} [Fintype n] {A : Matrix m n ℤ} {M : Set (n → ℤ)} :
    IsMarkovBasis A M ↔
      M ⊆ LinearMap.ker A.mulVecLin ∧ M.Finite ∧
        ∀ u : m → ℤ, ∀ x y : {z : n → ℤ // z ∈ fiber A u}, (fiberGraph A u M).Reachable x y :=
  Iff.rfl

/-- `IsMarkovBasis A M` holds if and only if `M` is a finite subset of `LinearMap.ker A.mulVecLin`
such that `fiberGraph A u M` is connected for every nonempty fiber `fiber A u`. -/
theorem isMarkovBasis_iff_connected {m n : Type*} [Fintype n]
    (A : Matrix m n ℤ) (M : Set (n → ℤ)) :
    IsMarkovBasis A M ↔
      M ⊆ LinearMap.ker A.mulVecLin ∧ M.Finite ∧
        ∀ u : m → ℤ, (fiber A u).Nonempty → (fiberGraph A u M).Connected := by
  constructor
  · rintro ⟨hker, hfin, hreach⟩
    refine ⟨hker, hfin, fun u ⟨x₀, hx₀⟩ ↦
      { preconnected := hreach u, nonempty := ⟨⟨x₀, hx₀⟩⟩ }⟩
  · rintro ⟨hker, hfin, hconn⟩
    refine ⟨hker, hfin, fun u x y ↦ (hconn u ⟨x.1, x.2⟩).preconnected x y⟩

/-- Twisted cubic witness: for the $2 \times 4$ matrix with rows $(1, 1, 1, 1)$ and $(0, 1, 2, 3)$,
the columns $(1, -2, 1, 0)$ and $(0, 1, -2, 1)$ form a minimal lattice basis `B`, yet their column
set is not a Markov basis because the fiber over $u = (2, 3)$ is disconnected under `B` and
becomes connected upon adjoining the degree-two move $(1, -1, -1, 1)$. -/
theorem twistedCubic_latticeBasis_not_markovBasis :
    let A : Matrix (Fin 2) (Fin 4) ℤ :=
      Matrix.of fun i j ↦ if i = 0 then 1 else (j : ℤ)
    let B : Matrix (Fin 4) (Fin 2) ℤ :=
      Matrix.of fun i r ↦
        if r = 0 then ![1, -2, 1, 0] i else ![0, 1, -2, 1] i
    let u : Fin 2 → ℤ := ![2, 3]
    let v : Fin 4 → ℤ := ![1, -1, -1, 1]
    IsMinimalLatticeBasis A B ∧
      ¬ IsMarkovBasis A (Set.range fun r i ↦ B i r) ∧
      (fiberGraph A u (insert v (Set.range fun r i ↦ B i r))).Connected := by
  intro A B u v
  have hMin : IsMinimalLatticeBasis A B := by
    refine ⟨⟨fun r ↦ ?_, fun z hz ↦ ?_⟩, fun y₁ y₂ hy ↦ ?_⟩
    · rw [LinearMap.mem_ker]
      ext i
      fin_cases r <;> fin_cases i <;>
        simp [A, B, mulVec, dotProduct, Fin.sum_univ_four]
    · rw [LinearMap.mem_ker] at hz
      have h0 : z 0 + z 1 + z 2 + z 3 = 0 := by
        simpa [A, mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hz 0
      have h1 : z 1 + 2 * z 2 + 3 * z 3 = 0 := by
        simpa [A, mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hz 1
      refine ⟨![z 0, z 3], ?_⟩
      ext i
      fin_cases i
      · simp [B, mulVec, dotProduct]
      · have h : (B *ᵥ ![z 0, z 3]) 1 = -2 * z 0 + z 3 := by
          simp [B, mulVec, dotProduct]
        change (B *ᵥ ![z 0, z 3]) 1 = z 1
        omega
      · have h : (B *ᵥ ![z 0, z 3]) 2 = z 0 + -(2 * z 3) := by
          simp [B, mulVec, dotProduct]
        change (B *ᵥ ![z 0, z 3]) 2 = z 2
        omega
      · simp [B, mulVec, dotProduct]
    · simp only [mulVecLin_apply] at hy
      have h0 : y₁ 0 = y₂ 0 := by
        simpa [B, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hy 0
      have h3 : y₁ 1 = y₂ 1 := by
        simpa [B, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hy 3
      ext r
      fin_cases r <;> assumption
  let p₁ : Fin 4 → ℤ := ![1, 0, 0, 1]
  let p₂ : Fin 4 → ℤ := ![0, 1, 1, 0]
  have hp₁ : p₁ ∈ fiber A u := by
    refine ⟨?_, fun j ↦ by fin_cases j <;> decide⟩
    ext i
    fin_cases i <;> simp [A, p₁, u, mulVec, dotProduct, Fin.sum_univ_four]
  have hp₂ : p₂ ∈ fiber A u := by
    refine ⟨?_, fun j ↦ by fin_cases j <;> decide⟩
    ext i
    fin_cases i <;> simp [A, p₂, u, mulVec, dotProduct, Fin.sum_univ_four]
  have hfiber_eq : ∀ x ∈ fiber A u, x = p₁ ∨ x = p₂ := by
    intro x hx
    have hrow0 : x 0 + x 1 + x 2 + x 3 = 2 := by
      simpa [A, u, mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hx.1 0
    have hrow1 : x 1 + 2 * x 2 + 3 * x 3 = 3 := by
      simpa [A, u, mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hx.1 1
    have hx0 := hx.2 0
    have hx1 := hx.2 1
    have hx2 := hx.2 2
    have hx3 := hx.2 3
    by_cases h3 : x 3 = 1
    · left
      ext j
      fin_cases j
      · change x 0 = 1; omega
      · change x 1 = 0; omega
      · change x 2 = 0; omega
      · change x 3 = 1; omega
    · right
      ext j
      fin_cases j
      · change x 0 = 0; omega
      · change x 1 = 1; omega
      · change x 2 = 1; omega
      · change x 3 = 0; omega
  have hp₁₂_ne : (⟨p₁, hp₁⟩ : {z : Fin 4 → ℤ // z ∈ fiber A u}) ≠ ⟨p₂, hp₂⟩ := by
    intro heq
    have h0 := congr_fun (Subtype.ext_iff.mp heq) 0
    simp [p₁, p₂] at h0
  have hnot_mb : ¬ IsMarkovBasis A (Set.range fun r i ↦ B i r) := by
    rintro ⟨_, _, hreach⟩
    have hno_adj : ∀ y : {z : Fin 4 → ℤ // z ∈ fiber A u},
        ¬ (fiberGraph A u (Set.range fun r i ↦ B i r)).Adj ⟨p₁, hp₁⟩ y := by
      intro y hadj
      rcases hfiber_eq y.1 y.2 with hy1 | hy2
      · exact hadj.1 (Subtype.ext hy1.symm)
      · have hy_eq : y = ⟨p₂, hp₂⟩ := Subtype.ext hy2
        rw [hy_eq, fiberGraph_adj_iff] at hadj
        rcases hadj.2 with ⟨r, hr_eq⟩ | ⟨r, hr_eq⟩
        · fin_cases r
          · have h1 := congr_fun hr_eq 1
            simp [B, p₁, p₂] at h1
          · have h0 := congr_fun hr_eq 0
            simp [B, p₁, p₂] at h0
        · fin_cases r
          · have h0 := congr_fun hr_eq 0
            simp [B, p₁, p₂] at h0
          · have h0 := congr_fun hr_eq 0
            simp [B, p₁, p₂] at h0
    obtain ⟨y, hadj⟩ := (hreach u ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩).nonempty_neighborSet_left hp₁₂_ne
    exact hno_adj y hadj
  have hconn : (fiberGraph A u (insert v (Set.range fun r i ↦ B i r))).Connected := by
    have hadj : (fiberGraph A u (insert v (Set.range fun r i ↦ B i r))).Adj
        ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ := by
      refine ⟨hp₁₂_ne, Or.inl (Set.mem_insert_iff.mpr (Or.inl ?_))⟩
      ext j
      fin_cases j <;> simp [p₁, p₂, v]
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨p₁, hp₁⟩⟩ }
    rcases hfiber_eq x.1 x.2 with hx1 | hx2 <;> rcases hfiber_eq y.1 y.2 with hy1 | hy2
    · obtain rfl : x = ⟨p₁, hp₁⟩ := Subtype.ext hx1
      obtain rfl : y = ⟨p₁, hp₁⟩ := Subtype.ext hy1
      exact SimpleGraph.Reachable.refl _
    · obtain rfl : x = ⟨p₁, hp₁⟩ := Subtype.ext hx1
      obtain rfl : y = ⟨p₂, hp₂⟩ := Subtype.ext hy2
      exact hadj.reachable
    · obtain rfl : x = ⟨p₂, hp₂⟩ := Subtype.ext hx2
      obtain rfl : y = ⟨p₁, hp₁⟩ := Subtype.ext hy1
      exact hadj.symm.reachable
    · obtain rfl : x = ⟨p₂, hp₂⟩ := Subtype.ext hx2
      obtain rfl : y = ⟨p₂, hp₂⟩ := Subtype.ext hy2
      exact SimpleGraph.Reachable.refl _
  exact ⟨hMin, hnot_mb, hconn⟩

end Papers.arxiv_2307_02428
