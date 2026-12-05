module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Polynomial.Thom.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for $\ell_0$-Low Rank Approximation (`arXiv:2311.00892`)

Shared mathematical definitions and carriers for the Lean 4 formalization of
Vincent Cohen-Addad, Chenglin Fan, Suprovat Ghoshal, Euiwoong Lee, Arnaud de Mesmay,
Alantha Newman, and Tony Chang Wang, *"A PTAS for $\ell_0$-Low Rank Approximation:
Solving Dense CSPs over Reals"* (`arXiv:2311.00892`).

## Main definitions

* `l0Error`, `l0Opt`: entrywise $\ell_0$ error of a rank-`≤ k` factorization `U * Wᵀ` and
  optimal $\ell_0$-low rank approximation cost (reusing `Matrix.diffCount` and `Matrix.rigidity`).
* `ProjectionConstraints`, `restrictedL0Opt`: Restricted $\ell_0$-LRA with row and column linear
  projection constraints (`main.tex` §3, L711).
* `agreementGraph`, `IsPieceRow`, `IsPieceCol`, `EdgeInPiece`, `Supercore`,
  `Supercore.IsSolution`, `Supercore.IsValidRowAlphabet`, `Supercore.IsValidColAlphabet`:
  bipartite agreement graph, pieces `P_{I,J}`, supercores, and candidate alphabets (`main.tex` §3).
* `LayerDecomposition`, `BlockStatus`, `classifyBlock`, `projectedSubspace`, `IsTauGoodLayer`:
  row/column layer decompositions, block classification, projected subspaces `T_{i,j}`, and
  `τ`-good sample sets (`main.tex` §4).
* `IsExactSetCover`, `ExactGapSetCoverFn`, `L0LRAInstance`, `encL0LRA`, `GapL0LRAFn`, `GapL0LRA`:
  gap promise problems for exact-yes Set Cover and $\ell_0$-LRA (`main.tex` §5).
* `ThomReal`, `ThomEncodedFactorization`: real Thom-encoding representations of algebraic real
  factorizations (`main.tex` §1 L214, §2 L599).
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Matrix
open scoped RealInnerProductSpace

/-! ### $\ell_0$-Low Rank Approximation objective and factorization equivalence -/

/-- Entrywise $\ell_0$ error between `A` and the rank-`≤ k` product `U * Wᵀ` (`main.tex` L250). -/
noncomputable def l0Error {nR nC k : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ)
    (U : Matrix (Fin nR) (Fin k) ℝ) (W : Matrix (Fin nC) (Fin k) ℝ) : ℕ :=
  Matrix.diffCount A (U * Wᵀ)

/-- Factor-form $\ell_0$ error on a submatrix `SR × SC` for row vectors `u` and column vectors
`w` in `Fin k → ℝ` (`main.tex` L1196). -/
noncomputable def submatrixL0Error {nR nC k : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ)
    (SR : Finset (Fin nR)) (SC : Finset (Fin nC))
    (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ) : ℕ :=
  {p : Fin nR × Fin nC | p.1 ∈ SR ∧ p.2 ∈ SC ∧ dotProduct (u p.1) (w p.2) ≠ A p.1 p.2}.ncard

/-- Optimal $\ell_0$-Low Rank Approximation cost for `A` and rank bound `k`, coinciding with
`Matrix.rigidity A k` (`main.tex` L199–200). -/
noncomputable abbrev l0Opt {nR nC : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ) (k : ℕ) : ℕ :=
  Matrix.rigidity A k

/-- `l0Error` counts entries `(i, j)` where `A i j ≠ (U i) ⬝ᵥ (W j)`. -/
theorem l0Error_eq_card_filter {nR nC k : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ)
    (U : Matrix (Fin nR) (Fin k) ℝ) (W : Matrix (Fin nC) (Fin k) ℝ)
    [DecidablePred fun p : Fin nR × Fin nC => A p.1 p.2 ≠ dotProduct (U p.1) (W p.2)] :
    l0Error A U W =
      (Finset.univ.filter fun p : Fin nR × Fin nC =>
        A p.1 p.2 ≠ dotProduct (U p.1) (W p.2)).card := by
  classical
  rw [l0Error, Matrix.diffCount_eq_card_filter]
  congr 1
  ext ⟨i, j⟩
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [Matrix.mul_apply, dotProduct]

/-- `submatrixL0Error` as a `Finset.filter` cardinality. -/
theorem submatrixL0Error_eq_card_filter {nR nC k : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ)
    (SR : Finset (Fin nR)) (SC : Finset (Fin nC))
    (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ)
    [DecidablePred fun p : Fin nR × Fin nC => dotProduct (u p.1) (w p.2) ≠ A p.1 p.2] :
    submatrixL0Error A SR SC u w =
      ((SR ×ˢ SC).filter fun p => dotProduct (u p.1) (w p.2) ≠ A p.1 p.2).card := by
  rw [submatrixL0Error, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨i, j⟩
  simp [and_assoc]

/-- On the full matrix `univ ×ˢ univ`, `submatrixL0Error` agrees with `l0Error`. -/
theorem submatrixL0Error_univ {nR nC k : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ)
    (U : Matrix (Fin nR) (Fin k) ℝ) (W : Matrix (Fin nC) (Fin k) ℝ) :
    submatrixL0Error A Finset.univ Finset.univ (fun i => U i) (fun j => W j) = l0Error A U W := by
  classical
  rw [submatrixL0Error_eq_card_filter, l0Error_eq_card_filter, Finset.univ_product_univ]
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]

/-- Every matrix `B` of rank at most `k` over a field factors as `U * Wᵀ` with `k` columns. -/
theorem exists_factorization_of_rank_le {m n K : Type*} [Finite m] [Fintype n] [Field K]
    {B : Matrix m n K} {k : ℕ} (hB : B.rank ≤ k) :
    ∃ (U : Matrix m (Fin k) K) (W : Matrix n (Fin k) K), B = U * Wᵀ := by
  classical
  have := Fintype.ofFinite m
  let L := B.mulVecLin
  have hfin : Module.finrank K (LinearMap.range L) ≤ k := hB
  let b := Module.finBasis K (LinearMap.range L)
  let r := Module.finrank K (LinearMap.range L)
  have hr : r ≤ k := hfin
  let U : Matrix m (Fin k) K := Matrix.of fun i t =>
    if ht : t.val < r then (b ⟨t.val, ht⟩ : LinearMap.range L).1 i else 0
  let W : Matrix n (Fin k) K := Matrix.of fun j t =>
    if ht : t.val < r then
      b.repr ⟨L (Pi.single j 1), LinearMap.mem_range_self L _⟩ ⟨t.val, ht⟩
    else 0
  refine ⟨U, W, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have hcol : L (Pi.single j 1) = fun i => B i j := by
    ext i
    simp [L, Matrix.mulVec_single]
  have hsum :
      ∑ t : Fin k, U i t * Wᵀ t j =
        ∑ s : Fin r, (b.repr ⟨L (Pi.single j 1), LinearMap.mem_range_self L _⟩ s) *
          (b s : LinearMap.range L).1 i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin k => t.val < r)]
    have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin k => ¬ t.val < r), U i t * Wᵀ t j = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hnt : ¬ t.val < r := (Finset.mem_filter.1 ht).2
      rw [Matrix.transpose_apply]
      dsimp only [U, Matrix.of_apply]
      simp only [hnt, ↓reduceDIte, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.1 ht).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ _ t₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro s _
      refine ⟨⟨s.val, lt_of_lt_of_le s.isLt hr⟩, ?_, by ext; rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, s.isLt⟩
    · intro t ht
      have hlt : t.val < r := (Finset.mem_filter.1 ht).2
      rw [Matrix.transpose_apply]
      dsimp only [U, W, Matrix.of_apply]
      simp only [hlt, ↓reduceDIte, mul_comm]
  rw [hsum]
  have hlin := b.sum_repr ⟨L (Pi.single j 1), LinearMap.mem_range_self L _⟩
  have heval : (∑ s : Fin r, (b.repr ⟨L (Pi.single j 1), LinearMap.mem_range_self L _⟩ s) *
      (b s : LinearMap.range L).1 i) = L (Pi.single j 1) i := by
    have h1 := congrArg (fun v : LinearMap.range L => v.1 i) hlin
    simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using h1
  rw [heval]
  exact congrFun hcol.symm i

/-- The rank of `U * Wᵀ` is at most `k`. -/
theorem rank_mul_transpose_le {m n K : Type*} [Fintype n] [Field K] {k : ℕ}
    (U : Matrix m (Fin k) K) (W : Matrix n (Fin k) K) :
    (U * Wᵀ).rank ≤ k :=
  (Matrix.rank_mul_le_right U Wᵀ).trans
    ((Matrix.rank_le_card_height Wᵀ).trans_eq (Fintype.card_fin k))

/-- `l0Opt A k` is bounded above by `l0Error A U W` for any `k`-column factors `U, W`. -/
theorem l0Opt_le_l0Error {nR nC k : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ)
    (U : Matrix (Fin nR) (Fin k) ℝ) (W : Matrix (Fin nC) (Fin k) ℝ) :
    l0Opt A k ≤ l0Error A U W :=
  Matrix.rigidity_le (rank_mul_transpose_le U W)

/-- Some factorization `U * Wᵀ` attains `l0Opt A k`. -/
theorem exists_l0Error_eq_l0Opt {nR nC : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ) (k : ℕ) :
    ∃ (U : Matrix (Fin nR) (Fin k) ℝ) (W : Matrix (Fin nC) (Fin k) ℝ),
      l0Error A U W = l0Opt A k := by
  obtain ⟨B, hBrank, hBerr⟩ := Matrix.exists_rigidity_eq A k
  obtain ⟨U, W, rfl⟩ := exists_factorization_of_rank_le hBrank
  exact ⟨U, W, hBerr⟩

/-! ### Restricted $\ell_0$-Low Rank Approximation (`main.tex` L711, L1179) -/

/-- Linear projection constraints on rows and columns for Restricted $\ell_0$-LRA
(`main.tex` L711, L1179): `P_R *ᵥ u_i = a_i` and `P_C *ᵥ w_j = b_j`. -/
@[ext]
structure ProjectionConstraints (nR nC k tR tC : ℕ) where
  /-- Row projection matrix `P_R ∈ ℝ^{t_R × k}`. -/
  rowProj : Matrix (Fin tR) (Fin k) ℝ
  /-- Column projection matrix `P_C ∈ ℝ^{t_C × k}`. -/
  colProj : Matrix (Fin tC) (Fin k) ℝ
  /-- Target vectors `a_i ∈ ℝ^{t_R}` for rows. -/
  rowTarget : Fin nR → Fin tR → ℝ
  /-- Target vectors `b_j ∈ ℝ^{t_C}` for columns. -/
  colTarget : Fin nC → Fin tC → ℝ

/-- A row vector `u` satisfies the projection constraint for row `i`. -/
def ProjectionConstraints.SatisfiesRow {nR nC k tR tC : ℕ}
    (pc : ProjectionConstraints nR nC k tR tC) (i : Fin nR) (u : Fin k → ℝ) : Prop :=
  pc.rowProj.mulVec u = pc.rowTarget i

/-- Characterization of `ProjectionConstraints.SatisfiesRow`. -/
theorem ProjectionConstraints.satisfiesRow_iff {nR nC k tR tC : ℕ}
    {pc : ProjectionConstraints nR nC k tR tC} {i : Fin nR} {u : Fin k → ℝ} :
    pc.SatisfiesRow i u ↔ pc.rowProj.mulVec u = pc.rowTarget i := Iff.rfl

/-- A column vector `w` satisfies the projection constraint for column `j`. -/
def ProjectionConstraints.SatisfiesCol {nR nC k tR tC : ℕ}
    (pc : ProjectionConstraints nR nC k tR tC) (j : Fin nC) (w : Fin k → ℝ) : Prop :=
  pc.colProj.mulVec w = pc.colTarget j

/-- Characterization of `ProjectionConstraints.SatisfiesCol`. -/
theorem ProjectionConstraints.satisfiesCol_iff {nR nC k tR tC : ℕ}
    {pc : ProjectionConstraints nR nC k tR tC} {j : Fin nC} {w : Fin k → ℝ} :
    pc.SatisfiesCol j w ↔ pc.colProj.mulVec w = pc.colTarget j := Iff.rfl

/-- Feasibility of projection constraints on a submatrix `SR × SC`. -/
def ProjectionConstraints.FeasibleOn {nR nC k tR tC : ℕ}
    (pc : ProjectionConstraints nR nC k tR tC)
    (SR : Finset (Fin nR)) (SC : Finset (Fin nC)) : Prop :=
  (∀ i ∈ SR, ∃ u : Fin k → ℝ, pc.SatisfiesRow i u) ∧
    (∀ j ∈ SC, ∃ w : Fin k → ℝ, pc.SatisfiesCol j w)

/-- Characterization of `ProjectionConstraints.FeasibleOn`. -/
theorem ProjectionConstraints.feasibleOn_iff {nR nC k tR tC : ℕ}
    {pc : ProjectionConstraints nR nC k tR tC} {SR : Finset (Fin nR)} {SC : Finset (Fin nC)} :
    pc.FeasibleOn SR SC ↔
      (∀ i ∈ SR, ∃ u : Fin k → ℝ, pc.SatisfiesRow i u) ∧
        (∀ j ∈ SC, ∃ w : Fin k → ℝ, pc.SatisfiesCol j w) := Iff.rfl

/-- Trivial (unconstrained) projection constraints (`tR = tC = 0`) recovering standard
$\ell_0$-LRA (`main.tex` L728). -/
def ProjectionConstraints.trivial (nR nC k : ℕ) : ProjectionConstraints nR nC k 0 0 where
  rowProj := Matrix.of fun i _ => Fin.elim0 i
  colProj := Matrix.of fun j _ => Fin.elim0 j
  rowTarget := fun _ i => Fin.elim0 i
  colTarget := fun _ j => Fin.elim0 j

/-- Trivial projection constraints are satisfied by every row and column vector. -/
theorem ProjectionConstraints.trivial_feasibleOn (nR nC k : ℕ)
    (SR : Finset (Fin nR)) (SC : Finset (Fin nC)) :
    (ProjectionConstraints.trivial nR nC k).FeasibleOn SR SC :=
  ⟨fun _ _ => ⟨0, funext fun i => Fin.elim0 i⟩,
   fun _ _ => ⟨0, funext fun j => Fin.elim0 j⟩⟩

/-- Optimal $\ell_0$-error of Restricted $\ell_0$-LRA on a submatrix `SR × SC`
(`main.tex` L719, L1198). -/
noncomputable def restrictedL0Opt {nR nC k tR tC : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℝ) (pc : ProjectionConstraints nR nC k tR tC)
    (SR : Finset (Fin nR)) (SC : Finset (Fin nC)) : ℕ :=
  sInf {e : ℕ | ∃ (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ),
    (∀ i ∈ SR, pc.SatisfiesRow i (u i)) ∧
    (∀ j ∈ SC, pc.SatisfiesCol j (w j)) ∧
    submatrixL0Error A SR SC u w = e}

/-- Every feasible restricted solution bounds `restrictedL0Opt` from above. -/
theorem restrictedL0Opt_le {nR nC k tR tC : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℝ) (pc : ProjectionConstraints nR nC k tR tC)
    (SR : Finset (Fin nR)) (SC : Finset (Fin nC))
    (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ)
    (hu : ∀ i ∈ SR, pc.SatisfiesRow i (u i)) (hw : ∀ j ∈ SC, pc.SatisfiesCol j (w j)) :
    restrictedL0Opt A pc SR SC ≤ submatrixL0Error A SR SC u w :=
  Nat.sInf_le ⟨u, w, hu, hw, rfl⟩

/-- When `pc` is feasible on `SR × SC`, some feasible solution attains `restrictedL0Opt`. -/
theorem exists_restrictedL0Opt_eq {nR nC k tR tC : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℝ) (pc : ProjectionConstraints nR nC k tR tC)
    (SR : Finset (Fin nR)) (SC : Finset (Fin nC)) (hfeas : pc.FeasibleOn SR SC) :
    ∃ (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ),
      (∀ i ∈ SR, pc.SatisfiesRow i (u i)) ∧
      (∀ j ∈ SC, pc.SatisfiesCol j (w j)) ∧
      submatrixL0Error A SR SC u w = restrictedL0Opt A pc SR SC := by
  classical
  have hne : {e : ℕ | ∃ (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ),
      (∀ i ∈ SR, pc.SatisfiesRow i (u i)) ∧ (∀ j ∈ SC, pc.SatisfiesCol j (w j)) ∧
      submatrixL0Error A SR SC u w = e}.Nonempty := by
    let u₀ : Fin nR → Fin k → ℝ := fun i =>
      if hi : i ∈ SR then Classical.choose (hfeas.1 i hi) else 0
    let w₀ : Fin nC → Fin k → ℝ := fun j =>
      if hj : j ∈ SC then Classical.choose (hfeas.2 j hj) else 0
    refine ⟨submatrixL0Error A SR SC u₀ w₀, u₀, w₀, ?_, ?_, rfl⟩
    · intro i hi; simp [u₀, hi, Classical.choose_spec (hfeas.1 i hi)]
    · intro j hj; simp [w₀, hj, Classical.choose_spec (hfeas.2 j hj)]
  exact Nat.sInf_mem hne

/-- On the full matrix with trivial projection constraints, `restrictedL0Opt` equals `l0Opt`. -/
theorem restrictedL0Opt_trivial_univ {nR nC k : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ) :
    restrictedL0Opt A (ProjectionConstraints.trivial nR nC k) Finset.univ Finset.univ =
      l0Opt A k := by
  apply le_antisymm
  · obtain ⟨U, W, hUW⟩ := exists_l0Error_eq_l0Opt A k
    calc restrictedL0Opt A (ProjectionConstraints.trivial nR nC k) Finset.univ Finset.univ
        ≤ submatrixL0Error A Finset.univ Finset.univ (fun i => U i) (fun j => W j) :=
          restrictedL0Opt_le A _ _ _ (fun i => U i) (fun j => W j)
            (fun _ _ => funext fun i => Fin.elim0 i)
            (fun _ _ => funext fun j => Fin.elim0 j)
      _ = l0Opt A k := by rw [submatrixL0Error_univ, hUW]
  · obtain ⟨u, w, -, -, herr⟩ := exists_restrictedL0Opt_eq A
      (ProjectionConstraints.trivial nR nC k) Finset.univ Finset.univ
      (ProjectionConstraints.trivial_feasibleOn nR nC k _ _)
    rw [← herr]
    have heq : submatrixL0Error A Finset.univ Finset.univ u w =
        submatrixL0Error A Finset.univ Finset.univ (fun i => Matrix.of u i)
          (fun j => Matrix.of w j) := rfl
    rw [heq, submatrixL0Error_univ]
    exact l0Opt_le_l0Error A (Matrix.of u) (Matrix.of w)

/-! ### Bipartite agreement graph, pieces, and supercores (`main.tex` §3) -/

/-- The bipartite agreement graph `G(A, u, w)` restricted to `SR × SC`: edges `(i, j)` where
`u i ⬝ᵥ w j = A i j` (`main.tex` L735). -/
noncomputable def agreementGraph {nR nC k : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ)
    (SR : Finset (Fin nR)) (SC : Finset (Fin nC))
    (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ) : Finset (Fin nR × Fin nC) := by
  classical
  exact (SR ×ˢ SC).filter fun p => dotProduct (u p.1) (w p.2) = A p.1 p.2

/-- Membership characterization for `agreementGraph`. -/
theorem mem_agreementGraph {nR nC k : ℕ} {A : Matrix (Fin nR) (Fin nC) ℝ}
    {SR : Finset (Fin nR)} {SC : Finset (Fin nC)}
    {u : Fin nR → Fin k → ℝ} {w : Fin nC → Fin k → ℝ} {p : Fin nR × Fin nC} :
    p ∈ agreementGraph A SR SC u w ↔
      p.1 ∈ SR ∧ p.2 ∈ SC ∧ dotProduct (u p.1) (w p.2) = A p.1 p.2 := by
  classical
  simp [agreementGraph, and_assoc]

/-- Complementarity between `agreementGraph` and `submatrixL0Error`. -/
theorem card_agreementGraph_add_submatrixL0Error {nR nC k : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℝ) (SR : Finset (Fin nR)) (SC : Finset (Fin nC))
    (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ) :
    (agreementGraph A SR SC u w).card + submatrixL0Error A SR SC u w = SR.card * SC.card := by
  classical
  rw [submatrixL0Error_eq_card_filter]
  have heq : agreementGraph A SR SC u w =
      (SR ×ˢ SC).filter fun p => dotProduct (u p.1) (w p.2) = A p.1 p.2 := by
    ext p
    simp [mem_agreementGraph, and_assoc]
  rw [heq]
  simpa only [Finset.card_product] using
    Finset.card_filter_add_card_filter_not (s := SR ×ˢ SC)
      (p := fun p => dotProduct (u p.1) (w p.2) = A p.1 p.2)

/-- Linear independence of a finite subset of vectors indexed by `I`. -/
def IsIndepSubset {ι : Type*} {k : ℕ} (v : ι → Fin k → ℝ) (I : Finset ι) : Prop :=
  LinearIndependent ℝ (fun i : I => v i.1)

/-- Characterization of `IsIndepSubset`. -/
theorem isIndepSubset_iff {ι : Type*} {k : ℕ} {v : ι → Fin k → ℝ} {I : Finset ι} :
    IsIndepSubset v I ↔ LinearIndependent ℝ (fun i : I => v i.1) := Iff.rfl

/-- Membership in the real linear span of `{v i | i ∈ I}`. -/
def MemSpanSubset {ι : Type*} {k : ℕ} (v : ι → Fin k → ℝ) (I : Finset ι) (x : Fin k → ℝ) : Prop :=
  x ∈ Submodule.span ℝ (v '' (I : Set ι))

/-- Characterization of `MemSpanSubset`. -/
theorem memSpanSubset_iff {ι : Type*} {k : ℕ} {v : ι → Fin k → ℝ} {I : Finset ι}
    {x : Fin k → ℝ} :
    MemSpanSubset v I x ↔ x ∈ Submodule.span ℝ (v '' (I : Set ι)) := Iff.rfl

/-- Row set of piece `P_{I, J}`: rows belonging to `span(u(I))` and adjacent in `G` to every
column in `J` (`main.tex` L748). -/
def IsPieceRow {nR nC k : ℕ} (G : Finset (Fin nR × Fin nC))
    (u : Fin nR → Fin k → ℝ) (I : Finset (Fin nR)) (J : Finset (Fin nC)) (i : Fin nR) : Prop :=
  MemSpanSubset u I (u i) ∧ ∀ j ∈ J, (i, j) ∈ G

/-- Characterization of `IsPieceRow`. -/
theorem isPieceRow_iff {nR nC k : ℕ} {G : Finset (Fin nR × Fin nC)}
    {u : Fin nR → Fin k → ℝ} {I : Finset (Fin nR)} {J : Finset (Fin nC)} {i : Fin nR} :
    IsPieceRow G u I J i ↔ MemSpanSubset u I (u i) ∧ ∀ j ∈ J, (i, j) ∈ G := Iff.rfl

/-- Column set of piece `P_{I, J}`: columns belonging to `span(w(J))` and adjacent in `G` to every
row in `I` (`main.tex` L748). -/
def IsPieceCol {nR nC k : ℕ} (G : Finset (Fin nR × Fin nC))
    (w : Fin nC → Fin k → ℝ) (I : Finset (Fin nR)) (J : Finset (Fin nC)) (j : Fin nC) : Prop :=
  MemSpanSubset w J (w j) ∧ ∀ i ∈ I, (i, j) ∈ G

/-- Characterization of `IsPieceCol`. -/
theorem isPieceCol_iff {nR nC k : ℕ} {G : Finset (Fin nR × Fin nC)}
    {w : Fin nC → Fin k → ℝ} {I : Finset (Fin nR)} {J : Finset (Fin nC)} {j : Fin nC} :
    IsPieceCol G w I J j ↔ MemSpanSubset w J (w j) ∧ ∀ i ∈ I, (i, j) ∈ G := Iff.rfl

/-- An edge `(i, j) ∈ G` belongs to piece `P_{I, J}` generated by core `(R_S, C_S)` when `I` and
`J` are linearly independent, `I ×ˢ J ⊆ G`, `i` is a piece row, and `j` is a piece column
(`main.tex` L746–748). -/
def EdgeInPiece {nR nC k : ℕ} (G : Finset (Fin nR × Fin nC))
    (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ)
    (I : Finset (Fin nR)) (J : Finset (Fin nC)) (e : Fin nR × Fin nC) : Prop :=
  IsIndepSubset u I ∧ IsIndepSubset w J ∧ I ×ˢ J ⊆ G ∧
    IsPieceRow G u I J e.1 ∧ IsPieceCol G w I J e.2 ∧ e ∈ G

/-- Characterization of `EdgeInPiece`. -/
theorem edgeInPiece_iff {nR nC k : ℕ} {G : Finset (Fin nR × Fin nC)}
    {u : Fin nR → Fin k → ℝ} {w : Fin nC → Fin k → ℝ}
    {I : Finset (Fin nR)} {J : Finset (Fin nC)} {e : Fin nR × Fin nC} :
    EdgeInPiece G u w I J e ↔
      IsIndepSubset u I ∧ IsIndepSubset w J ∧ I ×ˢ J ⊆ G ∧
        IsPieceRow G u I J e.1 ∧ IsPieceCol G w I J e.2 ∧ e ∈ G := Iff.rfl

/-- A supercore tuple `sc = (R_S, C_S, E, M_R, M_C)` enumerated in Step (1) of Figure 2
(`main.tex` L651, L714), where `indepR` and `indepC` encode the independent-set families of
rank-`≤ k` matroids on `R_S` and `C_S`. -/
@[ext]
structure Supercore (nR nC : ℕ) where
  /-- Subset of row indices `R_S`. -/
  rows : Finset (Fin nR)
  /-- Subset of column indices `C_S`. -/
  cols : Finset (Fin nC)
  /-- Bipartite edge set `E ⊆ R_S × C_S`. -/
  edges : Finset (Fin nR × Fin nC)
  /-- Independent sets of `M_{R_S}` (subsets of `R_S`). -/
  indepR : Finset (Finset (Fin nR))
  /-- Independent sets of `M_{C_S}` (subsets of `C_S`). -/
  indepC : Finset (Finset (Fin nC))
  /-- Edges lie inside `R_S × C_S`. -/
  edges_subset : edges ⊆ rows ×ˢ cols
  /-- Independent row sets lie inside `R_S`. -/
  indepR_subset : ∀ I ∈ indepR, I ⊆ rows
  /-- Independent column sets lie inside `C_S`. -/
  indepC_subset : ∀ J ∈ indepC, J ⊆ cols

/-- A pair `(uS, wS)` is a solution to the supercore polynomial system `Ξ_1(sc)` in Step (1)(a) of
Figure 2 (`main.tex` L654–665): it matches `A` on `E`, realizes the exact linear-independence
matroids `indepR` and `indepC` on `R_S` and `C_S`, and satisfies the projection constraints. -/
def Supercore.IsSolution {nR nC k tR tC : ℕ} (sc : Supercore nR nC)
    (A : Matrix (Fin nR) (Fin nC) ℝ) (pc : ProjectionConstraints nR nC k tR tC)
    (uS : Fin nR → Fin k → ℝ) (wS : Fin nC → Fin k → ℝ) : Prop :=
  (∀ p ∈ sc.edges, dotProduct (uS p.1) (wS p.2) = A p.1 p.2) ∧
  (∀ I ⊆ sc.rows, IsIndepSubset uS I ↔ I ∈ sc.indepR) ∧
  (∀ J ⊆ sc.cols, IsIndepSubset wS J ↔ J ∈ sc.indepC) ∧
  (∀ i ∈ sc.rows, pc.SatisfiesRow i (uS i)) ∧
  (∀ j ∈ sc.cols, pc.SatisfiesCol j (wS j))

/-- Characterization of `Supercore.IsSolution`. -/
theorem Supercore.isSolution_iff {nR nC k tR tC : ℕ} {sc : Supercore nR nC}
    {A : Matrix (Fin nR) (Fin nC) ℝ} {pc : ProjectionConstraints nR nC k tR tC}
    {uS : Fin nR → Fin k → ℝ} {wS : Fin nC → Fin k → ℝ} :
    sc.IsSolution A pc uS wS ↔
      (∀ p ∈ sc.edges, dotProduct (uS p.1) (wS p.2) = A p.1 p.2) ∧
      (∀ I ⊆ sc.rows, IsIndepSubset uS I ↔ I ∈ sc.indepR) ∧
      (∀ J ⊆ sc.cols, IsIndepSubset wS J ↔ J ∈ sc.indepC) ∧
      (∀ i ∈ sc.rows, pc.SatisfiesRow i (uS i)) ∧
      (∀ j ∈ sc.cols, pc.SatisfiesCol j (wS j)) := Iff.rfl

/-- The linear constraints on a row vector `x ∈ ℝ^k` induced by a family `ΦR ⊆ M_{R_S}` of
independent row sets and `ΦC ⊆ M_{C_S}` of independent column sets in Step (1)(c) of Figure 2
(`main.tex` L669–680). -/
def Supercore.SatisfiesRowConstraints {nR nC k tR tC : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℝ) (pc : ProjectionConstraints nR nC k tR tC)
    (uS : Fin nR → Fin k → ℝ) (wS : Fin nC → Fin k → ℝ)
    (i : Fin nR) (ΦR : Finset (Finset (Fin nR))) (ΦC : Finset (Finset (Fin nC)))
    (x : Fin k → ℝ) : Prop :=
  pc.SatisfiesRow i x ∧
  (∀ I ∈ ΦR, MemSpanSubset uS I x) ∧
  (∀ J ∈ ΦC, ∀ j ∈ J, dotProduct x (wS j) = A i j)

/-- Characterization of `Supercore.SatisfiesRowConstraints`. -/
theorem Supercore.satisfiesRowConstraints_iff {nR nC k tR tC : ℕ}
    {A : Matrix (Fin nR) (Fin nC) ℝ} {pc : ProjectionConstraints nR nC k tR tC}
    {uS : Fin nR → Fin k → ℝ} {wS : Fin nC → Fin k → ℝ}
    {i : Fin nR} {ΦR : Finset (Finset (Fin nR))} {ΦC : Finset (Finset (Fin nC))}
    {x : Fin k → ℝ} :
    Supercore.SatisfiesRowConstraints A pc uS wS i ΦR ΦC x ↔
      pc.SatisfiesRow i x ∧
      (∀ I ∈ ΦR, MemSpanSubset uS I x) ∧
      (∀ J ∈ ΦC, ∀ j ∈ J, dotProduct x (wS j) = A i j) := Iff.rfl

/-- The linear constraints on a column vector `y ∈ ℝ^k` induced by `(ΦR, ΦC)` in Step (1)(d) of
Figure 2 (`main.tex` L682). -/
def Supercore.SatisfiesColConstraints {nR nC k tR tC : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℝ) (pc : ProjectionConstraints nR nC k tR tC)
    (uS : Fin nR → Fin k → ℝ) (wS : Fin nC → Fin k → ℝ)
    (j : Fin nC) (ΦR : Finset (Finset (Fin nR))) (ΦC : Finset (Finset (Fin nC)))
    (y : Fin k → ℝ) : Prop :=
  pc.SatisfiesCol j y ∧
  (∀ J ∈ ΦC, MemSpanSubset wS J y) ∧
  (∀ I ∈ ΦR, ∀ i ∈ I, dotProduct (uS i) y = A i j)

/-- Characterization of `Supercore.SatisfiesColConstraints`. -/
theorem Supercore.satisfiesColConstraints_iff {nR nC k tR tC : ℕ}
    {A : Matrix (Fin nR) (Fin nC) ℝ} {pc : ProjectionConstraints nR nC k tR tC}
    {uS : Fin nR → Fin k → ℝ} {wS : Fin nC → Fin k → ℝ}
    {j : Fin nC} {ΦR : Finset (Finset (Fin nR))} {ΦC : Finset (Finset (Fin nC))}
    {y : Fin k → ℝ} :
    Supercore.SatisfiesColConstraints A pc uS wS j ΦR ΦC y ↔
      pc.SatisfiesCol j y ∧
      (∀ J ∈ ΦC, MemSpanSubset wS J y) ∧
      (∀ I ∈ ΦR, ∀ i ∈ I, dotProduct (uS i) y = A i j) := Iff.rfl

/-- A valid alphabet assignment for rows in Step (1)(c) of Figure 2 (`main.tex` L680): for every
row `i` and every `(ΦR, ΦC)` with `ΦR ⊆ M_{R_S}`, `ΦC ⊆ M_{C_S}`, `|ΦR| + |ΦC| ≤ 2 k`, if
the induced linear system is consistent, `αR i` contains at least one solution (and every vector in
`αR i` satisfies `pc.SatisfiesRow i`). For `i ∈ R_S`, `αR i` contains `uS i`. -/
def Supercore.IsValidRowAlphabet {nR nC k tR tC : ℕ} (sc : Supercore nR nC)
    (A : Matrix (Fin nR) (Fin nC) ℝ) (pc : ProjectionConstraints nR nC k tR tC)
    (uS : Fin nR → Fin k → ℝ) (wS : Fin nC → Fin k → ℝ)
    (αR : Fin nR → Finset (Fin k → ℝ)) : Prop :=
  (∀ i, ∀ x ∈ αR i, pc.SatisfiesRow i x) ∧
  (∀ i ∈ sc.rows, uS i ∈ αR i) ∧
  (∀ i, ∀ ΦR ⊆ sc.indepR, ∀ ΦC ⊆ sc.indepC, ΦR.card + ΦC.card ≤ 2 * k →
    (∃ x, Supercore.SatisfiesRowConstraints A pc uS wS i ΦR ΦC x) →
    ∃ x ∈ αR i, Supercore.SatisfiesRowConstraints A pc uS wS i ΦR ΦC x)

/-- Characterization of `Supercore.IsValidRowAlphabet`. -/
theorem Supercore.isValidRowAlphabet_iff {nR nC k tR tC : ℕ} {sc : Supercore nR nC}
    {A : Matrix (Fin nR) (Fin nC) ℝ} {pc : ProjectionConstraints nR nC k tR tC}
    {uS : Fin nR → Fin k → ℝ} {wS : Fin nC → Fin k → ℝ}
    {αR : Fin nR → Finset (Fin k → ℝ)} :
    sc.IsValidRowAlphabet A pc uS wS αR ↔
      (∀ i, ∀ x ∈ αR i, pc.SatisfiesRow i x) ∧
      (∀ i ∈ sc.rows, uS i ∈ αR i) ∧
      (∀ i, ∀ ΦR ⊆ sc.indepR, ∀ ΦC ⊆ sc.indepC, ΦR.card + ΦC.card ≤ 2 * k →
        (∃ x, Supercore.SatisfiesRowConstraints A pc uS wS i ΦR ΦC x) →
        ∃ x ∈ αR i, Supercore.SatisfiesRowConstraints A pc uS wS i ΦR ΦC x) := Iff.rfl

/-- Symmetric valid alphabet assignment for columns in Step (1)(d) of Figure 2 (`main.tex` L682). -/
def Supercore.IsValidColAlphabet {nR nC k tR tC : ℕ} (sc : Supercore nR nC)
    (A : Matrix (Fin nR) (Fin nC) ℝ) (pc : ProjectionConstraints nR nC k tR tC)
    (uS : Fin nR → Fin k → ℝ) (wS : Fin nC → Fin k → ℝ)
    (αC : Fin nC → Finset (Fin k → ℝ)) : Prop :=
  (∀ j, ∀ y ∈ αC j, pc.SatisfiesCol j y) ∧
  (∀ j ∈ sc.cols, wS j ∈ αC j) ∧
  (∀ j, ∀ ΦR ⊆ sc.indepR, ∀ ΦC ⊆ sc.indepC, ΦR.card + ΦC.card ≤ 2 * k →
    (∃ y, Supercore.SatisfiesColConstraints A pc uS wS j ΦR ΦC y) →
    ∃ y ∈ αC j, Supercore.SatisfiesColConstraints A pc uS wS j ΦR ΦC y)

/-- Characterization of `Supercore.IsValidColAlphabet`. -/
theorem Supercore.isValidColAlphabet_iff {nR nC k tR tC : ℕ} {sc : Supercore nR nC}
    {A : Matrix (Fin nR) (Fin nC) ℝ} {pc : ProjectionConstraints nR nC k tR tC}
    {uS : Fin nR → Fin k → ℝ} {wS : Fin nC → Fin k → ℝ}
    {αC : Fin nC → Finset (Fin k → ℝ)} :
    sc.IsValidColAlphabet A pc uS wS αC ↔
      (∀ j, ∀ y ∈ αC j, pc.SatisfiesCol j y) ∧
      (∀ j ∈ sc.cols, wS j ∈ αC j) ∧
      (∀ j, ∀ ΦR ⊆ sc.indepR, ∀ ΦC ⊆ sc.indepC, ΦR.card + ΦC.card ≤ 2 * k →
        (∃ y, Supercore.SatisfiesColConstraints A pc uS wS j ΦR ΦC y) →
        ∃ y ∈ αC j, Supercore.SatisfiesColConstraints A pc uS wS j ΦR ΦC y) := Iff.rfl

/-! ### Layer decompositions, blocks, and `τ`-good samples (`main.tex` §4) -/

/-- A layer decomposition of `n` vectors `v : Fin n → EuclideanSpace ℝ (Fin k)` into `ℓ` layers
satisfying Layer Properties (i)–(iii) with parameter `δ₀` (`main.tex` L868–875). Here `layer j`
is the `j`-th layer (`0 ≤ j < ℓ`) and `subspace j` is `T_j`. -/
structure LayerDecomposition {n k : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin k))
    (δ₀ : ℝ) (ℓ : ℕ) where
  /-- The partition blocks `N_0, ..., N_{ℓ-1}` of `Fin n`. -/
  layer : Fin ℓ → Finset (Fin n)
  /-- Nested subspaces `T_0 ⊂neq T_1 ⊂neq ... ⊂neq T_{ℓ-1}` of `ℝ^k`. -/
  subspace : Fin ℓ → Submodule ℝ (EuclideanSpace ℝ (Fin k))
  /-- Every layer is nonempty. -/
  nonempty : ∀ j, (layer j).Nonempty
  /-- Layers are pairwise disjoint. -/
  disjoint : Pairwise fun j₁ j₂ => Disjoint (layer j₁) (layer j₂)
  /-- Layers cover `Fin n`. -/
  cover : Finset.univ.biUnion layer = Finset.univ
  /-- Geometric size decay: `|N_j| ≤ (2 k δ₀) |N_{j-1}|` (`main.tex` L872). -/
  decay : ∀ (j : Fin ℓ) (hj : j.val + 1 < ℓ),
    ((layer ⟨j.val + 1, hj⟩).card : ℝ) ≤ (2 * (k : ℝ) * δ₀) * (layer j).card
  /-- Monotonicity of subspaces: `T_i ≤ T_j` for `i ≤ j`. -/
  subspace_mono : Monotone subspace
  /-- Containment: every vector in `layer j` lies in `subspace j`. -/
  mem_subspace : ∀ j, ∀ q ∈ layer j, v q ∈ subspace j
  /-- Strict exclusion from previous layer subspace: `v q ∉ T_{j-1}` for `j > 0`. -/
  notMem_prev : ∀ (j : Fin ℓ) (hj : 0 < j.val), ∀ q ∈ layer j,
    v q ∉ subspace ⟨j.val - 1, by omega⟩
  /-- Fullness: no proper subspace `T' ⊂neq T_j` (containing `T_{j-1}` when `j > 0`) contains
  strictly more than `(1 - δ₀) |N_j|` vectors of `layer j` (`main.tex` L874). -/
  full : ∀ (j : Fin ℓ) (T' : Submodule ℝ (EuclideanSpace ℝ (Fin k))),
    T' < subspace j →
    (∀ (hj : 0 < j.val), subspace ⟨j.val - 1, by omega⟩ ≤ T') →
    (({q : Fin n | q ∈ layer j ∧ v q ∈ T'}.ncard : ℕ) : ℝ) ≤ (1 - δ₀) * (layer j).card

/-- `T_{i, j}`: the orthogonal projection of subspace `TJ` onto subspace `TI` (`main.tex` L987). -/
noncomputable def projectedSubspace {k : ℕ}
    (TI TJ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
  TJ.map TI.starProjection.toLinearMap

/-- Membership in `projectedSubspace TI TJ`. -/
theorem mem_projectedSubspace_iff {k : ℕ}
    {TI TJ : Submodule ℝ (EuclideanSpace ℝ (Fin k))}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ projectedSubspace TI TJ ↔ ∃ y ∈ TJ, TI.starProjection y = x := Iff.rfl

/-- `projectedSubspace TI TJ` is contained in `TI`. -/
theorem projectedSubspace_le_left {k : ℕ}
    (TI TJ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    projectedSubspace TI TJ ≤ TI := by
  rintro x ⟨y, -, rfl⟩
  exact Submodule.starProjection_apply_mem TI y

/-- Block classification into clean, half-clean, and dirty relative to `opt` and `ε₁`
(`main.tex` L913). -/
inductive BlockStatus where
  /-- `|I_i| |J_j| > OPT / ε₁`. -/
  | clean
  /-- `ε₁ OPT ≤ |I_i| |J_j| ≤ OPT / ε₁`. -/
  | halfClean
  /-- `|I_i| |J_j| < ε₁ OPT`. -/
  | dirty
  deriving DecidableEq, Repr

/-- Classify a block of size `sz` relative to `opt` and `ε₁ > 0` (`main.tex` L913). -/
noncomputable def classifyBlock (opt ε₁ : ℝ) (sz : ℕ) : BlockStatus := by
  classical
  exact if opt / ε₁ < (sz : ℝ) then .clean
    else if (sz : ℝ) < ε₁ * opt then .dirty
    else .halfClean

/-- Characterization of clean blocks (`|B| > OPT / ε₁`). -/
theorem classifyBlock_eq_clean_iff {opt ε₁ : ℝ} {sz : ℕ} :
    classifyBlock opt ε₁ sz = .clean ↔ opt / ε₁ < (sz : ℝ) := by
  classical
  unfold classifyBlock
  split_ifs <;> simp_all

/-- Characterization of dirty blocks (`|B| ≤ OPT / ε₁` and `|B| < ε₁ OPT`). -/
theorem classifyBlock_eq_dirty_iff {opt ε₁ : ℝ} {sz : ℕ} :
    classifyBlock opt ε₁ sz = .dirty ↔ ¬ (opt / ε₁ < (sz : ℝ)) ∧ (sz : ℝ) < ε₁ * opt := by
  classical
  unfold classifyBlock
  split_ifs <;> simp_all

/-- Characterization of half-clean blocks (`ε₁ OPT ≤ |B| ≤ OPT / ε₁`). -/
theorem classifyBlock_eq_halfClean_iff {opt ε₁ : ℝ} {sz : ℕ} :
    classifyBlock opt ε₁ sz = .halfClean ↔
      (sz : ℝ) ≤ opt / ε₁ ∧ ε₁ * opt ≤ (sz : ℝ) := by
  classical
  unfold classifyBlock
  split_ifs with h1 h2
  · simp [not_le.2 h1]
  · simp [not_le.2 h2]
  · simp [not_lt.1 h1, not_lt.1 h2]

/-- A sample sequence `s : Fin t → Fin n` from layer `N` is `τ`-good for affine subspaces when for
every affine subspace `A` of `ℝ^k`, the empirical frequency in `s` is within `τ` of the true
fraction in `N` (`main.tex` L953–961). -/
def IsTauGoodLayer {n k t : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin k))
    (N : Finset (Fin n)) (τ : ℝ) (s : Fin t → Fin n) : Prop :=
  ∀ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k)),
    |((({q : Fin n | q ∈ N ∧ v q ∈ A}.ncard : ℕ) : ℝ) / N.card) -
      ((({p : Fin t | v (s p) ∈ A}.ncard : ℕ) : ℝ) / t)| ≤ τ

/-- Characterization of `IsTauGoodLayer`. -/
theorem isTauGoodLayer_iff {n k t : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin k)}
    {N : Finset (Fin n)} {τ : ℝ} {s : Fin t → Fin n} :
    IsTauGoodLayer v N τ s ↔
      ∀ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k)),
        |((({q : Fin n | q ∈ N ∧ v q ∈ A}.ncard : ℕ) : ℝ) / N.card) -
          ((({p : Fin t | v (s p) ∈ A}.ncard : ℕ) : ℝ) / t)| ≤ τ := Iff.rfl

/-! ### Exact-Yes Set Cover and $\ell_0$-LRA Gap Promise Problems (`main.tex` §5) -/

/-- A selection of set indices `C` is an **exact cover** of `S : SetSystem` when every element of
`S.ground` belongs to `S.sets[i]` for **exactly one** `i ∈ C` (`main.tex` L1487). -/
def IsExactSetCover (S : Cslib.Complexity.SetSystem)
    (C : Finset (Fin S.sets.length)) : Prop :=
  ∀ u ∈ S.ground, ∃! i, i ∈ C ∧ u ∈ S.sets[i]

/-- Characterization of `IsExactSetCover`. -/
theorem isExactSetCover_iff {S : Cslib.Complexity.SetSystem}
    {C : Finset (Fin S.sets.length)} :
    IsExactSetCover S C ↔ ∀ u ∈ S.ground, ∃! i, i ∈ C ∧ u ∈ S.sets[i] := Iff.rfl

/-- Every exact cover is a valid cover. -/
theorem IsExactSetCover.isCover {S : Cslib.Complexity.SetSystem}
    {C : Finset (Fin S.sets.length)} (hC : IsExactSetCover S C) :
    S.IsCover C := fun u hu => by
  obtain ⟨i, ⟨hiC, hui⟩, -⟩ := hC u hu
  exact ⟨i, hiC, hui⟩

/-- Exact-Yes / `r`-Gap Set Cover promise problem (`main.tex` L1484–1490):
- Yes instances have an exact cover of size at most `ℓ`;
- No instances are coverable and have `r S * ℓ ≤ optCoverSize S` with `ℓ < r S * ℓ`. -/
noncomputable def ExactGapSetCoverFn (r : Cslib.Complexity.SetSystem → ℝ) :
    Cslib.Complexity.PromiseProblem (Cslib.Complexity.SetSystem × ℕ) where
  yes := {p | ∃ C : Finset (Fin p.1.sets.length), IsExactSetCover p.1 C ∧ C.card ≤ p.2}
  no := (Cslib.Complexity.GapSetCoverFn r).no
  disjoint := by
    rw [Set.disjoint_left]
    rintro ⟨S, ℓ⟩ ⟨C, hC, hcard⟩ hno
    rw [Cslib.Complexity.mem_no_GapSetCoverFn] at hno
    have hle : (S.optCoverSize : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast (Cslib.Complexity.SetSystem.optCoverSize_le hC.isCover).trans hcard
    linarith [hno.2.1, hno.2.2]

/-- Characterization of yes-instances of `ExactGapSetCoverFn`. -/
theorem mem_yes_ExactGapSetCoverFn {r : Cslib.Complexity.SetSystem → ℝ}
    {S : Cslib.Complexity.SetSystem} {ℓ : ℕ} :
    (S, ℓ) ∈ (ExactGapSetCoverFn r).yes ↔
      ∃ C : Finset (Fin S.sets.length), IsExactSetCover S C ∧ C.card ≤ ℓ := Iff.rfl

/-- Characterization of no-instances of `ExactGapSetCoverFn`. -/
theorem mem_no_ExactGapSetCoverFn {r : Cslib.Complexity.SetSystem → ℝ}
    {S : Cslib.Complexity.SetSystem} {ℓ : ℕ} :
    (S, ℓ) ∈ (ExactGapSetCoverFn r).no ↔
      S.Coverable ∧ r S * ℓ ≤ S.optCoverSize ∧ (ℓ : ℝ) < r S * ℓ :=
  Cslib.Complexity.mem_no_GapSetCoverFn

/-- Constant-ratio Exact-Yes Set Cover gap promise problem. -/
@[expose] noncomputable def ExactGapSetCover (r : ℝ) :
    Cslib.Complexity.PromiseProblem (Cslib.Complexity.SetSystem × ℕ) :=
  ExactGapSetCoverFn (fun _ => r)

/-- Characterization of yes-instances of `ExactGapSetCover`. -/
theorem mem_yes_ExactGapSetCover {r : ℝ} {S : Cslib.Complexity.SetSystem} {ℓ : ℕ} :
    (S, ℓ) ∈ (ExactGapSetCover r).yes ↔
      ∃ C : Finset (Fin S.sets.length), IsExactSetCover S C ∧ C.card ≤ ℓ := Iff.rfl

/-- Characterization of no-instances of `ExactGapSetCover`. -/
theorem mem_no_ExactGapSetCover {r : ℝ} {S : Cslib.Complexity.SetSystem} {ℓ : ℕ} :
    (S, ℓ) ∈ (ExactGapSetCover r).no ↔
      S.Coverable ∧ r * ℓ ≤ S.optCoverSize ∧ (ℓ : ℝ) < r * ℓ :=
  mem_no_ExactGapSetCoverFn

/-- A rational matrix instance for $\ell_0$-Low Rank Approximation, encoded by its list of rows,
declared column count `nCols`, and target rank `k`. -/
@[ext]
structure L0LRAInstance where
  /-- Declared number of columns. -/
  nCols : ℕ
  /-- Row lists of rational entries. -/
  rows : List (List ℚ)
  /-- Target rank bound `k`. -/
  rank : ℕ
  deriving DecidableEq, Repr

/-- Number of rows of an `L0LRAInstance`. -/
@[expose] def L0LRAInstance.nRows (I : L0LRAInstance) : ℕ :=
  I.rows.length

/-- Formula for `L0LRAInstance.nRows`. -/
theorem L0LRAInstance.nRows_eq (I : L0LRAInstance) : I.nRows = I.rows.length := rfl

/-- Maximum dimension `max(n_R, n_C)` of an `L0LRAInstance` (`main.tex` L205). -/
@[expose] def L0LRAInstance.maxDim (I : L0LRAInstance) : ℕ :=
  max I.nRows I.nCols

/-- Formula for `L0LRAInstance.maxDim`. -/
theorem L0LRAInstance.maxDim_eq (I : L0LRAInstance) : I.maxDim = max I.nRows I.nCols := rfl

/-- Well-formedness: every row has length `I.nCols`. -/
def L0LRAInstance.WellFormed (I : L0LRAInstance) : Prop :=
  ∀ r ∈ I.rows, r.length = I.nCols

/-- Characterization of `L0LRAInstance.WellFormed`. -/
theorem L0LRAInstance.wellFormed_iff {I : L0LRAInstance} :
    I.WellFormed ↔ ∀ r ∈ I.rows, r.length = I.nCols := Iff.rfl

/-- Interpret an `L0LRAInstance` as a real `nRows × nCols` matrix. -/
def L0LRAInstance.toRealMatrix (I : L0LRAInstance) :
    Matrix (Fin I.nRows) (Fin I.nCols) ℝ :=
  Matrix.of fun i j => (((I.rows.getD i.val []).getD j.val 0 : ℚ) : ℝ)

/-- Entrywise evaluation of `L0LRAInstance.toRealMatrix`. -/
theorem L0LRAInstance.toRealMatrix_apply (I : L0LRAInstance)
    (i : Fin I.nRows) (j : Fin I.nCols) :
    I.toRealMatrix i j = (((I.rows.getD i.val []).getD j.val 0 : ℚ) : ℝ) := by
  simp [L0LRAInstance.toRealMatrix]

/-- Optimal real $\ell_0$-low rank approximation cost of an `L0LRAInstance`. -/
noncomputable def L0LRAInstance.opt (I : L0LRAInstance) : ℕ :=
  l0Opt I.toRealMatrix I.rank

/-- Characterization of `L0LRAInstance.opt`. -/
theorem L0LRAInstance.opt_eq (I : L0LRAInstance) :
    I.opt = l0Opt I.toRealMatrix I.rank := by
  rfl

/-- Framed binary encoding of `L0LRAInstance` via `Turing.MultiTapeTM.encRat`. -/
@[expose] def encL0LRAInstance : L0LRAInstance ↪ List Bool where
  toFun I := Turing.MultiTapeTM.encPair
    (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encRat)))
    Turing.MultiTapeTM.encNat ((I.nCols, I.rows), I.rank)
  inj' a b h := by
    have h1 := (Turing.MultiTapeTM.encPair
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encRat)))
      Turing.MultiTapeTM.encNat).injective h
    have h2 := Prod.mk.inj (Prod.mk.inj h1).1
    exact L0LRAInstance.ext h2.1 h2.2 (Prod.mk.inj h1).2

/-- Framed binary encoding of `(L0LRAInstance, ℓ)` gap-problem instances. -/
abbrev encL0LRA : (L0LRAInstance × ℕ) ↪ List Bool :=
  Turing.MultiTapeTM.encPair encL0LRAInstance Turing.MultiTapeTM.encNat

/-- Gap promise problem for $\ell_0$-Low Rank Approximation with ratio function `r`
(`main.tex` L239–241, §5). -/
noncomputable def GapL0LRAFn (r : L0LRAInstance → ℝ) :
    Cslib.Complexity.PromiseProblem (L0LRAInstance × ℕ) :=
  (Cslib.Complexity.PromiseProblem.gapMin
    (fun p : L0LRAInstance × ℕ => (p.1.opt : ℝ))
    (fun p => (p.2 : ℝ))
    (fun p => r p.1 * p.2)).restrict {p | p.1.WellFormed}

/-- Constant-ratio gap promise problem for $\ell_0$-Low Rank Approximation. -/
@[expose] noncomputable def GapL0LRA (r : ℝ) :
    Cslib.Complexity.PromiseProblem (L0LRAInstance × ℕ) :=
  GapL0LRAFn (fun _ => r)

/-- Characterization of yes-instances of `GapL0LRAFn`. -/
theorem mem_yes_GapL0LRAFn {r : L0LRAInstance → ℝ} {I : L0LRAInstance} {ℓ : ℕ} :
    (I, ℓ) ∈ (GapL0LRAFn r).yes ↔ I.WellFormed ∧ I.opt ≤ ℓ := by
  simp [GapL0LRAFn, Nat.cast_le, and_comm]

/-- Characterization of no-instances of `GapL0LRAFn`. -/
theorem mem_no_GapL0LRAFn {r : L0LRAInstance → ℝ} {I : L0LRAInstance} {ℓ : ℕ} :
    (I, ℓ) ∈ (GapL0LRAFn r).no ↔
      I.WellFormed ∧ r I * ℓ ≤ I.opt ∧ (ℓ : ℝ) < r I * ℓ := by
  simp [GapL0LRAFn, and_comm, and_left_comm]

/-- Characterization of yes-instances of `GapL0LRA`. -/
theorem mem_yes_GapL0LRA {r : ℝ} {I : L0LRAInstance} {ℓ : ℕ} :
    (I, ℓ) ∈ (GapL0LRA r).yes ↔ I.WellFormed ∧ I.opt ≤ ℓ :=
  mem_yes_GapL0LRAFn

/-- Characterization of no-instances of `GapL0LRA`. -/
theorem mem_no_GapL0LRA {r : ℝ} {I : L0LRAInstance} {ℓ : ℕ} :
    (I, ℓ) ∈ (GapL0LRA r).no ↔
      I.WellFormed ∧ r * ℓ ≤ I.opt ∧ (ℓ : ℝ) < r * ℓ :=
  mem_no_GapL0LRAFn

/-! ### Thom encoding representations (`main.tex` L214, L599) -/

/-- A Thom-encoded algebraic real number: an integer polynomial `poly`, a derivative-sign word
`signs` (`Polynomial.thomEncoding`), and a real root `val` uniquely determined by `(poly, signs)`
(`main.tex` L599). -/
structure ThomReal where
  /-- Nonzero defining integer polynomial `f ∈ ℤ[X]`. -/
  poly : Polynomial ℤ
  /-- Nonzero witness. -/
  poly_ne_zero : poly ≠ 0
  /-- The real root `t ∈ ℝ`. -/
  val : ℝ
  /-- `val` is a root of `poly` over `ℝ`. -/
  isRoot : (poly.map (Int.castRingHom ℝ)).IsRoot val
  /-- Its Thom encoding `Polynomial.thomEncoding`. -/
  signs : Fin (poly.map (Int.castRingHom ℝ)).natDegree → SignType
  /-- Agreement with `Polynomial.thomEncoding`. -/
  signs_eq : signs = Polynomial.thomEncoding (poly.map (Int.castRingHom ℝ)) val

/-- A factorization `(U, W)` whose every entry is represented by a `ThomReal` of bounded degree
and coefficient bit-complexity (`main.tex` L214, L1280). -/
structure ThomEncodedFactorization (nR nC k : ℕ) where
  /-- Thom-encoded entries of `U ∈ ℝ^{n_R × k}`. -/
  entryU : Fin nR → Fin k → ThomReal
  /-- Thom-encoded entries of `W ∈ ℝ^{n_C × k}`. -/
  entryW : Fin nC → Fin k → ThomReal

/-- Underlying real matrix `U` of a `ThomEncodedFactorization`. -/
def ThomEncodedFactorization.matU {nR nC k : ℕ} (F : ThomEncodedFactorization nR nC k) :
    Matrix (Fin nR) (Fin k) ℝ :=
  Matrix.of fun i t => (F.entryU i t).val

/-- Entrywise evaluation of `ThomEncodedFactorization.matU`. -/
theorem ThomEncodedFactorization.matU_apply {nR nC k : ℕ}
    (F : ThomEncodedFactorization nR nC k) (i : Fin nR) (t : Fin k) :
    F.matU i t = (F.entryU i t).val := by
  simp [ThomEncodedFactorization.matU]

/-- Underlying real matrix `W` of a `ThomEncodedFactorization`. -/
def ThomEncodedFactorization.matW {nR nC k : ℕ} (F : ThomEncodedFactorization nR nC k) :
    Matrix (Fin nC) (Fin k) ℝ :=
  Matrix.of fun j t => (F.entryW j t).val

/-- Entrywise evaluation of `ThomEncodedFactorization.matW`. -/
theorem ThomEncodedFactorization.matW_apply {nR nC k : ℕ}
    (F : ThomEncodedFactorization nR nC k) (j : Fin nC) (t : Fin k) :
    F.matW j t = (F.entryW j t).val := by
  simp [ThomEncodedFactorization.matW]

end Papers.arxiv_2311_00892
