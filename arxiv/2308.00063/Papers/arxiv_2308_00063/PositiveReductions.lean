module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Baraviera, Pedro Duarte, Longmei
   Shu, Maria Joana Torres, "Isospectral Reductions of Non-negative Matrices", arXiv:2308.00063,
   https://arxiv.org/abs/2308.00063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00063.IsospectralReductionCore
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Matrices That Become Positive After Isospectral Reduction

Formalizes Section 5 (Subsections 5.1, 5.2, and the propositions and remarks of Subsection 5.3) of
Baraviera, Duarte, Shu, and Torres, *Isospectral Reductions of Non-negative Matrices*
(`arXiv:2308.00063`), under standard Lean axioms.

## Main declarations

* **Substochastic resolvent and Neumann-series foundation**:
  - `Papers.arxiv_2308_00063.perronRoot_le_one_of_colSum_le_one`,
    `Papers.arxiv_2308_00063.perronRoot_lt_one_of_colSum_lt_one`,
    `Papers.arxiv_2308_00063.isUnit_one_sub_iff_perronRoot_lt_one_of_colSum_le_one`:
    for any nonnegative matrix `B` with column sums at most `1`, `1 - B` is invertible if and only
    if `B.perronRoot < 1`.
  - `Papers.arxiv_2308_00063.isUnit_one_sub_submatrix_iff_perronRoot_lt_one`,
    `Papers.arxiv_2308_00063.isUnit_one_sub_submatrix_compl_of_isIrreducible`:
    principal submatrix resolvent criterion for column-stochastic matrices and automatic
    invertibility for irreducible column-stochastic matrices over any nonempty retained set `S`.
  - `Papers.arxiv_2308_00063.hasSum_submatrix_compl_inv_one_sub`,
    `Papers.arxiv_2308_00063.inv_one_sub_diag_le_inv_one_sub_apply`,
    `Papers.arxiv_2308_00063.hasSum_isospectralReductionEval_one`,
    `Papers.arxiv_2308_00063.isospectralReductionEval_one_eq_add_tsum`,
    `Papers.arxiv_2308_00063.le_isospectralReductionEval_one_apply`:
    Neumann-series expansion, diagonal geometric lower bounds, and branch-weight lower bound for
    `A.isospectralReductionEval S 1`.
* **Single-vertex reduction of irreducible nonnegative matrices**:
  - `Papers.arxiv_2308_00063.isUnit_and_isospectralReductionEval_compl_singleton_apply`:
    explicit scalar formula `(R_S(A, ζ))_{ij} = A_{ij} + A_{im} A_{mj} / (ζ - A_{mm})` for
    eliminating a single vertex `m`.
  - `Papers.arxiv_2308_00063.isospectralReductionEval_compl_singleton_pos_of_isIrreducible`,
    `Papers.arxiv_2308_00063.isospectralReductionEval_compl_singleton_pos_of_eq_perronRoot`,
    `Papers.arxiv_2308_00063.isospectralReductionEval_compl_singleton_fin_pos`:
    positivity of `A.isospectralReductionEval {m}ᶜ A.perronRoot` when `3 ≤ Fintype.card ι`, each
    row and column has at most one zero entry, column `m` has minimal column sum, and row `m` is
    strictly positive.
* **Bounded zero-count reductions of column-stochastic matrices**:
  - `Papers.arxiv_2308_00063.isospectralReductionEval_one_pos_of_ncard_eq_zero_le`:
    positivity of `A.isospectralReductionEval S 1` when `A` is column-stochastic with diagonal
    entries `< 1`, at most `m` zeros per row and column, and `2 * (m - 1) < |Sᶜ|`.
  - `Papers.arxiv_2308_00063.sq_apply_pos_of_ncard_eq_zero_le`,
    `Papers.arxiv_2308_00063.isPrimitive_of_ncard_eq_zero_le`,
    `Papers.arxiv_2308_00063.isospectralReductionEval_one_pos_of_two_mul_lt_card`:
    strict positivity of `A ^ 2` when `2 * m < Fintype.card ι` and the unconditional corollary for
    `A.isospectralReductionEval S 1`.
* **Reductions over primitive principal submatrices**:
  - `Papers.arxiv_2308_00063.isUnit_and_isospectralReductionEval_one_pos_of_submatrix_compl_`
    `isPrimitive`,
    `Papers.arxiv_2308_00063.isospectralReductionEval_one_pos_of_submatrix_compl_isPrimitive`,
    `Papers.arxiv_2308_00063.isospectralReductionEval_fromBlocks_one_pos_of_isPrimitive`:
    unconditional invertibility of `1 - A_{Sᶜ, Sᶜ}`, strict positivity of `(1 - A_{Sᶜ, Sᶜ})⁻¹`,
    and strict positivity of `A.isospectralReductionEval S 1` when `A_{Sᶜ, Sᶜ}` is primitive with
    column sums strictly less than `1`.
  - `Papers.arxiv_2308_00063.isPrimitive_isospectralReductionEval_compl_one`,
    `Papers.arxiv_2308_00063.isPrimitive_fromBlocks_compl_reduction`:
    primitivity of the complementary reduction `A.isospectralReductionEval Sᶜ 1` whenever
    `1 - A_{S, S}` is invertible.
* **Intended-domain joint non-vacuity witnesses**:
  - `Papers.arxiv_2308_00063.prop51FinThreeWitness_properties`,
    `Papers.arxiv_2308_00063.prop52FinFourWitness_properties`,
    `Papers.arxiv_2308_00063.prop53FinFourWitness_properties`.

## Source correspondence

* Section 2.2 & Section 5: Neumann-series and substochastic resolvent bridge for `R_S(A, 1)`.
* Section 5.1, Proposition 5.1 (lines 605–626):
  `isospectralReductionEval_compl_singleton_pos_of_isIrreducible`,
  `isospectralReductionEval_compl_singleton_pos_of_eq_perronRoot`,
  `isospectralReductionEval_compl_singleton_fin_pos`.
* Section 5.2, Proposition 5.2 (lines 630–651):
  `isospectralReductionEval_one_pos_of_ncard_eq_zero_le`,
  `isospectralReductionEval_one_pos_of_two_mul_lt_card`.
* Section 5.2, Remark 5.1 (lines 653–660):
  `sq_apply_pos_of_ncard_eq_zero_le`, `isPrimitive_of_ncard_eq_zero_le`.
* Section 5.3, Proposition 5.3 (lines 663–688):
  `isUnit_and_isospectralReductionEval_one_pos_of_submatrix_compl_isPrimitive`,
  `isospectralReductionEval_one_pos_of_submatrix_compl_isPrimitive`,
  `isospectralReductionEval_fromBlocks_one_pos_of_isPrimitive`.
* Section 5.3, Remark 5.2 (lines 690–694):
  `isPrimitive_isospectralReductionEval_compl_one`,
  `isPrimitive_fromBlocks_compl_reduction`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2308_00063

/-! ### 1. Substochastic resolvent and Neumann-series foundation -/

section SubstochasticResolvent

variable {κ : Type*} [Fintype κ]

/-- A nonnegative square real matrix whose column sums are at most `1` has Perron root at most `1`.
-/
theorem perronRoot_le_one_of_colSum_le_one {B : Matrix κ κ ℝ} (hB_nn : ∀ i j, 0 ≤ B i j)
    (hB_col : ∀ j, ∑ i, B i j ≤ 1) : B.perronRoot ≤ 1 := by
  classical
  cases isEmpty_or_nonempty κ with
  | inl _ => rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact zero_le_one
  | inr _ =>
    rw [← Matrix.perronRoot_transpose]
    refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt (A := Bᵀ) (fun i j ↦ hB_nn j i) Nat.one_pos
      (M := θ) fun j ↦ by
        rw [pow_one]
        exact (hB_col j).trans_lt hθ
    simpa using hlt.le

/-- A nonnegative square real matrix whose column sums are strictly less than `1` has Perron root
strictly less than `1`. -/
theorem perronRoot_lt_one_of_colSum_lt_one {B : Matrix κ κ ℝ} (hB_nn : ∀ i j, 0 ≤ B i j)
    (hB_col : ∀ j, ∑ i, B i j < 1) : B.perronRoot < 1 := by
  classical
  cases isEmpty_or_nonempty κ with
  | inl _ => rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one
  | inr _ =>
    rw [← Matrix.perronRoot_transpose]
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt (A := Bᵀ) (fun i j ↦ hB_nn j i) Nat.one_pos
      (M := 1) fun j ↦ by
        rw [pow_one]
        exact hB_col j
    simpa using hlt

/-- **Column-substochastic resolvent criterion**: for any nonnegative matrix `B` with column sums at
most `1`, `1 - B` is invertible if and only if `B.perronRoot < 1`. -/
theorem isUnit_one_sub_iff_perronRoot_lt_one_of_colSum_le_one [DecidableEq κ] {B : Matrix κ κ ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_col : ∀ j, ∑ i, B i j ≤ 1) :
    IsUnit ((1 : Matrix κ κ ℝ) - B) ↔ B.perronRoot < 1 := by
  refine ⟨fun hUnit ↦ ?_, Matrix.isUnit_one_sub_of_perronRoot_lt_one⟩
  cases isEmpty_or_nonempty κ with
  | inl _ => rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one
  | inr _ =>
    have hle : B.perronRoot ≤ 1 := perronRoot_le_one_of_colSum_le_one hB_nn hB_col
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨r, hr, hρ, v, _, hv0, hBv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hB_nn
    have hr_eq : r = B.perronRoot := by
      rw [Matrix.perronRoot_def, hρ, ENNReal.toReal_ofReal hr]
    rw [hr_eq, heq, one_smul] at hBv
    have hker : ((1 : Matrix κ κ ℝ) - B) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hBv, sub_self]
    have hdet : IsUnit ((1 : Matrix κ κ ℝ) - B).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
    have hv_zero : v = 0 := by
      calc v = (1 : Matrix κ κ ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (((1 : Matrix κ κ ℝ) - B)⁻¹ * ((1 : Matrix κ κ ℝ) - B)) *ᵥ v := by
            rw [Matrix.nonsing_inv_mul _ hdet]
        _ = ((1 : Matrix κ κ ℝ) - B)⁻¹ *ᵥ (((1 : Matrix κ κ ℝ) - B) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hker, Matrix.mulVec_zero]
    exact hv0 hv_zero

private lemma diag_pow_le_pow_apply [DecidableEq κ] {B : Matrix κ κ ℝ} (hB_nn : ∀ i j, 0 ≤ B i j)
    (k : κ) (m : ℕ) : B k k ^ m ≤ (B ^ m) k k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    have hterm : B k k ^ m * B k k ≤ (B ^ m) k k * B k k :=
      mul_le_mul_of_nonneg_right ih (hB_nn k k)
    refine hterm.trans (Finset.single_le_sum (f := fun u ↦ (B ^ m) k u * B u k)
      (fun u _ ↦ ?_) (Finset.mem_univ k))
    exact mul_nonneg (Matrix.pow_apply_nonneg hB_nn m k u) (hB_nn u k)

/-- If `B` is nonnegative and `B.perronRoot < 1`, every diagonal entry of `B` is strictly less than
`1`. -/
theorem diag_lt_one_of_perronRoot_lt_one {B : Matrix κ κ ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hρ : B.perronRoot < 1) (k : κ) : B k k < 1 := by
  classical
  by_contra! hge
  have htend : Tendsto (fun m : ℕ ↦ (B ^ m) k k) atTop (𝓝 0) := by
    have hmat := Matrix.tendsto_pow_atTop_zero_of_perronRoot_lt_one hρ
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat k) k)
  have hle_zero : (1 : ℝ) ≤ 0 := ge_of_tendsto' htend fun m ↦
    (one_le_pow₀ hge).trans (diag_pow_le_pow_apply hB_nn k m)
  linarith

/-- Diagonal entries of `(1 - B)⁻¹` dominate the scalar geometric sum `(1 - B k k)⁻¹` whenever `B`
is nonnegative with `B.perronRoot < 1` and `B k k < 1`. -/
theorem inv_one_sub_diag_le_inv_one_sub_apply [DecidableEq κ] {B : Matrix κ κ ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hρ : B.perronRoot < 1) {k : κ} (hk : B k k < 1) :
    (1 - B k k)⁻¹ ≤ ((1 : Matrix κ κ ℝ) - B)⁻¹ k k := by
  have hgeom : HasSum (fun m : ℕ ↦ B k k ^ m) (1 - B k k)⁻¹ :=
    hasSum_geometric_of_lt_one (hB_nn k k) hk
  have hmat : HasSum (fun m : ℕ ↦ (B ^ m) k k) (((1 : Matrix κ κ ℝ) - B)⁻¹ k k) := by
    simpa [one_smul, inv_one, one_pow] using Matrix.hasSum_inv_smul_one_sub_apply hρ k k
  exact hasSum_le (diag_pow_le_pow_apply hB_nn k) hgeom hmat

/-- Every diagonal entry of `(1 - B)⁻¹` is at least `1` when `B` is nonnegative and
`B.perronRoot < 1`. -/
theorem one_le_inv_one_sub_diag_apply [DecidableEq κ] {B : Matrix κ κ ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hρ : B.perronRoot < 1) (k : κ) :
    1 ≤ ((1 : Matrix κ κ ℝ) - B)⁻¹ k k := by
  have hk : B k k < 1 := diag_lt_one_of_perronRoot_lt_one hB_nn hρ k
  have hsub_le : 1 - B k k ≤ 1 := sub_le_self 1 (hB_nn k k)
  have hsub_pos : 0 < 1 - B k k := sub_pos.mpr hk
  have hone_le : 1 ≤ (1 - B k k)⁻¹ := by
    rw [le_inv_comm₀ zero_lt_one hsub_pos, inv_one]
    exact hsub_le
  exact hone_le.trans (inv_one_sub_diag_le_inv_one_sub_apply hB_nn hρ hk)

end SubstochasticResolvent

section StochasticReductionFoundation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any principal submatrix of a column-stochastic real matrix has column sums at most `1`. -/
theorem submatrix_colSum_le_one_of_mem_colStochastic {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (T : Set ι) [Fintype ↥T] (j : ↥T) :
    ∑ i : ↥T, A i.1 j.1 ≤ 1 := by
  calc ∑ i : ↥T, A i.1 j.1
      = ∑ i ∈ (Finset.univ : Finset ↥T).map ⟨Subtype.val, Subtype.coe_injective⟩, A i j.1 := by
          rw [Finset.sum_map]; rfl
    _ ≤ ∑ i : ι, A i j.1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun l _ _ ↦ Matrix.nonneg_of_mem_colStochastic hA
    _ = 1 := Matrix.sum_col_of_mem_colStochastic hA j.1

/-- For a column-stochastic matrix `A` and any subset `T : Set ι`, `1 - A_{T, T}` is a unit iff
`perronRoot A_{T, T} < 1`. -/
theorem isUnit_one_sub_submatrix_iff_perronRoot_lt_one {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (T : Set ι) [Fintype ↥T] :
    IsUnit ((1 : Matrix ↥T ↥T ℝ) - A.submatrix (Subtype.val : ↥T → ι) Subtype.val) ↔
      (A.submatrix (Subtype.val : ↥T → ι) Subtype.val).perronRoot < 1 :=
  isUnit_one_sub_iff_perronRoot_lt_one_of_colSum_le_one
    (fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hA)
    (submatrix_colSum_le_one_of_mem_colStochastic hA T)

/-- For an irreducible column-stochastic matrix `A` and any nonempty retained set `S`, the
complement principal submatrix `A_{Sᶜ, Sᶜ}` has Perron root strictly less than `1`. -/
theorem perronRoot_submatrix_compl_lt_one_of_isIrreducible {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (hirr : A.IsIrreducible) {S : Set ι}
    [DecidablePred (· ∈ S)] (hS : S.Nonempty) :
    (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val).perronRoot < 1 := by
  obtain ⟨s₀, hs₀⟩ := hS
  have hAT_sto : Aᵀ ∈ Matrix.rowStochastic ℝ ι :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hA
  have hAT_sub : Aᵀ.IsRowSubstochastic := Matrix.IsRowSubstochastic.of_mem_rowStochastic hAT_sto
  have hsc : Aᵀ.supportDigraph.IsStronglyConnected :=
    hirr.transpose.isStronglyConnected_supportDigraph
  have hlt : (Matrix.submatrixClass Aᵀ Sᶜ).perronRoot < 1 :=
    Matrix.perronRoot_submatrixClass_lt_one_of_forall_reaches_compl hAT_sub Sᶜ
      fun i _ ↦ ⟨s₀, fun hs₀c ↦ hs₀c hs₀, hsc i s₀⟩
  have htr : Matrix.submatrixClass Aᵀ Sᶜ =
      (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val)ᵀ := rfl
  rwa [htr, Matrix.perronRoot_transpose] at hlt

/-- For an irreducible column-stochastic matrix `A` and any nonempty retained set `S`,
`1 - A_{Sᶜ, Sᶜ}` is automatically invertible. -/
theorem isUnit_one_sub_submatrix_compl_of_isIrreducible {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (hirr : A.IsIrreducible) {S : Set ι}
    [DecidablePred (· ∈ S)] (hS : S.Nonempty) :
    IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one
    (perronRoot_submatrix_compl_lt_one_of_isIrreducible hA hirr hS)

/-- Neumann series for `(1 - A_{Sᶜ, Sᶜ})⁻¹` when `A` is column-stochastic and `1 - A_{Sᶜ, Sᶜ}` is
invertible. -/
theorem hasSum_submatrix_compl_inv_one_sub {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)]
    (hUnit : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val)) :
    HasSum (fun m : ℕ ↦ (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) ^ m)
      ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val)⁻¹ :=
  Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    ((isUnit_one_sub_submatrix_iff_perronRoot_lt_one hA Sᶜ).mp hUnit)

/-- Neumann-series `HasSum` expansion of `A.isospectralReductionEval S 1 - A_{S, S}` for a
column-stochastic matrix `A`. -/
theorem hasSum_isospectralReductionEval_one {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)]
    (hUnit : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val)) :
    HasSum
      (fun m : ℕ ↦
        A.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥Sᶜ → ι) *
          (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) ^ m *
          A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι))
      (A.isospectralReductionEval S 1 -
        A.submatrix (Subtype.val : ↥S → ι) Subtype.val) := by
  set L : Matrix ↥S ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  set B : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  set R : Matrix ↥Sᶜ ↥S ℝ := A.submatrix Subtype.val Subtype.val
  let Φ : Matrix ↥Sᶜ ↥Sᶜ ℝ →+ Matrix ↥S ↥S ℝ :=
    { toFun := fun X ↦ L * X * R
      map_zero' := by simp
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul] }
  have hcont : Continuous Φ :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have hsum := (hasSum_submatrix_compl_inv_one_sub hA S hUnit).map Φ hcont
  have htarget : Φ ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ =
      A.isospectralReductionEval S 1 - A.submatrix (Subtype.val : ↥S → ι) Subtype.val := by
    rw [Matrix.isospectralReductionEval_def, one_smul, add_sub_cancel_left]
    rfl
  rwa [htarget] at hsum

/-- Explicit `tsum` Neumann-series representation of `A.isospectralReductionEval S 1` for a
column-stochastic matrix `A`. -/
theorem isospectralReductionEval_one_eq_add_tsum {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)]
    (hUnit : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val)) :
    A.isospectralReductionEval S 1 =
      A.submatrix (Subtype.val : ↥S → ι) Subtype.val +
        ∑' m : ℕ,
          A.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥Sᶜ → ι) *
            (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) ^ m *
            A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι) := by
  rw [(hasSum_isospectralReductionEval_one hA S hUnit).tsum_eq, add_sub_cancel]

/-- Branch-weight lower bound on entries of `A.isospectralReductionEval S 1`: every entry is bounded
below by `A_{ij} + ∑_{k ∈ Sᶜ} A_{ik} (1 - A_{kk})⁻¹ A_{kj}`. -/
theorem le_isospectralReductionEval_one_apply {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) {S : Set ι} [DecidablePred (· ∈ S)]
    (hUnit : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val))
    (hdiag : ∀ i : ι, A i i < 1) (i j : ↥S) :
    A i.1 j.1 + ∑ k : ↥Sᶜ, A i.1 k.1 * (1 - A k.1 k.1)⁻¹ * A k.1 j.1 ≤
      A.isospectralReductionEval S 1 i j := by
  set B : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  have hB_nn : ∀ u v : ↥Sᶜ, 0 ≤ B u v := fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hA
  have hρ : B.perronRoot < 1 := (isUnit_one_sub_submatrix_iff_perronRoot_lt_one hA Sᶜ).mp hUnit
  have hinv_nn : ∀ u v : ↥Sᶜ, 0 ≤ ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ u v :=
    Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hB_nn hρ
  rw [Matrix.isospectralReductionEval_apply, one_smul]
  refine add_le_add le_rfl ?_
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hdiag_le : (1 - A k.1 k.1)⁻¹ ≤ ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ k k :=
    inv_one_sub_diag_le_inv_one_sub_apply hB_nn hρ (hdiag k.1)
  have hk_le : A i.1 k.1 * (1 - A k.1 k.1)⁻¹ ≤ ∑ u : ↥Sᶜ, A i.1 u.1 * ((1 - B)⁻¹ u k) := by
    refine (mul_le_mul_of_nonneg_left hdiag_le
      (Matrix.nonneg_of_mem_colStochastic hA)).trans ?_
    exact Finset.single_le_sum
      (fun u _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic hA) (hinv_nn u k))
      (Finset.mem_univ k)
  exact mul_le_mul_of_nonneg_right hk_le (Matrix.nonneg_of_mem_colStochastic hA)

end StochasticReductionFoundation

/-! ### 2. Single-vertex reduction of irreducible nonnegative matrices -/

section SingleVertexIrreducible

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Eliminating a single vertex `m` at any scalar `ζ ≠ A m m` yields an invertible `1 × 1`
complement block and the explicit entry formula
`(R_{{m}ᶜ}(A, ζ))_{ij} = A_{ij} + A_{im} A_{mj} / (ζ - A_{mm})`. -/
theorem isUnit_and_isospectralReductionEval_compl_singleton_apply {K : Type*} [Field K]
    (A : Matrix ι ι K) (m : ι) {ζ : K} (hζ : ζ ≠ A m m) :
    IsUnit (ζ • (1 : Matrix ↥({m}ᶜ : Set ι)ᶜ ↥({m}ᶜ : Set ι)ᶜ K) -
        A.submatrix Subtype.val Subtype.val) ∧
      ∀ i j : ↥({m}ᶜ : Set ι),
        A.isospectralReductionEval ({m}ᶜ : Set ι) ζ i j =
          A i.1 j.1 + A i.1 m * A m j.1 / (ζ - A m m) := by
  let m₀ : ↥({m}ᶜ : Set ι)ᶜ := ⟨m, by simp⟩
  have huniq : ∀ w : ↥({m}ᶜ : Set ι)ᶜ, w = m₀ := fun w ↦ by
    ext
    have hw : w.1 = m := by simpa using w.2
    exact hw
  have hm_univ : (Finset.univ : Finset ↥({m}ᶜ : Set ι)ᶜ) = {m₀} := by
    ext w; simp [huniq w]
  set P : Matrix ↥({m}ᶜ : Set ι)ᶜ ↥({m}ᶜ : Set ι)ᶜ K :=
    ζ • 1 - A.submatrix Subtype.val Subtype.val
  let Q : Matrix ↥({m}ᶜ : Set ι)ᶜ ↥({m}ᶜ : Set ι)ᶜ K := fun _ _ ↦ (ζ - A m m)⁻¹
  have hsub_ne : ζ - A m m ≠ 0 := sub_ne_zero.mpr hζ
  have hPQ : P * Q = 1 := by
    ext u v
    rw [huniq u, huniq v, Matrix.mul_apply, hm_univ, Finset.sum_singleton]
    simp [P, Q, m₀, mul_inv_cancel₀ hsub_ne]
  have hQP : Q * P = 1 := by
    ext u v
    rw [huniq u, huniq v, Matrix.mul_apply, hm_univ, Finset.sum_singleton]
    simp [P, Q, m₀, inv_mul_cancel₀ hsub_ne]
  have hUnit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hPinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  refine ⟨hUnit, fun i j ↦ ?_⟩
  rw [Matrix.isospectralReductionEval_apply]
  change A i.1 j.1 +
    (A.submatrix Subtype.val (Subtype.val : ↥({m}ᶜ : Set ι)ᶜ → ι) * P⁻¹ *
      A.submatrix (Subtype.val : ↥({m}ᶜ : Set ι)ᶜ → ι) Subtype.val) i j = _
  rw [hPinv, Matrix.mul_apply, hm_univ, Finset.sum_singleton]
  simp only [Matrix.submatrix_apply, Q, m₀]
  change A i.1 j.1 + (∑ k : ↥({m}ᶜ : Set ι)ᶜ, A i.1 k.1 * (ζ - A m m)⁻¹) * A m j.1 = _
  rw [hm_univ, Finset.sum_singleton]
  ring

/-- If `3 ≤ Fintype.card ι`, `A` is irreducible, each row and each column of `A` has at most one
zero entry, column `m` has the minimum column sum, and row `m` is strictly positive, then
`0 < A.perronRoot`, `A m m < A.perronRoot`, the complement pencil at `A.perronRoot` is invertible,
and every entry of `A.isospectralReductionEval {m}ᶜ A.perronRoot` is strictly positive. -/
theorem isospectralReductionEval_compl_singleton_pos_of_isIrreducible {A : Matrix ι ι ℝ}
    (hcard : 3 ≤ Fintype.card ι) (m : ι) (hA : A.IsIrreducible)
    (hzeros : (∀ i : ι, {j : ι | A i j = 0}.ncard ≤ 1) ∧
      (∀ j : ι, {i : ι | A i j = 0}.ncard ≤ 1))
    (hcol_min : ∀ j : ι, ∑ i : ι, A i m ≤ ∑ i : ι, A i j)
    (hrow_pos : ∀ j : ι, 0 < A m j) :
    0 < A.perronRoot ∧
      A m m < A.perronRoot ∧
      IsUnit (A.perronRoot • (1 : Matrix ↥({m}ᶜ : Set ι)ᶜ ↥({m}ᶜ : Set ι)ᶜ ℝ) -
        A.submatrix Subtype.val Subtype.val) ∧
      ∀ i j : ↥({m}ᶜ : Set ι),
        0 < A.isospectralReductionEval ({m}ᶜ : Set ι) A.perronRoot i j := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hlam_pos : 0 < A.perronRoot := Matrix.perronRoot_pos_of_isIrreducible hA
  have hex_off : ∃ i : ι, i ≠ m ∧ 0 < A i m := by
    by_contra! hall
    have hsub : ({m}ᶜ : Set ι) ⊆ {i : ι | A i m = 0} := fun i hi ↦
      le_antisymm (hall i hi) (hA.nonneg i m)
    have hncard_compl : ({m}ᶜ : Set ι).ncard + 1 = Fintype.card ι := by
      have hdisj : Disjoint ({m}ᶜ : Set ι) {m} := disjoint_compl_left
      have hunion : ({m}ᶜ : Set ι) ∪ {m} = Set.univ := Set.compl_union_self {m}
      have h1 := Set.ncard_union_eq hdisj
      rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_singleton] at h1
      omega
    have hle1 : ({m}ᶜ : Set ι).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub).trans (hzeros.2 m)
    omega
  obtain ⟨i₀, hi₀_ne, hi₀_pos⟩ := hex_off
  have hlt_col : A m m < ∑ i : ι, A i m := by
    have htwo : A m m + A i₀ m ≤ ∑ i : ι, A i m := by
      rw [← Finset.sum_pair (f := fun i ↦ A i m) hi₀_ne.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ ↦ hA.nonneg k m
    linarith
  have hcol_le_perron : ∑ i : ι, A i m ≤ A.perronRoot := by
    have hcw := hA.inf'_div_vecMul_le_perronRoot (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
    have hle_inf : ∑ i : ι, A i m ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ ((fun _ ↦ (1 : ℝ)) ᵥ* A) j / 1) := by
      rw [Finset.le_inf'_iff]
      intro j _
      simpa [Matrix.vecMul, dotProduct] using hcol_min j
    exact hle_inf.trans hcw
  have hdiag_lt : A m m < A.perronRoot := hlt_col.trans_le hcol_le_perron
  obtain ⟨hUnit, hformula⟩ :=
    isUnit_and_isospectralReductionEval_compl_singleton_apply A m hdiag_lt.ne'
  refine ⟨hlam_pos, hdiag_lt, hUnit, fun i j ↦ ?_⟩
  rw [hformula i j]
  have hden_pos : 0 < A.perronRoot - A m m := sub_pos.mpr hdiag_lt
  by_cases hij : A i.1 j.1 = 0
  · have hj_ne_m : j.1 ≠ m := j.2
    have him_ne : A i.1 m ≠ 0 := fun him0 ↦ by
      have hpair_sub : ({j.1, m} : Set ι) ⊆ {l : ι | A i.1 l = 0} := by
        intro l hl
        rcases Set.mem_insert_iff.mp hl with rfl | hlm
        · exact hij
        · rw [Set.mem_singleton_iff.mp hlm]; exact him0
      have h2 : 2 ≤ {l : ι | A i.1 l = 0}.ncard := by
        rw [← Set.ncard_pair hj_ne_m]
        exact Set.ncard_le_ncard hpair_sub
      exact absurd (h2.trans (hzeros.1 i.1)) (by omega)
    have him_pos : 0 < A i.1 m := lt_of_le_of_ne (hA.nonneg i.1 m) (Ne.symm him_ne)
    rw [hij, zero_add]
    exact div_pos (mul_pos him_pos (hrow_pos j.1)) hden_pos
  · have hij_pos : 0 < A i.1 j.1 := lt_of_le_of_ne (hA.nonneg i.1 j.1) (Ne.symm hij)
    have hfrac_nn : 0 ≤ A i.1 m * A m j.1 / (A.perronRoot - A m m) :=
      div_nonneg (mul_nonneg (hA.nonneg i.1 m) (hrow_pos j.1).le) hden_pos.le
    linarith

/-- Corollary of single-vertex irreducible positivity phrased for any scalar `ζ = A.perronRoot`. -/
theorem isospectralReductionEval_compl_singleton_pos_of_eq_perronRoot {A : Matrix ι ι ℝ}
    (hcard : 3 ≤ Fintype.card ι) (m : ι) (hA : A.IsIrreducible) {ζ : ℝ}
    (hζ : ζ = A.perronRoot)
    (hzeros : (∀ i : ι, {j : ι | A i j = 0}.ncard ≤ 1) ∧
      (∀ j : ι, {i : ι | A i j = 0}.ncard ≤ 1))
    (hcol_min : ∀ j : ι, ∑ i : ι, A i m ≤ ∑ i : ι, A i j)
    (hrow_pos : ∀ j : ι, 0 < A m j) (i j : ↥({m}ᶜ : Set ι)) :
    0 < A.isospectralReductionEval ({m}ᶜ : Set ι) ζ i j := by
  subst hζ
  exact (isospectralReductionEval_compl_singleton_pos_of_isIrreducible hcard m hA hzeros
    hcol_min hrow_pos).2.2.2 i j

/-- `Fin n` specialization (`3 ≤ n`) of single-vertex irreducible reduction positivity. -/
theorem isospectralReductionEval_compl_singleton_fin_pos {n : ℕ} (hn : 3 ≤ n) (m : Fin n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsIrreducible)
    (hzeros : (∀ i : Fin n, {j : Fin n | A i j = 0}.ncard ≤ 1) ∧
      (∀ j : Fin n, {i : Fin n | A i j = 0}.ncard ≤ 1))
    (hcol_min : ∀ j : Fin n, ∑ i : Fin n, A i m ≤ ∑ i : Fin n, A i j)
    (hrow_pos : ∀ j : Fin n, 0 < A m j) (i j : ↥({m}ᶜ : Set (Fin n))) :
    0 < A.isospectralReductionEval ({m}ᶜ : Set (Fin n)) A.perronRoot i j :=
  (isospectralReductionEval_compl_singleton_pos_of_isIrreducible
    (by simpa [Fintype.card_fin] using hn) m hA hzeros hcol_min hrow_pos).2.2.2 i j

end SingleVertexIrreducible

/-! ### 3. Bounded zero-count reductions of column-stochastic matrices -/

section AtMostMZeros

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `A` is column-stochastic, `1 - A_{Sᶜ, Sᶜ}` is invertible, every diagonal entry satisfies
`A i i < 1`, each row and each column has at most `m` zero entries, and
`2 * (m - 1) < Fintype.card ↥Sᶜ`, then every entry of `A.isospectralReductionEval S 1` is strictly
positive. -/
theorem isospectralReductionEval_one_pos_of_ncard_eq_zero_le {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) {S : Set ι} [DecidablePred (· ∈ S)] (m : ℕ)
    (hUnit : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val))
    (hdiag : ∀ i : ι, A i i < 1)
    (hzeros : (∀ i : ι, {j : ι | A i j = 0}.ncard ≤ m) ∧
      (∀ j : ι, {i : ι | A i j = 0}.ncard ≤ m))
    (hcard : (2 : ℤ) * ((m : ℤ) - 1) < (Fintype.card ↥Sᶜ : ℤ))
    (i j : ↥S) :
    0 < A.isospectralReductionEval S 1 i j := by
  have hbound := le_isospectralReductionEval_one_apply hA hUnit hdiag i j
  have hterm_nn : ∀ k : ↥Sᶜ, 0 ≤ A i.1 k.1 * (1 - A k.1 k.1)⁻¹ * A k.1 j.1 := fun k ↦
    mul_nonneg
      (mul_nonneg (Matrix.nonneg_of_mem_colStochastic hA)
        (inv_nonneg.mpr (sub_pos.mpr (hdiag k.1)).le))
      (Matrix.nonneg_of_mem_colStochastic hA)
  by_cases hij : A i.1 j.1 = 0
  · let Z₁ : Set ↥Sᶜ := {k : ↥Sᶜ | A i.1 k.1 = 0}
    let Z₂ : Set ↥Sᶜ := {k : ↥Sᶜ | A k.1 j.1 = 0}
    have hZ₁ : Z₁.ncard + 1 ≤ m := by
      have hj_not : j.1 ∉ Subtype.val '' Z₁ := by
        rintro ⟨k, _, hk⟩; exact k.2 (hk ▸ j.2)
      have hsub : insert j.1 (Subtype.val '' Z₁) ⊆ {l : ι | A i.1 l = 0} := by
        intro l hl
        rcases Set.mem_insert_iff.mp hl with rfl | ⟨k, hkZ, rfl⟩
        · exact hij
        · exact hkZ
      calc Z₁.ncard + 1
          = (Subtype.val '' Z₁).ncard + 1 := by
              rw [Set.InjOn.ncard_image (Subtype.coe_injective.injOn)]
        _ = (insert j.1 (Subtype.val '' Z₁)).ncard := (Set.ncard_insert_of_notMem hj_not).symm
        _ ≤ {l : ι | A i.1 l = 0}.ncard := Set.ncard_le_ncard hsub
        _ ≤ m := hzeros.1 i.1
    have hZ₂ : Z₂.ncard + 1 ≤ m := by
      have hi_not : i.1 ∉ Subtype.val '' Z₂ := by
        rintro ⟨k, _, hk⟩; exact k.2 (hk ▸ i.2)
      have hsub : insert i.1 (Subtype.val '' Z₂) ⊆ {l : ι | A l j.1 = 0} := by
        intro l hl
        rcases Set.mem_insert_iff.mp hl with rfl | ⟨k, hkZ, rfl⟩
        · exact hij
        · exact hkZ
      calc Z₂.ncard + 1
          = (Subtype.val '' Z₂).ncard + 1 := by
              rw [Set.InjOn.ncard_image (Subtype.coe_injective.injOn)]
        _ = (insert i.1 (Subtype.val '' Z₂)).ncard := (Set.ncard_insert_of_notMem hi_not).symm
        _ ≤ {l : ι | A l j.1 = 0}.ncard := Set.ncard_le_ncard hsub
        _ ≤ m := hzeros.2 j.1
    have hunion_lt : (Z₁ ∪ Z₂).ncard < (Set.univ : Set ↥Sᶜ).ncard := by
      have hunion_le : (Z₁ ∪ Z₂).ncard ≤ Z₁.ncard + Z₂.ncard := Set.ncard_union_le Z₁ Z₂
      have huniv : (Set.univ : Set ↥Sᶜ).ncard = Fintype.card ↥Sᶜ := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      omega
    have hex_k : ∃ k₀ : ↥Sᶜ, k₀ ∉ Z₁ ∪ Z₂ := by
      by_contra! hall
      have heq : Z₁ ∪ Z₂ = Set.univ := Set.eq_univ_of_forall hall
      rw [heq] at hunion_lt
      exact lt_irrefl _ hunion_lt
    obtain ⟨k₀, hk₀⟩ := hex_k
    have hik₀_pos : 0 < A i.1 k₀.1 := lt_of_le_of_ne (Matrix.nonneg_of_mem_colStochastic hA)
      (Ne.symm fun h0 ↦ hk₀ (Or.inl h0))
    have hk₀j_pos : 0 < A k₀.1 j.1 := lt_of_le_of_ne (Matrix.nonneg_of_mem_colStochastic hA)
      (Ne.symm fun h0 ↦ hk₀ (Or.inr h0))
    have hdiag_pos : 0 < (1 - A k₀.1 k₀.1)⁻¹ := inv_pos.mpr (sub_pos.mpr (hdiag k₀.1))
    have hsum_pos : 0 < ∑ k : ↥Sᶜ, A i.1 k.1 * (1 - A k.1 k.1)⁻¹ * A k.1 j.1 :=
      Finset.sum_pos' (fun k _ ↦ hterm_nn k)
        ⟨k₀, Finset.mem_univ k₀, mul_pos (mul_pos hik₀_pos hdiag_pos) hk₀j_pos⟩
    linarith
  · have hij_pos : 0 < A i.1 j.1 :=
      lt_of_le_of_ne (Matrix.nonneg_of_mem_colStochastic hA) (Ne.symm hij)
    have hsum_nn : 0 ≤ ∑ k : ↥Sᶜ, A i.1 k.1 * (1 - A k.1 k.1)⁻¹ * A k.1 j.1 :=
      Finset.sum_nonneg fun k _ ↦ hterm_nn k
    linarith

/-- If a nonnegative square matrix `A` has at most `m` zero entries on each row and each column and
`2 * m < Fintype.card ι`, then every entry of `A ^ 2` is strictly positive. -/
theorem sq_apply_pos_of_ncard_eq_zero_le {A : Matrix ι ι ℝ} (hA_nn : ∀ i j, 0 ≤ A i j) {m : ℕ}
    (hzeros : (∀ i : ι, {j : ι | A i j = 0}.ncard ≤ m) ∧
      (∀ j : ι, {i : ι | A i j = 0}.ncard ≤ m))
    (hcard : 2 * m < Fintype.card ι) (i j : ι) :
    0 < (A ^ 2) i j := by
  let Z₁ : Set ι := {k : ι | A i k = 0}
  let Z₂ : Set ι := {k : ι | A k j = 0}
  have hunion_lt : (Z₁ ∪ Z₂).ncard < (Set.univ : Set ι).ncard := by
    have hunion_le : (Z₁ ∪ Z₂).ncard ≤ Z₁.ncard + Z₂.ncard := Set.ncard_union_le Z₁ Z₂
    have h1 : Z₁.ncard ≤ m := hzeros.1 i
    have h2 : Z₂.ncard ≤ m := hzeros.2 j
    have huniv : (Set.univ : Set ι).ncard = Fintype.card ι := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  have hex_k : ∃ k₀ : ι, k₀ ∉ Z₁ ∪ Z₂ := by
    by_contra! hall
    rw [Set.eq_univ_of_forall hall] at hunion_lt
    exact lt_irrefl _ hunion_lt
  obtain ⟨k₀, hk₀⟩ := hex_k
  have hik₀ : 0 < A i k₀ := lt_of_le_of_ne (hA_nn i k₀) (Ne.symm fun h0 ↦ hk₀ (Or.inl h0))
  have hk₀j : 0 < A k₀ j := lt_of_le_of_ne (hA_nn k₀ j) (Ne.symm fun h0 ↦ hk₀ (Or.inr h0))
  rw [sq, Matrix.mul_apply]
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hA_nn i k) (hA_nn k j))
    ⟨k₀, Finset.mem_univ k₀, mul_pos hik₀ hk₀j⟩

/-- A nonnegative matrix with at most `m` zero entries per row and column and
`2 * m < Fintype.card ι` is primitive. -/
theorem isPrimitive_of_ncard_eq_zero_le {A : Matrix ι ι ℝ} (hA_nn : ∀ i j, 0 ≤ A i j) {m : ℕ}
    (hzeros : (∀ i : ι, {j : ι | A i j = 0}.ncard ≤ m) ∧
      (∀ j : ι, {i : ι | A i j = 0}.ncard ≤ m))
    (hcard : 2 * m < Fintype.card ι) :
    A.IsPrimitive :=
  ⟨hA_nn, 2, by omega, sq_apply_pos_of_ncard_eq_zero_le hA_nn hzeros hcard⟩

/-- Unconditional bounded-zeros reduction theorem when `2 * m < Fintype.card ι` and `S` is nonempty:
`A ^ 2 > 0` forces irreducibility of `A`, so `1 - A_{Sᶜ, Sᶜ}` is automatically invertible and
`A.isospectralReductionEval S 1` is strictly positive. -/
theorem isospectralReductionEval_one_pos_of_two_mul_lt_card {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) {S : Set ι} [DecidablePred (· ∈ S)] (hS : S.Nonempty)
    (m : ℕ) (hdiag : ∀ i : ι, A i i < 1)
    (hzeros : (∀ i : ι, {j : ι | A i j = 0}.ncard ≤ m) ∧
      (∀ j : ι, {i : ι | A i j = 0}.ncard ≤ m))
    (hcard_all : 2 * m < Fintype.card ι)
    (hcard_compl : (2 : ℤ) * ((m : ℤ) - 1) < (Fintype.card ↥Sᶜ : ℤ)) :
    IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) ∧
      ∀ i j : ↥S, 0 < A.isospectralReductionEval S 1 i j := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hprim : A.IsPrimitive :=
    isPrimitive_of_ncard_eq_zero_le (fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hA)
      hzeros hcard_all
  have hUnit : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) :=
    isUnit_one_sub_submatrix_compl_of_isIrreducible hA hprim.isIrreducible hS
  exact ⟨hUnit, isospectralReductionEval_one_pos_of_ncard_eq_zero_le hA m hUnit hdiag hzeros
    hcard_compl⟩

end AtMostMZeros

/-! ### 4. Reductions over primitive principal submatrices -/

section PrimitiveComplement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pow_le_pow_of_nonneg_of_le {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : Matrix α α ℝ} (hP_nn : ∀ i j, 0 ≤ P i j) (hle : ∀ i j, P i j ≤ Q i j)
    (k : ℕ) (i j : α) : (P ^ k) i j ≤ (Q ^ k) i j := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    exact mul_le_mul (ih i u) (hle u j) (hP_nn u j)
      ((Matrix.pow_apply_nonneg hP_nn k i u).trans (ih i u))

private lemma isPrimitive_of_le {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : Matrix α α ℝ} (hP : P.IsPrimitive) (hle : ∀ i j, P i j ≤ Q i j) :
    Q.IsPrimitive := by
  obtain ⟨k, hk_pos, hk⟩ := hP.exists_pos_pow
  refine ⟨fun i j ↦ (hP.nonneg i j).trans (hle i j), k, hk_pos, fun i j ↦ ?_⟩
  exact (hk i j).trans_le (pow_le_pow_of_nonneg_of_le hP.nonneg hle k i j)

/-- If `A` is column-stochastic, `A_{Sᶜ, Sᶜ}` is primitive with every column sum strictly less than
`1`, and for every `(i, j) ∈ S × S` with `A_{ij} = 0` both column `j` of `A_{Sᶜ, S}` and row `i` of
`A_{S, Sᶜ}` contain at least one positive entry, then:
1. `1 - A_{Sᶜ, Sᶜ}` is invertible,
2. every entry of `(1 - A_{Sᶜ, Sᶜ})⁻¹` is strictly positive, and
3. every entry of `A.isospectralReductionEval S 1` is strictly positive. -/
theorem isUnit_and_isospectralReductionEval_one_pos_of_submatrix_compl_isPrimitive
    {A : Matrix ι ι ℝ} {S : Set ι} [DecidablePred (· ∈ S)]
    (hprim : (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val).IsPrimitive)
    (hcol : ∀ j : ↥Sᶜ, ∑ i : ↥Sᶜ, A i.1 j.1 < 1)
    (hWS : ∀ i j : ↥S, 0 < A i.1 j.1 ∨ ∃ k : ↥Sᶜ, 0 < A k.1 j.1)
    (hSW : ∀ i j : ↥S, 0 < A i.1 j.1 ∨ ∃ k : ↥Sᶜ, 0 < A i.1 k.1)
    (hA : A ∈ Matrix.colStochastic ℝ ι) :
    IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) -
        A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)) ∧
      (∀ u v : ↥Sᶜ,
        0 < ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) -
          A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))⁻¹ u v) ∧
      ∀ i j : ↥S, 0 < A.isospectralReductionEval S 1 i j := by
  set B : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  have hρ : B.perronRoot < 1 := perronRoot_lt_one_of_colSum_lt_one hprim.nonneg hcol
  have hUnit : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ
  have hinv_pos : ∀ u v : ↥Sᶜ, 0 < ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ u v := fun u v ↦ by
    obtain ⟨l, _, hl⟩ := hprim.exists_pos_pow
    have hsum : HasSum (fun m : ℕ ↦ (B ^ m) u v) (((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ u v) := by
      simpa [one_smul, inv_one, one_pow] using Matrix.hasSum_inv_smul_one_sub_apply hρ u v
    rw [← hsum.tsum_eq]
    exact lt_of_lt_of_le (hl u v)
      (hsum.summable.le_tsum l fun n _ ↦ Matrix.pow_apply_nonneg hprim.nonneg n u v)
  refine ⟨hUnit, hinv_pos, fun i j ↦ ?_⟩
  rw [Matrix.isospectralReductionEval_apply, one_smul]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  have hterm_nn : ∀ u v : ↥Sᶜ,
      0 ≤ A i.1 u.1 * (((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ u v) * A v.1 j.1 := fun u v ↦
    mul_nonneg
      (mul_nonneg (Matrix.nonneg_of_mem_colStochastic hA) (hinv_pos u v).le)
      (Matrix.nonneg_of_mem_colStochastic hA)
  by_cases hij : 0 < A i.1 j.1
  · have hsum_nn : 0 ≤ ∑ v : ↥Sᶜ,
        (∑ u : ↥Sᶜ, A i.1 u.1 * (((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ u v)) * A v.1 j.1 := by
      refine Finset.sum_nonneg fun v _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_nonneg fun u _ ↦ hterm_nn u v
    linarith
  · obtain ⟨v₀, hv₀⟩ := (hWS i j).resolve_left hij
    obtain ⟨u₀, hu₀⟩ := (hSW i j).resolve_left hij
    have hv₀_pos : 0 <
        (∑ u : ↥Sᶜ, A i.1 u.1 * (((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ u v₀)) * A v₀.1 j.1 := by
      rw [Finset.sum_mul]
      exact Finset.sum_pos' (fun u _ ↦ hterm_nn u v₀)
        ⟨u₀, Finset.mem_univ u₀, mul_pos (mul_pos hu₀ (hinv_pos u₀ v₀)) hv₀⟩
    have hsum_pos : 0 < ∑ v : ↥Sᶜ,
        (∑ u : ↥Sᶜ, A i.1 u.1 * (((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ u v)) * A v.1 j.1 := by
      refine Finset.sum_pos' (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, hv₀_pos⟩
      rw [Finset.sum_mul]
      exact Finset.sum_nonneg fun u _ ↦ hterm_nn u v
    have hij_nn : 0 ≤ A i.1 j.1 := Matrix.nonneg_of_mem_colStochastic hA
    linarith

/-- Focused positivity projection of `A.isospectralReductionEval S 1` over a primitive substochastic
complement block. -/
theorem isospectralReductionEval_one_pos_of_submatrix_compl_isPrimitive
    {A : Matrix ι ι ℝ} {S : Set ι} [DecidablePred (· ∈ S)]
    (hprim : (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val).IsPrimitive)
    (hcol : ∀ j : ↥Sᶜ, ∑ i : ↥Sᶜ, A i.1 j.1 < 1)
    (hWS : ∀ i j : ↥S, 0 < A i.1 j.1 ∨ ∃ k : ↥Sᶜ, 0 < A k.1 j.1)
    (hSW : ∀ i j : ↥S, 0 < A i.1 j.1 ∨ ∃ k : ↥Sᶜ, 0 < A i.1 k.1)
    (hA : A ∈ Matrix.colStochastic ℝ ι) (i j : ↥S) :
    0 < A.isospectralReductionEval S 1 i j :=
  (isUnit_and_isospectralReductionEval_one_pos_of_submatrix_compl_isPrimitive
    hprim hcol hWS hSW hA).2.2 i j

/-- When `A` is column-stochastic, `A_{Sᶜ, Sᶜ}` is primitive, and `1 - A_{S, S}` is invertible, the
complementary reduction `A.isospectralReductionEval Sᶜ 1` is primitive. -/
theorem isPrimitive_isospectralReductionEval_compl_one {A : Matrix ι ι ℝ} {S : Set ι}
    [DecidablePred (· ∈ S)] (hA : A ∈ Matrix.colStochastic ℝ ι)
    (hprim : (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val).IsPrimitive)
    (hSS : IsUnit ((1 : Matrix ↥S ↥S ℝ) - A.submatrix (Subtype.val : ↥S → ι) Subtype.val)) :
    (A.isospectralReductionEval Sᶜ 1).IsPrimitive := by
  let e : ↥Sᶜᶜ ≃ ↥S :=
    { toFun := fun x ↦ ⟨x.1, not_not.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, not_not_intro x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  set B_S : Matrix ↥S ↥S ℝ := A.submatrix (Subtype.val : ↥S → ι) Subtype.val
  set B_cc : Matrix ↥Sᶜᶜ ↥Sᶜᶜ ℝ := A.submatrix (Subtype.val : ↥Sᶜᶜ → ι) Subtype.val
  have hrein : ((1 : Matrix ↥S ↥S ℝ) - B_S).reindex e.symm e.symm =
      (1 : Matrix ↥Sᶜᶜ ↥Sᶜᶜ ℝ) - B_cc := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [e, B_S, B_cc]
    · have huv_val : (u : ι) ≠ (v : ι) := Subtype.coe_injective.ne huv
      simp [e, B_S, B_cc, huv_val, Matrix.one_apply_ne huv]
  have hUnit_cc : IsUnit ((1 : Matrix ↥Sᶜᶜ ↥Sᶜᶜ ℝ) - B_cc) := by
    rw [← hrein, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hSS
  have hρ_cc : B_cc.perronRoot < 1 :=
    (isUnit_one_sub_submatrix_iff_perronRoot_lt_one hA Sᶜᶜ).mp hUnit_cc
  have hinv_nn : ∀ u v : ↥Sᶜᶜ, 0 ≤ ((1 : Matrix ↥Sᶜᶜ ↥Sᶜᶜ ℝ) - B_cc)⁻¹ u v :=
    Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
      (fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hA) hρ_cc
  refine isPrimitive_of_le hprim fun i j ↦ ?_
  rw [Matrix.isospectralReductionEval_apply, one_smul]
  change A i.1 j.1 ≤ A i.1 j.1 + _
  refine le_add_of_nonneg_right ?_
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (Finset.sum_nonneg fun u _ ↦ ?_)
    (Matrix.nonneg_of_mem_colStochastic hA)
  exact mul_nonneg (Matrix.nonneg_of_mem_colStochastic hA) (hinv_nn u v)

end PrimitiveComplement

section BlockFormulation

/-- Canonical equivalence `σ ≃ ↥(Set.range (Sum.inr : σ → κ ⊕ σ))`. -/
@[expose]
def sumInrRangeEquiv (κ σ : Type*) : σ ≃ ↥(Set.range (Sum.inr : σ → κ ⊕ σ)) where
  toFun s := ⟨Sum.inr s, ⟨s, rfl⟩⟩
  invFun x := by
    rcases hx : x.1 with _ | s
    · exfalso; obtain ⟨s, hs⟩ := x.2; rw [hx] at hs; cases hs
    · exact s
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨_ | s, hx⟩
    · exfalso; obtain ⟨s, hs⟩ := hx; cases hs
    · rfl

@[simp]
theorem sumInrRangeEquiv_apply_coe {κ σ : Type*} (s : σ) :
    ((sumInrRangeEquiv κ σ s : ↥(Set.range (Sum.inr : σ → κ ⊕ σ))) : κ ⊕ σ) = Sum.inr s := rfl

/-- Canonical equivalence `κ ≃ ↥(Set.range (Sum.inr : σ → κ ⊕ σ))ᶜ`. -/
@[expose]
def sumInlComplRangeInrEquiv (κ σ : Type*) : κ ≃ ↥(Set.range (Sum.inr : σ → κ ⊕ σ))ᶜ where
  toFun k := ⟨Sum.inl k, by simp⟩
  invFun x := by
    rcases hx : x.1 with k | s
    · exact k
    · exfalso; exact x.2 ⟨s, hx.symm⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨k | s, hx⟩
    · rfl
    · exfalso; exact hx ⟨s, rfl⟩

@[simp]
theorem sumInlComplRangeInrEquiv_apply_coe {κ σ : Type*} (k : κ) :
    ((sumInlComplRangeInrEquiv κ σ k :
      ↥(Set.range (Sum.inr : σ → κ ⊕ σ))ᶜ) : κ ⊕ σ) = Sum.inl k := rfl

private lemma reindex_pow {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Semiring R] (e : α ≃ β) (M : Matrix α α R) (k : ℕ) :
    (M.reindex e e) ^ k = (M ^ k).reindex e e := by
  induction k with
  | zero =>
    ext u v
    by_cases h : u = v
    · subst h; simp
    · simp [h, e.symm.injective.ne h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext u v
    simp only [Matrix.mul_apply, Matrix.reindex_apply]
    rw [← e.sum_comp]
    simp [Matrix.submatrix_apply, Matrix.mul_apply]

variable {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]

/-- For a `2 × 2` block matrix `fromBlocks A_WW A_WS A_SW A_SS` on `κ ⊕ σ`, reducing onto the
second block `Set.range Sum.inr` produces `A_SS + A_SW * (ζ • 1 - A_WW)⁻¹ * A_WS`. -/
theorem isospectralReductionEval_fromBlocks_inr_reindex {R : Type*} [CommRing R]
    (A_WW : Matrix κ κ R) (A_WS : Matrix κ σ R) (A_SW : Matrix σ κ R) (A_SS : Matrix σ σ R)
    [DecidablePred (· ∈ Set.range (Sum.inr : σ → κ ⊕ σ))] (ζ : R) :
    ((Matrix.fromBlocks A_WW A_WS A_SW A_SS).isospectralReductionEval
        (Set.range (Sum.inr : σ → κ ⊕ σ)) ζ).reindex
        (sumInrRangeEquiv κ σ).symm (sumInrRangeEquiv κ σ).symm =
      A_SS + A_SW * (ζ • (1 : Matrix κ κ R) - A_WW)⁻¹ * A_WS := by
  set M := Matrix.fromBlocks A_WW A_WS A_SW A_SS
  let T : Set (κ ⊕ σ) := Set.range (Sum.inr : σ → κ ⊕ σ)
  let eS : σ ≃ ↥T := sumInrRangeEquiv κ σ
  let eW : κ ≃ ↥Tᶜ := sumInlComplRangeInrEquiv κ σ
  have hP : (ζ • (1 : Matrix ↥Tᶜ ↥Tᶜ R) - M.submatrix Subtype.val Subtype.val) =
      (ζ • (1 : Matrix κ κ R) - A_WW).reindex eW eW := by
    ext u v
    obtain ⟨k₁, rfl⟩ := eW.surjective u
    obtain ⟨k₂, rfl⟩ := eW.surjective v
    by_cases h : k₁ = k₂
    · subst h
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, smul_eq_mul]
      rfl
    · have hne_eW : eW k₁ ≠ eW k₂ := eW.injective.ne h
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h,
        Matrix.one_apply_ne hne_eW, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, smul_eq_mul, mul_zero, zero_sub, neg_inj]
      rfl
  have hPinv : (ζ • (1 : Matrix ↥Tᶜ ↥Tᶜ R) -
      M.submatrix (Subtype.val : ↥Tᶜ → κ ⊕ σ) (Subtype.val : ↥Tᶜ → κ ⊕ σ))⁻¹ =
      (ζ • (1 : Matrix κ κ R) - A_WW)⁻¹.reindex eW eW := by
    rw [hP]
    exact Matrix.inv_submatrix_equiv (ζ • (1 : Matrix κ κ R) - A_WW) eW.symm eW.symm
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.isospectralReductionEval_apply, hPinv]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  have hSS_ij : M (eS i).1 (eS j).1 = A_SS i j := rfl
  rw [hSS_ij]
  congr 1
  rw [← eW.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hWS_vj : M (eW v).1 (eS j).1 = A_WS v j := rfl
  rw [hWS_vj, ← eW.sum_comp]
  congr 1

/-- `2 × 2` block-matrix formulation of primitive-complement positive reduction: if
`Matrix.fromBlocks A_WW A_WS A_SW A_SS` is column-stochastic, `A_WW` is primitive with column sums
`< 1`, and zero entries of `A_SS` are compensated by positive entries in column `j` of `A_WS` and
row `i` of `A_SW`, then `1 - A_WW` is invertible and `A_SS + A_SW * (1 - A_WW)⁻¹ * A_WS` is
strictly positive. -/
theorem isospectralReductionEval_fromBlocks_one_pos_of_isPrimitive
    {A_WW : Matrix κ κ ℝ} {A_WS : Matrix κ σ ℝ} {A_SW : Matrix σ κ ℝ} {A_SS : Matrix σ σ ℝ}
    (hprim : A_WW.IsPrimitive)
    (hcol : ∀ j : κ, ∑ i : κ, A_WW i j < 1)
    (hWS : ∀ i j : σ, 0 < A_SS i j ∨ ∃ k : κ, 0 < A_WS k j)
    (hSW : ∀ i j : σ, 0 < A_SS i j ∨ ∃ k : κ, 0 < A_SW i k)
    (hsto : Matrix.fromBlocks A_WW A_WS A_SW A_SS ∈ Matrix.colStochastic ℝ (κ ⊕ σ)) :
    IsUnit ((1 : Matrix κ κ ℝ) - A_WW) ∧
      ∀ i j : σ, 0 < (A_SS + A_SW * ((1 : Matrix κ κ ℝ) - A_WW)⁻¹ * A_WS) i j := by
  classical
  set M := Matrix.fromBlocks A_WW A_WS A_SW A_SS
  set T : Set (κ ⊕ σ) := Set.range (Sum.inr : σ → κ ⊕ σ)
  set eS := sumInrRangeEquiv κ σ
  set eW := sumInlComplRangeInrEquiv κ σ
  have hB_eq : M.submatrix (Subtype.val : ↥Tᶜ → κ ⊕ σ) Subtype.val = A_WW.reindex eW eW := by
    ext u v
    obtain ⟨k₁, rfl⟩ := eW.surjective u
    obtain ⟨k₂, rfl⟩ := eW.surjective v
    simp [M, eW]
  have hprim_T : (M.submatrix (Subtype.val : ↥Tᶜ → κ ⊕ σ) Subtype.val).IsPrimitive := by
    obtain ⟨l, hl_pos, hl⟩ := hprim.exists_pos_pow
    refine ⟨fun u v ↦ ?_, l, hl_pos, fun u v ↦ ?_⟩
    · obtain ⟨k₁, rfl⟩ := eW.surjective u
      obtain ⟨k₂, rfl⟩ := eW.surjective v
      exact hprim.nonneg k₁ k₂
    · rw [hB_eq, reindex_pow]
      exact hl (eW.symm u) (eW.symm v)
  have hcol_T : ∀ j : ↥Tᶜ, ∑ i : ↥Tᶜ, M i.1 j.1 < 1 := fun j ↦ by
    obtain ⟨k₂, rfl⟩ := eW.surjective j
    rw [← eW.sum_comp]
    exact hcol k₂
  have hWS_T : ∀ i j : ↥T, 0 < M i.1 j.1 ∨ ∃ k : ↥Tᶜ, 0 < M k.1 j.1 := fun i j ↦ by
    obtain ⟨s₁, rfl⟩ := eS.surjective i
    obtain ⟨s₂, rfl⟩ := eS.surjective j
    rcases hWS s₁ s₂ with h1 | ⟨k, hk⟩
    · exact Or.inl (by simpa [M, eS] using h1)
    · exact Or.inr ⟨eW k, by simpa [M, eS, eW] using hk⟩
  have hSW_T : ∀ i j : ↥T, 0 < M i.1 j.1 ∨ ∃ k : ↥Tᶜ, 0 < M i.1 k.1 := fun i j ↦ by
    obtain ⟨s₁, rfl⟩ := eS.surjective i
    obtain ⟨s₂, rfl⟩ := eS.surjective j
    rcases hSW s₁ s₂ with h1 | ⟨k, hk⟩
    · exact Or.inl (by simpa [M, eS] using h1)
    · exact Or.inr ⟨eW k, by simpa [M, eS, eW] using hk⟩
  have hmain :=
    isUnit_and_isospectralReductionEval_one_pos_of_submatrix_compl_isPrimitive
      (A := M) (S := T) hprim_T hcol_T hWS_T hSW_T hsto
  have hUnit_WW : IsUnit ((1 : Matrix κ κ ℝ) - A_WW) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one
      (perronRoot_lt_one_of_colSum_lt_one hprim.nonneg hcol)
  refine ⟨hUnit_WW, fun i j ↦ ?_⟩
  have hred := isospectralReductionEval_fromBlocks_inr_reindex A_WW A_WS A_SW A_SS 1
  rw [one_smul] at hred
  rw [← hred]
  exact hmain.2.2 (eS i) (eS j)

/-- `2 × 2` block-matrix formulation of complementary primitivity: if
`Matrix.fromBlocks A_WW A_WS A_SW A_SS` is column-stochastic, `A_WW` is primitive, and `1 - A_SS`
is invertible, then `A_WW + A_WS * (1 - A_SS)⁻¹ * A_SW` is primitive. -/
theorem isPrimitive_fromBlocks_compl_reduction
    {A_WW : Matrix κ κ ℝ} {A_WS : Matrix κ σ ℝ} {A_SW : Matrix σ κ ℝ} {A_SS : Matrix σ σ ℝ}
    (hsto : Matrix.fromBlocks A_WW A_WS A_SW A_SS ∈ Matrix.colStochastic ℝ (κ ⊕ σ))
    (hprim : A_WW.IsPrimitive) (hSS : IsUnit ((1 : Matrix σ σ ℝ) - A_SS)) :
    (A_WW + A_WS * ((1 : Matrix σ σ ℝ) - A_SS)⁻¹ * A_SW).IsPrimitive := by
  have hSS_nn : ∀ i j : σ, 0 ≤ A_SS i j := fun i j ↦
    Matrix.nonneg_of_mem_colStochastic hsto (i := Sum.inr i) (j := Sum.inr j)
  have hSS_col : ∀ j : σ, ∑ i : σ, A_SS i j ≤ 1 := fun j ↦ by
    have hsum := Matrix.sum_col_of_mem_colStochastic hsto (Sum.inr j)
    rw [Fintype.sum_sum_type] at hsum
    have hleft_nn : 0 ≤ ∑ k : κ, A_WS k j := Finset.sum_nonneg fun k _ ↦
      Matrix.nonneg_of_mem_colStochastic hsto (i := Sum.inl k) (j := Sum.inr j)
    change (∑ k : κ, A_WS k j) + (∑ i : σ, A_SS i j) = 1 at hsum
    linarith
  have hρ_SS : A_SS.perronRoot < 1 :=
    (isUnit_one_sub_iff_perronRoot_lt_one_of_colSum_le_one hSS_nn hSS_col).mp hSS
  have hinv_nn : ∀ u v : σ, 0 ≤ ((1 : Matrix σ σ ℝ) - A_SS)⁻¹ u v :=
    Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hSS_nn hρ_SS
  refine isPrimitive_of_le hprim fun i j ↦ ?_
  rw [Matrix.add_apply]
  refine le_add_of_nonneg_right ?_
  simp only [Matrix.mul_apply]
  refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (Finset.sum_nonneg fun u _ ↦ ?_)
    (Matrix.nonneg_of_mem_colStochastic hsto (i := Sum.inr v) (j := Sum.inl j))
  exact mul_nonneg
    (Matrix.nonneg_of_mem_colStochastic hsto (i := Sum.inl i) (j := Sum.inr u))
    (hinv_nn u v)

end BlockFormulation

/-! ### 5. Concrete intended-domain joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete `3 × 3` irreducible column-stochastic matrix with two off-diagonal zeros (`(0, 1)` and
`(1, 0)`) whose single-vertex reduction at `m = 2` is strictly positive. -/
noncomputable def prop51FinThreeWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 0, 1 / 3;
     0, 1 / 2, 1 / 3;
     1 / 2, 1 / 2, 1 / 3]

/-- Joint non-vacuity verification of all hypotheses and conclusions of single-vertex irreducible
reduction positivity on `prop51FinThreeWitness`. -/
theorem prop51FinThreeWitness_properties :
    prop51FinThreeWitness ∈ Matrix.colStochastic ℝ (Fin 3) ∧
      prop51FinThreeWitness 0 1 = 0 ∧
      prop51FinThreeWitness 1 0 = 0 ∧
      prop51FinThreeWitness.IsIrreducible ∧
      ((∀ i : Fin 3, {j : Fin 3 | prop51FinThreeWitness i j = 0}.ncard ≤ 1) ∧
        (∀ j : Fin 3, {i : Fin 3 | prop51FinThreeWitness i j = 0}.ncard ≤ 1)) ∧
      (∀ j : Fin 3, ∑ i : Fin 3, prop51FinThreeWitness i 2 ≤
        ∑ i : Fin 3, prop51FinThreeWitness i j) ∧
      (∀ j : Fin 3, 0 < prop51FinThreeWitness 2 j) ∧
      (∀ i j : ↥({(2 : Fin 3)}ᶜ : Set (Fin 3)),
        0 < prop51FinThreeWitness.isospectralReductionEval ({(2 : Fin 3)}ᶜ : Set (Fin 3))
          prop51FinThreeWitness.perronRoot i j) := by
  have hnn : ∀ i j : Fin 3, 0 ≤ prop51FinThreeWitness i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [prop51FinThreeWitness]
  have hcol : ∀ j : Fin 3, ∑ i : Fin 3, prop51FinThreeWitness i j = 1 := by
    intro j; fin_cases j <;>
      simp [Fin.sum_univ_three, prop51FinThreeWitness] <;> norm_num
  have hsto : prop51FinThreeWitness ∈ Matrix.colStochastic ℝ (Fin 3) :=
    Matrix.mem_colStochastic_iff_sum.mpr ⟨hnn, hcol⟩
  have hrow0 : ∀ i : Fin 3, {j : Fin 3 | prop51FinThreeWitness i j = 0}.ncard ≤ 1 := by
    intro i; fin_cases i
    · refine (Set.ncard_le_ncard (t := {(1 : Fin 3)}) ?_).trans (by simp)
      intro j hj; fin_cases j <;> simp [prop51FinThreeWitness] at hj ⊢
    · refine (Set.ncard_le_ncard (t := {(0 : Fin 3)}) ?_).trans (by simp)
      intro j hj; fin_cases j <;> simp [prop51FinThreeWitness] at hj ⊢
    · refine (Set.ncard_le_ncard (t := (∅ : Set (Fin 3))) ?_).trans (by simp)
      intro j hj; fin_cases j <;> simp [prop51FinThreeWitness] at hj
  have hcol0 : ∀ j : Fin 3, {i : Fin 3 | prop51FinThreeWitness i j = 0}.ncard ≤ 1 := by
    intro j; fin_cases j
    · refine (Set.ncard_le_ncard (t := {(1 : Fin 3)}) ?_).trans (by simp)
      intro i hi; fin_cases i <;> simp [prop51FinThreeWitness] at hi ⊢
    · refine (Set.ncard_le_ncard (t := {(0 : Fin 3)}) ?_).trans (by simp)
      intro i hi; fin_cases i <;> simp [prop51FinThreeWitness] at hi ⊢
    · refine (Set.ncard_le_ncard (t := (∅ : Set (Fin 3))) ?_).trans (by simp)
      intro i hi; fin_cases i <;> simp [prop51FinThreeWitness] at hi
  have hirr : prop51FinThreeWitness.IsIrreducible :=
    (isPrimitive_of_ncard_eq_zero_le hnn ⟨hrow0, hcol0⟩ (by decide)).isIrreducible
  have hcol_min : ∀ j : Fin 3,
      ∑ i : Fin 3, prop51FinThreeWitness i 2 ≤ ∑ i : Fin 3, prop51FinThreeWitness i j := by
    intro j; rw [hcol 2, hcol j]
  have hrow_pos : ∀ j : Fin 3, 0 < prop51FinThreeWitness 2 j := by
    intro j; fin_cases j <;> norm_num [prop51FinThreeWitness]
  refine ⟨hsto, rfl, rfl, hirr, ⟨hrow0, hcol0⟩, hcol_min, hrow_pos, ?_⟩
  exact isospectralReductionEval_compl_singleton_fin_pos (by decide) 2 hirr ⟨hrow0, hcol0⟩
    hcol_min hrow_pos

/-- Concrete `4 × 4` symmetric column-stochastic matrix with exactly `m = 1` zero entry in every row
and column, reduced onto `S = {0, 1}` (`|Sᶜ| = 2 > 0`). -/
noncomputable def prop52FinFourWitness : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 3, 0, 1 / 3, 1 / 3;
     0, 1 / 3, 1 / 3, 1 / 3;
     1 / 3, 1 / 3, 1 / 3, 0;
     1 / 3, 1 / 3, 0, 1 / 3]

/-- Joint non-vacuity verification of all hypotheses and conclusions of bounded-zeros positive
reduction on `prop52FinFourWitness` with `S = {0, 1}` and `m = 1`. -/
theorem prop52FinFourWitness_properties :
    let S : Set (Fin 4) := {0, 1}
    prop52FinFourWitness ∈ Matrix.colStochastic ℝ (Fin 4) ∧
      prop52FinFourWitness 0 1 = 0 ∧
      prop52FinFourWitness 1 0 = 0 ∧
      (∀ i : Fin 4, prop52FinFourWitness i i < 1) ∧
      ((∀ i : Fin 4, {j : Fin 4 | prop52FinFourWitness i j = 0}.ncard ≤ 1) ∧
        (∀ j : Fin 4, {i : Fin 4 | prop52FinFourWitness i j = 0}.ncard ≤ 1)) ∧
      (∀ i j : Fin 4, 0 < (prop52FinFourWitness ^ 2) i j) ∧
      IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) -
        prop52FinFourWitness.submatrix (Subtype.val : ↥Sᶜ → Fin 4) Subtype.val) ∧
      (∀ i j : ↥S, 0 < prop52FinFourWitness.isospectralReductionEval S 1 i j) := by
  classical
  set S : Set (Fin 4) := {0, 1}
  have hnn : ∀ i j : Fin 4, 0 ≤ prop52FinFourWitness i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [prop52FinFourWitness]
  have hcol : ∀ j : Fin 4, ∑ i : Fin 4, prop52FinFourWitness i j = 1 := by
    intro j; fin_cases j <;>
      simp [Fin.sum_univ_four, prop52FinFourWitness] <;> norm_num
  have hsto : prop52FinFourWitness ∈ Matrix.colStochastic ℝ (Fin 4) :=
    Matrix.mem_colStochastic_iff_sum.mpr ⟨hnn, hcol⟩
  have hdiag : ∀ i : Fin 4, prop52FinFourWitness i i < 1 := by
    intro i; fin_cases i <;> norm_num [prop52FinFourWitness]
  have hrow0 : ∀ i : Fin 4, {j : Fin 4 | prop52FinFourWitness i j = 0}.ncard ≤ 1 := by
    intro i; fin_cases i
    · refine (Set.ncard_le_ncard (t := {(1 : Fin 4)}) ?_).trans (by simp)
      intro j hj; fin_cases j <;> simp [prop52FinFourWitness] at hj ⊢
    · refine (Set.ncard_le_ncard (t := {(0 : Fin 4)}) ?_).trans (by simp)
      intro j hj; fin_cases j <;> simp [prop52FinFourWitness] at hj ⊢
    · refine (Set.ncard_le_ncard (t := {(3 : Fin 4)}) ?_).trans (by simp)
      intro j hj; fin_cases j <;> simp [prop52FinFourWitness] at hj ⊢
    · refine (Set.ncard_le_ncard (t := {(2 : Fin 4)}) ?_).trans (by simp)
      intro j hj; fin_cases j <;> simp [prop52FinFourWitness] at hj ⊢
  have hcol0 : ∀ j : Fin 4, {i : Fin 4 | prop52FinFourWitness i j = 0}.ncard ≤ 1 := by
    intro j; fin_cases j
    · refine (Set.ncard_le_ncard (t := {(1 : Fin 4)}) ?_).trans (by simp)
      intro i hi; fin_cases i <;> simp [prop52FinFourWitness] at hi ⊢
    · refine (Set.ncard_le_ncard (t := {(0 : Fin 4)}) ?_).trans (by simp)
      intro i hi; fin_cases i <;> simp [prop52FinFourWitness] at hi ⊢
    · refine (Set.ncard_le_ncard (t := {(3 : Fin 4)}) ?_).trans (by simp)
      intro i hi; fin_cases i <;> simp [prop52FinFourWitness] at hi ⊢
    · refine (Set.ncard_le_ncard (t := {(2 : Fin 4)}) ?_).trans (by simp)
      intro i hi; fin_cases i <;> simp [prop52FinFourWitness] at hi ⊢
  have hcard_compl : (2 : ℤ) * ((1 : ℤ) - 1) < (Fintype.card ↥Sᶜ : ℤ) := by
    have hpos : 0 < Fintype.card ↥Sᶜ :=
      Fintype.card_pos_iff.mpr ⟨⟨2, by simp [S]⟩⟩
    omega
  have hmain := isospectralReductionEval_one_pos_of_two_mul_lt_card hsto
    (⟨0, by simp [S]⟩ : S.Nonempty) 1 hdiag ⟨hrow0, hcol0⟩ (by decide) hcard_compl
  exact ⟨hsto, rfl, rfl, hdiag, ⟨hrow0, hcol0⟩,
    sq_apply_pos_of_ncard_eq_zero_le hnn ⟨hrow0, hcol0⟩ (by decide), hmain.1, hmain.2⟩

/-- Concrete `4 × 4` column-stochastic matrix (`a = 1/4`, `S = {2, 3}`, `Sᶜ = {0, 1}`) whose `S × S`
principal block is identically zero while `A_{Sᶜ, Sᶜ}` is strictly positive with column sums `1/2`.
-/
noncomputable def prop53FinFourWitness : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 4, 1 / 4, 1, 1;
     1 / 4, 1 / 4, 0, 0;
     1 / 4, 1 / 2, 0, 0;
     1 / 4, 0, 0, 0]

/-- Joint non-vacuity verification of all hypotheses and conclusions of both primitive-complement
positive reduction and complementary primitivity on `prop53FinFourWitness` (`S = {2, 3}`). -/
theorem prop53FinFourWitness_properties :
    let S : Set (Fin 4) := {2, 3}
    prop53FinFourWitness ∈ Matrix.colStochastic ℝ (Fin 4) ∧
      (∀ i j : ↥S, prop53FinFourWitness i.1 j.1 = 0) ∧
      (prop53FinFourWitness.submatrix (Subtype.val : ↥Sᶜ → Fin 4) Subtype.val).IsPrimitive ∧
      (∀ j : ↥Sᶜ, ∑ i : ↥Sᶜ, prop53FinFourWitness i.1 j.1 < 1) ∧
      (∀ i j : ↥S, 0 < prop53FinFourWitness i.1 j.1 ∨
        ∃ k : ↥Sᶜ, 0 < prop53FinFourWitness k.1 j.1) ∧
      (∀ i j : ↥S, 0 < prop53FinFourWitness i.1 j.1 ∨
        ∃ k : ↥Sᶜ, 0 < prop53FinFourWitness i.1 k.1) ∧
      IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) -
        prop53FinFourWitness.submatrix (Subtype.val : ↥Sᶜ → Fin 4) Subtype.val) ∧
      (∀ i j : ↥S, 0 < prop53FinFourWitness.isospectralReductionEval S 1 i j) ∧
      (prop53FinFourWitness.isospectralReductionEval Sᶜ 1).IsPrimitive := by
  classical
  set S : Set (Fin 4) := {2, 3}
  have hnn : ∀ i j : Fin 4, 0 ≤ prop53FinFourWitness i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [prop53FinFourWitness]
  have hcol : ∀ j : Fin 4, ∑ i : Fin 4, prop53FinFourWitness i j = 1 := by
    intro j; fin_cases j <;>
      simp [Fin.sum_univ_four, prop53FinFourWitness] <;> norm_num
  have hsto : prop53FinFourWitness ∈ Matrix.colStochastic ℝ (Fin 4) :=
    Matrix.mem_colStochastic_iff_sum.mpr ⟨hnn, hcol⟩
  have hSS_zero : ∀ i j : ↥S, prop53FinFourWitness i.1 j.1 = 0 := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    fin_cases i <;> fin_cases j <;> simp [S, prop53FinFourWitness] at hi hj ⊢
  have hSc_mem : ∀ u : ↥Sᶜ, u.1 = 0 ∨ u.1 = 1 := by
    rintro ⟨u, hu⟩
    fin_cases u <;> simp [S] at hu ⊢
  have hprim :
      (prop53FinFourWitness.submatrix (Subtype.val : ↥Sᶜ → Fin 4) Subtype.val).IsPrimitive := by
    refine ⟨fun u v ↦ hnn u.1 v.1, 1, Nat.one_pos, fun u v ↦ ?_⟩
    rw [pow_one, Matrix.submatrix_apply]
    rcases hSc_mem u with hu | hu <;> rcases hSc_mem v with hv | hv <;>
      rw [hu, hv] <;> norm_num [prop53FinFourWitness]
  have hcol_Sc : ∀ j : ↥Sᶜ, ∑ i : ↥Sᶜ, prop53FinFourWitness i.1 j.1 < 1 := by
    intro j
    let T : Finset (Fin 4) := (Finset.univ : Finset ↥Sᶜ).map ⟨Subtype.val, Subtype.coe_injective⟩
    have hT_sub : T ⊆ ({0, 1} : Finset (Fin 4)) := by
      intro x hx
      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hx
      change u.1 = x at hu
      rcases hSc_mem u with h0 | h1
      · simp [← hu, h0]
      · simp [← hu, h1]
    have hle : ∑ i : ↥Sᶜ, prop53FinFourWitness i.1 j.1 ≤
        prop53FinFourWitness 0 j.1 + prop53FinFourWitness 1 j.1 := by
      calc ∑ i : ↥Sᶜ, prop53FinFourWitness i.1 j.1
          = ∑ x ∈ T, prop53FinFourWitness x j.1 := by rw [Finset.sum_map]; rfl
        _ ≤ ∑ x ∈ ({0, 1} : Finset (Fin 4)), prop53FinFourWitness x j.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun x _ _ ↦ hnn x j.1
        _ = prop53FinFourWitness 0 j.1 + prop53FinFourWitness 1 j.1 := by simp
    have hlt01 : prop53FinFourWitness 0 j.1 + prop53FinFourWitness 1 j.1 < 1 := by
      rcases hSc_mem j with hj | hj <;> rw [hj] <;> norm_num [prop53FinFourWitness]
    linarith
  have hWS : ∀ i j : ↥S, 0 < prop53FinFourWitness i.1 j.1 ∨
      ∃ k : ↥Sᶜ, 0 < prop53FinFourWitness k.1 j.1 := by
    intro _ ⟨j, hj⟩
    right
    refine ⟨⟨0, by simp [S]⟩, ?_⟩
    fin_cases j <;> simp [S, prop53FinFourWitness] at hj ⊢
  have hSW : ∀ i j : ↥S, 0 < prop53FinFourWitness i.1 j.1 ∨
      ∃ k : ↥Sᶜ, 0 < prop53FinFourWitness i.1 k.1 := by
    intro ⟨i, hi⟩ _
    right
    refine ⟨⟨0, by simp [S]⟩, ?_⟩
    fin_cases i <;> simp [S] at hi <;> norm_num [prop53FinFourWitness]
  have hmain := isUnit_and_isospectralReductionEval_one_pos_of_submatrix_compl_isPrimitive
    hprim hcol_Sc hWS hSW hsto
  have hSS_unit : IsUnit ((1 : Matrix ↥S ↥S ℝ) -
      prop53FinFourWitness.submatrix (Subtype.val : ↥S → Fin 4) Subtype.val) := by
    have hsub_zero :
        prop53FinFourWitness.submatrix (Subtype.val : ↥S → Fin 4)
          (Subtype.val : ↥S → Fin 4) = 0 := by
      ext i j; exact hSS_zero i j
    rw [hsub_zero, sub_zero]
    exact isUnit_one
  exact ⟨hsto, hSS_zero, hprim, hcol_Sc, hWS, hSW, hmain.1, hmain.2.2,
    isPrimitive_isospectralReductionEval_compl_one hsto hprim hSS_unit⟩

end NonVacuityWitnesses

end Papers.arxiv_2308_00063
