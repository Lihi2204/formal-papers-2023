module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josua Illian, Li Li, "Gr\"obner bases for
   bipartite determinantal ideals", arXiv:2305.01724 (v3), https://arxiv.org/abs/2305.01724v3, DOI:
   https://doi.org/10.1080/00927872.2024.2372686. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.FittingIdeal.Matrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensors, Flattenings, Subspace Varieties, and Algebraic Statistics Models

This module formalizes the tensor-algebraic and algebraic-statistics foundations from Section 3 of
*Gröbner bases for bipartite determinantal ideals* (`arXiv:2305.01724v3`):

- Order-`n` tensors, their linear equivalence with multilinear forms, contractions, scans, and the
  `2 × 2 × 2` worked example (`exampleTensor`).
- The three canonical flattenings of a `3`-tensor, the general `j`-th flattening class of an
  order-`n` tensor, and invariance of matrix rank and minor ideals across any flattening class.
- Subspace varieties of bounded multilinear rank, with equivalences to linear-map image dimensions
  and vanishing of `(b_i + 1)`-minors.
- The linear-algebraic core of the double-versus-triple determinantal comparison: the rank bound
  `rank T₃ ≤ (u - 1) * (v - 1)` from `rank T₁ ≤ u - 1` and `rank T₂ ≤ v - 1`, and the explicit
  counterexample tensor when `(u - 1) * (v - 1) > w - 1`.
- Descent of ideal equality along field extensions of multivariate polynomial rings.
- Algebraic statistics models on probability simplices: two-variable independence, three-variable
  flattening and marginal independence, conditional independence via scans, and `u`-th mixture
  models with rank subadditivity on flattenings.

## Main declarations

- `Papers.arxiv_2305_01724.Tensor`, `Papers.arxiv_2305_01724.tensorMultilinearEquiv`,
  `Papers.arxiv_2305_01724.ComplIdx`, `Papers.arxiv_2305_01724.tensorContract`,
  `Papers.arxiv_2305_01724.OtherIdx`, `Papers.arxiv_2305_01724.tensorSlice`,
  `Papers.arxiv_2305_01724.tensorScan`,
  `Papers.arxiv_2305_01724.tensorContract_singleton_eq_sum_tensorSlice`
- `Papers.arxiv_2305_01724.exampleTensor`,
  `Papers.arxiv_2305_01724.exampleTensor_contract_axis1`,
  `Papers.arxiv_2305_01724.exampleTensor_contract_axis2`,
  `Papers.arxiv_2305_01724.exampleTensor_contract_axes12`,
  `Papers.arxiv_2305_01724.exampleTensor_scan_axis0`,
  `Papers.arxiv_2305_01724.exampleTensor_scan_axis1`,
  `Papers.arxiv_2305_01724.exampleTensor_scan_axis2`
- `Papers.arxiv_2305_01724.flattening1`, `Papers.arxiv_2305_01724.flattening2`,
  `Papers.arxiv_2305_01724.flattening3`, `Papers.arxiv_2305_01724.canonicalFlattening`,
  `Papers.arxiv_2305_01724.IsFlatteningMatrix`, `Papers.arxiv_2305_01724.matrixMinors`,
  `Papers.arxiv_2305_01724.minorIdeal_eq_span_embeddings`,
  `Papers.arxiv_2305_01724.IsFlatteningMatrix.minorIdeal_eq`,
  `Papers.arxiv_2305_01724.genericTensor` (with minor ideals via `Submodule.minorsIdeal`)
- `Papers.arxiv_2305_01724.inSubspaceVariety`,
  `Papers.arxiv_2305_01724.inSubspaceVariety_iff_finrank_range_vecMulLinear`,
  `Papers.arxiv_2305_01724.inSubspaceVariety_iff_forall_det_submatrix_eq_zero`
- `Papers.arxiv_2305_01724.rank_flattening3_le_mul`,
  `Papers.arxiv_2305_01724.counterexampleTensor`,
  `Papers.arxiv_2305_01724.le_rank_flattening3_counterexampleTensor`
- `Papers.arxiv_2305_01724.comap_map_mvPolynomial_eq`,
  `Papers.arxiv_2305_01724.ideal_eq_of_map_eq`
- `Papers.arxiv_2305_01724.indepModel2`, `Papers.arxiv_2305_01724.mem_indepModel2_iff`,
  `Papers.arxiv_2305_01724.indepModel3Flattening`,
  `Papers.arxiv_2305_01724.indepModel3Marginal`, `Papers.arxiv_2305_01724.condIndepModel3`,
  `Papers.arxiv_2305_01724.mixtureModel`,
  `Papers.arxiv_2305_01724.rank_flattening1_le_of_mem_mixtureModel`
  (with probability simplices via `Convexity.StdSimplex`)

## Source correspondence

- `main.tex` (`arXiv:2305.01724v3`):
  - Section 3.3: order-`n` tensors, Definition ,
    Example , Definition , Definition .
  - Section 3.4: `j`-th flattening class, subspace varieties,
    linear-algebraic core of Proposition , Lemma .
  - Sections 3.5–3.7: equation ,
    Definition , conditional independence and `u`-th mixture models.

## Formalization notes

- Determinantal minor ideals are formulated via `(LinearMap.range M.mulVecLin).minorsIdeal`
  (`Submodule.minorsIdeal` from `TauCeti.RingTheory.FittingIdeal.Matrix`, using
  `Matrix.minorsIdeal_range_eq_span_det_submatrix`) rather than a custom `minorIdeal` definition,
  because `PaperLib.RingTheory.ReesAlgebra.JacobianDual` does not build on Lean `v4.36.0` due to
  upstream `BlockElimination`/`LinearType` errors.
- Probability simplices are formulated directly via `Convexity.StdSimplex` (`Set.range
  (fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights)`) from `TauCeti.Analysis.Convex.StdSimplex`
  rather than a custom `probSimplex` definition.
-/

@[expose] public section

namespace Papers.arxiv_2305_01724

/-! ### Section 1: Order-`n` tensors, contractions, scans, and flattenings -/

section Tensors

/-- An order-`n` tensor of shape `a : Fin n → ℕ` with entries in `K`, represented as a
multidimensional array indexed by `(i : Fin n) → Fin (a i)`. -/
abbrev Tensor {n : ℕ} (a : Fin n → ℕ) (K : Type*) : Type _ :=
  ((i : Fin n) → Fin (a i)) → K

private theorem prod_update_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {K : Type*} [CommSemiring K] (v : (i : ι) → Fin (a i) → K)
    (i : ι) (w : Fin (a i) → K) (idx : (i : ι) → Fin (a i)) :
    ∏ j : ι, Function.update v i w j (idx j) =
      w (idx i) * ∏ j ∈ Finset.univ.erase i, v j (idx j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The multilinear form on `∏ i, (Fin (a i) → K)` associated to an order-`n` tensor `X`. -/
def tensorToMultilinear {n : ℕ} {a : Fin n → ℕ} {K : Type*} [CommSemiring K]
    (X : Tensor a K) :
    MultilinearMap (RingHom.id K) (fun i : Fin n ↦ Fin (a i) → K) K where
  toFun v := ∑ idx : (i : Fin n) → Fin (a i), X idx * ∏ i : Fin n, v i (idx i)
  map_update_add' v i x y := by
    simp only [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun idx _ ↦ congrArg (X idx * ·) ?_
    rw [prod_update_eq, prod_update_eq, prod_update_eq, Pi.add_apply, add_mul]
  map_update_smul' v i c x := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [prod_update_eq, prod_update_eq, Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem tensorToMultilinear_apply {n : ℕ} {a : Fin n → ℕ} {K : Type*} [CommSemiring K]
    (X : Tensor a K) (v : (i : Fin n) → Fin (a i) → K) :
    tensorToMultilinear X v = ∑ idx : (i : Fin n) → Fin (a i), X idx * ∏ i : Fin n, v i (idx i) :=
  rfl

/-- The canonical `K`-linear equivalence between order-`n` tensors of shape `a` over `K` and
multilinear forms `K^{a_1} × ⋯ × K^{a_n} → K` with respect to the standard bases. -/
noncomputable def tensorMultilinearEquiv {n : ℕ} (a : Fin n → ℕ) (K : Type*) [CommSemiring K] :
    Tensor a K ≃ₗ[K] MultilinearMap (RingHom.id K) (fun i : Fin n ↦ Fin (a i) → K) K where
  toFun := tensorToMultilinear
  map_add' X Y := by ext v; simp [tensorToMultilinear_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by ext v; simp [tensorToMultilinear_apply, Finset.mul_sum, mul_assoc]
  invFun f idx := f fun i ↦ Pi.single (idx i) (1 : K)
  left_inv X := by
    ext idx; simp only [tensorToMultilinear_apply]
    rw [Finset.sum_eq_single idx]
    · simp
    · intro idx' _ hne
      have hex : ∃ i : Fin n, idx' i ≠ idx i := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨i, hi⟩ := hex
      have hsingle : (Pi.single (idx i) (1 : K) : Fin (a i) → K) (idx' i) = 0 :=
        Pi.single_eq_of_ne hi 1
      have hzero :
          (∏ j : Fin n, (Pi.single (idx j) (1 : K) : Fin (a j) → K) (idx' j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hsingle
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ idx) h
  right_inv f := by
    ext v
    have hv : v = fun i ↦ ∑ k : Fin (a i), v i k • Pi.single k (1 : K) := by
      ext i j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [f.map_sum]; simp only [tensorToMultilinear_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [f.map_smul_univ, smul_eq_mul, mul_comm]; simp only [RingHom.id_apply]

@[simp]
theorem tensorMultilinearEquiv_apply {n : ℕ} {a : Fin n → ℕ} {K : Type*} [CommSemiring K]
    (X : Tensor a K) (v : (i : Fin n) → Fin (a i) → K) :
    tensorMultilinearEquiv a K X v =
      ∑ idx : (i : Fin n) → Fin (a i), X idx * ∏ i : Fin n, v i (idx i) := rfl

@[simp]
theorem tensorMultilinearEquiv_symm_apply {n : ℕ} {a : Fin n → ℕ} {K : Type*} [CommSemiring K]
    (f : MultilinearMap (RingHom.id K) (fun i : Fin n ↦ Fin (a i) → K) K)
    (idx : (i : Fin n) → Fin (a i)) :
    (tensorMultilinearEquiv a K).symm f idx = f fun i ↦ Pi.single (idx i) (1 : K) := rfl

variable {n : ℕ} {a : Fin n → ℕ}

/-- Multi-indices on the complementary coordinate set `Jᶜ` of `J : Finset (Fin n)`. -/
abbrev ComplIdx (a : Fin n → ℕ) (J : Finset (Fin n)) : Type :=
  (i : (Jᶜ : Finset (Fin n))) → Fin (a i.1)

/-- Multi-indices on all coordinates other than `j : Fin n`. -/
abbrev OtherIdx (a : Fin n → ℕ) (j : Fin n) : Type := (i : {t : Fin n // t ≠ j}) → Fin (a i.1)

/-- Combine a multi-index on `Jᶜ` and a multi-index on `J` into a full multi-index on `Fin n`. -/
def extendComplIdx (J : Finset (Fin n)) (c : ComplIdx a J) (d : (i : J) → Fin (a i.1)) :
    (i : Fin n) → Fin (a i) :=
  fun i ↦ if h : i ∈ J then d ⟨i, h⟩ else c ⟨i, Finset.mem_compl.mpr h⟩

/-- Insert a coordinate value `k : Fin (a j)` at axis `j` into a multi-index on `OtherIdx a j`. -/
def insertCoord (j : Fin n) (k : Fin (a j)) (c : OtherIdx a j) : (i : Fin n) → Fin (a i) :=
  fun i ↦ if h : i = j then h ▸ k else c ⟨i, h⟩

@[simp] theorem insertCoord_self (j : Fin n) (k : Fin (a j)) (c : OtherIdx a j) :
    insertCoord j k c j = k := by simp [insertCoord]

@[simp] theorem insertCoord_ne {j i : Fin n} (h : i ≠ j) (k : Fin (a j)) (c : OtherIdx a j) :
    insertCoord j k c i = c ⟨i, h⟩ := by simp [insertCoord, h]

/-- Canonical equivalence between `ComplIdx a {j}` and `OtherIdx a j`. -/
def complIdxSingletonEquiv (a : Fin n → ℕ) (j : Fin n) : ComplIdx a {j} ≃ OtherIdx a j where
  toFun c i := c ⟨i.1, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr i.2)⟩
  invFun c i := c ⟨i.1, Finset.notMem_singleton.mp (Finset.mem_compl.mp i.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `J`-contraction `X^J` of an order-`n` tensor `X`, obtained by summing over all
multi-indices agreeing with `c` on `Jᶜ`. -/
def tensorContract {K : Type*} [AddCommMonoid K] (X : Tensor a K) (J : Finset (Fin n))
    (c : ComplIdx a J) : K :=
  ∑ idx ∈ Finset.univ.filter (fun idx : (i : Fin n) → Fin (a i) ↦
      ∀ i : (Jᶜ : Finset (Fin n)), idx i.1 = c i), X idx

/-- Reindexing `tensorContract` as a sum over multi-indices on `J`. -/
theorem tensorContract_eq_sum_subtype {K : Type*} [AddCommMonoid K] (X : Tensor a K)
    (J : Finset (Fin n)) (c : ComplIdx a J) :
    tensorContract X J c = ∑ d : (i : J) → Fin (a i.1), X (extendComplIdx J c d) := by
  unfold tensorContract
  refine (Finset.sum_bij (fun (d : (i : J) → Fin (a i.1)) _ ↦ extendComplIdx J c d)
    (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by
      simp [extendComplIdx, Finset.mem_compl.mp i.2]⟩)
    (fun d₁ _ d₂ _ h ↦ by funext ⟨i, hi⟩; simpa [extendComplIdx, hi] using congrFun h i)
    (fun idx hidx ↦ ⟨fun i ↦ idx i.1, Finset.mem_univ _, by
      have hidx' := (Finset.mem_filter.mp hidx).2; funext i; by_cases hi : i ∈ J
      · simp [extendComplIdx, hi]
      · simp only [extendComplIdx, hi, ↓reduceDIte]
        exact (hidx' ⟨i, Finset.mem_compl.mpr hi⟩).symm⟩) (fun _ _ ↦ rfl)).symm

/-- The `k`-th slice of `X` along axis `j`, fixing the `j`-th index to `k`. -/
def tensorSlice {K : Type*} (X : Tensor a K) (j : Fin n) (k : Fin (a j)) : OtherIdx a j → K :=
  fun c ↦ X (insertCoord j k c)

@[simp] theorem tensorSlice_apply {K : Type*} (X : Tensor a K) (j : Fin n) (k : Fin (a j))
    (c : OtherIdx a j) : tensorSlice X j k c = X (insertCoord j k c) := rfl

/-- The `j`-th scan `Scan(X)_j`, the set of `(n - 1)`-dimensional slices fixing the `j`-th index. -/
def tensorScan {K : Type*} (X : Tensor a K) (j : Fin n) : Set (OtherIdx a j → K) :=
  Set.range (tensorSlice X j)

/-- Contraction along a singleton axis `{j}` equals the sum of all slices along axis `j`. -/
theorem tensorContract_singleton_eq_sum_tensorSlice {K : Type*} [AddCommMonoid K]
    (X : Tensor a K) (j : Fin n) (c : ComplIdx a {j}) :
    tensorContract X {j} c = ∑ k : Fin (a j), tensorSlice X j k (complIdxSingletonEquiv a j c) := by
  rw [tensorContract_eq_sum_subtype]
  refine Finset.sum_bij (fun (d : (i : ({j} : Finset (Fin n))) → Fin (a i.1)) _ ↦
      d ⟨j, Finset.mem_singleton_self j⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun d₁ _ d₂ _ h ↦ by
      funext ⟨i, hi⟩; obtain rfl : i = j := Finset.mem_singleton.mp hi; exact h)
    (fun k _ ↦ ⟨fun i ↦ cast (congrArg (fun t ↦ Fin (a t)) (Finset.mem_singleton.mp i.2).symm) k,
      Finset.mem_univ _, rfl⟩)
    (fun d _ ↦ ?_)
  congr 1; funext i
  by_cases hi : i = j
  · subst hi; simp [extendComplIdx, insertCoord]
  · simp [extendComplIdx, insertCoord, hi, complIdxSingletonEquiv]

/-- Contraction along `{j}` indexed directly by `OtherIdx a j` equals the sum of slices. -/
theorem tensorContract_singleton_symm_eq_sum_tensorSlice {K : Type*} [AddCommMonoid K]
    (X : Tensor a K) (j : Fin n) (c : OtherIdx a j) :
    tensorContract X {j} ((complIdxSingletonEquiv a j).symm c) =
      ∑ k : Fin (a j), tensorSlice X j k c := by
  simpa using tensorContract_singleton_eq_sum_tensorSlice X j ((complIdxSingletonEquiv a j).symm c)

/-! ### Worked `2 × 2 × 2` example -/

/-- The `2 × 2 × 2` tensor with entries `0, 1, ..., 7` (`x_{ijk} = i + 2j + 4k`). -/
def exampleTensor : Tensor (fun _ : Fin 3 ↦ 2) ℕ :=
  fun idx ↦ (idx 0).val + 2 * (idx 1).val + 4 * (idx 2).val

/-- Matrix readout of a contraction of `exampleTensor` along axis `j` with row/col axes `i₁, i₂`. -/
def exampleContractMatrix (j i₁ i₂ : Fin 3) : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun r c ↦
    tensorContract exampleTensor {j} fun t ↦ if t.1 = i₁ then r else if t.1 = i₂ then c else 0

/-- Contraction of `exampleTensor` along `J = {2}` (0-indexed `{1}`) is `[[2, 10], [4, 12]]`. -/
theorem exampleTensor_contract_axis1 :
    exampleContractMatrix 1 0 2 = Matrix.of (fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then 2 else 10) else (if c = 0 then 4 else 12)) := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

/-- Contraction of `exampleTensor` along `L = {3}` (0-indexed `{2}`) is `[[4, 8], [6, 10]]`. -/
theorem exampleTensor_contract_axis2 :
    exampleContractMatrix 2 0 1 = Matrix.of (fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then 4 else 8) else (if c = 0 then 6 else 10)) := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

/-- Contraction of `exampleTensor` along `M = {2, 3}` (0-indexed `{1, 2}`) is `(12, 16)`. -/
theorem exampleTensor_contract_axes12 :
    (fun r : Fin 2 ↦ tensorContract exampleTensor ({1, 2} : Finset (Fin 3)) fun _ ↦ r) =
      ![12, 16] := by ext r; fin_cases r <;> decide

/-- Matrix readout of the `k`-th slice of `exampleTensor` along axis `j` with axes `i₁, i₂`. -/
def exampleSliceMatrix (j i₁ i₂ : Fin 3) (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun r c ↦
    tensorSlice exampleTensor j k fun t ↦ if t.1 = i₁ then r else if t.1 = i₂ then c else 0

/-- `Scan(exampleTensor)₁` (0-indexed axis `0`) is `{[[0, 2], [4, 6]], [[1, 3], [5, 7]]}`. -/
theorem exampleTensor_scan_axis0 :
    exampleSliceMatrix 0 2 1 0 = Matrix.of (fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then 0 else 2) else (if c = 0 then 4 else 6)) ∧
      exampleSliceMatrix 0 2 1 1 = Matrix.of (fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then 1 else 3) else (if c = 0 then 5 else 7)) := by
  constructor <;> (ext r c; fin_cases r <;> fin_cases c <;> decide)

/-- `Scan(exampleTensor)₂` (0-indexed axis `1`) is `{[[0, 4], [1, 5]], [[2, 6], [3, 7]]}`. -/
theorem exampleTensor_scan_axis1 :
    exampleSliceMatrix 1 0 2 0 = Matrix.of (fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then 0 else 4) else (if c = 0 then 1 else 5)) ∧
      exampleSliceMatrix 1 0 2 1 = Matrix.of (fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then 2 else 6) else (if c = 0 then 3 else 7)) := by
  constructor <;> (ext r c; fin_cases r <;> fin_cases c <;> decide)

/-- `Scan(exampleTensor)₃` (0-indexed axis `2`) is `{[[0, 2], [1, 3]], [[4, 6], [5, 7]]}`. -/
theorem exampleTensor_scan_axis2 :
    exampleSliceMatrix 2 0 1 0 = Matrix.of (fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then 0 else 2) else (if c = 0 then 1 else 3)) ∧
      exampleSliceMatrix 2 0 1 1 = Matrix.of (fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then 4 else 6) else (if c = 0 then 5 else 7)) := by
  constructor <;> (ext r c; fin_cases r <;> fin_cases c <;> decide)

/-! ### 3-dimensional tensor flattenings and general `j`-th flattening class -/

/-- The first flattening `F₁(X) = [X^(1) | ⋯ | X^(r)]` of a `3`-dimensional tensor `X`. -/
def flattening1 {m n r : ℕ} {K : Type*} (X : Fin m → Fin n → Fin r → K) :
    Matrix (Fin m) (Fin r × Fin n) K :=
  Matrix.of fun i kj ↦ X i kj.2 kj.1

/-- The second flattening `F₂(X) = [(X^(1))ᵀ | ⋯ | (X^(r))ᵀ]` of a `3`-dimensional tensor `X`. -/
def flattening2 {m n r : ℕ} {K : Type*} (X : Fin m → Fin n → Fin r → K) :
    Matrix (Fin n) (Fin r × Fin m) K :=
  Matrix.of fun j ki ↦ X ki.2 j ki.1

/-- The third flattening `F₃(X)` of a `3`-dimensional tensor `X`, with rows indexed by `Fin r` and
columns indexed by `Fin m × Fin n`. -/
def flattening3 {m n r : ℕ} {K : Type*} (X : Fin m → Fin n → Fin r → K) :
    Matrix (Fin r) (Fin m × Fin n) K :=
  Matrix.of fun k ij ↦ X ij.1 ij.2 k

@[simp] theorem flattening1_apply {m n r : ℕ} {K : Type*} (X : Fin m → Fin n → Fin r → K)
    (i : Fin m) (kj : Fin r × Fin n) : flattening1 X i kj = X i kj.2 kj.1 := rfl
@[simp] theorem flattening2_apply {m n r : ℕ} {K : Type*} (X : Fin m → Fin n → Fin r → K)
    (j : Fin n) (ki : Fin r × Fin m) : flattening2 X j ki = X ki.2 j ki.1 := rfl
@[simp] theorem flattening3_apply {m n r : ℕ} {K : Type*} (X : Fin m → Fin n → Fin r → K)
    (k : Fin r) (ij : Fin m × Fin n) : flattening3 X k ij = X ij.1 ij.2 k := rfl

/-- View a `3`-dimensional tensor `Fin m → Fin n → Fin r → K` as an order-`3` tensor of shape
`![m, n, r]`. -/
def tensor3ToTensor {m n r : ℕ} {K : Type*} (X : Fin m → Fin n → Fin r → K) :
    Tensor ![m, n, r] K :=
  fun idx ↦ X (idx 0) (idx 1) (idx 2)

/-- The canonical `j`-th flattening matrix of an order-`n` tensor `X`, with rows indexed by
`Fin (a j)` and columns indexed by `OtherIdx a j`. -/
def canonicalFlattening {K : Type*} (X : Tensor a K) (j : Fin n) :
    Matrix (Fin (a j)) (OtherIdx a j) K :=
  Matrix.of fun k c ↦ X (insertCoord j k c)

@[simp] theorem canonicalFlattening_apply {K : Type*} (X : Tensor a K) (j : Fin n) (k : Fin (a j))
    (c : OtherIdx a j) : canonicalFlattening X j k c = X (insertCoord j k c) := rfl

/-- A matrix `M` belongs to the `j`-th flattening class of `X` if it agrees with
`canonicalFlattening X j` up to a bijection on columns. -/
def IsFlatteningMatrix {K : Type*} {ι : Type*} (X : Tensor a K) (j : Fin n)
    (M : Matrix (Fin (a j)) ι K) : Prop :=
  ∃ e : ι ≃ OtherIdx a j, ∀ r c, M r c = canonicalFlattening X j r (e c)

/-- The canonical `j`-th flattening belongs to the `j`-th flattening class. -/
theorem isFlatteningMatrix_canonicalFlattening {K : Type*} (X : Tensor a K) (j : Fin n) :
    IsFlatteningMatrix X j (canonicalFlattening X j) := ⟨Equiv.refl _, fun _ _ ↦ rfl⟩

/-- `flattening1 X` belongs to the `0`-th flattening class of `tensor3ToTensor X`. -/
theorem isFlatteningMatrix_flattening1 {m n r : ℕ} {K : Type*} (X : Fin m → Fin n → Fin r → K) :
    IsFlatteningMatrix (tensor3ToTensor X) 0 (flattening1 X) :=
  ⟨⟨fun kj t ↦ match t with
      | ⟨0, h⟩ => absurd rfl h | ⟨1, _⟩ => kj.2 | ⟨2, _⟩ => kj.1,
    fun c ↦ (c ⟨2, by decide⟩, c ⟨1, by decide⟩), fun ⟨_, _⟩ ↦ rfl, fun c ↦ by
      ext ⟨t, ht⟩; fin_cases t <;> [exact absurd rfl ht; rfl; rfl]⟩, fun _ ⟨_, _⟩ ↦ rfl⟩

/-- `flattening2 X` belongs to the `1`-st flattening class of `tensor3ToTensor X`. -/
theorem isFlatteningMatrix_flattening2 {m n r : ℕ} {K : Type*} (X : Fin m → Fin n → Fin r → K) :
    IsFlatteningMatrix (tensor3ToTensor X) 1 (flattening2 X) :=
  ⟨⟨fun ki t ↦ match t with
      | ⟨0, _⟩ => ki.2 | ⟨1, h⟩ => absurd rfl h | ⟨2, _⟩ => ki.1,
    fun c ↦ (c ⟨2, by decide⟩, c ⟨0, by decide⟩), fun ⟨_, _⟩ ↦ rfl, fun c ↦ by
      ext ⟨t, ht⟩; fin_cases t <;> [rfl; exact absurd rfl ht; rfl]⟩, fun _ ⟨_, _⟩ ↦ rfl⟩

/-- `flattening3 X` belongs to the `2`-nd flattening class of `tensor3ToTensor X`. -/
theorem isFlatteningMatrix_flattening3 {m n r : ℕ} {K : Type*} (X : Fin m → Fin n → Fin r → K) :
    IsFlatteningMatrix (tensor3ToTensor X) 2 (flattening3 X) :=
  ⟨⟨fun ij t ↦ match t with
      | ⟨0, _⟩ => ij.1 | ⟨1, _⟩ => ij.2 | ⟨2, h⟩ => absurd rfl h,
    fun c ↦ (c ⟨0, by decide⟩, c ⟨1, by decide⟩), fun ⟨_, _⟩ ↦ rfl, fun c ↦ by
      ext ⟨t, ht⟩; fin_cases t <;> [rfl; rfl; exact absurd rfl ht]⟩, fun _ ⟨_, _⟩ ↦ rfl⟩

/-- Reindexing columns by an equivalence preserves the matrix rank over any commutative semiring. -/
theorem rank_eq_of_colEquiv {m ι κ K : Type*} [CommSemiring K] [Fintype ι] [Fintype κ]
    {A : Matrix m ι K} {B : Matrix m κ K} (e : ι ≃ κ) (h : ∀ r c, A r c = B r (e c)) :
    A.rank = B.rank := by
  have hrange : LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin := by
    ext x; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩; refine ⟨v ∘ e.symm, ?_⟩
      ext r; simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
      calc
        ∑ c : κ, B r c * v (e.symm c) = ∑ c : ι, B r (e c) * v (e.symm (e c)) :=
          (Equiv.sum_comp e (fun c ↦ B r c * v (e.symm c))).symm
        _ = ∑ c : ι, A r c * v c := Finset.sum_congr rfl fun c _ ↦ by simp [h]
    · rintro ⟨w, rfl⟩; refine ⟨w ∘ e, ?_⟩
      ext r; simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
      calc
        ∑ c : ι, A r c * w (e c) = ∑ c : ι, B r (e c) * w (e c) :=
          Finset.sum_congr rfl fun c _ ↦ by rw [h]
        _ = ∑ c : κ, B r c * w c := Equiv.sum_comp e (fun c ↦ B r c * w c)
  simp only [Matrix.rank]; rw [hrange]

/-- Any `j`-th flattening matrix of `X` has the same rank as `canonicalFlattening X j`. -/
theorem IsFlatteningMatrix.rank_eq_canonical {K ι : Type*} [CommSemiring K] [Fintype ι]
    {X : Tensor a K} {j : Fin n} {M : Matrix (Fin (a j)) ι K} (hM : IsFlatteningMatrix X j M) :
    M.rank = (canonicalFlattening X j).rank := by
  obtain ⟨e, he⟩ := hM; exact rank_eq_of_colEquiv e he

/-- Any two `j`-th flattening matrices of the same tensor have the same rank. -/
theorem IsFlatteningMatrix.rank_eq {K ι₁ ι₂ : Type*} [CommSemiring K] [Fintype ι₁] [Fintype ι₂]
    {X : Tensor a K} {j : Fin n} {M₁ : Matrix (Fin (a j)) ι₁ K} {M₂ : Matrix (Fin (a j)) ι₂ K}
    (h₁ : IsFlatteningMatrix X j M₁) (h₂ : IsFlatteningMatrix X j M₂) : M₁.rank = M₂.rank :=
  h₁.rank_eq_canonical.trans h₂.rank_eq_canonical.symm

/-- The set of all `u × u` minors of a matrix `M`. -/
def matrixMinors {m n R : Type*} [CommRing R] (M : Matrix m n R) (u : ℕ) : Set R :=
  Set.range fun p : (Fin u → m) × (Fin u → n) ↦ (M.submatrix p.1 p.2).det

/-- The `u`-minor ideal is equally generated by the minors indexed by injective row and column
selections `Fin u ↪ m` and `Fin u ↪ n`. -/
theorem minorIdeal_eq_span_embeddings {m n R : Type*} [CommRing R] [Fintype n] [Finite m]
    (M : Matrix m n R) (u : ℕ) :
    (LinearMap.range M.mulVecLin).minorsIdeal u =
      Ideal.span {d | ∃ (r : Fin u ↪ m) (c : Fin u ↪ n), (M.submatrix r c).det = d} := by
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix M u]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro d ⟨⟨r, c⟩, rfl⟩; dsimp only
    by_cases hr : Function.Injective r
    · by_cases hc : Function.Injective c
      · exact Ideal.subset_span ⟨⟨r, hr⟩, ⟨c, hc⟩, rfl⟩
      · simp only [Function.Injective, not_forall] at hc
        obtain ⟨i, j, hij, hne⟩ := hc
        rw [Matrix.det_zero_of_column_eq hne fun k ↦ by simp [hij]]; exact Submodule.zero_mem _
    · simp only [Function.Injective, not_forall] at hr
      obtain ⟨i, j, hij, hne⟩ := hr
      rw [Matrix.det_zero_of_row_eq hne (funext fun k ↦ by simp [hij])]; exact Submodule.zero_mem _
  · rintro d ⟨r, c, rfl⟩; exact Ideal.subset_span ⟨(r, c), rfl⟩

/-- Reindexing columns by an equivalence leaves the set of `u`-minors unchanged. -/
theorem matrixMinors_eq_of_colEquiv {m ι κ R : Type*} [CommRing R]
    {A : Matrix m ι R} {B : Matrix m κ R} (e : ι ≃ κ) (h : ∀ r c, A r c = B r (e c)) (u : ℕ) :
    matrixMinors A u = matrixMinors B u := by
  ext d; simp only [matrixMinors, Set.mem_range, Prod.exists]; constructor
  · rintro ⟨r, c, rfl⟩
    exact ⟨r, e ∘ c, congrArg Matrix.det (by ext i j; exact (h (r i) (c j)).symm)⟩
  · rintro ⟨r, c, rfl⟩
    exact ⟨r, e.symm ∘ c, congrArg Matrix.det (by ext i j; simp [h])⟩

/-- Any two `j`-th flattening matrices of the same tensor generate the same `u`-minor ideal. -/
theorem IsFlatteningMatrix.minorIdeal_eq {R ι₁ ι₂ : Type*} [CommRing R]
    [Fintype ι₁] [Fintype ι₂] {X : Tensor a R} {j : Fin n}
    {M₁ : Matrix (Fin (a j)) ι₁ R} {M₂ : Matrix (Fin (a j)) ι₂ R}
    (h₁ : IsFlatteningMatrix X j M₁) (h₂ : IsFlatteningMatrix X j M₂) (u : ℕ) :
    (LinearMap.range M₁.mulVecLin).minorsIdeal u =
      (LinearMap.range M₂.mulVecLin).minorsIdeal u := by
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix,
    Matrix.minorsIdeal_range_eq_span_det_submatrix]
  change Ideal.span (matrixMinors M₁ u) = Ideal.span (matrixMinors M₂ u)
  rw [matrixMinors_eq_of_colEquiv e₁ he₁, matrixMinors_eq_of_colEquiv e₂ he₂]

/-- The generic order-`n` tensor of polynomial indeterminates of shape `a` over `R`. -/
noncomputable def genericTensor (a : Fin n → ℕ) (R : Type*) [CommSemiring R] :
    Tensor a (MvPolynomial ((i : Fin n) → Fin (a i)) R) :=
  fun idx ↦ MvPolynomial.X idx

/-- Any two `j`-th flattening matrices of the generic variable tensor generate the exact same
`u`-minor ideal in the polynomial ring. -/
theorem IsFlatteningMatrix.minorIdeal_genericTensor_eq {R ι₁ ι₂ : Type*} [CommRing R]
    [Fintype ι₁] [Fintype ι₂] {j : Fin n}
    {M₁ : Matrix (Fin (a j)) ι₁ (MvPolynomial ((i : Fin n) → Fin (a i)) R)}
    {M₂ : Matrix (Fin (a j)) ι₂ (MvPolynomial ((i : Fin n) → Fin (a i)) R)}
    (h₁ : IsFlatteningMatrix (genericTensor a R) j M₁)
    (h₂ : IsFlatteningMatrix (genericTensor a R) j M₂) (u : ℕ) :
    (LinearMap.range M₁.mulVecLin).minorsIdeal u =
      (LinearMap.range M₂.mulVecLin).minorsIdeal u :=
  h₁.minorIdeal_eq h₂ u

end Tensors

/-! ### Section 2: Subspace varieties -/

section SubspaceVariety

variable {n : ℕ} {a : Fin n → ℕ} {K : Type*} [Field K]

/-- Membership of an order-`n` tensor `T` over a field `K` in the subspace variety of multilinear
rank at most `b : Fin n → ℕ`. -/
def inSubspaceVariety (b : Fin n → ℕ) (T : Tensor a K) : Prop :=
  ∀ i : Fin n, (canonicalFlattening T i).rank ≤ b i

/-- Over a field, matrix rank equals the dimension of the range of `Matrix.vecMulLinear`. -/
private lemma rank_eq_finrank_range_vecMulLinear {m n' : Type*} [Fintype m] [Fintype n']
    (A : Matrix m n' K) :
    A.rank = Module.finrank K (LinearMap.range A.vecMulLinear) := by
  rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose]

/-- Characterization of `inSubspaceVariety` by the linear-map image dimensions
`dim T((K^{a_i})*) ≤ b_i`. -/
theorem inSubspaceVariety_iff_finrank_range_vecMulLinear (b : Fin n → ℕ) (T : Tensor a K) :
    inSubspaceVariety b T ↔
      ∀ i : Fin n,
        Module.finrank K (LinearMap.range (canonicalFlattening T i).vecMulLinear) ≤ b i := by
  simp only [inSubspaceVariety, rank_eq_finrank_range_vecMulLinear]

/-- Characterization of `inSubspaceVariety` as the common zero set of all `(b i + 1)`-minors of
each `i`-th canonical flattening. -/
theorem inSubspaceVariety_iff_forall_det_submatrix_eq_zero (b : Fin n → ℕ) (T : Tensor a K) :
    inSubspaceVariety b T ↔
      ∀ i : Fin n, ∀ (r : Fin (b i + 1) ↪ Fin (a i)) (c : Fin (b i + 1) ↪ OtherIdx a i),
        ((canonicalFlattening T i).submatrix r c).det = 0 := by
  simp only [inSubspaceVariety, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]

/-- Characterization of `inSubspaceVariety` as the vanishing of all `(b i + 1)`-minor ideals
of the generic variable tensor evaluated at `T`. -/
theorem inSubspaceVariety_iff_minorIdeal_eval_eq_zero (b : Fin n → ℕ) (T : Tensor a K) :
    inSubspaceVariety b T ↔
      ∀ i : Fin n, ∀ p ∈
        (LinearMap.range (canonicalFlattening (genericTensor a K) i).mulVecLin).minorsIdeal
          (b i + 1),
        MvPolynomial.aeval T p = 0 := by
  rw [inSubspaceVariety_iff_forall_det_submatrix_eq_zero]
  refine forall_congr' fun i ↦ ?_
  rw [minorIdeal_eq_span_embeddings]
  constructor
  · intro h p hp
    have hle : Ideal.span {d | ∃ (r : Fin (b i + 1) ↪ Fin (a i))
          (c : Fin (b i + 1) ↪ OtherIdx a i),
          ((canonicalFlattening (genericTensor a K) i).submatrix r c).det = d} ≤
        RingHom.ker (MvPolynomial.aeval T).toRingHom := by
      rw [Ideal.span_le]
      rintro d ⟨r, c, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.map_det]
      convert h r c using 2
      ext x y; simp [canonicalFlattening, genericTensor]
    exact hle hp
  · intro h r c
    have hmem := h ((canonicalFlattening (genericTensor a K) i).submatrix r c).det
      (Ideal.subset_span ⟨r, c, rfl⟩)
    rw [AlgHom.map_det] at hmem
    convert hmem using 2
    ext x y; simp [canonicalFlattening, genericTensor]

end SubspaceVariety

/-! ### Section 3: Pure linear-algebra core of the double-versus-triple comparison -/

section DoubleVsTriple

/-- Over a field, every row of a matrix `M` is a linear combination of `M.rank` rows of `M`. -/
private theorem exists_row_combination_of_matrix {ι κ K : Type*} [Field K]
    [Finite ι] [Fintype κ] (M : Matrix ι κ K) :
    ∃ (idx : Fin M.rank → ι) (A : Matrix ι (Fin M.rank) K),
      ∀ i j, M i j = ∑ α : Fin M.rank, A i α * M (idx α) j := by
  classical
  obtain ⟨τ, a, ha, hspan, hli⟩ := exists_linearIndependent' K M.row
  have hfin : Finite τ := Finite.of_injective a ha
  have hft : Fintype τ := Fintype.ofFinite τ
  have hcard : Fintype.card τ = M.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hspan,
      Matrix.rank_eq_finrank_span_row]
  let e : Fin M.rank ≃ τ := (Fintype.equivFinOfCardEq hcard).symm
  let idx : Fin M.rank → ι := a ∘ e
  have hli' : LinearIndependent K (M.row ∘ idx) := hli.comp e e.injective
  have hrange : Set.range (M.row ∘ idx) = Set.range (M.row ∘ a) := by
    ext v; simp only [Set.mem_range, Function.comp_apply, idx]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨t, ht⟩ ↦ ⟨e.symm t, by simpa using ht⟩⟩
  have hspan' : Submodule.span K (Set.range (M.row ∘ idx)) =
      Submodule.span K (Set.range M.row) := by rw [hrange, hspan]
  let b := Module.Basis.span hli'
  have hmem (i : ι) : M.row i ∈ Submodule.span K (Set.range (M.row ∘ idx)) := by
    rw [hspan']; exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨idx, Matrix.of fun i α ↦ b.repr ⟨M.row i, hmem i⟩ α, fun i j ↦ ?_⟩
  have hcomb := b.sum_repr ⟨M.row i, hmem i⟩
  have hval := congrArg (fun x : Submodule.span K (Set.range (M.row ∘ idx)) ↦ (x : κ → K) j) hcomb
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Module.Basis.span_apply, b, Function.comp_apply, Matrix.row_apply] at hval
  simpa using hval.symm

/-- Multiplicative rank inequality for `3`-dimensional tensors over any field: if
`rank (flattening1 T) ≤ p` and `rank (flattening2 T) ≤ q`, then `rank (flattening3 T) ≤ p * q`. -/
theorem rank_flattening3_le_mul {m n r p q : ℕ} {K : Type*} [Field K]
    (T : Fin m → Fin n → Fin r → K) (h₁ : (flattening1 T).rank ≤ p)
    (h₂ : (flattening2 T).rank ≤ q) : (flattening3 T).rank ≤ p * q := by
  obtain ⟨idx₁, A, hA⟩ := exists_row_combination_of_matrix (flattening1 T)
  obtain ⟨idx₂, B, hB⟩ := exists_row_combination_of_matrix (flattening2 T)
  let L : Matrix (Fin r) (Fin (flattening1 T).rank × Fin (flattening2 T).rank) K :=
    Matrix.of fun k αβ ↦ T (idx₁ αβ.1) (idx₂ αβ.2) k
  let R : Matrix (Fin (flattening1 T).rank × Fin (flattening2 T).rank) (Fin m × Fin n) K :=
    Matrix.of fun αβ ij ↦ A ij.1 αβ.1 * B ij.2 αβ.2
  have hfac : flattening3 T = L * R := by
    ext k ⟨i, j⟩
    simp only [flattening3_apply, Matrix.mul_apply, L, R, Matrix.of_apply, Fintype.sum_prod_type]
    calc
      T i j k = ∑ α : Fin (flattening1 T).rank, A i α * T (idx₁ α) j k := hA i (k, j)
      _ = ∑ α : Fin (flattening1 T).rank,
            A i α * ∑ β : Fin (flattening2 T).rank, B j β * T (idx₁ α) (idx₂ β) k :=
            Finset.sum_congr rfl fun α _ ↦ congrArg (A i α * ·) (hB j (k, idx₁ α))
      _ = ∑ α : Fin (flattening1 T).rank, ∑ β : Fin (flattening2 T).rank,
            T (idx₁ α) (idx₂ β) k * (A i α * B j β) :=
            Finset.sum_congr rfl fun α _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  calc
    (flattening3 T).rank = (L * R).rank := by rw [hfac]
    _ ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card (Fin (flattening1 T).rank × Fin (flattening2 T).rank) := L.rank_le_card_width
    _ = (flattening1 T).rank * (flattening2 T).rank := by simp
    _ ≤ p * q := Nat.mul_le_mul h₁ h₂

/-- Rank inequality in the `(u - 1, v - 1)` parameterization of Proposition `double=triple`. -/
theorem rank_flattening3_le_pred_mul_pred {m n r u v : ℕ} {K : Type*} [Field K]
    (T : Fin m → Fin n → Fin r → K) (h₁ : (flattening1 T).rank ≤ u - 1)
    (h₂ : (flattening2 T).rank ≤ v - 1) : (flattening3 T).rank ≤ (u - 1) * (v - 1) :=
  rank_flattening3_le_mul T h₁ h₂

/-- Constructive counterexample tensor for the necessity direction of the double-versus-triple
comparison: entry `(i, j, k)` is `1` when `i < u - 1`, `j < v - 1`, and `k = i * (v - 1) + j`. -/
def counterexampleTensor (m n r u v : ℕ) (K : Type*) [Zero K] [One K] :
    Fin m → Fin n → Fin r → K :=
  fun i j k ↦ if i.val < u - 1 ∧ j.val < v - 1 ∧ k.val = i.val * (v - 1) + j.val then 1 else 0

/-- A matrix whose rows beyond index `k` vanish has rank at most `k`. -/
private theorem rank_le_of_rows_zero {m k : ℕ} {ι K : Type*} [Field K] [Fintype ι]
    (M : Matrix (Fin m) ι K) (hzero : ∀ i : Fin m, ¬i.val < k → ∀ c, M i c = 0) : M.rank ≤ k := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  let L : Matrix (Fin m) (Fin k) K := Matrix.of fun i α ↦ if i.val = α.val then 1 else 0
  let R : Matrix (Fin k) ι K := Matrix.of fun α c ↦ if h : α.val < m then M ⟨α.val, h⟩ c else 0
  refine ⟨L, R, ?_⟩; ext i c; simp only [Matrix.mul_apply, L, R, Matrix.of_apply]
  by_cases hi : i.val < k
  · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
    · simp [i.isLt]
    · intro α _ hne; have hval : i.val ≠ α.val := fun h ↦ hne (Fin.ext h.symm); simp [hval]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hzero i hi c]; symm
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hval : i.val ≠ α.val := by omega
    simp [hval]

/-- The first flattening of `counterexampleTensor` has rank at most `u - 1`. -/
theorem rank_flattening1_counterexampleTensor_le (m n r u v : ℕ) (K : Type*) [Field K] :
    (flattening1 (counterexampleTensor m n r u v K)).rank ≤ u - 1 :=
  rank_le_of_rows_zero _ fun i hi ⟨k, j⟩ ↦ by simp [flattening1, counterexampleTensor, hi]

/-- The second flattening of `counterexampleTensor` has rank at most `v - 1`. -/
theorem rank_flattening2_counterexampleTensor_le (m n r u v : ℕ) (K : Type*) [Field K] :
    (flattening2 (counterexampleTensor m n r u v K)).rank ≤ v - 1 :=
  rank_le_of_rows_zero _ fun j hj ⟨k, i⟩ ↦ by simp [flattening2, counterexampleTensor, hj]

/-- The third flattening of `counterexampleTensor` has rank at least `min ((u - 1) * (v - 1)) r`
whenever `u - 1 ≤ m` and `v - 1 ≤ n`. -/
theorem min_le_rank_flattening3_counterexampleTensor {m n r u v : ℕ} (K : Type*) [Field K]
    (hm : u - 1 ≤ m) (hn : v - 1 ≤ n) :
    min ((u - 1) * (v - 1)) r ≤ (flattening3 (counterexampleTensor m n r u v K)).rank := by
  set s := min ((u - 1) * (v - 1)) r
  by_cases hs : s = 0
  · simp [hs]
  have hvpos : 0 < v - 1 := by
    by_contra hv0; have h0 : v - 1 = 0 := by omega
    exact hs (by simp [s, h0])
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  let rowEmb : Fin s ↪ Fin r :=
    ⟨fun t ↦ ⟨t.val, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let colEmb : Fin s ↪ Fin m × Fin n :=
    ⟨fun t ↦
      (⟨t.val / (v - 1), lt_of_lt_of_le
          ((Nat.div_lt_iff_lt_mul hvpos).mpr (lt_of_lt_of_le t.isLt (min_le_left _ _))) hm⟩,
        ⟨t.val % (v - 1), lt_of_lt_of_le (Nat.mod_lt _ hvpos) hn⟩),
      fun t₁ t₂ h ↦ by
        have hq : t₁.val / (v - 1) = t₂.val / (v - 1) := congrArg (fun p ↦ p.1.val) h
        have hr : t₁.val % (v - 1) = t₂.val % (v - 1) := congrArg (fun p ↦ p.2.val) h
        apply Fin.ext
        rw [← Nat.div_add_mod' t₁.val (v - 1), ← Nat.div_add_mod' t₂.val (v - 1), hq, hr]⟩
  have hrow (t : Fin s) : (rowEmb t).val = t.val := rfl
  have hcol1 (t : Fin s) : (colEmb t).1.val = t.val / (v - 1) := rfl
  have hcol2 (t : Fin s) : (colEmb t).2.val = t.val % (v - 1) := rfl
  refine ⟨rowEmb, colEmb, ?_⟩
  have hid : (flattening3 (counterexampleTensor m n r u v K)).submatrix rowEmb colEmb = 1 := by
    ext t₁ t₂
    simp only [Matrix.submatrix_apply, flattening3_apply, counterexampleTensor, Matrix.one_apply,
      hrow, hcol1, hcol2]
    have hq : t₂.val / (v - 1) < u - 1 :=
      (Nat.div_lt_iff_lt_mul hvpos).mpr (lt_of_lt_of_le t₂.isLt (min_le_left _ _))
    have hr : t₂.val % (v - 1) < v - 1 := Nat.mod_lt _ hvpos
    have hdiv : t₂.val / (v - 1) * (v - 1) + t₂.val % (v - 1) = t₂.val :=
      Nat.div_add_mod' t₂.val (v - 1)
    by_cases heq : t₁ = t₂
    · subst heq; simp [hq, hr, hdiv]
    · have hne : t₁.val ≠ t₂.val := fun h ↦ heq (Fin.ext h); simp [hq, hr, hdiv, hne, heq]
  rw [hid, Matrix.det_one]; exact one_ne_zero

/-- Under the hypotheses of Proposition `double=triple` when `(u - 1) * (v - 1) > w - 1`,
`counterexampleTensor` has `w ≤ rank (flattening3 T)` while killing all `u`-minors of
`flattening1 T` and all `v`-minors of `flattening2 T`. -/
theorem le_rank_flattening3_counterexampleTensor {m n r u v w : ℕ} (K : Type*) [Field K]
    (hu : 2 ≤ u) (hum : u ≤ min m (r * n)) (hv : 2 ≤ v) (hvn : v ≤ min n (m * r))
    (hw : 2 ≤ w) (hwr : w ≤ min r (m * n)) (hgt : w - 1 < (u - 1) * (v - 1)) :
    (flattening1 (counterexampleTensor m n r u v K)).rank ≤ u - 1 ∧
      (flattening2 (counterexampleTensor m n r u v K)).rank ≤ v - 1 ∧
      w ≤ (flattening3 (counterexampleTensor m n r u v K)).rank := by
  refine ⟨rank_flattening1_counterexampleTensor_le m n r u v K,
    rank_flattening2_counterexampleTensor_le m n r u v K, ?_⟩
  have hle := min_le_rank_flattening3_counterexampleTensor (m := m) (n := n) (r := r)
    (u := u) (v := v) K (by omega) (by omega)
  exact le_trans (le_min (by omega) (le_trans hwr (min_le_left _ _))) hle

end DoubleVsTriple

/-! ### Section 4: Descent of ideal equality under field extensions -/

section FieldExtension

/-- Extending an ideal `I` of `MvPolynomial σ k` along a field extension `k ↪ F` and contracting
back to `MvPolynomial σ k` recovers `I` exactly. -/
theorem comap_map_mvPolynomial_eq {k F σ : Type*} [Field k] [Field F] [Algebra k F]
    (I : Ideal (MvPolynomial σ k)) :
    Ideal.comap (MvPolynomial.map (algebraMap k F))
      (Ideal.map (MvPolynomial.map (algebraMap k F)) I) = I := by
  classical
  refine le_antisymm ?_ Ideal.le_comap_map
  have hinj : LinearMap.ker (Algebra.linearMap k F) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap k F))
  obtain ⟨π, hπ⟩ := (Algebra.linearMap k F).exists_leftInverse_of_injective hinj
  have hπ_map (c : k) : π (algebraMap k F c) = c := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hπ c
  let P (g : MvPolynomial σ F) : MvPolynomial σ k :=
    AddMonoidAlgebra.ofCoeff (Finsupp.mapRange π (map_zero π) (AddMonoidAlgebra.coeff g))
  have hP_coeff (g : MvPolynomial σ F) (d : σ →₀ ℕ) : (P g).coeff d = π (g.coeff d) :=
    Finsupp.mapRange_apply (hf := map_zero π)
  have hP_zero : P 0 = 0 := by ext d; simp [hP_coeff]
  have hP_add (g₁ g₂ : MvPolynomial σ F) : P (g₁ + g₂) = P g₁ + P g₂ := by ext d; simp [hP_coeff]
  have hP_map_mul (f : MvPolynomial σ k) (g : MvPolynomial σ F) :
      P (MvPolynomial.map (algebraMap k F) f * g) = f * P g := by
    ext d; rw [hP_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [MvPolynomial.coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul, hP_coeff]
  have hP_map (f : MvPolynomial σ k) : P (MvPolynomial.map (algebraMap k F) f) = f := by
    ext d; rw [hP_coeff, MvPolynomial.coeff_map, hπ_map]
  let J₀ : Ideal (MvPolynomial σ F) :=
    { carrier := {g | ∀ r : MvPolynomial σ F, P (r * g) ∈ I}
      zero_mem' := fun r ↦ by rw [mul_zero, hP_zero]; exact I.zero_mem
      add_mem' := fun {a b} ha hb r ↦ by rw [mul_add, hP_add]; exact I.add_mem (ha r) (hb r)
      smul_mem' := fun s {g} hg r ↦ by simpa [smul_eq_mul, mul_assoc] using hg (r * s) }
  have hle : Ideal.map (MvPolynomial.map (algebraMap k F)) I ≤ J₀ := by
    rw [Ideal.map_le_iff_le_comap]; intro f hf r
    change P (r * MvPolynomial.map (algebraMap k F) f) ∈ I
    rw [mul_comm, hP_map_mul]; exact I.mul_mem_right (P r) hf
  intro f hf; simpa [hP_map] using hle hf 1

/-- If two ideals of `MvPolynomial σ k` generate the same extended ideal over a field extension
`F` of `k`, then the ideals are equal. -/
theorem ideal_eq_of_map_eq {k F σ : Type*} [Field k] [Field F] [Algebra k F]
    {I J : Ideal (MvPolynomial σ k)}
    (h : Ideal.map (MvPolynomial.map (algebraMap k F)) I =
      Ideal.map (MvPolynomial.map (algebraMap k F)) J) : I = J := by
  rw [← comap_map_mvPolynomial_eq (F := F) I, ← comap_map_mvPolynomial_eq (F := F) J, h]

end FieldExtension

/-! ### Section 5: Algebraic statistics independence and mixture models -/

section AlgebraicStatistics

/-- The scaled worked tensor `exampleTensor / 28` lies in the standard probability simplex. -/
theorem exampleTensor_div_28_mem_probSimplex :
    (fun idx : (i : Fin 3) → Fin 2 ↦ (exampleTensor idx : ℝ) / 28) ∈
      Set.range (fun s : Convexity.StdSimplex ℝ ((i : Fin 3) → Fin 2) ↦ ⇑s.weights) := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun idx ↦ by positivity, ?_⟩
  have hsum : (∑ idx : (i : Fin 3) → Fin 2, exampleTensor idx) = 28 := by decide
  calc
    (∑ idx : (i : Fin 3) → Fin 2, (exampleTensor idx : ℝ) / 28) =
        ((∑ idx : (i : Fin 3) → Fin 2, exampleTensor idx : ℕ) : ℝ) * (28 : ℝ)⁻¹ := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
    _ = 1 := by rw [hsum]; norm_num

/-- Two-variable independence model `M_{X ⊥ Y}`: probability tables of rank at most `1`. -/
def indepModel2 (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {P | (fun ij : Fin m × Fin n ↦ P ij.1 ij.2) ∈
      Set.range (fun s : Convexity.StdSimplex ℝ (Fin m × Fin n) ↦ ⇑s.weights) ∧ P.rank ≤ 1}

/-- A probability table lies in `indepModel2 m n` if and only if every joint probability factors as
the product of its row and column marginals. -/
theorem mem_indepModel2_iff {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ} :
    P ∈ indepModel2 m n ↔
      (fun ij : Fin m × Fin n ↦ P ij.1 ij.2) ∈
          Set.range (fun s : Convexity.StdSimplex ℝ (Fin m × Fin n) ↦ ⇑s.weights) ∧
        ∀ i j, P i j = (∑ j', P i j') * (∑ i', P i' j) := by
  refine and_congr_right fun hP ↦ ⟨fun hrank i j ↦ ?_, fun hfac ↦ ?_⟩
  · obtain ⟨L, R, hLR⟩ := Matrix.exists_eq_mul_of_rank_le P hrank
    have hEntry (a : Fin m) (b : Fin n) : P a b = L a 0 * R 0 b := by
      simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M a b) hLR
    have hsum1 : (∑ i' : Fin m, L i' 0) * (∑ j' : Fin n, R 0 j') = 1 := by
      have htot := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hP).2
      rw [Fintype.sum_prod_type] at htot
      calc
        (∑ i' : Fin m, L i' 0) * (∑ j' : Fin n, R 0 j') =
            ∑ i' : Fin m, ∑ j' : Fin n, L i' 0 * R 0 j' := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i' _ ↦ Finset.mul_sum ..
        _ = ∑ i' : Fin m, ∑ j' : Fin n, P i' j' :=
              Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ (hEntry i' j').symm
        _ = 1 := htot
    calc
      P i j = (L i 0 * R 0 j) * ((∑ i' : Fin m, L i' 0) * (∑ j' : Fin n, R 0 j')) := by
            rw [hsum1, mul_one, hEntry]
      _ = (L i 0 * ∑ j' : Fin n, R 0 j') * ((∑ i' : Fin m, L i' 0) * R 0 j) := by ring
      _ = (∑ j' : Fin n, L i 0 * R 0 j') * (∑ i' : Fin m, L i' 0 * R 0 j) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ j' : Fin n, P i j') * (∑ i' : Fin m, P i' j) := by simp only [hEntry]
  · have hmat : P = Matrix.vecMulVec (fun i ↦ ∑ j', P i j') (fun j ↦ ∑ i', P i' j) := by
      ext i j; exact hfac i j
    rw [hmat]; exact Matrix.rank_vecMulVec_le _ _

/-- A probability table lies in `indepModel2 m n` if and only if all of its `2 × 2` minors
`P i j * P k l - P i l * P k j` vanish. -/
theorem mem_indepModel2_iff_two_minors {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ} :
    P ∈ indepModel2 m n ↔
      (fun ij : Fin m × Fin n ↦ P ij.1 ij.2) ∈
          Set.range (fun s : Convexity.StdSimplex ℝ (Fin m × Fin n) ↦ ⇑s.weights) ∧
        ∀ i k : Fin m, ∀ j l : Fin n, P i j * P k l - P i l * P k j = 0 := by
  refine and_congr_right fun _ ↦ ?_
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  constructor
  · intro h i k j l
    by_cases hik : i = k
    · subst hik; ring
    by_cases hjl : j = l
    · subst hjl; ring
    let r : Fin 2 ↪ Fin m := ⟨![i, k], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> [rfl; exact absurd hab hik; exact absurd hab.symm hik; rfl]⟩
    let c : Fin 2 ↪ Fin n := ⟨![j, l], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> [rfl; exact absurd hab hjl; exact absurd hab.symm hjl; rfl]⟩
    have hdet := h r c; rw [Matrix.det_fin_two] at hdet; exact hdet
  · intro h r c; simpa [Matrix.det_fin_two] using h (r 0) (r 1) (c 0) (c 1)

/-- Predicate expressing that a `3`-dimensional real tensor `P` defines a joint probability
distribution on `Fin m × Fin n × Fin r`. -/
def isProbTensor3 {m n r : ℕ} (P : Fin m → Fin n → Fin r → ℝ) : Prop :=
  (fun ijk : Fin m × Fin n × Fin r ↦ P ijk.1 ijk.2.1 ijk.2.2) ∈
    Set.range (fun s : Convexity.StdSimplex ℝ (Fin m × Fin n × Fin r) ↦ ⇑s.weights)

/-- Three-variable flattening independence model `M_{X_a ⊥ (X_b, X_c)}`, requiring the `a`-th
flattening of `P` to have rank at most `1` (with `a : Fin 3` indexing the three variables). -/
def indepModel3Flattening (m n r : ℕ) (a : Fin 3) : Set (Fin m → Fin n → Fin r → ℝ) :=
  match a with
  | 0 => {P | isProbTensor3 P ∧ (flattening1 P).rank ≤ 1}
  | 1 => {P | isProbTensor3 P ∧ (flattening2 P).rank ≤ 1}
  | 2 => {P | isProbTensor3 P ∧ (flattening3 P).rank ≤ 1}

/-- Membership in `indepModel3Flattening m n r a` is equivalent to `isProbTensor3 P` together with
`rank (canonicalFlattening (tensor3ToTensor P) a) ≤ 1`. -/
theorem mem_indepModel3Flattening_iff_canonicalFlattening {m n r : ℕ} (a : Fin 3)
    {P : Fin m → Fin n → Fin r → ℝ} :
    P ∈ indepModel3Flattening m n r a ↔
      isProbTensor3 P ∧ (canonicalFlattening (tensor3ToTensor P) a).rank ≤ 1 := by
  fin_cases a
  · exact and_congr_right fun _ ↦
      (isFlatteningMatrix_flattening1 P).rank_eq_canonical.symm ▸ Iff.rfl
  · exact and_congr_right fun _ ↦
      (isFlatteningMatrix_flattening2 P).rank_eq_canonical.symm ▸ Iff.rfl
  · exact and_congr_right fun _ ↦
      (isFlatteningMatrix_flattening3 P).rank_eq_canonical.symm ▸ Iff.rfl

/-- Three-variable marginal independence model `M_{X_a ⊥ X_b}`, requiring the marginal contraction
matrix `P^{{c}}` along axis `c : Fin 3` to have rank at most `1`. -/
def indepModel3Marginal (m n r : ℕ) (c : Fin 3) : Set (Fin m → Fin n → Fin r → ℝ) :=
  match c with
  | 0 => {P | isProbTensor3 P ∧ (Matrix.of fun j k ↦ ∑ i : Fin m, P i j k).rank ≤ 1}
  | 1 => {P | isProbTensor3 P ∧ (Matrix.of fun i k ↦ ∑ j : Fin n, P i j k).rank ≤ 1}
  | 2 => {P | isProbTensor3 P ∧ (Matrix.of fun i j ↦ ∑ k : Fin r, P i j k).rank ≤ 1}

/-- Three-variable conditional independence model `M_{X_a ⊥ X_b | X_c}`, requiring every slice
matrix in `Scan(P)_c` to have rank at most `1`. -/
def condIndepModel3 (m n r : ℕ) (c : Fin 3) : Set (Fin m → Fin n → Fin r → ℝ) :=
  match c with
  | 0 => {P | isProbTensor3 P ∧ ∀ i : Fin m, (Matrix.of fun j k ↦ P i j k).rank ≤ 1}
  | 1 => {P | isProbTensor3 P ∧ ∀ j : Fin n, (Matrix.of fun i k ↦ P i j k).rank ≤ 1}
  | 2 => {P | isProbTensor3 P ∧ ∀ k : Fin r, (Matrix.of fun i j ↦ P i j k).rank ≤ 1}

/-- The `u`-th mixture model `Mixt^u(M)`: all `u`-term convex combinations of points in `M`. -/
def mixtureModel {V : Type*} [AddCommMonoid V] [Module ℝ V] (u : ℕ) (M : Set V) : Set V :=
  {P | ∃ (π : Fin u → ℝ) (Q : Fin u → V),
    π ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin u) ↦ ⇑s.weights) ∧
      (∀ l, Q l ∈ M) ∧ P = ∑ l, π l • Q l}

/-- Over a field, scalar multiplication does not increase matrix rank. -/
private theorem rank_smul_le {m n K : Type*} [Field K] [Fintype n] (c : K) (A : Matrix m n K) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

/-- Over a field, the rank of a `u`-term linear combination of matrices of rank ≤ 1 is ≤ `u`. -/
private theorem rank_sum_smul_le_card {u : ℕ} {m n K : Type*} [Field K] [Fintype n]
    (c : Fin u → K) (A : Fin u → Matrix m n K) (hA : ∀ l, (A l).rank ≤ 1) :
    (∑ l : Fin u, c l • A l).rank ≤ u := by
  have hsum : ∀ s : Finset (Fin u), (∑ l ∈ s, c l • A l).rank ≤ ∑ l ∈ s, (A l).rank := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add (rank_smul_le (c a) (A a)) ih)
  calc
    (∑ l : Fin u, c l • A l).rank ≤ ∑ l : Fin u, (A l).rank := hsum Finset.univ
    _ ≤ ∑ _l : Fin u, 1 := Finset.sum_le_sum fun l _ ↦ hA l
    _ = u := by simp

/-- A `u`-th mixture of `indepModel3Flattening m n r 0` has first flattening rank ≤ `u`. -/
theorem rank_flattening1_le_of_mem_mixtureModel {m n r u : ℕ} {P : Fin m → Fin n → Fin r → ℝ}
    (hP : P ∈ mixtureModel u (indepModel3Flattening m n r 0)) : (flattening1 P).rank ≤ u := by
  obtain ⟨π, Q, _, hQ, rfl⟩ := hP
  rw [show flattening1 (∑ l : Fin u, π l • Q l) = ∑ l : Fin u, π l • flattening1 (Q l) by
    ext i ⟨k, j⟩; simp [flattening1, Finset.sum_apply, Matrix.sum_apply]]
  exact rank_sum_smul_le_card π (fun l ↦ flattening1 (Q l)) (fun l ↦ (hQ l).2)

/-- A `u`-th mixture of `indepModel3Flattening m n r 1` has second flattening rank ≤ `u`. -/
theorem rank_flattening2_le_of_mem_mixtureModel {m n r u : ℕ} {P : Fin m → Fin n → Fin r → ℝ}
    (hP : P ∈ mixtureModel u (indepModel3Flattening m n r 1)) : (flattening2 P).rank ≤ u := by
  obtain ⟨π, Q, _, hQ, rfl⟩ := hP
  rw [show flattening2 (∑ l : Fin u, π l • Q l) = ∑ l : Fin u, π l • flattening2 (Q l) by
    ext j ⟨k, i⟩; simp [flattening2, Finset.sum_apply, Matrix.sum_apply]]
  exact rank_sum_smul_le_card π (fun l ↦ flattening2 (Q l)) (fun l ↦ (hQ l).2)

/-- A `u`-th mixture of `indepModel3Flattening m n r 2` has third flattening rank ≤ `u`. -/
theorem rank_flattening3_le_of_mem_mixtureModel {m n r u : ℕ} {P : Fin m → Fin n → Fin r → ℝ}
    (hP : P ∈ mixtureModel u (indepModel3Flattening m n r 2)) : (flattening3 P).rank ≤ u := by
  obtain ⟨π, Q, _, hQ, rfl⟩ := hP
  rw [show flattening3 (∑ l : Fin u, π l • Q l) = ∑ l : Fin u, π l • flattening3 (Q l) by
    ext k ⟨i, j⟩; simp [flattening3, Finset.sum_apply, Matrix.sum_apply]]
  exact rank_sum_smul_le_card π (fun l ↦ flattening3 (Q l)) (fun l ↦ (hQ l).2)

/-- Any `u`-th mixture of probability tensors remains a probability tensor. -/
theorem isProbTensor3_of_mem_mixtureModel {m n r u : ℕ}
    {M : Set (Fin m → Fin n → Fin r → ℝ)} (hM : ∀ Q ∈ M, isProbTensor3 Q)
    {P : Fin m → Fin n → Fin r → ℝ} (hP : P ∈ mixtureModel u M) : isProbTensor3 P := by
  obtain ⟨π, Q, hπ, hQ, rfl⟩ := hP
  have hπ' := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hπ
  have hQl (l : Fin u) :=
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp (hM (Q l) (hQ l))
  rw [isProbTensor3, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun ⟨i, j, k⟩ ↦ ?_, ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hπ'.1 l) ((hQl l).1 (i, j, k))
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
    calc
      ∑ l : Fin u, ∑ ijk : Fin m × Fin n × Fin r, π l * Q l ijk.1 ijk.2.1 ijk.2.2 =
          ∑ l : Fin u, π l * ∑ ijk : Fin m × Fin n × Fin r, Q l ijk.1 ijk.2.1 ijk.2.2 :=
            Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ l : Fin u, π l * 1 :=
            Finset.sum_congr rfl fun l _ ↦ congrArg (π l * ·) (hQl l).2
      _ = 1 := by simp [hπ'.2]

end AlgebraicStatistics

end Papers.arxiv_2305_01724
