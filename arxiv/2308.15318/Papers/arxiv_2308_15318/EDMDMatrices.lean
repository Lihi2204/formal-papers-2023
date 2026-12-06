module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason J. Bramburger, Giovanni Fantuzzi,
   "Data-driven Discovery of Invariant Measures", arXiv:2308.15318,
   https://arxiv.org/abs/2308.15318, DOI: https://doi.org/10.1098/rspa.2023.0627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2308_15318.MomentSDP

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Extended Dynamic Mode Decomposition Matrices and Data-Driven SDP

This module formalizes Section 3 and the exact-recovery analysis of Section 4.4 of Bramburger
and Fantuzzi (`arXiv:2308.15318v2`), constructing the rectangular Extended Dynamic Mode
Decomposition (EDMD) matrices from snapshot data `{(xᵢ, zᵢ)}_{i=1}^m` and formulating the
data-driven semidefinite program `MeasureSDPData`:

1. **Full-row-rank Moore–Penrose pseudoinverse and continuity**: invertibility of `B * Bᵀ`
   (`isUnit_mul_transpose_of_rank_eq`), the closed-form full-row-rank pseudoinverse
   `B.pinv = Bᵀ * (B * Bᵀ)⁻¹` (`pinv_eq_transpose_mul_inv_of_rank_eq`), right-inverse
   projections (`mulVec_pinv_projection_eq` and `sub_pinv_projection_eq`), and sequential
   full-row-rank stability, pseudoinverse convergence, and uniform entrywise boundedness
   (`eventually_rank_eq_and_tendsto_pinv`).
2. **EDMD data matrices, approximate Koopman and Lie operators, and `MeasureSDPData`**:
   snapshot monomial matrices `edmdDataMatrixP` (`P`) and `edmdDataMatrixQ` (`Q`), the
   rectangular approximate Koopman matrix `approxKoopmanMatrix` (`K_{kℓ} = Q P†`) and operator
   `approxKoopmanOp` (`𝒦_{kℓ}`), the monomial truncation projection `monomialProjectionMatrix`
   (`Θ_{kℓ}`), the approximate Lie derivative matrix `approxLieMatrix` (`L_{kℓ} = K_{kℓ} - Θ_{kℓ}`)
   and operator `approxLieOp` (`ℒ_{kℓ}`), and feasibility/optimality predicates for
   `MeasureSDPData`.
3. **Exact recovery on unisolvent polynomial snapshots**: algebraic factorization
   `edmdDataMatrixQ_eq_add_mul_edmdDataMatrixP` (`Q = (A_{kℓ} + Θ_{kℓ}) P`) for degree-`≤ d`
   polynomial maps and exact recovery `approxLieMatrix_eq_extendedInvarianceMatrix_of_rank_eq`
   (`L_{kℓ} = A_{kℓ}`) whenever `P` has full row rank.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Filter Matrix MvPolynomial Optimization.SumOfSquares Topology
open scoped Matrix

namespace Papers.arxiv_2308_15318

/-! ### Full-row-rank Moore–Penrose pseudoinverse and continuity -/

section FullRowRankPinv

private lemma conjTranspose_eq_transpose_real {p q : Type*} (B : Matrix p q ℝ) :
    Bᴴ = Bᵀ := by
  ext i j
  simp

/-- A real `p × q` matrix `B` with full row rank `Fintype.card p` has invertible Gram matrix
`B * Bᵀ`. -/
theorem isUnit_mul_transpose_of_rank_eq {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    {B : Matrix p q ℝ} (hB : B.rank = Fintype.card p) :
    IsUnit (B * Bᵀ) := by
  rw [← conjTranspose_eq_transpose_real]
  exact (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card B).mpr hB

/-- A real `p × q` matrix `B` with full row rank `Fintype.card p` satisfies
`(B * Bᵀ).det ≠ 0`. -/
theorem det_mul_transpose_ne_zero_of_rank_eq {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    {B : Matrix p q ℝ} (hB : B.rank = Fintype.card p) :
    (B * Bᵀ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_of_rank_eq hB)).ne_zero

/-- Explicit full-row-rank Moore–Penrose pseudoinverse formula `B.pinv = Bᵀ * (B * Bᵀ)⁻¹` for a
real matrix `B` with `B.rank = Fintype.card p`. -/
theorem pinv_eq_transpose_mul_inv_of_rank_eq {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    {B : Matrix p q ℝ} (hB : B.rank = Fintype.card p) :
    B.pinv = Bᵀ * (B * Bᵀ)⁻¹ := by
  have hinj : Function.Injective B.vecMul := by
    have hunit : IsUnit (B * Bᴴ) := by
      rw [conjTranspose_eq_transpose_real]
      exact isUnit_mul_transpose_of_rank_eq hB
    exact (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective B).mp hunit
  have hpinv := Matrix.pinv_eq_of_vecMul_injective hinj
  rwa [conjTranspose_eq_transpose_real] at hpinv

/-- A real matrix `B` with full row rank `Fintype.card p` is right-inverted by `B.pinv`:
`B * B.pinv = 1`. -/
theorem mul_pinv_of_rank_eq {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    {B : Matrix p q ℝ} (hB : B.rank = Fintype.card p) :
    B * B.pinv = 1 := by
  have hunit : IsUnit (B * Bᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_of_rank_eq hB)
  calc B * B.pinv
      = B * (Bᵀ * (B * Bᵀ)⁻¹) := by rw [pinv_eq_transpose_mul_inv_of_rank_eq hB]
    _ = (B * Bᵀ) * (B * Bᵀ)⁻¹ := by rw [Matrix.mul_assoc]
    _ = 1 := (B * Bᵀ).mul_nonsing_inv hunit

/-- Orthogonal projection onto an affine slice: if `B' * B'.pinv = 1`, then
`y' := (1 - B'.pinv * B') *ᵥ yBar + B'.pinv *ᵥ c` satisfies `B' *ᵥ y' = c`. -/
theorem mulVec_pinv_projection_eq {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q]
    {B' : Matrix p q ℝ} (hB' : B' * B'.pinv = 1) (yBar : q → ℝ) (c : p → ℝ) :
    B'.mulVec ((1 - B'.pinv * B').mulVec yBar + B'.pinv.mulVec c) = c := by
  have hker : B' * (1 - B'.pinv * B') = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hker, Matrix.zero_mulVec, zero_add,
    Matrix.mulVec_mulVec, hB', Matrix.one_mulVec]

/-- Perturbation identity for Moore–Penrose affine projections: when `B *ᵥ yBar = c`, the
difference `((1 - B'.pinv * B') *ᵥ yBar + B'.pinv *ᵥ c) - yBar` equals
`B'.pinv *ᵥ ((B - B') *ᵥ yBar)`. -/
theorem sub_pinv_projection_eq {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    {B B' : Matrix p q ℝ} {yBar : q → ℝ} {c : p → ℝ} (hB : B.mulVec yBar = c) :
    ((1 - B'.pinv * B').mulVec yBar + B'.pinv.mulVec c) - yBar =
      B'.pinv.mulVec ((B - B').mulVec yBar) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, ← hB,
    Matrix.mul_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  abel

/-- Sequential continuity and uniform boundedness of the Moore–Penrose pseudoinverse at a
full-row-rank real matrix `B`: if `Bm m → B` entrywise and `B.rank = Fintype.card p`, then
eventually `Bm m` has full row rank `Fintype.card p`, `(Bm m).pinv → B.pinv`, and the entries of
`(Bm m).pinv` are eventually uniformly bounded. -/
theorem eventually_rank_eq_and_tendsto_pinv {p q : Type*} [Fintype p] [Fintype q]
    {B : Matrix p q ℝ} (hB : B.rank = Fintype.card p)
    {Bm : ℕ → Matrix p q ℝ} (hBm : Tendsto Bm atTop (𝓝 B)) :
    (∀ᶠ m in atTop, (Bm m).rank = Fintype.card p) ∧
      Tendsto (fun m ↦ (Bm m).pinv) atTop (𝓝 B.pinv) ∧
      ∃ C : ℝ, ∀ᶠ m in atTop, ∀ i j, |(Bm m).pinv i j| ≤ C := by
  classical
  have hBBt : Tendsto (fun m ↦ Bm m * (Bm m)ᵀ) atTop (𝓝 (B * Bᵀ)) :=
    ((continuous_id.matrix_mul continuous_id.matrix_transpose).tendsto B).comp hBm
  have hdet_lim : Tendsto (fun m ↦ (Bm m * (Bm m)ᵀ).det) atTop (𝓝 (B * Bᵀ).det) :=
    (continuous_id.matrix_det.tendsto (B * Bᵀ)).comp hBBt
  have hdet_ne : (B * Bᵀ).det ≠ 0 := det_mul_transpose_ne_zero_of_rank_eq hB
  have hev_det : ∀ᶠ m in atTop, (Bm m * (Bm m)ᵀ).det ≠ 0 :=
    hdet_lim.eventually_ne hdet_ne
  have hev_rank : ∀ᶠ m in atTop, (Bm m).rank = Fintype.card p := by
    refine hev_det.mono fun m hm ↦ ?_
    have hunit : IsUnit (Bm m * (Bm m)ᵀ) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hm.isUnit
    rw [← conjTranspose_eq_transpose_real] at hunit
    exact (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card (Bm m)).mp hunit
  have hinv_cont : ContinuousAt Inv.inv (B * Bᵀ) := by
    refine continuousAt_matrix_inv (B * Bᵀ) ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet_ne
  have hinv_lim : Tendsto (fun m ↦ (Bm m * (Bm m)ᵀ)⁻¹) atTop (𝓝 (B * Bᵀ)⁻¹) :=
    hinv_cont.tendsto.comp hBBt
  have ht_lim : Tendsto (fun m ↦ (Bm m)ᵀ) atTop (𝓝 Bᵀ) :=
    (continuous_id.matrix_transpose.tendsto B).comp hBm
  have hprod_lim :
      Tendsto (fun m ↦ (Bm m)ᵀ * (Bm m * (Bm m)ᵀ)⁻¹) atTop (𝓝 (Bᵀ * (B * Bᵀ)⁻¹)) :=
    ((continuous_fst.matrix_mul continuous_snd).tendsto (Bᵀ, (B * Bᵀ)⁻¹)).comp
      (ht_lim.prodMk_nhds hinv_lim)
  have hpinv_lim : Tendsto (fun m ↦ (Bm m).pinv) atTop (𝓝 B.pinv) := by
    rw [pinv_eq_transpose_mul_inv_of_rank_eq hB]
    refine hprod_lim.congr' ?_
    refine hev_rank.mono fun m hm ↦ ?_
    exact (pinv_eq_transpose_mul_inv_of_rank_eq hm).symm
  let C : ℝ := 1 + ∑ i : q, ∑ j : p, |B.pinv i j|
  have hev_bound : ∀ᶠ m in atTop, ∀ i j, |(Bm m).pinv i j| ≤ C := by
    have h_entry : ∀ i j, ∀ᶠ m in atTop, |(Bm m).pinv i j| ≤ |B.pinv i j| + 1 := by
      intro i j
      have hij : Tendsto (fun m ↦ (Bm m).pinv i j) atTop (𝓝 (B.pinv i j)) :=
        ((continuous_apply_apply i j).tendsto B.pinv).comp hpinv_lim
      refine (Metric.tendsto_nhds.mp hij 1 zero_lt_one).mono fun m hm ↦ ?_
      rw [Real.dist_eq] at hm
      have habs : |(Bm m).pinv i j| - |B.pinv i j| ≤ |(Bm m).pinv i j - B.pinv i j| :=
        abs_sub_abs_le_abs_sub _ _
      linarith
    refine (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ h_entry i j).mono
      fun m hm i j ↦ ?_
    have hle1 : |B.pinv i j| ≤ ∑ j' : p, |B.pinv i j'| :=
      Finset.single_le_sum (f := fun j' : p ↦ |B.pinv i j'|)
        (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hle2 : ∑ j' : p, |B.pinv i j'| ≤ ∑ i' : q, ∑ j' : p, |B.pinv i' j'| :=
      Finset.single_le_sum (f := fun i' : q ↦ ∑ j' : p, |B.pinv i' j'|)
        (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith [hm i j]
  exact ⟨hev_rank, hpinv_lim, C, hev_bound⟩

end FullRowRankPinv

/-! ### EDMD snapshot matrices, approximate Koopman and Lie operators, and `MeasureSDPData` -/

section EDMDDefinitions

/-- EDMD state-snapshot dictionary matrix `P ∈ ℝ^{ℓ_x × m}` whose `i`-th column is the vector
`monomialVec l (x i)` of degree-`≤ l` monomials evaluated at `x i`. -/
@[nolint defsWithUnderscore]
noncomputable def edmdDataMatrixP {n : ℕ} (l m : ℕ) (x : Fin m → Fin n → ℝ) :
    Matrix (BoundedDegreeIndex (Fin n) l) (Fin m) ℝ :=
  Matrix.of fun α i ↦ monomialVec l (x i) α

/-- Explicit definitional formula for `edmdDataMatrixP`. -/
theorem edmdDataMatrixP_def {n : ℕ} (l m : ℕ) (x : Fin m → Fin n → ℝ) :
    edmdDataMatrixP l m x = Matrix.of fun α i ↦ monomialVec l (x i) α := by
  unfold edmdDataMatrixP
  rfl

/-- Entry `(α, i)` of `edmdDataMatrixP l m x`. -/
@[simp, grind =] lemma edmdDataMatrixP_apply {n : ℕ} (l m : ℕ) (x : Fin m → Fin n → ℝ)
    (α : BoundedDegreeIndex (Fin n) l) (i : Fin m) :
    edmdDataMatrixP l m x α i = monomialVec l (x i) α := by
  unfold edmdDataMatrixP
  rfl

/-- Column `i` of `edmdDataMatrixP l m x` equals `monomialVec l (x i)`. -/
theorem edmdDataMatrixP_col {n : ℕ} (l m : ℕ) (x : Fin m → Fin n → ℝ) (i : Fin m) :
    (edmdDataMatrixP l m x).col i = monomialVec l (x i) := by
  ext α
  simp

/-- EDMD successor-snapshot dictionary matrix `Q ∈ ℝ^{k_x × m}` whose `i`-th column is the vector
`monomialVec k (z i)` of degree-`≤ k` monomials evaluated at `z i`. -/
@[nolint defsWithUnderscore]
noncomputable def edmdDataMatrixQ {n : ℕ} (k m : ℕ) (z : Fin m → Fin n → ℝ) :
    Matrix (BoundedDegreeIndex (Fin n) k) (Fin m) ℝ :=
  Matrix.of fun α i ↦ monomialVec k (z i) α

/-- Explicit definitional formula for `edmdDataMatrixQ`. -/
theorem edmdDataMatrixQ_def {n : ℕ} (k m : ℕ) (z : Fin m → Fin n → ℝ) :
    edmdDataMatrixQ k m z = Matrix.of fun α i ↦ monomialVec k (z i) α := by
  unfold edmdDataMatrixQ
  rfl

/-- Entry `(α, i)` of `edmdDataMatrixQ k m z`. -/
@[simp, grind =] lemma edmdDataMatrixQ_apply {n : ℕ} (k m : ℕ) (z : Fin m → Fin n → ℝ)
    (α : BoundedDegreeIndex (Fin n) k) (i : Fin m) :
    edmdDataMatrixQ k m z α i = monomialVec k (z i) α := by
  unfold edmdDataMatrixQ
  rfl

/-- Column `i` of `edmdDataMatrixQ k m z` equals `monomialVec k (z i)`. -/
theorem edmdDataMatrixQ_col {n : ℕ} (k m : ℕ) (z : Fin m → Fin n → ℝ) (i : Fin m) :
    (edmdDataMatrixQ k m z).col i = monomialVec k (z i) := by
  ext α
  simp

/-- Rectangular EDMD approximate Koopman matrix `K_{kℓ} := Q P† ∈ ℝ^{k_x × ℓ_x}`. -/
@[nolint defsWithUnderscore]
noncomputable def approxKoopmanMatrix {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ) :
    Matrix (BoundedDegreeIndex (Fin n) k) (BoundedDegreeIndex (Fin n) l) ℝ :=
  edmdDataMatrixQ k m z * (edmdDataMatrixP l m x).pinv

/-- Explicit definitional formula for `approxKoopmanMatrix`. -/
theorem approxKoopmanMatrix_def {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ) :
    approxKoopmanMatrix k l m x z =
      edmdDataMatrixQ k m z * (edmdDataMatrixP l m x).pinv := by
  unfold approxKoopmanMatrix
  rfl

/-- Rectangular EDMD approximate Koopman operator `𝒦_{kℓ}` sending a degree-`≤ k` polynomial
coefficient vector `c` to the function `pt ↦ c ⬝ᵥ (K_{kℓ} *ᵥ monomialVec l pt)`. -/
@[nolint defsWithUnderscore]
noncomputable def approxKoopmanOp {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ) :
    (BoundedDegreeIndex (Fin n) k → ℝ) →ₗ[ℝ] (Fin n → ℝ) → ℝ where
  toFun c pt := dotProduct c ((approxKoopmanMatrix k l m x z).mulVec (monomialVec l pt))
  map_add' c₁ c₂ := by
    ext pt
    simp [add_dotProduct]
  map_smul' r c := by
    ext pt
    simp [smul_dotProduct]

/-- Explicit definitional formula for `approxKoopmanOp`. -/
theorem approxKoopmanOp_def {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ) :
    ⇑(approxKoopmanOp k l m x z) =
      fun c pt ↦ dotProduct c ((approxKoopmanMatrix k l m x z).mulVec (monomialVec l pt)) := by
  unfold approxKoopmanOp
  rfl

/-- Pointwise evaluation of `approxKoopmanOp`. -/
@[simp, grind =] lemma approxKoopmanOp_apply {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ)
    (c : BoundedDegreeIndex (Fin n) k → ℝ) (pt : Fin n → ℝ) :
    approxKoopmanOp k l m x z c pt =
      dotProduct c ((approxKoopmanMatrix k l m x z).mulVec (monomialVec l pt)) := by
  unfold approxKoopmanOp
  rfl

/-- Monomial truncation projection matrix `Θ_{kℓ} ∈ ℝ^{k_x × ℓ_x}` whose `(α, β)`-entry is `1`
if `α = β` and `0` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def monomialProjectionMatrix {n : ℕ} (k l : ℕ) :
    Matrix (BoundedDegreeIndex (Fin n) k) (BoundedDegreeIndex (Fin n) l) ℝ :=
  Matrix.of fun α β ↦ if α.1 = β.1 then 1 else 0

/-- Explicit definitional formula for `monomialProjectionMatrix`. -/
theorem monomialProjectionMatrix_def {n : ℕ} (k l : ℕ) :
    monomialProjectionMatrix k l =
      Matrix.of fun (α : BoundedDegreeIndex (Fin n) k) (β : BoundedDegreeIndex (Fin n) l) ↦
        if α.1 = β.1 then 1 else 0 := by
  unfold monomialProjectionMatrix
  rfl

/-- Entry `(α, β)` of `monomialProjectionMatrix k l`. -/
@[simp, grind =] lemma monomialProjectionMatrix_apply {n : ℕ} (k l : ℕ)
    (α : BoundedDegreeIndex (Fin n) k) (β : BoundedDegreeIndex (Fin n) l) :
    monomialProjectionMatrix k l α β = if α.1 = β.1 then 1 else 0 := by
  unfold monomialProjectionMatrix
  rfl

/-- When `k ≤ l`, `Θ_{kℓ}` extracts the degree-`≤ k` monomial vector from `monomialVec l pt`:
`Θ_{kℓ} *ᵥ monomialVec l pt = monomialVec k pt`. -/
theorem monomialProjectionMatrix_mulVec {n k l : ℕ} (hkl : k ≤ l) (pt : Fin n → ℝ) :
    (monomialProjectionMatrix k l).mulVec (monomialVec l pt) = monomialVec k pt := by
  ext α
  simp only [Matrix.mulVec, dotProduct, monomialProjectionMatrix_apply]
  let αl : BoundedDegreeIndex (Fin n) l := ⟨α.1, α.2.trans hkl⟩
  rw [Finset.sum_eq_single αl]
  · simp [αl]
  · intro β _ hβ
    have hne : α.1 ≠ β.1 := fun h ↦ hβ (Subtype.ext h.symm)
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ αl))

/-- Rectangular EDMD approximate Lie derivative matrix `L_{kℓ} := K_{kℓ} - Θ_{kℓ}`. -/
@[nolint defsWithUnderscore]
noncomputable def approxLieMatrix {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ) :
    Matrix (BoundedDegreeIndex (Fin n) k) (BoundedDegreeIndex (Fin n) l) ℝ :=
  approxKoopmanMatrix k l m x z - monomialProjectionMatrix k l

/-- Explicit definitional formula for `approxLieMatrix`. -/
theorem approxLieMatrix_def {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ) :
    approxLieMatrix k l m x z =
      approxKoopmanMatrix k l m x z - monomialProjectionMatrix k l := by
  unfold approxLieMatrix
  rfl

/-- Rectangular EDMD approximate Lie derivative operator `ℒ_{kℓ}` sending a degree-`≤ k`
polynomial coefficient vector `c` to `pt ↦ c ⬝ᵥ (L_{kℓ} *ᵥ monomialVec l pt)`. -/
@[nolint defsWithUnderscore]
noncomputable def approxLieOp {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ) :
    (BoundedDegreeIndex (Fin n) k → ℝ) →ₗ[ℝ] (Fin n → ℝ) → ℝ where
  toFun c pt := dotProduct c ((approxLieMatrix k l m x z).mulVec (monomialVec l pt))
  map_add' c₁ c₂ := by
    ext pt
    simp [add_dotProduct]
  map_smul' r c := by
    ext pt
    simp [smul_dotProduct]

/-- Explicit definitional formula for `approxLieOp`. -/
theorem approxLieOp_def {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ) :
    ⇑(approxLieOp k l m x z) =
      fun c pt ↦ dotProduct c ((approxLieMatrix k l m x z).mulVec (monomialVec l pt)) := by
  unfold approxLieOp
  rfl

/-- Pointwise evaluation of `approxLieOp`. -/
@[simp, grind =] lemma approxLieOp_apply {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ)
    (c : BoundedDegreeIndex (Fin n) k → ℝ) (pt : Fin n → ℝ) :
    approxLieOp k l m x z c pt =
      dotProduct c ((approxLieMatrix k l m x z).mulVec (monomialVec l pt)) := by
  unfold approxLieOp
  rfl

/-- Identity `(ℒ_{kℓ} g)(pt) = (𝒦_{kℓ} g)(pt) - g(pt)` for `g(pt) = c ⬝ᵥ monomialVec k pt` when
`k ≤ l`. -/
theorem approxLieOp_eq_sub {n k l m : ℕ} (hkl : k ≤ l)
    (x z : Fin m → Fin n → ℝ) (c : BoundedDegreeIndex (Fin n) k → ℝ) (pt : Fin n → ℝ) :
    approxLieOp k l m x z c pt =
      approxKoopmanOp k l m x z c pt - dotProduct c (monomialVec k pt) := by
  rw [approxLieOp_apply, approxLieMatrix_def, Matrix.sub_mulVec, dotProduct_sub,
    monomialProjectionMatrix_mulVec hkl pt, approxKoopmanOp_apply]

/-- Feasibility for the data-driven semidefinite program `MeasureSDPData` built from `m`
snapshots `(x, z)` at degree pair `(k, l)`. -/
@[nolint defsWithUnderscore]
noncomputable def MeasureSDPDataFeasible {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (k l m : ℕ)
    (x z : Fin m → Fin n → ℝ) (y : BoundedDegreeIndex (Fin n) l → ℝ) : Prop :=
  (approxLieMatrix k l m x z).mulVec y = 0 ∧
    y ⟨0, Nat.zero_le _⟩ = 1 ∧
    ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosSemidef

/-- Explicit definitional formula for `MeasureSDPDataFeasible`. -/
theorem measureSDPDataFeasible_def {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (k l m : ℕ)
    (x z : Fin m → Fin n → ℝ) (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    MeasureSDPDataFeasible S k l m x z y =
      ((approxLieMatrix k l m x z).mulVec y = 0 ∧
        y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosSemidef) :=
  by rfl

/-- Characterization of `MeasureSDPDataFeasible`. -/
@[simp, grind =] theorem measureSDPDataFeasible_iff {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {k l m : ℕ}
    {x z : Fin m → Fin n → ℝ} {y : BoundedDegreeIndex (Fin n) l → ℝ} :
    MeasureSDPDataFeasible S k l m x z y ↔
      (approxLieMatrix k l m x z).mulVec y = 0 ∧
        y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosSemidef :=
  Iff.rfl

/-- Strict (Slater) feasibility for `MeasureSDPData`, requiring strict positive definiteness of
every localizing moment matrix `M(σⱼ y)`. -/
@[nolint defsWithUnderscore]
noncomputable def MeasureSDPDataStrictlyFeasible {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (k l m : ℕ)
    (x z : Fin m → Fin n → ℝ) (y : BoundedDegreeIndex (Fin n) l → ℝ) : Prop :=
  (approxLieMatrix k l m x z).mulVec y = 0 ∧
    y ⟨0, Nat.zero_le _⟩ = 1 ∧
    ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosDef

/-- Explicit definitional formula for `MeasureSDPDataStrictlyFeasible`. -/
theorem measureSDPDataStrictlyFeasible_def {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (k l m : ℕ)
    (x z : Fin m → Fin n → ℝ) (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    MeasureSDPDataStrictlyFeasible S k l m x z y =
      ((approxLieMatrix k l m x z).mulVec y = 0 ∧
        y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosDef) :=
  by rfl

/-- Characterization of `MeasureSDPDataStrictlyFeasible`. -/
@[simp, grind =] theorem measureSDPDataStrictlyFeasible_iff {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {k l m : ℕ}
    {x z : Fin m → Fin n → ℝ} {y : BoundedDegreeIndex (Fin n) l → ℝ} :
    MeasureSDPDataStrictlyFeasible S k l m x z y ↔
      (approxLieMatrix k l m x z).mulVec y = 0 ∧
        y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosDef :=
  Iff.rfl

/-- Every strictly feasible point of `MeasureSDPData` is feasible. -/
theorem MeasureSDPDataStrictlyFeasible.toFeasible {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {k l m : ℕ}
    {x z : Fin m → Fin n → ℝ} {y : BoundedDegreeIndex (Fin n) l → ℝ}
    (hy : MeasureSDPDataStrictlyFeasible S k l m x z y) :
    MeasureSDPDataFeasible S k l m x z y :=
  ⟨hy.1, hy.2.1, fun j ↦ (hy.2.2 j).posSemidef⟩

/-- Optimality of `y` for `MeasureSDPData` with objective `cost`. -/
@[nolint defsWithUnderscore]
noncomputable def IsMeasureSDPDataOptimal {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (k l m : ℕ)
    (x z : Fin m → Fin n → ℝ)
    (cost : (BoundedDegreeIndex (Fin n) l → ℝ) → ℝ)
    (y : BoundedDegreeIndex (Fin n) l → ℝ) : Prop :=
  MeasureSDPDataFeasible S k l m x z y ∧
    ∀ w, MeasureSDPDataFeasible S k l m x z w → cost y ≤ cost w

/-- Explicit definitional formula for `IsMeasureSDPDataOptimal`. -/
theorem isMeasureSDPDataOptimal_def {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (k l m : ℕ)
    (x z : Fin m → Fin n → ℝ)
    (cost : (BoundedDegreeIndex (Fin n) l → ℝ) → ℝ)
    (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    IsMeasureSDPDataOptimal S k l m x z cost y =
      (MeasureSDPDataFeasible S k l m x z y ∧
        ∀ w, MeasureSDPDataFeasible S k l m x z w → cost y ≤ cost w) :=
  by rfl

/-- Characterization of `IsMeasureSDPDataOptimal`. -/
@[simp, grind =] theorem isMeasureSDPDataOptimal_iff {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {k l m : ℕ}
    {x z : Fin m → Fin n → ℝ}
    {cost : (BoundedDegreeIndex (Fin n) l → ℝ) → ℝ}
    {y : BoundedDegreeIndex (Fin n) l → ℝ} :
    IsMeasureSDPDataOptimal S k l m x z cost y ↔
      MeasureSDPDataFeasible S k l m x z y ∧
        ∀ w, MeasureSDPDataFeasible S k l m x z w → cost y ≤ cost w :=
  Iff.rfl

end EDMDDefinitions

/-! ### Exact recovery on unisolvent polynomial snapshots -/

section ExactRecovery

private lemma truncatedRieszFunctional_monomialVec_eq_eval {n r : ℕ}
    (pt : Fin n → ℝ) {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ r) :
    truncatedRieszFunctional (monomialVec r pt) p = eval pt p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsdeg : s.degree ≤ r := (le_totalDegree hs).trans hp
  rw [truncatedRieszFunctional_monomial_of_le _ hsdeg]
  have hmon : monomial s (p.coeff s) = C (p.coeff s) * monomial s 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hmon, map_mul, eval_C, eval_monomial_eq_monomialVec pt ⟨s, hsdeg⟩]

/-- **Exact Snapshot Matrix Factorization**: if `z i = F.evalMap (x i)` for all `i : Fin m` and
`d * k ≤ l`, then `Q = (A_{kℓ} + Θ_{kℓ}) * P`. -/
theorem edmdDataMatrixQ_eq_add_mul_edmdDataMatrixP {n d k l m : ℕ}
    (F : PolyMapData n d) (hkl : d * k ≤ l) {x z : Fin m → Fin n → ℝ}
    (hz : ∀ i : Fin m, z i = F.evalMap (x i)) :
    edmdDataMatrixQ k m z =
      (extendedInvarianceMatrix F k l + monomialProjectionMatrix k l) *
        edmdDataMatrixP l m x := by
  have hkle : k ≤ l := (Nat.le_mul_of_pos_left k F.d_pos).trans hkl
  ext α i
  have hcol :
      (((extendedInvarianceMatrix F k l + monomialProjectionMatrix k l) *
        edmdDataMatrixP l m x :
        Matrix (BoundedDegreeIndex (Fin n) k) (Fin m) ℝ)) α i =
      ((extendedInvarianceMatrix F k l).mulVec (monomialVec l (x i))) α +
        ((monomialProjectionMatrix k l).mulVec (monomialVec l (x i))) α := by
    rw [Matrix.add_mul]
    rfl
  rw [hcol, edmdDataMatrixQ_apply, hz i, ← eval_monomial_eq_monomialVec,
    ← F.eval_pullbackPoly, extendedInvarianceMatrix_mulVec_eq F hkl,
    invarianceMatrix_mulVec_apply, monomialProjectionMatrix_mulVec hkle (x i),
    ← eval_monomial_eq_monomialVec (x i) α]
  have hsub_eq :
      (fun β : BoundedDegreeIndex (Fin n) (d * k) ↦
        monomialVec l (x i) ⟨β.1, β.2.trans hkl⟩) =
      monomialVec (d * k) (x i) := by
    ext β
    rfl
  have hpdeg : (F.pullbackPoly (monomial α.1 1) - monomial α.1 1).totalDegree ≤ d * k := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (F.totalDegree_pullbackPoly_le _).trans
        (Nat.mul_le_mul_left d ((totalDegree_monomial_le _ _).trans α.2))
    · exact (totalDegree_monomial_le _ _).trans
        (α.2.trans (Nat.le_mul_of_pos_left k F.d_pos))
  rw [hsub_eq, truncatedRieszFunctional_monomialVec_eq_eval (x i) hpdeg, map_sub, sub_add_cancel]

/-- **Exact Lie Derivative Recovery on Unisolvent Polynomial Samples**: when `z i = F.evalMap (x i)`
for all `i : Fin m`, `d * k ≤ l`, and `edmdDataMatrixP l m x` has full row rank
`Fintype.card (BoundedDegreeIndex (Fin n) l)`, the data-driven matrix `L_{kℓ}` coincides with
`A_{kℓ}`. -/
theorem approxLieMatrix_eq_extendedInvarianceMatrix_of_rank_eq {n d k l m : ℕ}
    (F : PolyMapData n d) (hkl : d * k ≤ l) {x z : Fin m → Fin n → ℝ}
    (hz : ∀ i : Fin m, z i = F.evalMap (x i))
    (hP : (edmdDataMatrixP l m x).rank = Fintype.card (BoundedDegreeIndex (Fin n) l)) :
    approxLieMatrix k l m x z = extendedInvarianceMatrix F k l := by
  rw [approxLieMatrix_def, approxKoopmanMatrix_def,
    edmdDataMatrixQ_eq_add_mul_edmdDataMatrixP F hkl hz, Matrix.mul_assoc,
    mul_pinv_of_rank_eq hP, Matrix.mul_one, add_sub_cancel_right]

/-- Under the exact-recovery hypotheses (`z i = F.evalMap (x i)`, `d * k ≤ l`, and full row rank
of `P`), feasibility for `MeasureSDPData` coincides with feasibility for `MeasureSDPExtended`. -/
theorem measureSDPDataFeasible_iff_extended_of_rank_eq {n d J k l m : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (F : PolyMapData n d) (hkl : d * k ≤ l)
    {x z : Fin m → Fin n → ℝ} (hz : ∀ i : Fin m, z i = F.evalMap (x i))
    (hP : (edmdDataMatrixP l m x).rank = Fintype.card (BoundedDegreeIndex (Fin n) l))
    (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    MeasureSDPDataFeasible S k l m x z y ↔ MeasureSDPExtendedFeasible S F k l y := by
  rw [measureSDPDataFeasible_iff (S := S), measureSDPExtendedFeasible_iff (S := S),
    approxLieMatrix_eq_extendedInvarianceMatrix_of_rank_eq F hkl hz hP]

/-- Under the exact-recovery hypotheses (`z i = F.evalMap (x i)`, `d * k ≤ l`, and full row rank
of `P`), strict feasibility for `MeasureSDPData` coincides with strict feasibility for
`MeasureSDPExtended`. -/
theorem measureSDPDataStrictlyFeasible_iff_extended_of_rank_eq {n d J k l m : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (F : PolyMapData n d) (hkl : d * k ≤ l)
    {x z : Fin m → Fin n → ℝ} (hz : ∀ i : Fin m, z i = F.evalMap (x i))
    (hP : (edmdDataMatrixP l m x).rank = Fintype.card (BoundedDegreeIndex (Fin n) l))
    (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    MeasureSDPDataStrictlyFeasible S k l m x z y ↔
      MeasureSDPExtendedStrictlyFeasible S F k l y := by
  rw [measureSDPDataStrictlyFeasible_iff (S := S), measureSDPExtendedStrictlyFeasible_iff (S := S),
    approxLieMatrix_eq_extendedInvarianceMatrix_of_rank_eq F hkl hz hP]

/-- Under the exact-recovery hypotheses (`z i = F.evalMap (x i)`, `d * k ≤ l`, and full row rank
of `P`), optimality for `MeasureSDPData` coincides with optimality for `MeasureSDPExtended`. -/
theorem isMeasureSDPDataOptimal_iff_extended_of_rank_eq {n d J k l m : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (F : PolyMapData n d) (hkl : d * k ≤ l)
    {x z : Fin m → Fin n → ℝ} (hz : ∀ i : Fin m, z i = F.evalMap (x i))
    (hP : (edmdDataMatrixP l m x).rank = Fintype.card (BoundedDegreeIndex (Fin n) l))
    (cost : (BoundedDegreeIndex (Fin n) l → ℝ) → ℝ)
    (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    IsMeasureSDPDataOptimal S k l m x z cost y ↔
      IsMeasureSDPExtendedOptimal S F k l cost y := by
  simp only [isMeasureSDPDataOptimal_iff, isMeasureSDPExtendedOptimal_iff,
    measureSDPDataFeasible_iff_extended_of_rank_eq S F hkl hz hP]

end ExactRecovery

end Papers.arxiv_2308_15318
