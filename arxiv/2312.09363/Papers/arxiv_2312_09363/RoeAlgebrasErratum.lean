module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "A continuous field of Roe
   algebras", arXiv:2312.09363 (2025-03-05 revision), https://arxiv.org/abs/2312.09363. Original
   paper copyright (c) 2023-2025 V. Manuilov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2312_09363.PartitionOfUnity
public import Papers.arxiv_2312_09363.RoeAlgebras

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Block-Diagonal Cell Operators and the Section 2 Trivialization Criterion

This module analyzes the fixed-trivialization cell-matrix criterion stated in Section 2 (line 272)
of V. Manuilov, *A continuous field of Roe algebras*, `arXiv:2312.09363` (2025-03-05 revision), and
provides reusable block-diagonal rank-one cell operators on pairwise-disjoint measurable cell
partitions.

## Main declarations

* `blockDiagRankOneOp`, `hasSum_blockDiagRankOneOp`, `norm_blockDiagRankOneOp_le`,
  `blockDiagRankOneOp_zeroExtend`, `cellMatrixBlock_blockDiagRankOneOp_self`,
  `cellMatrixBlock_blockDiagRankOneOp_ne`, `blockDiagRankOneOp_star`,
  `blockDiagRankOneOp_comp`, `blockDiagRankOneOp_comp_of_inner_eq_one`,
  `blockDiagRankOneOp_comp_self_of_norm_eq_one`, `hasPropagationLEL2_blockDiagRankOneOp`,
  `isUniformlyLocallyCompactL2_blockDiagRankOneOp`,
  `blockDiagRankOneOp_mem_spakulaRoeSubalgebra`: reusable block-diagonal rank-one cell operators
  and their norm, block-matrix, adjoint, composition, propagation, uniform local compactness, and
  Špakula Roe $C^*$-algebra membership API.
* `isUniformlyLocallyCompactL2_of_tendsto_trivializedCellProj`,
  `mem_spakulaRoeSubalgebra_of_tendsto_trivializedCellProj`: sufficient direction of the
  fixed-trivialization cell-matrix criterion for finite-propagation operators on null-boundary
  Delone cell partitions.
* `intDelone`, `intUnitCell`, `isDeloneWith_intDelone`, `isManuilovPartition_intUnitCell`,
  `isNullBoundaryPartition_intUnitCell`, `exists_spakulaRoe_not_uniform_trivializedCellProj_real`:
  unit-interval partition on `(ℝ, volume)` and explicit counterexample refuting the necessity
  direction of the fixed-trivialization criterion for every family of cell trivializations.

## Source correspondence

* `\label{S2}` (line 272, sufficient direction) —
  `isUniformlyLocallyCompactL2_of_tendsto_trivializedCellProj`,
  `mem_spakulaRoeSubalgebra_of_tendsto_trivializedCellProj`.
* `\label{S2}` (line 272, erratum counterexample) —
  `exists_spakulaRoe_not_uniform_trivializedCellProj_real`.

## Formalization Notes

* Fixed-trivialization cell-matrix characterization of uniform local compactness (line 272): line
  272 states that an operator `T = (T_{uv})_{u, v ∈ D} ∈ C*(X)` is uniformly locally compact iff
  for every `ε > 0` there exists `n ∈ ℕ` with `‖T_{uv} - P_{u, n} T_{uv} P_{v, n}‖ < ε` for all
  `u, v ∈ D`, where `P_{u, n} = \tilde\zeta_u(p_n)`. While sufficiency holds for finite-propagation
  operators on null-boundary Delone cell partitions
  (`isUniformlyLocallyCompactL2_of_tendsto_trivializedCellProj`), necessity fails on `(ℝ, volume)`
  with `D = ℤ` and `V_k = (k - 1/2, k + 1/2)` for **every** choice of isometric trivializations
  `ζ_u : ℓ²(ℕ) ≃ₗᵢ L²(V_u)`: the block-diagonal rank-one projection onto `ζ_k(δ_{|k|})` has
  propagation `≤ 1`, is uniformly locally compact, lies in `C*_k(ℝ)`, and yet for every `n : ℕ`
  achieves error `= 1` at the cell `u = n`
  (`exists_spakulaRoe_not_uniform_trivializedCellProj_real`).
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal Topology ZeroAtInfty

namespace Papers.arxiv_2312_09363

/-! ### Reusable Block-Diagonal Rank-One Cell Operators -/

section BlockDiagRankOne

section CoreAlgebra

variable {X : Type*} [MeasurableSpace X]

private lemma cellZeroExtend_orthogonalFamily (μ : Measure X)
    {D : Set X} {V : D → Set X} (hV_meas : ∀ u, MeasurableSet (V u))
    (hV_disj : Pairwise (Disjoint on V)) :
    OrthogonalFamily ℂ (fun u : D ↦ Lp ℂ 2 (μ.restrict (V u)))
      (fun u : D ↦ CellL2.zeroExtendLI ℂ μ (hV_meas u)) :=
  fun _ _ huv g₁ g₂ ↦ CellL2.inner_zeroExtendLI_of_disjoint ℂ μ (hV_meas _) (hV_meas _)
    (hV_disj huv) g₁ g₂

private noncomputable def cellOrthoIso (μ : Measure X)
    {D : Set X} {V : D → Set X} (hV_meas : ∀ u, MeasurableSet (V u))
    (hV_disj : Pairwise (Disjoint on V)) :
    lp (fun u : D ↦ Lp ℂ 2 (μ.restrict (V u))) 2 →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  (cellZeroExtend_orthogonalFamily μ hV_meas hV_disj).linearIsometry

private noncomputable def cellOrthoAdj (μ : Measure X)
    {D : Set X} {V : D → Set X} (hV_meas : ∀ u, MeasurableSet (V u))
    (hV_disj : Pairwise (Disjoint on V)) :
    Lp ℂ 2 μ →L[ℂ] lp (fun u : D ↦ Lp ℂ 2 (μ.restrict (V u))) 2 :=
  ContinuousLinearMap.adjoint (cellOrthoIso μ hV_meas hV_disj).toContinuousLinearMap

private lemma cellOrthoAdj_apply (μ : Measure X)
    {D : Set X} {V : D → Set X} (hV_meas : ∀ u, MeasurableSet (V u))
    (hV_disj : Pairwise (Disjoint on V)) (ξ : Lp ℂ 2 μ) (u : D) :
    cellOrthoAdj μ hV_meas hV_disj ξ u = CellL2.restrictCLM ℂ μ (V u) ξ := by
  classical
  refine ext_inner_left ℂ fun a ↦ ?_
  calc ⟪a, cellOrthoAdj μ hV_meas hV_disj ξ u⟫_ℂ
    _ = ⟪lp.single 2 u a, cellOrthoAdj μ hV_meas hV_disj ξ⟫_ℂ :=
        (lp.inner_single_left (𝕜 := ℂ) u a (cellOrthoAdj μ hV_meas hV_disj ξ)).symm
    _ = ⟪(cellOrthoIso μ hV_meas hV_disj) (lp.single 2 u a), ξ⟫_ℂ := by
        rw [cellOrthoAdj, ContinuousLinearMap.adjoint_inner_right]; rfl
    _ = ⟪a, CellL2.restrictCLM ℂ μ (V u) ξ⟫_ℂ := by
        rw [cellOrthoIso, OrthogonalFamily.linearIsometry_apply_single,
          CellL2.inner_zeroExtendLI_eq ℂ μ (hV_meas u)]

private lemma cellOrthoAdj_comp_self (μ : Measure X)
    {D : Set X} {V : D → Set X} (hV_meas : ∀ u, MeasurableSet (V u))
    (hV_disj : Pairwise (Disjoint on V)) :
    (cellOrthoAdj μ hV_meas hV_disj).comp
      (cellOrthoIso μ hV_meas hV_disj).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (lp (fun u : D ↦ Lp ℂ 2 (μ.restrict (V u))) 2) := by
  refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun z ↦ ?_
  rw [ContinuousLinearMap.comp_apply, cellOrthoAdj, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.id_apply]
  exact (cellOrthoIso μ hV_meas hV_disj).inner_map_map z w

private lemma memℓp_diag {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (A : ∀ i, G i →L[ℂ] G i) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i, ‖A i‖ ≤ M) (w : lp G 2) :
    Memℓp (fun i ↦ A i (w i)) 2 :=
  ((lp.memℓp w).const_smul (M : ℂ)).mono' fun i ↦ by
    simpa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM] using
      ((A i).le_opNorm (w i)).trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))

private noncomputable def lpDiagCLM {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (A : ∀ i, G i →L[ℂ] G i) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i, ‖A i‖ ≤ M) :
    lp G 2 →L[ℂ] lp G 2 :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun i ↦ A i (w i), memℓp_diag A hM hA w⟩
      map_add' := fun w₁ w₂ ↦ lp.ext <| funext fun i ↦ map_add (A i) (w₁ i) (w₂ i)
      map_smul' := fun c w ↦ lp.ext <| funext fun i ↦ map_smul (A i) c (w i) }
    M fun w ↦ by
      have hle : ‖(⟨fun i ↦ A i (w i), memℓp_diag A hM hA w⟩ : lp G 2)‖ ≤
          ‖((M : ℂ) • w : lp G 2)‖ :=
        lp.norm_mono (by norm_num) fun i ↦ by
          change ‖A i (w i)‖ ≤ ‖(M : ℂ) • w i‖
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM]
          exact ((A i).le_opNorm (w i)).trans
            (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))
      have hsmul : ‖((M : ℂ) • w : lp G 2)‖ = M * ‖w‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM]
      exact hle.trans_eq hsmul

private lemma lpDiagCLM_apply {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (A : ∀ i, G i →L[ℂ] G i) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i, ‖A i‖ ≤ M) (w : lp G 2) (i : ι) :
    lpDiagCLM A hM hA w i = A i (w i) := rfl

private lemma norm_lpDiagCLM_le {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (A : ∀ i, G i →L[ℂ] G i) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i, ‖A i‖ ≤ M) :
    ‖lpDiagCLM A hM hA‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

private lemma lpDiagCLM_single {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (A : ∀ i, G i →L[ℂ] G i) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i, ‖A i‖ ≤ M) (i : ι) (x : G i) :
    lpDiagCLM A hM hA (lp.single 2 i x) = lp.single 2 i (A i x) := by
  refine lp.ext <| funext fun j ↦ ?_
  rw [lpDiagCLM_apply, lp.single_apply, lp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private lemma lpDiagCLM_adjoint {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)] [∀ i, CompleteSpace (G i)]
    (A : ∀ i, G i →L[ℂ] G i) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i, ‖A i‖ ≤ M) :
    ContinuousLinearMap.adjoint (lpDiagCLM A hM hA) =
      lpDiagCLM (fun i ↦ ContinuousLinearMap.adjoint (A i)) hM
        (fun i ↦ by rw [LinearIsometryEquiv.norm_map]; exact hA i) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun i ↦ ContinuousLinearMap.adjoint_inner_left (A i) (y i) (x i)

private noncomputable def rankOneCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e g : H) : H →L[ℂ] H :=
  (innerSL ℂ g).smulRight e

private lemma rankOneCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e g x : H) : rankOneCLM e g x = ⟪g, x⟫_ℂ • e := rfl

private lemma norm_rankOneCLM_le_max {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e g : H} {M₁ M₂ : ℝ} (he : ‖e‖ ≤ M₁) (hg : ‖g‖ ≤ M₂) :
    ‖rankOneCLM e g‖ ≤ max M₁ 0 * max M₂ 0 :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (le_max_right M₁ 0) (le_max_right M₂ 0))
    fun x ↦ by
      rw [rankOneCLM_apply, norm_smul]
      have h1 : ‖⟪g, x⟫_ℂ‖ * ‖e‖ ≤ (‖g‖ * ‖x‖) * ‖e‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm g x) (norm_nonneg e)
      have h2 : ‖e‖ * ‖g‖ ≤ max M₁ 0 * max M₂ 0 :=
        mul_le_mul (he.trans (le_max_left _ _)) (hg.trans (le_max_left _ _))
          (norm_nonneg g) (le_max_right _ _)
      nlinarith [norm_nonneg x]

private lemma rankOneCLM_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (e g : H) :
    ContinuousLinearMap.adjoint (rankOneCLM e g) = rankOneCLM g e := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
  rw [rankOneCLM_apply, rankOneCLM_apply, inner_smul_left, inner_smul_right, inner_conj_symm,
    mul_comm]

/-- Block-diagonal rank-one operator on `Lp ℂ 2 μ` associated with a pairwise-disjoint measurable
cell family `V : D → Set X` and uniformly norm-bounded cell vector families `e, g`, acting on each
cell `V u` by `ξ ↦ ⟪g u, restrict_u ξ⟫_ℂ • zeroExtend_u (e u)`. -/
noncomputable def blockDiagRankOneOp (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV_meas : ∀ u, MeasurableSet (V u)) (hV_disj : Pairwise (Disjoint on V))
    (e g : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M₁ M₂ : ℝ} (he : ∀ u, ‖e u‖ ≤ M₁) (hg : ∀ u, ‖g u‖ ≤ M₂) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (cellOrthoIso μ hV_meas hV_disj).toContinuousLinearMap.comp
    ((lpDiagCLM (fun u ↦ rankOneCLM (e u) (g u))
        (mul_nonneg (le_max_right M₁ 0) (le_max_right M₂ 0))
        (fun u ↦ norm_rankOneCLM_le_max (he u) (hg u))).comp
      (cellOrthoAdj μ hV_meas hV_disj))

/-- Unconditional orthogonal series expansion of `blockDiagRankOneOp`. -/
theorem hasSum_blockDiagRankOneOp (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV_meas : ∀ u, MeasurableSet (V u)) (hV_disj : Pairwise (Disjoint on V))
    (e g : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M₁ M₂ : ℝ} (he : ∀ u, ‖e u‖ ≤ M₁) (hg : ∀ u, ‖g u‖ ≤ M₂) (ξ : Lp ℂ 2 μ) :
    HasSum
      (fun u : D ↦ ⟪g u, CellL2.restrictCLM ℂ μ (V u) ξ⟫_ℂ •
        CellL2.zeroExtendLI ℂ μ (hV_meas u) (e u))
      (blockDiagRankOneOp μ hV_meas hV_disj e g he hg ξ) := by
  have hsum := (cellZeroExtend_orthogonalFamily μ hV_meas hV_disj).hasSum_linearIsometry
    (lpDiagCLM (fun u ↦ rankOneCLM (e u) (g u))
      (mul_nonneg (le_max_right M₁ 0) (le_max_right M₂ 0))
      (fun u ↦ norm_rankOneCLM_le_max (he u) (hg u))
      (cellOrthoAdj μ hV_meas hV_disj ξ))
  refine hsum.congr_fun fun u ↦ ?_
  rw [lpDiagCLM_apply, rankOneCLM_apply, cellOrthoAdj_apply, map_smul]

/-- Operator-norm bound for `blockDiagRankOneOp`: `‖T‖ ≤ M₁ * M₂`. -/
theorem norm_blockDiagRankOneOp_le (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV_meas : ∀ u, MeasurableSet (V u)) (hV_disj : Pairwise (Disjoint on V))
    (e g : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (he : ∀ u, ‖e u‖ ≤ M₁) (hg : ∀ u, ‖g u‖ ≤ M₂) :
    ‖blockDiagRankOneOp μ hV_meas hV_disj e g he hg‖ ≤ M₁ * M₂ := by
  rw [blockDiagRankOneOp]
  have hU : ‖(cellOrthoIso μ hV_meas hV_disj).toContinuousLinearMap‖ ≤ 1 :=
    (cellOrthoIso μ hV_meas hV_disj).norm_toContinuousLinearMap_le
  have hUadj : ‖cellOrthoAdj μ hV_meas hV_disj‖ ≤ 1 := by
    rw [cellOrthoAdj, LinearIsometryEquiv.norm_map]; exact hU
  have hdiag : ‖lpDiagCLM (fun u ↦ rankOneCLM (e u) (g u))
      (mul_nonneg (le_max_right M₁ 0) (le_max_right M₂ 0))
      (fun u ↦ norm_rankOneCLM_le_max (he u) (hg u))‖ ≤ M₁ * M₂ := by
    simpa [max_eq_left hM₁, max_eq_left hM₂] using
      norm_lpDiagCLM_le (fun u ↦ rankOneCLM (e u) (g u))
        (mul_nonneg (le_max_right M₁ 0) (le_max_right M₂ 0))
        (fun u ↦ norm_rankOneCLM_le_max (he u) (hg u))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) hU).trans <|
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_of_le_one_right (norm_nonneg _) hUadj).trans hdiag

/-- Action of `blockDiagRankOneOp` on a zero-extended cell vector. -/
@[simp]
theorem blockDiagRankOneOp_zeroExtend (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV_meas : ∀ u, MeasurableSet (V u)) (hV_disj : Pairwise (Disjoint on V))
    (e g : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M₁ M₂ : ℝ} (he : ∀ u, ‖e u‖ ≤ M₁) (hg : ∀ u, ‖g u‖ ≤ M₂)
    (u : D) (ξ : Lp ℂ 2 (μ.restrict (V u))) :
    blockDiagRankOneOp μ hV_meas hV_disj e g he hg (CellL2.zeroExtendLI ℂ μ (hV_meas u) ξ) =
      ⟪g u, ξ⟫_ℂ • CellL2.zeroExtendLI ℂ μ (hV_meas u) (e u) := by
  classical
  have hsingle : CellL2.zeroExtendLI ℂ μ (hV_meas u) ξ =
      (cellOrthoIso μ hV_meas hV_disj) (lp.single 2 u ξ) := by
    rw [cellOrthoIso, OrthogonalFamily.linearIsometry_apply_single]
  have hadj : cellOrthoAdj μ hV_meas hV_disj (CellL2.zeroExtendLI ℂ μ (hV_meas u) ξ) =
      lp.single 2 u ξ := by
    rw [hsingle]
    exact congrArg (fun A : _ →L[ℂ] _ ↦ A (lp.single 2 u ξ))
      (cellOrthoAdj_comp_self μ hV_meas hV_disj)
  simp only [blockDiagRankOneOp, ContinuousLinearMap.comp_apply, hadj, lpDiagCLM_single]
  change (cellOrthoIso μ hV_meas hV_disj) (lp.single 2 u (⟪g u, ξ⟫_ℂ • e u)) = _
  rw [cellOrthoIso, OrthogonalFamily.linearIsometry_apply_single, map_smul]

/-- Diagonal cell-matrix block of `blockDiagRankOneOp`. -/
theorem cellMatrixBlock_blockDiagRankOneOp_self (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV_meas : ∀ u, MeasurableSet (V u)) (hV_disj : Pairwise (Disjoint on V))
    (e g : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M₁ M₂ : ℝ} (he : ∀ u, ‖e u‖ ≤ M₁) (hg : ∀ u, ‖g u‖ ≤ M₂)
    (u : D) (ξ : Lp ℂ 2 (μ.restrict (V u))) :
    cellMatrixBlock μ hV_meas (blockDiagRankOneOp μ hV_meas hV_disj e g he hg) u u ξ =
      ⟪g u, ξ⟫_ℂ • e u := by
  rw [cellMatrixBlock_apply, blockDiagRankOneOp_zeroExtend, map_smul,
    CellL2.restrictCLM_zeroExtendLI]

/-- Off-diagonal cell-matrix blocks of `blockDiagRankOneOp` vanish. -/
theorem cellMatrixBlock_blockDiagRankOneOp_ne (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV_meas : ∀ u, MeasurableSet (V u)) (hV_disj : Pairwise (Disjoint on V))
    (e g : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M₁ M₂ : ℝ} (he : ∀ u, ‖e u‖ ≤ M₁) (hg : ∀ u, ‖g u‖ ≤ M₂)
    {u v : D} (huv : u ≠ v) :
    cellMatrixBlock μ hV_meas (blockDiagRankOneOp μ hV_meas hV_disj e g he hg) u v = 0 := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
  rw [zero_apply, inner_zero_right, cellMatrixBlock_apply, blockDiagRankOneOp_zeroExtend,
    map_smul, inner_smul_right, ← CellL2.inner_zeroExtendLI_eq ℂ μ (hV_meas u),
    CellL2.inner_zeroExtendLI_of_disjoint ℂ μ (hV_meas u) (hV_meas v) (hV_disj huv), mul_zero]

/-- Adjoint of `blockDiagRankOneOp` swaps the two cell vector families. -/
theorem blockDiagRankOneOp_star (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV_meas : ∀ u, MeasurableSet (V u)) (hV_disj : Pairwise (Disjoint on V))
    (e g : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M₁ M₂ : ℝ} (he : ∀ u, ‖e u‖ ≤ M₁) (hg : ∀ u, ‖g u‖ ≤ M₂) :
    star (blockDiagRankOneOp μ hV_meas hV_disj e g he hg) =
      blockDiagRankOneOp μ hV_meas hV_disj g e hg he := by
  rw [ContinuousLinearMap.star_eq_adjoint, blockDiagRankOneOp, blockDiagRankOneOp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, cellOrthoAdj,
    ContinuousLinearMap.adjoint_adjoint, lpDiagCLM_adjoint, ContinuousLinearMap.comp_assoc]
  congr 1; congr 1
  refine ContinuousLinearMap.ext fun w ↦ lp.ext <| funext fun u ↦ ?_
  rw [lpDiagCLM_apply, lpDiagCLM_apply, rankOneCLM_adjoint]

/-- Composition of two block-diagonal rank-one cell operators on the same partition. -/
theorem blockDiagRankOneOp_comp (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV_meas : ∀ u, MeasurableSet (V u)) (hV_disj : Pairwise (Disjoint on V))
    (e₁ g₁ e₂ g₂ : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M₁ M₂ M₃ M₄ : ℝ} (he₁ : ∀ u, ‖e₁ u‖ ≤ M₁) (hg₁ : ∀ u, ‖g₁ u‖ ≤ M₂)
    (he₂ : ∀ u, ‖e₂ u‖ ≤ M₃) (hg₂ : ∀ u, ‖g₂ u‖ ≤ M₄) :
    (blockDiagRankOneOp μ hV_meas hV_disj e₁ g₁ he₁ hg₁).comp
      (blockDiagRankOneOp μ hV_meas hV_disj e₂ g₂ he₂ hg₂) =
      blockDiagRankOneOp μ hV_meas hV_disj (fun u ↦ ⟪g₁ u, e₂ u⟫_ℂ • e₁ u) g₂ (M₁ := M₂ * M₃ * M₁)
        (fun u ↦ by
          rw [norm_smul]
          have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hg₁ u)
          have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans (he₂ u)
          exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)).trans <|
            mul_le_mul (mul_le_mul (hg₁ u) (he₂ u) (norm_nonneg _) hM₂)
              (he₁ u) (norm_nonneg _) (mul_nonneg hM₂ hM₃))
        hg₂ := by
  set U := (cellOrthoIso μ hV_meas hV_disj).toContinuousLinearMap
  set Ua := cellOrthoAdj μ hV_meas hV_disj
  have hcomp : Ua.comp U = ContinuousLinearMap.id ℂ _ :=
    cellOrthoAdj_comp_self μ hV_meas hV_disj
  simp only [blockDiagRankOneOp]
  change (U.comp (_)).comp (U.comp (_)) = U.comp _
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc Ua U, hcomp, ContinuousLinearMap.id_comp,
    ← ContinuousLinearMap.comp_assoc _ _ Ua]
  congr 1; congr 1
  refine ContinuousLinearMap.ext fun w ↦ lp.ext <| funext fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, lpDiagCLM_apply, rankOneCLM_apply, inner_smul_right,
    smul_smul, mul_comm]

/-- Simplified composition when `⟪g₁ u, e₂ u⟫_ℂ = 1` on every cell. -/
theorem blockDiagRankOneOp_comp_of_inner_eq_one (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV_meas : ∀ u, MeasurableSet (V u)) (hV_disj : Pairwise (Disjoint on V))
    (e₁ g₁ e₂ g₂ : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M₁ M₂ M₃ M₄ : ℝ} (he₁ : ∀ u, ‖e₁ u‖ ≤ M₁) (hg₁ : ∀ u, ‖g₁ u‖ ≤ M₂)
    (he₂ : ∀ u, ‖e₂ u‖ ≤ M₃) (hg₂ : ∀ u, ‖g₂ u‖ ≤ M₄)
    (hinner : ∀ u, ⟪g₁ u, e₂ u⟫_ℂ = 1) :
    (blockDiagRankOneOp μ hV_meas hV_disj e₁ g₁ he₁ hg₁).comp
      (blockDiagRankOneOp μ hV_meas hV_disj e₂ g₂ he₂ hg₂) =
      blockDiagRankOneOp μ hV_meas hV_disj e₁ g₂ he₁ hg₂ := by
  rw [blockDiagRankOneOp_comp]
  simp only [blockDiagRankOneOp]
  congr 1; congr 1
  refine ContinuousLinearMap.ext fun w ↦ lp.ext <| funext fun u ↦ ?_
  rw [lpDiagCLM_apply, lpDiagCLM_apply, hinner u, one_smul]

/-- A block-diagonal rank-one operator with `e = g` and unit-norm cell vectors is idempotent. -/
theorem blockDiagRankOneOp_comp_self_of_norm_eq_one (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV_meas : ∀ u, MeasurableSet (V u)) (hV_disj : Pairwise (Disjoint on V))
    (e : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M : ℝ} (he : ∀ u, ‖e u‖ ≤ M) (hunit : ∀ u, ‖e u‖ = 1) :
    (blockDiagRankOneOp μ hV_meas hV_disj e e he he).comp
      (blockDiagRankOneOp μ hV_meas hV_disj e e he he) =
      blockDiagRankOneOp μ hV_meas hV_disj e e he he :=
  blockDiagRankOneOp_comp_of_inner_eq_one μ hV_meas hV_disj e e e e he he he he fun u ↦ by
    rw [inner_self_eq_norm_sq_to_K, hunit u]; simp

end CoreAlgebra

section MetricAndRoe

private lemma mulC0Hom_zeroExtendLI_eq_zero_of_disjoint {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) {U : Set X} (hU : MeasurableSet U)
    {f : C₀(X, ℂ)} (hdisj : Disjoint (tsupport f) U) (g : Lp ℂ 2 (μ.restrict U)) :
    mulC0Hom μ f (CellL2.zeroExtendLI ℂ μ hU g) = 0 := by
  refine Lp.ext (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm)
  filter_upwards [coeFn_mulC0CLM μ f (CellL2.zeroExtendLI ℂ μ hU g),
    CellL2.coeFn_zeroExtendLI ℂ μ hU g] with x hmul hext
  rw [mulC0Hom_apply, hmul, hext, Pi.zero_apply]
  by_cases hxU : x ∈ U
  · have hfx : f x = 0 := by
      by_contra hne; exact Set.disjoint_left.mp hdisj (subset_tsupport f hne) hxU
    rw [hfx, zero_mul]
  · rw [indicator_of_notMem hxU, mul_zero]

private lemma restrictCLM_mulC0Hom_eq_zero_of_disjoint {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) {U : Set X} (hU : MeasurableSet U)
    {f : C₀(X, ℂ)} (hdisj : Disjoint (tsupport f) U) (ξ : Lp ℂ 2 μ) :
    CellL2.restrictCLM ℂ μ U (mulC0Hom μ f ξ) = 0 := by
  refine Lp.ext (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 (μ.restrict U)).symm)
  filter_upwards [CellL2.coeFn_restrictCLM ℂ μ (mulC0Hom μ f ξ),
    ae_restrict_of_ae (coeFn_mulC0CLM μ f ξ), self_mem_ae_restrict hU] with x hres hmul hxU
  have hfx : f x = 0 := by
    by_contra hne; exact Set.disjoint_left.mp hdisj (subset_tsupport f hne) hxU
  rw [hres, mulC0Hom_apply, hmul, hfx, zero_mul, Pi.zero_apply]

private lemma exists_finset_cells_meeting_tsupport {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {V : D → Set X} {C : ℝ} (hV_ball : ∀ u, V u ⊆ Metric.ball u.1 C) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ f : C₀(X, ℂ), Bornology.IsBounded (tsupport f) → Metric.diam (tsupport f) ≤ ρ →
      ∃ F : Finset D, F.card ≤ N ∧ ∀ u ∉ F, Disjoint (tsupport f) (V u) := by
  classical
  set R₀ : ℝ := ρ + max C 0 + 1
  obtain ⟨N, hN⟩ := hμ.exists_inter_closedBall_ncard_le hD.1 hD.2.2.1 R₀ (by dsimp [R₀]; positivity)
  refine ⟨N, fun f hb hd ↦ ?_⟩
  rcases (tsupport f).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · exact ⟨∅, Nat.zero_le N, fun _ _ ↦ by simp [hemp]⟩
  · have hfin : (Subtype.val ⁻¹' (D ∩ Metric.closedBall x₀ R₀) : Set D).Finite :=
      (hN x₀).1.preimage Subtype.val_injective.injOn
    refine ⟨hfin.toFinset, ?_, fun u hu ↦ ?_⟩
    · have himg : Subtype.val '' (hfin.toFinset : Set D) ⊆ D ∩ Metric.closedBall x₀ R₀ := by
        rintro _ ⟨u, hu, rfl⟩; exact hfin.mem_toFinset.mp hu
      calc hfin.toFinset.card
        _ = (Subtype.val '' (hfin.toFinset : Set D)).ncard := by
            rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
        _ ≤ (D ∩ Metric.closedBall x₀ R₀).ncard := Set.ncard_le_ncard himg (hN x₀).1
        _ ≤ N := (hN x₀).2
    · refine Set.disjoint_left.mpr fun x hxf hxV ↦ hu <| hfin.mem_toFinset.mpr ⟨u.2, ?_⟩
      have hxx₀ : dist x x₀ ≤ ρ := (Metric.dist_le_diam_of_mem hb hxf hx₀).trans hd
      have hxu : dist x u.1 < C := Metric.mem_ball.mp (hV_ball u hxV)
      have htri : dist u.1 x₀ ≤ dist x u.1 + dist x x₀ := by
        rw [dist_comm x u.1]; exact dist_triangle u.1 x x₀
      rw [Metric.mem_closedBall]
      have hC : C ≤ max C 0 := le_max_left C 0
      dsimp [R₀]; linarith

private lemma rank_le_of_range_subset_span_finset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) {ι : Type*} (F : Finset ι) (v : ι → H)
    (hmem : ∀ ξ : H, A ξ ∈ Submodule.span ℂ (v '' (F : Set ι))) :
    A.rank ≤ F.card := by
  classical
  have hle : LinearMap.range A.toLinearMap ≤ Submodule.span ℂ ((F.image v : Finset H) : Set H) := by
    rintro _ ⟨ξ, rfl⟩; simpa [Finset.coe_image] using hmem ξ
  exact (Submodule.rank_mono hle).trans <| (rank_span_finset_le (F.image v)).trans <|
    Nat.cast_le.mpr Finset.card_image_le

/-- Propagation bound `≤ 2 * C` for `blockDiagRankOneOp` when each cell `V u` lies in
`Metric.ball u.1 C`. -/
theorem hasPropagationLEL2_blockDiagRankOneOp {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {D : Set X} {V : D → Set X} (hV_meas : ∀ u, MeasurableSet (V u))
    (hV_disj : Pairwise (Disjoint on V)) {C : ℝ} (hV_ball : ∀ u, V u ⊆ Metric.ball u.1 C)
    (e g : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M₁ M₂ : ℝ} (he : ∀ u, ‖e u‖ ≤ M₁) (hg : ∀ u, ‖g u‖ ≤ M₂) :
    HasPropagationLEL2 μ (2 * C) (blockDiagRankOneOp μ hV_meas hV_disj e g he hg) := by
  rw [hasPropagationLEL2_iff]
  intro f₁ f₂ hsep
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  have hsum := (mulC0Hom μ f₁).hasSum
    (hasSum_blockDiagRankOneOp μ hV_meas hV_disj e g he hg (mulC0Hom μ f₂ ξ))
  refine hsum.unique (hasSum_zero.congr_fun fun u ↦ ?_)
  rw [map_smul]
  by_cases h1 : Disjoint (tsupport f₁) (V u)
  · rw [mulC0Hom_zeroExtendLI_eq_zero_of_disjoint μ (hV_meas u) h1, smul_zero]
  · have h2 : Disjoint (tsupport f₂) (V u) := by
      rw [Set.not_disjoint_iff] at h1
      obtain ⟨x, hxf₁, hxV⟩ := h1
      refine Set.disjoint_left.mpr fun y hyf₂ hyV ↦ ?_
      have hxu : dist x u.1 < C := Metric.mem_ball.mp (hV_ball u hxV)
      have hyu : dist y u.1 < C := Metric.mem_ball.mp (hV_ball u hyV)
      linarith [dist_triangle x u.1 y, dist_comm u.1 y, hsep x hxf₁ y hyf₂]
    rw [restrictCLM_mulC0Hom_eq_zero_of_disjoint μ (hV_meas u) h2, inner_zero_right, zero_smul]

/-- Uniform local compactness of `blockDiagRankOneOp` over a metric measure space of bounded
geometry with a Delone cell index set and uniformly bounded cells. -/
theorem isUniformlyLocallyCompactL2_blockDiagRankOneOp {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {V : D → Set X} (hV_meas : ∀ u, MeasurableSet (V u))
    (hV_disj : Pairwise (Disjoint on V)) {C : ℝ} (hV_ball : ∀ u, V u ⊆ Metric.ball u.1 C)
    (e g : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M₁ M₂ : ℝ} (he : ∀ u, ‖e u‖ ≤ M₁) (hg : ∀ u, ‖g u‖ ≤ M₂) :
    IsUniformlyLocallyCompactL2 μ (blockDiagRankOneOp μ hV_meas hV_disj e g he hg) := by
  rw [isUniformlyLocallyCompactL2_iff]
  intro ρ hρ
  rw [isUniformlyApproximable_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_finset_cells_meeting_tsupport hμ hD hV_ball hρ
  refine ⟨N, ?_⟩
  rintro A ⟨f, hb, hd, -, hA⟩
  obtain ⟨F, hF_card, hF_disj⟩ := hN f hb hd
  refine ⟨A, ?_, by simpa using hε⟩
  rcases hA with rfl | rfl
  · refine (rank_le_of_range_subset_span_finset _ F
      (fun u ↦ mulC0Hom μ f (CellL2.zeroExtendLI ℂ μ (hV_meas u) (e u))) fun ξ ↦ ?_).trans
      (Nat.cast_le.mpr hF_card)
    have hsum := ((mulC0Hom μ f).hasSum
      (hasSum_blockDiagRankOneOp μ hV_meas hV_disj e g he hg ξ)).congr_fun
      fun u ↦ (map_smul (mulC0Hom μ f) _ _).symm
    have heq : (mulC0Hom μ f).comp (blockDiagRankOneOp μ hV_meas hV_disj e g he hg) ξ =
        ∑ u ∈ F, ⟪g u, CellL2.restrictCLM ℂ μ (V u) ξ⟫_ℂ •
          mulC0Hom μ f (CellL2.zeroExtendLI ℂ μ (hV_meas u) (e u)) :=
      hsum.unique <| hasSum_sum_of_ne_finset_zero (s := F) fun u hu ↦ by
        rw [mulC0Hom_zeroExtendLI_eq_zero_of_disjoint μ (hV_meas u) (hF_disj u hu), smul_zero]
    rw [heq]
    exact Submodule.sum_mem _ fun u hu ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  · refine (rank_le_of_range_subset_span_finset _ F
      (fun u ↦ CellL2.zeroExtendLI ℂ μ (hV_meas u) (e u)) fun ξ ↦ ?_).trans
      (Nat.cast_le.mpr hF_card)
    have hsum := hasSum_blockDiagRankOneOp μ hV_meas hV_disj e g he hg (mulC0Hom μ f ξ)
    have heq : (blockDiagRankOneOp μ hV_meas hV_disj e g he hg).comp (mulC0Hom μ f) ξ =
        ∑ u ∈ F, ⟪g u, CellL2.restrictCLM ℂ μ (V u) (mulC0Hom μ f ξ)⟫_ℂ •
          CellL2.zeroExtendLI ℂ μ (hV_meas u) (e u) :=
      hsum.unique <| hasSum_sum_of_ne_finset_zero (s := F) fun u hu ↦ by
        rw [restrictCLM_mulC0Hom_eq_zero_of_disjoint μ (hV_meas u) (hF_disj u hu),
          inner_zero_right, zero_smul]
    rw [heq]
    exact Submodule.sum_mem _ fun u hu ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)

/-- Membership of `blockDiagRankOneOp` in Špakula's Roe $C^*$-subalgebra `spakulaRoeSubalgebra μ`.
-/
theorem blockDiagRankOneOp_mem_spakulaRoeSubalgebra {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {V : D → Set X} (hV_meas : ∀ u, MeasurableSet (V u))
    (hV_disj : Pairwise (Disjoint on V)) {C : ℝ} (hV_ball : ∀ u, V u ⊆ Metric.ball u.1 C)
    (e g : ∀ u : D, Lp ℂ 2 (μ.restrict (V u)))
    {M₁ M₂ : ℝ} (he : ∀ u, ‖e u‖ ≤ M₁) (hg : ∀ u, ‖g u‖ ≤ M₂) :
    blockDiagRankOneOp μ hV_meas hV_disj e g he hg ∈ spakulaRoeSubalgebra μ := by
  rw [spakulaRoeSubalgebra_def]
  refine subset_closure ((mem_algebraicSpakulaRoeSubalgebra_iff μ _).mpr ⟨?_, ?_⟩)
  · rw [hasFinitePropagationL2_iff]
    exact ⟨max (2 * C) 0, le_max_right _ _,
      (hasPropagationLEL2_blockDiagRankOneOp hV_meas hV_disj hV_ball e g he hg).mono
        (le_max_left _ _)⟩
  · exact isUniformlyLocallyCompactL2_blockDiagRankOneOp hμ hD hV_meas hV_disj hV_ball e g he hg

end MetricAndRoe

end BlockDiagRankOne

/-! ### Sufficient Direction of the Fixed-Trivialization Cell-Matrix Criterion -/

section SufficientTrivializationCriterion

private noncomputable def innerCutoffC0 {X : Type*} [MetricSpace X] [ProperSpace X]
    {x₀ : X} {C : ℝ} {U : Set X} (hU_sub : U ⊆ Metric.ball x₀ C) (k : ℕ) : C₀(X, ℂ) where
  toFun x := ((max 0 (min 1 (2 * ((k : ℝ) + 1) * Metric.infDist x Uᶜ - 1)) : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp <| continuous_const.max <|
    continuous_const.min <|
      (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ)).sub continuous_const
  zero_at_infty' := tendsto_nhds_of_eventually_eq <| Filter.mem_cocompact.mpr
    ⟨Metric.closedBall x₀ C, isCompact_closedBall x₀ C, fun x hx ↦ by
      have hx_not : x ∉ U := fun hxU ↦ hx (Metric.ball_subset_closedBall (hU_sub hxU))
      change ((max (0 : ℝ) (min 1 (2 * ((k : ℝ) + 1) * Metric.infDist x Uᶜ - 1)) : ℝ) : ℂ) = 0
      rw [Metric.infDist_zero_of_mem hx_not]; norm_num⟩

private lemma innerCutoffC0_star {X : Type*} [MetricSpace X] [ProperSpace X]
    {x₀ : X} {C : ℝ} {U : Set X} (hU_sub : U ⊆ Metric.ball x₀ C) (k : ℕ) :
    star (innerCutoffC0 hU_sub k) = innerCutoffC0 hU_sub k := by
  ext x; exact Complex.conj_ofReal _

private lemma tsupport_innerCutoffC0_subset {X : Type*} [MetricSpace X] [ProperSpace X]
    {x₀ : X} {C : ℝ} {U : Set X} (hU_sub : U ⊆ Metric.ball x₀ C) (k : ℕ) :
    tsupport (innerCutoffC0 hU_sub k) ⊆ U := by
  let S : Set X := {x : X | 1 / (2 * ((k : ℝ) + 1)) ≤ Metric.infDist x Uᶜ}
  have hS_closed : IsClosed S := isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
  have hS_sub : S ⊆ U := fun x hx ↦ by
    by_contra hxU
    have hpos : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    exact hpos.not_ge ((Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hxU)) ▸ hx)
  refine (closure_minimal (fun x hx ↦ ?_) hS_closed).trans hS_sub
  by_contra hnot
  simp only [S, Set.mem_ofPred_eq, not_le] at hnot
  have hpos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hle : 2 * ((k : ℝ) + 1) * Metric.infDist x Uᶜ - 1 ≤ 0 := by
    rw [lt_div_iff₀ hpos] at hnot; linarith
  apply hx
  change ((max (0 : ℝ) (min 1 (2 * ((k : ℝ) + 1) * Metric.infDist x Uᶜ - 1)) : ℝ) : ℂ) = 0
  rw [max_eq_left ((min_le_right _ _).trans hle), Complex.ofReal_zero]

private lemma tendsto_mulC0Hom_innerCutoffC0_zeroExtendLI {X : Type*} [MetricSpace X]
    [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    {x₀ : X} {C : ℝ} {U : Set X} (hU_open : IsOpen U) (hU_sub : U ⊆ Metric.ball x₀ C)
    (hUc : Uᶜ.Nonempty) (g : Lp ℂ 2 (μ.restrict U)) :
    Tendsto (fun k ↦ mulC0Hom μ (innerCutoffC0 hU_sub k)
        (CellL2.zeroExtendLI ℂ μ hU_open.measurableSet g))
      atTop (𝓝 (CellL2.zeroExtendLI ℂ μ hU_open.measurableSet g)) := by
  set ξ : Lp ℂ 2 μ := CellL2.zeroExtendLI ℂ μ hU_open.measurableSet g
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖mulC0Hom μ (innerCutoffC0 hU_sub k) ξ - ξ‖ ^ 2) atTop (𝓝 0) := by
    have hrew : ∀ k : ℕ, ‖mulC0Hom μ (innerCutoffC0 hU_sub k) ξ - ξ‖ ^ 2 =
        ∫ x, ‖(innerCutoffC0 hU_sub k x - 1) * U.indicator g x‖ ^ 2 ∂μ := fun k ↦ by
      have hre : ‖mulC0Hom μ (innerCutoffC0 hU_sub k) ξ - ξ‖ ^ 2 =
          RCLike.re ⟪mulC0Hom μ (innerCutoffC0 hU_sub k) ξ - ξ,
            mulC0Hom μ (innerCutoffC0 hU_sub k) ξ - ξ⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (mulC0Hom μ (innerCutoffC0 hU_sub k) ξ) ξ,
        coeFn_mulC0CLM μ (innerCutoffC0 hU_sub k) ξ,
        CellL2.coeFn_zeroExtendLI ℂ μ hU_open.measurableSet g] with x hsub hmul hext
      rw [hsub, Pi.sub_apply, mulC0Hom_apply, hmul, hext, ← sub_one_mul,
        inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    simp_rw [hrew]; rw [← integral_zero X ℝ (μ := μ)]
    have hmem : MemLp (U.indicator g) 2 μ :=
      (memLp_indicator_iff_restrict hU_open.measurableSet.nullMeasurableSet).mpr (Lp.memLp g)
    refine tendsto_integral_of_dominated_convergence
      (F := fun k x ↦ ‖(innerCutoffC0 hU_sub k x - 1) * U.indicator g x‖ ^ 2)
      (fun x ↦ ‖U.indicator g x‖ ^ 2)
      (fun k ↦ (((innerCutoffC0 hU_sub k).continuous.sub continuous_const).aestronglyMeasurable.mul
        hmem.aestronglyMeasurable).norm.pow 2)
      (hmem.integrable_norm_pow (by norm_num))
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        set t : ℝ := max 0 (min 1 (2 * ((k : ℝ) + 1) * Metric.infDist x Uᶜ - 1))
        have ht0 : 0 ≤ t := le_max_left _ _
        have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have hsub_le : ‖innerCutoffC0 hU_sub k x - 1‖ ≤ 1 := by
          change ‖((t : ℝ) : ℂ) - (1 : ℝ)‖ ≤ 1
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by linarith)]; linarith
        exact mul_le_of_le_one_left (sq_nonneg _)
          (by nlinarith [norm_nonneg (innerCutoffC0 hU_sub k x - 1)]))
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hxU : x ∈ U
    · have hpos : 0 < Metric.infDist x Uᶜ :=
        (hU_open.isClosed_compl.notMem_iff_infDist_pos hUc).mp (by simpa using hxU)
      obtain ⟨N, hN⟩ := exists_nat_ge (1 / Metric.infDist x Uᶜ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hge1 : 1 ≤ 2 * ((k : ℝ) + 1) * Metric.infDist x Uᶜ - 1 := by
        have hk' : 1 / Metric.infDist x Uᶜ ≤ (k : ℝ) + 1 :=
          hN.trans (by exact_mod_cast Nat.le_succ_of_le hk)
        rw [div_le_iff₀ hpos] at hk'; linarith
      have hval : innerCutoffC0 hU_sub k x = 1 := by
        change ((max (0 : ℝ) (min 1 (2 * ((k : ℝ) + 1) * Metric.infDist x Uᶜ - 1)) : ℝ) : ℂ) = 1
        rw [min_eq_left hge1, max_eq_right zero_le_one, Complex.ofReal_one]
      rw [hval, sub_self, zero_mul, norm_zero, sq, mul_zero]
    · simp [indicator_of_notMem hxU]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma cellMatrixBlock_eq_zero_of_propagation {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {D : Set X} {V : D → Set X} (hV_open : ∀ u, IsOpen (V u))
    {C P : ℝ} (hP : 0 ≤ P) (hV_ball : ∀ u, V u ⊆ Metric.ball u.1 C)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : HasPropagationLEL2 μ P T)
    {u v : D} (hdist : P + 2 * C < dist u.1 v.1) :
    cellMatrixBlock μ (fun w ↦ (hV_open w).measurableSet) T u v = 0 := by
  have hV_sep : ∀ x ∈ V u, ∀ y ∈ V v, P < dist x y := fun x hx y hy ↦ by
    have hxu : dist x u.1 < C := Metric.mem_ball.mp (hV_ball u hx)
    have hyv : dist y v.1 < C := Metric.mem_ball.mp (hV_ball v hy)
    linarith [dist_triangle u.1 y v.1, dist_triangle u.1 x y, dist_comm u.1 x]
  rcases (V u).eq_empty_or_nonempty with hu_emp | ⟨x₀, hx₀⟩
  · refine ContinuousLinearMap.ext fun ξ ↦ Lp.ext ?_
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (Set.subset_univ _)
      (by rw [Measure.restrict_apply_univ, hu_emp, measure_empty])
  rcases (V v).eq_empty_or_nonempty with hv_emp | ⟨y₀, hy₀⟩
  · refine ContinuousLinearMap.ext fun ξ ↦ ?_
    have hξ : ξ = 0 := Lp.ext <| by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (Set.subset_univ _)
        (by rw [Measure.restrict_apply_univ, hv_emp, measure_empty])
    simp [hξ]
  have hUc : (V u)ᶜ.Nonempty := ⟨y₀, fun hyu ↦ by
    have := hV_sep y₀ hyu y₀ hy₀; rw [dist_self] at this; linarith⟩
  have hVc : (V v)ᶜ.Nonempty := ⟨x₀, fun hxv ↦ by
    have := hV_sep x₀ hx₀ x₀ hxv; rw [dist_self] at this; linarith⟩
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
  rw [zero_apply, inner_zero_right, cellMatrixBlock_apply,
    ← CellL2.inner_zeroExtendLI_eq ℂ μ (hV_open u).measurableSet]
  have hlim_u := tendsto_mulC0Hom_innerCutoffC0_zeroExtendLI μ (hV_open u) (hV_ball u) hUc η
  have hlim_v := T.continuous.continuousAt.tendsto.comp
    (tendsto_mulC0Hom_innerCutoffC0_zeroExtendLI μ (hV_open v) (hV_ball v) hVc ξ)
  refine tendsto_nhds_unique (hlim_u.inner hlim_v) (tendsto_const_nhds.congr fun k ↦ ?_)
  have hzero : (mulC0Hom μ (innerCutoffC0 (hV_ball u) k)).comp
      (T.comp (mulC0Hom μ (innerCutoffC0 (hV_ball v) k))) = 0 :=
    (hasPropagationLEL2_iff μ P T).mp hT _ _ fun x hx y hy ↦
      hV_sep x (tsupport_innerCutoffC0_subset (hV_ball u) k hx)
        y (tsupport_innerCutoffC0_subset (hV_ball v) k hy)
  have hself : ContinuousLinearMap.adjoint (mulC0Hom μ (innerCutoffC0 (hV_ball u) k)) =
      mulC0Hom μ (innerCutoffC0 (hV_ball u) k) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, innerCutoffC0_star]
  have hadj : ⟪mulC0Hom μ (innerCutoffC0 (hV_ball u) k)
      (CellL2.zeroExtendLI ℂ μ (hV_open u).measurableSet η),
      T (mulC0Hom μ (innerCutoffC0 (hV_ball v) k)
        (CellL2.zeroExtendLI ℂ μ (hV_open v).measurableSet ξ))⟫_ℂ =
      ⟪CellL2.zeroExtendLI ℂ μ (hV_open u).measurableSet η,
        (mulC0Hom μ (innerCutoffC0 (hV_ball u) k)).comp
          (T.comp (mulC0Hom μ (innerCutoffC0 (hV_ball v) k)))
          (CellL2.zeroExtendLI ℂ μ (hV_open v).measurableSet ξ)⟫_ℂ := by
    calc ⟪mulC0Hom μ (innerCutoffC0 (hV_ball u) k)
            (CellL2.zeroExtendLI ℂ μ (hV_open u).measurableSet η),
            T (mulC0Hom μ (innerCutoffC0 (hV_ball v) k)
              (CellL2.zeroExtendLI ℂ μ (hV_open v).measurableSet ξ))⟫_ℂ
      _ = ⟪ContinuousLinearMap.adjoint (mulC0Hom μ (innerCutoffC0 (hV_ball u) k))
            (CellL2.zeroExtendLI ℂ μ (hV_open u).measurableSet η),
            T (mulC0Hom μ (innerCutoffC0 (hV_ball v) k)
              (CellL2.zeroExtendLI ℂ μ (hV_open v).measurableSet ξ))⟫_ℂ := by rw [hself]
      _ = _ := by
          rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply]
  exact (hadj.trans (by rw [hzero, zero_apply, inner_zero_right])).symm

private lemma hasSum_zeroExtendLI_restrictCLM {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {D : Set X} (hD : IsDeloneSet D) {V : D → Set X} (hV : IsNullBoundaryPartition μ D V)
    (ξ : Lp ℂ 2 μ) :
    HasSum (fun u : D ↦ CellL2.zeroExtendLI ℂ μ (hV.isOpen u).measurableSet
      (CellL2.restrictCLM ℂ μ (V u) ξ)) ξ := by
  classical
  have : Countable D := hD.countable.to_subtype
  have hsum := CellL2.isHilbertSum_zeroExtendLI (𝕜 := ℂ) (μ := μ)
    (fun u ↦ (hV.isOpen u).measurableSet) hV.pairwise_disjoint hV.measure_compl_iUnion_eq_zero
  let w : lp (fun u : D ↦ Lp ℂ 2 (μ.restrict (V u))) 2 := hsum.linearIsometryEquiv ξ
  have hcoord : ∀ u : D, w u = CellL2.restrictCLM ℂ μ (V u) ξ := fun u ↦ by
    refine ext_inner_left ℂ fun a ↦ ?_
    calc ⟪a, w u⟫_ℂ
      _ = ⟪lp.single 2 u a, w⟫_ℂ := (lp.inner_single_left (𝕜 := ℂ) u a w).symm
      _ = ⟪hsum.linearIsometryEquiv.symm (lp.single 2 u a),
            hsum.linearIsometryEquiv.symm w⟫_ℂ :=
          (hsum.linearIsometryEquiv.symm.inner_map_map _ _).symm
      _ = ⟪a, CellL2.restrictCLM ℂ μ (V u) ξ⟫_ℂ := by
          dsimp [w]
          rw [LinearIsometryEquiv.symm_apply_apply, hsum.linearIsometryEquiv_symm_apply_single,
            CellL2.inner_zeroExtendLI_eq ℂ μ (hV.isOpen u).measurableSet]
  have h := hsum.hasSum_linearIsometryEquiv_symm w
  dsimp [w] at h
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.congr_fun fun u ↦ by rw [hcoord u]

private lemma rank_finset_sum_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : Finset ι) (K : ι → (H →L[ℂ] H)) (n : ℕ) (hK : ∀ u ∈ F, (K u).rank ≤ n) :
    (∑ u ∈ F, K u).rank ≤ (F.card * n : ℕ) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul, Nat.cast_add]
    have hrange : LinearMap.range (K a + ∑ u ∈ s, K u).toLinearMap ≤
        LinearMap.range (K a).toLinearMap ⊔ LinearMap.range (∑ u ∈ s, K u).toLinearMap := by
      rintro _ ⟨ξ, rfl⟩
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ ξ) (LinearMap.mem_range_self _ ξ)
    have hadd : (K a + ∑ u ∈ s, K u).rank ≤ (K a).rank + (∑ u ∈ s, K u).rank :=
      (Submodule.rank_mono hrange).trans (Submodule.rank_add_le_rank_add_rank _ _)
    rw [add_comm ((s.card * n : ℕ) : Cardinal)]
    exact hadd.trans (add_le_add (hK a (Finset.mem_insert_self a s))
      (ih fun u hu ↦ hK u (Finset.mem_insert_of_mem hu)))

private lemma exists_rank_le_norm_mulC0Hom_comp_sub_lt {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {V : D → Set X} (hV : IsNullBoundaryPartition μ D V)
    (ζ : ∀ u : D, lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict (V u)))
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT_prop : HasFinitePropagationL2 μ T)
    (hT_proj : ∀ ε > 0, ∃ n : ℕ, ∀ u v : D,
      ‖cellMatrixBlock μ (fun w ↦ (hV.isOpen w).measurableSet) T u v -
        (trivializedCellProj (ζ u) n).comp
          ((cellMatrixBlock μ (fun w ↦ (hV.isOpen w).measurableSet) T u v).comp
            (trivializedCellProj (ζ v) n))‖ < ε)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ f : C₀(X, ℂ), Bornology.IsBounded (tsupport f) → Metric.diam (tsupport f) ≤ ρ →
      ‖f‖ ≤ 1 → ∃ K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, K.rank ≤ N ∧ ‖(mulC0Hom μ f).comp T - K‖ < ε := by
  classical
  obtain ⟨P, hP, hTP⟩ := (hasFinitePropagationL2_iff μ T).mp hT_prop
  set C : ℝ := max (2 * deloneCovRad D) 0
  have hV_ball : ∀ u : D, V u ⊆ Metric.ball u.1 C := fun u ↦
    (hV.subset_ball u).trans (Metric.ball_subset_ball (le_max_left _ _))
  obtain ⟨N₁, hN₁⟩ := exists_finset_cells_meeting_tsupport hμ hD hV_ball hρ
  set R₂ : ℝ := P + 2 * C + 1
  obtain ⟨N₂, hN₂⟩ := hμ.exists_inter_closedBall_ncard_le hD.1 hD.2.2.1 R₂
    (by dsimp [R₂, C]; positivity)
  set δ : ℝ := ε / ((N₁ : ℝ) * (N₂ : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨n, hn⟩ := hT_proj δ hδ
  refine ⟨N₁ * n, fun f hb hd hf ↦ ?_⟩
  obtain ⟨F, hF_card, hF_disj⟩ := hN₁ f hb hd
  let hV_meas : ∀ w : D, MeasurableSet (V w) := fun w ↦ (hV.isOpen w).measurableSet
  let G : D → Finset D := fun u ↦
    ((hN₂ u.1).1.preimage Subtype.val_injective.injOn).toFinset
  have hG_card : ∀ u : D, (G u).card ≤ N₂ := fun u ↦ by
    have himg : Subtype.val '' (G u : Set D) ⊆ D ∩ Metric.closedBall u.1 R₂ := by
      rintro _ ⟨v, hv, rfl⟩
      exact ((hN₂ u.1).1.preimage Subtype.val_injective.injOn).mem_toFinset.mp hv
    calc (G u).card
      _ = (Subtype.val '' (G u : Set D)).ncard := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
      _ ≤ (D ∩ Metric.closedBall u.1 R₂).ncard := Set.ncard_le_ncard himg (hN₂ u.1).1
      _ ≤ N₂ := (hN₂ u.1).2
  have hG_zero : ∀ u v : D, v ∉ G u → cellMatrixBlock μ hV_meas T u v = 0 := fun u v hv ↦ by
    refine cellMatrixBlock_eq_zero_of_propagation hV.isOpen hP hV_ball hTP ?_
    by_contra hle; push Not at hle
    exact hv (((hN₂ u.1).1.preimage Subtype.val_injective.injOn).mem_toFinset.mpr
      ⟨v.2, Metric.mem_closedBall.mpr (by rw [dist_comm]; dsimp [R₂]; linarith)⟩)
  let liftBlock : (u v : D) →
      (Lp ℂ 2 (μ.restrict (V v)) →L[ℂ] Lp ℂ 2 (μ.restrict (V u))) →
      (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := fun u v B ↦
    (mulC0Hom μ f).comp ((CellL2.zeroExtendLI ℂ μ (hV_meas u)).toContinuousLinearMap.comp
      (B.comp (CellL2.restrictCLM ℂ μ (V v))))
  have hdecomp : (mulC0Hom μ f).comp T =
      ∑ u ∈ F, ∑ v ∈ G u, liftBlock u v (cellMatrixBlock μ hV_meas T u v) := by
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    have h1 := (mulC0Hom μ f).hasSum (hasSum_zeroExtendLI_restrictCLM hD.isDeloneSet hV (T ξ))
    have h1' : mulC0Hom μ f (T ξ) = ∑ u ∈ F, mulC0Hom μ f
        (CellL2.zeroExtendLI ℂ μ (hV_meas u) (CellL2.restrictCLM ℂ μ (V u) (T ξ))) :=
      h1.unique <| hasSum_sum_of_ne_finset_zero (s := F) fun u hu ↦
        mulC0Hom_zeroExtendLI_eq_zero_of_disjoint μ (hV_meas u) (hF_disj u hu) _
    rw [ContinuousLinearMap.comp_apply, h1', FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have h2 := (((CellL2.restrictCLM ℂ μ (V u)).comp T).hasSum
      (hasSum_zeroExtendLI_restrictCLM hD.isDeloneSet hV ξ)).congr_fun fun v ↦
        cellMatrixBlock_apply μ hV_meas T u v _
    have h2' : CellL2.restrictCLM ℂ μ (V u) (T ξ) =
        ∑ v ∈ G u, cellMatrixBlock μ hV_meas T u v (CellL2.restrictCLM ℂ μ (V v) ξ) :=
      h2.unique <| hasSum_sum_of_ne_finset_zero (s := G u) fun v hv ↦ by
        rw [hG_zero u v hv, zero_apply]
    rw [h2', map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]; rfl
  let K_row : D → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := fun u ↦
    ((mulC0Hom μ f).comp ((CellL2.zeroExtendLI ℂ μ (hV_meas u)).toContinuousLinearMap.comp
      (trivializedCellProj (ζ u) n))).comp
      (∑ v ∈ G u, ((cellMatrixBlock μ hV_meas T u v).comp (trivializedCellProj (ζ v) n)).comp
        (CellL2.restrictCLM ℂ μ (V v)))
  let K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ∑ u ∈ F, K_row u
  have hK_eq : K = ∑ u ∈ F, ∑ v ∈ G u, liftBlock u v
      ((trivializedCellProj (ζ u) n).comp
        ((cellMatrixBlock μ hV_meas T u v).comp (trivializedCellProj (ζ v) n))) :=
    Finset.sum_congr rfl fun u _ ↦ ContinuousLinearMap.ext fun ξ ↦ by
      simp [K_row, liftBlock, map_sum]
  have hK_rank : K.rank ≤ (N₁ * n : ℕ) := by
    refine (rank_finset_sum_le F K_row n fun u _ ↦ ?_).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right n hF_card))
    exact (LinearMap.rank_comp_le_left _ _).trans <|
      (LinearMap.rank_comp_le_right _ _).trans <|
        (LinearMap.rank_comp_le_right _ _).trans (rank_trivializedCellProj_le (ζ u) n)
  have hnorm_lift : ∀ u v B, ‖liftBlock u v B‖ ≤ ‖B‖ := fun u v B ↦ by
    have hres : ‖CellL2.restrictCLM ℂ μ (V v)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
        rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (CellL2.coeFn_restrictCLM ℂ μ ξ)]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top ξ) (eLpNorm_restrict_le ξ 2 μ (V v))
    have hfn : ‖mulC0Hom μ f‖ ≤ 1 := (norm_mulC0Hom_le μ f).trans hf
    have hext := (CellL2.zeroExtendLI ℂ μ (hV_meas u)).norm_toContinuousLinearMap_le
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) hfn).trans <|
        (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          (mul_le_of_le_one_left (norm_nonneg _) hext).trans <|
            (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
              mul_le_of_le_one_right (norm_nonneg B) hres
  have hdiff : (mulC0Hom μ f).comp T - K = ∑ u ∈ F, ∑ v ∈ G u, liftBlock u v
      (cellMatrixBlock μ hV_meas T u v - (trivializedCellProj (ζ u) n).comp
        ((cellMatrixBlock μ hV_meas T u v).comp (trivializedCellProj (ζ v) n))) := by
    rw [hdecomp, hK_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ ContinuousLinearMap.ext fun ξ ↦ by simp [liftBlock]
  refine ⟨K, hK_rank, ?_⟩
  rw [hdiff]
  have hsum_le : ‖∑ u ∈ F, ∑ v ∈ G u, liftBlock u v
      (cellMatrixBlock μ hV_meas T u v - (trivializedCellProj (ζ u) n).comp
        ((cellMatrixBlock μ hV_meas T u v).comp (trivializedCellProj (ζ v) n)))‖ ≤
      (N₁ : ℝ) * (N₂ : ℝ) * δ := by
    calc ‖∑ u ∈ F, ∑ v ∈ G u, liftBlock u v _‖
      _ ≤ ∑ u ∈ F, ‖∑ v ∈ G u, liftBlock u v _‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ F, ∑ v ∈ G u, ‖liftBlock u v _‖ := Finset.sum_le_sum fun u _ ↦ norm_sum_le _ _
      _ ≤ ∑ u ∈ F, ∑ _v ∈ G u, δ := Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
          (hnorm_lift u v _).trans (hn u v).le
      _ = ∑ u ∈ F, ((G u).card : ℝ) * δ := by simp
      _ ≤ ∑ _u ∈ F, (N₂ : ℝ) * δ := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hG_card u)) hδ.le
      _ = (F.card : ℝ) * ((N₂ : ℝ) * δ) := by simp
      _ ≤ (N₁ : ℝ) * ((N₂ : ℝ) * δ) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hF_card) (mul_nonneg (Nat.cast_nonneg _) hδ.le)
      _ = (N₁ : ℝ) * (N₂ : ℝ) * δ := by ring
  have hlt : (N₁ : ℝ) * (N₂ : ℝ) * δ < ε := by
    dsimp [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (N₁ : ℝ) * (N₂ : ℝ) + 1)]
    nlinarith
  exact hsum_le.trans_lt hlt

/-- Sufficient direction of the fixed-trivialization cell-matrix criterion: a finite-propagation
operator on `Lp ℂ 2 μ` whose cell-matrix blocks are uniformly approximated by a fixed family of
trivialized finite-rank projections is uniformly locally compact. -/
theorem isUniformlyLocallyCompactL2_of_tendsto_trivializedCellProj
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {V : D → Set X} (hV : IsNullBoundaryPartition μ D V)
    (ζ : ∀ u : D, lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict (V u)))
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT_prop : HasFinitePropagationL2 μ T)
    (hT_proj : ∀ ε > 0, ∃ n : ℕ, ∀ u v : D,
      ‖cellMatrixBlock μ (fun w ↦ (hV.isOpen w).measurableSet) T u v -
        (trivializedCellProj (ζ u) n).comp
          ((cellMatrixBlock μ (fun w ↦ (hV.isOpen w).measurableSet) T u v).comp
            (trivializedCellProj (ζ v) n))‖ < ε) :
    IsUniformlyLocallyCompactL2 μ T := by
  have hT_star_proj : ∀ ε > 0, ∃ n : ℕ, ∀ u v : D,
      ‖cellMatrixBlock μ (fun w ↦ (hV.isOpen w).measurableSet) (star T) u v -
        (trivializedCellProj (ζ u) n).comp
          ((cellMatrixBlock μ (fun w ↦ (hV.isOpen w).measurableSet) (star T) u v).comp
            (trivializedCellProj (ζ v) n))‖ < ε := fun ε hε ↦ by
    obtain ⟨n, hn⟩ := hT_proj ε hε
    refine ⟨n, fun u v ↦ ?_⟩
    have hpu : ContinuousLinearMap.adjoint (trivializedCellProj (ζ u) n) =
        trivializedCellProj (ζ u) n := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact (isSelfAdjoint_trivializedCellProj (ζ u) n).star_eq
    have hpv : ContinuousLinearMap.adjoint (trivializedCellProj (ζ v) n) =
        trivializedCellProj (ζ v) n := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact (isSelfAdjoint_trivializedCellProj (ζ v) n).star_eq
    have hadj : ContinuousLinearMap.adjoint
        (cellMatrixBlock μ (fun w ↦ (hV.isOpen w).measurableSet) T v u -
          (trivializedCellProj (ζ v) n).comp
            ((cellMatrixBlock μ (fun w ↦ (hV.isOpen w).measurableSet) T v u).comp
              (trivializedCellProj (ζ u) n))) =
        cellMatrixBlock μ (fun w ↦ (hV.isOpen w).measurableSet) (star T) u v -
          (trivializedCellProj (ζ u) n).comp
            ((cellMatrixBlock μ (fun w ↦ (hV.isOpen w).measurableSet) (star T) u v).comp
              (trivializedCellProj (ζ v) n)) := by
      rw [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        hpu, hpv, cellMatrixBlock_star, ContinuousLinearMap.comp_assoc]
    rw [← hadj, LinearIsometryEquiv.norm_map]
    exact hn v u
  rw [isUniformlyLocallyCompactL2_iff]
  intro ρ hρ
  rw [isUniformlyApproximable_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ :=
    exists_rank_le_norm_mulC0Hom_comp_sub_lt hμ hD hV ζ hT_prop hT_proj hρ hε
  obtain ⟨N₂, hN₂⟩ :=
    exists_rank_le_norm_mulC0Hom_comp_sub_lt hμ hD hV ζ hT_prop.star hT_star_proj hρ hε
  refine ⟨max N₁ N₂, ?_⟩
  rintro A ⟨f, hb, hd, hf, hA⟩
  rcases hA with rfl | rfl
  · obtain ⟨K, hK_rank, hK_lt⟩ := hN₁ f hb hd hf
    exact ⟨K, hK_rank.trans (Nat.cast_le.mpr (le_max_left N₁ N₂)), hK_lt⟩
  · have hsupp_star : tsupport (star f : C₀(X, ℂ)) = tsupport f := by
      unfold tsupport; congr 1; ext x; simp
    obtain ⟨K, hK_rank, hK_lt⟩ := hN₂ (star f) (hsupp_star ▸ hb) (hsupp_star ▸ hd)
      (by rwa [norm_star])
    refine ⟨star K, ?_, ?_⟩
    · rw [ContinuousLinearMap.star_eq_adjoint]
      exact ((ContinuousLinearMap.rank_adjoint_le_iff K).mpr hK_rank).trans
        (Nat.cast_le.mpr (le_max_right N₁ N₂))
    · have hstar_eq : star ((mulC0Hom μ (star f)).comp (star T) - K) =
          T.comp (mulC0Hom μ f) - star K := by
        change star (mulC0Hom μ (star f) * star T - K) = T * mulC0Hom μ f - star K
        rw [star_sub, star_mul, ← map_star, star_star, star_star]
      rw [← hstar_eq, norm_star]
      exact hK_lt

/-- Corollary: under the hypotheses of `isUniformlyLocallyCompactL2_of_tendsto_trivializedCellProj`,
the operator `T` belongs to Špakula's Roe $C^*$-subalgebra `spakulaRoeSubalgebra μ`. -/
theorem mem_spakulaRoeSubalgebra_of_tendsto_trivializedCellProj
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {V : D → Set X} (hV : IsNullBoundaryPartition μ D V)
    (ζ : ∀ u : D, lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict (V u)))
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT_prop : HasFinitePropagationL2 μ T)
    (hT_proj : ∀ ε > 0, ∃ n : ℕ, ∀ u v : D,
      ‖cellMatrixBlock μ (fun w ↦ (hV.isOpen w).measurableSet) T u v -
        (trivializedCellProj (ζ u) n).comp
          ((cellMatrixBlock μ (fun w ↦ (hV.isOpen w).measurableSet) T u v).comp
            (trivializedCellProj (ζ v) n))‖ < ε) :
    T ∈ spakulaRoeSubalgebra μ := by
  rw [spakulaRoeSubalgebra_def]
  exact subset_closure ((mem_algebraicSpakulaRoeSubalgebra_iff μ T).mpr
    ⟨hT_prop, isUniformlyLocallyCompactL2_of_tendsto_trivializedCellProj
      hμ hD hV ζ hT_prop hT_proj⟩)

end SufficientTrivializationCriterion

/-! ### Unit-Interval Partition on `(ℝ, volume)` and Necessity Counterexample -/

section RealTrivializationErratum

/-- The integer lattice `ℤ ⊆ ℝ` as a Delone set. -/
@[expose]
def intDelone : Set ℝ := Set.range (fun k : ℤ ↦ (k : ℝ))

lemma intDelone_def : intDelone = Set.range (fun k : ℤ ↦ (k : ℝ)) := rfl

/-- Open unit-interval cell `(u - 1/2, u + 1/2)` centered at an integer point `u : intDelone`. -/
@[expose]
noncomputable def intUnitCell (u : intDelone) : Set ℝ := Set.Ioo (u.1 - 1 / 2) (u.1 + 1 / 2)

lemma intUnitCell_def (u : intDelone) : intUnitCell u = Set.Ioo (u.1 - 1 / 2) (u.1 + 1 / 2) := rfl

private lemma isRDense_half_intDelone : IsRDense (1 / 2 : ℝ) intDelone := fun x ↦ by
  refine ⟨(⌊x + 1 / 2⌋ : ℝ), ⟨⌊x + 1 / 2⌋, rfl⟩, ?_⟩
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩

/-- The integer lattice `intDelone` is a `(1, 1)`-Delone subset of `ℝ`. -/
theorem isDeloneWith_intDelone : IsDeloneWith 1 1 intDelone := by
  refine ⟨one_pos, one_pos, ?_, isRDense_half_intDelone.mono (by norm_num)⟩
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
  have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
  rw [Real.dist_eq]; dsimp only
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)

/-- The separation invariant `deloneSep intDelone` equals `1`. -/
theorem deloneSep_intDelone : deloneSep intDelone = 1 := by
  refine le_antisymm ?_ ?_
  · rw [deloneSep_def]
    have h1 := iInf_le (fun a : intDelone ↦ ⨅ (b : intDelone) (_ : (a : ℝ) ≠ b),
      ENNReal.ofReal (dist a.1 b.1)) ⟨0, 0, by norm_num⟩
    have h2 := iInf_le (fun b : intDelone ↦ ⨅ (_ : (0 : ℝ) ≠ b.1),
      ENNReal.ofReal (dist (0 : ℝ) b.1)) ⟨1, 1, by norm_num⟩
    have h3 := iInf_le (fun _ : (0 : ℝ) ≠ 1 ↦ ENNReal.ofReal (dist (0 : ℝ) 1)) (by norm_num)
    exact h1.trans (h2.trans (h3.trans_eq (by rw [Real.dist_eq]; norm_num)))
  · rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by norm_num]
    exact isDeloneWith_intDelone.ofReal_le_deloneSep

/-- The covering radius `deloneCovRad intDelone` equals `1 / 2`. -/
theorem deloneCovRad_intDelone : deloneCovRad intDelone = 1 / 2 := by
  refine le_antisymm (deloneCovRad_le (by norm_num) isRDense_half_intDelone) ?_
  refine isDeloneWith_intDelone.isDeloneSet.le_deloneCovRad_of_forall_dist (1 / 2 : ℝ) ?_
  rintro _ ⟨k, rfl⟩
  rw [Real.dist_eq]; dsimp only
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [abs_of_nonpos (by linarith)]; linarith

private lemma intUnitCell_eq_ball (u : intDelone) : intUnitCell u = Metric.ball u.1 (1 / 2) := by
  rw [intUnitCell_def, Real.ball_eq_Ioo]

private lemma intUnitCell_pairwise_disjoint :
    Pairwise (fun u v : intDelone ↦ Disjoint (intUnitCell u) (intUnitCell v)) := by
  intro u v huv
  rw [intUnitCell_eq_ball, intUnitCell_eq_ball]
  refine Metric.ball_disjoint_ball ?_
  have hsep := isDeloneWith_intDelone.2.2.1 u.1 u.2 v.1 v.2 (Subtype.val_injective.ne huv)
  linarith

private lemma iUnion_closure_intUnitCell :
    (⋃ u : intDelone, closure (intUnitCell u)) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  let k : ℤ := ⌊x + 1 / 2⌋
  have h1 : (k : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  refine Set.mem_iUnion.mpr ⟨⟨(k : ℝ), k, rfl⟩, ?_⟩
  rw [intUnitCell_def, closure_Ioo (by linarith)]
  exact ⟨by linarith, by linarith⟩

private lemma intUnitCell_volume_ne_top (u : intDelone) :
    (volume : Measure ℝ) (intUnitCell u) ≠ ⊤ := by
  rw [intUnitCell_def, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

private lemma intUnitCell_not_finiteDimensional (u : intDelone) :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u))) :=
  CellL2.not_finiteDimensional_restrict_of_isOpen_of_perfectSpace volume isOpen_Ioo
    ⟨u.1, by rw [intUnitCell_def]; exact ⟨by linarith, by linarith⟩⟩
    (intUnitCell_volume_ne_top u)

/-- The unit-interval partition `intUnitCell` on `(ℝ, volume)` satisfies `IsManuilovPartition`. -/
theorem isManuilovPartition_intUnitCell :
    IsManuilovPartition (volume : Measure ℝ) intDelone intUnitCell := by
  have hnt : intDelone.Nontrivial := ⟨0, ⟨0, by norm_num⟩, 1, ⟨1, by norm_num⟩, by norm_num⟩
  refine ⟨fun _ ↦ isOpen_Ioo, fun u ↦ ⟨?_, ?_⟩, intUnitCell_pairwise_disjoint,
    iUnion_closure_intUnitCell,
    fun u _ hε ↦ exists_measure_sdiff_innerErosion_lt isOpen_Ioo (intUnitCell_volume_ne_top u) hε,
    intUnitCell_not_finiteDimensional⟩
  · rw [setOf_edist_lt_deloneSep_div_two_eq_ball hnt u.1, deloneSep_intDelone,
      ENNReal.toReal_one, intUnitCell_eq_ball]
  · rw [intUnitCell_eq_ball, deloneCovRad_intDelone]
    exact Metric.ball_subset_ball (by norm_num)

/-- The unit-interval partition `intUnitCell` on `(ℝ, volume)` is a null-boundary Delone partition.
-/
theorem isNullBoundaryPartition_intUnitCell :
    IsNullBoundaryPartition (volume : Measure ℝ) intDelone intUnitCell := by
  have hnt : intDelone.Nontrivial := ⟨0, ⟨0, by norm_num⟩, 1, ⟨1, by norm_num⟩, by norm_num⟩
  refine ⟨fun _ ↦ isOpen_Ioo, fun u ↦ ⟨?_, ?_⟩, intUnitCell_pairwise_disjoint,
    iUnion_closure_intUnitCell, ?_, ?_,
    fun u _ hε ↦ exists_measure_sdiff_innerErosion_lt isOpen_Ioo (intUnitCell_volume_ne_top u) hε,
    intUnitCell_not_finiteDimensional⟩
  · rw [setOf_edist_lt_deloneSep_div_four_eq_ball hnt u.1, deloneSep_intDelone,
      ENNReal.toReal_one, intUnitCell_eq_ball]
    exact Metric.ball_subset_ball (by norm_num)
  · rw [intUnitCell_eq_ball, deloneCovRad_intDelone]
    exact Metric.ball_subset_ball (by norm_num)
  · have hsub : (⋃ u : intDelone, intUnitCell u)ᶜ ⊆ Set.range (fun k : ℤ ↦ (k : ℝ) - 1 / 2) := by
      intro x hx
      rw [Set.mem_compl_iff, Set.mem_iUnion] at hx; push Not at hx
      let k : ℤ := ⌊x + 1 / 2⌋
      have h1 : (k : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
      have h2 : x + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
      have hnot := hx ⟨(k : ℝ), k, rfl⟩
      rw [intUnitCell_def, Set.mem_Ioo, not_and_or] at hnot
      exact ⟨k, by rcases hnot with hle | hge <;> linarith⟩
    exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
  · intro u v huv
    have hsub : closure (intUnitCell u) ∩ closure (intUnitCell v) ⊆
        {u.1 - 1 / 2, u.1 + 1 / 2} := by
      rintro x ⟨hxu, hxv⟩
      rw [intUnitCell_def, closure_Ioo (by linarith)] at hxu hxv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have hsep := isDeloneWith_intDelone.2.2.1 u.1 u.2 v.1 v.2 (Subtype.val_injective.ne huv)
      rw [Real.dist_eq] at hsep
      rcases le_or_gt u.1 v.1 with hle | hgt
      · have hv_ge : u.1 + 1 ≤ v.1 := by rw [abs_of_nonpos (by linarith)] at hsep; linarith
        exact Or.inr (by linarith [hxu.2, hxv.1])
      · have hv_le : v.1 + 1 ≤ u.1 := by rw [abs_of_pos (by linarith)] at hsep; linarith
        exact Or.inl (by linarith [hxu.1, hxv.2])
    exact measure_mono_null hsub (((Set.toFinite _).countable).measure_zero volume)

/-- Disproof of necessity for the fixed-trivialization cell-matrix criterion on `(ℝ, volume)`:
for every choice of isometric trivializations `ζ u : ℓ²(ℕ, ℂ) ≃ₗᵢ L²(u - 1/2, u + 1/2)`, there
exists an operator `T ∈ spakulaRoeSubalgebra volume` of propagation `≤ 1` that is uniformly locally
compact and yet satisfies `‖T_{uu} - P_{u, n} T_{uu} P_{u, n}‖ = 1` for some `u : intDelone` at
every truncation level `n : ℕ`. -/
theorem exists_spakulaRoe_not_uniform_trivializedCellProj_real
    (ζ : ∀ u : intDelone,
      lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u))) :
    ∃ T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      HasPropagationLEL2 volume 1 T ∧
      IsUniformlyLocallyCompactL2 volume T ∧
      T ∈ spakulaRoeSubalgebra volume ∧
      ∀ n : ℕ, ∃ u : intDelone,
        ‖cellMatrixBlock volume
            (fun w ↦ (isNullBoundaryPartition_intUnitCell.isOpen w).measurableSet) T u u -
          (trivializedCellProj (ζ u) n).comp
            ((cellMatrixBlock volume
              (fun w ↦ (isNullBoundaryPartition_intUnitCell.isOpen w).measurableSet) T u u).comp
              (trivializedCellProj (ζ u) n))‖ = 1 := by
  let hV_meas : ∀ w : intDelone, MeasurableSet (intUnitCell w) :=
    fun w ↦ (isNullBoundaryPartition_intUnitCell.isOpen w).measurableSet
  let idx : intDelone → ℕ := fun u ↦ (⌊u.1⌋).toNat
  let e : ∀ u : intDelone, Lp ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u)) :=
    fun u ↦ ζ u (lp.single 2 (idx u) (1 : ℂ))
  have he_norm : ∀ u : intDelone, ‖e u‖ = 1 := fun u ↦ by
    dsimp [e]
    rw [(ζ u).norm_map, lp.norm_single (by norm_num), norm_one]
  let T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    blockDiagRankOneOp volume hV_meas isNullBoundaryPartition_intUnitCell.pairwise_disjoint
      e e (fun u ↦ (he_norm u).le) (fun u ↦ (he_norm u).le)
  have hball : ∀ u : intDelone, intUnitCell u ⊆ Metric.ball u.1 (1 / 2) := fun u ↦
    (intUnitCell_eq_ball u).subset
  refine ⟨T, ?_, ?_, ?_, fun n ↦ ?_⟩
  · simpa using hasPropagationLEL2_blockDiagRankOneOp hV_meas
      isNullBoundaryPartition_intUnitCell.pairwise_disjoint hball e e
      (fun u ↦ (he_norm u).le) (fun u ↦ (he_norm u).le)
  · exact isUniformlyLocallyCompactL2_blockDiagRankOneOp hasBoundedGeometryMeasure_real_volume
      isDeloneWith_intDelone hV_meas isNullBoundaryPartition_intUnitCell.pairwise_disjoint
      hball e e (fun u ↦ (he_norm u).le) (fun u ↦ (he_norm u).le)
  · exact blockDiagRankOneOp_mem_spakulaRoeSubalgebra hasBoundedGeometryMeasure_real_volume
      isDeloneWith_intDelone hV_meas isNullBoundaryPartition_intUnitCell.pairwise_disjoint
      hball e e (fun u ↦ (he_norm u).le) (fun u ↦ (he_norm u).le)
  · let u : intDelone := ⟨(n : ℝ), (n : ℤ), by simp⟩
    refine ⟨u, ?_⟩
    have hidx : idx u = n := by
      change (⌊(n : ℝ)⌋).toNat = n
      rw [Int.floor_natCast, Int.toNat_natCast]
    have hproj_e : trivializedCellProj (ζ u) n (e u) = 0 := by
      dsimp [e]
      rw [trivializedCellProj_apply, LinearIsometryEquiv.symm_apply_apply, hidx]
      have hzero : ell2NatProj n (lp.single 2 n (1 : ℂ)) = 0 := by
        refine lp.ext <| funext fun k ↦ ?_
        rw [ell2NatProj_apply, lp.coeFn_zero, Pi.zero_apply, lp.single_apply, Pi.single_apply]
        split_ifs with hkn hkeq
        · subst hkeq; exact absurd hkn (lt_irrefl _)
        · rfl
        · rfl
      rw [hzero, map_zero]
    have hcomp_zero : (trivializedCellProj (ζ u) n).comp
        ((cellMatrixBlock volume hV_meas T u u).comp (trivializedCellProj (ζ u) n)) = 0 := by
      refine ContinuousLinearMap.ext fun ξ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, zero_apply, T,
        cellMatrixBlock_blockDiagRankOneOp_self, map_smul, hproj_e, smul_zero]
    rw [hcomp_zero, sub_zero]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
      rw [one_mul]
      change ‖cellMatrixBlock volume hV_meas T u u ξ‖ ≤ ‖ξ‖
      rw [cellMatrixBlock_blockDiagRankOneOp_self, norm_smul, he_norm u, mul_one]
      exact (norm_inner_le_norm (e u) ξ).trans (by rw [he_norm u, one_mul])
    · have hval : cellMatrixBlock volume hV_meas T u u (e u) = e u := by
        rw [cellMatrixBlock_blockDiagRankOneOp_self, inner_self_eq_norm_sq_to_K, he_norm u]
        simp
      have hle := (cellMatrixBlock volume hV_meas T u u).le_opNorm (e u)
      rw [hval, he_norm u, mul_one] at hle
      exact hle

end RealTrivializationErratum

end Papers.arxiv_2312_09363
