module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Porter,
   "Strongly Reduced Lattice Bases", arXiv:2304.12135 (v1),
   https://arxiv.org/abs/2304.12135v1 (2023). Original paper copyright (c) 2023
   Christian Porter, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.OrthogonalityDefect
public import Papers.arxiv_2304_12135.StronglyReduced

/-!
# Rank-5 Sharpness Witness and Statement-Clarification Counterexamples

Explicit rank-5 `D₅*` half-integer lattice sharpness witness for the four-vector exactness
threshold and the `5 / 4` length bound of strongly reduced bases, together with statement
clarification counterexamples for Christian Porter, *Strongly Reduced Lattice Bases*
(`arXiv:2304.12135v1`), inside `namespace Papers.arxiv_2304_12135`.

## Main declarations

- **Rank-5 `D₅*` sharpness witness**:
  `halfIntFiveMatrix`, `halfIntFiveMatrix_def`, `halfIntFiveMatrix_apply`,
  `halfIntFiveMatrix_det`, `halfIntFiveLattice`, `halfIntFiveLattice_def`,
  `halfIntFiveBasis`, `coe_halfIntFiveBasis_apply`,
  `euclideanSuccessiveMin_halfIntFiveLattice`, `isStronglyReduced_halfIntFiveBasis`,
  `norm_sq_last_halfIntFiveBasis`.
- **Statement-clarification counterexamples**:
  `errataShearedTwoMatrix`, `errataShearedTwoMatrix_def`, `errataShearedTwoMatrix_apply`,
  `errataShearedTwoMatrix_det`, `errataShearedTwoLattice`, `errataShearedTwoLattice_def`,
  `errataShearedTwoBasis`, `coe_errataShearedTwoBasis_apply`,
  `errata_transposed_gsoMu_counterexample`, `not_forall_minima_triangular_int_lattice_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.12135v1`):
- Sharpness of the four-vector exactness remark (line 130) and `\label{successiveminima}`
  (lines 88–90) at rank `5`: `isStronglyReduced_halfIntFiveBasis`,
  `euclideanSuccessiveMin_halfIntFiveLattice`, `norm_sq_last_halfIntFiveBasis`.
- Counterexample to the transposed Gram–Schmidt subscript formula (lines 76 and 114):
  `errata_transposed_gsoMu_counterexample`.
- Counterexample to a universal reading of Condition 1 (line 101) on `ℤ²`:
  `not_forall_minima_triangular_int_lattice_two`.

## Formalization Notes

- In the Gram–Schmidt squared-norm expansion (line 76) and equation `\label{1}` (line 114) of
  `arXiv:2304.12135v1`, the Gram–Schmidt coefficients are written with transposed subscripts
  $\mu_{i,j}$ (for $j > i$) and $\mu_{j,k}$ (for $k > j$) rather than $\mu_{j,i}$ and $\mu_{k,j}$.
  `errata_transposed_gsoMu_counterexample` exhibits a strongly reduced planar lattice basis where
  the transposed sum evaluates to `4` while the true squared norm is `5`.
- In Condition 1 of strong reduction (line 101 of `arXiv:2304.12135v1`), interpreting the clause
  universally over *all* linearly independent successive-minima tuples would leave no strongly
  reduced basis on $\mathbb{Z}^2$ (`not_forall_minima_triangular_int_lattice_two`).
-/

public section

open Module Set Submodule ZLattice
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2304_12135

/-! ## Rank-5 `D₅*` Sharpness Witness and Statement-Clarification Counterexamples -/

section SharpnessAndErrata

private lemma norm_sq_euclidean_fin {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ k : Fin d, v.ofLp k ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma ofLp_finset_sum {d : ℕ} {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ a ∈ s, f a).ofLp k = ∑ a ∈ s, (f a).ofLp k := by
  simp

private lemma ofLp_zsmul_toLp {d : ℕ} (c : ℤ) (g : Fin d → ℝ) (k : Fin d) :
    (c • WithLp.toLp 2 g).ofLp k = (c : ℝ) * g k := by
  rw [← Int.cast_smul_eq_zsmul ℝ]
  rfl

/-- Helper building the `Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))`-indexed `ℤ`-basis of
`B.euclideanColLattice` from the columns of an invertible square matrix `B`. -/
private noncomputable def colBasisOfDetNeZero {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℤ B.euclideanColLattice :=
  have hli : LinearIndependent ℝ (fun j : Fin d ↦ WithLp.toLp 2 (B.col j)) :=
    (Matrix.linearIndependent_cols_of_det_ne_zero hB).map'
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  ((Module.Basis.span (hli.restrict_scalars' ℤ)).map
    (LinearEquiv.ofEq _ _ B.euclideanColLattice_def.symm)).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm)

private lemma coe_colBasisOfDetNeZero_apply {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    ((colBasisOfDetNeZero hB i : B.euclideanColLattice) : EuclideanSpace ℝ (Fin d)) =
      WithLp.toLp 2 (B.col (Fin.cast finrank_euclideanSpace_fin i)) := by
  simp [colBasisOfDetNeZero, Module.Basis.span_apply]

/-! ### Rank-5 Half-Integer Lattice `D₅*` Witness -/

/-- Generating `5 × 5` upper-triangular real matrix of the half-integer lattice `D₅*`, with columns
`e₀, e₁, e₂, e₃, (1/2, 1/2, 1/2, 1/2, 1/2)`. -/
noncomputable def halfIntFiveMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if j = 4 then (1 / 2 : ℝ) else if i = j then 1 else 0

/-- Definitional unfolding of `halfIntFiveMatrix`. -/
theorem halfIntFiveMatrix_def :
    halfIntFiveMatrix =
      Matrix.of fun i j ↦ if j = 4 then (1 / 2 : ℝ) else if i = j then 1 else 0 := (rfl)

/-- Entry evaluation of `halfIntFiveMatrix`. -/
@[simp, grind =]
theorem halfIntFiveMatrix_apply (i j : Fin 5) :
    halfIntFiveMatrix i j = if j = 4 then (1 / 2 : ℝ) else if i = j then 1 else 0 := (rfl)

/-- `halfIntFiveMatrix` has determinant `1 / 2`. -/
theorem halfIntFiveMatrix_det : halfIntFiveMatrix.det = 1 / 2 := by
  rw [Matrix.det_of_isUpperTriangular fun i j hji ↦ by
    change j < i at hji
    have hj4 : j ≠ 4 := by omega
    simp [hj4, hji.ne']]
  rw [Fin.prod_univ_five]
  norm_num

/-- The rank-5 half-integer lattice `D₅* ⊆ EuclideanSpace ℝ (Fin 5)` generated by
`e₀, e₁, e₂, e₃` and `(1/2, 1/2, 1/2, 1/2, 1/2)`. -/
noncomputable def halfIntFiveLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 5)) :=
  halfIntFiveMatrix.euclideanColLattice

/-- Definitional unfolding of `halfIntFiveLattice`. -/
theorem halfIntFiveLattice_def : halfIntFiveLattice = halfIntFiveMatrix.euclideanColLattice :=
  (rfl)

/-- Discrete topology on `halfIntFiveLattice`. -/
instance instDiscreteTopologyHalfIntFiveLattice : DiscreteTopology halfIntFiveLattice :=
  Matrix.discreteTopology_euclideanColLattice (by rw [halfIntFiveMatrix_det]; norm_num)

/-- Full-lattice instance on `halfIntFiveLattice`. -/
instance instIsZLatticeHalfIntFiveLattice : IsZLattice ℝ halfIntFiveLattice := by
  have hdet : halfIntFiveMatrix.det ≠ 0 := by rw [halfIntFiveMatrix_det]; norm_num
  have : DiscreteTopology halfIntFiveMatrix.euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hdet
  exact Matrix.isZLattice_euclideanColLattice hdet

/-- The canonical basis `(e₀, e₁, e₂, e₃, (1/2, 1/2, 1/2, 1/2, 1/2))` of `halfIntFiveLattice`. -/
noncomputable def halfIntFiveBasis :
    Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)))) ℤ halfIntFiveLattice :=
  colBasisOfDetNeZero (B := halfIntFiveMatrix) (by rw [halfIntFiveMatrix_det]; norm_num)

/-- Ambient vector evaluation of `halfIntFiveBasis`. -/
@[simp]
theorem coe_halfIntFiveBasis_apply
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)))) :
    (halfIntFiveBasis i : EuclideanSpace ℝ (Fin 5)) =
      WithLp.toLp 2 (halfIntFiveMatrix.col (Fin.cast finrank_euclideanSpace_fin i)) :=
  coe_colBasisOfDetNeZero_apply _ i

private lemma odd_int_half_sq_ge_quarter (m : ℤ) : (1 / 4 : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
  have hodd : (1 : ℤ) ≤ (2 * m + 1) ^ 2 := by
    have hne : 2 * m + 1 ≠ 0 := by omega
    nlinarith [Int.one_le_abs hne, sq_abs (2 * m + 1)]
  have hreal : (1 : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by exact_mod_cast hodd
  linarith [show ((m : ℝ) + 1 / 2) ^ 2 = (2 * (m : ℝ) + 1) ^ 2 / 4 by ring]

private lemma halfIntFiveMatrix_mulVec_apply (f : Fin 5 → ℝ) (k : Fin 5) :
    (halfIntFiveMatrix *ᵥ f) k = (if k = 4 then 0 else f k) + f 4 / 2 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  fin_cases k <;> simp [halfIntFiveMatrix] <;> ring

private lemma one_le_norm_sq_of_mem_halfIntFiveLattice {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ halfIntFiveLattice) (hy0 : y ≠ 0) : 1 ≤ ‖y‖ ^ 2 := by
  obtain ⟨z, rfl⟩ := (Matrix.mem_euclideanColLattice_iff halfIntFiveMatrix y).mp hy
  rw [norm_sq_euclidean_fin]
  by_cases heven : 2 ∣ z 4
  · obtain ⟨q, hq⟩ := heven
    have hint : ∀ k : Fin 5, ∃ m : ℤ,
        (WithLp.toLp 2 (halfIntFiveMatrix *ᵥ fun j ↦ (z j : ℝ))).ofLp k = m := fun k ↦ by
      refine ⟨(if k = 4 then 0 else z k) + q, ?_⟩
      rw [WithLp.ofLp_toLp, halfIntFiveMatrix_mulVec_apply, hq]
      split_ifs <;> push_cast <;> ring
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin 5,
        (WithLp.toLp 2 (halfIntFiveMatrix *ᵥ fun j ↦ (z j : ℝ))).ofLp k ≠ 0 := by
      by_contra! hall
      exact hy0 (by ext k; exact hall k)
    obtain ⟨m, hm⟩ := hint k₀
    have hm0 : m ≠ 0 := fun h ↦ hk₀ (by rw [hm, h, Int.cast_zero])
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith [Int.one_le_abs hm0, sq_abs m] : (1 : ℤ) ≤ m ^ 2)
    exact hm1.trans ((by rw [hm] : (m : ℝ) ^ 2 = _).trans_le
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀)))
  · obtain ⟨q, hq⟩ : ∃ q : ℤ, z 4 = 2 * q + 1 :=
      ⟨z 4 / 2, by have := Int.emod_two_eq_zero_or_one (z 4); omega⟩
    have hqtr : ∀ k : Fin 5,
        (1 / 4 : ℝ) ≤ ((WithLp.toLp 2 (halfIntFiveMatrix *ᵥ fun j ↦ (z j : ℝ))).ofLp k) ^ 2 :=
      fun k ↦ by
        rw [WithLp.ofLp_toLp, halfIntFiveMatrix_mulVec_apply, hq]
        have heq : (if k = 4 then (0 : ℝ) else (z k : ℝ)) + ((2 * q + 1 : ℤ) : ℝ) / 2 =
            (((if k = 4 then 0 else z k) + q : ℤ) : ℝ) + 1 / 2 := by
          split_ifs <;> push_cast <;> ring
        rw [heq]
        exact odd_int_half_sq_ge_quarter _
    calc (1 : ℝ) ≤ 5 * (1 / 4 : ℝ) := by norm_num
      _ = ∑ _k : Fin 5, (1 / 4 : ℝ) := by simp
      _ ≤ ∑ k : Fin 5, ((WithLp.toLp 2 (halfIntFiveMatrix *ᵥ fun j ↦ (z j : ℝ))).ofLp k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hqtr k

private def halfIntFiveXMat (i j : Fin 5) : ℤ :=
  if i = 4 then (if j = 4 then 2 else -1) else (if i = j then 1 else 0)

private lemma halfIntFiveXMat_sum_col (i5 : Fin 5) :
    EuclideanSpace.basisFun (Fin 5) ℝ i5 =
      ∑ k : Fin 5, halfIntFiveXMat i5 k • WithLp.toLp 2 (halfIntFiveMatrix.col k) := by
  ext r
  rw [EuclideanSpace.basisFun_apply, ofLp_finset_sum, Fin.sum_univ_five]
  simp_rw [ofLp_zsmul_toLp, Matrix.col_apply]
  fin_cases i5 <;> fin_cases r <;>
    simp [halfIntFiveXMat, halfIntFiveMatrix]

private lemma halfIntFiveXMat_diag_ne_zero (i5 : Fin 5) : halfIntFiveXMat i5 i5 ≠ 0 := by
  fin_cases i5 <;> decide

private lemma halfIntFiveXMat_eq_zero_of_lt {i5 j5 : Fin 5} (h : i5 < j5) :
    halfIntFiveXMat i5 j5 = 0 := by
  fin_cases i5 <;> fin_cases j5 <;> simp_all [halfIntFiveXMat]

private lemma single_mem_halfIntFiveLattice (k : Fin 5) :
    EuclideanSpace.basisFun (Fin 5) ℝ k ∈ halfIntFiveLattice := by
  rw [halfIntFiveXMat_sum_col k]
  refine halfIntFiveLattice.sum_mem fun j _ ↦ halfIntFiveLattice.smul_mem _ ?_
  rw [halfIntFiveLattice, Matrix.mem_euclideanColLattice_iff]
  refine ⟨Pi.single j 1, ?_⟩
  ext r
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']

private lemma norm_sq_halfIntFiveCol_of_lt_four {i5 : Fin 5} (hi4 : i5.1 < 4) :
    ‖WithLp.toLp 2 (halfIntFiveMatrix.col i5)‖ = 1 := by
  have hi5_4 : i5 ≠ 4 := by omega
  have hsq : ‖WithLp.toLp 2 (halfIntFiveMatrix.col i5)‖ ^ 2 = 1 := by
    rw [norm_sq_euclidean_fin]; simp [Matrix.col_apply, hi5_4]
  nlinarith [norm_nonneg (WithLp.toLp 2 (halfIntFiveMatrix.col i5))]

private lemma norm_sq_halfIntFiveCol_four :
    ‖WithLp.toLp 2 (halfIntFiveMatrix.col 4)‖ ^ 2 = 5 / 4 := by
  rw [norm_sq_euclidean_fin, Fin.sum_univ_five]; norm_num [Matrix.col_apply, halfIntFiveMatrix]

/-- Every Euclidean successive minimum of `halfIntFiveLattice` (`D₅*`) equals `1`. -/
theorem euclideanSuccessiveMin_halfIntFiveLattice
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)))) :
    euclideanSuccessiveMin halfIntFiveLattice i = 1 := by
  have h5 : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) := by simp
  refine le_antisymm ?_ ?_
  · rw [euclideanSuccessiveMin_le_iff halfIntFiveLattice zero_le_one]
    let stdB := EuclideanSpace.basisFun (Fin 5) ℝ
    let v : Fin (i.1 + 1) → EuclideanSpace ℝ (Fin 5) := fun j ↦
      stdB (Fin.cast finrank_euclideanSpace_fin (Fin.castLE i.isLt j))
    have hv_li : LinearIndependent ℝ v :=
      stdB.toBasis.linearIndependent.comp _
        ((Fin.cast_injective finrank_euclideanSpace_fin).comp (Fin.castLE_injective i.isLt))
    exact ⟨v, hv_li, fun j ↦ ⟨single_mem_halfIntFiveLattice _, (stdB.norm_eq_one _).le⟩⟩
  · obtain ⟨a, ha_li, haL⟩ := exists_linearIndependent_norm_eq_euclideanSuccessiveMin
      halfIntFiveLattice
    have ha0_sq : 1 ≤ ‖a ⟨0, h5⟩‖ ^ 2 :=
      one_le_norm_sq_of_mem_halfIntFiveLattice (haL ⟨0, h5⟩).1 (ha_li.ne_zero _)
    have ha0 : 1 ≤ ‖a ⟨0, h5⟩‖ := by nlinarith [norm_nonneg (a ⟨0, h5⟩)]
    rw [(haL ⟨0, h5⟩).2] at ha0
    exact ha0.trans (monotone_euclideanSuccessiveMin halfIntFiveLattice (Nat.zero_le i.1))

/-- `halfIntFiveBasis` is a strongly reduced basis of `halfIntFiveLattice` (`D₅*`). -/
theorem isStronglyReduced_halfIntFiveBasis :
    IsStronglyReduced halfIntFiveLattice halfIntFiveBasis := by
  let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 5 := finrank_euclideanSpace_fin
  let stdB := EuclideanSpace.basisFun (Fin 5) ℝ
  let v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5))) → EuclideanSpace ℝ (Fin 5) :=
    fun i ↦ stdB (Fin.cast hdim i)
  let x : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5))) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5))) → ℤ :=
    fun i j ↦ halfIntFiveXMat (Fin.cast hdim i) (Fin.cast hdim j)
  rw [isStronglyReduced_iff]
  refine ⟨⟨v, x,
      stdB.toBasis.linearIndependent.comp _ (Fin.cast_injective hdim), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hsum5 : ∑ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5))),
        x i j • (halfIntFiveBasis j : EuclideanSpace ℝ (Fin 5)) =
        ∑ k : Fin 5, halfIntFiveXMat (Fin.cast hdim i) k •
          WithLp.toLp 2 (halfIntFiveMatrix.col k) := by
      simp only [coe_halfIntFiveBasis_apply]
      exact Equiv.sum_comp (finCongr hdim) fun k ↦
        halfIntFiveXMat (Fin.cast hdim i) k • WithLp.toLp 2 (halfIntFiveMatrix.col k)
    rw [hsum5]
    exact halfIntFiveXMat_sum_col (Fin.cast hdim i)
  · intro i
    rw [euclideanSuccessiveMin_halfIntFiveLattice]
    exact stdB.norm_eq_one (Fin.cast hdim i)
  · exact fun i ↦ halfIntFiveXMat_diag_ne_zero (Fin.cast hdim i)
  · exact fun i j hij ↦ halfIntFiveXMat_eq_zero_of_lt hij
  · intro i z
    let i5 : Fin 5 := Fin.cast hdim i
    set w := (halfIntFiveBasis i : EuclideanSpace ℝ (Fin 5)) +
      ∑ j ∈ Finset.Iio i, z j • (halfIntFiveBasis j : EuclideanSpace ℝ (Fin 5))
    have hw_mem : w ∈ halfIntFiveLattice :=
      halfIntFiveLattice.add_mem (halfIntFiveBasis i).2
        (halfIntFiveLattice.sum_mem fun j _ ↦ halfIntFiveLattice.smul_mem (z j)
          (halfIntFiveBasis j).2)
    have hw_coord : ∀ k : Fin 5, w.ofLp k =
        halfIntFiveMatrix k i5 +
          ∑ j ∈ Finset.Iio i, (z j : ℝ) * halfIntFiveMatrix k (Fin.cast hdim j) := fun k ↦ by
      have h1 : w.ofLp k = (halfIntFiveBasis i : EuclideanSpace ℝ (Fin 5)).ofLp k +
          (∑ j ∈ Finset.Iio i, z j • (halfIntFiveBasis j : EuclideanSpace ℝ (Fin 5))).ofLp k :=
        rfl
      rw [h1, coe_halfIntFiveBasis_apply, WithLp.ofLp_toLp, Matrix.col_apply, ofLp_finset_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [coe_halfIntFiveBasis_apply, ofLp_zsmul_toLp, Matrix.col_apply]
    by_cases hi4 : i5.1 < 4
    · have hnorm_bi : ‖(halfIntFiveBasis i : EuclideanSpace ℝ (Fin 5))‖ = 1 := by
        rw [coe_halfIntFiveBasis_apply]
        exact norm_sq_halfIntFiveCol_of_lt_four hi4
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hval := (hw_coord i5).symm.trans
          (congrArg (fun u : EuclideanSpace ℝ (Fin 5) ↦ u.ofLp i5) hw0)
        have hzero : (0 : EuclideanSpace ℝ (Fin 5)).ofLp i5 = 0 := rfl
        have hsum0 : ∑ j ∈ Finset.Iio i,
            (z j : ℝ) * halfIntFiveMatrix i5 (Fin.cast hdim j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj' : j < i := Finset.mem_Iio.mp hj
            have hj_lt : (Fin.cast hdim j).1 < i5.1 := hj'
            have hj4 : Fin.cast hdim j ≠ 4 := by omega
            have hne : i5 ≠ Fin.cast hdim j := Fin.ne_of_val_ne (by omega)
            simp [halfIntFiveMatrix, hj4, hne]
        have hi5_4 : i5 ≠ 4 := by omega
        have hbi_1 : halfIntFiveMatrix i5 i5 = 1 := by simp [halfIntFiveMatrix, hi5_4]
        rw [hzero, hbi_1, hsum0] at hval
        linarith
      have hw1 : 1 ≤ ‖w‖ ^ 2 := one_le_norm_sq_of_mem_halfIntFiveLattice hw_mem hw_ne
      rw [hnorm_bi]
      nlinarith [norm_nonneg w]
    · have hi5_eq : i5 = 4 := Fin.ext (by omega)
      have hbi_sq : ‖(halfIntFiveBasis i : EuclideanSpace ℝ (Fin 5))‖ ^ 2 = 5 / 4 := by
        rw [coe_halfIntFiveBasis_apply]
        change ‖WithLp.toLp 2 (halfIntFiveMatrix.col i5)‖ ^ 2 = 5 / 4
        rw [hi5_eq]
        exact norm_sq_halfIntFiveCol_four
      have hw_sq : 5 / 4 ≤ ‖w‖ ^ 2 := by
        rw [norm_sq_euclidean_fin]
        have hcoord_qtr : ∀ k : Fin 5, (1 / 4 : ℝ) ≤ (w.ofLp k) ^ 2 := fun k ↦ by
          rw [hw_coord k]
          have hbi_k : halfIntFiveMatrix k i5 = 1 / 2 := by
            rw [hi5_eq]; simp [halfIntFiveMatrix]
          let m : ℤ := ∑ j ∈ Finset.Iio i, z j * (if k = Fin.cast hdim j then 1 else 0)
          have hm : ∑ j ∈ Finset.Iio i, (z j : ℝ) * halfIntFiveMatrix k (Fin.cast hdim j) =
              (m : ℝ) := by
            dsimp only [m]
            push_cast
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj' : j < i := Finset.mem_Iio.mp hj
            have hj_lt : (Fin.cast hdim j).1 < i5.1 := hj'
            have hj4 : Fin.cast hdim j ≠ 4 := by omega
            simp [halfIntFiveMatrix, hj4]
          rw [hbi_k, hm, add_comm]
          exact odd_int_half_sq_ge_quarter m
        calc (5 / 4 : ℝ) = ∑ _k : Fin 5, (1 / 4 : ℝ) := by simp; norm_num
          _ ≤ ∑ k : Fin 5, (w.ofLp k) ^ 2 := Finset.sum_le_sum fun k _ ↦ hcoord_qtr k
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hbi_sq.le.trans hw_sq)

/-- Sharpness of both the four-vector exactness threshold (`(i : ℕ) < 4`) and the `5 / 4`
successive-minima length bound at the fifth basis vector (`i = 4` in `0`-indexed coordinates):
`‖halfIntFiveBasis 4‖² = 5 / 4 > 1 = λ₄(D₅*)²`. -/
theorem norm_sq_last_halfIntFiveBasis :
    ‖(halfIntFiveBasis ⟨4, by simp⟩ : EuclideanSpace ℝ (Fin 5))‖ ^ 2 = 5 / 4 ∧
      euclideanSuccessiveMin halfIntFiveLattice ⟨4, by simp⟩ <
        ‖(halfIntFiveBasis ⟨4, by simp⟩ : EuclideanSpace ℝ (Fin 5))‖ := by
  have hsq : ‖(halfIntFiveBasis ⟨4, by simp⟩ : EuclideanSpace ℝ (Fin 5))‖ ^ 2 = 5 / 4 := by
    rw [coe_halfIntFiveBasis_apply]
    exact norm_sq_halfIntFiveCol_four
  refine ⟨hsq, ?_⟩
  rw [euclideanSuccessiveMin_halfIntFiveLattice]
  nlinarith [norm_nonneg (halfIntFiveBasis ⟨4, by simp⟩ : EuclideanSpace ℝ (Fin 5))]

/-! ### Errata Counterexamples -/

/-- Planar upper-triangular matrix `[[2, 1], [0, 2]]` generating a strongly reduced lattice basis
with nonzero off-diagonal Gram–Schmidt projection `μ₁₀ = 1 / 2`. -/
noncomputable def errataShearedTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `errataShearedTwoMatrix`. -/
theorem errataShearedTwoMatrix_def :
    errataShearedTwoMatrix =
      Matrix.of fun i j ↦ if i = j then 2 else if i = 0 ∧ j = 1 then 1 else 0 := (rfl)

/-- Entry evaluation of `errataShearedTwoMatrix`. -/
@[simp, grind =]
theorem errataShearedTwoMatrix_apply (i j : Fin 2) :
    errataShearedTwoMatrix i j = if i = j then 2 else if i = 0 ∧ j = 1 then 1 else 0 := (rfl)

/-- `errataShearedTwoMatrix` has determinant `4`. -/
theorem errataShearedTwoMatrix_det : errataShearedTwoMatrix.det = 4 := by
  rw [Matrix.det_fin_two]
  norm_num

/-- Planar lattice generated by `(2, 0)` and `(1, 2)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def errataShearedTwoLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  errataShearedTwoMatrix.euclideanColLattice

/-- Definitional unfolding of `errataShearedTwoLattice`. -/
theorem errataShearedTwoLattice_def :
    errataShearedTwoLattice = errataShearedTwoMatrix.euclideanColLattice := (rfl)

/-- Discrete topology on `errataShearedTwoLattice`. -/
instance instDiscreteTopologyErrataShearedTwoLattice :
    DiscreteTopology errataShearedTwoLattice :=
  Matrix.discreteTopology_euclideanColLattice (by rw [errataShearedTwoMatrix_det]; norm_num)

/-- Full-lattice instance on `errataShearedTwoLattice`. -/
instance instIsZLatticeErrataShearedTwoLattice : IsZLattice ℝ errataShearedTwoLattice := by
  have hdet : errataShearedTwoMatrix.det ≠ 0 := by rw [errataShearedTwoMatrix_det]; norm_num
  have : DiscreteTopology errataShearedTwoMatrix.euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hdet
  exact Matrix.isZLattice_euclideanColLattice hdet

/-- Strongly reduced basis `b₀ = (2, 0)`, `b₁ = (1, 2)` of `errataShearedTwoLattice`. -/
noncomputable def errataShearedTwoBasis :
    Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℤ errataShearedTwoLattice :=
  colBasisOfDetNeZero (B := errataShearedTwoMatrix) (by rw [errataShearedTwoMatrix_det]; norm_num)

/-- Ambient vector evaluation of `errataShearedTwoBasis`. -/
@[simp]
theorem coe_errataShearedTwoBasis_apply
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
    (errataShearedTwoBasis i : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 (errataShearedTwoMatrix.col (Fin.cast finrank_euclideanSpace_fin i)) :=
  coe_colBasisOfDetNeZero_apply _ i

private lemma norm_sq_mem_errataShearedTwoLattice {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ errataShearedTwoLattice) (hy0 : y ≠ 0) :
    4 ≤ ‖y‖ ^ 2 ∧ (y.ofLp 1 ≠ 0 → 5 ≤ ‖y‖ ^ 2) := by
  obtain ⟨z, rfl⟩ := (Matrix.mem_euclideanColLattice_iff errataShearedTwoMatrix y).mp hy
  rw [norm_sq_euclidean_fin, Fin.sum_univ_two]
  have hc0 : (WithLp.toLp 2 (errataShearedTwoMatrix *ᵥ fun j ↦ (z j : ℝ))).ofLp 0 =
      2 * (z 0 : ℝ) + (z 1 : ℝ) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, errataShearedTwoMatrix]
  have hc1 : (WithLp.toLp 2 (errataShearedTwoMatrix *ᵥ fun j ↦ (z j : ℝ))).ofLp 1 =
      2 * (z 1 : ℝ) := by
    simp [Matrix.mulVec, dotProduct, errataShearedTwoMatrix]
  rw [hc0, hc1]
  have h5_of_z1 : z 1 ≠ 0 → 5 ≤ (2 * (z 0 : ℝ) + (z 1 : ℝ)) ^ 2 + (2 * (z 1 : ℝ)) ^ 2 := by
    intro hz1
    by_cases h1 : |z 1| < 2
    · obtain ⟨hlo, hhi⟩ := abs_lt.mp h1
      have hcases : z 1 = 1 ∨ z 1 = -1 := by omega
      have hsq1 : (z 1 : ℝ) ^ 2 = 1 := by rcases hcases with h | h <;> simp [h]
      have hodd : 2 * z 0 + z 1 ≠ 0 := by omega
      have hodd_sq : (1 : ℝ) ≤ (2 * (z 0 : ℝ) + (z 1 : ℝ)) ^ 2 := by
        exact_mod_cast (by nlinarith [Int.one_le_abs hodd, sq_abs (2 * z 0 + z 1)] :
          (1 : ℤ) ≤ (2 * z 0 + z 1) ^ 2)
      nlinarith
    · have h2 : 2 ≤ |z 1| := not_lt.mp h1
      have hsq4 : (4 : ℝ) ≤ (z 1 : ℝ) ^ 2 := by
        have hr2 : (2 : ℝ) ≤ |(z 1 : ℝ)| := by exact_mod_cast h2
        rw [← sq_abs]; nlinarith
      nlinarith [sq_nonneg (2 * (z 0 : ℝ) + (z 1 : ℝ))]
  refine ⟨?_, fun hy1 ↦ h5_of_z1 fun hz1 ↦ hy1 (by rw [hz1, Int.cast_zero, mul_zero])⟩
  by_cases hz1 : z 1 = 0
  · have hz0 : z 0 ≠ 0 := fun h0 ↦ hy0 <| by
      have hz_zero : (fun j : Fin 2 ↦ (z j : ℝ)) = 0 := by
        ext k; fin_cases k <;> simp [h0, hz1]
      rw [hz_zero, Matrix.mulVec_zero, WithLp.toLp_zero]
    have hz0_sq : (1 : ℝ) ≤ (z 0 : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith [Int.one_le_abs hz0, sq_abs (z 0)] : (1 : ℤ) ≤ z 0 ^ 2)
    rw [hz1, Int.cast_zero]
    nlinarith
  · linarith [h5_of_z1 hz1]

/-- Counterexample to the transposed-subscript Gram–Schmidt squared-norm formula:
`errataShearedTwoBasis` (`b₀ = (2, 0)`, `b₁ = (1, 2)`) is strongly reduced, yet at `x = ![0, 1]`
the transposed Gram–Schmidt sum `∑ᵢ (xᵢ + ∑_{j > i} xⱼ μᵢⱼ)² ‖bᵢ*‖²` evaluates to `4`, whereas
`‖∑ᵢ xᵢ • bᵢ‖² = 5`. -/
theorem errata_transposed_gsoMu_counterexample :
    IsStronglyReduced errataShearedTwoLattice errataShearedTwoBasis ∧
    let bE : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ (errataShearedTwoBasis (Fin.cast finrank_euclideanSpace_fin.symm j) : _)
    let x : Fin 2 → ℤ := ![0, 1]
    ‖∑ i : Fin 2, x i • bE i‖ ^ 2 ≠
      ∑ i : Fin 2,
        ((x i : ℝ) + ∑ j ∈ Finset.Ioi i, (x j : ℝ) * gsoMu bE i j) ^ 2 * ‖gsoVec bE i‖ ^ 2 := by
  let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let i0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := Fin.cast hdim.symm 0
  let i1 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := Fin.cast hdim.symm 1
  have hfin2 : ∀ r : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))), r = i0 ∨ r = i1 :=
    fun r ↦ by
      have hr2 : r.1 < 2 := r.2.trans_eq hdim
      simp only [Fin.ext_iff, i0, i1, Fin.val_cast, Fin.val_zero, Fin.val_one]
      omega
  have hb0_sq : ‖(errataShearedTwoBasis i0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
    rw [coe_errataShearedTwoBasis_apply, norm_sq_euclidean_fin, Fin.sum_univ_two]
    simp [i0, errataShearedTwoMatrix]; norm_num
  have hb1_sq : ‖(errataShearedTwoBasis i1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5 := by
    rw [coe_errataShearedTwoBasis_apply, norm_sq_euclidean_fin, Fin.sum_univ_two]
    simp [i1, errataShearedTwoMatrix]; norm_num
  have hb0_norm : ‖(errataShearedTwoBasis i0 : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
    nlinarith [norm_nonneg (errataShearedTwoBasis i0 : EuclideanSpace ℝ (Fin 2))]
  have hb1_norm : ‖(errataShearedTwoBasis i1 : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 5 := by
    rw [← hb1_sq, Real.sqrt_sq (norm_nonneg _)]
  have hB_li : LinearIndependent ℝ
      (fun i ↦ (errataShearedTwoBasis i : EuclideanSpace ℝ (Fin 2))) := by
    let hB := errataShearedTwoBasis.ofZLatticeBasis ℝ errataShearedTwoLattice
    have hfn : (fun i ↦ (errataShearedTwoBasis i : EuclideanSpace ℝ (Fin 2))) = ⇑hB :=
      funext fun i ↦
        (errataShearedTwoBasis.ofZLatticeBasis_apply ℝ errataShearedTwoLattice i).symm
    exact hfn ▸ hB.linearIndependent
  have hlam0 : euclideanSuccessiveMin errataShearedTwoLattice i0 = 2 := by
    refine le_antisymm ?_ ?_
    · have hpos2 : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
      have hle := euclideanSuccessiveMin_zero_le_norm errataShearedTwoLattice hpos2
        (errataShearedTwoBasis i0).2 (hB_li.ne_zero i0)
      have hi0_eq : (⟨0, hpos2⟩ : Fin _) = i0 := Fin.ext rfl
      rwa [hi0_eq, hb0_norm] at hle
    · obtain ⟨a, ha_li, haL⟩ := exists_linearIndependent_norm_eq_euclideanSuccessiveMin
        errataShearedTwoLattice
      have h4 := (norm_sq_mem_errataShearedTwoLattice (haL i0).1 (ha_li.ne_zero i0)).1
      have h2 : 2 ≤ ‖a i0‖ := by nlinarith [norm_nonneg (a i0)]
      rwa [(haL i0).2] at h2
  have hlam1 : euclideanSuccessiveMin errataShearedTwoLattice i1 = Real.sqrt 5 := by
    refine le_antisymm ?_ ?_
    · rw [euclideanSuccessiveMin_le_iff errataShearedTwoLattice (Real.sqrt_nonneg 5)]
      refine ⟨fun j ↦ (errataShearedTwoBasis (Fin.castLE i1.isLt j) : _),
        hB_li.comp _ (Fin.castLE_injective i1.isLt), fun j ↦ ⟨(errataShearedTwoBasis _).2, ?_⟩⟩
      dsimp only
      rcases hfin2 (Fin.castLE i1.isLt j) with hj0 | hj1
      · rw [hj0, hb0_norm]; exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      · rw [hj1, hb1_norm]
    · obtain ⟨a, ha_li, haL⟩ := exists_linearIndependent_norm_eq_euclideanSuccessiveMin
        errataShearedTwoLattice
      have hnot_both0 : ¬ ((a i0).ofLp 1 = 0 ∧ (a i1).ofLp 1 = 0) := by
        rintro ⟨hc0, hc1⟩
        have hrel : (a i1).ofLp 0 • a i0 + (-(a i0).ofLp 0) • a i1 = 0 := by
          ext k; fin_cases k
          · simp; ring
          · simp [hc0, hc1]
        have hlin := Fintype.linearIndependent_iff.mp ha_li
          (fun r ↦ if r = i0 then (a i1).ofLp 0 else -(a i0).ofLp 0)
        have hi01 : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
        have hsum_eq : ∑ r, (if r = i0 then (a i1).ofLp 0 else -(a i0).ofLp 0) • a r =
            (a i1).ofLp 0 • a i0 + (-(a i0).ofLp 0) • a i1 := by
          rw [← Equiv.sum_comp (finCongr hdim).symm, Fin.sum_univ_two]; simp [i0, i1, hi01.symm]
        have ha1_0 : (a i1).ofLp 0 = 0 := by simpa [i0] using hlin (hsum_eq.trans hrel) i0
        exact ha_li.ne_zero i1 (by ext k; fin_cases k <;> [exact ha1_0; exact hc1])
      rcases not_and_or.mp hnot_both0 with h0_ne | h1_ne
      · have h5 := (norm_sq_mem_errataShearedTwoLattice (haL i0).1 (ha_li.ne_zero i0)).2 h0_ne
        have hsqrt : Real.sqrt 5 ≤ ‖a i0‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h5⟩
        rw [(haL i0).2] at hsqrt
        exact hsqrt.trans (monotone_euclideanSuccessiveMin errataShearedTwoLattice
          (show i0 ≤ i1 by simp [Fin.le_def, i0, i1]))
      · have h5 := (norm_sq_mem_errataShearedTwoLattice (haL i1).1 (ha_li.ne_zero i1)).2 h1_ne
        have hsqrt : Real.sqrt 5 ≤ ‖a i1‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h5⟩
        rwa [(haL i1).2] at hsqrt
  have hSR : IsStronglyReduced errataShearedTwoLattice errataShearedTwoBasis := by
    rw [isStronglyReduced_iff]
    refine ⟨⟨fun i ↦ (errataShearedTwoBasis i : _), fun i j ↦ if i = j then 1 else 0, hB_li,
        fun _ ↦ by simp, fun i ↦ ?_, fun _ ↦ by simp, fun i j hij ↦ ite_eq_right hij.ne⟩, ?_⟩
    · rcases hfin2 i with rfl | rfl <;> [rw [hb0_norm, hlam0]; rw [hb1_norm, hlam1]]
    · intro i z
      rcases hfin2 i with rfl | rfl
      · have hempty : Finset.Iio i0 = ∅ := by ext j; simp [Fin.lt_def, i0]
        simp [hempty]
      · set w := (errataShearedTwoBasis i1 : EuclideanSpace ℝ (Fin 2)) +
          ∑ j ∈ Finset.Iio i1, z j • (errataShearedTwoBasis j : EuclideanSpace ℝ (Fin 2))
        have hw_mem : w ∈ errataShearedTwoLattice :=
          errataShearedTwoLattice.add_mem (errataShearedTwoBasis i1).2
            (errataShearedTwoLattice.sum_mem fun j _ ↦
              errataShearedTwoLattice.smul_mem (z j) (errataShearedTwoBasis j).2)
        have hw1_ne : w.ofLp 1 ≠ 0 := by
          have hIio : Finset.Iio i1 = {i0} := by
            ext j; simp only [Finset.mem_Iio, Finset.mem_singleton]
            rcases hfin2 j with rfl | rfl <;> simp [Fin.lt_def, Fin.ext_iff, i0, i1]
          have hw_eq : w.ofLp 1 =
              (errataShearedTwoBasis i1 : EuclideanSpace ℝ (Fin 2)).ofLp 1 +
                (z i0 • (errataShearedTwoBasis i0 : EuclideanSpace ℝ (Fin 2))).ofLp 1 := by
            simp [w, hIio]
          rw [hw_eq, coe_errataShearedTwoBasis_apply, coe_errataShearedTwoBasis_apply,
            ofLp_zsmul_toLp]
          simp [i0, i1, errataShearedTwoMatrix]
        have h5 := (norm_sq_mem_errataShearedTwoLattice hw_mem
          (fun h ↦ hw1_ne (by simp [h]))).2 hw1_ne
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hb1_sq.le.trans h5)
  refine ⟨hSR, ?_⟩
  intro bE x
  have hlhs : ‖∑ i : Fin 2, x i • bE i‖ ^ 2 = 5 := by
    rw [Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, one_smul, zero_add, bE]
    exact hb1_sq
  have hg0 : gsoVec bE 0 = bE 0 := gsoVec_zero (d := 2) (by decide)
  have hmu10 : gsoMu bE 1 0 = 1 / 2 := by
    rw [gsoMu_def, hg0]
    have hin : inner ℝ (bE 1) (bE 0) = 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [bE]
    have hns : ‖bE 0‖ ^ 2 = 4 := hb0_sq
    rw [hin, hns]; norm_num
  have hg1_sq : ‖gsoVec bE 1‖ ^ 2 = 4 := by
    have hpyth := norm_sq_eq_gsoVec_norm_sq_add_sum bE 1
    have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
    rw [hIio1, Finset.sum_singleton, hg0, hmu10] at hpyth
    have hb1 : ‖bE 1‖ ^ 2 = 5 := hb1_sq
    have hb0 : ‖bE 0‖ ^ 2 = 4 := hb0_sq
    linarith
  have hrhs : (∑ i : Fin 2,
      ((x i : ℝ) + ∑ j ∈ Finset.Ioi i, (x j : ℝ) * gsoMu bE i j) ^ 2 * ‖gsoVec bE i‖ ^ 2) = 4 := by
    rw [Fin.sum_univ_two]
    have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [hIoi0, hIoi1, Finset.sum_singleton, Finset.sum_empty,
      gsoMu_eq_zero_of_lt bE (show (0 : Fin 2) < 1 by decide), hg1_sq]
    simp [x]
  rw [hlhs, hrhs]; norm_num

/-- Counterexample to universally quantifying over all successive-minima tuples in the
upper-triangularity condition of strong reduction: on `ℤ² ⊆ EuclideanSpace ℝ (Fin 2)`, no
`ℤ`-basis `b` makes *every* linearly independent successive-minima tuple upper-triangular with
nonzero diagonal. -/
theorem not_forall_minima_triangular_int_lattice_two :
    let L := (1 : Matrix (Fin 2) (Fin 2) ℝ).euclideanColLattice
    ¬ ∃ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℤ L,
      ∀ (v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2))
        (x : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) →
          Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℤ),
        LinearIndependent ℝ v →
        (∀ i, v i = ∑ j, x i j • (b j : EuclideanSpace ℝ (Fin 2))) →
        (∀ i, ‖v i‖ = euclideanSuccessiveMin L i) →
        (∀ i, x i i ≠ 0) ∧ (∀ i j, i < j → x i j = 0) := by
  intro L
  have h1det : (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by simp
  have : DiscreteTopology L := Matrix.discreteTopology_euclideanColLattice h1det
  have : IsZLattice ℝ L := Matrix.isZLattice_euclideanColLattice h1det
  let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let i0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := Fin.cast hdim.symm 0
  let i1 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := Fin.cast hdim.symm 1
  have hi01 : i0 < i1 := by simp [Fin.lt_def, i0, i1]
  let stdB := EuclideanSpace.basisFun (Fin 2) ℝ
  have hstd_mem : ∀ k : Fin 2, stdB k ∈ L := fun k ↦ by
    rw [Matrix.mem_euclideanColLattice_iff]
    refine ⟨Pi.single k 1, ?_⟩
    ext r
    simp [stdB, EuclideanSpace.basisFun_apply, Matrix.one_mulVec, Pi.single_apply,
      PiLp.single_apply]
  have hlam : ∀ i, euclideanSuccessiveMin L i = 1 := fun i ↦ by
    refine le_antisymm ?_ ?_
    · rw [euclideanSuccessiveMin_le_iff L zero_le_one]
      let u : Fin (i.1 + 1) → EuclideanSpace ℝ (Fin 2) := fun j ↦
        stdB (Fin.cast hdim (Fin.castLE i.isLt j))
      exact ⟨u, stdB.toBasis.linearIndependent.comp _
        ((Fin.cast_injective hdim).comp (Fin.castLE_injective i.isLt)),
        fun j ↦ ⟨hstd_mem _, (stdB.norm_eq_one _).le⟩⟩
    · have h0_eq : euclideanSuccessiveMin L i0 = 1 := by
        rw [euclideanSuccessiveMin_euclideanSpace_eq]
        exact Matrix.successiveMin_zero_euclideanColLattice_one two_pos
      rw [← h0_eq]
      exact monotone_euclideanSuccessiveMin L (Nat.zero_le i.1)
  rintro ⟨b, hforall⟩
  let v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ stdB (Fin.cast hdim i)
  have hvL : ∀ i, v i ∈ L := fun i ↦ hstd_mem (Fin.cast hdim i)
  let x : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℤ :=
    fun i j ↦ b.repr ⟨v i, hvL i⟩ j
  have hv_li : LinearIndependent ℝ v :=
    stdB.toBasis.linearIndependent.comp _ (Fin.cast_injective hdim)
  have hv_eq : ∀ i, v i = ∑ j, x i j • (b j : EuclideanSpace ℝ (Fin 2)) := fun i ↦ by
    have hsum := congrArg Subtype.val (b.sum_repr ⟨v i, hvL i⟩)
    rw [Submodule.coe_sum] at hsum
    simpa only [SetLike.val_smul] using hsum.symm
  have hv_norm : ∀ i, ‖v i‖ = euclideanSuccessiveMin L i := fun i ↦ by
    rw [hlam i]
    exact stdB.norm_eq_one (Fin.cast hdim i)
  have h1 := (hforall v x hv_li hv_eq hv_norm).1 i1
  let σ := Equiv.swap i0 i1
  have hv_norm_σ : ∀ i, ‖(v ∘ σ) i‖ = euclideanSuccessiveMin L i := fun i ↦ by
    dsimp only [Function.comp, v]
    rw [hlam i, stdB.norm_eq_one]
  have h2 := (hforall (v ∘ σ) (fun i j ↦ x (σ i) j) (hv_li.comp _ σ.injective)
    (fun i ↦ hv_eq (σ i)) hv_norm_σ).2 i0 i1 hi01
  simp only [σ, Equiv.swap_apply_left] at h2
  exact h1 h2


end SharpnessAndErrata

end Papers.arxiv_2304_12135
