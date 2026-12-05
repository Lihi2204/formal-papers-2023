module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Patra, Jyoti Rani, Sanjay Kumar
   Mahto, "Spectral properties of the Rhaly operator on weighted null sequence spaces and
   associated operator ideals", arXiv:2305.04624, https://arxiv.org/abs/2305.04624. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.WeightedC0
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Boundedness, Compactness, and Dual Action of the Rhaly Operator on $c_0(w)$

This module formalizes the Rhaly terraced matrix `rhalyMatrix a` and its continuous linear
operator `rhalyOp` between weighted null sequence spaces `SequenceSpace.WeightedC0 r hr ℂ`
and `SequenceSpace.WeightedC0 s hs ℂ` from `arXiv:2305.04624` (`arXiv:2305.04624v1`) under
standard Lean axioms.

## Main declarations

* **Rhaly matrix and operator API**: `rhalyMatrix`, `rhalyMatrix_def`, `rhalyMatrix_apply_le`,
  `rhalyMatrix_apply_gt`, `rhalyMatrix_ofReal`, `rhalyOp`, `rhalyOp_apply`, `rhalyOp_single`.
* **Column-weight counterexamples**: `icmc_literal_not_necessary`, `icmc_literal_not_sufficient`.
* **Boundedness and exact operator norm**: `rhaly_memMatrixClass_iff`,
  `rhaly_memMatrixClass_iff_bddAbove`, `norm_rhalyOp`.
* **Compactness characterization**: `isCompactOperator_rhalyOp_iff`, `rhaly_compact_iff`.
* **Unweighted specialization, necessary conditions, antitone weights, and example**:
  `rhaly_memMatrixClass_unweighted_iff`, `memLInftySeq_of_rhaly_bounded`,
  `memC0Seq_of_rhaly_compact`, `norm_apply_le_norm_rhalyOp`, `rhaly_bounded_of_antitone`,
  `rhaly_compact_of_antitone`, `norm_rhalyOp_antitone_bounds`, `rhaly_compact_example`.
* **Dual and Banach-transpose coordinate formulas**: `summable_rhaly_dual_tail`,
  `precomp_rhalyOp_apply_single`, `precomp_rhalyOp_recurrence`,
  `rhalyTransposeAction_eq_of_summable`, `rhalyTransposeAction_eq_of_recurrence`.

## Source correspondence

* `Manuscript.tex:139-146`: `SequenceSpace.memMatrixClass_c0_c0_iff` and
  `SequenceSpace.norm_matrixTransformCLM_c0` in `PaperLib`.
* `Manuscript.tex:148-155`:
  `SequenceSpace.memMatrixClass_weightedC0_weightedC0_iff` and
  `SequenceSpace.norm_matrixTransformCLM_weightedC0` in `PaperLib`, with counterexamples
  `icmc_literal_not_necessary` and `icmc_literal_not_sufficient`.
* `Manuscript.tex:178-182`: `rhaly_memMatrixClass_iff`,
  `rhaly_memMatrixClass_iff_bddAbove`, `norm_rhalyOp`.
* `Manuscript.tex:205-208`: `isCompactOperator_rhalyOp_iff`,
  `rhaly_compact_iff`.
* `Manuscript.tex:246-254` (Remark (a), (b)): `rhaly_memMatrixClass_unweighted_iff`,
  `memLInftySeq_of_rhaly_bounded`, `memC0Seq_of_rhaly_compact`.
* `Manuscript.tex:319-321`: `rhaly_bounded_of_antitone`,
  `rhaly_compact_of_antitone`, `norm_rhalyOp_antitone_bounds`.
* `Manuscript.tex:342-346` (Example): `rhaly_compact_example`.

## Formalization Notes

In `Manuscript.tex:152`, condition (ii) writes `s_k a_{n,k} → 0` (`n → ∞`)
instead of the target-weight column condition `s_n a_{n,k} → 0` used later in lines 186 and 640;
`icmc_literal_not_necessary` and `icmc_literal_not_sufficient` show that the literal `s_k`
condition is neither necessary nor sufficient for `A ∈ B(c_0(r), c_0(s))`.
-/

namespace Papers.arxiv_2305_04624

public section

open Filter Topology SequenceSpace
open scoped BigOperators

/-! ### Section 1: Rhaly Matrix and Bounded Operator API -/

section RhalyMatrixAndOp

/-- The Rhaly terraced matrix `(R_a)_{n,k} = a_n` for `k ≤ n` and `0` for `n < k`. -/
def rhalyMatrix (a : ℕ → ℂ) : ℕ → ℕ → ℂ := fun n k ↦ if k ≤ n then a n else 0

/-- Definitional unfolding of `rhalyMatrix`. -/
theorem rhalyMatrix_def (a : ℕ → ℂ) :
    rhalyMatrix a = fun n k ↦ if k ≤ n then a n else 0 := (rfl)

/-- On and below the diagonal (`k ≤ n`), the Rhaly matrix has entry `a n`. -/
@[simp]
theorem rhalyMatrix_apply_le (a : ℕ → ℂ) {n k : ℕ} (hk : k ≤ n) :
    rhalyMatrix a n k = a n := by
  rw [rhalyMatrix_def]
  exact ite_eq_left hk

/-- Strictly above the diagonal (`n < k`), the Rhaly matrix vanishes. -/
@[simp]
theorem rhalyMatrix_apply_gt (a : ℕ → ℂ) {n k : ℕ} (hk : n < k) :
    rhalyMatrix a n k = 0 := by
  rw [rhalyMatrix_def]
  exact ite_eq_right (not_le_of_gt hk)

/-- Entrywise evaluation of `rhalyMatrix` for a real sequence cast into `ℂ`. -/
theorem rhalyMatrix_ofReal (a : ℕ → ℝ) (n k : ℕ) :
    rhalyMatrix (fun m ↦ (a m : ℂ)) n k = ((if k ≤ n then a n else 0 : ℝ) : ℂ) := by
  rw [rhalyMatrix_def]
  by_cases hk : k ≤ n <;> simp [hk]

/-- Every Rhaly matrix `rhalyMatrix a` is lower triangular. -/
theorem rhalyMatrix_isLowerTriangular (a : ℕ → ℂ) :
    IsLowerTriangularMatrix (rhalyMatrix a) := by
  rw [isLowerTriangularMatrix_def]
  exact fun _ _ hk ↦ rhalyMatrix_apply_gt a hk

/-- The bounded Rhaly operator `R_a : c₀(r) →L[ℂ] c₀(s)` induced by `rhalyMatrix a`. -/
noncomputable def rhalyOp (r s : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n)
    {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hr))
      (Set.range (weightedC0ToSeqLM ℂ hs))) :
    WeightedC0 r hr ℂ →L[ℂ] WeightedC0 s hs ℂ :=
  matrixTransformCLM (isBKSpace_weightedC0 ℂ hr) (isBKSpace_weightedC0 ℂ hs) hA

/-- Definitional unfolding of `rhalyOp`. -/
theorem rhalyOp_def (r s : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n)
    {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hr))
      (Set.range (weightedC0ToSeqLM ℂ hs))) :
    rhalyOp r s hr hs hA =
      matrixTransformCLM (isBKSpace_weightedC0 ℂ hr) (isBKSpace_weightedC0 ℂ hs) hA := (rfl)

/-- Coordinate action of `rhalyOp`: `(R_a x)_n = a_n * ∑_{k = 0}^n x_k`. -/
@[simp]
theorem rhalyOp_apply (r s : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n)
    {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hr))
      (Set.range (weightedC0ToSeqLM ℂ hs)))
    (x : WeightedC0 r hr ℂ) (n : ℕ) :
    rhalyOp r s hr hs hA x n = a n * ∑ k ∈ Finset.range (n + 1), x k := by
  rw [rhalyOp_def, ← weightedC0ToSeqLM_apply ℂ hs, matrixTransformCLM_apply,
    (rhalyMatrix_isLowerTriangular a).matrixTransform_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [rhalyMatrix_apply_le a (Nat.le_of_lt_succ (Finset.mem_range.1 hk)),
    weightedC0ToSeqLM_apply]

/-- Action of `rhalyOp` on the `m`-th unit coordinate vector `WeightedC0.single m 1`. -/
theorem rhalyOp_single (r s : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n)
    {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hr))
      (Set.range (weightedC0ToSeqLM ℂ hs)))
    (m n : ℕ) :
    rhalyOp r s hr hs hA (WeightedC0.single m 1) n = if m ≤ n then a n else 0 := by
  rw [rhalyOp_apply]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn, Finset.sum_eq_single m]
    · rw [WeightedC0.single_apply_self, mul_one]
    · intro k _ hkm
      exact WeightedC0.single_apply_ne m (1 : ℂ) hkm
    · intro hm
      exact (hm (Finset.mem_range.2 (Nat.lt_succ_of_le hmn))).elim
  · rw [ite_eq_right hmn, Finset.sum_eq_zero, mul_zero]
    intro k hk
    have hkm : k ≠ m := fun h ↦ hmn (h ▸ Nat.le_of_lt_succ (Finset.mem_range.1 hk))
    exact WeightedC0.single_apply_ne m (1 : ℂ) hkm

end RhalyMatrixAndOp

/-! ### Section 2: Column-Weight Counterexamples -/

section MatrixClassRepair

/-- Counterexample showing the literal column condition `s k * ‖A n k‖ → 0` is not necessary
for `A ∈ (c₀(r), c₀(s))`: `r k = 2^k`, `s n = (n + 1)⁻¹`, `A n k = 1` satisfies
`A ∈ (c₀(r), c₀(s))` while `s 0 * ‖A n 0‖ = 1` does not tend to `0`. -/
theorem icmc_literal_not_necessary :
    let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
    let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let A : ℕ → ℕ → ℂ := fun _ _ ↦ 1
    ∃ (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n),
      MemMatrixClass A
        (Set.range (weightedC0ToSeqLM ℂ hr))
        (Set.range (weightedC0ToSeqLM ℂ hs)) ∧
      ¬ Tendsto (fun n ↦ s 0 * ‖A n 0‖) atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let A : ℕ → ℕ → ℂ := fun _ _ ↦ 1
  have hr : ∀ k, 0 < r k := fun k ↦ by dsimp [r]; positivity
  have hs : ∀ n, 0 < s n := fun n ↦ by dsimp [s]; positivity
  refine ⟨hr, hs, ?_, ?_⟩
  · rw [memMatrixClass_weightedC0_weightedC0_iff, hasBoundedWeightedRowL1_def]
    have hfn (n : ℕ) : (fun k ↦ s n * ‖A n k‖ / r k) = fun k ↦ s n * ((1 / 2 : ℝ) ^ k) := by
      ext k; simp [A, r, div_eq_mul_inv]
    refine ⟨⟨fun n ↦ ?_, 2, fun n ↦ ?_⟩, fun k ↦ ?_⟩
    · rw [hfn n]; exact summable_geometric_two.mul_left (s n)
    · rw [hfn n, tsum_mul_left, tsum_geometric_two]
      have hs1 : s n ≤ 1 := by
        dsimp [s]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    · have hcol : (fun n : ℕ ↦ s n * ‖A n k‖) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
        ext n; simp [A, s]
      rw [hcol]
      exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · intro h
    have h1 : (fun n : ℕ ↦ s 0 * ‖A n 0‖) = fun _ ↦ (1 : ℝ) := by
      ext n; simp [s, A]
    rw [h1] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- Counterexample showing the literal column condition `s k * ‖A n k‖ → 0` (even together
with bounded weighted row sums) is not sufficient for `A ∈ (c₀(r), c₀(s))`:
`r k = 2^k`, `s n = n + 1`, `A n k = (n + 1 : ℂ)⁻¹`. -/
theorem icmc_literal_not_sufficient :
    let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
    let s : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let A : ℕ → ℕ → ℂ := fun n _ ↦ ((n : ℂ) + 1)⁻¹
    ∃ (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n),
      HasBoundedWeightedRowL1 r s A ∧
      (∀ k, Tendsto (fun n ↦ s k * ‖A n k‖) atTop (𝓝 0)) ∧
      ¬ MemMatrixClass A
        (Set.range (weightedC0ToSeqLM ℂ hr))
        (Set.range (weightedC0ToSeqLM ℂ hs)) := by
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  let s : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let A : ℕ → ℕ → ℂ := fun n _ ↦ ((n : ℂ) + 1)⁻¹
  have hr : ∀ k, 0 < r k := fun k ↦ by dsimp [r]; positivity
  have hs : ∀ n, 0 < s n := fun n ↦ by dsimp [s]; positivity
  have hnormA (n k : ℕ) : ‖A n k‖ = ((n : ℝ) + 1)⁻¹ := by
    have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [show A n k = ((n : ℂ) + 1)⁻¹ from rfl, hc, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hrow (n : ℕ) : (fun k ↦ s n * ‖A n k‖ / r k) = fun k ↦ (1 / 2 : ℝ) ^ k := by
    ext k
    rw [hnormA n k, show s n = (n : ℝ) + 1 from rfl, mul_inv_cancel₀ (by positivity),
      one_div, show r k = (2 : ℝ) ^ k from rfl, ← inv_pow, ← one_div]
  refine ⟨hr, hs, ?_, ?_, ?_⟩
  · rw [hasBoundedWeightedRowL1_def]
    refine ⟨fun n ↦ ?_, 2, fun n ↦ ?_⟩
    · rw [hrow n]; exact summable_geometric_two
    · rw [hrow n, tsum_geometric_two]
  · intro k
    have hfn : (fun n : ℕ ↦ s k * ‖A n k‖) = fun n : ℕ ↦ s k * ((n : ℝ) + 1)⁻¹ := by
      ext n; rw [hnormA n k]
    rw [hfn]
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [mul_zero] using hlim.const_mul (s k)
  · intro hA
    have hcol := ((memMatrixClass_weightedC0_weightedC0_iff hr hs A).1 hA).2 0
    have h1 : (fun n : ℕ ↦ s n * ‖A n 0‖) = fun _ ↦ (1 : ℝ) := by
      ext n; rw [hnormA n 0, show s n = (n : ℝ) + 1 from rfl, mul_inv_cancel₀ (by positivity)]
    rw [h1] at hcol
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hcol)

end MatrixClassRepair

/-! ### Section 3: Boundedness and Operator Norm of $R_a$ -/

section Boundedness

private lemma rhaly_row_summable {r s : ℕ → ℝ} (a : ℕ → ℂ) (n : ℕ) :
    Summable fun k ↦ s n * ‖rhalyMatrix a n k‖ / r k :=
  summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
    have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
    rw [rhalyMatrix_apply_gt a hlt, norm_zero, mul_zero, zero_div]

private lemma rhaly_row_tsum {r s : ℕ → ℝ} (a : ℕ → ℂ) (n : ℕ) :
    ∑' k : ℕ, s n * ‖rhalyMatrix a n k‖ / r k =
      s n * ‖a n‖ * ∑ k ∈ Finset.range (n + 1), (r k)⁻¹ := by
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [rhalyMatrix_apply_le a (Nat.le_of_lt_succ (Finset.mem_range.1 hk)), div_eq_mul_inv]
  · intro k hk
    have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
    rw [rhalyMatrix_apply_gt a hlt, norm_zero, mul_zero, zero_div]

private lemma norm_rhaly_row_complex {r s : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n)
    (a : ℕ → ℂ) (n : ℕ) :
    ‖(s n : ℂ) * a n * ∑ k ∈ Finset.range (n + 1), ((r k)⁻¹ : ℂ)‖ =
      s n * ‖a n‖ * ∑ k ∈ Finset.range (n + 1), (r k)⁻¹ := by
  have hsum : (∑ k ∈ Finset.range (n + 1), ((r k)⁻¹ : ℂ)) =
      (((∑ k ∈ Finset.range (n + 1), (r k)⁻¹ : ℝ)) : ℂ) := by push_cast; rfl
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), (r k)⁻¹ :=
    Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hr k).le
  rw [hsum, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hs n).le, Real.norm_of_nonneg hsum_nonneg]

private lemma memLInftySeq_pos_iff_bddAbove {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) :
    MemLInftySeq w ↔ BddAbove (Set.range w) := by
  rw [memLInftySeq_def]
  have hnorm : (fun n ↦ ‖w n‖) = w := funext fun n ↦ Real.norm_of_nonneg (hw n).le
  rw [hnorm]

private lemma tendsto_rhaly_col_of_bdd {r s : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n)
    (hr_bdd : MemLInftySeq r) {a : ℕ → ℂ}
    (hbdd : BddAbove (Set.range fun n ↦ s n * ‖a n‖ * ∑ k ∈ Finset.range (n + 1), (r k)⁻¹))
    (k : ℕ) :
    Tendsto (fun n ↦ s n * ‖rhalyMatrix a n k‖) atTop (𝓝 0) := by
  obtain ⟨M₁, hM₁⟩ := (memLInftySeq_pos_iff_bddAbove hr).1 hr_bdd
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (hr 0) (hM₁ ⟨0, rfl⟩)
  obtain ⟨M, hM⟩ := hbdd
  have hM_nonneg : 0 ≤ M := by
    have h0 : 0 ≤ s 0 * ‖a 0‖ * ∑ j ∈ Finset.range 1, (r j)⁻¹ :=
      mul_nonneg (mul_nonneg (hs 0).le (norm_nonneg _))
        (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hr j).le)
    exact h0.trans (hM ⟨0, rfl⟩)
  have hsum_lb (n : ℕ) : ((n : ℝ) + 1) * M₁⁻¹ ≤ ∑ j ∈ Finset.range (n + 1), (r j)⁻¹ := by
    have hterm (j : ℕ) : M₁⁻¹ ≤ (r j)⁻¹ := (inv_le_inv₀ hM₁_pos (hr j)).2 (hM₁ ⟨j, rfl⟩)
    calc ((n : ℝ) + 1) * M₁⁻¹
        = ∑ _j ∈ Finset.range (n + 1), M₁⁻¹ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      _ ≤ ∑ j ∈ Finset.range (n + 1), (r j)⁻¹ := Finset.sum_le_sum fun j _ ↦ hterm j
  have hbound (n : ℕ) : s n * ‖a n‖ ≤ M * M₁ * ((n : ℝ) + 1)⁻¹ := by
    have h1 : s n * ‖a n‖ * (((n : ℝ) + 1) * M₁⁻¹) ≤
        s n * ‖a n‖ * ∑ j ∈ Finset.range (n + 1), (r j)⁻¹ :=
      mul_le_mul_of_nonneg_left (hsum_lb n) (mul_nonneg (hs n).le (norm_nonneg _))
    have h2 : s n * ‖a n‖ * (((n : ℝ) + 1) * M₁⁻¹) ≤ M := h1.trans (hM ⟨n, rfl⟩)
    rw [le_mul_inv_iff₀ (by positivity)]
    calc s n * ‖a n‖ * ((n : ℝ) + 1)
        = (s n * ‖a n‖ * (((n : ℝ) + 1) * M₁⁻¹)) * M₁ := by
          field_simp [hM₁_pos.ne']
      _ ≤ M * M₁ := mul_le_mul_of_nonneg_right h2 hM₁_pos.le
  have htend : Tendsto (fun n ↦ s n * ‖a n‖) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun n ↦ mul_nonneg (hs n).le (norm_nonneg _)) hbound ?_
    simpa only [mul_zero] using hlim.const_mul (M * M₁)
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [rhalyMatrix_apply_le a hn]

/-- **Theorem (`bounded`, `BddAbove` form)**: for strictly positive weights `r, s` with `r ∈ ℓ_∞`,
`rhalyMatrix a` maps `c₀(r)` into `c₀(s)` iff `{s_n |a_n| ∑_{k = 0}^n r_k⁻¹}` is bounded. -/
theorem rhaly_memMatrixClass_iff_bddAbove {r s : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n) (hr_bdd : MemLInftySeq r) (a : ℕ → ℂ) :
    MemMatrixClass (rhalyMatrix a)
        (Set.range (weightedC0ToSeqLM ℂ hr))
        (Set.range (weightedC0ToSeqLM ℂ hs)) ↔
      BddAbove (Set.range fun n ↦ s n * ‖a n‖ * ∑ k ∈ Finset.range (n + 1), (r k)⁻¹) := by
  rw [memMatrixClass_weightedC0_weightedC0_iff, hasBoundedWeightedRowL1_def]
  constructor
  · rintro ⟨⟨_, M, hM⟩, _⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa only [rhaly_row_tsum] using hM n
  · intro hbdd
    have ⟨M, hM⟩ := hbdd
    refine ⟨⟨fun n ↦ rhaly_row_summable a n, M, fun n ↦ ?_⟩, ?_⟩
    · rw [rhaly_row_tsum]
      exact hM ⟨n, rfl⟩
    · exact tendsto_rhaly_col_of_bdd hr hs hr_bdd hbdd

/-- **Theorem (`bounded`)**: for strictly positive weights `r, s` with `r ∈ ℓ_∞`,
`rhalyMatrix a` belongs to `(c₀(r), c₀(s))` iff
`{s_n a_n ∑_{k = 0}^n r_k⁻¹}_{n ∈ ℕ} ∈ ℓ_∞`. -/
theorem rhaly_memMatrixClass_iff {r s : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n) (hr_bdd : MemLInftySeq r) (a : ℕ → ℂ) :
    MemMatrixClass (rhalyMatrix a)
        (Set.range (weightedC0ToSeqLM ℂ hr))
        (Set.range (weightedC0ToSeqLM ℂ hs)) ↔
      MemLInftySeq (fun n ↦ (s n : ℂ) * a n * ∑ k ∈ Finset.range (n + 1), ((r k)⁻¹ : ℂ)) := by
  rw [rhaly_memMatrixClass_iff_bddAbove hr hs hr_bdd a, memLInftySeq_def]
  simp_rw [norm_rhaly_row_complex hr hs a]

/-- Exact operator norm formula for a bounded Rhaly operator `R_a : c₀(r) →L[ℂ] c₀(s)`. -/
theorem norm_rhalyOp {r s : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n)
    {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hr))
      (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ‖rhalyOp r s hr hs hA‖ =
      ⨆ n : ℕ, s n * ‖a n‖ * ∑ k ∈ Finset.range (n + 1), (r k)⁻¹ := by
  rw [rhalyOp_def, norm_matrixTransformCLM_weightedC0 hr hs hA]
  exact iSup_congr fun n ↦ rhaly_row_tsum a n

end Boundedness

/-! ### Section 4: Compactness of $R_a$ -/

section Compactness

/-- Compactness characterization for an already-bounded Rhaly operator `rhalyOp r s hr hs hA`. -/
theorem isCompactOperator_rhalyOp_iff {r s : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n)
    {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hr))
      (Set.range (weightedC0ToSeqLM ℂ hs))) :
    IsCompactOperator (rhalyOp r s hr hs hA) ↔
      MemC0Seq (fun n ↦ (s n : ℂ) * a n * ∑ k ∈ Finset.range (n + 1), ((r k)⁻¹ : ℂ)) := by
  rw [rhalyOp_def, isCompactOperator_matrixTransformCLM_weightedC0_iff hr hs hA, memC0Seq_def]
  simp_rw [rhaly_row_tsum a, ← norm_rhaly_row_complex hr hs a,
    ← tendsto_zero_iff_norm_tendsto_zero]

/-- **Theorem (`compact`)**: for strictly positive weights `r, s` with `r ∈ ℓ_∞`, there exists a
compact Rhaly operator `R_a : c₀(r) →L[ℂ] c₀(s)` iff
`{s_n a_n ∑_{k = 0}^n r_k⁻¹}_{n ∈ ℕ} ∈ c₀`. -/
theorem rhaly_compact_iff {r s : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n) (hr_bdd : MemLInftySeq r) (a : ℕ → ℂ) :
    (∃ hA : MemMatrixClass (rhalyMatrix a)
        (Set.range (weightedC0ToSeqLM ℂ hr))
        (Set.range (weightedC0ToSeqLM ℂ hs)),
      IsCompactOperator (rhalyOp r s hr hs hA)) ↔
      MemC0Seq (fun n ↦ (s n : ℂ) * a n * ∑ k ∈ Finset.range (n + 1), ((r k)⁻¹ : ℂ)) := by
  constructor
  · rintro ⟨hA, hc⟩
    exact (isCompactOperator_rhalyOp_iff hr hs hA).1 hc
  · intro hc
    have hbdd : MemLInftySeq
        (fun n ↦ (s n : ℂ) * a n * ∑ k ∈ Finset.range (n + 1), ((r k)⁻¹ : ℂ)) :=
      hc.memConvergentSeq.memLInftySeq
    have hA := (rhaly_memMatrixClass_iff hr hs hr_bdd a).2 hbdd
    exact ⟨hA, (isCompactOperator_rhalyOp_iff hr hs hA).2 hc⟩

end Compactness

/-! ### Section 5: Unweighted Case, Necessary Conditions, Antitone Weights, and Example -/

section RemarksAndCorollaries

/-- Unweighted specialization (`r = s = 1`): `R_a ∈ (c₀, c₀)` iff `{(n + 1) a_n} ∈ ℓ_∞`. -/
theorem rhaly_memMatrixClass_unweighted_iff (a : ℕ → ℂ) :
    MemMatrixClass (rhalyMatrix a)
        (Set.range (weightedC0ToSeqLM ℂ (w := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one))
        (Set.range (weightedC0ToSeqLM ℂ (w := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one)) ↔
      MemLInftySeq (fun n ↦ ((n + 1 : ℝ) : ℂ) * a n) := by
  have h1 : MemLInftySeq (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [memLInftySeq_def]
    exact ⟨1, Set.forall_mem_range.2 fun _ ↦ by norm_num⟩
  rw [rhaly_memMatrixClass_iff (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) h1 a]
  have hfn :
      (fun n : ℕ ↦ ((1 : ℝ) : ℂ) * a n * ∑ _k ∈ Finset.range (n + 1), ((1 : ℝ) : ℂ)⁻¹) =
        fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * a n := by
    ext n
    simp only [Complex.ofReal_one, one_mul, inv_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [hfn]

private lemma norm_le_rhaly_row_sum {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (a : ℕ → ℂ) (n : ℕ) :
    ‖a n‖ ≤ s n * ‖a n‖ * ∑ k ∈ Finset.range (n + 1), (s k)⁻¹ := by
  have hterm : (s n)⁻¹ ≤ ∑ k ∈ Finset.range (n + 1), (s k)⁻¹ :=
    Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (hs k).le)
      (Finset.mem_range.2 (Nat.lt_succ_self n))
  calc ‖a n‖
      = s n * ‖a n‖ * (s n)⁻¹ := by
        rw [mul_right_comm, mul_inv_cancel₀ (hs n).ne', one_mul]
    _ ≤ s n * ‖a n‖ * ∑ k ∈ Finset.range (n + 1), (s k)⁻¹ :=
        mul_le_mul_of_nonneg_left hterm (mul_nonneg (hs n).le (norm_nonneg _))

/-- Necessary condition for boundedness on `c₀(s)`: if `R_a ∈ B(c₀(s))`, then `a ∈ ℓ_∞`. -/
theorem memLInftySeq_of_rhaly_bounded {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs))) :
    MemLInftySeq a := by
  have hrow := ((memMatrixClass_weightedC0_weightedC0_iff hs hs (rhalyMatrix a)).1 hA).1
  rw [hasBoundedWeightedRowL1_def] at hrow
  obtain ⟨_, M, hM⟩ := hrow
  rw [memLInftySeq_def]
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn := hM n
  rw [rhaly_row_tsum] at hn
  exact (norm_le_rhaly_row_sum hs a n).trans hn

/-- Necessary condition for compactness on `c₀(s)`: if `R_a ∈ K(c₀(s))`, then `a ∈ c₀`. -/
theorem memC0Seq_of_rhaly_compact {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs)))
    (hc : IsCompactOperator (rhalyOp s s hs hs hA)) :
    MemC0Seq a := by
  have ht := (isCompactOperator_rhalyOp_iff hs hs hA).1 hc
  rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
  simp_rw [norm_rhaly_row_complex hs hs a] at ht
  exact squeeze_zero (fun n ↦ norm_nonneg _) (norm_le_rhaly_row_sum hs a) ht

/-- Coordinatewise norm lower bound `‖a n‖ ≤ ‖rhalyOp s s hs hs hA‖` for any bounded Rhaly
operator on `c₀(s)`. -/
theorem norm_coord_le_norm_rhalyOp {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs))) (n : ℕ) :
    ‖a n‖ ≤ ‖rhalyOp s s hs hs hA‖ := by
  have hle := (rhalyOp s s hs hs hA).le_opNorm (WeightedC0.single n (1 : ℂ))
  rw [WeightedC0.norm_single, norm_one, mul_one] at hle
  have hcoord : s n * ‖a n‖ ≤ ‖rhalyOp s s hs hs hA (WeightedC0.single n (1 : ℂ))‖ := by
    have hval := WeightedC0.norm_mul_apply_le_norm
      (rhalyOp s s hs hs hA (WeightedC0.single n (1 : ℂ))) n
    rwa [rhalyOp_single, ite_eq_left le_rfl] at hval
  exact le_of_mul_le_mul_right (by simpa [mul_comm] using hcoord.trans hle) (hs n)

/-- Supremum lower bound `⨆ n, ‖a n‖ ≤ ‖rhalyOp s s hs hs hA‖` for any bounded Rhaly operator
on `c₀(s)`. -/
theorem norm_apply_le_norm_rhalyOp {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs))) :
    (⨆ n : ℕ, ‖a n‖) ≤ ‖rhalyOp s s hs hs hA‖ :=
  ciSup_le (norm_coord_le_norm_rhalyOp hs hA)

private lemma memLInftySeq_of_antitone_pos {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hs_anti : Antitone s) : MemLInftySeq s := by
  rw [memLInftySeq_def]
  refine ⟨s 0, Set.forall_mem_range.2 fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (hs n).le]
  exact hs_anti (Nat.zero_le n)

private lemma rhaly_antitone_row_le {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs_anti : Antitone s)
    (a : ℕ → ℂ) (n : ℕ) :
    s n * ‖a n‖ * ∑ k ∈ Finset.range (n + 1), (s k)⁻¹ ≤ ((n : ℝ) + 1) * ‖a n‖ := by
  have hsum : s n * ∑ k ∈ Finset.range (n + 1), (s k)⁻¹ ≤ (n : ℝ) + 1 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range (n + 1), s n * (s k)⁻¹
        ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [← div_eq_mul_inv, div_le_one (hs k)]
          exact hs_anti (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
      _ = (n : ℝ) + 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
  calc s n * ‖a n‖ * ∑ k ∈ Finset.range (n + 1), (s k)⁻¹
      = ‖a n‖ * (s n * ∑ k ∈ Finset.range (n + 1), (s k)⁻¹) := by ring
    _ ≤ ‖a n‖ * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = ((n : ℝ) + 1) * ‖a n‖ := mul_comm _ _

private lemma norm_natAddOne_mul (a : ℕ → ℂ) (n : ℕ) :
    ‖((n + 1 : ℝ) : ℂ) * a n‖ = ((n : ℝ) + 1) * ‖a n‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Corollary (`cor2`, boundedness)**: if `s` is strictly positive and antitone, and
`{(n + 1) a_n} ∈ ℓ_∞`, then `R_a ∈ B(c₀(s))`. -/
theorem rhaly_bounded_of_antitone {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs_anti : Antitone s)
    {a : ℕ → ℂ} (ha : MemLInftySeq (fun n ↦ ((n + 1 : ℝ) : ℂ) * a n)) :
    MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs)) := by
  rw [rhaly_memMatrixClass_iff_bddAbove hs hs (memLInftySeq_of_antitone_pos hs hs_anti) a]
  obtain ⟨M, hM⟩ := (memLInftySeq_def _).1 ha
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine (rhaly_antitone_row_le hs hs_anti a n).trans ?_
  simpa only [norm_natAddOne_mul] using hM ⟨n, rfl⟩

/-- **Corollary (`cor2`, compactness)**: if `s` is strictly positive and antitone, and
`{(n + 1) a_n} ∈ c₀`, then `R_a ∈ K(c₀(s))`. -/
theorem rhaly_compact_of_antitone {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs_anti : Antitone s)
    {a : ℕ → ℂ} (ha : MemC0Seq (fun n ↦ ((n + 1 : ℝ) : ℂ) * a n)) :
    ∃ hA : MemMatrixClass (rhalyMatrix a)
        (Set.range (weightedC0ToSeqLM ℂ hs))
        (Set.range (weightedC0ToSeqLM ℂ hs)),
      IsCompactOperator (rhalyOp s s hs hs hA) := by
  rw [rhaly_compact_iff hs hs (memLInftySeq_of_antitone_pos hs hs_anti) a, memC0Seq_def,
    tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_rhaly_row_complex hs hs a]
  rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero] at ha
  simp_rw [norm_natAddOne_mul] at ha
  refine squeeze_zero (fun n ↦ ?_) (rhaly_antitone_row_le hs hs_anti a) ha
  exact mul_nonneg (mul_nonneg (hs n).le (norm_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hs k).le)

/-- **Corollary (`cor2`, norm bounds)**: for strictly positive antitone `s` and
`{(n + 1) a_n} ∈ ℓ_∞`, `⨆ n, ‖a n‖ ≤ ‖R_a‖_s ≤ ⨆ n, (n + 1) ‖a n‖`. -/
theorem norm_rhalyOp_antitone_bounds {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs_anti : Antitone s)
    {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs)))
    (ha : MemLInftySeq (fun n ↦ ((n + 1 : ℝ) : ℂ) * a n)) :
    (⨆ n : ℕ, ‖a n‖) ≤ ‖rhalyOp s s hs hs hA‖ ∧
      ‖rhalyOp s s hs hs hA‖ ≤ ⨆ n : ℕ, (n + 1 : ℝ) * ‖a n‖ := by
  refine ⟨norm_apply_le_norm_rhalyOp hs hA, ?_⟩
  rw [norm_rhalyOp hs hs hA]
  obtain ⟨M, hM⟩ := (memLInftySeq_def _).1 ha
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ ((n : ℝ) + 1) * ‖a n‖) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa only [norm_natAddOne_mul] using hM ⟨n, rfl⟩
  refine ciSup_le fun n ↦ ?_
  exact (rhaly_antitone_row_le hs hs_anti a n).trans (le_ciSup hbdd n)

/-- Example showing the antitone compactness condition is only sufficient: for
`a n = (Real.log (n + 2))⁻¹` and `s n = (2⁻¹) ^ (n + 1)`, `s` is bounded and strictly
decreasing, `{(n + 1) a_n} ∉ ℓ_∞`, yet `R_a ∈ K(c₀(s))`. -/
theorem rhaly_compact_example :
    let a : ℕ → ℂ := fun n ↦ ((Real.log ((n : ℝ) + 2) : ℂ))⁻¹
    let s : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
    ∃ hs : ∀ n, 0 < s n,
      StrictAnti s ∧
      BddAbove (Set.range s) ∧
      ¬ MemLInftySeq (fun n ↦ ((n + 1 : ℝ) : ℂ) * a n) ∧
      ∃ hA : MemMatrixClass (rhalyMatrix a)
        (Set.range (weightedC0ToSeqLM ℂ hs))
        (Set.range (weightedC0ToSeqLM ℂ hs)),
        IsCompactOperator (rhalyOp s s hs hs hA) := by
  let a : ℕ → ℂ := fun n ↦ ((Real.log ((n : ℝ) + 2) : ℂ))⁻¹
  let s : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
  have hs : ∀ n, 0 < s n := fun n ↦ by dsimp [s]; positivity
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.add_lt_add_right hmn 1)
  · refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · rw [memLInftySeq_def]
    rintro ⟨M, hM⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * max M 1)
    have hk_pos : (0 : ℝ) < k := by
      have hmax : (1 : ℝ) ≤ max M 1 := le_max_right M 1
      linarith
    have hk1 : (1 : ℕ) ≤ k := by exact_mod_cast hk_pos
    let n : ℕ := k ^ 2
    have hlog_pos : 0 < Real.log ((n : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * (k : ℝ) := by
      have harg_le : (n : ℝ) + 2 ≤ ((k : ℝ) + 1) ^ 2 := by
        have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have hn_eq : (n : ℝ) = (k : ℝ) ^ 2 := by push_cast [n]; ring
        nlinarith
      have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log (((k : ℝ) + 1) ^ 2) :=
        Real.log_le_log (by positivity) harg_le
      have h2 : Real.log (((k : ℝ) + 1) ^ 2) = 2 * Real.log ((k : ℝ) + 1) := by
        rw [Real.log_pow]; norm_num
      have h3 : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)
        linarith
      linarith
    have hnorm_a : ‖a n‖ = (Real.log ((n : ℝ) + 2))⁻¹ := by
      dsimp [a]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
    have hbd : ‖((n + 1 : ℝ) : ℂ) * a n‖ ≤ M := hM ⟨n, rfl⟩
    rw [norm_natAddOne_mul, hnorm_a] at hbd
    have hlow : (k : ℝ) / 2 < ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 2))⁻¹ := by
      rw [lt_mul_inv_iff₀ hlog_pos]
      have hn_eq : (n : ℝ) = (k : ℝ) ^ 2 := by push_cast [n]; ring
      calc ((k : ℝ) / 2) * Real.log ((n : ℝ) + 2)
          ≤ ((k : ℝ) / 2) * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (k : ℝ) ^ 2 := by ring
        _ < (n : ℝ) + 1 := by rw [hn_eq]; linarith
    have hM_le : M ≤ max M 1 := le_max_left M 1
    linarith
  · have hs_bdd : MemLInftySeq s := by
      rw [memLInftySeq_def]
      refine ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩
      rw [Real.norm_of_nonneg (hs n).le]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    rw [rhaly_compact_iff hs hs hs_bdd a, memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_rhaly_row_complex hs hs a]
    have hrow (n : ℕ) : s n * ∑ k ∈ Finset.range (n + 1), (s k)⁻¹ ≤ 2 := by
      have hsum : ∑ k ∈ Finset.range (n + 1), (s k)⁻¹ ≤ 2 * (2 : ℝ) ^ (n + 1) := by
        have hinv (k : ℕ) : (s k)⁻¹ = 2 * (2 : ℝ) ^ k := by
          dsimp [s]; rw [inv_pow, inv_inv, pow_succ']
        simp_rw [hinv, ← Finset.mul_sum]
        have hgeom : ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (n + 1) - 1 := by
          have h := geom_sum_mul (2 : ℝ) (n + 1)
          linarith
        rw [hgeom]; linarith
      have hsn_inv : s n * (2 : ℝ) ^ (n + 1) = 1 := by
        dsimp [s]; rw [inv_pow, inv_mul_cancel₀ (by positivity)]
      calc s n * ∑ k ∈ Finset.range (n + 1), (s k)⁻¹
          ≤ s n * (2 * (2 : ℝ) ^ (n + 1)) := mul_le_mul_of_nonneg_left hsum (hs n).le
        _ = 2 * (s n * (2 : ℝ) ^ (n + 1)) := by ring
        _ = 2 := by rw [hsn_inv, mul_one]
    have hdom (n : ℕ) :
        s n * ‖a n‖ * ∑ k ∈ Finset.range (n + 1), (s k)⁻¹ ≤
          2 * (Real.log ((n : ℝ) + 2))⁻¹ := by
      have hlog_pos : 0 < Real.log ((n : ℝ) + 2) :=
        Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hnorm_a : ‖a n‖ = (Real.log ((n : ℝ) + 2))⁻¹ := by
        dsimp [a]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
      calc s n * ‖a n‖ * ∑ k ∈ Finset.range (n + 1), (s k)⁻¹
          = ‖a n‖ * (s n * ∑ k ∈ Finset.range (n + 1), (s k)⁻¹) := by ring
        _ ≤ ‖a n‖ * 2 := mul_le_mul_of_nonneg_left (hrow n) (norm_nonneg _)
        _ = 2 * (Real.log ((n : ℝ) + 2))⁻¹ := by rw [hnorm_a, mul_comm]
    have hlim : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 2))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine squeeze_zero (fun n ↦ ?_) hdom ?_
    · exact mul_nonneg (mul_nonneg (hs n).le (norm_nonneg _))
        (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hs k).le)
    · simpa only [mul_zero] using hlim.const_mul 2

end RemarksAndCorollaries

/-! ### Section 6: Dual and Banach-Transpose Coordinate Formulas -/

section DualAction

private lemma exists_bound_weight_mul_norm_of_rhaly {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, s k * ‖a k‖ ≤ C := by
  have hrow := ((memMatrixClass_weightedC0_weightedC0_iff hs hs (rhalyMatrix a)).1 hA).1
  rw [hasBoundedWeightedRowL1_def] at hrow
  obtain ⟨_, M, hM⟩ := hrow
  have hM_nonneg : 0 ≤ M := by
    have hnn : 0 ≤ ∑' j : ℕ, s 0 * ‖rhalyMatrix a 0 j‖ / s j :=
      tsum_nonneg fun j ↦ div_nonneg (mul_nonneg (hs 0).le (norm_nonneg _)) (hs j).le
    exact hnn.trans (hM 0)
  refine ⟨M * s 0, mul_nonneg hM_nonneg (hs 0).le, fun k ↦ ?_⟩
  have hk := hM k
  rw [rhaly_row_tsum] at hk
  have h0_mem : (s 0)⁻¹ ≤ ∑ j ∈ Finset.range (k + 1), (s j)⁻¹ :=
    Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hs j).le)
      (Finset.mem_range.2 (Nat.zero_lt_succ k))
  have hle : s k * ‖a k‖ * (s 0)⁻¹ ≤ M :=
    (mul_le_mul_of_nonneg_left h0_mem (mul_nonneg (hs k).le (norm_nonneg _))).trans hk
  calc s k * ‖a k‖ = (s k * ‖a k‖ * (s 0)⁻¹) * s 0 := by
        rw [mul_assoc, inv_mul_cancel₀ (hs 0).ne', mul_one]
    _ ≤ M * s 0 := mul_le_mul_of_nonneg_right hle (hs 0).le

/-- For any bounded Rhaly operator `R_a : c₀(s) →L[ℂ] c₀(s)` and any `φ ∈ c₀(s)^*`, the
weighted series `∑' k, a_k * φ (e⁽ᵏ⁾)` is absolutely summable, and so is every tail
`k ≥ n`. -/
theorem summable_rhaly_dual_tail {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs)))
    (φ : StrongDual ℂ (WeightedC0 s hs ℂ)) (n : ℕ) :
    Summable fun k ↦ if n ≤ k then a k * φ (WeightedC0.single k (1 : ℂ)) else 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_weight_mul_norm_of_rhaly hs hA
  have hsum_φ : Summable fun k ↦ (s k)⁻¹ * ‖φ (WeightedC0.single k (1 : ℂ))‖ :=
    WeightedC0.summable_inv_mul_norm_apply_single_one φ
  refine (hsum_φ.mul_left C).of_norm_bounded fun k ↦ ?_
  split_ifs
  · rw [norm_mul]
    calc ‖a k‖ * ‖φ (WeightedC0.single k (1 : ℂ))‖
        = (s k * ‖a k‖) * ((s k)⁻¹ * ‖φ (WeightedC0.single k (1 : ℂ))‖) := by
          rw [mul_assoc, mul_left_comm (‖a k‖) (s k)⁻¹ _, ← mul_assoc (s k) (s k)⁻¹,
            mul_inv_cancel₀ (hs k).ne', one_mul]
      _ ≤ C * ((s k)⁻¹ * ‖φ (WeightedC0.single k (1 : ℂ))‖) :=
          mul_le_mul_of_nonneg_right (hC k)
            (mul_nonneg (inv_nonneg.mpr (hs k).le) (norm_nonneg _))
  · rw [norm_zero]
    exact mul_nonneg hC0 (mul_nonneg (inv_nonneg.mpr (hs k).le) (norm_nonneg _))

/-- Coordinate formula for the Banach transpose `(R_a^* φ)(e⁽ⁿ⁾)`:
`(precomp ℂ R_a φ)(single n 1) = ∑'_{k ≥ n} a_k φ(single k 1)`. -/
theorem precomp_rhalyOp_apply_single {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs)))
    (φ : StrongDual ℂ (WeightedC0 s hs ℂ)) (n : ℕ) :
    (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) φ)
        (WeightedC0.single n (1 : ℂ)) =
      ∑' k : ℕ, (if n ≤ k then a k * φ (WeightedC0.single k (1 : ℂ)) else 0) := by
  rw [ContinuousLinearMap.precomp_apply]
  have hsum := (WeightedC0.hasSum_smul_single
    (rhalyOp s s hs hs hA (WeightedC0.single n (1 : ℂ)))).mapL φ
  have hterm :
      (fun k ↦ φ ((rhalyOp s s hs hs hA (WeightedC0.single n (1 : ℂ))) k •
          WeightedC0.single k (1 : ℂ))) =
        fun k ↦ if n ≤ k then a k * φ (WeightedC0.single k (1 : ℂ)) else 0 := by
    ext k; rw [map_smul, smul_eq_mul, rhalyOp_single]; split_ifs <;> simp
  rw [hterm] at hsum
  exact hsum.tsum_eq.symm

/-- Difference recurrence for an eigenfunctional `R_a^* φ = λ φ`:
`a_n φ(single n 1) = λ (φ(single n 1) - φ(single (n + 1) 1))` for all `n`. -/
theorem precomp_rhalyOp_recurrence {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs)))
    {φ : StrongDual ℂ (WeightedC0 s hs ℂ)} {lam : ℂ}
    (hφ : ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) φ = lam • φ) (n : ℕ) :
    a n * φ (WeightedC0.single n (1 : ℂ)) =
      lam * (φ (WeightedC0.single n (1 : ℂ)) - φ (WeightedC0.single (n + 1) (1 : ℂ))) := by
  have hn := DFunLike.congr_fun hφ (WeightedC0.single n (1 : ℂ))
  have hn1 := DFunLike.congr_fun hφ (WeightedC0.single (n + 1) (1 : ℂ))
  rw [precomp_rhalyOp_apply_single] at hn hn1
  simp only [smul_apply, smul_eq_mul] at hn hn1
  have hsub := congrArg₂ (· - ·) hn hn1
  rw [← (summable_rhaly_dual_tail hs hA φ n).tsum_sub
    (summable_rhaly_dual_tail hs hA φ (n + 1))] at hsub
  have hdiff :
      (fun k ↦ (if n ≤ k then a k * φ (WeightedC0.single k (1 : ℂ)) else 0) -
          (if n + 1 ≤ k then a k * φ (WeightedC0.single k (1 : ℂ)) else 0)) =
        fun k ↦ if k = n then a n * φ (WeightedC0.single n (1 : ℂ)) else 0 := by
    ext k
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · simp [not_le.mpr hlt, not_le.mpr (lt_trans hlt (Nat.lt_succ_self n)), hlt.ne]
    · simp
    · simp [hgt.le, hgt, hgt.ne']
  rw [hdiff, tsum_ite_eq] at hsub
  simpa [mul_sub] using hsub

/-- Two continuous linear functionals on `WeightedC0 s hs ℂ` agreeing on all unit vectors
`WeightedC0.single n 1` are equal. -/
theorem strongDual_ext_single {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    {ψ₁ ψ₂ : StrongDual ℂ (WeightedC0 s hs ℂ)}
    (h : ∀ n : ℕ, ψ₁ (WeightedC0.single n (1 : ℂ)) = ψ₂ (WeightedC0.single n (1 : ℂ))) :
    ψ₁ = ψ₂ := by
  ext f
  have h1 := (WeightedC0.hasSum_smul_single f).mapL ψ₁
  have h2 := (WeightedC0.hasSum_smul_single f).mapL ψ₂
  have hfun : (fun n ↦ ψ₁ (f n • WeightedC0.single n (1 : ℂ))) =
      fun n ↦ ψ₂ (f n • WeightedC0.single n (1 : ℂ)) := by
    ext n; simp [map_smul, h n]
  rw [hfun] at h1
  exact h1.unique h2

/-- Characterization of eigenfunctionals `R_a^* φ = λ φ` on the coordinate basis
`(WeightedC0.single n 1)_{n ∈ ℕ}`. -/
theorem precomp_rhalyOp_eq_smul_iff {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs)))
    (φ : StrongDual ℂ (WeightedC0 s hs ℂ)) (lam : ℂ) :
    ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) φ = lam • φ ↔
      ∀ n : ℕ, (∑' k : ℕ, if n ≤ k then a k * φ (WeightedC0.single k (1 : ℂ)) else 0) =
        lam * φ (WeightedC0.single n (1 : ℂ)) := by
  constructor
  · intro hφ n
    have hn := DFunLike.congr_fun hφ (WeightedC0.single n (1 : ℂ))
    rwa [precomp_rhalyOp_apply_single, smul_apply, smul_eq_mul] at hn
  · intro hact
    refine strongDual_ext_single hs fun n ↦ ?_
    rw [precomp_rhalyOp_apply_single, smul_apply, smul_eq_mul, hact n]

/-- Converse construction of an eigenfunctional `φ ∈ c₀(s)^*` satisfying `R_a^* φ = λ φ` from a
sequence `x ∈ ℓ₁(s⁻¹)` solving the tail-sum eigenvalue equations. -/
theorem rhalyTransposeAction_eq_of_summable {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs)))
    {lam : ℂ} {x : ℕ → ℂ} (hx : Summable fun k ↦ (s k)⁻¹ * ‖x k‖)
    (hact : ∀ n : ℕ, (∑' k : ℕ, if n ≤ k then a k * x k else 0) = lam * x n) :
    let φ : StrongDual ℂ (WeightedC0 s hs ℂ) :=
      WeightedC0.dualEquiv hs
        (WeightedLp.ofSummableOne (hw := WeightedC0.invPos hs) x hx)
    ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) φ = lam • φ ∧
      φ (WeightedC0.single 0 (1 : ℂ)) = x 0 := by
  let φ : StrongDual ℂ (WeightedC0 s hs ℂ) :=
    WeightedC0.dualEquiv hs
      (WeightedLp.ofSummableOne (hw := WeightedC0.invPos hs) x hx)
  have hφ_single (k : ℕ) : φ (WeightedC0.single k (1 : ℂ)) = x k := by
    dsimp [φ]; rw [WeightedC0.dualEquiv_apply_single, WeightedLp.ofSummableOne_apply, mul_one]
  refine ⟨(precomp_rhalyOp_eq_smul_iff hs hA φ lam).2 fun n ↦ ?_, hφ_single 0⟩
  simp_rw [hφ_single]; exact hact n

/-- Telescoping variant of `rhalyTransposeAction_eq_of_summable`: if `x ∈ ℓ₁(s⁻¹)` satisfies
`x → 0` and the pointwise recurrence `a_k x_k = λ (x_k - x_{k+1})`, then the induced functional
`φ ∈ c₀(s)^*` satisfies `R_a^* φ = λ φ` and `φ (single 0 1) = x 0`. -/
theorem rhalyTransposeAction_eq_of_recurrence {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs))
      (Set.range (weightedC0ToSeqLM ℂ hs)))
    {lam : ℂ} {x : ℕ → ℂ} (hx : Summable fun k ↦ (s k)⁻¹ * ‖x k‖)
    (hx_lim : Tendsto x atTop (𝓝 0))
    (hrec : ∀ k : ℕ, a k * x k = lam * (x k - x (k + 1))) :
    let φ : StrongDual ℂ (WeightedC0 s hs ℂ) :=
      WeightedC0.dualEquiv hs
        (WeightedLp.ofSummableOne (hw := WeightedC0.invPos hs) x hx)
    ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) φ = lam • φ ∧
      φ (WeightedC0.single 0 (1 : ℂ)) = x 0 := by
  obtain ⟨C, _, hC⟩ := exists_bound_weight_mul_norm_of_rhaly hs hA
  have hsum_ax : Summable fun k ↦ a k * x k := by
    refine (hx.mul_left C).of_norm_bounded fun k ↦ ?_
    rw [norm_mul]
    calc ‖a k‖ * ‖x k‖ = (s k * ‖a k‖) * ((s k)⁻¹ * ‖x k‖) := by
          rw [mul_assoc, mul_left_comm (‖a k‖) (s k)⁻¹ _, ← mul_assoc (s k) (s k)⁻¹,
            mul_inv_cancel₀ (hs k).ne', one_mul]
      _ ≤ C * ((s k)⁻¹ * ‖x k‖) :=
          mul_le_mul_of_nonneg_right (hC k)
            (mul_nonneg (inv_nonneg.mpr (hs k).le) (norm_nonneg _))
  refine rhalyTransposeAction_eq_of_summable hs hA hx fun n ↦ ?_
  have htail : Summable fun k ↦ if n ≤ k then a k * x k else 0 := by
    refine hsum_ax.norm.of_norm_bounded fun k ↦ ?_
    by_cases hnk : n ≤ k
    · rw [ite_eq_left hnk]
    · rw [ite_eq_right hnk, norm_zero]; positivity
  have hpartial (m : ℕ) :
      ∑ k ∈ Finset.range (m + n), (if n ≤ k then a k * x k else 0) =
        lam * x n - lam * x (m + n) := by
    induction m with
    | zero =>
      simp only [zero_add, sub_self]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      exact ite_eq_right (not_le.mpr (Finset.mem_range.1 hk))
    | succ m ih =>
      rw [Nat.succ_add, Finset.sum_range_succ, ih, ite_eq_left (Nat.le_add_left n m),
        hrec (m + n)]
      ring
  have hlim1 :
      Tendsto (fun m ↦ ∑ k ∈ Finset.range (m + n), if n ≤ k then a k * x k else 0)
        atTop (𝓝 (∑' k : ℕ, if n ≤ k then a k * x k else 0)) :=
    htail.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat n)
  have hlim2 : Tendsto (fun m ↦ lam * x n - lam * x (m + n)) atTop (𝓝 (lam * x n)) := by
    have hx_shift : Tendsto (fun m ↦ x (m + n)) atTop (𝓝 0) :=
      hx_lim.comp (tendsto_add_atTop_nat n)
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hx_shift.const_mul lam)
  exact tendsto_nhds_unique (hlim1.congr fun m ↦ (hpartial m).symm ▸ rfl) hlim2

end DualAction

end

end Papers.arxiv_2305_04624
