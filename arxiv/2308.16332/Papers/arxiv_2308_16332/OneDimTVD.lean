module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marsha Berger, Andrew Giuliani, "A new
   provably stable weighted state redistribution algorithm", arXiv:2308.16332v2,
   https://arxiv.org/abs/2308.16332v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16332.OneDimModel

/-!
# Total Variation Diminishing Property of One-Dimensional Left-Merging State Redistribution

Formalization of `Property 6` / `SM1` ("SRD is TVD in 1D") and Section 2 `Fig. 1` / `SM1` Remark
witnesses from Berger–Giuliani, *A new provably stable weighted state redistribution algorithm*
(`supplementary_materials.pdf` pp. 1–3, `main.tex:228–249, 507`).

## Main declarations

- **Clean `Q`-space pre-merging (`SM1` pp. 1–2)**: `mergeLeftPremergeQ`, `mergeLeftPremergeQ_def`,
  `mergeLeftPremergeQ_apply`, `mergeLeftPremergeQ_eq_mergeLeftQSeq_zero`,
  `premerge_hasBoundedDiscreteTV`, `discreteTotalVariation_mergeLeftPremergeQ_le`.
- **Step 2 (`Q^n ↦ Q^{n+1}`, `SM2–SM3`)**: `mergeLeftQStep_t3_coeff_nonneg`,
  `mergeLeftQStep_multipliers_nonneg`, `mergeLeftQStep_diff_neg_two`, `mergeLeftQStep_diff_neg_one`,
  `mergeLeftQStep_diff_zero`, `mergeLeftQStep_diff_of_notMem`,
  `mergeLeftQStep_hasBoundedDiscreteTV`, `discreteTotalVariation_mergeLeftQStep_le`.
- **Step 3 (`Q^n ↦ U^{n+1}`, `SM3`) & pre-merged `U^0`**:
  `stateRedistribute_mergeLeft_hasBoundedDiscreteTV`,
  `discreteTotalVariation_stateRedistribute_mergeLeft_le`, `premergeState_hasBoundedDiscreteTV`,
  `discreteTotalVariation_premergeState_le`.
- **Multi-step TVD and monotonicity preservation (`SM1` Theorem, `main.tex:507`)**:
  `mergeLeftUSeq_tvd`, `mergeLeftUSeq_tvd_targetOne`, `mergeLeftPremergeQ_monotone`,
  `mergeLeftPremergeQ_antitone`, `mergeLeftQStep_monotone`, `mergeLeftQStep_antitone`,
  `stateRedistribute_mergeLeft_monotone`, `stateRedistribute_mergeLeft_antitone`,
  `mergeLeftUSeq_monotone`, `mergeLeftUSeq_antitone`, `mergeLeftUSeq_unitStep_monotone_tvd`.
- **Section 2 `Fig. 1` and `SM1` Remark witnesses (`main.tex:228–249`, `SM1:16`)**:
  `mergeLeftUSeq_mem_Icc_origSRD`, `oneDimFig1_origSRD_undershoots`,
  `oneDimFig1_origSRD_cfl03_monotone`, `oneDimFig1_monotoneWeights_cfl09_tvd`,
  `oneDim_noPremerge_not_tvd`.

## Source correspondence

- `supplementary_materials.pdf`:
  - `SM1` (pp. 1–2, Theorem & Step 1): `mergeLeftPremergeQ`,
    `mergeLeftPremergeQ_eq_mergeLeftQSeq_zero`, `premerge_hasBoundedDiscreteTV`,
    `discreteTotalVariation_mergeLeftPremergeQ_le`, `mergeLeftUSeq_tvd`,
    `mergeLeftUSeq_tvd_targetOne`.
  - `SM2–SM3` (pp. 2–3, Step 2): `mergeLeftQStep_t3_coeff_nonneg`,
    `mergeLeftQStep_multipliers_nonneg`, `mergeLeftQStep_diff_neg_two`,
    `mergeLeftQStep_diff_neg_one`, `mergeLeftQStep_diff_zero`, `mergeLeftQStep_diff_of_notMem`,
    `mergeLeftQStep_hasBoundedDiscreteTV`, `discreteTotalVariation_mergeLeftQStep_le`.
  - `SM3` (p. 3, Step 3): `stateRedistribute_mergeLeft_hasBoundedDiscreteTV`,
    `discreteTotalVariation_stateRedistribute_mergeLeft_le`,
    `discreteTotalVariation_premergeState_le`.
  - `SM1` Remark (p. 1, line 16): `oneDim_noPremerge_not_tvd`.
- `main.tex`:
  - Section 2 (`\label{fig:1dmergeLeft}`, lines 228–249): `oneDimFig1_origSRD_undershoots`,
    `oneDimFig1_origSRD_cfl03_monotone`, `oneDimFig1_monotoneWeights_cfl09_tvd`.
  - Section 3.1 (`Property 6`, line 507): `mergeLeftUSeq_tvd`, `mergeLeftUSeq_monotone`,
    `mergeLeftUSeq_antitone`, `mergeLeftUSeq_unitStep_monotone_tvd`.

## Formalization notes

- `main.tex:248`: the prose reports undershoots `-0.09, -0.05, -0.015` for the first three steps
  immediately after switching discussion to the `λ = 0.3` original-SRD run. At `λ = 0.3` the
  scheme is monotone (`[0, 1]`-preserving, `oneDimFig1_origSRD_cfl03_monotone`), whereas the
  exact undershoots `-9 / 98 ≈ -0.0918`, `-23 / 490 ≈ -0.0469`, and `-1829 / 120050 ≈ -0.0152`
  occur in the `λ = 0.9` original-SRD run (`oneDimFig1_origSRD_undershoots`).
-/

@[expose] public section

namespace Papers.arxiv_2308_16332

open NumericalAnalysis NumericalAnalysis.FiniteVolume

private lemma tvd_of_majorant_finset {u : ℤ → ℝ} {S : Finset ℤ} {A B : ℤ → ℝ}
    (hA : Summable A) (hle : ∀ j, |u (j + 1) - u j| ≤ B j)
    (hEq : ∀ j ∉ S, B j = A j) (hZero : ∑ j ∈ S, (B j - A j) = 0) :
    HasBoundedDiscreteTV u ∧ discreteTotalVariation u ≤ ∑' j, A j := by
  let E : ℤ → ℝ := fun j ↦ B j - A j
  have hE_supp : ∀ j ∉ S, E j = 0 := fun j hj ↦ sub_eq_zero.mpr (hEq j hj)
  have hE_sum : Summable E := summable_of_ne_finset_zero hE_supp
  have hB_eq : B = fun j ↦ A j + E j := by ext j; dsimp only [E]; ring
  have hB_sum : Summable B := hB_eq ▸ hA.add hE_sum
  have hu_sum : Summable (fun j : ℤ ↦ |u (j + 1) - u j|) :=
    hB_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle
  have hE_tsum : ∑' j, E j = 0 := by rw [tsum_eq_sum hE_supp]; exact hZero
  have hB_tsum : ∑' j, B j = ∑' j, A j := by rw [hB_eq, hA.tsum_add hE_sum, hE_tsum, add_zero]
  refine ⟨(hasBoundedDiscreteTV_iff (u := u)).mpr hu_sum, ?_⟩
  rw [discreteTotalVariation_def]
  exact (hu_sum.tsum_le_tsum hle hB_sum).trans_eq hB_tsum

private lemma monotone_of_succ_le {u : ℤ → ℝ} (h : ∀ j : ℤ, u j ≤ u (j + 1)) :
    Monotone u := fun a b hab ↦ by
  have hstep : ∀ k : ℕ, u a ≤ u (a + k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact ih.trans (h _)
  rw [show b = a + ((b - a).toNat : ℤ) by omega]; exact hstep _

private lemma antitone_of_succ_le {u : ℤ → ℝ} (h : ∀ j : ℤ, u (j + 1) ≤ u j) :
    Antitone u := fun a b hab ↦ by
  have hstep : ∀ k : ℕ, u (a + k) ≤ u a := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact (h _).trans ih
  rw [show b = a + ((b - a).toNat : ℤ) by omega]; exact hstep _

private lemma abs_add_mul_le {c1 c2 x1 x2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    |c1 * x1 + c2 * x2| ≤ c1 * |x1| + c2 * |x2| :=
  (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_nonneg hc2])

private lemma abs_add3_mul_le {c1 c2 c3 x1 x2 x3 : ℝ}
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    |c1 * x1 + c2 * x2 + c3 * x3| ≤ c1 * |x1| + c2 * |x2| + c3 * |x3| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_mul_le hc1 hc2)
    (by rw [abs_mul, abs_of_nonneg hc3]))

/-! ### 1. Clean Pre-Merging Operator in `Q`-Space (`SM1` pp. 1–2) -/

section PremergeQ

/-- Clean pre-merging operator in `Q`-space (`\widehat{Q}^{-1}`, `SM1` pp. 1–2): sets cell `0` to
`((1 - w) * Uinit (-1) + α * Uinit 0) / (α + 1 - w)` and leaves all other cells unchanged,
avoiding the `0 / 0` neighborhood-volume degeneracy at `w = 0`. -/
noncomputable def mergeLeftPremergeQ (α w : ℝ) (Uinit : ℤ → ℝ) (j : ℤ) : ℝ :=
  if j = 0 then ((1 - w) * Uinit (-1) + α * Uinit 0) / (α + 1 - w) else Uinit j

theorem mergeLeftPremergeQ_def (α w : ℝ) (Uinit : ℤ → ℝ) :
    mergeLeftPremergeQ α w Uinit = fun j ↦
      if j = 0 then ((1 - w) * Uinit (-1) + α * Uinit 0) / (α + 1 - w) else Uinit j := rfl

@[simp, grind =]
theorem mergeLeftPremergeQ_apply (α w : ℝ) (Uinit : ℤ → ℝ) (j : ℤ) :
    mergeLeftPremergeQ α w Uinit j =
      if j = 0 then ((1 - w) * Uinit (-1) + α * Uinit 0) / (α + 1 - w) else Uinit j := rfl

/-- When `w ≠ 0` and `α + 1 - w ≠ 0`, `mergeLeftPremergeQ` coincides with `mergeLeftQSeq ... 0`. -/
theorem mergeLeftPremergeQ_eq_mergeLeftQSeq_zero {α lam w : ℝ} (hw : w ≠ 0)
    (hV0 : α + 1 - w ≠ 0) (Uinit : ℤ → ℝ) :
    mergeLeftPremergeQ α w Uinit = mergeLeftQSeq α lam w Uinit 0 := by
  ext j
  rw [mergeLeftPremergeQ_apply, mergeLeftQSeq_zero]
  by_cases hj0 : j = 0
  · subst hj0; simp only [↓reduceIte, mergeLeft_neighborhoodAvg_zero hV0]
  · simp only [hj0, ↓reduceIte]
    by_cases hj1 : j = -1
    · subst hj1; rw [mergeLeft_neighborhoodAvg_neg_one hw]
    · rw [mergeLeft_neighborhoodAvg_of_ne hj0 hj1]

private lemma mergeLeftPremergeQ_diff_neg_one {α w : ℝ} (hV0 : α + 1 - w ≠ 0) (Uinit : ℤ → ℝ) :
    mergeLeftPremergeQ α w Uinit (-1) - mergeLeftPremergeQ α w Uinit 0 =
      (α / (α + 1 - w)) * (Uinit (-1) - Uinit 0) := by
  rw [mergeLeftPremergeQ_apply, mergeLeftPremergeQ_apply]
  simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte]
  field_simp [hV0]; ring

private lemma mergeLeftPremergeQ_diff_zero {α w : ℝ} (hV0 : α + 1 - w ≠ 0) (Uinit : ℤ → ℝ) :
    mergeLeftPremergeQ α w Uinit 0 - mergeLeftPremergeQ α w Uinit 1 =
      ((1 - w) / (α + 1 - w)) * (Uinit (-1) - Uinit 0) + (Uinit 0 - Uinit 1) := by
  rw [mergeLeftPremergeQ_apply, mergeLeftPremergeQ_apply]
  simp only [show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
  field_simp [hV0]; ring

private lemma mergeLeftPremergeQ_tvd_aux {α w : ℝ} (hα : 0 < α) (hw1 : w ≤ 1)
    {Uinit : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Uinit) :
    HasBoundedDiscreteTV (mergeLeftPremergeQ α w Uinit) ∧
      discreteTotalVariation (mergeLeftPremergeQ α w Uinit) ≤ discreteTotalVariation Uinit := by
  have hV0 : 0 < α + 1 - w := by linarith
  have hc1 : 0 ≤ α / (α + 1 - w) := div_nonneg hα.le hV0.le
  have hc2 : 0 ≤ (1 - w) / (α + 1 - w) := div_nonneg (sub_nonneg.mpr hw1) hV0.le
  let Q := mergeLeftPremergeQ α w Uinit
  let S : Finset ℤ := {-1, 0}
  let A : ℤ → ℝ := fun j ↦ |Uinit (j + 1) - Uinit j|
  let B : ℤ → ℝ := fun j ↦
    if j = -1 then (α / (α + 1 - w)) * |Uinit 0 - Uinit (-1)|
    else if j = 0 then |Uinit 1 - Uinit 0| + ((1 - w) / (α + 1 - w)) * |Uinit 0 - Uinit (-1)|
    else |Uinit (j + 1) - Uinit j|
  have hle : ∀ j : ℤ, |Q (j + 1) - Q j| ≤ B j := fun j ↦ by
    dsimp only [Q, B]
    by_cases hj1 : j = -1
    · subst hj1; simp only [↓reduceIte]
      rw [show (-1 : ℤ) + 1 = 0 by decide, abs_sub_comm,
        mergeLeftPremergeQ_diff_neg_one hV0.ne' Uinit, abs_mul, abs_of_nonneg hc1, abs_sub_comm]
    · by_cases hj0 : j = 0
      · subst hj0; simp only [hj1, ↓reduceIte]
        rw [zero_add, abs_sub_comm, mergeLeftPremergeQ_diff_zero hV0.ne' Uinit,
          show ((1 - w) / (α + 1 - w)) * (Uinit (-1) - Uinit 0) + (Uinit 0 - Uinit 1) =
            ((1 - w) / (α + 1 - w)) * (Uinit (-1) - Uinit 0) + 1 * (Uinit 0 - Uinit 1) by ring]
        refine (abs_add_mul_le hc2 zero_le_one).trans_eq ?_
        rw [one_mul, abs_sub_comm (Uinit (-1)) (Uinit 0), abs_sub_comm (Uinit 0) (Uinit 1)]; ring
      · simp only [hj1, hj0, ↓reduceIte, mergeLeftPremergeQ_apply,
          show j + 1 ≠ 0 by omega, le_rfl]
  have hEq : ∀ j ∉ S, B j = A j := fun j hj ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    dsimp only [A, B]; simp only [hj.1, hj.2, ↓reduceIte]
  have hZero : ∑ j ∈ S, (B j - A j) = 0 := by
    rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 0)]
    dsimp only [A, B]
    simp only [↓reduceIte, show (0 : ℤ) ≠ -1 by decide, show (-1 : ℤ) + 1 = 0 by decide, zero_add]
    field_simp [hV0.ne']; ring
  have hres := tvd_of_majorant_finset ((hasBoundedDiscreteTV_iff (u := Uinit)).mp hTV)
    hle hEq hZero
  simpa only [discreteTotalVariation_def] using hres

/-- `SM1` Step 1 (summability): `mergeLeftPremergeQ` preserves `HasBoundedDiscreteTV` for all
`0 < α` and `w ≤ 1` (in particular for `0 ≤ w ≤ 1`). -/
theorem premerge_hasBoundedDiscreteTV {α w : ℝ} (hα : 0 < α) (hw1 : w ≤ 1)
    {Uinit : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Uinit) :
    HasBoundedDiscreteTV (mergeLeftPremergeQ α w Uinit) :=
  (mergeLeftPremergeQ_tvd_aux hα hw1 hTV).1

/-- `SM1` Step 1 (TVD bound): `discreteTotalVariation (mergeLeftPremergeQ α w Uinit) ≤
discreteTotalVariation Uinit` for all `0 < α` and `w ≤ 1` (in particular for `0 ≤ w ≤ 1`). -/
theorem discreteTotalVariation_mergeLeftPremergeQ_le {α w : ℝ} (hα : 0 < α) (hw1 : w ≤ 1)
    {Uinit : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Uinit) :
    discreteTotalVariation (mergeLeftPremergeQ α w Uinit) ≤ discreteTotalVariation Uinit :=
  (mergeLeftPremergeQ_tvd_aux hα hw1 hTV).2

end PremergeQ

/-! ### 2. `SM1` Step 2 — `Q^n ↦ Q^{n+1}` TVD (`SM2–SM3`) -/

section QStepTVD

/-- Exact numerator identity and nonnegativity for the `Q_{-1} - Q_0` multiplier in `T3` (`SM2`). -/
theorem mergeLeftQStep_t3_coeff_nonneg {α lam w : ℝ} (hw0 : 0 ≤ w)
    (hw_le_α : w ≤ α) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ((1 - w) * lam + w) * (1 + α - w) - ((lam + w) * (1 - w) + lam * w ^ 2) =
        (α - w) * (lam * (1 - w) + w) + w ^ 2 * (1 - lam) ∧
      0 ≤ (1 - w) * lam + w - ((lam + w) * (1 - w) + lam * w ^ 2) / (α + 1 - w) := by
  have hnum : ((1 - w) * lam + w) * (1 + α - w) - ((lam + w) * (1 - w) + lam * w ^ 2) =
      (α - w) * (lam * (1 - w) + w) + w ^ 2 * (1 - lam) := by ring
  have hV0 : 0 < α + 1 - w := by linarith
  have hnn : 0 ≤ (α - w) * (lam * (1 - w) + w) + w ^ 2 * (1 - lam) :=
    add_nonneg
      (mul_nonneg (sub_nonneg.mpr hw_le_α)
        (add_nonneg (mul_nonneg hlam0 (sub_nonneg.mpr hw1)) hw0))
      (mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hlam1))
  refine ⟨hnum, ?_⟩
  rw [sub_nonneg, div_le_iff₀ hV0]
  linarith

/-- Nonnegativity of all difference-term multipliers appearing in `T2`, `T3`, `T4` (`SM2`) for
`0 < α`, `0 ≤ w ≤ min α 1`, and `0 ≤ lam ≤ 1`. -/
theorem mergeLeftQStep_multipliers_nonneg {α lam w : ℝ} (hα : 0 < α) (hw0 : 0 ≤ w)
    (hw_le_α : w ≤ α) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    0 ≤ (1 - lam) * (1 - w) ∧ 0 ≤ 1 - lam ∧ 0 ≤ lam ∧
      0 ≤ lam * (1 - (1 - w) / (α + 1 - w)) ∧
      0 ≤ (1 - w) * lam + w - ((lam + w) * (1 - w) + lam * w ^ 2) / (α + 1 - w) ∧
      0 ≤ (lam + w * (1 - w) * (1 - lam)) / (α + 1 - w) ∧
      0 ≤ lam * (1 - w) / (α + 1 - w) := by
  have hV0 : 0 < α + 1 - w := by linarith
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have h31 : 0 ≤ lam * (1 - (1 - w) / (α + 1 - w)) := by
    rw [show 1 - (1 - w) / (α + 1 - w) = α / (α + 1 - w) by field_simp [hV0.ne']; ring]
    exact mul_nonneg hlam0 (div_nonneg hα.le hV0.le)
  have h32 := (mergeLeftQStep_t3_coeff_nonneg hw0 hw_le_α hw1 hlam0 hlam1).2
  have h42 : 0 ≤ (lam + w * (1 - w) * (1 - lam)) / (α + 1 - w) :=
    div_nonneg (add_nonneg hlam0 (mul_nonneg (mul_nonneg hw0 h1w) h1lam)) hV0.le
  have h43 : 0 ≤ lam * (1 - w) / (α + 1 - w) := div_nonneg (mul_nonneg hlam0 h1w) hV0.le
  exact ⟨mul_nonneg h1lam h1w, h1lam, hlam0, h31, h32, h42, h43⟩

/-- Exact `T2` difference identity at `j = -2` for `mergeLeftQStep` (`SM2`). -/
theorem mergeLeftQStep_diff_neg_two {α lam w : ℝ} (hα : α ≠ 0) (hw : w ≠ 0)
    (hV0 : α + 1 - w ≠ 0) (Q : ℤ → ℝ) :
    mergeLeftQStep α lam w Q (-2) - mergeLeftQStep α lam w Q (-1) =
      (1 - lam) * (1 - w) * (Q (-1) - Q 0) + (1 - lam) * (Q (-2) - Q (-1)) +
        lam * (Q (-3) - Q (-2)) := by
  rw [mergeLeftQStep_apply hα hw hV0 Q (-2), mergeLeftQStep_apply hα hw hV0 Q (-1)]
  simp only [show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, ↓reduceIte,
    show (-2 : ℤ) - 1 = -3 by decide]
  ring

/-- Exact `T3` difference identity at `j = -1` for `mergeLeftQStep` (`SM2`). -/
theorem mergeLeftQStep_diff_neg_one {α lam w : ℝ} (hα : α ≠ 0) (hw : w ≠ 0)
    (hV0 : α + 1 - w ≠ 0) (Q : ℤ → ℝ) :
    mergeLeftQStep α lam w Q (-1) - mergeLeftQStep α lam w Q 0 =
      lam * (1 - (1 - w) / (α + 1 - w)) * (Q (-2) - Q (-1)) +
        ((1 - w) * lam + w - ((lam + w) * (1 - w) + lam * w ^ 2) / (α + 1 - w)) *
          (Q (-1) - Q 0) := by
  rw [mergeLeftQStep_apply hα hw hV0 Q (-1), mergeLeftQStep_apply hα hw hV0 Q 0]
  simp only [show (0 : ℤ) ≠ -1 by decide, ↓reduceIte]
  field_simp [hV0]; ring

/-- Exact `T4` difference identity at `j = 0` for `mergeLeftQStep` (`SM2`). -/
theorem mergeLeftQStep_diff_zero {α lam w : ℝ} (hα : α ≠ 0) (hw : w ≠ 0)
    (hV0 : α + 1 - w ≠ 0) (Q : ℤ → ℝ) :
    mergeLeftQStep α lam w Q 0 - mergeLeftQStep α lam w Q 1 =
      (1 - lam) * (Q 0 - Q 1) +
        ((lam + w * (1 - w) * (1 - lam)) / (α + 1 - w)) * (Q (-1) - Q 0) +
        (lam * (1 - w) / (α + 1 - w)) * (Q (-2) - Q (-1)) := by
  rw [mergeLeftQStep_apply hα hw hV0 Q 0, mergeLeftQStep_apply hα hw hV0 Q 1]
  simp only [show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide,
    show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, sub_self]
  field_simp [hV0]; ring

/-- Bulk `T1`/`T5` difference identity for `mergeLeftQStep` outside `{-2, -1, 0}` (`SM2`). -/
theorem mergeLeftQStep_diff_of_notMem {α lam w : ℝ} (hα : α ≠ 0) (hw : w ≠ 0)
    (hV0 : α + 1 - w ≠ 0) (Q : ℤ → ℝ) {j : ℤ} (hj : j ∉ ({-2, -1, 0} : Finset ℤ)) :
    mergeLeftQStep α lam w Q j - mergeLeftQStep α lam w Q (j + 1) =
      (1 - lam) * (Q j - Q (j + 1)) + lam * (Q (j - 1) - Q j) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rw [mergeLeftQStep_apply hα hw hV0 Q j, mergeLeftQStep_apply hα hw hV0 Q (j + 1)]
  simp only [hj.2.1, hj.2.2, show j + 1 ≠ -1 by omega, show j + 1 ≠ 0 by omega,
    ↓reduceIte, add_sub_cancel_right]
  ring

private lemma mergeLeftQStep_tvd_aux {α lam w : ℝ} (hα : 0 < α) (hw0 : 0 < w)
    (hw_le_α : w ≤ α) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Q : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Q) :
    HasBoundedDiscreteTV (mergeLeftQStep α lam w Q) ∧
      discreteTotalVariation (mergeLeftQStep α lam w Q) ≤ discreteTotalVariation Q := by
  have hV0 : 0 < α + 1 - w := by linarith
  obtain ⟨hc21, hc22, hc23, hc31, hc32, hc42, hc43⟩ :=
    mergeLeftQStep_multipliers_nonneg hα hw0.le hw_le_α hw1 hlam0 hlam1
  let Q' := mergeLeftQStep α lam w Q
  let S : Finset ℤ := {-2, -1, 0}
  let A : ℤ → ℝ := fun j ↦ (1 - lam) * |Q (j + 1) - Q j| + lam * |Q j - Q (j - 1)|
  let B : ℤ → ℝ := fun j ↦
    if j = -2 then
      (1 - lam) * (1 - w) * |Q 0 - Q (-1)| + (1 - lam) * |Q (-1) - Q (-2)| +
        lam * |Q (-2) - Q (-3)|
    else if j = -1 then
      lam * (1 - (1 - w) / (α + 1 - w)) * |Q (-1) - Q (-2)| +
        ((1 - w) * lam + w - ((lam + w) * (1 - w) + lam * w ^ 2) / (α + 1 - w)) *
          |Q 0 - Q (-1)|
    else if j = 0 then
      (1 - lam) * |Q 1 - Q 0| +
        ((lam + w * (1 - w) * (1 - lam)) / (α + 1 - w)) * |Q 0 - Q (-1)| +
        (lam * (1 - w) / (α + 1 - w)) * |Q (-1) - Q (-2)|
    else A j
  have hQ_sum : Summable (fun j : ℤ ↦ |Q (j + 1) - Q j|) :=
    (hasBoundedDiscreteTV_iff (u := Q)).mp hTV
  have hQ_shift : Summable (fun j : ℤ ↦ |Q j - Q (j - 1)|) := by
    have hs := (Equiv.subRight (1 : ℤ)).summable_iff.mpr hQ_sum
    simpa only [Function.comp_def, Equiv.subRight_apply, sub_add_cancel] using hs
  have hA_sum : Summable A := (hQ_sum.mul_left (1 - lam)).add (hQ_shift.mul_left lam)
  have hle : ∀ j : ℤ, |Q' (j + 1) - Q' j| ≤ B j := fun j ↦ by
    dsimp only [Q', B]
    by_cases hj2 : j = -2
    · subst hj2; simp only [↓reduceIte]
      rw [show (-2 : ℤ) + 1 = -1 by decide, abs_sub_comm,
        mergeLeftQStep_diff_neg_two hα.ne' hw0.ne' hV0.ne' Q]
      refine (abs_add3_mul_le hc21 hc22 hc23).trans_eq ?_
      rw [abs_sub_comm (Q (-1)) (Q 0), abs_sub_comm (Q (-2)) (Q (-1)),
        abs_sub_comm (Q (-3)) (Q (-2))]
    · by_cases hj1 : j = -1
      · subst hj1; simp only [hj2, ↓reduceIte]
        rw [show (-1 : ℤ) + 1 = 0 by decide, abs_sub_comm,
          mergeLeftQStep_diff_neg_one hα.ne' hw0.ne' hV0.ne' Q]
        refine (abs_add_mul_le hc31 hc32).trans_eq ?_
        rw [abs_sub_comm (Q (-2)) (Q (-1)), abs_sub_comm (Q (-1)) (Q 0)]
      · by_cases hj0 : j = 0
        · subst hj0; simp only [hj2, hj1, ↓reduceIte]
          rw [zero_add, abs_sub_comm, mergeLeftQStep_diff_zero hα.ne' hw0.ne' hV0.ne' Q]
          refine (abs_add3_mul_le hc22 hc42 hc43).trans_eq ?_
          rw [abs_sub_comm (Q 0) (Q 1), abs_sub_comm (Q (-1)) (Q 0),
            abs_sub_comm (Q (-2)) (Q (-1))]
        · simp only [hj2, hj1, hj0, ↓reduceIte, A]
          have hmem : j ∉ S := by
            simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hj2, hj1, hj0⟩
          rw [abs_sub_comm, mergeLeftQStep_diff_of_notMem hα.ne' hw0.ne' hV0.ne' Q hmem]
          refine (abs_add_mul_le hc22 hc23).trans_eq ?_
          rw [abs_sub_comm (Q j) (Q (j + 1)), abs_sub_comm (Q (j - 1)) (Q j)]
  have hEq : ∀ j ∉ S, B j = A j := fun j hj ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    dsimp only [B]; simp only [hj.1, hj.2.1, hj.2.2, ↓reduceIte]
  have hZero : ∑ j ∈ S, (B j - A j) = 0 := by
    have hS : S = {-2, -1, 0} := rfl
    rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide : (-1 : ℤ) ≠ 0)]
    dsimp only [A, B]
    simp only [↓reduceIte, show (-1 : ℤ) ≠ -2 by decide, show (0 : ℤ) ≠ -2 by decide,
      show (0 : ℤ) ≠ -1 by decide, show (-2 : ℤ) + 1 = -1 by decide,
      show (-2 : ℤ) - 1 = -3 by decide, show (-1 : ℤ) + 1 = 0 by decide,
      show (-1 : ℤ) - 1 = -2 by decide, zero_add, zero_sub]
    field_simp [hV0.ne']; ring
  obtain ⟨hb, hle_tsum⟩ := tvd_of_majorant_finset hA_sum hle hEq hZero
  have hA_tsum : ∑' j, A j = discreteTotalVariation Q := by
    dsimp only [A]
    have hts : ∑' j : ℤ, |Q j - Q (j - 1)| = ∑' j : ℤ, |Q (j + 1) - Q j| := by
      have ht := (Equiv.subRight (1 : ℤ)).tsum_eq (fun j : ℤ ↦ |Q (j + 1) - Q j|)
      simpa only [Equiv.subRight_apply, sub_add_cancel] using ht
    rw [(hQ_sum.mul_left (1 - lam)).tsum_add (hQ_shift.mul_left lam), tsum_mul_left,
      tsum_mul_left, hts, discreteTotalVariation_def]
    ring
  exact ⟨hb, hle_tsum.trans_eq hA_tsum⟩

/-- `SM1` Step 2 (summability): `mergeLeftQStep` preserves `HasBoundedDiscreteTV` for `0 < α`,
`0 < w ≤ min α 1`, and `0 ≤ lam ≤ 1`. -/
theorem mergeLeftQStep_hasBoundedDiscreteTV {α lam w : ℝ} (hα : 0 < α) (hw0 : 0 < w)
    (hw_le_α : w ≤ α) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Q : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Q) :
    HasBoundedDiscreteTV (mergeLeftQStep α lam w Q) :=
  (mergeLeftQStep_tvd_aux hα hw0 hw_le_α hw1 hlam0 hlam1 hTV).1

/-- `SM1` Step 2 (TVD bound): `discreteTotalVariation (mergeLeftQStep α lam w Q) ≤
discreteTotalVariation Q` for `0 < α`, `0 < w ≤ min α 1`, and `0 ≤ lam ≤ 1`. -/
theorem discreteTotalVariation_mergeLeftQStep_le {α lam w : ℝ} (hα : 0 < α) (hw0 : 0 < w)
    (hw_le_α : w ≤ α) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Q : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Q) :
    discreteTotalVariation (mergeLeftQStep α lam w Q) ≤ discreteTotalVariation Q :=
  (mergeLeftQStep_tvd_aux hα hw0 hw_le_α hw1 hlam0 hlam1 hTV).2

end QStepTVD

/-! ### 3. `SM1` Step 3 — `Q^n ↦ U^{n+1}` TVD (`SM3`) and Pre-Merged `U^0` -/

section StateRedistributeTVD

private lemma stateRedistribute_mergeLeft_tvd_aux {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {Q : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Q) :
    HasBoundedDiscreteTV (stateRedistribute mergeLeftW (mergeLeftWeight w) Q) ∧
      discreteTotalVariation (stateRedistribute mergeLeftW (mergeLeftWeight w) Q) ≤
        discreteTotalVariation Q := by
  let U := stateRedistribute mergeLeftW (mergeLeftWeight w) Q
  let S : Finset ℤ := {-2, -1}
  let A : ℤ → ℝ := fun j ↦ |Q (j + 1) - Q j|
  let B : ℤ → ℝ := fun j ↦
    if j = -2 then |Q (-1) - Q (-2)| + (1 - w) * |Q 0 - Q (-1)|
    else if j = -1 then w * |Q 0 - Q (-1)|
    else |Q (j + 1) - Q j|
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hle : ∀ j : ℤ, |U (j + 1) - U j| ≤ B j := fun j ↦ by
    dsimp only [U, B]
    by_cases hj2 : j = -2
    · subst hj2; simp only [↓reduceIte]
      rw [show (-2 : ℤ) + 1 = -1 by decide, mergeLeft_stateRedistribute_neg_one,
        mergeLeft_stateRedistribute_of_ne (by decide)]
      rw [show w * Q (-1) + (1 - w) * Q 0 - Q (-2) =
        1 * (Q (-1) - Q (-2)) + (1 - w) * (Q 0 - Q (-1)) by ring]
      exact (abs_add_mul_le zero_le_one h1w).trans_eq (by rw [one_mul])
    · by_cases hj1 : j = -1
      · subst hj1; simp only [hj2, ↓reduceIte]
        rw [show (-1 : ℤ) + 1 = 0 by decide, mergeLeft_stateRedistribute_of_ne (by decide),
          mergeLeft_stateRedistribute_neg_one]
        rw [show Q 0 - (w * Q (-1) + (1 - w) * Q 0) = w * (Q 0 - Q (-1)) by ring, abs_mul,
          abs_of_nonneg hw0]
      · simp only [hj2, hj1, ↓reduceIte,
          mergeLeft_stateRedistribute_of_ne (show j + 1 ≠ -1 by omega),
          mergeLeft_stateRedistribute_of_ne hj1, le_rfl]
  have hEq : ∀ j ∉ S, B j = A j := fun j hj ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    dsimp only [A, B]; simp only [hj.1, hj.2, ↓reduceIte]
  have hZero : ∑ j ∈ S, (B j - A j) = 0 := by
    rw [Finset.sum_pair (by decide : (-2 : ℤ) ≠ -1)]
    dsimp only [A, B]
    simp only [↓reduceIte, show (-1 : ℤ) ≠ -2 by decide,
      show (-2 : ℤ) + 1 = -1 by decide, show (-1 : ℤ) + 1 = 0 by decide]
    ring
  have hres := tvd_of_majorant_finset ((hasBoundedDiscreteTV_iff (u := Q)).mp hTV)
    hle hEq hZero
  simpa only [discreteTotalVariation_def] using hres

/-- `SM1` Step 3 (summability): `stateRedistribute mergeLeftW (mergeLeftWeight w)` preserves
`HasBoundedDiscreteTV` for `0 ≤ w ≤ 1`. -/
theorem stateRedistribute_mergeLeft_hasBoundedDiscreteTV {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {Q : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Q) :
    HasBoundedDiscreteTV (stateRedistribute mergeLeftW (mergeLeftWeight w) Q) :=
  (stateRedistribute_mergeLeft_tvd_aux hw0 hw1 hTV).1

/-- `SM1` Step 3 (TVD bound): `discreteTotalVariation` is non-increasing under
`stateRedistribute mergeLeftW (mergeLeftWeight w)` for `0 ≤ w ≤ 1`. -/
theorem discreteTotalVariation_stateRedistribute_mergeLeft_le {w : ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) {Q : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Q) :
    discreteTotalVariation (stateRedistribute mergeLeftW (mergeLeftWeight w) Q) ≤
      discreteTotalVariation Q :=
  (stateRedistribute_mergeLeft_tvd_aux hw0 hw1 hTV).2

private lemma premergeState_eq_stateRedistribute_premergeQ {α w : ℝ} (hα : 0 < α)
    (hw0 : 0 < w) (hw1 : w ≤ 1) (Uinit : ℤ → ℝ) :
    premergeState mergeLeftW mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) Uinit =
      stateRedistribute mergeLeftW (mergeLeftWeight w) (mergeLeftPremergeQ α w Uinit) := by
  have hV0 : α + 1 - w ≠ 0 := by linarith
  rw [premergeState_def,
    mergeLeftPremergeQ_eq_mergeLeftQSeq_zero (lam := 0) hw0.ne' hV0 Uinit, mergeLeftQSeq_zero]

/-- Summability of discrete total variation for `premergeState` (`0 < α`, `0 < w ≤ 1`). -/
theorem premergeState_hasBoundedDiscreteTV {α w : ℝ} (hα : 0 < α) (hw0 : 0 < w) (hw1 : w ≤ 1)
    {Uinit : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Uinit) :
    HasBoundedDiscreteTV
      (premergeState mergeLeftW mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) Uinit) := by
  rw [premergeState_eq_stateRedistribute_premergeQ hα hw0 hw1]
  exact stateRedistribute_mergeLeft_hasBoundedDiscreteTV hw0.le hw1
    (premerge_hasBoundedDiscreteTV hα hw1 hTV)

/-- `SM1` pre-merging TVD bound in `U`-space by composing Step 1 and Step 3 (`0 < α`, `0 < w ≤ 1`).
-/
theorem discreteTotalVariation_premergeState_le {α w : ℝ} (hα : 0 < α) (hw0 : 0 < w) (hw1 : w ≤ 1)
    {Uinit : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Uinit) :
    discreteTotalVariation
        (premergeState mergeLeftW mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) Uinit) ≤
      discreteTotalVariation Uinit := by
  rw [premergeState_eq_stateRedistribute_premergeQ hα hw0 hw1]
  exact (discreteTotalVariation_stateRedistribute_mergeLeft_le hw0.le hw1
    (premerge_hasBoundedDiscreteTV hα hw1 hTV)).trans
    (discreteTotalVariation_mergeLeftPremergeQ_le hα hw1 hTV)

end StateRedistributeTVD

/-! ### 4. Full Multi-Step `SM1` TVD Theorem and Monotonicity Preservation (`main.tex:507`) -/

section MultiStepTVDAndMonotone

private lemma mergeLeftQSeq_tvd_aux {α lam w : ℝ} (hα : 0 < α) (hw0 : 0 < w)
    (hw_le_α : w ≤ α) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Uinit : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Uinit) (n : ℕ) :
    HasBoundedDiscreteTV (mergeLeftQSeq α lam w Uinit n) ∧
      discreteTotalVariation (mergeLeftQSeq α lam w Uinit n) ≤ discreteTotalVariation Uinit := by
  have hV0 : α + 1 - w ≠ 0 := by linarith
  induction n with
  | zero =>
    rw [← mergeLeftPremergeQ_eq_mergeLeftQSeq_zero (lam := lam) hw0.ne' hV0 Uinit]
    exact ⟨premerge_hasBoundedDiscreteTV hα hw1 hTV,
      discreteTotalVariation_mergeLeftPremergeQ_le hα hw1 hTV⟩
  | succ n ih =>
    rw [mergeLeftQSeq_succ]
    exact ⟨mergeLeftQStep_hasBoundedDiscreteTV hα hw0 hw_le_α hw1 hlam0 hlam1 ih.1,
      (discreteTotalVariation_mergeLeftQStep_le hα hw0 hw_le_α hw1 hlam0 hlam1 ih.1).trans ih.2⟩

/-- **Property 6 / `SM1` Theorem**: 1D left-merging weighted SRD with pre-merging is TVD across
all steps `n : ℕ` for `0 < α`, `0 < w ≤ min α 1`, and `0 ≤ lam ≤ 1`. -/
theorem mergeLeftUSeq_tvd {α lam w : ℝ} (hα : 0 < α) (hw0 : 0 < w)
    (hw_le_α : w ≤ α) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Uinit : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Uinit) (n : ℕ) :
    HasBoundedDiscreteTV (mergeLeftQSeq α lam w Uinit n) ∧
      HasBoundedDiscreteTV (mergeLeftUSeq α lam w Uinit n) ∧
      discreteTotalVariation (mergeLeftUSeq α lam w Uinit (n + 1)) ≤
        discreteTotalVariation (mergeLeftQSeq α lam w Uinit n) ∧
      discreteTotalVariation (mergeLeftQSeq α lam w Uinit (n + 1)) ≤
        discreteTotalVariation (mergeLeftQSeq α lam w Uinit n) ∧
      discreteTotalVariation (mergeLeftUSeq α lam w Uinit n) ≤ discreteTotalVariation Uinit := by
  have hQn := mergeLeftQSeq_tvd_aux hα hw0 hw_le_α hw1 hlam0 hlam1 hTV n
  have hQn1 := mergeLeftQSeq_tvd_aux hα hw0 hw_le_α hw1 hlam0 hlam1 hTV (n + 1)
  have hQ_step : discreteTotalVariation (mergeLeftQSeq α lam w Uinit (n + 1)) ≤
      discreteTotalVariation (mergeLeftQSeq α lam w Uinit n) := by
    rw [mergeLeftQSeq_succ]
    exact discreteTotalVariation_mergeLeftQStep_le hα hw0 hw_le_α hw1 hlam0 hlam1 hQn.1
  have hUn : HasBoundedDiscreteTV (mergeLeftUSeq α lam w Uinit n) ∧
      discreteTotalVariation (mergeLeftUSeq α lam w Uinit n) ≤
        discreteTotalVariation (mergeLeftQSeq α lam w Uinit n) := by
    rw [mergeLeftUSeq_def]
    exact ⟨stateRedistribute_mergeLeft_hasBoundedDiscreteTV hw0.le hw1 hQn.1,
      discreteTotalVariation_stateRedistribute_mergeLeft_le hw0.le hw1 hQn.1⟩
  have hUn1 : discreteTotalVariation (mergeLeftUSeq α lam w Uinit (n + 1)) ≤
      discreteTotalVariation (mergeLeftQSeq α lam w Uinit n) := by
    rw [mergeLeftUSeq_def]
    exact (discreteTotalVariation_stateRedistribute_mergeLeft_le hw0.le hw1 hQn1.1).trans hQ_step
  exact ⟨hQn.1, hUn.1, hUn1, hQ_step, hUn.2.trans hQn.2⟩

/-- Target-one specialization (`αTarget = 1`, `w = α` for `0 < α ≤ 1`, `SM1:13`) of
`mergeLeftUSeq_tvd`. -/
theorem mergeLeftUSeq_tvd_targetOne {α lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {Uinit : ℤ → ℝ} (hTV : HasBoundedDiscreteTV Uinit)
    (n : ℕ) :
    (∀ i j, thresholdRedistWeight mergeLeftW (oneDimCellVol α) 1 i j = mergeLeftWeight α i j) ∧
      HasBoundedDiscreteTV (mergeLeftQSeq α lam α Uinit n) ∧
      HasBoundedDiscreteTV (mergeLeftUSeq α lam α Uinit n) ∧
      discreteTotalVariation (mergeLeftUSeq α lam α Uinit n) ≤ discreteTotalVariation Uinit := by
  have htvd := mergeLeftUSeq_tvd hα0 hα0 le_rfl hα1 hlam0 hlam1 hTV n
  refine ⟨fun i j ↦ ?_, htvd.1, htvd.2.1, htvd.2.2.2.2⟩
  rw [thresholdRedistWeight_mergeLeft_eq, div_one]

/-- Pre-merging preserves monotonicity (`Monotone Uinit`) for `0 < α` and `w ≤ 1`. -/
theorem mergeLeftPremergeQ_monotone {α w : ℝ} (hα : 0 < α) (hw1 : w ≤ 1)
    {Uinit : ℤ → ℝ} (hmono : Monotone Uinit) :
    Monotone (mergeLeftPremergeQ α w Uinit) := by
  have hV0 : 0 < α + 1 - w := by linarith
  have hdiff : ∀ k : ℤ, Uinit k - Uinit (k + 1) ≤ 0 := fun k ↦
    sub_nonpos.mpr (hmono (by omega : k ≤ k + 1))
  refine monotone_of_succ_le fun j ↦ sub_nonpos.mp ?_
  by_cases hj1 : j = -1
  · subst hj1; rw [show (-1 : ℤ) + 1 = 0 by decide, mergeLeftPremergeQ_diff_neg_one hV0.ne']
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hα.le hV0.le) (hdiff (-1))
  · by_cases hj0 : j = 0
    · subst hj0; rw [zero_add, mergeLeftPremergeQ_diff_zero hV0.ne']
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (sub_nonneg.mpr hw1) hV0.le) (hdiff (-1))) (hdiff 0)
    · rw [mergeLeftPremergeQ_apply, mergeLeftPremergeQ_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      exact hdiff j

/-- Pre-merging preserves antitoneness (`Antitone Uinit`) for `0 < α` and `w ≤ 1`. -/
theorem mergeLeftPremergeQ_antitone {α w : ℝ} (hα : 0 < α) (hw1 : w ≤ 1)
    {Uinit : ℤ → ℝ} (hanti : Antitone Uinit) :
    Antitone (mergeLeftPremergeQ α w Uinit) := by
  have hV0 : 0 < α + 1 - w := by linarith
  have hdiff : ∀ k : ℤ, 0 ≤ Uinit k - Uinit (k + 1) := fun k ↦
    sub_nonneg.mpr (hanti (by omega : k ≤ k + 1))
  refine antitone_of_succ_le fun j ↦ sub_nonneg.mp ?_
  by_cases hj1 : j = -1
  · subst hj1; rw [show (-1 : ℤ) + 1 = 0 by decide, mergeLeftPremergeQ_diff_neg_one hV0.ne']
    exact mul_nonneg (div_nonneg hα.le hV0.le) (hdiff (-1))
  · by_cases hj0 : j = 0
    · subst hj0; rw [zero_add, mergeLeftPremergeQ_diff_zero hV0.ne']
      exact add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hw1) hV0.le) (hdiff (-1)))
        (hdiff 0)
    · rw [mergeLeftPremergeQ_apply, mergeLeftPremergeQ_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      exact hdiff j

/-- `mergeLeftQStep` preserves monotonicity (`Monotone Q`) for `0 < α`, `0 < w ≤ min α 1`,
and `0 ≤ lam ≤ 1`. -/
theorem mergeLeftQStep_monotone {α lam w : ℝ} (hα : 0 < α) (hw0 : 0 < w)
    (hw_le_α : w ≤ α) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Q : ℤ → ℝ} (hmono : Monotone Q) :
    Monotone (mergeLeftQStep α lam w Q) := by
  have hV0 : 0 < α + 1 - w := by linarith
  obtain ⟨hc21, hc22, hc23, hc31, hc32, hc42, hc43⟩ :=
    mergeLeftQStep_multipliers_nonneg hα hw0.le hw_le_α hw1 hlam0 hlam1
  have hdiff : ∀ k : ℤ, Q k - Q (k + 1) ≤ 0 := fun k ↦
    sub_nonpos.mpr (hmono (by omega : k ≤ k + 1))
  refine monotone_of_succ_le fun j ↦ sub_nonpos.mp ?_
  by_cases hj2 : j = -2
  · subst hj2; rw [show (-2 : ℤ) + 1 = -1 by decide,
      mergeLeftQStep_diff_neg_two hα.ne' hw0.ne' hV0.ne']
    exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc21 (hdiff (-1)))
      (mul_nonpos_of_nonneg_of_nonpos hc22 (hdiff (-2))))
      (mul_nonpos_of_nonneg_of_nonpos hc23 (hdiff (-3)))
  · by_cases hj1 : j = -1
    · subst hj1; rw [show (-1 : ℤ) + 1 = 0 by decide,
        mergeLeftQStep_diff_neg_one hα.ne' hw0.ne' hV0.ne']
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc31 (hdiff (-2)))
        (mul_nonpos_of_nonneg_of_nonpos hc32 (hdiff (-1)))
    · by_cases hj0 : j = 0
      · subst hj0; rw [zero_add, mergeLeftQStep_diff_zero hα.ne' hw0.ne' hV0.ne']
        exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc22 (hdiff 0))
          (mul_nonpos_of_nonneg_of_nonpos hc42 (hdiff (-1))))
          (mul_nonpos_of_nonneg_of_nonpos hc43 (hdiff (-2)))
      · have hmem : j ∉ ({-2, -1, 0} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hj2, hj1, hj0⟩
        rw [mergeLeftQStep_diff_of_notMem hα.ne' hw0.ne' hV0.ne' Q hmem]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc22 (hdiff j))
          (mul_nonpos_of_nonneg_of_nonpos hc23 (by simpa [sub_add_cancel] using hdiff (j - 1)))

/-- `mergeLeftQStep` preserves antitoneness (`Antitone Q`) for `0 < α`, `0 < w ≤ min α 1`,
and `0 ≤ lam ≤ 1`. -/
theorem mergeLeftQStep_antitone {α lam w : ℝ} (hα : 0 < α) (hw0 : 0 < w)
    (hw_le_α : w ≤ α) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Q : ℤ → ℝ} (hanti : Antitone Q) :
    Antitone (mergeLeftQStep α lam w Q) := by
  have hV0 : 0 < α + 1 - w := by linarith
  obtain ⟨hc21, hc22, hc23, hc31, hc32, hc42, hc43⟩ :=
    mergeLeftQStep_multipliers_nonneg hα hw0.le hw_le_α hw1 hlam0 hlam1
  have hdiff : ∀ k : ℤ, 0 ≤ Q k - Q (k + 1) := fun k ↦
    sub_nonneg.mpr (hanti (by omega : k ≤ k + 1))
  refine antitone_of_succ_le fun j ↦ sub_nonneg.mp ?_
  by_cases hj2 : j = -2
  · subst hj2; rw [show (-2 : ℤ) + 1 = -1 by decide,
      mergeLeftQStep_diff_neg_two hα.ne' hw0.ne' hV0.ne']
    exact add_nonneg (add_nonneg (mul_nonneg hc21 (hdiff (-1))) (mul_nonneg hc22 (hdiff (-2))))
      (mul_nonneg hc23 (hdiff (-3)))
  · by_cases hj1 : j = -1
    · subst hj1; rw [show (-1 : ℤ) + 1 = 0 by decide,
        mergeLeftQStep_diff_neg_one hα.ne' hw0.ne' hV0.ne']
      exact add_nonneg (mul_nonneg hc31 (hdiff (-2))) (mul_nonneg hc32 (hdiff (-1)))
    · by_cases hj0 : j = 0
      · subst hj0; rw [zero_add, mergeLeftQStep_diff_zero hα.ne' hw0.ne' hV0.ne']
        exact add_nonneg (add_nonneg (mul_nonneg hc22 (hdiff 0)) (mul_nonneg hc42 (hdiff (-1))))
          (mul_nonneg hc43 (hdiff (-2)))
      · have hmem : j ∉ ({-2, -1, 0} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hj2, hj1, hj0⟩
        rw [mergeLeftQStep_diff_of_notMem hα.ne' hw0.ne' hV0.ne' Q hmem]
        exact add_nonneg (mul_nonneg hc22 (hdiff j))
          (mul_nonneg hc23 (by simpa [sub_add_cancel] using hdiff (j - 1)))

/-- `stateRedistribute mergeLeftW (mergeLeftWeight w)` preserves monotonicity (`Monotone Q`) for
`0 ≤ w ≤ 1`. -/
theorem stateRedistribute_mergeLeft_monotone {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {Q : ℤ → ℝ} (hmono : Monotone Q) :
    Monotone (stateRedistribute mergeLeftW (mergeLeftWeight w) Q) := by
  refine monotone_of_succ_le fun j ↦ ?_
  by_cases hj2 : j = -2
  · subst hj2; rw [show (-2 : ℤ) + 1 = -1 by decide, mergeLeft_stateRedistribute_of_ne (by decide),
      mergeLeft_stateRedistribute_neg_one]
    have h1 := hmono (by decide : (-2 : ℤ) ≤ -1)
    have h2 := hmono (by decide : (-1 : ℤ) ≤ 0)
    nlinarith [sub_nonneg.mpr hw1]
  · by_cases hj1 : j = -1
    · subst hj1; rw [show (-1 : ℤ) + 1 = 0 by decide, mergeLeft_stateRedistribute_neg_one,
        mergeLeft_stateRedistribute_of_ne (by decide)]
      have h2 := hmono (by decide : (-1 : ℤ) ≤ 0)
      nlinarith [hw0]
    · rw [mergeLeft_stateRedistribute_of_ne hj1,
        mergeLeft_stateRedistribute_of_ne (show j + 1 ≠ -1 by omega)]
      exact hmono (by omega)

/-- `stateRedistribute mergeLeftW (mergeLeftWeight w)` preserves antitoneness (`Antitone Q`) for
`0 ≤ w ≤ 1`. -/
theorem stateRedistribute_mergeLeft_antitone {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {Q : ℤ → ℝ} (hanti : Antitone Q) :
    Antitone (stateRedistribute mergeLeftW (mergeLeftWeight w) Q) := by
  refine antitone_of_succ_le fun j ↦ ?_
  by_cases hj2 : j = -2
  · subst hj2; rw [show (-2 : ℤ) + 1 = -1 by decide, mergeLeft_stateRedistribute_neg_one,
      mergeLeft_stateRedistribute_of_ne (by decide)]
    have h1 := hanti (by decide : (-2 : ℤ) ≤ -1)
    have h2 := hanti (by decide : (-1 : ℤ) ≤ 0)
    nlinarith [sub_nonneg.mpr hw1]
  · by_cases hj1 : j = -1
    · subst hj1; rw [show (-1 : ℤ) + 1 = 0 by decide, mergeLeft_stateRedistribute_neg_one,
        mergeLeft_stateRedistribute_of_ne (by decide)]
      have h2 := hanti (by decide : (-1 : ℤ) ≤ 0)
      nlinarith [hw0]
    · rw [mergeLeft_stateRedistribute_of_ne hj1,
        mergeLeft_stateRedistribute_of_ne (show j + 1 ≠ -1 by omega)]
      exact hanti (by omega)

/-- Step-by-step monotonicity preservation (`main.tex:507`): if `Monotone Uinit`, then both
`mergeLeftQSeq α lam w Uinit n` and `mergeLeftUSeq α lam w Uinit n` are monotone for all `n : ℕ`.
-/
theorem mergeLeftUSeq_monotone {α lam w : ℝ} (hα : 0 < α) (hw0 : 0 < w)
    (hw_le_α : w ≤ α) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Uinit : ℤ → ℝ} (hmono : Monotone Uinit) (n : ℕ) :
    Monotone (mergeLeftQSeq α lam w Uinit n) ∧ Monotone (mergeLeftUSeq α lam w Uinit n) := by
  have hV0 : α + 1 - w ≠ 0 := by linarith
  have hQ : Monotone (mergeLeftQSeq α lam w Uinit n) := by
    induction n with
    | zero =>
      rw [← mergeLeftPremergeQ_eq_mergeLeftQSeq_zero (lam := lam) hw0.ne' hV0 Uinit]
      exact mergeLeftPremergeQ_monotone hα hw1 hmono
    | succ n ih =>
      rw [mergeLeftQSeq_succ]
      exact mergeLeftQStep_monotone hα hw0 hw_le_α hw1 hlam0 hlam1 ih
  exact ⟨hQ, by rw [mergeLeftUSeq_def]; exact stateRedistribute_mergeLeft_monotone hw0.le hw1 hQ⟩

/-- Step-by-step antitoneness preservation: if `Antitone Uinit`, then both `mergeLeftQSeq` and
`mergeLeftUSeq` are antitone for all `n : ℕ`. -/
theorem mergeLeftUSeq_antitone {α lam w : ℝ} (hα : 0 < α) (hw0 : 0 < w)
    (hw_le_α : w ≤ α) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Uinit : ℤ → ℝ} (hanti : Antitone Uinit) (n : ℕ) :
    Antitone (mergeLeftQSeq α lam w Uinit n) ∧ Antitone (mergeLeftUSeq α lam w Uinit n) := by
  have hV0 : α + 1 - w ≠ 0 := by linarith
  have hQ : Antitone (mergeLeftQSeq α lam w Uinit n) := by
    induction n with
    | zero =>
      rw [← mergeLeftPremergeQ_eq_mergeLeftQSeq_zero (lam := lam) hw0.ne' hV0 Uinit]
      exact mergeLeftPremergeQ_antitone hα hw1 hanti
    | succ n ih =>
      rw [mergeLeftQSeq_succ]
      exact mergeLeftQStep_antitone hα hw0 hw_le_α hw1 hlam0 hlam1 ih
  exact ⟨hQ, by rw [mergeLeftUSeq_def]; exact stateRedistribute_mergeLeft_antitone hw0.le hw1 hQ⟩

/-- Connection to `OperatorSplitting.discreteTotalVariation_unitStep`: on the discrete Heaviside
step (`TV = 1`), `mergeLeftUSeq` preserves monotonicity, `[0, 1]` bounds, and `TV ≤ 1` for all
`n : ℕ` whenever `0 < α`, `0 < w ≤ min α 1`, and `0 ≤ lam ≤ 1`. -/
theorem mergeLeftUSeq_unitStep_monotone_tvd {α lam w : ℝ} (hα : 0 < α) (hw0 : 0 < w)
    (hw_le_α : w ≤ α) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let Uinit : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    HasBoundedDiscreteTV Uinit ∧ discreteTotalVariation Uinit = 1 ∧
      ∀ n : ℕ,
        Monotone (mergeLeftUSeq α lam w Uinit n) ∧
          (∀ j, mergeLeftUSeq α lam w Uinit n j ∈ Set.Icc 0 1) ∧
          HasBoundedDiscreteTV (mergeLeftUSeq α lam w Uinit n) ∧
          discreteTotalVariation (mergeLeftUSeq α lam w Uinit n) ≤ 1 := by
  dsimp only
  let Uinit : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
  have hTV : HasBoundedDiscreteTV Uinit := hasBoundedDiscreteTV_unitStep
  have hTV1 : discreteTotalVariation Uinit = 1 := discreteTotalVariation_unitStep
  have hmono : Monotone Uinit := fun a b hab ↦ by
    dsimp only [Uinit]; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  have hIcc : ∀ j, Uinit j ∈ Set.Icc 0 1 := fun j ↦ by
    dsimp only [Uinit]; split_ifs <;> norm_num
  refine ⟨hTV, hTV1, fun n ↦ ?_⟩
  have hm := (mergeLeftUSeq_monotone hα hw0 hw_le_α hw1 hlam0 hlam1 hmono n).2
  have htvd := mergeLeftUSeq_tvd hα hw0 hw_le_α hw1 hlam0 hlam1 hTV n
  exact ⟨hm, fun j ↦ (mergeLeftUSeq_mem_Icc hα hw0 hw_le_α hw1 hlam0 hlam1 hIcc n j).2,
    htvd.2.1, htvd.2.2.2.2.trans_eq hTV1⟩

end MultiStepTVDAndMonotone

/-! ### 5. Section 2 `Fig. 1` and `SM1` Remark Witnesses (`main.tex:228–249`, `SM1:16`) -/

section Fig1AndRemarkWitnesses

private lemma mergeLeftUSeq_unitStep_le_neg_two {α lam w : ℝ} (hα : 0 < α) (hw0 : 0 < w)
    (hw1 : w ≤ 1) (n : ℕ) {j : ℤ} (hj : j ≤ -2) :
    mergeLeftQSeq α lam w (fun k : ℤ ↦ if 0 ≤ k then 1 else 0) n j = 0 := by
  have hV0 : α + 1 - w ≠ 0 := by linarith
  induction n generalizing j with
  | zero =>
    rw [← mergeLeftPremergeQ_eq_mergeLeftQSeq_zero (lam := lam) hw0.ne' hV0,
      mergeLeftPremergeQ_apply]
    simp only [show j ≠ 0 by omega, show ¬ (0 ≤ j) by omega, ↓reduceIte]
  | succ n ih =>
    rw [mergeLeftQSeq_succ, mergeLeftQStep_apply hα.ne' hw0.ne' hV0]
    simp only [show j ≠ -1 by omega, show j ≠ 0 by omega, ↓reduceIte,
      ih hj, ih (by omega : j - 1 ≤ -2), mul_zero, add_zero]

/-- Original SRD (`w = 1 / 2`) preserves `[lo, hi]` for all `n, j` when `0 ≤ lam ≤ 1 / 3`
(`main.tex:225, 248`). -/
theorem mergeLeftUSeq_mem_Icc_origSRD {α lam lo hi : ℝ} (hα : 0 < α)
    (hlam0 : 0 ≤ lam) (hlam_third : lam ≤ 1 / 3) {Uinit : ℤ → ℝ}
    (hU : ∀ j, Uinit j ∈ Set.Icc lo hi) (n : ℕ) (j : ℤ) :
    mergeLeftQSeq α lam (1 / 2) Uinit n j ∈ Set.Icc lo hi ∧
      mergeLeftUSeq α lam (1 / 2) Uinit n j ∈ Set.Icc lo hi := by
  have hV0 : 0 < α + 1 - (1 / 2 : ℝ) := by linarith
  have hQ0 : ∀ k, mergeLeftQSeq α lam (1 / 2) Uinit 0 k ∈ Set.Icc lo hi := fun k ↦ by
    rw [← mergeLeftPremergeQ_eq_mergeLeftQSeq_zero (by norm_num) hV0.ne', mergeLeftPremergeQ_apply]
    split_ifs
    · have hlo1 := mul_le_mul_of_nonneg_left (hU (-1)).1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)
      have hlo2 := mul_le_mul_of_nonneg_left (hU 0).1 hα.le
      have hhi1 := mul_le_mul_of_nonneg_left (hU (-1)).2 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)
      have hhi2 := mul_le_mul_of_nonneg_left (hU 0).2 hα.le
      exact ⟨(le_div_iff₀ hV0).mpr (by linarith), (div_le_iff₀ hV0).mpr (by linarith)⟩
    · exact hU k
  have hQn : ∀ m : ℕ, ∀ k : ℤ, mergeLeftQSeq α lam (1 / 2) Uinit m k ∈ Set.Icc lo hi := by
    intro m; induction m with
    | zero => exact hQ0
    | succ m ih =>
      intro k; rw [mergeLeftQSeq_succ]
      exact mergeLeftQStep_mem_Icc_origSRD hα hlam0 hlam_third ih k
  refine ⟨hQn n j, ?_⟩
  rw [mergeLeftUSeq_def]
  by_cases hj1 : j = -1
  · subst hj1; rw [mergeLeft_stateRedistribute_neg_one]
    have h1 := hQn n (-1); have h2 := hQn n 0
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · rw [mergeLeft_stateRedistribute_of_ne hj1]; exact hQn n j

/-- Exact rational undershoots for original SRD (`w = 1 / 2`, `α = 1 / 5`, `lam = 9 / 10`) on the
Heaviside step (`main.tex:246–248`): `-9 / 98`, `-23 / 490`, `-1829 / 120050` at steps `1, 2, 3`.
-/
theorem oneDimFig1_origSRD_undershoots :
    let Uinit : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    HasBoundedDiscreteTV Uinit ∧ discreteTotalVariation Uinit = 1 ∧
      mergeLeftUSeq (1 / 5) (9 / 10) (1 / 2) Uinit 1 0 = -9 / 98 ∧
      mergeLeftUSeq (1 / 5) (9 / 10) (1 / 2) Uinit 1 0 < 0 ∧
      mergeLeftUSeq (1 / 5) (9 / 10) (1 / 2) Uinit 2 1 = -23 / 490 ∧
      mergeLeftUSeq (1 / 5) (9 / 10) (1 / 2) Uinit 2 1 < 0 ∧
      mergeLeftUSeq (1 / 5) (9 / 10) (1 / 2) Uinit 3 0 = -1829 / 120050 ∧
      mergeLeftUSeq (1 / 5) (9 / 10) (1 / 2) Uinit 3 0 < 0 := by
  dsimp only
  let Uinit : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
  let Q := mergeLeftQSeq (1 / 5 : ℝ) (9 / 10) (1 / 2) Uinit
  have hQneg2 : ∀ n, Q n (-2) = 0 := fun n ↦
    mergeLeftUSeq_unitStep_le_neg_two (by norm_num) (by norm_num) (by norm_num) n le_rfl
  have hQ0_m1 : Q 0 (-1) = 0 := by
    dsimp only [Q]
    rw [← mergeLeftPremergeQ_eq_mergeLeftQSeq_zero (by norm_num) (by norm_num),
      mergeLeftPremergeQ_apply]
    simp [Uinit]
  have hQ0_0 : Q 0 0 = 2 / 7 := by
    dsimp only [Q]
    rw [← mergeLeftPremergeQ_eq_mergeLeftQSeq_zero (by norm_num) (by norm_num),
      mergeLeftPremergeQ_apply]
    simp [Uinit]; norm_num
  have hQ0_1 : Q 0 1 = 1 := by
    dsimp only [Q]
    rw [← mergeLeftPremergeQ_eq_mergeLeftQSeq_zero (by norm_num) (by norm_num),
      mergeLeftPremergeQ_apply]
    simp [Uinit]
  have hQ1_m1 : Q 1 (-1) = 1 / 70 := by
    dsimp only [Q]; rw [mergeLeftQSeq_succ, mergeLeftQStep_apply (by norm_num) (by norm_num)
      (by norm_num)]
    simp only [↓reduceIte]; change (9 / 10 : ℝ) * Q 0 (-2) + (1 - 9 / 10) * (1 / 2) * Q 0 (-1) +
      (1 - 9 / 10) * (1 - 1 / 2) * Q 0 0 = 1 / 70
    rw [hQneg2 0, hQ0_m1, hQ0_0]; norm_num
  have hQ1_0 : Q 1 0 = -9 / 98 := by
    dsimp only [Q]; rw [mergeLeftQSeq_succ, mergeLeftQStep_apply (by norm_num) (by norm_num)
      (by norm_num)]
    simp only [show (0 : ℤ) ≠ -1 by decide, ↓reduceIte]
    change ((1 - 1 / 2 : ℝ) * (9 / 10) * Q 0 (-2) +
      (1 / 2 - (1 / 2) ^ 2 + (1 / 2) ^ 2 * (9 / 10)) * Q 0 (-1) +
      ((1 - 1 / 2) ^ 2 * (1 - 9 / 10) + 1 / 5 - 1 / 2 * (9 / 10)) * Q 0 0) /
      (1 / 5 + 1 - 1 / 2) = -9 / 98
    rw [hQneg2 0, hQ0_m1, hQ0_0]; norm_num
  have hQ1_1 : Q 1 1 = 5 / 14 := by
    dsimp only [Q]; rw [mergeLeftQSeq_succ, mergeLeftQStep_apply (by norm_num) (by norm_num)
      (by norm_num)]
    simp only [show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, sub_self]
    change (1 - 9 / 10 : ℝ) * Q 0 1 + (9 / 10) * Q 0 0 = 5 / 14
    rw [hQ0_1, hQ0_0]; norm_num
  have hQ2_m1 : Q 2 (-1) = -19 / 4900 := by
    dsimp only [Q]; rw [mergeLeftQSeq_succ, mergeLeftQStep_apply (by norm_num) (by norm_num)
      (by norm_num)]
    simp only [↓reduceIte]; change (9 / 10 : ℝ) * Q 1 (-2) + (1 - 9 / 10) * (1 / 2) * Q 1 (-1) +
      (1 - 9 / 10) * (1 - 1 / 2) * Q 1 0 = -19 / 4900
    rw [hQneg2 1, hQ1_m1, hQ1_0]; norm_num
  have hQ2_0 : Q 2 0 = 269 / 6860 := by
    dsimp only [Q]; rw [mergeLeftQSeq_succ, mergeLeftQStep_apply (by norm_num) (by norm_num)
      (by norm_num)]
    simp only [show (0 : ℤ) ≠ -1 by decide, ↓reduceIte]
    change ((1 - 1 / 2 : ℝ) * (9 / 10) * Q 1 (-2) +
      (1 / 2 - (1 / 2) ^ 2 + (1 / 2) ^ 2 * (9 / 10)) * Q 1 (-1) +
      ((1 - 1 / 2) ^ 2 * (1 - 9 / 10) + 1 / 5 - 1 / 2 * (9 / 10)) * Q 1 0) /
      (1 / 5 + 1 - 1 / 2) = 269 / 6860
    rw [hQneg2 1, hQ1_m1, hQ1_0]; norm_num
  have hQ2_1 : Q 2 1 = -23 / 490 := by
    dsimp only [Q]; rw [mergeLeftQSeq_succ, mergeLeftQStep_apply (by norm_num) (by norm_num)
      (by norm_num)]
    simp only [show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, sub_self]
    change (1 - 9 / 10 : ℝ) * Q 1 1 + (9 / 10) * Q 1 0 = -23 / 490
    rw [hQ1_1, hQ1_0]; norm_num
  have hQ3_0 : Q 3 0 = -1829 / 120050 := by
    dsimp only [Q]; rw [mergeLeftQSeq_succ, mergeLeftQStep_apply (by norm_num) (by norm_num)
      (by norm_num)]
    simp only [show (0 : ℤ) ≠ -1 by decide, ↓reduceIte]
    change ((1 - 1 / 2 : ℝ) * (9 / 10) * Q 2 (-2) +
      (1 / 2 - (1 / 2) ^ 2 + (1 / 2) ^ 2 * (9 / 10)) * Q 2 (-1) +
      ((1 - 1 / 2) ^ 2 * (1 - 9 / 10) + 1 / 5 - 1 / 2 * (9 / 10)) * Q 2 0) /
      (1 / 5 + 1 - 1 / 2) = -1829 / 120050
    rw [hQneg2 2, hQ2_m1, hQ2_0]; norm_num
  have hU1 : mergeLeftUSeq (1 / 5) (9 / 10) (1 / 2) Uinit 1 0 = -9 / 98 := by
    rw [mergeLeftUSeq_def, mergeLeft_stateRedistribute_of_ne (by decide)]; exact hQ1_0
  have hU2 : mergeLeftUSeq (1 / 5) (9 / 10) (1 / 2) Uinit 2 1 = -23 / 490 := by
    rw [mergeLeftUSeq_def, mergeLeft_stateRedistribute_of_ne (by decide)]; exact hQ2_1
  have hU3 : mergeLeftUSeq (1 / 5) (9 / 10) (1 / 2) Uinit 3 0 = -1829 / 120050 := by
    rw [mergeLeftUSeq_def, mergeLeft_stateRedistribute_of_ne (by decide)]; exact hQ3_0
  refine ⟨hasBoundedDiscreteTV_unitStep, discreteTotalVariation_unitStep,
    hU1, by linarith, hU2, by linarith, hU3, by linarith⟩

/-- `Fig. 1` (`main.tex:248`) monotone `λ = 0.3` original-SRD run (`w = 1 / 2`, `α = 1 / 5`):
stays in `[0, 1]` for all `n, j`. -/
theorem oneDimFig1_origSRD_cfl03_monotone :
    let Uinit : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    HasBoundedDiscreteTV Uinit ∧ discreteTotalVariation Uinit = 1 ∧
      ∀ (n : ℕ) (j : ℤ),
        mergeLeftQSeq (1 / 5) (3 / 10) (1 / 2) Uinit n j ∈ Set.Icc 0 1 ∧
          mergeLeftUSeq (1 / 5) (3 / 10) (1 / 2) Uinit n j ∈ Set.Icc 0 1 := by
  dsimp only
  let Uinit : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
  have hU : ∀ j, Uinit j ∈ Set.Icc 0 1 := fun j ↦ by dsimp only [Uinit]; split_ifs <;> norm_num
  exact ⟨hasBoundedDiscreteTV_unitStep, discreteTotalVariation_unitStep,
    mergeLeftUSeq_mem_Icc_origSRD (by norm_num) (by norm_num) (by norm_num) hU⟩

/-- `Fig. 1` (`main.tex:246–248`) monotone-weights `λ = 0.9` run (`w = α = 1 / 5`): stays in
`[0, 1]`, preserves monotonicity, and satisfies `discreteTotalVariation ... ≤ 1` for all `n : ℕ`.
-/
theorem oneDimFig1_monotoneWeights_cfl09_tvd :
    let Uinit : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    HasBoundedDiscreteTV Uinit ∧ discreteTotalVariation Uinit = 1 ∧
      ∀ n : ℕ,
        (∀ j, mergeLeftUSeq (1 / 5) (9 / 10) (1 / 5) Uinit n j ∈ Set.Icc 0 1) ∧
          Monotone (mergeLeftUSeq (1 / 5) (9 / 10) (1 / 5) Uinit n) ∧
          HasBoundedDiscreteTV (mergeLeftUSeq (1 / 5) (9 / 10) (1 / 5) Uinit n) ∧
          discreteTotalVariation (mergeLeftUSeq (1 / 5) (9 / 10) (1 / 5) Uinit n) ≤ 1 := by
  dsimp only
  obtain ⟨hTV, hTV1, h⟩ := mergeLeftUSeq_unitStep_monotone_tvd (α := 1 / 5) (lam := 9 / 10)
    (w := 1 / 5) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hTV, hTV1, fun n ↦
    ⟨(h n).2.1, (h n).1, (h n).2.2.1, (h n).2.2.2⟩⟩

/-- `SM1` Remark (`SM1:16`) witness: without pre-merging, `mergeLeftUStep (1 / 5) (9 / 10) (1 / 5)`
on the unit step produces undershoots (`-7 / 10` at `0`, `-14 / 25` at `-1`) and increases discrete
total variation from `1` to `12 / 5`. -/
theorem oneDim_noPremerge_not_tvd :
    let Uinit : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    let Unext := mergeLeftUStep (1 / 5) (9 / 10) (1 / 5) Uinit
    HasBoundedDiscreteTV Uinit ∧ discreteTotalVariation Uinit = 1 ∧
      Unext 0 = -7 / 10 ∧ Unext 0 < 0 ∧
      Unext (-1) = -14 / 25 ∧ Unext (-1) < 0 ∧
      HasBoundedDiscreteTV Unext ∧
      discreteTotalVariation Unext = 12 / 5 ∧
      1 < discreteTotalVariation Unext := by
  dsimp only
  let Uinit : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
  let Unext := mergeLeftUStep (1 / 5) (9 / 10) (1 / 5) Uinit
  have hsimple := mergeLeft_simple_eq (α := 1 / 5) (lam := 9 / 10) (w := 1 / 5)
    (by norm_num) (by norm_num) Uinit
  have h0 : Unext 0 = -7 / 10 := by
    dsimp only [Unext]; rw [hsimple.1]; simp [Uinit]; norm_num
  have hm1 : Unext (-1) = -14 / 25 := by
    dsimp only [Unext]; rw [hsimple.2]; simp [Uinit]; norm_num
  have hother : ∀ {j : ℤ}, j ≠ 0 → j ≠ -1 →
      Unext j = (1 - 9 / 10) * Uinit j + (9 / 10) * Uinit (j - 1) := fun hj0 hj1 ↦ by
    dsimp only [Unext]
    rw [mergeLeftUStep_def, mergeLeft_stateRedistribute_of_ne hj1,
      mergeLeft_neighborhoodAvg_of_ne hj0 hj1, oneDimUpwindUpdate_of_ne Uinit hj0]
  have hle_m2 : ∀ {j : ℤ}, j ≤ -2 → Unext j = 0 := fun {j} hj ↦ by
    have hj0 : Uinit j = 0 := by dsimp only [Uinit]; split_ifs <;> [omega; rfl]
    have hj1 : Uinit (j - 1) = 0 := by dsimp only [Uinit]; split_ifs <;> [omega; rfl]
    rw [hother (by omega) (by omega), hj0, hj1]; norm_num
  have hge_1 : ∀ {j : ℤ}, 1 ≤ j → Unext j = 1 := fun {j} hj ↦ by
    have hj0 : Uinit j = 1 := by dsimp only [Uinit]; split_ifs <;> [rfl; omega]
    have hj1 : Uinit (j - 1) = 1 := by dsimp only [Uinit]; split_ifs <;> [rfl; omega]
    rw [hother (by omega) (by omega), hj0, hj1]; norm_num
  have hsupp : ∀ j ∉ ({-2, -1, 0} : Finset ℤ), |Unext (j + 1) - Unext j| = 0 := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hcase : j ≤ -3 ∨ 1 ≤ j := by omega
    rcases hcase with hj3 | hj1
    · rw [hle_m2 (by omega : j + 1 ≤ -2), hle_m2 (by omega : j ≤ -2)]; norm_num
    · rw [hge_1 (by omega : 1 ≤ j + 1), hge_1 hj1]; norm_num
  have hUnext_sum : HasBoundedDiscreteTV Unext :=
    (hasBoundedDiscreteTV_iff (u := Unext)).mpr (summable_of_ne_finset_zero hsupp)
  have hUnext_tv : discreteTotalVariation Unext = 12 / 5 := by
    rw [discreteTotalVariation_def, tsum_eq_sum (s := {-2, -1, 0}) hsupp,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide : (-1 : ℤ) ≠ 0)]
    simp only [show (-2 : ℤ) + 1 = -1 by decide, show (-1 : ℤ) + 1 = 0 by decide, zero_add]
    rw [hle_m2 le_rfl, hm1, h0, hge_1 le_rfl]; norm_num
  refine ⟨hasBoundedDiscreteTV_unitStep, discreteTotalVariation_unitStep,
    h0, by linarith, hm1, by linarith, hUnext_sum, hUnext_tv, by linarith⟩

end Fig1AndRemarkWitnesses

end Papers.arxiv_2308_16332
