module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03962.BlockDesignScheme

import Mathlib.Tactic.FinCases

/-!
# Example 1: Incidence and Stochastic Matrices of `(4, 2)`-Subset Selection

This module formalizes Example 1 of `block.tex`:
the explicit `4 × 6` `{0, 1}` incidence matrix `ex42Matrix` (`\eqref{eq:42cbd}`) of the
`(4, 2)`-complete block design, its incidence structure `(Fin 4, Ex42Block)`, the explicit
isomorphism `ex42IsoHammingWeightVec` to `(Fin 4, HammingWeightVec (Fin 4) 2)`, and the
row-stochastic `(4, 2, ε)`-subset selection matrix `ex42StochasticMatrix ε` (`\eqref{eq:42ss}`)
together with its privacy, unbiasedness, worst-case $\ell_2^2$ risk, and communication cost.

## Main declarations

- `Papers.arxiv_2307_03962.ex42Matrix`, `Papers.arxiv_2307_03962.Ex42Block`,
  `Papers.arxiv_2307_03962.ex42IsoHammingWeightVec`: concrete `(4, 2)`-complete block design
  incidence matrix (`eq:42cbd`) and isomorphism to `HammingWeightVec (Fin 4) 2`.
- `Papers.arxiv_2307_03962.ex42StochasticMatrix`,
  `Papers.arxiv_2307_03962.isNoSharedLDP_ex42StochasticMatrix`,
  `Papers.arxiv_2307_03962.noSharedSchemeLoss_ex42StochasticMatrix_explicit`,
  `Papers.arxiv_2307_03962.commCost_ex42StochasticMatrix`: explicit `(4, 2, ε)`-SS stochastic
  matrix (`eq:42ss`), risk, and $\log_2 6$ communication cost.

## Source correspondence

From `block.tex`:

- Example `\label{ex:42ss}` (`block.tex:144-173`, `\eqref{eq:42cbd}` and `\eqref{eq:42ss}`):
  `Papers.arxiv_2307_03962.ex42Matrix`, `Papers.arxiv_2307_03962.Ex42Block`,
  `Papers.arxiv_2307_03962.ex42IsoHammingWeightVec`,
  `Papers.arxiv_2307_03962.ex42StochasticMatrix`,
  `Papers.arxiv_2307_03962.noSharedSchemeLoss_ex42StochasticMatrix_explicit`,
  `Papers.arxiv_2307_03962.commCost_ex42StochasticMatrix`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_03962

open InformationTheory ProbabilityTheory Configuration

/-! ### Example 1: Incidence and stochastic matrices of `(4, 2)`-SS -/

section ExampleFourTwoSS

/-- Incidence matrix `M` of the `(4, 2)`-complete block design from Example 1 (`eq:42cbd`). -/
@[expose] def ex42Matrix : Matrix (Fin 4) (Fin 6) ℝ :=
  ![![1, 1, 1, 0, 0, 0],
    ![1, 0, 0, 1, 1, 0],
    ![0, 1, 0, 1, 0, 1],
    ![0, 0, 1, 0, 1, 1]]

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42Matrix`. -/
lemma ex42Matrix_def :
    ex42Matrix =
      ![![1, 1, 1, 0, 0, 0],
        ![1, 0, 0, 1, 1, 0],
        ![0, 1, 0, 1, 0, 1],
        ![0, 0, 1, 0, 1, 1]] := rfl

private def ex42Bit (x : Fin 4) (j : Fin 6) : Bool :=
  match x with
  | 0 => j = 0 || j = 1 || j = 2
  | 1 => j = 0 || j = 3 || j = 4
  | 2 => j = 1 || j = 3 || j = 5
  | 3 => j = 2 || j = 4 || j = 5

private lemma ex42Matrix_eq_ite (x : Fin 4) (j : Fin 6) :
    ex42Matrix x j = if ex42Bit x j then 1 else 0 := by
  fin_cases x <;> fin_cases j <;> norm_num [ex42Matrix_def, ex42Bit]

/-- Block type wrapping `Fin 6` for the `(4, 2)`-complete block design incidence matrix
`ex42Matrix`. -/
@[ext]
structure Ex42Block where
  /-- Column index in `Fin 6` indexing the blocks of `ex42Matrix`. -/
  col : Fin 6
  deriving DecidableEq

/-- Canonical equivalence between `Ex42Block` and `Fin 6`. -/
@[expose] def ex42BlockEquiv : Ex42Block ≃ Fin 6 :=
  ⟨Ex42Block.col, Ex42Block.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `ex42BlockEquiv`. -/
@[simp]
lemma ex42BlockEquiv_apply (b : Ex42Block) : ex42BlockEquiv b = b.col := rfl

/-- Inverse evaluation of `ex42BlockEquiv`. -/
@[simp]
lemma ex42BlockEquiv_symm_apply (j : Fin 6) : ex42BlockEquiv.symm j = ⟨j⟩ := rfl

/-- `Fintype` instance on `Ex42Block`. -/
instance instFintypeEx42Block : Fintype Ex42Block :=
  Fintype.ofEquiv (Fin 6) ex42BlockEquiv.symm

/-- `Nonempty` instance on `Ex42Block`. -/
instance instNonemptyEx42Block : Nonempty Ex42Block := ⟨⟨0⟩⟩

/-- Point-block incidence on `(Fin 4, Ex42Block)` defined by `ex42Matrix x b.col = 1`. -/
instance instMembershipFinFourEx42Block : Membership (Fin 4) Ex42Block :=
  ⟨fun b x ↦ ex42Matrix x b.col = 1⟩

/-- Membership characterization for `(Fin 4, Ex42Block)`. -/
@[simp]
lemma mem_ex42Block_iff {x : Fin 4} {b : Ex42Block} : x ∈ b ↔ ex42Matrix x b.col = 1 :=
  Iff.rfl

private lemma mem_ex42Block_iff_ex42Bit {x : Fin 4} {b : Ex42Block} :
    x ∈ b ↔ ex42Bit x b.col = true := by
  rw [mem_ex42Block_iff, ex42Matrix_eq_ite]
  cases ex42Bit x b.col <;> norm_num

/-- The incidence matrix of `(Fin 4, Ex42Block)` over `ℝ` recovers `ex42Matrix`. -/
lemma incidenceMatrix_ex42Block (x : Fin 4) (b : Ex42Block) :
    incidenceMatrix ℝ (Fin 4) Ex42Block x b = ex42Matrix x b.col := by
  rw [ex42Matrix_eq_ite]
  by_cases h : x ∈ b
  · have hb : ex42Bit x b.col = true := mem_ex42Block_iff_ex42Bit.mp h
    simp [h, hb]
  · have hb : ex42Bit x b.col = false := by
      cases hbit : ex42Bit x b.col
      · rfl
      · exact False.elim (h (mem_ex42Block_iff_ex42Bit.mpr hbit))
    simp [h, hb]

/-- Explicit incidence isomorphism between `(Fin 4, Ex42Block)` and the `(4, 2)`-complete block
design `(Fin 4, HammingWeightVec (Fin 4) 2)`. -/
@[expose] def ex42IsoHammingWeightVec :
    Iso (Fin 4) Ex42Block (Fin 4) (HammingWeightVec (Fin 4) 2) where
  pointEquiv := Equiv.refl (Fin 4)
  lineEquiv :=
    { toFun := fun b ↦
        ⟨fun x ↦ match x with
          | 0 => b.col == 0 || b.col == 1 || b.col == 2
          | 1 => b.col == 0 || b.col == 3 || b.col == 4
          | 2 => b.col == 1 || b.col == 3 || b.col == 5
          | 3 => b.col == 2 || b.col == 4 || b.col == 5,
         by rcases b with ⟨j⟩; fin_cases j <;> decide⟩
      invFun := fun z ↦
        if z.vec 0 && z.vec 1 then ⟨0⟩
        else if z.vec 0 && z.vec 2 then ⟨1⟩
        else if z.vec 0 && z.vec 3 then ⟨2⟩
        else if z.vec 1 && z.vec 2 then ⟨3⟩
        else if z.vec 1 && z.vec 3 then ⟨4⟩
        else ⟨5⟩
      left_inv := fun ⟨j⟩ ↦ by fin_cases j <;> decide
      right_inv := fun z ↦ by
        ext x
        have hsum : (if z.vec 0 = true then 1 else 0) + (if z.vec 1 = true then 1 else 0) +
            (if z.vec 2 = true then 1 else 0) + (if z.vec 3 = true then 1 else 0) = 2 := by
          have hc := z.card_eq
          rw [Finset.card_filter, Fin.sum_univ_four] at hc
          omega
        cases h0 : z.vec 0 <;> cases h1 : z.vec 1 <;> cases h2 : z.vec 2 <;>
          cases h3 : z.vec 3 <;> simp [h0, h1, h2, h3] at hsum <;> fin_cases x <;>
          simp [h0, h1, h2, h3] }
  mem_iff' {x b} := by
    rw [mem_hammingWeightVec_iff, mem_ex42Block_iff_ex42Bit]
    fin_cases x <;> rcases b with ⟨j⟩ <;> fin_cases j <;> decide

/-- The point bijection of `ex42IsoHammingWeightVec` is `Equiv.refl (Fin 4)`. -/
@[simp]
lemma ex42IsoHammingWeightVec_pointEquiv :
    ex42IsoHammingWeightVec.pointEquiv = Equiv.refl (Fin 4) := rfl

/-- `(Fin 4, Ex42Block)` is `(3, 2)`-tactical. -/
instance isTactical_ex42Block : IsTactical (Fin 4) Ex42Block 3 2 := by
  have h := isTactical_hammingWeightVec (Fin 4) (k := 2) (by decide)
  simp only [Fintype.card_fin] at h
  exact (ex42IsoHammingWeightVec.symm.isTactical_iff).mp (by convert h; decide)

/-- `(Fin 4, Ex42Block)` is a `(2, 1)`-block design. -/
instance isBlockDesign_ex42Block : IsBlockDesign (Fin 4) Ex42Block 2 1 := by
  have h := isBlockDesign_hammingWeightVec (Fin 4) (k := 2) (by decide) (by decide)
  simp only [Fintype.card_fin] at h
  exact (ex42IsoHammingWeightVec.symm.isBlockDesign_iff).mp (by convert h; decide)

/-- Explicit row-stochastic matrix $\tilde{Q}$ of the `(4, 2, ε)`-subset selection mechanism from
Example 1 (`eq:42ss`). -/
@[expose] noncomputable def ex42StochasticMatrix (ε : ℝ) : Matrix (Fin 4) (Fin 6) ℝ :=
  (1 / (3 * (Real.exp ε + 1))) •
    ![![Real.exp ε, Real.exp ε, Real.exp ε, 1, 1, 1],
      ![Real.exp ε, 1, 1, Real.exp ε, Real.exp ε, 1],
      ![1, Real.exp ε, 1, Real.exp ε, 1, Real.exp ε],
      ![1, 1, Real.exp ε, 1, Real.exp ε, Real.exp ε]]

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42StochasticMatrix`. -/
lemma ex42StochasticMatrix_def (ε : ℝ) :
    ex42StochasticMatrix ε =
      (1 / (3 * (Real.exp ε + 1))) •
        ![![Real.exp ε, Real.exp ε, Real.exp ε, 1, 1, 1],
          ![Real.exp ε, 1, 1, Real.exp ε, Real.exp ε, 1],
          ![1, Real.exp ε, 1, Real.exp ε, 1, Real.exp ε],
          ![1, 1, Real.exp ε, 1, Real.exp ε, Real.exp ε]] := rfl

private lemma ex42StochasticMatrix_apply_eq (ε : ℝ) (x : Fin 4) (j : Fin 6) :
    ex42StochasticMatrix ε x j =
      (if ex42Bit x j then Real.exp ε else 1) / (3 * (Real.exp ε + 1)) := by
  have h1 : (0 : ℝ) < 1 + Real.exp ε := by positivity
  have h2 : (0 : ℝ) < 3 + Real.exp ε * 3 := by positivity
  fin_cases x <;> fin_cases j <;> simp [ex42StochasticMatrix_def, ex42Bit] <;>
    field_simp [h1.ne', h2.ne']

/-- Entrywise identification of `ex42StochasticMatrix ε` with
`blockDesignMech (Fin 4) Ex42Block 3 ε`. -/
lemma ex42StochasticMatrix_apply_eq_blockDesignMech (ε : ℝ) (x : Fin 4) (j : Fin 6) :
    ex42StochasticMatrix ε x j = blockDesignMech (Fin 4) Ex42Block 3 ε x ⟨j⟩ := by
  classical
  rw [ex42StochasticMatrix_apply_eq, blockDesignMech_apply]
  have hcard : (Fintype.card Ex42Block : ℝ) = 6 := by
    rw [Fintype.card_congr ex42BlockEquiv, Fintype.card_fin]
    norm_num
  have hden : (Real.exp ε - 1) * ((3 : ℕ) : ℝ) + (Fintype.card Ex42Block : ℝ) =
      3 * (Real.exp ε + 1) := by
    rw [hcard]; norm_num; ring
  rw [hden]
  by_cases hmem : x ∈ (⟨j⟩ : Ex42Block)
  · have hb : ex42Bit x j = true := mem_ex42Block_iff_ex42Bit.mp hmem
    simp [hmem, hb]
  · have hb : ex42Bit x j = false := by
      cases hbit : ex42Bit x j
      · rfl
      · exact False.elim (hmem (mem_ex42Block_iff_ex42Bit.mpr hbit))
    simp [hmem, hb]

/-- Entrywise identification of `ex42StochasticMatrix ε` with the `(4, 2, ε)`-subset selection
mechanism under `ex42IsoHammingWeightVec`. -/
lemma ex42StochasticMatrix_apply_eq_subsetSelectionMech (ε : ℝ) (x : Fin 4) (j : Fin 6) :
    ex42StochasticMatrix ε x j =
      subsetSelectionMech 4 2 ε x (ex42IsoHammingWeightVec.lineEquiv ⟨j⟩) := by
  rw [ex42StochasticMatrix_apply_eq_blockDesignMech, subsetSelectionMech_apply]
  have hr : ((4 - 1).choose (2 - 1) : ℕ) = 3 := by decide
  have hiso := (blockDesignMech_iso ex42IsoHammingWeightVec 3 ε x ⟨j⟩).symm
  rw [ex42IsoHammingWeightVec_pointEquiv, Equiv.refl_apply] at hiso
  rw [hiso]
  congr 1

/-- `ex42StochasticMatrix ε` defines an $\varepsilon$-LDP mechanism without shared randomness for
all `ε > 0`. -/
theorem isNoSharedLDP_ex42StochasticMatrix {ε : ℝ} (hε : 0 < ε) :
    IsNoSharedLDP (fun x j ↦ ex42StochasticMatrix ε x j) ε := by
  have heq : (fun x j ↦ ex42StochasticMatrix ε x j) =
      fun x j ↦ blockDesignMech (Fin 4) Ex42Block 3 ε x (ex42BlockEquiv.symm j) := by
    ext x j
    exact ex42StochasticMatrix_apply_eq_blockDesignMech ε x j
  rw [heq]
  exact (isNoSharedLDP_blockDesignMech (P := Fin 4) (L := Ex42Block) (r := 3) hε).comp_equiv
    ex42BlockEquiv.symm

/-- Canonical unbiased estimator for `ex42StochasticMatrix ε`. -/
theorem isUnbiasedNoShared_ex42StochasticMatrix {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedNoShared (fun x j ↦ ex42StochasticMatrix ε x j)
      (fun z x ↦ blockDesignEstimator n 4 2 Ex42Block ε (fun i ↦ ex42BlockEquiv.symm (z i)) x) := by
  have heq : (fun x j ↦ ex42StochasticMatrix ε x j) =
      fun x j ↦ blockDesignMech (Fin 4) Ex42Block 3 ε x (ex42BlockEquiv.symm j) := by
    ext x j
    exact ex42StochasticMatrix_apply_eq_blockDesignMech ε x j
  rw [heq]
  exact (isUnbiasedNoShared_comp_equiv ex42BlockEquiv.symm).mpr
    (isUnbiasedNoShared_blockDesign (L := Ex42Block) (r := 3) (m := 1)
      hn (by norm_num) (by norm_num) hε)

/-- Worst-case $\ell_2^2$ estimation loss of `ex42StochasticMatrix ε` equals
`blockDesignRisk n 4 2 ε`. -/
theorem noSharedSchemeLoss_ex42StochasticMatrix {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    noSharedSchemeLoss (fun x j ↦ ex42StochasticMatrix ε x j)
        (fun z x ↦ blockDesignEstimator n 4 2 Ex42Block ε (fun i ↦ ex42BlockEquiv.symm (z i)) x) =
      blockDesignRisk n 4 2 ε := by
  have heq : (fun x j ↦ ex42StochasticMatrix ε x j) =
      fun x j ↦ blockDesignMech (Fin 4) Ex42Block 3 ε x (ex42BlockEquiv.symm j) := by
    ext x j
    exact ex42StochasticMatrix_apply_eq_blockDesignMech ε x j
  rw [heq]
  have hcomp := noSharedSchemeLoss_comp_equiv ex42BlockEquiv.symm
    (blockDesignMech (Fin 4) Ex42Block 3 ε) (blockDesignEstimator n 4 2 Ex42Block ε)
  change noSharedSchemeLoss
      (fun x j ↦ blockDesignMech (Fin 4) Ex42Block 3 ε x (ex42BlockEquiv.symm j))
      (fun z ↦ blockDesignEstimator n 4 2 Ex42Block ε fun i ↦ ex42BlockEquiv.symm (z i)) =
    blockDesignRisk n 4 2 ε
  rw [hcomp]
  exact noSharedSchemeLoss_blockDesign (L := Ex42Block) (r := 3) (m := 1)
    hn (by norm_num) (by norm_num) hε

/-- Closed-form worst-case loss $\frac{9 (e^\varepsilon + 1)^2}{4 n (e^\varepsilon - 1)^2}$ of
the `(4, 2, ε)`-subset selection matrix `ex42StochasticMatrix ε`. -/
theorem noSharedSchemeLoss_ex42StochasticMatrix_explicit {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (_hε : 0 < ε) :
    blockDesignRisk n 4 2 ε =
      9 * (Real.exp ε + 1) ^ 2 / (4 * (n : ℝ) * (Real.exp ε - 1) ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [blockDesignRisk_def]
  norm_num
  field_simp [hn_ne]
  ring

/-- Communication cost of `ex42StochasticMatrix ε` equals `Real.logb 2 6` bits. -/
theorem commCost_ex42StochasticMatrix {ε : ℝ} (hε : 0 < ε) :
    commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ x j ↦ ex42StochasticMatrix ε x j) =
      Real.logb 2 6 := by
  rw [commCost_noShared_eq (isNoSharedLDP_ex42StochasticMatrix hε).isNoSharedMechanism,
    Fintype.card_fin]
  norm_num

end ExampleFourTwoSS

end Papers.arxiv_2307_03962
