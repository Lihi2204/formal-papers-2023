module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasha Rozhkovskaya, "Lattice aggregations of boxes and symmetric functions", arXiv:2312.03168
(v1), https://arxiv.org/abs/2312.03168. Original paper copyright (c) 2023 Natasha Rozhkovskaya,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2312_03168.BoxAggregation
public import Papers.arxiv_2312_03168.SymmetricPoly

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Growth Directions of Aggregated Boxes and Moment Generating Formulas

This module formalizes Sections 4.1 and 4.3 ("Growth of a box in $k$ particular directions" and
"Random variable of the number of directions growth") of Natasha Rozhkovskaya, *"Lattice
aggregations of boxes and symmetric functions"*, `arXiv:2312.03168v1`.

Given two $l$-dimensional lattice boxes $x, y \in \mathbb{Z}_{>0}^l$ with $y_i \le x_i$ in every
coordinate, each aggregated box $z$ (`x + y → z`) grows strictly beyond $x$ in a nonempty subset
`growthDirSet x z ⊆ Fin l` of coordinate directions. We establish the exact probability of growing
in a prescribed set of directions, express the distribution of the number of growth directions
`numGrowthDirs x z` via `boxSliceSum` and `elemSymm`, and prove the Euler-operator and logarithmic
derivative formulas for the moments `growthMoment x y p`.

## Main declarations

* `Papers.arxiv_2312_03168.growthDirSet`, `Papers.arxiv_2312_03168.numGrowthDirs`: the set of
  coordinate directions
  `{j | x_j < z_j}` in which `z` grows relative to `x`, and its cardinality $X(z)$.
* `Papers.arxiv_2312_03168.growthSetProb`, `Papers.arxiv_2312_03168.numGrowthDirsProb`: the
  event probability
  $P(i_1, \dots, i_k) = P(\mathrm{growthDirSet}(x, z) = I)$ and the probability mass function
  $P(X = k)$ of the number of growth directions.
* `Papers.arxiv_2312_03168.card_paramBoundary_growthDirSet_eq`,
  `Papers.arxiv_2312_03168.growthSetProb_eq`,
  `Papers.arxiv_2312_03168.growthSetProb_eq_boxPieceVol`: exact boundary-parameter count and
  probability
  formula for growth in a prescribed direction subset $I$.
* `Papers.arxiv_2312_03168.growthSetProb_unitBox`: specialization identifying `growthSetProb x
  (unitBox l) I`
  with the single-outcome transition probability to `fun i ↦ if i ∈ I then x i + 1 else x i` when
  `I` is nonempty.
* `Papers.arxiv_2312_03168.numGrowthDirsProb_eq_boxSliceSum`,
  `Papers.arxiv_2312_03168.numGrowthDirsProb_eq_elemSymm`:
  symmetric-polynomial formulas for $P(X = k)$.
* `Papers.arxiv_2312_03168.growthMoment`, `Papers.arxiv_2312_03168.momentGenFunc`: the $p$-th
  moment
  $M^p = \sum_{k=1}^l k^p P(X = k)$ and normalized generating function $\mathcal{M}(u)$
  (noting that subtracting the two products in $\mathcal{M}(u)$ cancels the $k = 0$ term of
  `boxGenPoly`).
* `Papers.arxiv_2312_03168.growthMoment_eq_eulerDerivOp`: Euler differential-operator formula
  $M^p = ((u \partial_u)^p \mathcal{M}(u)) / \mathcal{M}(u) |_{u=2}$.
* `Papers.arxiv_2312_03168.growthMoment_one_eq_two_mul_deriv_log`: logarithmic derivative formula
  $M^1 = 2 (\ln \mathcal{M}(u))' |_{u=2}$ for the expected number of growth directions.

## Source correspondence

* Section 4.1 (`\label{prop_Pk}`, lines 452–504): `growthDirSet`, `growthSetProb`,
  `card_paramBoundary_growthDirSet_eq`, `growthSetProb_eq`.
* Section 4.3, distribution of $X$ (lines 566–594): `numGrowthDirs`, `numGrowthDirsProb`,
  `numGrowthDirsProb_eq_sum_growthSetProb`, `growthSetProb_eq_boxPieceVol`,
  `numGrowthDirsProb_eq_boxSliceSum`, `numGrowthDirsProb_eq_elemSymm`.
* Section 4.3, moments of $X$ (`\label{moments}`, lines 596–652):
  `growthMoment`, `momentGenFunc`, `momentGenFunc_two_eq_totalAttachments`,
  `growthMoment_eq_eulerDerivOp`, `growthMoment_one_eq_two_mul_deriv_log`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03168

/-! ### Growth direction set, count $X(z)$, and event probabilities -/

section Definitions

/-- Set of coordinate directions `j : Fin l` in which box `z` has strictly larger side length than
`x` (`x j < z j`). -/
def growthDirSet {l : ℕ} (x z : Fin l → ℕ+) : Finset (Fin l) :=
  Finset.univ.filter (fun j ↦ x j < z j)

/-- Unfolding equation for `growthDirSet`. -/
theorem growthDirSet_def {l : ℕ} (x z : Fin l → ℕ+) :
    growthDirSet x z = Finset.univ.filter (fun j ↦ x j < z j) := by
  rfl

@[simp, grind =]
theorem mem_growthDirSet {l : ℕ} {x z : Fin l → ℕ+} {j : Fin l} :
    j ∈ growthDirSet x z ↔ x j < z j := by
  simp [growthDirSet]

@[simp, grind =]
theorem growthDirSet_self {l : ℕ} (x : Fin l → ℕ+) : growthDirSet x x = ∅ := by
  ext j
  simp

/-- Every box `z` in the aggregation support `boxSupport x y` grows strictly beyond `x` in at least
one coordinate direction. -/
theorem growthDirSet_nonempty_of_mem_boxSupport {l : ℕ} {x y z : Fin l → ℕ+}
    (hz : z ∈ boxSupport x y) : (growthDirSet x z).Nonempty := by
  obtain ⟨_, j, hj⟩ := (boxAggregatesTo_iff x y z).mp (mem_boxSupport_iff.mp hz)
  refine ⟨j, mem_growthDirSet.mpr ?_⟩
  rw [← PNat.coe_lt_coe, hj, PNat.add_coe]
  exact Nat.lt_add_of_pos_right (y j).pos

/-- Number of coordinate directions $X(z) = |\mathrm{growthDirSet}(x, z)|$ in which `z` is strictly
longer than `x`. -/
def numGrowthDirs {l : ℕ} (x z : Fin l → ℕ+) : ℕ :=
  (growthDirSet x z).card

/-- Unfolding equation for `numGrowthDirs`. -/
theorem numGrowthDirs_def {l : ℕ} (x z : Fin l → ℕ+) :
    numGrowthDirs x z = (growthDirSet x z).card := by
  rfl

@[simp, grind =]
theorem numGrowthDirs_self {l : ℕ} (x : Fin l → ℕ+) : numGrowthDirs x x = 0 := by
  simp [numGrowthDirs]

/-- The number of growth directions of an $l$-dimensional box is at most $l$. -/
theorem numGrowthDirs_le {l : ℕ} (x z : Fin l → ℕ+) : numGrowthDirs x z ≤ l :=
  (Finset.card_le_univ (growthDirSet x z)).trans_eq (Fintype.card_fin l)

/-- Every aggregated box `z ∈ boxSupport x y` has `1 ≤ numGrowthDirs x z`. -/
theorem numGrowthDirs_pos_of_mem_boxSupport {l : ℕ} {x y z : Fin l → ℕ+}
    (hz : z ∈ boxSupport x y) : 1 ≤ numGrowthDirs x z :=
  Finset.card_pos.mpr (growthDirSet_nonempty_of_mem_boxSupport hz)

/-- Probability $P(I) = P(z_j > x_j \iff j \in I)$ that an aggregation $x + y \to z$ grows strictly
beyond $x$ in the exact set of coordinate directions $I \subseteq \{0, \dots, l - 1\}$. -/
noncomputable def growthSetProb {l : ℕ} (x y : Fin l → ℕ+) (I : Finset (Fin l)) : ℝ :=
  ∑ z ∈ (boxSupport x y).filter (fun z ↦ growthDirSet x z = I), boxProb x y z

/-- Unfolding equation for `growthSetProb`. -/
theorem growthSetProb_def {l : ℕ} (x y : Fin l → ℕ+) (I : Finset (Fin l)) :
    growthSetProb x y I =
      ∑ z ∈ (boxSupport x y).filter (fun z ↦ growthDirSet x z = I), boxProb x y z := by
  rfl

/-- Expression of `growthSetProb x y I` as a fraction of boundary attachment parameters in
`paramBoundaryFinset x y`. -/
theorem growthSetProb_eq_div {l : ℕ} (x y : Fin l → ℕ+) (I : Finset (Fin l)) :
    growthSetProb x y I =
      (((paramBoundaryFinset x y).filter
        (fun s ↦ growthDirSet x (paramResult x y s) = I)).card : ℝ) /
        (totalAttachments x y : ℝ) := by
  rw [growthSetProb_def, sum_filter_boxSupport_boxProb]

/-- Event probabilities `growthSetProb x y I` are nonnegative. -/
theorem growthSetProb_nonneg {l : ℕ} (x y : Fin l → ℕ+) (I : Finset (Fin l)) :
    0 ≤ growthSetProb x y I :=
  Finset.sum_nonneg fun z _ ↦ boxProb_nonneg x y z

@[simp, grind =]
theorem growthSetProb_empty {l : ℕ} (x y : Fin l → ℕ+) : growthSetProb x y ∅ = 0 := by
  rw [growthSetProb_def]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  rw [Finset.mem_filter] at hz
  obtain ⟨j, hj⟩ := growthDirSet_nonempty_of_mem_boxSupport hz.1
  rw [hz.2] at hj
  exact False.elim (Finset.notMem_empty j hj)

/-- For aggregation with the unit box `unitBox l`, growing in a nonempty direction set `I` uniquely
determines the resulting box `fun i ↦ if i ∈ I then x i + 1 else x i`. -/
theorem growthSetProb_unitBox {l : ℕ} (x : Fin l → ℕ+) {I : Finset (Fin l)} (hI : I.Nonempty) :
    growthSetProb x (unitBox l) I =
      boxProb x (unitBox l) (fun i ↦ if i ∈ I then x i + 1 else x i) := by
  let z₀ : Fin l → ℕ+ := fun i ↦ if i ∈ I then x i + 1 else x i
  have hflt :
      (boxSupport x (unitBox l)).filter (fun z ↦ growthDirSet x z = I) = {z₀} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hdir⟩
      obtain ⟨hb, _⟩ := (boxAggregatesTo_iff x (unitBox l) z).mp (mem_boxSupport_iff.mp hz)
      funext i
      rw [← PNat.coe_inj]
      have hbi := hb i
      have h1 : (x i : ℕ) ≤ (z i : ℕ) := (le_max_left (x i) (unitBox l i)).trans hbi.1
      have h2 : (z i : ℕ) ≤ (x i : ℕ) + 1 := by
        have h2' : (z i : ℕ) ≤ (x i : ℕ) + (unitBox l i : ℕ) := hbi.2
        simpa [unitBox_apply] using h2'
      by_cases hi : i ∈ I
      · have hlt : (x i : ℕ) < (z i : ℕ) := mem_growthDirSet.mp (hdir ▸ hi)
        simp only [z₀, hi, ↓reduceIte, PNat.add_coe, PNat.val_ofNat]
        omega
      · have hnlt : ¬ (x i : ℕ) < (z i : ℕ) := fun h ↦ hi (hdir ▸ mem_growthDirSet.mpr h)
        simp only [z₀, hi, ↓reduceIte]
        omega
    · rintro rfl
      obtain ⟨j₀, hj₀⟩ := hI
      refine ⟨mem_boxSupport_iff.mpr ((boxAggregatesTo_iff x (unitBox l) z₀).mpr ⟨?_, j₀, ?_⟩), ?_⟩
      · intro i
        rw [unitBox_apply]
        by_cases hi : i ∈ I
        · simp only [z₀, hi, ↓reduceIte, max_le_iff]
          refine ⟨⟨?_, ?_⟩, le_rfl⟩ <;>
          · rw [← PNat.coe_le_coe, PNat.add_coe, PNat.val_ofNat]
            have := (x i).pos
            omega
        · simp only [z₀, hi, ↓reduceIte, max_le_iff]
          refine ⟨⟨le_rfl, ?_⟩, ?_⟩
          · rw [← PNat.coe_le_coe, PNat.val_ofNat]
            exact (x i).pos
          · rw [← PNat.coe_le_coe, PNat.add_coe, PNat.val_ofNat]
            omega
      · simp [z₀, hj₀, unitBox_apply]
      · ext i
        by_cases hi : i ∈ I
        · simp only [mem_growthDirSet, z₀, hi, ↓reduceIte, iff_true, ← PNat.coe_lt_coe,
            PNat.add_coe, PNat.val_ofNat]
          omega
        · simp [mem_growthDirSet, z₀, hi]
  rw [growthSetProb_def, hflt, Finset.sum_singleton]

/-- Probability mass function $P(X = k)$ that an aggregation $x + y \to z$ grows strictly beyond
$x$ in exactly $k$ coordinate directions. -/
noncomputable def numGrowthDirsProb {l : ℕ} (x y : Fin l → ℕ+) (k : ℕ) : ℝ :=
  ∑ z ∈ (boxSupport x y).filter (fun z ↦ numGrowthDirs x z = k), boxProb x y z

/-- Unfolding equation for `numGrowthDirsProb`. -/
theorem numGrowthDirsProb_def {l : ℕ} (x y : Fin l → ℕ+) (k : ℕ) :
    numGrowthDirsProb x y k =
      ∑ z ∈ (boxSupport x y).filter (fun z ↦ numGrowthDirs x z = k), boxProb x y z := by
  rfl

/-- Nonnegativity of `numGrowthDirsProb x y k`. -/
theorem numGrowthDirsProb_nonneg {l : ℕ} (x y : Fin l → ℕ+) (k : ℕ) :
    0 ≤ numGrowthDirsProb x y k :=
  Finset.sum_nonneg fun z _ ↦ boxProb_nonneg x y z

/-- Decomposition $P(X = k) = \sum_{|I| = k} P(I)$ over all $k$-element direction subsets. -/
theorem numGrowthDirsProb_eq_sum_growthSetProb {l : ℕ} (x y : Fin l → ℕ+) (k : ℕ) :
    numGrowthDirsProb x y k =
      ∑ I ∈ Finset.powersetCard k Finset.univ, growthSetProb x y I := by
  have hpart :
      (boxSupport x y).filter (fun z ↦ numGrowthDirs x z = k) =
        (Finset.powersetCard k Finset.univ).biUnion
          (fun I ↦ (boxSupport x y).filter (fun z ↦ growthDirSet x z = I)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, numGrowthDirs_def]
    exact ⟨fun ⟨hz, hc⟩ ↦ ⟨growthDirSet x z, hc, hz, rfl⟩,
      fun ⟨I, hc, hz, hI⟩ ↦ ⟨hz, hI.symm ▸ hc⟩⟩
  rw [numGrowthDirsProb_def, hpart, Finset.sum_biUnion]
  · rfl
  · intro I₁ _ I₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    rw [Finset.mem_filter] at hz₁ hz₂
    exact hz₁.2.symm.trans hz₂.2

@[simp, grind =]
theorem numGrowthDirsProb_zero {l : ℕ} (x y : Fin l → ℕ+) : numGrowthDirsProb x y 0 = 0 := by
  rw [numGrowthDirsProb_eq_sum_growthSetProb, Finset.powersetCard_zero, Finset.sum_singleton,
    growthSetProb_empty]

/-- For $l < k$, the probability of growing in $k$ directions vanishes. -/
theorem numGrowthDirsProb_eq_zero_of_lt {l k : ℕ} (hk : l < k) (x y : Fin l → ℕ+) :
    numGrowthDirsProb x y k = 0 := by
  rw [numGrowthDirsProb_eq_sum_growthSetProb,
    Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

/-- In positive dimension $l \ge 1$, the probabilities $P(X = k)$ over $1 \le k \le l$ sum to
$1$. -/
theorem sum_Icc_numGrowthDirsProb {l : ℕ} [NeZero l] (x y : Fin l → ℕ+) :
    ∑ k ∈ Finset.Icc 1 l, numGrowthDirsProb x y k = 1 := by
  simp_rw [numGrowthDirsProb_def]
  rw [Finset.sum_fiberwise_of_maps_to
    (fun z hz ↦ Finset.mem_Icc.mpr ⟨numGrowthDirs_pos_of_mem_boxSupport hz, numGrowthDirs_le x z⟩),
    sum_boxSupport_boxProb]

end Definitions

/-! ### Counting parameters and probabilities for $k$ prescribed growth directions -/

section PrescribedDirections

private lemma mem_growthDirSet_paramResult_iff {l : ℕ} {x y : Fin l → ℕ+} (hxy : ∀ i, y i ≤ x i)
    (s : Fin l → ℤ) (j : Fin l) :
    j ∈ growthDirSet x (paramResult x y s) ↔ s j < (y j : ℤ) ∨ (x j : ℤ) < s j := by
  rw [mem_growthDirSet, ← PNat.coe_lt_coe, ← Int.ofNat_lt, coe_paramResult_int]
  have hxyj : (y j : ℤ) ≤ (x j : ℤ) := Nat.cast_le.mpr (hxy j)
  omega

private def growthOuterBox {l : ℕ} (x y : Fin l → ℕ+) (I : Finset (Fin l)) :
    Finset (Fin l → ℤ) :=
  Fintype.piFinset fun j ↦
    if j ∈ I then Finset.Icc 0 ((y j : ℤ) - 1) else Finset.Icc (y j : ℤ) (x j : ℤ)

private def growthInnerBox {l : ℕ} (x y : Fin l → ℕ+) (I : Finset (Fin l)) :
    Finset (Fin l → ℤ) :=
  Fintype.piFinset fun j ↦
    if j ∈ I then Finset.Icc 1 ((y j : ℤ) - 1) else Finset.Icc (y j : ℤ) (x j : ℤ)

private lemma mem_growthBase_iff {l : ℕ} {x y : Fin l → ℕ+} {I : Finset (Fin l)}
    {u : Fin l → ℤ} :
    u ∈ growthOuterBox x y I \ growthInnerBox x y I ↔
      (∀ j, if j ∈ I then 0 ≤ u j ∧ u j ≤ (y j : ℤ) - 1 else (y j : ℤ) ≤ u j ∧ u j ≤ (x j : ℤ)) ∧
        ∃ j ∈ I, u j = 0 := by
  rw [Finset.mem_sdiff, growthOuterBox, growthInnerBox, Fintype.mem_piFinset, Fintype.mem_piFinset]
  have hiff : ∀ (j : Fin l),
      (u j ∈ (if j ∈ I then Finset.Icc 0 ((y j : ℤ) - 1) else Finset.Icc (y j : ℤ) (x j : ℤ))) ↔
        (if j ∈ I then 0 ≤ u j ∧ u j ≤ (y j : ℤ) - 1 else (y j : ℤ) ≤ u j ∧ u j ≤ (x j : ℤ)) := by
    intro j
    split_ifs <;> simp
  simp_rw [hiff]
  refine and_congr_right fun hu ↦ ?_
  rw [not_forall]
  constructor
  · rintro ⟨j, hj⟩
    have huj := hu j
    by_cases hjI : j ∈ I
    · simp only [hjI, ↓reduceIte, Finset.mem_Icc] at huj hj
      exact ⟨j, hjI, by omega⟩
    · simp only [hjI, ↓reduceIte, Finset.mem_Icc] at huj hj
      exact False.elim (hj huj)
  · rintro ⟨j, hjI, huj0⟩
    refine ⟨j, ?_⟩
    simp [hjI, huj0]

private lemma card_growthBase_cast {l : ℕ} {x y : Fin l → ℕ+} (hxy : ∀ i, y i ≤ x i)
    (I : Finset (Fin l)) :
    ((growthOuterBox x y I \ growthInnerBox x y I).card : ℝ) =
      ((∏ j ∈ I, (y j : ℝ)) - (∏ j ∈ I, ((y j : ℝ) - 1))) *
        (∏ j ∈ Finset.univ \ I, ((x j : ℝ) - (y j : ℝ) + 1)) := by
  have hsub : growthInnerBox x y I ⊆ growthOuterBox x y I := by
    refine Fintype.piFinset_subset _ _ fun j ↦ ?_
    split_ifs
    · exact Finset.Icc_subset_Icc_left zero_le_one
    · exact Finset.Subset.rfl
  rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have houter : ((growthOuterBox x y I).card : ℝ) =
      (∏ j ∈ Finset.univ \ I, ((x j : ℝ) - (y j : ℝ) + 1)) * ∏ j ∈ I, (y j : ℝ) := by
    rw [growthOuterBox, Fintype.card_piFinset, Nat.cast_prod,
      ← Finset.prod_sdiff (Finset.subset_univ I)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
      have hle : (y j : ℕ) ≤ (x j : ℕ) := hxy j
      simp only [hjI, ↓reduceIte, Int.card_Icc]
      have hcard : ((x j : ℤ) + 1 - (y j : ℤ)).toNat = (x j : ℕ) - (y j : ℕ) + 1 := by omega
      rw [hcard, Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
    · refine Finset.prod_congr rfl fun j hjI ↦ ?_
      have hypos := (y j).pos
      simp only [hjI, ↓reduceIte, Int.card_Icc]
      have hcard : ((y j : ℤ) - 1 + 1 - 0).toNat = (y j : ℕ) := by omega
      rw [hcard]
  have hinner : ((growthInnerBox x y I).card : ℝ) =
      (∏ j ∈ Finset.univ \ I, ((x j : ℝ) - (y j : ℝ) + 1)) * ∏ j ∈ I, ((y j : ℝ) - 1) := by
    rw [growthInnerBox, Fintype.card_piFinset, Nat.cast_prod,
      ← Finset.prod_sdiff (Finset.subset_univ I)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
      have hle : (y j : ℕ) ≤ (x j : ℕ) := hxy j
      simp only [hjI, ↓reduceIte, Int.card_Icc]
      have hcard : ((x j : ℤ) + 1 - (y j : ℤ)).toNat = (x j : ℕ) - (y j : ℕ) + 1 := by omega
      rw [hcard, Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
    · refine Finset.prod_congr rfl fun j hjI ↦ ?_
      have hypos := (y j).pos
      simp only [hjI, ↓reduceIte, Int.card_Icc]
      have hcard : ((y j : ℤ) - 1 + 1 - 1).toNat = (y j : ℕ) - 1 := by omega
      rw [hcard, Nat.cast_sub hypos, Nat.cast_one]
  rw [houter, hinner]
  ring

/-- Exact number of boundary attachment parameters $s \in T$ for which `paramResult x y s` grows
strictly beyond $x$ in the coordinate set $I$, under $y_i \le x_i$ for all $i$. -/
theorem card_paramBoundary_growthDirSet_eq {l : ℕ} {x y : Fin l → ℕ+} (hxy : ∀ i, y i ≤ x i)
    (I : Finset (Fin l)) :
    (((paramBoundaryFinset x y).filter
      (fun s ↦ growthDirSet x (paramResult x y s) = I)).card : ℝ) =
      (2 : ℝ) ^ I.card * ((∏ j ∈ I, (y j : ℝ)) - (∏ j ∈ I, ((y j : ℝ) - 1))) *
        (∏ j ∈ Finset.univ \ I, ((x j : ℝ) - (y j : ℝ) + 1)) := by
  let Base := growthOuterBox x y I \ growthInnerBox x y I
  let φ : (I → Bool) × (Fin l → ℤ) → (Fin l → ℤ) := fun p j ↦
    if hj : j ∈ I then
      if p.1 ⟨j, hj⟩ then (x j : ℤ) + (y j : ℤ) - p.2 j else p.2 j
    else p.2 j
  let ψ : (Fin l → ℤ) → (I → Bool) × (Fin l → ℤ) := fun s ↦
    (fun j ↦ decide ((x j.1 : ℤ) < s j.1),
      fun j ↦ if j ∈ I then (if (x j : ℤ) < s j then (x j : ℤ) + (y j : ℤ) - s j else s j) else s j)
  have hcard :
      ((paramBoundaryFinset x y).filter
        (fun s ↦ growthDirSet x (paramResult x y s) = I)).card =
        ((Finset.univ : Finset (I → Bool)) ×ˢ Base).card := by
    symm
    refine Finset.card_bij' (fun p _ ↦ φ p) (fun s _ ↦ ψ s) ?_ ?_ ?_ ?_
    · intro ⟨σ, u⟩ hp
      have hu : u ∈ Base := (Finset.mem_product.mp hp).2
      obtain ⟨hub, j₀, hj₀I, huj₀⟩ := mem_growthBase_iff.mp hu
      rw [Finset.mem_filter, mem_paramBoundaryFinset_iff]
      refine ⟨⟨fun j ↦ ?_, j₀, ?_⟩, ?_⟩
      · have huj := hub j
        have hxj := (x j).pos
        have hyj := (y j).pos
        by_cases hj : j ∈ I
        · simp only [φ, hj, ↓reduceDIte]
          simp only [hj, ↓reduceIte] at huj
          cases σ ⟨j, hj⟩ <;> simp <;> omega
        · simp only [φ, hj, ↓reduceDIte]
          simp only [hj, ↓reduceIte] at huj
          omega
      · simp only [φ, hj₀I, ↓reduceDIte, huj₀, sub_zero]
        cases σ ⟨j₀, hj₀I⟩ <;> simp
      · ext j
        rw [mem_growthDirSet_paramResult_iff hxy]
        have huj := hub j
        have hxyj : (y j : ℤ) ≤ (x j : ℤ) := Nat.cast_le.mpr (hxy j)
        by_cases hj : j ∈ I
        · simp only [φ, hj, ↓reduceDIte, iff_true]
          simp only [hj, ↓reduceIte] at huj
          cases σ ⟨j, hj⟩ <;> simp <;> omega
        · simp only [φ, hj, ↓reduceDIte, iff_false]
          simp only [hj, ↓reduceIte] at huj
          omega
    · intro s hs
      rw [Finset.mem_filter, mem_paramBoundaryFinset_iff] at hs
      obtain ⟨⟨hsb, j₀, hj₀⟩, hdir⟩ := hs
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, mem_growthBase_iff.mpr ⟨fun j ↦ ?_, ?_⟩⟩
      · have hsj := hsb j
        have hxyj : (y j : ℤ) ≤ (x j : ℤ) := Nat.cast_le.mpr (hxy j)
        by_cases hj : j ∈ I
        · have hgrow : s j < (y j : ℤ) ∨ (x j : ℤ) < s j :=
            (mem_growthDirSet_paramResult_iff hxy s j).mp (hdir ▸ hj)
          simp only [ψ, hj, ↓reduceIte]
          split_ifs <;> omega
        · have hngrow : ¬ (s j < (y j : ℤ) ∨ (x j : ℤ) < s j) := fun h ↦
            hj (hdir ▸ (mem_growthDirSet_paramResult_iff hxy s j).mpr h)
          simp only [ψ, hj, ↓reduceIte]
          omega
      · have hxj₀ := (x j₀).pos
        have hyj₀ := (y j₀).pos
        have hj₀I : j₀ ∈ I := by
          rw [← hdir, mem_growthDirSet_paramResult_iff hxy]
          omega
        refine ⟨j₀, hj₀I, ?_⟩
        simp only [ψ, hj₀I, ↓reduceIte]
        split_ifs <;> omega
    · intro ⟨σ, u⟩ hp
      have hu : u ∈ Base := (Finset.mem_product.mp hp).2
      obtain ⟨hub, _⟩ := mem_growthBase_iff.mp hu
      refine Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) (funext fun j ↦ ?_)
      · have huj := hub j
        simp only [hj, ↓reduceIte] at huj
        have hxyj : (y j : ℤ) ≤ (x j : ℤ) := Nat.cast_le.mpr (hxy j)
        simp only [ψ, φ, hj, ↓reduceDIte]
        cases hσ : σ ⟨j, hj⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
          omega
        · simp only [↓reduceIte, decide_eq_true_eq]
          omega
      · have huj := hub j
        have hxyj : (y j : ℤ) ≤ (x j : ℤ) := Nat.cast_le.mpr (hxy j)
        by_cases hj : j ∈ I
        · simp only [hj, ↓reduceIte] at huj
          simp only [ψ, φ, hj, ↓reduceDIte, ↓reduceIte]
          cases σ ⟨j, hj⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> omega
          · simp only [↓reduceIte]
            split_ifs <;> omega
        · simp [ψ, φ, hj]
    · intro s _
      ext j
      by_cases hj : j ∈ I
      · simp only [φ, ψ, hj, ↓reduceDIte, ↓reduceIte]
        by_cases hlt : (x j : ℤ) < s j
        · simp [hlt]
        · simp [hlt]
      · simp [φ, ψ, hj]
  rw [hcard, Finset.card_product, Nat.cast_mul, card_growthBase_cast hxy I]
  have hsigns : ((Finset.univ : Finset (I → Bool)).card : ℝ) = (2 : ℝ) ^ I.card := by
    simp
  rw [hsigns, mul_assoc]

/-- Probability of growing in the exact coordinate direction set $I$ when $y_i \le x_i$ for all
$i$:
$P(I) = \frac{2^{|I|}}{|T|} (\prod_{j \in I} y_j - \prod_{j \in I} (y_j - 1))
\prod_{j \notin I} (x_j - y_j + 1)$. -/
theorem growthSetProb_eq {l : ℕ} {x y : Fin l → ℕ+} (hxy : ∀ i, y i ≤ x i)
    (I : Finset (Fin l)) :
    growthSetProb x y I =
      (2 : ℝ) ^ I.card / (totalAttachments x y : ℝ) *
        ((∏ j ∈ I, (y j : ℝ)) - (∏ j ∈ I, ((y j : ℝ) - 1))) *
        (∏ j ∈ Finset.univ \ I, ((x j : ℝ) - (y j : ℝ) + 1)) := by
  rw [growthSetProb_eq_div, card_paramBoundary_growthDirSet_eq hxy I]
  ring

/-- Reformulation of `growthSetProb` in terms of mixed box volumes `boxPieceVol`:
$P(I) = \frac{2^{|I|}}{|T|} (r_I(x - y + 1^l, y) - r_I(x - y + 1^l, y - 1^l))$. -/
theorem growthSetProb_eq_boxPieceVol {l : ℕ} {x y : Fin l → ℕ+} (hxy : ∀ i, y i ≤ x i)
    (I : Finset (Fin l)) :
    growthSetProb x y I =
      (2 : ℝ) ^ I.card / (totalAttachments x y : ℝ) *
        (boxPieceVol I (fun i ↦ (x i : ℝ) - (y i : ℝ) + 1) (fun i ↦ (y i : ℝ)) -
          boxPieceVol I (fun i ↦ (x i : ℝ) - (y i : ℝ) + 1) (fun i ↦ (y i : ℝ) - 1)) := by
  rw [growthSetProb_eq hxy I, boxPieceVol_def, boxPieceVol_def]
  ring

end PrescribedDirections

/-! ### Symmetric-polynomial formulas for the distribution $P(X = k)$ -/

section Distribution

/-- Expression of $P(X = k)$ in terms of box-cutting slice sums `boxSliceSum`:
$P(X = k) = \frac{2^k}{|T|} (R_k(x - y + 1^l, y) - R_k(x - y + 1^l, y - 1^l))$ for $y_i \le x_i$. -/
theorem numGrowthDirsProb_eq_boxSliceSum {l : ℕ} {x y : Fin l → ℕ+} (hxy : ∀ i, y i ≤ x i)
    (k : ℕ) :
    numGrowthDirsProb x y k =
      (2 : ℝ) ^ k / (totalAttachments x y : ℝ) *
        (boxSliceSum k (fun i ↦ (x i : ℝ) - (y i : ℝ) + 1) (fun i ↦ (y i : ℝ)) -
          boxSliceSum k (fun i ↦ (x i : ℝ) - (y i : ℝ) + 1) (fun i ↦ (y i : ℝ) - 1)) := by
  rw [numGrowthDirsProb_eq_sum_growthSetProb, boxSliceSum_def, boxSliceSum_def,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [growthSetProb_eq_boxPieceVol hxy I, (Finset.mem_powersetCard.mp hI).2]

/-- Expression of $P(X = k)$ in terms of elementary symmetric polynomials `elemSymm`:
$P(X = k) = \frac{2^k \prod_i (x_i - y_i + 1)}{|T|}
(E_k(\frac{y}{x - y + 1^l}) - E_k(\frac{y - 1^l}{x - y + 1^l}))$ for $y_i \le x_i$. -/
theorem numGrowthDirsProb_eq_elemSymm {l : ℕ} {x y : Fin l → ℕ+} (hxy : ∀ i, y i ≤ x i) (k : ℕ) :
    numGrowthDirsProb x y k =
      (2 : ℝ) ^ k * (∏ i, ((x i : ℝ) - (y i : ℝ) + 1)) / (totalAttachments x y : ℝ) *
        (elemSymm k (fun i ↦ (y i : ℝ) / ((x i : ℝ) - (y i : ℝ) + 1)) -
          elemSymm k (fun i ↦ ((y i : ℝ) - 1) / ((x i : ℝ) - (y i : ℝ) + 1))) := by
  have ha : ∀ i, (x i : ℝ) - (y i : ℝ) + 1 ≠ 0 := by
    intro i
    have hle : (y i : ℝ) ≤ (x i : ℝ) := Nat.cast_le.mpr (hxy i)
    linarith
  rw [numGrowthDirsProb_eq_boxSliceSum hxy k,
    boxSliceSum_eq_prod_left_mul_elemSymm k ha,
    boxSliceSum_eq_prod_left_mul_elemSymm k ha]
  ring

end Distribution

/-! ### Moments $M^p$, generating function $\mathcal{M}(u)$, and differential formulas -/

section Moments

/-- The $p$-th moment $M^p = \sum_{k=1}^l k^p P(X = k)$ of the number of growth directions $X$. -/
noncomputable def growthMoment {l : ℕ} (x y : Fin l → ℕ+) (p : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 l, (k : ℝ) ^ p * numGrowthDirsProb x y k

/-- Unfolding equation for `growthMoment`. -/
theorem growthMoment_def {l : ℕ} (x y : Fin l → ℕ+) (p : ℕ) :
    growthMoment x y p = ∑ k ∈ Finset.Icc 1 l, (k : ℝ) ^ p * numGrowthDirsProb x y k := by
  rfl

@[simp, grind =]
theorem growthMoment_zero {l : ℕ} [NeZero l] (x y : Fin l → ℕ+) : growthMoment x y 0 = 1 := by
  simpa [growthMoment] using sum_Icc_numGrowthDirsProb x y

/-- Expectation-over-outcomes representation of `growthMoment`:
$M^p = \sum_{z \in \mathrm{boxSupport}(x, y)} X(z)^p P^z_{x,y}$. -/
theorem growthMoment_eq_sum_boxSupport {l : ℕ} (x y : Fin l → ℕ+) (p : ℕ) :
    growthMoment x y p =
      ∑ z ∈ boxSupport x y, (numGrowthDirs x z : ℝ) ^ p * boxProb x y z := by
  rw [growthMoment_def]
  have hmaps :
      ∀ z ∈ boxSupport x y, numGrowthDirs x z ∈ Finset.Icc 1 l := fun z hz ↦
    Finset.mem_Icc.mpr ⟨numGrowthDirs_pos_of_mem_boxSupport hz, numGrowthDirs_le x z⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [numGrowthDirsProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [(Finset.mem_filter.mp hz).2]

/-- Normalized moment generating function
$\mathcal{M}(u) = \prod_i (1 + \frac{y_i u}{x_i - y_i + 1}) -
\prod_i (1 + \frac{(y_i - 1) u}{x_i - y_i + 1})$. -/
noncomputable def momentGenFunc {l : ℕ} (x y : Fin l → ℕ+) (u : ℝ) : ℝ :=
  (∏ i, (1 + (y i : ℝ) * u / ((x i : ℝ) - (y i : ℝ) + 1))) -
    (∏ i, (1 + ((y i : ℝ) - 1) * u / ((x i : ℝ) - (y i : ℝ) + 1)))

/-- Unfolding equation for `momentGenFunc`. -/
theorem momentGenFunc_def {l : ℕ} (x y : Fin l → ℕ+) (u : ℝ) :
    momentGenFunc x y u =
      (∏ i, (1 + (y i : ℝ) * u / ((x i : ℝ) - (y i : ℝ) + 1))) -
        (∏ i, (1 + ((y i : ℝ) - 1) * u / ((x i : ℝ) - (y i : ℝ) + 1))) := by
  rfl

@[simp, grind =]
theorem momentGenFunc_unitBox {l : ℕ} (x : Fin l → ℕ+) (u : ℝ) :
    momentGenFunc x (unitBox l) u = (∏ i, (1 + u / (x i : ℝ))) - 1 := by
  simp [momentGenFunc, unitBox_apply]

/-- Expression of `momentGenFunc x y u` via `boxGenPoly` when $y_i \le x_i$ for all $i$. -/
theorem momentGenFunc_eq_inv_prod_mul_boxGenPoly_sub {l : ℕ} {x y : Fin l → ℕ+}
    (hxy : ∀ i, y i ≤ x i) (u : ℝ) :
    momentGenFunc x y u =
      (∏ i, ((x i : ℝ) - (y i : ℝ) + 1))⁻¹ *
        (boxGenPoly (fun i ↦ (x i : ℝ) - (y i : ℝ) + 1) (fun i ↦ (y i : ℝ)) u -
          boxGenPoly (fun i ↦ (x i : ℝ) - (y i : ℝ) + 1) (fun i ↦ (y i : ℝ) - 1) u) := by
  have ha : ∀ i, (x i : ℝ) - (y i : ℝ) + 1 ≠ 0 := by
    intro i
    have hle : (y i : ℝ) ≤ (x i : ℝ) := Nat.cast_le.mpr (hxy i)
    linarith
  have hprod : (∏ i, ((x i : ℝ) - (y i : ℝ) + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i
  rw [boxGenPoly_eq_prod_left_mul_prod_one_add ha,
    boxGenPoly_eq_prod_left_mul_prod_one_add ha, momentGenFunc_def]
  have h1 :
      (∏ i, (1 + u * (y i : ℝ) / ((x i : ℝ) - (y i : ℝ) + 1))) =
        ∏ i, (1 + (y i : ℝ) * u / ((x i : ℝ) - (y i : ℝ) + 1)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  have h2 :
      (∏ i, (1 + u * ((y i : ℝ) - 1) / ((x i : ℝ) - (y i : ℝ) + 1))) =
        ∏ i, (1 + ((y i : ℝ) - 1) * u / ((x i : ℝ) - (y i : ℝ) + 1)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [h1, h2, ← mul_sub, inv_mul_cancel_left₀ hprod]

/-- Expression of `momentGenFunc x y u` via the positive-index generating polynomial `boxGenPolyPos`
when $y_i \le x_i$ for all $i$, since the $k = 0$ term cancels between the two products. -/
theorem momentGenFunc_eq_inv_prod_mul_boxGenPolyPos_sub {l : ℕ} {x y : Fin l → ℕ+}
    (hxy : ∀ i, y i ≤ x i) (u : ℝ) :
    momentGenFunc x y u =
      (∏ i, ((x i : ℝ) - (y i : ℝ) + 1))⁻¹ *
        (boxGenPolyPos (fun i ↦ (x i : ℝ) - (y i : ℝ) + 1) (fun i ↦ (y i : ℝ)) u -
          boxGenPolyPos (fun i ↦ (x i : ℝ) - (y i : ℝ) + 1) (fun i ↦ (y i : ℝ) - 1) u) := by
  rw [momentGenFunc_eq_inv_prod_mul_boxGenPoly_sub hxy u, boxGenPolyPos_sub_eq_boxGenPoly_sub]

/-- At $u = 2$, `momentGenFunc x y 2` equals $|T| / \prod_i (x_i - y_i + 1)$ when $y_i \le x_i$. -/
theorem momentGenFunc_two_eq_totalAttachments {l : ℕ} {x y : Fin l → ℕ+}
    (hxy : ∀ i, y i ≤ x i) :
    momentGenFunc x y 2 =
      (totalAttachments x y : ℝ) / ∏ i, ((x i : ℝ) - (y i : ℝ) + 1) := by
  rw [momentGenFunc_eq_inv_prod_mul_boxGenPoly_sub hxy 2, boxGenPoly_eq_prod, boxGenPoly_eq_prod]
  have htot :
      (totalAttachments x y : ℝ) =
        (∏ i, ((x i : ℝ) + (y i : ℝ) + 1)) - (∏ i, ((x i : ℝ) + (y i : ℝ) - 1)) := by
    rw [totalAttachments_eq]
    have hle :
        (∏ i : Fin l, ((x i : ℕ) + (y i : ℕ) - 1)) ≤
          ∏ i : Fin l, ((x i : ℕ) + (y i : ℕ) + 1) := by
      gcongr with i
      omega
    rw [Nat.cast_sub hle, Nat.cast_prod, Nat.cast_prod]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by push_cast; rfl
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hpos : 1 ≤ (x i : ℕ) + (y i : ℕ) := by have := (x i).pos; omega
      rw [Nat.cast_sub hpos]
      push_cast
      rfl
  have hp1 :
      (∏ i : Fin l, ((x i : ℝ) - (y i : ℝ) + 1 + 2 * (y i : ℝ))) =
        ∏ i : Fin l, ((x i : ℝ) + (y i : ℝ) + 1) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  have hp2 :
      (∏ i : Fin l, ((x i : ℝ) - (y i : ℝ) + 1 + 2 * ((y i : ℝ) - 1))) =
        ∏ i : Fin l, ((x i : ℝ) + (y i : ℝ) - 1) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hp1, hp2, ← htot, div_eq_inv_mul]

/-- In positive dimension $l \ge 1$ with $y_i \le x_i$, $\mathcal{M}(u) > 0$ for every $u > 0$. -/
theorem momentGenFunc_pos_of_pos {l : ℕ} [NeZero l] {x y : Fin l → ℕ+}
    (hxy : ∀ i, y i ≤ x i) {u : ℝ} (hu : 0 < u) :
    0 < momentGenFunc x y u := by
  let A : Fin l → ℝ := fun i ↦ 1 + ((y i : ℝ) - 1) * u / ((x i : ℝ) - (y i : ℝ) + 1)
  let B : Fin l → ℝ := fun i ↦ 1 + (y i : ℝ) * u / ((x i : ℝ) - (y i : ℝ) + 1)
  have hd_pos : ∀ i, 0 < (x i : ℝ) - (y i : ℝ) + 1 := by
    intro i
    have hle : (y i : ℝ) ≤ (x i : ℝ) := Nat.cast_le.mpr (hxy i)
    linarith
  have hA_nonneg : ∀ i, 0 ≤ A i := by
    intro i
    have hy1 : 0 ≤ (y i : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (y i : ℝ) := Nat.one_le_cast.mpr (y i).pos
      linarith
    have hdiv : 0 ≤ ((y i : ℝ) - 1) * u / ((x i : ℝ) - (y i : ℝ) + 1) :=
      div_nonneg (mul_nonneg hy1 hu.le) (hd_pos i).le
    dsimp [A]
    linarith
  have hAB_lt : ∀ i, A i < B i := by
    intro i
    dsimp [A, B]
    have hlt : ((y i : ℝ) - 1) * u < (y i : ℝ) * u := by nlinarith
    linarith [div_lt_div_of_pos_right hlt (hd_pos i)]
  have hB_pos : ∀ i, 0 < B i := fun i ↦ (hA_nonneg i).trans_lt (hAB_lt i)
  let i₀ : Fin l := ⟨0, NeZero.pos l⟩
  rw [momentGenFunc_def, sub_pos]
  change (∏ i, A i) < ∏ i, B i
  rw [← Finset.mul_prod_erase Finset.univ A (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i₀)]
  have herase_le :
      (∏ j ∈ Finset.univ.erase i₀, A j) ≤ ∏ j ∈ Finset.univ.erase i₀, B j := by
    gcongr with j
    · intro k _
      exact hA_nonneg k
    · exact (hAB_lt j).le
  have herase_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, B j :=
    Finset.prod_pos fun j _ ↦ hB_pos j
  calc
    A i₀ * ∏ j ∈ Finset.univ.erase i₀, A j ≤ A i₀ * ∏ j ∈ Finset.univ.erase i₀, B j :=
      mul_le_mul_of_nonneg_left herase_le (hA_nonneg i₀)
    _ < B i₀ * ∏ j ∈ Finset.univ.erase i₀, B j :=
      mul_lt_mul_of_pos_right (hAB_lt i₀) herase_pos

/-- Positivity of $\mathcal{M}(2)$ in positive dimension when $y_i \le x_i$. -/
theorem momentGenFunc_two_pos {l : ℕ} [NeZero l] {x y : Fin l → ℕ+}
    (hxy : ∀ i, y i ≤ x i) : 0 < momentGenFunc x y 2 :=
  momentGenFunc_pos_of_pos hxy zero_lt_two

/-- Smooth differentiability of the polynomial generating function `momentGenFunc x y` on `ℝ`. -/
theorem differentiable_momentGenFunc {l : ℕ} (x y : Fin l → ℕ+) :
    Differentiable ℝ (momentGenFunc x y) := by
  unfold momentGenFunc
  fun_prop

/-- Euler differential-operator formula for the $p$-th moment of the number of growth directions:
$M^p = \frac{(u \partial_u)^p \mathcal{M}(u)}{\mathcal{M}(u)} \big|_{u=2}$ for $l \ge 1$ and
$y_i \le x_i$. -/
theorem growthMoment_eq_eulerDerivOp {l : ℕ} [NeZero l] {x y : Fin l → ℕ+}
    (hxy : ∀ i, y i ≤ x i) (p : ℕ) :
    growthMoment x y p =
      ((eulerDerivOp^[p]) (momentGenFunc x y) 2) / momentGenFunc x y 2 := by
  let a : Fin l → ℝ := fun i ↦ (x i : ℝ) - (y i : ℝ) + 1
  let b : Fin l → ℝ := fun i ↦ (y i : ℝ)
  let c : Fin l → ℝ := fun i ↦ (y i : ℝ) - 1
  have ha_ne : (∏ i, a i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hle : (y i : ℝ) ≤ (x i : ℝ) := Nat.cast_le.mpr (hxy i)
    dsimp [a]
    linarith
  have htot_ne : (totalAttachments x y : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (totalAttachments_pos x y).ne'
  have hM :
      momentGenFunc x y = fun u ↦ (∏ i, a i)⁻¹ * (boxGenPolyPos a b u - boxGenPolyPos a c u) :=
    funext fun u ↦ momentGenFunc_eq_inv_prod_mul_boxGenPolyPos_sub hxy u
  rw [momentGenFunc_two_eq_totalAttachments hxy, hM, eulerDerivOp_iter_const_mul,
    eulerDerivOp_iter_boxGenPolyPos_sub, eulerDerivOp_iter_boxGenPolyPos,
    eulerDerivOp_iter_boxGenPolyPos, ← Finset.sum_sub_distrib, growthMoment_def]
  have hdiv :
      ((∏ i, a i)⁻¹ *
          ∑ k ∈ Finset.Icc 1 l,
            ((k : ℝ) ^ p * (2 : ℝ) ^ k * boxSliceSum k a b -
              (k : ℝ) ^ p * (2 : ℝ) ^ k * boxSliceSum k a c)) /
        ((totalAttachments x y : ℝ) / ∏ i, a i) =
        (∑ k ∈ Finset.Icc 1 l,
          ((k : ℝ) ^ p * (2 : ℝ) ^ k * boxSliceSum k a b -
            (k : ℝ) ^ p * (2 : ℝ) ^ k * boxSliceSum k a c)) /
          (totalAttachments x y : ℝ) := by
    field_simp
  rw [hdiv, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [numGrowthDirsProb_eq_boxSliceSum hxy k]
  dsimp [a, b, c]
  ring

/-- Logarithmic derivative formula for the expected number of growth directions:
$M^1 = 2 (\ln \mathcal{M}(u))' |_{u=2}$ for $l \ge 1$ and $y_i \le x_i$. -/
theorem growthMoment_one_eq_two_mul_deriv_log {l : ℕ} [NeZero l] {x y : Fin l → ℕ+}
    (hxy : ∀ i, y i ≤ x i) :
    growthMoment x y 1 = 2 * deriv (fun u ↦ Real.log (momentGenFunc x y u)) 2 := by
  rw [growthMoment_eq_eulerDerivOp hxy 1, Function.iterate_one, eulerDerivOp_apply,
    deriv.log ((differentiable_momentGenFunc x y).differentiableAt)
      (momentGenFunc_two_pos hxy).ne',
    mul_div_assoc]

end Moments

end Papers.arxiv_2312_03168

end
