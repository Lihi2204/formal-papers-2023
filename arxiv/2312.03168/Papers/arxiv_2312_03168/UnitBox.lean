module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasha Rozhkovskaya, "Lattice aggregations of boxes and symmetric functions", arXiv:2312.03168
(v1), https://arxiv.org/abs/2312.03168. Original paper copyright (c) 2023 Natasha Rozhkovskaya,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/
public import Papers.arxiv_2312_03168.GrowthDirections

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Aggregation with a Unit Box and the Induced Markov Chain

This module formalizes Section 5 ("Aggregation with a unit box") of Natasha Rozhkovskaya,
*"Lattice aggregations of boxes and symmetric functions"*, `arXiv:2312.03168v1`.

Specializing $y = 1^l = (1, \dots, 1)$ simplifies the box-aggregation formulas: each aggregated box
$z$ (`x + 1^l → z`) has the form `addIndicatorBox x I` ($x + \sum_{j \in I} e_j$) for a unique
nonempty coordinate subset $I \subseteq \{0, \dots, l - 1\}$. We prove the attachment count,
transition probability, growth-direction distribution, and first-moment formulas, evaluate the
two- and three-dimensional examples, analyze the large-box asymptotic limit of the expected number
of growth directions, and formalize the $n$-step Markov chain together with its multidimensional
weighted-Delannoy recurrence.

## Main declarations

* `Papers.arxiv_2312_03168.addIndicatorBox`, `Papers.arxiv_2312_03168.subIndicatorBox`:
  incrementing or decrementing
  selected coordinates of an $l$-dimensional box by $1$.
* `Papers.arxiv_2312_03168.totalAttachments_unitBox`,
  `Papers.arxiv_2312_03168.boxAggregatesTo_unitBox_iff`,
  `Papers.arxiv_2312_03168.boxSupport_unitBox`,
  `Papers.arxiv_2312_03168.attachmentCount_unitBox_addIndicatorBox`,
  `Papers.arxiv_2312_03168.boxProb_unitBox_addIndicatorBox`,
  `Papers.arxiv_2312_03168.numGrowthDirsProb_unitBox`,
  `Papers.arxiv_2312_03168.growthMoment_one_unitBox`,
  `Papers.arxiv_2312_03168.growthMoment_one_unitBox_eq_prod`:
  explicit formulas for aggregation with a unit box $1^l$.
* `Papers.arxiv_2312_03168.growthMoment_one_unitBox_two`,
  `Papers.arxiv_2312_03168.growthMoment_one_unitBox_two_lt_two`,
  `Papers.arxiv_2312_03168.growthMoment_one_unitBox_three`,
  `Papers.arxiv_2312_03168.growthMoment_one_unitBox_three_lt_two`: explicit two- and
  three-dimensional mean
  growth-direction formulas and upper bounds $M < 2$.
* `Papers.arxiv_2312_03168.cor51CounterexampleSeq`,
  `Papers.arxiv_2312_03168.cor51_isBigO_counterexample`,
  `Papers.arxiv_2312_03168.tendsto_growthMoment_one_unitBox_of_tendsto_atTop`,
  `Papers.arxiv_2312_03168.tendsto_growthMoment_one_unitBox_of_isTheta`: counterexample to the
  literal
  $x_i = O(N)$ hypothesis and sharp asymptotic convergence $M \to 1$ when every coordinate diverges
  (in particular when $x_i = \Theta(N)$).
* `Papers.arxiv_2312_03168.unitBoxStepProb`, `Papers.arxiv_2312_03168.unitBoxStepProbExt`,
  `Papers.arxiv_2312_03168.delannoyWeight`: the $n$-step transition probability $p^{(n)}_{x, z}$
  of repeated
  unit-box aggregation, its zero-extension to $\mathbb{N}^l$, and the weighted-Delannoy coefficients
  $A_I(z)$.
* `Papers.arxiv_2312_03168.unitBoxStepProb_succ_two`,
  `Papers.arxiv_2312_03168.unitBoxStepProb_succ_two_of_two_le`,
  `Papers.arxiv_2312_03168.unitBoxStepProb_succ_eq_sum_delannoyWeight`,
  `Papers.arxiv_2312_03168.unitBoxStepProb_succ_eq_sum_delannoyWeight_of_two_le`: two-dimensional
  and
  $l$-dimensional recurrences for $p^{(n)}_{x, z}$.

## Source correspondence

* Section 5.1, Proposition 5.1 (Eqs. (5.1)–(5.2), lines 661–703):
  `totalAttachments_unitBox`, `boxAggregatesTo_unitBox_iff`, `boxProb_unitBox_addIndicatorBox`,
  `numGrowthDirsProb_unitBox`, `growthMoment_one_unitBox`.
* Section 5.1, two- and three-dimensional examples (lines 705–717):
  `growthMoment_one_unitBox_two`, `growthMoment_one_unitBox_two_lt_two`,
  `growthMoment_one_unitBox_three`, `growthMoment_one_unitBox_three_lt_two`,
  `growthMoment_one_unitBox_three_self`.
* Section 5.1, asymptotic corollary (lines 718–730): `growthMoment_one_unitBox_eq_prod`,
  `cor51_isBigO_counterexample`, `tendsto_growthMoment_one_unitBox_of_tendsto_atTop`,
  `tendsto_growthMoment_one_unitBox_of_isTheta`.
* Section 5.2, Example 5.3 and Eq. (5.3) (lines 732–770): `unitBoxStepProb`,
  `boxProb_unitBox_two_both`, `boxProb_unitBox_two_first`, `boxProb_unitBox_two_second`,
  `unitBoxStepProb_succ_two`, `unitBoxStepProb_succ_two_of_two_le`, `delannoyWeight`,
  `unitBoxStepProb_succ_eq_sum_delannoyWeight`,
  `unitBoxStepProb_succ_eq_sum_delannoyWeight_of_two_le`.

## Formalization Notes

In Section 5.1 of `arXiv:2312.03168v1` (lines 718–729), the asymptotic corollary assumes
$x_i = O(N)$ as $N \to \infty$ for all $i = 1, \dots, l$ and concludes $M \to 1$. Under standard
big-$O$ notation (`Asymptotics.IsBigO`), $x_i = O(N)$ is an upper bound only and permits some side
lengths to remain bounded while another grows linearly; for $x(N) = (N + 1, 1, 1)$ in dimension
$l = 3$, every coordinate satisfies $x_i(N) = O(N)$, yet $M(N) = (6N + 27)/(4N + 13) \to 3/2 \ne 1$
(`cor51_isBigO_counterexample`). The conclusion $M \to 1$ holds whenever $x_i(N) \to \infty$ in
every coordinate (`tendsto_growthMoment_one_unitBox_of_tendsto_atTop`), and in particular when
$x_i(N) = \Theta(N)$ (`tendsto_growthMoment_one_unitBox_of_isTheta`).
-/

public section

namespace Papers.arxiv_2312_03168

/-! ### Unit-box aggregation formulas -/

section UnitBoxProps

/-- Box obtained from `x` by incrementing side lengths by $1$ in the coordinate directions $I$:
$z = x + \sum_{j \in I} e_j$. -/
def addIndicatorBox {l : ℕ} (x : Fin l → ℕ+) (I : Finset (Fin l)) : Fin l → ℕ+ :=
  fun i ↦ if i ∈ I then x i + 1 else x i

/-- Unfolding equation for `addIndicatorBox`. -/
theorem addIndicatorBox_def {l : ℕ} (x : Fin l → ℕ+) (I : Finset (Fin l)) :
    addIndicatorBox x I = fun i ↦ if i ∈ I then x i + 1 else x i := by
  rfl

@[simp, grind =]
theorem addIndicatorBox_apply {l : ℕ} (x : Fin l → ℕ+) (I : Finset (Fin l)) (i : Fin l) :
    addIndicatorBox x I i = if i ∈ I then x i + 1 else x i := by
  rfl

@[simp, grind =]
theorem addIndicatorBox_empty {l : ℕ} (x : Fin l → ℕ+) : addIndicatorBox x ∅ = x := by
  ext i
  simp

@[simp, grind =]
theorem growthDirSet_addIndicatorBox {l : ℕ} (x : Fin l → ℕ+) (I : Finset (Fin l)) :
    growthDirSet x (addIndicatorBox x I) = I := by
  ext i
  by_cases hi : i ∈ I
  · simp only [mem_growthDirSet, addIndicatorBox_apply, hi, ↓reduceIte, iff_true,
      ← PNat.coe_lt_coe, PNat.add_coe, PNat.val_ofNat]
    omega
  · simp [mem_growthDirSet, hi]

/-- Distinct direction subsets produce distinct incremented boxes `addIndicatorBox x I`. -/
theorem addIndicatorBox_injective {l : ℕ} (x : Fin l → ℕ+) :
    Function.Injective (addIndicatorBox x) := by
  intro I J h
  rw [← growthDirSet_addIndicatorBox x I, ← growthDirSet_addIndicatorBox x J, h]

private lemma unitBox_le {l : ℕ} (x : Fin l → ℕ+) (i : Fin l) : unitBox l i ≤ x i := by
  rw [unitBox_apply, ← PNat.coe_le_coe, PNat.val_ofNat]
  exact (x i).pos

/-- Total number of ways for a unit box $1^l$ to attach to $x$:
$|T| = \prod_{i=1}^l (x_i + 2) - \prod_{i=1}^l x_i$. -/
theorem totalAttachments_unitBox {l : ℕ} (x : Fin l → ℕ+) :
    totalAttachments x (unitBox l) = (∏ i, ((x i : ℕ) + 2)) - (∏ i, (x i : ℕ)) := by
  rw [totalAttachments_eq]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_ <;> simp [unitBox_apply]

/-- Real-cast form of `totalAttachments_unitBox`:
$(|T| : \mathbb{R}) = \prod_i (x_i + 2) - \prod_i x_i$. -/
theorem totalAttachments_unitBox_cast {l : ℕ} (x : Fin l → ℕ+) :
    (totalAttachments x (unitBox l) : ℝ) = (∏ i, ((x i : ℝ) + 2)) - (∏ i, (x i : ℝ)) := by
  rw [totalAttachments_unitBox]
  have hle : (∏ i : Fin l, (x i : ℕ)) ≤ ∏ i : Fin l, ((x i : ℕ) + 2) := by
    gcongr with i
    omega
  rw [Nat.cast_sub hle, Nat.cast_prod, Nat.cast_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by push_cast; rfl

/-- Characterization of unit-box aggregation outcomes: $x + 1^l \to z$ holds if and only if
$z = x + \sum_{j \in I} e_j$ for some nonempty direction subset $I \subseteq \mathrm{Fin}\, l$. -/
theorem boxAggregatesTo_unitBox_iff {l : ℕ} (x z : Fin l → ℕ+) :
    BoxAggregatesTo x (unitBox l) z ↔
      ∃ I : Finset (Fin l), I.Nonempty ∧ z = addIndicatorBox x I := by
  constructor
  · intro h
    refine ⟨growthDirSet x z,
      growthDirSet_nonempty_of_mem_boxSupport (mem_boxSupport_iff.mpr h), ?_⟩
    obtain ⟨hb, _⟩ := (boxAggregatesTo_iff x (unitBox l) z).mp h
    funext i
    rw [← PNat.coe_inj]
    have hbi := hb i
    have h1 : (x i : ℕ) ≤ (z i : ℕ) := (le_max_left (x i) (unitBox l i)).trans hbi.1
    have h2 : (z i : ℕ) ≤ (x i : ℕ) + 1 := by
      have h2' : (z i : ℕ) ≤ (x i : ℕ) + (unitBox l i : ℕ) := hbi.2
      simpa [unitBox_apply] using h2'
    by_cases hi : i ∈ growthDirSet x z
    · have hlt : (x i : ℕ) < (z i : ℕ) := mem_growthDirSet.mp hi
      simp only [addIndicatorBox_apply, hi, ↓reduceIte, PNat.add_coe, PNat.val_ofNat]
      omega
    · have hnlt : ¬ (x i : ℕ) < (z i : ℕ) := fun hlt ↦ hi (mem_growthDirSet.mpr hlt)
      simp only [addIndicatorBox_apply, hi, ↓reduceIte]
      omega
  · rintro ⟨I, ⟨j₀, hj₀⟩, rfl⟩
    rw [boxAggregatesTo_iff]
    refine ⟨fun i ↦ ?_, j₀, ?_⟩
    · rw [unitBox_apply]
      by_cases hi : i ∈ I
      · simp only [addIndicatorBox_apply, hi, ↓reduceIte, max_le_iff]
        refine ⟨⟨?_, ?_⟩, le_rfl⟩ <;>
        · rw [← PNat.coe_le_coe, PNat.add_coe, PNat.val_ofNat]
          have := (x i).pos
          omega
      · simp only [addIndicatorBox_apply, hi, ↓reduceIte, max_le_iff]
        refine ⟨⟨le_rfl, ?_⟩, ?_⟩
        · exact unitBox_apply i ▸ unitBox_le x i
        · rw [← PNat.coe_le_coe, PNat.add_coe, PNat.val_ofNat]
          omega
    · simp [addIndicatorBox_apply, hj₀, unitBox_apply]

/-- Explicit description of `boxSupport x (unitBox l)` as the image of all nonempty subsets of
`Fin l` under `addIndicatorBox x`. -/
theorem boxSupport_unitBox {l : ℕ} (x : Fin l → ℕ+) :
    boxSupport x (unitBox l) =
      ((Finset.univ : Finset (Fin l)).powerset.erase ∅).image (addIndicatorBox x) := by
  ext z
  simp only [mem_boxSupport_iff, boxAggregatesTo_unitBox_iff, Finset.mem_image, Finset.mem_erase,
    Finset.mem_powerset, Finset.subset_univ, and_true, Finset.nonempty_iff_ne_empty]
  exact ⟨fun ⟨I, hI, hz⟩ ↦ ⟨I, hI, hz.symm⟩, fun ⟨I, hI, hz⟩ ↦ ⟨I, hI, hz.symm⟩⟩

/-- Transition probability to `addIndicatorBox x I` written over the complementary directions
`Finset.univ \ I`:
$P^{x + \sum_{j \in I} e_j}_{x, 1^l} = \frac{2^{|I|} \prod_{j \notin I} x_j}{|T|}$ for nonempty
$I$. -/
theorem boxProb_unitBox_addIndicatorBox_eq_compl {l : ℕ} (x : Fin l → ℕ+) {I : Finset (Fin l)}
    (hI : I.Nonempty) :
    boxProb x (unitBox l) (addIndicatorBox x I) =
      (2 : ℝ) ^ I.card * (∏ j ∈ Finset.univ \ I, (x j : ℝ)) /
        (totalAttachments x (unitBox l) : ℝ) := by
  have hprob : boxProb x (unitBox l) (addIndicatorBox x I) = growthSetProb x (unitBox l) I :=
    (growthSetProb_unitBox x hI).symm
  rw [hprob, growthSetProb_eq (unitBox_le x) I]
  obtain ⟨j₀, hj₀⟩ := hI
  have hp1 : (∏ j ∈ I, (unitBox l j : ℝ)) = 1 := by simp [unitBox_apply]
  have hp0 : (∏ j ∈ I, ((unitBox l j : ℝ) - 1)) = 0 := by
    refine Finset.prod_eq_zero hj₀ ?_
    simp [unitBox_apply]
  have hcompl :
      (∏ j ∈ Finset.univ \ I, ((x j : ℝ) - (unitBox l j : ℝ) + 1)) =
        ∏ j ∈ Finset.univ \ I, (x j : ℝ) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [unitBox_apply]
  rw [hp1, hp0, hcompl]
  ring

/-- Unit-box transition probability formula:
$P^{x + \sum_{j \in I} e_j}_{x, 1^l} = \frac{2^{|I|} x_1 \cdots x_l}{(\prod_{j \in I} x_j) |T|}$
for nonempty $I$. -/
theorem boxProb_unitBox_addIndicatorBox {l : ℕ} (x : Fin l → ℕ+) {I : Finset (Fin l)}
    (hI : I.Nonempty) :
    boxProb x (unitBox l) (addIndicatorBox x I) =
      (2 : ℝ) ^ I.card * (∏ i, (x i : ℝ)) /
        ((∏ j ∈ I, (x j : ℝ)) * (totalAttachments x (unitBox l) : ℝ)) := by
  rw [boxProb_unitBox_addIndicatorBox_eq_compl x hI,
    ← Finset.prod_sdiff (Finset.subset_univ I) (f := fun i ↦ (x i : ℝ))]
  have hprod_ne : (∏ j ∈ I, (x j : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (x j).pos.ne'
  field_simp

/-- Prescribed-direction probability `growthSetProb x (unitBox l) I` for nonempty $I$. -/
theorem growthSetProb_unitBox_eq {l : ℕ} (x : Fin l → ℕ+) {I : Finset (Fin l)}
    (hI : I.Nonempty) :
    growthSetProb x (unitBox l) I =
      (2 : ℝ) ^ I.card * (∏ i, (x i : ℝ)) /
        ((∏ j ∈ I, (x j : ℝ)) * (totalAttachments x (unitBox l) : ℝ)) := by
  rw [growthSetProb_unitBox x hI, ← addIndicatorBox_def, boxProb_unitBox_addIndicatorBox x hI]

/-- Exact natural-number multiplicity count for `addIndicatorBox x I` in $x + 1^l$ when $I$ is
nonempty: `attachmentCount x (unitBox l) (addIndicatorBox x I) = 2 ^ I.card * ∏ j ∉ I, x j`. -/
theorem attachmentCount_unitBox_addIndicatorBox {l : ℕ} (x : Fin l → ℕ+) {I : Finset (Fin l)}
    (hI : I.Nonempty) :
    attachmentCount x (unitBox l) (addIndicatorBox x I) =
      2 ^ I.card * (∏ j ∈ Finset.univ \ I, (x j : ℕ)) := by
  have ⟨i₀, _⟩ := hI
  let _ : NeZero l := ⟨(Fin.pos i₀).ne'⟩
  have htot_ne : (totalAttachments x (unitBox l) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (totalAttachments_pos x (unitBox l)).ne'
  have heq := boxProb_unitBox_addIndicatorBox_eq_compl x hI
  rw [boxProb_eq_div, div_eq_div_iff htot_ne htot_ne] at heq
  have hnum : (attachmentCount x (unitBox l) (addIndicatorBox x I) : ℝ) =
      (2 : ℝ) ^ I.card * (∏ j ∈ Finset.univ \ I, (x j : ℝ)) :=
    mul_right_cancel₀ htot_ne heq
  exact_mod_cast hnum

/-- Probability that $x + 1^l$ grows by $1$ in $k$ directions (Proposition 5.1(3), Eq. (5.2),
$1 \le k \le l$): $P(X = k) = \frac{2^k E_{l - k}(x_1, \dots, x_l)}{|T|}$. -/
theorem numGrowthDirsProb_unitBox {l : ℕ} (x : Fin l → ℕ+) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l) :
    numGrowthDirsProb x (unitBox l) k =
      (2 : ℝ) ^ k * elemSymm (l - k) (fun i ↦ (x i : ℝ)) /
        (totalAttachments x (unitBox l) : ℝ) := by
  rw [numGrowthDirsProb_eq_boxSliceSum (unitBox_le x) k]
  have ha : (fun i : Fin l ↦ (x i : ℝ) - (unitBox l i : ℝ) + 1) = fun i ↦ (x i : ℝ) := by
    ext i
    simp [unitBox_apply]
  have hb1 : (fun i : Fin l ↦ (unitBox l i : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext i
    simp [unitBox_apply]
  have hb0 : (fun i : Fin l ↦ (unitBox l i : ℝ) - 1) = fun _ ↦ (0 : ℝ) := by
    ext i
    simp [unitBox_apply]
  rw [ha, hb1, hb0, boxSliceSum_ones_right hkl, boxSliceSum_zeros_right hk1]
  ring

/-- Expected number of growth directions when aggregating $x$ with a unit box $1^l$:
$M = \frac{\sum_{i=1}^l \frac{2}{2 + x_i}}{1 - \prod_{i=1}^l \frac{x_i}{x_i + 2}}$. -/
theorem growthMoment_one_unitBox {l : ℕ} [NeZero l] (x : Fin l → ℕ+) :
    growthMoment x (unitBox l) 1 =
      (∑ i, (2 : ℝ) / (2 + (x i : ℝ))) /
        (1 - ∏ i, ((x i : ℝ) / ((x i : ℝ) + 2))) := by
  rw [growthMoment_eq_eulerDerivOp (unitBox_le x) 1, Function.iterate_one]
  have hM : momentGenFunc x (unitBox l) = fun u ↦ (∏ i, (1 + u / (x i : ℝ))) - 1 :=
    funext fun u ↦ momentGenFunc_unitBox x u
  have hx_ne : ∀ i : Fin l, (x i : ℝ) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (x i).pos.ne'
  have h2x_ne : ∀ i : Fin l, (2 : ℝ) + (x i : ℝ) ≠ 0 := by
    intro i
    have : (0 : ℝ) < (x i : ℝ) := Nat.cast_pos.mpr (x i).pos
    linarith
  have hx2_ne : ∀ i : Fin l, (x i : ℝ) + 2 ≠ 0 := fun i ↦ by have := h2x_ne i; linarith
  rw [hM, eulerDerivOp_sub_const, eulerDerivOp_prod_one_add_div hx_ne h2x_ne]
  dsimp only
  let P : ℝ := ∏ i : Fin l, (1 + 2 / (x i : ℝ))
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun i _ ↦ ?_
    have : (0 : ℝ) < (x i : ℝ) := Nat.cast_pos.mpr (x i).pos
    positivity
  have hPinv : P⁻¹ = ∏ i : Fin l, ((x i : ℝ) / ((x i : ℝ) + 2)) := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have := hx_ne i
    have := hx2_ne i
    field_simp
  rw [← hPinv]
  change ((∑ i, 2 / (2 + (x i : ℝ))) * P) / (P - 1) =
    (∑ i, 2 / (2 + (x i : ℝ))) / (1 - P⁻¹)
  have hP_ne : P ≠ 0 := hP_pos.ne'
  have hP1 : P - 1 = P * (1 - P⁻¹) := by field_simp
  rw [mul_comm _ P, hP1, mul_div_mul_left _ _ hP_ne]

/-- Expanded polynomial-ratio form of the expected number of growth directions:
$M = \frac{2 \sum_{i=1}^l \prod_{j \ne i} (x_j + 2)}
{\prod_{i=1}^l (x_i + 2) - \prod_{i=1}^l x_i}$. -/
theorem growthMoment_one_unitBox_eq_prod {l : ℕ} [NeZero l] (x : Fin l → ℕ+) :
    growthMoment x (unitBox l) 1 =
      (2 * ∑ i, ∏ j ∈ Finset.univ.erase i, ((x j : ℝ) + 2)) /
        ((∏ i, ((x i : ℝ) + 2)) - (∏ i, (x i : ℝ))) := by
  rw [growthMoment_one_unitBox x]
  let Q : ℝ := ∏ i : Fin l, ((x i : ℝ) + 2)
  have hx2_pos : ∀ i : Fin l, 0 < (x i : ℝ) + 2 := by
    intro i
    have : (0 : ℝ) < (x i : ℝ) := Nat.cast_pos.mpr (x i).pos
    linarith
  have hQ_ne : Q ≠ 0 := (Finset.prod_pos fun i _ ↦ hx2_pos i).ne'
  have hnum :
      (∑ i, (2 : ℝ) / (2 + (x i : ℝ))) * Q =
        2 * ∑ i, ∏ j ∈ Finset.univ.erase i, ((x j : ℝ) + 2) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : Q = ((x i : ℝ) + 2) * ∏ j ∈ Finset.univ.erase i, ((x j : ℝ) + 2) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ (x j : ℝ) + 2) (Finset.mem_univ i)).symm
    rw [hsplit]
    have hne : (2 : ℝ) + (x i : ℝ) ≠ 0 := by linarith [hx2_pos i]
    field_simp
    ring
  have hden :
      (1 - ∏ i, ((x i : ℝ) / ((x i : ℝ) + 2))) * Q =
        (∏ i, ((x i : ℝ) + 2)) - (∏ i, (x i : ℝ)) := by
    rw [sub_mul, one_mul]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact div_mul_cancel₀ (x i : ℝ) (hx2_pos i).ne'
  rw [← mul_div_mul_right _ _ hQ_ne, hnum, hden]

end UnitBoxProps

/-! ### Explicit formulas in dimensions $2$ and $3$ -/

section ExamplesDim23

/-- For any two-dimensional rectangle $x = (x_0, x_1)$, the expected number of growth directions
under unit-square aggregation is $M = 1 + \frac{2}{x_0 + x_1 + 2}$. -/
theorem growthMoment_one_unitBox_two (x : Fin 2 → ℕ+) :
    growthMoment x (unitBox 2) 1 = 1 + 2 / ((x 0 : ℝ) + (x 1 : ℝ) + 2) := by
  rw [growthMoment_one_unitBox x, Fin.sum_univ_two, Fin.prod_univ_two]
  have hx0 : (0 : ℝ) < (x 0 : ℝ) := Nat.cast_pos.mpr (x 0).pos
  have hx1 : (0 : ℝ) < (x 1 : ℝ) := Nat.cast_pos.mpr (x 1).pos
  have hd0 : (2 : ℝ) + (x 0 : ℝ) ≠ 0 := by linarith
  have hd1 : (2 : ℝ) + (x 1 : ℝ) ≠ 0 := by linarith
  have hd0' : (x 0 : ℝ) + 2 ≠ 0 := by linarith
  have hd1' : (x 1 : ℝ) + 2 ≠ 0 := by linarith
  have hsum : (x 0 : ℝ) + (x 1 : ℝ) + 2 ≠ 0 := by linarith
  have hdiff : ((x 0 : ℝ) + 2) * ((x 1 : ℝ) + 2) - (x 0 : ℝ) * (x 1 : ℝ) ≠ 0 := by nlinarith
  field_simp
  ring

/-- Rational-fraction form of `growthMoment_one_unitBox_two`:
$M = \frac{x_0 + x_1 + 4}{x_0 + x_1 + 2}$. -/
theorem growthMoment_one_unitBox_two_eq_div (x : Fin 2 → ℕ+) :
    growthMoment x (unitBox 2) 1 =
      ((x 0 : ℝ) + (x 1 : ℝ) + 4) / ((x 0 : ℝ) + (x 1 : ℝ) + 2) := by
  rw [growthMoment_one_unitBox_two x]
  have hx0 : (0 : ℝ) < (x 0 : ℝ) := Nat.cast_pos.mpr (x 0).pos
  have hx1 : (0 : ℝ) < (x 1 : ℝ) := Nat.cast_pos.mpr (x 1).pos
  have hsum : (x 0 : ℝ) + (x 1 : ℝ) + 2 ≠ 0 := by linarith
  field_simp
  ring

/-- For every two-dimensional rectangle $x$, the expected number of growth directions satisfies
$M < 2$. -/
theorem growthMoment_one_unitBox_two_lt_two (x : Fin 2 → ℕ+) :
    growthMoment x (unitBox 2) 1 < 2 := by
  rw [growthMoment_one_unitBox_two x]
  have hx0 : (1 : ℝ) ≤ (x 0 : ℝ) := Nat.one_le_cast.mpr (x 0).pos
  have hx1 : (1 : ℝ) ≤ (x 1 : ℝ) := Nat.one_le_cast.mpr (x 1).pos
  have hdiv : 2 / ((x 0 : ℝ) + (x 1 : ℝ) + 2) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

/-- For any three-dimensional box $x = (x_0, x_1, x_2)$, the expected number of growth directions
under unit-cube aggregation is
$M = 1 + \frac{2(x_0 + x_1 + x_2) + 8}{x_0 x_1 + x_0 x_2 + x_1 x_2 + 2(x_0 + x_1 + x_2) + 4}$. -/
theorem growthMoment_one_unitBox_three (x : Fin 3 → ℕ+) :
    growthMoment x (unitBox 3) 1 =
      1 + (2 * ((x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)) + 8) /
        ((x 0 : ℝ) * (x 1 : ℝ) + (x 0 : ℝ) * (x 2 : ℝ) + (x 1 : ℝ) * (x 2 : ℝ) +
          2 * ((x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)) + 4) := by
  rw [growthMoment_one_unitBox x, Fin.sum_univ_three, Fin.prod_univ_three]
  have hx0 : (0 : ℝ) < (x 0 : ℝ) := Nat.cast_pos.mpr (x 0).pos
  have hx1 : (0 : ℝ) < (x 1 : ℝ) := Nat.cast_pos.mpr (x 1).pos
  have hx2 : (0 : ℝ) < (x 2 : ℝ) := Nat.cast_pos.mpr (x 2).pos
  have hd0 : (2 : ℝ) + (x 0 : ℝ) ≠ 0 := by linarith
  have hd1 : (2 : ℝ) + (x 1 : ℝ) ≠ 0 := by linarith
  have hd2 : (2 : ℝ) + (x 2 : ℝ) ≠ 0 := by linarith
  have hd0' : (x 0 : ℝ) + 2 ≠ 0 := by linarith
  have hd1' : (x 1 : ℝ) + 2 ≠ 0 := by linarith
  have hd2' : (x 2 : ℝ) + 2 ≠ 0 := by linarith
  have hden :
      (x 0 : ℝ) * (x 1 : ℝ) + (x 0 : ℝ) * (x 2 : ℝ) + (x 1 : ℝ) * (x 2 : ℝ) +
        2 * ((x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)) + 4 ≠ 0 := by positivity
  have hdiff :
      ((x 0 : ℝ) + 2) * ((x 1 : ℝ) + 2) * ((x 2 : ℝ) + 2) -
        (x 0 : ℝ) * (x 1 : ℝ) * (x 2 : ℝ) ≠ 0 := by nlinarith
  field_simp
  ring

/-- Rational-fraction form of `growthMoment_one_unitBox_three`:
$M = \frac{x_0 x_1 + x_0 x_2 + x_1 x_2 + 4(x_0 + x_1 + x_2) + 12}
{x_0 x_1 + x_0 x_2 + x_1 x_2 + 2(x_0 + x_1 + x_2) + 4}$. -/
theorem growthMoment_one_unitBox_three_eq_div (x : Fin 3 → ℕ+) :
    growthMoment x (unitBox 3) 1 =
      ((x 0 : ℝ) * (x 1 : ℝ) + (x 0 : ℝ) * (x 2 : ℝ) + (x 1 : ℝ) * (x 2 : ℝ) +
        4 * ((x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)) + 12) /
      ((x 0 : ℝ) * (x 1 : ℝ) + (x 0 : ℝ) * (x 2 : ℝ) + (x 1 : ℝ) * (x 2 : ℝ) +
        2 * ((x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)) + 4) := by
  rw [growthMoment_one_unitBox_three x]
  have hx0 : (0 : ℝ) < (x 0 : ℝ) := Nat.cast_pos.mpr (x 0).pos
  have hx1 : (0 : ℝ) < (x 1 : ℝ) := Nat.cast_pos.mpr (x 1).pos
  have hx2 : (0 : ℝ) < (x 2 : ℝ) := Nat.cast_pos.mpr (x 2).pos
  have hden :
      (x 0 : ℝ) * (x 1 : ℝ) + (x 0 : ℝ) * (x 2 : ℝ) + (x 1 : ℝ) * (x 2 : ℝ) +
        2 * ((x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)) + 4 ≠ 0 := by positivity
  field_simp
  ring

/-- For every three-dimensional box $x \ne (1, 1, 1)$, $x_0 x_1 + x_0 x_2 + x_1 x_2 > 4$ and hence
$M < 2$. -/
theorem growthMoment_one_unitBox_three_lt_two {x : Fin 3 → ℕ+} (hx : x ≠ unitBox 3) :
    growthMoment x (unitBox 3) 1 < 2 := by
  have hex : (2 : ℝ) ≤ (x 0 : ℝ) ∨ (2 : ℝ) ≤ (x 1 : ℝ) ∨ (2 : ℝ) ≤ (x 2 : ℝ) := by
    by_contra! hlt
    apply hx
    funext i
    rw [← PNat.coe_inj, unitBox_apply, PNat.val_ofNat]
    fin_cases i
    · simp only [Fin.zero_eta]
      have h0 : (x 0 : ℕ) < 2 := by exact_mod_cast hlt.1
      have hp0 := (x 0).pos; omega
    · simp only [Fin.mk_one]
      have h1 : (x 1 : ℕ) < 2 := by exact_mod_cast hlt.2.1
      have hp1 := (x 1).pos; omega
    · simp only [Fin.reduceFinMk]
      have h2 : (x 2 : ℕ) < 2 := by exact_mod_cast hlt.2.2
      have hp2 := (x 2).pos; omega
  have hx0 : (1 : ℝ) ≤ (x 0 : ℝ) := Nat.one_le_cast.mpr (x 0).pos
  have hx1 : (1 : ℝ) ≤ (x 1 : ℝ) := Nat.one_le_cast.mpr (x 1).pos
  have hx2 : (1 : ℝ) ≤ (x 2 : ℝ) := Nat.one_le_cast.mpr (x 2).pos
  have hsurf : 4 < (x 0 : ℝ) * (x 1 : ℝ) + (x 0 : ℝ) * (x 2 : ℝ) + (x 1 : ℝ) * (x 2 : ℝ) := by
    rcases hex with h | h | h <;> nlinarith
  rw [growthMoment_one_unitBox_three x]
  have hdiv :
      (2 * ((x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)) + 8) /
        ((x 0 : ℝ) * (x 1 : ℝ) + (x 0 : ℝ) * (x 2 : ℝ) + (x 1 : ℝ) * (x 2 : ℝ) +
          2 * ((x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)) + 4) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

/-- Sharpness of `x ≠ unitBox 3` in `growthMoment_one_unitBox_three_lt_two`: for the unit cube
$(1, 1, 1)$, $M = 27 / 13 > 2$. -/
theorem growthMoment_one_unitBox_three_self :
    growthMoment (unitBox 3) (unitBox 3) 1 = 27 / 13 := by
  rw [growthMoment_one_unitBox_three (unitBox 3)]
  simp [unitBox_apply]
  norm_num

end ExamplesDim23

/-! ### Asymptotics of the expected number of growth directions -/

section Asymptotics

/-- Three-dimensional family of boxes $x(N) = (N + 1, 1, 1)$ satisfying $x_i(N) = O(N)$ in every
coordinate whose mean number of growth directions converges to $3/2$ rather than $1$. -/
def cor51CounterexampleSeq (N : ℕ) : Fin 3 → ℕ+ :=
  box3 N.succPNat 1 1

/-- Unfolding equation for `cor51CounterexampleSeq`. -/
theorem cor51CounterexampleSeq_def (N : ℕ) :
    cor51CounterexampleSeq N = box3 N.succPNat 1 1 := by
  rfl

/-- Counterexample showing that coordinatewise $x_i(N) = O(N)$ does not imply $M(N) \to 1$: for
$x(N) = (N + 1, 1, 1)$, every coordinate satisfies $x_i(N) = O(N)$, whereas $M(N) \to 3/2 \ne 1$. -/
theorem cor51_isBigO_counterexample :
    (∀ i : Fin 3,
      Asymptotics.IsBigO Filter.atTop
        (fun N : ℕ ↦ ((cor51CounterexampleSeq N i : ℕ) : ℝ))
        (fun N : ℕ ↦ (N : ℝ))) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ growthMoment (cor51CounterexampleSeq N) (unitBox 3) 1)
        Filter.atTop (nhds (3 / 2 : ℝ)) ∧
      ¬ Filter.Tendsto
        (fun N : ℕ ↦ growthMoment (cor51CounterexampleSeq N) (unitBox 3) 1)
        Filter.atTop (nhds 1) := by
  have hbigO : ∀ i : Fin 3,
      Asymptotics.IsBigO Filter.atTop
        (fun N : ℕ ↦ ((cor51CounterexampleSeq N i : ℕ) : ℝ))
        (fun N : ℕ ↦ (N : ℝ)) := by
    intro i
    fin_cases i
    · refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp only [Fin.zero_eta, cor51CounterexampleSeq_def, box3_zero, Real.norm_natCast,
        Nat.succPNat_coe]
      rw [Nat.cast_succ]
      have hN' : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
      linarith
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp only [Fin.mk_one, cor51CounterexampleSeq_def, box3_one, PNat.val_ofNat, Nat.cast_one,
        norm_one, Real.norm_natCast, one_mul]
      exact Nat.one_le_cast.mpr hN
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp only [Fin.reduceFinMk, cor51CounterexampleSeq_def, box3_two, PNat.val_ofNat,
        Nat.cast_one, norm_one, Real.norm_natCast, one_mul]
      exact Nat.one_le_cast.mpr hN
  have hform : ∀ N : ℕ,
      growthMoment (cor51CounterexampleSeq N) (unitBox 3) 1 =
        3 / 2 + (15 / 2 : ℝ) / (4 * (N : ℝ) + 13) := by
    intro N
    rw [growthMoment_one_unitBox_three_eq_div, cor51CounterexampleSeq_def]
    simp only [box3_zero, box3_one, box3_two, Nat.succPNat_coe, PNat.val_ofNat, Nat.cast_succ,
      Nat.cast_zero, zero_add]
    have hden : (4 : ℝ) * (N : ℝ) + 13 ≠ 0 := by positivity
    have hden3 :
        ((N : ℝ) + 1) * 1 + ((N : ℝ) + 1) * 1 + 1 * 1 +
          2 * ((N : ℝ) + 1 + 1 + 1) + 4 ≠ 0 := by positivity
    rw [add_div_eq_mul_add_div _ _ hden, div_eq_div_iff hden3 hden]
    ring
  have htend :
      Filter.Tendsto
        (fun N : ℕ ↦ growthMoment (cor51CounterexampleSeq N) (unitBox 3) 1)
        Filter.atTop (nhds (3 / 2 : ℝ)) := by
    simp_rw [hform]
    have hlin : Filter.Tendsto (fun N : ℕ ↦ 4 * (N : ℝ) + 13) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 13
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    have hrem : Filter.Tendsto (fun N : ℕ ↦ (15 / 2 : ℝ) / (4 * (N : ℝ) + 13))
        Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (Filter.Tendsto.inv_tendsto_atTop hlin)
    simpa using tendsto_const_nhds.add hrem
  refine ⟨hbigO, htend, fun htend1 ↦ ?_⟩
  have heq : (3 / 2 : ℝ) = 1 := tendsto_nhds_unique htend htend1
  norm_num at heq

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {t : ι → ℝ}
    (ht0 : ∀ i ∈ s, 0 ≤ t i) (ht1 : ∀ i ∈ s, t i ≤ 1) :
    1 - ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 - t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hta0 : 0 ≤ t a := ht0 a (Finset.mem_insert_self a s)
    have hta1 : t a ≤ 1 := ht1 a (Finset.mem_insert_self a s)
    have hS0 : 0 ≤ ∑ i ∈ s, t i :=
      Finset.sum_nonneg fun i hi ↦ ht0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ ht0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ht1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma prod_one_sub_le_one_sub_sum_add_sq {ι : Type*} (s : Finset ι) {t : ι → ℝ}
    (ht0 : ∀ i ∈ s, 0 ≤ t i) (ht1 : ∀ i ∈ s, t i ≤ 1) :
    ∏ i ∈ s, (1 - t i) ≤ 1 - (∑ i ∈ s, t i) + (∑ i ∈ s, t i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hta0 : 0 ≤ t a := ht0 a (Finset.mem_insert_self a s)
    have hta1 : t a ≤ 1 := ht1 a (Finset.mem_insert_self a s)
    have hS0 : 0 ≤ ∑ i ∈ s, t i :=
      Finset.sum_nonneg fun i hi ↦ ht0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ ht0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ht1 i (Finset.mem_insert_of_mem hi))
    have hmul :
        (1 - t a) * (∏ i ∈ s, (1 - t i)) ≤
          (1 - t a) * (1 - (∑ i ∈ s, t i) + (∑ i ∈ s, t i) ^ 2) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

/-- If every side length $x_i(N) \to \infty$ as $N \to \infty$, the expected number of growth
directions under aggregation with a unit box $1^l$ converges to $1$. -/
theorem tendsto_growthMoment_one_unitBox_of_tendsto_atTop {l : ℕ} [NeZero l]
    {x : ℕ → Fin l → ℕ+}
    (hx : ∀ i, Filter.Tendsto (fun N ↦ (x N i : ℕ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun N ↦ growthMoment (x N) (unitBox l) 1) Filter.atTop (nhds 1) := by
  let t : ℕ → Fin l → ℝ := fun N i ↦ 2 / (2 + (x N i : ℝ))
  let S : ℕ → ℝ := fun N ↦ ∑ i : Fin l, t N i
  have ht_pos : ∀ N i, 0 < t N i := by
    intro N i
    have : (0 : ℝ) < (x N i : ℝ) := Nat.cast_pos.mpr (x N i).pos
    dsimp [t]
    positivity
  have ht_lt_one : ∀ N i, t N i < 1 := by
    intro N i
    have : (1 : ℝ) ≤ (x N i : ℝ) := Nat.one_le_cast.mpr (x N i).pos
    dsimp [t]
    rw [div_lt_one (by linarith)]
    linarith
  have ht_tendsto : ∀ i, Filter.Tendsto (fun N ↦ t N i) Filter.atTop (nhds 0) := by
    intro i
    have hreal : Filter.Tendsto (fun N ↦ (x N i : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (hx i)
    have hden : Filter.Tendsto (fun N ↦ (2 : ℝ) + (x N i : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 2 hreal
    simpa [t, div_eq_mul_inv] using
      tendsto_const_nhds.mul (Filter.Tendsto.inv_tendsto_atTop hden)
  have hS_tendsto : Filter.Tendsto S Filter.atTop (nhds 0) := by
    have hsum : ∀ s : Finset (Fin l),
        Filter.Tendsto (fun N ↦ ∑ i ∈ s, t N i) Filter.atTop (nhds 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (ht_tendsto a).add ih
    exact hsum Finset.univ
  have hS_pos : ∀ N, 0 < S N := by
    intro N
    exact Finset.sum_pos (fun i _ ↦ ht_pos N i) Finset.univ_nonempty
  have hM_eq : ∀ N,
      growthMoment (x N) (unitBox l) 1 = S N / (1 - ∏ i, (1 - t N i)) := by
    intro N
    rw [growthMoment_one_unitBox (x N)]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hxpos : (0 : ℝ) < (x N i : ℝ) := Nat.cast_pos.mpr (x N i).pos
    dsimp [t]
    have hd1 : (x N i : ℝ) + 2 ≠ 0 := by linarith
    have hd2 : (2 : ℝ) + (x N i : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hS_lt_one : ∀ᶠ N in Filter.atTop, S N < 1 :=
    hS_tendsto.eventually (gt_mem_nhds zero_lt_one)
  have hlow : ∀ᶠ N in Filter.atTop, 1 ≤ growthMoment (x N) (unitBox l) 1 := by
    filter_upwards [hS_lt_one] with N hSN1
    rw [hM_eq N]
    have h1 := one_sub_sum_le_prod_one_sub Finset.univ
      (fun i _ ↦ (ht_pos N i).le) (fun i _ ↦ (ht_lt_one N i).le)
    have h2 := prod_one_sub_le_one_sub_sum_add_sq Finset.univ
      (fun i _ ↦ (ht_pos N i).le) (fun i _ ↦ (ht_lt_one N i).le)
    have hSN0 : 0 < S N := hS_pos N
    have hden_pos : 0 < 1 - ∏ i, (1 - t N i) := by
      have hsq : S N - S N ^ 2 = S N * (1 - S N) := by ring
      have hpos : 0 < S N * (1 - S N) := mul_pos hSN0 (by linarith)
      linarith
    rw [one_le_div hden_pos]
    linarith
  have hhigh : ∀ᶠ N in Filter.atTop, growthMoment (x N) (unitBox l) 1 ≤ 1 / (1 - S N) := by
    filter_upwards [hS_lt_one] with N hSN1
    rw [hM_eq N]
    have h2 := prod_one_sub_le_one_sub_sum_add_sq Finset.univ
      (fun i _ ↦ (ht_pos N i).le) (fun i _ ↦ (ht_lt_one N i).le)
    have hSN0 : 0 < S N := hS_pos N
    have h1S_pos : 0 < 1 - S N := by linarith
    have hden_lb : S N * (1 - S N) ≤ 1 - ∏ i, (1 - t N i) := by nlinarith
    have hden_pos : 0 < S N * (1 - S N) := mul_pos hSN0 h1S_pos
    calc
      S N / (1 - ∏ i, (1 - t N i)) ≤ S N / (S N * (1 - S N)) :=
        div_le_div_of_nonneg_left hSN0.le hden_pos hden_lb
      _ = 1 / (1 - S N) := by field_simp
  have hupper_tendsto : Filter.Tendsto (fun N ↦ 1 / (1 - S N)) Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun N ↦ 1 - S N) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hS_tendsto
    rw [sub_zero] at hsub
    simpa [one_div] using hsub.inv₀ one_ne_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto hlow hhigh

/-- If every side length grows linearly as $x_i(N) = \Theta(N)$ as $N \to \infty$, then the
expected number of growth directions under aggregation with a unit box $1^l$ converges to $1$. -/
theorem tendsto_growthMoment_one_unitBox_of_isTheta {l : ℕ} [NeZero l]
    {x : ℕ → Fin l → ℕ+}
    (hx : ∀ i,
      Asymptotics.IsTheta Filter.atTop
        (fun N : ℕ ↦ ((x N i : ℕ) : ℝ)) (fun N : ℕ ↦ (N : ℝ))) :
    Filter.Tendsto (fun N ↦ growthMoment (x N) (unitBox l) 1) Filter.atTop (nhds 1) := by
  apply tendsto_growthMoment_one_unitBox_of_tendsto_atTop
  intro i
  obtain ⟨c, hc_pos, hc⟩ := Asymptotics.isBigO_iff'.mp (hx i).2
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (c * (B : ℝ))
  filter_upwards [hc, Filter.eventually_ge_atTop N₀] with N hN hge
  simp only [Real.norm_natCast] at hN
  have hge_real : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hge
  have hlt : c * (B : ℝ) < c * (x N i : ℝ) := by linarith
  have hBlt : (B : ℝ) < (x N i : ℝ) := lt_of_mul_lt_mul_left hlt hc_pos.le
  have hBn : B < (x N i : ℕ) := by exact_mod_cast hBlt
  exact hBn.le

end Asymptotics

/-! ### Unit-box aggregation Markov chain and weighted-Delannoy recurrence -/

section MarkovChain

/-- Predecessor box $z - \sum_{j \in I} e_j \in \mathbb{Z}_{>0}^l$ obtained by decrementing side
lengths in $I$ (clamped below at $1$ when $z_j = 1$). -/
def subIndicatorBox {l : ℕ} (z : Fin l → ℕ+) (I : Finset (Fin l)) : Fin l → ℕ+ :=
  fun j ↦
    if j ∈ I then ⟨max 1 ((z j : ℕ) - 1), Nat.zero_lt_one.trans_le (le_max_left _ _)⟩ else z j

/-- Unfolding equation for `subIndicatorBox`. -/
theorem subIndicatorBox_def {l : ℕ} (z : Fin l → ℕ+) (I : Finset (Fin l)) :
    subIndicatorBox z I =
      fun j ↦
        if j ∈ I then ⟨max 1 ((z j : ℕ) - 1), Nat.zero_lt_one.trans_le (le_max_left _ _)⟩
        else z j := by
  rfl

@[simp, grind =]
theorem subIndicatorBox_apply_coe {l : ℕ} (z : Fin l → ℕ+) (I : Finset (Fin l)) (j : Fin l) :
    (subIndicatorBox z I j : ℕ) = if j ∈ I then max 1 ((z j : ℕ) - 1) else (z j : ℕ) := by
  by_cases hj : j ∈ I <;> simp [subIndicatorBox, hj]

@[simp, grind =]
theorem subIndicatorBox_addIndicatorBox {l : ℕ} (t : Fin l → ℕ+) (I : Finset (Fin l)) :
    subIndicatorBox (addIndicatorBox t I) I = t := by
  funext j
  rw [← PNat.coe_inj, subIndicatorBox_apply_coe]
  by_cases hj : j ∈ I
  · simp only [hj, ↓reduceIte, addIndicatorBox_apply, PNat.add_coe, PNat.val_ofNat,
      Nat.add_sub_cancel]
    exact max_eq_right (t j).pos
  · simp [hj]

/-- When $2 \le z_j$ for every $j \in I$, incrementing `subIndicatorBox z I` along $I$ recovers
`z`. -/
theorem addIndicatorBox_subIndicatorBox {l : ℕ} {z : Fin l → ℕ+} {I : Finset (Fin l)}
    (hz : ∀ j ∈ I, 2 ≤ (z j : ℕ)) :
    addIndicatorBox (subIndicatorBox z I) I = z := by
  funext j
  rw [← PNat.coe_inj]
  by_cases hj : j ∈ I
  · have hzj := hz j hj
    simp only [addIndicatorBox_apply, hj, ↓reduceIte, PNat.add_coe, PNat.val_ofNat,
      subIndicatorBox_apply_coe]
    omega
  · simp [addIndicatorBox_apply, subIndicatorBox_apply_coe, hj]

/-- Nonempty direction subsets $I \subseteq \mathrm{Fin}\, l$ along which `z` has side lengths at
least $2$ (the valid predecessor directions for $t + 1^l \to z$). -/
def predDirFinset {l : ℕ} (z : Fin l → ℕ+) : Finset (Finset (Fin l)) :=
  ((Finset.univ : Finset (Fin l)).powerset.erase ∅).filter (fun I ↦ ∀ j ∈ I, 2 ≤ (z j : ℕ))

/-- Finite set of predecessor boxes $t \in \mathbb{Z}_{>0}^l$ satisfying $t + 1^l \to z$. -/
def predBoxFinset {l : ℕ} (z : Fin l → ℕ+) : Finset (Fin l → ℕ+) :=
  (predDirFinset z).image (subIndicatorBox z)

private lemma mem_predDirFinset_iff {l : ℕ} {z : Fin l → ℕ+} {I : Finset (Fin l)} :
    I ∈ predDirFinset z ↔ I.Nonempty ∧ ∀ j ∈ I, 2 ≤ (z j : ℕ) := by
  simp [predDirFinset, Finset.nonempty_iff_ne_empty]

private lemma injOn_subIndicatorBox {l : ℕ} (z : Fin l → ℕ+) :
    Set.InjOn (subIndicatorBox z) (predDirFinset z : Set (Finset (Fin l))) := by
  intro I₁ hI₁ I₂ hI₂ hEq
  rw [Finset.mem_coe, mem_predDirFinset_iff] at hI₁ hI₂
  have h1 : addIndicatorBox (subIndicatorBox z I₂) I₁ = z := by
    rw [← hEq]
    exact addIndicatorBox_subIndicatorBox hI₁.2
  exact addIndicatorBox_injective (subIndicatorBox z I₂)
    (h1.trans (addIndicatorBox_subIndicatorBox hI₂.2).symm)

private lemma mem_predBoxFinset_iff {l : ℕ} {t z : Fin l → ℕ+} :
    t ∈ predBoxFinset z ↔ BoxAggregatesTo t (unitBox l) z := by
  rw [predBoxFinset, Finset.mem_image, boxAggregatesTo_unitBox_iff]
  constructor
  · rintro ⟨I, hI, rfl⟩
    obtain ⟨hne, hz⟩ := mem_predDirFinset_iff.mp hI
    exact ⟨I, hne, (addIndicatorBox_subIndicatorBox hz).symm⟩
  · rintro ⟨I, hne, rfl⟩
    refine ⟨I, mem_predDirFinset_iff.mpr ⟨hne, fun j hj ↦ ?_⟩,
      subIndicatorBox_addIndicatorBox t I⟩
    simp only [addIndicatorBox_apply, hj, ↓reduceIte, PNat.add_coe, PNat.val_ofNat]
    have := (t j).pos
    omega

private lemma boxProb_unitBox_eq_zero_of_notMem_predBoxFinset {l : ℕ} {t z : Fin l → ℕ+}
    (ht : t ∉ predBoxFinset z) : boxProb t (unitBox l) z = 0 := by
  apply boxProb_eq_zero_of_notMem_boxSupport
  rwa [mem_boxSupport_iff, ← mem_predBoxFinset_iff]

/-- The $n$-step transition probability $p^{(n)}_{x, z}$ of the Markov chain on $l$-dimensional
boxes defined by repeated aggregation with a unit box $1^l$. -/
noncomputable def unitBoxStepProb {l : ℕ} : ℕ → (Fin l → ℕ+) → (Fin l → ℕ+) → ℝ
  | 0, x, z => if x = z then 1 else 0
  | n + 1, x, z => ∑' t : Fin l → ℕ+, unitBoxStepProb n x t * boxProb t (unitBox l) z

@[simp, grind =]
theorem unitBoxStepProb_zero {l : ℕ} (x z : Fin l → ℕ+) :
    unitBoxStepProb 0 x z = if x = z then 1 else 0 := by
  rfl

/-- One-step recursion equation for `unitBoxStepProb`. -/
theorem unitBoxStepProb_succ {l : ℕ} (n : ℕ) (x z : Fin l → ℕ+) :
    unitBoxStepProb (n + 1) x z =
      ∑' t : Fin l → ℕ+, unitBoxStepProb n x t * boxProb t (unitBox l) z := by
  rfl

/-- For fixed $n, x, z$, the Markov-chain transition summand
`fun t ↦ unitBoxStepProb n x t * boxProb t (unitBox l) z` has finite support and is summable. -/
theorem summable_unitBoxStepProb_mul {l : ℕ} (n : ℕ) (x z : Fin l → ℕ+) :
    Summable (fun t : Fin l → ℕ+ ↦ unitBoxStepProb n x t * boxProb t (unitBox l) z) := by
  refine summable_of_ne_finset_zero (s := predBoxFinset z) fun t ht ↦ ?_
  rw [boxProb_unitBox_eq_zero_of_notMem_predBoxFinset ht, mul_zero]

/-- Finite-sum form of `unitBoxStepProb (n + 1) x z` over `predBoxFinset z`. -/
theorem unitBoxStepProb_succ_eq_sum_predBoxFinset {l : ℕ} (n : ℕ) (x z : Fin l → ℕ+) :
    unitBoxStepProb (n + 1) x z =
      ∑ t ∈ predBoxFinset z, unitBoxStepProb n x t * boxProb t (unitBox l) z := by
  rw [unitBoxStepProb_succ]
  refine tsum_eq_sum fun t ht ↦ ?_
  rw [boxProb_unitBox_eq_zero_of_notMem_predBoxFinset ht, mul_zero]

@[simp, grind =]
theorem unitBoxStepProb_one {l : ℕ} (x z : Fin l → ℕ+) :
    unitBoxStepProb 1 x z = boxProb x (unitBox l) z := by
  rw [unitBoxStepProb_succ]
  simp_rw [unitBoxStepProb_zero, eq_comm (a := x), ite_mul, one_mul, zero_mul]
  exact tsum_ite_eq x (fun t ↦ boxProb t (unitBox l) z)

/-- Every $n$-step transition probability `unitBoxStepProb n x z` is nonnegative. -/
theorem unitBoxStepProb_nonneg {l : ℕ} (n : ℕ) (x z : Fin l → ℕ+) :
    0 ≤ unitBoxStepProb n x z := by
  induction n generalizing z with
  | zero =>
    rw [unitBoxStepProb_zero]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [unitBoxStepProb_succ_eq_sum_predBoxFinset]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (ih t) (boxProb_nonneg t (unitBox l) z)

private def stepSupportFinset {l : ℕ} : ℕ → (Fin l → ℕ+) → Finset (Fin l → ℕ+)
  | 0, x => {x}
  | n + 1, x => (stepSupportFinset n x).biUnion (fun t ↦ boxSupport t (unitBox l))

private lemma unitBoxStepProb_eq_zero_of_notMem_stepSupport {l : ℕ} (n : ℕ) (x z : Fin l → ℕ+)
    (hz : z ∉ stepSupportFinset n x) : unitBoxStepProb n x z = 0 := by
  induction n generalizing z with
  | zero =>
    simp only [stepSupportFinset, Finset.mem_singleton] at hz
    simp [Ne.symm hz]
  | succ n ih =>
    rw [unitBoxStepProb_succ]
    have hfun : (fun t : Fin l → ℕ+ ↦ unitBoxStepProb n x t * boxProb t (unitBox l) z) = 0 := by
      ext t
      by_cases ht : t ∈ stepSupportFinset n x
      · have hz_not : z ∉ boxSupport t (unitBox l) := fun hmem ↦
          hz (Finset.mem_biUnion.mpr ⟨t, ht, hmem⟩)
        simp [boxProb_eq_zero_of_notMem_boxSupport hz_not]
      · simp [ih t ht]
    rw [hfun]
    exact tsum_zero

private lemma unitBoxStepProb_succ_eq_sum_stepSupport {l : ℕ} (n : ℕ) (x z : Fin l → ℕ+) :
    unitBoxStepProb (n + 1) x z =
      ∑ t ∈ stepSupportFinset n x, unitBoxStepProb n x t * boxProb t (unitBox l) z := by
  rw [unitBoxStepProb_succ]
  refine tsum_eq_sum fun t ht ↦ ?_
  rw [unitBoxStepProb_eq_zero_of_notMem_stepSupport n x t ht, zero_mul]

/-- For fixed $n$ and initial box $x$, `unitBoxStepProb n x` has finite support and is summable. -/
theorem summable_unitBoxStepProb {l : ℕ} (n : ℕ) (x : Fin l → ℕ+) :
    Summable (unitBoxStepProb n x) :=
  summable_of_ne_finset_zero (s := stepSupportFinset n x)
    (unitBoxStepProb_eq_zero_of_notMem_stepSupport n x)

private lemma sum_stepSupport_unitBoxStepProb {l : ℕ} [NeZero l] (n : ℕ) (x : Fin l → ℕ+) :
    ∑ z ∈ stepSupportFinset n x, unitBoxStepProb n x z = 1 := by
  induction n with
  | zero => simp [stepSupportFinset]
  | succ n ih =>
    simp_rw [unitBoxStepProb_succ_eq_sum_stepSupport]
    rw [Finset.sum_comm]
    have hinner : ∀ t ∈ stepSupportFinset n x,
        ∑ z ∈ stepSupportFinset (n + 1) x, unitBoxStepProb n x t * boxProb t (unitBox l) z =
          unitBoxStepProb n x t := by
      intro t ht
      rw [← Finset.mul_sum]
      have hsub : boxSupport t (unitBox l) ⊆ stepSupportFinset (n + 1) x := fun z hz ↦
        Finset.mem_biUnion.mpr ⟨t, ht, hz⟩
      rw [← Finset.sum_subset hsub (fun z _ hz ↦ boxProb_eq_zero_of_notMem_boxSupport hz),
        sum_boxSupport_boxProb, mul_one]
    rw [Finset.sum_congr rfl hinner, ih]

/-- In positive dimension $l \ge 1$, the $n$-step transition probabilities from $x$ sum to $1$. -/
theorem hasSum_unitBoxStepProb {l : ℕ} [NeZero l] (n : ℕ) (x : Fin l → ℕ+) :
    HasSum (unitBoxStepProb n x) 1 := by
  rw [← sum_stepSupport_unitBoxStepProb n x]
  exact hasSum_sum_of_ne_finset_zero (unitBoxStepProb_eq_zero_of_notMem_stepSupport n x)

/-- In positive dimension $l \ge 1$, $\sum_{z \in \mathbb{Z}_{>0}^l} p^{(n)}_{x, z} = 1$. -/
theorem tsum_unitBoxStepProb {l : ℕ} [NeZero l] (n : ℕ) (x : Fin l → ℕ+) :
    (∑' z, unitBoxStepProb n x z) = 1 :=
  (hasSum_unitBoxStepProb n x).tsum_eq

private lemma stepSupportFinset_subset_add {l : ℕ} (m n : ℕ) {x t : Fin l → ℕ+}
    (ht : t ∈ stepSupportFinset m x) :
    stepSupportFinset n t ⊆ stepSupportFinset (m + n) x := by
  induction n with
  | zero =>
    intro u hu
    rw [stepSupportFinset, Finset.mem_singleton] at hu
    rwa [hu, Nat.add_zero]
  | succ n ih =>
    intro u hu
    rw [stepSupportFinset, Finset.mem_biUnion] at hu
    obtain ⟨v, hv, huv⟩ := hu
    rw [Nat.add_succ, stepSupportFinset, Finset.mem_biUnion]
    exact ⟨v, ih hv, huv⟩

/-- Chapman–Kolmogorov equation for the unit-box aggregation Markov chain:
$p^{(m + n)}_{x, z} = \sum_t p^{(m)}_{x, t} p^{(n)}_{t, z}$. -/
theorem unitBoxStepProb_add {l : ℕ} (m n : ℕ) (x z : Fin l → ℕ+) :
    unitBoxStepProb (m + n) x z =
      ∑' t : Fin l → ℕ+, unitBoxStepProb m x t * unitBoxStepProb n t z := by
  induction n generalizing z with
  | zero =>
    rw [Nat.add_zero]
    simp_rw [unitBoxStepProb_zero, mul_ite, mul_one, mul_zero]
    symm
    exact (tsum_eq_single z fun t htz ↦ by simp [htz]).trans (by simp)
  | succ n ih =>
    have hsum_m : ∀ (k : ℕ) (z' : Fin l → ℕ+),
        ∑' t : Fin l → ℕ+, unitBoxStepProb m x t * unitBoxStepProb k t z' =
          ∑ t ∈ stepSupportFinset m x, unitBoxStepProb m x t * unitBoxStepProb k t z' := by
      intro k z'
      refine tsum_eq_sum fun t ht ↦ ?_
      rw [unitBoxStepProb_eq_zero_of_notMem_stepSupport m x t ht, zero_mul]
    rw [Nat.add_succ, unitBoxStepProb_succ_eq_sum_stepSupport, hsum_m (n + 1) z]
    simp_rw [ih, hsum_m n, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [unitBoxStepProb_succ_eq_sum_stepSupport, Finset.mul_sum]
    have hsub := stepSupportFinset_subset_add m n ht
    refine (Finset.sum_subset hsub fun u _ hu ↦ ?_).symm.trans ?_
    · rw [unitBoxStepProb_eq_zero_of_notMem_stepSupport n t u hu, mul_zero, zero_mul]
    · exact Finset.sum_congr rfl fun u _ ↦ mul_assoc _ _ _

/-- Zero-extension of `unitBoxStepProb n x` from `(Fin l → ℕ+)` to `(Fin l → ℕ)`, evaluating to $0$
whenever any coordinate is $0$. -/
noncomputable def unitBoxStepProbExt {l : ℕ} (n : ℕ) (x : Fin l → ℕ+) (w : Fin l → ℕ) : ℝ :=
  if hw : ∀ i, 0 < w i then unitBoxStepProb n x (fun i ↦ ⟨w i, hw i⟩) else 0

/-- Unfolding equation for `unitBoxStepProbExt`. -/
theorem unitBoxStepProbExt_def {l : ℕ} (n : ℕ) (x : Fin l → ℕ+) (w : Fin l → ℕ) :
    unitBoxStepProbExt n x w =
      if hw : ∀ i, 0 < w i then unitBoxStepProb n x (fun i ↦ ⟨w i, hw i⟩) else 0 := by
  rfl

@[simp]
theorem unitBoxStepProbExt_coe {l : ℕ} (n : ℕ) (x z : Fin l → ℕ+) :
    unitBoxStepProbExt n x (fun i ↦ (z i : ℕ)) = unitBoxStepProb n x z := by
  rw [unitBoxStepProbExt_def]
  split_ifs with hw
  · rfl
  · exact False.elim (hw fun i ↦ (z i).pos)

theorem unitBoxStepProbExt_eq_zero_of_exists_zero {l : ℕ} (n : ℕ) (x : Fin l → ℕ+)
    {w : Fin l → ℕ} (hw : ∃ i, w i = 0) :
    unitBoxStepProbExt n x w = 0 := by
  obtain ⟨i, hi⟩ := hw
  have hnot : ¬ ∀ j, 0 < w j := fun h ↦ by have := h i; omega
  simp [unitBoxStepProbExt, hnot]

/-- Denominator of the weighted-Delannoy coefficient $A_I(z)$:
$\prod_{j \in I} (z_j + 1) \prod_{j \notin I} (z_j + 2) -
\prod_{j \in I} (z_j - 1) \prod_{j \notin I} z_j$. -/
def delannoyWeightDenom {l : ℕ} (z : Fin l → ℕ+) (I : Finset (Fin l)) : ℝ :=
  (∏ j ∈ I, ((z j : ℝ) + 1)) * (∏ j ∈ Finset.univ \ I, ((z j : ℝ) + 2)) -
    (∏ j ∈ I, ((z j : ℝ) - 1)) * (∏ j ∈ Finset.univ \ I, (z j : ℝ))

/-- Coefficient $A_I(z)$ in the weighted-Delannoy recurrence:
$A_I(z) = \frac{2^{|I|} \prod_{j \notin I} z_j}
{\prod_{j \in I} (z_j + 1) \prod_{j \notin I} (z_j + 2) -
\prod_{j \in I} (z_j - 1) \prod_{j \notin I} z_j}$. -/
noncomputable def delannoyWeight {l : ℕ} (z : Fin l → ℕ+) (I : Finset (Fin l)) : ℝ :=
  (2 : ℝ) ^ I.card * (∏ j ∈ Finset.univ \ I, (z j : ℝ)) / delannoyWeightDenom z I

/-- Unfolding equation for `delannoyWeight`. -/
theorem delannoyWeight_def {l : ℕ} (z : Fin l → ℕ+) (I : Finset (Fin l)) :
    delannoyWeight z I =
      (2 : ℝ) ^ I.card * (∏ j ∈ Finset.univ \ I, (z j : ℝ)) / delannoyWeightDenom z I := by
  rfl

/-- Positivity of `delannoyWeightDenom z I` in positive dimension $l \ge 1$. -/
theorem delannoyWeightDenom_pos_of_neZero {l : ℕ} [NeZero l] (z : Fin l → ℕ+)
    (I : Finset (Fin l)) : 0 < delannoyWeightDenom z I := by
  let P : Fin l → ℝ := fun j ↦ if j ∈ I then (z j : ℝ) + 1 else (z j : ℝ) + 2
  let Q : Fin l → ℝ := fun j ↦ if j ∈ I then (z j : ℝ) - 1 else (z j : ℝ)
  have hP : (∏ j ∈ I, ((z j : ℝ) + 1)) * (∏ j ∈ Finset.univ \ I, ((z j : ℝ) + 2)) = ∏ j, P j := by
    rw [mul_comm, ← Finset.prod_sdiff (Finset.subset_univ I) (f := P)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [P, (Finset.mem_sdiff.mp hj).2]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [P, hj]
  have hQ : (∏ j ∈ I, ((z j : ℝ) - 1)) * (∏ j ∈ Finset.univ \ I, (z j : ℝ)) = ∏ j, Q j := by
    rw [mul_comm, ← Finset.prod_sdiff (Finset.subset_univ I) (f := Q)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [Q, (Finset.mem_sdiff.mp hj).2]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [Q, hj]
  have hQ0 : ∀ j, 0 ≤ Q j := by
    intro j
    have : (1 : ℝ) ≤ (z j : ℝ) := Nat.one_le_cast.mpr (z j).pos
    by_cases hj : j ∈ I <;> dsimp [Q] <;> simp only [hj, ↓reduceIte] <;> linarith
  have hQP : ∀ j, Q j < P j := by
    intro j
    by_cases hj : j ∈ I
    · simp only [P, Q, hj, ↓reduceIte]
      linarith
    · simp only [P, Q, hj, ↓reduceIte]
      linarith
  have hP0 : ∀ j, 0 < P j := fun j ↦ (hQ0 j).trans_lt (hQP j)
  let i₀ : Fin l := ⟨0, NeZero.pos l⟩
  rw [delannoyWeightDenom, hP, hQ, sub_pos,
    ← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ P (Finset.mem_univ i₀)]
  have herase_le : (∏ j ∈ Finset.univ.erase i₀, Q j) ≤ ∏ j ∈ Finset.univ.erase i₀, P j := by
    gcongr with j
    · intro k _
      exact hQ0 k
    · exact (hQP j).le
  have herase_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, P j :=
    Finset.prod_pos fun j _ ↦ hP0 j
  calc
    Q i₀ * ∏ j ∈ Finset.univ.erase i₀, Q j ≤ Q i₀ * ∏ j ∈ Finset.univ.erase i₀, P j :=
      mul_le_mul_of_nonneg_left herase_le (hQ0 i₀)
    _ < P i₀ * ∏ j ∈ Finset.univ.erase i₀, P j :=
      mul_lt_mul_of_pos_right (hQP i₀) herase_pos

/-- Positivity of `delannoyWeightDenom z I` whenever $I$ is nonempty (guarding division by zero in
`delannoyWeight`). -/
theorem delannoyWeightDenom_pos {l : ℕ} (z : Fin l → ℕ+) {I : Finset (Fin l)}
    (hI : I.Nonempty) : 0 < delannoyWeightDenom z I := by
  obtain ⟨i₀, _⟩ := hI
  let _ : NeZero l := ⟨(Fin.pos i₀).ne'⟩
  exact delannoyWeightDenom_pos_of_neZero z I

/-- When $I$ is nonempty and $2 \le z_j$ for all $j \in I$, the one-step transition probability
from `subIndicatorBox z I` to `z` equals `delannoyWeight z I`. -/
theorem boxProb_sub_eq_delannoyWeight {l : ℕ} {z : Fin l → ℕ+} {I : Finset (Fin l)}
    (hI : I.Nonempty) (hz : ∀ j ∈ I, 2 ≤ (z j : ℕ)) :
    boxProb (subIndicatorBox z I) (unitBox l) z = delannoyWeight z I := by
  conv_lhs =>
    enter [3]
    rw [← addIndicatorBox_subIndicatorBox hz]
  rw [boxProb_unitBox_addIndicatorBox_eq_compl (subIndicatorBox z I) hI, delannoyWeight_def]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
    have hcoe : (subIndicatorBox z I j : ℕ) = (z j : ℕ) := by simp [hjI]
    exact_mod_cast hcoe
  · rw [totalAttachments_unitBox_cast, delannoyWeightDenom]
    congr 1
    · rw [← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hzj := hz j hj
        have hcoe : (subIndicatorBox z I j : ℕ) = (z j : ℕ) - 1 := by
          simp only [subIndicatorBox_apply_coe, hj, ↓reduceIte]
          omega
        have hcast : ((subIndicatorBox z I j : ℕ) : ℝ) = (z j : ℝ) - 1 := by
          rw [hcoe, Nat.cast_sub (by omega), Nat.cast_one]
        change ((subIndicatorBox z I j : ℕ) : ℝ) + 2 = (z j : ℝ) + 1
        linarith
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
        have hcoe : ((subIndicatorBox z I j : ℕ) : ℝ) = (z j : ℝ) := by
          have : (subIndicatorBox z I j : ℕ) = (z j : ℕ) := by simp [hjI]
          exact_mod_cast this
        change ((subIndicatorBox z I j : ℕ) : ℝ) + 2 = (z j : ℝ) + 2
        rw [hcoe]
    · rw [← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hzj := hz j hj
        have hcoe : (subIndicatorBox z I j : ℕ) = (z j : ℕ) - 1 := by
          simp only [subIndicatorBox_apply_coe, hj, ↓reduceIte]
          omega
        change ((subIndicatorBox z I j : ℕ) : ℝ) = (z j : ℝ) - 1
        rw [hcoe, Nat.cast_sub (by omega), Nat.cast_one]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
        have hcoe : (subIndicatorBox z I j : ℕ) = (z j : ℕ) := by simp [hjI]
        exact_mod_cast hcoe

/-- Weighted-Delannoy recurrence over valid predecessor direction subsets
`predDirFinset z`:
$p^{(n+1)}_{x, z} = \sum_{I \in \mathrm{predDirFinset}(z)} A_I(z) p^{(n)}_{x, z - e_I}$. -/
theorem unitBoxStepProb_succ_eq_sum_predDirFinset {l : ℕ} (n : ℕ) (x z : Fin l → ℕ+) :
    unitBoxStepProb (n + 1) x z =
      ∑ I ∈ predDirFinset z, delannoyWeight z I * unitBoxStepProb n x (subIndicatorBox z I) := by
  rw [unitBoxStepProb_succ_eq_sum_predBoxFinset, predBoxFinset,
    Finset.sum_image (injOn_subIndicatorBox z)]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  obtain ⟨hne, hz⟩ := mem_predDirFinset_iff.mp hI
  rw [boxProb_sub_eq_delannoyWeight hne hz, mul_comm]

/-- Multidimensional weighted-Delannoy recurrence (Eq. (5.3), lines 760–767) for all boxes
$z \in \mathbb{Z}_{>0}^l$ using the zero-extended $n$-step probability `unitBoxStepProbExt`:
$p^{(n+1)}_{x, z} = \sum_{k=1}^l \sum_{|I| = k} A_I(z) p^{(n)}_{x, z - \sum_{j \in I} e_j}$. -/
theorem unitBoxStepProb_succ_eq_sum_delannoyWeight {l : ℕ} (n : ℕ) (x z : Fin l → ℕ+) :
    unitBoxStepProb (n + 1) x z =
      ∑ k ∈ Finset.Icc 1 l, ∑ I ∈ Finset.powersetCard k Finset.univ,
        delannoyWeight z I *
          unitBoxStepProbExt n x (fun j ↦ (z j : ℕ) - if j ∈ I then 1 else 0) := by
  have hbi :
      ((Finset.univ : Finset (Fin l)).powerset.erase ∅) =
        (Finset.Icc 1 l).biUnion (fun k ↦ Finset.powersetCard k Finset.univ) := by
    ext I
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, true_and]
    constructor
    · intro hne
      refine ⟨I.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), ?_⟩, rfl⟩
      exact (Finset.card_le_univ I).trans_eq (Fintype.card_fin l)
    · rintro ⟨k, ⟨hk1, _⟩, rfl⟩ h0
      rw [h0, Finset.card_empty] at hk1
      omega
  have hdisj :
      Set.PairwiseDisjoint (Finset.Icc 1 l : Set ℕ)
        (fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin l))) := by
    intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun I h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  rw [← Finset.sum_biUnion hdisj, ← hbi, unitBoxStepProb_succ_eq_sum_predDirFinset]
  have hsub : predDirFinset z ⊆ (Finset.univ : Finset (Fin l)).powerset.erase ∅ :=
    Finset.filter_subset _ _
  have hcongr :
      ∑ I ∈ predDirFinset z, delannoyWeight z I * unitBoxStepProb n x (subIndicatorBox z I) =
        ∑ I ∈ predDirFinset z, delannoyWeight z I *
          unitBoxStepProbExt n x (fun j ↦ (z j : ℕ) - if j ∈ I then 1 else 0) := by
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    obtain ⟨_, hz⟩ := mem_predDirFinset_iff.mp hI
    have hw : (fun j ↦ (z j : ℕ) - if j ∈ I then 1 else 0) =
        fun j ↦ (subIndicatorBox z I j : ℕ) := by
      ext j
      by_cases hj : j ∈ I
      · have hzj := hz j hj
        simp only [hj, ↓reduceIte, subIndicatorBox_apply_coe]
        omega
      · simp [hj]
    rw [hw, unitBoxStepProbExt_coe]
  rw [hcongr]
  refine Finset.sum_subset hsub fun I hI hnot ↦ ?_
  have hnot2 : ¬ ∀ j ∈ I, 2 ≤ (z j : ℕ) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hI, h⟩)
  push Not at hnot2
  obtain ⟨j₀, hj₀I, hlt2⟩ := hnot2
  have hzero :
      unitBoxStepProbExt n x (fun j ↦ (z j : ℕ) - if j ∈ I then 1 else 0) = 0 := by
    apply unitBoxStepProbExt_eq_zero_of_exists_zero
    refine ⟨j₀, ?_⟩
    have hpos := (z j₀).pos
    simp only [hj₀I, ↓reduceIte]
    omega
  rw [hzero, mul_zero]

/-- Interior specialization of the weighted-Delannoy recurrence directly on
`(Fin l → ℕ+)` when $2 \le z_i$ for every coordinate $i$. -/
theorem unitBoxStepProb_succ_eq_sum_delannoyWeight_of_two_le {l : ℕ} (n : ℕ) (x : Fin l → ℕ+)
    {z : Fin l → ℕ+} (hz : ∀ i, 2 ≤ (z i : ℕ)) :
    unitBoxStepProb (n + 1) x z =
      ∑ k ∈ Finset.Icc 1 l, ∑ I ∈ Finset.powersetCard k Finset.univ,
        delannoyWeight z I * unitBoxStepProb n x (subIndicatorBox z I) := by
  rw [unitBoxStepProb_succ_eq_sum_delannoyWeight]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
  have hw : (fun j ↦ (z j : ℕ) - if j ∈ I then 1 else 0) =
      fun j ↦ (subIndicatorBox z I j : ℕ) := by
    ext j
    have hzj := hz j
    by_cases hj : j ∈ I <;> simp only [hj, ↓reduceIte, subIndicatorBox_apply_coe] <;> omega
  rw [hw, unitBoxStepProbExt_coe]

/-! #### Two-dimensional one-step probabilities and $n$-step recurrence -/

/-- One-step unit-square transition probability to $(x_0 + 1, x_1 + 1)$:
$p_{x, x + e_1 + e_2} = \frac{2}{x_0 + x_1 + 2}$. -/
theorem boxProb_unitBox_two_both (x : Fin 2 → ℕ+) :
    boxProb x (unitBox 2) (box2 (x 0 + 1) (x 1 + 1)) =
      2 / ((x 0 : ℝ) + (x 1 : ℝ) + 2) := by
  have heq : box2 (x 0 + 1) (x 1 + 1) = addIndicatorBox x Finset.univ := by
    ext i; fin_cases i <;> simp
  rw [heq, boxProb_unitBox_addIndicatorBox_eq_compl x Finset.univ_nonempty, totalAttachments_two]
  simp only [Finset.card_fin, Finset.sdiff_self, Finset.prod_empty, mul_one, unitBox_apply,
    PNat.val_ofNat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  have hx0 : (0 : ℝ) < (x 0 : ℝ) := Nat.cast_pos.mpr (x 0).pos
  have hx1 : (0 : ℝ) < (x 1 : ℝ) := Nat.cast_pos.mpr (x 1).pos
  have hd : (x 0 : ℝ) + (x 1 : ℝ) + 2 ≠ 0 := by linarith
  field_simp
  ring

/-- One-step unit-square transition probability to $(x_0 + 1, x_1)$:
$p_{x, x + e_1} = \frac{x_1}{x_0 + x_1 + 2}$. -/
theorem boxProb_unitBox_two_first (x : Fin 2 → ℕ+) :
    boxProb x (unitBox 2) (box2 (x 0 + 1) (x 1)) =
      (x 1 : ℝ) / ((x 0 : ℝ) + (x 1 : ℝ) + 2) := by
  have heq : box2 (x 0 + 1) (x 1) = addIndicatorBox x {0} := by
    ext i; fin_cases i <;> simp
  have hsdiff : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  rw [heq, boxProb_unitBox_addIndicatorBox_eq_compl x (Finset.singleton_nonempty 0),
    hsdiff, totalAttachments_two]
  simp only [Finset.card_singleton, pow_one, Finset.prod_singleton, unitBox_apply,
    PNat.val_ofNat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  have hx0 : (0 : ℝ) < (x 0 : ℝ) := Nat.cast_pos.mpr (x 0).pos
  have hx1 : (0 : ℝ) < (x 1 : ℝ) := Nat.cast_pos.mpr (x 1).pos
  have hd : (x 0 : ℝ) + (x 1 : ℝ) + 2 ≠ 0 := by linarith
  field_simp
  ring

/-- One-step unit-square transition probability to $(x_0, x_1 + 1)$:
$p_{x, x + e_2} = \frac{x_0}{x_0 + x_1 + 2}$. -/
theorem boxProb_unitBox_two_second (x : Fin 2 → ℕ+) :
    boxProb x (unitBox 2) (box2 (x 0) (x 1 + 1)) =
      (x 0 : ℝ) / ((x 0 : ℝ) + (x 1 : ℝ) + 2) := by
  have heq : box2 (x 0) (x 1 + 1) = addIndicatorBox x {1} := by
    ext i; fin_cases i <;> simp
  have hsdiff : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
  rw [heq, boxProb_unitBox_addIndicatorBox_eq_compl x (Finset.singleton_nonempty 1),
    hsdiff, totalAttachments_two]
  simp only [Finset.card_singleton, pow_one, Finset.prod_singleton, unitBox_apply,
    PNat.val_ofNat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  have hx0 : (0 : ℝ) < (x 0 : ℝ) := Nat.cast_pos.mpr (x 0).pos
  have hx1 : (0 : ℝ) < (x 1 : ℝ) := Nat.cast_pos.mpr (x 1).pos
  have hd : (x 0 : ℝ) + (x 1 : ℝ) + 2 ≠ 0 := by linarith
  field_simp
  ring

/-- Two-dimensional $n$-step unit-square recurrence (line 754) for all $z \in \mathbb{Z}_{>0}^2$:
$p^{(n+1)}_{x, (z_0, z_1)} = \frac{2}{z_0 + z_1} p^{(n)}_{x, (z_0 - 1, z_1 - 1)} +
\frac{z_1}{z_0 + z_1 + 1} p^{(n)}_{x, (z_0 - 1, z_1)} +
\frac{z_0}{z_0 + z_1 + 1} p^{(n)}_{x, (z_0, z_1 - 1)}$. -/
theorem unitBoxStepProb_succ_two (n : ℕ) (x z : Fin 2 → ℕ+) :
    unitBoxStepProb (n + 1) x z =
      (2 / ((z 0 : ℝ) + (z 1 : ℝ))) *
          unitBoxStepProbExt n x ![(z 0 : ℕ) - 1, (z 1 : ℕ) - 1] +
        ((z 1 : ℝ) / ((z 0 : ℝ) + (z 1 : ℝ) + 1)) *
          unitBoxStepProbExt n x ![(z 0 : ℕ) - 1, (z 1 : ℕ)] +
        ((z 0 : ℝ) / ((z 0 : ℝ) + (z 1 : ℝ) + 1)) *
          unitBoxStepProbExt n x ![(z 0 : ℕ), (z 1 : ℕ) - 1] := by
  rw [unitBoxStepProb_succ_eq_sum_delannoyWeight]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hpow1 : Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) = {{0}, {1}} := by decide
  have hpow2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by decide
  have hs0 : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have hs1 : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
  rw [hIcc, Finset.sum_pair (by decide), hpow1, hpow2,
    Finset.sum_pair (by decide), Finset.sum_singleton]
  have hz0 : (0 : ℝ) < (z 0 : ℝ) := Nat.cast_pos.mpr (z 0).pos
  have hz1 : (0 : ℝ) < (z 1 : ℝ) := Nat.cast_pos.mpr (z 1).pos
  have hw_univ : (fun j : Fin 2 ↦ (z j : ℕ) - if j ∈ (Finset.univ : Finset (Fin 2)) then 1 else 0) =
      ![(z 0 : ℕ) - 1, (z 1 : ℕ) - 1] := by
    ext i; fin_cases i <;> rfl
  have hw0 : (fun j : Fin 2 ↦ (z j : ℕ) - if j ∈ ({0} : Finset (Fin 2)) then 1 else 0) =
      ![(z 0 : ℕ) - 1, (z 1 : ℕ)] := by
    ext i; fin_cases i <;> simp
  have hw1 : (fun j : Fin 2 ↦ (z j : ℕ) - if j ∈ ({1} : Finset (Fin 2)) then 1 else 0) =
      ![(z 0 : ℕ), (z 1 : ℕ) - 1] := by
    ext i; fin_cases i <;> simp
  rw [hw_univ, hw0, hw1]
  have hdw_univ : delannoyWeight z Finset.univ = 2 / ((z 0 : ℝ) + (z 1 : ℝ)) := by
    rw [delannoyWeight_def, delannoyWeightDenom]
    simp only [Finset.sdiff_self, Finset.prod_empty, Finset.card_fin, Fin.prod_univ_two]
    have hd1 : (z 0 : ℝ) + (z 1 : ℝ) ≠ 0 := by linarith
    have hd2 :
        (((z 0 : ℝ) + 1) * ((z 1 : ℝ) + 1)) * 1 - (((z 0 : ℝ) - 1) * ((z 1 : ℝ) - 1)) * 1 ≠ 0 :=
      by nlinarith
    rw [div_eq_div_iff hd2 hd1]
    ring
  have hdw0 : delannoyWeight z {0} = (z 1 : ℝ) / ((z 0 : ℝ) + (z 1 : ℝ) + 1) := by
    rw [delannoyWeight_def, delannoyWeightDenom, hs0]
    simp only [Finset.card_singleton, pow_one, Finset.prod_singleton]
    have hd1 : (z 0 : ℝ) + (z 1 : ℝ) + 1 ≠ 0 := by linarith
    have hd2 :
        ((z 0 : ℝ) + 1) * ((z 1 : ℝ) + 2) - ((z 0 : ℝ) - 1) * (z 1 : ℝ) ≠ 0 := by nlinarith
    rw [div_eq_div_iff hd2 hd1]
    ring
  have hdw1 : delannoyWeight z {1} = (z 0 : ℝ) / ((z 0 : ℝ) + (z 1 : ℝ) + 1) := by
    rw [delannoyWeight_def, delannoyWeightDenom, hs1]
    simp only [Finset.card_singleton, pow_one, Finset.prod_singleton]
    have hd1 : (z 0 : ℝ) + (z 1 : ℝ) + 1 ≠ 0 := by linarith
    have hd2 :
        ((z 1 : ℝ) + 1) * ((z 0 : ℝ) + 2) - ((z 1 : ℝ) - 1) * (z 0 : ℝ) ≠ 0 := by nlinarith
    rw [div_eq_div_iff hd2 hd1]
    ring
  rw [hdw_univ, hdw0, hdw1]
  ring

/-- Interior specialization of the two-dimensional $n$-step recurrence directly on `Fin 2 → ℕ+`
when $2 \le z_1$ and $2 \le z_2$. -/
theorem unitBoxStepProb_succ_two_of_two_le (n : ℕ) (x : Fin 2 → ℕ+) {z₁ z₂ : ℕ+}
    (hz₁ : 2 ≤ (z₁ : ℕ)) (hz₂ : 2 ≤ (z₂ : ℕ)) :
    unitBoxStepProb (n + 1) x (box2 z₁ z₂) =
      (2 / ((z₁ : ℝ) + (z₂ : ℝ))) *
          unitBoxStepProb n x (box2 (z₁ - 1) (z₂ - 1)) +
        ((z₂ : ℝ) / ((z₁ : ℝ) + (z₂ : ℝ) + 1)) *
          unitBoxStepProb n x (box2 (z₁ - 1) z₂) +
        ((z₁ : ℝ) / ((z₁ : ℝ) + (z₂ : ℝ) + 1)) *
          unitBoxStepProb n x (box2 z₁ (z₂ - 1)) := by
  have hlt1 : (1 : ℕ+) < z₁ := by rw [← PNat.coe_lt_coe, PNat.val_ofNat]; omega
  have hlt2 : (1 : ℕ+) < z₂ := by rw [← PNat.coe_lt_coe, PNat.val_ofNat]; omega
  rw [unitBoxStepProb_succ_two n x (box2 z₁ z₂)]
  simp only [box2_zero, box2_one]
  have he1 : ![(z₁ : ℕ) - 1, (z₂ : ℕ) - 1] =
      fun i ↦ (box2 (z₁ - 1) (z₂ - 1) i : ℕ) := by
    ext i; fin_cases i <;> simp [PNat.sub_coe, hlt1, hlt2]
  have he2 : ![(z₁ : ℕ) - 1, (z₂ : ℕ)] =
      fun i ↦ (box2 (z₁ - 1) z₂ i : ℕ) := by
    ext i; fin_cases i <;> simp [PNat.sub_coe, hlt1]
  have he3 : ![(z₁ : ℕ), (z₂ : ℕ) - 1] =
      fun i ↦ (box2 z₁ (z₂ - 1) i : ℕ) := by
    ext i; fin_cases i <;> simp [PNat.sub_coe, hlt2]
  rw [he1, he2, he3, unitBoxStepProbExt_coe, unitBoxStepProbExt_coe, unitBoxStepProbExt_coe]

end MarkovChain

end Papers.arxiv_2312_03168

end
