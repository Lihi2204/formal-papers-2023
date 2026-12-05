module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Experimenting with Standard Young Tableaux", arXiv:2303.17023,
   https://arxiv.org/abs/2303.17023v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import PaperLib.Combinatorics.SymmetricFunction.BoxComplement
public import PaperLib.Combinatorics.Young.LatticeChain
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.Combinatorics.Young.OfRowLens

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.StandardTableau.Order

/-!
# Cell Occupants, Sorting Probabilities, and Young–Frobenius Formulas

Basic combinatorial definitions and foundational results from the Preface and opening sections of
Ekhad–Zeilberger, *Experimenting with Standard Young Tableaux* (`arXiv:2303.17023v1`), formulated
on the canonical `YoungDiagram`, `TauCeti.StandardYoungTableau`, and `YoungDiagram.rectangle`
carriers.

## Main declarations

* `Papers.arxiv_2303_17023.occupant`: 1-based occupant $T_{i,j} \in \{1, \dots, |\lambda|\}$
  at a cell $(i, j) \in \lambda$.
* `Papers.arxiv_2303_17023.occupantCount`, `Papers.arxiv_2303_17023.occupantProb`: count and
  uniform rational probability $\Pr(T_{i,j} = r)$.
* `Papers.arxiv_2303_17023.sortingGtCount`, `Papers.arxiv_2303_17023.sortingProb`,
  `Papers.arxiv_2303_17023.minAbsSortingProb`: sorting probability
  $\mathrm{SP}(\lambda, c_1, c_2) = \Pr(T_{c_1} > T_{c_2}) - \Pr(T_{c_2} > T_{c_1})$ and minimal
  absolute sorting probability over pairs of distinct cells.
* `Papers.arxiv_2303_17023.occupant_lower_bound`,
  `Papers.arxiv_2303_17023.occupant_upper_bound`,
  `Papers.arxiv_2303_17023.exists_occupant_eq_of_mem_firstRow_rectangle`: exact occupant range
  bounds for arbitrary shapes and exact support $\{j, \dots, k(j - 1) + 1\}$ on the first row of
  $k \times n$ rectangles.
* `Papers.arxiv_2303_17023.standardCount_eq_youngFrobenius`,
  `Papers.arxiv_2303_17023.standardCount_ofRowLensFin_eq_rational_mul_multinomial`,
  `Papers.arxiv_2303_17023.standardCount_rectangle_eq_superfactorial`: Young–Frobenius formula,
  rational-times-multinomial form for symbolic shapes, and rectangular formula.
* `Papers.arxiv_2303_17023.standardCount_twoTwoOne`,
  `Papers.arxiv_2303_17023.standardCount_fourThreeTwo`,
  `Papers.arxiv_2303_17023.sortingProb_threeThreeThree_transpose_symm`: preface examples
  $(2,2,1)$, $(4,3,2)$, and $(3,3,3)$.

## Source correspondence

* Source: `main.tex` (`arXiv:2303.17023v1`), lines 93–257.
* Young–Frobenius formula: lines 131–138 (`standardCount_eq_youngFrobenius`).
* Occupant range bounds & first-row range: lines 140–162 (`occupant_lower_bound`,
  `occupant_upper_bound`, `exists_occupant_eq_of_mem_firstRow_rectangle`).
* Examples `(2, 2, 1)`, `(4, 3, 2)`, `(3, 3, 3)`: lines 100–127, 156, 188–190, 203, 224–226.
* Sorting probability definition: lines 180–185 (`sortingProb`, `sortingProb_eq_two_mul_sub_one`,
  `sortingProb_of_lt`).
* Symbolic & rectangular Young–Frobenius formulas: lines 236–253.

## Formalization Notes

* In lines 246–253 of `main.tex`, the rectangular formula writes
  $(k - 1)!$ instead of the superfactorial $\prod_{m=0}^{k-1} m!$, which agree for $k \le 3$ but
  differ for $k \ge 4$ (verified at $k = 4, n = 2$, where $f^{(2,2,2,2)} = 14 \ne 7$). Theorem
  `standardCount_rectangle_eq_superfactorial` formalizes the corrected superfactorial identity and
  `rectangular_erratum_four_two` records the $k = 4, n = 2$ discrepancy.
-/

public section

namespace Papers.arxiv_2303_17023

open scoped BigOperators Nat
open TauCeti

/-! ### 1. Cell Occupants, Occupancy Probabilities, and Sorting Probabilities -/

/-- The 1-based occupant $T_{c} \in \{1, \dots, |\mu|\}$ of cell $c \in \mu$ in a standard Young
tableau $T$. -/
@[expose]
def occupant {μ : YoungDiagram} (T : StandardYoungTableau μ) (c : ℕ × ℕ) (hc : c ∈ μ) : ℕ :=
  (T ⟨c, hc⟩).val + 1

/-- Definitional equation for `occupant`. -/
theorem occupant_def {μ : YoungDiagram} (T : StandardYoungTableau μ) (c : ℕ × ℕ) (hc : c ∈ μ) :
    occupant T c hc = (T ⟨c, hc⟩).val + 1 := rfl

/-- The occupant of any cell lies in $\{1, \dots, |\mu|\}$. -/
theorem one_le_occupant_and_le_card {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {c : ℕ × ℕ} (hc : c ∈ μ) : 1 ≤ occupant T c hc ∧ occupant T c hc ≤ μ.card := by
  rw [occupant_def]
  exact ⟨Nat.succ_pos _, (T ⟨c, hc⟩).isLt⟩

/-- Injectivity of `T` on cells in terms of `occupant`. -/
theorem occupant_ne_of_ne {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {c₁ c₂ : ℕ × ℕ} (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) (hne : c₁ ≠ c₂) :
    occupant T c₁ h₁ ≠ occupant T c₂ h₂ := by
  intro h
  simp only [occupant_def, Nat.add_right_cancel_iff] at h
  exact hne (congrArg Subtype.val (T.injective (Fin.ext h)))

/-- Monotonicity of `occupant` under coordinatewise cell ordering `c₁ ≤ c₂`. -/
theorem occupant_lt_of_lt {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {c₁ c₂ : ℕ × ℕ} (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) (hlt : c₁ < c₂) :
    occupant T c₁ h₁ < occupant T c₂ h₂ := by
  rcases c₁ with ⟨i₁, j₁⟩
  rcases c₂ with ⟨i₂, j₂⟩
  rw [Prod.lt_iff] at hlt
  rcases hlt with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have hmid : (i₁, j₂) ∈ μ := μ.up_left_mem hi.le le_rfl h₂
    have hrow : (T ⟨(i₁, j₁), h₁⟩).val ≤ (T ⟨(i₁, j₂), hmid⟩).val := by
      rcases eq_or_lt_of_le hj with rfl | hjlt
      · exact le_rfl
      · exact (T.row_strict hjlt hmid).le
    have hcol : (T ⟨(i₁, j₂), hmid⟩).val < (T ⟨(i₂, j₂), h₂⟩).val := T.col_strict hi h₂
    rw [occupant_def, occupant_def]
    omega
  · have hmid : (i₂, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le h₂
    have hcol : (T ⟨(i₁, j₁), h₁⟩).val ≤ (T ⟨(i₂, j₁), hmid⟩).val := by
      rcases eq_or_lt_of_le hi with rfl | hilt
      · exact le_rfl
      · exact (T.col_strict hilt hmid).le
    have hrow : (T ⟨(i₂, j₁), hmid⟩).val < (T ⟨(i₂, j₂), h₂⟩).val := T.row_strict hj h₂
    rw [occupant_def, occupant_def]
    omega

/-- The number of standard Young tableaux of shape `μ` whose cell `c` has 1-based occupant `r`
(0 when `c ∉ μ`). -/
noncomputable def occupantCount (μ : YoungDiagram) (c : ℕ × ℕ) (r : ℕ) : ℕ :=
  if hc : c ∈ μ then (Finset.univ.filter fun T : StandardYoungTableau μ ↦
    occupant T c hc = r).card else 0

/-- Evaluates `occupantCount μ c r` when `c ∈ μ`. -/
@[simp, grind =]
theorem occupantCount_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) (r : ℕ) :
    occupantCount μ c r =
      (Finset.univ.filter fun T : StandardYoungTableau μ ↦ occupant T c hc = r).card :=
  dite_eq_left hc

/-- `occupantCount` vanishes outside `μ`. -/
@[simp, grind =]
theorem occupantCount_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) (r : ℕ) :
    occupantCount μ c r = 0 :=
  dite_eq_right hc

/-- Summing `occupantCount μ c r` over `1 ≤ r ≤ μ.card` gives `standardCount μ`. -/
theorem sum_occupantCount {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    ∑ r ∈ Finset.Icc 1 μ.card, occupantCount μ c r = standardCount μ := by
  classical
  rw [standardCount_def, ← Finset.card_univ]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 μ.card : Set ℕ) fun r ↦
      Finset.univ.filter fun T : StandardYoungTableau μ ↦ occupant T c hc = r := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T hT₁ hT₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    exact hne (hT₁.symm.trans hT₂)
  have hunion : (Finset.Icc 1 μ.card).biUnion
      (fun r ↦ Finset.univ.filter fun T : StandardYoungTableau μ ↦ occupant T c hc = r) =
      Finset.univ := by
    ext T
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact ⟨occupant T c hc, one_le_occupant_and_le_card T hc, rfl⟩
  rw [Finset.sum_congr rfl fun r _ ↦ occupantCount_of_mem hc r,
    ← Finset.card_biUnion hdisj, hunion]

/-- The uniform rational probability $\Pr(T_c = r)$ that cell `c` has occupant `r` in a uniformly
random standard Young tableau of shape `μ`. -/
@[expose]
noncomputable def occupantProb (μ : YoungDiagram) (c : ℕ × ℕ) (r : ℕ) : ℚ :=
  (occupantCount μ c r : ℚ) / (standardCount μ : ℚ)

/-- Definitional equation for `occupantProb`. -/
theorem occupantProb_def (μ : YoungDiagram) (c : ℕ × ℕ) (r : ℕ) :
    occupantProb μ c r = (occupantCount μ c r : ℚ) / (standardCount μ : ℚ) := rfl

/-- The occupancy probabilities at a cell `c ∈ μ` sum to `1`. -/
theorem sum_occupantProb {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    ∑ r ∈ Finset.Icc 1 μ.card, occupantProb μ c r = 1 := by
  simp only [occupantProb_def, ← Finset.sum_div, ← Nat.cast_sum, sum_occupantCount hc]
  have hpos : (standardCount μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (standardCount_pos μ).ne'
  exact div_self hpos

/-- Number of standard Young tableaux `T` of shape `μ` with `T_{c₁} > T_{c₂}` (0 if either cell
is outside `μ`). -/
noncomputable def sortingGtCount (μ : YoungDiagram) (c₁ c₂ : ℕ × ℕ) : ℕ :=
  if h : c₁ ∈ μ ∧ c₂ ∈ μ then
    (Finset.univ.filter fun T : StandardYoungTableau μ ↦
      occupant T c₂ h.2 < occupant T c₁ h.1).card
  else 0

/-- Evaluates `sortingGtCount` when both cells belong to `μ`. -/
@[simp, grind =]
theorem sortingGtCount_of_mem {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ} (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) :
    sortingGtCount μ c₁ c₂ = (Finset.univ.filter fun T : StandardYoungTableau μ ↦
      occupant T c₂ h₂ < occupant T c₁ h₁).card :=
  dite_eq_left ⟨h₁, h₂⟩

/-- For distinct cells `c₁, c₂ ∈ μ`, the counts for `T_{c₁} > T_{c₂}` and `T_{c₂} > T_{c₁}` sum
to `standardCount μ`. -/
theorem sortingGtCount_add_swap {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) (hne : c₁ ≠ c₂) :
    sortingGtCount μ c₁ c₂ + sortingGtCount μ c₂ c₁ = standardCount μ := by
  classical
  rw [sortingGtCount_of_mem h₁ h₂, sortingGtCount_of_mem h₂ h₁, standardCount_def,
    ← Finset.card_univ]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext T
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (lt_or_gt_of_ne (occupant_ne_of_ne T h₁ h₂ hne)).symm
  · rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    omega

/-- The **sorting probability** of cells `c₁, c₂` in shape `μ`:
$\mathrm{SP}(\mu, c_1, c_2) = \Pr(T_{c_1} > T_{c_2}) - \Pr(T_{c_2} > T_{c_1})$. -/
@[expose]
noncomputable def sortingProb (μ : YoungDiagram) (c₁ c₂ : ℕ × ℕ) : ℚ :=
  ((sortingGtCount μ c₁ c₂ : ℚ) - (sortingGtCount μ c₂ c₁ : ℚ)) / (standardCount μ : ℚ)

/-- Definitional equation for `sortingProb`. -/
theorem sortingProb_def (μ : YoungDiagram) (c₁ c₂ : ℕ × ℕ) :
    sortingProb μ c₁ c₂ =
      ((sortingGtCount μ c₁ c₂ : ℚ) - (sortingGtCount μ c₂ c₁ : ℚ)) / (standardCount μ : ℚ) := rfl

/-- Antisymmetry of sorting probability: `SP(μ, c₁, c₂) = -SP(μ, c₂, c₁)`. -/
theorem sortingProb_swap (μ : YoungDiagram) (c₁ c₂ : ℕ × ℕ) :
    sortingProb μ c₂ c₁ = -sortingProb μ c₁ c₂ := by
  rw [sortingProb_def, sortingProb_def]
  ring

/-- Formula `SP(μ, c₁, c₂) = 2 Pr(T_{c₁} > T_{c₂}) - 1` for distinct cells `c₁ ≠ c₂` in `μ`. -/
theorem sortingProb_eq_two_mul_sub_one {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) (hne : c₁ ≠ c₂) :
    sortingProb μ c₁ c₂ = 2 * ((sortingGtCount μ c₁ c₂ : ℚ) / (standardCount μ : ℚ)) - 1 := by
  have hsum : (sortingGtCount μ c₁ c₂ : ℚ) + (sortingGtCount μ c₂ c₁ : ℚ) =
      (standardCount μ : ℚ) := by
    exact_mod_cast sortingGtCount_add_swap h₁ h₂ hne
  have hpos : (standardCount μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (standardCount_pos μ).ne'
  rw [sortingProb_def]
  field_simp [hpos]
  linarith

/-- If `c₁ < c₂` in the Young diagram cell order, then `T_{c₁} < T_{c₂}` always and
`SP(μ, c₁, c₂) = -1`. -/
theorem sortingProb_of_lt {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) (hlt : c₁ < c₂) :
    sortingProb μ c₁ c₂ = -1 := by
  have h0 : sortingGtCount μ c₁ c₂ = 0 := by
    rw [sortingGtCount_of_mem h₁ h₂, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _
    exact Nat.not_lt.mpr (occupant_lt_of_lt T h₁ h₂ hlt).le
  rw [sortingProb_eq_two_mul_sub_one h₁ h₂ hlt.ne, h0]
  norm_num

/-- Transposition preserves sorting probability: `SP(μ', c₁.swap, c₂.swap) = SP(μ, c₁, c₂)`. -/
theorem sortingProb_transpose {μ : YoungDiagram} (c₁ c₂ : ℕ × ℕ) :
    sortingProb μ.transpose c₁.swap c₂.swap = sortingProb μ c₁ c₂ := by
  classical
  have hgt : ∀ a b : ℕ × ℕ, sortingGtCount μ.transpose a.swap b.swap = sortingGtCount μ a b := by
    intro a b
    by_cases ha : a ∈ μ <;> by_cases hb : b ∈ μ
    · have ha' : a.swap ∈ μ.transpose := YoungDiagram.mem_transpose.mpr (by simpa using ha)
      have hb' : b.swap ∈ μ.transpose := YoungDiagram.mem_transpose.mpr (by simpa using hb)
      rw [sortingGtCount_of_mem ha' hb', sortingGtCount_of_mem ha hb]
      refine Finset.card_bij (fun T _ ↦ (StandardYoungTableau.transposeEquiv μ).symm T)
        (fun T hT ↦ ?_) (fun T₁ _ T₂ _ h ↦ (StandardYoungTableau.transposeEquiv μ).symm.injective h)
        (fun U hU ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        simpa [occupant_def, StandardYoungTableau.transposeEquiv_symm_apply_val] using hT
      · refine ⟨StandardYoungTableau.transposeEquiv μ U, ?_,
          (StandardYoungTableau.transposeEquiv μ).symm_apply_apply U⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
        simpa [occupant_def, StandardYoungTableau.transposeEquiv_apply,
          StandardYoungTableau.transpose_apply_val] using hU
    · have hb' : b.swap ∉ μ.transpose := by simpa [YoungDiagram.mem_transpose] using hb
      rw [sortingGtCount, dite_eq_right (by tauto), sortingGtCount, dite_eq_right (by tauto)]
    · have ha' : a.swap ∉ μ.transpose := by simpa [YoungDiagram.mem_transpose] using ha
      rw [sortingGtCount, dite_eq_right (by tauto), sortingGtCount, dite_eq_right (by tauto)]
    · have ha' : a.swap ∉ μ.transpose := by simpa [YoungDiagram.mem_transpose] using ha
      rw [sortingGtCount, dite_eq_right (by tauto), sortingGtCount, dite_eq_right (by tauto)]
  rw [sortingProb_def, sortingProb_def, hgt c₁ c₂, hgt c₂ c₁, standardCount_transpose]

/-- The set of pairs of distinct cells of `μ`. -/
def distinctCellPairs (μ : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (μ.cells ×ˢ μ.cells).filter fun p ↦ p.1 ≠ p.2

/-- Membership in `distinctCellPairs`. -/
@[simp, grind =]
theorem mem_distinctCellPairs {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ distinctCellPairs μ ↔ p.1 ∈ μ ∧ p.2 ∈ μ ∧ p.1 ≠ p.2 := by
  simp [distinctCellPairs, YoungDiagram.mem_cells, and_assoc]

/-- Nonemptiness of `distinctCellPairs μ` whenever `2 ≤ μ.card`. -/
theorem distinctCellPairs_nonempty {μ : YoungDiagram} (hμ : 2 ≤ μ.card) :
    (distinctCellPairs μ).Nonempty := by
  have hlt : 1 < μ.cells.card := hμ
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp hlt
  exact ⟨(c₁, c₂), mem_distinctCellPairs.mpr ⟨hc₁, hc₂, hne⟩⟩

/-- The minimal absolute sorting probability $\delta(\mu) = \min_{c_1 \ne c_2 \in \mu}
|\mathrm{SP}(\mu, c_1, c_2)|$ (defined as `0` when `μ.card < 2`). -/
noncomputable def minAbsSortingProb (μ : YoungDiagram) : ℚ :=
  if h : (distinctCellPairs μ).Nonempty then
    ((distinctCellPairs μ).image fun p ↦ |sortingProb μ p.1 p.2|).min' (h.image _)
  else 0

/-- Lower bound: `minAbsSortingProb μ ≤ |sortingProb μ c₁ c₂|` for any distinct `c₁, c₂ ∈ μ`. -/
theorem minAbsSortingProb_le {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) (hne : c₁ ≠ c₂) :
    minAbsSortingProb μ ≤ |sortingProb μ c₁ c₂| := by
  have hmem : (c₁, c₂) ∈ distinctCellPairs μ := mem_distinctCellPairs.mpr ⟨h₁, h₂, hne⟩
  have hne_s : (distinctCellPairs μ).Nonempty := ⟨(c₁, c₂), hmem⟩
  rw [minAbsSortingProb, dite_eq_left hne_s]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

/-- Attainment of `minAbsSortingProb μ`: if `2 ≤ μ.card`, some distinct pair `(c₁, c₂)` achieves
it. -/
theorem exists_eq_minAbsSortingProb {μ : YoungDiagram} (hμ : 2 ≤ μ.card) :
    ∃ c₁ ∈ μ, ∃ c₂ ∈ μ, c₁ ≠ c₂ ∧ |sortingProb μ c₁ c₂| = minAbsSortingProb μ := by
  have hne : (distinctCellPairs μ).Nonempty := distinctCellPairs_nonempty hμ
  have hmem : minAbsSortingProb μ ∈
      (distinctCellPairs μ).image fun p ↦ |sortingProb μ p.1 p.2| := by
    rw [minAbsSortingProb, dite_eq_left hne]
    exact Finset.min'_mem _ _
  obtain ⟨⟨c₁, c₂⟩, hc, heq⟩ := Finset.mem_image.mp hmem
  obtain ⟨h₁, h₂, h12⟩ := mem_distinctCellPairs.mp hc
  exact ⟨c₁, h₁, c₂, h₂, h12, heq⟩

/-! ### 2. Occupant Range Bounds and First-Row Rectangular Support -/

/-- **Lower bound on the occupant of cell `(i, j)`**: $T_{i,j} \ge (i + 1)(j + 1)$ (in 1-based
indexing, $T_{i,j} \ge i j$). -/
theorem occupant_lower_bound {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {i j : ℕ} (hij : (i, j) ∈ μ) :
    (i + 1) * (j + 1) ≤ occupant T (i, j) hij := by
  let S := (Finset.range (i + 1)) ×ˢ (Finset.range (j + 1))
  have hsub : S ⊆ μ.cells := by
    intro ⟨a, b⟩ hab
    simp only [S, Finset.mem_product, Finset.mem_range] at hab
    rw [YoungDiagram.mem_cells]
    exact μ.up_left_mem (Nat.lt_succ_iff.mp hab.1) (Nat.lt_succ_iff.mp hab.2) hij
  have hocc_le : ∀ d ∈ S, ∃ hd : d ∈ μ, occupant T d hd ≤ occupant T (i, j) hij := by
    intro ⟨a, b⟩ hab
    have hd : (a, b) ∈ μ := hsub hab
    refine ⟨hd, ?_⟩
    simp only [S, Finset.mem_product, Finset.mem_range] at hab
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab.1) with rfl | ha <;>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab.2) with rfl | hb
    · exact le_rfl
    · exact (occupant_lt_of_lt T hd hij (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, hb⟩))).le
    · exact (occupant_lt_of_lt T hd hij (Prod.lt_iff.mpr (Or.inl ⟨ha, le_rfl⟩))).le
    · exact (occupant_lt_of_lt T hd hij (Prod.lt_iff.mpr (Or.inl ⟨ha, hb.le⟩))).le
  let f : ℕ × ℕ → ℕ := fun d ↦
    if hd : d ∈ μ then (T ⟨d, hd⟩).val else 0
  have hinj : Set.InjOn f S := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h₁ : d₁ ∈ μ := hsub hd₁
    have h₂ : d₂ ∈ μ := hsub hd₂
    simp only [f, dite_eq_left h₁, dite_eq_left h₂] at heq
    exact congrArg Subtype.val (T.injective (Fin.ext heq))
  have himg : S.image f ⊆ Finset.range (occupant T (i, j) hij) := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hdμ, hle⟩ := hocc_le d hd
    rw [Finset.mem_range]
    simpa [f, dite_eq_left hdμ, occupant_def] using hle
  have hcard : S.card ≤ (Finset.range (occupant T (i, j) hij)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  simpa [S, Finset.card_product, Finset.card_range] using hcard

/-- **Upper bound on the occupant of cell `(i, j)`**:
$T_{i,j} \le \sum_{a < i} \lambda_a + \sum_{b < j} \lambda'_b - i j + 1$. -/
theorem occupant_upper_bound {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {i j : ℕ} (hij : (i, j) ∈ μ) :
    occupant T (i, j) hij ≤
      (∑ a ∈ Finset.range i, μ.rowLen a) + (∑ b ∈ Finset.range j, μ.colLen b) - i * j + 1 := by
  let A := μ.cells.filter fun d : ℕ × ℕ ↦ d.1 < i ∨ d.2 < j
  let B := insert (i, j) A
  have hsubset_pref : (μ.cells.filter fun d : ℕ × ℕ ↦
      ∃ hd : d ∈ μ, occupant T d hd ≤ occupant T (i, j) hij) ⊆ B := by
    intro ⟨a, b⟩ hmem
    simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hmem
    rcases hmem with ⟨hd, _, hle⟩
    rw [Finset.mem_insert]
    by_cases ha : a < i
    · exact Or.inr (Finset.mem_filter.mpr ⟨hd, Or.inl ha⟩)
    · by_cases hb : b < j
      · exact Or.inr (Finset.mem_filter.mpr ⟨hd, Or.inr hb⟩)
      · left
        have hai : i ≤ a := Nat.not_lt.mp ha
        have hbj : j ≤ b := Nat.not_lt.mp hb
        by_contra hne
        have hlt_cell : (i, j) < (a, b) :=
          lt_of_le_of_ne (Prod.mk_le_mk.mpr ⟨hai, hbj⟩) (Ne.symm hne)
        have hlt_occ := occupant_lt_of_lt T hij hd hlt_cell
        omega
  have hcard_pref : (μ.cells.filter fun d : ℕ × ℕ ↦
      ∃ hd : d ∈ μ, occupant T d hd ≤ occupant T (i, j) hij).card = occupant T (i, j) hij := by
    let g : ℕ × ℕ → ℕ := fun d ↦ if hd : d ∈ μ then (T ⟨d, hd⟩).val else 0
    have hbij : (μ.cells.filter fun d : ℕ × ℕ ↦
        ∃ hd : d ∈ μ, occupant T d hd ≤ occupant T (i, j) hij).card =
        (Finset.range (occupant T (i, j) hij)).card := by
      refine Finset.card_bij (fun d _ ↦ g d) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)
        (fun v hv ↦ ?_)
      · simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hd
        rcases hd with ⟨hdμ, _, hle⟩
        rw [Finset.mem_range]
        simpa [g, dite_eq_left hdμ, occupant_def] using hle
      · simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hd₁ hd₂
        simp only [g, dite_eq_left hd₁.1, dite_eq_left hd₂.1] at heq
        exact congrArg Subtype.val (T.injective (Fin.ext heq))
      · rw [Finset.mem_range, occupant_def] at hv
        have hvlt : v < μ.card := lt_of_lt_of_le hv (T ⟨(i, j), hij⟩).isLt
        obtain ⟨d, hd⟩ := T.surjective ⟨v, hvlt⟩
        refine ⟨d.1, Finset.mem_filter.mpr ⟨d.2, d.2, ?_⟩, ?_⟩
        · simp only [occupant_def, hd]; omega
        · simp [g, hd]
    simpa only [Finset.card_range] using hbij
  have hle_B : occupant T (i, j) hij ≤ B.card := by
    rw [← hcard_pref]
    exact Finset.card_le_card hsubset_pref
  have hnot : (i, j) ∉ A := by
    simp [A, Finset.mem_filter]
  have hA_card : A.card =
      (∑ a ∈ Finset.range i, μ.rowLen a) + (∑ b ∈ Finset.range j, μ.colLen b) - i * j := by
    let A₁ := μ.cells.filter fun d : ℕ × ℕ ↦ d.1 < i
    let A₂ := μ.cells.filter fun d : ℕ × ℕ ↦ d.2 < j
    have hA_eq : A = A₁ ∪ A₂ := by
      ext d
      simp only [A, A₁, A₂, Finset.mem_union, Finset.mem_filter]
      tauto
    have hA₁_card : A₁.card = ∑ a ∈ Finset.range i, μ.rowLen a := by
      simpa [A₁] using (YoungDiagram.sum_range_rowLen_eq_card_filter_fst μ i).symm
    have hA₂_card : A₂.card = ∑ b ∈ Finset.range j, μ.colLen b := by
      have hfst := YoungDiagram.sum_range_rowLen_eq_card_filter_fst μ.transpose j
      have hsum_col : ∑ b ∈ Finset.range j, μ.transpose.rowLen b =
          ∑ b ∈ Finset.range j, μ.colLen b :=
        Finset.sum_congr rfl fun b _ ↦ μ.rowLen_transpose b
      rw [hsum_col] at hfst
      rw [hfst]
      refine Finset.card_bij (fun d _ ↦ d.swap) (fun d hd ↦ ?_) (fun d₁ _ d₂ _ h ↦ ?_)
        (fun d hd ↦ ?_)
      · simp only [A₂, Finset.mem_filter, YoungDiagram.mem_cells] at hd ⊢
        exact ⟨YoungDiagram.mem_transpose.mpr (by simpa using hd.1), hd.2⟩
      · simpa using congrArg Prod.swap h
      · simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose] at hd
        exact ⟨d.swap, Finset.mem_filter.mpr ⟨hd.1, by simpa using hd.2⟩, by simp⟩
    have hInter : (A₁ ∩ A₂) = Finset.range i ×ˢ Finset.range j := by
      ext ⟨a, b⟩
      simp only [A₁, A₂, Finset.mem_inter, Finset.mem_filter, YoungDiagram.mem_cells,
        Finset.mem_product, Finset.mem_range]
      refine ⟨fun ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
      have hmem : (a, b) ∈ μ := μ.up_left_mem ha.le hb.le hij
      exact ⟨⟨hmem, ha⟩, ⟨hmem, hb⟩⟩
    have hInter_le₁ : (A₁ ∩ A₂).card ≤ A₁.card := Finset.card_le_card Finset.inter_subset_left
    have hInter_le₂ : (A₁ ∩ A₂).card ≤ A₂.card := Finset.card_le_card Finset.inter_subset_right
    have huc := Finset.card_union_add_card_inter A₁ A₂
    rw [← hA_eq, hA₁_card, hA₂_card, hInter, Finset.card_product, Finset.card_range,
      Finset.card_range] at huc
    omega
  have hB_card : B.card = A.card + 1 := Finset.card_insert_of_notMem hnot
  omega

/-- On a `k × n` rectangular diagram `YoungDiagram.rectangle k n`, the occupant of first-row
cell `(0, j)` (1-based `[1, j + 1]`) lies in `[(j + 1), k * j + 1]`. -/
theorem occupant_mem_Icc_firstRow_rectangle {k n j : ℕ} (hk : 1 ≤ k) (hj : j < n)
    (T : StandardYoungTableau (YoungDiagram.rectangle k n)) :
    occupant T (0, j) (YoungDiagram.mem_rectangle_iff.mpr ⟨hk, hj⟩) ∈
      Finset.Icc (j + 1) (k * j + 1) := by
  have hmem : (0, j) ∈ YoungDiagram.rectangle k n := YoungDiagram.mem_rectangle_iff.mpr ⟨hk, hj⟩
  have hlow := occupant_lower_bound T hmem
  have hupp := occupant_upper_bound T hmem
  have hcol : ∑ b ∈ Finset.range j, (YoungDiagram.rectangle k n).colLen b = k * j := by
    have heq : ∀ b ∈ Finset.range j, (YoungDiagram.rectangle k n).colLen b = k := by
      intro b hb
      rw [YoungDiagram.colLen_rectangle_eq_ite, ite_eq_left ((Finset.mem_range.mp hb).trans hj)]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  simp only [Finset.range_zero, Finset.sum_empty, zero_mul, zero_add, Nat.sub_zero, one_mul,
    hcol] at hlow hupp
  exact Finset.mem_Icc.mpr ⟨hlow, hupp⟩

/-- Every integer `r ∈ {j + 1, ..., k * j + 1}` is actually achieved as the occupant of `(0, j)`
in some standard Young tableau of `YoungDiagram.rectangle k n`. -/
theorem exists_occupant_eq_of_mem_firstRow_rectangle {k n j r : ℕ} (hk : 1 ≤ k) (hj : j < n)
    (hr : r ∈ Finset.Icc (j + 1) (k * j + 1)) :
    ∃ T : StandardYoungTableau (YoungDiagram.rectangle k n),
      occupant T (0, j) (YoungDiagram.mem_rectangle_iff.mpr ⟨hk, hj⟩) = r := by
  rw [Finset.mem_Icc] at hr
  let m := r - (j + 1)
  have hm_le : m ≤ (k - 1) * j := by
    have : k * j = (k - 1) * j + j := by
      cases k with
      | zero => omega
      | succ k' => simp [Nat.add_mul]
    omega
  -- Construct a subdiagram ν ≤ rectangle k n of size r = j + 1 + m where (0, j) is a corner:
  -- row 0 has length j + 1; the remaining m cells fill the first j columns across rows 1..k-1.
  let fν : Fin k → ℕ := fun i ↦
    if i.val = 0 then j + 1
    else min j (m - (i.val - 1) * j)
  have hfν_anti : Antitone fν := by
    intro a b hab
    simp only [fν]
    by_cases ha : a.val = 0
    · by_cases hb : b.val = 0
      · rw [ite_eq_left ha, ite_eq_left hb]
      · rw [ite_eq_left ha, ite_eq_right hb]
        exact (min_le_left _ _).trans (Nat.le_succ _)
    · have hb : b.val ≠ 0 := by omega
      rw [ite_eq_right ha, ite_eq_right hb]
      refine min_le_min_left _ (Nat.sub_le_sub_left ?_ m)
      exact Nat.mul_le_mul_right j (Nat.sub_le_sub_right (Fin.le_def.mp hab) 1)
  let ν := YoungDiagram.ofRowLensFin fν hfν_anti
  have hν_le : ν ≤ YoungDiagram.rectangle k n := by
    intro ⟨a, b⟩ hab
    rw [YoungDiagram.mem_iff_lt_rowLen] at hab
    rw [YoungDiagram.mem_rectangle_iff]
    by_cases ha : a < k
    · have ha' : (⟨a, ha⟩ : Fin k).val = a := rfl
      have hlen : ν.rowLen a = fν ⟨a, ha⟩ := by
        simpa [ha'] using YoungDiagram.rowLen_ofRowLensFin fν hfν_anti ⟨a, ha⟩
      rw [hlen] at hab
      refine ⟨ha, lt_of_lt_of_le hab ?_⟩
      dsimp only [fν]
      split_ifs <;> [exact hj; exact (min_le_left _ _).trans hj.le]
    · exfalso
      have h0 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le fν hfν_anti (Nat.not_lt.mp ha)
      change b < ν.rowLen a at hab
      rw [h0] at hab
      omega
  have hν_corner : YoungDiagram.IsCorner ν (0, j) := by
    rw [YoungDiagram.isCorner_def]
    have h0j : (0, j) ∈ ν := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      have hlen : ν.rowLen 0 = fν ⟨0, hk⟩ :=
        YoungDiagram.rowLen_ofRowLensFin fν hfν_anti ⟨0, hk⟩
      rw [hlen]
      simp [fν]
    have h0j1 : (0, j + 1) ∉ ν := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      have hlen : ν.rowLen 0 = fν ⟨0, hk⟩ :=
        YoungDiagram.rowLen_ofRowLensFin fν hfν_anti ⟨0, hk⟩
      rw [hlen]
      simp [fν]
    have h1j : (1, j) ∉ ν := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      by_cases h1k : 1 < k
      · have hlen : ν.rowLen 1 = fν ⟨1, h1k⟩ :=
          YoungDiagram.rowLen_ofRowLensFin fν hfν_anti ⟨1, h1k⟩
        rw [hlen]
        simp [fν]
      · have h0 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le fν hfν_anti (Nat.not_lt.mp h1k)
        change ¬ (j < ν.rowLen 1)
        rw [h0]
        omega
    exact ⟨h0j, h0j1, h1j⟩
  have hν_card : ν.card = r := by
    rw [YoungDiagram.card_ofRowLensFin]
    have hsum_rem : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val ≠ 0), fν i = m := by
      have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val ≠ 0), fν i =
          ∑ t ∈ Finset.range (k - 1), min j (m - t * j) := by
        refine Finset.sum_bij (fun i _ ↦ i.val - 1) (fun i hi ↦ ?_) (fun a ha b hb heq ↦ ?_)
          (fun t ht ↦ ?_) (fun i hi ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by omega)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega)
        · have ht' : t < k - 1 := Finset.mem_range.mp ht
          refine ⟨⟨t + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [fν, hi]
      rw [hbij]
      clear hbij
      -- Prove ∑_{t < q} min j (m - t * j) = m when m ≤ q * j by induction on q.
      have hsum_gen : ∀ q m', m' ≤ q * j → ∑ t ∈ Finset.range q, min j (m' - t * j) = m' := by
        intro q
        induction q with
        | zero =>
          intro m' hm'
          simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mul, Nat.le_zero] at hm' ⊢
          exact hm'.symm
        | succ q' ih =>
          intro m' hm'
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_mul, Nat.sub_zero]
          by_cases hm'j : m' ≤ j
          · rw [min_eq_right hm'j]
            have h0 : ∑ t ∈ Finset.range q', min j (m' - (t + 1) * j) = 0 := by
              refine Finset.sum_eq_zero fun t _ ↦ ?_
              have : m' ≤ (t + 1) * j := hm'j.trans (Nat.le_mul_of_pos_left j (Nat.succ_pos t))
              simp [Nat.sub_eq_zero_of_le this]
            rw [h0, zero_add]
          · have hjlt : j ≤ m' := (Nat.not_le.mp hm'j).le
            rw [min_eq_left hjlt]
            have hm'sub : m' - j ≤ q' * j := by
              rw [Nat.succ_mul] at hm'
              omega
            have hsub_shift : ∀ t ∈ Finset.range q', m' - (t + 1) * j = (m' - j) - t * j := by
              intro t _
              rw [Nat.add_mul, one_mul]
              omega
            rw [Finset.sum_congr rfl fun t ht ↦ by rw [hsub_shift t ht]]
            rw [ih (m' - j) hm'sub]
            omega
      exact hsum_gen (k - 1) m hm_le
    have hsplit := Finset.add_sum_erase Finset.univ fν (Finset.mem_univ (⟨0, hk⟩ : Fin k))
    have herase : Finset.univ.erase (⟨0, hk⟩ : Fin k) =
        Finset.univ.filter (fun i : Fin k ↦ i.val ≠ 0) := by
      ext i
      simp [Fin.ext_iff]
    rw [← hsplit, herase, hsum_rem]
    have hf0 : fν ⟨0, hk⟩ = j + 1 := ite_eq_left rfl
    rw [hf0]
    omega
  -- Build a standard tableau of `rectangle k n` extending `ν` via reading order on `μ \ ν`:
  let μ := YoungDiagram.rectangle k n
  let T_inner : StandardYoungTableau (ν.erase (0, j)) := StandardYoungTableau.rowSuperstandard _
  let T_prefix : StandardYoungTableau ν := StandardYoungTableau.extend hν_corner T_inner
  let restCells : Finset (ℕ ×ₗ ℕ) := (μ.cells \ ν.cells).image toLex
  have hsub_cells : ν.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr hν_le
  have hrest_card : restCells.card = μ.card - ν.card := by
    rw [Finset.card_image_of_injective _ toLex.injective]
    exact Finset.card_sdiff_of_subset hsub_cells
  let iso : Fin restCells.card ≃o restCells := restCells.orderIsoOfFin rfl
  let restEquiv : ↥(μ.cells \ ν.cells) ≃ Fin (μ.card - ν.card) :=
    { toFun := fun c ↦ Fin.cast hrest_card (iso.symm ⟨toLex c.1, Finset.mem_image_of_mem _ c.2⟩)
      invFun := fun idx ↦
        let p := (iso (Fin.cast hrest_card.symm idx)).1
        have hp : ofLex p ∈ μ.cells \ ν.cells := by
          have hmem := (iso (Fin.cast hrest_card.symm idx)).2
          rcases Finset.mem_image.mp hmem with ⟨q, hq, hqp⟩
          change ofLex (iso (Fin.cast hrest_card.symm idx)).1 ∈ μ.cells \ ν.cells
          rw [← hqp]
          exact hq
        ⟨ofLex p, hp⟩
      left_inv := fun c ↦ by simp
      right_inv := fun idx ↦ by simp }
  have hrest_mono : ∀ {a b : ↥(μ.cells \ ν.cells)}, toLex a.1 < toLex b.1 →
      restEquiv a < restEquiv b := by
    intro a b hab
    change (iso.symm ⟨toLex a.1, _⟩).val < (iso.symm ⟨toLex b.1, _⟩).val
    rw [← Fin.lt_def, OrderIso.lt_iff_lt]
    exact Subtype.mk_lt_mk.mpr hab
  let toFin : ↥μ.cells → Fin μ.card := fun c ↦
    if hc : c.1 ∈ ν then
      ⟨(T_prefix ⟨c.1, hc⟩).val, lt_of_lt_of_le (T_prefix ⟨c.1, hc⟩).isLt
        (Finset.card_le_card hsub_cells)⟩
    else
      ⟨ν.card + (restEquiv ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val, by
        have hlt := (restEquiv ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).isLt
        have hle := Finset.card_le_card hsub_cells
        change ν.card + _ < μ.card
        omega⟩
  have htoFin_inj : Function.Injective toFin := by
    intro c₁ c₂ heq
    by_cases h₁ : c₁.1 ∈ ν <;> by_cases h₂ : c₂.1 ∈ ν
    · simp only [toFin, dite_eq_left h₁, dite_eq_left h₂, Fin.mk.injEq] at heq
      have hinj := congrArg Subtype.val (T_prefix.injective (Fin.ext heq))
      exact Subtype.ext hinj
    · simp only [toFin, dite_eq_left h₁, dite_eq_right h₂, Fin.mk.injEq] at heq
      have := (T_prefix ⟨c₁.1, h₁⟩).isLt
      omega
    · simp only [toFin, dite_eq_right h₁, dite_eq_left h₂, Fin.mk.injEq] at heq
      have := (T_prefix ⟨c₂.1, h₂⟩).isLt
      omega
    · simp only [toFin, dite_eq_right h₁, dite_eq_right h₂, Fin.mk.injEq,
        Nat.add_left_cancel_iff] at heq
      have hinj := congrArg Subtype.val (restEquiv.injective (Fin.ext heq))
      exact Subtype.ext hinj
  let equiv : ↥μ.cells ≃ Fin μ.card :=
    Equiv.ofBijective toFin ((Fintype.bijective_iff_injective_and_card toFin).mpr
      ⟨htoFin_inj, by simp [Fintype.card_coe]⟩)
  have hlt_step : ∀ {c₁ c₂ : ↥μ.cells}, c₁.1 < c₂.1 → equiv c₁ < equiv c₂ := by
    intro c₁ c₂ hlt
    change (toFin c₁).val < (toFin c₂).val
    by_cases h₂ : c₂.1 ∈ ν
    · have h₁ : c₁.1 ∈ ν := ν.isLowerSet hlt.le h₂
      simp only [toFin, dite_eq_left h₁, dite_eq_left h₂]
      rcases Prod.lt_iff.mp hlt with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · have hmid : (c₁.1.1, c₂.1.2) ∈ ν := ν.up_left_mem hi.le le_rfl h₂
        have hrow : (T_prefix ⟨c₁.1, h₁⟩).val ≤ (T_prefix ⟨(c₁.1.1, c₂.1.2), hmid⟩).val := by
          rcases eq_or_lt_of_le hj with hj_eq | hjlt
          · have hpair : (c₁.1.1, c₂.1.2) = c₁.1 := Prod.ext rfl hj_eq.symm
            simp [hpair]
          · exact (T_prefix.row_strict hjlt hmid).le
        have hcol : (T_prefix ⟨(c₁.1.1, c₂.1.2), hmid⟩).val < (T_prefix ⟨c₂.1, h₂⟩).val :=
          T_prefix.col_strict hi h₂
        omega
      · have hmid : (c₂.1.1, c₁.1.2) ∈ ν := ν.up_left_mem le_rfl hj.le h₂
        have hcol : (T_prefix ⟨c₁.1, h₁⟩).val ≤ (T_prefix ⟨(c₂.1.1, c₁.1.2), hmid⟩).val := by
          rcases eq_or_lt_of_le hi with hi_eq | hilt
          · have hpair : (c₂.1.1, c₁.1.2) = c₁.1 := Prod.ext hi_eq.symm rfl
            simp [hpair]
          · exact (T_prefix.col_strict hilt hmid).le
        have hrow : (T_prefix ⟨(c₂.1.1, c₁.1.2), hmid⟩).val < (T_prefix ⟨c₂.1, h₂⟩).val :=
          T_prefix.row_strict hj h₂
        omega
    · by_cases h₁ : c₁.1 ∈ ν
      · simp only [toFin, dite_eq_left h₁, dite_eq_right h₂]
        have := (T_prefix ⟨c₁.1, h₁⟩).isLt
        omega
      · simp only [toFin, dite_eq_right h₁, dite_eq_right h₂]
        have hlex : toLex c₁.1 < toLex c₂.1 := by
          rcases Prod.lt_iff.mp hlt with ⟨hi, _⟩ | ⟨hi, hj⟩
          · exact Prod.Lex.left _ _ hi
          · rcases eq_or_lt_of_le hi with h_eq | h_lt
            · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨by simpa using h_eq, hj⟩)
            · exact Prod.Lex.left _ _ h_lt
        have hrm := hrest_mono (a := ⟨c₁.1, Finset.mem_sdiff.mpr ⟨c₁.2, h₁⟩⟩)
          (b := ⟨c₂.1, Finset.mem_sdiff.mpr ⟨c₂.2, h₂⟩⟩) hlex
        exact Nat.add_lt_add_left hrm ν.card
  let T : StandardYoungTableau μ :=
    { toTableau := equiv
      row_strict' := fun {i j₁ j₂} h hcell ↦
        hlt_step (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, h⟩))
      col_strict' := fun {i₁ i₂ j} h hcell ↦
        hlt_step (Prod.lt_iff.mpr (Or.inl ⟨h, le_rfl⟩)) }
  refine ⟨T, ?_⟩
  have hmem0j : (0, j) ∈ μ := YoungDiagram.mem_rectangle_iff.mpr ⟨hk, hj⟩
  have hT_val : (T ⟨(0, j), hmem0j⟩).val = (T_prefix ⟨(0, j), hν_corner.mem⟩).val := by
    change (toFin ⟨(0, j), hmem0j⟩).val = _
    simp [toFin, dite_eq_left hν_corner.mem]
  have hT_max := StandardYoungTableau.extend_apply_self hν_corner T_inner
  change (T_prefix ⟨(0, j), hν_corner.mem⟩).val + 1 = ν.card at hT_max
  rw [occupant_def, hT_val]
  omega

/-! ### 3. Young–Frobenius, Symbolic Shape, and Rectangular Dimension Formulas -/

/-- **Young–Frobenius formula** over `ℚ` for any `k ≥ μ.colLen 0`:
$f^{\mu} = \frac{|\mu|!}{\prod_{i=0}^{k-1}(\mu_i + k - 1 - i)!}
\prod_{0 \le i < l < k}(\mu_i - \mu_l + l - i)$. -/
theorem standardCount_eq_youngFrobenius (μ : YoungDiagram) {k : ℕ} (hk : μ.colLen 0 ≤ k) :
    (standardCount μ : ℚ) =
      ((μ.card ! : ℚ) / ∏ i ∈ Finset.range k, ((μ.betaNumber k i)! : ℚ)) *
        ∏ i ∈ Finset.range k, ∏ l ∈ Finset.Ico (i + 1) k,
          ((μ.betaNumber k i : ℚ) - (μ.betaNumber k l : ℚ)) := by
  have hmul : (standardCount μ : ℚ) * ∏ i ∈ Finset.range k, ((μ.betaNumber k i)! : ℚ) =
      (μ.card ! : ℚ) * ∏ i ∈ Finset.range k, ∏ l ∈ Finset.Ico (i + 1) k,
        ((μ.betaNumber k i : ℚ) - (μ.betaNumber k l : ℚ)) := by
    have hnat := TauCeti.standardCount_mul_prod_factorial_betaNumber μ hk
    have hcast : ∀ i ∈ Finset.range k, ∀ l ∈ Finset.Ico (i + 1) k,
        ((μ.betaNumber k i - μ.betaNumber k l : ℕ) : ℚ) =
          (μ.betaNumber k i : ℚ) - (μ.betaNumber k l : ℚ) := by
      intro i hi l hl
      rw [Finset.mem_Ico] at hl
      have hlt := μ.betaNumber_lt_betaNumber (i := i) (j := l) hl.1 hl.2
      exact Nat.cast_sub hlt.le
    calc
      (standardCount μ : ℚ) * ∏ i ∈ Finset.range k, ((μ.betaNumber k i)! : ℚ)
          = ((standardCount μ * ∏ i ∈ Finset.range k, (μ.betaNumber k i)! : ℕ) : ℚ) := by
            push_cast; rfl
      _ = ((μ.card ! * ∏ i ∈ Finset.range k, ∏ l ∈ Finset.Ico (i + 1) k,
            (μ.betaNumber k i - μ.betaNumber k l) : ℕ) : ℚ) := by rw [hnat]
      _ = (μ.card ! : ℚ) * ∏ i ∈ Finset.range k, ∏ l ∈ Finset.Ico (i + 1) k,
            ((μ.betaNumber k i : ℚ) - (μ.betaNumber k l : ℚ)) := by
          push_cast
          congr 1
          refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun l hl ↦ hcast i hi l hl
  have hden_ne : (∏ i ∈ Finset.range k, ((μ.betaNumber k i)! : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hden_ne]
  linarith

/-- **Symbolic shape formula** expressing $f^{\lambda}$ as an explicit rational function of
$(\lambda_0, \dots, \lambda_{k-1})$ times the multinomial coefficient
$\frac{(\lambda_0 + \dots + \lambda_{k-1})!}{\lambda_0! \cdots \lambda_{k-1}!}$. -/
theorem standardCount_ofRowLensFin_eq_rational_mul_multinomial {k : ℕ}
    (f : Fin k → ℕ) (hf : Antitone f) :
    (standardCount (YoungDiagram.ofRowLensFin f hf) : ℚ) =
      ((∏ i ∈ Finset.range k, ∏ l ∈ Finset.Ico (i + 1) k,
          ((((if hi : i < k then f ⟨i, hi⟩ else 0) + (k - 1 - i) : ℕ) : ℚ) -
            (((if hl : l < k then f ⟨l, hl⟩ else 0) + (k - 1 - l) : ℕ) : ℚ))) /
        ∏ i : Fin k, (((f i + (k - 1 - (i : ℕ))).descFactorial (k - 1 - (i : ℕ)) : ℕ) : ℚ)) *
        ((Nat.multinomial Finset.univ f : ℕ) : ℚ) := by
  let μ := YoungDiagram.ofRowLensFin f hf
  have hcol : μ.colLen 0 ≤ k := YoungDiagram.colLen_zero_ofRowLensFin_le f hf
  have hyf := standardCount_eq_youngFrobenius μ hcol
  have hcard : μ.card = ∑ i : Fin k, f i := YoungDiagram.card_ofRowLensFin f hf
  have hbeta : ∀ i : ℕ, μ.betaNumber k i =
      (if h : i < k then f ⟨i, h⟩ else 0) + (k - 1 - i) := by
    intro i
    rw [YoungDiagram.betaNumber_def]
    split_ifs with h
    · rw [YoungDiagram.rowLen_ofRowLensFin f hf ⟨i, h⟩]
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf (Nat.not_lt.mp h)]
  have hdesc : ∀ i : Fin k,
      ((f i + (k - 1 - (i : ℕ))).descFactorial (k - 1 - (i : ℕ)) : ℚ) * ((f i)! : ℚ) =
        ((μ.betaNumber k i)! : ℚ) := by
    intro i
    have hb : μ.betaNumber k i = f i + (k - 1 - (i : ℕ)) := by
      rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofRowLensFin f hf i]
    rw [hb, mul_comm]
    have hnat : (f i)! * (f i + (k - 1 - (i : ℕ))).descFactorial (k - 1 - (i : ℕ)) =
        (f i + (k - 1 - (i : ℕ)))! := by
      simpa [Nat.add_sub_cancel] using
        Nat.factorial_mul_descFactorial (Nat.le_add_left (k - 1 - (i : ℕ)) (f i))
    exact_mod_cast hnat
  have hbeta_prod : (∏ i ∈ Finset.range k, ((μ.betaNumber k i)! : ℚ)) =
      (∏ i : Fin k, (((f i + (k - 1 - (i : ℕ))).descFactorial (k - 1 - (i : ℕ)) : ℕ) : ℚ)) *
        ∏ i : Fin k, ((f i)! : ℚ) := by
    rw [← Finset.prod_mul_distrib,
      ← Fin.prod_univ_eq_prod_range (fun i ↦ ((μ.betaNumber k i)! : ℚ))]
    exact Finset.prod_congr rfl fun i _ ↦ (hdesc i).symm
  have hmult : (Nat.multinomial Finset.univ f : ℚ) * ∏ i : Fin k, ((f i)! : ℚ) =
      ((∑ i : Fin k, f i)! : ℚ) := by
    rw [mul_comm]
    exact_mod_cast Nat.multinomial_spec Finset.univ f
  have hden_desc_ne :
      (∏ i : Fin k, (((f i + (k - 1 - (i : ℕ))).descFactorial (k - 1 - (i : ℕ)) : ℕ) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (Nat.le_add_left _ _)).ne'
  have hden_fac_ne : (∏ i : Fin k, ((f i)! : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hyf, hcard, hbeta_prod]
  have hnum_eq :
      (∏ i ∈ Finset.range k, ∏ l ∈ Finset.Ico (i + 1) k,
        ((μ.betaNumber k i : ℚ) - (μ.betaNumber k l : ℚ))) =
      (∏ i ∈ Finset.range k, ∏ l ∈ Finset.Ico (i + 1) k,
        ((((if hi : i < k then f ⟨i, hi⟩ else 0) + (k - 1 - i) : ℕ) : ℚ) -
          (((if hl : l < k then f ⟨l, hl⟩ else 0) + (k - 1 - l) : ℕ) : ℚ))) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun l _ ↦ ?_
    rw [hbeta i, hbeta l]
  rw [hnum_eq, ← hmult]
  field_simp [hden_desc_ne, hden_fac_ne]

/-- **Corrected rectangular Young–Frobenius formula** (factorial and Pochhammer forms): for a
$k \times n$ rectangle `YoungDiagram.rectangle k n`,
$f^{(n^k)} = \frac{(k n)! \prod_{m=0}^{k-1} m!}{\prod_{i=0}^{k-1} (n + i)!}
= \frac{\prod_{m=0}^{k-1} m!}{\prod_{m=0}^{k-1} (n + 1)_m} \frac{(k n)!}{(n!)^k}$.
Note: Ekhad–Zeilberger write $(k-1)!$ instead of the superfactorial $\prod_{m=0}^{k-1} m!$
(lines 246–253), which agree for $k \le 3$ but differ for $k \ge 4$. -/
theorem standardCount_rectangle_eq_superfactorial (k n : ℕ) :
    (standardCount (YoungDiagram.rectangle k n) : ℚ) =
      ((((k * n)! : ℚ) * ∏ m ∈ Finset.range k, (m ! : ℚ)) /
        ∏ i ∈ Finset.range k, ((n + i)! : ℚ)) ∧
    (standardCount (YoungDiagram.rectangle k n) : ℚ) =
      ((∏ m ∈ Finset.range k, (m ! : ℚ)) /
        ∏ m ∈ Finset.range k, (ascPochhammer ℚ m).eval ((n : ℚ) + 1)) *
        (((k * n)! : ℚ) / (n ! : ℚ) ^ k) := by
  let μ := YoungDiagram.rectangle k n
  have hcol : μ.colLen 0 ≤ k := by
    rw [YoungDiagram.colLen_rectangle_eq_ite]
    split_ifs <;> omega
  have hyf := standardCount_eq_youngFrobenius μ hcol
  have hcard : μ.card = k * n := YoungDiagram.card_rectangle k n
  have hbeta : ∀ i ∈ Finset.range k, μ.betaNumber k i = n + (k - 1 - i) := by
    intro i hi
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_rectangle,
      ite_eq_left (Finset.mem_range.mp hi)]
  have hden_fac : (∏ i ∈ Finset.range k, ((μ.betaNumber k i)! : ℚ)) =
      ∏ i ∈ Finset.range k, ((n + i)! : ℚ) := by
    rw [← Finset.prod_range_reflect (fun i ↦ ((n + i)! : ℚ)) k]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hbeta i hi]
  have hnum_super :
      (∏ i ∈ Finset.range k, ∏ l ∈ Finset.Ico (i + 1) k,
        ((μ.betaNumber k i : ℚ) - (μ.betaNumber k l : ℚ))) =
      ∏ m ∈ Finset.range k, (m ! : ℚ) := by
    have hdiff :
        (∏ i ∈ Finset.range k, ∏ l ∈ Finset.Ico (i + 1) k,
          ((μ.betaNumber k i : ℚ) - (μ.betaNumber k l : ℚ))) =
        ∏ i ∈ Finset.range k, ∏ l ∈ Finset.Ico (i + 1) k, ((l - i : ℕ) : ℚ) := by
      refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun l hl ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have hl' := Finset.mem_Ico.mp hl
      rw [hbeta i hi, hbeta l (Finset.mem_range.mpr hl'.2)]
      push_cast
      have hle₁ : i ≤ k - 1 := by omega
      have hle₂ : l ≤ k - 1 := by omega
      have hle₃ : i < l := hl'.1
      rw [Nat.cast_sub hle₁, Nat.cast_sub hle₂, Nat.cast_sub hle₃.le]
      ring
    rw [hdiff]
    have hswap : ∀ m : ℕ,
        ∏ i ∈ Finset.range m, ∏ l ∈ Finset.Ico (i + 1) m, ((l - i : ℕ) : ℚ) =
          ∏ j ∈ Finset.range m, (j ! : ℚ) := by
      intro m
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.Ico_self, Finset.prod_empty,
          mul_one]
        have hsplit : ∀ i ∈ Finset.range m',
            ∏ l ∈ Finset.Ico (i + 1) (m' + 1), ((l - i : ℕ) : ℚ) =
            (∏ l ∈ Finset.Ico (i + 1) m', ((l - i : ℕ) : ℚ)) * ((m' - i : ℕ) : ℚ) := by
          intro i hi
          exact Finset.prod_Ico_succ_top (Finset.mem_range.mp hi) _
        rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, ih]
        congr 1
        have hrefl_nat : ∏ i ∈ Finset.range m', (m' - i) = m' ! := by
          calc
            ∏ i ∈ Finset.range m', (m' - i)
                = ∏ i ∈ Finset.range m', (m' - 1 - i + 1) := by
                    refine Finset.prod_congr rfl fun i hi ↦ ?_
                    have := Finset.mem_range.mp hi
                    omega
            _ = ∏ j ∈ Finset.range m', (j + 1) :=
                  Finset.prod_range_reflect (fun j ↦ j + 1) m'
            _ = m' ! := Finset.prod_range_add_one_eq_factorial m'
        exact_mod_cast hrefl_nat
    exact hswap k
  have hpart1 : (standardCount (YoungDiagram.rectangle k n) : ℚ) =
      (((k * n)! : ℚ) * ∏ m ∈ Finset.range k, (m ! : ℚ)) /
        ∏ i ∈ Finset.range k, ((n + i)! : ℚ) := by
    rw [hyf, hcard, hden_fac, hnum_super]
    ring
  refine ⟨hpart1, ?_⟩
  have hpoch : ∀ m : ℕ, (ascPochhammer ℚ m).eval ((n : ℚ) + 1) * (n ! : ℚ) = ((n + m)! : ℚ) := by
    intro m
    rw [mul_comm]
    exact_mod_cast factorial_mul_ascPochhammer ℚ n m
  have hprod_poch :
      (∏ m ∈ Finset.range k, (ascPochhammer ℚ m).eval ((n : ℚ) + 1)) * (n ! : ℚ) ^ k =
        ∏ i ∈ Finset.range k, ((n + i)! : ℚ) := by
    calc
      (∏ m ∈ Finset.range k, (ascPochhammer ℚ m).eval ((n : ℚ) + 1)) * (n ! : ℚ) ^ k
          = (∏ m ∈ Finset.range k, (ascPochhammer ℚ m).eval ((n : ℚ) + 1)) *
              (∏ _m ∈ Finset.range k, (n ! : ℚ)) := by rw [Finset.prod_const, Finset.card_range]
      _ = ∏ m ∈ Finset.range k, ((ascPochhammer ℚ m).eval ((n : ℚ) + 1) * (n ! : ℚ)) := by
            rw [← Finset.prod_mul_distrib]
      _ = ∏ m ∈ Finset.range k, ((n + m)! : ℚ) := Finset.prod_congr rfl fun m _ ↦ hpoch m
  have hden_ne : (∏ i ∈ Finset.range k, ((n + i)! : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_ne : (n ! : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hpoch_ne : (∏ m ∈ Finset.range k, (ascPochhammer ℚ m).eval ((n : ℚ) + 1)) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hprod_poch
    exact hden_ne hprod_poch.symm
  rw [hpart1, ← hprod_poch]
  field_simp [hpoch_ne, hfac_ne]

/-- Counterexample witnessing the $(k - 1)!$ vs superfactorial $\prod_{m=0}^{k-1} m!$ discrepancy
in lines 246 and 253 of `main.tex` at $k = 4, n = 2$:
$f^{(2,2,2,2)} = 14$, whereas the formula with $(k - 1)!$ evaluates to $7$. -/
theorem rectangular_erratum_four_two :
    standardCount (YoungDiagram.rectangle 4 2) = 14 ∧
    (((4 * 2)! * (4 - 1)! : ℚ) / ∏ i ∈ Finset.range 4, ((2 + i)! : ℚ)) = 7 := by
  have h1 := (standardCount_rectangle_eq_superfactorial 4 2).1
  have hq : (standardCount (YoungDiagram.rectangle 4 2) : ℚ) = 14 := by
    rw [h1]
    norm_num [Finset.prod_range_succ, Nat.factorial]
  refine ⟨by exact_mod_cast hq, ?_⟩
  norm_num [Finset.prod_range_succ, Nat.factorial]

/-! ### 4. Preface Concrete Examples: $(2,2,1)$, $(4,3,2)$, and $(3,3,3)$ -/

/-- The Young diagram of shape `(2, 2, 1)`. -/
@[expose]
def shapeTwoTwoOne : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![2, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))

/-- The shape `(2, 2, 1)` has `5` cells and `5` standard Young tableaux. -/
theorem standardCount_twoTwoOne :
    shapeTwoTwoOne.card = 5 ∧ standardCount shapeTwoTwoOne = 5 := by
  have hcard : shapeTwoTwoOne.card = 5 := by
    rw [shapeTwoTwoOne, YoungDiagram.card_ofRowLensFin]
    decide
  have hcol : shapeTwoTwoOne.colLen 0 ≤ 3 := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hyf := standardCount_eq_youngFrobenius shapeTwoTwoOne hcol
  have hrow0 : shapeTwoTwoOne.rowLen 0 = 2 := by
    simpa [shapeTwoTwoOne] using YoungDiagram.rowLen_ofRowLensFin (![2, 2, 1] : Fin 3 → ℕ)
      (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨0, by decide⟩
  have hrow1 : shapeTwoTwoOne.rowLen 1 = 2 := by
    simpa [shapeTwoTwoOne] using YoungDiagram.rowLen_ofRowLensFin (![2, 2, 1] : Fin 3 → ℕ)
      (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨1, by decide⟩
  have hrow2 : shapeTwoTwoOne.rowLen 2 = 1 := by
    simpa [shapeTwoTwoOne] using YoungDiagram.rowLen_ofRowLensFin (![2, 2, 1] : Fin 3 → ℕ)
      (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨2, by decide⟩
  have hb0 : shapeTwoTwoOne.betaNumber 3 0 = 4 := by simp [YoungDiagram.betaNumber_def, hrow0]
  have hb1 : shapeTwoTwoOne.betaNumber 3 1 = 3 := by simp [YoungDiagram.betaNumber_def, hrow1]
  have hb2 : shapeTwoTwoOne.betaNumber 3 2 = 1 := by simp [YoungDiagram.betaNumber_def, hrow2]
  have hq : (standardCount shapeTwoTwoOne : ℚ) = 5 := by
    rw [hyf, hcard]
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      Finset.Ico_self, hb0, hb1, hb2]
    norm_num [Finset.prod_Ico_succ_top, hb0, hb1, hb2, Nat.factorial]
  exact ⟨hcard, by exact_mod_cast hq⟩

/-- On shape `(4, 3, 2)`, there are `168` standard Young tableaux. -/
theorem standardCount_fourThreeTwo :
    standardCount (YoungDiagram.ofRowLensFin ![4, 3, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide))) = 168 := by
  let μ := YoungDiagram.ofRowLensFin ![4, 3, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hcard : μ.card = 9 := by
    rw [YoungDiagram.card_ofRowLensFin]
    decide
  have hcol : μ.colLen 0 ≤ 3 := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hyf := standardCount_eq_youngFrobenius μ hcol
  have hrow0 : μ.rowLen 0 = 4 := by
    simpa [μ] using YoungDiagram.rowLen_ofRowLensFin (![4, 3, 2] : Fin 3 → ℕ)
      (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨0, by decide⟩
  have hrow1 : μ.rowLen 1 = 3 := by
    simpa [μ] using YoungDiagram.rowLen_ofRowLensFin (![4, 3, 2] : Fin 3 → ℕ)
      (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨1, by decide⟩
  have hrow2 : μ.rowLen 2 = 2 := by
    simpa [μ] using YoungDiagram.rowLen_ofRowLensFin (![4, 3, 2] : Fin 3 → ℕ)
      (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨2, by decide⟩
  have hb0 : μ.betaNumber 3 0 = 6 := by simp [YoungDiagram.betaNumber_def, hrow0]
  have hb1 : μ.betaNumber 3 1 = 4 := by simp [YoungDiagram.betaNumber_def, hrow1]
  have hb2 : μ.betaNumber 3 2 = 2 := by simp [YoungDiagram.betaNumber_def, hrow2]
  have hq : (standardCount μ : ℚ) = 168 := by
    rw [hyf, hcard]
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      Finset.Ico_self, hb0, hb1, hb2]
    norm_num [Finset.prod_Ico_succ_top, hb0, hb1, hb2, Nat.factorial]
  exact_mod_cast hq

/-- On the $3 \times 3$ square `(3, 3, 3)`, the sorting probability of `[1, 2]` vs `[2, 1]`
(0-based `(0, 1)` vs `(1, 0)`) is `0` by transpose symmetry. -/
theorem sortingProb_threeThreeThree_transpose_symm :
    sortingProb (YoungDiagram.rectangle 3 3) (0, 1) (1, 0) = 0 := by
  have htr : (YoungDiagram.rectangle 3 3).transpose = YoungDiagram.rectangle 3 3 := by
    simp
  have hsym := sortingProb_transpose (μ := YoungDiagram.rectangle 3 3) (0, 1) (1, 0)
  rw [htr] at hsym
  change sortingProb (YoungDiagram.rectangle 3 3) (1, 0) (0, 1) =
    sortingProb (YoungDiagram.rectangle 3 3) (0, 1) (1, 0) at hsym
  rw [sortingProb_swap] at hsym
  linarith

end Papers.arxiv_2303_17023

