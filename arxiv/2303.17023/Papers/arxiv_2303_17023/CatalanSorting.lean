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

public import PaperLib.Combinatorics.Young.SkewDecomposition
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2303_17023.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal Sorting Probabilities and First-Row Occupancy on the Catalan Poset

Formalization of the Catalan-poset ($2 \times n$ rectangular Young diagram) occupancy formulas,
limiting first-row distribution, symbolic sorting probabilities, $O(1/n)$ minimal
sorting-probability bounds, and bounded zero-limit search (`FindZero` up to $K = 100$) from
Ekhad–Zeilberger, *Experimenting with Standard Young Tableaux* (`arXiv:2303.17023v1`), proved
under standard Lean axioms on canonical `YoungDiagram`, `TauCeti.StandardYoungTableau`, and
`YoungDiagram.rectangle` carriers.

## Main declarations

* `Papers.arxiv_2303_17023.standardCount_catalan`,
  `Papers.arxiv_2303_17023.standardCount_twoRow`,
  `Papers.arxiv_2303_17023.skewStandardCount_catalan`: Catalan dimension
  $f^{(n,n)} = \frac{(2n)!}{n!(n+1)!}$ and closed-form straight and skew $2$-row tableau counts.
* `Papers.arxiv_2303_17023.occupantProb_catalan_firstRow`,
  `Papers.arxiv_2303_17023.occupantProb_catalan_firstRow_add`,
  `Papers.arxiv_2303_17023.occupantProb_catalan_firstRow_eq_zero`: exact finite-$n$ occupancy
  distribution of first-row cell $[1, i]$ in shape $(n, n)$.
* `Papers.arxiv_2303_17023.catalanLimitProb`,
  `Papers.arxiv_2303_17023.tendsto_occupantProb_catalan_firstRow`,
  `Papers.arxiv_2303_17023.sum_catalanLimitProb`,
  `Papers.arxiv_2303_17023.sum_range_catalanLimitProb_add`: limiting first-row occupancy
  distribution as $n \to \infty$, pointwise convergence, and normalization.
* `Papers.arxiv_2303_17023.sortingGtCount_catalan_firstRow`,
  `Papers.arxiv_2303_17023.sortingProb_catalan_firstRow`: reduction of $2$-row
  first-vs-second-row sorting probabilities to first-row occupancy sums.
* `Papers.arxiv_2303_17023.sortingProb_catalan_cell13_cell21`,
  `Papers.arxiv_2303_17023.isBigO_sortingProb_catalan_cell13_cell21`,
  `Papers.arxiv_2303_17023.isBigO_minAbsSortingProb_catalan`: exact formula
  $\frac{3}{2n-1}$, $O(1/n^4)$ expansion for $[1, 3]$ vs $[2, 1]$, and $O(1/n)$ bound on
  $\delta((n, n))$.
* `Papers.arxiv_2303_17023.sortingProb_catalan_cell15_cell22`,
  `Papers.arxiv_2303_17023.isBigO_sortingProb_catalan_cell15_cell22`: exact formula and
  $O(1/n^4)$ expansion for $[1, 5]$ vs $[2, 2]$.
* `Papers.arxiv_2303_17023.tendsto_sortingProb_catalan_firstRow`,
  `Papers.arxiv_2303_17023.catalan_findZero_hundred`: limiting sorting probability and complete
  characterization of all pairs $([1, j], [m_1, m_2])$ with $j, m_2 \le 100$ whose sorting
  probability on $(n, n)$ tends to $0$.

## Source correspondence

* Source: `main.tex` (`arXiv:2303.17023v1`), lines 402–453.
* Sorting probability of $[1, 3]$ vs $[2, 1]$, $O(1/n^4)$ expansion, and $O(1/n)$ minimal sorting
  probability bound: lines 408–424 (`sortingProb_catalan_cell13_cell21`,
  `isBigO_sortingProb_catalan_cell13_cell21`, `isBigO_minAbsSortingProb_catalan`).
* Sorting probability of $[1, 5]$ vs $[2, 2]$ and $O(1/n^4)$ expansion: lines 426–439
  (`sortingProb_catalan_cell15_cell22`, `isBigO_sortingProb_catalan_cell15_cell22`).
* `FindZero` exhaustive check for $K = 100$: lines 440–443 (`catalan_findZero_hundred`).
* Symbolic first-row occupancy and limiting distribution on $(n, n)$: lines 445–453
  (`occupantProb_catalan_firstRow`, `catalanLimitProb`,
  `tendsto_occupantProb_catalan_firstRow`, `sum_catalanLimitProb`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_17023

open scoped BigOperators Nat
open TauCeti

/-! ### 1. Exact Finite-$n$ Catalan Counts and First-Row Occupancy Formula -/

/-- **Catalan tableau dimension**: the number of standard Young tableaux of shape $(n, n)$ is the
Catalan number $f^{(n,n)} = \frac{(2n)!}{n!(n+1)!}$. -/
theorem standardCount_catalan (n : ℕ) :
    (standardCount (YoungDiagram.rectangle 2 n) : ℚ) =
      ((2 * n)! : ℚ) / ((n ! : ℚ) * ((n + 1)! : ℚ)) := by
  have h := (standardCount_rectangle_eq_superfactorial 2 n).1
  rw [h]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, add_zero,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one]

/-- Closed-form hook/Young–Frobenius count for any Young diagram `μ` with at most `2` rows:
$f^{(a, b)} = \frac{(a + b)!(a - b + 1)}{(a + 1)! b!}$. -/
theorem standardCount_twoRow {μ : YoungDiagram} (hcol : μ.colLen 0 ≤ 2) :
    (standardCount μ : ℚ) =
      (((μ.rowLen 0 + μ.rowLen 1)! : ℚ) * ((μ.rowLen 0 - μ.rowLen 1 + 1 : ℕ) : ℚ)) /
        (((μ.rowLen 0 + 1)! : ℚ) * ((μ.rowLen 1)! : ℚ)) := by
  have hyf := standardCount_eq_youngFrobenius μ hcol
  have hcard : μ.card = μ.rowLen 0 + μ.rowLen 1 := by
    simpa [Finset.sum_range_succ] using μ.card_eq_sum_range_rowLen hcol
  have hb0 : μ.betaNumber 2 0 = μ.rowLen 0 + 1 := by simp [YoungDiagram.betaNumber_def]
  have hb1 : μ.betaNumber 2 1 = μ.rowLen 1 := by simp [YoungDiagram.betaNumber_def]
  have hanti : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 zero_le_one
  have hdiff : (μ.betaNumber 2 0 : ℚ) - (μ.betaNumber 2 1 : ℚ) =
      ((μ.rowLen 0 - μ.rowLen 1 + 1 : ℕ) : ℚ) := by
    rw [hb0, hb1, ← Nat.sub_add_comm hanti, Nat.cast_sub (hanti.trans (Nat.le_succ _))]
  rw [hyf, hcard]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Finset.Ico_self, mul_one]
  have hico : (∏ l ∈ Finset.Ico 1 2, ((μ.betaNumber 2 0 : ℚ) - (μ.betaNumber 2 l : ℚ))) =
      ((μ.rowLen 0 - μ.rowLen 1 + 1 : ℕ) : ℚ) := by
    rw [show Finset.Ico 1 2 = {1} from rfl, Finset.prod_singleton, hdiff]
  rw [hico, hb0, hb1, div_mul_eq_mul_div]

/-- Closed-form skew standard tableau count for `(YoungDiagram.rectangle 2 n) / ν` when
`ν ≤ YoungDiagram.rectangle 2 n`, proved via 180-degree box complementation. -/
theorem skewStandardCount_catalan {n : ℕ} {ν : YoungDiagram}
    (hν : ν ≤ YoungDiagram.rectangle 2 n) :
    (ν.skewStandardCount (YoungDiagram.rectangle 2 n) : ℚ) =
      (((2 * n - ν.rowLen 0 - ν.rowLen 1)! : ℚ) * ((ν.rowLen 0 - ν.rowLen 1 + 1 : ℕ) : ℚ)) /
        (((n - ν.rowLen 1 + 1)! : ℚ) * ((n - ν.rowLen 0)! : ℚ)) := by
  rw [YoungDiagram.skewStandardCount_rectangle hν]
  let κ := ν.boxComplement 2 n
  have hκ_le : κ ≤ YoungDiagram.rectangle 2 n := YoungDiagram.boxComplement_le_rectangle 2 n ν
  have hκ_col : κ.colLen 0 ≤ 2 := by
    refine (YoungDiagram.colLen_le_of_le hκ_le 0).trans ?_
    rw [YoungDiagram.colLen_rectangle_eq_ite]
    split_ifs <;> omega
  have hr0 : κ.rowLen 0 = n - ν.rowLen 1 := by
    change (ν.boxComplement 2 n).rowLen 0 = n - ν.rowLen 1
    rw [YoungDiagram.rowLen_boxComplement_of_lt (by decide)]
  have hr1 : κ.rowLen 1 = n - ν.rowLen 0 := by
    change (ν.boxComplement 2 n).rowLen 1 = n - ν.rowLen 0
    rw [YoungDiagram.rowLen_boxComplement_of_lt (by decide)]
  have hν0 : ν.rowLen 0 ≤ n := by
    simpa [YoungDiagram.rowLen_rectangle] using YoungDiagram.rowLen_le_of_le hν 0
  have hν10 : ν.rowLen 1 ≤ ν.rowLen 0 := ν.rowLen_anti 0 1 zero_le_one
  have hsum : κ.rowLen 0 + κ.rowLen 1 = 2 * n - ν.rowLen 0 - ν.rowLen 1 := by omega
  have hsub : κ.rowLen 0 - κ.rowLen 1 + 1 = ν.rowLen 0 - ν.rowLen 1 + 1 := by omega
  rw [standardCount_twoRow hκ_col, hsum, hsub, hr0, hr1]

private def twoRowFn (a b : ℕ) : Fin 2 → ℕ :=
  fun k ↦ if k.val = 0 then a else b

private theorem twoRowFn_anti {a b : ℕ} (h : b ≤ a) : Antitone (twoRowFn a b) := by
  intro x y hxy
  fin_cases x <;> fin_cases y
  · exact le_rfl
  · exact h
  · exact absurd (Fin.le_def.mp hxy) (by decide)
  · exact le_rfl

private def twoRowShape (a b : ℕ) (h : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (twoRowFn a b) (twoRowFn_anti h)

private theorem rowLen_twoRowShape_zero {a b : ℕ} (h : b ≤ a) :
    (twoRowShape a b h).rowLen 0 = a := by
  simpa [twoRowShape, twoRowFn] using
    YoungDiagram.rowLen_ofRowLensFin (twoRowFn a b) (twoRowFn_anti h) ⟨0, by decide⟩

private theorem rowLen_twoRowShape_one {a b : ℕ} (h : b ≤ a) :
    (twoRowShape a b h).rowLen 1 = b := by
  simpa [twoRowShape, twoRowFn] using
    YoungDiagram.rowLen_ofRowLensFin (twoRowFn a b) (twoRowFn_anti h) ⟨1, by decide⟩

private theorem rowLen_twoRowShape_of_le {a b : ℕ} (h : b ≤ a) {k : ℕ} (hk : 2 ≤ k) :
    (twoRowShape a b h).rowLen k = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (twoRowFn a b) (twoRowFn_anti h) hk

private theorem card_twoRowShape {a b : ℕ} (h : b ≤ a) :
    (twoRowShape a b h).card = a + b := by
  change (YoungDiagram.ofRowLensFin (twoRowFn a b) (twoRowFn_anti h)).card = a + b
  rw [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_two]
  rfl

private theorem occupantCount_eq_sum_subdiagrams (μ : YoungDiagram) (c : ℕ × ℕ) {r : ℕ}
    (hr : 1 ≤ r) :
    occupantCount μ c r =
      ∑ ν ∈ μ.subdiagrams.filter (fun ν ↦ ν.card = r ∧ ν.IsCorner c),
        standardCount (ν.erase c) * ν.skewStandardCount μ := by
  classical
  have hsub : r - 1 + 1 = r := Nat.sub_add_cancel hr
  rw [← hsub, ← YoungDiagram.occupantCount_eq_sum μ c (r - 1)]
  by_cases hc : c ∈ μ
  · rw [occupantCount_of_mem hc, YoungDiagram.occupantCount_of_mem hc, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun T ↦ ?_)
    rw [occupant_def]
    omega
  · rw [occupantCount_of_notMem hc, YoungDiagram.occupantCount_of_notMem hc]

private theorem filter_subdiagrams_catalan_firstRow {n i m : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (hm : m < i) :
    (YoungDiagram.rectangle 2 n).subdiagrams.filter
        (fun ν ↦ ν.card = i + m ∧ ν.IsCorner (0, i - 1)) =
      {twoRowShape i m hm.le} := by
  ext ν
  simp only [Finset.mem_filter, YoungDiagram.mem_subdiagrams, Finset.mem_singleton]
  refine ⟨fun ⟨hle, hcard, hcorn⟩ ↦ ?_, fun h ↦ ?_⟩
  · apply YoungDiagram.rowLen_injective
    ext k
    have hcol : ν.colLen 0 ≤ 2 := by
      refine (YoungDiagram.colLen_le_of_le hle 0).trans ?_
      rw [YoungDiagram.colLen_rectangle_eq_ite]
      split_ifs <;> omega
    have hr0 : ν.rowLen 0 = i := by
      have := hcorn.rowLen_eq_snd_add_one
      dsimp only at this
      omega
    have hr1 : ν.rowLen 1 = m := by
      have hc := ν.card_eq_sum_range_rowLen hcol
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, hr0] at hc
      omega
    rcases k with _ | _ | k
    · rw [hr0, rowLen_twoRowShape_zero]
    · change ν.rowLen 1 = (twoRowShape i m hm.le).rowLen 1
      rw [hr1, rowLen_twoRowShape_one]
    · rw [ν.rowLen_eq_zero_of_colLen_le (hcol.trans (by omega)),
        rowLen_twoRowShape_of_le hm.le (by omega)]
  · subst h
    refine ⟨YoungDiagram.le_of_forall_rowLen_le fun k ↦ ?_, card_twoRowShape hm.le, ?_⟩
    · rcases k with _ | _ | k
      · simp [rowLen_twoRowShape_zero, YoungDiagram.rowLen_rectangle, hin]
      · change (twoRowShape i m hm.le).rowLen 1 ≤ (YoungDiagram.rectangle 2 n).rowLen 1
        rw [rowLen_twoRowShape_one, YoungDiagram.rowLen_rectangle, ite_eq_left (by decide)]
        omega
      · rw [rowLen_twoRowShape_of_le hm.le (by omega)]
        exact Nat.zero_le _
    · rw [YoungDiagram.isCorner_def]
      dsimp only
      rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_iff_lt_rowLen, rowLen_twoRowShape_zero, rowLen_twoRowShape_one]
      omega

/-- Outside `[i, 2 * i - 1]`, the occupancy probability of first-row cell `(0, i - 1)` in
`YoungDiagram.rectangle 2 n` vanishes. -/
theorem occupantProb_catalan_firstRow_eq_zero {n i r : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (hr : r ∉ Finset.Icc i (2 * i - 1)) :
    occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r = 0 := by
  have hc : (0, i - 1) ∈ YoungDiagram.rectangle 2 n :=
    YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
  have hcnt : occupantCount (YoungDiagram.rectangle 2 n) (0, i - 1) r = 0 := by
    rw [occupantCount_of_mem hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _ heq
    apply hr
    have hmem := occupant_mem_Icc_firstRow_rectangle (k := 2) (n := n) (j := i - 1)
      (by decide) (by omega) T
    rw [Finset.mem_Icc] at hmem ⊢
    omega
  rw [occupantProb_def, hcnt, Nat.cast_zero, zero_div]

/-- Exact finite-$n$ occupancy probability at cell `(0, i - 1)` for `r = i + m` (`m < i`) in
`YoungDiagram.rectangle 2 n`. -/
theorem occupantProb_catalan_firstRow_add {n i m : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hm : m < i) :
    occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) (i + m) =
      (((i + m - 1)! : ℚ) * ((i - m : ℕ) : ℚ) * ((i - m + 1 : ℕ) : ℚ) /
        ((i ! : ℚ) * (m ! : ℚ))) *
      ((n.descFactorial i : ℚ) * ((n + 1).descFactorial m : ℚ) /
        ((2 * n).descFactorial (i + m) : ℚ)) := by
  let ν := twoRowShape i m hm.le
  have hfilter := filter_subdiagrams_catalan_firstRow hi hin hm
  have hcorn : ν.IsCorner (0, i - 1) := by
    have hmem : ν ∈ (YoungDiagram.rectangle 2 n).subdiagrams.filter
        (fun ν ↦ ν.card = i + m ∧ ν.IsCorner (0, i - 1)) := by
      rw [hfilter]; exact Finset.mem_singleton_self ν
    exact (Finset.mem_filter.mp hmem).2.2
  have hle : ν ≤ YoungDiagram.rectangle 2 n := by
    have hmem : ν ∈ (YoungDiagram.rectangle 2 n).subdiagrams.filter
        (fun ν ↦ ν.card = i + m ∧ ν.IsCorner (0, i - 1)) := by
      rw [hfilter]; exact Finset.mem_singleton_self ν
    exact YoungDiagram.mem_subdiagrams.mp (Finset.mem_filter.mp hmem).1
  have hcnt : occupantCount (YoungDiagram.rectangle 2 n) (0, i - 1) (i + m) =
      standardCount (ν.erase (0, i - 1)) * ν.skewStandardCount (YoungDiagram.rectangle 2 n) := by
    rw [occupantCount_eq_sum_subdiagrams _ _ (by omega), hfilter, Finset.sum_singleton]
  have herase_col : (ν.erase (0, i - 1)).colLen 0 ≤ 2 :=
    (YoungDiagram.colLen_le_of_le (YoungDiagram.erase_le ν _) 0).trans
      (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
  have herase_r0 : (ν.erase (0, i - 1)).rowLen 0 = i - 1 := by
    rw [hcorn.rowLen_erase, ite_eq_left rfl, rowLen_twoRowShape_zero]
  have herase_r1 : (ν.erase (0, i - 1)).rowLen 1 = m := by
    rw [hcorn.rowLen_erase, ite_eq_right (by simp), rowLen_twoRowShape_one]
  have hinner : (standardCount (ν.erase (0, i - 1)) : ℚ) =
      (((i + m - 1)! : ℚ) * ((i - m : ℕ) : ℚ)) / ((i ! : ℚ) * (m ! : ℚ)) := by
    rw [standardCount_twoRow herase_col, herase_r0, herase_r1]
    have h1 : i - 1 + m = i + m - 1 := by omega
    have h2 : i - 1 - m + 1 = i - m := by omega
    have h3 : i - 1 + 1 = i := by omega
    rw [h1, h2, h3]
  have hskew : (ν.skewStandardCount (YoungDiagram.rectangle 2 n) : ℚ) =
      (((2 * n - (i + m))! : ℚ) * ((i - m + 1 : ℕ) : ℚ)) /
        ((((n + 1 - m))! : ℚ) * ((n - i)! : ℚ)) := by
    rw [skewStandardCount_catalan hle, rowLen_twoRowShape_zero, rowLen_twoRowShape_one]
    have h1 : 2 * n - i - m = 2 * n - (i + m) := by omega
    have h2 : n - m + 1 = n + 1 - m := by omega
    rw [h1, h2]
  have hfac_n : ((n - i)! : ℚ) * (n.descFactorial i : ℚ) = (n ! : ℚ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hin
  have hfac_n1 : ((n + 1 - m)! : ℚ) * ((n + 1).descFactorial m : ℚ) = ((n + 1)! : ℚ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial (by omega : m ≤ n + 1)
  have hfac_2n : ((2 * n - (i + m))! : ℚ) * ((2 * n).descFactorial (i + m) : ℚ) =
      ((2 * n)! : ℚ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial (by omega : i + m ≤ 2 * n)
  have hne_i : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_m : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_ni : ((n - i)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_nm : ((n + 1 - m)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_2nm : ((2 * n - (i + m))! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_desc2n : ((2 * n).descFactorial (i + m) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hne_n : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_n1 : ((n + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_2n : ((2 * n)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [occupantProb_def, hcnt, Nat.cast_mul, hinner, hskew, standardCount_catalan]
  rw [← hfac_n, ← hfac_n1, ← hfac_2n]
  field_simp [hne_i, hne_m, hne_ni, hne_nm, hne_2nm, hne_desc2n, hne_n, hne_n1, hne_2n]

/-- **Exact finite-$n$ first-row occupancy formula** on the Catalan poset
`YoungDiagram.rectangle 2 n`: for `1 ≤ i ≤ n`, cell `(0, i - 1)` (1-based `[1, i]`) takes value
`r` with uniform probability supported on `Finset.Icc i (2 * i - 1)`. -/
theorem occupantProb_catalan_firstRow {n i r : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r =
      if r ∈ Finset.Icc i (2 * i - 1) then
        (((r - 1)! : ℚ) * ((2 * i - r : ℕ) : ℚ) * ((2 * i - r + 1 : ℕ) : ℚ) /
          ((i ! : ℚ) * ((r - i)! : ℚ))) *
        (((n.descFactorial i : ℕ) : ℚ) * (((n + 1).descFactorial (r - i) : ℕ) : ℚ) /
          (((2 * n).descFactorial r : ℕ) : ℚ))
      else 0 := by
  by_cases hr : r ∈ Finset.Icc i (2 * i - 1)
  · rw [ite_eq_left hr]
    obtain ⟨hri, hr2i⟩ := Finset.mem_Icc.mp hr
    have hm : r - i < i := by omega
    have hadd := occupantProb_catalan_firstRow_add hi hin hm
    have hir : i + (r - i) = r := by omega
    have hsub1 : i - (r - i) = 2 * i - r := by omega
    rw [hir, hsub1] at hadd
    exact hadd
  · rw [ite_eq_right hr]
    exact occupantProb_catalan_firstRow_eq_zero hi hin hr

/-! ### 2. Limiting First-Row Occupancy Distribution as $n \to \infty$ -/

/-- Limiting occupancy probability $\lim_{n \to \infty} \Pr(T_{1,i} = r)$ at cell `[1, i]` on
shape `(n, n)`: supported on `1 ≤ i` and `r ∈ [i, 2i - 1]`, where it equals
$\frac{(r - 1)!(2i - r)(2i - r + 1)}{i!(r - i)! 2^r}$. -/
noncomputable def catalanLimitProb (i r : ℕ) : ℝ :=
  if 1 ≤ i ∧ r ∈ Finset.Icc i (2 * i - 1) then
    ((r - 1)! : ℝ) * ((2 * i - r : ℕ) : ℝ) * ((2 * i - r + 1 : ℕ) : ℝ) /
      ((i ! : ℝ) * ((r - i)! : ℝ) * (2 : ℝ) ^ r)
  else 0

/-- Definitional unfolding of `catalanLimitProb`. -/
theorem catalanLimitProb_def (i r : ℕ) :
    catalanLimitProb i r =
      if 1 ≤ i ∧ r ∈ Finset.Icc i (2 * i - 1) then
        ((r - 1)! : ℝ) * ((2 * i - r : ℕ) : ℝ) * ((2 * i - r + 1 : ℕ) : ℝ) /
          ((i ! : ℝ) * ((r - i)! : ℝ) * (2 : ℝ) ^ r)
      else 0 := by
  rfl

/-- Explicit formula for `catalanLimitProb i r` on its support `r ∈ Finset.Icc i (2 * i - 1)`. -/
theorem catalanLimitProb_of_mem {i r : ℕ} (hi : 1 ≤ i) (hr : r ∈ Finset.Icc i (2 * i - 1)) :
    catalanLimitProb i r =
      ((r - 1)! : ℝ) * ((2 * i - r : ℕ) : ℝ) * ((2 * i - r + 1 : ℕ) : ℝ) /
        ((i ! : ℝ) * ((r - i)! : ℝ) * (2 : ℝ) ^ r) := by
  rw [catalanLimitProb_def, ite_eq_left ⟨hi, hr⟩]

/-- `catalanLimitProb i r` vanishes outside `Finset.Icc i (2 * i - 1)`. -/
@[simp]
theorem catalanLimitProb_of_not_mem {i r : ℕ} (hr : r ∉ Finset.Icc i (2 * i - 1)) :
    catalanLimitProb i r = 0 := by
  rw [catalanLimitProb_def, ite_eq_right (fun h ↦ hr h.2)]

/-- Shifted parameterization `r = i + m` (`m < i`) for `catalanLimitProb`. -/
theorem catalanLimitProb_add {i m : ℕ} (hi : 1 ≤ i) (hm : m < i) :
    catalanLimitProb i (i + m) =
      ((i + m - 1)! : ℝ) * ((i - m : ℕ) : ℝ) * ((i - m + 1 : ℕ) : ℝ) /
        ((i ! : ℝ) * (m ! : ℝ) * (2 : ℝ) ^ (i + m)) := by
  have hr : i + m ∈ Finset.Icc i (2 * i - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [catalanLimitProb_of_mem hi hr]
  have h1 : 2 * i - (i + m) = i - m := by omega
  have h3 : i + m - i = m := by omega
  rw [h1, h3]

/-- Nonnegativity of `catalanLimitProb`. -/
theorem catalanLimitProb_nonneg (i r : ℕ) : 0 ≤ catalanLimitProb i r := by
  rw [catalanLimitProb_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Strict positivity of `catalanLimitProb i r` on its support `r ∈ Finset.Icc i (2 * i - 1)`. -/
theorem catalanLimitProb_pos {i r : ℕ} (hi : 1 ≤ i) (hr : r ∈ Finset.Icc i (2 * i - 1)) :
    0 < catalanLimitProb i r := by
  rw [catalanLimitProb_of_mem hi hr]
  obtain ⟨hri, hr2i⟩ := Finset.mem_Icc.mp hr
  have h1 : 0 < ((r - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : 0 < ((2 * i - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3 : 0 < ((2 * i - r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4 : 0 < (i ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h5 : 0 < ((r - i)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ x ∈ s, Filter.Tendsto (f x) Filter.atTop (nhds (g x))) :
    Filter.Tendsto (fun n ↦ ∑ x ∈ s, f x n) Filter.atTop (nhds (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private theorem tendsto_finset_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ x ∈ s, Filter.Tendsto (f x) Filter.atTop (nhds (g x))) :
    Filter.Tendsto (fun n ↦ ∏ x ∈ s, f x n) Filter.atTop (nhds (∏ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private theorem tendsto_nat_linear_ratio (c a d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n + c - a : ℕ) : ℝ) / ((2 * n - d : ℕ) : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hnum : Filter.Tendsto (fun n : ℕ ↦ 1 + ((c : ℝ) - (a : ℝ)) * ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (1 + ((c : ℝ) - (a : ℝ)) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hden : Filter.Tendsto (fun n : ℕ ↦ 2 - (d : ℝ) * ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (2 - (d : ℝ) * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  simp only [mul_zero, add_zero, sub_zero] at hnum hden
  have hquot : Filter.Tendsto
      (fun n : ℕ ↦ (1 + ((c : ℝ) - (a : ℝ)) * ((1 : ℝ) / (n : ℝ))) /
        (2 - (d : ℝ) * ((1 : ℝ) / (n : ℝ))))
      Filter.atTop (nhds (1 / 2)) := hnum.div hden (by norm_num)
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max a d + 1)] with n hn
  have ha : a ≤ n + c := by omega
  have hd : d ≤ 2 * n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden1 : 2 * (n : ℝ) - (d : ℝ) ≠ 0 := by
    have hd_le : (d : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (show d < 2 * n by omega)
    linarith
  have hden2 : 2 - (d : ℝ) * ((1 : ℝ) / (n : ℝ)) ≠ 0 := by
    intro h0
    have := congrArg (· * (n : ℝ)) h0
    rw [sub_mul, mul_assoc, one_div_mul_cancel hn_pos.ne', mul_one, zero_mul] at this
    exact hden1 (by linarith)
  rw [Nat.cast_sub ha, Nat.cast_sub hd]
  push_cast
  field_simp [hn_pos.ne', hden1, hden2]
  ring

/-- **Pointwise convergence of first-row occupancy probabilities**: for `1 ≤ i` and any `r : ℕ`,
`occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r` converges to `catalanLimitProb i r` as
`n → ∞`. -/
theorem tendsto_occupantProb_catalan_firstRow {i : ℕ} (hi : 1 ≤ i) (r : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r : ℝ))
      Filter.atTop (nhds (catalanLimitProb i r)) := by
  by_cases hr : r ∈ Finset.Icc i (2 * i - 1)
  · obtain ⟨hri, hr2i⟩ := Finset.mem_Icc.mp hr
    set m := r - i
    have hm : m < i := by omega
    have hrm : i + m = r := by omega
    rw [← hrm, catalanLimitProb_add hi hm]
    let C : ℝ := (((i + m - 1)! : ℝ) * ((i - m : ℕ) : ℝ) * ((i - m + 1 : ℕ) : ℝ)) /
      ((i ! : ℝ) * (m ! : ℝ))
    have hprod1 : Filter.Tendsto
        (fun n : ℕ ↦ ∏ a ∈ Finset.range i, ((n + 0 - a : ℕ) : ℝ) / ((2 * n - a : ℕ) : ℝ))
        Filter.atTop (nhds (∏ _a ∈ Finset.range i, (1 / 2 : ℝ))) :=
      tendsto_finset_prod_real _ fun a _ ↦ tendsto_nat_linear_ratio 0 a a
    have hprod2 : Filter.Tendsto
        (fun n : ℕ ↦
          ∏ b ∈ Finset.range m, ((n + 1 - b : ℕ) : ℝ) / ((2 * n - (i + b) : ℕ) : ℝ))
        Filter.atTop (nhds (∏ _b ∈ Finset.range m, (1 / 2 : ℝ))) :=
      tendsto_finset_prod_real _ fun b _ ↦ tendsto_nat_linear_ratio 1 b (i + b)
    have hlim := tendsto_const_nhds (x := C).mul (hprod1.mul hprod2)
    have hval : C * ((∏ _a ∈ Finset.range i, (1 / 2 : ℝ)) *
        (∏ _b ∈ Finset.range m, (1 / 2 : ℝ))) =
        ((i + m - 1)! : ℝ) * ((i - m : ℕ) : ℝ) * ((i - m + 1 : ℕ) : ℝ) /
          ((i ! : ℝ) * (m ! : ℝ) * (2 : ℝ) ^ (i + m)) := by
      simp only [C, Finset.prod_const, Finset.card_range]
      rw [← pow_add, one_div, inv_pow, ← div_eq_mul_inv, div_div]
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (i + m)] with n hn
    rw [occupantProb_catalan_firstRow_add hi (by omega) hm]
    dsimp only [C]
    push_cast
    simp only [Nat.descFactorial_eq_prod_range, Finset.prod_range_add, Nat.cast_mul,
      Nat.cast_prod, Finset.prod_div_distrib, add_zero]
    ring
  · rw [catalanLimitProb_of_not_mem hr]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop i] with n hn
    rw [occupantProb_catalan_firstRow_eq_zero hi hn hr, Rat.cast_zero]

/-- **Normalization of the limiting distribution**: for `1 ≤ i`, the limiting occupancy
probabilities `catalanLimitProb i r` sum to `1` over `r ∈ Finset.Icc i (2 * i - 1)`. -/
theorem sum_catalanLimitProb {i : ℕ} (hi : 1 ≤ i) :
    ∑ r ∈ Finset.Icc i (2 * i - 1), catalanLimitProb i r = 1 := by
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ∑ r ∈ Finset.Icc i (2 * i - 1),
        (occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r : ℝ))
      Filter.atTop (nhds (∑ r ∈ Finset.Icc i (2 * i - 1), catalanLimitProb i r)) :=
    tendsto_finset_sum_real _ fun r _ ↦ tendsto_occupantProb_catalan_firstRow hi r
  have hev : (fun n : ℕ ↦ ∑ r ∈ Finset.Icc i (2 * i - 1),
        (occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r : ℝ)) =ᶠ[Filter.atTop]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop i] with n hn
    have hc : (0, i - 1) ∈ YoungDiagram.rectangle 2 n :=
      YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
    have htot := sum_occupantProb hc
    have hsub : Finset.Icc i (2 * i - 1) ⊆
        Finset.Icc 1 (YoungDiagram.rectangle 2 n).card := by
      intro r hr
      rw [YoungDiagram.card_rectangle]
      rw [Finset.mem_Icc] at hr ⊢
      omega
    have hsum_q : ∑ r ∈ Finset.Icc i (2 * i - 1),
        occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) r = 1 := by
      rw [← htot]
      exact Finset.sum_subset hsub fun r _ hnot ↦ occupantProb_catalan_firstRow_eq_zero hi hn hnot
    exact_mod_cast hsum_q
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)

/-- Reindexed normalization `∑ m ∈ Finset.range i, catalanLimitProb i (i + m) = 1` for `1 ≤ i`. -/
theorem sum_range_catalanLimitProb_add {i : ℕ} (hi : 1 ≤ i) :
    ∑ m ∈ Finset.range i, catalanLimitProb i (i + m) = 1 := by
  rw [← sum_catalanLimitProb hi]
  refine Finset.sum_bij (fun m _ ↦ i + m) (fun m hm ↦ ?_) (fun a _ b _ h ↦ by omega)
    (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
  · have := Finset.mem_range.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
    exact ⟨r - i, Finset.mem_range.mpr (by omega), by omega⟩

/-! ### 3. Symbolic Sorting Probabilities, Propositions 1 & 2, and the $O(1/n)$ Bound -/

private theorem occupant_secondRow_lt_firstRow_iff {n i m₂ : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (hm₂ : 1 ≤ m₂) (hm₂n : m₂ ≤ n)
    (T : StandardYoungTableau (YoungDiagram.rectangle 2 n)) :
    occupant T (1, m₂ - 1) (YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.one_lt_two, by omega⟩) <
      occupant T (0, i - 1) (YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩) ↔
      i + m₂ ≤
        occupant T (0, i - 1) (YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩) := by
  let hc₁ : (0, i - 1) ∈ YoungDiagram.rectangle 2 n :=
    YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
  let hc₂ : (1, m₂ - 1) ∈ YoungDiagram.rectangle 2 n :=
    YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.one_lt_two, by omega⟩
  set r := occupant T (0, i - 1) hc₁
  have hr_def : r = (T ⟨(0, i - 1), hc₁⟩).val + 1 := rfl
  have hr_le : r ≤ (YoungDiagram.rectangle 2 n).card := (one_le_occupant_and_le_card T hc₁).2
  let k : Fin ((YoungDiagram.rectangle 2 n).card + 1) := ⟨r, Nat.lt_succ_of_le hr_le⟩
  let ν := T.subdiagramAt k
  have hν_card : ν.card = r := T.card_subdiagramAt k
  have hν_col : ν.colLen 0 ≤ 2 := by
    refine (YoungDiagram.colLen_le_of_le (T.subdiagramAt_le k) 0).trans ?_
    rw [YoungDiagram.colLen_rectangle_eq_ite]
    split_ifs <;> omega
  have hν_r0 : ν.rowLen 0 = i := by
    have hle : i ≤ ν.rowLen 0 := YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ by
      have hjμ : (0, j) ∈ YoungDiagram.rectangle 2 n :=
        YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
      rw [T.mem_subdiagramAt]
      refine ⟨hjμ, ?_⟩
      change (T ⟨(0, j), hjμ⟩).val < r
      rcases eq_or_lt_of_le (by omega : j ≤ i - 1) with heq | hjlt
      · subst heq; omega
      · have hlt := occupant_lt_of_lt T hjμ hc₁ (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, hjlt⟩))
        rw [occupant_def] at hlt
        omega
    have hnot : (0, i) ∉ ν := by
      rw [T.mem_subdiagramAt]
      rintro ⟨hiμ, hlt⟩
      have hgt := occupant_lt_of_lt T hc₁ hiμ (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, by omega⟩))
      change (T ⟨(0, i), hiμ⟩).val < r at hlt
      rw [occupant_def, occupant_def] at hgt
      omega
    rw [YoungDiagram.mem_iff_lt_rowLen] at hnot
    omega
  have hν_r1 : ν.rowLen 1 = r - i := by
    have hsum : ν.card = ν.rowLen 0 + ν.rowLen 1 := by
      simpa [Finset.sum_range_succ] using ν.card_eq_sum_range_rowLen hν_col
    omega
  have hne : occupant T (1, m₂ - 1) hc₂ ≠ r :=
    occupant_ne_of_ne T hc₂ hc₁ (by simp)
  have hmem_c₂ : (1, m₂ - 1) ∈ ν ↔ occupant T (1, m₂ - 1) hc₂ < r := by
    rw [T.mem_subdiagramAt]
    refine ⟨fun ⟨hd, hlt⟩ ↦ ?_, fun hlt ↦ ⟨hc₂, ?_⟩⟩
    · change (T ⟨(1, m₂ - 1), hd⟩).val < r at hlt
      have heq : (T ⟨(1, m₂ - 1), hd⟩).val + 1 = occupant T (1, m₂ - 1) hc₂ := rfl
      omega
    · change (T ⟨(1, m₂ - 1), hc₂⟩).val < r
      rw [occupant_def] at hlt
      omega
  rw [← hmem_c₂, YoungDiagram.mem_iff_lt_rowLen, hν_r1]
  omega

/-- On `YoungDiagram.rectangle 2 n`, the count of standard Young tableaux with
`T_{1, i} > T_{2, m₂}` (`1 ≤ m₂ < i ≤ n`) equals
`∑ m ∈ Finset.Ico m₂ i, occupantCount (YoungDiagram.rectangle 2 n) (0, i - 1) (i + m)`. -/
theorem sortingGtCount_catalan_firstRow {n i m₂ : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (hm₂ : 1 ≤ m₂) (hm₂i : m₂ < i) :
    sortingGtCount (YoungDiagram.rectangle 2 n) (0, i - 1) (1, m₂ - 1) =
      ∑ m ∈ Finset.Ico m₂ i,
        occupantCount (YoungDiagram.rectangle 2 n) (0, i - 1) (i + m) := by
  classical
  let μ := YoungDiagram.rectangle 2 n
  have hc₁ : (0, i - 1) ∈ μ := YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
  have hc₂ : (1, m₂ - 1) ∈ μ := YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.one_lt_two, by omega⟩
  rw [sortingGtCount_of_mem hc₁ hc₂]
  have hdisj : Set.PairwiseDisjoint (Finset.Ico m₂ i : Set ℕ) fun m ↦
      Finset.univ.filter fun T : StandardYoungTableau μ ↦ occupant T (0, i - 1) hc₁ = i + m := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro T hTa hTb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hTa hTb
    omega
  rw [Finset.sum_congr rfl fun m _ ↦ occupantCount_of_mem hc₁ (i + m), ← Finset.card_biUnion hdisj]
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ico]
  rw [occupant_secondRow_lt_firstRow_iff hi hin hm₂ (by omega) T]
  refine ⟨fun hge ↦ ?_, fun ⟨m, ⟨_, _⟩, heq⟩ ↦ by omega⟩
  have hbnd := occupant_mem_Icc_firstRow_rectangle (k := 2) (n := n) (j := i - 1)
    (by decide) (by omega) T
  rw [Finset.mem_Icc] at hbnd
  exact ⟨occupant T (0, i - 1) hc₁ - i, ⟨by omega, by omega⟩, by omega⟩

/-- On `YoungDiagram.rectangle 2 n` (`1 ≤ m₂ < i ≤ n`), the sorting probability of `(0, i - 1)` vs
`(1, m₂ - 1)` equals `2 * ∑_{m = m₂}^{i - 1} Pr(T_{1, i} = i + m) - 1`. -/
theorem sortingProb_catalan_firstRow {n i m₂ : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (hm₂ : 1 ≤ m₂) (hm₂i : m₂ < i) :
    sortingProb (YoungDiagram.rectangle 2 n) (0, i - 1) (1, m₂ - 1) =
      2 * (∑ m ∈ Finset.Ico m₂ i,
        occupantProb (YoungDiagram.rectangle 2 n) (0, i - 1) (i + m)) - 1 := by
  have hc₁ : (0, i - 1) ∈ YoungDiagram.rectangle 2 n :=
    YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
  have hc₂ : (1, m₂ - 1) ∈ YoungDiagram.rectangle 2 n :=
    YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.one_lt_two, by omega⟩
  rw [sortingProb_eq_two_mul_sub_one hc₁ hc₂ (by simp),
    sortingGtCount_catalan_firstRow hi hin hm₂ hm₂i, Nat.cast_sum, Finset.sum_div]
  rfl

/-- For `n ≥ 3`, the sorting probability of cell `[1, 3]` (`(0, 2)`) and cell `[2, 1]` (`(1, 0)`)
in a uniformly random standard Young tableau of shape `(n, n)` is `3 / (2 * n - 1)`. -/
theorem sortingProb_catalan_cell13_cell21 {n : ℕ} (hn : 3 ≤ n) :
    sortingProb (YoungDiagram.rectangle 2 n) (0, 2) (1, 0) = 3 / (2 * (n : ℚ) - 1) := by
  have hsp := sortingProb_catalan_firstRow (n := n) (i := 3) (m₂ := 1)
    (by decide) hn (by decide) (by decide)
  change sortingProb (YoungDiagram.rectangle 2 n) (0, 2) (1, 0) = _ at hsp
  rw [hsp, show Finset.Ico 1 3 = {1, 2} from rfl, Finset.sum_pair (by decide)]
  rw [occupantProb_catalan_firstRow_add (by decide) hn (by decide),
    occupantProb_catalan_firstRow_add (by decide) hn (by decide)]
  have hd4_ne : ((2 * n).descFactorial 4 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hd5_ne : ((2 * n).descFactorial 5 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have h2n1_ne : 2 * (n : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have hd5_eq : ((2 * n).descFactorial (3 + 2) : ℚ) =
      ((2 * n - 4 : ℕ) : ℚ) * ((2 * n).descFactorial 4 : ℚ) := by
    change ((2 * n).descFactorial (4 + 1) : ℚ) = _
    rw [Nat.descFactorial_succ, Nat.cast_mul]
  rw [eq_div_iff h2n1_ne]
  apply mul_right_cancel₀ hd5_ne
  have hlhs : ∀ a b : ℚ,
      ((2 * (a / ((2 * n).descFactorial 4 : ℚ) + b / ((2 * n).descFactorial (3 + 2) : ℚ)) - 1) *
        (2 * (n : ℚ) - 1)) * ((2 * n).descFactorial (3 + 2) : ℚ) =
      (2 * (a * ((2 * n - 4 : ℕ) : ℚ) + b) - ((2 * n).descFactorial (3 + 2) : ℚ)) *
        (2 * (n : ℚ) - 1) := by
    intro a b
    rw [hd5_eq]
    have hmul4 : a / ((2 * n).descFactorial 4 : ℚ) *
        (((2 * n - 4 : ℕ) : ℚ) * ((2 * n).descFactorial 4 : ℚ)) =
        a * ((2 * n - 4 : ℕ) : ℚ) := by
      calc
        a / ((2 * n).descFactorial 4 : ℚ) *
            (((2 * n - 4 : ℕ) : ℚ) * ((2 * n).descFactorial 4 : ℚ))
            = (a / ((2 * n).descFactorial 4 : ℚ) * ((2 * n).descFactorial 4 : ℚ)) *
                ((2 * n - 4 : ℕ) : ℚ) := by ring
        _ = a * ((2 * n - 4 : ℕ) : ℚ) := by rw [div_mul_cancel₀ _ hd4_ne]
    have hmul5 : b / (((2 * n - 4 : ℕ) : ℚ) * ((2 * n).descFactorial 4 : ℚ)) *
        (((2 * n - 4 : ℕ) : ℚ) * ((2 * n).descFactorial 4 : ℚ)) = b := by
      rw [← hd5_eq]
      exact div_mul_cancel₀ b hd5_ne
    calc
      ((2 * (a / ((2 * n).descFactorial 4 : ℚ) +
          b / (((2 * n - 4 : ℕ) : ℚ) * ((2 * n).descFactorial 4 : ℚ))) - 1) *
          (2 * (n : ℚ) - 1)) * (((2 * n - 4 : ℕ) : ℚ) * ((2 * n).descFactorial 4 : ℚ))
          = (2 * (a / ((2 * n).descFactorial 4 : ℚ) *
              (((2 * n - 4 : ℕ) : ℚ) * ((2 * n).descFactorial 4 : ℚ)) +
              b / (((2 * n - 4 : ℕ) : ℚ) * ((2 * n).descFactorial 4 : ℚ)) *
              (((2 * n - 4 : ℕ) : ℚ) * ((2 * n).descFactorial 4 : ℚ))) -
            (((2 * n - 4 : ℕ) : ℚ) * ((2 * n).descFactorial 4 : ℚ))) *
            (2 * (n : ℚ) - 1) := by ring
      _ = (2 * (a * ((2 * n - 4 : ℕ) : ℚ) + b) -
            (((2 * n - 4 : ℕ) : ℚ) * ((2 * n).descFactorial 4 : ℚ))) *
            (2 * (n : ℚ) - 1) := by rw [hmul4, hmul5]
  simp only [mul_div_assoc', show 3 + 1 = 4 from rfl]
  rw [hlhs]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero, Nat.cast_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n + 1),
    Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 2 ≤ 2 * n),
    Nat.cast_sub (by omega : 3 ≤ 2 * n), Nat.cast_sub (by omega : 4 ≤ 2 * n)]
  push_cast
  norm_num [Nat.factorial]
  ring

/-- Asymptotic expansion of the sorting probability of `[1, 3]` and `[2, 1]` on `(n, n)` to order
`O(1 / n^4)`: $\mathrm{SP}((n, n), (0, 2), (1, 0)) = \frac{3}{2n} + \frac{3}{4n^2} +
\frac{3}{8n^3} + O(n^{-4})$. -/
theorem isBigO_sortingProb_catalan_cell13_cell21 :
    (fun n : ℕ ↦ (sortingProb (YoungDiagram.rectangle 2 n) (0, 2) (1, 0) : ℝ) -
        ((3 / 2 : ℝ) * (1 / (n : ℝ)) + (3 / 4 : ℝ) * (1 / (n : ℝ) ^ 2) +
          (3 / 8 : ℝ) * (1 / (n : ℝ) ^ 3)))
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (3 / 8 : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  rw [sortingProb_catalan_cell13_cell21 hn]
  push_cast
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hid : (3 : ℝ) / (2 * (n : ℝ) - 1) -
      ((3 / 2 : ℝ) * (1 / (n : ℝ)) + (3 / 4 : ℝ) * (1 / (n : ℝ) ^ 2) +
        (3 / 8 : ℝ) * (1 / (n : ℝ) ^ 3)) =
      3 / (8 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 1)) := by
    field_simp
    ring
  rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
    abs_of_pos (by positivity)]
  have hden : 8 * (n : ℝ) ^ 4 ≤ 8 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 1) := by
    nlinarith [pow_pos hn_pos 3]
  calc
    3 / (8 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 1))
        ≤ 3 / (8 * (n : ℝ) ^ 4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = (3 / 8 : ℝ) * (1 / (n : ℝ) ^ 4) := by ring

/-- **One-line $O(1/n)$ bound on the minimal sorting probability of the Catalan poset**:
$\delta((n, n)) = O(1 / n)$ as $n \to \infty$. -/
theorem isBigO_minAbsSortingProb_catalan :
    (fun n : ℕ ↦ (minAbsSortingProb (YoungDiagram.rectangle 2 n) : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hc₁ : (0, 2) ∈ YoungDiagram.rectangle 2 n :=
    YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
  have hc₂ : (1, 0) ∈ YoungDiagram.rectangle 2 n :=
    YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.one_lt_two, by omega⟩
  have hcard : 2 ≤ (YoungDiagram.rectangle 2 n).card := by
    rw [YoungDiagram.card_rectangle]; omega
  obtain ⟨d₁, _, d₂, _, _, hmin_eq⟩ := exists_eq_minAbsSortingProb hcard
  have hnonneg : (0 : ℚ) ≤ minAbsSortingProb (YoungDiagram.rectangle 2 n) :=
    hmin_eq ▸ abs_nonneg _
  have hle_q : minAbsSortingProb (YoungDiagram.rectangle 2 n) ≤ 3 / (2 * (n : ℚ) - 1) := by
    have h1 := minAbsSortingProb_le hc₁ hc₂ (by decide)
    rw [sortingProb_catalan_cell13_cell21 hn] at h1
    have hpos : (0 : ℚ) ≤ 3 / (2 * (n : ℚ) - 1) := by
      have : (3 : ℚ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (by norm_num) (by linarith)
    rwa [abs_of_nonneg hpos] at h1
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnonneg_r : (0 : ℝ) ≤ (minAbsSortingProb (YoungDiagram.rectangle 2 n) : ℝ) := by
    exact_mod_cast hnonneg
  have hle_r : (minAbsSortingProb (YoungDiagram.rectangle 2 n) : ℝ) ≤
      3 / (2 * (n : ℝ) - 1) := by
    exact_mod_cast hle_q
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg_r, abs_of_pos (by positivity)]
  calc
    (minAbsSortingProb (YoungDiagram.rectangle 2 n) : ℝ)
        ≤ 3 / (2 * (n : ℝ) - 1) := hle_r
    _ ≤ 3 / (n : ℝ) := div_le_div_of_nonneg_left (by norm_num) hn_pos (by linarith)
    _ = 3 * (1 / (n : ℝ)) := by ring

/-- For `n ≥ 5`, the sorting probability of cell `[1, 5]` (`(0, 4)`) and cell `[2, 2]` (`(1, 1)`)
in a uniformly random standard Young tableau of shape `(n, n)` is
$\frac{45 n^2 - 135 n + 30}{2(2n - 5)(2n - 1)(2n - 3)}$. -/
theorem sortingProb_catalan_cell15_cell22 {n : ℕ} (hn : 5 ≤ n) :
    sortingProb (YoungDiagram.rectangle 2 n) (0, 4) (1, 1) =
      (45 * (n : ℚ) ^ 2 - 135 * (n : ℚ) + 30) /
        (2 * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3)) := by
  have hsp := sortingProb_catalan_firstRow (n := n) (i := 5) (m₂ := 2)
    (by decide) hn (by decide) (by decide)
  change sortingProb (YoungDiagram.rectangle 2 n) (0, 4) (1, 1) = _ at hsp
  have hico : Finset.Ico 2 5 = {2, 3, 4} := rfl
  rw [hsp, hico]
  simp only [Finset.sum_insert (show (2 : ℕ) ∉ ({3, 4} : Finset ℕ) by decide),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
  rw [occupantProb_catalan_firstRow_add (by decide) hn (by decide),
    occupantProb_catalan_firstRow_add (by decide) hn (by decide),
    occupantProb_catalan_firstRow_add (by decide) hn (by decide)]
  simp only [show 5 + 2 = 7 from rfl, show 5 + 3 = 8 from rfl, show 5 + 4 = 9 from rfl,
    mul_div_assoc']
  have hd7_ne : ((2 * n).descFactorial 7 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hd8_ne : ((2 * n).descFactorial 8 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hd9_ne : ((2 * n).descFactorial 9 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hn_ge : (5 : ℚ) ≤ n := by exact_mod_cast hn
  have hden_ne : 2 * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) ≠ 0 := by
    have : (0 : ℚ) < (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have hd8_eq : ((2 * n).descFactorial 8 : ℚ) =
      ((2 * n - 7 : ℕ) : ℚ) * ((2 * n).descFactorial 7 : ℚ) := by
    change ((2 * n).descFactorial (7 + 1) : ℚ) = _
    rw [Nat.descFactorial_succ, Nat.cast_mul]
  have hd9_eq : ((2 * n).descFactorial 9 : ℚ) =
      ((2 * n - 8 : ℕ) : ℚ) * ((2 * n).descFactorial 8 : ℚ) := by
    change ((2 * n).descFactorial (8 + 1) : ℚ) = _
    rw [Nat.descFactorial_succ, Nat.cast_mul]
  rw [eq_div_iff hden_ne]
  apply mul_right_cancel₀ hd9_ne
  have hlhs : ∀ a b c : ℚ,
      ((2 * (a / ((2 * n).descFactorial 7 : ℚ) +
          (b / ((2 * n).descFactorial 8 : ℚ) + c / ((2 * n).descFactorial 9 : ℚ))) - 1) *
        (2 * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3))) *
        ((2 * n).descFactorial 9 : ℚ) =
      (2 * (a * ((2 * n - 8 : ℕ) : ℚ) * ((2 * n - 7 : ℕ) : ℚ) +
          b * ((2 * n - 8 : ℕ) : ℚ) + c) - ((2 * n).descFactorial 9 : ℚ)) *
        (2 * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3)) := by
    intro a b c
    have hm7 : a / ((2 * n).descFactorial 7 : ℚ) * ((2 * n).descFactorial 9 : ℚ) =
        a * ((2 * n - 8 : ℕ) : ℚ) * ((2 * n - 7 : ℕ) : ℚ) := by
      rw [hd9_eq, hd8_eq]
      calc
        a / ((2 * n).descFactorial 7 : ℚ) *
            (((2 * n - 8 : ℕ) : ℚ) * (((2 * n - 7 : ℕ) : ℚ) * ((2 * n).descFactorial 7 : ℚ)))
            = (a / ((2 * n).descFactorial 7 : ℚ) * ((2 * n).descFactorial 7 : ℚ)) *
                ((2 * n - 8 : ℕ) : ℚ) * ((2 * n - 7 : ℕ) : ℚ) := by ring
        _ = a * ((2 * n - 8 : ℕ) : ℚ) * ((2 * n - 7 : ℕ) : ℚ) := by
              rw [div_mul_cancel₀ _ hd7_ne]
    have hm8 : b / ((2 * n).descFactorial 8 : ℚ) * ((2 * n).descFactorial 9 : ℚ) =
        b * ((2 * n - 8 : ℕ) : ℚ) := by
      rw [hd9_eq]
      calc
        b / ((2 * n).descFactorial 8 : ℚ) *
            (((2 * n - 8 : ℕ) : ℚ) * ((2 * n).descFactorial 8 : ℚ))
            = (b / ((2 * n).descFactorial 8 : ℚ) * ((2 * n).descFactorial 8 : ℚ)) *
                ((2 * n - 8 : ℕ) : ℚ) := by ring
        _ = b * ((2 * n - 8 : ℕ) : ℚ) := by rw [div_mul_cancel₀ _ hd8_ne]
    have hm9 : c / ((2 * n).descFactorial 9 : ℚ) * ((2 * n).descFactorial 9 : ℚ) = c :=
      div_mul_cancel₀ c hd9_ne
    calc
      ((2 * (a / ((2 * n).descFactorial 7 : ℚ) +
          (b / ((2 * n).descFactorial 8 : ℚ) + c / ((2 * n).descFactorial 9 : ℚ))) - 1) *
          (2 * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3))) *
          ((2 * n).descFactorial 9 : ℚ)
          = (2 * (a / ((2 * n).descFactorial 7 : ℚ) * ((2 * n).descFactorial 9 : ℚ) +
              b / ((2 * n).descFactorial 8 : ℚ) * ((2 * n).descFactorial 9 : ℚ) +
              c / ((2 * n).descFactorial 9 : ℚ) * ((2 * n).descFactorial 9 : ℚ)) -
              ((2 * n).descFactorial 9 : ℚ)) *
            (2 * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3)) := by ring
      _ = (2 * (a * ((2 * n - 8 : ℕ) : ℚ) * ((2 * n - 7 : ℕ) : ℚ) +
            b * ((2 * n - 8 : ℕ) : ℚ) + c) - ((2 * n).descFactorial 9 : ℚ)) *
          (2 * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3)) := by
            rw [hm7, hm8, hm9]
  rw [hlhs]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero, Nat.cast_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n + 1), Nat.cast_sub (by omega : 2 ≤ n + 1),
    Nat.cast_sub (by omega : 3 ≤ n + 1),
    Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 2 ≤ 2 * n),
    Nat.cast_sub (by omega : 3 ≤ 2 * n), Nat.cast_sub (by omega : 4 ≤ 2 * n),
    Nat.cast_sub (by omega : 5 ≤ 2 * n), Nat.cast_sub (by omega : 6 ≤ 2 * n),
    Nat.cast_sub (by omega : 7 ≤ 2 * n), Nat.cast_sub (by omega : 8 ≤ 2 * n)]
  push_cast
  norm_num [Nat.factorial]
  ring

/-- Asymptotic expansion of the sorting probability of `[1, 5]` and `[2, 2]` on `(n, n)` to order
`O(1 / n^4)`: $\mathrm{SP}((n, n), (0, 4), (1, 1)) = \frac{45}{16n} + \frac{135}{32n^2} +
\frac{75}{16n^3} + O(n^{-4})$. -/
theorem isBigO_sortingProb_catalan_cell15_cell22 :
    (fun n : ℕ ↦ (sortingProb (YoungDiagram.rectangle 2 n) (0, 4) (1, 1) : ℝ) -
        ((45 / 16 : ℝ) * (1 / (n : ℝ)) + (135 / 32 : ℝ) * (1 / (n : ℝ) ^ 2) +
          (75 / 16 : ℝ) * (1 / (n : ℝ) ^ 3)))
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) := by
  refine Asymptotics.IsBigO.of_bound 240 ?_
  filter_upwards [Filter.eventually_ge_atTop 5] with n hn
  rw [sortingProb_catalan_cell15_cell22 hn]
  push_cast
  have hn_ge : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hd5_pos : (0 : ℝ) < 2 * (n : ℝ) - 5 := by linarith
  have hd3_pos : (0 : ℝ) < 2 * (n : ℝ) - 3 := by linarith
  have hd1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hd5 : (n : ℝ) ≤ 2 * (n : ℝ) - 5 := by linarith
  have hd3 : (n : ℝ) ≤ 2 * (n : ℝ) - 3 := by linarith
  have hd1 : (n : ℝ) ≤ 2 * (n : ℝ) - 1 := by linarith
  let P : ℝ := (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)
  have hP_pos : 0 < P := by positivity
  have hden_pos : 0 < 32 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 5) *
      (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by positivity
  have hid : (45 * (n : ℝ) ^ 2 - 135 * (n : ℝ) + 30) /
        (2 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) -
      ((45 / 16 : ℝ) * (1 / (n : ℝ)) + (135 / 32 : ℝ) * (1 / (n : ℝ) ^ 2) +
        (75 / 16 : ℝ) * (1 / (n : ℝ) ^ 3)) =
      (540 * (n : ℝ) ^ 2 - 4875 * (n : ℝ) + 2250) /
        (32 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) := by
    have hmul : ((45 * (n : ℝ) ^ 2 - 135 * (n : ℝ) + 30) /
          (2 * P) -
        ((45 / 16 : ℝ) * (1 / (n : ℝ)) + (135 / 32 : ℝ) * (1 / (n : ℝ) ^ 2) +
          (75 / 16 : ℝ) * (1 / (n : ℝ) ^ 3))) * (32 * (n : ℝ) ^ 3 * P) =
        540 * (n : ℝ) ^ 2 - 4875 * (n : ℝ) + 2250 := by
      have hn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_pos.ne'
      have hn3 : (n : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hn_pos.ne'
      calc
        ((45 * (n : ℝ) ^ 2 - 135 * (n : ℝ) + 30) / (2 * P) -
            ((45 / 16 : ℝ) * (1 / (n : ℝ)) + (135 / 32 : ℝ) * (1 / (n : ℝ) ^ 2) +
              (75 / 16 : ℝ) * (1 / (n : ℝ) ^ 3))) * (32 * (n : ℝ) ^ 3 * P)
            = 16 * (n : ℝ) ^ 3 * ((45 * (n : ℝ) ^ 2 - 135 * (n : ℝ) + 30) / (2 * P) * (2 * P)) -
                (90 * (n : ℝ) ^ 2 * ((1 / (n : ℝ)) * (n : ℝ)) +
                  135 * (n : ℝ) * ((1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2) +
                  150 * ((1 / (n : ℝ) ^ 3) * (n : ℝ) ^ 3)) * P := by ring
        _ = 16 * (n : ℝ) ^ 3 * (45 * (n : ℝ) ^ 2 - 135 * (n : ℝ) + 30) -
              (90 * (n : ℝ) ^ 2 * 1 + 135 * (n : ℝ) * 1 + 150 * 1) * P := by
            rw [div_mul_cancel₀ _ (by positivity), one_div_mul_cancel hn_pos.ne',
              one_div_mul_cancel hn2, one_div_mul_cancel hn3]
        _ = 540 * (n : ℝ) ^ 2 - 4875 * (n : ℝ) + 2250 := by
            dsimp only [P]; ring
    have hP_assoc1 : 2 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) = 2 * P := by
      dsimp only [P]; ring
    have hP_assoc2 : 32 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 1) *
        (2 * (n : ℝ) - 3) = 32 * (n : ℝ) ^ 3 * P := by
      dsimp only [P]; ring
    rw [hP_assoc1, hP_assoc2, eq_div_iff (by positivity)]
    exact hmul
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) ^ 4 := by positivity
  rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, abs_of_pos hinv_pos]
  have hnum_le : |540 * (n : ℝ) ^ 2 - 4875 * (n : ℝ) + 2250| ≤ 7665 * (n : ℝ) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hden_ge : 32 * (n : ℝ) ^ 6 ≤ 32 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 5) *
      (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by
    have hp12 : (n : ℝ) * (n : ℝ) ≤ (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 1) :=
      mul_le_mul hd5 hd1 hn_pos.le hd5_pos.le
    have hp : (n : ℝ) ^ 3 ≤ (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by
      calc
        (n : ℝ) ^ 3 = ((n : ℝ) * (n : ℝ)) * (n : ℝ) := by ring
        _ ≤ ((2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 1)) * (2 * (n : ℝ) - 3) :=
            mul_le_mul hp12 hd3 hn_pos.le (by positivity)
    calc
      32 * (n : ℝ) ^ 6 = 32 * (n : ℝ) ^ 3 * (n : ℝ) ^ 3 := by ring
      _ ≤ 32 * (n : ℝ) ^ 3 *
          ((2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 32 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 5) *
          (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by ring
  calc
    |540 * (n : ℝ) ^ 2 - 4875 * (n : ℝ) + 2250| /
        (32 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3))
        ≤ (7665 * (n : ℝ) ^ 2) / (32 * (n : ℝ) ^ 6) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = (7665 / 32 : ℝ) * (1 / (n : ℝ) ^ 4) := by field_simp
    _ ≤ 240 * (1 / (n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ### 4. Limiting Sorting Probabilities and `FindZero` Characterization ($K = 100$) -/

/-- For `1 ≤ m₂ < j`, the sorting probability of first-row cell `(0, j - 1)` vs second-row cell
`(1, m₂ - 1)` on `(n, n)` converges as `n → ∞` to
`1 - 2 * ∑ m ∈ Finset.range m₂, catalanLimitProb j (j + m)`. -/
theorem tendsto_sortingProb_catalan_firstRow {j m₂ : ℕ} (hm₂ : 1 ≤ m₂) (hm₂j : m₂ < j) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (sortingProb (YoungDiagram.rectangle 2 n) (0, j - 1) (1, m₂ - 1) : ℝ))
      Filter.atTop
      (nhds (1 - 2 * ∑ m ∈ Finset.range m₂, catalanLimitProb j (j + m))) := by
  have hj : 1 ≤ j := by omega
  have htend_ico : Filter.Tendsto
      (fun n : ℕ ↦ 2 * (∑ m ∈ Finset.Ico m₂ j,
        (occupantProb (YoungDiagram.rectangle 2 n) (0, j - 1) (j + m) : ℝ)) - 1)
      Filter.atTop
      (nhds (2 * (∑ m ∈ Finset.Ico m₂ j, catalanLimitProb j (j + m)) - 1)) :=
    ((tendsto_const_nhds.mul (tendsto_finset_sum_real _ fun m _ ↦
      tendsto_occupantProb_catalan_firstRow hj (j + m))).sub tendsto_const_nhds)
  have hsum_split : (∑ m ∈ Finset.range m₂, catalanLimitProb j (j + m)) +
      (∑ m ∈ Finset.Ico m₂ j, catalanLimitProb j (j + m)) = 1 := by
    rw [Finset.sum_range_add_sum_Ico _ hm₂j.le]
    exact sum_range_catalanLimitProb_add hj
  have hlim_eq : 2 * (∑ m ∈ Finset.Ico m₂ j, catalanLimitProb j (j + m)) - 1 =
      1 - 2 * ∑ m ∈ Finset.range m₂, catalanLimitProb j (j + m) := by linarith
  rw [hlim_eq] at htend_ico
  refine htend_ico.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop j] with n hn
  rw [sortingProb_catalan_firstRow hj hn hm₂ hm₂j]
  push_cast
  rfl

private noncomputable def catalanPrefSum (j m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, catalanLimitProb j (j + k)

private theorem catalanPrefSum_strictMono {j a b : ℕ} (hab : a < b) (hb : b ≤ j) :
    catalanPrefSum j a < catalanPrefSum j b := by
  have hj : 1 ≤ j := by omega
  rw [catalanPrefSum, catalanPrefSum, ← Finset.sum_range_add_sum_Ico _ hab.le]
  suffices hpos : 0 < ∑ k ∈ Finset.Ico a b, catalanLimitProb j (j + k) by linarith
  have ha_mem : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hab⟩
  have ha_pos : 0 < catalanLimitProb j (j + a) :=
    catalanLimitProb_pos hj (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact lt_of_lt_of_le ha_pos
    (Finset.single_le_sum (fun k _ ↦ catalanLimitProb_nonneg j (j + k)) ha_mem)

private def fastFac (k : ℕ) : ℕ :=
  Nat.rec 1 (fun i acc ↦ Nat.mul (Nat.succ i) acc) k

private def fastDesc (n k : ℕ) : ℕ :=
  Nat.rec 1 (fun i acc ↦ Nat.mul (Nat.sub n i) acc) k

private theorem fastFac_eq (k : ℕ) : fastFac k = k ! := by
  induction k with
  | zero => rfl
  | succ i ih =>
    change (i + 1) * fastFac i = (i + 1)!
    rw [ih, Nat.factorial_succ]

private theorem fastDesc_eq (n k : ℕ) : fastDesc n k = n.descFactorial k := by
  induction k with
  | zero => rfl
  | succ i ih =>
    change (n - i) * fastDesc n i = n.descFactorial (i + 1)
    rw [ih, Nat.descFactorial_succ]

private def prefNum (j m : ℕ) : ℕ :=
  Nat.rec 0
    (fun k acc ↦
      Nat.add (Nat.mul 2 acc)
        (Nat.mul (Nat.mul (Nat.div (fastDesc (Nat.add (Nat.sub j 1) k) k) (fastFac k))
          (Nat.sub j k)) (Nat.succ (Nat.sub j k))))
    m

private theorem descFactorial_div_factorial_mul {j m : ℕ} (hj : 1 ≤ j) :
    ((j - 1 + m).descFactorial m / m !) * (j ! * m !) = j * (j + m - 1)! := by
  have hdesc := Nat.factorial_mul_descFactorial (Nat.le_add_left m (j - 1))
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m (j - 1))
  have hsub : j - 1 + m - m = j - 1 := by omega
  rw [hsub] at hdesc hch
  have heq_desc : (j - 1 + m).descFactorial m = Nat.choose (j - 1 + m) m * m ! := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (j - 1))
    calc
      (j - 1)! * (j - 1 + m).descFactorial m
          = (j - 1 + m)! := hdesc
      _ = Nat.choose (j - 1 + m) m * m ! * (j - 1)! := hch.symm
      _ = (j - 1)! * (Nat.choose (j - 1 + m) m * m !) := by ring
  have hdiv : (j - 1 + m).descFactorial m / m ! = Nat.choose (j - 1 + m) m := by
    rw [heq_desc, Nat.mul_div_cancel _ (Nat.factorial_pos m)]
  have hfj : j ! = j * (j - 1)! := (Nat.mul_factorial_pred (by omega)).symm
  have hadd : j - 1 + m = j + m - 1 := by omega
  calc
    ((j - 1 + m).descFactorial m / m !) * (j ! * m !)
        = j * (Nat.choose (j - 1 + m) m * m ! * (j - 1)!) := by
            rw [hdiv, hfj]; ring
    _ = j * (j + m - 1)! := by rw [hch, hadd]

private theorem catalanPrefSum_eq_prefNum {j m : ℕ} (hj : 1 ≤ j) (hm : m ≤ j) :
    catalanPrefSum j m = (prefNum j m : ℝ) / ((j : ℝ) * (2 : ℝ) ^ (j - 1 + m)) := by
  induction m with
  | zero => simp [catalanPrefSum, prefNum]
  | succ m ih =>
    have hmj : m < j := Nat.lt_of_succ_le hm
    rw [catalanPrefSum, Finset.sum_range_succ, ← catalanPrefSum, ih hmj.le,
      catalanLimitProb_add hj hmj]
    have hmul_r : (((j - 1 + m).descFactorial m / m ! : ℕ) : ℝ) * ((j ! : ℝ) * (m ! : ℝ)) =
        (j : ℝ) * ((j + m - 1)! : ℝ) := by
      exact_mod_cast descFactorial_div_factorial_mul (m := m) hj
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hjm0 : (j ! : ℝ) * (m ! : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hdiv_r : ((j + m - 1)! : ℝ) / ((j ! : ℝ) * (m ! : ℝ)) =
        (((j - 1 + m).descFactorial m / m ! : ℕ) : ℝ) / (j : ℝ) := by
      rw [div_eq_div_iff hjm0 hj0]
      linarith
    have hterm : ((j + m - 1)! : ℝ) * ((j - m : ℕ) : ℝ) * ((j - m + 1 : ℕ) : ℝ) /
        ((j ! : ℝ) * (m ! : ℝ) * (2 : ℝ) ^ (j + m)) =
        ((((j - 1 + m).descFactorial m / m !) * (j - m) * (j - m + 1) : ℕ) : ℝ) /
          ((j : ℝ) * (2 : ℝ) ^ (j + m)) := by
      calc
        ((j + m - 1)! : ℝ) * ((j - m : ℕ) : ℝ) * ((j - m + 1 : ℕ) : ℝ) /
            ((j ! : ℝ) * (m ! : ℝ) * (2 : ℝ) ^ (j + m))
            = (((j + m - 1)! : ℝ) / ((j ! : ℝ) * (m ! : ℝ))) *
                (((j - m : ℕ) : ℝ) * ((j - m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + m)) := by ring
        _ = ((((j - 1 + m).descFactorial m / m ! : ℕ) : ℝ) / (j : ℝ)) *
              (((j - m : ℕ) : ℝ) * ((j - m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + m)) := by rw [hdiv_r]
        _ = ((((j - 1 + m).descFactorial m / m !) * (j - m) * (j - m + 1) : ℕ) : ℝ) /
              ((j : ℝ) * (2 : ℝ) ^ (j + m)) := by
              rw [Nat.cast_mul, Nat.cast_mul]
              ring
    rw [hterm]
    have hstep : prefNum j (m + 1) =
        2 * prefNum j m + ((j - 1 + m).descFactorial m / m !) * (j - m) * (j - m + 1) := by
      change 2 * prefNum j m + (fastDesc (j - 1 + m) m / fastFac m) * (j - m) * (j - m + 1) = _
      rw [fastDesc_eq, fastFac_eq]
    have hexp1 : j - 1 + (m + 1) = (j - 1 + m) + 1 := by omega
    have hexp2 : j + m = (j - 1 + m) + 1 := by omega
    rw [hstep, hexp1, hexp2, pow_succ]
    push_cast
    field_simp [hj0]

private def mStarFn (j : ℕ) : ℕ :=
  if j < 25 then
    [0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 6, 6, 7, 8, 8, 9, 10, 11, 11, 12,
     13, 14, 14, 15, 16].getD j 0
  else if j < 50 then
    [17, 17, 18, 19, 20, 21, 21, 22, 23, 24, 25, 26, 26, 27, 28,
     29, 30, 30, 31, 32, 33, 34, 35, 36, 36].getD (j - 25) 0
  else if j < 75 then
    [37, 38, 39, 40, 41, 41, 42, 43, 44, 45, 46, 47, 47, 48, 49,
     50, 51, 52, 53, 54, 54, 55, 56, 57, 58].getD (j - 50) 0
  else if j < 90 then
    [59, 60, 61, 61, 62, 63, 64, 65, 66, 67, 68, 68, 69, 70, 71].getD (j - 75) 0
  else
    [72, 73, 74, 75, 76, 76, 77, 78, 79, 80, 81].getD (j - 90) 0

private def checkCrossingRow (j : ℕ) : Bool :=
  let ms := mStarFn j
  decide (1 ≤ ms ∧ ms < j) &&
    if j = 3 then
      decide (ms = 1 ∧ prefNum 3 1 = 3 * 2 ^ 2)
    else if j = 5 then
      decide (ms = 2 ∧ prefNum 5 2 = 5 * 2 ^ 5)
    else
      decide (j * 2 ^ (j + ms - 2) < prefNum j ms) &&
        (decide (ms = 1) || decide (prefNum j (ms - 1) < j * 2 ^ (j + ms - 3)))

private def allRange (start count : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec true (fun i acc ↦ p (start + i) && acc) count

private theorem allRange_spec {start count : ℕ} {p : ℕ → Bool}
    (h : allRange start count p = true) {k : ℕ} (hk : k < count) :
    p (start + k) = true := by
  induction count with
  | zero => omega
  | succ c ih =>
    change (p (start + c) && allRange start c p) = true at h
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

private theorem checkCrossingRow_all :
    allRange 2 99 checkCrossingRow = true := by
  decide

private theorem checkCrossingRow_hundred {j : ℕ} (hj2 : 2 ≤ j) (hj100 : j ≤ 100) :
    checkCrossingRow j = true := by
  have heq : 2 + (j - 2) = j := by omega
  rw [← heq]
  exact allRange_spec checkCrossingRow_all (by omega)

private theorem catalanPrefSum_eq_half_iff_hundred {j m₂ : ℕ} (hj2 : 2 ≤ j) (hj100 : j ≤ 100)
    (hm₂1 : 1 ≤ m₂) (hm₂j : m₂ < j) :
    catalanPrefSum j m₂ = 1 / 2 ↔ (j = 3 ∧ m₂ = 1) ∨ (j = 5 ∧ m₂ = 2) := by
  have hrow := checkCrossingRow_hundred hj2 hj100
  have hcmp : ∀ {m : ℕ}, 1 ≤ m → m ≤ j →
      (catalanPrefSum j m = 1 / 2 ↔ prefNum j m = j * 2 ^ (j + m - 2)) ∧
      (catalanPrefSum j m < 1 / 2 ↔ prefNum j m < j * 2 ^ (j + m - 2)) ∧
      (1 / 2 < catalanPrefSum j m ↔ j * 2 ^ (j + m - 2) < prefNum j m) := by
    intro m hm1 hmj
    rw [catalanPrefSum_eq_prefNum (by omega) hmj]
    have hexp : j - 1 + m = (j + m - 2) + 1 := by omega
    rw [hexp, pow_succ]
    have hden_pos : (0 : ℝ) < (j : ℝ) * ((2 : ℝ) ^ (j + m - 2) * 2) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [div_eq_div_iff hden_pos.ne' (by norm_num)]
      have hcast : (prefNum j m : ℝ) * 2 = ((j * 2 ^ (j + m - 2) : ℕ) : ℝ) * 2 ↔
          prefNum j m = j * 2 ^ (j + m - 2) := by
        rw [mul_left_inj' (by norm_num : (2 : ℝ) ≠ 0)]
        exact_mod_cast Iff.rfl
      rw [← hcast]
      push_cast
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [div_lt_div_iff₀ hden_pos (by norm_num)]
      have hcast : (prefNum j m : ℝ) * 2 < ((j * 2 ^ (j + m - 2) : ℕ) : ℝ) * 2 ↔
          prefNum j m < j * 2 ^ (j + m - 2) := by
        rw [mul_lt_mul_iff_left₀ (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast Iff.rfl
      rw [← hcast]
      push_cast
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [div_lt_div_iff₀ (by norm_num) hden_pos]
      have hcast : ((j * 2 ^ (j + m - 2) : ℕ) : ℝ) * 2 < (prefNum j m : ℝ) * 2 ↔
          j * 2 ^ (j + m - 2) < prefNum j m := by
        rw [mul_lt_mul_iff_left₀ (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast Iff.rfl
      rw [← hcast]
      push_cast
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  dsimp only [checkCrossingRow] at hrow
  set ms := mStarFn j
  rw [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨hms1, hmsj⟩, hrest⟩ := hrow
  by_cases hj3 : j = 3
  · subst hj3
    rw [ite_eq_left rfl, decide_eq_true_eq] at hrest
    have h31 : catalanPrefSum 3 1 = 1 / 2 := (hcmp (by decide) (by decide)).1.mpr hrest.2
    refine ⟨fun heq ↦ Or.inl ⟨rfl, ?_⟩, fun h ↦ ?_⟩
    · by_contra hne
      have hgt : 1 < m₂ := by omega
      have hlt := catalanPrefSum_strictMono hgt hm₂j.le
      linarith
    · rcases h with ⟨_, rfl⟩ | ⟨h5, _⟩
      · exact h31
      · omega
  · rw [ite_eq_right hj3] at hrest
    by_cases hj5 : j = 5
    · subst hj5
      rw [ite_eq_left rfl, decide_eq_true_eq] at hrest
      have h52 : catalanPrefSum 5 2 = 1 / 2 := (hcmp (by decide) (by decide)).1.mpr hrest.2
      refine ⟨fun heq ↦ Or.inr ⟨rfl, ?_⟩, fun h ↦ ?_⟩
      · rcases lt_trichotomy m₂ 2 with hlt | rfl | hgt
        · have := catalanPrefSum_strictMono hlt (by decide : 2 ≤ 5)
          linarith
        · rfl
        · have := catalanPrefSum_strictMono hgt hm₂j.le
          linarith
      · rcases h with ⟨h3, _⟩ | ⟨_, rfl⟩
        · omega
        · exact h52
    · rw [ite_eq_right hj5, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        decide_eq_true_eq, decide_eq_true_eq] at hrest
      obtain ⟨hgt_ms, hlt_prev⟩ := hrest
      have hms_gt : 1 / 2 < catalanPrefSum j ms := (hcmp hms1 hmsj.le).2.2.mpr hgt_ms
      refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
      · exfalso
        by_cases hle : ms ≤ m₂
        · rcases eq_or_lt_of_le hle with rfl | hlt
          · linarith
          · have := catalanPrefSum_strictMono hlt hm₂j.le
            linarith
        · have hm₂_lt : m₂ < ms := Nat.not_le.mp hle
          rcases hlt_prev with hms_eq1 | hprev
          · omega
          · have hms_ge2 : 2 ≤ ms := by omega
            have hsub_exp : j + (ms - 1) - 2 = j + ms - 3 := by omega
            have hprev_lt : catalanPrefSum j (ms - 1) < 1 / 2 := by
              rw [(hcmp (by omega) (by omega)).2.1, hsub_exp]
              exact hprev
            have hm₂_le : m₂ ≤ ms - 1 := by omega
            rcases eq_or_lt_of_le hm₂_le with rfl | hlt
            · linarith
            · have := catalanPrefSum_strictMono hlt (by omega : ms - 1 ≤ j)
              linarith
      · rcases h with ⟨h3, _⟩ | ⟨h5, _⟩ <;> omega

/-- **Complete `FindZero` characterization up to $K = 100$**: among all distinct cell pairs
`c₁ = (0, j - 1)` (1-based `[1, j]`) and `c₂ = (m₁ - 1, m₂ - 1)` (1-based `[m₁, m₂]`) with
`1 ≤ j ≤ 100`, `m₁ ∈ {1, 2}`, and `1 ≤ m₂ ≤ 100`, the sorting probability on
`YoungDiagram.rectangle 2 n` tends to `0` as `n → ∞` if and only if `(j, m₁, m₂) = (3, 2, 1)`
or `(j, m₁, m₂) = (5, 2, 2)`. -/
theorem catalan_findZero_hundred {j m₁ m₂ : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ 100)
    (hm₁ : m₁ ∈ ({1, 2} : Finset ℕ)) (hm₂₁ : 1 ≤ m₂) (hm₂₂ : m₂ ≤ 100)
    (hne : (0, j - 1) ≠ (m₁ - 1, m₂ - 1)) :
    Filter.Tendsto
        (fun n : ℕ ↦
          (sortingProb (YoungDiagram.rectangle 2 n) (0, j - 1) (m₁ - 1, m₂ - 1) : ℝ))
        Filter.atTop (nhds 0) ↔
      (j = 3 ∧ m₁ = 2 ∧ m₂ = 1) ∨ (j = 5 ∧ m₁ = 2 ∧ m₂ = 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁
  rcases hm₁ with rfl | rfl
  · -- First row vs first row: sortingProb is eventually constantly `-1` or `1`.
    have hj_ne : j ≠ m₂ := fun h ↦ hne (by subst h; rfl)
    refine ⟨fun htend ↦ ?_, fun h ↦ by rcases h with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega⟩
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hev : (fun n : ℕ ↦
          (sortingProb (YoungDiagram.rectangle 2 n) (0, j - 1) (0, m₂ - 1) : ℝ)) =ᶠ[Filter.atTop]
          fun _ ↦ (-1 : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop m₂] with n hn
        have hc₁ : (0, j - 1) ∈ YoungDiagram.rectangle 2 n :=
          YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
        have hc₂ : (0, m₂ - 1) ∈ YoungDiagram.rectangle 2 n :=
          YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
        rw [sortingProb_of_lt hc₁ hc₂ (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, by omega⟩))]
        norm_num
      have hlim := tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
      norm_num at hlim
    · have hev : (fun n : ℕ ↦
          (sortingProb (YoungDiagram.rectangle 2 n) (0, j - 1) (0, m₂ - 1) : ℝ)) =ᶠ[Filter.atTop]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop j] with n hn
        have hc₁ : (0, j - 1) ∈ YoungDiagram.rectangle 2 n :=
          YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
        have hc₂ : (0, m₂ - 1) ∈ YoungDiagram.rectangle 2 n :=
          YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
        rw [sortingProb_swap (YoungDiagram.rectangle 2 n) (0, m₂ - 1) (0, j - 1),
          sortingProb_of_lt hc₂ hc₁ (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, by omega⟩))]
        norm_num
      have hlim := tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
      norm_num at hlim
  · -- First row vs second row: `m₁ = 2`.
    by_cases hm₂j : m₂ < j
    · have htend_lim := tendsto_sortingProb_catalan_firstRow hm₂₁ hm₂j
      change Filter.Tendsto _ _ (nhds (1 - 2 * catalanPrefSum j m₂)) at htend_lim
      have hj2 : 2 ≤ j := by omega
      have hrhs : ((j = 3 ∧ 2 = 2 ∧ m₂ = 1) ∨ (j = 5 ∧ 2 = 2 ∧ m₂ = 2)) ↔
          ((j = 3 ∧ m₂ = 1) ∨ (j = 5 ∧ m₂ = 2)) := by simp
      rw [hrhs, ← catalanPrefSum_eq_half_iff_hundred hj2 hj₂ hm₂₁ hm₂j]
      refine ⟨fun htend ↦ ?_, fun hhalf ↦ ?_⟩
      · have heq := tendsto_nhds_unique htend htend_lim
        linarith
      · have hzero : 1 - 2 * catalanPrefSum j m₂ = 0 := by linarith
        change Filter.Tendsto
          (fun n : ℕ ↦ (sortingProb (YoungDiagram.rectangle 2 n) (0, j - 1) (1, m₂ - 1) : ℝ))
          Filter.atTop (nhds 0)
        rwa [hzero] at htend_lim
    · -- When `j ≤ m₂`, `(0, j - 1) < (1, m₂ - 1)`, so sortingProb is eventually `-1`.
      have hev : (fun n : ℕ ↦
          (sortingProb (YoungDiagram.rectangle 2 n) (0, j - 1) (1, m₂ - 1) : ℝ)) =ᶠ[Filter.atTop]
          fun _ ↦ (-1 : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop m₂] with n hn
        have hc₁ : (0, j - 1) ∈ YoungDiagram.rectangle 2 n :=
          YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.zero_lt_two, by omega⟩
        have hc₂ : (1, m₂ - 1) ∈ YoungDiagram.rectangle 2 n :=
          YoungDiagram.mem_rectangle_iff.mpr ⟨Nat.one_lt_two, by omega⟩
        rw [sortingProb_of_lt hc₁ hc₂ (Prod.lt_iff.mpr (Or.inl ⟨Nat.zero_lt_one, by omega⟩))]
        norm_num
      refine ⟨fun htend ↦ ?_, fun h ↦ ?_⟩
      · have hlim := tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
        norm_num at hlim
      · rcases h with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> omega

end Papers.arxiv_2303_17023
