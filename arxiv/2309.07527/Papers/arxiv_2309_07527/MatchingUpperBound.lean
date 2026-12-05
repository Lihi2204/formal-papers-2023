module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Ben Lund, Oliver
   Roche-Newton, "Large Convex sets in Difference sets", arXiv:2309.07527,
   https://arxiv.org/abs/2309.07527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07527.Basic

/-!
# Radix Convex Construction and Matching Upper Bound

This module formalizes the radix-based additively convex set construction
`a_j = ∑_{r=0}^{j-1} (j - r) (2n)^{n - r}` (`1 ≤ j ≤ n`), its block-structured positive
differences `D_k = {a_{j+k} - a_j : 1 ≤ j ≤ n - k}`, the four structural claims for convex
subsets of `A - A` and restricted matching difference sets `A -_M A`, the repaired upper bound
on positive pair matchings, and explicit counterexamples showing why the restriction to positive
differences is necessary for the radix construction.

## Main declarations

* `Papers.arxiv_2309_07527.radixConvexElem`, `Papers.arxiv_2309_07527.radixConvexElem_def`,
  `Papers.arxiv_2309_07527.radixConvexElem_zero`, `Papers.arxiv_2309_07527.radixConvexSet`,
  `Papers.arxiv_2309_07527.radixConvexSet_def`, `Papers.arxiv_2309_07527.mem_radixConvexSet_iff`,
  `Papers.arxiv_2309_07527.radixConvexSet_zero`, `Papers.arxiv_2309_07527.radixConvexDiff`,
  `Papers.arxiv_2309_07527.radixConvexDiff_def`, `Papers.arxiv_2309_07527.radixConvexDiff_zero`,
  `Papers.arxiv_2309_07527.radixConvexDiffBlock`,
  `Papers.arxiv_2309_07527.radixConvexDiffBlock_def`,
  `Papers.arxiv_2309_07527.mem_radixConvexDiffBlock_iff`,
  `Papers.arxiv_2309_07527.radixConvexIndexSet`, `Papers.arxiv_2309_07527.radixConvexIndexSet_def`,
  `Papers.arxiv_2309_07527.mem_radixConvexIndexSet_iff`:
  definitions and basic membership/simplification API.
* `Papers.arxiv_2309_07527.radixConvexElem_succ_sub`,
  `Papers.arxiv_2309_07527.radixConvexElem_strictMono`,
  `Papers.arxiv_2309_07527.isAddConvex_radixConvexSet`,
  `Papers.arxiv_2309_07527.card_radixConvexSet`,
  `Papers.arxiv_2309_07527.radixConvexDiff_eq_sum_min`,
  `Papers.arxiv_2309_07527.radixConvexDiff_eq_sum`,
  `Papers.arxiv_2309_07527.radixConvexDiff_eq_sum_range`,
  `Papers.arxiv_2309_07527.radixConvexDiff_succ_sub`, `Papers.arxiv_2309_07527.radixConvexDiff_pos`,
  `Papers.arxiv_2309_07527.radixConvexDiff_strictMono`,
  `Papers.arxiv_2309_07527.radixConvex_geom_sum_le`,
  `Papers.arxiv_2309_07527.radixConvex_geom_tail_le`:
  exact algebraic identities, convexity, and geometric tail bounds.
* `Papers.arxiv_2309_07527.radixConvexDiff_lower_gt`,
  `Papers.arxiv_2309_07527.radixConvexDiff_upper_le`,
  `Papers.arxiv_2309_07527.radixConvexDiff_block_gap_gt`,
  `Papers.arxiv_2309_07527.radixConvexDiff_lt_of_lt_block`,
  `Papers.arxiv_2309_07527.radixConvexDiff_block_diam_le`,
  `Papers.arxiv_2309_07527.radixConvexDiffBlock_pos`,
  `Papers.arxiv_2309_07527.radixConvexDiffBlock_disjoint`,
  `Papers.arxiv_2309_07527.radixConvexDiff_inj`,
  `Papers.arxiv_2309_07527.exists_radixConvexDiff_of_mem_sub_pos`,
  `Papers.arxiv_2309_07527.radixConvex_filter_pos_eq_biUnion`:
  block separation and unique representation of positive differences.
* `Papers.arxiv_2309_07527.radixConvex_inter_block_eq_empty_of_lt`,
  `Papers.arxiv_2309_07527.radixConvex_at_most_one_multiblock`,
  `Papers.arxiv_2309_07527.radixConvex_isWeaklyAddConvex_indexSet`,
  `Papers.arxiv_2309_07527.radixConvex_card_inter_block_le_two`,
  `Papers.arxiv_2309_07527.radixConvex_not_hasFourConsecAP_indexSet`:
  the four structural claims on convex subsets of `A - A` and `A -_M A`.
* `Papers.arxiv_2309_07527.radixConvex_card_pos_le_indexSet_add_one`,
  `Papers.arxiv_2309_07527.radixConvex_card_posPairMatching_le`,
  `Papers.arxiv_2309_07527.radixConvex_card_posPairMatching_le_five_mul_sqrt`,
  `Papers.arxiv_2309_07527.radixConvex_card_filter_pos_le_of_isPairMatching`,
  `Papers.arxiv_2309_07527.exists_addConvex_posPairMatching_card_le_sqrt`,
  `Papers.arxiv_2309_07527.exists_addConvex_maxPosMatchingConvexCard_le_sqrt`:
  repaired block-counting bound and matching upper bound.
* `Papers.arxiv_2309_07527.radixConvex_sbound_counterexample`,
  `Papers.arxiv_2309_07527.radixConvex_signed_matching_counterexample`,
  `Papers.arxiv_2309_07527.not_radixConvex_signed_matching_sqrt_bound`:
  counterexamples demonstrating the failure of the unsigned formulations on negative differences.

## Source correspondence

Corresponds to Theorem `\label{thm:main3}` and its proof in Section 3 (Matchings) of
K. Bhowmick, B. Lund, and O. Roche-Newton, *Large convex sets in difference sets*,
`arXiv:2309.07527`:

* Radix construction `a_j`, `A`, `d_j^{(k)}`, `D_k`, `K(S)` (Section 3):
  `Papers.arxiv_2309_07527.radixConvexElem`, `Papers.arxiv_2309_07527.radixConvexSet`,
  `Papers.arxiv_2309_07527.radixConvexDiff`, `Papers.arxiv_2309_07527.radixConvexDiffBlock`,
  `Papers.arxiv_2309_07527.radixConvexIndexSet`,
  `Papers.arxiv_2309_07527.radixConvexElem_succ_sub`,
  `Papers.arxiv_2309_07527.isAddConvex_radixConvexSet`,
  `Papers.arxiv_2309_07527.card_radixConvexSet`, `Papers.arxiv_2309_07527.radixConvexDiff_eq_sum`
* Equation `\label{basic}`: `Papers.arxiv_2309_07527.radixConvex_geom_sum_le`,
  `Papers.arxiv_2309_07527.radixConvex_geom_tail_le`
* Claim `\label{claim:most21}`: `Papers.arxiv_2309_07527.radixConvex_inter_block_eq_empty_of_lt`,
  `Papers.arxiv_2309_07527.radixConvex_at_most_one_multiblock`
* Claim `\label{claim:weak}`: `Papers.arxiv_2309_07527.radixConvex_isWeaklyAddConvex_indexSet`
* Claim `\label{claim:most22}`: `Papers.arxiv_2309_07527.radixConvex_card_inter_block_le_two`
* Equation `\label{Sbound}` (repaired to positive elements):
  `Papers.arxiv_2309_07527.radixConvex_card_pos_le_indexSet_add_one`
* Claim `\label{claim:ap}`: `Papers.arxiv_2309_07527.radixConvex_not_hasFourConsecAP_indexSet`
* Theorem `\label{thm:main3}` (repaired to positive pair matchings):
  `Papers.arxiv_2309_07527.radixConvex_card_posPairMatching_le`,
  `Papers.arxiv_2309_07527.exists_addConvex_posPairMatching_card_le_sqrt`,
  `Papers.arxiv_2309_07527.exists_addConvex_maxPosMatchingConvexCard_le_sqrt`
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2309_07527

open Finset

/-! ### Private Helpers -/

private lemma exists_orderEmbOfFin_eq' {α : Type*} [LinearOrder α] {A : Finset α} {x : α}
    (hx : x ∈ A) : ∃ r : Fin #A, A.orderEmbOfFin rfl r = x := by
  have hx' : x ∈ Finset.univ.map (A.orderEmbOfFin rfl).toEmbedding := by
    rw [map_orderEmbOfFin_univ]; exact hx
  rcases mem_map.mp hx' with ⟨r, _, hr⟩; exact ⟨r, hr⟩

private lemma orderEmbOfFin_adj_sub_lt {S : Finset ℝ} (hS : S.IsAddConvex) {x y z : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z)
    (h1 : ∀ u ∈ S, ¬ (x < u ∧ u < y)) (h2 : ∀ u ∈ S, ¬ (y < u ∧ u < z)) :
    y - x < z - y := by
  let e := S.orderEmbOfFin rfl
  obtain ⟨rx, hrx⟩ := exists_orderEmbOfFin_eq' hx
  obtain ⟨ry, hry⟩ := exists_orderEmbOfFin_eq' hy
  obtain ⟨rz, hrz⟩ := exists_orderEmbOfFin_eq' hz
  have hlt1 : rx.1 < ry.1 := e.lt_iff_lt.mp (by rw [hrx, hry]; exact hxy)
  have hlt2 : ry.1 < rz.1 := e.lt_iff_lt.mp (by rw [hry, hrz]; exact hyz)
  have hstep1 : ry.1 = rx.1 + 1 := by
    by_contra hne
    refine h1 (e ⟨rx.1 + 1, by omega⟩) (orderEmbOfFin_mem S rfl _)
      ⟨by rw [← hrx]; exact e.strictMono (Fin.mk_lt_mk.mpr (by omega)),
        by rw [← hry]; exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))⟩
  have hstep2 : rz.1 = ry.1 + 1 := by
    by_contra hne
    refine h2 (e ⟨ry.1 + 1, by omega⟩) (orderEmbOfFin_mem S rfl _)
      ⟨by rw [← hry]; exact e.strictMono (Fin.mk_lt_mk.mpr (by omega)),
        by rw [← hrz]; exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))⟩
  have hconv := (isAddConvex_iff.mp hS) rx.1 (by omega)
  have he2 : S.orderEmbOfFin rfl ⟨rx.1 + 1, by omega⟩ = y := by
    rw [show (⟨rx.1 + 1, by omega⟩ : Fin #S) = ry from Fin.ext hstep1.symm]; exact hry
  have he3 : S.orderEmbOfFin rfl ⟨rx.1 + 2, by omega⟩ = z := by
    rw [show (⟨rx.1 + 2, by omega⟩ : Fin #S) = rz from Fin.ext (by dsimp; omega)]; exact hrz
  rwa [show S.orderEmbOfFin rfl ⟨rx.1, by omega⟩ = x from hrx, he2, he3] at hconv

private lemma exists_pred_in_finset {S : Finset ℝ} {a b : ℝ} (ha : a ∈ S) (hab : a < b) :
    ∃ x ∈ S, a ≤ x ∧ x < b ∧ ∀ u ∈ S, ¬ (x < u ∧ u < b) := by
  let T := {u ∈ S | u < b}; have hTne : T.Nonempty := ⟨a, mem_filter.mpr ⟨ha, hab⟩⟩
  refine ⟨T.max' hTne, (mem_filter.mp (max'_mem T hTne)).1,
    le_max' T a (mem_filter.mpr ⟨ha, hab⟩), (mem_filter.mp (max'_mem T hTne)).2,
    fun u hu ⟨hgt, hlt⟩ ↦ absurd (le_max' T u (mem_filter.mpr ⟨hu, hlt⟩)) (not_le.mpr hgt)⟩

private lemma exists_succ_in_finset {S : Finset ℝ} {a b : ℝ} (hb : b ∈ S) (hab : a < b) :
    ∃ y ∈ S, a < y ∧ y ≤ b ∧ ∀ u ∈ S, ¬ (a < u ∧ u < y) := by
  let T := {u ∈ S | a < u}; have hTne : T.Nonempty := ⟨b, mem_filter.mpr ⟨hb, hab⟩⟩
  refine ⟨T.min' hTne, (mem_filter.mp (min'_mem T hTne)).1,
    (mem_filter.mp (min'_mem T hTne)).2, min'_le T b (mem_filter.mpr ⟨hb, hab⟩),
    fun u hu ⟨hgt, hlt⟩ ↦ absurd (min'_le T u (mem_filter.mpr ⟨hu, hgt⟩)) (not_le.mpr hlt)⟩

private lemma sum_range_split {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range n, f r =
      ∑ r ∈ Finset.range m, f r + ∑ r ∈ Finset.Icc m (n - 1), f r := by
  rw [← sum_union (disjoint_left.mpr fun r hr1 hr2 ↦ by
    simp only [mem_range, mem_Icc] at hr1 hr2; omega)]
  congr 1; ext r; simp only [mem_range, mem_union, mem_Icc]; omega

private lemma sum_range_split_Ico {n m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range n, f r =
      ∑ r ∈ Finset.range m, f r + ∑ r ∈ Finset.Ico m n, f r := by
  rw [← sum_union (disjoint_left.mpr fun r hr1 hr2 ↦ by
    simp only [mem_range, mem_Ico] at hr1 hr2; omega)]
  congr 1; ext r; simp only [mem_range, mem_union, mem_Ico]; omega

private lemma sum_range_split_at {n p : ℕ} (hp : p < n) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range n, f r =
      ∑ r ∈ Finset.range p, f r + f p + ∑ r ∈ Finset.Icc (p + 1) (n - 1), f r := by
  rw [sum_range_split (by omega) (show p + 1 ≤ n by omega), sum_range_succ]

/-! ### Radix Construction and Basic Algebraic Identities -/

/-- The `j`-th element of the radix additively convex set of order `n`, given by
`∑_{r=0}^{j-1} (j - r) (2n)^{n - r}`. -/
noncomputable def radixConvexElem (n j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range j, ((j - r : ℕ) : ℝ) * ((2 * n : ℝ) ^ (n - r))

/-- Definitional equality unfolding `Finset.radixConvexElem`. -/
theorem radixConvexElem_def (n j : ℕ) :
    radixConvexElem n j = ∑ r ∈ Finset.range j, ((j - r : ℕ) : ℝ) * ((2 * n : ℝ) ^ (n - r)) :=
  rfl

@[simp]
theorem radixConvexElem_zero (n : ℕ) : radixConvexElem n 0 = 0 := by
  simp [radixConvexElem_def]

/-- The radix additively convex set of cardinality `n` in `ℝ`:
`{radixConvexElem n j | 1 ≤ j ≤ n}`. -/
noncomputable def radixConvexSet (n : ℕ) : Finset ℝ :=
  (Finset.Icc 1 n).image (radixConvexElem n)

/-- Definitional equality unfolding `Finset.radixConvexSet`. -/
theorem radixConvexSet_def (n : ℕ) :
    radixConvexSet n = (Finset.Icc 1 n).image (radixConvexElem n) := rfl

@[simp, grind =]
theorem mem_radixConvexSet_iff {n : ℕ} {x : ℝ} :
    x ∈ radixConvexSet n ↔ ∃ j ∈ Finset.Icc 1 n, radixConvexElem n j = x := mem_image

@[simp]
theorem radixConvexSet_zero : radixConvexSet 0 = ∅ := by simp [radixConvexSet_def]

/-- The `k`-step difference `radixConvexElem n (j + k) - radixConvexElem n j`. -/
noncomputable def radixConvexDiff (n k j : ℕ) : ℝ :=
  radixConvexElem n (j + k) - radixConvexElem n j

/-- Definitional equality unfolding `Finset.radixConvexDiff`. -/
theorem radixConvexDiff_def (n k j : ℕ) :
    radixConvexDiff n k j = radixConvexElem n (j + k) - radixConvexElem n j := rfl

@[simp]
theorem radixConvexDiff_zero (n j : ℕ) : radixConvexDiff n 0 j = 0 := by
  simp [radixConvexDiff_def]

/-- The `k`-th positive difference block `{radixConvexDiff n k j | 1 ≤ j ≤ n - k}`. -/
noncomputable def radixConvexDiffBlock (n k : ℕ) : Finset ℝ :=
  (Finset.Icc 1 (n - k)).image (radixConvexDiff n k)

/-- Definitional equality unfolding `Finset.radixConvexDiffBlock`. -/
theorem radixConvexDiffBlock_def (n k : ℕ) :
    radixConvexDiffBlock n k = (Finset.Icc 1 (n - k)).image (radixConvexDiff n k) := rfl

@[simp, grind =]
theorem mem_radixConvexDiffBlock_iff {n k : ℕ} {x : ℝ} :
    x ∈ radixConvexDiffBlock n k ↔ ∃ j ∈ Finset.Icc 1 (n - k), radixConvexDiff n k j = x :=
  mem_image

/-- The integer indexing set `K(S)` of block indices `k ∈ {1, ..., n - 1}` whose block
`Finset.radixConvexDiffBlock n k` intersects `S`. -/
noncomputable def radixConvexIndexSet (n : ℕ) (S : Finset ℝ) : Finset ℤ :=
  ((Finset.Icc 1 (n - 1)).filter (fun k ↦ (S ∩ radixConvexDiffBlock n k).Nonempty)).image
    (fun k : ℕ ↦ (k : ℤ))

/-- Definitional equality unfolding `Finset.radixConvexIndexSet`. -/
theorem radixConvexIndexSet_def (n : ℕ) (S : Finset ℝ) :
    radixConvexIndexSet n S =
      ((Finset.Icc 1 (n - 1)).filter (fun k ↦ (S ∩ radixConvexDiffBlock n k).Nonempty)).image
        (fun k : ℕ ↦ (k : ℤ)) := rfl

@[simp, grind =]
theorem mem_radixConvexIndexSet_iff {n : ℕ} {S : Finset ℝ} {z : ℤ} :
    z ∈ radixConvexIndexSet n S ↔
      ∃ k ∈ Finset.Icc 1 (n - 1), (S ∩ radixConvexDiffBlock n k).Nonempty ∧ (k : ℤ) = z := by
  simp only [radixConvexIndexSet_def, mem_image, mem_filter, and_assoc]

/-- Consecutive difference formula for `Finset.radixConvexElem`:
`a_{j+1} - a_j = ∑_{r=0}^j (2n)^{n - r}`. -/
theorem radixConvexElem_succ_sub (n j : ℕ) :
    radixConvexElem n (j + 1) - radixConvexElem n j =
      ∑ r ∈ Finset.range (j + 1), (2 * n : ℝ) ^ (n - r) := by
  rw [radixConvexElem_def, radixConvexElem_def, sum_range_succ, sum_range_succ,
    add_sub_right_comm, ← sum_sub_distrib]
  have hsub : ∑ r ∈ Finset.range j,
      (((j + 1 - r : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) -
        ((j - r : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r)) =
      ∑ r ∈ Finset.range j, (2 * n : ℝ) ^ (n - r) := by
    refine sum_congr rfl fun r hr ↦ ?_
    have hrj : r < j := mem_range.mp hr
    have hcoeff : ((j + 1 - r : ℕ) : ℝ) - ((j - r : ℕ) : ℝ) = 1 := by
      rw [show j + 1 - r = (j - r) + 1 by omega]; push_cast; ring
    rw [← sub_mul, hcoeff, one_mul]
  rw [hsub, show j + 1 - j = 1 by omega]; simp

/-- For `n ≥ 1`, `Finset.radixConvexElem n` is strictly increasing on `ℕ`. -/
theorem radixConvexElem_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (radixConvexElem n) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hpos : 0 < radixConvexElem n (j + 1) - radixConvexElem n j := by
    rw [radixConvexElem_succ_sub, sum_range_succ]
    have hsum : 0 ≤ ∑ r ∈ Finset.range j, (2 * n : ℝ) ^ (n - r) :=
      sum_nonneg fun _ _ ↦ by positivity
    have hterm : (0 : ℝ) < (2 * n : ℝ) ^ (n - j) := by
      have hn' : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      positivity
    linarith
  linarith

/-- For every `n : ℕ`, `Finset.radixConvexSet n` is additively convex. -/
theorem isAddConvex_radixConvexSet (n : ℕ) : (radixConvexSet n).IsAddConvex := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [radixConvexSet_def, isAddConvex_image_Icc_nat_iff
      (fun _ _ _ _ hxy ↦ radixConvexElem_strictMono hn hxy)]
    intro j _ _
    rw [radixConvexElem_succ_sub, radixConvexElem_succ_sub, sum_range_succ (n := j + 1)]
    have hterm : (0 : ℝ) < (2 * n : ℝ) ^ (n - (j + 1)) := by
      have hn' : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      positivity
    linarith

/-- For every `n : ℕ`, `Finset.radixConvexSet n` has cardinality `n`. -/
theorem card_radixConvexSet (n : ℕ) : #(radixConvexSet n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [radixConvexSet_def, card_image_of_injective _ (radixConvexElem_strictMono hn).injective]
    simp

/-- Coefficient-minimum sum identity for `Finset.radixConvexDiff`:
`d_j^{(k)} = ∑_{r=0}^{j+k-1} min(k, j + k - r) (2n)^{n - r}`. -/
theorem radixConvexDiff_eq_sum_min (n k j : ℕ) :
    radixConvexDiff n k j =
      ∑ r ∈ Finset.range (j + k), ((min k (j + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) := by
  rw [radixConvexDiff_def, radixConvexElem_def, radixConvexElem_def,
    sum_range_split_Ico (Nat.le_add_right j k), sum_range_split_Ico (Nat.le_add_right j k),
    add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun r hr ↦ ?_
    have hrj : r < j := mem_range.mp hr
    rw [← sub_mul, show min k (j + k - r) = k by omega,
      show j + k - r = (j - r) + k by omega]
    push_cast; ring
  · refine sum_congr rfl fun r hr ↦ ?_
    rcases mem_Ico.mp hr with ⟨hjr, _⟩; rw [show min k (j + k - r) = j + k - r by omega]

/-- Expanded two-part formula for `Finset.radixConvexDiff`:
`d_j^{(k)} = k ∑_{r=0}^j (2n)^{n - r} + ∑_{s=1}^{k-1} (k - s) (2n)^{n - (j + s)}`. -/
theorem radixConvexDiff_eq_sum (n k j : ℕ) :
    radixConvexDiff n k j =
      (k : ℝ) * ∑ r ∈ Finset.range (j + 1), (2 * n : ℝ) ^ (n - r) +
        ∑ s ∈ Finset.Icc 1 (k - 1), ((k - s : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - (j + s)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [radixConvexDiff_eq_sum_min, mul_sum, sum_range_split_Ico (show j + 1 ≤ j + k by omega)]
    congr 1
    · refine sum_congr rfl fun r hr ↦ ?_
      have hrj : r < j + 1 := mem_range.mp hr; rw [show min k (j + k - r) = k by omega]
    · refine sum_bij (fun r _ ↦ r - j) ?_ ?_ ?_ ?_
      · intro r hr; rcases mem_Ico.mp hr with ⟨h1, h2⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro r₁ hr₁ r₂ hr₂ h
        rcases mem_Ico.mp hr₁ with ⟨h1, _⟩; rcases mem_Ico.mp hr₂ with ⟨h2, _⟩; omega
      · intro s hs; rcases mem_Icc.mp hs with ⟨h1, h2⟩
        exact ⟨j + s, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rcases mem_Ico.mp hr with ⟨h1, h2⟩
        rw [show min k (j + k - r) = k - (r - j) by omega, show j + (r - j) = r by omega]

/-- Uniform `Finset.range n` representation of `Finset.radixConvexDiff n k j` whenever
`j + k ≤ n`. -/
theorem radixConvexDiff_eq_sum_range {n k j : ℕ} (hjk : j + k ≤ n) :
    radixConvexDiff n k j =
      ∑ r ∈ Finset.range n, ((min k (j + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) := by
  rw [radixConvexDiff_eq_sum_min]
  refine sum_subset (range_mono hjk) fun r _ hnot ↦ ?_
  have hr : j + k ≤ r := by simpa [mem_range] using hnot
  rw [show j + k - r = 0 by omega]; simp

/-- Step-difference identity within the `k`-th block:
`d_{j+1}^{(k)} - d_j^{(k)} = ∑_{s=0}^{k-1} (2n)^{n - (j + 1 + s)}`. -/
theorem radixConvexDiff_succ_sub (n k j : ℕ) :
    radixConvexDiff n k (j + 1) - radixConvexDiff n k j =
      ∑ s ∈ Finset.range k, (2 * n : ℝ) ^ (n - (j + 1 + s)) := by
  have heq : radixConvexDiff n k (j + 1) - radixConvexDiff n k j =
      (radixConvexElem n (j + k + 1) - radixConvexElem n (j + k)) -
        (radixConvexElem n (j + 1) - radixConvexElem n j) := by
    rw [radixConvexDiff_def, radixConvexDiff_def, show j + 1 + k = j + k + 1 by omega]; ring
  rw [heq, radixConvexElem_succ_sub, radixConvexElem_succ_sub,
    sum_range_split_Ico (show j + 1 ≤ j + k + 1 by omega), add_sub_cancel_left]
  refine sum_bij (fun r _ ↦ r - (j + 1)) ?_ ?_ ?_ ?_
  · intro r hr; rcases mem_Ico.mp hr with ⟨h1, h2⟩; exact mem_range.mpr (by omega)
  · intro r₁ hr₁ r₂ hr₂ h
    rcases mem_Ico.mp hr₁ with ⟨h1, _⟩; rcases mem_Ico.mp hr₂ with ⟨h2, _⟩; omega
  · intro s hs; have hsk : s < k := mem_range.mp hs
    exact ⟨j + 1 + s, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr; rcases mem_Ico.mp hr with ⟨h1, _⟩; rw [show j + 1 + (r - (j + 1)) = r by omega]

/-- For `n ≥ 1` and `k ≥ 1`, every `k`-step difference `radixConvexDiff n k j` is positive. -/
theorem radixConvexDiff_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (j : ℕ) :
    0 < radixConvexDiff n k j := by
  rw [radixConvexDiff_def]; exact sub_pos.mpr (radixConvexElem_strictMono hn (by omega))

/-- For `n ≥ 1` and `k ≥ 1`, `radixConvexDiff n k` is strictly increasing in `j`. -/
theorem radixConvexDiff_strictMono {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    StrictMono (radixConvexDiff n k) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hpos : 0 < radixConvexDiff n k (j + 1) - radixConvexDiff n k j := by
    rw [radixConvexDiff_succ_sub]
    have hterm : (0 : ℝ) < (2 * n : ℝ) ^ (n - (j + 1 + 0)) := by
      have hn' : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      positivity
    have hle : (2 * n : ℝ) ^ (n - (j + 1 + 0)) ≤
        ∑ s ∈ Finset.range k, (2 * n : ℝ) ^ (n - (j + 1 + s)) :=
      single_le_sum (f := fun s ↦ (2 * n : ℝ) ^ (n - (j + 1 + s)))
        (fun _ _ ↦ by positivity) (mem_range.mpr hk)
    linarith
  linarith

/-- Geometric sum bound in base `2n`: for `n ≥ 1` and any `m : ℕ`,
`∑_{t=1}^m (2n)^t ≤ 2 (2n)^m`. -/
theorem radixConvex_geom_sum_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 m, (2 * n : ℝ) ^ t ≤ 2 * (2 * n : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext t; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have h2n : (2 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show 2 ≤ 2 * n by omega)
    have hpow : (2 * (n : ℝ)) ^ (m + 1) = (2 * (n : ℝ)) * (2 * (n : ℝ)) ^ m := by ring
    have hnonneg : (0 : ℝ) ≤ (2 * (n : ℝ)) ^ m := by positivity
    nlinarith

/-- Decreasing-exponent geometric tail bound in base `2n`: for `n ≥ 1` and any `a : ℕ`,
`∑_{r=a}^{n-1} (2n)^{n - r} ≤ 2 (2n)^{n - a}`. -/
theorem radixConvex_geom_tail_le {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    ∑ r ∈ Finset.Icc a (n - 1), (2 * n : ℝ) ^ (n - r) ≤ 2 * (2 * n : ℝ) ^ (n - a) := by
  by_cases ha : n ≤ a
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  · have hbij : ∑ r ∈ Finset.Icc a (n - 1), (2 * n : ℝ) ^ (n - r) =
        ∑ t ∈ Finset.Icc 1 (n - a), (2 * n : ℝ) ^ t := by
      refine sum_bij (fun r _ ↦ n - r) ?_ ?_ ?_ ?_
      · intro r hr; rcases mem_Icc.mp hr with ⟨h1, h2⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro r₁ hr₁ r₂ hr₂ h
        rcases mem_Icc.mp hr₁ with ⟨_, h1⟩; rcases mem_Icc.mp hr₂ with ⟨_, h2⟩; omega
      · intro t ht; rcases mem_Icc.mp ht with ⟨h1, h2⟩
        exact ⟨n - t, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]; exact radixConvex_geom_sum_le hn (n - a)

/-! ### Block Separation and Unique Representation -/

private lemma radixConvex_tail_mul_lt {n c a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (han : a ≤ n)
    (hcn : c < n) :
    (c : ℝ) * ∑ r ∈ Finset.Icc a (n - 1), (2 * n : ℝ) ^ (n - r) <
      (2 * n : ℝ) ^ (n - (a - 1)) := by
  have htail := radixConvex_geom_tail_le hn a
  have hcn' : (c : ℝ) < (n : ℝ) := by exact_mod_cast hcn
  have hpow_pos : (0 : ℝ) < 2 * (2 * n : ℝ) ^ (n - a) := by
    have hn' : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    positivity
  have hpow : (2 * n : ℝ) ^ (n - (a - 1)) = (2 * n : ℝ) * (2 * n : ℝ) ^ (n - a) := by
    rw [← pow_succ', show n - a + 1 = n - (a - 1) by omega]
  calc (c : ℝ) * ∑ r ∈ Finset.Icc a (n - 1), (2 * n : ℝ) ^ (n - r)
      ≤ (c : ℝ) * (2 * (2 * n : ℝ) ^ (n - a)) := mul_le_mul_of_nonneg_left htail (by positivity)
    _ < (n : ℝ) * (2 * (2 * n : ℝ) ^ (n - a)) := mul_lt_mul_of_pos_right hcn' hpow_pos
    _ = (2 * n : ℝ) ^ (n - (a - 1)) := by rw [hpow]; ring

/-- Strict lower bound on `radixConvexDiff n k j` for `k ≥ 2`, `j ≥ 1`, `n ≥ 1`:
`k ((2n)^n + (2n)^{n-1}) < d_j^{(k)}`. -/
theorem radixConvexDiff_lower_gt {n k j : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hj : 1 ≤ j) :
    (k : ℝ) * ((2 * n : ℝ) ^ n + (2 * n : ℝ) ^ (n - 1)) < radixConvexDiff n k j := by
  rw [radixConvexDiff_eq_sum_min]
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (j + k) := by
    intro r hr; simp only [mem_insert, mem_singleton] at hr; rw [mem_range]; omega
  have hle : ∑ r ∈ ({0, 1, 2} : Finset ℕ),
      ((min k (j + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) ≤
      ∑ r ∈ Finset.range (j + k),
        ((min k (j + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have h012 : ∑ r ∈ ({0, 1, 2} : Finset ℕ),
      ((min k (j + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) =
      (k : ℝ) * ((2 * n : ℝ) ^ n + (2 * n : ℝ) ^ (n - 1)) +
        ((min k (j + k - 2) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - 2) := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton,
      show min k (j + k - 0) = k by omega, show min k (j + k - 1) = k by omega,
      show n - 0 = n by omega]; ring
  have hpos : (0 : ℝ) < ((min k (j + k - 2) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - 2) := by
    have h1 : (0 : ℝ) < ((min k (j + k - 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < min k (j + k - 2))
    have h2 : (0 : ℝ) < (2 * n : ℝ) ^ (n - 2) := by
      have hn' : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      positivity
    exact mul_pos h1 h2
  linarith

/-- Upper bound on `radixConvexDiff n k j` for `1 ≤ k`, `1 ≤ j`, `j + k ≤ n`:
`d_j^{(k)} ≤ k ((2n)^n + (2n)^{n-1}) + k ∑_{r=2}^{n-1} (2n)^{n - r}`. -/
theorem radixConvexDiff_upper_le {n k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j + k ≤ n) :
    radixConvexDiff n k j ≤
      (k : ℝ) * ((2 * n : ℝ) ^ n + (2 * n : ℝ) ^ (n - 1)) +
        (k : ℝ) * ∑ r ∈ Finset.Icc 2 (n - 1), (2 * n : ℝ) ^ (n - r) := by
  rw [radixConvexDiff_eq_sum_range hjk, sum_range_split (by omega) (show 2 ≤ n by omega)]
  have h01 : ∑ r ∈ Finset.range 2,
      ((min k (j + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) =
      (k : ℝ) * ((2 * n : ℝ) ^ n + (2 * n : ℝ) ^ (n - 1)) := by
    rw [sum_range_succ, sum_range_one, show min k (j + k - 0) = k by omega,
      show min k (j + k - 1) = k by omega, show n - 0 = n by omega]; ring
  rw [h01, mul_sum]
  refine add_le_add_right (sum_le_sum fun r _ ↦ ?_) _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_left _ _) (by positivity)

/-- Consecutive blocks `D_{k₁}` and `D_{k₂}` (`1 ≤ k₁ < k₂ ≤ n - 1`) are separated by more than
`(2n)^n`. -/
theorem radixConvexDiff_block_gap_gt {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂)
    (hk₂ : k₂ ≤ n - 1) :
    (2 * n : ℝ) ^ n < radixConvexDiff n k₂ 1 - radixConvexDiff n k₁ (n - k₁) := by
  have hlow := radixConvexDiff_lower_gt (n := n) (k := k₂) (j := 1) (by omega) (by omega) le_rfl
  have hup := radixConvexDiff_upper_le (n := n) (k := k₁) (j := n - k₁) hk₁ (by omega) (by omega)
  have htail' := radixConvex_tail_mul_lt (n := n) (c := k₁) (a := 2) (by omega) (by omega)
    (by omega) (by omega)
  have hkdiff : (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
    have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast (show k₁ + 1 ≤ k₂ by omega)
    linarith
  have hbase : (2 * n : ℝ) ^ n + (2 * n : ℝ) ^ (n - 1) ≤
      ((k₂ : ℝ) - (k₁ : ℝ)) * ((2 * n : ℝ) ^ n + (2 * n : ℝ) ^ (n - 1)) := by
    have hnn : (0 : ℝ) ≤ (2 * n : ℝ) ^ n + (2 * n : ℝ) ^ (n - 1) := by positivity
    nlinarith
  linarith

/-- Strict separation between distinct blocks: for `1 ≤ k₁ < k₂ ≤ n - 1`, the largest element of
`D_{k₁}` is strictly smaller than the smallest element of `D_{k₂}`. -/
theorem radixConvexDiff_lt_of_lt_block {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂)
    (hk₂ : k₂ ≤ n - 1) :
    radixConvexDiff n k₁ (n - k₁) < radixConvexDiff n k₂ 1 := by
  have hgap := radixConvexDiff_block_gap_gt hk₁ hlt hk₂
  have hpos : (0 : ℝ) < (2 * n : ℝ) ^ n := by
    have : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (show 0 < 2 * n by omega)
    positivity
  linarith

/-- Diameter upper bound for a single block `D_k` (`1 ≤ k ≤ n - 1`):
`d_{n - k}^{(k)} - d_1^{(k)} ≤ (2n)^{n - 1}`. -/
theorem radixConvexDiff_block_diam_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    radixConvexDiff n k (n - k) - radixConvexDiff n k 1 ≤ (2 * n : ℝ) ^ (n - 1) := by
  rw [radixConvexDiff_eq_sum_range (show (n - k) + k ≤ n by omega),
    radixConvexDiff_eq_sum_range (show 1 + k ≤ n by omega), ← sum_sub_distrib,
    sum_range_split (by omega) (show 2 ≤ n by omega)]
  have h01 : ∑ r ∈ Finset.range 2,
      (((min k (n - k + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) -
        ((min k (1 + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r)) = 0 := by
    rw [sum_range_succ, sum_range_one, show min k (n - k + k - 0) = k by omega,
      show min k (1 + k - 0) = k by omega, show min k (n - k + k - 1) = k by omega,
      show min k (1 + k - 1) = k by omega]; ring
  rw [h01, zero_add]
  have htail_le : ∑ r ∈ Finset.Icc 2 (n - 1),
      (((min k (n - k + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) -
        ((min k (1 + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r)) ≤
      (k : ℝ) * ∑ r ∈ Finset.Icc 2 (n - 1), (2 * n : ℝ) ^ (n - r) := by
    rw [mul_sum]
    refine sum_le_sum fun r _ ↦ ?_
    have h1 : ((min k (n - k + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) ≤
        (k : ℝ) * (2 * n : ℝ) ^ (n - r) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_left _ _) (by positivity)
    have h2 : (0 : ℝ) ≤ ((min k (1 + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) := by positivity
    linarith
  exact htail_le.trans (radixConvex_tail_mul_lt (n := n) (c := k) (a := 2) (by omega)
    (by omega) (by omega) (by omega)).le

/-- Every element of a valid difference block `Finset.radixConvexDiffBlock n k`
(`1 ≤ k ≤ n - 1`) is strictly positive. -/
theorem radixConvexDiffBlock_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) {x : ℝ}
    (hx : x ∈ radixConvexDiffBlock n k) : 0 < x := by
  rcases mem_radixConvexDiffBlock_iff.mp hx with ⟨j, _, rfl⟩
  exact radixConvexDiff_pos (by omega) hk1 j

private lemma radixConvexDiffBlock_lt_of_lt {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂)
    (hk₂ : k₂ ≤ n - 1) {x y : ℝ} (hx : x ∈ radixConvexDiffBlock n k₁)
    (hy : y ∈ radixConvexDiffBlock n k₂) : x < y := by
  rcases mem_radixConvexDiffBlock_iff.mp hx with ⟨j₁, hj₁, rfl⟩
  rcases mem_radixConvexDiffBlock_iff.mp hy with ⟨j₂, hj₂, rfl⟩
  have h1 := (radixConvexDiff_strictMono (n := n) (k := k₁) (by omega) hk₁).monotone
    (mem_Icc.mp hj₁).2
  have h2 := (radixConvexDiff_strictMono (n := n) (k := k₂) (by omega) (by omega)).monotone
    (mem_Icc.mp hj₂).1
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le (radixConvexDiff_lt_of_lt_block hk₁ hlt hk₂) h2)

/-- Distinct blocks `Finset.radixConvexDiffBlock n k₁` and `Finset.radixConvexDiffBlock n k₂`
for `k₁, k₂ ∈ {1, ..., n - 1}` are disjoint. -/
theorem radixConvexDiffBlock_disjoint {n k₁ k₂ : ℕ} (hk₁ : k₁ ∈ Finset.Icc 1 (n - 1))
    (hk₂ : k₂ ∈ Finset.Icc 1 (n - 1)) (hne : k₁ ≠ k₂) :
    Disjoint (radixConvexDiffBlock n k₁) (radixConvexDiffBlock n k₂) := by
  rw [disjoint_left]; intro x hx₁ hx₂
  rcases mem_Icc.mp hk₁ with ⟨h1l, h1u⟩; rcases mem_Icc.mp hk₂ with ⟨h2l, h2u⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (radixConvexDiffBlock_lt_of_lt h1l hlt h2u hx₁ hx₂) (lt_irrefl x)
  · exact absurd (radixConvexDiffBlock_lt_of_lt h2l hgt h1u hx₂ hx₁) (lt_irrefl x)

/-- Unique representation of positive differences: `radixConvexDiff n k j` is jointly injective
on `{(k, j) | 1 ≤ k ≤ n - 1, 1 ≤ j ≤ n - k}`. -/
theorem radixConvexDiff_inj {n k₁ j₁ k₂ j₂ : ℕ} (hk₁ : k₁ ∈ Finset.Icc 1 (n - 1))
    (hj₁ : j₁ ∈ Finset.Icc 1 (n - k₁)) (hk₂ : k₂ ∈ Finset.Icc 1 (n - 1))
    (hj₂ : j₂ ∈ Finset.Icc 1 (n - k₂)) (heq : radixConvexDiff n k₁ j₁ = radixConvexDiff n k₂ j₂) :
    k₁ = k₂ ∧ j₁ = j₂ := by
  have hk : k₁ = k₂ := by
    by_contra hne
    exact disjoint_left.mp (radixConvexDiffBlock_disjoint hk₁ hk₂ hne)
      (mem_radixConvexDiffBlock_iff.mpr ⟨j₁, hj₁, rfl⟩)
      (mem_radixConvexDiffBlock_iff.mpr ⟨j₂, hj₂, heq.symm⟩)
  subst hk; rcases mem_Icc.mp hk₁ with ⟨hk1, hkn⟩
  exact ⟨rfl, (radixConvexDiff_strictMono (n := n) (by omega) hk1).injective heq⟩

/-- Every positive element of `radixConvexSet n - radixConvexSet n` admits a unique
representation `radixConvexDiff n k j` with `k ∈ {1, ..., n - 1}` and `j ∈ {1, ..., n - k}`. -/
theorem exists_radixConvexDiff_of_mem_sub_pos {n : ℕ} {x : ℝ}
    (hx : x ∈ radixConvexSet n - radixConvexSet n) (hpos : 0 < x) :
    ∃ k ∈ Finset.Icc 1 (n - 1), ∃ j ∈ Finset.Icc 1 (n - k), radixConvexDiff n k j = x := by
  rcases mem_sub.mp hx with ⟨a, ha, b, hb, rfl⟩
  rcases mem_radixConvexSet_iff.mp ha with ⟨u, hu, rfl⟩
  rcases mem_radixConvexSet_iff.mp hb with ⟨v, hv, rfl⟩
  rcases mem_Icc.mp hu with ⟨hu1, hun⟩; rcases mem_Icc.mp hv with ⟨hv1, hvn⟩
  have hvu : v < u :=
    (radixConvexElem_strictMono (n := n) (by omega)).lt_iff_lt.mp (sub_pos.mp hpos)
  refine ⟨u - v, mem_Icc.mpr ⟨by omega, by omega⟩, v, mem_Icc.mpr ⟨hv1, by omega⟩, ?_⟩
  rw [radixConvexDiff_def, show v + (u - v) = u by omega]

/-- For any subset `S ⊆ radixConvexSet n - radixConvexSet n`, the positive part `{x ∈ S | 0 < x}`
is the disjoint union of the block intersections `S ∩ radixConvexDiffBlock n k` over
`k ∈ {1, ..., n - 1}`. -/
theorem radixConvex_filter_pos_eq_biUnion {n : ℕ} {S : Finset ℝ}
    (hS : S ⊆ radixConvexSet n - radixConvexSet n) :
    {x ∈ S | 0 < x} = (Finset.Icc 1 (n - 1)).biUnion (fun k ↦ S ∩ radixConvexDiffBlock n k) := by
  ext x; simp only [mem_filter, mem_biUnion, mem_inter]
  refine ⟨fun ⟨hxS, hpos⟩ ↦ ?_, fun ⟨k, hk, hxS, hxD⟩ ↦ ?_⟩
  · obtain ⟨k, hk, j, hj, rfl⟩ := exists_radixConvexDiff_of_mem_sub_pos (hS hxS) hpos
    exact ⟨k, hk, hxS, mem_radixConvexDiffBlock_iff.mpr ⟨j, hj, rfl⟩⟩
  · rcases mem_Icc.mp hk with ⟨hk1, hkn⟩; exact ⟨hxS, radixConvexDiffBlock_pos hk1 hkn hxD⟩

/-! ### Structural Claims on Convex Subsets of `A - A` -/

/-- If `S ⊆ radixConvexSet n - radixConvexSet n` is additively convex and contains at least two
elements of `D_{k₂}`, then `S` contains no elements of `D_{k₁}` for any `1 ≤ k₁ < k₂ ≤ n - 1`. -/
theorem radixConvex_inter_block_eq_empty_of_lt {n k₁ k₂ : ℕ} {S : Finset ℝ}
    (hSA : S ⊆ radixConvexSet n - radixConvexSet n) (hS : S.IsAddConvex)
    (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) (hk₂ : k₂ ≤ n - 1)
    (hcard : 2 ≤ #(S ∩ radixConvexDiffBlock n k₂)) :
    S ∩ radixConvexDiffBlock n k₁ = ∅ := by
  by_contra hne
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hne
  rcases mem_inter.mp hw with ⟨hwS, hwD⟩
  have hTne : (S ∩ radixConvexDiffBlock n k₂).Nonempty := card_pos.mp (by omega)
  let m := (S ∩ radixConvexDiffBlock n k₂).min' hTne
  rcases mem_inter.mp (min'_mem _ hTne) with ⟨hmS, hmD⟩
  have hwm : w < m := radixConvexDiffBlock_lt_of_lt hk₁ hlt hk₂ hwD hmD
  obtain ⟨z, hz, hmz⟩ : ∃ z ∈ S ∩ radixConvexDiffBlock n k₂, m < z := by
    have hgt : 1 < #(S ∩ radixConvexDiffBlock n k₂) := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt
    by_cases hum : u = m
    · exact ⟨v, hv, lt_of_le_of_ne (min'_le _ v hv) (hum ▸ huv)⟩
    · exact ⟨u, hu, lt_of_le_of_ne (min'_le _ u hu) (Ne.symm hum)⟩
  rcases mem_inter.mp hz with ⟨hzS, hzD⟩
  obtain ⟨x, hxS, hwx, hxm, hxadj⟩ := exists_pred_in_finset hwS hwm
  obtain ⟨y, hyS, hmy, hyz, hyadj⟩ := exists_succ_in_finset hzS hmz
  have hconv : m - x < y - m := orderEmbOfFin_adj_sub_lt hS hxS hmS hyS hxm hmy hxadj hyadj
  have hxpos : 0 < x := lt_of_lt_of_le (radixConvexDiffBlock_pos hk₁ (by omega) hwD) hwx
  obtain ⟨kx, hkx, jx, hjx, hxe⟩ := exists_radixConvexDiff_of_mem_sub_pos (hSA hxS) hxpos
  rcases mem_Icc.mp hkx with ⟨hkx1, hkxn⟩
  have hkx_lt : kx < k₂ := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact absurd (min'_le _ x (mem_inter.mpr ⟨hxS, mem_radixConvexDiffBlock_iff.mpr
        ⟨jx, hjx, hxe⟩⟩)) (not_le.mpr hxm)
    · have hlt' := radixConvexDiffBlock_lt_of_lt (by omega) hgt hkxn hmD
        (mem_radixConvexDiffBlock_iff.mpr ⟨jx, hjx, hxe⟩)
      linarith
  have hx_le : x ≤ radixConvexDiff n kx (n - kx) :=
    hxe ▸ (radixConvexDiff_strictMono (n := n) (by omega) hkx1).monotone (mem_Icc.mp hjx).2
  rcases mem_radixConvexDiffBlock_iff.mp hmD with ⟨jm, hjm, hme⟩
  rcases mem_radixConvexDiffBlock_iff.mp hzD with ⟨jz, hjz, hze⟩
  have hm_ge : radixConvexDiff n k₂ 1 ≤ m := by
    dsimp only [m]; rw [← hme]
    exact (radixConvexDiff_strictMono (n := n) (k := k₂) (by omega) (by omega)).monotone
      (mem_Icc.mp hjm).1
  have hz_le : z ≤ radixConvexDiff n k₂ (n - k₂) :=
    hze ▸ (radixConvexDiff_strictMono (n := n) (k := k₂) (by omega) (by omega)).monotone
      (mem_Icc.mp hjz).2
  have hgap := radixConvexDiff_block_gap_gt hkx1 hkx_lt hk₂
  have hdiam := radixConvexDiff_block_diam_le (n := n) (k := k₂) (by omega) hk₂
  have hpow : (2 * n : ℝ) ^ (n - 1) ≤ (2 * n : ℝ) ^ n :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 2 * n by omega)) (Nat.sub_le n 1)
  linarith

/-- At most one block `Finset.radixConvexDiffBlock n k` (`1 ≤ k ≤ n - 1`) contains two or more
elements of an additively convex subset `S ⊆ radixConvexSet n - radixConvexSet n`. -/
theorem radixConvex_at_most_one_multiblock {n : ℕ} {S : Finset ℝ}
    (hSA : S ⊆ radixConvexSet n - radixConvexSet n) (hS : S.IsAddConvex) :
    #{k ∈ Finset.Icc 1 (n - 1) | 2 ≤ #(S ∩ radixConvexDiffBlock n k)} ≤ 1 := by
  refine card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
  rcases mem_filter.mp hk₁ with ⟨hk₁I, hk₁c⟩; rcases mem_filter.mp hk₂ with ⟨hk₂I, hk₂c⟩
  rcases mem_Icc.mp hk₁I with ⟨h1l, h1u⟩; rcases mem_Icc.mp hk₂I with ⟨h2l, h2u⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [radixConvex_inter_block_eq_empty_of_lt hSA hS h1l hlt h2u hk₂c] at hk₁c; simp at hk₁c
  · rw [radixConvex_inter_block_eq_empty_of_lt hSA hS h2l hgt h1u hk₁c] at hk₂c; simp at hk₂c

private lemma radixConvexIndexSet_consec_spec {n : ℕ} {S : Finset ℝ}
    {i : ℕ} (hi : i + 1 < #(radixConvexIndexSet n S)) :
    ∃ k₁ k₂ : ℕ, k₁ ∈ Finset.Icc 1 (n - 1) ∧ k₂ ∈ Finset.Icc 1 (n - 1) ∧ k₁ < k₂ ∧
      (S ∩ radixConvexDiffBlock n k₁).Nonempty ∧ (S ∩ radixConvexDiffBlock n k₂).Nonempty ∧
      (radixConvexIndexSet n S).orderEmbOfFin rfl ⟨i, by omega⟩ = (k₁ : ℤ) ∧
      (radixConvexIndexSet n S).orderEmbOfFin rfl ⟨i + 1, hi⟩ = (k₂ : ℤ) ∧
      ∀ k ∈ Finset.Icc 1 (n - 1), k₁ < k → k < k₂ → S ∩ radixConvexDiffBlock n k = ∅ := by
  set K := radixConvexIndexSet n S
  let e := K.orderEmbOfFin rfl
  obtain ⟨k₁, hk₁, hne₁, heq₁⟩ :=
    mem_radixConvexIndexSet_iff.mp (orderEmbOfFin_mem K rfl ⟨i, by omega⟩)
  obtain ⟨k₂, hk₂, hne₂, heq₂⟩ :=
    mem_radixConvexIndexSet_iff.mp (orderEmbOfFin_mem K rfl ⟨i + 1, hi⟩)
  have hlt : k₁ < k₂ := by
    have : (k₁ : ℤ) < (k₂ : ℤ) := by
      rw [heq₁, heq₂]; exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    exact_mod_cast this
  refine ⟨k₁, k₂, hk₁, hk₂, hlt, hne₁, hne₂, heq₁.symm, heq₂.symm, fun k hk h1 h2 ↦ ?_⟩
  by_contra hne
  have hkmem : (k : ℤ) ∈ K :=
    mem_radixConvexIndexSet_iff.mpr ⟨k, hk, nonempty_iff_ne_empty.mpr hne, rfl⟩
  obtain ⟨r, hr⟩ := exists_orderEmbOfFin_eq' hkmem
  have hr1 : i < r.1 :=
    e.lt_iff_lt.mp (by change e ⟨i, by omega⟩ < e r; rw [← heq₁, hr]; exact_mod_cast h1)
  have hr2 : r.1 < i + 1 :=
    e.lt_iff_lt.mp (by change e r < e ⟨i + 1, hi⟩; rw [hr, ← heq₂]; exact_mod_cast h2)
  omega

private lemma no_mem_between_consec_blocks {n k₁ k₂ : ℕ} {S : Finset ℝ}
    (hSA : S ⊆ radixConvexSet n - radixConvexSet n) (hS : S.IsAddConvex)
    (hk₁ : k₁ ∈ Finset.Icc 1 (n - 1)) (hk₂ : k₂ ∈ Finset.Icc 1 (n - 1)) (hlt : k₁ < k₂)
    (hne₁ : (S ∩ radixConvexDiffBlock n k₁).Nonempty)
    (hne₂ : (S ∩ radixConvexDiffBlock n k₂).Nonempty)
    (hgap : ∀ k ∈ Finset.Icc 1 (n - 1), k₁ < k → k < k₂ → S ∩ radixConvexDiffBlock n k = ∅)
    {x y : ℝ} (hx : x = (S ∩ radixConvexDiffBlock n k₁).max' hne₁)
    (hy : y ∈ S ∩ radixConvexDiffBlock n k₂) :
    x < y ∧ ∀ u ∈ S, ¬ (x < u ∧ u < y) := by
  rcases mem_Icc.mp hk₁ with ⟨h1l, h1u⟩; rcases mem_Icc.mp hk₂ with ⟨h2l, h2u⟩
  have hx_mem : x ∈ S ∩ radixConvexDiffBlock n k₁ := hx ▸ max'_mem _ hne₁
  have hxy : x < y :=
    radixConvexDiffBlock_lt_of_lt h1l hlt h2u (mem_inter.mp hx_mem).2 (mem_inter.mp hy).2
  have hcard₂ : #(S ∩ radixConvexDiffBlock n k₂) ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact hne₁.ne_empty (radixConvex_inter_block_eq_empty_of_lt hSA hS h1l hlt h2u hgt)
  refine ⟨hxy, fun u huS ⟨hxu, huy⟩ ↦ ?_⟩
  have hupos : 0 < u := lt_trans (radixConvexDiffBlock_pos h1l h1u (mem_inter.mp hx_mem).2) hxu
  obtain ⟨ku, hku, ju, hju, hue⟩ := exists_radixConvexDiff_of_mem_sub_pos (hSA huS) hupos
  have huD : u ∈ radixConvexDiffBlock n ku := mem_radixConvexDiffBlock_iff.mpr ⟨ju, hju, hue⟩
  rcases mem_Icc.mp hku with ⟨hul, huu⟩
  rcases lt_trichotomy ku k₁ with hlt1 | rfl | hgt1
  · exact absurd (radixConvexDiffBlock_lt_of_lt hul hlt1 h1u huD (mem_inter.mp hx_mem).2)
      (not_lt.mpr hxu.le)
  · have hle := le_max' (S ∩ radixConvexDiffBlock n ku) u (mem_inter.mpr ⟨huS, huD⟩)
    rw [← hx] at hle; linarith
  · rcases lt_trichotomy ku k₂ with hlt2 | rfl | hgt2
    · exact notMem_empty u ((hgap ku hku hgt1 hlt2) ▸ mem_inter.mpr ⟨huS, huD⟩)
    · have heq : u = y := card_le_one.mp hcard₂ u (mem_inter.mpr ⟨huS, huD⟩) y hy
      linarith
    · exact absurd (radixConvexDiffBlock_lt_of_lt h2l hgt2 huu (mem_inter.mp hy).2 huD)
        (not_lt.mpr huy.le)

/-- For any additively convex subset `S ⊆ radixConvexSet n - radixConvexSet n`, its block
indexing set `Finset.radixConvexIndexSet n S` is weakly additively convex. -/
theorem radixConvex_isWeaklyAddConvex_indexSet {n : ℕ} {S : Finset ℝ}
    (hSA : S ⊆ radixConvexSet n - radixConvexSet n) (hS : S.IsAddConvex) :
    IsWeaklyAddConvex (radixConvexIndexSet n S) := by
  rw [isWeaklyAddConvex_iff]; intro i hi; by_contra hnot; push Not at hnot
  obtain ⟨k₁, k₂, hk₁, hk₂, hlt12, hne₁, hne₂, heq₁, heq₂, hgap12⟩ :=
    radixConvexIndexSet_consec_spec (n := n) (S := S) (i := i) (by omega)
  obtain ⟨k₂', k₃, _, hk₃, hlt23, _, hne₃, heq₂', heq₃, hgap23⟩ :=
    radixConvexIndexSet_consec_spec (n := n) (S := S) (i := i + 1) hi
  have hk₂_eq : k₂ = k₂' := by exact_mod_cast heq₂.symm.trans heq₂'
  subst hk₂_eq; rw [heq₁, heq₂, heq₃] at hnot
  have hk_ineq : (1 : ℝ) ≤ 2 * (k₂ : ℝ) - (k₁ : ℝ) - (k₃ : ℝ) := by
    have : (k₁ : ℤ) + (k₃ : ℤ) + 1 ≤ 2 * (k₂ : ℤ) := by omega
    have hreal : ((k₁ : ℤ) + (k₃ : ℤ) + 1 : ℝ) ≤ (2 * (k₂ : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at hreal; linarith
  rcases mem_Icc.mp hk₁ with ⟨h1l, h1u⟩
  rcases mem_Icc.mp hk₂ with ⟨h2l, h2u⟩
  rcases mem_Icc.mp hk₃ with ⟨h3l, h3u⟩
  let x := (S ∩ radixConvexDiffBlock n k₁).max' hne₁
  let y := (S ∩ radixConvexDiffBlock n k₂).max' hne₂
  let z := (S ∩ radixConvexDiffBlock n k₃).max' hne₃
  have hx_mem := max'_mem _ hne₁; have hy_mem := max'_mem _ hne₂; have hz_mem := max'_mem _ hne₃
  obtain ⟨hxy, hadj12⟩ :=
    no_mem_between_consec_blocks hSA hS hk₁ hk₂ hlt12 hne₁ hne₂ hgap12 rfl hy_mem
  obtain ⟨hyz, hadj23⟩ :=
    no_mem_between_consec_blocks hSA hS hk₂ hk₃ hlt23 hne₂ hne₃ hgap23 rfl hz_mem
  have hconv : y - x < z - y :=
    orderEmbOfFin_adj_sub_lt hS (mem_inter.mp hx_mem).1 (mem_inter.mp hy_mem).1
      (mem_inter.mp hz_mem).1 hxy hyz hadj12 hadj23
  rcases mem_radixConvexDiffBlock_iff.mp (mem_inter.mp hx_mem).2 with ⟨j₁, hj₁, hxe⟩
  rcases mem_radixConvexDiffBlock_iff.mp (mem_inter.mp hy_mem).2 with ⟨j₂, hj₂, hye⟩
  rcases mem_radixConvexDiffBlock_iff.mp (mem_inter.mp hz_mem).2 with ⟨j₃, hj₃, hze⟩
  have hy_low := hye ▸ radixConvexDiff_lower_gt (n := n) (k := k₂) (j := j₂) (by omega)
    (by omega) (mem_Icc.mp hj₂).1
  have hx_up := hxe ▸ radixConvexDiff_upper_le (n := n) (k := k₁) (j := j₁) h1l
    (mem_Icc.mp hj₁).1 (by have := (mem_Icc.mp hj₁).2; omega)
  have hz_up := hze ▸ radixConvexDiff_upper_le (n := n) (k := k₃) (j := j₃) h3l
    (mem_Icc.mp hj₃).1 (by have := (mem_Icc.mp hj₃).2; omega)
  have htail := radixConvex_geom_tail_le (n := n) (by omega) 2
  have hcomb : (2 * (k₂ : ℝ) - (k₁ : ℝ) - (k₃ : ℝ)) *
      ((2 * n : ℝ) ^ n + (2 * n : ℝ) ^ (n - 1)) <
      ((k₃ : ℝ) + (k₁ : ℝ)) * ∑ r ∈ Finset.Icc 2 (n - 1), (2 * n : ℝ) ^ (n - r) := by linarith
  have hleft : (2 * n : ℝ) ^ n <
      ((k₃ : ℝ) + (k₁ : ℝ)) * ∑ r ∈ Finset.Icc 2 (n - 1), (2 * n : ℝ) ^ (n - r) := by
    have hnn : (0 : ℝ) ≤ (2 * n : ℝ) ^ n + (2 * n : ℝ) ^ (n - 1) := by positivity
    have hpow_nn : (0 : ℝ) ≤ (2 * n : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hk_sum : (k₃ : ℝ) + (k₁ : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (show k₃ + k₁ ≤ 2 * n by omega)
  have hpow1 : (2 * n : ℝ) ^ (n - 1) = (2 * n : ℝ) * (2 * n : ℝ) ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have hpow2 : (2 * n : ℝ) ^ n = (2 * n : ℝ) * (2 * n : ℝ) ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  have hright : ((k₃ : ℝ) + (k₁ : ℝ)) * ∑ r ∈ Finset.Icc 2 (n - 1), (2 * n : ℝ) ^ (n - r) ≤
      (2 * n : ℝ) ^ n := by
    calc ((k₃ : ℝ) + (k₁ : ℝ)) * ∑ r ∈ Finset.Icc 2 (n - 1), (2 * n : ℝ) ^ (n - r)
        ≤ ((k₃ : ℝ) + (k₁ : ℝ)) * (2 * (2 * n : ℝ) ^ (n - 2)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ (2 * (n : ℝ)) * (2 * (2 * n : ℝ) ^ (n - 2)) :=
          mul_le_mul_of_nonneg_right hk_sum (by positivity)
      _ = 2 * (2 * n : ℝ) ^ (n - 1) := by rw [hpow1]; ring
      _ ≤ (2 * n : ℝ) * (2 * n : ℝ) ^ (n - 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ 2 * n by omega)) (by positivity)
      _ = (2 * n : ℝ) ^ n := hpow2.symm
  linarith

/-- Every block `Finset.radixConvexDiffBlock n k` (`k ∈ {1, ..., n - 1}`) contains at most two
elements of any additively convex subset `S ⊆ radixConvexSet n - radixConvexSet n`. -/
theorem radixConvex_card_inter_block_le_two {n k : ℕ} {S : Finset ℝ}
    (hSA : S ⊆ radixConvexSet n - radixConvexSet n) (hS : S.IsAddConvex)
    (hk : k ∈ Finset.Icc 1 (n - 1)) :
    #(S ∩ radixConvexDiffBlock n k) ≤ 2 := by
  by_contra hgt; push Not at hgt
  rcases mem_Icc.mp hk with ⟨hk1, hkn⟩
  set T := S ∩ radixConvexDiffBlock n k
  have hTconv : T.IsAddConvex := by
    refine IsAddConvex.of_subset_ordConnected hS inter_subset_left fun x hx y hy z hz hxz hzy ↦ ?_
    have hzpos : 0 < z := lt_of_lt_of_le (radixConvexDiffBlock_pos hk1 hkn (mem_inter.mp hx).2) hxz
    obtain ⟨kz, hkz, jz, hjz, hze⟩ := exists_radixConvexDiff_of_mem_sub_pos (hSA hz) hzpos
    have hzD : z ∈ radixConvexDiffBlock n kz := mem_radixConvexDiffBlock_iff.mpr ⟨jz, hjz, hze⟩
    rcases mem_Icc.mp hkz with ⟨hzl, hzu⟩
    rcases lt_trichotomy kz k with hlt | rfl | hgt'
    · exact absurd (radixConvexDiffBlock_lt_of_lt hzl hlt hkn hzD (mem_inter.mp hx).2)
        (not_lt.mpr hxz)
    · exact mem_inter.mpr ⟨hz, hzD⟩
    · exact absurd (radixConvexDiffBlock_lt_of_lt hk1 hgt' hzu (mem_inter.mp hy).2 hzD)
        (not_lt.mpr hzy)
  have hstep := (isAddConvex_iff.mp hTconv) 0 (by omega)
  let e := T.orderEmbOfFin rfl
  obtain ⟨i₁, hi₁, h1e⟩ := mem_radixConvexDiffBlock_iff.mp
    (mem_inter.mp (orderEmbOfFin_mem T rfl ⟨0, by omega⟩)).2
  obtain ⟨i₂, hi₂, h2e⟩ := mem_radixConvexDiffBlock_iff.mp
    (mem_inter.mp (orderEmbOfFin_mem T rfl ⟨1, by omega⟩)).2
  obtain ⟨i₃, hi₃, h3e⟩ := mem_radixConvexDiffBlock_iff.mp
    (mem_inter.mp (orderEmbOfFin_mem T rfl ⟨2, hgt⟩)).2
  rcases mem_Icc.mp hi₁ with ⟨hi₁l, hi₁u⟩
  rcases mem_Icc.mp hi₂ with ⟨hi₂l, hi₂u⟩
  rcases mem_Icc.mp hi₃ with ⟨hi₃l, hi₃u⟩
  have hlt12 : i₁ < i₂ := (radixConvexDiff_strictMono (n := n) (by omega) hk1).lt_iff_lt.mp <| by
    rw [h1e, h2e]; exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hlt23 : i₂ < i₃ := (radixConvexDiff_strictMono (n := n) (by omega) hk1).lt_iff_lt.mp <| by
    rw [h2e, h3e]; exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hconv : radixConvexDiff n k i₂ - radixConvexDiff n k i₁ <
      radixConvexDiff n k i₃ - radixConvexDiff n k i₂ := by
    rw [h1e, h2e, h3e]; exact hstep
  have hlow : (2 * n : ℝ) ^ (n - i₂) ≤ radixConvexDiff n k i₂ - radixConvexDiff n k i₁ := by
    have hmon := (radixConvexDiff_strictMono (n := n) (by omega) hk1).monotone
      (show i₁ ≤ i₂ - 1 by omega)
    have hstep' := radixConvexDiff_succ_sub n k (i₂ - 1)
    rw [show i₂ - 1 + 1 = i₂ by omega] at hstep'
    have hterm : (2 * n : ℝ) ^ (n - i₂) ≤
        ∑ s ∈ Finset.range k, (2 * n : ℝ) ^ (n - (i₂ + s)) := by
      simpa using single_le_sum (f := fun s ↦ (2 * n : ℝ) ^ (n - (i₂ + s)))
        (fun _ _ ↦ by positivity) (mem_range.mpr hk1)
    linarith
  have hup : radixConvexDiff n k i₃ - radixConvexDiff n k i₂ < (2 * n : ℝ) ^ (n - i₂) := by
    have hmon := (radixConvexDiff_strictMono (n := n) (by omega) hk1).monotone hi₃u
    have hdiff_le : radixConvexDiff n k (n - k) - radixConvexDiff n k i₂ ≤
        (k : ℝ) * ∑ r ∈ Finset.Icc (i₂ + 1) (n - 1), (2 * n : ℝ) ^ (n - r) := by
      rw [radixConvexDiff_eq_sum_range (show (n - k) + k ≤ n by omega),
        radixConvexDiff_eq_sum_range (show i₂ + k ≤ n by omega), ← sum_sub_distrib,
        sum_range_split (by omega) (show i₂ + 1 ≤ n by omega)]
      have hzero : ∑ r ∈ Finset.range (i₂ + 1),
          (((min k (n - k + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) -
            ((min k (i₂ + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r)) = 0 := by
        refine sum_eq_zero fun r hr ↦ ?_
        have hri : r < i₂ + 1 := mem_range.mp hr
        rw [show min k (n - k + k - r) = k by omega, show min k (i₂ + k - r) = k by omega,
          sub_self]
      rw [hzero, zero_add, mul_sum]
      refine sum_le_sum fun r _ ↦ ?_
      have h1 : ((min k (n - k + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) ≤
          (k : ℝ) * (2 * n : ℝ) ^ (n - r) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_left _ _) (by positivity)
      have h2 : (0 : ℝ) ≤ ((min k (i₂ + k - r) : ℕ) : ℝ) * (2 * n : ℝ) ^ (n - r) := by positivity
      linarith
    have htail_lt := radixConvex_tail_mul_lt (n := n) (c := k) (a := i₂ + 1) (by omega)
      (by omega) (by omega) (by omega)
    rw [show i₂ + 1 - 1 = i₂ by omega] at htail_lt
    linarith
  linarith

private lemma radixConvex_ap_diff_eq {n k t j₁ j₂ j₃ : ℕ}
    (hj₁ : j₁ + k ≤ n) (hj₂ : j₂ + (k + t) ≤ n) (hj₃ : j₃ + (k + 2 * t) ≤ n) :
    (radixConvexDiff n (k + t) j₂ - radixConvexDiff n k j₁) -
      (radixConvexDiff n (k + 2 * t) j₃ - radixConvexDiff n (k + t) j₂) =
      ∑ r ∈ Finset.range n,
        (((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ) - ((min k (j₁ + k - r) : ℕ) : ℝ) -
          (((min (k + 2 * t) (j₃ + (k + 2 * t) - r) : ℕ) : ℝ) -
            ((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ))) * (2 * n : ℝ) ^ (n - r) := by
  rw [radixConvexDiff_eq_sum_range hj₁, radixConvexDiff_eq_sum_range hj₂,
    radixConvexDiff_eq_sum_range hj₃, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ ↦ by ring

private lemma radixConvex_ap_step_contra_lt {n k t j₁ j₂ j₃ : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hkt : k + 2 * t ≤ n - 1)
    (hj₁ : j₁ + k ≤ n) (hj₂ : j₂ + (k + t) ≤ n) (hj₃ : j₃ + (k + 2 * t) ≤ n)
    (hlt : j₁ < j₂) :
    radixConvexDiff n (k + 2 * t) j₃ - radixConvexDiff n (k + t) j₂ <
      radixConvexDiff n (k + t) j₂ - radixConvexDiff n k j₁ := by
  have hpos : 0 < (radixConvexDiff n (k + t) j₂ - radixConvexDiff n k j₁) -
      (radixConvexDiff n (k + 2 * t) j₃ - radixConvexDiff n (k + t) j₂) := by
    rw [radixConvex_ap_diff_eq hj₁ hj₂ hj₃, sum_range_split_at (show j₁ + 1 < n by omega)]
    have hpre : 0 ≤ ∑ r ∈ Finset.range (j₁ + 1),
        (((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ) - ((min k (j₁ + k - r) : ℕ) : ℝ) -
          (((min (k + 2 * t) (j₃ + (k + 2 * t) - r) : ℕ) : ℝ) -
            ((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ))) * (2 * n : ℝ) ^ (n - r) := by
      refine sum_nonneg fun r hr ↦ mul_nonneg ?_ (by positivity)
      have hrj : r < j₁ + 1 := mem_range.mp hr
      rw [show min (k + t) (j₂ + (k + t) - r) = k + t by omega,
        show min k (j₁ + k - r) = k by omega]
      have hle : ((min (k + 2 * t) (j₃ + (k + 2 * t) - r) : ℕ) : ℝ) ≤ ((k + 2 * t : ℕ) : ℝ) := by
        exact_mod_cast Nat.min_le_left _ _
      push_cast at hle ⊢; linarith
    have hmid : (2 * n : ℝ) ^ (n - (j₁ + 1)) ≤
        (((min (k + t) (j₂ + (k + t) - (j₁ + 1)) : ℕ) : ℝ) -
            ((min k (j₁ + k - (j₁ + 1)) : ℕ) : ℝ) -
          (((min (k + 2 * t) (j₃ + (k + 2 * t) - (j₁ + 1)) : ℕ) : ℝ) -
            ((min (k + t) (j₂ + (k + t) - (j₁ + 1)) : ℕ) : ℝ))) *
          (2 * n : ℝ) ^ (n - (j₁ + 1)) := by
      rw [show min (k + t) (j₂ + (k + t) - (j₁ + 1)) = k + t by omega,
        show min k (j₁ + k - (j₁ + 1)) = k - 1 by omega]
      have hle : ((min (k + 2 * t) (j₃ + (k + 2 * t) - (j₁ + 1)) : ℕ) : ℝ) ≤
          ((k + 2 * t : ℕ) : ℝ) := by exact_mod_cast Nat.min_le_left _ _
      have hcoeff : (1 : ℝ) ≤ ((k + t : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) -
          (((min (k + 2 * t) (j₃ + (k + 2 * t) - (j₁ + 1)) : ℕ) : ℝ) - ((k + t : ℕ) : ℝ)) := by
        rw [Nat.cast_sub hk]; push_cast at hle ⊢; linarith
      calc (2 * n : ℝ) ^ (n - (j₁ + 1)) = 1 * (2 * n : ℝ) ^ (n - (j₁ + 1)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hpost : -(((k + 2 * t : ℕ) : ℝ) *
        ∑ r ∈ Finset.Icc (j₁ + 2) (n - 1), (2 * n : ℝ) ^ (n - r)) ≤
        ∑ r ∈ Finset.Icc (j₁ + 2) (n - 1),
          (((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ) - ((min k (j₁ + k - r) : ℕ) : ℝ) -
            (((min (k + 2 * t) (j₃ + (k + 2 * t) - r) : ℕ) : ℝ) -
              ((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ))) * (2 * n : ℝ) ^ (n - r) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun r _ ↦ by
        rw [← neg_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc1 : ((min k (j₁ + k - r) : ℕ) : ℝ) ≤
            ((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ) := by
          exact_mod_cast (show min k (j₁ + k - r) ≤ min (k + t) (j₂ + (k + t) - r) by omega)
        have hc2 : ((min (k + 2 * t) (j₃ + (k + 2 * t) - r) : ℕ) : ℝ) ≤
            ((k + 2 * t : ℕ) : ℝ) := by exact_mod_cast Nat.min_le_left _ _
        have hc3 : (0 : ℝ) ≤ ((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ) := by positivity
        linarith
    have hbound := radixConvex_tail_mul_lt (n := n) (c := k + 2 * t) (a := j₁ + 2)
      (by omega) (by omega) (by omega) (by omega)
    rw [show j₁ + 2 - 1 = j₁ + 1 by omega] at hbound
    linarith
  linarith

private lemma radixConvex_ap_step_contra_gt {n k t j₁ j₂ j₃ : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hj₁ : j₁ + k ≤ n) (hj₂ : j₂ + (k + t) ≤ n) (hj₃ : j₃ + (k + 2 * t) ≤ n)
    (h21 : j₂ < j₁) (h32 : j₃ < j₂) :
    radixConvexDiff n (k + 2 * t) j₃ - radixConvexDiff n (k + t) j₂ <
      radixConvexDiff n (k + t) j₂ - radixConvexDiff n k j₁ := by
  have hpos : 0 < (radixConvexDiff n (k + t) j₂ - radixConvexDiff n k j₁) -
      (radixConvexDiff n (k + 2 * t) j₃ - radixConvexDiff n (k + t) j₂) := by
    rw [radixConvex_ap_diff_eq hj₁ hj₂ hj₃, sum_range_split_at (show j₃ + 1 < n by omega)]
    have hpre : ∑ r ∈ Finset.range (j₃ + 1),
        (((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ) - ((min k (j₁ + k - r) : ℕ) : ℝ) -
          (((min (k + 2 * t) (j₃ + (k + 2 * t) - r) : ℕ) : ℝ) -
            ((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ))) * (2 * n : ℝ) ^ (n - r) = 0 := by
      refine sum_eq_zero fun r hr ↦ ?_
      have hrj : r < j₃ + 1 := mem_range.mp hr
      rw [show min (k + t) (j₂ + (k + t) - r) = k + t by omega,
        show min k (j₁ + k - r) = k by omega,
        show min (k + 2 * t) (j₃ + (k + 2 * t) - r) = k + 2 * t by omega]
      push_cast; ring
    have hmid : (((min (k + t) (j₂ + (k + t) - (j₃ + 1)) : ℕ) : ℝ) -
          ((min k (j₁ + k - (j₃ + 1)) : ℕ) : ℝ) -
        (((min (k + 2 * t) (j₃ + (k + 2 * t) - (j₃ + 1)) : ℕ) : ℝ) -
          ((min (k + t) (j₂ + (k + t) - (j₃ + 1)) : ℕ) : ℝ))) *
        (2 * n : ℝ) ^ (n - (j₃ + 1)) = (2 * n : ℝ) ^ (n - (j₃ + 1)) := by
      rw [show min (k + t) (j₂ + (k + t) - (j₃ + 1)) = k + t by omega,
        show min k (j₁ + k - (j₃ + 1)) = k by omega,
        show min (k + 2 * t) (j₃ + (k + 2 * t) - (j₃ + 1)) = k + 2 * t - 1 by omega,
        Nat.cast_sub (show 1 ≤ k + 2 * t by omega)]
      push_cast; ring
    have hpost : -(((k + t - 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.Icc (j₃ + 2) (n - 1), (2 * n : ℝ) ^ (n - r)) ≤
        ∑ r ∈ Finset.Icc (j₃ + 2) (n - 1),
          (((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ) - ((min k (j₁ + k - r) : ℕ) : ℝ) -
            (((min (k + 2 * t) (j₃ + (k + 2 * t) - r) : ℕ) : ℝ) -
              ((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ))) * (2 * n : ℝ) ^ (n - r) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun r hr ↦ ?_
      have hr2 : j₃ + 2 ≤ r := (mem_Icc.mp hr).1
      rw [← neg_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hc1 : (0 : ℝ) ≤ ((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ) := by positivity
      have hc2 : ((min k (j₁ + k - r) : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast Nat.min_le_left _ _
      have hc3 : ((min (k + 2 * t) (j₃ + (k + 2 * t) - r) : ℕ) : ℝ) ≤
          ((min (k + t) (j₂ + (k + t) - r) : ℕ) : ℝ) + ((t - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show min (k + 2 * t) (j₃ + (k + 2 * t) - r) ≤
          min (k + t) (j₂ + (k + t) - r) + (t - 1) by omega)
      have hkt1 : ((k + t - 1 : ℕ) : ℝ) = (k : ℝ) + ((t - 1 : ℕ) : ℝ) := by
        rw [show k + t - 1 = k + (t - 1) by omega]; push_cast; rfl
      rw [hkt1]; linarith
    have hbound := radixConvex_tail_mul_lt (n := n) (c := k + t - 1) (a := j₃ + 2)
      (by omega) (by omega) (by omega) (by omega)
    rw [show j₃ + 2 - 1 = j₃ + 1 by omega] at hbound
    rw [hpre, zero_add, hmid]; linarith
  linarith

/-- If `M` is a pair matching on `Finset.radixConvexSet n` with additively convex restricted
difference set `matchingDiff M`, then `Finset.radixConvexIndexSet n (matchingDiff M)` contains
no four consecutive terms in arithmetic progression. -/
theorem radixConvex_not_hasFourConsecAP_indexSet {n : ℕ} {M : Finset (ℝ × ℝ)}
    (hM : IsPairMatching (radixConvexSet n) M) (hS : (matchingDiff M).IsAddConvex) :
    ¬ HasFourConsecAP (radixConvexIndexSet n (matchingDiff M)) := by
  set S := matchingDiff M
  have hSA : S ⊆ radixConvexSet n - radixConvexSet n := matchingDiff_subset_sub hM.1
  intro hAP; rcases hasFourConsecAP_iff.mp hAP with ⟨i, hi, hap1, hap2⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, hlt12, hne₁, hne₂, heq₁, heq₂, hgap12⟩ :=
    radixConvexIndexSet_consec_spec (n := n) (S := S) (i := i) (by omega)
  obtain ⟨k₂', k₃, _, hk₃, hlt23, _, hne₃, heq₂', heq₃, hgap23⟩ :=
    radixConvexIndexSet_consec_spec (n := n) (S := S) (i := i + 1) (by omega)
  obtain ⟨k₃', k₄, _, hk₄, hlt34, _, hne₄, heq₃', heq₄, hgap34⟩ :=
    radixConvexIndexSet_consec_spec (n := n) (S := S) (i := i + 2) hi
  have hk₂_eq : k₂ = k₂' := by exact_mod_cast heq₂.symm.trans heq₂'
  have hk₃_eq : k₃ = k₃' := by exact_mod_cast heq₃.symm.trans heq₃'
  subst hk₂_eq; subst hk₃_eq
  rw [heq₁, heq₂, heq₃] at hap1; rw [heq₂, heq₃, heq₄] at hap2
  let t : ℕ := k₂ - k₁
  have ht : 1 ≤ t := by omega
  have hk₂_val : k₂ = k₁ + t := by omega
  have hk₃_val : k₃ = k₁ + 2 * t := by omega
  have hk₄_val : k₄ = k₁ + 3 * t := by omega
  let x₁ := (S ∩ radixConvexDiffBlock n k₁).max' hne₁
  let x₂ := (S ∩ radixConvexDiffBlock n k₂).max' hne₂
  let x₃ := (S ∩ radixConvexDiffBlock n k₃).max' hne₃
  let x₄ := (S ∩ radixConvexDiffBlock n k₄).max' hne₄
  have hx₁ := max'_mem _ hne₁; have hx₂ := max'_mem _ hne₂
  have hx₃ := max'_mem _ hne₃; have hx₄ := max'_mem _ hne₄
  obtain ⟨h12, hadj12⟩ :=
    no_mem_between_consec_blocks hSA hS hk₁ hk₂ hlt12 hne₁ hne₂ hgap12 rfl hx₂
  obtain ⟨h23, hadj23⟩ :=
    no_mem_between_consec_blocks hSA hS hk₂ hk₃ hlt23 hne₂ hne₃ hgap23 rfl hx₃
  obtain ⟨h34, hadj34⟩ :=
    no_mem_between_consec_blocks hSA hS hk₃ hk₄ hlt34 hne₃ hne₄ hgap34 rfl hx₄
  have he12 : x₂ - x₁ < x₃ - x₂ :=
    orderEmbOfFin_adj_sub_lt hS (mem_inter.mp hx₁).1 (mem_inter.mp hx₂).1
      (mem_inter.mp hx₃).1 h12 h23 hadj12 hadj23
  have he23 : x₃ - x₂ < x₄ - x₃ :=
    orderEmbOfFin_adj_sub_lt hS (mem_inter.mp hx₂).1 (mem_inter.mp hx₃).1
      (mem_inter.mp hx₄).1 h23 h34 hadj23 hadj34
  rcases mem_radixConvexDiffBlock_iff.mp (mem_inter.mp hx₁).2 with ⟨j₁, hj₁, hj₁e⟩
  rcases mem_radixConvexDiffBlock_iff.mp (mem_inter.mp hx₂).2 with ⟨j₂, hj₂, hj₂e⟩
  rcases mem_radixConvexDiffBlock_iff.mp (mem_inter.mp hx₃).2 with ⟨j₃, hj₃, hj₃e⟩
  rcases mem_radixConvexDiffBlock_iff.mp (mem_inter.mp hx₄).2 with ⟨j₄, hj₄, hj₄e⟩
  rcases mem_Icc.mp hk₁ with ⟨hk₁l, _⟩; rcases mem_Icc.mp hk₄ with ⟨_, hk₄u⟩
  rcases mem_Icc.mp hj₁ with ⟨_, hj₁u⟩; rcases mem_Icc.mp hj₂ with ⟨_, hj₂u⟩
  rcases mem_Icc.mp hj₃ with ⟨_, hj₃u⟩; rcases mem_Icc.mp hj₄ with ⟨_, hj₄u⟩
  have hpair_mem : ∀ {k j : ℕ}, k ∈ Finset.Icc 1 (n - 1) → j ∈ Finset.Icc 1 (n - k) →
      radixConvexDiff n k j ∈ S → (radixConvexElem n (j + k), radixConvexElem n j) ∈ M := by
    intro k j hk hj hmem
    rcases mem_matchingDiff_iff.mp hmem with ⟨p, hpM, hpeq⟩
    rcases mem_product.mp (hM.1 hpM) with ⟨hp1, hp2⟩
    rcases mem_radixConvexSet_iff.mp hp1 with ⟨u, hu, hpu⟩
    rcases mem_radixConvexSet_iff.mp hp2 with ⟨v, hv, hpv⟩
    rcases mem_Icc.mp hk with ⟨hkl, hku⟩
    rcases mem_Icc.mp hu with ⟨hu1, hun⟩; rcases mem_Icc.mp hv with ⟨hv1, hvn⟩
    have hpos : 0 < radixConvexElem n u - radixConvexElem n v := by
      rw [hpu, hpv, hpeq]; exact radixConvexDiff_pos (by omega) hkl j
    have hvu : v < u :=
      (radixConvexElem_strictMono (n := n) (by omega)).lt_iff_lt.mp (sub_pos.mp hpos)
    have hdiff : radixConvexDiff n (u - v) v = radixConvexDiff n k j := by
      rw [radixConvexDiff_def, show v + (u - v) = u by omega, hpu, hpv, hpeq]
    obtain ⟨hk_eq, hj_eq⟩ := radixConvexDiff_inj
      (mem_Icc.mpr ⟨by omega, by omega⟩) (mem_Icc.mpr ⟨hv1, by omega⟩) hk hj hdiff
    have hp_eq : p = (radixConvexElem n (j + k), radixConvexElem n j) :=
      Prod.ext (by rw [← hpu, show u = j + k by omega]) (by rw [← hpv, hj_eq])
    exact hp_eq ▸ hpM
  have hp₁ := hpair_mem hk₁ hj₁ (hj₁e.symm ▸ (mem_inter.mp hx₁).1)
  have hp₂ := hpair_mem hk₂ hj₂ (hj₂e.symm ▸ (mem_inter.mp hx₂).1)
  have hp₃ := hpair_mem hk₃ hj₃ (hj₃e.symm ▸ (mem_inter.mp hx₃).1)
  have hj12_ne : j₁ ≠ j₂ := fun heq ↦ by
    have := (radixConvexElem_strictMono (n := n) (by omega)).injective
      (congrArg Prod.fst (hM.injOn_snd hp₁ hp₂ (by simp [heq])))
    omega
  have hj23_ne : j₂ ≠ j₃ := fun heq ↦ by
    have := (radixConvexElem_strictMono (n := n) (by omega)).injective
      (congrArg Prod.fst (hM.injOn_snd hp₂ hp₃ (by simp [heq])))
    omega
  dsimp only [x₁, x₂, x₃, x₄] at he12 he23
  rw [← hj₁e, ← hj₂e, ← hj₃e, hk₂_val, hk₃_val] at he12
  rw [← hj₂e, ← hj₃e, ← hj₄e, hk₂_val, hk₃_val, hk₄_val] at he23
  have hj21 : j₂ < j₁ := by
    rcases lt_or_gt_of_ne hj12_ne with hlt | hgt
    · exact absurd (radixConvex_ap_step_contra_lt hk₁l ht (by omega)
        (by omega) (by omega) (by omega) hlt) (not_lt.mpr he12.le)
    · exact hgt
  have hj32 : j₃ < j₂ := by
    rcases lt_or_gt_of_ne hj23_ne with hlt | hgt
    · have hbad := radixConvex_ap_step_contra_lt (n := n) (k := k₁ + t) (t := t)
        (j₁ := j₂) (j₂ := j₃) (j₃ := j₄) (by omega) ht (by omega)
        (by omega) (by omega) (by omega) hlt
      rw [show k₁ + t + t = k₁ + 2 * t by omega, show k₁ + t + 2 * t = k₁ + 3 * t by omega] at hbad
      exact absurd hbad (not_lt.mpr he23.le)
    · exact hgt
  have hcontra := radixConvex_ap_step_contra_gt (n := n) hk₁l ht
    (by omega) (by omega) (by omega) hj21 hj32
  linarith

/-! ### Repaired Block Bound and Matching Upper Bound -/

/-- For any additively convex subset `S ⊆ radixConvexSet n - radixConvexSet n`, the number of
positive elements of `S` is at most `#(radixConvexIndexSet n S) + 1`. -/
theorem radixConvex_card_pos_le_indexSet_add_one {n : ℕ} {S : Finset ℝ}
    (hSA : S ⊆ radixConvexSet n - radixConvexSet n) (hS : S.IsAddConvex) :
    #{x ∈ S | 0 < x} ≤ #(radixConvexIndexSet n S) + 1 := by
  rw [radixConvex_filter_pos_eq_biUnion hSA, card_biUnion]
  swap
  · intro k₁ hk₁ k₂ hk₂ hne
    exact (radixConvexDiffBlock_disjoint hk₁ hk₂ hne).mono inter_subset_right inter_subset_right
  let K₀ := (Finset.Icc 1 (n - 1)).filter (fun k ↦ (S ∩ radixConvexDiffBlock n k).Nonempty)
  have hKcard : #(radixConvexIndexSet n S) = #K₀ := by
    rw [radixConvexIndexSet_def, card_image_of_injective _ Nat.cast_injective]
  rw [hKcard]
  have hsum_eq : ∑ k ∈ Finset.Icc 1 (n - 1), #(S ∩ radixConvexDiffBlock n k) =
      ∑ k ∈ K₀, #(S ∩ radixConvexDiffBlock n k) := by
    symm; refine sum_subset (filter_subset _ _) fun k hk hnot ↦ ?_
    have hnotne : ¬ (S ∩ radixConvexDiffBlock n k).Nonempty := by simpa [K₀, hk] using hnot
    rw [not_nonempty_iff_eq_empty.mp hnotne, card_empty]
  rw [hsum_eq]
  set P : ℕ → Prop := fun k ↦ 2 ≤ #(S ∩ radixConvexDiffBlock n k)
  set K₂ := K₀.filter P; set K₁ := K₀.filter (fun k ↦ ¬ P k)
  have hsplit : ∑ k ∈ K₀, #(S ∩ radixConvexDiffBlock n k) =
      ∑ k ∈ K₂, #(S ∩ radixConvexDiffBlock n k) + ∑ k ∈ K₁, #(S ∩ radixConvexDiffBlock n k) :=
    (sum_filter_add_sum_filter_not K₀ P (fun k ↦ #(S ∩ radixConvexDiffBlock n k))).symm
  have hcard_split : #K₂ + #K₁ = #K₀ := card_filter_add_card_filter_not P
  have hK₂_le : #K₂ ≤ 1 := by
    refine le_trans (card_le_card ?_) (radixConvex_at_most_one_multiblock hSA hS)
    intro k hk; rcases mem_filter.mp hk with ⟨hk₀, h2⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hk₀).1, h2⟩
  have hsum2 : ∑ k ∈ K₂, #(S ∩ radixConvexDiffBlock n k) ≤ 2 * #K₂ := by
    calc ∑ k ∈ K₂, #(S ∩ radixConvexDiffBlock n k)
        ≤ ∑ _k ∈ K₂, 2 := sum_le_sum fun k hk ↦
          radixConvex_card_inter_block_le_two hSA hS (mem_filter.mp (mem_filter.mp hk).1).1
      _ = 2 * #K₂ := by simp [Nat.mul_comm]
  have hsum1 : ∑ k ∈ K₁, #(S ∩ radixConvexDiffBlock n k) ≤ #K₁ := by
    calc ∑ k ∈ K₁, #(S ∩ radixConvexDiffBlock n k)
        ≤ ∑ _k ∈ K₁, 1 := sum_le_sum fun k hk ↦ by
          have := (mem_filter.mp hk).2; dsimp only [P] at this; omega
      _ = #K₁ := by simp
  omega

private lemma radixConvex_card_filter_pos_le_two_mul_sqrt_add_three {n : ℕ} {M : Finset (ℝ × ℝ)}
    (hM : IsPairMatching (radixConvexSet n) M) (hS : (matchingDiff M).IsAddConvex) :
    (#{p ∈ M | p.2 < p.1} : ℝ) ≤ 2 * Real.sqrt (n : ℝ) + 3 := by
  let S := matchingDiff M
  have hSA : S ⊆ radixConvexSet n - radixConvexSet n := matchingDiff_subset_sub hM.1
  let Mpos := {p ∈ M | p.2 < p.1}
  have hinj : Set.InjOn (fun p : ℝ × ℝ ↦ p.1 - p.2) (Mpos : Set (ℝ × ℝ)) := by
    intro p hp q hq heq
    rcases mem_filter.mp hp with ⟨hpM, hp_lt⟩; rcases mem_filter.mp hq with ⟨hqM, hq_lt⟩
    rcases mem_product.mp (hM.1 hpM) with ⟨hp1, hp2⟩
    rcases mem_product.mp (hM.1 hqM) with ⟨hq1, hq2⟩
    rcases mem_radixConvexSet_iff.mp hp1 with ⟨u₁, hu₁, hpu₁⟩
    rcases mem_radixConvexSet_iff.mp hp2 with ⟨v₁, hv₁, hpv₁⟩
    rcases mem_radixConvexSet_iff.mp hq1 with ⟨u₂, hu₂, hqu₂⟩
    rcases mem_radixConvexSet_iff.mp hq2 with ⟨v₂, hv₂, hqv₂⟩
    rcases mem_Icc.mp hu₁ with ⟨hu₁l, hu₁u⟩; rcases mem_Icc.mp hv₁ with ⟨hv₁l, hv₁u⟩
    rcases mem_Icc.mp hu₂ with ⟨hu₂l, hu₂u⟩; rcases mem_Icc.mp hv₂ with ⟨hv₂l, hv₂u⟩
    have hv₁u₁ : v₁ < u₁ := (radixConvexElem_strictMono (n := n) (by omega)).lt_iff_lt.mp
      (by rw [hpu₁, hpv₁]; exact hp_lt)
    have hv₂u₂ : v₂ < u₂ := (radixConvexElem_strictMono (n := n) (by omega)).lt_iff_lt.mp
      (by rw [hqu₂, hqv₂]; exact hq_lt)
    have hdiff : radixConvexDiff n (u₁ - v₁) v₁ = radixConvexDiff n (u₂ - v₂) v₂ := by
      rw [radixConvexDiff_def, radixConvexDiff_def, show v₁ + (u₁ - v₁) = u₁ by omega,
        show v₂ + (u₂ - v₂) = u₂ by omega, hpu₁, hpv₁, hqu₂, hqv₂]; exact heq
    obtain ⟨hk_eq, hv_eq⟩ := radixConvexDiff_inj
      (mem_Icc.mpr ⟨by omega, by omega⟩) (mem_Icc.mpr ⟨hv₁l, by omega⟩)
      (mem_Icc.mpr ⟨by omega, by omega⟩) (mem_Icc.mpr ⟨hv₂l, by omega⟩) hdiff
    exact Prod.ext (by rw [← hpu₁, ← hqu₂, show u₁ = u₂ by omega]) (by rw [← hpv₁, ← hqv₂, hv_eq])
  have himg : Mpos.image (fun p ↦ p.1 - p.2) = {x ∈ S | 0 < x} := by
    ext x; simp only [mem_image, mem_filter, S, mem_matchingDiff_iff, Mpos]
    exact ⟨fun ⟨p, ⟨hpM, hplt⟩, hpx⟩ ↦ ⟨⟨p, hpM, hpx⟩, hpx ▸ sub_pos.mpr hplt⟩,
      fun ⟨⟨p, hpM, hpx⟩, hxpos⟩ ↦ ⟨p, ⟨hpM, sub_pos.mp (hpx.symm ▸ hxpos)⟩, hpx⟩⟩
  have hcard_eq : #Mpos = #{x ∈ S | 0 < x} := by rw [← himg, card_image_of_injOn hinj]
  have hKsub : radixConvexIndexSet n S ⊆ Finset.Icc 1 (n : ℤ) := by
    intro z hz; rcases mem_radixConvexIndexSet_iff.mp hz with ⟨k, hk, _, rfl⟩
    rcases mem_Icc.mp hk with ⟨hkl, hku⟩
    exact mem_Icc.mpr ⟨by exact_mod_cast hkl, by exact_mod_cast (show k ≤ n by omega)⟩
  have hKbound := (radixConvex_isWeaklyAddConvex_indexSet hSA hS).card_le_two_mul_sqrt_add_two
    hKsub (radixConvex_not_hasFourConsecAP_indexSet hM hS)
  have hpos_le : (#Mpos : ℝ) ≤ (#(radixConvexIndexSet n S) : ℝ) + 1 := by
    rw [hcard_eq]; exact_mod_cast radixConvex_card_pos_le_indexSet_add_one hSA hS
  linarith

/-- For any pair matching `M` on `Finset.radixConvexSet n` with additively convex
`matchingDiff M`, the number of positive-difference pairs in `M` is at most
`5 * Real.sqrt n`. -/
theorem radixConvex_card_filter_pos_le_of_isPairMatching {n : ℕ} {M : Finset (ℝ × ℝ)}
    (hM : IsPairMatching (radixConvexSet n) M) (hS : (matchingDiff M).IsAddConvex) :
    (#{p ∈ M | p.2 < p.1} : ℝ) ≤ 5 * Real.sqrt (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hMempty : M = ∅ := by
      have hsub := hM.1; rw [radixConvexSet_zero, empty_product] at hsub; exact subset_empty.mp hsub
    simp [hMempty]
  · have hbd := radixConvex_card_filter_pos_le_two_mul_sqrt_add_three hM hS
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1 ≤ n by omega))
    linarith

/-- For any positive pair matching `M` on `Finset.radixConvexSet n` with additively convex
`matchingDiff M`, `(#M : ℝ) ≤ 2 * Real.sqrt n + 3`. -/
theorem radixConvex_card_posPairMatching_le {n : ℕ} {M : Finset (ℝ × ℝ)}
    (hM : IsPosPairMatching (radixConvexSet n) M) (hS : (matchingDiff M).IsAddConvex) :
    (#M : ℝ) ≤ 2 * Real.sqrt (n : ℝ) + 3 := by
  have hfilt : {p ∈ M | p.2 < p.1} = M := filter_true_of_mem fun p hp ↦ hM.2 p hp
  simpa only [hfilt] using
    radixConvex_card_filter_pos_le_two_mul_sqrt_add_three hM.isPairMatching hS

/-- For any positive pair matching `M` on `Finset.radixConvexSet n` with additively convex
`matchingDiff M`, `(#M : ℝ) ≤ 5 * Real.sqrt n`. -/
theorem radixConvex_card_posPairMatching_le_five_mul_sqrt {n : ℕ} {M : Finset (ℝ × ℝ)}
    (hM : IsPosPairMatching (radixConvexSet n) M) (hS : (matchingDiff M).IsAddConvex) :
    (#M : ℝ) ≤ 5 * Real.sqrt (n : ℝ) := by
  have hfilt : {p ∈ M | p.2 < p.1} = M := filter_true_of_mem fun p hp ↦ hM.2 p hp
  simpa only [hfilt] using radixConvex_card_filter_pos_le_of_isPairMatching hM.isPairMatching hS

/-- There exists an absolute constant `C > 0` such that for every `n : ℕ`, there is an additively
convex finite set `A ⊆ ℝ` of cardinality `n` whose every positive pair matching `M` with
additively convex `matchingDiff M` satisfies `(#M : ℝ) ≤ C * Real.sqrt n`. -/
theorem exists_addConvex_posPairMatching_card_le_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ A : Finset ℝ, A.IsAddConvex ∧ #A = n ∧
      ∀ M : Finset (ℝ × ℝ), IsPosPairMatching A M → (matchingDiff M).IsAddConvex →
        (#M : ℝ) ≤ C * Real.sqrt (n : ℝ) :=
  ⟨5, by norm_num, fun n ↦ ⟨radixConvexSet n, isAddConvex_radixConvexSet n, card_radixConvexSet n,
    fun _ hM hS ↦ radixConvex_card_posPairMatching_le_five_mul_sqrt hM hS⟩⟩

/-- Extremal-quantity form of `Finset.exists_addConvex_posPairMatching_card_le_sqrt`:
there exists `C > 0` such that for every `n : ℕ`, there is an additively convex set `A ⊆ ℝ` of
cardinality `n` satisfying `(maxPosMatchingConvexCard A : ℝ) ≤ C * Real.sqrt n`. -/
theorem exists_addConvex_maxPosMatchingConvexCard_le_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ A : Finset ℝ, A.IsAddConvex ∧ #A = n ∧
      (maxPosMatchingConvexCard A : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_addConvex_posPairMatching_card_le_sqrt
  refine ⟨C, hC, fun n ↦ ?_⟩
  obtain ⟨A, hAconv, hAcard, hbound⟩ := h n
  obtain ⟨M, hM, hMconv, hMcard⟩ := exists_isPosPairMatching_card_eq_maxPosMatchingConvexCard A
  exact ⟨A, hAconv, hAcard, hMcard ▸ hbound M hM hMconv⟩

/-! ### Signed-Difference Counterexamples -/

/-- Counterexample showing that the bound `#S ≤ #(radixConvexIndexSet n S) + 1` requires
restricting to positive elements: for every `n ≥ 3`, the negated first block
`S = (radixConvexDiffBlock n 1).image (- ·)` is an additively convex subset of
`radixConvexSet n - radixConvexSet n` of cardinality `n - 1` with empty indexing set
`radixConvexIndexSet n S`. -/
theorem radixConvex_sbound_counterexample {n : ℕ} (hn : 3 ≤ n) :
    let S : Finset ℝ := (radixConvexDiffBlock n 1).image (- ·)
    S ⊆ radixConvexSet n - radixConvexSet n ∧ S.IsAddConvex ∧ #S = n - 1 ∧
      #(radixConvexIndexSet n S) = 0 ∧ ¬ (#S ≤ #(radixConvexIndexSet n S) + 1) := by
  intro S
  have hSA : S ⊆ radixConvexSet n - radixConvexSet n := by
    intro x hx; rcases mem_image.mp hx with ⟨y, hy, rfl⟩
    rcases mem_radixConvexDiffBlock_iff.mp hy with ⟨j, hj, rfl⟩
    rcases mem_Icc.mp hj with ⟨hj1, hju⟩; rw [radixConvexDiff_def, neg_sub]
    exact sub_mem_sub (mem_radixConvexSet_iff.mpr ⟨j, mem_Icc.mpr ⟨hj1, by omega⟩, rfl⟩)
      (mem_radixConvexSet_iff.mpr ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
  have hSconv : S.IsAddConvex := by
    let f : ℕ → ℝ := fun i ↦ - radixConvexDiff n 1 (n - 1 - i)
    have himg : S = (Finset.range (n - 1)).image f := by
      ext x; simp only [S, mem_image, mem_radixConvexDiffBlock_iff, mem_Icc, mem_range, f]
      refine ⟨fun ⟨_, ⟨j, ⟨hj1, hju⟩, rfl⟩, hxj⟩ ↦ ⟨n - 1 - j, by omega, ?_⟩,
        fun ⟨i, hi, hxi⟩ ↦ ⟨radixConvexDiff n 1 (n - 1 - i),
          ⟨n - 1 - i, ⟨by omega, by omega⟩, rfl⟩, hxi⟩⟩
      rwa [show n - 1 - (n - 1 - j) = j by omega]
    rw [himg, isAddConvex_image_range_iff]
    · intro i hi
      have hstep : ∀ u : ℕ, u + 1 < n - 1 → f (u + 1) - f u = (2 * n : ℝ) ^ (u + 1) := by
        intro u hu; dsimp only [f]
        have hsucc := radixConvexDiff_succ_sub n 1 (n - 1 - (u + 1))
        rw [show n - 1 - (u + 1) + 1 = n - 1 - u by omega, sum_range_one, add_zero,
          show n - (n - 1 - u) = u + 1 by omega] at hsucc
        linarith
      rw [hstep i (by omega), hstep (i + 1) hi]
      exact pow_lt_pow_right₀ (by exact_mod_cast (show 1 < 2 * n by omega)) (by omega)
    · intro i₁ i₂ h12 h2; dsimp only [f]
      exact neg_lt_neg (radixConvexDiff_strictMono (n := n) (by omega) le_rfl (by omega))
  have hScard : #S = n - 1 := by
    rw [card_image_of_injective _ neg_injective, radixConvexDiffBlock_def,
      card_image_of_injective _ (radixConvexDiff_strictMono (n := n) (by omega) le_rfl).injective]
    simp
  have hKempty : radixConvexIndexSet n S = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro z hz
    rcases mem_radixConvexIndexSet_iff.mp hz with ⟨k, hk, ⟨x, hx⟩, _⟩
    rcases mem_inter.mp hx with ⟨hxS, hxD⟩; rcases mem_image.mp hxS with ⟨y, hy, rfl⟩
    have hypos : 0 < y := radixConvexDiffBlock_pos le_rfl (by omega) hy
    rcases mem_Icc.mp hk with ⟨hkl, hku⟩
    have hxpos : 0 < -y := radixConvexDiffBlock_pos hkl hku hxD
    linarith
  have hKcard : #(radixConvexIndexSet n S) = 0 := by rw [hKempty]; simp
  exact ⟨hSA, hSconv, hScard, hKcard, by omega⟩

/-- Counterexample showing that signed pair matchings on `Finset.radixConvexSet n` can attain
linear size `n / 2` with additively convex `matchingDiff M`: pairing consecutive elements
`(a_{2r+1}, a_{2r+2})` for `0 ≤ r < n / 2` yields negative differences `-d_{2r+1}^{(1)}` whose
sorted consecutive gaps strictly increase. -/
theorem radixConvex_signed_matching_counterexample (n : ℕ) :
    let M : Finset (ℝ × ℝ) :=
      (Finset.range (n / 2)).image fun r ↦
        (radixConvexElem n (2 * r + 1), radixConvexElem n (2 * r + 2))
    IsPairMatching (radixConvexSet n) M ∧ #M = n / 2 ∧ (matchingDiff M).IsAddConvex := by
  intro M
  by_cases hn : n < 2
  · have hdiv : n / 2 = 0 := by omega
    have hMempty : M = ∅ := by simp [M, hdiv]
    simp [hMempty, hdiv]
  · push Not at hn
    have hmono := radixConvexElem_strictMono (n := n) (by omega)
    have hM : IsPairMatching (radixConvexSet n) M := by
      rw [isPairMatching_iff]; refine ⟨?_, ?_, ?_⟩
      · intro p hp; rcases mem_image.mp hp with ⟨r, hr, rfl⟩
        have hr' : r < n / 2 := mem_range.mp hr
        exact mem_product.mpr
          ⟨mem_radixConvexSet_iff.mpr ⟨2 * r + 1, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩,
            mem_radixConvexSet_iff.mpr ⟨2 * r + 2, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩
      · intro p hp; rcases mem_image.mp hp with ⟨r, _, rfl⟩
        exact fun h ↦ absurd (hmono.injective h) (by omega)
      · intro p hp q hq hpq
        rcases mem_image.mp hp with ⟨r, _, rfl⟩; rcases mem_image.mp hq with ⟨s, _, rfl⟩
        have hrs : r ≠ s := fun h ↦ hpq (by rw [h])
        refine ⟨fun h ↦ hrs (by have := hmono.injective h; omega),
          fun h ↦ by have := hmono.injective h; omega,
          fun h ↦ by have := hmono.injective h; omega,
          fun h ↦ hrs (by have := hmono.injective h; omega)⟩
    have hMcard : #M = n / 2 := by
      rw [card_image_of_injective]; · simp
      · intro r s h; have := hmono.injective (congrArg Prod.fst h); omega
    have hMconv : (matchingDiff M).IsAddConvex := by
      let m := n / 2
      let g : ℕ → ℝ := fun i ↦ - radixConvexDiff n 1 (2 * (m - 1 - i) + 1)
      have himg : matchingDiff M = (Finset.range m).image g := by
        ext x; simp only [mem_matchingDiff_iff, M, mem_image, mem_range, g]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨r, hr, rfl⟩, hpx⟩
          refine ⟨m - 1 - r, by omega, ?_⟩
          rw [show m - 1 - (m - 1 - r) = r by omega, radixConvexDiff_def, neg_sub]
          simpa [show 2 * r + 1 + 1 = 2 * r + 2 by omega] using hpx
        · rintro ⟨i, hi, hix⟩
          refine ⟨(radixConvexElem n (2 * (m - 1 - i) + 1),
              radixConvexElem n (2 * (m - 1 - i) + 2)),
            ⟨m - 1 - i, by omega, rfl⟩, ?_⟩
          rw [radixConvexDiff_def, neg_sub] at hix
          simpa [show 2 * (m - 1 - i) + 1 + 1 = 2 * (m - 1 - i) + 2 by omega] using hix
      rw [himg, isAddConvex_image_range_iff]
      · intro i hi
        have hgap : ∀ u : ℕ, u + 1 < m →
            g (u + 1) - g u =
              (2 * n : ℝ) ^ (n - (2 * (m - 1 - u) + 1)) +
                (2 * n : ℝ) ^ (n - (2 * (m - 1 - u))) := by
          intro u hu; dsimp only [g]
          let j := 2 * (m - 1 - (u + 1)) + 1
          have hj0 : 2 * (m - 1 - (u + 1)) + 1 = j := rfl
          have hj2 : 2 * (m - 1 - u) + 1 = j + 2 := by dsimp only [j]; omega
          have hs1 := radixConvexDiff_succ_sub n 1 j
          have hs2 := radixConvexDiff_succ_sub n 1 (j + 1)
          rw [sum_range_one, add_zero] at hs1 hs2
          rw [show n - (2 * (m - 1 - u) + 1) = n - (j + 1 + 1) by omega,
            show n - 2 * (m - 1 - u) = n - (j + 1) by omega, hj2, hj0]
          linarith
        rw [hgap i (by omega), hgap (i + 1) hi]
        have hbase : (1 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (show 1 < 2 * n by omega)
        have hlt1 := pow_lt_pow_right₀ hbase
          (show n - (2 * (m - 1 - i) + 1) < n - (2 * (m - 1 - (i + 1)) + 1) by omega)
        have hlt2 := pow_lt_pow_right₀ hbase
          (show n - 2 * (m - 1 - i) < n - 2 * (m - 1 - (i + 1)) by omega)
        linarith
      · intro i₁ i₂ h12 h2; dsimp only [g]
        exact neg_lt_neg (radixConvexDiff_strictMono (n := n) (by omega) le_rfl (by omega))
    exact ⟨hM, hMcard, hMconv⟩

/-- No `O(√n)` upper bound holds for arbitrary signed pair matchings on
`Finset.radixConvexSet n` with additively convex `matchingDiff M`. -/
theorem not_radixConvex_signed_matching_sqrt_bound :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ M : Finset (ℝ × ℝ),
      IsPairMatching (radixConvexSet n) M → (matchingDiff M).IsAddConvex →
        (#M : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
  rintro ⟨C, _, hC⟩
  let k : ℕ := Nat.ceil C + 1; let n : ℕ := 4 * k ^ 2
  obtain ⟨hM, hMcard, hMconv⟩ := radixConvex_signed_matching_counterexample n
  have hbd := hC n _ hM hMconv
  rw [hMcard, show n / 2 = 2 * k ^ 2 by dsimp only [n]; omega] at hbd
  have hsqrt : Real.sqrt (n : ℝ) = 2 * (k : ℝ) := by
    rw [show (n : ℝ) = (2 * (k : ℝ)) ^ 2 by dsimp only [n]; push_cast; ring,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hbd
  have hkpos : (0 : ℝ) < 2 * (k : ℝ) := by dsimp only [k]; positivity
  have hC_lt : C < (k : ℝ) := by
    have := Nat.le_ceil C; dsimp only [k]; push_cast; linarith
  have hcast : ((2 * k ^ 2 : ℕ) : ℝ) = (k : ℝ) * (2 * (k : ℝ)) := by push_cast; ring
  rw [hcast] at hbd; nlinarith

end Papers.arxiv_2309_07527
