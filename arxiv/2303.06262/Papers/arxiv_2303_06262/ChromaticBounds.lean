module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cervantes, Mike Krebs, "Chromatic
   numbers of Cayley graphs of abelian groups: A matrix method", arXiv:2303.06262,
   https://arxiv.org/abs/2303.06262, DOI: https://doi.org/10.1016/j.laa.2023.07.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06262.Operations
public import Mathlib.Algebra.GCDMonoid.Finset

import Mathlib.Tactic

/-!
# Chromatic Number Bounds and the Tomato Cage Theorem

This module formalizes Section 2.4 (`\label{subsetction-homomorphisms}` and the rank `≤ 1`
subsection) of Cervantes and Krebs (*Chromatic numbers of Cayley graphs of abelian groups: A
matrix method*, `arXiv:2303.06262`) under standard Lean axioms:

1. **Bipartiteness criterion** (`\label{lemma-bipartite}`): for positive dimension `m + 1`,
   `(heubergerGraph M).properChromaticNumber = 2` if and only if every column sum of `M` is
   even; in dimension `0`, the graph has one vertex and no edges, so its chromatic number is `1`.
2. **Non-coprime column sums** (`\label{lemma-column-sums-not-coprime}` and `r = 0` remark): if
   at least one column sum is nonzero and their gcd exceeds `1`, then
   `(heubergerGraph M).properChromaticNumber ≤ 3`; when `r = 0`, the chromatic number is `2`.
3. **Tomato Cage Theorem** (`\label{theorem-tree-guard}`): complete classification of chromatic
   numbers for rank-`1` Heuberger matrices (looped/uncolorable when the column is `± e_j`,
   otherwise `2` or `3` according to the parity of the number of odd entries).
4. **Eggleton–Erdős–Skilton distance graph** (`\label{example-ees}`): for coprime positive
   integers `a, b`, `Cay(ℤ, {±a, ±b})` is isomorphic to `[[-b]; [a]]^SACG`, with chromatic
   number `2` iff `a` and `b` have the same parity and `3` otherwise.

## Main declarations

- `Papers.arxiv_2303_06262.lemma_bipartite_zero_dim`
- `Papers.arxiv_2303_06262.lemma_bipartite`
- `Papers.arxiv_2303_06262.lemma_column_sums_not_coprime`
- `Papers.arxiv_2303_06262.remark_all_column_sums_zero`
- `Papers.arxiv_2303_06262.remark_rank_zero_chromaticNumber`
- `Papers.arxiv_2303_06262.theorem_tree_guard_zero_dim`
- `Papers.arxiv_2303_06262.theorem_tree_guard_loop`
- `Papers.arxiv_2303_06262.theorem_tree_guard_ne_unit`
- `Papers.arxiv_2303_06262.theorem_tree_guard`
- `Papers.arxiv_2303_06262.example_ees`

## Source correspondence

- `main.tex` (arXiv:2303.06262, lines 583–604 and 635–663):
  - `\label{lemma-bipartite}` (lines 587–594): `lemma_bipartite_zero_dim`, `lemma_bipartite`.
  - `\label{lemma-column-sums-not-coprime}` (lines 598–602): `lemma_column_sums_not_coprime`.
  - Line 604 remark: `remark_all_column_sums_zero`.
  - Line 637 remark: `remark_rank_zero_chromaticNumber`.
  - `\label{theorem-tree-guard}` (lines 641–655): `theorem_tree_guard_zero_dim`,
    `theorem_tree_guard_loop`, `theorem_tree_guard_ne_unit`, `theorem_tree_guard`.
  - `\label{example-ees}` (lines 657–662): `example_ees`.
-/

public section

namespace Papers.arxiv_2303_06262

open Matrix

section BipartiteAndColumnSums

private lemma zmod_two_add_one_eq_of_ne {a b : Fin 2} (hne : a ≠ b) :
    (b.val : ZMod 2) = (a.val : ZMod 2) + 1 := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · decide
  · decide
  · exact absurd rfl hne

private lemma heubergerGraph_adj_add_single {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (x : sacgGroup M) (i : Fin m) :
    (heubergerGraph M).Adj x (x + QuotientAddGroup.mk (Pi.single i (1 : ℤ))) := by
  rw [heubergerGraph_adj, neg_add_cancel_left, mem_sacgGenSet_iff]
  exact ⟨i, Or.inl rfl⟩

private lemma heubergerGraph_adj_sub_single {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (x : sacgGroup M) (i : Fin m) :
    (heubergerGraph M).Adj x (x - QuotientAddGroup.mk (Pi.single i (1 : ℤ))) := by
  rw [heubergerGraph_adj, sub_eq_add_neg, neg_add_cancel_left, mem_sacgGenSet_iff]
  exact ⟨i, Or.inr rfl⟩

private lemma two_coloring_parity_zsmul {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (c : (heubergerGraph M).ProperColoring (Fin 2)) (x : sacgGroup M) (i : Fin m) (z : ℤ) :
    ((c (x + z • QuotientAddGroup.mk (Pi.single i (1 : ℤ)))).val : ZMod 2) =
      ((c x).val : ZMod 2) + (z : ZMod 2) := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hstep :
        x + ((k : ℤ) + 1) • (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : sacgGroup M) =
          (x + (k : ℤ) • QuotientAddGroup.mk (Pi.single i (1 : ℤ))) +
            QuotientAddGroup.mk (Pi.single i (1 : ℤ)) := by
      rw [add_zsmul, one_zsmul, add_assoc]
    have hne :
        c (x + (k : ℤ) • QuotientAddGroup.mk (Pi.single i (1 : ℤ))) ≠
          c ((x + (k : ℤ) • QuotientAddGroup.mk (Pi.single i (1 : ℤ))) +
            QuotientAddGroup.mk (Pi.single i (1 : ℤ))) :=
      c.valid (heubergerGraph_adj_add_single M _ i)
    rw [hstep, zmod_two_add_one_eq_of_ne hne, ih]
    push_cast
    ring
  | pred k ih =>
    have hstep :
        x + (-(k : ℤ) - 1) • (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : sacgGroup M) =
          (x + (-(k : ℤ)) • QuotientAddGroup.mk (Pi.single i (1 : ℤ))) -
            QuotientAddGroup.mk (Pi.single i (1 : ℤ)) := by
      rw [sub_zsmul, one_zsmul]
      abel
    have hne :
        c (x + (-(k : ℤ)) • QuotientAddGroup.mk (Pi.single i (1 : ℤ))) ≠
          c ((x + (-(k : ℤ)) • QuotientAddGroup.mk (Pi.single i (1 : ℤ))) -
            QuotientAddGroup.mk (Pi.single i (1 : ℤ))) :=
      c.valid (heubergerGraph_adj_sub_single M _ i)
    have hone : (1 : ZMod 2) = -1 := by decide
    rw [hstep, zmod_two_add_one_eq_of_ne hne, ih, hone]
    push_cast
    ring

private lemma two_coloring_parity_sum {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (c : (heubergerGraph M).ProperColoring (Fin 2)) (v : Fin m → ℤ) (s : Finset (Fin m)) :
    ((c (QuotientAddGroup.mk (∑ i ∈ s, v i • Pi.single i (1 : ℤ)))).val : ZMod 2) =
      ((c 0).val : ZMod 2) + ((∑ i ∈ s, v i : ℤ) : ZMod 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, QuotientAddGroup.mk_zero, Int.cast_zero, add_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, QuotientAddGroup.mk_add,
      QuotientAddGroup.mk_zsmul]
    conv_lhs => rw [add_comm]
    rw [two_coloring_parity_zsmul, ih]
    push_cast
    ring

private lemma two_coloring_parity_mk {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (c : (heubergerGraph M).ProperColoring (Fin 2)) (v : Fin m → ℤ) :
    ((c (QuotientAddGroup.mk v)).val : ZMod 2) =
      ((c 0).val : ZMod 2) + ((∑ i : Fin m, v i : ℤ) : ZMod 2) := by
  have hv : ∑ i : Fin m, v i • Pi.single i (1 : ℤ) = v := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h := two_coloring_parity_sum c v Finset.univ
  rwa [hv] at h

/-- Dimension-`0` counterpart of `\label{lemma-bipartite}`: any `0`-row Heuberger graph has a
single vertex and no edges, hence proper chromatic number `1`. -/
theorem lemma_bipartite_zero_dim {r : ℕ} (M : Matrix (Fin 0) (Fin r) ℤ) :
    (heubergerGraph M).properChromaticNumber = 1 := by
  refine Digraph.properChromaticNumber_eq_one_iff.mpr ⟨?_, ⟨0⟩⟩
  ext x y
  simp only [heubergerGraph_adj, mem_sacgGenSet_iff, Digraph.bot_adj, iff_false, not_exists]
  intro k
  exact Fin.elim0 k

/-- **Bipartite characterization** (`\label{lemma-bipartite}`): for `m + 1 ≥ 1` rows,
`(heubergerGraph M).properChromaticNumber = 2` if and only if every column sum of `M` is even.
-/
theorem lemma_bipartite {m r : ℕ} (M : Matrix (Fin (m + 1)) (Fin r) ℤ) :
    (heubergerGraph M).properChromaticNumber = 2 ↔
      ∀ j : Fin r, Even (∑ i : Fin (m + 1), M i j) := by
  constructor
  · intro hchi j
    obtain ⟨c⟩ :=
      Digraph.properColorable_iff.mp (Digraph.properChromaticNumber_le_iff.mp hchi.le)
    have hpar := two_coloring_parity_mk c (heubergerCol M j)
    have hzero : (QuotientAddGroup.mk (heubergerCol M j) : sacgGroup M) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (heubergerCol_mem_heubergerSubgroup M j)
    rw [hzero] at hpar
    have hzmod : ((∑ i : Fin (m + 1), M i j : ℤ) : ZMod 2) = 0 := by
      have h0 : ((c 0).val : ZMod 2) + ((∑ i : Fin (m + 1), heubergerCol M j i : ℤ) : ZMod 2) =
          ((c 0).val : ZMod 2) := hpar.symm
      simpa [heubergerCol_apply] using add_eq_left.mp h0
    exact even_iff_two_dvd.mpr (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzmod)
  · intro heven
    refine le_antisymm ?_ (two_le_properChromaticNumber_heubergerGraph_succ M)
    have hsub : heubergerSubgroup (rowSumMatrix M) ≤ heubergerSubgroup (cycleMatrix 2) := by
      rw [heubergerSubgroup_def, AddSubgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := heven j
      have hcol : heubergerCol (rowSumMatrix M) j = k • heubergerCol (cycleMatrix 2) 0 := by
        ext a
        fin_cases a
        simp only [heubergerCol_apply, rowSumMatrix_apply, Pi.smul_apply, smul_eq_mul,
          cycleMatrix_apply, hk]
        ring
      rw [hcol]
      exact AddSubgroup.zsmul_mem _ (heubergerCol_mem_heubergerSubgroup (cycleMatrix 2) 0) k
    have hle :
        (heubergerGraph M).properChromaticNumber ≤
          (heubergerGraph (cycleMatrix 2)).properChromaticNumber :=
      lemma_pullback
        ((heubergerGraphHom_of_subgroup_le hsub).comp (heubergerGraph_hom_rowSum M))
    rwa [(example_cycle_natAbs_eq_two (n := (2 : ℤ)) rfl).2] at hle

/-- **Non-coprime column sums** (`\label{lemma-column-sums-not-coprime}`): if at least one
column sum of `M` is nonzero and the gcd of the column sums exceeds `1`, then
`(heubergerGraph M).properChromaticNumber ≤ 3`. -/
theorem lemma_column_sums_not_coprime {m r : ℕ} (M : Matrix (Fin (m + 1)) (Fin r) ℤ)
    (hne : ∃ j : Fin r, (∑ i : Fin (m + 1), M i j) ≠ 0)
    (hgcd : 1 < Finset.univ.gcd fun j : Fin r ↦ (∑ i : Fin (m + 1), M i j).natAbs) :
    (heubergerGraph M).properChromaticNumber ≤ 3 := by
  let e : ℕ := Finset.univ.gcd fun j : Fin r ↦ (∑ i : Fin (m + 1), M i j).natAbs
  obtain ⟨j₀, hj₀⟩ := hne
  have he_pos : 0 < e :=
    Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (Finset.mem_univ j₀)) (Int.natAbs_pos.mpr hj₀)
  have hsub : heubergerSubgroup (rowSumMatrix M) ≤ heubergerSubgroup (cycleMatrix (e : ℤ)) := by
    rw [heubergerSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    have hdvd : (e : ℤ) ∣ ∑ i : Fin (m + 1), M i j :=
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ j))
    obtain ⟨k, hk⟩ := hdvd
    have hcol :
        heubergerCol (rowSumMatrix M) j = k • heubergerCol (cycleMatrix (e : ℤ)) 0 := by
      ext a
      fin_cases a
      simp [hk, mul_comm]
    rw [hcol]
    exact AddSubgroup.zsmul_mem _ (heubergerCol_mem_heubergerSubgroup (cycleMatrix (e : ℤ)) 0) k
  have hle :
      (heubergerGraph M).properChromaticNumber ≤
        (heubergerGraph (cycleMatrix (e : ℤ))).properChromaticNumber :=
    lemma_pullback ((heubergerGraphHom_of_subgroup_le hsub).comp (heubergerGraph_hom_rowSum M))
  have he2 : e = 2 ∨ 3 ≤ e := by omega
  rcases he2 with he2 | he3
  · rw [he2] at hle
    have hcyc2 : (heubergerGraph (cycleMatrix ((2 : ℕ) : ℤ))).properChromaticNumber = 2 :=
      (example_cycle_natAbs_eq_two rfl).2
    exact hle.trans (by rw [hcyc2]; norm_num)
  · have hnat : 3 ≤ (e : ℤ).natAbs := by simpa using he3
    have hcyc := (example_cycle_natAbs_ge_three hnat).2
    refine hle.trans ?_
    rw [hcyc]
    split_ifs <;> norm_num

/-- Remark after `\label{lemma-column-sums-not-coprime}`: if every column sum of a Heuberger
matrix with `m + 1 ≥ 1` rows is `0`, then `(heubergerGraph M).properChromaticNumber = 2`. -/
theorem remark_all_column_sums_zero {m r : ℕ} (M : Matrix (Fin (m + 1)) (Fin r) ℤ)
    (hz : ∀ j : Fin r, (∑ i : Fin (m + 1), M i j) = 0) :
    (heubergerGraph M).properChromaticNumber = 2 :=
  (lemma_bipartite M).mpr fun j ↦ by rw [hz j]; exact Even.zero

/-- Rank-`0` remark: when `M` has `0` columns and `m + 1 ≥ 1` rows, `heubergerSubgroup M` is
trivial and `(heubergerGraph M).properChromaticNumber = 2`. -/
theorem remark_rank_zero_chromaticNumber {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin 0) ℤ) :
    (heubergerGraph M).properChromaticNumber = 2 :=
  (lemma_bipartite M).mpr fun j ↦ Fin.elim0 j

end BipartiteAndColumnSums

section TomatoCageAndEES

private lemma intCast_zmod_two_eq_ite_odd (a : ℤ) :
    (a : ZMod 2) = if Odd a then 1 else 0 := by
  by_cases ha : Odd a
  · simp only [ha, ↓reduceIte]
    obtain ⟨k, rfl⟩ := ha
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast
    simp [h2]
  · simp only [ha, ↓reduceIte]
    obtain ⟨k, rfl⟩ := Int.not_odd_iff_even.mp ha
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [← two_mul, h2, zero_mul]

private lemma even_sum_iff_even_card_filter_odd {m : ℕ} (y : Fin m → ℤ) :
    Even (∑ i : Fin m, y i) ↔
      Even (Finset.univ.filter fun i : Fin m ↦ Odd (y i)).card := by
  have hsum :
      ((∑ i : Fin m, y i : ℤ) : ZMod 2) =
        ((Finset.univ.filter fun i : Fin m ↦ Odd (y i)).card : ZMod 2) := by
    rw [Int.cast_sum]
    simp_rw [intCast_zmod_two_eq_ite_odd]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  have h1 : Even (∑ i : Fin m, y i) ↔ ((∑ i : Fin m, y i : ℤ) : ZMod 2) = 0 := by
    rw [even_iff_two_dvd]
    constructor
    · intro hdvd
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by simpa using hdvd)
    · intro hz
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
  have h2 :
      Even (Finset.univ.filter fun i : Fin m ↦ Odd (y i)).card ↔
        ((Finset.univ.filter fun i : Fin m ↦ Odd (y i)).card : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
  rw [h1, h2, hsum]

private lemma exists_single_of_sum_abs_eq_one {m : ℕ} (y : Fin m → ℤ)
    (hs : ∑ i : Fin m, |y i| = 1) :
    ∃ j : Fin m, y = Pi.single j 1 ∨ y = -(Pi.single j 1) := by
  classical
  have hex : ∃ j : Fin m, y j ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ i : Fin m, |y i| = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [h i]
    omega
  obtain ⟨j, hj⟩ := hex
  have h1j : 1 ≤ |y j| := by
    rcases lt_trichotomy (y j) 0 with hlt | h0 | hgt
    · rw [abs_of_neg hlt]; omega
    · exact absurd h0 hj
    · rw [abs_of_pos hgt]; omega
  have hsplit : ∑ i : Fin m, |y i| = |y j| + ∑ i ∈ Finset.univ.erase j, |y i| :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ |y i|) (Finset.mem_univ j)).symm
  have hrest_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase j, |y i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg (y i)
  have hj_abs : |y j| = 1 := by omega
  have hrest_zero : ∑ i ∈ Finset.univ.erase j, |y i| = 0 := by omega
  have hother : ∀ i : Fin m, i ≠ j → y i = 0 := fun i hij ↦ by
    have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hi0 : |y i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg (y k)).mp hrest_zero i hmem
    exact abs_eq_zero.mp hi0
  refine ⟨j, ?_⟩
  rcases (abs_eq zero_le_one).mp hj_abs with hj1 | hj1
  · left
    ext i
    by_cases hij : i = j
    · subst hij; simp [hj1]
    · simp [hij, hother i hij]
  · right
    ext i
    by_cases hij : i = j
    · subst hij; simp [hj1]
    · simp [hij, hother i hij]

/-- Dimension-`0` counterpart of the Tomato Cage Theorem (`\label{theorem-tree-guard}`): the
`0 × 1` Heuberger graph has proper chromatic number `1`. -/
theorem theorem_tree_guard_zero_dim (y : Fin 0 → ℤ) :
    (heubergerGraph (Matrix.of fun i (_ : Fin 1) ↦ y i)).properChromaticNumber = 1 :=
  lemma_bipartite_zero_dim _

/-- Loop case of the Tomato Cage Theorem (`\label{theorem-tree-guard}`): if the single column
`y` equals `± e_j`, then `(heubergerGraph M)` has a self-loop and `properChromaticNumber = ⊤`.
-/
theorem theorem_tree_guard_loop {m : ℕ} (y : Fin (m + 1) → ℤ)
    (hunit : ∃ j : Fin (m + 1), y = Pi.single j 1 ∨ y = -(Pi.single j 1)) :
    ¬ (heubergerGraph (Matrix.of fun i (_ : Fin 1) ↦ y i)).IsLoopless ∧
      (heubergerGraph (Matrix.of fun i (_ : Fin 1) ↦ y i)).properChromaticNumber = ⊤ := by
  let M : Matrix (Fin (m + 1)) (Fin 1) ℤ := Matrix.of fun i _ ↦ y i
  have hnl : ¬ (heubergerGraph M).IsLoopless := by
    rw [isLoopless_heubergerGraph_iff]
    push Not
    obtain ⟨j, rfl | rfl⟩ := hunit
    · refine ⟨j, fun _ ↦ 1, funext fun i ↦ ?_⟩
      simp [M, Matrix.mulVec, dotProduct]
    · refine ⟨j, fun _ ↦ -1, funext fun i ↦ ?_⟩
      simp [M, Matrix.mulVec, dotProduct]
  exact ⟨hnl, Digraph.properChromaticNumber_eq_top_of_not_isLoopless hnl⟩

/-- Loopless case of the Tomato Cage Theorem (`\label{theorem-tree-guard}`): if `y ≠ ± e_j` for
all `j`, then the proper chromatic number of the `1`-column Heuberger graph is `2` when `y` has
an even number of odd entries and `3` otherwise. -/
theorem theorem_tree_guard_ne_unit {m : ℕ} (y : Fin (m + 1) → ℤ)
    (hne : ∀ j : Fin (m + 1), y ≠ Pi.single j 1 ∧ y ≠ -(Pi.single j 1)) :
    (heubergerGraph (Matrix.of fun i (_ : Fin 1) ↦ y i)).properChromaticNumber =
      if Even (Finset.univ.filter fun i : Fin (m + 1) ↦ Odd (y i)).card then 2 else 3 := by
  let M : Matrix (Fin (m + 1)) (Fin 1) ℤ := Matrix.of fun i _ ↦ y i
  by_cases heven : Even (Finset.univ.filter fun i : Fin (m + 1) ↦ Odd (y i)).card
  · simp only [heven, ↓reduceIte]
    refine (lemma_bipartite M).mpr fun _ ↦ ?_
    exact (even_sum_iff_even_card_filter_odd y).mpr heven
  · simp only [heven, ↓reduceIte]
    have htwo_le : 2 ≤ (heubergerGraph M).properChromaticNumber :=
      two_le_properChromaticNumber_heubergerGraph_succ M
    have hne_two : (heubergerGraph M).properChromaticNumber ≠ 2 := by
      intro h2
      have hsum_even := (lemma_bipartite M).mp h2 0
      exact heven ((even_sum_iff_even_card_filter_odd y).mp (by simpa [M] using hsum_even))
    let ε : Fin (m + 1) → ℤˣ := fun i ↦ if 0 ≤ y i then 1 else -1
    let s : ℤ := ∑ i : Fin (m + 1), |y i|
    have hmat : signedRowSumMatrix M ε = cycleMatrix s := by
      ext k j
      fin_cases k
      fin_cases j
      simp only [signedRowSumMatrix_apply, cycleMatrix_apply, s, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hy : 0 ≤ y i
      · simp [ε, hy, abs_of_nonneg hy]
      · have hlt : y i < 0 := lt_of_not_ge hy
        simp [ε, hy, abs_of_neg hlt]
    have hle_pull :
        (heubergerGraph M).properChromaticNumber ≤
          (heubergerGraph (cycleMatrix s)).properChromaticNumber := by
      have h1 := lemma_pullback (heubergerGraph_hom_signedRowSum M ε)
      rwa [hmat] at h1
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ abs_nonneg (y i)
    have hs_zmod : (s : ZMod 2) = ((∑ i : Fin (m + 1), y i : ℤ) : ZMod 2) := by
      simp only [s, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases le_or_gt 0 (y i) with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_neg hy, Int.cast_neg]
        have hneg : ∀ z : ZMod 2, -z = z := by decide
        exact hneg _
    have hs_not_even : ¬ Even s := by
      intro hse
      have hsz : (s : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd s 2).mpr (by simpa using even_iff_two_dvd.mp hse)
      rw [hs_zmod] at hsz
      have hsum_even : Even (∑ i : Fin (m + 1), y i) :=
        even_iff_two_dvd.mpr (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hsz)
      exact heven ((even_sum_iff_even_card_filter_odd y).mp hsum_even)
    have hs_ne_one : s ≠ 1 := by
      intro hs1
      obtain ⟨j, hj⟩ := exists_single_of_sum_abs_eq_one y hs1
      rcases hj with hpos | hneg
      · exact (hne j).1 hpos
      · exact (hne j).2 hneg
    have hs_not_even_nat : ¬ Even s.natAbs := by
      rintro ⟨k, hk⟩
      exact hs_not_even ⟨(k : ℤ), by omega⟩
    have hnat_ge : 3 ≤ s.natAbs := by
      have h0 : s.natAbs ≠ 0 := fun h ↦ hs_not_even_nat ⟨0, by omega⟩
      have h1 : s.natAbs ≠ 1 := fun h ↦ hs_ne_one (by omega)
      have h2 : s.natAbs ≠ 2 := fun h ↦ hs_not_even_nat ⟨1, by omega⟩
      omega
    have hle_three : (heubergerGraph M).properChromaticNumber ≤ 3 := by
      have hcyc := (example_cycle_natAbs_ge_three hnat_ge).2
      simp only [hs_not_even_nat, ↓reduceIte] at hcyc
      rwa [hcyc] at hle_pull
    refine le_antisymm hle_three ?_
    by_contra hlt
    rw [not_le] at hlt
    have hne_top : (heubergerGraph M).properChromaticNumber ≠ ⊤ := hlt.ne_top
    have hcast :
        ((heubergerGraph M).properChromaticNumber.toNat : ℕ∞) =
          (heubergerGraph M).properChromaticNumber :=
      ENat.natCast_toNat hne_top
    rw [← hcast] at hlt htwo_le hne_two
    have hlt_nat : (heubergerGraph M).properChromaticNumber.toNat < 3 := by exact_mod_cast hlt
    have hle_nat : 2 ≤ (heubergerGraph M).properChromaticNumber.toNat := by exact_mod_cast htwo_le
    have heq_nat : (heubergerGraph M).properChromaticNumber.toNat = 2 := by omega
    rw [heq_nat] at hne_two
    exact hne_two rfl

/-- **Tomato Cage Theorem** (`\label{theorem-tree-guard}`): complete chromatic-number
classification for any `(m + 1) × 1` integer Heuberger matrix `M` with column `y`. -/
theorem theorem_tree_guard {m : ℕ} (y : Fin (m + 1) → ℤ) :
    ((∃ j : Fin (m + 1), y = Pi.single j 1 ∨ y = -(Pi.single j 1)) →
      ¬ (heubergerGraph (Matrix.of fun i (_ : Fin 1) ↦ y i)).IsLoopless ∧
        (heubergerGraph (Matrix.of fun i (_ : Fin 1) ↦ y i)).properChromaticNumber = ⊤) ∧
    ((∀ j : Fin (m + 1), y ≠ Pi.single j 1 ∧ y ≠ -(Pi.single j 1)) →
      (heubergerGraph (Matrix.of fun i (_ : Fin 1) ↦ y i)).properChromaticNumber =
        if Even (Finset.univ.filter fun i : Fin (m + 1) ↦ Odd (y i)).card then 2 else 3) :=
  ⟨theorem_tree_guard_loop y, theorem_tree_guard_ne_unit y⟩

/-- **Eggleton–Erdős–Skilton distance graph** (`\label{example-ees}`): for coprime positive
integers `a, b`, `Cay(ℤ, {±a, ±b})` is isomorphic to `!![-b; a]^SACG` and has proper chromatic
number `2` iff `a` and `b` have the same parity, and `3` otherwise. -/
theorem example_ees {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hcop : Int.gcd a b = 1) :
    Nonempty ((heubergerGraph (!![(-b : ℤ); a] : Matrix (Fin 2) (Fin 1) ℤ)).Iso
      (Digraph.addCayley ℤ {a, -a, b, -b})) ∧
      (Digraph.addCayley ℤ {a, -a, b, -b}).properChromaticNumber =
        if (Even a ↔ Even b) then 2 else 3 := by
  let M : Matrix (Fin 2) (Fin 1) ℤ := !![(-b : ℤ); a]
  let g : Fin 2 → ℤ := ![a, b]
  have hsymm : symmGenSet g = {a, -a, b, -b} := by
    ext x
    simp [mem_symmGenSet_iff, Fin.exists_fin_two, g]
    tauto
  have hgen : AddSubgroup.closure (symmGenSet g) = ⊤ := by
    rw [← stdBasisToGroup_surjective_iff]
    intro z
    have hbez : a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
      have h := Int.gcd_eq_gcd_ab a b
      rw [hcop] at h
      exact h.symm
    refine ⟨![z * Int.gcdA a b, z * Int.gcdB a b], ?_⟩
    simp only [stdBasisToGroup_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, g]
    calc
      z * Int.gcdA a b * a + z * Int.gcdB a b * b =
          z * (a * Int.gcdA a b + b * Int.gcdB a b) := by ring
      _ = z * 1 := by rw [hbez]
      _ = z := mul_one z
  have hcop' : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hker : heubergerSubgroup M = (stdBasisToGroup g).ker := by
    ext v
    rw [mem_heubergerSubgroup_iff, AddMonoidHom.mem_ker, stdBasisToGroup_apply,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, g]
    constructor
    · rintro ⟨c, hc⟩
      have hv0 : -b * c 0 = v 0 := by
        simpa [M, Matrix.mulVec, dotProduct] using congrFun hc 0
      have hv1 : a * c 0 = v 1 := by
        simpa [M, Matrix.mulVec, dotProduct] using congrFun hc 1
      rw [← hv0, ← hv1]
      ring
    · intro hv
      have hdvd : a ∣ v 1 * b := ⟨-v 0, by linarith⟩
      obtain ⟨k, hk⟩ := hcop'.dvd_of_dvd_mul_right hdvd
      have hv0 : v 0 = -b * k := by
        have ha0 : a ≠ 0 := ha.ne'
        have hmul : a * (v 0 + b * k) = 0 := by
          calc
            a * (v 0 + b * k) = v 0 * a + (a * k) * b := by ring
            _ = v 0 * a + v 1 * b := by rw [← hk]
            _ = 0 := hv
        have hadd : v 0 + b * k = 0 := (mul_eq_zero.mp hmul).resolve_left ha0
        linarith
      refine ⟨fun _ ↦ k, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [M, Matrix.mulVec, dotProduct, hv0]
      · simp [M, Matrix.mulVec, dotProduct, hk]
  let φ : (heubergerGraph M).Iso (Digraph.addCayley ℤ {a, -a, b, -b}) :=
    (heubergerIsoAddCayley g M hgen hker).trans
      (Digraph.addCayleyEquivIso (AddEquiv.refl ℤ) (by rw [hsymm]; simp))
  refine ⟨⟨φ⟩, ?_⟩
  rw [← Digraph.Iso.properChromaticNumber_eq φ]
  have hmat : M = Matrix.of fun i (_ : Fin 1) ↦ ![-b, a] i := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hne : ∀ j : Fin 2, ![-b, a] ≠ Pi.single j 1 ∧ ![-b, a] ≠ -(Pi.single j 1) := by
    intro j
    fin_cases j <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrFun h 1; simp at h1; omega
    · have h1 := congrFun h 1; simp at h1; omega
    · have h0 := congrFun h 0; simp at h0; omega
    · have h0 := congrFun h 0; simp at h0; omega
  have htg := (theorem_tree_guard ![-b, a]).2 hne
  have hpar :
      Even (Finset.univ.filter fun i : Fin 2 ↦ Odd (![-b, a] i)).card ↔ (Even a ↔ Even b) := by
    rw [← even_sum_iff_even_card_filter_odd ![-b, a], Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.even_add, even_neg]
    exact iff_comm
  rw [hmat, htg]
  by_cases hp : Even a ↔ Even b
  · have hp' : Even (Finset.univ.filter fun i : Fin 2 ↦ Odd (![-b, a] i)).card := hpar.mpr hp
    simp [hp, hp']
  · have hp' : ¬ Even (Finset.univ.filter fun i : Fin 2 ↦ Odd (![-b, a] i)).card :=
      mt hpar.mp hp
    simp [hp, hp']

end TomatoCageAndEES

end Papers.arxiv_2303_06262
