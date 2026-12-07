module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Schiefer, Justin Y. Chen, Piotr
   Indyk, Shyam Narayanan, Sandeep Silwal, Tal Wagner, "Learned Interpolation for Better
   Streaming Quantile Approximation with Worst-Case Guarantees", arXiv:2304.07652,
   https://arxiv.org/abs/2304.07652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Compactors, Rank Interpolation, and Compaction Error

This module formalizes the linear compactor data structure and its single-step rank-error
analysis from Sections 3 and 4 of Schiefer, Chen, Indyk, Narayanan, Silwal, and Wagner,
*"Learned Interpolation for Better Streaming Quantile Approximation with Worst-Case
Guarantees"* (`arXiv:2304.07652`).

## Main definitions

* `Papers.arxiv_2304_07652.LinearCompactor`: a sorted table of `m` strictly increasing real
  endpoints with nonnegative weights (`main.tex`, Section 3).
* `Papers.arxiv_2304_07652.LinearCompactor.rankFn`: the piecewise-linear rank function
  `f_L(q)` defined in Equation (1) (`eq:rank`, `main.tex:198-202`).
* `Papers.arxiv_2304_07652.LinearCompactor.IsValidCompaction`,
  `Papers.arxiv_2304_07652.LinearCompactor.RetainsEndpoints`,
  `Papers.arxiv_2304_07652.LinearCompactor.restrict`: valid sub-compactors preserving total
  weight and ranks at retained endpoints (`main.tex:226-232`).
* `Papers.arxiv_2304_07652.LinearCompactor.IsOptimalCompaction`,
  `Papers.arxiv_2304_07652.LinearCompactor.optimalCompact`: supremum-error-minimizing
  linear compaction (`main.tex:237-238`).

## Main results

* `Papers.arxiv_2304_07652.LinearCompactor.exists_discarded_endpoint_eq_sup_error`
  (Lemma 2, `lma:discarded-endpoints`, `main.tex:316-345`): the supremum compaction error
  on `[z₁, zₘ]` is attained at a discarded endpoint `z_i ∈ Z \ Z'`.
* `Papers.arxiv_2304_07652.LinearCompactor.displaced_weight_literal_counterexample`:
  disproves the literal bound `sup_{z ∈ Z} |f(z) - f'(z)| ≤ max_i F_i` of Lemma 1
  (`lma:displaced-weight`, `main.tex:295-312`), which omits `w(z_b)` at line 309.
* `Papers.arxiv_2304_07652.LinearCompactor.displaced_weight_repaired`: sharp repaired bound
  `|f(z_j) - f'(z_j)| ≤ F + w(z_b)` for every interior removed run `(a, b)`.
-/

public section

namespace Papers.arxiv_2304_07652

/-- A linear compactor storing `m` strictly increasing real endpoints with nonnegative weights
(`main.tex`, Section 3). -/
@[ext]
structure LinearCompactor (m : ℕ) where
  /-- The strictly increasing positions `y₁ < y₂ < ⋯ < yₘ`. -/
  pos : Fin m → ℝ
  /-- The nonnegative weights `w₁, …, wₘ` associated to each position. -/
  weight : Fin m → ℝ
  /-- Positions are strictly increasing. -/
  pos_strictMono : StrictMono pos
  /-- Weights are nonnegative. -/
  weight_nonneg : ∀ i, 0 ≤ weight i

namespace LinearCompactor

/-- Cumulative prefix weight `∑_{i ≤ j} w_i` up to endpoint index `j`. -/
def prefixWeight {m : ℕ} (L : LinearCompactor m) (j : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ j), L.weight i

/-- Total weight `∑_i w_i` stored in the linear compactor. -/
def totalWeight {m : ℕ} (L : LinearCompactor m) : ℝ :=
  ∑ i : Fin m, L.weight i

/-- Exact step-function rank `∑_{y_i ≤ q} w_i` (as in a KLL compactor) for a linear compactor. -/
noncomputable def stepRank {m : ℕ} (L : LinearCompactor m) (q : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i : Fin m => L.pos i ≤ q), L.weight i

/-- Helper evaluating the linear interpolation formula between indices `iPrev` and `iStar`. -/
private noncomputable def interpAt {m : ℕ} (L : LinearCompactor m)
    (iPrev iStar : Fin m) (q : ℝ) : ℝ :=
  L.prefixWeight iPrev +
    L.weight iStar * ((q - L.pos iPrev) / (L.pos iStar - L.pos iPrev))

/-- Nonnegativity of prefix weights. -/
theorem prefixWeight_nonneg {m : ℕ} (L : LinearCompactor m) (j : Fin m) :
    0 ≤ L.prefixWeight j :=
  Finset.sum_nonneg fun i _ => L.weight_nonneg i

/-- Total weight equals the sum of all endpoint weights. -/
theorem totalWeight_eq_sum {m : ℕ} (L : LinearCompactor m) :
    L.totalWeight = ∑ i : Fin m, L.weight i := by
  unfold totalWeight
  exact (rfl : (∑ i : Fin m, L.weight i) = _)

/-- Total weight of an empty linear compactor is `0`. -/
theorem totalWeight_zero_size (L : LinearCompactor 0) : L.totalWeight = 0 := by
  rw [L.totalWeight_eq_sum]
  simp

/-- Nonnegativity of total weight. -/
theorem totalWeight_nonneg {m : ℕ} (L : LinearCompactor m) : 0 ≤ L.totalWeight :=
  Finset.sum_nonneg fun i _ => L.weight_nonneg i

/-- Prefix weights are monotone in the index. -/
theorem prefixWeight_mono {m : ℕ} (L : LinearCompactor m) : Monotone L.prefixWeight := by
  intro a b hab
  unfold prefixWeight
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => L.weight_nonneg i)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hab

/-- Every prefix weight is at most the total weight. -/
theorem prefixWeight_le_totalWeight {m : ℕ} (L : LinearCompactor m) (j : Fin m) :
    L.prefixWeight j ≤ L.totalWeight := by
  unfold prefixWeight totalWeight
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
  intro i _ _
  exact L.weight_nonneg i

/-- The first prefix weight equals the weight of the leftmost endpoint. -/
theorem prefixWeight_zero {m : ℕ} (L : LinearCompactor m) (hm : 0 < m) :
    L.prefixWeight ⟨0, hm⟩ = L.weight ⟨0, hm⟩ := by
  unfold prefixWeight
  have hfilt : Finset.univ.filter (· ≤ (⟨0, hm⟩ : Fin m)) = {⟨0, hm⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    exact ⟨fun h => Nat.le_zero.mp h, fun h => by omega⟩
  rw [hfilt, Finset.sum_singleton]

/-- The final prefix weight equals the total weight. -/
theorem prefixWeight_last {m : ℕ} (L : LinearCompactor m) (hm : 0 < m) :
    L.prefixWeight ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = L.totalWeight := by
  unfold prefixWeight totalWeight
  have hfilt : Finset.univ.filter (· ≤ (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m)) =
      Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
    omega
  rw [hfilt]

/-- Difference of prefix weights equals the sum over the half-open index interval `(a, b]`. -/
theorem prefixWeight_sub {m : ℕ} (L : LinearCompactor m) {a b : Fin m} (hab : a ≤ b) :
    L.prefixWeight b - L.prefixWeight a =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => a < i ∧ i ≤ b), L.weight i := by
  unfold prefixWeight
  have hdisj : Disjoint (Finset.univ.filter (· ≤ a))
      (Finset.univ.filter (fun i : Fin m => a < i ∧ i ≤ b)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact not_lt.mpr hi1 hi2.1
  have hunion : Finset.univ.filter (· ≤ a) ∪
      Finset.univ.filter (fun i : Fin m => a < i ∧ i ≤ b) =
      Finset.univ.filter (· ≤ b) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact h.trans hab
      · exact h.2
    · intro h
      by_cases hle : i ≤ a
      · exact Or.inl hle
      · exact Or.inr ⟨not_le.mp hle, h⟩
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Successor step identity for prefix weights. -/
theorem prefixWeight_succ {m : ℕ} (L : LinearCompactor m) (j : Fin m) (hj : j.val + 1 < m) :
    L.prefixWeight ⟨j.val + 1, hj⟩ = L.prefixWeight j + L.weight ⟨j.val + 1, hj⟩ := by
  have hle : j ≤ (⟨j.val + 1, hj⟩ : Fin m) := Fin.le_def.2 (by dsimp; omega)
  have hsub := L.prefixWeight_sub hle
  have hfilt : Finset.univ.filter (fun i : Fin m => j < i ∧ i ≤ ⟨j.val + 1, hj⟩) =
      {⟨j.val + 1, hj⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.lt_def, Fin.le_def, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_singleton] at hsub
  linarith

/-- Step rank equals the sum of weights of endpoints at or left of `q`. -/
theorem stepRank_eq_sum {m : ℕ} (L : LinearCompactor m) (q : ℝ)
    [DecidablePred fun i : Fin m => L.pos i ≤ q] :
    L.stepRank q = ∑ i ∈ Finset.univ.filter (fun i : Fin m => L.pos i ≤ q), L.weight i := by
  unfold stepRank
  refine Finset.sum_congr ?_ (fun i _ => (rfl : L.weight i = L.weight i))
  ext i
  simp

/-- Step rank of an empty linear compactor is `0`. -/
theorem stepRank_zero_size (L : LinearCompactor 0) (q : ℝ) : L.stepRank q = 0 := by
  classical
  rw [L.stepRank_eq_sum]
  simp

/-- Step rank agrees on two queries with the same set of endpoints `≤ q`. -/
theorem stepRank_congr {m : ℕ} (L : LinearCompactor m) {q₁ q₂ : ℝ}
    (h : ∀ i : Fin m, L.pos i ≤ q₁ ↔ L.pos i ≤ q₂) : L.stepRank q₁ = L.stepRank q₂ := by
  classical
  rw [L.stepRank_eq_sum, L.stepRank_eq_sum]
  congr 1
  ext i
  simp [h i]

/-- Step rank vanishes strictly left of the first endpoint. -/
theorem stepRank_of_lt_first {m : ℕ} (L : LinearCompactor m) (hm : 0 < m) {q : ℝ}
    (hq : q < L.pos ⟨0, hm⟩) : L.stepRank q = 0 := by
  classical
  unfold stepRank
  have hfilt : Finset.univ.filter (fun i : Fin m => L.pos i ≤ q) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    have h0 : L.pos ⟨0, hm⟩ ≤ L.pos i := L.pos_strictMono.monotone (Fin.le_def.2 (Nat.zero_le _))
    exact lt_of_lt_of_le hq h0
  rw [hfilt, Finset.sum_empty]

/-- Step rank equals total weight at or right of the last endpoint. -/
theorem stepRank_of_last_le {m : ℕ} (L : LinearCompactor m) (hm : 0 < m) {q : ℝ}
    (hq : L.pos ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ q) : L.stepRank q = L.totalWeight := by
  classical
  unfold stepRank totalWeight
  have hfilt : Finset.univ.filter (fun i : Fin m => L.pos i ≤ q) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hi := i.isLt
    have hle : i ≤ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := Fin.le_def.2 (by dsimp; omega)
    exact (L.pos_strictMono.monotone hle).trans hq
  rw [hfilt]

/-- Step rank at endpoint `y_j` equals `prefixWeight j`. -/
theorem stepRank_pos {m : ℕ} (L : LinearCompactor m) (j : Fin m) :
    L.stepRank (L.pos j) = L.prefixWeight j := by
  classical
  unfold stepRank prefixWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, L.pos_strictMono.le_iff_le]

/-- Step rank is constant and equal to `prefixWeight a` on `[y_a, y_{a+1})`. -/
theorem stepRank_on_Ico {m : ℕ} (L : LinearCompactor m) (a : Fin m) (ha : a.val + 1 < m)
    {q : ℝ} (hlo : L.pos a ≤ q) (hhi : q < L.pos ⟨a.val + 1, ha⟩) :
    L.stepRank q = L.prefixWeight a := by
  classical
  unfold stepRank prefixWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hle
    by_contra hgt
    have ha1 : (⟨a.val + 1, ha⟩ : Fin m) ≤ i := by
      have : a.val < i.val := Fin.lt_def.1 (not_le.mp hgt)
      exact Fin.le_def.2 (by dsimp; omega)
    have hpos := L.pos_strictMono.monotone ha1
    linarith
  · intro hle
    exact (L.pos_strictMono.monotone hle).trans hlo

/-- The piecewise-linear rank function `f_L(q)` defined in Equation (1) (`eq:rank`,
`main.tex:198-202`): `0` for `q < y₁`, `∑ w_i` for `q ≥ yₘ`, and linearly interpolating
`w_{i*}` across `[y_{i*-1}, y_{i*}]` where `i*` is the smallest index with `y_{i*} > q`. -/
noncomputable def rankFn {m : ℕ} (L : LinearCompactor m) (q : ℝ) : ℝ :=
  if hm : m = 0 then 0
  else if hlt : q < L.pos ⟨0, Nat.pos_of_ne_zero hm⟩ then 0
  else if hge : L.pos ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero hm) Nat.one_pos⟩ ≤ q then
    L.totalWeight
  else
    let _ : DecidablePred (fun i : Fin m => q < L.pos i) := Classical.decPred _
    let iStar : Fin m :=
      Finset.min' (Finset.univ.filter fun i : Fin m => q < L.pos i)
        ⟨⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero hm) Nat.one_pos⟩,
         Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hge⟩⟩
    let iPrev : Fin m := ⟨iStar.val - 1, by omega⟩
    L.interpAt iPrev iStar q

/-- Rank function of an empty linear compactor is identically `0`. -/
theorem rankFn_zero_size (L : LinearCompactor 0) (q : ℝ) : L.rankFn q = 0 := by
  cases L
  unfold rankFn
  simp only [↓reduceDIte]

/-- Rank function vanishes strictly left of the first endpoint. -/
theorem rankFn_of_lt_first {m : ℕ} (L : LinearCompactor m) (hm : 0 < m) {q : ℝ}
    (hq : q < L.pos ⟨0, hm⟩) : L.rankFn q = 0 := by
  unfold rankFn
  have hne : m ≠ 0 := Nat.ne_of_gt hm
  have hq' : q < L.pos ⟨0, hm⟩ := hq
  simp only [hne, ↓reduceDIte, hq']

/-- Rank function equals total weight at or right of the last endpoint. -/
theorem rankFn_of_last_le {m : ℕ} (L : LinearCompactor m) (hm : 0 < m) {q : ℝ}
    (hq : L.pos ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ q) : L.rankFn q = L.totalWeight := by
  unfold rankFn
  have hne : m ≠ 0 := Nat.ne_of_gt hm
  have hnotlt : ¬ q < L.pos ⟨0, hm⟩ := by
    have h0 : L.pos ⟨0, hm⟩ ≤ L.pos ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
      L.pos_strictMono.monotone (Fin.le_def.2 (Nat.zero_le _))
    linarith
  simp only [hne, ↓reduceDIte, hnotlt, hq]

/-- Linear interpolation formula for `rankFn` on `[y_a, y_{a+1})`. -/
theorem rankFn_on_Ico {m : ℕ} (L : LinearCompactor m) (a : Fin m) (ha : a.val + 1 < m) {q : ℝ}
    (hlo : L.pos a ≤ q) (hhi : q < L.pos ⟨a.val + 1, ha⟩) :
    L.rankFn q = L.prefixWeight a +
      L.weight ⟨a.val + 1, ha⟩ *
        ((q - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a)) := by
  have hm : 0 < m := by omega
  have hne : m ≠ 0 := Nat.ne_of_gt hm
  have hnotlt : ¬ q < L.pos ⟨0, hm⟩ := by
    have h0 : L.pos ⟨0, hm⟩ ≤ L.pos a := L.pos_strictMono.monotone (Fin.le_def.2 (Nat.zero_le _))
    linarith
  have hnotge : ¬ L.pos ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ q := by
    have hlast : L.pos ⟨a.val + 1, ha⟩ ≤ L.pos ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
      L.pos_strictMono.monotone (Fin.le_def.2 (by dsimp; omega))
    linarith
  unfold rankFn
  simp only [hne, ↓reduceDIte, hnotlt, hnotge]
  change L.interpAt _ _ q = L.interpAt a ⟨a.val + 1, ha⟩ q
  let d : DecidablePred (fun i : Fin m => q < L.pos i) := Classical.decPred _
  set S : Finset (Fin m) := @Finset.filter (Fin m) (fun i => q < L.pos i) d Finset.univ
  have hneS : S.Nonempty := ⟨⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hnotge⟩⟩
  have hmem : (⟨a.val + 1, ha⟩ : Fin m) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hhi⟩
  have hmin : S.min' hneS = ⟨a.val + 1, ha⟩ := by
    apply le_antisymm
    · exact Finset.min'_le S _ hmem
    · apply Finset.le_min'
      intro i hi
      have hqi : q < L.pos i := (Finset.mem_filter.1 hi).2
      have hlt : a < i := L.pos_strictMono.lt_iff_lt.1 (lt_of_le_of_lt hlo hqi)
      exact Fin.le_def.2 (Nat.succ_le_of_lt (Fin.lt_def.1 hlt))
  have hprev : (⟨(S.min' hneS).val - 1, by omega⟩ : Fin m) = a := by
    ext
    simp [hmin]
  exact congrArg₂ (fun u v => L.interpAt u v q) hprev hmin

/-- Value of `rankFn` at every endpoint `y_j` equals the cumulative prefix weight. -/
theorem rankFn_pos {m : ℕ} (L : LinearCompactor m) (j : Fin m) :
    L.rankFn (L.pos j) = L.prefixWeight j := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  by_cases hlast : j.val + 1 < m
  · have hlt : L.pos j < L.pos ⟨j.val + 1, hlast⟩ :=
      L.pos_strictMono (Fin.lt_def.2 (by dsimp; omega))
    rw [L.rankFn_on_Ico j hlast le_rfl hlt]
    simp only [sub_self, zero_div, mul_zero, add_zero]
  · have hjlt := j.isLt
    have hj : j = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    rw [hj, L.rankFn_of_last_le hm le_rfl, L.prefixWeight_last hm]

/-- Linear interpolation formula for `rankFn` on the closed elementary segment `[y_a, y_{a+1}]`. -/
theorem rankFn_on_segment {m : ℕ} (L : LinearCompactor m) (a : Fin m) (ha : a.val + 1 < m)
    {q : ℝ} (hq : q ∈ Set.Icc (L.pos a) (L.pos ⟨a.val + 1, ha⟩)) :
    L.rankFn q = L.prefixWeight a +
      L.weight ⟨a.val + 1, ha⟩ *
        ((q - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a)) := by
  rcases lt_or_eq_of_le hq.2 with hlt | rfl
  · exact L.rankFn_on_Ico a ha hq.1 hlt
  · have hpos : L.pos ⟨a.val + 1, ha⟩ - L.pos a ≠ 0 := by
      have hlt : L.pos a < L.pos ⟨a.val + 1, ha⟩ :=
        L.pos_strictMono (Fin.lt_def.2 (by dsimp; omega))
      linarith
    rw [L.rankFn_pos, L.prefixWeight_succ a ha, div_self hpos, mul_one]

/-- On every elementary segment `[y_a, y_{a+1}]`, `f_L` is a convex combination of its endpoint
values. -/
theorem rankFn_eq_convex_on_segment {m : ℕ} (L : LinearCompactor m) (a : Fin m)
    (ha : a.val + 1 < m) {q : ℝ} (hq : q ∈ Set.Icc (L.pos a) (L.pos ⟨a.val + 1, ha⟩)) :
    L.rankFn q =
      (1 - (q - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a)) * L.rankFn (L.pos a) +
      ((q - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a)) *
        L.rankFn (L.pos ⟨a.val + 1, ha⟩) := by
  rw [L.rankFn_on_segment a ha hq, L.rankFn_pos a, L.rankFn_pos ⟨a.val + 1, ha⟩,
    L.prefixWeight_succ a ha]
  ring

/-- Every query `q` in `[y_0, y_{m-1})` lies in a unique elementary interval `[y_a, y_{a+1})`. -/
theorem exists_segment_of_mem_Ico {m : ℕ} (L : LinearCompactor m) (hm : 0 < m) {q : ℝ}
    (hlo : L.pos ⟨0, hm⟩ ≤ q) (hhi : q < L.pos ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) :
    ∃ (a : Fin m) (ha : a.val + 1 < m), L.pos a ≤ q ∧ q < L.pos ⟨a.val + 1, ha⟩ := by
  classical
  set S := Finset.univ.filter (fun i : Fin m => q < L.pos i)
  have hne : S.Nonempty := ⟨⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hhi⟩⟩
  set iStar := S.min' hne
  have hiStar_gt : q < L.pos iStar := (Finset.mem_filter.1 (Finset.min'_mem S hne)).2
  have hiStar_pos : 0 < iStar.val := by
    by_contra h0
    have heq : iStar = ⟨0, hm⟩ := Fin.ext (Nat.le_zero.mp (not_lt.mp h0))
    rw [heq] at hiStar_gt
    linarith
  have hiStar_lt := iStar.isLt
  let a : Fin m := ⟨iStar.val - 1, by omega⟩
  have ha : a.val + 1 < m := by dsimp [a]; omega
  have ha_eq : (⟨a.val + 1, ha⟩ : Fin m) = iStar := Fin.ext (by dsimp [a]; omega)
  refine ⟨a, ha, ?_, ha_eq ▸ hiStar_gt⟩
  by_contra hqlt
  have hmem : a ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hqlt⟩
  have hle := Finset.min'_le S a hmem
  have : iStar.val ≤ iStar.val - 1 := Fin.le_def.1 hle
  omega

/-- Every query `q` in `[y_0, y_{m-1}]` (for `m ≥ 2`) lies in some closed elementary interval
`[y_a, y_{a+1}]`. -/
theorem exists_segment_of_mem_Icc {m : ℕ} (L : LinearCompactor m) (hm : 2 ≤ m) {q : ℝ}
    (hlo : L.pos ⟨0, by omega⟩ ≤ q) (hhi : q ≤ L.pos ⟨m - 1, by omega⟩) :
    ∃ (a : Fin m) (ha : a.val + 1 < m), q ∈ Set.Icc (L.pos a) (L.pos ⟨a.val + 1, ha⟩) := by
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · obtain ⟨a, ha, h1, h2⟩ := L.exists_segment_of_mem_Ico (by omega) hlo hlt
    exact ⟨a, ha, h1, le_of_lt h2⟩
  · refine ⟨⟨m - 2, by omega⟩, by dsimp; omega, ?_, ?_⟩
    · exact le_of_lt (L.pos_strictMono (Fin.lt_def.2 (by dsimp; omega)))
    · have heq : (⟨(⟨m - 2, by omega⟩ : Fin m).val + 1, by dsimp; omega⟩ : Fin m) =
          ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]

/-- Nonnegativity of `rankFn`. -/
theorem rankFn_nonneg {m : ℕ} (L : LinearCompactor m) (q : ℝ) : 0 ≤ L.rankFn q := by
  by_cases hm : m = 0
  · subst hm
    rw [L.rankFn_zero_size]
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    by_cases hlt : q < L.pos ⟨0, hm'⟩
    · rw [L.rankFn_of_lt_first hm' hlt]
    · by_cases hge : L.pos ⟨m - 1, Nat.sub_lt hm' Nat.one_pos⟩ ≤ q
      · rw [L.rankFn_of_last_le hm' hge]
        exact L.totalWeight_nonneg
      · obtain ⟨a, ha, hlo, hhi⟩ := L.exists_segment_of_mem_Ico hm' (not_lt.mp hlt) (not_le.mp hge)
        rw [L.rankFn_on_Ico a ha hlo hhi]
        have hden : 0 < L.pos ⟨a.val + 1, ha⟩ - L.pos a := by linarith
        have hpw := L.prefixWeight_nonneg a
        have hw := L.weight_nonneg ⟨a.val + 1, ha⟩
        have hnum : 0 ≤ q - L.pos a := sub_nonneg.mpr hlo
        positivity

/-- Upper bound `rankFn L q ≤ totalWeight L`. -/
theorem rankFn_le_totalWeight {m : ℕ} (L : LinearCompactor m) (q : ℝ) :
    L.rankFn q ≤ L.totalWeight := by
  by_cases hm : m = 0
  · subst hm
    rw [L.rankFn_zero_size]
    exact L.totalWeight_nonneg
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    by_cases hlt : q < L.pos ⟨0, hm'⟩
    · rw [L.rankFn_of_lt_first hm' hlt]
      exact L.totalWeight_nonneg
    · by_cases hge : L.pos ⟨m - 1, Nat.sub_lt hm' Nat.one_pos⟩ ≤ q
      · rw [L.rankFn_of_last_le hm' hge]
      · obtain ⟨a, ha, hlo, hhi⟩ := L.exists_segment_of_mem_Ico hm' (not_lt.mp hlt) (not_le.mp hge)
        rw [L.rankFn_on_Ico a ha hlo hhi]
        have hden : 0 < L.pos ⟨a.val + 1, ha⟩ - L.pos a := by linarith
        have hfrac : (q - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a) ≤ 1 := by
          rw [div_le_one hden]
          linarith
        have hmul : L.weight ⟨a.val + 1, ha⟩ *
            ((q - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a)) ≤ L.weight ⟨a.val + 1, ha⟩ := by
          calc L.weight ⟨a.val + 1, ha⟩ * ((q - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a))
              ≤ L.weight ⟨a.val + 1, ha⟩ * 1 :=
                mul_le_mul_of_nonneg_left hfrac (L.weight_nonneg _)
            _ = L.weight ⟨a.val + 1, ha⟩ := mul_one _
        calc L.prefixWeight a + L.weight ⟨a.val + 1, ha⟩ *
              ((q - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a))
            ≤ L.prefixWeight a + L.weight ⟨a.val + 1, ha⟩ := by linarith
          _ = L.prefixWeight ⟨a.val + 1, ha⟩ := (L.prefixWeight_succ a ha).symm
          _ ≤ L.totalWeight := L.prefixWeight_le_totalWeight _

/-- Monotonicity of the piecewise-linear rank function `f_L`. -/
theorem rankFn_mono {m : ℕ} (L : LinearCompactor m) : Monotone L.rankFn := by
  intro q₁ q₂ hq
  by_cases hm : m = 0
  · subst hm
    simp only [rankFn_zero_size, le_refl]
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    by_cases h1lt : q₁ < L.pos ⟨0, hm'⟩
    · rw [L.rankFn_of_lt_first hm' h1lt]
      exact L.rankFn_nonneg q₂
    · by_cases h2ge : L.pos ⟨m - 1, Nat.sub_lt hm' Nat.one_pos⟩ ≤ q₂
      · rw [L.rankFn_of_last_le hm' h2ge]
        exact L.rankFn_le_totalWeight q₁
      · have h1ge : L.pos ⟨0, hm'⟩ ≤ q₁ := not_lt.mp h1lt
        have h2lt : q₂ < L.pos ⟨m - 1, Nat.sub_lt hm' Nat.one_pos⟩ := not_le.mp h2ge
        have h1lt' : q₁ < L.pos ⟨m - 1, Nat.sub_lt hm' Nat.one_pos⟩ := lt_of_le_of_lt hq h2lt
        have h2ge' : L.pos ⟨0, hm'⟩ ≤ q₂ := h1ge.trans hq
        obtain ⟨a₁, ha₁, hlo₁, hhi₁⟩ := L.exists_segment_of_mem_Ico hm' h1ge h1lt'
        obtain ⟨a₂, ha₂, hlo₂, hhi₂⟩ := L.exists_segment_of_mem_Ico hm' h2ge' h2lt
        rw [L.rankFn_on_Ico a₁ ha₁ hlo₁ hhi₁, L.rankFn_on_Ico a₂ ha₂ hlo₂ hhi₂]
        by_cases heq : a₁ = a₂
        · subst heq
          have hden : 0 < L.pos ⟨a₁.val + 1, ha₁⟩ - L.pos a₁ := by
            have := L.pos_strictMono (Fin.lt_def.2 (show a₁.val < (⟨a₁.val + 1, ha₁⟩ : Fin m).val
              from by dsimp; omega))
            linarith
          have hdiv : (q₁ - L.pos a₁) / (L.pos ⟨a₁.val + 1, ha₁⟩ - L.pos a₁) ≤
              (q₂ - L.pos a₁) / (L.pos ⟨a₁.val + 1, ha₁⟩ - L.pos a₁) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
          have hmul := mul_le_mul_of_nonneg_left hdiv (L.weight_nonneg ⟨a₁.val + 1, ha₁⟩)
          linarith
        · have ha_lt : a₁ < a₂ := by
            rcases lt_or_gt_of_ne heq with h | h
            · exact h
            · exfalso
              have hle : (⟨a₂.val + 1, ha₂⟩ : Fin m) ≤ a₁ :=
                Fin.le_def.2 (Nat.succ_le_of_lt (Fin.lt_def.1 h))
              have := L.pos_strictMono.monotone hle
              linarith
          have hden1 : 0 < L.pos ⟨a₁.val + 1, ha₁⟩ - L.pos a₁ := by linarith
          have hden2 : 0 < L.pos ⟨a₂.val + 1, ha₂⟩ - L.pos a₂ := by linarith
          have hfrac1 : (q₁ - L.pos a₁) / (L.pos ⟨a₁.val + 1, ha₁⟩ - L.pos a₁) ≤ 1 := by
            rw [div_le_one hden1]; linarith
          have hterm1 : L.weight ⟨a₁.val + 1, ha₁⟩ *
              ((q₁ - L.pos a₁) / (L.pos ⟨a₁.val + 1, ha₁⟩ - L.pos a₁)) ≤
              L.weight ⟨a₁.val + 1, ha₁⟩ := by
            calc L.weight ⟨a₁.val + 1, ha₁⟩ *
                  ((q₁ - L.pos a₁) / (L.pos ⟨a₁.val + 1, ha₁⟩ - L.pos a₁))
                ≤ L.weight ⟨a₁.val + 1, ha₁⟩ * 1 :=
                  mul_le_mul_of_nonneg_left hfrac1 (L.weight_nonneg _)
              _ = L.weight ⟨a₁.val + 1, ha₁⟩ := mul_one _
          have hterm2 : 0 ≤ L.weight ⟨a₂.val + 1, ha₂⟩ *
              ((q₂ - L.pos a₂) / (L.pos ⟨a₂.val + 1, ha₂⟩ - L.pos a₂)) := by
            have hw := L.weight_nonneg ⟨a₂.val + 1, ha₂⟩
            have hnum : 0 ≤ q₂ - L.pos a₂ := sub_nonneg.mpr hlo₂
            positivity
          have hpw : L.prefixWeight ⟨a₁.val + 1, ha₁⟩ ≤ L.prefixWeight a₂ :=
            L.prefixWeight_mono (Fin.le_def.2 (Nat.succ_le_of_lt (Fin.lt_def.1 ha_lt)))
          have hsucc := L.prefixWeight_succ a₁ ha₁
          linarith

/-! ### Valid Compactions and Endpoint Restriction (`main.tex:223-238`) -/

/-- A linear compactor `L'` is a valid compaction of `L` (`main.tex:227-230`): its endpoints
form a subset of those of `L`, total weight is conserved, and ranks agree at every retained
endpoint. -/
def IsValidCompaction {m m' : ℕ} (L : LinearCompactor m) (L' : LinearCompactor m') : Prop :=
  Set.range L'.pos ⊆ Set.range L.pos ∧
  L'.totalWeight = L.totalWeight ∧
  ∀ j : Fin m', L'.rankFn (L'.pos j) = L.rankFn (L'.pos j)

/-- Retained endpoints form a subset of the original endpoints. -/
theorem IsValidCompaction.range_subset {m m' : ℕ} {L : LinearCompactor m} {L' : LinearCompactor m'}
    (h : IsValidCompaction L L') : Set.range L'.pos ⊆ Set.range L.pos := h.1

/-- Valid compaction conserves total weight. -/
theorem IsValidCompaction.totalWeight_eq {m m' : ℕ} {L : LinearCompactor m}
    {L' : LinearCompactor m'} (h : IsValidCompaction L L') : L'.totalWeight = L.totalWeight :=
  h.2.1

/-- Valid compaction preserves rank at every retained endpoint. -/
theorem IsValidCompaction.rankFn_eq {m m' : ℕ} {L : LinearCompactor m} {L' : LinearCompactor m'}
    (h : IsValidCompaction L L') (j : Fin m') : L'.rankFn (L'.pos j) = L.rankFn (L'.pos j) :=
  h.2.2 j

/-- `L'` retains the leftmost and rightmost endpoints of `L`. -/
def RetainsEndpoints {m m' : ℕ} (L : LinearCompactor m) (L' : LinearCompactor m') : Prop :=
  ∀ (hm : 0 < m) (hm' : 0 < m'),
    L'.pos ⟨0, hm'⟩ = L.pos ⟨0, hm⟩ ∧
    L'.pos ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩ = L.pos ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩

/-- Leftmost endpoint is preserved under `RetainsEndpoints`. -/
theorem RetainsEndpoints.first_eq {m m' : ℕ} {L : LinearCompactor m} {L' : LinearCompactor m'}
    (h : RetainsEndpoints L L') (hm : 0 < m) (hm' : 0 < m') :
    L'.pos ⟨0, hm'⟩ = L.pos ⟨0, hm⟩ := (h hm hm').1

/-- Rightmost endpoint is preserved under `RetainsEndpoints`. -/
theorem RetainsEndpoints.last_eq {m m' : ℕ} {L : LinearCompactor m} {L' : LinearCompactor m'}
    (h : RetainsEndpoints L L') (hm : 0 < m) (hm' : 0 < m') :
    L'.pos ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩ = L.pos ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
  (h hm hm').2

/-- Restrict a linear compactor `L` to the strictly ordered subset of indices given by
`ι : Fin m' ↪o Fin m`, assigning each retained endpoint the finite difference of cumulative
weights so that ranks are preserved on the retained set. -/
def restrict {m m' : ℕ} (L : LinearCompactor m) (ι : Fin m' ↪o Fin m) : LinearCompactor m' where
  pos j := L.pos (ι j)
  weight j :=
    if h : j.val = 0 then L.prefixWeight (ι j)
    else L.prefixWeight (ι j) - L.prefixWeight (ι ⟨j.val - 1, by omega⟩)
  pos_strictMono := L.pos_strictMono.comp ι.strictMono
  weight_nonneg j := by
    by_cases h : j.val = 0
    · simp only [h, ↓reduceDIte]
      exact L.prefixWeight_nonneg _
    · simp only [h, ↓reduceDIte, sub_nonneg]
      exact L.prefixWeight_mono (ι.monotone (Fin.le_def.2 (by dsimp; omega)))

/-- Position formula for `restrict`. -/
theorem restrict_pos {m m' : ℕ} (L : LinearCompactor m) (ι : Fin m' ↪o Fin m) (j : Fin m') :
    (L.restrict ι).pos j = L.pos (ι j) := by
  unfold restrict
  exact (rfl : L.pos (ι j) = _)

/-- Prefix weights of `L.restrict ι` match the original prefix weights at retained indices. -/
theorem restrict_prefixWeight {m m' : ℕ} (L : LinearCompactor m) (ι : Fin m' ↪o Fin m)
    (j : Fin m') : (L.restrict ι).prefixWeight j = L.prefixWeight (ι j) := by
  induction hj : j.val generalizing j with
  | zero =>
    have hm' : 0 < m' := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hjeq : j = ⟨0, hm'⟩ := Fin.ext hj
    rw [hjeq, (L.restrict ι).prefixWeight_zero hm']
    simp [restrict]
  | succ k ih =>
    let jPrev : Fin m' := ⟨k, by omega⟩
    have hjPrev_lt : jPrev.val + 1 < m' := by dsimp [jPrev]; omega
    have hjeq : j = ⟨jPrev.val + 1, hjPrev_lt⟩ := Fin.ext (by dsimp [jPrev]; omega)
    rw [hjeq, (L.restrict ι).prefixWeight_succ jPrev hjPrev_lt, ih jPrev rfl]
    have hne : (⟨jPrev.val + 1, hjPrev_lt⟩ : Fin m').val ≠ 0 := by dsimp [jPrev]; omega
    have hwt : (L.restrict ι).weight ⟨jPrev.val + 1, hjPrev_lt⟩ =
        L.prefixWeight (ι ⟨jPrev.val + 1, hjPrev_lt⟩) - L.prefixWeight (ι jPrev) := by
      simp only [restrict, hne, ↓reduceDIte]
      have hidx : (⟨(⟨jPrev.val + 1, hjPrev_lt⟩ : Fin m').val - 1, by omega⟩ : Fin m') =
          jPrev := Fin.ext (by dsimp [jPrev])
      rw [hidx]
    rw [hwt]
    ring

/-- Leftmost weight of `L.restrict ι` when `ι` retains index `0`. -/
theorem restrict_weight_zero {m m' : ℕ} (L : LinearCompactor m) (ι : Fin m' ↪o Fin m)
    (hm : 0 < m) (hm' : 0 < m') (hfirst : ι ⟨0, hm'⟩ = ⟨0, hm⟩) :
    (L.restrict ι).weight ⟨0, hm'⟩ = L.weight ⟨0, hm⟩ := by
  rw [← (L.restrict ι).prefixWeight_zero hm', L.restrict_prefixWeight ι, hfirst,
    L.prefixWeight_zero hm]

/-- `L.restrict ι` is a valid compaction whenever `ι` retains the rightmost endpoint. -/
theorem restrict_isValidCompaction {m m' : ℕ} (L : LinearCompactor m) (ι : Fin m' ↪o Fin m)
    (hlast : ∀ (hm : 0 < m) (hm' : 0 < m'),
      ι ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩ = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
    (hzero : m' = 0 → L.totalWeight = 0) :
    IsValidCompaction L (L.restrict ι) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨ι j, (L.restrict_pos ι j).symm⟩
  · by_cases hm' : m' = 0
    · subst hm'
      simp only [totalWeight, Finset.univ_eq_empty, Finset.sum_empty]
      exact (hzero rfl).symm
    · have hm'_pos : 0 < m' := Nat.pos_of_ne_zero hm'
      have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (ι ⟨0, hm'_pos⟩).isLt
      rw [← (L.restrict ι).prefixWeight_last hm'_pos, L.restrict_prefixWeight ι,
        hlast hm_pos hm'_pos, L.prefixWeight_last hm_pos]
  · intro j
    rw [(L.restrict ι).rankFn_pos j, L.restrict_prefixWeight ι, restrict_pos, L.rankFn_pos]

/-- `L.restrict ι` retains endpoints whenever `ι` maps `0` to `0` and `m' - 1` to `m - 1`. -/
theorem restrict_retainsEndpoints {m m' : ℕ} (L : LinearCompactor m) (ι : Fin m' ↪o Fin m)
    (hfirst : ∀ (hm : 0 < m) (hm' : 0 < m'), ι ⟨0, hm'⟩ = ⟨0, hm⟩)
    (hlast : ∀ (hm : 0 < m) (hm' : 0 < m'),
      ι ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩ = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) :
    RetainsEndpoints L (L.restrict ι) := by
  intro hm hm'
  exact ⟨by rw [restrict_pos, hfirst hm hm'], by rw [restrict_pos, hlast hm hm']⟩

/-- Every valid compaction `L'` of `L` is canonically equal to `L.restrict ι` for an order
embedding `ι : Fin m' ↪o Fin m`. -/
theorem exists_orderEmbedding_of_isValidCompaction {m m' : ℕ} {L : LinearCompactor m}
    {L' : LinearCompactor m'} (hvalid : IsValidCompaction L L') :
    ∃ ι : Fin m' ↪o Fin m, L' = L.restrict ι := by
  classical
  have hex : ∀ j : Fin m', ∃ i : Fin m, L.pos i = L'.pos j := fun j =>
    hvalid.1 ⟨j, rfl⟩
  let f : Fin m' → Fin m := fun j => (hex j).choose
  have hf : ∀ j : Fin m', L.pos (f j) = L'.pos j := fun j => (hex j).choose_spec
  have hstrict : StrictMono f := by
    intro a b hab
    exact L.pos_strictMono.lt_iff_lt.1 (by rw [hf a, hf b]; exact L'.pos_strictMono hab)
  let ι : Fin m' ↪o Fin m := OrderEmbedding.ofStrictMono f hstrict
  refine ⟨ι, ?_⟩
  ext j
  · rw [restrict_pos]
    exact (hf j).symm
  · have hpw : ∀ k : Fin m', L'.prefixWeight k = L.prefixWeight (ι k) := fun k => by
      have h := hvalid.2.2 k
      rw [L'.rankFn_pos k, ← hf k, L.rankFn_pos] at h
      exact h
    by_cases hj : j.val = 0
    · have hm' : 0 < m' := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hjeq : j = ⟨0, hm'⟩ := Fin.ext hj
      subst hjeq
      have := hpw ⟨0, hm'⟩
      rw [L'.prefixWeight_zero hm'] at this
      simp only [restrict, ↓reduceDIte]
      exact this
    · have hjlt := j.isLt
      let jPrev : Fin m' := ⟨j.val - 1, by omega⟩
      have hlt : jPrev.val + 1 < m' := by dsimp [jPrev]; omega
      have hjeq : j = ⟨jPrev.val + 1, hlt⟩ := Fin.ext (by dsimp [jPrev]; omega)
      have hsucc := L'.prefixWeight_succ jPrev hlt
      have h1 := hpw j
      have h2 := hpw jPrev
      rw [← hjeq] at hsucc
      simp only [restrict, hj, ↓reduceDIte]
      change L'.weight j = L.prefixWeight (ι j) - L.prefixWeight (ι jPrev)
      linarith

/-- Valid endpoint-retaining compactions agree identically outside `[y_0, y_{m-1})`. -/
theorem retainsEndpoints_eq_outside {m m' : ℕ} {L : LinearCompactor m}
    {L' : LinearCompactor m'} (hm : 0 < m) (hm' : 0 < m')
    (hvalid : IsValidCompaction L L') (hend : RetainsEndpoints L L') {x : ℝ}
    (hx : x < L.pos ⟨0, hm⟩ ∨ L.pos ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ x) :
    L.rankFn x = L'.rankFn x := by
  rcases hend hm hm' with ⟨h0, hlast⟩
  rcases hx with hlt | hge
  · rw [L.rankFn_of_lt_first hm hlt, L'.rankFn_of_lt_first hm' (h0.symm ▸ hlt)]
  · rw [L.rankFn_of_last_le hm hge, L'.rankFn_of_last_le hm' (hlast.symm ▸ hge), hvalid.2.1]

/-- Auxiliary affine-extremum bound: an affine function on `[a, b]` attains its maximum absolute
value at an endpoint. -/
private theorem abs_affine_le_max_endpoints {a b x yA yB : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) :
    |(1 - (x - a) / (b - a)) * yA + ((x - a) / (b - a)) * yB| ≤ max |yA| |yB| := by
  set t := (x - a) / (b - a)
  have hden : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hden)
  have ht1 : t ≤ 1 := (div_le_one hden).2 (sub_le_sub_right hx.2 a)
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have htri : |(1 - t) * yA + t * yB| ≤ (1 - t) * |yA| + t * |yB| := by
    calc |(1 - t) * yA + t * yB|
        ≤ |(1 - t) * yA| + |t * yB| := abs_add_le _ _
      _ = |1 - t| * |yA| + |t| * |yB| := by rw [abs_mul, abs_mul]
      _ = (1 - t) * |yA| + t * |yB| := by rw [abs_of_nonneg h1mt, abs_of_nonneg ht0]
  have h1 : (1 - t) * |yA| ≤ (1 - t) * max |yA| |yB| :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) h1mt
  have h2 : t * |yB| ≤ t * max |yA| |yB| :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
  linarith

/-- On any elementary interval `[z_a, z_{a+1}]` of `L`, the rank difference `|f(x) - f'(x)|`
is bounded by the maximum of the endpoint errors at `z_a` and `z_{a+1}`. -/
theorem abs_rankFn_sub_le_max_segment {m m' : ℕ} {L : LinearCompactor m}
    {L' : LinearCompactor m'} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    (hvalid : IsValidCompaction L L') (hend : RetainsEndpoints L L')
    (a : Fin m) (ha : a.val + 1 < m) {x : ℝ}
    (hx : x ∈ Set.Icc (L.pos a) (L.pos ⟨a.val + 1, ha⟩)) :
    |L.rankFn x - L'.rankFn x| ≤
      max |L.rankFn (L.pos a) - L'.rankFn (L.pos a)|
        |L.rankFn (L.pos ⟨a.val + 1, ha⟩) - L'.rankFn (L.pos ⟨a.val + 1, ha⟩)| := by
  obtain ⟨ι, rfl⟩ := exists_orderEmbedding_of_isValidCompaction hvalid
  have hm0 : 0 < m := by omega
  have hm'0 : 0 < m' := by omega
  rcases hend hm0 hm'0 with ⟨h0, hlast⟩
  have hι0 : ι ⟨0, hm'0⟩ = ⟨0, hm0⟩ := L.pos_strictMono.injective (by rwa [← restrict_pos])
  have hιlast : ι ⟨m' - 1, Nat.sub_lt hm'0 Nat.one_pos⟩ =
      ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ :=
    L.pos_strictMono.injective (by rwa [← restrict_pos])
  let S := Finset.univ.filter (fun j : Fin m' => ι j ≤ a)
  have h0mem : (⟨0, hm'0⟩ : Fin m') ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hι0]
    exact Fin.le_def.2 (Nat.zero_le _)
  set j := S.max' ⟨⟨0, hm'0⟩, h0mem⟩
  have hj_le : ι j ≤ a := (Finset.mem_filter.1 (Finset.max'_mem S _)).2
  have hj_lt : j.val + 1 < m' := by
    have hjislt := j.isLt
    by_contra hge
    have hjeq : j = ⟨m' - 1, Nat.sub_lt hm'0 Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    rw [hjeq, hιlast] at hj_le
    have : m - 1 ≤ a.val := Fin.le_def.1 hj_le
    omega
  have ha1_le : (⟨a.val + 1, ha⟩ : Fin m) ≤ ι ⟨j.val + 1, hj_lt⟩ := by
    by_contra hgt
    have hle : ι ⟨j.val + 1, hj_lt⟩ ≤ a := by
      have : (ι ⟨j.val + 1, hj_lt⟩).val < a.val + 1 := Fin.lt_def.1 (not_le.mp hgt)
      exact Fin.le_def.2 (by omega)
    have hmem : (⟨j.val + 1, hj_lt⟩ : Fin m') ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
    have hmax := Finset.le_max' S _ hmem
    have : j.val + 1 ≤ j.val := Fin.le_def.1 hmax
    omega
  have hlo' : (L.restrict ι).pos j ≤ L.pos a := L.pos_strictMono.monotone hj_le
  have hhi' : L.pos ⟨a.val + 1, ha⟩ ≤ (L.restrict ι).pos ⟨j.val + 1, hj_lt⟩ :=
    L.pos_strictMono.monotone ha1_le
  have hpos_lt : L.pos a < L.pos ⟨a.val + 1, ha⟩ :=
    L.pos_strictMono (Fin.lt_def.2 (by dsimp; omega))
  have hseg_x : x ∈ Set.Icc ((L.restrict ι).pos j) ((L.restrict ι).pos ⟨j.val + 1, hj_lt⟩) :=
    ⟨hlo'.trans hx.1, hx.2.trans hhi'⟩
  have hseg_a : L.pos a ∈
      Set.Icc ((L.restrict ι).pos j) ((L.restrict ι).pos ⟨j.val + 1, hj_lt⟩) :=
    ⟨hlo', (le_of_lt hpos_lt).trans hhi'⟩
  have hseg_b : L.pos ⟨a.val + 1, ha⟩ ∈
      Set.Icc ((L.restrict ι).pos j) ((L.restrict ι).pos ⟨j.val + 1, hj_lt⟩) :=
    ⟨hlo'.trans (le_of_lt hpos_lt), hhi'⟩
  have hf_x := L.rankFn_eq_convex_on_segment a ha hx
  have hf'_x := (L.restrict ι).rankFn_on_segment j hj_lt hseg_x
  have hf'_a := (L.restrict ι).rankFn_on_segment j hj_lt hseg_a
  have hf'_b := (L.restrict ι).rankFn_on_segment j hj_lt hseg_b
  have hden_ab : L.pos ⟨a.val + 1, ha⟩ - L.pos a ≠ 0 := ne_of_gt (sub_pos.mpr hpos_lt)
  have hden_j : (L.restrict ι).pos ⟨j.val + 1, hj_lt⟩ - (L.restrict ι).pos j ≠ 0 := by
    have hlt : (L.restrict ι).pos j < (L.restrict ι).pos ⟨j.val + 1, hj_lt⟩ :=
      (L.restrict ι).pos_strictMono (Fin.lt_def.2 (Nat.lt_succ_self j.val))
    exact ne_of_gt (sub_pos.mpr hlt)
  have hdiff : L.rankFn x - (L.restrict ι).rankFn x =
      (1 - (x - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a)) *
        (L.rankFn (L.pos a) - (L.restrict ι).rankFn (L.pos a)) +
      ((x - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a)) *
        (L.rankFn (L.pos ⟨a.val + 1, ha⟩) - (L.restrict ι).rankFn (L.pos ⟨a.val + 1, ha⟩)) := by
    rw [hf_x, hf'_x, hf'_a, hf'_b]
    field_simp [hden_ab, hden_j]
    ring
  rw [hdiff]
  exact abs_affine_le_max_endpoints hpos_lt hx

/-- Every pointwise compaction error `|f(x) - f'(x)|` (`x : ℝ`) is bounded by the error at
some original endpoint `z_i ∈ Z`. -/
theorem abs_rankFn_sub_le_endpoint {m m' : ℕ} {L : LinearCompactor m}
    {L' : LinearCompactor m'} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    (hvalid : IsValidCompaction L L') (hend : RetainsEndpoints L L') (x : ℝ) :
    ∃ i : Fin m, |L.rankFn x - L'.rankFn x| ≤ |L.rankFn (L.pos i) - L'.rankFn (L.pos i)| := by
  have hm0 : 0 < m := by omega
  have hm'0 : 0 < m' := by omega
  by_cases hlt : x < L.pos ⟨0, hm0⟩
  · refine ⟨⟨0, hm0⟩, ?_⟩
    rw [retainsEndpoints_eq_outside hm0 hm'0 hvalid hend (Or.inl hlt), sub_self, abs_zero]
    exact abs_nonneg _
  · by_cases hge : L.pos ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ ≤ x
    · refine ⟨⟨0, hm0⟩, ?_⟩
      rw [retainsEndpoints_eq_outside hm0 hm'0 hvalid hend (Or.inr hge), sub_self, abs_zero]
      exact abs_nonneg _
    · obtain ⟨a, ha, hx⟩ :=
        L.exists_segment_of_mem_Icc hm (not_lt.mp hlt) (le_of_lt (not_le.mp hge))
      have hmax := abs_rankFn_sub_le_max_segment hm hm' hvalid hend a ha hx
      rcases le_total |L.rankFn (L.pos a) - L'.rankFn (L.pos a)|
          |L.rankFn (L.pos ⟨a.val + 1, ha⟩) - L'.rankFn (L.pos ⟨a.val + 1, ha⟩)| with hle | hle
      · rw [max_eq_right hle] at hmax
        exact ⟨⟨a.val + 1, ha⟩, hmax⟩
      · rw [max_eq_left hle] at hmax
        exact ⟨a, hmax⟩

/-- **Lemma `lma:discarded-endpoints`** (`main.tex:316-345`):
for any valid endpoint-retaining compaction `L'` of `L` with strictly fewer endpoints
(`2 ≤ m' < m`), there exists a discarded endpoint `z_i ∈ Z \ Z'` achieving the supremum
error `sup_{x ∈ [z₁, zₘ]} |f(x) - f'(x)|`. -/
theorem exists_discarded_endpoint_eq_sup_error {m m' : ℕ} {L : LinearCompactor m}
    {L' : LinearCompactor m'} (hm : 2 ≤ m) (hm' : 2 ≤ m') (hlt : m' < m)
    (hvalid : IsValidCompaction L L') (hend : RetainsEndpoints L L') :
    ∃ i : Fin m, L.pos i ∉ Set.range L'.pos ∧
      sSup {y : ℝ | ∃ x ∈ Set.Icc (L.pos ⟨0, by omega⟩) (L.pos ⟨m - 1, by omega⟩),
        y = |L.rankFn x - L'.rankFn x|} =
      |L.rankFn (L.pos i) - L'.rankFn (L.pos i)| := by
  classical
  set D := Finset.univ.filter (fun i : Fin m => L.pos i ∉ Set.range L'.pos)
  have hDne : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i : Fin m, L.pos i ∈ Set.range L'.pos := by
      intro i
      by_contra hnot
      have hmem : i ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty i hmem
    have hcard : Fintype.card (Fin m) ≤ Fintype.card (Fin m') := by
      let g : Fin m → Fin m' := fun i => (hall i).choose
      have hg : Function.Injective g := by
        intro a b hab
        have ha := (hall a).choose_spec
        have hb := (hall b).choose_spec
        exact L.pos_strictMono.injective (ha.symm.trans ((congrArg L'.pos hab).trans hb))
      exact Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨iMax, hiMax_mem, hiMax_ge⟩ :=
    Finset.exists_max_image D (fun i : Fin m => |L.rankFn (L.pos i) - L'.rankFn (L.pos i)|) hDne
  have hiMax_not : L.pos iMax ∉ Set.range L'.pos := (Finset.mem_filter.1 hiMax_mem).2
  refine ⟨iMax, hiMax_not, ?_⟩
  set E := {y : ℝ | ∃ x ∈ Set.Icc (L.pos ⟨0, by omega⟩) (L.pos ⟨m - 1, by omega⟩),
    y = |L.rankFn x - L'.rankFn x|}
  have hmemE : |L.rankFn (L.pos iMax) - L'.rankFn (L.pos iMax)| ∈ E := by
    have hiMax_lt := iMax.isLt
    refine ⟨L.pos iMax, ⟨?_, ?_⟩, rfl⟩
    · exact L.pos_strictMono.monotone (Fin.le_def.2 (Nat.zero_le _))
    · exact L.pos_strictMono.monotone (Fin.le_def.2 (by dsimp; omega))
  have hub : ∀ y ∈ E, y ≤ |L.rankFn (L.pos iMax) - L'.rankFn (L.pos iMax)| := by
    rintro _ ⟨x, _, rfl⟩
    obtain ⟨i, hi⟩ := abs_rankFn_sub_le_endpoint hm hm' hvalid hend x
    by_cases hret : L.pos i ∈ Set.range L'.pos
    · obtain ⟨j, hj⟩ := hret
      have hzero : L.rankFn (L.pos i) - L'.rankFn (L.pos i) = 0 := by
        rw [← hj, hvalid.2.2 j, sub_self]
      rw [hzero, abs_zero] at hi
      exact hi.trans (abs_nonneg _)
    · exact hi.trans (hiMax_ge i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hret⟩))
  exact le_antisymm (csSup_le ⟨_, hmemE⟩ hub) (le_csSup ⟨_, hub⟩ hmemE)

/-- Global supremum compaction error `sup_{x : ℝ} |f_L(x) - f_{L'}(x)|`. -/
noncomputable def compactionSupError {m m' : ℕ} (L : LinearCompactor m)
    (L' : LinearCompactor m') : ℝ :=
  sSup (Set.range fun x : ℝ => |L.rankFn x - L'.rankFn x|)

/-- The global supremum compaction error is attained at some original endpoint `z_i ∈ Z`. -/
theorem compactionSupError_eq_max_endpoints {m m' : ℕ} {L : LinearCompactor m}
    {L' : LinearCompactor m'} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    (hvalid : IsValidCompaction L L') (hend : RetainsEndpoints L L') :
    ∃ i : Fin m, compactionSupError L L' = |L.rankFn (L.pos i) - L'.rankFn (L.pos i)| := by
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨iMax, _, hiMax_ge⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin m => |L.rankFn (L.pos i) - L'.rankFn (L.pos i)|) huniv
  refine ⟨iMax, ?_⟩
  unfold compactionSupError
  have hmem : |L.rankFn (L.pos iMax) - L'.rankFn (L.pos iMax)| ∈
      Set.range (fun x : ℝ => |L.rankFn x - L'.rankFn x|) := ⟨L.pos iMax, rfl⟩
  have hub : ∀ y ∈ Set.range (fun x : ℝ => |L.rankFn x - L'.rankFn x|),
      y ≤ |L.rankFn (L.pos iMax) - L'.rankFn (L.pos iMax)| := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := abs_rankFn_sub_le_endpoint hm hm' hvalid hend x
    exact hi.trans (hiMax_ge i (Finset.mem_univ _))
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

/-- Pointwise rank difference is bounded by `compactionSupError`. -/
theorem abs_rankFn_sub_le_compactionSupError {m m' : ℕ} {L : LinearCompactor m}
    {L' : LinearCompactor m'} (x : ℝ) :
    |L.rankFn x - L'.rankFn x| ≤ compactionSupError L L' := by
  unfold compactionSupError
  refine le_csSup ?_ ⟨x, rfl⟩
  refine ⟨L.totalWeight + L'.totalWeight, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 := L.rankFn_nonneg y
  have h2 := L.rankFn_le_totalWeight y
  have h3 := L'.rankFn_nonneg y
  have h4 := L'.rankFn_le_totalWeight y
  rw [abs_le]
  constructor <;> linarith

/-- Upper-bounding `compactionSupError` from a uniform pointwise error bound. -/
theorem compactionSupError_le {m m' : ℕ} {L : LinearCompactor m} {L' : LinearCompactor m'}
    {B : ℝ} (hB : ∀ x : ℝ, |L.rankFn x - L'.rankFn x| ≤ B) :
    compactionSupError L L' ≤ B := by
  unfold compactionSupError
  refine csSup_le ⟨|L.rankFn 0 - L'.rankFn 0|, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨x, rfl⟩
  exact hB x

/-! ### Lemma `lma:displaced-weight` (`main.tex:295-312`): Counterexample and Sharp Repair -/

/-- A maximal continuous run of removed elements strictly between retained endpoints `a < b`:
`a` and `b` are retained (`a, b ∈ S`), at least one index lies strictly between them, and
every `j` with `a < j < b` is removed (`j ∉ S`). -/
def IsRemovedRun {m : ℕ} (S : Finset (Fin m)) (a b : Fin m) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ (∃ j : Fin m, a < j ∧ j < b) ∧
    ∀ j : Fin m, a < j → j < b → j ∉ S

/-- Left endpoint of a removed run belongs to `S`. -/
theorem IsRemovedRun.left_mem {m : ℕ} {S : Finset (Fin m)} {a b : Fin m}
    (h : IsRemovedRun S a b) : a ∈ S := h.1

/-- Right endpoint of a removed run belongs to `S`. -/
theorem IsRemovedRun.right_mem {m : ℕ} {S : Finset (Fin m)} {a b : Fin m}
    (h : IsRemovedRun S a b) : b ∈ S := h.2.1

/-- Left endpoint is strictly smaller than right endpoint in a removed run. -/
theorem IsRemovedRun.lt {m : ℕ} {S : Finset (Fin m)} {a b : Fin m}
    (h : IsRemovedRun S a b) : a < b := h.2.2.1

/-- Every index strictly inside a removed run is outside `S`. -/
theorem IsRemovedRun.not_mem {m : ℕ} {S : Finset (Fin m)} {a b j : Fin m}
    (h : IsRemovedRun S a b) (haj : a < j) (hjb : j < b) : j ∉ S := h.2.2.2.2 j haj hjb

/-- Total weight `F = ∑_{a < i < b} w(z_i)` of a continuous removed run strictly between
`a` and `b` (`main.tex:301`). -/
def runWeight {m : ℕ} (L : LinearCompactor m) (a b : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => a < i ∧ i < b), L.weight i

/-- Run weight plus the right-endpoint weight equals the prefix-weight difference
across `(a, b]`. -/
theorem runWeight_add_weight_eq_prefixWeight_sub {m : ℕ} (L : LinearCompactor m)
    {a b : Fin m} (hab : a < b) :
    L.runWeight a b + L.weight b = L.prefixWeight b - L.prefixWeight a := by
  rw [L.prefixWeight_sub (le_of_lt hab)]
  unfold runWeight
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => a < i ∧ i < b)) {b} := by
    rw [Finset.disjoint_singleton_right]
    simp
  have hunion : Finset.univ.filter (fun i : Fin m => a < i ∧ i < b) ∪ {b} =
      Finset.univ.filter (fun i : Fin m => a < i ∧ i ≤ b) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨h1, le_of_lt h2⟩
      · exact ⟨hab, le_rfl⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with hlt | rfl
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr rfl
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]

/-- **Repaired Lemma `lma:displaced-weight`** (`main.tex:295-312`):
for any interior removed run `(a, b)` with retained endpoints `z_a, z_b ∈ Z'` and any removed
index `a < j < b`, the rank error satisfies the sharp bound
`|f(z_j) - f'(z_j)| ≤ F + w(z_b) = f(z_b) - f(z_a)`. -/
theorem displaced_weight_repaired_point {m m' : ℕ} {L : LinearCompactor m}
    {L' : LinearCompactor m'} (hvalid : IsValidCompaction L L')
    {a b j : Fin m} {k : Fin m'} (hk : k.val + 1 < m')
    (ha : L'.pos k = L.pos a) (hb : L'.pos ⟨k.val + 1, hk⟩ = L.pos b)
    (haj : a < j) (hjb : j < b) :
    |L.rankFn (L.pos j) - L'.rankFn (L.pos j)| ≤ L.runWeight a b + L.weight b := by
  have hab : a < b := haj.trans hjb
  have hpos_a_lt_j : L.pos a < L.pos j := L.pos_strictMono haj
  have hpos_j_lt_b : L.pos j < L.pos b := L.pos_strictMono hjb
  have hseg : L.pos j ∈ Set.Icc (L'.pos k) (L'.pos ⟨k.val + 1, hk⟩) := by
    rw [ha, hb]
    exact ⟨le_of_lt hpos_a_lt_j, le_of_lt hpos_j_lt_b⟩
  have hf'_j := L'.rankFn_on_segment k hk hseg
  have hf'_k : L'.prefixWeight k = L.prefixWeight a := by
    have h := hvalid.2.2 k
    rw [L'.rankFn_pos k, ha, L.rankFn_pos a] at h
    exact h
  have hf'_k1 : L'.prefixWeight ⟨k.val + 1, hk⟩ = L.prefixWeight b := by
    have h := hvalid.2.2 ⟨k.val + 1, hk⟩
    rw [L'.rankFn_pos ⟨k.val + 1, hk⟩, hb, L.rankFn_pos b] at h
    exact h
  have hwt_k1 : L'.weight ⟨k.val + 1, hk⟩ = L.prefixWeight b - L.prefixWeight a := by
    have hsucc := L'.prefixWeight_succ k hk
    linarith
  have hsum_eq : L.prefixWeight b - L.prefixWeight a = L.runWeight a b + L.weight b := by
    rw [L.prefixWeight_sub (le_of_lt hab)]
    unfold runWeight
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => a < i ∧ i < b)) {b} := by
      rw [Finset.disjoint_singleton_right]
      simp
    have hunion : Finset.univ.filter (fun i : Fin m => a < i ∧ i < b) ∪ {b} =
        Finset.univ.filter (fun i : Fin m => a < i ∧ i ≤ b) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1, le_of_lt h2⟩
        · exact ⟨hab, le_rfl⟩
      · rintro ⟨h1, h2⟩
        rcases lt_or_eq_of_le h2 with hlt | rfl
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr rfl
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have hf_j : L.rankFn (L.pos j) = L.prefixWeight j := L.rankFn_pos j
  have hlo_f : L.prefixWeight a ≤ L.prefixWeight j := L.prefixWeight_mono (le_of_lt haj)
  have hhi_f : L.prefixWeight j ≤ L.prefixWeight b := L.prefixWeight_mono (le_of_lt hjb)
  have hden : 0 < L.pos b - L.pos a := by linarith
  have hlam0 : 0 ≤ (L.pos j - L.pos a) / (L.pos b - L.pos a) :=
    div_nonneg (by linarith) (le_of_lt hden)
  have hlam1 : (L.pos j - L.pos a) / (L.pos b - L.pos a) ≤ 1 :=
    (div_le_one hden).2 (by linarith)
  have hdiff_nn : 0 ≤ L.prefixWeight b - L.prefixWeight a :=
    sub_nonneg.mpr (L.prefixWeight_mono (le_of_lt hab))
  rw [hf_j, hf'_j, hf'_k, hwt_k1, ha, hb]
  have hlo_f' : 0 ≤ (L.prefixWeight b - L.prefixWeight a) *
      ((L.pos j - L.pos a) / (L.pos b - L.pos a)) :=
    mul_nonneg hdiff_nn hlam0
  have hhi_f' : (L.prefixWeight b - L.prefixWeight a) *
      ((L.pos j - L.pos a) / (L.pos b - L.pos a)) ≤ L.prefixWeight b - L.prefixWeight a := by
    calc (L.prefixWeight b - L.prefixWeight a) * ((L.pos j - L.pos a) / (L.pos b - L.pos a))
        ≤ (L.prefixWeight b - L.prefixWeight a) * 1 :=
          mul_le_mul_of_nonneg_left hlam1 hdiff_nn
      _ = L.prefixWeight b - L.prefixWeight a := mul_one _
  rw [← hsum_eq, abs_le]
  constructor <;> linarith

/-- **Repaired Lemma `lma:displaced-weight` (global form)** (`main.tex:295-312`):
for every endpoint `z_j ∈ Z`, either `z_j ∈ Z'` (error `0`), or `z_j` lies in a unique
maximal removed run `(a, b)` between retained endpoints `z_a, z_b ∈ Z'` and satisfies
`|f(z_j) - f'(z_j)| ≤ runWeight L a b + L.weight b`. -/
theorem displaced_weight_repaired {m m' : ℕ} {L : LinearCompactor m}
    {L' : LinearCompactor m'} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    (hvalid : IsValidCompaction L L') (hend : RetainsEndpoints L L') (j : Fin m) :
    L.rankFn (L.pos j) - L'.rankFn (L.pos j) = 0 ∨
      ∃ a b : Fin m, IsRemovedRun (Finset.univ.filter fun i : Fin m => L.pos i ∈ Set.range L'.pos)
          a b ∧ a < j ∧ j < b ∧
        |L.rankFn (L.pos j) - L'.rankFn (L.pos j)| ≤ L.runWeight a b + L.weight b := by
  classical
  by_cases hret : L.pos j ∈ Set.range L'.pos
  · left
    obtain ⟨k, hk⟩ := hret
    rw [← hk, hvalid.2.2 k, sub_self]
  · right
    obtain ⟨ι, rfl⟩ := exists_orderEmbedding_of_isValidCompaction hvalid
    have hm0 : 0 < m := by omega
    have hm'0 : 0 < m' := by omega
    rcases hend hm0 hm'0 with ⟨h0, hlast⟩
    have hι0 : ι ⟨0, hm'0⟩ = ⟨0, hm0⟩ := L.pos_strictMono.injective (by rwa [← restrict_pos])
    have hιlast : ι ⟨m' - 1, Nat.sub_lt hm'0 Nat.one_pos⟩ =
        ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ :=
      L.pos_strictMono.injective (by rwa [← restrict_pos])
    set S := Finset.univ.filter (fun k : Fin m' => ι k < j)
    have h0lt : ι ⟨0, hm'0⟩ < j := by
      rw [hι0]
      by_contra hle
      have hjeq : j = ⟨0, hm0⟩ := Fin.ext (Nat.le_zero.mp (not_lt.mp hle))
      exact hret ⟨⟨0, hm'0⟩, by rw [restrict_pos, hι0, hjeq]⟩
    have hSne : S.Nonempty := ⟨⟨0, hm'0⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0lt⟩⟩
    set k := S.max' hSne
    have hk_lt_j : ι k < j := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
    have hk_succ : k.val + 1 < m' := by
      have hkislt := k.isLt
      have hjislt := j.isLt
      by_contra hge
      have hkeq : k = ⟨m' - 1, Nat.sub_lt hm'0 Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      rw [hkeq, hιlast] at hk_lt_j
      have : m - 1 < j.val := Fin.lt_def.1 hk_lt_j
      omega
    have hj_lt_k1 : j < ι ⟨k.val + 1, hk_succ⟩ := by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hlt' | heq'
      · have hmem : (⟨k.val + 1, hk_succ⟩ : Fin m') ∈ S :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩
        have hmax := Finset.le_max' S _ hmem
        have : k.val + 1 ≤ k.val := Fin.le_def.1 hmax
        omega
      · exact hret ⟨⟨k.val + 1, hk_succ⟩, by rw [restrict_pos, heq']⟩
    refine ⟨ι k, ι ⟨k.val + 1, hk_succ⟩, ?_, hk_lt_j, hj_lt_k1, ?_⟩
    · refine ⟨?_, ?_, hk_lt_j.trans hj_lt_k1, ⟨j, hk_lt_j, hj_lt_k1⟩, ?_⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨k, L.restrict_pos ι k⟩⟩
      · exact Finset.mem_filter.2
          ⟨Finset.mem_univ _, ⟨⟨k.val + 1, hk_succ⟩, L.restrict_pos ι ⟨k.val + 1, hk_succ⟩⟩⟩
      · intro r hr1 hr2 hmem
        obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hmem).2
        have hru : ι u = r := L.pos_strictMono.injective (by rwa [← restrict_pos])
        have hku : k < u := ι.lt_iff_lt.1 (hru.symm ▸ hr1)
        have huk1 : u < ⟨k.val + 1, hk_succ⟩ := ι.lt_iff_lt.1 (hru.symm ▸ hr2)
        have : k.val < u.val := Fin.lt_def.1 hku
        have : u.val < k.val + 1 := Fin.lt_def.1 huk1
        omega
    · exact displaced_weight_repaired_point hvalid hk_succ
        (L.restrict_pos ι k) (L.restrict_pos ι ⟨k.val + 1, hk_succ⟩) hk_lt_j hj_lt_k1

/-- **Counterexample to the literal bound of Lemma `lma:displaced-weight`** (`main.tex:295-312`):
on a genuine 6-point linear compactor `L` with strictly positive weights compacted to 3 points
`L'` (`|Z'| = |Z|/2`, retaining endpoints, conserving total weight, preserving ranks on `Z'`),
every continuous removed run has weight `≤ 2`, yet `|f(z₁) - f'(z₁)| = 9899/100 > 2`. -/
theorem displaced_weight_literal_counterexample :
    ∃ (L : LinearCompactor 6) (L' : LinearCompactor 3),
      (∀ i, 0 < L.weight i) ∧
      IsValidCompaction L L' ∧
      RetainsEndpoints L L' ∧
      (∀ a b : Fin 6,
        IsRemovedRun (Finset.univ.filter fun i : Fin 6 => L.pos i ∈ Set.range L'.pos) a b →
          L.runWeight a b ≤ 2) ∧
      ∃ z : Fin 6, 2 < |L.rankFn (L.pos z) - L'.rankFn (L.pos z)| := by
  classical
  let p6 : Fin 6 → ℝ := fun i =>
    match i.val with
    | 0 => 0
    | 1 => (99 : ℝ) / 100
    | 2 => 1
    | 3 => (3 : ℝ) / 2
    | 4 => 2
    | _ => 3
  let w6 : Fin 6 → ℝ := fun i =>
    match i.val with
    | 2 => 100
    | _ => 1
  have hp6 : StrictMono p6 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [p6] <;> norm_num
  have hw6_pos : ∀ i : Fin 6, 0 < w6 i := by
    intro i
    fin_cases i <;> simp [w6]
  let L : LinearCompactor 6 := ⟨p6, w6, hp6, fun i => le_of_lt (hw6_pos i)⟩
  let fι : Fin 3 → Fin 6 := fun j =>
    match j.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨2, by omega⟩
    | _ => ⟨5, by omega⟩
  have hfι : StrictMono fι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [fι]
  let ι : Fin 3 ↪o Fin 6 := OrderEmbedding.ofStrictMono fι hfι
  let L' : LinearCompactor 3 := L.restrict ι
  have hvalid : IsValidCompaction L L' :=
    L.restrict_isValidCompaction ι (fun _ _ => rfl) (fun h => by omega)
  have hend : RetainsEndpoints L L' :=
    L.restrict_retainsEndpoints ι (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨L, L', hw6_pos, hvalid, hend, ?_, ⟨(1 : Fin 6), ?_⟩⟩
  · intro a b ⟨haS, hbS, hab, _, hrem⟩
    have hmem : ∀ i : Fin 6,
        L.pos i ∈ Set.range L'.pos ↔ i = 0 ∨ i = 2 ∨ i = 5 := by
      intro i
      constructor
      · rintro ⟨j, hj⟩
        have hEq : ι j = i := L.pos_strictMono.injective (by rwa [← restrict_pos])
        fin_cases j <;> simp [ι, fι] at hEq <;> simp [← hEq]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by rw [L.restrict_pos]; rfl⟩
        · exact ⟨1, by rw [L.restrict_pos]; rfl⟩
        · exact ⟨2, by rw [L.restrict_pos]; rfl⟩
    have ha' : a = 0 ∨ a = 2 ∨ a = 5 := (hmem a).1 (Finset.mem_filter.1 haS).2
    have hb' : b = 0 ∨ b = 2 ∨ b = 5 := (hmem b).1 (Finset.mem_filter.1 hbS).2
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact absurd hab (lt_irrefl _)
    · unfold runWeight
      have hfilt : Finset.univ.filter (fun i : Fin 6 => (0 : Fin 6) < i ∧ i < 2) = {1} := by
        ext i; fin_cases i <;> simp
      rw [hfilt, Finset.sum_singleton]
      norm_num [L, w6]
    · exfalso
      exact hrem 2 (by decide) (by decide)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem 2).2 (Or.inr (Or.inl rfl))⟩)
    · exfalso; exact not_lt.mpr (show (0 : Fin 6) ≤ 2 by decide) hab
    · exact absurd hab (lt_irrefl _)
    · unfold runWeight
      have hfilt : Finset.univ.filter (fun i : Fin 6 => (2 : Fin 6) < i ∧ i < 5) = {3, 4} := by
        ext i; fin_cases i <;> simp
      rw [hfilt, Finset.sum_pair (by decide)]
      norm_num [L, w6]
    · exfalso; exact not_lt.mpr (show (0 : Fin 6) ≤ 5 by decide) hab
    · exfalso; exact not_lt.mpr (show (2 : Fin 6) ≤ 5 by decide) hab
    · exact absurd hab (lt_irrefl _)
  · have hf1 : L.rankFn (L.pos 1) = 2 := by
      rw [L.rankFn_pos 1]
      unfold prefixWeight
      have hfilt : Finset.univ.filter (· ≤ (1 : Fin 6)) = {0, 1} := by
        ext i; fin_cases i <;> simp
      rw [hfilt, Finset.sum_pair (by decide)]
      norm_num [L, w6]
    have hpos0 : L'.pos 0 = 0 := by rw [L.restrict_pos]; rfl
    have hpos1 : L'.pos 1 = 1 := by rw [L.restrict_pos]; rfl
    have hseg : L.pos 1 ∈ Set.Icc (L'.pos 0) (L'.pos 1) := by
      rw [hpos0, hpos1]
      simp only [L, p6, Set.mem_Icc]
      norm_num
    have hf'1 : L'.rankFn (L.pos 1) = 1 + 101 * ((99 : ℝ) / 100) := by
      have h := L'.rankFn_on_segment (0 : Fin 3) (by omega) hseg
      have hidx1 : (⟨(0 : Fin 3).val + 1, by omega⟩ : Fin 3) = 1 := rfl
      rw [hidx1] at h
      have hpw0 : L'.prefixWeight 0 = 1 := by
        change (L.restrict ι).prefixWeight ⟨0, by omega⟩ = 1
        rw [L.restrict_prefixWeight ι ⟨0, by omega⟩]
        change L.prefixWeight ⟨0, by omega⟩ = 1
        rw [L.prefixWeight_zero (by omega)]
        norm_num [L, w6]
      have hpw1 : L.prefixWeight 2 = 102 := by
        unfold prefixWeight
        have hfilt : Finset.univ.filter (· ≤ (2 : Fin 6)) = {0, 1, 2} := by
          ext i; fin_cases i <;> simp
        rw [hfilt]
        simp only [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2} : Finset (Fin 6))),
          Finset.sum_pair (by decide : (1 : Fin 6) ≠ 2)]
        norm_num [L, w6]
      have hw1 : L'.weight 1 = 101 := by
        simp only [L', restrict]
        have h0 : (1 : Fin 3).val ≠ 0 := by decide
        simp only [h0, ↓reduceDIte]
        have hidx : (⟨(1 : Fin 3).val - 1, by omega⟩ : Fin 3) = 0 := rfl
        rw [hidx]
        change L.prefixWeight 2 - L.prefixWeight ⟨0, by omega⟩ = 101
        rw [hpw1, L.prefixWeight_zero (by omega)]
        norm_num [L, w6]
      rw [h, hpw0, hw1, hpos0, hpos1]
      norm_num [L, p6]
    rw [hf1, hf'1]
    norm_num

/-! ### Existence of an Optimal `ℓ_∞` Compaction (`main.tex:236-238`) -/

/-- `L'` is an `ℓ_∞`-optimal valid endpoint-retaining compaction of `L` (`main.tex:226-238`). -/
def IsOptimalCompaction {m m' : ℕ} (L : LinearCompactor m) (L' : LinearCompactor m') : Prop :=
  IsValidCompaction L L' ∧
  RetainsEndpoints L L' ∧
  ∀ L'' : LinearCompactor m', IsValidCompaction L L'' → RetainsEndpoints L L'' →
    compactionSupError L L' ≤ compactionSupError L L''

/-- An optimal compaction is valid. -/
theorem IsOptimalCompaction.valid {m m' : ℕ} {L : LinearCompactor m} {L' : LinearCompactor m'}
    (h : IsOptimalCompaction L L') : IsValidCompaction L L' := h.1

/-- An optimal compaction retains endpoints. -/
theorem IsOptimalCompaction.retains {m m' : ℕ} {L : LinearCompactor m} {L' : LinearCompactor m'}
    (h : IsOptimalCompaction L L') : RetainsEndpoints L L' := h.2.1

/-- An optimal compaction minimizes `compactionSupError` over all valid endpoint-retaining
compactions. -/
theorem IsOptimalCompaction.le {m m' : ℕ} {L : LinearCompactor m} {L' : LinearCompactor m'}
    (h : IsOptimalCompaction L L') (K : LinearCompactor m')
    (hvalid : IsValidCompaction L K) (hend : RetainsEndpoints L K) :
    compactionSupError L L' ≤ compactionSupError L K := h.2.2 K hvalid hend

/-- For any `2 ≤ m' ≤ m`, there exists a valid endpoint-retaining compaction of size `m'`
minimizing the global supremum rank error `compactionSupError L L'`. -/
theorem exists_optimalCompaction {m m' : ℕ} (L : LinearCompactor m)
    (hm' : 2 ≤ m') (hle : m' ≤ m) :
    ∃ L' : LinearCompactor m', IsOptimalCompaction L L' := by
  classical
  have hm0 : 0 < m := by omega
  have hm'0 : 0 < m' := by omega
  let validSets : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun S : Finset (Fin m) =>
      S.card = m' ∧ (⟨0, hm0⟩ : Fin m) ∈ S ∧ (⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ : Fin m) ∈ S
  let S₀ : Finset (Fin m) :=
    (Finset.univ.filter fun i : Fin m => i.val < m' - 1) ∪
      {⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩}
  have hS₀_mem : S₀ ∈ validSets := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · have hnot : (⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ : Fin m) ∉
          Finset.univ.filter (fun i : Fin m => i.val < m' - 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        omega
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hnot),
        Finset.card_singleton]
      have hcard : (Finset.univ.filter (fun i : Fin m => i.val < m' - 1)).card = m' - 1 := by
        have hbij : Finset.univ.filter (fun i : Fin m => i.val < m' - 1) =
            Finset.univ.image (fun j : Fin (m' - 1) => (⟨j.val, by omega⟩ : Fin m)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
          constructor
          · intro h; exact ⟨⟨i.val, h⟩, rfl⟩
          · rintro ⟨j, hj⟩; rw [← hj]; exact j.isLt
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)),
          Finset.card_fin]
      omega
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let toComp : (S : Finset (Fin m)) → S ∈ validSets → LinearCompactor m' :=
    fun S hS => L.restrict (S.orderEmbOfFin (Finset.mem_filter.1 hS).2.1)
  let errOf : Finset (Fin m) → ℝ := fun S =>
    if hS : S ∈ validSets then compactionSupError L (toComp S hS) else 0
  obtain ⟨Smin, hSmin_mem, hSmin_le⟩ := Finset.exists_min_image validSets errOf ⟨S₀, hS₀_mem⟩
  have hS_emb : ∀ (S : Finset (Fin m)) (hS : S ∈ validSets),
      let ι := S.orderEmbOfFin (Finset.mem_filter.1 hS).2.1
      ι ⟨0, hm'0⟩ = ⟨0, hm0⟩ ∧
      ι ⟨m' - 1, Nat.sub_lt hm'0 Nat.one_pos⟩ = ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ := by
    intro S hS
    have hcard := (Finset.mem_filter.1 hS).2.1
    have h0S := (Finset.mem_filter.1 hS).2.2.1
    have hlastS := (Finset.mem_filter.1 hS).2.2.2
    set ι := S.orderEmbOfFin hcard
    have hrange : ∀ i : Fin m, i ∈ S ↔ ∃ j : Fin m', ι j = i := by
      intro i
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hcard]
      exact Iff.rfl
    constructor
    · obtain ⟨j0, hj0⟩ := (hrange ⟨0, hm0⟩).1 h0S
      have hle0 : ι ⟨0, hm'0⟩ ≤ ι j0 := ι.monotone (Fin.le_def.2 (Nat.zero_le _))
      rw [hj0] at hle0
      exact Fin.ext (Nat.le_zero.mp (Fin.le_def.1 hle0))
    · obtain ⟨jL, hjL⟩ := (hrange ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩).1 hlastS
      have hjLlt := jL.isLt
      have hleL : ι jL ≤ ι ⟨m' - 1, Nat.sub_lt hm'0 Nat.one_pos⟩ :=
        ι.monotone (Fin.le_def.2 (by dsimp; omega))
      rw [hjL] at hleL
      have hval_le : m - 1 ≤ (ι ⟨m' - 1, Nat.sub_lt hm'0 Nat.one_pos⟩).val := Fin.le_def.1 hleL
      have hval_lt := (ι ⟨m' - 1, Nat.sub_lt hm'0 Nat.one_pos⟩).isLt
      exact Fin.ext (by dsimp; omega)
  refine ⟨toComp Smin hSmin_mem, ?_, ?_, ?_⟩
  · exact L.restrict_isValidCompaction _
      (fun _ _ => (hS_emb Smin hSmin_mem).2) (fun h => by omega)
  · exact L.restrict_retainsEndpoints _
      (fun _ _ => (hS_emb Smin hSmin_mem).1) (fun _ _ => (hS_emb Smin hSmin_mem).2)
  · intro L'' hvalid'' hend''
    obtain ⟨ι'', rfl⟩ := exists_orderEmbedding_of_isValidCompaction hvalid''
    set S'' : Finset (Fin m) := Finset.univ.image ι''
    have hcard'' : S''.card = m' := by
      rw [Finset.card_image_of_injective _ ι''.injective, Finset.card_fin]
    rcases hend'' hm0 hm'0 with ⟨h0'', hlast''⟩
    have hι0'' : ι'' ⟨0, hm'0⟩ = ⟨0, hm0⟩ :=
      L.pos_strictMono.injective (by rwa [← restrict_pos])
    have hιlast'' : ι'' ⟨m' - 1, Nat.sub_lt hm'0 Nat.one_pos⟩ =
        ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ :=
      L.pos_strictMono.injective (by rwa [← restrict_pos])
    have hS''_mem : S'' ∈ validSets := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hcard'', ?_, ?_⟩
      · exact Finset.mem_image.2 ⟨⟨0, hm'0⟩, Finset.mem_univ _, hι0''⟩
      · exact Finset.mem_image.2 ⟨⟨m' - 1, Nat.sub_lt hm'0 Nat.one_pos⟩,
          Finset.mem_univ _, hιlast''⟩
    have hι_eq : S''.orderEmbOfFin (Finset.mem_filter.1 hS''_mem).2.1 = ι'' := by
      have hset : Set.range (S''.orderEmbOfFin (Finset.mem_filter.1 hS''_mem).2.1) =
          Set.range ι'' := by
        rw [Finset.range_orderEmbOfFin]
        ext x
        simp [S'']
      exact OrderEmbedding.eq_of_range_eq hset
    have hle_min := hSmin_le S'' hS''_mem
    simp only [errOf, hSmin_mem, hS''_mem, ↓reduceDIte] at hle_min
    have hcomp_eq : toComp S'' hS''_mem = L.restrict ι'' := by
      simp only [toComp, hι_eq]
    rw [hcomp_eq] at hle_min
    exact hle_min

/-- Choose a canonical `ℓ_∞`-optimal compaction of `L` to size `m'` (`2 ≤ m' ≤ m`). -/
noncomputable def optimalCompact {m : ℕ} (L : LinearCompactor m) (m' : ℕ)
    (hm' : 2 ≤ m') (hle : m' ≤ m) : LinearCompactor m' :=
  (exists_optimalCompaction L hm' hle).choose

/-- `optimalCompact` satisfies `IsOptimalCompaction`. -/
theorem optimalCompact_isOptimal {m : ℕ} (L : LinearCompactor m) (m' : ℕ)
    (hm' : 2 ≤ m') (hle : m' ≤ m) :
    IsOptimalCompaction L (L.optimalCompact m' hm' hle) :=
  (exists_optimalCompaction L hm' hle).choose_spec

end LinearCompactor

end Papers.arxiv_2304_07652
