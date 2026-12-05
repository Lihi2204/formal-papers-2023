module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kann and Michelle Feng, "A Repulsive
   Bounded-Confidence Model of Opinion Dynamics in Polarized Communities", arXiv:2301.02210 (v1),
   https://arxiv.org/abs/2301.02210v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Opinion Spread and Proportional Clustering Spread Metrics

This module formalizes the opinion-range, relative opinion-spread, and community-clustering
proportional-spread metrics studied in Section 5 of Claudia Kann and Michelle Feng, *A Repulsive
Bounded-Confidence Model of Opinion Dynamics in Polarized Communities* (`arXiv:2301.02210v1`).

## Main declarations

- `Papers.arxiv_2301_02210.opinionSpan`, `opinionSpan_def`, `opinionSpan_eq_sup_abs`,
  `opinionSpan_nonneg`, `opinionSpan_eq_zero_iff`: total opinion range `max_i x_i - min_j x_j`
  and its bridge to `max_{i, j} |x_i - x_j|`.
- `Papers.arxiv_2301_02210.opinionSpread`, `opinionSpread_def`, `opinionSpread_nonneg`,
  `opinionSpread_eq_one_of_eq`, `opinionSpread_self`: relative opinion spread
  `opinionSpan xT / opinionSpan x₀`.
- `Papers.arxiv_2301_02210.groupNodes`, `mem_groupNodes_iff`, `card_sdiff_groupNodes`:
  community fibers of a group assignment `κ : V → K`.
- `Papers.arxiv_2301_02210.inGroupSpread`, `inGroupSpread_def`, `inGroupSpread_nonneg`,
  `inGroupSpread_eq_zero_iff`, `inGroupSpread_eq_zero_of_const_on_groups`: average within-group
  pairwise distance `\mathcal{I}_T`.
- `Papers.arxiv_2301_02210.outGroupSpread`, `outGroupSpread_def`, `outGroupSpread_nonneg`:
  average out-of-group pairwise distance `\mathcal{O}_T`.
- `Papers.arxiv_2301_02210.proportionalSpread`, `proportionalSpread_def`,
  `proportionalSpread_nonneg`, `proportionalSpread_eq_zero_of_const_on_groups`,
  `proportionalSpread_eq_one_of_eq`: proportional spread clustering ratio
  `\mathcal{PS}_T = \mathcal{I}_T / \mathcal{O}_T`.
- `Papers.arxiv_2301_02210.exists_fin4_consensus_proportionalSpread_eq_zero`,
  `Papers.arxiv_2301_02210.exists_fin4_injective_proportionalSpread_pos`: concrete four-vertex
  two-community non-vacuity benchmarks.

## Source correspondence

`ex_article.tex`:
- Section 5.1 (, lines 528–532): `opinionSpan`, `opinionSpan_eq_sup_abs`,
  `opinionSpread`.
- Section 5.2 (`ex_article.tex`, lines 621–636): `groupNodes`, `inGroupSpread`,
  `outGroupSpread`, `proportionalSpread`.

## Formalization Notes

In the unnumbered display for the average out-group distance `\mathcal{O}_T` (`ex_article.tex`,
line 627), the inner normalization factor before `\sum_{\ell \in V \setminus k_i}` is typeset as
`1 / (|k| - |k_i|)` rather than `1 / (|V| - |k_i|)` (`1 / |V \setminus k_i|`); `outGroupSpread`
uses the cardinality `(Finset.univ \ groupNodes κ k).card` of the out-of-group vertex set summed
over, matching `|V| - |k_i|` (`card_sdiff_groupNodes`) so that `\mathcal{O}_T` is a genuine
nonnegative average distance.
-/

public section

namespace Papers.arxiv_2301_02210

open scoped Finset

/-! ### Opinion span and relative opinion spread -/

section OpinionSpread

/-- Total opinion range `max_i x_i - min_j x_j` of a real-valued opinion profile `x : V → ℝ` on a
finite nonempty vertex set `V`. -/
def opinionSpan {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x

/-- Definitional unfolding of `opinionSpan`. -/
theorem opinionSpan_def {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) :
    opinionSpan x =
      Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x := by
  unfold opinionSpan
  rfl

/-- `opinionSpan x` equals the maximum pairwise absolute opinion difference
`max_{(i, j) ∈ V × V} |x i - x j|`. -/
theorem opinionSpan_eq_sup_abs {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) :
    opinionSpan x =
      (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty (fun p ↦ |x p.1 - x p.2|) := by
  rw [opinionSpan_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    rw [hi, hj]
    exact (le_abs_self _).trans
      (Finset.le_sup' (fun p : V × V ↦ |x p.1 - x p.2|) (Finset.mem_univ (i, j)))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · exact sub_le_sub (Finset.le_sup' x (Finset.mem_univ p.1))
        (Finset.inf'_le x (Finset.mem_univ p.2))
    · exact sub_le_sub (Finset.le_sup' x (Finset.mem_univ p.2))
        (Finset.inf'_le x (Finset.mem_univ p.1))

/-- Every pairwise difference `x i - x j` is bounded by `opinionSpan x`. -/
theorem sub_le_opinionSpan {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) (i j : V) :
    x i - x j ≤ opinionSpan x := by
  rw [opinionSpan_def]
  exact sub_le_sub (Finset.le_sup' x (Finset.mem_univ i)) (Finset.inf'_le x (Finset.mem_univ j))

/-- Every pairwise absolute difference `|x i - x j|` is bounded by `opinionSpan x`. -/
theorem abs_sub_le_opinionSpan {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) (i j : V) :
    |x i - x j| ≤ opinionSpan x :=
  abs_sub_le_iff.mpr ⟨sub_le_opinionSpan x i j, sub_le_opinionSpan x j i⟩

/-- The opinion span of any profile is nonnegative. -/
theorem opinionSpan_nonneg {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) :
    0 ≤ opinionSpan x := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [opinionSpan_def, sub_nonneg]
  exact (Finset.inf'_le x (Finset.mem_univ v₀)).trans (Finset.le_sup' x (Finset.mem_univ v₀))

/-- `opinionSpan x = 0` iff all vertices share a common consensus opinion (`∀ i j, x i = x j`). -/
theorem opinionSpan_eq_zero_iff {V : Type*} [Fintype V] [Nonempty V] {x : V → ℝ} :
    opinionSpan x = 0 ↔ ∀ i j : V, x i = x j := by
  rw [opinionSpan_def, sub_eq_zero]
  constructor
  · intro heq i j
    have hi : x i = Finset.univ.inf' Finset.univ_nonempty x :=
      le_antisymm ((Finset.le_sup' x (Finset.mem_univ i)).trans_eq heq)
        (Finset.inf'_le x (Finset.mem_univ i))
    have hj : x j = Finset.univ.inf' Finset.univ_nonempty x :=
      le_antisymm ((Finset.le_sup' x (Finset.mem_univ j)).trans_eq heq)
        (Finset.inf'_le x (Finset.mem_univ j))
    exact hi.trans hj.symm
  · intro hconst
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine le_antisymm ?_ ?_
    · exact (Finset.sup'_le Finset.univ_nonempty x fun i _ ↦ (hconst i v₀).le).trans
        (Finset.le_inf' Finset.univ_nonempty x fun j _ ↦ (hconst v₀ j).le)
    · exact (Finset.inf'_le x (Finset.mem_univ v₀)).trans
        (Finset.le_sup' x (Finset.mem_univ v₀))

/-- Ratio of terminal opinion range to initial opinion range:
`(max_{i, j} |xT i - xT j|) / (max_{i, j} |x₀ i - x₀ j|)`. -/
noncomputable def opinionSpread {V : Type*} [Fintype V] [Nonempty V] (x₀ xT : V → ℝ) : ℝ :=
  opinionSpan xT / opinionSpan x₀

/-- Definitional unfolding of `opinionSpread`. -/
theorem opinionSpread_def {V : Type*} [Fintype V] [Nonempty V] (x₀ xT : V → ℝ) :
    opinionSpread x₀ xT = opinionSpan xT / opinionSpan x₀ := by
  unfold opinionSpread
  rfl

/-- `opinionSpread x₀ xT` is always nonnegative. -/
theorem opinionSpread_nonneg {V : Type*} [Fintype V] [Nonempty V] (x₀ xT : V → ℝ) :
    0 ≤ opinionSpread x₀ xT :=
  div_nonneg (opinionSpan_nonneg xT) (opinionSpan_nonneg x₀)

/-- When the initial profile is non-consensus (`0 < opinionSpan x₀`) and the terminal profile has
the same span as the initial profile, `opinionSpread x₀ xT = 1`. -/
theorem opinionSpread_eq_one_of_eq {V : Type*} [Fintype V] [Nonempty V]
    {x₀ xT : V → ℝ} (hpos : 0 < opinionSpan x₀) (heq : opinionSpan xT = opinionSpan x₀) :
    opinionSpread x₀ xT = 1 := by
  rw [opinionSpread_def, heq, div_self hpos.ne']

/-- At `T = 0`, any non-consensus initial profile (`0 < opinionSpan x₀`) has unit opinion spread.
-/
theorem opinionSpread_self {V : Type*} [Fintype V] [Nonempty V]
    {x₀ : V → ℝ} (hpos : 0 < opinionSpan x₀) :
    opinionSpread x₀ x₀ = 1 :=
  opinionSpread_eq_one_of_eq hpos rfl

end OpinionSpread

/-! ### Community clustering and proportional spread -/

section ProportionalSpread

/-- The finset of vertices assigned to community `k : K` under `κ : V → K`. -/
noncomputable def groupNodes {V K : Type*} [Fintype V] (κ : V → K) (k : K) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ κ v = k)

@[simp, grind =]
theorem mem_groupNodes_iff {V K : Type*} [Fintype V] {κ : V → K} {k : K} {v : V} :
    v ∈ groupNodes κ k ↔ κ v = k := by
  classical
  unfold groupNodes
  simp

/-- The cardinality of the out-of-group finset `Finset.univ \ groupNodes κ k` equals
`|V| - |groupNodes κ k|`. -/
theorem card_sdiff_groupNodes {V K : Type*} [Fintype V] [DecidableEq V] (κ : V → K) (k : K) :
    (Finset.univ \ groupNodes κ k).card = Fintype.card V - (groupNodes κ k).card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ]

/-- Average within-community pairwise absolute opinion distance `\mathcal{I}_T`:
`(1 / |K|) * ∑_{k ∈ K} (1 / |V_k|²) * ∑_{j ∈ V_k} ∑_{l ∈ V_k} |x j - x l|`. -/
noncomputable def inGroupSpread {V K : Type*} [Fintype V] [Fintype K]
    (κ : V → K) (x : V → ℝ) : ℝ :=
  (1 / (Fintype.card K : ℝ)) *
    ∑ k : K, (1 / ((groupNodes κ k).card : ℝ) ^ 2) *
      ∑ j ∈ groupNodes κ k, ∑ l ∈ groupNodes κ k, |x j - x l|

/-- Definitional unfolding of `inGroupSpread`. -/
theorem inGroupSpread_def {V K : Type*} [Fintype V] [Fintype K]
    (κ : V → K) (x : V → ℝ) :
    inGroupSpread κ x =
      (1 / (Fintype.card K : ℝ)) *
        ∑ k : K, (1 / ((groupNodes κ k).card : ℝ) ^ 2) *
          ∑ j ∈ groupNodes κ k, ∑ l ∈ groupNodes κ k, |x j - x l| := by
  unfold inGroupSpread
  rfl

/-- Average within-community distance `inGroupSpread κ x` is always nonnegative. -/
theorem inGroupSpread_nonneg {V K : Type*} [Fintype V] [Fintype K]
    (κ : V → K) (x : V → ℝ) :
    0 ≤ inGroupSpread κ x := by
  rw [inGroupSpread_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (one_div_nonneg.mpr (sq_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg _)

/-- `inGroupSpread κ x = 0` iff `x` is constant on every community fiber of `κ`. -/
theorem inGroupSpread_eq_zero_iff {V K : Type*} [Fintype V] [Fintype K]
    {κ : V → K} {x : V → ℝ} :
    inGroupSpread κ x = 0 ↔ ∀ i j : V, κ i = κ j → x i = x j := by
  rw [inGroupSpread_def]
  constructor
  · intro h0 i j hκ
    have hKpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨κ i⟩
    have hK : (1 / (Fintype.card K : ℝ)) ≠ 0 :=
      one_div_ne_zero (Nat.cast_ne_zero.mpr hKpos.ne')
    have hsum : (∑ k : K, (1 / ((groupNodes κ k).card : ℝ) ^ 2) *
        ∑ j' ∈ groupNodes κ k, ∑ l' ∈ groupNodes κ k, |x j' - x l'|) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hK
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (one_div_nonneg.mpr (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hsum
      (κ i) (Finset.mem_univ (κ i))
    have hi : i ∈ groupNodes κ (κ i) := mem_groupNodes_iff.mpr rfl
    have hj : j ∈ groupNodes κ (κ i) := mem_groupNodes_iff.mpr hκ.symm
    have hcard : 0 < (groupNodes κ (κ i)).card := Finset.card_pos.mpr ⟨i, hi⟩
    have hfac : (1 / ((groupNodes κ (κ i)).card : ℝ) ^ 2) ≠ 0 :=
      one_div_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hcard.ne'))
    have hinner : (∑ j' ∈ groupNodes κ (κ i), ∑ l' ∈ groupNodes κ (κ i), |x j' - x l'|) = 0 :=
      (mul_eq_zero.mp hk0).resolve_left hfac
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp hinner i hi
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hj0 j hj
    exact sub_eq_zero.mp (abs_eq_zero.mp hij0)
  · intro hconst
    suffices hsum : (∑ k : K, (1 / ((groupNodes κ k).card : ℝ) ^ 2) *
        ∑ j ∈ groupNodes κ k, ∑ l ∈ groupNodes κ k, |x j - x l|) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    suffices hinner : (∑ j ∈ groupNodes κ k, ∑ l ∈ groupNodes κ k, |x j - x l|) = 0 by
      rw [hinner, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    rw [hconst j l ((mem_groupNodes_iff.mp hj).trans (mem_groupNodes_iff.mp hl).symm),
      sub_self, abs_zero]

/-- Whenever `x` is constant on each community (`∀ i j, κ i = κ j → x i = x j`), the within-group
spread `inGroupSpread κ x` vanishes. -/
theorem inGroupSpread_eq_zero_of_const_on_groups {V K : Type*} [Fintype V] [Fintype K]
    {κ : V → K} {x : V → ℝ} (hconst : ∀ i j : V, κ i = κ j → x i = x j) :
    inGroupSpread κ x = 0 :=
  inGroupSpread_eq_zero_iff.mpr hconst

/-- Average cross-community pairwise absolute opinion distance `\mathcal{O}_T`:
`(1 / |K|) * ∑_{k ∈ K} (1 / |V_k|) * ∑_{j ∈ V_k} (1 / |V \ V_k|) * ∑_{l ∈ V \ V_k} |x j - x l|`. -/
noncomputable def outGroupSpread {V K : Type*} [Fintype V] [Fintype K]
    (κ : V → K) (x : V → ℝ) : ℝ := by
  classical
  exact (1 / (Fintype.card K : ℝ)) *
    ∑ k : K, (1 / ((groupNodes κ k).card : ℝ)) *
      ∑ j ∈ groupNodes κ k,
        (1 / ((Finset.univ \ groupNodes κ k).card : ℝ)) *
          ∑ l ∈ Finset.univ \ groupNodes κ k, |x j - x l|

/-- Explicit formula for `outGroupSpread` under any `DecidableEq V` instance. -/
theorem outGroupSpread_def {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    (κ : V → K) (x : V → ℝ) :
    outGroupSpread κ x =
      (1 / (Fintype.card K : ℝ)) *
        ∑ k : K, (1 / ((groupNodes κ k).card : ℝ)) *
          ∑ j ∈ groupNodes κ k,
            (1 / ((Finset.univ \ groupNodes κ k).card : ℝ)) *
              ∑ l ∈ Finset.univ \ groupNodes κ k, |x j - x l| := by
  unfold outGroupSpread
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1
  · exact congrArg (fun s : Finset V ↦ 1 / (s.card : ℝ)) (by ext v; simp)
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp

/-- Average cross-community distance `outGroupSpread κ x` is always nonnegative. -/
theorem outGroupSpread_nonneg {V K : Type*} [Fintype V] [Fintype K]
    (κ : V → K) (x : V → ℝ) :
    0 ≤ outGroupSpread κ x := by
  classical
  rw [outGroupSpread_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun k _ ↦ ?_)
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun l _ ↦ abs_nonneg _)

/-- Proportional spread `\mathcal{PS}_T = \mathcal{I}_T / \mathcal{O}_T`, measuring within-group
dispersion relative to out-of-group dispersion. -/
noncomputable def proportionalSpread {V K : Type*} [Fintype V] [Fintype K]
    (κ : V → K) (x : V → ℝ) : ℝ :=
  inGroupSpread κ x / outGroupSpread κ x

/-- Definitional unfolding of `proportionalSpread`. -/
theorem proportionalSpread_def {V K : Type*} [Fintype V] [Fintype K]
    (κ : V → K) (x : V → ℝ) :
    proportionalSpread κ x = inGroupSpread κ x / outGroupSpread κ x := by
  unfold proportionalSpread
  rfl

/-- `proportionalSpread κ x` is always nonnegative. -/
theorem proportionalSpread_nonneg {V K : Type*} [Fintype V] [Fintype K]
    (κ : V → K) (x : V → ℝ) :
    0 ≤ proportionalSpread κ x :=
  div_nonneg (inGroupSpread_nonneg κ x) (outGroupSpread_nonneg κ x)

/-- Under within-group consensus (`∀ i j, κ i = κ j → x i = x j`), `proportionalSpread κ x = 0`. -/
theorem proportionalSpread_eq_zero_of_const_on_groups {V K : Type*} [Fintype V] [Fintype K]
    {κ : V → K} {x : V → ℝ} (hconst : ∀ i j : V, κ i = κ j → x i = x j) :
    proportionalSpread κ x = 0 := by
  rw [proportionalSpread_def, inGroupSpread_eq_zero_of_const_on_groups hconst, zero_div]

/-- When `0 < outGroupSpread κ x` and average in-group and out-group distances coincide,
`proportionalSpread κ x = 1`. -/
theorem proportionalSpread_eq_one_of_eq {V K : Type*} [Fintype V] [Fintype K]
    {κ : V → K} {x : V → ℝ} (hpos : 0 < outGroupSpread κ x)
    (heq : inGroupSpread κ x = outGroupSpread κ x) :
    proportionalSpread κ x = 1 := by
  rw [proportionalSpread_def, heq, div_self hpos.ne']

/-- Non-vacuity witness on `Fin 4` partitioned into `Fin 2` under within-group consensus (`0` on
group `0 = {0, 1}`, `1` on group `1 = {2, 3}`): both communities are inhabited, within-group
consensus holds, `proportionalSpread κ x = 0`, and `0 < outGroupSpread κ x` (`= 1`). -/
theorem exists_fin4_consensus_proportionalSpread_eq_zero :
    ∃ (κ : Fin 4 → Fin 2) (x : Fin 4 → ℝ),
      Function.Surjective κ ∧
      (∀ i j : Fin 4, κ i = κ j → x i = x j) ∧
      proportionalSpread κ x = 0 ∧
      0 < outGroupSpread κ x := by
  let κ : Fin 4 → Fin 2 := fun v ↦ if v.val < 2 then 0 else 1
  let x : Fin 4 → ℝ := fun v ↦ if v.val < 2 then 0 else 1
  have hsurj : Function.Surjective κ := fun k ↦ by
    fin_cases k
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  have hconst : ∀ i j : Fin 4, κ i = κ j → x i = x j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [κ, x]
  have hg0 : groupNodes κ 0 = {0, 1} := by ext v; fin_cases v <;> simp [κ]
  have hg1 : groupNodes κ 1 = {2, 3} := by ext v; fin_cases v <;> simp [κ]
  have hs0 : (Finset.univ : Finset (Fin 4)) \ groupNodes κ 0 = {2, 3} := by
    ext v; fin_cases v <;> simp [κ]
  have hs1 : (Finset.univ : Finset (Fin 4)) \ groupNodes κ 1 = {0, 1} := by
    ext v; fin_cases v <;> simp [κ]
  have hout : outGroupSpread κ x = 1 := by
    rw [outGroupSpread_def, Fintype.card_fin, Fin.sum_univ_two, hs0, hs1, hg0, hg1]
    norm_num [x]
  exact ⟨κ, x, hsurj, hconst, proportionalSpread_eq_zero_of_const_on_groups hconst,
    by linarith⟩

/-- Non-vacuity witness on `Fin 4` partitioned into `Fin 2` with all four opinions distinct
(`x v = v`): `κ` is surjective, `x` is injective, and `inGroupSpread`, `outGroupSpread`, and
`proportionalSpread` are all strictly positive (`1 / 2`, `2`, and `1 / 4`, respectively). -/
theorem exists_fin4_injective_proportionalSpread_pos :
    ∃ (κ : Fin 4 → Fin 2) (x : Fin 4 → ℝ),
      Function.Surjective κ ∧
      Function.Injective x ∧
      0 < inGroupSpread κ x ∧
      0 < outGroupSpread κ x ∧
      0 < proportionalSpread κ x := by
  let κ : Fin 4 → Fin 2 := fun v ↦ if v.val < 2 then 0 else 1
  let x : Fin 4 → ℝ := fun v ↦ (v.val : ℝ)
  have hsurj : Function.Surjective κ := fun k ↦ by
    fin_cases k
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  have hinj : Function.Injective x := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hg0 : groupNodes κ 0 = {0, 1} := by ext v; fin_cases v <;> simp [κ]
  have hg1 : groupNodes κ 1 = {2, 3} := by ext v; fin_cases v <;> simp [κ]
  have hs0 : (Finset.univ : Finset (Fin 4)) \ groupNodes κ 0 = {2, 3} := by
    ext v; fin_cases v <;> simp [κ]
  have hs1 : (Finset.univ : Finset (Fin 4)) \ groupNodes κ 1 = {0, 1} := by
    ext v; fin_cases v <;> simp [κ]
  have hin : inGroupSpread κ x = 1 / 2 := by
    rw [inGroupSpread_def, Fintype.card_fin, Fin.sum_univ_two, hg0, hg1]
    norm_num [x]
  have hout : outGroupSpread κ x = 2 := by
    rw [outGroupSpread_def, Fintype.card_fin, Fin.sum_univ_two, hs0, hs1, hg0, hg1]
    norm_num [x]
  have hps : proportionalSpread κ x = 1 / 4 := by
    rw [proportionalSpread_def, hin, hout]
    norm_num
  exact ⟨κ, x, hsurj, hinj, by linarith, by linarith, by linarith⟩

end ProportionalSpread

end Papers.arxiv_2301_02210
