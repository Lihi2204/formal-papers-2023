module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Beem, Mario Martone, Matteo
   Sacchi, Palash Singh, Jake Stedman, "Simplifying the Type $A$ Argyres-Douglas Landscape",
   arXiv:2311.12123 (v1), https://arxiv.org/abs/2311.12123. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coulomb Branch Spectrum and Gaiotto Pole Structure

This module formalizes the Gaiotto pole-order structure $p_i(Y)$ of a regular puncture
partition $[Y]$ and the Coulomb branch operator scaling-dimension spectrum algorithm (Newton
polygon method) for untwisted type-$A$ Argyres--Douglas theories $D_p^b(\mathfrak{sl}_N, [Y])$
from Section 2.2 of Beem--Martone--Sacchi--Singh--Stedman (`arXiv:2311.12123v1`).

## Main declarations

- `Papers.arxiv_2311_12123.boxesUpToCol`, `Papers.arxiv_2311_12123.rowIndexList`,
  `Papers.arxiv_2311_12123.poleOrder`: partial box counts across the first `k` columns of
  the Young diagram of a partition `Y` and Gaiotto pole orders `p_i(Y)`.
- `Papers.arxiv_2311_12123.scalingX`, `Papers.arxiv_2311_12123.scalingZ`,
  `Papers.arxiv_2311_12123.monomialDim`, `Papers.arxiv_2311_12123.casimirCoeffDim`,
  `Papers.arxiv_2311_12123.zUpperBound`: coordinate and differential coefficient scaling
  dimensions and leading pole exponents `q_i`.
- `Papers.arxiv_2311_12123.newtonPolygonAllPairs`, `Papers.arxiv_2311_12123.newtonPolygonPairs`,
  `Papers.arxiv_2311_12123.coulombPairs`, `Papers.arxiv_2311_12123.coulombSpectrum`,
  `Papers.arxiv_2311_12123.coulombSpectrum_eq_newtonPolygon`: canonical multiset of Coulomb
  branch operator scaling dimensions `Δ > 1` and exact equivalence with the Newton polygon
  monomial enumeration.
- `Papers.arxiv_2311_12123.adRank`, `Papers.arxiv_2311_12123.emdCount`,
  `Papers.arxiv_2311_12123.massParamCount`, `Papers.arxiv_2311_12123.naiveEmdCount`,
  `Papers.arxiv_2311_12123.conformalityConsistent`,
  `Papers.arxiv_2311_12123.conformalityConsistent_of_le`,
  `Papers.arxiv_2311_12123.coulombSpectrum_pos`,
  `Papers.arxiv_2311_12123.coulombSpectrum_le_of_dominates`.

## Source correspondence (`main.tex`, `arXiv:2311.12123v1`)

- `subsec:CBspecCM`, `spectral`, `eq:xzscaling`, `eq:vijscalingbasic`, `eq:phizpower`
  (Section 2.2, lines 301--362).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2311_12123

open scoped BigOperators

section PartitionPoleStructure

/-- Total number of boxes in the first `k` columns of the Young diagram of `Y` (where parts of
`Y` record column heights), equal to `∑ y ∈ Y.parts, min k y`. -/
def boxesUpToCol {N : ℕ} (Y : Nat.Partition N) (k : ℕ) : ℕ :=
  (Y.parts.map (min k)).sum

theorem boxesUpToCol_def {N : ℕ} (Y : Nat.Partition N) (k : ℕ) :
    boxesUpToCol Y k = (Y.parts.map (min k)).sum := by rfl

@[simp]
theorem boxesUpToCol_zero {N : ℕ} (Y : Nat.Partition N) : boxesUpToCol Y 0 = 0 := by
  simp [boxesUpToCol_def]

/-- `boxesUpToCol Y` is monotone in the column bound `k`. -/
theorem boxesUpToCol_mono {N : ℕ} (Y : Nat.Partition N) : Monotone (boxesUpToCol Y) := by
  intro k₁ k₂ hk
  exact Multiset.sum_map_le_sum_map _ _ fun y _ ↦ min_le_min_right y hk

private theorem min_succ_left (k a : ℕ) :
    min (k + 1) a = min k a + if k < a then 1 else 0 := by
  split_ifs <;> omega

private theorem sum_map_min_eq_sum_range_filter (s : Multiset ℕ) (k : ℕ) :
    (s.map (min k)).sum = ∑ r ∈ Finset.range k, (s.filter (r < ·)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    refine Multiset.induction_on s ?_ fun a s ihs ↦ ?_
    · simp
    · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
      rw [ihs, min_succ_left]
      split_ifs <;> simp <;> omega

/-- Column-by-column sum formula for `boxesUpToCol`: summing `(Y.parts.filter (r < ·)).card`
over `r < k` counts the boxes in the first `k` columns. -/
theorem boxesUpToCol_eq_sum_range_filter {N : ℕ} (Y : Nat.Partition N) (k : ℕ) :
    boxesUpToCol Y k = ∑ r ∈ Finset.range k, (Y.parts.filter (r < ·)).card :=
  sum_map_min_eq_sum_range_filter Y.parts k

/-- Expresses `boxesUpToCol Y k` as the sum of the first `k` decreasingly sorted parts of the
conjugate partition `Y.conjugate`. -/
theorem boxesUpToCol_eq_sum_conjugate {N : ℕ} (Y : Nat.Partition N) (k : ℕ) :
    boxesUpToCol Y k = ((Y.conjugate.parts.sort (· ≥ ·)).take k).sum := by
  rw [Nat.Partition.conjugate_parts_sort, YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst, boxesUpToCol_eq_sum_range_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition]

/-- If every part of `Y` is at most `k`, then all `N` boxes lie in the first `k` columns. -/
theorem boxesUpToCol_eq_N {N : ℕ} (Y : Nat.Partition N) {k : ℕ} (hk : ∀ y ∈ Y.parts, y ≤ k) :
    boxesUpToCol Y k = N := by
  have hmap : Y.parts.map (min k) = Y.parts := by
    conv_rhs => rw [← Multiset.map_id Y.parts]
    exact Multiset.map_congr rfl fun y hy ↦ min_eq_right (hk y hy)
  rw [boxesUpToCol_def, hmap, Y.parts_sum]

/-- For `N ≤ k`, every partition of `N` has `boxesUpToCol Y k = N`. -/
theorem boxesUpToCol_eq_N_of_le {N : ℕ} (Y : Nat.Partition N) {k : ℕ} (hk : N ≤ k) :
    boxesUpToCol Y k = N :=
  boxesUpToCol_eq_N Y fun _ hy ↦ (Nat.Partition.le_of_mem_parts hy).trans hk

/-- `boxesUpToCol Y k` is always bounded above by `N`. -/
theorem boxesUpToCol_le_N {N : ℕ} (Y : Nat.Partition N) (k : ℕ) : boxesUpToCol Y k ≤ N := by
  calc
    boxesUpToCol Y k = (Y.parts.map (min k)).sum := by rfl
    _ ≤ (Y.parts.map id).sum := Multiset.sum_map_le_sum_map _ _ fun y _ ↦ min_le_right k y
    _ = N := by rw [Multiset.map_id, Y.parts_sum]

/-- For `i ≤ N`, `boxesUpToCol Y i` is at least `i`. -/
theorem le_boxesUpToCol_self {N : ℕ} (Y : Nat.Partition N) {i : ℕ} (hi : i ≤ N) :
    i ≤ boxesUpToCol Y i := by
  by_cases h : ∀ y ∈ Y.parts, y ≤ i
  · rw [boxesUpToCol_eq_N Y h]
    exact hi
  · push Not at h
    rcases h with ⟨y, hy, hiy⟩
    have hmem : i ∈ Y.parts.map (min i) := by
      refine Multiset.mem_map.mpr ⟨y, hy, min_eq_left hiy.le⟩
    exact Multiset.le_sum_of_mem hmem

/-- Dominance order characterization in terms of `boxesUpToCol`: `Y₁` dominates `Y₂` iff
`boxesUpToCol Y₁ k ≤ boxesUpToCol Y₂ k` for all `k`. -/
theorem boxesUpToCol_dominates_iff {N : ℕ} {Y₁ Y₂ : Nat.Partition N} :
    Y₁.Dominates Y₂ ↔ ∀ k, boxesUpToCol Y₁ k ≤ boxesUpToCol Y₂ k :=
  Nat.Partition.dominates_iff_forall_sum_map_min_le

@[simp]
theorem boxesUpToCol_ones (N k : ℕ) :
    boxesUpToCol (TauCeti.Nat.Partition.ones N) k = if k = 0 then 0 else N := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hpos : k ≠ 0 := hk.ne'
    simp only [hpos, ↓reduceIte]
    exact boxesUpToCol_eq_N _ fun y hy ↦ by
      rw [TauCeti.Nat.Partition.ones_parts] at hy
      rw [Multiset.eq_of_mem_replicate hy]
      exact hk

@[simp]
theorem boxesUpToCol_indiscrete (N k : ℕ) :
    boxesUpToCol (Nat.Partition.indiscrete N) k = min k N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [boxesUpToCol_def]
  · simp [boxesUpToCol_def, Nat.Partition.indiscrete_parts hN.ne']

/-- Helper prefix list repeating `r + 1` `(Y.parts.filter (r < ·)).card` times for `r < k`. -/
private def rowIndexPrefix {N : ℕ} (Y : Nat.Partition N) (k : ℕ) : List ℕ :=
  (List.range k).flatMap fun r ↦ List.replicate (Y.parts.filter (r < ·)).card (r + 1)

/-- The 1-based list of row indices `r + 1` (each repeated `s_{r+1} = #{y ∈ Y.parts | r < y}`
times for `r = 0, ..., N - 1`), used to define Gaiotto's pole orders `p_i(Y)`. -/
def rowIndexList {N : ℕ} (Y : Nat.Partition N) : List ℕ :=
  rowIndexPrefix Y N

theorem rowIndexList_def {N : ℕ} (Y : Nat.Partition N) :
    rowIndexList Y =
      (List.range N).flatMap fun r ↦
        List.replicate (Y.parts.filter (r < ·)).card (r + 1) := by rfl

private theorem rowIndexPrefix_length {N : ℕ} (Y : Nat.Partition N) (k : ℕ) :
    (rowIndexPrefix Y k).length = boxesUpToCol Y k := by
  rw [rowIndexPrefix, List.length_flatMap]
  simp only [List.length_replicate, boxesUpToCol_eq_sum_range_filter]
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- The list `rowIndexList Y` has length `N`. -/
@[simp]
theorem rowIndexList_length {N : ℕ} (Y : Nat.Partition N) : (rowIndexList Y).length = N := by
  rw [rowIndexList, rowIndexPrefix_length, boxesUpToCol_eq_N_of_le Y le_rfl]

/-- `rowIndexList Y` is sorted in non-decreasing order. -/
theorem rowIndexList_sorted {N : ℕ} (Y : Nat.Partition N) :
    (rowIndexList Y).Pairwise (· ≤ ·) := by
  rw [rowIndexList_def, List.pairwise_flatMap]
  refine ⟨fun r _ ↦ List.pairwise_replicate.mpr (Or.inr le_rfl),
    List.pairwise_lt_range.imp fun {r₁ r₂} hlt x hx y hy ↦ ?_⟩
  rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
  rcases List.mem_replicate.mp hy with ⟨_, rfl⟩
  omega

private theorem mem_rowIndexPrefix_bounds {N : ℕ} (Y : Nat.Partition N) {k x : ℕ}
    (hx : x ∈ rowIndexPrefix Y k) : 1 ≤ x ∧ x ≤ k := by
  rw [rowIndexPrefix, List.mem_flatMap] at hx
  rcases hx with ⟨r, hr, hrx⟩
  rw [List.mem_range] at hr
  rw [List.mem_replicate] at hrx
  omega

private theorem rowIndexList_split {N : ℕ} (Y : Nat.Partition N) {k : ℕ} (hk : k ≤ N) :
    rowIndexList Y =
      rowIndexPrefix Y k ++
        ((List.range' k (N - k)).flatMap fun r ↦
          List.replicate (Y.parts.filter (r < ·)).card (r + 1)) := by
  have hrange : List.range N = List.range k ++ List.range' k (N - k) := by
    rw [List.range_eq_range', List.range_eq_range']
    have h := List.range'_append (s := 0) (m := k) (n := N - k) (step := 1)
    simpa [Nat.add_sub_of_le hk] using h.symm
  rw [rowIndexList, rowIndexPrefix, rowIndexPrefix, hrange, List.flatMap_append]

private theorem rowIndexList_get_le_iff {N : ℕ} (Y : Nat.Partition N) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ N) (k : ℕ) :
    (rowIndexList Y)[i - 1]! ≤ k ↔ i ≤ boxesUpToCol Y k := by
  have hlen : i - 1 < (rowIndexList Y).length := by rw [rowIndexList_length]; omega
  rw [getElem!_pos (rowIndexList Y) (i - 1) hlen]
  rcases le_or_gt k N with hk | hk
  · have hsplit := rowIndexList_split Y hk
    set pfx := rowIndexPrefix Y k
    set sfx := (List.range' k (N - k)).flatMap fun r ↦
      List.replicate (Y.parts.filter (r < ·)).card (r + 1)
    have hpfxlen : pfx.length = boxesUpToCol Y k := rowIndexPrefix_length Y k
    by_cases hlt : i - 1 < pfx.length
    · have hget : (rowIndexList Y)[i - 1] = pfx[i - 1] := by
        simp [hsplit, List.getElem_append_left hlt]
      have hmem : pfx[i - 1] ∈ pfx := List.getElem_mem hlt
      have hle : pfx[i - 1] ≤ k := (mem_rowIndexPrefix_bounds Y hmem).2
      rw [hget]
      constructor
      · intro _; omega
      · intro _; exact hle
    · have hpfxle : pfx.length ≤ i - 1 := Nat.le_of_not_lt hlt
      have hlt' : i - 1 - pfx.length < sfx.length := by
        have hsum : (pfx ++ sfx).length = (rowIndexList Y).length := by rw [hsplit]
        rw [List.length_append] at hsum
        omega
      have hget : (rowIndexList Y)[i - 1] = sfx[i - 1 - pfx.length] := by
        simp [hsplit, List.getElem_append_right hpfxle]
      have hmem : sfx[i - 1 - pfx.length] ∈ sfx := List.getElem_mem hlt'
      have hgt : k + 1 ≤ sfx[i - 1 - pfx.length] := by
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨r, hr, hrx⟩
        rw [List.mem_range'_1] at hr
        rw [List.mem_replicate] at hrx
        omega
      rw [hget]
      constructor
      · intro h; omega
      · intro h; omega
  · have hmem : (rowIndexList Y)[i - 1] ∈ rowIndexList Y := List.getElem_mem hlen
    have hle : (rowIndexList Y)[i - 1] ≤ N := by
      change (rowIndexList Y)[i - 1] ∈ rowIndexPrefix Y N at hmem
      exact (mem_rowIndexPrefix_bounds Y hmem).2
    rw [boxesUpToCol_eq_N_of_le Y hk.le]
    constructor
    · intro _; exact hi₂
    · intro _; omega

/-- Gaiotto pole order `p_i(Y)` (`1 ≤ i ≤ N`) associated to a regular puncture partition `Y`,
defined as `i - (rowIndexList Y)[i - 1]!`. -/
def poleOrder {N : ℕ} (Y : Nat.Partition N) (i : ℕ) : ℕ :=
  i - (rowIndexList Y)[i - 1]!

theorem poleOrder_def {N : ℕ} (Y : Nat.Partition N) (i : ℕ) :
    poleOrder Y i = i - (rowIndexList Y)[i - 1]! := by rfl

private theorem rowIndexList_get_bounds {N : ℕ} (Y : Nat.Partition N) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ N) :
    1 ≤ (rowIndexList Y)[i - 1]! ∧ (rowIndexList Y)[i - 1]! ≤ i := by
  have hlen : i - 1 < (rowIndexList Y).length := by rw [rowIndexList_length]; omega
  have hmem : (rowIndexList Y)[i - 1] ∈ rowIndexList Y := List.getElem_mem hlen
  refine ⟨?_, ?_⟩
  · rw [getElem!_pos (rowIndexList Y) (i - 1) hlen]
    change (rowIndexList Y)[i - 1] ∈ rowIndexPrefix Y N at hmem
    exact (mem_rowIndexPrefix_bounds Y hmem).1
  · exact (rowIndexList_get_le_iff Y hi₁ hi₂ i).mpr (le_boxesUpToCol_self Y hi₂)

/-- Fundamental equivalence characterizing `j ≤ poleOrder Y i` (`1 ≤ i ≤ N`, `j : ℤ`) in terms
of the column box count `boxesUpToCol Y (i - j).toNat`. -/
theorem j_le_poleOrder_iff {N : ℕ} (Y : Nat.Partition N) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ N) (j : ℤ) :
    j ≤ (poleOrder Y i : ℤ) ↔ 1 ≤ (i : ℤ) - j ∧ i ≤ boxesUpToCol Y ((i : ℤ) - j).toNat := by
  obtain ⟨hr₁, hri⟩ := rowIndexList_get_bounds Y hi₁ hi₂
  have hpole : (poleOrder Y i : ℤ) = (i : ℤ) - ((rowIndexList Y)[i - 1]! : ℤ) := by
    rw [poleOrder_def]
    omega
  rw [hpole]
  constructor
  · intro hj
    have hk₁ : 1 ≤ (i : ℤ) - j := by omega
    refine ⟨hk₁, (rowIndexList_get_le_iff Y hi₁ hi₂ ((i : ℤ) - j).toNat).mp ?_⟩
    omega
  · rintro ⟨hk₁, hbox⟩
    have hle := (rowIndexList_get_le_iff Y hi₁ hi₂ ((i : ℤ) - j).toNat).mpr hbox
    omega

@[simp]
theorem poleOrder_ones {N i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ N) :
    poleOrder (TauCeti.Nat.Partition.ones N) i = i - 1 := by
  have hle : (rowIndexList (TauCeti.Nat.Partition.ones N))[i - 1]! ≤ 1 := by
    rw [rowIndexList_get_le_iff _ hi₁ hi₂ 1, boxesUpToCol_ones]
    simp only [one_ne_zero, ↓reduceIte]
    exact hi₂
  have hpos := (rowIndexList_get_bounds (TauCeti.Nat.Partition.ones N) hi₁ hi₂).1
  rw [poleOrder_def]
  omega

@[simp]
theorem poleOrder_indiscrete {N i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ N) :
    poleOrder (Nat.Partition.indiscrete N) i = 0 := by
  have hle := (rowIndexList_get_bounds (Nat.Partition.indiscrete N) hi₁ hi₂).2
  have hge : ¬ ((rowIndexList (Nat.Partition.indiscrete N))[i - 1]! ≤ i - 1) := by
    rw [rowIndexList_get_le_iff _ hi₁ hi₂ (i - 1), boxesUpToCol_indiscrete]
    omega
  rw [poleOrder_def]
  omega

/-- Dominance monotonicity of pole orders: if `Y₁` dominates `Y₂`, then `poleOrder Y₁ i ≤
poleOrder Y₂ i` for `1 ≤ i ≤ N`. -/
theorem poleOrder_le_of_dominates {N : ℕ} {Y₁ Y₂ : Nat.Partition N}
    (hdom : Y₁.Dominates Y₂) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ N) :
    poleOrder Y₁ i ≤ poleOrder Y₂ i := by
  have h := (j_le_poleOrder_iff Y₂ hi₁ hi₂ (poleOrder Y₁ i : ℤ)).mpr ?_
  · exact Int.ofNat_le.mp h
  · have h₁ := (j_le_poleOrder_iff Y₁ hi₁ hi₂ (poleOrder Y₁ i : ℤ)).mp le_rfl
    exact ⟨h₁.1, h₁.2.trans (boxesUpToCol_dominates_iff.mp hdom _)⟩

end PartitionPoleStructure

section NewtonPolygonAndCoulombSpectrum

/-- Scaling dimension `Δ[x] = (p - b) / p` of the cotangent fibre coordinate (`eq:xzscaling`). -/
def scalingX (p b : ℕ) : ℚ := ((p : ℚ) - (b : ℚ)) / (p : ℚ)

/-- Scaling dimension `Δ[z] = b / p` of the base coordinate (`eq:xzscaling`). -/
def scalingZ (p b : ℕ) : ℚ := (b : ℚ) / (p : ℚ)

theorem scalingX_def (p b : ℕ) : scalingX p b = ((p : ℚ) - (b : ℚ)) / (p : ℚ) := by rfl

theorem scalingZ_def (p b : ℕ) : scalingZ p b = (b : ℚ) / (p : ℚ) := by rfl

/-- Normalization identity `Δ[x] + Δ[z] = 1` whenever `p ≠ 0` (`eq:xzscaling`). -/
theorem scalingX_add_scalingZ {p : ℕ} (hp : p ≠ 0) (b : ℕ) :
    scalingX p b + scalingZ p b = 1 := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [scalingX_def, scalingZ_def]
  field_simp
  ring

/-- Scaling dimension of the coefficient `v_{i,j}` of `x^i z^j` (`eq:vijscalingbasic`). -/
def monomialDim (p b N i : ℕ) (j : ℤ) : ℚ :=
  ((N : ℚ) - (i : ℚ)) * scalingX p b - (j : ℚ) * scalingZ p b

theorem monomialDim_def (p b N i : ℕ) (j : ℤ) :
    monomialDim p b N i j = ((N : ℚ) - (i : ℚ)) * scalingX p b - (j : ℚ) * scalingZ p b := by rfl

/-- Scaling dimension of the coefficient of `x^{N-i} z^{jPow}` in `ϕ_i(z) x^{N-i}` (`spectral`). -/
def casimirCoeffDim (p b i : ℕ) (jPow : ℤ) : ℚ :=
  (i : ℚ) * scalingX p b - (jPow : ℚ) * scalingZ p b

theorem casimirCoeffDim_def (p b i : ℕ) (jPow : ℤ) :
    casimirCoeffDim p b i jPow = (i : ℚ) * scalingX p b - (jPow : ℚ) * scalingZ p b := by rfl

theorem monomialDim_sub_eq_casimirCoeffDim (p b N i : ℕ) (hi : i ≤ N) (jPow : ℤ) :
    monomialDim p b N (N - i) jPow = casimirCoeffDim p b i jPow := by
  rw [monomialDim_def, casimirCoeffDim_def, Nat.cast_sub hi]
  ring

/-- Negated-exponent identity for `casimirCoeffDim` (`jNeg = -jPow`):
`casimirCoeffDim p b i (-jNeg) = i - (i - jNeg) * b / p` when `0 < p`. -/
theorem casimirCoeffDim_neg {p : ℕ} (hp : 0 < p) (b i : ℕ) (jNeg : ℤ) :
    casimirCoeffDim p b i (-jNeg) =
      (i : ℚ) - ((i : ℚ) - (jNeg : ℚ)) * (b : ℚ) / (p : ℚ) := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [casimirCoeffDim_def, scalingX_def, scalingZ_def]
  push_cast
  field_simp
  ring

/-- Leading `z`-power `q_i` of the `i`-th differential `ϕ_i(z)` in `eq:phizpower`:
`⌊min(i, b) * (p - b) / b⌋ - max(0, i - b)`. -/
def zUpperBound (p b i : ℕ) : ℤ :=
  ((min i b : ℤ) * ((p : ℤ) - (b : ℤ))) / (b : ℤ) - max 0 ((i : ℤ) - (b : ℤ))

theorem zUpperBound_def (p b i : ℕ) :
    zUpperBound p b i =
      ((min i b : ℤ) * ((p : ℤ) - (b : ℤ))) / (b : ℤ) - max 0 ((i : ℤ) - (b : ℤ)) := by rfl

/-- Closed integer interval `[lo, hi]` as a duplicate-free list. -/
private def intIcc (lo hi : ℤ) : List ℤ :=
  (List.range (hi + 1 - lo).toNat).map fun (t : ℕ) ↦ lo + (t : ℤ)

private theorem mem_intIcc {lo hi x : ℤ} : x ∈ intIcc lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  rw [intIcc, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨(x - lo).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

private theorem nodup_intIcc (lo hi : ℤ) : (intIcc lo hi).Nodup := by
  refine List.Nodup.map ?_ List.nodup_range
  intro a b hab
  exact Int.natCast_inj.mp (add_left_cancel hab)

/-- All naive monomial index pairs `(i, jNeg)` (with `jNeg = -jPow`) occurring in the
differentials `ϕ_i(z)` (`2 ≤ i ≤ N`, excluding the mass-matrix Casimir `jPow = q_i` when
`b < i`). -/
def newtonPolygonAllPairs (p b N : ℕ) (Y : Nat.Partition N) : List (ℕ × ℤ) :=
  (List.range' 2 (N + 1 - 2)).flatMap fun i ↦
    ((intIcc (-(zUpperBound p b i) + if b < i then 1 else 0) (poleOrder Y i : ℤ))).map
      (i, ·)

private theorem newtonPolygonAllPairs_def (p b N : ℕ) (Y : Nat.Partition N) :
    newtonPolygonAllPairs p b N Y =
      (List.range' 2 (N + 1 - 2)).flatMap fun i ↦
        ((intIcc (-(zUpperBound p b i) + if b < i then 1 else 0) (poleOrder Y i : ℤ))).map
          (i, ·) := by rfl

/-- Newton polygon Coulomb branch operator index pairs `(i, jNeg)` (scaling dimension `Δ > 1`). -/
def newtonPolygonPairs (p b N : ℕ) (Y : Nat.Partition N) : List (ℕ × ℤ) :=
  (newtonPolygonAllPairs p b N Y).filter
    fun x ↦ (x.1 : ℤ) * (p : ℤ) - ((x.1 : ℤ) - x.2) * (b : ℤ) > (p : ℤ)

theorem newtonPolygonPairs_def (p b N : ℕ) (Y : Nat.Partition N) :
    newtonPolygonPairs p b N Y =
      (newtonPolygonAllPairs p b N Y).filter
        fun x ↦ (x.1 : ℤ) * (p : ℤ) - ((x.1 : ℤ) - x.2) * (b : ℤ) > (p : ℤ) := by rfl

/-- Simplified canonical Coulomb branch index pairs `(i, k)` with `2 ≤ i ≤ N`, `1 ≤ k < p`,
`i ≤ boxesUpToCol Y k`, and `i * p - k * b > p`. -/
def coulombPairs (p b N : ℕ) (Y : Nat.Partition N) : List (ℕ × ℕ) :=
  (List.range' 2 (N + 1 - 2)).flatMap fun i ↦
    ((List.range' 1 (p - 1)).filter fun k ↦ i ≤ boxesUpToCol Y k ∧ p < i * p - k * b).map (i, ·)

theorem coulombPairs_def (p b N : ℕ) (Y : Nat.Partition N) :
    coulombPairs p b N Y =
      (List.range' 2 (N + 1 - 2)).flatMap fun i ↦
        ((List.range' 1 (p - 1)).filter fun k ↦
          i ≤ boxesUpToCol Y k ∧ p < i * p - k * b).map (i, ·) := by rfl

/-- Multiset of Coulomb branch operator scaling dimensions for `D_p^b(sl_N, [Y])`. -/
def coulombSpectrum (p b N : ℕ) (Y : Nat.Partition N) : Multiset ℚ :=
  ↑((coulombPairs p b N Y).map fun x ↦ ((x.1 * p - x.2 * b : ℕ) : ℚ) / (p : ℚ))

theorem coulombSpectrum_def (p b N : ℕ) (Y : Nat.Partition N) :
    coulombSpectrum p b N Y =
      ↑((coulombPairs p b N Y).map fun x ↦ ((x.1 * p - x.2 * b : ℕ) : ℚ) / (p : ℚ)) := by rfl

theorem nodup_coulombPairs (p b N : ℕ) (Y : Nat.Partition N) :
    (coulombPairs p b N Y).Nodup := by
  rw [coulombPairs_def, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, (List.nodup_range').imp fun {i₁ i₂} hne ↦ ?_⟩
  · exact (((List.nodup_range').filter _).map fun a b h ↦ (Prod.mk.inj h).2)
  · rw [Function.onFun, List.disjoint_left]
    intro x hx₁ hx₂
    rw [List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, h⟩
    exact hne (congrArg Prod.fst h).symm

theorem nodup_newtonPolygonAllPairs (p b N : ℕ) (Y : Nat.Partition N) :
    (newtonPolygonAllPairs p b N Y).Nodup := by
  rw [newtonPolygonAllPairs_def, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, (List.nodup_range').imp fun {i₁ i₂} hne ↦ ?_⟩
  · exact ((nodup_intIcc _ _).map fun a b h ↦ (Prod.mk.inj h).2)
  · rw [Function.onFun, List.disjoint_left]
    intro x hx₁ hx₂
    rw [List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, h⟩
    exact hne (congrArg Prod.fst h).symm

theorem mem_newtonPolygonAllPairs {p b N : ℕ} {Y : Nat.Partition N} {i : ℕ} {jNeg : ℤ} :
    (i, jNeg) ∈ newtonPolygonAllPairs p b N Y ↔
      2 ≤ i ∧ i ≤ N ∧ -(zUpperBound p b i) + (if b < i then 1 else 0) ≤ jNeg ∧
        jNeg ≤ (poleOrder Y i : ℤ) := by
  simp only [newtonPolygonAllPairs_def, List.mem_flatMap, List.mem_map, List.mem_range'_1,
    mem_intIcc, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', hj', rfl, rfl⟩
    exact ⟨hi'.1, by omega, hj'.1, hj'.2⟩
  · rintro ⟨hi₁, hi₂, hj₁, hj₂⟩
    exact ⟨i, ⟨hi₁, by omega⟩, jNeg, ⟨hj₁, hj₂⟩, rfl, rfl⟩

theorem mem_coulombPairs {p b N : ℕ} {Y : Nat.Partition N} {i k : ℕ} :
    (i, k) ∈ coulombPairs p b N Y ↔
      2 ≤ i ∧ i ≤ N ∧ 1 ≤ k ∧ k < p ∧ i ≤ boxesUpToCol Y k ∧ p < i * p - k * b := by
  simp only [coulombPairs_def, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range'_1,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', k', hk', rfl, rfl⟩
    exact ⟨hi'.1, by omega, hk'.1.1, by omega, hk'.2.1, hk'.2.2⟩
  · rintro ⟨hi₁, hi₂, hk₁, hk₂, hbox, hgt⟩
    exact ⟨i, ⟨hi₁, by omega⟩, k, ⟨⟨hk₁, by omega⟩, hbox, hgt⟩, rfl, rfl⟩

private theorem int_bound_iff_lt_p {p b i k : ℕ} (hb : 1 ≤ b)
    (hgt : (p : ℤ) < (i : ℤ) * (p : ℤ) - (k : ℤ) * (b : ℤ)) :
    -(zUpperBound p b i) + (if b < i then 1 else 0) ≤ (i : ℤ) - (k : ℤ) ↔ k < p := by
  have hbpos : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  have hbne : (b : ℤ) ≠ 0 := hbpos.ne'
  by_cases hbi : b < i
  · have hmin : min i b = b := min_eq_right hbi.le
    have hz : zUpperBound p b i = (p : ℤ) - (i : ℤ) := by
      rw [zUpperBound_def, ← Nat.cast_min, hmin]
      have hmul : ((b : ℤ) * ((p : ℤ) - (b : ℤ))) / (b : ℤ) = (p : ℤ) - (b : ℤ) :=
        Int.mul_ediv_cancel_left _ hbne
      rw [hmul]
      omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbi h), hz]
    omega
  · have hib : i ≤ b := Nat.le_of_not_lt hbi
    have hmin : min i b = i := min_eq_left hib
    have hmax : max 0 ((i : ℤ) - (b : ℤ)) = 0 := max_eq_left (by omega)
    have hz : (i : ℤ) + zUpperBound p b i = ((i : ℤ) * (p : ℤ)) / (b : ℤ) := by
      rw [zUpperBound_def, ← Nat.cast_min, hmin, hmax, sub_zero, add_comm,
        ← Int.add_mul_ediv_right _ _ hbne]
      congr 1
      ring
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbi)]
    have hiff : (k : ℤ) ≤ (i : ℤ) + zUpperBound p b i ↔ (k : ℤ) * (b : ℤ) ≤ (i : ℤ) * (p : ℤ) := by
      rw [hz, Int.le_ediv_iff_mul_le hbpos]
    constructor
    · intro hle
      have hk := hiff.mp (by omega)
      by_contra hpk
      have hpk' : (p : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr (Nat.le_of_not_lt hpk)
      have hib' : (i : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr hib
      nlinarith
    · intro hkp
      have hle' : (k : ℤ) * (b : ℤ) ≤ (i : ℤ) * (p : ℤ) := by omega
      have hle'' := hiff.mpr hle'
      omega

/-- Equivalence between the Newton polygon enumeration and `coulombSpectrum` for all `p ≥ 1`,
`b ≥ 1`, and partitions `Y : Nat.Partition N`. -/
theorem coulombSpectrum_eq_newtonPolygon {p b N : ℕ} (hp : 1 ≤ p) (hb : 1 ≤ b)
    (Y : Nat.Partition N) :
    coulombSpectrum p b N Y =
      ↑((newtonPolygonPairs p b N Y).map fun x ↦ casimirCoeffDim p b x.1 (-x.2)) := by
  let pairToNat : ℕ × ℤ → ℕ × ℕ := fun x ↦ (x.1, (x.1 - x.2).toNat)
  have hnodup₁ : ((newtonPolygonPairs p b N Y).map pairToNat).Nodup := by
    refine List.Nodup.map_on ?_ ((nodup_newtonPolygonAllPairs p b N Y).filter _)
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    rw [newtonPolygonPairs_def, List.mem_filter, mem_newtonPolygonAllPairs] at h₁ h₂
    have hj₁ := (j_le_poleOrder_iff Y (by omega) h₁.1.2.1 j₁).mp h₁.1.2.2.2
    have hj₂ := (j_le_poleOrder_iff Y (by omega) h₂.1.2.1 j₂).mp h₂.1.2.2.2
    have hi : i₁ = i₂ := (Prod.mk.inj heq).1
    have hk : (i₁ - j₁).toNat = (i₂ - j₂).toNat := (Prod.mk.inj heq).2
    have hkj : (i₁ : ℤ) - j₁ = (i₂ : ℤ) - j₂ := by omega
    ext <;> omega
  have hperm : ((newtonPolygonPairs p b N Y).map pairToNat).Perm (coulombPairs p b N Y) := by
    rw [List.perm_ext_iff_of_nodup hnodup₁ (nodup_coulombPairs p b N Y)]
    rintro ⟨i, k⟩
    rw [mem_coulombPairs, List.mem_map]
    constructor
    · rintro ⟨⟨i', jNeg⟩, hmem, heq⟩
      rw [newtonPolygonPairs_def, List.mem_filter, decide_eq_true_eq,
        mem_newtonPolygonAllPairs] at hmem
      rcases hmem with ⟨⟨hi₁, hi₂, hjlo, hjhi⟩, hgt⟩
      obtain ⟨hk₁, hbox⟩ := (j_le_poleOrder_iff Y (by omega) hi₂ jNeg).mp hjhi
      rcases Prod.mk.inj heq with ⟨rfl, hk'⟩
      have hkj : (i' : ℤ) - jNeg = (k : ℤ) := by omega
      have hjNeg : jNeg = (i' : ℤ) - (k : ℤ) := by omega
      subst hjNeg
      have hkge : 1 ≤ k := by omega
      have hgt' : (p : ℤ) < (i' : ℤ) * (p : ℤ) - (k : ℤ) * (b : ℤ) := by
        simpa [sub_sub_cancel] using hgt
      have hkp := (int_bound_iff_lt_p hb hgt').mp hjlo
      have hleNat : k * b ≤ i' * p := by exact_mod_cast (by omega : (k : ℤ) * b ≤ i' * p)
      have hgtNat : p < i' * p - k * b := by
        exact_mod_cast (by rw [Nat.cast_sub hleNat, Nat.cast_mul, Nat.cast_mul]; omega :
          (p : ℤ) < ((i' * p - k * b : ℕ) : ℤ))
      refine ⟨hi₁, hi₂, hkge, hkp, by simpa using hbox, hgtNat⟩
    · rintro ⟨hi₁, hi₂, hk₁, hk₂, hbox, hgt⟩
      refine ⟨(i, (i : ℤ) - (k : ℤ)), ?_, ?_⟩
      · rw [newtonPolygonPairs_def, List.mem_filter, decide_eq_true_eq, mem_newtonPolygonAllPairs]
        have hgt' : (p : ℤ) < (i : ℤ) * (p : ℤ) - (k : ℤ) * (b : ℤ) := by omega
        have hjlo := (int_bound_iff_lt_p hb hgt').mpr hk₂
        have hjhi := (j_le_poleOrder_iff Y (by omega) hi₂ ((i : ℤ) - (k : ℤ))).mpr
          ⟨by omega, by simpa using hbox⟩
        refine ⟨⟨hi₁, hi₂, hjlo, hjhi⟩, ?_⟩
        simpa [sub_sub_cancel] using hgt'
      · simp [pairToNat]
  symm
  have hmap :
      (newtonPolygonPairs p b N Y).map (fun x ↦ casimirCoeffDim p b x.1 (-x.2)) =
        ((newtonPolygonPairs p b N Y).map pairToNat).map
          (fun x ↦ ((x.1 * p - x.2 * b : ℕ) : ℚ) / (p : ℚ)) := by
    rw [List.map_map]
    refine List.map_congr_left fun ⟨i, jNeg⟩ hmem ↦ ?_
    rw [newtonPolygonPairs_def, List.mem_filter, decide_eq_true_eq,
      mem_newtonPolygonAllPairs] at hmem
    obtain ⟨hk₁, _⟩ := (j_le_poleOrder_iff Y (by omega) hmem.1.2.1 jNeg).mp hmem.1.2.2.2
    have htoNatZ : (((i : ℤ) - jNeg).toNat : ℤ) = (i : ℤ) - jNeg := Int.toNat_of_nonneg (by omega)
    have hle : ((i : ℤ) - jNeg).toNat * b ≤ i * p := by
      have hgt := hmem.2
      dsimp at hgt
      exact_mod_cast (by rw [Nat.cast_mul, htoNatZ]; omega :
        ((((i : ℤ) - jNeg).toNat * b : ℕ) : ℤ) ≤ ((i * p : ℕ) : ℤ))
    rw [casimirCoeffDim_neg hp b i jNeg]
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_def, pairToNat]
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul]
    have htoNat : (((i : ℤ) - jNeg).toNat : ℚ) = (i : ℚ) - (jNeg : ℚ) := by
      exact_mod_cast htoNatZ
    rw [htoNat]
    field_simp
  rw [hmap, coulombSpectrum_def, Multiset.coe_eq_coe]
  exact hperm.map _

/-- Complex dimension `r` of the Coulomb branch (`adRank p b N Y`). -/
def adRank (p b N : ℕ) (Y : Nat.Partition N) : ℕ :=
  (coulombSpectrum p b N Y).card

theorem adRank_def (p b N : ℕ) (Y : Nat.Partition N) :
    adRank p b N Y = (coulombSpectrum p b N Y).card := by rfl

/-- Number of `N = 2` exactly marginal deformations (counted by Coulomb branch operators of
scaling dimension `Δ = 2`). -/
def emdCount (p b N : ℕ) (Y : Nat.Partition N) : ℕ :=
  (coulombSpectrum p b N Y).count 2

theorem emdCount_def (p b N : ℕ) (Y : Nat.Partition N) :
    emdCount p b N Y = (coulombSpectrum p b N Y).count 2 := by rfl

/-- Number of mass parameters (`Δ = 1`) in the naive Newton polygon differentials `ϕ_i(z)`. -/
def massParamCount (p b N : ℕ) (Y : Nat.Partition N) : ℕ :=
  ((newtonPolygonAllPairs p b N Y).map fun x ↦ casimirCoeffDim p b x.1 (-x.2)).count 1

theorem massParamCount_def (p b N : ℕ) (Y : Nat.Partition N) :
    massParamCount p b N Y =
      ((newtonPolygonAllPairs p b N Y).map fun x ↦ casimirCoeffDim p b x.1 (-x.2)).count 1 := by
  rfl

/-- Number of naive dimension-zero couplings (`Δ = 0`) in `ϕ_i(z)`. -/
def naiveEmdCount (p b N : ℕ) (Y : Nat.Partition N) : ℕ :=
  ((newtonPolygonAllPairs p b N Y).map fun x ↦ casimirCoeffDim p b x.1 (-x.2)).count 0

theorem naiveEmdCount_def (p b N : ℕ) (Y : Nat.Partition N) :
    naiveEmdCount p b N Y =
      ((newtonPolygonAllPairs p b N Y).map fun x ↦ casimirCoeffDim p b x.1 (-x.2)).count 0 := by
  rfl

/-- Self-consistency (conformality) check of Section 2.2: the number of dimension-two Coulomb
branch operators does not exceed the number of naive dimension-zero terms. -/
def conformalityConsistent (p b N : ℕ) (Y : Nat.Partition N) : Prop :=
  emdCount p b N Y ≤ naiveEmdCount p b N Y

theorem conformalityConsistent_iff (p b N : ℕ) (Y : Nat.Partition N) :
    conformalityConsistent p b N Y ↔ emdCount p b N Y ≤ naiveEmdCount p b N Y := Iff.rfl

theorem emdCount_eq_count_two_newtonPolygon {p b N : ℕ} (hp : 1 ≤ p) (hb : 1 ≤ b)
    (Y : Nat.Partition N) :
    emdCount p b N Y =
      ((newtonPolygonAllPairs p b N Y).map fun x ↦ casimirCoeffDim p b x.1 (-x.2)).count 2 := by
  rw [emdCount_def, coulombSpectrum_eq_newtonPolygon hp hb Y, Multiset.coe_count,
    newtonPolygonPairs_def, List.count_eq_length_filter, List.count_eq_length_filter,
    List.filter_map, List.filter_map, List.filter_filter, List.length_map, List.length_map]
  congr 1
  refine List.filter_congr fun ⟨i, jNeg⟩ _ ↦ ?_
  simp only [Function.comp_def, Bool.and_eq_left_iff_imp, decide_eq_true_eq, beq_iff_eq]
  intro h
  rw [casimirCoeffDim_neg hp b i jNeg] at h
  have hpq : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  have hmul : (i : ℚ) * (p : ℚ) - ((i : ℚ) - (jNeg : ℚ)) * (b : ℚ) = 2 * (p : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := hpq.ne'
    field_simp at h
    linarith
  have hmulz : (i : ℤ) * (p : ℤ) - ((i : ℤ) - jNeg) * (b : ℤ) = 2 * (p : ℤ) := by
    exact_mod_cast hmul
  omega

private theorem emdPairs_inj_aux {p b N : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) (Y : Nat.Partition N) :
    let emdL := (coulombPairs p b N Y).filter fun x ↦ x.1 * p - x.2 * b = 2 * p
    let zeroL := (newtonPolygonAllPairs p b N Y).filter
      fun x ↦ (x.1 : ℤ) * (p : ℤ) - ((x.1 : ℤ) - x.2) * (b : ℤ) = 0
    emdL.length ≤ zeroL.length := by
  intro emdL zeroL
  let f : ℕ × ℕ → ℕ × ℤ := fun x ↦
    if x.1 = 3 then (b, (b : ℤ) - (p : ℤ)) else (x.1 - 2, ((x.1 - 2 : ℕ) : ℤ) - (x.2 : ℤ))
  have hnodupEmd : emdL.Nodup := (nodup_coulombPairs p b N Y).filter _
  have hmem : ∀ x ∈ emdL, f x ∈ zeroL := by
    intro ⟨i, k⟩ hx
    simp only [emdL, List.mem_filter, decide_eq_true_eq, mem_coulombPairs] at hx
    rcases hx with ⟨⟨hi₁, hi₂, hk₁, hk₂, hbox, hgt⟩, heq⟩
    have hkb : (i : ℤ) * (p : ℤ) - (k : ℤ) * (b : ℤ) = 2 * (p : ℤ) := by
      have hkle : k * b ≤ i * p := by omega
      exact_mod_cast (by omega : (i * p : ℕ) - k * b = 2 * p)
    by_cases hi3 : i = 3
    · subst hi3
      have hpkb : p = k * b := by omega
      have hbp : b ≤ p := by rw [hpkb]; exact Nat.le_mul_of_pos_left b hk₁
      have hb₂ : 2 ≤ b := by
        by_contra hb1
        have : b = 1 := by omega
        subst this; omega
      have hbox_b : b ≤ boxesUpToCol Y p :=
        (le_boxesUpToCol_self Y hbN).trans (boxesUpToCol_mono Y hbp)
      have hz_b : -(zUpperBound p b b) + (if b < b then 1 else 0) ≤ (b : ℤ) - (p : ℤ) := by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl b)), zUpperBound_def,
          ← Nat.cast_min, min_self]
        have hmax : max 0 ((b : ℤ) - (b : ℤ)) = 0 := by simp
        rw [hmax, sub_zero, Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr (by omega))]
        omega
      have hjhi : (b : ℤ) - (p : ℤ) ≤ (poleOrder Y b : ℤ) :=
        (j_le_poleOrder_iff Y (by omega) hbN ((b : ℤ) - (p : ℤ))).mpr
          ⟨by omega, by simpa using hbox_b⟩
      simp only [f, ↓reduceIte, zeroL, List.mem_filter, decide_eq_true_eq,
        mem_newtonPolygonAllPairs]
      refine ⟨⟨hb₂, hbN, hz_b, hjhi⟩, ?_⟩
      ring
    · have hi₄ : 4 ≤ i := by
        by_contra hlt
        have hi2 : i = 2 := by omega
        subst hi2
        have hpos : 1 ≤ k * b := Nat.mul_pos hk₁ hb
        omega
      have hbox' : i - 2 ≤ boxesUpToCol Y k := le_trans (by omega) hbox
      have hz' : -(zUpperBound p b (i - 2)) + (if b < i - 2 then 1 else 0) ≤
          ((i - 2 : ℕ) : ℤ) - (k : ℤ) := by
        have hbpos : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
        have hbne : (b : ℤ) ≠ 0 := hbpos.ne'
        by_cases hbi : b < i - 2
        · have hzval : zUpperBound p b (i - 2) = (p : ℤ) - ((i - 2 : ℕ) : ℤ) := by
            rw [zUpperBound_def, ← Nat.cast_min, min_eq_right hbi.le,
              Int.mul_ediv_cancel_left _ hbne]
            omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbi h), hzval]
          omega
        · have hib : i - 2 ≤ b := Nat.le_of_not_lt hbi
          have hmax : max 0 (((i - 2 : ℕ) : ℤ) - (b : ℤ)) = 0 := max_eq_left (by omega)
          have hid : ((i - 2 : ℕ) : ℤ) + zUpperBound p b (i - 2) =
              (((i - 2 : ℕ) : ℤ) * (p : ℤ)) / (b : ℤ) := by
            rw [zUpperBound_def, ← Nat.cast_min, min_eq_left hib, hmax, sub_zero, add_comm,
              ← Int.add_mul_ediv_right _ _ hbne]
            congr 1; ring
          have hkb' : (k : ℤ) * (b : ℤ) ≤ ((i - 2 : ℕ) : ℤ) * (p : ℤ) := by
            have : ((i - 2 : ℕ) : ℤ) = (i : ℤ) - 2 := by omega
            rw [this]; linarith
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbi)]
          have hle_div : (k : ℤ) ≤ ((i - 2 : ℕ) : ℤ) + zUpperBound p b (i - 2) := by
            rw [hid, Int.le_ediv_iff_mul_le hbpos]
            exact hkb'
          omega
      have hjhi' : ((i - 2 : ℕ) : ℤ) - (k : ℤ) ≤ (poleOrder Y (i - 2) : ℤ) :=
        (j_le_poleOrder_iff Y (by omega) (by omega) (((i - 2 : ℕ) : ℤ) - (k : ℤ))).mpr
          ⟨by omega, by simpa using hbox'⟩
      simp only [f, hi3, ↓reduceIte, zeroL, List.mem_filter, decide_eq_true_eq,
        mem_newtonPolygonAllPairs]
      refine ⟨⟨by omega, by omega, hz', hjhi'⟩, ?_⟩
      have hi2 : ((i - 2 : ℕ) : ℤ) = (i : ℤ) - 2 := by omega
      rw [hi2]
      linarith
  have hinj : ∀ x ∈ emdL, ∀ y ∈ emdL, f x = f y → x = y := by
    rintro ⟨i₁, k₁⟩ hx ⟨i₂, k₂⟩ hy heq
    simp only [emdL, List.mem_filter, decide_eq_true_eq, mem_coulombPairs] at hx hy
    by_cases h1 : i₁ = 3 <;> by_cases h2 : i₂ = 3
    · subst h1; subst h2
      have hk1eq : k₁ * b = p := by omega
      have hk2eq : k₂ * b = p := by omega
      have : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right hb (hk1eq.trans hk2eq.symm)
      subst this; rfl
    · exfalso
      simp only [f, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      omega
    · exfalso
      simp only [f, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      omega
    · simp only [f, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      have hi : i₁ = i₂ := by omega
      subst hi
      have hk : k₁ = k₂ := by omega
      subst hk; rfl
  have hnodupMap : (emdL.map f).Nodup := hnodupEmd.map_on hinj
  calc emdL.length = (emdL.map f).length := (List.length_map f).symm
    _ ≤ zeroL.length := (hnodupMap.subperm fun z hz ↦ by
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact hmem x hx).length_le

/-- The conformality excess check `emdCount p b N Y ≤ naiveEmdCount p b N Y` holds for all
parameters `p ≥ 1`, `1 ≤ b ≤ N`, and partitions `Y : Nat.Partition N`. -/
theorem conformalityConsistent_of_le {p b N : ℕ} (hp : 1 ≤ p) (hb : 1 ≤ b) (hbN : b ≤ N)
    (Y : Nat.Partition N) : conformalityConsistent p b N Y := by
  rw [conformalityConsistent_iff, emdCount_def, coulombSpectrum_def, Multiset.coe_count,
    List.count_eq_length_filter, List.filter_map, List.length_map,
    naiveEmdCount_def, List.count_eq_length_filter, List.filter_map, List.length_map]
  have h1 : (coulombPairs p b N Y).filter
      ((fun x : ℚ ↦ x == 2) ∘ fun x ↦ ((x.1 * p - x.2 * b : ℕ) : ℚ) / p) =
      (coulombPairs p b N Y).filter fun x ↦ x.1 * p - x.2 * b = 2 * p := by
    refine List.filter_congr fun ⟨i, k⟩ _ ↦ ?_
    simp only [Function.comp_def]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    have hpq : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
    have hp0 : (p : ℚ) ≠ 0 := hpq.ne'
    constructor
    · intro h
      have hmul : ((i * p - k * b : ℕ) : ℚ) = 2 * (p : ℚ) := by
        field_simp at h
        linarith
      exact_mod_cast hmul
    · intro h
      rw [h, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
  have h2 : (newtonPolygonAllPairs p b N Y).filter
      ((fun x : ℚ ↦ x == 0) ∘ fun x ↦ casimirCoeffDim p b x.1 (-x.2)) =
      (newtonPolygonAllPairs p b N Y).filter
        fun x ↦ (x.1 : ℤ) * (p : ℤ) - ((x.1 : ℤ) - x.2) * (b : ℤ) = 0 := by
    refine List.filter_congr fun ⟨i, jNeg⟩ _ ↦ ?_
    simp only [Function.comp_def, casimirCoeffDim_neg hp b i jNeg]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    have hpq : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
    have hp0 : (p : ℚ) ≠ 0 := hpq.ne'
    constructor
    · intro h
      have hmul : (i : ℚ) * (p : ℚ) - ((i : ℚ) - (jNeg : ℚ)) * (b : ℚ) = 0 := by
        field_simp at h
        linarith
      exact_mod_cast hmul
    · intro h
      have hmul : (i : ℚ) * (p : ℚ) - ((i : ℚ) - (jNeg : ℚ)) * (b : ℚ) = 0 := by
        exact_mod_cast h
      field_simp
      linarith
  rw [h1, h2]
  exact emdPairs_inj_aux hb hbN Y

/-- Every Coulomb branch operator scaling dimension satisfies `1 < Δ`. -/
theorem coulombSpectrum_pos {p b N : ℕ} (hp : 0 < p) (Y : Nat.Partition N)
    {Δ : ℚ} (hΔ : Δ ∈ coulombSpectrum p b N Y) : 1 < Δ := by
  rw [coulombSpectrum_def, Multiset.mem_coe, List.mem_map] at hΔ
  rcases hΔ with ⟨⟨i, k⟩, hk, rfl⟩
  rw [mem_coulombPairs] at hk
  have hpq : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  rw [lt_div_iff₀ hpq, one_mul]
  exact_mod_cast hk.2.2.2.2.2

/-- Dominance anti-monotonicity of the Coulomb branch spectrum: if `Y₁` dominates `Y₂`, then
`coulombSpectrum p b N Y₁ ≤ coulombSpectrum p b N Y₂` as multisets. -/
theorem coulombSpectrum_le_of_dominates {p b N : ℕ} {Y₁ Y₂ : Nat.Partition N}
    (hdom : Y₁.Dominates Y₂) : coulombSpectrum p b N Y₁ ≤ coulombSpectrum p b N Y₂ := by
  rw [coulombSpectrum_def, coulombSpectrum_def, ← Multiset.map_coe, ← Multiset.map_coe]
  refine Multiset.map_le_map ?_
  rw [Multiset.coe_le]
  refine List.Nodup.subperm (nodup_coulombPairs p b N Y₁) fun x hx ↦ ?_
  rcases x with ⟨i, k⟩
  rw [mem_coulombPairs] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
    hx.2.2.2.2.1.trans (boxesUpToCol_dominates_iff.mp hdom k), hx.2.2.2.2.2⟩

end NewtonPolygonAndCoulombSpectrum

end Papers.arxiv_2311_12123
