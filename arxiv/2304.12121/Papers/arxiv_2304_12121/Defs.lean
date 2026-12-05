module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Došlić, Luka Podrug, "Sweet
   division problems: from chocolate bars to honeycomb strips and back", arXiv:2304.12121,
   https://arxiv.org/abs/2304.12121. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.Composition
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Data.Nat.Choose.Basic

/-!
# Definitions and Boundary Values for Chocolate Bar and Honeycomb Strip Divisions

This module defines the inner dual graphs and division-counting sequences for $2 \times n$
rectangular strips ("chocolate bars") and length-$n$ staggered hexagonal strips ("honeycomb
strips") on `SimpleGraph.compositions` and `SimpleGraph.compositionsExact`.

## Main declarations

- **Inner dual graphs and subgraph embedding**: `chocolateGraph`, `chocolateGraph_def`,
  `chocolateGraph_eq_boxProd`, `chocolateGraph_adj`, `chocolateVertexEquiv`,
  `chocolateLinearGraph`, `chocolateGraphIsoLinear`, `honeycombGraph`, `honeycombGraph_def`,
  `honeycombGraph_adj`, `chocolateLinearGraph_le_honeycombGraph`,
  `isComposition_honeycombGraph_of_chocolateLinearGraph`,
  `card_compositionsExact_chocolateLinearGraph`.
- **Chocolate bar division counts**: `rRect`, `rRect_of_neg`, `rRect_ofNat`,
  `rRect_eq_zero_of_two_mul_lt`, `rRectTotal`, `rRectTotal_def`, `rRectTotal_eq_sum`,
  `LastColSeparated`, `qRect`, `qRect_of_neg`, `qRect_ofNat`, `qRect_zero`, `tRect`,
  `tRect_ofNat`, `rRect_eq_tRect_add_qRect`.
- **Honeycomb strip division counts**: `dHex`, `dHex_of_neg`, `dHex_ofNat`,
  `dHex_eq_zero_of_lt`, `dHex_eq_zero_of_lt_of_pos`, `dHexTotal`, `dHexTotal_def`,
  `dHexTotal_eq_sum`, `LastTwoHexSeparated`, `sHex`, `sHex_of_neg`, `sHex_ofNat`, `sHex_zero`,
  `sHex_one`, `sHex_eq_zero_of_lt`, `tHex`, `tHex_ofNat`, `tHex_eq_zero_of_lt`,
  `dHex_eq_tHex_add_sHex`, `sHexTotal`, `tHexTotal`, `dHexTotal_eq_tHexTotal_add_sHexTotal`.
- **Exact initial and boundary evaluations**: `rRect_zero_zero`, `rRect_zero_of_ne`,
  `rRect_of_pos_zero`, `rRect_of_pos_one`, `rRect_two_mul_self`, `rRect_one_two`,
  `qRect_one_one`, `qRect_one_two`, `dHex_zero_one`, `dHex_zero_of_ne_one`,
  `dHex_zero`, `dHex_one`, `dHex_of_pos_zero`, `dHex_of_pos_one`, `dHex_self`,
  `dHexTotal_one`, `dHexTotal_two`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2304.12121v1`,
lines 119–564, including `\label{fig:rec_grid n}`, `\label{fig:rec_grid examp}`,
`\label{fig:grid1}`, `\label{fig:grid n=4}`, and `\label{fig:valid and not valid division n=4}`).
-/

public section

namespace Papers.arxiv_2304_12121

open Finset SimpleGraph

/-! ### 1. Inner Dual Graphs and Subgraph Embedding -/

/-- The inner dual of a $2 \times n$ rectangular strip ("chocolate bar" of length $n$): the
rectangular grid graph `Combinatorics.Grid.rectGridGraph n 2` on `Fin n × Fin 2`. -/
@[expose] def chocolateGraph (n : ℕ) : SimpleGraph (Fin n × Fin 2) :=
  Combinatorics.Grid.rectGridGraph n 2

/-- Definitional unfolding of `chocolateGraph`. -/
theorem chocolateGraph_def (n : ℕ) :
    chocolateGraph n = Combinatorics.Grid.rectGridGraph n 2 :=
  rfl

/-- Box-product characterization of `chocolateGraph n` as `pathGraph n □ pathGraph 2`. -/
theorem chocolateGraph_eq_boxProd (n : ℕ) :
    chocolateGraph n = SimpleGraph.boxProd (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph 2) :=
  Combinatorics.Grid.rectGridGraph_eq_boxProd n 2

/-- Adjacency characterization in the $2 \times n$ ladder graph `chocolateGraph n`. -/
@[simp]
theorem chocolateGraph_adj {n : ℕ} (u v : Fin n × Fin 2) :
    (chocolateGraph n).Adj u v ↔
      ((u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1) ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2) := by
  rw [chocolateGraph_eq_boxProd]
  simp only [boxProd_adj, pathGraph_adj, Fin.ext_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨?_, h1⟩
      have hu2 := u.2.2; have hv2 := v.2.2; omega

/-- Linear column-by-column bijection `Fin n × Fin 2 ≃ Fin (2 * n)` matching the square
numbering $1, 2, \dots, 2n$ in the rectangular strip diagram. -/
@[expose] def chocolateVertexEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
  invFun m := (⟨m.1 / 2, by omega⟩, ⟨m.1 % 2, by omega⟩)
  left_inv p := by
    ext <;> dsimp <;> have := p.2.2 <;> omega
  right_inv m := by
    ext; dsimp; omega

@[simp]
theorem chocolateVertexEquiv_apply (n : ℕ) (p : Fin n × Fin 2) :
    (chocolateVertexEquiv n p : ℕ) = 2 * p.1.1 + p.2.1 := rfl

/-- The $2 \times n$ ladder graph transported to `Fin (2 * n)` via `chocolateVertexEquiv n`. -/
@[expose] def chocolateLinearGraph (n : ℕ) : SimpleGraph (Fin (2 * n)) :=
  (chocolateGraph n).map (chocolateVertexEquiv n).toEmbedding

/-- Canonical graph isomorphism between `chocolateGraph n` and `chocolateLinearGraph n`. -/
def chocolateGraphIsoLinear (n : ℕ) : chocolateGraph n ≃g chocolateLinearGraph n :=
  SimpleGraph.Iso.map (chocolateVertexEquiv n) (chocolateGraph n)

/-- The inner dual of a honeycomb strip of length $n$: the square graph `(pathGraph n).square`
on `Fin n`, where hexagons $i$ and $j$ are adjacent iff $1 \le |i - j| \le 2$. -/
@[expose] def honeycombGraph (n : ℕ) : SimpleGraph (Fin n) :=
  (SimpleGraph.pathGraph n).square

/-- Definitional unfolding of `honeycombGraph`. -/
theorem honeycombGraph_def (n : ℕ) : honeycombGraph n = (SimpleGraph.pathGraph n).square := rfl

/-- Adjacency characterization in the honeycomb inner dual `honeycombGraph n`. -/
@[simp]
theorem honeycombGraph_adj {n : ℕ} (u v : Fin n) :
    (honeycombGraph n).Adj u v ↔
      u ≠ v ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨ u.1 + 2 = v.1 ∨ v.1 + 2 = u.1) := by
  rw [honeycombGraph, square_adj_iff, pathGraph_adj]
  refine ⟨fun ⟨hne, hor⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hor⟩ ↦ ⟨hne, ?_⟩⟩
  · rcases hor with h | ⟨w, hw1, hw2⟩
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [pathGraph_adj] at hw1 hw2
      rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact False.elim (hne (Fin.ext (by omega)))
      · exact False.elim (hne (Fin.ext (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
  · rcases hor with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · refine Or.inr ⟨⟨u.1 + 1, by omega⟩, ?_, ?_⟩ <;> rw [pathGraph_adj] <;> dsimp <;> omega
    · refine Or.inr ⟨⟨v.1 + 1, by omega⟩, ?_, ?_⟩ <;> rw [pathGraph_adj] <;> dsimp <;> omega

/-- Under the linear labeling `1, ..., 2n`, the inner dual of a $2 \times n$ rectangular strip is
a spanning subgraph of the inner dual of a honeycomb strip of length $2n$. -/
theorem chocolateLinearGraph_le_honeycombGraph (n : ℕ) :
    chocolateLinearGraph n ≤ honeycombGraph (2 * n) := by
  intro a b hab
  rcases hab with ⟨_, u, v, huv, ha, hb⟩
  have ha' : chocolateVertexEquiv n u = a := ha
  have hb' : chocolateVertexEquiv n v = b := hb
  subst ha' hb'
  have hne : chocolateVertexEquiv n u ≠ chocolateVertexEquiv n v :=
    fun h ↦ (chocolateGraph n).ne_of_adj huv ((chocolateVertexEquiv n).injective h)
  rw [chocolateGraph_adj] at huv
  rw [honeycombGraph_adj]
  refine ⟨hne, ?_⟩
  simp only [chocolateVertexEquiv_apply]
  rcases huv with ⟨hcol, hrow⟩ | ⟨hcol, hrow⟩
  · have hrow' : u.2.1 = v.2.1 := congrArg Fin.val hrow
    rcases hcol with hcol | hcol
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · have hcol' : u.1.1 = v.1.1 := congrArg Fin.val hcol
    have hu2 := u.2.2; have hv2 := v.2.2
    have hrow' : u.2.1 ≠ v.2.1 := fun h ↦ hrow (Fin.ext h)
    rcases lt_or_gt_of_ne hrow' with hlt | hgt
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))

/-- Every valid division of a $2 \times n$ rectangular strip (under the linear labeling) is also a
valid division of a honeycomb strip of length $2n$. -/
theorem isComposition_honeycombGraph_of_chocolateLinearGraph {n : ℕ}
    {s : Finset (Fin (2 * n))} {P : Finpartition s}
    (hP : (chocolateLinearGraph n).IsComposition P) :
    (honeycombGraph (2 * n)).IsComposition P :=
  hP.mono (chocolateLinearGraph_le_honeycombGraph n)

/-- The linearly labeled ladder graph `chocolateLinearGraph n` has the same number of $k$-block
compositions as `chocolateGraph n`. -/
theorem card_compositionsExact_chocolateLinearGraph (n k : ℕ) :
    #((chocolateLinearGraph n).compositionsExact Finset.univ k) =
      #((chocolateGraph n).compositionsExact Finset.univ k) :=
  (chocolateGraphIsoLinear n).symm.card_compositionsExact_eq k

/-! ### 2. Division Counts for Chocolate Bars -/

/-- The number $r_k(n)$ of divisions of a $2 \times n$ rectangular strip into $k$ connected
pieces (with $r_k(n) = 0$ for $k < 0$). -/
@[expose] noncomputable def rRect (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then #((chocolateGraph n).compositionsExact Finset.univ k.toNat) else 0

theorem rRect_of_neg {n : ℕ} {k : ℤ} (hk : k < 0) : rRect n k = 0 :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_le.mpr hk)

@[simp]
theorem rRect_ofNat (n k : ℕ) :
    rRect n (k : ℤ) = #((chocolateGraph n).compositionsExact Finset.univ k) := by
  simp [rRect]

theorem rRect_eq_zero_of_two_mul_lt {n : ℕ} {k : ℤ} (hk : 2 * (n : ℤ) < k) : rRect n k = 0 := by
  dsimp [rRect]
  split_ifs with h0
  · rw [compositionsExact_eq_empty_of_lt, card_empty]
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    omega
  · rfl

/-- Total number $r(n)$ of divisions of a $2 \times n$ rectangular strip. -/
@[expose] noncomputable def rRectTotal (n : ℕ) : ℕ :=
  #((chocolateGraph n).compositions Finset.univ)

theorem rRectTotal_def (n : ℕ) : rRectTotal n = #((chocolateGraph n).compositions Finset.univ) :=
  rfl

/-- Total division count $r(n)$ decomposes as $\sum_{k=0}^{2n} r_k(n)$. -/
theorem rRectTotal_eq_sum (n : ℕ) :
    rRectTotal n = ∑ k ∈ Finset.range (2 * n + 1), rRect n k := by
  rw [rRectTotal, card_compositions_eq_sum_card_compositionsExact]
  have hcard : #(Finset.univ : Finset (Fin n × Fin 2)) = 2 * n := by
    simp [Nat.mul_comm]
  rw [hcard]
  exact Finset.sum_congr rfl fun k _ ↦ (rRect_ofNat n k).symm

/-- Predicate asserting that $n \ge 1$ and the two squares in the rightmost column of the
$2 \times n$ strip belong to different blocks of `P`. -/
@[expose] def LastColSeparated (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n × Fin 2))) : Prop :=
  ∃ hn : 1 ≤ n, P.part (⟨n - 1, by omega⟩, 0) ≠ P.part (⟨n - 1, by omega⟩, 1)

theorem lastColSeparated_def (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n × Fin 2))) :
    LastColSeparated n P =
      ∃ hn : 1 ≤ n, P.part (⟨n - 1, by omega⟩, 0) ≠ P.part (⟨n - 1, by omega⟩, 1) :=
  rfl

/-- The number $q_k(n)$ of divisions of a $2 \times n$ rectangular strip into $k$ parts whose
rightmost-column squares lie in different parts. -/
@[expose] noncomputable def qRect (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then
    @Finset.card _ (@Finset.filter _ (LastColSeparated n) (Classical.decPred _)
      ((chocolateGraph n).compositionsExact Finset.univ k.toNat))
  else 0

/-- The number of divisions of a $2 \times n$ rectangular strip into $k$ parts whose
rightmost-column squares lie in the same part. -/
@[expose] noncomputable def tRect (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then
    @Finset.card _ (@Finset.filter _ (fun P ↦ ¬LastColSeparated n P) (Classical.decPred _)
      ((chocolateGraph n).compositionsExact Finset.univ k.toNat))
  else 0

theorem qRect_of_neg {n : ℕ} {k : ℤ} (hk : k < 0) : qRect n k = 0 :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_le.mpr hk)

theorem tRect_of_neg {n : ℕ} {k : ℤ} (hk : k < 0) : tRect n k = 0 :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_le.mpr hk)

@[simp]
theorem qRect_ofNat (n k : ℕ) :
    qRect n (k : ℤ) =
      @Finset.card _ (@Finset.filter _ (LastColSeparated n) (Classical.decPred _)
        ((chocolateGraph n).compositionsExact Finset.univ k)) := by
  simp [qRect]

@[simp]
theorem tRect_ofNat (n k : ℕ) :
    tRect n (k : ℤ) =
      @Finset.card _ (@Finset.filter _ (fun P ↦ ¬LastColSeparated n P) (Classical.decPred _)
        ((chocolateGraph n).compositionsExact Finset.univ k)) := by
  simp [tRect]

theorem qRect_zero (k : ℤ) : qRect 0 k = 0 := by
  dsimp [qRect]
  split_ifs with h0
  · simp [LastColSeparated]
  · rfl

/-- Splitting `rRect n k` by whether the rightmost-column squares lie in the same part or in
different parts. -/
theorem rRect_eq_tRect_add_qRect (n : ℕ) (k : ℤ) : rRect n k = tRect n k + qRect n k := by
  dsimp [rRect, tRect, qRect]
  split_ifs with h0
  · rw [Nat.add_comm]
    convert (@Finset.card_filter_add_card_filter_not _
      ((chocolateGraph n).compositionsExact Finset.univ k.toNat)
      (LastColSeparated n) (Classical.decPred _)).symm
  · rfl

/-! ### 3. Division Counts for Honeycomb Strips -/

/-- The number $d_k(n)$ of divisions of a honeycomb strip of length $n$ into $k$ connected
pieces, with $d_k(n) = 0$ for $k < 1$ or $k > n$ and the paper's explicit boundary convention
$d_1(0) = 1$ (and $d_k(0) = 0$ for $k \ne 1$, `main.tex:346–350`). -/
@[expose] noncomputable def dHex (n : ℕ) (k : ℤ) : ℕ :=
  if n = 0 then (if k = 1 then 1 else 0)
  else if 0 ≤ k then #((honeycombGraph n).compositionsExact Finset.univ k.toNat) else 0

theorem dHex_of_neg {n : ℕ} {k : ℤ} (hk : k < 0) : dHex n k = 0 := by
  dsimp [dHex]
  split_ifs <;> omega

@[simp]
theorem dHex_ofNat {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    dHex n (k : ℤ) = #((honeycombGraph n).compositionsExact Finset.univ k) := by
  have hn0 : n ≠ 0 := by omega
  simp [dHex, hn0]

theorem dHex_eq_zero_of_lt_of_pos {n : ℕ} (hn : 1 ≤ n) {k : ℤ} (hk : (n : ℤ) < k) :
    dHex n k = 0 := by
  have hn0 : n ≠ 0 := by omega
  dsimp [dHex]
  rw [ite_eq_right hn0]
  split_ifs with h0
  · rw [compositionsExact_eq_empty_of_lt, card_empty]
    simp only [card_univ, Fintype.card_fin]
    omega
  · rfl

theorem dHex_eq_zero_of_lt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) (h01 : n = 0 → k ≠ 1) :
    dHex n k = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [dHex, h01 rfl]
  · exact dHex_eq_zero_of_lt_of_pos (Nat.pos_of_ne_zero hn0) hk

/-- Total number $d(n)$ of divisions of a honeycomb strip of length $n$. -/
@[expose] noncomputable def dHexTotal (n : ℕ) : ℕ :=
  #((honeycombGraph n).compositions Finset.univ)

theorem dHexTotal_def (n : ℕ) : dHexTotal n = #((honeycombGraph n).compositions Finset.univ) :=
  rfl

/-- Total honeycomb division count $d(n)$ decomposes as $\sum_{k=0}^{n} d_k(n)$ for $n \ge 1$. -/
theorem dHexTotal_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    dHexTotal n = ∑ k ∈ Finset.range (n + 1), dHex n k := by
  rw [dHexTotal, card_compositions_eq_sum_card_compositionsExact]
  have hcard : #(Finset.univ : Finset (Fin n)) = n := by simp
  rw [hcard]
  exact Finset.sum_congr rfl fun k _ ↦ (dHex_ofNat hn k).symm

/-- Predicate asserting that $n \ge 2$ and the last two hexagons $n - 1$ and $n$ belong to
different blocks of `P`. -/
@[expose] def LastTwoHexSeparated (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∃ hn : 2 ≤ n, P.part ⟨n - 2, by omega⟩ ≠ P.part ⟨n - 1, by omega⟩

theorem lastTwoHexSeparated_def (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    LastTwoHexSeparated n P =
      ∃ hn : 2 ≤ n, P.part ⟨n - 2, by omega⟩ ≠ P.part ⟨n - 1, by omega⟩ :=
  rfl

/-- The number $s_k(n)$ of divisions of a honeycomb strip of length $n$ into $k$ parts whose
rightmost two hexagons lie in different parts. -/
@[expose] noncomputable def sHex (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then
    @Finset.card _ (@Finset.filter _ (LastTwoHexSeparated n) (Classical.decPred _)
      ((honeycombGraph n).compositionsExact Finset.univ k.toNat))
  else 0

/-- The number $t_k(n)$ of divisions of a honeycomb strip of length $n$ into $k$ parts whose
rightmost two hexagons lie in the same part. -/
@[expose] noncomputable def tHex (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then
    @Finset.card _ (@Finset.filter _ (fun P ↦ ¬LastTwoHexSeparated n P) (Classical.decPred _)
      ((honeycombGraph n).compositionsExact Finset.univ k.toNat))
  else 0

theorem sHex_of_neg {n : ℕ} {k : ℤ} (hk : k < 0) : sHex n k = 0 :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_le.mpr hk)

theorem tHex_of_neg {n : ℕ} {k : ℤ} (hk : k < 0) : tHex n k = 0 :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_le.mpr hk)

@[simp]
theorem sHex_ofNat (n k : ℕ) :
    sHex n (k : ℤ) =
      @Finset.card _ (@Finset.filter _ (LastTwoHexSeparated n) (Classical.decPred _)
        ((honeycombGraph n).compositionsExact Finset.univ k)) := by
  simp [sHex]

@[simp]
theorem tHex_ofNat (n k : ℕ) :
    tHex n (k : ℤ) =
      @Finset.card _ (@Finset.filter _ (fun P ↦ ¬LastTwoHexSeparated n P) (Classical.decPred _)
        ((honeycombGraph n).compositionsExact Finset.univ k)) := by
  simp [tHex]

theorem sHex_zero (k : ℤ) : sHex 0 k = 0 := by
  dsimp [sHex]
  split_ifs with h0
  · simp [LastTwoHexSeparated]
  · rfl

theorem sHex_one (k : ℤ) : sHex 1 k = 0 := by
  dsimp [sHex]
  split_ifs with h0
  · simp [LastTwoHexSeparated]
  · rfl

theorem sHex_eq_zero_of_lt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : sHex n k = 0 := by
  dsimp [sHex]
  split_ifs with h0
  · rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun P hP ↦ ?_
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hP
    have hmt : (honeycombGraph n).compositionsExact Finset.univ k.toNat = ∅ := by
      rw [compositionsExact_eq_empty_of_lt]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rw [hmt] at hP
    exact Finset.notMem_empty P hP.1
  · rfl

theorem tHex_eq_zero_of_lt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : tHex n k = 0 := by
  dsimp [tHex]
  split_ifs with h0
  · rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun P hP ↦ ?_
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hP
    have hmt : (honeycombGraph n).compositionsExact Finset.univ k.toNat = ∅ := by
      rw [compositionsExact_eq_empty_of_lt]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rw [hmt] at hP
    exact Finset.notMem_empty P hP.1
  · rfl

/-- Disjoint decomposition $d_k(n) = t_k(n) + s_k(n)$ for $n \ge 1$. -/
theorem dHex_eq_tHex_add_sHex {n : ℕ} (hn : 1 ≤ n) (k : ℤ) : dHex n k = tHex n k + sHex n k := by
  have hn0 : n ≠ 0 := by omega
  dsimp [dHex, tHex, sHex]
  rw [ite_eq_right hn0]
  split_ifs with h0
  · rw [Nat.add_comm]
    convert (@Finset.card_filter_add_card_filter_not _
      ((honeycombGraph n).compositionsExact Finset.univ k.toNat)
      (LastTwoHexSeparated n) (Classical.decPred _)).symm
  · rfl

/-- Total number $s(n)$ of honeycomb divisions with the last two hexagons separated. -/
@[expose] noncomputable def sHexTotal (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), sHex n k

/-- Total number $t(n)$ of honeycomb divisions with the last two hexagons together. -/
@[expose] noncomputable def tHexTotal (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), tHex n k

theorem dHexTotal_eq_tHexTotal_add_sHexTotal {n : ℕ} (hn : 1 ≤ n) :
    dHexTotal n = tHexTotal n + sHexTotal n := by
  rw [dHexTotal_eq_sum hn, tHexTotal, sHexTotal, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ dHex_eq_tHex_add_sHex hn k

/-! ### 4. Boundary and Base-Case Values -/

private theorem card_compositionsExact_one_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : (G.induce (Finset.univ : Finset V)).Connected) :
    #(G.compositionsExact Finset.univ 1) = 1 := by
  have hne : (Finset.univ : Finset V).Nonempty := by
    obtain ⟨⟨v, _⟩⟩ := hconn.nonempty
    exact ⟨v, Finset.mem_univ v⟩
  have heq : G.compositionsExact Finset.univ 1 = {⊤} := by
    ext P
    simp only [mem_compositionsExact, Finset.mem_singleton]
    refine ⟨fun ⟨_, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases Finset.card_eq_one.mp hcard with ⟨B, hB⟩
      have hBuniv : B = Finset.univ := by
        have hsup := P.sup_parts
        rw [hB, Finset.sup_singleton] at hsup
        exact hsup
      exact Finpartition.ext (by rw [hB, hBuniv, Finpartition.parts_top hne.ne_empty])
    · subst h
      exact ⟨(isComposition_top_iff hne).mpr hconn,
        by rw [Finpartition.parts_top hne.ne_empty]; simp⟩
  rw [heq, Finset.card_singleton]

private theorem card_compositionsExact_card_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    #(G.compositionsExact Finset.univ (Fintype.card V)) = 1 := by
  have heq : G.compositionsExact Finset.univ (Fintype.card V) = {⊥} := by
    ext P
    simp only [mem_compositionsExact, Finset.mem_singleton]
    refine ⟨fun ⟨_, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
    · refine le_bot_iff.mp fun B hB ↦ ?_
      have hcard1 : #B = 1 := by
        by_contra hne1
        have hpos : 1 ≤ #B := Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
        have hlt : 1 < #B := lt_of_le_of_ne hpos (Ne.symm hne1)
        have hsum : ∑ C ∈ P.parts, #C = Fintype.card V := by
          simpa using P.sum_card_parts
        have hsum_gt : #P.parts < ∑ C ∈ P.parts, #C := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_lt_sum
            (fun C hC ↦ Finset.card_pos.mpr (P.nonempty_of_mem_parts hC))
            ⟨B, hB, hlt⟩
        omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨v, rfl⟩
      exact ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩, le_rfl⟩
    · subst h
      exact ⟨isComposition_bot G Finset.univ, by simp⟩
  rw [heq, Finset.card_singleton]

theorem rRect_zero_zero : rRect 0 0 = 1 := by
  rw [show (0 : ℤ) = (0 : ℕ) from rfl, rRect_ofNat]
  have huniv : (Finset.univ : Finset (Fin 0 × Fin 2)) = ∅ := by ext ⟨i, _⟩; exact Fin.elim0 i
  rw [huniv, compositionsExact_zero_empty, Finset.card_singleton]

theorem rRect_zero_of_ne {k : ℤ} (hk : k ≠ 0) : rRect 0 k = 0 := by
  rcases lt_trichotomy k 0 with hlt | rfl | hgt
  · exact rRect_of_neg hlt
  · exact (hk rfl).elim
  · exact rRect_eq_zero_of_two_mul_lt (by omega)

theorem rRect_of_pos_zero {n : ℕ} (hn : 1 ≤ n) : rRect n 0 = 0 := by
  rw [show (0 : ℤ) = (0 : ℕ) from rfl, rRect_ofNat]
  have hne : (Finset.univ : Finset (Fin n × Fin 2)).Nonempty :=
    ⟨(⟨0, hn⟩, 0), Finset.mem_univ _⟩
  rw [compositionsExact_zero_of_nonempty hne, Finset.card_empty]

private theorem connected_chocolateGraph_univ {n : ℕ} (hn : 1 ≤ n) :
    ((chocolateGraph n).induce (Finset.univ : Finset (Fin n × Fin 2))).Connected := by
  refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨(⟨0, hn⟩, 0), Finset.mem_univ _⟩⟩⟩
  have hrow (i : Fin n) (r₁ r₂ : Fin 2) :
      ((chocolateGraph n).induce (Finset.univ : Finset (Fin n × Fin 2))).Reachable
        ⟨(i, r₁), Finset.mem_univ _⟩ ⟨(i, r₂), Finset.mem_univ _⟩ := by
    by_cases hr : r₁ = r₂
    · subst hr; rfl
    · have hadj : ((chocolateGraph n).induce (Finset.univ : Finset (Fin n × Fin 2))).Adj
          ⟨(i, r₁), Finset.mem_univ _⟩ ⟨(i, r₂), Finset.mem_univ _⟩ :=
        (chocolateGraph_adj (i, r₁) (i, r₂)).mpr (Or.inr ⟨rfl, hr⟩)
      exact hadj.reachable
  have hcol : ∀ (d : ℕ) (i j : Fin n), i.1 ≤ j.1 → j.1 - i.1 = d →
      ((chocolateGraph n).induce (Finset.univ : Finset (Fin n × Fin 2))).Reachable
        ⟨(i, 0), Finset.mem_univ _⟩ ⟨(j, 0), Finset.mem_univ _⟩ := by
    intro d; induction d with
    | zero =>
      intro i j _ _
      obtain rfl : i = j := Fin.ext (by omega)
      rfl
    | succ m ih =>
      intro i j _ _
      let k : Fin n := ⟨i.1 + 1, by omega⟩
      have hadj : ((chocolateGraph n).induce (Finset.univ : Finset (Fin n × Fin 2))).Adj
          ⟨(i, 0), Finset.mem_univ _⟩ ⟨(k, 0), Finset.mem_univ _⟩ :=
        (chocolateGraph_adj (i, 0) (k, 0)).mpr (Or.inl ⟨Or.inl rfl, rfl⟩)
      exact hadj.reachable.trans (ih k j (by dsimp [k]; omega) (by dsimp [k]; omega))
  have ha0 := hrow a.1.1 a.1.2 0
  have hb0 := hrow b.1.1 0 b.1.2
  rcases le_total a.1.1.1 b.1.1.1 with hab | hba
  · exact ha0.trans ((hcol (b.1.1.1 - a.1.1.1) a.1.1 b.1.1 hab rfl).trans hb0)
  · exact ha0.trans ((hcol (a.1.1.1 - b.1.1.1) b.1.1 a.1.1 hba rfl).symm.trans hb0)

theorem rRect_of_pos_one {n : ℕ} (hn : 1 ≤ n) : rRect n 1 = 1 := by
  rw [show (1 : ℤ) = (1 : ℕ) from rfl, rRect_ofNat]
  exact card_compositionsExact_one_of_connected (connected_chocolateGraph_univ hn)

theorem rRect_two_mul_self (n : ℕ) : rRect n (2 * (n : ℤ)) = 1 := by
  rw [show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, rRect_ofNat]
  have hcard : Fintype.card (Fin n × Fin 2) = 2 * n := by simp [Nat.mul_comm]
  rw [← hcard]
  exact card_compositionsExact_card_eq_one (chocolateGraph n)

theorem rRect_one_two : rRect 1 2 = 1 := by
  simpa using rRect_two_mul_self 1

theorem qRect_one_one : qRect 1 1 = 0 := by
  have hle : qRect 1 1 ≤ rRect 1 1 := by
    rw [show (1 : ℤ) = (1 : ℕ) from rfl, qRect_ofNat, rRect_ofNat]
    exact @Finset.card_filter_le _ ((chocolateGraph 1).compositionsExact Finset.univ 1)
      (LastColSeparated 1) (Classical.decPred _)
  have hr1 : rRect 1 1 = 1 := rRect_of_pos_one le_rfl
  by_contra hne
  have hqpos : 1 ≤ qRect 1 1 := Nat.pos_of_ne_zero hne
  have hq1 : qRect 1 1 = 1 := by omega
  have ht1 : tRect 1 1 = 0 := by
    have hsum := rRect_eq_tRect_add_qRect 1 1
    omega
  let Ptop : Finpartition (Finset.univ : Finset (Fin 1 × Fin 2)) := ⊤
  have huniv_ne : (Finset.univ : Finset (Fin 1 × Fin 2)) ≠ ∅ := by decide
  have hmem : Ptop ∈ @Finset.filter _ (fun P ↦ ¬LastColSeparated 1 P) (Classical.decPred _)
      ((chocolateGraph 1).compositionsExact Finset.univ 1) := by
    rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact]
    refine ⟨⟨(isComposition_top_iff ⟨(0, 0), by decide⟩).mpr
      (connected_chocolateGraph_univ le_rfl), by rw [Finpartition.parts_top huniv_ne]; simp⟩, ?_⟩
    rintro ⟨_, hsep⟩
    apply hsep
    have hp0 := Ptop.part_mem.mpr (show ((0 : Fin 1), (0 : Fin 2)) ∈ Finset.univ by decide)
    have hp1 := Ptop.part_mem.mpr (show ((0 : Fin 1), (1 : Fin 2)) ∈ Finset.univ by decide)
    rw [Finpartition.parts_top huniv_ne, Finset.mem_singleton] at hp0 hp1
    exact hp0.trans hp1.symm
  have hpos : 0 < tRect 1 1 := by
    rw [show (1 : ℤ) = (1 : ℕ) from rfl, tRect_ofNat]
    exact Finset.card_pos.mpr ⟨Ptop, hmem⟩
  omega

theorem qRect_one_two : qRect 1 2 = 1 := by
  have hle : qRect 1 2 ≤ rRect 1 2 := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, qRect_ofNat, rRect_ofNat]
    exact @Finset.card_filter_le _ ((chocolateGraph 1).compositionsExact Finset.univ 2)
      (LastColSeparated 1) (Classical.decPred _)
  let Pbot : Finpartition (Finset.univ : Finset (Fin 1 × Fin 2)) := ⊥
  have hmem : Pbot ∈ @Finset.filter _ (LastColSeparated 1) (Classical.decPred _)
      ((chocolateGraph 1).compositionsExact Finset.univ 2) := by
    rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact]
    refine ⟨⟨isComposition_bot _ _, by rw [Finpartition.card_bot]; decide⟩, ⟨le_rfl, ?_⟩⟩
    intro heq
    have heq0 : Pbot.part ((0 : Fin 1), (0 : Fin 2)) = Pbot.part ((0 : Fin 1), (1 : Fin 2)) := heq
    have h0 : ((0 : Fin 1), (0 : Fin 2)) ∈ Pbot.part (0, 0) :=
      Pbot.mem_part_self.mpr (by decide)
    rw [heq0] at h0
    have h1 := Pbot.part_mem.mpr (show ((0 : Fin 1), (1 : Fin 2)) ∈ Finset.univ by decide)
    rw [Finpartition.mem_bot_iff] at h1
    rcases h1 with ⟨v, _, hveq⟩
    rw [← hveq, Finset.mem_singleton] at h0
    have hv0 : v = (0, 0) := h0.symm
    have hself : ((0 : Fin 1), (1 : Fin 2)) ∈ Pbot.part (0, 1) :=
      Pbot.mem_part_self.mpr (by decide)
    rw [← hveq, Finset.mem_singleton] at hself
    rw [hv0] at hself
    exact absurd (congrArg Prod.snd hself) (by decide)
  have hpos : 1 ≤ qRect 1 2 := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, qRect_ofNat]
    exact Finset.card_pos.mpr ⟨Pbot, hmem⟩
  have hr2 := rRect_one_two
  omega

@[simp]
theorem dHex_zero_one : dHex 0 1 = 1 := rfl

theorem dHex_zero_of_ne_one {k : ℤ} (hk : k ≠ 1) : dHex 0 k = 0 := by
  simp [dHex, hk]

theorem dHex_of_pos_zero {n : ℕ} (hn : 1 ≤ n) : dHex n 0 = 0 := by
  rw [show (0 : ℤ) = (0 : ℕ) from rfl, dHex_ofNat hn]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [compositionsExact_zero_of_nonempty hne, Finset.card_empty]

@[simp]
theorem dHex_zero (n : ℕ) : dHex n 0 = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rfl
  · exact dHex_of_pos_zero (Nat.pos_of_ne_zero hn0)

private theorem connected_honeycombGraph_univ {n : ℕ} (hn : 1 ≤ n) :
    ((honeycombGraph n).induce (Finset.univ : Finset (Fin n))).Connected := by
  refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩⟩
  have hstep : ∀ (d : ℕ) (i j : Fin n), i.1 ≤ j.1 → j.1 - i.1 = d →
      ((honeycombGraph n).induce (Finset.univ : Finset (Fin n))).Reachable
        ⟨i, Finset.mem_univ _⟩ ⟨j, Finset.mem_univ _⟩ := by
    intro d; induction d with
    | zero =>
      intro i j _ _
      obtain rfl : i = j := Fin.ext (by omega)
      rfl
    | succ m ih =>
      intro i j _ _
      let k : Fin n := ⟨i.1 + 1, by omega⟩
      have hadj : ((honeycombGraph n).induce (Finset.univ : Finset (Fin n))).Adj
          ⟨i, Finset.mem_univ _⟩ ⟨k, Finset.mem_univ _⟩ :=
        (honeycombGraph_adj i k).mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [k] at this; omega, Or.inl rfl⟩
      exact hadj.reachable.trans (ih k j (by dsimp [k]; omega) (by dsimp [k]; omega))
  rcases le_total a.1.1 b.1.1 with hab | hba
  · exact hstep (b.1.1 - a.1.1) a.1 b.1 hab rfl
  · exact (hstep (a.1.1 - b.1.1) b.1 a.1 hba rfl).symm

theorem dHex_of_pos_one {n : ℕ} (hn : 1 ≤ n) : dHex n 1 = 1 := by
  rw [show (1 : ℤ) = (1 : ℕ) from rfl, dHex_ofNat hn]
  exact card_compositionsExact_one_of_connected (connected_honeycombGraph_univ hn)

/-- For every non-negative integer $n$, $d_1(n) = 1$ (`main.tex:346–350`). -/
@[simp]
theorem dHex_one (n : ℕ) : dHex n 1 = 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rfl
  · exact dHex_of_pos_one (Nat.pos_of_ne_zero hn0)

theorem dHex_self {n : ℕ} (hn : 1 ≤ n) : dHex n (n : ℤ) = 1 := by
  rw [dHex_ofNat hn]
  have h := card_compositionsExact_card_eq_one (honeycombGraph n)
  rwa [Fintype.card_fin] at h

theorem dHexTotal_one : dHexTotal 1 = 1 := by
  rw [dHexTotal_eq_sum le_rfl, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : dHex 1 (0 : ℕ) = 0 := dHex_zero 1
  have h1 : dHex 1 (1 : ℕ) = 1 := dHex_one 1
  omega

theorem dHexTotal_two : dHexTotal 2 = 2 := by
  rw [dHexTotal_eq_sum (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h0 : dHex 2 (0 : ℕ) = 0 := dHex_zero 2
  have h1 : dHex 2 (1 : ℕ) = 1 := dHex_one 2
  have h2 : dHex 2 (2 : ℕ) = 1 := dHex_self (by omega)
  omega

end Papers.arxiv_2304_12121
