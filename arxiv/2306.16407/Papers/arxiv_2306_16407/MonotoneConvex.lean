module

/- Source paper attribution (adapted work):
   Adapted from: Alessandro Neri and Mima Stanojkovski, "A proof of the Etzion-Silberstein
   conjecture for monotone and MDS-constructible Ferrers diagrams", arXiv:2306.16407,
   https://arxiv.org/abs/2306.16407 (J. Combin. Theory Ser. A, 2024;
   https://doi.org/10.1016/j.jcta.2024.105937). Copyright © 2024 Alessandro Neri and Mima
   Stanojkovski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.InformationTheory.Coding.FerrersDiagram
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Monotone, Convex, and MDS-Constructible Ferrers Diagrams

Combinatorial foundations for Ferrers diagram rank-metric codes: upper diagonals and
MDS-constructibility, monotone and convex diagrams, $p$-height and $p$-contraction $D^{(p)}$,
adjoint duality, deletion-count minimization for $p$-monotone diagrams, strict monotonicity and
initial convexity, and zero-column top-right embeddings (`padLeft`).

## Main declarations

* `RankMetric.FerrersDiagram.congr`, `diagCells`, `nuMDS`, `IsMDSConstructible`,
  `nuMDS_eq_sum_lt`, `isMDSConstructible_adjoint_iff`, `isMDSConstructible_upperTriangular`.
* `RankMetric.FerrersDiagram.IsMonotone`, `IsConvex`, `IsMonotone.colHeight_add_le`,
  `IsMonotone.colHeight_sub_ge`, `IsMonotone.diag_succ_mem`, `IsMonotone.diag_add_mem`,
  `isMonotone_iff_isConvex_adjoint`.
* `RankMetric.FerrersDiagram.HasBlockScale`, `IsPHeightCandidate`, `pHeight`, `pContraction`,
  `IsPMonotone`, `IsPConvex`, `pHeight_adjoint`, `pContraction_adjoint`,
  `isPMonotone_iff_isPConvex_adjoint`, `IsPMonotone.block_colHeight_add_le`,
  `IsPMonotone.block_colHeight_sub_ge`, `IsPMonotone.nuAt_ge_nuAt_pred`,
  `IsPMonotone.nuMin_eq_nuAt_pred`, `IsPMonotone.nuMin_eq_sum_colHeight`.
* `RankMetric.FerrersDiagram.IsStrictlyMonotone`, `IsInitiallyConvex`, `IsStrictlyPMonotone`,
  `IsInitiallyPConvex`, `IsStrictlyMonotone.pHeight_eq_zero_of_nonempty`,
  `IsStrictlyMonotone.isStrictlyPMonotone`, `isStrictlyMonotone_iff_isInitiallyConvex_adjoint`,
  `isStrictlyPMonotone_iff_isInitiallyPConvex_adjoint`, `padLeft`,
  `IsStrictlyPMonotone.padLeft_pow_pHeight`, `IsStrictlyPMonotone.padLeft_mul_pow_pHeight`.
* `RankMetric.FerrersDiagram.not_antitone_nuAt_full_three`, `not_antitone_nuAt_monotone`,
  `not_antitone_nuAt_two_monotone`, `padLeft_empty_pHeight_ne`.

## Source correspondence

* `main.tex`:
  `\label{def:MDS-constructible}`, `\label{lem:s-monotone_embed}`.

## Formalization Notes

* In `\label{rem:deletion-monotone}`, $\nu_{\min}(D, d) = \nu_{d-1}(D, d) = \sum_{i < n-d+1} c_i$
  holds for every $p$-monotone Ferrers diagram and $1 \le d \le n$
  (`IsPMonotone.nuMin_eq_nuAt_pred`, `IsPMonotone.nuMin_eq_sum_colHeight`), whereas the
  intermediate claim $\nu_0(D, d) \ge \nu_1(D, d) \ge \cdots \ge \nu_{d-1}(D, d)$ fails in
  general: on `full 3` at $d = 3$ ($\nu_0 = 3 < 4 = \nu_1$, `not_antitone_nuAt_full_three`), on
  $(1, 5, 5, 5, 5)$ at $d = 4$ ($\nu_0 = 8 < 9 = \nu_1$, `not_antitone_nuAt_monotone`), and on
  $(0, 0, 2, 2)$ at $d = 3$ ($\nu_0 = 0 < 1 = \nu_1$, `not_antitone_nuAt_two_monotone`).
* In `\label{lem:s-monotone_embed}`, preserving the $p$-height $h$ after prepending $p^h$ empty
  columns requires $D$ to be nonempty (`IsStrictlyPMonotone.padLeft_pow_pHeight`): `empty 1` is
  strictly $2$-monotone of $2$-height $0$, yet prepending $2^0 = 1$ zero column produces `empty 2`
  of $2$-height $1 \neq 0$ (`padLeft_empty_pHeight_ne`). Strict $p$-monotonicity itself is
  preserved without nonemptiness (`IsStrictlyPMonotone.padLeft_pow_pHeight_isStrictlyPMonotone`).
-/

@[expose] public section

namespace RankMetric
namespace FerrersDiagram

/-! ### 0. Order-Equality Transport -/

/-- Transport a Ferrers diagram along an equality of orders `h : m = n`. -/
def congr {m n : ℕ} (h : m = n) (D : FerrersDiagram m) : FerrersDiagram n := h ▸ D
/-- Unfolding characterization of `FerrersDiagram.congr`. -/
lemma congr_def {m n : ℕ} (h : m = n) (D : FerrersDiagram m) : D.congr h = h ▸ D := rfl
@[simp] lemma congr_rfl {n : ℕ} (D : FerrersDiagram n) : D.congr rfl = D := rfl
@[simp] lemma congr_trans {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (D : FerrersDiagram k) :
    (D.congr h₁).congr h₂ = D.congr (h₁.trans h₂) := by subst h₁; subst h₂; rfl
@[simp, grind =] lemma colHeight_congr {m n : ℕ} (h : m = n) (D : FerrersDiagram m) (j : Fin n) :
    (D.congr h).colHeight j = D.colHeight (j.cast h.symm) := by subst h; rfl
@[simp, grind =] lemma mem_congr {m n : ℕ} (h : m = n) (D : FerrersDiagram m) (i j : Fin n) :
    (i, j) ∈ (D.congr h).cells ↔ (i.cast h.symm, j.cast h.symm) ∈ D.cells := by subst h; rfl
@[simp] lemma adjoint_congr {m n : ℕ} (h : m = n) (D : FerrersDiagram m) :
    (D.congr h).adjoint = D.adjoint.congr h := by subst h; rfl
@[simp] lemma nuMin_congr {m n : ℕ} (h : m = n) (D : FerrersDiagram m) (d : ℕ) :
    (D.congr h).nuMin d = D.nuMin d := by subst h; rfl

/-! ### 1. Upper Diagonals and MDS-Constructibility -/

/-- The `i`-th upper diagonal `{(r, c) | c = r + i}` of an `n × n` grid (0-indexed, corresponding
to `\Delta_{i+1}^n`). -/
def diagCells (n : ℕ) (i : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2.val = p.1.val + i.val)
/-- Unfolding characterization of `FerrersDiagram.diagCells`. -/
lemma diagCells_def (n : ℕ) (i : Fin n) :
    diagCells n i = Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2.val = p.1.val + i.val) := rfl
@[simp, grind =] lemma mem_diagCells {n : ℕ} (i r c : Fin n) :
    (r, c) ∈ diagCells n i ↔ c.val = r.val + i.val := by simp [diagCells_def]

/-- The `i`-th upper diagonal of an `n × n` grid contains `n - i` cells. -/
theorem card_diagCells {n : ℕ} (i : Fin n) : (diagCells n i).card = n - i.val := by
  refine (Finset.card_bij (fun p _ ↦ p.1.val)
    (fun p hp ↦ Finset.mem_range.mpr (by have := (mem_diagCells i p.1 p.2).mp hp; omega))
    (fun p hp q hq hpq ↦ Prod.ext (Fin.ext hpq) (Fin.ext (by
      have := (mem_diagCells i p.1 p.2).mp hp; have := (mem_diagCells i q.1 q.2).mp hq; omega)))
    (fun r hr ↦ ⟨(⟨r, by have := Finset.mem_range.mp hr; omega⟩,
      ⟨r + i.val, by have := Finset.mem_range.mp hr; omega⟩), (mem_diagCells i _ _).mpr rfl, rfl⟩)
    ).trans (Finset.card_range (n - i.val))
/-- Distinct upper diagonals of an `n × n` grid are pairwise disjoint. -/
theorem disjoint_diagCells {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Disjoint (diagCells n i) (diagCells n j) :=
  Finset.disjoint_left.mpr fun p hpi hpj ↦ hij (Fin.ext (by
    have := (mem_diagCells i p.1 p.2).mp hpi; have := (mem_diagCells j p.1 p.2).mp hpj; omega))
/-- Antidiagonal reflection preserves each upper diagonal. -/
lemma mem_diagCells_rev_iff {n : ℕ} (i r c : Fin n) :
    (c.rev, r.rev) ∈ diagCells n i ↔ (r, c) ∈ diagCells n i := by
  simp only [mem_diagCells, Fin.val_rev]; omega
/-- Taking the adjoint preserves the number of cells on every upper diagonal. -/
theorem card_inter_diagCells_adjoint {n : ℕ} (D : FerrersDiagram n) (i : Fin n) :
    (D.adjoint.cells ∩ diagCells n i).card = (D.cells ∩ diagCells n i).card :=
  Finset.card_bij (fun p _ ↦ (p.2.rev, p.1.rev))
    (fun p hp ↦ by
      rcases Finset.mem_inter.mp hp with ⟨hmem, hdiag⟩
      exact Finset.mem_inter.mpr
        ⟨(mem_adjoint D p.1 p.2).mp hmem, (mem_diagCells_rev_iff i p.1 p.2).mpr hdiag⟩)
    (fun _ _ _ _ hpq ↦ by
      simp only [Prod.mk.injEq, Fin.rev_inj] at hpq; exact Prod.ext hpq.2 hpq.1)
    (fun q hq ↦ by
      rcases Finset.mem_inter.mp hq with ⟨hmem, hdiag⟩
      exact ⟨(q.2.rev, q.1.rev), Finset.mem_inter.mpr ⟨by simpa [mem_adjoint] using hmem,
        (mem_diagCells_rev_iff i q.2.rev q.1.rev).mp (by simpa using hdiag)⟩, by simp⟩)
/-- The disjoint union of all upper diagonals `diagCells n i` is `(upperTriangular n).cells`. -/
theorem biUnion_diagCells_eq_upperTriangular (n : ℕ) :
    Finset.univ.biUnion (diagCells n) = (upperTriangular n).cells := by
  ext ⟨r, c⟩; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_diagCells,
    mem_upperTriangular, Fin.le_def]
  exact ⟨fun ⟨_, hi⟩ ↦ by omega, fun hle ↦ ⟨⟨c.val - r.val, by omega⟩, by dsimp; omega⟩⟩

/-- The diagonal MDS bound sum `∑_{i < n} max(0, |D ∩ Δ_{i+1}^n| - d + 1)`. -/
def nuMDS {n : ℕ} (D : FerrersDiagram n) (d : ℕ) : ℕ :=
  ∑ i : Fin n, ((D.cells ∩ diagCells n i).card + 1 - d)
/-- Unfolding characterization of `FerrersDiagram.nuMDS`. -/
lemma nuMDS_def {n : ℕ} (D : FerrersDiagram n) (d : ℕ) :
    D.nuMDS d = ∑ i : Fin n, ((D.cells ∩ diagCells n i).card + 1 - d) := rfl
/-- A pair `(D, d)` is *MDS-constructible* if `D.nuMin d = D.nuMDS d`. -/
def IsMDSConstructible {n : ℕ} (D : FerrersDiagram n) (d : ℕ) : Prop := D.nuMin d = D.nuMDS d
@[simp, grind =] lemma isMDSConstructible_iff {n : ℕ} {D : FerrersDiagram n} {d : ℕ} :
    D.IsMDSConstructible d ↔ D.nuMin d = D.nuMDS d := Iff.rfl
/-- Truncated-sum form of `nuMDS` (`eq:MDS-smallsum`). -/
theorem nuMDS_eq_sum_lt {n : ℕ} (D : FerrersDiagram n) (d : ℕ) :
    D.nuMDS d = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - d + 1),
      ((D.cells ∩ diagCells n i).card + 1 - d) := by
  rw [nuMDS_def]; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  have hge : n - d + 1 ≤ i.val := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hi
  have hcard : (D.cells ∩ diagCells n i).card ≤ n - i.val :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_diagCells i)
  omega
@[simp] theorem nuMDS_adjoint {n : ℕ} (D : FerrersDiagram n) (d : ℕ) :
    D.adjoint.nuMDS d = D.nuMDS d :=
  Finset.sum_congr rfl fun i _ ↦ by rw [card_inter_diagCells_adjoint]
/-- Adjoint invariance of MDS-constructibility. -/
theorem isMDSConstructible_adjoint_iff {n : ℕ} (D : FerrersDiagram n) (d : ℕ) :
    D.adjoint.IsMDSConstructible d ↔ D.IsMDSConstructible d := by
  simp only [isMDSConstructible_iff, nuMin_adjoint, nuMDS_adjoint]
/-- Every upper-triangular Ferrers diagram is MDS-constructible for `1 ≤ d ≤ n`
(`rem:triangular_MDS`). -/
theorem isMDSConstructible_upperTriangular {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (upperTriangular n).IsMDSConstructible d := by
  rw [isMDSConstructible_iff, nuMin_upperTriangular hd hdn, nuMDS_eq_sum_lt]
  have hinter : ∀ i : Fin n, ((upperTriangular n).cells ∩ diagCells n i).card = n - i.val :=
    fun i ↦ by
      rw [Finset.inter_eq_right.mpr fun (p : Fin n × Fin n) hrc ↦ (mem_upperTriangular p.1 p.2).mpr
        (Fin.le_def.mpr (by have := (mem_diagCells i p.1 p.2).mp hrc; omega)), card_diagCells]
  set M := n - d + 1
  have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < M),
      (((upperTriangular n).cells ∩ diagCells n i).card + 1 - d) =
      ∑ r ∈ Finset.range M, (r + 1) := Finset.sum_bij (fun i _ ↦ M - 1 - i.val)
    (fun _ hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
    (fun _ ha _ hb hab ↦ Fin.ext (by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
    (fun r hr ↦ ⟨⟨M - 1 - r, by have := Finset.mem_range.mp hr; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hr; dsimp; omega⟩,
      by have := Finset.mem_range.mp hr; dsimp; omega⟩)
    (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; rw [hinter i]; omega)
  have hsum2 : ∑ r ∈ Finset.range M, (r + 1) = ∑ r ∈ Finset.range (M + 1), r := by
    symm; rw [Finset.sum_range_succ', add_zero]
  rw [hsum1, hsum2, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

/-! ### 2. Monotone and Convex Ferrers Diagrams -/

/-- A Ferrers diagram `D` of order `n` is *monotone* if every intermediate column height
`0 < D.colHeight i < n` strictly increases at column `i + 1`. -/
def IsMonotone {n : ℕ} (D : FerrersDiagram n) : Prop :=
  ∀ (i : Fin n) (hi : i.val + 1 < n),
    0 < D.colHeight i → D.colHeight i < n → D.colHeight i < D.colHeight ⟨i.val + 1, hi⟩
@[simp, grind =] lemma isMonotone_iff {n : ℕ} {D : FerrersDiagram n} :
    D.IsMonotone ↔ ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < D.colHeight i → D.colHeight i < n → D.colHeight i < D.colHeight ⟨i.val + 1, hi⟩ :=
  Iff.rfl
/-- A Ferrers diagram `D` is *convex* if adjacent column heights increase by at most `1`. -/
def IsConvex {n : ℕ} (D : FerrersDiagram n) : Prop :=
  ∀ (i : Fin n) (hi : i.val + 1 < n), D.colHeight ⟨i.val + 1, hi⟩ ≤ D.colHeight i + 1
@[simp, grind =] lemma isConvex_iff {n : ℕ} {D : FerrersDiagram n} :
    D.IsConvex ↔
      ∀ (i : Fin n) (hi : i.val + 1 < n), D.colHeight ⟨i.val + 1, hi⟩ ≤ D.colHeight i + 1 :=
  Iff.rfl
lemma isMonotone_congr {m n : ℕ} (h : m = n) (D : FerrersDiagram m) :
    (D.congr h).IsMonotone ↔ D.IsMonotone := by subst h; rfl
lemma isConvex_congr {m n : ℕ} (h : m = n) (D : FerrersDiagram m) :
    (D.congr h).IsConvex ↔ D.IsConvex := by subst h; rfl
/-- The empty Ferrers diagram of any order is monotone. -/
theorem isMonotone_empty (n : ℕ) : (empty n).IsMonotone := fun _ _ hpos _ ↦ by simp at hpos
/-- The full Ferrers diagram of any order is monotone. -/
theorem isMonotone_full (n : ℕ) : (full n).IsMonotone := fun _ _ _ hlt ↦ by simp at hlt
/-- The empty Ferrers diagram of any order is convex. -/
theorem isConvex_empty (n : ℕ) : (empty n).IsConvex := fun _ _ ↦ by simp
/-- The full Ferrers diagram of any order is convex. -/
theorem isConvex_full (n : ℕ) : (full n).IsConvex := fun _ _ ↦ by simp

/-- Step-growth inequality for monotone Ferrers diagrams (`rem:monotonicity`). -/
theorem IsMonotone.colHeight_add_le {n : ℕ} {D : FerrersDiagram n} (hD : D.IsMonotone)
    {i j : Fin n} (hij : i ≤ j) (hpos : 0 < D.colHeight i)
    (hlt : ∀ k : Fin n, i ≤ k → k < j → D.colHeight k < n) :
    D.colHeight i + (j.val - i.val) ≤ D.colHeight j := by
  have hgoal : ∀ t : ℕ, ∀ (j : Fin n), j.val = i.val + t →
      (∀ k : Fin n, i ≤ k → k < j → D.colHeight k < n) → D.colHeight i + t ≤ D.colHeight j := by
    intro t; induction t with
    | zero => intro j hj _; obtain rfl : j = i := Fin.ext (by omega); simp
    | succ t ih =>
      intro j hj hlt'; let j' : Fin n := ⟨i.val + t, by omega⟩
      have hj'_lt : j' < j := Fin.lt_def.mpr (by dsimp [j']; omega)
      have hi_le : i ≤ j' := Fin.le_def.mpr (by dsimp [j']; omega)
      have hih := ih j' rfl (fun k h1 h2 ↦ hlt' k h1 (lt_trans h2 hj'_lt))
      have hstep := hD j' (by dsimp [j']; omega)
        (lt_of_lt_of_le hpos (D.colHeight_mono hi_le)) (hlt' j' hi_le hj'_lt)
      rw [show (⟨j'.val + 1, by dsimp [j']; omega⟩ : Fin n) = j from Fin.ext (by dsimp [j']; omega)]
        at hstep; omega
  exact hgoal (j.val - i.val) j (by omega) hlt
/-- Subtraction form of `IsMonotone.colHeight_add_le` (`rem:monotonicity`). -/
theorem IsMonotone.colHeight_sub_ge {n : ℕ} {D : FerrersDiagram n} (hD : D.IsMonotone)
    {i j : Fin n} (hij : i < j) (hpos : 0 < D.colHeight i)
    (hlt : ∀ k : Fin n, i ≤ k → k < j → D.colHeight k < n) :
    j.val - i.val ≤ D.colHeight j - D.colHeight i := by
  have := hD.colHeight_add_le (le_of_lt hij) hpos hlt; omega
/-- Diagonal propagation for monotone Ferrers diagrams (`rem:monotone_diagonal`). -/
theorem IsMonotone.diag_succ_mem {n : ℕ} {D : FerrersDiagram n} (hD : D.IsMonotone)
    {i j : Fin n} (hmem : (i, j) ∈ D.cells) (hi : i.val + 1 < n) (hj : j.val + 1 < n) :
    (⟨i.val + 1, hi⟩, ⟨j.val + 1, hj⟩) ∈ D.cells := by
  rw [D.mem_cells_iff_lt_colHeight] at hmem ⊢; dsimp only
  by_cases hfull : D.colHeight j < n
  · have := hD j hj (Nat.zero_lt_of_lt hmem) hfull; omega
  · have heq : D.colHeight j = n := le_antisymm (D.colHeight_le j) (Nat.le_of_not_lt hfull)
    have := D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega) : j ≤ ⟨j.val + 1, hj⟩); omega
/-- Iterated diagonal propagation for monotone Ferrers diagrams (`rem:monotone_diagonal`). -/
theorem IsMonotone.diag_add_mem {n : ℕ} {D : FerrersDiagram n} (hD : D.IsMonotone)
    {i j : Fin n} (hmem : (i, j) ∈ D.cells) {t : ℕ} (hi : i.val + t < n) (hj : j.val + t < n) :
    (⟨i.val + t, hi⟩, ⟨j.val + t, hj⟩) ∈ D.cells := by
  induction t with
  | zero => exact hmem
  | succ t ih => exact hD.diag_succ_mem (ih (by omega) (by omega)) hi hj
private lemma colHeight_adjoint_succ {n : ℕ} (D : FerrersDiagram n) (j : Fin n)
    (hj : j.val + 1 < n) : D.adjoint.colHeight ⟨j.val + 1, hj⟩ =
      D.adjoint.colHeight j +
        (Finset.univ.filter (fun k : Fin n ↦ D.colHeight k = n - 1 - j.val)).card := by
  rw [colHeight_adjoint, colHeight_adjoint,
    show Finset.univ.filter (fun k : Fin n ↦ (⟨j.val + 1, hj⟩ : Fin n).rev.val < D.colHeight k) =
      Finset.univ.filter (fun k : Fin n ↦ j.rev.val < D.colHeight k) ∪
        Finset.univ.filter (fun k : Fin n ↦ D.colHeight k = n - 1 - j.val) from by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.val_rev]
      omega, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at h1 h2; omega)]
private lemma card_filter_colHeight_eq_le_one_iff {n : ℕ} (D : FerrersDiagram n) {v : ℕ} :
    (Finset.univ.filter (fun k : Fin n ↦ D.colHeight k = v)).card ≤ 1 ↔
      ∀ (i : Fin n) (hi : i.val + 1 < n), D.colHeight i = v → D.colHeight ⟨i.val + 1, hi⟩ ≠ v := by
  refine ⟨fun hcard i hi hiv hnext ↦ ?_, fun hno ↦ Finset.card_le_one.mpr fun a ha b hb ↦ ?_⟩
  · have hsub : ({i, ⟨i.val + 1, hi⟩} : Finset (Fin n)) ⊆
        Finset.univ.filter (fun k : Fin n ↦ D.colHeight k = v) := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hiv, hnext]
    have hne : i ≠ ⟨i.val + 1, hi⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have := (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub); omega
  · have hlt_imp : ∀ x y : Fin n, x < y → D.colHeight x = v → D.colHeight y = v → False :=
      fun x y hxy hxv hyv ↦ by
        have hx1 : x.val + 1 < n := by omega
        have h1 : D.colHeight x ≤ D.colHeight ⟨x.val + 1, hx1⟩ :=
          D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega))
        have h2 : D.colHeight ⟨x.val + 1, hx1⟩ ≤ D.colHeight y :=
          D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega))
        exact hno x hx1 hxv (le_antisymm (h2.trans_eq hyv) (hxv.symm.le.trans h1))
    by_contra hab; rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hlt_imp a b hlt (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    · exact hlt_imp b a hgt (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
/-- Adjoint duality: `D` is monotone if and only if `D.adjoint` is convex. -/
theorem isMonotone_iff_isConvex_adjoint {n : ℕ} (D : FerrersDiagram n) :
    D.IsMonotone ↔ D.adjoint.IsConvex := by
  refine ⟨fun hD j hj ↦ ?_, fun hC i hi hpos hlt ↦ ?_⟩
  · rw [colHeight_adjoint_succ D j hj]
    have hcard : (Finset.univ.filter (fun k : Fin n ↦ D.colHeight k = n - 1 - j.val)).card ≤ 1 :=
      (card_filter_colHeight_eq_le_one_iff D).mpr fun i hi hiv ↦ by
        have := hD i hi (by omega) (by omega); omega
    omega
  · let j : Fin n := ⟨n - 1 - D.colHeight i, by omega⟩
    have hj : j.val + 1 < n := by dsimp [j]; omega
    have hstep := hC j hj; rw [colHeight_adjoint_succ D j hj] at hstep
    have hcard : (Finset.univ.filter (fun k : Fin n ↦ D.colHeight k = D.colHeight i)).card ≤ 1 := by
      rw [show n - 1 - j.val = D.colHeight i by dsimp [j]; omega] at hstep; omega
    have hne := (card_filter_colHeight_eq_le_one_iff D).mp hcard i hi rfl
    have := D.colHeight_mono (Fin.le_def.mpr (by omega : i.val ≤ i.val + 1) : i ≤ ⟨i.val + 1, hi⟩)
    omega
/-- Dual form of `isMonotone_iff_isConvex_adjoint`: `D` is convex iff `D.adjoint` is monotone. -/
theorem isConvex_iff_isMonotone_adjoint {n : ℕ} (D : FerrersDiagram n) :
    D.IsConvex ↔ D.adjoint.IsMonotone := by rw [isMonotone_iff_isConvex_adjoint, adjoint_adjoint]

/-! ### 3. `p`-Height, `p`-Contraction, `p`-Monotone and `p`-Convex Diagrams -/

/-- A Ferrers diagram `D` of order `n` has *block scale* `s` if `1 ≤ s`, `s ∣ n`, `s` divides
every column height of `D`, and `D.colHeight` is constant on every `s`-block `{i | i / s = q}`. -/
def HasBlockScale {n : ℕ} (D : FerrersDiagram n) (s : ℕ) : Prop :=
  1 ≤ s ∧ s ∣ n ∧ (∀ i : Fin n, s ∣ D.colHeight i) ∧
    (∀ i j : Fin n, i.val / s = j.val / s → D.colHeight i = D.colHeight j)
@[simp, grind =] lemma hasBlockScale_iff {n : ℕ} {D : FerrersDiagram n} {s : ℕ} :
    D.HasBlockScale s ↔
      1 ≤ s ∧ s ∣ n ∧ (∀ i : Fin n, s ∣ D.colHeight i) ∧
        (∀ i j : Fin n, i.val / s = j.val / s → D.colHeight i = D.colHeight j) := Iff.rfl
/-- Decidability of `FerrersDiagram.HasBlockScale`. -/
instance instDecidableHasBlockScale {n : ℕ} (D : FerrersDiagram n) (s : ℕ) :
    Decidable (D.HasBlockScale s) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
/-- Every Ferrers diagram has trivial block scale `1`. -/
theorem hasBlockScale_one {n : ℕ} (D : FerrersDiagram n) : D.HasBlockScale 1 :=
  ⟨le_rfl, one_dvd n, fun _ ↦ one_dvd _, fun _ _ hij ↦ by
    have : _ = _ := hij; simp only [Nat.div_one] at this; rw [Fin.ext this]⟩
lemma hasBlockScale_congr {m n : ℕ} (h : m = n) (D : FerrersDiagram m) (s : ℕ) :
    (D.congr h).HasBlockScale s ↔ D.HasBlockScale s := by subst h; rfl
/-- `D.IsPHeightCandidate p h` holds when `p ^ h` is a block scale of `D`. -/
def IsPHeightCandidate {n : ℕ} (D : FerrersDiagram n) (p h : ℕ) : Prop := D.HasBlockScale (p ^ h)
@[simp, grind =] lemma isPHeightCandidate_iff {n : ℕ} {D : FerrersDiagram n} {p h : ℕ} :
    D.IsPHeightCandidate p h ↔ D.HasBlockScale (p ^ h) := Iff.rfl

private lemma div_lt_of_dvd {n s : ℕ} (hs : 1 ≤ s) (hdvd : s ∣ n) (u : Fin n) :
    u.val / s < n / s :=
  (Nat.div_lt_iff_lt_mul hs).mpr (by rw [mul_comm, Nat.mul_div_cancel' hdvd]; exact u.isLt)
private lemma mul_lt_of_div {n s : ℕ} (hs : 1 ≤ s) (hdvd : s ∣ n) {q : ℕ} (hq : q < n / s) :
    s * q < n :=
  (Nat.mul_lt_mul_of_pos_left hq hs).trans_eq (Nat.mul_div_cancel' hdvd)

private lemma rev_div_eq {n s : ℕ} (hs : 1 ≤ s) (hdvd : s ∣ n) (u : Fin n) :
    u.rev.val / s = n / s - 1 - u.val / s := by
  have hM := Nat.mul_div_cancel' hdvd; have hq := div_lt_of_dvd hs hdvd u
  have hmod := Nat.mod_lt u.val hs; have hdivmod := (Nat.div_add_mod u.val s).symm
  have hM1 : 1 ≤ n / s := lt_of_le_of_lt (Nat.zero_le _) hq
  have heq : u.rev.val = s * (n / s - 1 - u.val / s) + (s - 1 - u.val % s) := by
    rw [Fin.val_rev]; zify [show u.val + 1 ≤ n from u.isLt, hM1,
      show u.val / s ≤ n / s - 1 by omega, hs, show u.val % s ≤ s - 1 by omega]
    linarith [show (s : ℤ) * (n / s : ℤ) = (n : ℤ) by exact_mod_cast hM,
      show (u.val : ℤ) = (s : ℤ) * (u.val / s : ℤ) + (u.val % s : ℤ) by exact_mod_cast hdivmod]
  rw [heq, Nat.mul_add_div hs, Nat.div_eq_of_lt (a := s - 1 - u.val % s) (by omega), add_zero]
private lemma rev_div_eq_iff {n s : ℕ} (hs : 1 ≤ s) (hdvd : s ∣ n) (r t : Fin n) :
    r.rev.val / s = t.rev.val / s ↔ r.val / s = t.val / s := by
  rw [rev_div_eq hs hdvd r, rev_div_eq hs hdvd t]
  have := div_lt_of_dvd hs hdvd r; have := div_lt_of_dvd hs hdvd t; omega
/-- Equivalence between `IsPHeightCandidate D p h` and the three reverse-indexed block-constancy
conditions of `def:p-height`. -/
theorem isPHeightCandidate_iff_paper {n : ℕ} (D : FerrersDiagram n) {p h : ℕ} (hp : 1 ≤ p) :
    D.IsPHeightCandidate p h ↔
      p ^ h ∣ n ∧ (∀ i : Fin n, p ^ h ∣ D.colHeight i) ∧
        ∀ r s : Fin n, (∃ Q : ℕ, Q * p ^ h ≤ r.val ∧ r.val < (Q + 1) * p ^ h ∧
            Q * p ^ h ≤ s.val ∧ s.val < (Q + 1) * p ^ h) →
          D.colHeight r.rev = D.colHeight s.rev := by
  have hs : 1 ≤ p ^ h := Nat.one_le_pow h p hp
  have hblock : ∀ r s : Fin n, (∃ Q : ℕ, Q * p ^ h ≤ r.val ∧ r.val < (Q + 1) * p ^ h ∧
      Q * p ^ h ≤ s.val ∧ s.val < (Q + 1) * p ^ h) ↔ r.val / p ^ h = s.val / p ^ h := fun r s ↦
    ⟨fun ⟨Q, hr1, hr2, hs1, hs2⟩ ↦ (le_antisymm
        (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hs).mpr hr2))
        ((Nat.le_div_iff_mul_le hs).mpr hr1)).trans
      (le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hs).mpr hs2))
        ((Nat.le_div_iff_mul_le hs).mpr hs1)).symm,
     fun heq ↦ ⟨r.val / p ^ h, Nat.div_mul_le_self _ _,
       (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _),
       heq ▸ Nat.div_mul_le_self _ _, heq ▸ (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)⟩⟩
  simp only [isPHeightCandidate_iff, hasBlockScale_iff, hs, true_and, hblock]
  exact ⟨fun ⟨hdvd, hc, hconst⟩ ↦ ⟨hdvd, hc, fun r s hrs ↦
      hconst r.rev s.rev ((rev_div_eq_iff hs hdvd r s).mpr hrs)⟩,
    fun ⟨hdvd, hc, hconst⟩ ↦ ⟨hdvd, hc, fun i j hij ↦ by
      simpa using hconst i.rev j.rev ((rev_div_eq_iff hs hdvd i j).mpr hij)⟩⟩
private def scaleContract {n s : ℕ} (D : FerrersDiagram n) (hS : D.HasBlockScale s) :
    FerrersDiagram (n / s) :=
  ofColHeight (fun i : Fin (n / s) ↦ D.colHeight ⟨s * i.val, mul_lt_of_div hS.1 hS.2.1 i.isLt⟩ / s)
    (fun _ _ hij ↦ Nat.div_le_div_right (D.colHeight_mono (Fin.le_def.mpr
      (Nat.mul_le_mul_left s hij))))
private lemma colHeight_scaleContract_eq {n s : ℕ} (D : FerrersDiagram n) (hS : D.HasBlockScale s)
    {i : Fin (n / s)} {j : Fin n} (hj : j.val / s = i.val) :
    (scaleContract D hS).colHeight i = D.colHeight j / s := by
  have hcol : (scaleContract D hS).colHeight i =
      D.colHeight ⟨s * i.val, mul_lt_of_div hS.1 hS.2.1 i.isLt⟩ / s :=
    colHeight_ofColHeight _ _ (fun _ ↦ Nat.div_le_div_right (D.colHeight_le _)) i
  rw [hcol]; congr 1; exact hS.2.2.2 _ j (by dsimp; rw [Nat.mul_div_cancel_left i.val hS.1, hj])
private lemma mem_scaleContract_iff {n s : ℕ} (D : FerrersDiagram n) (hS : D.HasBlockScale s)
    (i j : Fin n) :
    (i, j) ∈ D.cells ↔ (⟨i.val / s, div_lt_of_dvd hS.1 hS.2.1 i⟩,
      ⟨j.val / s, div_lt_of_dvd hS.1 hS.2.1 j⟩) ∈ (scaleContract D hS).cells := by
  rw [D.mem_cells_iff_lt_colHeight, (scaleContract D hS).mem_cells_iff_lt_colHeight,
    colHeight_scaleContract_eq D hS rfl]; dsimp only
  obtain ⟨c, hc⟩ := hS.2.2.1 j
  rw [hc, Nat.mul_div_cancel_left c hS.1, mul_comm, Nat.div_lt_iff_lt_mul hS.1]
private lemma colHeight_adjoint_of_hasBlockScale {n s : ℕ} (D : FerrersDiagram n)
    (hS : D.HasBlockScale s) (j : Fin n) :
    D.adjoint.colHeight j =
      s * (scaleContract D hS).adjoint.colHeight ⟨j.val / s, div_lt_of_dvd hS.1 hS.2.1 j⟩ := by
  set E := scaleContract D hS
  have hrev : ∀ u : Fin n, (⟨u.rev.val / s, div_lt_of_dvd hS.1 hS.2.1 u.rev⟩ : Fin (n / s)) =
      (⟨u.val / s, div_lt_of_dvd hS.1 hS.2.1 u⟩ : Fin (n / s)).rev := fun u ↦
    Fin.ext (by dsimp only; rw [rev_div_eq hS.1 hS.2.1 u, Fin.val_rev]; dsimp only; omega)
  have hmem : ∀ i : Fin n, (i, j) ∈ D.adjoint.cells ↔
      i.val < s * E.adjoint.colHeight ⟨j.val / s, div_lt_of_dvd hS.1 hS.2.1 j⟩ := fun i ↦ by
    rw [mem_adjoint, mem_scaleContract_iff D hS, hrev i, hrev j, ← mem_adjoint,
      E.adjoint.mem_cells_iff_lt_colHeight]; dsimp only; rw [Nat.div_lt_iff_lt_mul hS.1, mul_comm]
  have hle : s * E.adjoint.colHeight ⟨j.val / s, div_lt_of_dvd hS.1 hS.2.1 j⟩ ≤ n :=
    (Nat.mul_le_mul_left s (E.adjoint.colHeight_le _)).trans_eq (Nat.mul_div_cancel' hS.2.1)
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ (i, j) ∈ D.adjoint.cells) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < s * E.adjoint.colHeight
        ⟨j.val / s, div_lt_of_dvd hS.1 hS.2.1 j⟩) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem i]
  rw [colHeight_eq_card_rows, hfilt]
  exact (Finset.card_bij (fun i _ ↦ i.val)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hle⟩, by simpa using hr, rfl⟩)).trans
    (Finset.card_range _)
/-- Adjoint invariance of `HasBlockScale`. -/
theorem hasBlockScale_adjoint_iff {n : ℕ} (D : FerrersDiagram n) (s : ℕ) :
    D.adjoint.HasBlockScale s ↔ D.HasBlockScale s := by
  have hfwd : ∀ E : FerrersDiagram n, E.HasBlockScale s → E.adjoint.HasBlockScale s := fun E hS ↦
    ⟨hS.1, hS.2.1, fun j ↦ by
        rw [colHeight_adjoint_of_hasBlockScale E hS j]; exact dvd_mul_right s _,
      fun i j hij ↦ by
        rw [colHeight_adjoint_of_hasBlockScale E hS i, colHeight_adjoint_of_hasBlockScale E hS j]
        congr 2; exact Fin.ext hij⟩
  exact ⟨fun h ↦ by simpa [adjoint_adjoint] using hfwd D.adjoint h, hfwd D⟩

/-- The `p`-height of `D`: the largest `h ≤ n` with `D.HasBlockScale (p ^ h)` (`def:p-height`). -/
def pHeight {n : ℕ} (D : FerrersDiagram n) (p : ℕ) : ℕ :=
  Nat.findGreatest (fun h ↦ D.HasBlockScale (p ^ h)) n
/-- Unfolding characterization of `FerrersDiagram.pHeight`. -/
lemma pHeight_def {n : ℕ} (D : FerrersDiagram n) (p : ℕ) :
    D.pHeight p = Nat.findGreatest (fun h ↦ D.HasBlockScale (p ^ h)) n := rfl
@[simp] lemma pHeight_congr {m n : ℕ} (h : m = n) (D : FerrersDiagram m) (p : ℕ) :
    (D.congr h).pHeight p = D.pHeight p := by subst h; rfl

/-- For every `D` and `p`, `p ^ D.pHeight p` is a block scale of `D`. -/
theorem hasBlockScale_pow_pHeight {n : ℕ} (D : FerrersDiagram n) (p : ℕ) :
    D.HasBlockScale (p ^ D.pHeight p) :=
  Nat.findGreatest_spec (P := fun h ↦ D.HasBlockScale (p ^ h)) (m := 0) (Nat.zero_le n)
    (by rw [pow_zero]; exact D.hasBlockScale_one)
/-- When `p` is prime and `1 ≤ n`, every `k` with `D.HasBlockScale (p ^ k)` satisfies
`k ≤ D.pHeight p`. -/
theorem le_pHeight_of_hasBlockScale {n : ℕ} (D : FerrersDiagram n) {p k : ℕ}
    (hp : p.Prime) (hn : 1 ≤ n) (hk : D.HasBlockScale (p ^ k)) : k ≤ D.pHeight p := by
  have := Nat.le_of_dvd hn hk.2.1; have := Nat.lt_two_pow_self (n := k)
  have := Nat.pow_le_pow_left hp.two_le k; exact Nat.le_findGreatest (by omega) hk
/-- Maximality of `pHeight` for prime `p` and `1 ≤ n`. -/
theorem not_hasBlockScale_pow_pHeight_succ {n : ℕ} (D : FerrersDiagram n) {p : ℕ}
    (hp : p.Prime) (hn : 1 ≤ n) : ¬ D.HasBlockScale (p ^ (D.pHeight p + 1)) := fun h ↦ by
  have := D.le_pHeight_of_hasBlockScale hp hn h; omega
/-- **Lemma (`lemma:adj`, part 1)**: `D` and `D.adjoint` have the same `p`-height. -/
@[simp] theorem pHeight_adjoint {n : ℕ} (D : FerrersDiagram n) (p : ℕ) :
    D.adjoint.pHeight p = D.pHeight p := by simp only [pHeight_def, hasBlockScale_adjoint_iff]
/-- The `p`-contraction `D^{(p)}` of `D` (`def:p-height`). -/
def pContraction {n : ℕ} (D : FerrersDiagram n) (p : ℕ) :
    FerrersDiagram (n / p ^ D.pHeight p) :=
  let hS := D.hasBlockScale_pow_pHeight p
  ofColHeight (fun i : Fin (n / p ^ D.pHeight p) ↦ D.colHeight ⟨p ^ D.pHeight p * i.val,
      (Nat.mul_lt_mul_of_pos_left i.isLt hS.1).trans_eq (Nat.mul_div_cancel' hS.2.1)⟩ /
      p ^ D.pHeight p)
    (fun _ _ hij ↦ Nat.div_le_div_right (D.colHeight_mono (Fin.le_def.mpr
      (Nat.mul_le_mul_left _ hij))))
private lemma pContraction_eq_scaleContract {n : ℕ} (D : FerrersDiagram n) (p : ℕ) :
    D.pContraction p = scaleContract D (D.hasBlockScale_pow_pHeight p) := rfl
/-- Column-height formula for `D.pContraction p` using any representative column `j` in block
`i`. -/
theorem colHeight_pContraction_eq {n : ℕ} (D : FerrersDiagram n) (p : ℕ)
    {i : Fin (n / p ^ D.pHeight p)} {j : Fin n} (hj : j.val / p ^ D.pHeight p = i.val) :
    (D.pContraction p).colHeight i = D.colHeight j / p ^ D.pHeight p :=
  colHeight_scaleContract_eq D (D.hasBlockScale_pow_pHeight p) hj
/-- Column-height formula for `D.pContraction p` at the first column `p^h * i` of block `i`. -/
theorem colHeight_pContraction_at_start {n : ℕ} (D : FerrersDiagram n) (p : ℕ)
    (i : Fin (n / p ^ D.pHeight p)) (hi : p ^ D.pHeight p * i.val < n) :
    (D.pContraction p).colHeight i =
      D.colHeight ⟨p ^ D.pHeight p * i.val, hi⟩ / p ^ D.pHeight p :=
  D.colHeight_pContraction_eq p (Nat.mul_div_cancel_left i.val (D.hasBlockScale_pow_pHeight p).1)
/-- Column-height formula for `D.pContraction p` at the last column `p^h * (i + 1) - 1` of block
`i`, matching `c'_i = c_{p^h i} / p^h`. -/
theorem colHeight_pContraction_at_end {n : ℕ} (D : FerrersDiagram n) (p : ℕ)
    (i : Fin (n / p ^ D.pHeight p)) (hi : p ^ D.pHeight p * (i.val + 1) - 1 < n) :
    (D.pContraction p).colHeight i =
      D.colHeight ⟨p ^ D.pHeight p * (i.val + 1) - 1, hi⟩ / p ^ D.pHeight p := by
  have hP := (D.hasBlockScale_pow_pHeight p).1; apply D.colHeight_pContraction_eq p; dsimp only
  have heq : p ^ D.pHeight p * (i.val + 1) - 1 =
      p ^ D.pHeight p * i.val + (p ^ D.pHeight p - 1) := by
    zify [show 1 ≤ p ^ D.pHeight p * (i.val + 1) by nlinarith, hP]; ring
  rw [heq, Nat.mul_add_div hP, Nat.div_eq_of_lt (a := p ^ D.pHeight p - 1) (by omega), add_zero]
/-- Reconstructing column heights of `D` from `D.pContraction p`. -/
theorem colHeight_eq_mul_colHeight_pContraction {n : ℕ} (D : FerrersDiagram n) (p : ℕ)
    (j : Fin n) (hj : j.val / p ^ D.pHeight p < n / p ^ D.pHeight p) :
    D.colHeight j =
      p ^ D.pHeight p * (D.pContraction p).colHeight ⟨j.val / p ^ D.pHeight p, hj⟩ := by
  rw [D.colHeight_pContraction_eq p (i := ⟨j.val / p ^ D.pHeight p, hj⟩) (j := j) rfl]
  exact (Nat.mul_div_cancel' ((D.hasBlockScale_pow_pHeight p).2.2.1 j)).symm
/-- Block membership characterization of `D.pContraction p`. -/
theorem mem_pContraction_iff {n : ℕ} (D : FerrersDiagram n) (p : ℕ)
    (a b : Fin (n / p ^ D.pHeight p)) {r s : ℕ}
    (hr : r < p ^ D.pHeight p) (hs : s < p ^ D.pHeight p)
    (ha : p ^ D.pHeight p * a.val + r < n) (hb : p ^ D.pHeight p * b.val + s < n) :
    (a, b) ∈ (D.pContraction p).cells ↔
      (⟨p ^ D.pHeight p * a.val + r, ha⟩, ⟨p ^ D.pHeight p * b.val + s, hb⟩) ∈ D.cells := by
  have hS := D.hasBlockScale_pow_pHeight p
  rw [mem_scaleContract_iff D hS, ← pContraction_eq_scaleContract]
  have hfix : ∀ (u : Fin (n / p ^ D.pHeight p)) {t : ℕ} (ht : t < p ^ D.pHeight p)
      (hu : p ^ D.pHeight p * u.val + t < n),
      (⟨(p ^ D.pHeight p * u.val + t) / p ^ D.pHeight p,
        div_lt_of_dvd hS.1 hS.2.1 ⟨_, hu⟩⟩ : Fin (n / p ^ D.pHeight p)) = u := fun u _ ht _ ↦
    Fin.ext (by dsimp; rw [Nat.mul_add_div hS.1, Nat.div_eq_of_lt ht, add_zero])
  rw [hfix a hr ha, hfix b hs hb]
/-- Cell membership in `D` reduces to block membership in `D.pContraction p`. -/
theorem mem_cells_iff_mem_pContraction {n : ℕ} (D : FerrersDiagram n) (p : ℕ)
    (i j : Fin n) (hi : i.val / p ^ D.pHeight p < n / p ^ D.pHeight p)
    (hj : j.val / p ^ D.pHeight p < n / p ^ D.pHeight p) :
    (i, j) ∈ D.cells ↔ (⟨i.val / p ^ D.pHeight p, hi⟩, ⟨j.val / p ^ D.pHeight p, hj⟩) ∈
        (D.pContraction p).cells := mem_scaleContract_iff D (D.hasBlockScale_pow_pHeight p) i j
/-- When `D.pHeight p = 0`, `D.pContraction p` coincides with `D`. -/
theorem pContraction_of_pHeight_eq_zero {n : ℕ} (D : FerrersDiagram n) (p : ℕ)
    (h0 : D.pHeight p = 0) : (D.pContraction p).congr (by simp [h0]) = D :=
  ext_colHeight.mpr fun j ↦ by
    rw [colHeight_congr, D.colHeight_pContraction_eq p (j := j)
      (by rw [Fin.val_cast, h0, pow_zero, Nat.div_one]), h0, pow_zero, Nat.div_one]
/-- The `p`-contraction of an empty Ferrers diagram is empty. -/
theorem pContraction_empty (n p : ℕ) :
    (empty n).pContraction p = empty (n / p ^ (empty n).pHeight p) := ext_colHeight.mpr fun i ↦ by
  have hS := (empty n).hasBlockScale_pow_pHeight p
  rw [(empty n).colHeight_pContraction_at_start p i (mul_lt_of_div hS.1 hS.2.1 i.isLt),
    colHeight_empty, colHeight_empty, Nat.zero_div]
/-- **Lemma (`lemma:adj`, part 2)**: `p`-contraction commutes with taking the adjoint. -/
theorem pContraction_adjoint {n : ℕ} (D : FerrersDiagram n) (p : ℕ) :
    (D.adjoint.pContraction p).congr (by rw [pHeight_adjoint]) = (D.pContraction p).adjoint := by
  have hS := D.hasBlockScale_pow_pHeight p; rw [ext_colHeight]; intro q; rw [colHeight_congr]
  have hq_lt := mul_lt_of_div hS.1 hS.2.1 q.isLt
  have h1 : (D.adjoint.pContraction p).colHeight (q.cast (by rw [pHeight_adjoint])) =
      D.adjoint.colHeight ⟨p ^ D.pHeight p * q.val, hq_lt⟩ / p ^ D.pHeight p :=
    (D.adjoint.colHeight_pContraction_eq p (i := q.cast (by rw [pHeight_adjoint]))
      (j := ⟨p ^ D.pHeight p * q.val, hq_lt⟩) (by
        rw [Fin.val_cast]; dsimp only
        rw [pHeight_adjoint]; exact Nat.mul_div_cancel_left q.val hS.1)).trans
      (by rw [pHeight_adjoint])
  rw [h1, colHeight_adjoint_of_hasBlockScale D hS ⟨p ^ D.pHeight p * q.val, hq_lt⟩,
    Nat.mul_div_cancel_left _ hS.1, ← pContraction_eq_scaleContract]
  congr 1; exact Fin.ext (by dsimp; exact Nat.mul_div_cancel_left q.val hS.1)
/-- A Ferrers diagram `D` is *`p`-monotone* if `D.pContraction p` is monotone (`def:p-monotone`). -/
def IsPMonotone {n : ℕ} (D : FerrersDiagram n) (p : ℕ) : Prop := (D.pContraction p).IsMonotone
@[simp, grind =] lemma isPMonotone_iff {n : ℕ} {D : FerrersDiagram n} {p : ℕ} :
    D.IsPMonotone p ↔ (D.pContraction p).IsMonotone := Iff.rfl
/-- A Ferrers diagram `D` is *`p`-convex* if `D.pContraction p` is convex (`def:p-monotone`). -/
def IsPConvex {n : ℕ} (D : FerrersDiagram n) (p : ℕ) : Prop := (D.pContraction p).IsConvex
@[simp, grind =] lemma isPConvex_iff {n : ℕ} {D : FerrersDiagram n} {p : ℕ} :
    D.IsPConvex p ↔ (D.pContraction p).IsConvex := Iff.rfl
/-- **Lemma (`lemma:adj`, part 3)**: `D` is `p`-monotone iff `D.adjoint` is `p`-convex. -/
theorem isPMonotone_iff_isPConvex_adjoint {n : ℕ} (D : FerrersDiagram n) (p : ℕ) :
    D.IsPMonotone p ↔ D.adjoint.IsPConvex p := by
  rw [isPMonotone_iff, isPConvex_iff, isMonotone_iff_isConvex_adjoint, ← pContraction_adjoint,
    isConvex_congr]
/-- Dual form of `isPMonotone_iff_isPConvex_adjoint`. -/
theorem isPConvex_iff_isPMonotone_adjoint {n : ℕ} (D : FerrersDiagram n) (p : ℕ) :
    D.IsPConvex p ↔ D.adjoint.IsPMonotone p := by
  rw [isPMonotone_iff_isPConvex_adjoint, adjoint_adjoint]

private lemma colHeight_mul_block {n p : ℕ} (D : FerrersDiagram n) {u : ℕ}
    (hu : u * p ^ D.pHeight p < n) (huM : u < n / p ^ D.pHeight p) :
    D.colHeight ⟨u * p ^ D.pHeight p, hu⟩ =
      p ^ D.pHeight p * (D.pContraction p).colHeight ⟨u, huM⟩ := by
  have hP := (D.hasBlockScale_pow_pHeight p).1
  rw [D.colHeight_eq_mul_colHeight_pContraction p ⟨u * p ^ D.pHeight p, hu⟩
    (by dsimp; rw [Nat.mul_div_cancel _ hP]; exact huM)]
  congr 2; exact Fin.ext (by dsimp; exact Nat.mul_div_cancel _ hP)

/-- Every monotone Ferrers diagram is `p`-monotone for every `p : ℕ`. -/
theorem IsMonotone.isPMonotone {n : ℕ} {D : FerrersDiagram n} (hD : D.IsMonotone) (p : ℕ) :
    D.IsPMonotone p := by
  have hS := D.hasBlockScale_pow_pHeight p
  have hM : p ^ D.pHeight p * (n / p ^ D.pHeight p) = n := Nat.mul_div_cancel' hS.2.1
  by_cases hP1 : p ^ D.pHeight p = 1
  · have hn_eq : n / p ^ D.pHeight p = n := by rw [hP1, Nat.div_one]
    have hcongr : (D.pContraction p).congr hn_eq = D := ext_colHeight.mpr fun j ↦ by
      rw [colHeight_congr, D.colHeight_pContraction_eq p (j := j)
        (by rw [Fin.val_cast, hP1, Nat.div_one]), hP1, Nat.div_one]
    rw [isPMonotone_iff, ← isMonotone_congr hn_eq, hcongr]; exact hD
  · have hP2 : 2 ≤ p ^ D.pHeight p := by have := hS.1; omega
    intro i _ hpos hlt; exfalso
    have h0 : i.val * p ^ D.pHeight p < n := by
      rw [mul_comm]; exact mul_lt_of_div hS.1 hS.2.1 i.isLt
    have h1 : i.val * p ^ D.pHeight p + 1 < n := by
      have : (i.val + 1) * p ^ D.pHeight p ≤ n :=
        (Nat.mul_le_mul_right _ i.isLt).trans_eq (by rw [mul_comm, hM])
      nlinarith
    have hcol0 := colHeight_mul_block D h0 i.isLt
    have hsame : D.colHeight ⟨i.val * p ^ D.pHeight p, h0⟩ =
        D.colHeight ⟨i.val * p ^ D.pHeight p + 1, h1⟩ :=
      hS.2.2.2 _ _ (by dsimp; rw [Nat.mul_div_cancel _ hS.1, mul_comm i.val _, Nat.mul_add_div hS.1,
        Nat.div_eq_of_lt (a := 1) (by omega), add_zero])
    have hstep := hD ⟨i.val * p ^ D.pHeight p, h0⟩ (by dsimp; exact h1)
      (by rw [hcol0]; exact Nat.mul_pos hS.1 hpos)
      (by rw [hcol0]; exact (Nat.mul_lt_mul_of_pos_left hlt hS.1).trans_eq hM)
    rw [hsame] at hstep; exact lt_irrefl _ hstep
/-- Every convex Ferrers diagram is `p`-convex for every `p : ℕ`. -/
theorem IsConvex.isPConvex {n : ℕ} {D : FerrersDiagram n} (hD : D.IsConvex) (p : ℕ) :
    D.IsPConvex p :=
  (D.isPConvex_iff_isPMonotone_adjoint p).mpr
    (((D.isConvex_iff_isMonotone_adjoint).mp hD).isPMonotone p)
/-- Block step-growth inequality for `p`-monotone Ferrers diagrams (`rem:p-monotonicity`). -/
theorem IsPMonotone.block_colHeight_add_le {n p : ℕ} {D : FerrersDiagram n} (hD : D.IsPMonotone p)
    {a b : ℕ} (hba : b ≤ a) (hb : b * p ^ D.pHeight p < n) (ha : a * p ^ D.pHeight p < n)
    (hpos : 0 < D.colHeight ⟨b * p ^ D.pHeight p, hb⟩)
    (hlt : ∀ k : ℕ, b ≤ k → k < a → ∀ hk : k * p ^ D.pHeight p < n,
      D.colHeight ⟨k * p ^ D.pHeight p, hk⟩ < n) :
    D.colHeight ⟨b * p ^ D.pHeight p, hb⟩ + (a - b) * p ^ D.pHeight p ≤
      D.colHeight ⟨a * p ^ D.pHeight p, ha⟩ := by
  have hS := D.hasBlockScale_pow_pHeight p
  have hM : p ^ D.pHeight p * (n / p ^ D.pHeight p) = n := Nat.mul_div_cancel' hS.2.1
  have hltM : ∀ u : ℕ, u * p ^ D.pHeight p < n → u < n / p ^ D.pHeight p := fun u hu ↦ by
    have := (Nat.div_lt_iff_lt_mul hS.1).mpr (by rw [mul_comm, hM]; exact hu)
    rwa [Nat.mul_div_cancel _ hS.1] at this
  have hbM := hltM b hb; have haM := hltM a ha
  have hstep := hD.colHeight_add_le (i := ⟨b, hbM⟩) (j := ⟨a, haM⟩) (Fin.le_def.mpr hba)
    (by have hcb := colHeight_mul_block D hb hbM
        by_contra h0; rw [show (D.pContraction p).colHeight ⟨b, hbM⟩ = 0 by omega, mul_zero] at hcb
        omega)
    (fun k hbk hka ↦ by
      have hk_lt : k.val * p ^ D.pHeight p < n := by
        rw [mul_comm]; exact mul_lt_of_div hS.1 hS.2.1 k.isLt
      have hkn := hlt k.val hbk hka hk_lt; have hck := colHeight_mul_block D hk_lt k.isLt
      by_contra hge
      have : n ≤ D.colHeight ⟨k.val * p ^ D.pHeight p, hk_lt⟩ :=
        hck ▸ hM.symm.le.trans (Nat.mul_le_mul_left _ (Nat.le_of_not_lt hge))
      omega)
  dsimp only at hstep; rw [colHeight_mul_block D hb hbM, colHeight_mul_block D ha haM]
  calc p ^ D.pHeight p * (D.pContraction p).colHeight ⟨b, hbM⟩ + (a - b) * p ^ D.pHeight p
      = p ^ D.pHeight p * ((D.pContraction p).colHeight ⟨b, hbM⟩ + (a - b)) := by ring
    _ ≤ p ^ D.pHeight p * (D.pContraction p).colHeight ⟨a, haM⟩ := Nat.mul_le_mul_left _ hstep
/-- Subtraction form of `IsPMonotone.block_colHeight_add_le` (`rem:p-monotonicity`). -/
theorem IsPMonotone.block_colHeight_sub_ge {n p : ℕ} {D : FerrersDiagram n} (hD : D.IsPMonotone p)
    {a b : ℕ} (hba : b < a) (hb : b * p ^ D.pHeight p < n) (ha : a * p ^ D.pHeight p < n)
    (hpos : 0 < D.colHeight ⟨b * p ^ D.pHeight p, hb⟩)
    (hlt : D.colHeight ⟨a * p ^ D.pHeight p, ha⟩ < n) :
    (a - b) * p ^ D.pHeight p ≤
      D.colHeight ⟨a * p ^ D.pHeight p, ha⟩ - D.colHeight ⟨b * p ^ D.pHeight p, hb⟩ := by
  have := hD.block_colHeight_add_le (le_of_lt hba) hb ha hpos fun k _ hka hk ↦
    lt_of_le_of_lt (D.colHeight_mono (Fin.le_def.mpr (Nat.mul_le_mul_right _ (le_of_lt hka)))) hlt
  omega

/-! #### Deletion-count minimization (`rem:deletion-monotone`) -/

/-- For a monotone Ferrers diagram `D` and `1 ≤ d ≤ n`, `D.nuAt d (d - 1) ≤ D.nuAt d j` for all
`j < d`. -/
theorem IsMonotone.nuAt_ge_nuAt_pred {n : ℕ} {D : FerrersDiagram n} (hD : D.IsMonotone)
    {d j : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (hj : j < d) :
    D.nuAt d (d - 1) ≤ D.nuAt d j := by
  classical
  set k := d - 1 - j; set m := n - d + 1
  have hmk : m + k = n - j := by omega
  have hmk_le : m + k ≤ n := by omega
  rw [D.nuAt_eq_card_inter (by omega : d - 1 < d), D.nuAt_eq_card_inter hj]
  have hS0 : D.cells.filter (fun p ↦ d - (d - 1) - 1 ≤ p.1.val ∧ p.2.val < n - (d - 1)) =
      D.cells.filter (fun p ↦ p.2.val < m) := by
    ext p; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
  have hS1 : D.cells.filter (fun p ↦ d - j - 1 ≤ p.1.val ∧ p.2.val < n - j) =
      D.cells.filter (fun p ↦ k ≤ p.1.val ∧ p.2.val < m + k) := by
    ext p; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
  rw [hS0, hS1]
  let A := D.cells.filter (fun p ↦ p.1.val < k ∧ p.2.val < m)
  let C := D.cells.filter (fun p ↦ k ≤ p.1.val ∧ p.2.val < m)
  let B := D.cells.filter (fun p ↦ k ≤ p.1.val ∧ m ≤ p.2.val ∧ p.2.val < m + k)
  have hU0 : D.cells.filter (fun p ↦ p.2.val < m) = A ∪ C := by
    ext p; simp only [A, C, Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ if hk : p.1.val < k then Or.inl ⟨h1, hk, h2⟩
        else Or.inr ⟨h1, by omega, h2⟩,
      fun h ↦ h.elim (fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩) (fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩)⟩
  have hU1 : D.cells.filter (fun p ↦ k ≤ p.1.val ∧ p.2.val < m + k) = B ∪ C := by
    ext p; simp only [B, C, Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ if hm : m ≤ p.2.val then Or.inl ⟨h1, h2, hm, h3⟩
        else Or.inr ⟨h1, h2, by omega⟩,
      fun h ↦ h.elim (fun ⟨h1, h2, _, h3⟩ ↦ ⟨h1, h2, h3⟩) (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩)⟩
  have hAC : Disjoint A C := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  rw [hU0, hU1, Finset.card_union_of_disjoint hAC, Finset.card_union_of_disjoint hBC]
  have hAB : A.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦
      if h : p.1.val < k ∧ p.2.val < m then
        (⟨k + m - 1 - p.2.val, by omega⟩, ⟨k + m - 1 - p.1.val, by omega⟩) else p) ?_ ?_
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hmem, hp1, hp2⟩
      simp only [Finset.mem_coe, B, Finset.mem_filter, hp1, hp2, and_self, ↓reduceDIte]
      refine ⟨?_, by omega, by omega, by omega⟩
      have hdiag := hD.diag_add_mem hmem (t := k + m - 1 - p.1.val - p.2.val) (by omega) (by omega)
      have heq : ((⟨p.1.val + (k + m - 1 - p.1.val - p.2.val), by omega⟩ : Fin n),
          (⟨p.2.val + (k + m - 1 - p.1.val - p.2.val), by omega⟩ : Fin n)) =
          ((⟨k + m - 1 - p.2.val, by omega⟩ : Fin n), (⟨k + m - 1 - p.1.val, by omega⟩ : Fin n)) :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      exact heq ▸ hdiag
    · intro p hp q hq hpq
      rcases Finset.mem_filter.mp hp with ⟨_, hp1, hp2⟩
      rcases Finset.mem_filter.mp hq with ⟨_, hq1, hq2⟩
      simp only [hp1, hp2, hq1, hq2, and_self, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at hpq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  omega
/-- For a monotone Ferrers diagram `D` and `1 ≤ d ≤ n`, `D.nuMin d = D.nuAt d (d - 1)`. -/
theorem IsMonotone.nuMin_eq_nuAt_pred {n : ℕ} {D : FerrersDiagram n} (hD : D.IsMonotone)
    {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) : D.nuMin d = D.nuAt d (d - 1) :=
  le_antisymm (D.nuMin_le_nuAt (by omega))
    ((D.le_nuMin_iff hd).mpr fun _ hj ↦ hD.nuAt_ge_nuAt_pred hd hdn hj)
/-- For a monotone Ferrers diagram `D` and `1 ≤ d ≤ n`, `D.nuMin d` equals the sum of the first
`n - d + 1` column heights. -/
theorem IsMonotone.nuMin_eq_sum_colHeight {n : ℕ} {D : FerrersDiagram n} (hD : D.IsMonotone)
    {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    D.nuMin d =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - d + 1), D.colHeight i := by
  rw [hD.nuMin_eq_nuAt_pred hd hdn, nuAt_def,
    show Finset.univ.filter (fun i : Fin n ↦ i.val < n - (d - 1)) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < n - d + 1) from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
  exact Finset.sum_congr rfl fun _ _ ↦ by omega

private def colSum {n : ℕ} (D : FerrersDiagram n) (x y : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < y), (D.colHeight i - x)
private lemma colSum_succ {n : ℕ} (D : FerrersDiagram n) (x : ℕ) {u : ℕ} (hu : u < n) :
    colSum D x (u + 1) = colSum D x u + (D.colHeight ⟨u, hu⟩ - x) := by
  unfold colSum
  have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.val < u + 1) =
      insert ⟨u, hu⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val < u)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]
private lemma colSum_zero_convex {n : ℕ} (D : FerrersDiagram n) {u : ℕ} (hu : u + 1 < n) :
    2 * colSum D 0 (u + 1) ≤ colSum D 0 u + colSum D 0 (u + 2) := by
  have h1 := colSum_succ D 0 (u := u) (by omega); have h2 := colSum_succ D 0 (u := u + 1) hu
  have hmono : D.colHeight ⟨u, by omega⟩ ≤ D.colHeight ⟨u + 1, hu⟩ :=
    D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega))
  simp only [Nat.sub_zero] at h1 h2; rw [show u + 1 + 1 = u + 2 from rfl] at h2; omega
private lemma colSum_zero_le_of_isMonotone {M : ℕ} {E : FerrersDiagram M} (hE : E.IsMonotone)
    {a b : ℕ} (hab : a + b ≤ M) : colSum E 0 b ≤ colSum E a (a + b) := by
  by_cases hb : b = 0
  · subst hb; simp [colSum]
  · set d := M - b + 1; set j := M - b - a
    have h := hE.nuAt_ge_nuAt_pred (d := d) (j := j) (by omega) (by omega) (by omega)
    have h1 : E.nuAt d (d - 1) = colSum E 0 b := by
      rw [nuAt_def]; unfold colSum
      rw [show Finset.univ.filter (fun i : Fin M ↦ i.val < M - (d - 1)) =
        Finset.univ.filter (fun i : Fin M ↦ i.val < b) from by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
      exact Finset.sum_congr rfl fun _ _ ↦ by omega
    have h2 : E.nuAt d j = colSum E a (a + b) := by
      rw [nuAt_def]; unfold colSum
      rw [show Finset.univ.filter (fun i : Fin M ↦ i.val < M - j) =
        Finset.univ.filter (fun i : Fin M ↦ i.val < a + b) from by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
      exact Finset.sum_congr rfl fun _ _ ↦ by omega
    rwa [h1, h2] at h
private lemma mul_sub_add_interp {P c q r : ℕ} (hr : r ≤ P) :
    P * c - (q * P + r) = (P - r) * (c - q) + r * (c - (q + 1)) := by
  by_cases hc : c ≤ q
  · rw [Nat.sub_eq_zero_of_le (by nlinarith : P * c ≤ q * P + r),
      show c - q = 0 by omega, show c - (q + 1) = 0 by omega]; simp
  · zify [show q * P + r ≤ P * c by nlinarith, hr, show q ≤ c by omega, show q + 1 ≤ c by omega]
    ring
private lemma sum_block_fn_lt {n P M : ℕ} (hP : 1 ≤ P) (hn : P * M = n)
    (g : Fin M → ℕ) {b β : ℕ} (hβ : β < P) (hbound : b * P + β ≤ n) :
    ∑ col ∈ Finset.univ.filter (fun col : Fin n ↦ col.val < b * P + β),
      g ⟨col.val / P, (Nat.div_lt_iff_lt_mul hP).mpr (by rw [mul_comm, hn]; exact col.isLt)⟩ =
      (P - β) * (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < b), g i) +
        β * (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < b + 1), g i) := by
  have hfib : ∀ i : Fin M,
      (Finset.univ.filter (fun col : Fin n ↦ col.val < b * P + β ∧ col.val / P = i.val)).card =
        if i.val < b then P else if i.val = b then β else 0 := fun i ↦ by
    have hinj : ∀ a b' : Fin n, a.val / P = i.val → b'.val / P = i.val →
        a.val % P = b'.val % P → a = b' := fun a b' ha hb hmod ↦ Fin.ext (by
      have := Nat.div_add_mod a.val P; have := Nat.div_add_mod b'.val P
      rw [ha, hb, hmod] at *; omega)
    split_ifs with h1 h2
    · refine (Finset.card_bij (fun col _ ↦ col.val % P)
        (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hP))
        (fun a ha b' hb' hab ↦ hinj a b' (Finset.mem_filter.mp ha).2.2
          (Finset.mem_filter.mp hb').2.2 hab)
        (fun r hr ↦ by
          have hr' := Finset.mem_range.mp hr
          refine ⟨⟨P * i.val + r, by have := i.isLt; nlinarith⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; nlinarith,
              by dsimp; rw [Nat.mul_add_div hP, Nat.div_eq_of_lt hr', add_zero]⟩,
            by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr']⟩)).trans (Finset.card_range P)
    · refine (Finset.card_bij (fun col _ ↦ col.val % P)
        (fun col hc ↦ Finset.mem_range.mpr (by
          rcases (Finset.mem_filter.mp hc).2 with ⟨hlt, hdiv⟩
          have := Nat.div_add_mod col.val P; rw [hdiv, h2, mul_comm] at this; omega))
        (fun a ha b' hb' hab ↦ hinj a b' (Finset.mem_filter.mp ha).2.2
          (Finset.mem_filter.mp hb').2.2 hab)
        (fun r hr ↦ by
          have hr' := Finset.mem_range.mp hr
          refine ⟨⟨P * b + r, by nlinarith⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; nlinarith, by
              dsimp; rw [Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega), add_zero, h2]⟩,
            by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩)).trans
        (Finset.card_range β)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro col _ ⟨hlt, hdiv⟩
      have hge : b + 1 ≤ i.val := by omega
      have hdm := Nat.div_add_mod col.val P; rw [hdiv] at hdm
      have hmul : b * P + P ≤ P * i.val := by
        rw [show b * P + P = (b + 1) * P by ring, mul_comm P]; exact Nat.mul_le_mul_right P hge
      omega
  have hsum : ∑ col ∈ Finset.univ.filter (fun col : Fin n ↦ col.val < b * P + β),
      g ⟨col.val / P, (Nat.div_lt_iff_lt_mul hP).mpr (by rw [mul_comm, hn]; exact col.isLt)⟩ =
      ∑ i : Fin M, (if i.val < b then P else if i.val = b then β else 0) * g i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun col : Fin n ↦
      (⟨col.val / P, (Nat.div_lt_iff_lt_mul hP).mpr (by rw [mul_comm, hn]; exact col.isLt)⟩ :
        Fin M)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun col hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const,
      smul_eq_mul, ← hfib i]
    congr 2; ext col; simp [Fin.ext_iff]
  rw [hsum, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : i.val < b
  · simp only [h1, show i.val < b + 1 by omega, ↓reduceIte]; zify [le_of_lt hβ]; ring
  · by_cases h2 : i.val = b
    · simp [h2]
    · simp [h1, h2, show ¬ i.val < b + 1 by omega]

private lemma colSum_le_of_block_monotone {n P M : ℕ} {D : FerrersDiagram n} {E : FerrersDiagram M}
    (hP : 1 ≤ P) (hM : P * M = n) (hE : E.IsMonotone)
    (hcol : ∀ col : Fin n, D.colHeight col = P * E.colHeight
      ⟨col.val / P, (Nat.div_lt_iff_lt_mul hP).mpr (by rw [mul_comm, hM]; exact col.isLt)⟩)
    {k m : ℕ} (hmk_le : m + k ≤ n) : colSum D 0 m ≤ colSum D k (m + k) := by
  have hbilin : ∀ {q r b β : ℕ}, r ≤ P → β < P → b * P + β ≤ n →
      colSum D (q * P + r) (b * P + β) =
        (P - r) * (P - β) * colSum E q b + r * (P - β) * colSum E (q + 1) b +
        (P - r) * β * colSum E q (b + 1) + r * β * colSum E (q + 1) (b + 1) := by
    intro q r b β hr hβ hbound; unfold colSum
    rw [Finset.sum_congr rfl fun col _ ↦ by rw [hcol col, mul_sub_add_interp hr],
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_block_fn_lt hP hM (fun i ↦ E.colHeight i - q) hβ hbound,
      sum_block_fn_lt hP hM (fun i ↦ E.colHeight i - (q + 1)) hβ hbound]
    ring
  set qm := m / P; set rm := m % P; set qk := k / P; set rk := k % P
  have hm_eq : m = qm * P + rm := by rw [mul_comm]; exact (Nat.div_add_mod m P).symm
  have hk_eq : k = qk * P + rk := by rw [mul_comm]; exact (Nat.div_add_mod k P).symm
  have hrm : rm < P := Nat.mod_lt m hP; have hrk : rk < P := Nat.mod_lt k hP
  have hLHS : colSum D 0 m = P * (P - rm) * colSum E 0 qm + P * rm * colSum E 0 (qm + 1) := by
    have h0 := hbilin (q := 0) (r := 0) (b := qm) (β := rm) (Nat.zero_le P) hrm (by omega)
    simp only [zero_mul, add_zero, Nat.sub_zero] at h0; rw [hm_eq, h0]
  rw [hLHS]
  have hmul_le : ∀ s : ℕ, s * P ≤ n → s ≤ M := fun s h ↦
    Nat.le_of_mul_le_mul_right (by linarith [show M * P = n by linarith]) hP
  have hmul_lt : ∀ s : ℕ, s * P < n → s + 1 ≤ M := fun s h ↦
    Nat.lt_of_mul_lt_mul_right (a := P) (by linarith [show M * P = n by linarith])
  have hE_le : ∀ c a b : ℕ, (c ≠ 0 → a + b ≤ M) →
      c * colSum E 0 b ≤ c * colSum E a (a + b) := fun c a b h ↦ by
    by_cases hc : c = 0
    · simp [hc]
    · exact Nat.mul_le_mul_left c (colSum_zero_le_of_isMonotone hE (h hc))
  by_cases hsum : rm + rk < P
  · have hmk_eq : m + k = (qm + qk) * P + (rm + rk) := by linarith
    have hleM : qm + qk ≤ M := hmul_le (qm + qk) (by linarith)
    rw [hmk_eq, hk_eq, hbilin (le_of_lt hrk) hsum (by omega)]
    have h1' := hE_le ((P - rk) * (P - (rm + rk))) qk qm (fun _ ↦ by omega)
    have h3 := hE_le ((P - rk) * (rm + rk)) qk (qm + 1) (fun hz ↦ by
      have : rm + rk ≠ 0 := by intro h0; simp [h0] at hz
      have := hmul_lt (qm + qk) (by omega); omega)
    have h4 := hE_le (rk * (rm + rk)) (qk + 1) qm (fun hz ↦ by
      have : rm + rk ≠ 0 := by intro h0; simp [h0] at hz
      have := hmul_lt (qm + qk) (by omega); omega)
    rw [add_comm qk qm] at h1'
    rw [show qk + (qm + 1) = qm + qk + 1 by omega] at h3
    rw [show qk + 1 + qm = qm + qk + 1 by omega] at h4
    by_cases hqm0 : qm = 0
    · rw [hqm0] at h3 ⊢
      simp only [show colSum E 0 0 = 0 by simp [colSum], mul_zero, zero_add] at h3 ⊢
      have hcoeff : P * rm ≤ (P - rk) * (rm + rk) := by zify [le_of_lt hrk]; nlinarith
      exact ((Nat.mul_le_mul_right _ hcoeff).trans h3).trans (by omega)
    · have hqm1 : 1 ≤ qm := Nat.pos_of_ne_zero hqm0
      have h2' := hE_le (rk * (P - (rm + rk))) (qk + 1) (qm - 1) (fun _ ↦ by omega)
      rw [show qk + 1 + (qm - 1) = qm + qk by omega] at h2'
      have hconv : rk * (P - (rm + rk)) * (2 * colSum E 0 qm) ≤
          rk * (P - (rm + rk)) * (colSum E 0 (qm - 1) + colSum E 0 (qm + 1)) := by
        by_cases hrk0 : rk = 0
        · simp [hrk0]
        · have := hmul_lt (qm + qk) (by omega)
          have hqm_lt : (qm - 1) + 1 < M := by have : qm ≤ qm + qk := Nat.le_add_right _ _; omega
          have hc := colSum_zero_convex E hqm_lt
          rw [show qm - 1 + 1 = qm by omega, show qm - 1 + 2 = qm + 1 by omega] at hc
          exact Nat.mul_le_mul_left _ hc
      zify [le_of_lt hrm, le_of_lt hrk, le_of_lt hsum] at h1' h2' h3 h4 hconv ⊢
      have hId : (P - rk) * (P - (rm + rk)) * (colSum E 0 qm : ℤ) +
          rk * (P - (rm + rk)) * colSum E 0 (qm - 1) +
          (P - rk) * (rm + rk) * colSum E 0 (qm + 1) + rk * (rm + rk) * colSum E 0 qm -
          (P * (P - rm) * colSum E 0 qm + P * rm * colSum E 0 (qm + 1)) =
          rk * (P - (rm + rk)) * (colSum E 0 (qm - 1) + colSum E 0 (qm + 1)) -
          rk * (P - (rm + rk)) * (2 * colSum E 0 qm) := by ring
      linarith
  · set β := rm + rk - P
    have hβ : β < P := by omega
    have hrmk : rm + rk = P + β := by omega
    have hmk_eq : m + k = (qm + qk + 1) * P + β := by linarith
    have hleM : qm + qk + 1 ≤ M := hmul_le (qm + qk + 1) (by linarith)
    rw [hmk_eq, hk_eq, hbilin (le_of_lt hrk) hβ (by omega),
      show qm + qk + 1 + 1 = qm + qk + 2 from rfl]
    have h1' := hE_le ((P - rk) * (P - β)) qk (qm + 1) (fun _ ↦ by omega)
    have h2' := hE_le (rk * (P - β)) (qk + 1) qm (fun _ ↦ by omega)
    have h3 := hE_le ((P - rk) * β) qk (qm + 2) (fun hz ↦ by
      have : β ≠ 0 := by intro h0; simp [h0] at hz
      have := hmul_lt (qm + qk + 1) (by omega); omega)
    have h4 := hE_le (rk * β) (qk + 1) (qm + 1) (fun hz ↦ by
      have : β ≠ 0 := by intro h0; simp [h0] at hz
      have := hmul_lt (qm + qk + 1) (by omega); omega)
    rw [show qk + (qm + 1) = qm + qk + 1 by omega] at h1'
    rw [show qk + 1 + qm = qm + qk + 1 by omega] at h2'
    rw [show qk + (qm + 2) = qm + qk + 2 by omega] at h3
    rw [show qk + 1 + (qm + 1) = qm + qk + 2 by omega] at h4
    have hconv : (P - rk) * β * (2 * colSum E 0 (qm + 1)) ≤
        (P - rk) * β * (colSum E 0 qm + colSum E 0 (qm + 2)) := by
      by_cases hβ0 : β = 0
      · simp [hβ0]
      · have := hmul_lt (qm + qk + 1) (by omega)
        have hqm_lt : qm + 1 < M := by have : qm ≤ qm + qk := Nat.le_add_right _ _; omega
        exact Nat.mul_le_mul_left _ (colSum_zero_convex E hqm_lt)
    have hβ_eq : (β : ℤ) = (rm : ℤ) + (rk : ℤ) - (P : ℤ) := by
      linarith [show (rm : ℤ) + (rk : ℤ) = (P : ℤ) + (β : ℤ) by exact_mod_cast hrmk]
    zify [le_of_lt hrm, le_of_lt hrk, le_of_lt hβ] at h1' h2' h3 h4 hconv ⊢
    have hId : (P - rk) * (P - β) * (colSum E 0 (qm + 1) : ℤ) +
        rk * (P - β) * colSum E 0 qm + (P - rk) * β * colSum E 0 (qm + 2) +
        rk * β * colSum E 0 (qm + 1) -
        (P * (P - rm) * colSum E 0 qm + P * rm * colSum E 0 (qm + 1)) =
        (P - rk) * β * (colSum E 0 qm + colSum E 0 (qm + 2)) -
        (P - rk) * β * (2 * colSum E 0 (qm + 1)) := by rw [hβ_eq]; ring
    linarith

/-- **Remark (`rem:deletion-monotone`)**: for every `p`-monotone Ferrers diagram `D` and
`1 ≤ d ≤ n`, `D.nuAt d (d - 1) ≤ D.nuAt d j` for all `j < d`. -/
theorem IsPMonotone.nuAt_ge_nuAt_pred {n p : ℕ} {D : FerrersDiagram n} (hD : D.IsPMonotone p)
    {d j : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (hj : j < d) : D.nuAt d (d - 1) ≤ D.nuAt d j := by
  have hS := D.hasBlockScale_pow_pHeight p
  have hnu0 : D.nuAt d (d - 1) = colSum D 0 (n - d + 1) := by
    rw [nuAt_def]; unfold colSum
    rw [show Finset.univ.filter (fun i : Fin n ↦ i.val < n - (d - 1)) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < n - d + 1) from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
    exact Finset.sum_congr rfl fun _ _ ↦ by omega
  have hnuj : D.nuAt d j = colSum D (d - 1 - j) ((n - d + 1) + (d - 1 - j)) := by
    rw [nuAt_def]; unfold colSum
    rw [show Finset.univ.filter (fun i : Fin n ↦ i.val < n - j) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < (n - d + 1) + (d - 1 - j)) from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
    exact Finset.sum_congr rfl fun _ _ ↦ by omega
  rw [hnu0, hnuj]
  exact colSum_le_of_block_monotone hS.1 (Nat.mul_div_cancel' hS.2.1) hD
    (fun col ↦ D.colHeight_eq_mul_colHeight_pContraction p col (div_lt_of_dvd hS.1 hS.2.1 col))
    (by omega)

/-- For a `p`-monotone Ferrers diagram `D` and `1 ≤ d ≤ n`, `D.nuMin d = D.nuAt d (d - 1)`. -/
theorem IsPMonotone.nuMin_eq_nuAt_pred {n p : ℕ} {D : FerrersDiagram n} (hD : D.IsPMonotone p)
    {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) : D.nuMin d = D.nuAt d (d - 1) :=
  le_antisymm (D.nuMin_le_nuAt (by omega))
    ((D.le_nuMin_iff hd).mpr fun _ hj ↦ hD.nuAt_ge_nuAt_pred hd hdn hj)
/-- For a `p`-monotone Ferrers diagram `D` and `1 ≤ d ≤ n`, `D.nuMin d` equals the sum of the
first `n - d + 1` column heights of `D`. -/
theorem IsPMonotone.nuMin_eq_sum_colHeight {n p : ℕ} {D : FerrersDiagram n} (hD : D.IsPMonotone p)
    {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    D.nuMin d =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - d + 1), D.colHeight i := by
  rw [hD.nuMin_eq_nuAt_pred hd hdn, nuAt_def,
    show Finset.univ.filter (fun i : Fin n ↦ i.val < n - (d - 1)) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < n - d + 1) from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
  exact Finset.sum_congr rfl fun _ _ ↦ by omega
/-- Erratum witness for `rem:deletion-monotone` on `full 3`: monotone, yet `nuAt 3 0 < nuAt 3 1`. -/
theorem not_antitone_nuAt_full_three :
    (full 3).IsMonotone ∧ (full 3).nuAt 3 0 < (full 3).nuAt 3 1 :=
  ⟨isMonotone_full 3, by decide⟩
/-- Erratum witness for `rem:deletion-monotone` on non-full monotone `(1, 5, 5, 5, 5)` (`d = 4`). -/
theorem not_antitone_nuAt_monotone :
    ∃ D : FerrersDiagram 5, D ≠ full 5 ∧ D.IsMonotone ∧ D.nuAt 4 0 < D.nuAt 4 1 := by
  let c : Fin 5 → ℕ := fun i ↦ if i.val = 0 then 1 else 5
  have hmono : Monotone c := fun _ _ hij ↦ by dsimp [c]; split_ifs <;> omega
  let D : FerrersDiagram 5 := ofColHeight c hmono
  have hcol : ∀ j : Fin 5, D.colHeight j = c j := fun j ↦
    colHeight_ofColHeight c hmono (fun _ ↦ by dsimp [c]; split_ifs <;> omega) j
  refine ⟨D, fun heq ↦ ?_, fun i hi hpos hlt ↦ ?_, ?_⟩
  · have h0 := congrArg (fun E : FerrersDiagram 5 ↦ E.colHeight 0) heq
    rw [hcol 0, colHeight_full] at h0; simp [c] at h0
  · rw [hcol i] at hpos hlt ⊢; rw [hcol ⟨i.val + 1, hi⟩]
    dsimp [c] at hpos hlt ⊢; split_ifs at hpos hlt ⊢ <;> omega
  · have h0 : D.nuAt 4 0 = 8 := by rw [nuAt_def]; simp only [hcol, c]; decide
    have h1 : D.nuAt 4 1 = 9 := by rw [nuAt_def]; simp only [hcol, c]; decide
    omega
/-- Erratum witness for `rem:deletion-monotone` on `2`-monotone `(0, 0, 2, 2)` at `d = 3`. -/
theorem not_antitone_nuAt_two_monotone :
    ∃ D : FerrersDiagram 4, D.IsPMonotone 2 ∧ D.nuAt 3 0 < D.nuAt 3 1 := by
  let c : Fin 4 → ℕ := fun i ↦ if i.val < 2 then 0 else 2
  have hmono : Monotone c := fun _ _ hij ↦ by dsimp [c]; split_ifs <;> omega
  let D : FerrersDiagram 4 := ofColHeight c hmono
  have hcol : ∀ j : Fin 4, D.colHeight j = c j := fun j ↦
    colHeight_ofColHeight c hmono (fun _ ↦ by dsimp [c]; split_ifs <;> omega) j
  have hnot2 : ¬ D.HasBlockScale (2 ^ 2) := fun h ↦ by
    have h2 := h.2.2.1 2; rw [hcol] at h2; simp [c] at h2
  have hh : D.pHeight 2 = 1 := by
    have hge := D.le_pHeight_of_hasBlockScale (k := 1) Nat.prime_two (by omega)
      ⟨by omega, by omega, fun i ↦ by rw [hcol]; dsimp [c]; split_ifs <;> omega,
       fun i j hij ↦ by rw [hcol, hcol]; dsimp [c]; split_ifs <;> omega⟩
    have hS := D.hasBlockScale_pow_pHeight 2; generalize D.pHeight 2 = h at hge hS ⊢
    have hle4 : 2 ^ h ≤ 4 := Nat.le_of_dvd (by omega) hS.2.1
    have hlt3 : h < 3 := by
      by_contra h3; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ h); omega
    by_cases h2 : h = 2
    · exact absurd (h2 ▸ hS) hnot2
    · omega
  refine ⟨D, ?_, ?_⟩
  · have hord : 4 / 2 ^ D.pHeight 2 = 2 := by rw [hh]; rfl
    rw [isPMonotone_iff, ← isMonotone_congr hord]; intro i hi hpos _
    have hi0 : i.val = 0 := by omega
    have h1 : ((D.pContraction 2).congr hord).colHeight i = 0 := by
      rw [colHeight_congr, D.colHeight_pContraction_eq 2 (j := ⟨0, by omega⟩)
        (by rw [Fin.val_cast]; dsimp only; rw [Nat.zero_div, hi0]), hcol]; simp [c]
    omega
  · have h0 : D.nuAt 3 0 = 0 := by rw [nuAt_def]; simp only [hcol, c]; decide
    have h1 : D.nuAt 3 1 = 1 := by rw [nuAt_def]; simp only [hcol, c]; decide
    omega

/-! ### 4. Strictly Monotone, Initially Convex, Strictly `p`-Monotone and Embeddings -/

/-- A Ferrers diagram `D` is *strictly monotone* if every positive column height strictly increases
at the next column (`def:strictmonotone_initiallyconvex`). -/
def IsStrictlyMonotone {n : ℕ} (D : FerrersDiagram n) : Prop :=
  ∀ (i : Fin n) (hi : i.val + 1 < n),
    0 < D.colHeight i → D.colHeight i < D.colHeight ⟨i.val + 1, hi⟩
@[simp, grind =] lemma isStrictlyMonotone_iff {n : ℕ} {D : FerrersDiagram n} :
    D.IsStrictlyMonotone ↔
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        0 < D.colHeight i → D.colHeight i < D.colHeight ⟨i.val + 1, hi⟩ := Iff.rfl
/-- A Ferrers diagram `D` is *initially convex* if its first column has height at most `1` (when
`0 < n`) and `D` is convex (`def:strictmonotone_initiallyconvex`). -/
def IsInitiallyConvex {n : ℕ} (D : FerrersDiagram n) : Prop :=
  (∀ h0 : 0 < n, D.colHeight ⟨0, h0⟩ ≤ 1) ∧ D.IsConvex
@[simp, grind =] lemma isInitiallyConvex_iff {n : ℕ} {D : FerrersDiagram n} :
    D.IsInitiallyConvex ↔ (∀ h0 : 0 < n, D.colHeight ⟨0, h0⟩ ≤ 1) ∧ D.IsConvex := Iff.rfl
/-- A Ferrers diagram `D` is *strictly `p`-monotone* if `D.pContraction p` is strictly monotone. -/
def IsStrictlyPMonotone {n : ℕ} (D : FerrersDiagram n) (p : ℕ) : Prop :=
  (D.pContraction p).IsStrictlyMonotone
@[simp, grind =] lemma isStrictlyPMonotone_iff {n : ℕ} {D : FerrersDiagram n} {p : ℕ} :
    D.IsStrictlyPMonotone p ↔ (D.pContraction p).IsStrictlyMonotone := Iff.rfl
/-- A Ferrers diagram `D` is *initially `p`-convex* if `D.pContraction p` is initially convex. -/
def IsInitiallyPConvex {n : ℕ} (D : FerrersDiagram n) (p : ℕ) : Prop :=
  (D.pContraction p).IsInitiallyConvex
@[simp, grind =] lemma isInitiallyPConvex_iff {n : ℕ} {D : FerrersDiagram n} {p : ℕ} :
    D.IsInitiallyPConvex p ↔ (D.pContraction p).IsInitiallyConvex := Iff.rfl
lemma isStrictlyMonotone_congr {m n : ℕ} (h : m = n) (D : FerrersDiagram m) :
    (D.congr h).IsStrictlyMonotone ↔ D.IsStrictlyMonotone := by subst h; rfl
lemma isInitiallyConvex_congr {m n : ℕ} (h : m = n) (D : FerrersDiagram m) :
    (D.congr h).IsInitiallyConvex ↔ D.IsInitiallyConvex := by subst h; rfl
/-- Every strictly monotone Ferrers diagram is monotone. -/
theorem IsStrictlyMonotone.isMonotone {n : ℕ} {D : FerrersDiagram n} (hD : D.IsStrictlyMonotone) :
    D.IsMonotone := fun i hi hpos _ ↦ hD i hi hpos
/-- Every initially convex Ferrers diagram is convex. -/
theorem IsInitiallyConvex.isConvex {n : ℕ} {D : FerrersDiagram n} (hD : D.IsInitiallyConvex) :
    D.IsConvex := hD.2
/-- Every strictly `p`-monotone Ferrers diagram is `p`-monotone. -/
theorem IsStrictlyPMonotone.isPMonotone {n p : ℕ} {D : FerrersDiagram n}
    (hD : D.IsStrictlyPMonotone p) : D.IsPMonotone p := hD.isMonotone
/-- Every initially `p`-convex Ferrers diagram is `p`-convex. -/
theorem IsInitiallyPConvex.isPConvex {n p : ℕ} {D : FerrersDiagram n}
    (hD : D.IsInitiallyPConvex p) : D.IsPConvex p := hD.isConvex
/-- In a strictly monotone Ferrers diagram, column `i` has height at most `i + 1`. -/
theorem IsStrictlyMonotone.colHeight_le_succ {n : ℕ} {D : FerrersDiagram n}
    (hD : D.IsStrictlyMonotone) (i : Fin n) : D.colHeight i ≤ i.val + 1 := by
  by_cases h0 : D.colHeight i = 0
  · omega
  · have hpos := Nat.pos_of_ne_zero h0
    let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.zero_lt_one⟩
    have hadd := hD.isMonotone.colHeight_add_le (i := i) (j := last)
      (Fin.le_def.mpr (by dsimp [last]; omega)) hpos
      (fun k hik hklast ↦ by
        have hklt : k.val < n - 1 := Fin.lt_def.mp hklast
        have hstep := hD k (by omega) (lt_of_lt_of_le hpos (D.colHeight_mono hik))
        have := D.colHeight_le ⟨k.val + 1, by omega⟩; omega)
    have hlast_le := D.colHeight_le last; dsimp [last] at hadd hlast_le; omega
/-- Every strictly monotone Ferrers diagram is contained in `upperTriangular n`. -/
theorem IsStrictlyMonotone.le_upperTriangular {n : ℕ} {D : FerrersDiagram n}
    (hD : D.IsStrictlyMonotone) : D ≤ upperTriangular n :=
  le_iff_colHeight.mpr fun j ↦ (hD.colHeight_le_succ j).trans_eq (colHeight_upperTriangular j).symm
/-- `upperTriangular n` is strictly monotone. -/
theorem isStrictlyMonotone_upperTriangular (n : ℕ) : (upperTriangular n).IsStrictlyMonotone :=
  fun _ _ _ ↦ by simp
/-- `empty n` is strictly monotone. -/
theorem isStrictlyMonotone_empty (n : ℕ) : (empty n).IsStrictlyMonotone :=
  fun _ _ hpos ↦ by simp at hpos
/-- `empty n` is initially convex. -/
theorem isInitiallyConvex_empty (n : ℕ) : (empty n).IsInitiallyConvex :=
  ⟨fun _ ↦ by simp, isConvex_empty n⟩
/-- `upperTriangular n` is initially convex. -/
theorem isInitiallyConvex_upperTriangular (n : ℕ) : (upperTriangular n).IsInitiallyConvex :=
  ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
/-- For `n ≥ 2`, `full n` is not strictly monotone. -/
theorem not_isStrictlyMonotone_full {n : ℕ} (hn : 2 ≤ n) : ¬ (full n).IsStrictlyMonotone :=
  fun h ↦ by have := h ⟨0, by omega⟩ (by dsimp; omega) (by simp; omega); simp at this
/-- For `n ≥ 2`, `full n` is not initially convex. -/
theorem not_isInitiallyConvex_full {n : ℕ} (hn : 2 ≤ n) : ¬ (full n).IsInitiallyConvex :=
  fun h ↦ by have := h.1 (by omega); simp at this; omega
/-- **Remark (`rmk:monotone-p`, part 1)**: every nonempty strictly monotone diagram has
`p`-height `0` for every prime `p`. -/
theorem IsStrictlyMonotone.pHeight_eq_zero_of_nonempty {n p : ℕ} {D : FerrersDiagram n}
    (hp : p.Prime) (hD : D.IsStrictlyMonotone) (hne : D.cells.Nonempty) : D.pHeight p = 0 := by
  by_contra hne0
  have hP2 : 2 ≤ p ^ D.pHeight p := (pow_one 2).symm.le.trans
    ((Nat.pow_le_pow_left hp.two_le 1).trans
      (Nat.pow_le_pow_right hp.one_lt.le (Nat.pos_of_ne_zero hne0)))
  have hS := D.hasBlockScale_pow_pHeight p; obtain ⟨⟨r, c⟩, hrc⟩ := hne
  have hc_pos := Nat.zero_lt_of_lt ((D.mem_cells_iff_lt_colHeight r c).mp hrc)
  set q := c.val / p ^ D.pHeight p
  have hqM : (q + 1) * p ^ D.pHeight p ≤ n :=
    (Nat.mul_le_mul_right _ (div_lt_of_dvd hS.1 hS.2.1 c)).trans_eq
      (by rw [mul_comm, Nat.mul_div_cancel' hS.2.1])
  have hj0 : q * p ^ D.pHeight p < n := by nlinarith
  have hj1 : q * p ^ D.pHeight p + 1 < n := by nlinarith
  have hcol0 : D.colHeight ⟨q * p ^ D.pHeight p, hj0⟩ = D.colHeight c :=
    hS.2.2.2 _ _ (by dsimp; exact Nat.mul_div_cancel q hS.1)
  have hcol1 : D.colHeight ⟨q * p ^ D.pHeight p + 1, hj1⟩ = D.colHeight c :=
    hS.2.2.2 _ _ (by dsimp; rw [mul_comm q _, Nat.mul_add_div hS.1,
      Nat.div_eq_of_lt (by omega), add_zero])
  have hstep := hD ⟨q * p ^ D.pHeight p, hj0⟩ (by dsimp; exact hj1) (by rw [hcol0]; exact hc_pos)
  rw [hcol0, show (⟨(⟨q * p ^ D.pHeight p, hj0⟩ : Fin n).val + 1, by dsimp; exact hj1⟩ : Fin n) =
    ⟨q * p ^ D.pHeight p + 1, hj1⟩ from rfl, hcol1] at hstep
  exact lt_irrefl _ hstep
/-- **Remark (`rmk:monotone-p`, part 2)**: every strictly monotone diagram is strictly `p`-monotone
for every prime `p`. -/
theorem IsStrictlyMonotone.isStrictlyPMonotone {n p : ℕ} {D : FerrersDiagram n}
    (hp : p.Prime) (hD : D.IsStrictlyMonotone) : D.IsStrictlyPMonotone p := by
  by_cases hne : D.cells.Nonempty
  · have h0 := hD.pHeight_eq_zero_of_nonempty hp hne
    have hord : n / p ^ D.pHeight p = n := by simp [h0]
    rw [isStrictlyPMonotone_iff, ← isStrictlyMonotone_congr hord,
      D.pContraction_of_pHeight_eq_zero p h0]; exact hD
  · obtain rfl : D = empty n := FerrersDiagram.ext (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [isStrictlyPMonotone_iff, pContraction_empty]; exact isStrictlyMonotone_empty _
/-- **Lemma (`lem:adj-p-conv`, uncontracted case)**: `D` is strictly monotone iff `D.adjoint` is
initially convex. -/
theorem isStrictlyMonotone_iff_isInitiallyConvex_adjoint {n : ℕ} (D : FerrersDiagram n) :
    D.IsStrictlyMonotone ↔ D.adjoint.IsInitiallyConvex := by
  have hcol0 : ∀ h0 : 0 < n, D.adjoint.colHeight ⟨0, h0⟩ =
      (Finset.univ.filter (fun k : Fin n ↦ D.colHeight k = n)).card := fun h0 ↦ by
    rw [colHeight_adjoint]; congr 1; ext k; have := D.colHeight_le k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]; omega
  refine ⟨fun hD ↦ ⟨fun h0 ↦ ?_, (D.isMonotone_iff_isConvex_adjoint).mp hD.isMonotone⟩,
    fun ⟨hinit, hconv⟩ i hi hpos ↦ ?_⟩
  · rw [hcol0 h0, card_filter_colHeight_eq_le_one_iff]
    intro i hi hin hnext; have := hD i hi (by omega); omega
  · by_cases hlt : D.colHeight i < n
    · exact (D.isMonotone_iff_isConvex_adjoint).mpr hconv i hi hpos hlt
    · exfalso; have h0 : 0 < n := by omega
      have hcard := (card_filter_colHeight_eq_le_one_iff D).mp (by rw [← hcol0 h0]; exact hinit h0)
      have hin : D.colHeight i = n := le_antisymm (D.colHeight_le i) (Nat.le_of_not_lt hlt)
      have hmono : D.colHeight i ≤ D.colHeight ⟨i.val + 1, hi⟩ :=
        D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega))
      exact hcard i hi hin (le_antisymm (D.colHeight_le _) (hin.symm.le.trans hmono))
/-- Dual form of `isStrictlyMonotone_iff_isInitiallyConvex_adjoint`. -/
theorem isInitiallyConvex_iff_isStrictlyMonotone_adjoint {n : ℕ} (D : FerrersDiagram n) :
    D.IsInitiallyConvex ↔ D.adjoint.IsStrictlyMonotone := by
  rw [isStrictlyMonotone_iff_isInitiallyConvex_adjoint, adjoint_adjoint]
/-- **Lemma (`lem:adj-p-conv`)**: `D` is strictly `p`-monotone iff `D.adjoint` is initially
`p`-convex. -/
theorem isStrictlyPMonotone_iff_isInitiallyPConvex_adjoint {n : ℕ} (D : FerrersDiagram n) (p : ℕ) :
    D.IsStrictlyPMonotone p ↔ D.adjoint.IsInitiallyPConvex p := by
  rw [isStrictlyPMonotone_iff, isInitiallyPConvex_iff,
    isStrictlyMonotone_iff_isInitiallyConvex_adjoint, ← pContraction_adjoint,
    isInitiallyConvex_congr]
/-- Dual form of `isStrictlyPMonotone_iff_isInitiallyPConvex_adjoint`. -/
theorem isInitiallyPConvex_iff_isStrictlyPMonotone_adjoint {n : ℕ} (D : FerrersDiagram n) (p : ℕ) :
    D.IsInitiallyPConvex p ↔ D.adjoint.IsStrictlyPMonotone p := by
  rw [isStrictlyPMonotone_iff_isInitiallyPConvex_adjoint, adjoint_adjoint]

/-! #### Prepending empty columns (`padLeft`) and the embedding lemma (`lem:s-monotone_embed`) -/

/-- Prepend `t` empty columns on the left of `D` (top-right embedding into order `t + n`). -/
def padLeft {n : ℕ} (D : FerrersDiagram n) (t : ℕ) : FerrersDiagram (t + n) :=
  ofColHeight (fun j : Fin (t + n) ↦ if h : t ≤ j.val then D.colHeight ⟨j.val - t, by omega⟩ else 0)
    (fun _ _ hij ↦ by
      dsimp only; split_ifs
      · exact D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega))
      · omega
      · exact Nat.zero_le _
      · exact le_rfl)
/-- Column-height formula for `FerrersDiagram.padLeft`. -/
lemma colHeight_padLeft {n : ℕ} (D : FerrersDiagram n) (t : ℕ) (j : Fin (t + n)) :
    (D.padLeft t).colHeight j = if h : t ≤ j.val then D.colHeight ⟨j.val - t, by omega⟩ else 0 :=
  colHeight_ofColHeight _ _ (fun _ ↦ by
    split_ifs
    · exact (D.colHeight_le _).trans (Nat.le_add_left n t)
    · exact Nat.zero_le _) j
@[simp] lemma colHeight_padLeft_lt {n : ℕ} (D : FerrersDiagram n) (t : ℕ)
    (j : Fin (t + n)) (hj : j.val < t) : (D.padLeft t).colHeight j = 0 := by
  rw [colHeight_padLeft]; simp [show ¬ t ≤ j.val by omega]
@[simp] lemma colHeight_padLeft_ge {n : ℕ} (D : FerrersDiagram n) (t : ℕ)
    (j : Fin (t + n)) (hj : t ≤ j.val) :
    (D.padLeft t).colHeight j = D.colHeight ⟨j.val - t, by omega⟩ := by
  rw [colHeight_padLeft]; simp [hj]
lemma colHeight_padLeft_add {n : ℕ} (D : FerrersDiagram n) (t : ℕ) (j : Fin n) :
    (D.padLeft t).colHeight ⟨t + j.val, by omega⟩ = D.colHeight j := by
  rw [colHeight_padLeft_ge D t _ (by dsimp; omega)]; congr 1; exact Fin.ext (by dsimp; omega)
/-- Cell membership characterization of `FerrersDiagram.padLeft`. -/
theorem mem_padLeft_iff {n : ℕ} (D : FerrersDiagram n) (t : ℕ) (i j : Fin (t + n)) :
    (i, j) ∈ (D.padLeft t).cells ↔
      ∃ (hi : i.val < n) (hj : t ≤ j.val), (⟨i.val, hi⟩, ⟨j.val - t, by omega⟩) ∈ D.cells := by
  rw [(D.padLeft t).mem_cells_iff_lt_colHeight, colHeight_padLeft]; split_ifs with hj
  · exact ⟨fun hlt ↦ ⟨lt_of_lt_of_le hlt (D.colHeight_le _), hj,
        (D.mem_cells_iff_lt_colHeight _ _).mpr hlt⟩,
      fun ⟨_, _, hmem⟩ ↦ (D.mem_cells_iff_lt_colHeight _ _).mp hmem⟩
  · simp only [Nat.not_lt_zero, false_iff, not_exists]; exact fun _ h _ ↦ hj h
/-- Prepending `0` empty columns leaves `D` unchanged up to `congr`. -/
theorem padLeft_zero {n : ℕ} (D : FerrersDiagram n) :
    (D.padLeft 0).congr (Nat.zero_add n) = D := ext_colHeight.mpr fun j ↦ by
  rw [colHeight_congr, colHeight_padLeft_ge D 0 _ (Nat.zero_le _)]; simp
/-- Composition of `padLeft` corresponds to adding prepended column counts. -/
theorem padLeft_padLeft {n : ℕ} (D : FerrersDiagram n) (t₁ t₂ : ℕ) :
    ((D.padLeft t₁).padLeft t₂).congr (Nat.add_assoc t₂ t₁ n).symm = D.padLeft (t₂ + t₁) :=
  ext_colHeight.mpr fun j ↦ by
    rw [colHeight_congr, colHeight_padLeft, colHeight_padLeft]; by_cases h2 : t₂ ≤ j.val
    · simp only [Fin.val_cast, h2, ↓reduceDIte, colHeight_padLeft]; by_cases h12 : t₂ + t₁ ≤ j.val
      · simp only [show t₁ ≤ j.val - t₂ by omega, h12, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [show ¬ t₁ ≤ j.val - t₂ by omega, h12, ↓reduceDIte]
    · simp only [Fin.val_cast, h2, show ¬ t₂ + t₁ ≤ j.val by omega, ↓reduceDIte]
@[simp] theorem padLeft_empty (n t : ℕ) : (empty n).padLeft t = empty (t + n) :=
  ext_colHeight.mpr fun j ↦ by rw [colHeight_padLeft, colHeight_empty]; split_ifs <;> simp
/-- Prepending empty columns preserves the total cell count. -/
@[simp] theorem card_padLeft {n : ℕ} (D : FerrersDiagram n) (t : ℕ) :
    (D.padLeft t).cells.card = D.cells.card := by
  symm
  refine Finset.card_bij (fun q _ ↦ (⟨q.1.val, by omega⟩, ⟨t + q.2.val, by omega⟩))
    (fun q hq ↦ (mem_padLeft_iff D t _ _).mpr ⟨q.1.isLt, by dsimp; omega, by
      convert hq using 2; exact Fin.ext (by dsimp; omega)⟩)
    (fun _ _ _ _ hab ↦ by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
      exact Prod.ext (Fin.ext hab.1) (Fin.ext (by omega)))
    (fun p hp ↦ by
      rcases (mem_padLeft_iff D t p.1 p.2).mp hp with ⟨hi, hj, hD⟩
      exact ⟨(⟨p.1.val, hi⟩, ⟨p.2.val - t, by omega⟩), hD,
        Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))⟩)
/-- Prepending empty columns preserves nonemptiness. -/
theorem nonempty_padLeft_iff {n : ℕ} (D : FerrersDiagram n) (t : ℕ) :
    (D.padLeft t).cells.Nonempty ↔ D.cells.Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, card_padLeft]
/-- Prepending empty columns preserves every deletion count `nuAt d j` for `j < d`. -/
theorem nuAt_padLeft {n : ℕ} (D : FerrersDiagram n) (t : ℕ) {d j : ℕ} (hj : j < d) :
    (D.padLeft t).nuAt d j = D.nuAt d j := by
  rw [(D.padLeft t).nuAt_eq_card_inter hj, D.nuAt_eq_card_inter hj]
  symm
  refine Finset.card_bij (fun q _ ↦ (⟨q.1.val, by omega⟩, ⟨t + q.2.val, by omega⟩))
    (fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hmem, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨(mem_padLeft_iff D t _ _).mpr ⟨q.1.isLt, by dsimp; omega, by
        convert hmem using 2; exact Fin.ext (by dsimp; omega)⟩, h1, by dsimp; omega⟩)
    (fun _ _ _ _ hab ↦ by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
      exact Prod.ext (Fin.ext hab.1) (Fin.ext (by omega)))
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hmem, h1, h2⟩
      rcases (mem_padLeft_iff D t p.1 p.2).mp hmem with ⟨hi, hj', hD⟩
      exact ⟨(⟨p.1.val, hi⟩, ⟨p.2.val - t, by omega⟩),
        Finset.mem_filter.mpr ⟨hD, h1, by dsimp; omega⟩,
        Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))⟩)

/-- Prepending empty columns preserves `nuMin d` for every `d : ℕ`. -/
@[simp] theorem nuMin_padLeft {n : ℕ} (D : FerrersDiagram n) (t d : ℕ) :
    (D.padLeft t).nuMin d = D.nuMin d := by
  by_cases hd : 0 < d
  · exact le_antisymm ((D.le_nuMin_iff hd).mpr fun _ hj ↦
        ((D.padLeft t).nuMin_le_nuAt hj).trans_eq (D.nuAt_padLeft t hj))
      (((D.padLeft t).le_nuMin_iff hd).mpr fun _ hj ↦
        (D.nuMin_le_nuAt hj).trans_eq (D.nuAt_padLeft t hj).symm)
  · obtain rfl : d = 0 := by omega
    simp
/-- Prepending empty columns preserves strict monotonicity. -/
theorem IsStrictlyMonotone.padLeft {n : ℕ} {D : FerrersDiagram n} (hD : D.IsStrictlyMonotone)
    (t : ℕ) : (D.padLeft t).IsStrictlyMonotone := fun i hi hpos ↦ by
  by_cases hlt : i.val < t
  · rw [colHeight_padLeft_lt D t i hlt] at hpos; omega
  · rw [colHeight_padLeft_ge D t i (by omega)] at hpos ⊢
    rw [colHeight_padLeft_ge D t ⟨i.val + 1, hi⟩ (by dsimp; omega)]
    have hstep := hD ⟨i.val - t, by omega⟩ (by dsimp; omega) hpos
    convert hstep using 2; exact Fin.ext (by dsimp; omega)
/-- Prepending a multiple `q * s` of a block scale `s` preserves block scale `s`. -/
theorem HasBlockScale.padLeft_mul {n s : ℕ} {D : FerrersDiagram n} (hS : D.HasBlockScale s)
    (q : ℕ) : (D.padLeft (q * s)).HasBlockScale s := by
  rcases hS with ⟨hs, hdvd, hcol, hconst⟩
  refine ⟨hs, dvd_add (dvd_mul_left s q) hdvd,
    fun j ↦ by
      rw [colHeight_padLeft]; split_ifs
      · exact hcol _
      · exact dvd_zero s,
    fun i j hij ↦ ?_⟩
  by_cases hi : i.val < q * s
  · rw [colHeight_padLeft_lt D (q * s) i hi, colHeight_padLeft_lt D (q * s) j
      ((Nat.div_lt_iff_lt_mul hs).mp (hij ▸ (Nat.div_lt_iff_lt_mul hs).mpr hi))]
  · have hi' : q * s ≤ i.val := by omega
    have hj' : q * s ≤ j.val :=
      (Nat.le_div_iff_mul_le hs).mp (hij ▸ (Nat.le_div_iff_mul_le hs).mpr hi')
    rw [colHeight_padLeft_ge D (q * s) i hi', colHeight_padLeft_ge D (q * s) j hj']
    apply hconst; dsimp only
    have hsub : ∀ u : ℕ, q * s ≤ u → (u - q * s) / s = u / s - q := fun u hu ↦ by
      have hdiv : u / s = (u - q * s) / s + q := by
        conv_lhs => rw [show u = (u - q * s) + q * s by omega]
        exact Nat.add_mul_div_right _ _ hs
      rw [hdiv, Nat.add_sub_cancel]
    rw [hsub i.val hi', hsub j.val hj', hij]
/-- **Lemma (`lem:s-monotone_embed`, `p`-height preservation for arbitrary multiples)**:
if `p` is prime and `D` is nonempty and strictly `p`-monotone of `p`-height `h`, then prepending
`q * p ^ h` empty columns preserves `p`-height `h`. -/
theorem IsStrictlyPMonotone.padLeft_mul_pow_pHeight_pHeight {n p : ℕ} {D : FerrersDiagram n}
    (hp : p.Prime) (hD : D.IsStrictlyPMonotone p) (hne : D.cells.Nonempty) (q : ℕ) :
    (D.padLeft (q * p ^ D.pHeight p)).pHeight p = D.pHeight p := by
  have hS := D.hasBlockScale_pow_pHeight p; have hP := hS.1
  have hM : p ^ D.pHeight p * (n / p ^ D.pHeight p) = n := Nat.mul_div_cancel' hS.2.1
  set E := D.padLeft (q * p ^ D.pHeight p); obtain ⟨⟨r, c⟩, hrc⟩ := hne
  have hge := E.le_pHeight_of_hasBlockScale hp (by have := c.isLt; omega) (hS.padLeft_mul q)
  suffices hle : E.pHeight p ≤ D.pHeight p from le_antisymm hle hge
  by_contra hgt; have hS_E := E.hasBlockScale_pow_pHeight p
  have hdivP : p ^ D.pHeight p * p ∣ p ^ E.pHeight p := by
    rw [← pow_succ]; exact Nat.pow_dvd_pow p (by omega)
  have hqn_eq : q * p ^ D.pHeight p + n = (q + n / p ^ D.pHeight p) * p ^ D.pHeight p := by
    rw [add_mul, mul_comm (n / p ^ D.pHeight p), hM]
  have hp_dvd_qM : p ∣ q + n / p ^ D.pHeight p := by
    obtain ⟨t, ht⟩ := dvd_trans hdivP hS_E.2.1
    refine ⟨t, Nat.eq_of_mul_eq_mul_right hP ?_⟩
    have hmul : p ^ D.pHeight p * p * t = p * t * p ^ D.pHeight p := by ring
    linarith
  let b : Fin (n / p ^ D.pHeight p) := ⟨c.val / p ^ D.pHeight p, div_lt_of_dvd hP hS.2.1 c⟩
  have hb_pos : 0 < (D.pContraction p).colHeight b := by
    have hmul := D.colHeight_eq_mul_colHeight_pContraction p c b.isLt
    have := Nat.zero_lt_of_lt ((D.mem_cells_iff_lt_colHeight r c).mp hrc)
    by_contra h0; rw [show (D.pContraction p).colHeight b = 0 by omega, mul_zero] at hmul; omega
  have hdiv_same : ∀ u v : ℕ, (hu : u * p ^ D.pHeight p < q * p ^ D.pHeight p + n) →
      (hv : v * p ^ D.pHeight p < q * p ^ D.pHeight p + n) → u / p = v / p →
      E.colHeight ⟨u * p ^ D.pHeight p, hu⟩ = E.colHeight ⟨v * p ^ D.pHeight p, hv⟩ := by
    intro u v hu hv huv; obtain ⟨t, ht⟩ := hdivP
    have hEqDiv : ∀ w : ℕ, (w * p ^ D.pHeight p) / p ^ E.pHeight p = (w / p) / t := fun w ↦ by
      rw [ht, mul_comm w _, mul_assoc, Nat.mul_div_mul_left _ _ hP, Nat.div_div_eq_div_mul]
    exact hS_E.2.2.2 _ _ (by dsimp; rw [hEqDiv u, hEqDiv v, huv])
  have hE_block : ∀ a : Fin (n / p ^ D.pHeight p),
      (ha : (q + a.val) * p ^ D.pHeight p < q * p ^ D.pHeight p + n) →
      E.colHeight ⟨(q + a.val) * p ^ D.pHeight p, ha⟩ =
        p ^ D.pHeight p * (D.pContraction p).colHeight a := fun a ha ↦ by
    rw [colHeight_padLeft_ge D (q * p ^ D.pHeight p) _
      (Nat.mul_le_mul_right _ (Nat.le_add_right q a.val))]
    have haP : a.val * p ^ D.pHeight p < n := by rw [mul_comm]; exact mul_lt_of_div hP hS.2.1 a.isLt
    rw [show (⟨(q + a.val) * p ^ D.pHeight p - q * p ^ D.pHeight p, by omega⟩ : Fin n) =
      ⟨a.val * p ^ D.pHeight p, haP⟩ from Fin.ext (by dsimp; rw [add_mul, Nat.add_sub_cancel_left])]
    exact colHeight_mul_block D haP a.isLt
  have hQ_bound : ((q + b.val) / p + 1) * p ≤ q + n / p ^ D.pHeight p := by
    obtain ⟨K, hK⟩ := hp_dvd_qM
    exact (Nat.mul_le_mul_right p ((Nat.div_lt_iff_lt_mul hp.pos).mpr
      (by rw [mul_comm, ← hK]; exact Nat.add_lt_add_left b.isLt q))).trans_eq (by rw [mul_comm, hK])
  have hlt_mul : ∀ w : ℕ, w < q + n / p ^ D.pHeight p →
      w * p ^ D.pHeight p < q * p ^ D.pHeight p + n := fun w hw ↦
    (Nat.mul_lt_mul_of_pos_right hw hP).trans_eq hqn_eq.symm
  have hdiv_ge := Nat.div_mul_le_self (q + b.val) p
  have hdiv_lt : q + b.val < ((q + b.val) / p + 1) * p :=
    (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _)
  by_cases hlast : q + b.val + 1 < ((q + b.val) / p + 1) * p
  · have hb1 : b.val + 1 < n / p ^ D.pHeight p := by omega
    have hu := hlt_mul (q + b.val) (Nat.add_lt_add_left b.isLt q)
    have hv := hlt_mul (q + (b.val + 1)) (Nat.add_lt_add_left hb1 q)
    have heq := hdiv_same _ _ hu hv
      (le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)))
        ((Nat.le_div_iff_mul_le hp.pos).mpr (by omega))).symm
    rw [hE_block b hu, hE_block ⟨b.val + 1, hb1⟩ hv] at heq
    have := Nat.eq_of_mul_eq_mul_left hP heq; have := hD b hb1 hb_pos; omega
  · have hqp : ((q + b.val) / p + 1) * p = (q + b.val) / p * p + p := by ring
    have hQ_le : (q + b.val) / p * p ≤ q + b.val - 1 := by have := hp.two_le; omega
    have hu := hlt_mul (q + b.val - 1) (by have := b.isLt; omega)
    have hv := hlt_mul (q + b.val) (Nat.add_lt_add_left b.isLt q)
    have hlt' : q + b.val - 1 < ((q + b.val) / p + 1) * p := by omega
    have heq := hdiv_same _ _ hu hv
      (le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp.pos).mpr hlt'))
        ((Nat.le_div_iff_mul_le hp.pos).mpr hQ_le))
    rw [hE_block b hv] at heq
    by_cases hltq : q + b.val - 1 < q
    · rw [colHeight_padLeft_lt D (q * p ^ D.pHeight p) _
        (Nat.mul_lt_mul_of_pos_right hltq hP)] at heq
      have := Nat.mul_pos hP hb_pos; omega
    · have hb_pos' : 1 ≤ b.val := by have := hp.two_le; omega
      let b' : Fin (n / p ^ D.pHeight p) := ⟨b.val - 1, by have := b.isLt; omega⟩
      have hu' := hlt_mul (q + b'.val) (Nat.add_lt_add_left b'.isLt q)
      rw [show (⟨(q + b.val - 1) * p ^ D.pHeight p, hu⟩ : Fin (q * p ^ D.pHeight p + n)) =
          ⟨(q + b'.val) * p ^ D.pHeight p, hu'⟩ from Fin.ext (by dsimp [b']; congr 1; omega),
        hE_block b' hu'] at heq
      have hcol_eq := Nat.eq_of_mul_eq_mul_left hP heq
      have hb'1 : b'.val + 1 < n / p ^ D.pHeight p := by dsimp [b']; have := b.isLt; omega
      have hstep := hD b' hb'1 (by rw [hcol_eq]; exact hb_pos)
      rw [show (⟨b'.val + 1, hb'1⟩ : Fin (n / p ^ D.pHeight p)) = b from
        Fin.ext (by dsimp [b']; omega), hcol_eq] at hstep; exact lt_irrefl _ hstep
/-- **Lemma (`lem:s-monotone_embed`, iterated form)**: prepending `q * p ^ D.pHeight p` empty
columns preserves strict `p`-monotonicity for every prime `p` and `q : ℕ`. -/
theorem IsStrictlyPMonotone.padLeft_mul_pow_pHeight {n p : ℕ} {D : FerrersDiagram n}
    (hp : p.Prime) (hD : D.IsStrictlyPMonotone p) (q : ℕ) :
    (D.padLeft (q * p ^ D.pHeight p)).IsStrictlyPMonotone p := by
  by_cases hne : D.cells.Nonempty
  · have hS := D.hasBlockScale_pow_pHeight p; have hP := hS.1
    have hM : p ^ D.pHeight p * (n / p ^ D.pHeight p) = n := Nat.mul_div_cancel' hS.2.1
    set E := D.padLeft (q * p ^ D.pHeight p)
    have hh := hD.padLeft_mul_pow_pHeight_pHeight hp hne q
    have hord : (q * p ^ D.pHeight p + n) / p ^ E.pHeight p = q + n / p ^ D.pHeight p := by
      rw [hh, show q * p ^ D.pHeight p + n = p ^ D.pHeight p * (q + n / p ^ D.pHeight p) by
        rw [mul_add, hM, mul_comm q _], Nat.mul_div_cancel_left _ hP]
    have hcontr : (E.pContraction p).congr hord = (D.pContraction p).padLeft q :=
      ext_colHeight.mpr fun i ↦ by
        rw [colHeight_congr, colHeight_padLeft]
        have hi_lt : p ^ D.pHeight p * i.val < q * p ^ D.pHeight p + n :=
          (Nat.mul_lt_mul_of_pos_left i.isLt hP).trans_eq (by rw [mul_add, hM, mul_comm q _])
        have h1 : (E.pContraction p).colHeight (i.cast hord.symm) =
            E.colHeight ⟨p ^ D.pHeight p * i.val, hi_lt⟩ / p ^ D.pHeight p :=
          (E.colHeight_pContraction_eq p (i := i.cast hord.symm)
            (j := ⟨p ^ D.pHeight p * i.val, hi_lt⟩)
            (by rw [Fin.val_cast]; dsimp only; rw [hh]; exact Nat.mul_div_cancel_left i.val hP)
          ).trans (by rw [hh])
        rw [h1]; split_ifs with hqi
        · have hge_qP : q * p ^ D.pHeight p ≤ p ^ D.pHeight p * i.val := by
            rw [mul_comm q _]; exact Nat.mul_le_mul_left _ hqi
          rw [colHeight_padLeft_ge D (q * p ^ D.pHeight p) _ hge_qP]
          have hsub_eq : p ^ D.pHeight p * i.val - q * p ^ D.pHeight p =
              p ^ D.pHeight p * (i.val - q) := by rw [mul_comm q _, Nat.mul_sub]
          exact (D.colHeight_pContraction_eq p (i := ⟨i.val - q, by have := i.isLt; omega⟩)
            (j := ⟨p ^ D.pHeight p * i.val - q * p ^ D.pHeight p, by
              rw [hsub_eq]; exact mul_lt_of_div hP hS.2.1 (by have := i.isLt; omega)⟩)
            (by dsimp; rw [hsub_eq, Nat.mul_div_cancel_left _ hP])).symm
        · have hlt_qP : p ^ D.pHeight p * i.val < q * p ^ D.pHeight p := by
            rw [mul_comm q _]; exact Nat.mul_lt_mul_of_pos_left (by omega) hP
          rw [colHeight_padLeft_lt D (q * p ^ D.pHeight p) _ hlt_qP, Nat.zero_div]
    rw [isStrictlyPMonotone_iff, ← isStrictlyMonotone_congr hord, hcontr]; exact hD.padLeft q
  · obtain rfl : D = empty n := FerrersDiagram.ext (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [padLeft_empty, isStrictlyPMonotone_iff, pContraction_empty]
    exact isStrictlyMonotone_empty _
/-- **Lemma (`lem:s-monotone_embed`, repaired for nonempty diagrams)**: if `p` is prime and `D` is
nonempty and strictly `p`-monotone of `p`-height `h`, then `D.padLeft (p ^ h)` is strictly
`p`-monotone of `p`-height `h`. -/
theorem IsStrictlyPMonotone.padLeft_pow_pHeight {n p : ℕ} {D : FerrersDiagram n}
    (hp : p.Prime) (hD : D.IsStrictlyPMonotone p) (hne : D.cells.Nonempty) :
    (D.padLeft (p ^ D.pHeight p)).IsStrictlyPMonotone p ∧
      (D.padLeft (p ^ D.pHeight p)).pHeight p = D.pHeight p := by
  have h1 := hD.padLeft_mul_pow_pHeight hp 1
  have h2 := hD.padLeft_mul_pow_pHeight_pHeight hp hne 1; rw [one_mul] at h1 h2; exact ⟨h1, h2⟩
/-- Prepending `p ^ D.pHeight p` empty columns preserves strict `p`-monotonicity even when `D` is
empty. -/
theorem IsStrictlyPMonotone.padLeft_pow_pHeight_isStrictlyPMonotone {n p : ℕ}
    {D : FerrersDiagram n} (hp : p.Prime) (hD : D.IsStrictlyPMonotone p) :
    (D.padLeft (p ^ D.pHeight p)).IsStrictlyPMonotone p := by
  have h1 := hD.padLeft_mul_pow_pHeight hp 1; rwa [one_mul] at h1
/-- Erratum witness for `lem:s-monotone_embed`: `empty 1` is strictly `2`-monotone of `2`-height
`0`, yet `padLeft (2 ^ 0)` gives `empty 2` of `2`-height `1 ≠ 0`. -/
theorem padLeft_empty_pHeight_ne :
    (empty 1).IsStrictlyPMonotone 2 ∧ (empty 1).pHeight 2 = 0 ∧
      ((empty 1).padLeft (2 ^ (empty 1).pHeight 2)).pHeight 2 = 1 := by
  have h0 : (empty 1).pHeight 2 = 0 := by
    by_contra hne
    have hle := Nat.le_of_dvd Nat.zero_lt_one ((empty 1).hasBlockScale_pow_pHeight 2).2.1
    have hge := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hne))
    omega
  refine ⟨(isStrictlyMonotone_empty 1).isStrictlyPMonotone Nat.prime_two, h0, ?_⟩
  rw [h0, pow_zero, padLeft_empty]; change (empty 2).pHeight 2 = 1
  have hge := (empty 2).le_pHeight_of_hasBlockScale (k := 1) Nat.prime_two (by omega)
    ⟨by omega, by omega, fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  have hle : (empty 2).pHeight 2 ≤ 1 := by
    by_contra hgt
    have h1 := Nat.le_of_dvd (by omega) ((empty 2).hasBlockScale_pow_pHeight 2).2.1
    have h2 : 4 ≤ 2 ^ (empty 2).pHeight 2 :=
      (show 4 = 2 ^ 2 from rfl).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  omega

end FerrersDiagram
end RankMetric
