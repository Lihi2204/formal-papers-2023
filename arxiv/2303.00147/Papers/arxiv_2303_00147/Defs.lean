module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Core Definitions for Non-Crossing Paths, Surrounding Polygons, and Point-Set Parameters

Defines the geometric and combinatorial objects of David Eppstein's paper
*"Non-crossing Hamiltonian Paths and Cycles in Output-Polynomial Time"* (`arXiv:2303.00147`) on
canonical `Mathlib` and `TauCeti` carriers (`EuclideanSpace ℝ (Fin 2)`, `Polygon`,
`Polygon.IsSimple`, `TauCeti.filledHull`, `segment`, `convexHull`, `Set.extremePoints`,
and `Collinear`).

## Main definitions

* `toComplex`: canonical linear isometry `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`.
* `orient2D`: signed area determinant of three planar points.
* `SegmentsNoncrossing`, `IsNoncrossingPathSeq`, `NoncrossingPath`, `numNoncrossingPaths`
  ($\#\mathrm{path}(S)$), `IsHamiltonianPathSeq`, `NoncrossingHamPath`,
  `numNoncrossingHamPaths` ($\#\mathrm{ham}(S)$).
* `polyOfList`, `polygonFilledHull`, `IsSimplePolygonSeq`, `IsSurroundingPolygonSeq`,
  `IsPolygonalizationSeq`, `SurroundingPolygon`, `numSurroundingPolygons`
  ($\#\mathrm{surround}(S)$), `Polygonalization`, `numPolygonalizations` ($\#\mathrm{poly}(S)$).
* `offline` ($\mathrm{offline}(S)$), `inhull` ($\mathrm{inhull}(S)$), `hullVertices`,
  `hullBoundaryPoints`, `interiorPoints`.
* `IsVisibleVertex`, `IsVisibleVertexPath`, `IsMaximalVisibleVertexPath`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Planar Point Carrier, Complex Isometry, and Orientation Determinant -/

/-- Canonical linear isometry identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
noncomputable def toComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun p := ⟨p 0, p 1⟩
  map_add' p q := by apply Complex.ext <;> simp
  map_smul' c p := by apply Complex.ext <;> simp
  invFun z := !₂[z.re, z.im]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  norm_map' p := by
    rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, pow_two]

/-- Real part of `toComplex p` is `p 0`. -/
@[simp]
theorem toComplex_re (p : EuclideanSpace ℝ (Fin 2)) : (toComplex p).re = p 0 := by rfl

/-- Imaginary part of `toComplex p` is `p 1`. -/
@[simp]
theorem toComplex_im (p : EuclideanSpace ℝ (Fin 2)) : (toComplex p).im = p 1 := by rfl

/-- First coordinate of `toComplex.symm z` is `z.re`. -/
@[simp]
theorem toComplex_symm_zero (z : ℂ) : toComplex.symm z 0 = z.re := by
  change (!₂[z.re, z.im] : EuclideanSpace ℝ (Fin 2)) 0 = z.re
  simp

/-- Second coordinate of `toComplex.symm z` is `z.im`. -/
@[simp]
theorem toComplex_symm_one (z : ℂ) : toComplex.symm z 1 = z.im := by
  change (!₂[z.re, z.im] : EuclideanSpace ℝ (Fin 2)) 1 = z.im
  simp

/-- Twice the signed area of the oriented triangle `(a, b, c)` in `EuclideanSpace ℝ (Fin 2)`. -/
def orient2D (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Coordinate formula for `orient2D`. -/
theorem orient2D_eq (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2D a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by rfl

/-- Cyclic invariance of `orient2D`. -/
theorem orient2D_cyclic (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2D b c a = orient2D a b c := by
  unfold orient2D; ring

/-- Antisymmetry of `orient2D` under swapping the last two vertices. -/
theorem orient2D_swap_bc (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2D a c b = -orient2D a b c := by
  unfold orient2D; ring

/-- Antisymmetry of `orient2D` under swapping the first two vertices. -/
theorem orient2D_swap_ab (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2D b a c = -orient2D a b c := by
  unfold orient2D; ring

/-- `orient2D` vanishes when the first two points coincide. -/
@[simp]
theorem orient2D_self_left (a c : EuclideanSpace ℝ (Fin 2)) : orient2D a a c = 0 := by
  unfold orient2D; ring

/-- `orient2D` vanishes when the last two points coincide. -/
@[simp]
theorem orient2D_self_right (a b : EuclideanSpace ℝ (Fin 2)) : orient2D a b b = 0 := by
  unfold orient2D; ring

/-- `orient2D` vanishes when the first and third points coincide. -/
@[simp]
theorem orient2D_self_outer (a b : EuclideanSpace ℝ (Fin 2)) : orient2D a b a = 0 := by
  unfold orient2D; ring

/-- Translation invariance of `orient2D`. -/
theorem orient2D_add_right (a b c v : EuclideanSpace ℝ (Fin 2)) :
    orient2D (a + v) (b + v) (c + v) = orient2D a b c := by
  unfold orient2D
  simp only [PiLp.add_apply]
  ring

/-- `orient2D` is affine in its third argument. -/
theorem orient2D_lineMap_right (a b c d : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    orient2D a b (AffineMap.lineMap c d t) =
      (1 - t) * orient2D a b c + t * orient2D a b d := by
  unfold orient2D
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma finite_nodup_lists_subset {α : Type*} (S : Finset α) :
    Finite {l : List α // l.Nodup ∧ ∀ x ∈ l, x ∈ S} := by
  classical
  let f : {l : List α // l.Nodup ∧ ∀ x ∈ l, x ∈ S} → (Fin S.card → Option {x // x ∈ S}) :=
    fun ⟨l, hnodup, hmem⟩ i ↦
      if hi : i.1 < l.length then some ⟨l[i.1], hmem _ (List.getElem_mem hi)⟩ else none
  refine Finite.of_injective f ?_
  rintro ⟨l₁, hn₁, hm₁⟩ ⟨l₂, hn₂, hm₂⟩ heq
  apply Subtype.ext
  have hlen₁ : l₁.length ≤ S.card := by
    have hsub : l₁.toFinset ⊆ S := fun x hx ↦ hm₁ x (List.mem_toFinset.mp hx)
    simpa [List.toFinset_card_of_nodup hn₁] using Finset.card_le_card hsub
  have hlen₂ : l₂.length ≤ S.card := by
    have hsub : l₂.toFinset ⊆ S := fun x hx ↦ hm₂ x (List.mem_toFinset.mp hx)
    simpa [List.toFinset_card_of_nodup hn₂] using Finset.card_le_card hsub
  have hlen : l₁.length = l₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hi : l₁.length < S.card := lt_of_lt_of_le hlt hlen₂
      have hcon := congrFun heq ⟨l₁.length, hi⟩
      simp [f, hlt] at hcon
    · have hi : l₂.length < S.card := lt_of_lt_of_le hlt hlen₁
      have hcon := congrFun heq ⟨l₂.length, hi⟩
      simp [f, hlt] at hcon
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hi : i < S.card := lt_of_lt_of_le hi₁ hlen₁
  have hcon := congrFun heq ⟨i, hi⟩
  simp only [f, hi₁, hi₂, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hcon
  exact hcon

/-! ### 2. Non-Crossing Paths and Hamiltonian Paths (Section 2, Definition 1) -/

/-- Two closed segments in `EuclideanSpace ℝ (Fin 2)` are *non-crossing* if every point in their
intersection is a shared endpoint of both segments. -/
def SegmentsNoncrossing (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ ⊆ {u₁, v₁} ∩ {u₂, v₂}

/-- Characterization of `SegmentsNoncrossing`. -/
theorem segmentsNoncrossing_iff {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)} :
    SegmentsNoncrossing u₁ v₁ u₂ v₂ ↔
      segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ ⊆ {u₁, v₁} ∩ {u₂, v₂} := Iff.rfl

/-- Symmetry of `SegmentsNoncrossing`. -/
theorem SegmentsNoncrossing.symm {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) : SegmentsNoncrossing u₂ v₂ u₁ v₁ := by
  unfold SegmentsNoncrossing at h ⊢
  rw [Set.inter_comm, Set.inter_comm {u₂, v₂}]
  exact h

/-- Swapping endpoints of the first segment preserves `SegmentsNoncrossing`. -/
theorem SegmentsNoncrossing.swap_left {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) : SegmentsNoncrossing v₁ u₁ u₂ v₂ := by
  unfold SegmentsNoncrossing at h ⊢
  have hpair : ({v₁, u₁} : Set (EuclideanSpace ℝ (Fin 2))) = {u₁, v₁} := by
    ext x; simp [or_comm]
  rw [segment_symm, hpair]
  exact h

/-- Swapping endpoints of the second segment preserves `SegmentsNoncrossing`. -/
theorem SegmentsNoncrossing.swap_right {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) : SegmentsNoncrossing u₁ v₁ v₂ u₂ :=
  h.symm.swap_left.symm

/-- A list `l` of points is a *non-crossing path sequence* in `S` if its vertices are distinct
elements of `S`, no open edge segment passes through any point of `S`, and any two distinct edges
are non-crossing (`SegmentsNoncrossing`). Includes the empty sequence and one-vertex sequences. -/
def IsNoncrossingPathSeq (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (l : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  l.Nodup ∧
  (∀ p ∈ l, p ∈ S) ∧
  (∀ (i : ℕ) (hi : i + 1 < l.length),
    Disjoint (openSegment ℝ l[i] l[i + 1]) (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
  (∀ (i j : ℕ) (hi : i + 1 < l.length) (hj : j + 1 < l.length),
    i ≠ j → SegmentsNoncrossing l[i] l[i + 1] l[j] l[j + 1])

/-- Characterization of `IsNoncrossingPathSeq`. -/
theorem isNoncrossingPathSeq_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} :
    IsNoncrossingPathSeq S l ↔
      l.Nodup ∧
      (∀ p ∈ l, p ∈ S) ∧
      (∀ (i : ℕ) (hi : i + 1 < l.length),
        Disjoint (openSegment ℝ l[i] l[i + 1]) (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ (i j : ℕ) (hi : i + 1 < l.length) (hj : j + 1 < l.length),
        i ≠ j → SegmentsNoncrossing l[i] l[i + 1] l[j] l[j + 1]) := Iff.rfl

/-- The empty sequence is a non-crossing path sequence. -/
theorem isNoncrossingPathSeq_nil (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsNoncrossingPathSeq S [] :=
  ⟨List.nodup_nil, fun _ h ↦ by simp at h, fun _ hi ↦ by simp at hi,
    fun _ _ hi ↦ by simp at hi⟩

/-- A singleton sequence `[p]` with `p ∈ S` is a non-crossing path sequence. -/
theorem isNoncrossingPathSeq_singleton {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) :
    IsNoncrossingPathSeq S [p] := by
  refine ⟨List.nodup_singleton p, ?_, fun i hi ↦ ?_, fun i _ hi ↦ ?_⟩
  · intro q hq
    simp only [List.mem_singleton] at hq
    exact hq ▸ hp
  · simp at hi
  · simp at hi

/-- Reversing a non-crossing path sequence produces a non-crossing path sequence. -/
theorem IsNoncrossingPathSeq.reverse {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (h : IsNoncrossingPathSeq S l) :
    IsNoncrossingPathSeq S l.reverse := by
  rcases h with ⟨hnodup, hmem, hopen, hnc⟩
  refine ⟨List.nodup_reverse.mpr hnodup, fun p hp ↦ hmem p (List.mem_reverse.mp hp), ?_, ?_⟩
  · intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have heq : openSegment ℝ l[l.length - 1 - i] l[l.length - 1 - (i + 1)] =
        openSegment ℝ l[l.length - 1 - (i + 1)] l[l.length - 1 - (i + 1) + 1] := by
      rw [openSegment_symm]
      congr 2
      omega
    rw [heq]
    exact hopen (l.length - 1 - (i + 1)) (by omega)
  · intro i j hi hj hij
    rw [List.length_reverse] at hi hj
    rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
    let i' := l.length - 1 - (i + 1)
    let j' := l.length - 1 - (j + 1)
    have hi' : i' + 1 < l.length := by omega
    have hj' : j' + 1 < l.length := by omega
    have hne' : i' ≠ j' := by omega
    have h1 : l[l.length - 1 - i]'(by omega) = l[i' + 1]'hi' := by congr 1; omega
    have h2 : l[l.length - 1 - j]'(by omega) = l[j' + 1]'hj' := by congr 1; omega
    rw [h1, h2]
    exact (hnc i' j' hi' hj' hne').swap_left.swap_right

/-- Any prefix of a non-crossing path sequence is a non-crossing path sequence. -/
theorem IsNoncrossingPathSeq.take {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (h : IsNoncrossingPathSeq S l) (k : ℕ) :
    IsNoncrossingPathSeq S (l.take k) := by
  rcases h with ⟨hnodup, hmem, hopen, hnc⟩
  refine ⟨hnodup.sublist (List.take_sublist k l),
    fun p hp ↦ hmem p (List.mem_of_mem_take hp), ?_, ?_⟩
  · intro i hi
    have hi' : i + 1 < l.length := by simp only [List.length_take] at hi; omega
    simpa [List.getElem_take] using hopen i hi'
  · intro i j hi hj hij
    have hi' : i + 1 < l.length := by simp only [List.length_take] at hi; omega
    have hj' : j + 1 < l.length := by simp only [List.length_take] at hj; omega
    simpa [List.getElem_take] using hnc i j hi' hj' hij

/-- Removing the last vertex of a non-crossing path sequence yields a non-crossing path sequence. -/
theorem IsNoncrossingPathSeq.dropLast {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (h : IsNoncrossingPathSeq S l) :
    IsNoncrossingPathSeq S l.dropLast := by
  rw [List.dropLast_eq_take]
  exact h.take (l.length - 1)

/-- The equivalence relation identifying a path sequence with its reversal. -/
def PathSeqEquiv {S : Finset (EuclideanSpace ℝ (Fin 2))} :
    {l : List (EuclideanSpace ℝ (Fin 2)) // l ≠ [] ∧ IsNoncrossingPathSeq S l} →
    {l : List (EuclideanSpace ℝ (Fin 2)) // l ≠ [] ∧ IsNoncrossingPathSeq S l} → Prop :=
  fun a b ↦ a.1 = b.1 ∨ a.1 = b.1.reverse

/-- `PathSeqEquiv` is an equivalence relation. -/
theorem equivalence_pathSeqEquiv (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Equivalence (@PathSeqEquiv S) where
  refl _ := Or.inl rfl
  symm := by
    rintro ⟨a, _⟩ ⟨b, _⟩ (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (show b = a.reverse by dsimp only at h; rw [h, List.reverse_reverse])
  trans := by
    rintro ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ (hab | hab) (hbc | hbc)
    · exact Or.inl (hab.trans hbc)
    · exact Or.inr (hab.trans hbc)
    · exact Or.inr (show a = c.reverse by dsimp only at hab hbc; rw [hab, hbc])
    · exact Or.inl (show a = c by dsimp only at hab hbc; rw [hab, hbc, List.reverse_reverse])

/-- Setoid on nonempty non-crossing path sequences identifying reversals. -/
def pathSeqSetoid (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Setoid {l : List (EuclideanSpace ℝ (Fin 2)) // l ≠ [] ∧ IsNoncrossingPathSeq S l} :=
  ⟨PathSeqEquiv, equivalence_pathSeqEquiv S⟩

/-- An undirected *non-crossing path* in a finite point set `S`: a nonempty non-crossing path
sequence modulo reversal. Single-vertex sequences count as paths of length zero. -/
def NoncrossingPath (S : Finset (EuclideanSpace ℝ (Fin 2))) : Type :=
  Quotient (pathSeqSetoid S)

/-- A non-crossing path sequence is *Hamiltonian* in `S` if it is nonempty and visits every
point of `S` (equivalently `l.length = S.card`). -/
def IsHamiltonianPathSeq (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (l : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  l ≠ [] ∧ IsNoncrossingPathSeq S l ∧ l.length = S.card

/-- Characterization of `IsHamiltonianPathSeq`. -/
theorem isHamiltonianPathSeq_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} :
    IsHamiltonianPathSeq S l ↔ l ≠ [] ∧ IsNoncrossingPathSeq S l ∧ l.length = S.card := Iff.rfl

/-- Constructor for `NoncrossingPath S` from a nonempty non-crossing path sequence. -/
def NoncrossingPath.mk {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (l : List (EuclideanSpace ℝ (Fin 2))) (hne : l ≠ []) (h : IsNoncrossingPathSeq S l) :
    NoncrossingPath S :=
  Quotient.mk (pathSeqSetoid S) ⟨l, hne, h⟩

/-- Two sequences represent the same `NoncrossingPath S` iff they are equal or reversals. -/
theorem NoncrossingPath.mk_eq_mk_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l₁ l₂ : List (EuclideanSpace ℝ (Fin 2))} (hne₁ : l₁ ≠ []) (h₁ : IsNoncrossingPathSeq S l₁)
    (hne₂ : l₂ ≠ []) (h₂ : IsNoncrossingPathSeq S l₂) :
    NoncrossingPath.mk l₁ hne₁ h₁ = NoncrossingPath.mk l₂ hne₂ h₂ ↔
      l₁ = l₂ ∨ l₁ = l₂.reverse := by
  unfold NoncrossingPath.mk
  exact Quotient.eq (r := pathSeqSetoid S)

/-- Induction principle for `NoncrossingPath S`. -/
theorem NoncrossingPath.ind {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {motive : NoncrossingPath S → Prop}
    (h : ∀ (l : List (EuclideanSpace ℝ (Fin 2))) (hne : l ≠ []) (hl : IsNoncrossingPathSeq S l),
      motive (NoncrossingPath.mk l hne hl))
    (P : NoncrossingPath S) : motive P :=
  Quotient.ind (fun x ↦ h x.1 x.2.1 x.2.2) P

/-- Every `NoncrossingPath S` is represented by some nonempty non-crossing path sequence. -/
theorem NoncrossingPath.exists_rep {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (P : NoncrossingPath S) :
    ∃ (l : List (EuclideanSpace ℝ (Fin 2))) (hne : l ≠ []) (hl : IsNoncrossingPathSeq S l),
      P = NoncrossingPath.mk l hne hl := by
  induction P using NoncrossingPath.ind with
  | h l hne hl => exact ⟨l, hne, hl, rfl⟩

/-- Lifting a reversal-invariant function to `NoncrossingPath S`. -/
def NoncrossingPath.lift {S : Finset (EuclideanSpace ℝ (Fin 2))} {α : Sort*}
    (f : ∀ (l : List (EuclideanSpace ℝ (Fin 2))), l ≠ [] → IsNoncrossingPathSeq S l → α)
    (h : ∀ l₁ hne₁ hl₁ l₂ hne₂ hl₂, (l₁ = l₂ ∨ l₁ = l₂.reverse) →
      f l₁ hne₁ hl₁ = f l₂ hne₂ hl₂)
    (P : NoncrossingPath S) : α :=
  Quotient.liftOn P (fun x ↦ f x.1 x.2.1 x.2.2)
    (fun a b hab ↦ h a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 hab)

/-- Evaluation of `NoncrossingPath.lift` on `NoncrossingPath.mk`. -/
@[simp]
theorem NoncrossingPath.lift_mk {S : Finset (EuclideanSpace ℝ (Fin 2))} {α : Sort*}
    (f : ∀ (l : List (EuclideanSpace ℝ (Fin 2))), l ≠ [] → IsNoncrossingPathSeq S l → α)
    (h : ∀ l₁ hne₁ hl₁ l₂ hne₂ hl₂, (l₁ = l₂ ∨ l₁ = l₂.reverse) →
      f l₁ hne₁ hl₁ = f l₂ hne₂ hl₂)
    (l : List (EuclideanSpace ℝ (Fin 2))) (hne : l ≠ []) (hl : IsNoncrossingPathSeq S l) :
    NoncrossingPath.lift f h (NoncrossingPath.mk l hne hl) = f l hne hl := by
  unfold NoncrossingPath.lift NoncrossingPath.mk
  rfl

/-- Length of a non-crossing path (well-defined under reversal). -/
def NoncrossingPath.length {S : Finset (EuclideanSpace ℝ (Fin 2))} (P : NoncrossingPath S) : ℕ :=
  Quotient.liftOn P (fun l ↦ l.1.length) (by
    rintro ⟨a, _⟩ ⟨b, _⟩ (h | h)
    · exact congrArg List.length h
    · change a.length = b.length
      dsimp only at h
      rw [h, List.length_reverse])

/-- Length of `NoncrossingPath.mk l` is `l.length`. -/
@[simp]
theorem NoncrossingPath.length_mk {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (l : List (EuclideanSpace ℝ (Fin 2))) (hne : l ≠ []) (h : IsNoncrossingPathSeq S l) :
    (NoncrossingPath.mk l hne h).length = l.length := by rfl

/-- An undirected *non-crossing Hamiltonian path* in `S`. -/
abbrev NoncrossingHamPath (S : Finset (EuclideanSpace ℝ (Fin 2))) : Type :=
  {P : NoncrossingPath S // P.length = S.card}

/-- Constructor for `NoncrossingHamPath S` from a Hamiltonian path sequence. -/
def NoncrossingHamPath.mk {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (l : List (EuclideanSpace ℝ (Fin 2))) (h : IsHamiltonianPathSeq S l) :
    NoncrossingHamPath S :=
  ⟨NoncrossingPath.mk l h.1 h.2.1, (NoncrossingPath.length_mk l h.1 h.2.1).trans h.2.2⟩

/-- Two Hamiltonian path sequences represent the same `NoncrossingHamPath S` iff they are equal or
reversals. -/
theorem NoncrossingHamPath.mk_eq_mk_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l₁ l₂ : List (EuclideanSpace ℝ (Fin 2))}
    (h₁ : IsHamiltonianPathSeq S l₁) (h₂ : IsHamiltonianPathSeq S l₂) :
    NoncrossingHamPath.mk l₁ h₁ = NoncrossingHamPath.mk l₂ h₂ ↔
      l₁ = l₂ ∨ l₁ = l₂.reverse := by
  unfold NoncrossingHamPath.mk
  rw [Subtype.mk.injEq, NoncrossingPath.mk_eq_mk_iff]

/-- Every `Nodup` list of elements of a finite set `S` is finite in number, so the subtype of
non-crossing path sequences is finite. -/
theorem finite_noncrossingPathSeq (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finite {l : List (EuclideanSpace ℝ (Fin 2)) // IsNoncrossingPathSeq S l} := by
  have := finite_nodup_lists_subset S
  refine Finite.of_injective (fun x ↦ (⟨x.1, x.2.1, x.2.2.1⟩ :
      {l : List (EuclideanSpace ℝ (Fin 2)) // l.Nodup ∧ ∀ p ∈ l, p ∈ S})) ?_
  rintro ⟨a, _⟩ ⟨b, _⟩ h
  exact Subtype.ext (by simpa using h)

instance instFiniteNoncrossingPath (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finite (NoncrossingPath S) := by
  have := finite_noncrossingPathSeq S
  have : Finite {l : List (EuclideanSpace ℝ (Fin 2)) // l ≠ [] ∧ IsNoncrossingPathSeq S l} :=
    Finite.of_injective
      (fun x ↦ (⟨x.1, x.2.2⟩ : {l : List (EuclideanSpace ℝ (Fin 2)) // IsNoncrossingPathSeq S l}))
      (fun ⟨a, _⟩ ⟨b, _⟩ h ↦ Subtype.ext (by simpa using h))
  exact Quotient.finite (pathSeqSetoid S)

instance instFiniteNoncrossingHamPath (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finite (NoncrossingHamPath S) :=
  Subtype.finite

/-- The number `#path(S)` of undirected non-crossing paths in `S`. -/
noncomputable def numNoncrossingPaths (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  Nat.card (NoncrossingPath S)

/-- Cardinality characterization of `numNoncrossingPaths`. -/
theorem numNoncrossingPaths_eq (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    numNoncrossingPaths S = Nat.card (NoncrossingPath S) := by rfl

/-- The number `#ham(S)` of undirected non-crossing Hamiltonian paths in `S`. -/
noncomputable def numNoncrossingHamPaths (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  Nat.card (NoncrossingHamPath S)

/-- Cardinality characterization of `numNoncrossingHamPaths`. -/
theorem numNoncrossingHamPaths_eq (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    numNoncrossingHamPaths S = Nat.card (NoncrossingHamPath S) := by rfl

/-- Every non-crossing Hamiltonian path is a non-crossing path, so `#ham(S) ≤ #path(S)`. -/
theorem numNoncrossingHamPaths_le_numNoncrossingPaths (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    numNoncrossingHamPaths S ≤ numNoncrossingPaths S := by
  unfold numNoncrossingHamPaths numNoncrossingPaths
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-! ### 3. Surrounding Polygons and Polygonalizations (Section 2, Definition 2) -/

/-- The `Polygon` in `EuclideanSpace ℝ (Fin 2)` whose vertices are the entries of `l`. -/
def polyOfList (l : List (EuclideanSpace ℝ (Fin 2))) :
    Polygon (EuclideanSpace ℝ (Fin 2)) l.length :=
  ⟨fun i ↦ l[i.1]⟩

/-- Vertex lookup in `polyOfList`. -/
@[simp]
theorem polyOfList_apply (l : List (EuclideanSpace ℝ (Fin 2))) (i : Fin l.length) :
    polyOfList l i = l[i.1] := by rfl

/-- The closed interior (Jordan filled hull) of the polygon `polyOfList l` in
`EuclideanSpace ℝ (Fin 2)`, transported via `toComplex` from `TauCeti.filledHull`. -/
noncomputable def polygonFilledHull (l : List (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  toComplex ⁻¹' TauCeti.filledHull (toComplex '' (polyOfList l).boundary ℝ)

/-- Characterization of membership in `polygonFilledHull`. -/
theorem mem_polygonFilledHull_iff {l : List (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ polygonFilledHull l ↔
      toComplex p ∈ TauCeti.filledHull (toComplex '' (polyOfList l).boundary ℝ) := Iff.rfl

/-- A cyclic vertex list `l` defines a *simple polygon* (planar straight-line cycle) on `S` if
it has at least `3` distinct vertices in `S`, `polyOfList l` is simple in the `TauCeti` sense, and
no open edge segment contains any point of `S`. -/
def IsSimplePolygonSeq (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (l : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  3 ≤ l.length ∧
  l.Nodup ∧
  (∀ p ∈ l, p ∈ S) ∧
  (polyOfList l).IsSimple ℝ ∧
  (∀ i : Fin l.length,
    Disjoint (openSegment ℝ (polyOfList l i) (polyOfList l (finRotate l.length i)))
      (S : Set (EuclideanSpace ℝ (Fin 2))))

/-- Characterization of `IsSimplePolygonSeq`. -/
theorem isSimplePolygonSeq_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} :
    IsSimplePolygonSeq S l ↔
      3 ≤ l.length ∧ l.Nodup ∧ (∀ p ∈ l, p ∈ S) ∧ (polyOfList l).IsSimple ℝ ∧
      (∀ i : Fin l.length,
        Disjoint (openSegment ℝ (polyOfList l i) (polyOfList l (finRotate l.length i)))
          (S : Set (EuclideanSpace ℝ (Fin 2)))) := Iff.rfl

/-- A cyclic vertex list `l` defines a *surrounding polygon* of `S` if it is a simple polygon on
`S` whose closed Jordan interior `polygonFilledHull l` contains all points of `S`. -/
def IsSurroundingPolygonSeq (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (l : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsSimplePolygonSeq S l ∧ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polygonFilledHull l

/-- Characterization of `IsSurroundingPolygonSeq`. -/
theorem isSurroundingPolygonSeq_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} :
    IsSurroundingPolygonSeq S l ↔
      IsSimplePolygonSeq S l ∧ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polygonFilledHull l :=
  Iff.rfl

/-- A cyclic vertex list `l` defines a *polygonalization* (non-crossing Hamiltonian cycle) of `S`
if it is a surrounding polygon of `S` using all points of `S`. -/
def IsPolygonalizationSeq (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (l : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsSurroundingPolygonSeq S l ∧ l.length = S.card

/-- Characterization of `IsPolygonalizationSeq`. -/
theorem isPolygonalizationSeq_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} :
    IsPolygonalizationSeq S l ↔ IsSurroundingPolygonSeq S l ∧ l.length = S.card := Iff.rfl

/-- Equivalence relation on cyclic vertex lists identifying rotations and reversals. -/
def CycleSeqEquiv {S : Finset (EuclideanSpace ℝ (Fin 2))} :
    {l : List (EuclideanSpace ℝ (Fin 2)) // IsSurroundingPolygonSeq S l} →
    {l : List (EuclideanSpace ℝ (Fin 2)) // IsSurroundingPolygonSeq S l} → Prop :=
  fun a b ↦ a.1.IsRotated b.1 ∨ a.1.IsRotated b.1.reverse

/-- `CycleSeqEquiv` is an equivalence relation. -/
theorem equivalence_cycleSeqEquiv (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Equivalence (@CycleSeqEquiv S) where
  refl _ := Or.inl (List.IsRotated.refl _)
  symm := by
    rintro ⟨a, _⟩ ⟨b, _⟩ (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (List.isRotated_reverse_iff.mp (by simpa using h.symm))
  trans := by
    rintro ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ (hab | hab) (hbc | hbc)
    · exact Or.inl (hab.trans hbc)
    · exact Or.inr (hab.trans hbc)
    · exact Or.inr (hab.trans (List.isRotated_reverse_iff.mpr hbc))
    · exact Or.inl (hab.trans (by simpa using List.isRotated_reverse_iff.mpr hbc))

/-- Setoid on surrounding-polygon sequences identifying cyclic rotations and reversals. -/
def cycleSeqSetoid (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Setoid {l : List (EuclideanSpace ℝ (Fin 2)) // IsSurroundingPolygonSeq S l} :=
  ⟨CycleSeqEquiv, equivalence_cycleSeqEquiv S⟩

/-- An undirected *surrounding polygon* of `S`: a surrounding-polygon vertex sequence modulo
cyclic rotation and reversal. -/
def SurroundingPolygon (S : Finset (EuclideanSpace ℝ (Fin 2))) : Type :=
  Quotient (cycleSeqSetoid S)

/-- Constructor for `SurroundingPolygon S` from a surrounding-polygon sequence. -/
def SurroundingPolygon.mk {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (l : List (EuclideanSpace ℝ (Fin 2))) (h : IsSurroundingPolygonSeq S l) :
    SurroundingPolygon S :=
  Quotient.mk (cycleSeqSetoid S) ⟨l, h⟩

/-- Two surrounding-polygon sequences represent the same `SurroundingPolygon S` iff one is a
cyclic rotation of the other or its reversal. -/
theorem SurroundingPolygon.mk_eq_mk_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l₁ l₂ : List (EuclideanSpace ℝ (Fin 2))}
    (h₁ : IsSurroundingPolygonSeq S l₁) (h₂ : IsSurroundingPolygonSeq S l₂) :
    SurroundingPolygon.mk l₁ h₁ = SurroundingPolygon.mk l₂ h₂ ↔
      l₁.IsRotated l₂ ∨ l₁.IsRotated l₂.reverse := by
  unfold SurroundingPolygon.mk
  exact Quotient.eq (r := cycleSeqSetoid S)

/-- Induction principle for `SurroundingPolygon S`. -/
theorem SurroundingPolygon.ind {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {motive : SurroundingPolygon S → Prop}
    (h : ∀ (l : List (EuclideanSpace ℝ (Fin 2))) (hl : IsSurroundingPolygonSeq S l),
      motive (SurroundingPolygon.mk l hl))
    (P : SurroundingPolygon S) : motive P :=
  Quotient.ind (fun x ↦ h x.1 x.2) P

/-- Every `SurroundingPolygon S` is represented by some surrounding-polygon sequence. -/
theorem SurroundingPolygon.exists_rep {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (P : SurroundingPolygon S) :
    ∃ (l : List (EuclideanSpace ℝ (Fin 2))) (hl : IsSurroundingPolygonSeq S l),
      P = SurroundingPolygon.mk l hl := by
  induction P using SurroundingPolygon.ind with
  | h l hl => exact ⟨l, hl, rfl⟩

/-- Lifting a rotation-and-reversal-invariant function to `SurroundingPolygon S`. -/
def SurroundingPolygon.lift {S : Finset (EuclideanSpace ℝ (Fin 2))} {α : Sort*}
    (f : ∀ (l : List (EuclideanSpace ℝ (Fin 2))), IsSurroundingPolygonSeq S l → α)
    (h : ∀ l₁ hl₁ l₂ hl₂, (l₁.IsRotated l₂ ∨ l₁.IsRotated l₂.reverse) →
      f l₁ hl₁ = f l₂ hl₂)
    (P : SurroundingPolygon S) : α :=
  Quotient.liftOn P (fun x ↦ f x.1 x.2) (fun a b hab ↦ h a.1 a.2 b.1 b.2 hab)

/-- Evaluation of `SurroundingPolygon.lift` on `SurroundingPolygon.mk`. -/
@[simp]
theorem SurroundingPolygon.lift_mk {S : Finset (EuclideanSpace ℝ (Fin 2))} {α : Sort*}
    (f : ∀ (l : List (EuclideanSpace ℝ (Fin 2))), IsSurroundingPolygonSeq S l → α)
    (h : ∀ l₁ hl₁ l₂ hl₂, (l₁.IsRotated l₂ ∨ l₁.IsRotated l₂.reverse) →
      f l₁ hl₁ = f l₂ hl₂)
    (l : List (EuclideanSpace ℝ (Fin 2))) (hl : IsSurroundingPolygonSeq S l) :
    SurroundingPolygon.lift f h (SurroundingPolygon.mk l hl) = f l hl := by
  unfold SurroundingPolygon.lift SurroundingPolygon.mk
  rfl

/-- Vertex count of a surrounding polygon (invariant under rotation and reversal). -/
def SurroundingPolygon.length {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (P : SurroundingPolygon S) : ℕ :=
  Quotient.liftOn P (fun l ↦ l.1.length) (by
    rintro ⟨a, _⟩ ⟨b, _⟩ (h | h)
    · exact h.perm.length_eq
    · simpa using h.perm.length_eq)

/-- Vertex count of `SurroundingPolygon.mk l` is `l.length`. -/
@[simp]
theorem SurroundingPolygon.length_mk {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (l : List (EuclideanSpace ℝ (Fin 2))) (h : IsSurroundingPolygonSeq S l) :
    (SurroundingPolygon.mk l h).length = l.length := by rfl

/-- An undirected *polygonalization* (non-crossing Hamiltonian cycle) of `S`. -/
abbrev Polygonalization (S : Finset (EuclideanSpace ℝ (Fin 2))) : Type :=
  {P : SurroundingPolygon S // P.length = S.card}

/-- Constructor for `Polygonalization S` from a polygonalization sequence. -/
def Polygonalization.mk {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (l : List (EuclideanSpace ℝ (Fin 2))) (h : IsPolygonalizationSeq S l) :
    Polygonalization S :=
  ⟨SurroundingPolygon.mk l h.1, (SurroundingPolygon.length_mk l h.1).trans h.2⟩

/-- Equality characterization for `Polygonalization.mk`. -/
theorem Polygonalization.mk_eq_mk_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l₁ l₂ : List (EuclideanSpace ℝ (Fin 2))}
    (h₁ : IsPolygonalizationSeq S l₁) (h₂ : IsPolygonalizationSeq S l₂) :
    Polygonalization.mk l₁ h₁ = Polygonalization.mk l₂ h₂ ↔
      l₁.IsRotated l₂ ∨ l₁.IsRotated l₂.reverse := by
  unfold Polygonalization.mk
  rw [Subtype.mk.injEq, SurroundingPolygon.mk_eq_mk_iff]

/-- Every surrounding-polygon sequence is finite in number for a fixed finite point set `S`. -/
theorem finite_surroundingPolygonSeq (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finite {l : List (EuclideanSpace ℝ (Fin 2)) // IsSurroundingPolygonSeq S l} := by
  have := finite_nodup_lists_subset S
  refine Finite.of_injective (fun x ↦ (⟨x.1, x.2.1.2.1, x.2.1.2.2.1⟩ :
      {l : List (EuclideanSpace ℝ (Fin 2)) // l.Nodup ∧ ∀ p ∈ l, p ∈ S})) ?_
  rintro ⟨a, _⟩ ⟨b, _⟩ h
  exact Subtype.ext (by simpa using h)

instance instFiniteSurroundingPolygon (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finite (SurroundingPolygon S) := by
  have := finite_surroundingPolygonSeq S
  exact Quotient.finite (cycleSeqSetoid S)

instance instFinitePolygonalization (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finite (Polygonalization S) :=
  Subtype.finite

/-- The number `#surround(S)` of undirected surrounding polygons of `S`. -/
noncomputable def numSurroundingPolygons (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  Nat.card (SurroundingPolygon S)

/-- Cardinality characterization of `numSurroundingPolygons`. -/
theorem numSurroundingPolygons_eq (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    numSurroundingPolygons S = Nat.card (SurroundingPolygon S) := by rfl

/-- The number `#poly(S)` of undirected polygonalizations of `S`. -/
noncomputable def numPolygonalizations (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  Nat.card (Polygonalization S)

/-- Cardinality characterization of `numPolygonalizations`. -/
theorem numPolygonalizations_eq (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    numPolygonalizations S = Nat.card (Polygonalization S) := by rfl

/-- Every polygonalization is a surrounding polygon, so `#poly(S) ≤ #surround(S)`. -/
theorem numPolygonalizations_le_numSurroundingPolygons (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    numPolygonalizations S ≤ numSurroundingPolygons S := by
  unfold numPolygonalizations numSurroundingPolygons
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- For a simple polygon `l`, its complex image boundary `toComplex '' (polyOfList l).boundary ℝ`
is a Jordan curve in `ℂ`. -/
theorem isJordanCurve_polyOfList_boundary {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (hl : IsSimplePolygonSeq S l) :
    TauCeti.IsJordanCurve (toComplex '' (polyOfList l).boundary ℝ) := by
  have : NeZero l.length := ⟨by have := hl.1; omega⟩
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℂ := toComplex.toLinearEquiv.toAffineEquiv.toAffineMap
  let polyC : Polygon ℂ l.length := (polyOfList l).map f
  have hsimpC : polyC.IsSimple ℝ := hl.2.2.2.1.map toComplex.injective
  let sp : TauCeti.SimplePolygon ℝ ℂ := ⟨l.length, polyC, hsimpC⟩
  have hemb : Topology.IsClosedEmbedding sp.realize := sp.isClosedEmbedding_realize
  have himgSeg : ∀ a b : EuclideanSpace ℝ (Fin 2),
      f '' affineSegment ℝ a b = affineSegment ℝ (f a) (f b) := by
    intro a b
    ext z
    simp only [Set.mem_image, affineSegment]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, by rw [← AffineMap.apply_lineMap]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨AffineMap.lineMap a b t, ⟨t, ht, rfl⟩, AffineMap.apply_lineMap f a b t⟩
  have hrange : Set.range sp.realize = toComplex '' (polyOfList l).boundary ℝ := by
    rw [sp.range_realize]
    change ((polyOfList l).map f).boundary ℝ = toComplex '' (polyOfList l).boundary ℝ
    ext z
    simp only [Polygon.boundary, Set.mem_iUnion, Polygon.edgeSet, Set.mem_image,
      Polygon.map_apply]
    constructor
    · rintro ⟨i, hz⟩
      rw [← himgSeg] at hz
      rcases hz with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨i, hx⟩, rfl⟩
    · rintro ⟨x, ⟨i, hx⟩, rfl⟩
      refine ⟨i, ?_⟩
      rw [← himgSeg]
      exact ⟨x, hx, rfl⟩
  rw [TauCeti.isJordanCurve_iff, ← hrange]
  exact ⟨(hemb.isEmbedding.toHomeomorph).symm⟩

/-- Every vertex of a polygon `l` lies in its `polygonFilledHull`. -/
theorem mem_polygonFilledHull_of_mem {l : List (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ l) : p ∈ polygonFilledHull l := by
  rw [polygonFilledHull, Set.mem_preimage]
  apply TauCeti.subset_filledHull
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  refine ⟨l[i], ?_, rfl⟩
  simp only [Polygon.boundary, Set.mem_iUnion]
  exact ⟨⟨i, hi⟩, left_mem_affineSegment ℝ _ _⟩

/-- Every Hamiltonian simple polygon automatically surrounds all of `S`. -/
theorem isPolygonalizationSeq_iff_isSimplePolygonSeq_and_length
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {l : List (EuclideanSpace ℝ (Fin 2))} :
    IsPolygonalizationSeq S l ↔ IsSimplePolygonSeq S l ∧ l.length = S.card := by
  constructor
  · exact fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩
  · rintro ⟨hsimp, hlen⟩
    refine ⟨⟨hsimp, ?_⟩, hlen⟩
    classical
    have hsub : l.toFinset ⊆ S := fun p hp ↦ hsimp.2.2.1 p (List.mem_toFinset.mp hp)
    have hcard : l.toFinset.card = S.card := by
      rw [List.toFinset_card_of_nodup hsimp.2.1, hlen]
    have heq : l.toFinset = S := Finset.eq_of_subset_of_card_le hsub hcard.ge
    intro p hp
    have hp' : p ∈ l := List.mem_toFinset.mp (heq.symm ▸ hp)
    exact mem_polygonFilledHull_of_mem hp'

/-! ### 4. Point-Set Parameters: `offline`, `inhull`, Hull Vertices, and Visible-Vertex Paths -/

/-- `offline S` ($\mathrm{offline}(S)$): the smallest number of points whose removal from `S` leaves
a collinear subset (Definition 3, Section 3). -/
noncomputable def offline (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ K ⊆ S, K.card = k ∧
    Collinear ℝ (((S \ K : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))))}

/-- There always exists a subset `K ⊆ S` of size `offline S` whose removal leaves a collinear
subset of `S`. -/
theorem exists_subset_card_offline (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ K ⊆ S, K.card = offline S ∧
      Collinear ℝ (((S \ K : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  have hne : {k : ℕ | ∃ K ⊆ S, K.card = k ∧
      Collinear ℝ (((S \ K : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))))}.Nonempty := by
    refine ⟨S.card, S, Finset.Subset.rfl, rfl, ?_⟩
    simpa using collinear_empty ℝ (EuclideanSpace ℝ (Fin 2))
  exact Nat.sInf_mem hne

/-- If removing `K ⊆ S` leaves a collinear set, then `offline S ≤ K.card`. -/
theorem offline_le_card_of_collinear {S K : Finset (EuclideanSpace ℝ (Fin 2))}
    (hKS : K ⊆ S)
    (hcol : Collinear ℝ (((S \ K : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))))) :
    offline S ≤ K.card := by
  classical
  exact Nat.sInf_le ⟨K, hKS, rfl, hcol⟩

/-- `offline S = 0` if and only if `S` is collinear. -/
theorem offline_eq_zero_iff (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    offline S = 0 ↔ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  constructor
  · intro h
    obtain ⟨K, _, hKcard, hcol⟩ := exists_subset_card_offline S
    rw [h, Finset.card_eq_zero] at hKcard
    subst hKcard
    simpa using hcol
  · intro hcol
    have hle : offline S ≤ (∅ : Finset (EuclideanSpace ℝ (Fin 2))).card :=
      offline_le_card_of_collinear (Finset.empty_subset S) (by simpa using hcol)
    exact Nat.eq_zero_of_le_zero hle

/-- Every point set has `offline S ≤ S.card`. -/
theorem offline_le_card (S : Finset (EuclideanSpace ℝ (Fin 2))) : offline S ≤ S.card :=
  offline_le_card_of_collinear (Finset.Subset.rfl : S ⊆ S)
    (by simpa using collinear_empty ℝ (EuclideanSpace ℝ (Fin 2)))

/-- The points of `S` strictly interior to its convex hull. -/
noncomputable def interiorPoints (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact S.filter (fun p ↦ p ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))

/-- The points of `S` on the boundary (frontier) of its convex hull (both corners and edge-interior
points). -/
noncomputable def hullBoundaryPoints (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact S.filter (fun p ↦ p ∈ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))

/-- `inhull S` ($\mathrm{inhull}(S)$): the number of points of `S` interior to the convex hull
of `S` (Definition 5, Section 4). -/
noncomputable def inhull (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (interiorPoints S).card

/-- Characterization of `inhull S` as the cardinality of `interiorPoints S`. -/
theorem inhull_eq_card_interiorPoints (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    inhull S = (interiorPoints S).card := by rfl

/-- `inhull S ≤ S.card`. -/
theorem inhull_le_card (S : Finset (EuclideanSpace ℝ (Fin 2))) : inhull S ≤ S.card := by
  classical
  unfold inhull interiorPoints
  exact Finset.card_filter_le _ _

/-- Membership in `interiorPoints S`. -/
theorem mem_interiorPoints_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ interiorPoints S ↔
      p ∈ S ∧ p ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  simp [interiorPoints]

/-- Membership in `hullBoundaryPoints S`. -/
theorem mem_hullBoundaryPoints_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ hullBoundaryPoints S ↔
      p ∈ S ∧ p ∈ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  simp [hullBoundaryPoints]

/-- `interiorPoints S` and `hullBoundaryPoints S` partition `S`. -/
theorem card_interiorPoints_add_card_hullBoundaryPoints (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (interiorPoints S).card + (hullBoundaryPoints S).card = S.card := by
  classical
  have hdisj : Disjoint (interiorPoints S) (hullBoundaryPoints S) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_interiorPoints_iff] at hp1
    rw [mem_hullBoundaryPoints_iff] at hp2
    exact hp2.2.2 hp1.2
  have hunion : interiorPoints S ∪ hullBoundaryPoints S = S := by
    ext p
    rw [Finset.mem_union, mem_interiorPoints_iff, mem_hullBoundaryPoints_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      by_cases hint : p ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
      · exact Or.inl ⟨hp, hint⟩
      · refine Or.inr ⟨hp, ?_, hint⟩
        exact subset_closure
          (subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) (Finset.mem_coe.mpr hp))
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- The vertices (extreme points) of the convex hull of `S`, excluding points interior to hull
edges (Definition 4, Section 3.2). -/
noncomputable def hullVertices (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact S.filter (fun p ↦ p ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ)

/-- Membership in `hullVertices S`. -/
theorem mem_hullVertices_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ hullVertices S ↔
      p ∈ S ∧ p ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ := by
  classical
  simp [hullVertices]

/-- Every extreme point of `convexHull ℝ S` lies in `S` (and hence in `hullVertices S`). -/
theorem extremePoints_convexHull_eq_hullVertices (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ =
      (hullVertices S : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext p
  rw [Finset.mem_coe, mem_hullVertices_iff]
  exact ⟨fun hp ↦ ⟨extremePoints_convexHull_subset hp, hp⟩, fun h ↦ h.2⟩

/-- A point `q` is a *visible vertex* of `S` from `p` if `p ∉ convexHull ℝ S`, `q` is a vertex of
the convex hull of `S`, and the open line segment `openSegment ℝ p q` is disjoint from
`convexHull ℝ S` (Definition 4, Section 3.2). -/
def IsVisibleVertex (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
  q ∈ hullVertices S ∧
  Disjoint (openSegment ℝ p q) (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))

/-- Characterization of `IsVisibleVertex`. -/
theorem isVisibleVertex_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} :
    IsVisibleVertex S p q ↔
      p ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
      q ∈ hullVertices S ∧
      Disjoint (openSegment ℝ p q) (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := Iff.rfl

/-- A *visible-vertex path* sequence in `S`: begins at a convex hull vertex of `S` (or empty) and
repeatedly appends a visible vertex of the remaining points from the current endpoint. -/
noncomputable def IsVisibleVertexPath (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) → Prop
  | [] => True
  | [v] => v ∈ hullVertices S
  | v :: w :: rest =>
      v ∈ hullVertices S ∧
      IsVisibleVertex (by classical exact S.erase v) v w ∧
      IsVisibleVertexPath (by classical exact S.erase v) (w :: rest)

/-- The empty list is a visible-vertex path. -/
@[simp]
theorem isVisibleVertexPath_nil (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsVisibleVertexPath S [] := trivial

/-- A singleton `[v]` is a visible-vertex path iff `v ∈ hullVertices S`. -/
theorem isVisibleVertexPath_singleton_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)} :
    IsVisibleVertexPath S [v] ↔ v ∈ hullVertices S := Iff.rfl

/-- Characterization of a visible-vertex path of length at least two. -/
theorem isVisibleVertexPath_cons_cons_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {v w : EuclideanSpace ℝ (Fin 2)} {rest : List (EuclideanSpace ℝ (Fin 2))} :
    IsVisibleVertexPath S (v :: w :: rest) ↔
      v ∈ hullVertices S ∧ IsVisibleVertex (by classical exact S.erase v) v w ∧
        IsVisibleVertexPath (by classical exact S.erase v) (w :: rest) := Iff.rfl

/-- A *maximal visible-vertex path* in `S` is a visible-vertex path that uses all points of `S`. -/
def IsMaximalVisibleVertexPath (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (l : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsVisibleVertexPath S l ∧ l.length = S.card

/-- Characterization of `IsMaximalVisibleVertexPath`. -/
theorem isMaximalVisibleVertexPath_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} :
    IsMaximalVisibleVertexPath S l ↔ IsVisibleVertexPath S l ∧ l.length = S.card := Iff.rfl

end Papers.arxiv_2303_00147
