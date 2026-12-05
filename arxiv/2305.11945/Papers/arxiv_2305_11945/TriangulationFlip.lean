module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Zheyan Wan,
   "The photography method: solving pentagon equation", arXiv:2305.11945,
   https://arxiv.org/abs/2305.11945, DOI: https://doi.org/10.1142/S0218216523500748. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11945.PtolemyPentagon
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Convex Polygon Triangulations and Whitehead Diagonal Flips

This module formalizes convex `m`-gon triangulation combinatorics and Whitehead diagonal flips on
edge-labelled triangulations via `ptolemyTransform` from Section 2 of *The photography method:
solving pentagon equation* (`arXiv:2305.11945`), stated directly on the canonical `PaperLib`
carriers `PolygonTriangulation m` and `PolygonDiagonal m`.

## Main declarations

- `polygonChordOfNe`, `polygonChordLo`, `polygonChordHi`, `IsBoundaryEdge`, `diagonalToChord`,
  `ChordCrosses`: unordered chords (boundary edges and internal diagonals) of a convex `m`-gon.
- `fanTriangulation`: canonical fan triangulation of a convex `m`-gon (`3 ≤ m`) from vertex `0`
  inhabiting `PolygonTriangulation m`.
- `HasChord`, `LabelledTriangulation.EqOnActive`: active chord membership and active agreement on
  `LabelledTriangulation m K`.
- `IsCyclicQuad`, `quadSide12`..`quadSide41`, `quadDiag13`, `quadDiag24`,
  `not_crosses_quadDiag24_of_noncrossing`: cyclic quadrilaterals inside a convex `m`-gon.
- `FlippableQuad`, `flipQuadTriangulation`, `FlippableQuad.rotate`,
  `flipQuadTriangulation_involutive`: combinatorial Whitehead diagonal flips and involutivity.
- `flipQuadLabelled`, `flipQuadLabelled_involutive_eq_on_active`, `flipQuadLabelled_involutive`:
  Whitehead diagonal flips on chord-labelled triangulations via `ptolemyTransform`.

## Source correspondence

- Quadrilateral diagonal flips and Ptolemy label update (Section 2, lines 604–619, 645–656):
  `FlippableQuad`, `flipQuadTriangulation`, `flipQuadLabelled`, and
  `flipQuadLabelled_involutive`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_11945

@[expose] public section

section PolygonCombinatorics

/-- Construct a chord of the convex `m`-gon from two distinct vertices `u ≠ v`. -/
def polygonChordOfNe {m : ℕ} (u v : Fin m) (h : u ≠ v) : PolygonChord m :=
  ⟨s(u, v), by
    rw [Sym2.mk_isDiag_iff]
    exact h⟩

@[simp]
theorem polygonChordOfNe_val {m : ℕ} (u v : Fin m) (h : u ≠ v) :
    (polygonChordOfNe u v h).1 = s(u, v) :=
  rfl

/-- Swapping endpoints produces the same unordered chord. -/
theorem polygonChordOfNe_comm {m : ℕ} (u v : Fin m) (h : u ≠ v) :
    polygonChordOfNe u v h = polygonChordOfNe v u h.symm :=
  Subtype.ext Sym2.eq_swap

/-- The smaller vertex index of a chord in `0, ..., m - 1`. -/
def polygonChordLo {m : ℕ} (c : PolygonChord m) : ℕ :=
  Sym2.lift ⟨fun u v => min u.val v.val, fun u v => Nat.min_comm u.val v.val⟩ c.1

/-- The larger vertex index of a chord in `0, ..., m - 1`. -/
def polygonChordHi {m : ℕ} (c : PolygonChord m) : ℕ :=
  Sym2.lift ⟨fun u v => max u.val v.val, fun u v => Nat.max_comm u.val v.val⟩ c.1

@[simp]
theorem polygonChordLo_ofNe {m : ℕ} (u v : Fin m) (h : u ≠ v) :
    polygonChordLo (polygonChordOfNe u v h) = min u.val v.val :=
  rfl

@[simp]
theorem polygonChordHi_ofNe {m : ℕ} (u v : Fin m) (h : u ≠ v) :
    polygonChordHi (polygonChordOfNe u v h) = max u.val v.val :=
  rfl

/-- For every chord `c : PolygonChord m`, `polygonChordLo c < polygonChordHi c < m`. -/
theorem polygonChordLo_lt_hi_lt {m : ℕ} (c : PolygonChord m) :
    polygonChordLo c < polygonChordHi c ∧ polygonChordHi c < m := by
  rcases c with ⟨e, hnd⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff, Fin.ext_iff] at hnd
    simp only [polygonChordLo, polygonChordHi, Sym2.lift_mk]
    omega

/-- Two chords are equal if and only if they have the same ordered endpoints `(lo, hi)`. -/
theorem polygonChord_eq_iff_lo_hi {m : ℕ} (c₁ c₂ : PolygonChord m) :
    c₁ = c₂ ↔ polygonChordLo c₁ = polygonChordLo c₂ ∧ polygonChordHi c₁ = polygonChordHi c₂ := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rcases c₁ with ⟨e₁, hnd₁⟩
    rcases c₂ with ⟨e₂, hnd₂⟩
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        simp only [polygonChordLo, polygonChordHi, Sym2.lift_mk, Subtype.mk.injEq,
          Sym2.eq_iff, Fin.ext_iff]
        omega

/-- A chord of a convex `m`-gon is a boundary edge if its two endpoints are cyclically adjacent
modulo `m`. -/
def IsBoundaryEdge {m : ℕ} (c : PolygonChord m) : Prop :=
  polygonChordLo c + 1 = polygonChordHi c ∨ (polygonChordLo c = 0 ∧ polygonChordHi c + 1 = m)

/-- Characterization of boundary edges in terms of ordered chord endpoints. -/
theorem isBoundaryEdge_iff {m : ℕ} (c : PolygonChord m) :
    IsBoundaryEdge c ↔
      polygonChordLo c + 1 = polygonChordHi c ∨
        (polygonChordLo c = 0 ∧ polygonChordHi c + 1 = m) :=
  Iff.rfl

/-- Consecutive vertices `(u, v)` with `u.val + 1 = v.val` form a boundary edge. -/
theorem isBoundaryEdge_of_succ {m : ℕ} (u v : Fin m) (h : u.val + 1 = v.val) :
    IsBoundaryEdge (polygonChordOfNe u v (by simp [Fin.ext_iff]; omega)) := by
  left
  simp only [polygonChordLo_ofNe, polygonChordHi_ofNe]
  omega

/-- The wrap-around edge `(0, m - 1)` of a convex `m`-gon (`2 ≤ m`) is a boundary edge. -/
theorem isBoundaryEdge_zero_last {m : ℕ} (hm : 2 ≤ m) :
    IsBoundaryEdge
      (polygonChordOfNe ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm⟩
        ⟨m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm) (Nat.zero_lt_succ 0)⟩
        (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.sub_pos_of_lt hm)))) := by
  right
  simp only [polygonChordLo_ofNe, polygonChordHi_ofNe]
  omega

/-- Coerce an internal diagonal `d : PolygonDiagonal m` to its underlying `PolygonChord m`. -/
def diagonalToChord {m : ℕ} (d : PolygonDiagonal m) : PolygonChord m :=
  polygonChordOfNe d.lo d.hi d.lo_ne_hi

@[simp]
theorem polygonChordLo_diagonalToChord {m : ℕ} (d : PolygonDiagonal m) :
    polygonChordLo (diagonalToChord d) = d.lo.val := by
  have h := d.lo_add_one_lt_hi
  simp only [diagonalToChord, polygonChordLo_ofNe]
  omega

@[simp]
theorem polygonChordHi_diagonalToChord {m : ℕ} (d : PolygonDiagonal m) :
    polygonChordHi (diagonalToChord d) = d.hi.val := by
  have h := d.lo_add_one_lt_hi
  simp only [diagonalToChord, polygonChordHi_ofNe]
  omega

/-- Embedding `diagonalToChord : PolygonDiagonal m ↪ PolygonChord m` is injective. -/
theorem diagonalToChord_injective {m : ℕ} :
    Function.Injective (diagonalToChord (m := m)) := by
  intro d₁ d₂ h
  have hlo := congrArg polygonChordLo h
  have hhi := congrArg polygonChordHi h
  simp only [polygonChordLo_diagonalToChord, polygonChordHi_diagonalToChord] at hlo hhi
  exact PolygonDiagonal.ext (Fin.ext hlo) (Fin.ext hhi)

/-- The underlying chord of an internal diagonal is never a boundary edge. -/
theorem not_isBoundaryEdge_diagonalToChord {m : ℕ} (d : PolygonDiagonal m) :
    ¬ IsBoundaryEdge (diagonalToChord d) := by
  have h1 := d.lo_add_one_lt_hi
  have h2 := d.not_wrap
  simp only [IsBoundaryEdge, polygonChordLo_diagonalToChord, polygonChordHi_diagonalToChord]
  omega

/-- Two chords of a convex `m`-gon cross if their four endpoints are distinct and appear in
alternating cyclic order around `Fin m`. -/
def ChordCrosses {m : ℕ} (e₁ e₂ : PolygonChord m) : Prop :=
  (polygonChordLo e₁ < polygonChordLo e₂ ∧ polygonChordLo e₂ < polygonChordHi e₁ ∧
    polygonChordHi e₁ < polygonChordHi e₂) ∨
  (polygonChordLo e₂ < polygonChordLo e₁ ∧ polygonChordLo e₁ < polygonChordHi e₂ ∧
    polygonChordHi e₂ < polygonChordHi e₁)

/-- Crossing of chords is symmetric. -/
theorem ChordCrosses.symm {m : ℕ} {e₁ e₂ : PolygonChord m} (h : ChordCrosses e₁ e₂) :
    ChordCrosses e₂ e₁ :=
  Or.symm h

/-- A chord does not cross itself. -/
theorem chordCrosses_irrefl {m : ℕ} (e : PolygonChord m) : ¬ ChordCrosses e e := by
  simp only [ChordCrosses]
  omega

/-- A boundary edge never crosses any chord of the convex `m`-gon. -/
theorem not_chordCrosses_of_isBoundaryEdge {m : ℕ} {e₁ e₂ : PolygonChord m}
    (hb : IsBoundaryEdge e₁) : ¬ ChordCrosses e₁ e₂ := by
  rw [IsBoundaryEdge] at hb
  have ⟨_, h2⟩ := polygonChordLo_lt_hi_lt e₂
  simp only [ChordCrosses]
  omega

/-- Crossing of internal diagonals coincides with `ChordCrosses` on their underlying chords. -/
theorem chordCrosses_diagonalToChord_iff {m : ℕ} (d₁ d₂ : PolygonDiagonal m) :
    ChordCrosses (diagonalToChord d₁) (diagonalToChord d₂) ↔ d₁.Crosses d₂ := by
  simp only [ChordCrosses, PolygonDiagonal.crosses_iff, polygonChordLo_diagonalToChord,
    polygonChordHi_diagonalToChord]

/-- The standard fan triangulation of a convex `m`-gon (`3 ≤ m`) from vertex `0`, inhabiting the
canonical `PaperLib` carrier `PolygonTriangulation m` with internal diagonals `{0, k}` for
`2 ≤ k ≤ m - 2`. -/
def fanTriangulation (m : ℕ) (hm : 3 ≤ m) : PolygonTriangulation m where
  diagonals :=
    (Finset.Icc 2 (m - 2)).attach.image fun x =>
      { lo := ⟨0, by omega⟩
        hi := ⟨x.1, by have hx := Finset.mem_Icc.mp x.2; omega⟩
        lo_add_one_lt_hi := by have hx := Finset.mem_Icc.mp x.2; simp; omega
        not_wrap := by have hx := Finset.mem_Icc.mp x.2; simp; omega }
  isNClique := by
    refine ⟨?_, ?_⟩
    · intro d₁ hd₁ d₂ hd₂ hne
      rw [polygonDiagonalGraph_adj_iff]
      refine ⟨hne, ?_⟩
      rcases Finset.mem_image.mp hd₁ with ⟨⟨k₁, hk₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp hd₂ with ⟨⟨k₂, hk₂⟩, _, rfl⟩
      simp only [PolygonDiagonal.crosses_iff]
      omega
    · rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, Nat.card_Icc]
        omega
      · intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq
        have hhi := congrArg (fun d : PolygonDiagonal m => d.hi.val) heq
        dsimp only at hhi
        exact Subtype.ext hhi

/-- A chord belongs to a canonical triangulation `T : PolygonTriangulation m` if it is either a
boundary edge of the `m`-gon or the underlying chord of a diagonal `d ∈ T.diagonals`. -/
def HasChord {m : ℕ} (T : PolygonTriangulation m) (c : PolygonChord m) : Prop :=
  IsBoundaryEdge c ∨ ∃ d ∈ T.diagonals, diagonalToChord d = c

/-- If the underlying chord of a diagonal `d` belongs to `T`, then `d ∈ T.diagonals`. -/
theorem diagonal_mem_of_hasChord {m : ℕ} {T : PolygonTriangulation m}
    {d : PolygonDiagonal m} (hc : HasChord T (diagonalToChord d)) :
    d ∈ T.diagonals := by
  rcases hc with hb | ⟨e, hm, he⟩
  · exact (not_isBoundaryEdge_diagonalToChord d hb).elim
  · exact diagonalToChord_injective he ▸ hm

/-- Two labelled triangulations agree on active chords if they have the same underlying
triangulation and assign equal labels to every boundary edge and active internal diagonal. -/
def LabelledTriangulation.EqOnActive {m : ℕ} {K : Type*}
    (L₁ L₂ : LabelledTriangulation m K) : Prop :=
  L₁.triangulation = L₂.triangulation ∧
    ∀ c, HasChord L₁.triangulation c → L₁.label c = L₂.label c

end PolygonCombinatorics

section QuadrilateralFlips

/-- Four vertices `(v₁, v₂, v₃, v₄)` of a convex `m`-gon lie in strict cyclic order around
`Fin m`. -/
def IsCyclicQuad {m : ℕ} (v₁ v₂ v₃ v₄ : Fin m) : Prop :=
  (v₁.val < v₂.val ∧ v₂.val < v₃.val ∧ v₃.val < v₄.val) ∨
  (v₂.val < v₃.val ∧ v₃.val < v₄.val ∧ v₄.val < v₁.val) ∨
  (v₃.val < v₄.val ∧ v₄.val < v₁.val ∧ v₁.val < v₂.val) ∨
  (v₄.val < v₁.val ∧ v₁.val < v₂.val ∧ v₂.val < v₃.val)

/-- Characterization of strict cyclic ordering of four vertices around `Fin m`. -/
theorem isCyclicQuad_iff {m : ℕ} (v₁ v₂ v₃ v₄ : Fin m) :
    IsCyclicQuad v₁ v₂ v₃ v₄ ↔
      (v₁.val < v₂.val ∧ v₂.val < v₃.val ∧ v₃.val < v₄.val) ∨
      (v₂.val < v₃.val ∧ v₃.val < v₄.val ∧ v₄.val < v₁.val) ∨
      (v₃.val < v₄.val ∧ v₄.val < v₁.val ∧ v₁.val < v₂.val) ∨
      (v₄.val < v₁.val ∧ v₁.val < v₂.val ∧ v₂.val < v₃.val) :=
  Iff.rfl

/-- Cyclic rotation preserves `IsCyclicQuad`. -/
theorem IsCyclicQuad.rotate {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m}
    (hq : IsCyclicQuad v₁ v₂ v₃ v₄) : IsCyclicQuad v₂ v₃ v₄ v₁ := by
  rcases hq with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem IsCyclicQuad.ne₁₂ {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m}
    (hq : IsCyclicQuad v₁ v₂ v₃ v₄) : v₁ ≠ v₂ := by
  simp only [ne_eq, Fin.ext_iff]
  rcases hq with h | h | h | h <;> omega

theorem IsCyclicQuad.ne₂₃ {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m}
    (hq : IsCyclicQuad v₁ v₂ v₃ v₄) : v₂ ≠ v₃ := by
  simp only [ne_eq, Fin.ext_iff]
  rcases hq with h | h | h | h <;> omega

theorem IsCyclicQuad.ne₃₄ {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m}
    (hq : IsCyclicQuad v₁ v₂ v₃ v₄) : v₃ ≠ v₄ := by
  simp only [ne_eq, Fin.ext_iff]
  rcases hq with h | h | h | h <;> omega

theorem IsCyclicQuad.ne₄₁ {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m}
    (hq : IsCyclicQuad v₁ v₂ v₃ v₄) : v₄ ≠ v₁ := by
  simp only [ne_eq, Fin.ext_iff]
  rcases hq with h | h | h | h <;> omega

theorem IsCyclicQuad.ne₁₃ {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m}
    (hq : IsCyclicQuad v₁ v₂ v₃ v₄) : v₁ ≠ v₃ := by
  simp only [ne_eq, Fin.ext_iff]
  rcases hq with h | h | h | h <;> omega

theorem IsCyclicQuad.ne₂₄ {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m}
    (hq : IsCyclicQuad v₁ v₂ v₃ v₄) : v₂ ≠ v₄ := by
  simp only [ne_eq, Fin.ext_iff]
  rcases hq with h | h | h | h <;> omega

/-- Side `(v₁, v₂)` of a cyclic quadrilateral `(v₁, v₂, v₃, v₄)`. -/
def quadSide12 {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m} (hq : IsCyclicQuad v₁ v₂ v₃ v₄) : PolygonChord m :=
  polygonChordOfNe v₁ v₂ hq.ne₁₂

/-- Side `(v₂, v₃)` of a cyclic quadrilateral `(v₁, v₂, v₃, v₄)`. -/
def quadSide23 {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m} (hq : IsCyclicQuad v₁ v₂ v₃ v₄) : PolygonChord m :=
  polygonChordOfNe v₂ v₃ hq.ne₂₃

/-- Side `(v₃, v₄)` of a cyclic quadrilateral `(v₁, v₂, v₃, v₄)`. -/
def quadSide34 {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m} (hq : IsCyclicQuad v₁ v₂ v₃ v₄) : PolygonChord m :=
  polygonChordOfNe v₃ v₄ hq.ne₃₄

/-- Side `(v₄, v₁)` of a cyclic quadrilateral `(v₁, v₂, v₃, v₄)`. -/
def quadSide41 {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m} (hq : IsCyclicQuad v₁ v₂ v₃ v₄) : PolygonChord m :=
  polygonChordOfNe v₄ v₁ hq.ne₄₁

/-- Unfolding lemma for `quadSide12`. -/
theorem quadSide12_def {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m} (hq : IsCyclicQuad v₁ v₂ v₃ v₄) :
    quadSide12 hq = polygonChordOfNe v₁ v₂ hq.ne₁₂ := rfl

/-- Unfolding lemma for `quadSide23`. -/
theorem quadSide23_def {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m} (hq : IsCyclicQuad v₁ v₂ v₃ v₄) :
    quadSide23 hq = polygonChordOfNe v₂ v₃ hq.ne₂₃ := rfl

/-- Unfolding lemma for `quadSide34`. -/
theorem quadSide34_def {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m} (hq : IsCyclicQuad v₁ v₂ v₃ v₄) :
    quadSide34 hq = polygonChordOfNe v₃ v₄ hq.ne₃₄ := rfl

/-- Unfolding lemma for `quadSide41`. -/
theorem quadSide41_def {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m} (hq : IsCyclicQuad v₁ v₂ v₃ v₄) :
    quadSide41 hq = polygonChordOfNe v₄ v₁ hq.ne₄₁ := rfl

/-- Initial diagonal `(v₁, v₃)` of a cyclic quadrilateral `(v₁, v₂, v₃, v₄)` as a canonical
`PolygonDiagonal m`. -/
def quadDiag13 {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m} (hq : IsCyclicQuad v₁ v₂ v₃ v₄) :
    PolygonDiagonal m :=
  PolygonDiagonal.ofPair v₁ v₃
    (by
      have h1 := v₁.isLt; have h2 := v₂.isLt; have h3 := v₃.isLt; have h4 := v₄.isLt
      rcases hq with h | h | h | h <;> omega)
    (by
      have h1 := v₁.isLt; have h2 := v₂.isLt; have h3 := v₃.isLt; have h4 := v₄.isLt
      rcases hq with h | h | h | h <;> constructor <;> omega)

/-- Opposite diagonal `(v₂, v₄)` of a cyclic quadrilateral `(v₁, v₂, v₃, v₄)` as a canonical
`PolygonDiagonal m`. -/
def quadDiag24 {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m} (hq : IsCyclicQuad v₁ v₂ v₃ v₄) :
    PolygonDiagonal m :=
  PolygonDiagonal.ofPair v₂ v₄
    (by
      have h1 := v₁.isLt; have h2 := v₂.isLt; have h3 := v₃.isLt; have h4 := v₄.isLt
      rcases hq with h | h | h | h <;> omega)
    (by
      have h1 := v₁.isLt; have h2 := v₂.isLt; have h3 := v₃.isLt; have h4 := v₄.isLt
      rcases hq with h | h | h | h <;> constructor <;> omega)

@[simp]
theorem diagonalToChord_quadDiag13 {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m} (hq : IsCyclicQuad v₁ v₂ v₃ v₄) :
    diagonalToChord (quadDiag13 hq) = polygonChordOfNe v₁ v₃ hq.ne₁₃ := by
  rw [polygonChord_eq_iff_lo_hi]
  simp only [diagonalToChord, quadDiag13, PolygonDiagonal.ofPair_def, polygonChordLo_ofNe,
    polygonChordHi_ofNe]
  split_ifs <;> simp [Nat.min_comm, Nat.max_comm]

@[simp]
theorem diagonalToChord_quadDiag24 {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m} (hq : IsCyclicQuad v₁ v₂ v₃ v₄) :
    diagonalToChord (quadDiag24 hq) = polygonChordOfNe v₂ v₄ hq.ne₂₄ := by
  rw [polygonChord_eq_iff_lo_hi]
  simp only [diagonalToChord, quadDiag24, PolygonDiagonal.ofPair_def, polygonChordLo_ofNe,
    polygonChordHi_ofNe]
  split_ifs <;> simp [Nat.min_comm, Nat.max_comm]

/-- The two diagonals of a cyclic quadrilateral always cross. -/
theorem crosses_quadDiag13_quadDiag24 {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m}
    (hq : IsCyclicQuad v₁ v₂ v₃ v₄) : (quadDiag13 hq).Crosses (quadDiag24 hq) := by
  rw [← chordCrosses_diagonalToChord_iff, diagonalToChord_quadDiag13, diagonalToChord_quadDiag24]
  rcases hq with h | h | h | h <;>
    simp only [ChordCrosses, polygonChordLo_ofNe, polygonChordHi_ofNe] <;>
    omega

/-- Any diagonal `d ≠ quadDiag13 hq` that does not cross `quadDiag13 hq` or the four boundary
sides of `(v₁, v₂, v₃, v₄)` cannot cross the opposite diagonal `quadDiag24 hq`. -/
theorem not_crosses_quadDiag24_of_noncrossing {m : ℕ} {v₁ v₂ v₃ v₄ : Fin m}
    (hq : IsCyclicQuad v₁ v₂ v₃ v₄) {d : PolygonDiagonal m}
    (hne : d ≠ quadDiag13 hq)
    (_hc13 : ¬ d.Crosses (quadDiag13 hq))
    (hc12 : ¬ ChordCrosses (diagonalToChord d) (quadSide12 hq))
    (hc23 : ¬ ChordCrosses (diagonalToChord d) (quadSide23 hq))
    (hc34 : ¬ ChordCrosses (diagonalToChord d) (quadSide34 hq))
    (hc41 : ¬ ChordCrosses (diagonalToChord d) (quadSide41 hq)) :
    ¬ d.Crosses (quadDiag24 hq) := by
  rw [← chordCrosses_diagonalToChord_iff, diagonalToChord_quadDiag24]
  rw [← chordCrosses_diagonalToChord_iff, diagonalToChord_quadDiag13] at _hc13
  have hne' : diagonalToChord d ≠ polygonChordOfNe v₁ v₃ hq.ne₁₃ := by
    rw [← diagonalToChord_quadDiag13 hq]
    exact diagonalToChord_injective.ne hne
  have hd := polygonChordLo_lt_hi_lt (diagonalToChord d)
  rw [ne_eq, polygonChord_eq_iff_lo_hi] at hne'
  simp only [ChordCrosses, quadSide12, quadSide23, quadSide34, quadSide41,
    polygonChordLo_ofNe, polygonChordHi_ofNe] at hne' _hc13 hc12 hc23 hc34 hc41 ⊢
  rcases hq with h | h | h | h <;> omega

/-- Witness that `(v₁, v₂, v₃, v₄)` is a flippable quadrilateral in `T`: its vertices are in
cyclic order, `quadDiag13 hq` lies in `T.diagonals`, and all four sides belong to `T`. -/
structure FlippableQuad {m : ℕ} (T : PolygonTriangulation m) (v₁ v₂ v₃ v₄ : Fin m) : Prop where
  /-- The four vertices are in cyclic order around `Fin m`. -/
  hq : IsCyclicQuad v₁ v₂ v₃ v₄
  /-- The diagonal `(v₁, v₃)` lies in `T.diagonals`. -/
  hdiag : quadDiag13 hq ∈ T.diagonals
  /-- Side `(v₁, v₂)` belongs to `T`. -/
  h12 : HasChord T (quadSide12 hq)
  /-- Side `(v₂, v₃)` belongs to `T`. -/
  h23 : HasChord T (quadSide23 hq)
  /-- Side `(v₃, v₄)` belongs to `T`. -/
  h34 : HasChord T (quadSide34 hq)
  /-- Side `(v₄, v₁)` belongs to `T`. -/
  h41 : HasChord T (quadSide41 hq)

private lemma not_chordCrosses_of_hasChord {m : ℕ} {T : PolygonTriangulation m}
    {d : PolygonDiagonal m} {s : PolygonChord m}
    (hd : d ∈ T.diagonals) (hs : HasChord T s) :
    ¬ ChordCrosses (diagonalToChord d) s := by
  rcases hs with hb | ⟨e, he, rfl⟩
  · exact fun hc => not_chordCrosses_of_isBoundaryEdge hb hc.symm
  · rw [chordCrosses_diagonalToChord_iff]
    exact T.not_crosses_of_mem hd he

/-- Perform a combinatorial Whitehead diagonal flip on `T : PolygonTriangulation m` across
`(v₁, v₂, v₃, v₄)`, replacing `quadDiag13 hflip.hq` with `quadDiag24 hflip.hq`. -/
def flipQuadTriangulation {m : ℕ} (T : PolygonTriangulation m) {v₁ v₂ v₃ v₄ : Fin m}
    (hflip : FlippableQuad T v₁ v₂ v₃ v₄) : PolygonTriangulation m where
  diagonals := insert (quadDiag24 hflip.hq) (T.diagonals.erase (quadDiag13 hflip.hq))
  isNClique := by
    have hnot : ∀ d ∈ T.diagonals.erase (quadDiag13 hflip.hq),
        ¬ d.Crosses (quadDiag24 hflip.hq) := by
      intro d hd
      have hd_mem := Finset.mem_of_mem_erase hd
      have hd_ne := Finset.ne_of_mem_erase hd
      refine not_crosses_quadDiag24_of_noncrossing hflip.hq hd_ne ?_ ?_ ?_ ?_ ?_
      · exact T.not_crosses_of_mem hd_mem hflip.hdiag
      · exact not_chordCrosses_of_hasChord hd_mem hflip.h12
      · exact not_chordCrosses_of_hasChord hd_mem hflip.h23
      · exact not_chordCrosses_of_hasChord hd_mem hflip.h34
      · exact not_chordCrosses_of_hasChord hd_mem hflip.h41
    refine ⟨?_, ?_⟩
    · intro d₁ hd₁ d₂ hd₂ hne
      rw [polygonDiagonalGraph_adj_iff]
      refine ⟨hne, ?_⟩
      rcases Finset.mem_insert.mp hd₁ with rfl | hd₁'
      · rcases Finset.mem_insert.mp hd₂ with rfl | hd₂'
        · exact (hne rfl).elim
        · exact fun hc => hnot d₂ hd₂' hc.symm
      · rcases Finset.mem_insert.mp hd₂ with rfl | hd₂'
        · exact hnot d₁ hd₁'
        · exact T.not_crosses_of_mem (Finset.mem_of_mem_erase hd₁') (Finset.mem_of_mem_erase hd₂')
    · have hnotmem : quadDiag24 hflip.hq ∉ T.diagonals.erase (quadDiag13 hflip.hq) := by
        intro hmem
        have hd_mem := Finset.mem_of_mem_erase hmem
        exact T.not_crosses_of_mem hflip.hdiag hd_mem (crosses_quadDiag13_quadDiag24 hflip.hq)
      have hpos : 1 ≤ T.diagonals.card := Finset.card_pos.mpr ⟨_, hflip.hdiag⟩
      rw [T.card_diagonals] at hpos
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hflip.hdiag,
        T.card_diagonals]
      omega

/-- The diagonal set of a flipped triangulation. -/
@[simp]
theorem flipQuadTriangulation_diags {m : ℕ} (T : PolygonTriangulation m) {v₁ v₂ v₃ v₄ : Fin m}
    (hflip : FlippableQuad T v₁ v₂ v₃ v₄) :
    (flipQuadTriangulation T hflip).diagonals =
      insert (quadDiag24 hflip.hq) (T.diagonals.erase (quadDiag13 hflip.hq)) :=
  rfl

/-- The newly inserted diagonal `quadDiag24 hflip.hq` lies in the flipped triangulation. -/
theorem mem_flipQuadTriangulation_diags_self {m : ℕ} {T : PolygonTriangulation m}
    {v₁ v₂ v₃ v₄ : Fin m} (hflip : FlippableQuad T v₁ v₂ v₃ v₄) :
    quadDiag24 hflip.hq ∈ (flipQuadTriangulation T hflip).diagonals :=
  Finset.mem_insert_self _ _

/-- Any diagonal `d ∈ T.diagonals` distinct from `quadDiag13 hflip.hq` persists after the flip. -/
theorem mem_flipQuadTriangulation_diags_of_ne {m : ℕ} {T : PolygonTriangulation m}
    {v₁ v₂ v₃ v₄ : Fin m} (hflip : FlippableQuad T v₁ v₂ v₃ v₄)
    {d : PolygonDiagonal m} (hd : d ∈ T.diagonals) (hne : d ≠ quadDiag13 hflip.hq) :
    d ∈ (flipQuadTriangulation T hflip).diagonals :=
  Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hd⟩)

/-- The newly inserted diagonal chord `diagonalToChord (quadDiag24 hflip.hq)` belongs to the
flipped triangulation. -/
theorem hasChord_flipQuadTriangulation_new {m : ℕ} {T : PolygonTriangulation m}
    {v₁ v₂ v₃ v₄ : Fin m} (hflip : FlippableQuad T v₁ v₂ v₃ v₄) :
    HasChord (flipQuadTriangulation T hflip) (diagonalToChord (quadDiag24 hflip.hq)) :=
  Or.inr ⟨quadDiag24 hflip.hq, mem_flipQuadTriangulation_diags_self hflip, rfl⟩

/-- Any chord `c` of `T` distinct from the flipped diagonal `diagonalToChord (quadDiag13 hflip.hq)`
remains a chord of `flipQuadTriangulation T hflip`. -/
theorem hasChord_of_flipQuadTriangulation {m : ℕ} {T : PolygonTriangulation m}
    {v₁ v₂ v₃ v₄ : Fin m} (hflip : FlippableQuad T v₁ v₂ v₃ v₄) {c : PolygonChord m}
    (hc : HasChord T c) (hne : c ≠ diagonalToChord (quadDiag13 hflip.hq)) :
    HasChord (flipQuadTriangulation T hflip) c := by
  rcases hc with hb | ⟨e, hm, he⟩
  · exact Or.inl hb
  · refine Or.inr ⟨e, mem_flipQuadTriangulation_diags_of_ne hflip hm ?_, he⟩
    intro h
    exact hne (he ▸ congrArg diagonalToChord h)

/-- After flipping `(v₁, v₂, v₃, v₄)`, the rotated quadrilateral `(v₂, v₃, v₄, v₁)` is
flippable in the resulting triangulation. -/
theorem FlippableQuad.rotate {m : ℕ} {T : PolygonTriangulation m} {v₁ v₂ v₃ v₄ : Fin m}
    (hflip : FlippableQuad T v₁ v₂ v₃ v₄) :
    FlippableQuad (flipQuadTriangulation T hflip) v₂ v₃ v₄ v₁ where
  hq := hflip.hq.rotate
  hdiag := mem_flipQuadTriangulation_diags_self hflip
  h12 := by
    refine hasChord_of_flipQuadTriangulation hflip hflip.h23 ?_
    rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
    simp only [quadSide12, polygonChordLo_ofNe, polygonChordHi_ofNe]
    rcases hflip.hq with h | h | h | h <;> omega
  h23 := by
    refine hasChord_of_flipQuadTriangulation hflip hflip.h34 ?_
    rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
    simp only [quadSide23, polygonChordLo_ofNe, polygonChordHi_ofNe]
    rcases hflip.hq with h | h | h | h <;> omega
  h34 := by
    refine hasChord_of_flipQuadTriangulation hflip hflip.h41 ?_
    rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
    simp only [quadSide34, polygonChordLo_ofNe, polygonChordHi_ofNe]
    rcases hflip.hq with h | h | h | h <;> omega
  h41 := by
    refine hasChord_of_flipQuadTriangulation hflip hflip.h12 ?_
    rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
    simp only [quadSide41, polygonChordLo_ofNe, polygonChordHi_ofNe]
    rcases hflip.hq with h | h | h | h <;> omega

/-- Flipping twice across the same quadrilateral restores the underlying triangulation. -/
theorem flipQuadTriangulation_involutive {m : ℕ} (T : PolygonTriangulation m)
    {v₁ v₂ v₃ v₄ : Fin m} (hflip : FlippableQuad T v₁ v₂ v₃ v₄) :
    flipQuadTriangulation (flipQuadTriangulation T hflip) hflip.rotate = T := by
  ext c
  simp only [flipQuadTriangulation, Finset.mem_insert, Finset.mem_erase]
  have h13_24 : quadDiag13 hflip.hq.rotate = quadDiag24 hflip.hq := rfl
  have h24_13 : quadDiag24 hflip.hq.rotate = quadDiag13 hflip.hq := by
    apply diagonalToChord_injective
    simp only [diagonalToChord_quadDiag24, diagonalToChord_quadDiag13]
    exact polygonChordOfNe_comm v₃ v₁ hflip.hq.rotate.ne₂₄
  rw [h13_24, h24_13]
  constructor
  · rintro (rfl | ⟨_, rfl | ⟨_, hc⟩⟩)
    · exact hflip.hdiag
    · exact absurd rfl ‹_›
    · exact hc
  · intro hc
    by_cases hc13 : c = quadDiag13 hflip.hq
    · exact Or.inl hc13
    · refine Or.inr ⟨?_, Or.inr ⟨hc13, hc⟩⟩
      intro hc24
      subst hc24
      exact T.not_crosses_of_mem hflip.hdiag hc (crosses_quadDiag13_quadDiag24 hflip.hq)

/-- Perform a Whitehead diagonal flip on a labelled triangulation `L` across `(v₁, v₂, v₃, v₄)`,
replacing `quadDiag13 hflip.hq` with `quadDiag24 hflip.hq` and setting the new diagonal label via
`ptolemyTransform`. -/
def flipQuadLabelled {m : ℕ} {K : Type*} [Field K] (L : LabelledTriangulation m K)
    {v₁ v₂ v₃ v₄ : Fin m} (hflip : FlippableQuad L.triangulation v₁ v₂ v₃ v₄) :
    LabelledTriangulation m K where
  triangulation := flipQuadTriangulation L.triangulation hflip
  label c :=
    if c = diagonalToChord (quadDiag24 hflip.hq) then
      ptolemyTransform (L.label (quadSide12 hflip.hq)) (L.label (quadSide23 hflip.hq))
        (L.label (quadSide34 hflip.hq)) (L.label (quadSide41 hflip.hq))
        (L.label (diagonalToChord (quadDiag13 hflip.hq)))
    else
      L.label c

/-- The underlying triangulation of `flipQuadLabelled L hflip`. -/
@[simp]
theorem flipQuadLabelled_triangulation {m : ℕ} {K : Type*} [Field K]
    (L : LabelledTriangulation m K) {v₁ v₂ v₃ v₄ : Fin m}
    (hflip : FlippableQuad L.triangulation v₁ v₂ v₃ v₄) :
    (flipQuadLabelled L hflip).triangulation = flipQuadTriangulation L.triangulation hflip :=
  rfl

/-- The chord-labelling function of `flipQuadLabelled L hflip`. -/
@[simp]
theorem flipQuadLabelled_label {m : ℕ} {K : Type*} [Field K]
    (L : LabelledTriangulation m K) {v₁ v₂ v₃ v₄ : Fin m}
    (hflip : FlippableQuad L.triangulation v₁ v₂ v₃ v₄) (c : PolygonChord m) :
    (flipQuadLabelled L hflip).label c =
      if c = diagonalToChord (quadDiag24 hflip.hq) then
        ptolemyTransform (L.label (quadSide12 hflip.hq)) (L.label (quadSide23 hflip.hq))
          (L.label (quadSide34 hflip.hq)) (L.label (quadSide41 hflip.hq))
          (L.label (diagonalToChord (quadDiag13 hflip.hq)))
      else
        L.label c :=
  rfl

/-- Label of the newly inserted diagonal in `flipQuadLabelled L hflip`. -/
theorem flipQuadLabelled_label_new {m : ℕ} {K : Type*} [Field K]
    (L : LabelledTriangulation m K) {v₁ v₂ v₃ v₄ : Fin m}
    (hflip : FlippableQuad L.triangulation v₁ v₂ v₃ v₄) :
    (flipQuadLabelled L hflip).label (diagonalToChord (quadDiag24 hflip.hq)) =
      ptolemyTransform (L.label (quadSide12 hflip.hq)) (L.label (quadSide23 hflip.hq))
        (L.label (quadSide34 hflip.hq)) (L.label (quadSide41 hflip.hq))
        (L.label (diagonalToChord (quadDiag13 hflip.hq))) := by
  simp [flipQuadLabelled]

/-- Any chord distinct from the newly inserted diagonal keeps its label in
`flipQuadLabelled L hflip`. -/
theorem flipQuadLabelled_label_of_ne {m : ℕ} {K : Type*} [Field K]
    (L : LabelledTriangulation m K) {v₁ v₂ v₃ v₄ : Fin m}
    (hflip : FlippableQuad L.triangulation v₁ v₂ v₃ v₄) {c : PolygonChord m}
    (hne : c ≠ diagonalToChord (quadDiag24 hflip.hq)) :
    (flipQuadLabelled L hflip).label c = L.label c := by
  rw [flipQuadLabelled_label, ite_eq_right_iff]
  exact fun h => (hne h).elim

/-- Flipping back across `(v₂, v₃, v₄, v₁)` restores all active chord labels of `L` whenever
`L.label e ≠ 0` and `L.label e₁₂ * L.label e₃₄ + L.label e₂₃ * L.label e₄₁ ≠ 0`. -/
theorem flipQuadLabelled_involutive_eq_on_active {m : ℕ} {K : Type*} [Field K]
    (L : LabelledTriangulation m K) {v₁ v₂ v₃ v₄ : Fin m}
    (hflip : FlippableQuad L.triangulation v₁ v₂ v₃ v₄)
    (he : L.label (diagonalToChord (quadDiag13 hflip.hq)) ≠ 0)
    (hnum : L.label (quadSide12 hflip.hq) * L.label (quadSide34 hflip.hq) +
      L.label (quadSide23 hflip.hq) * L.label (quadSide41 hflip.hq) ≠ 0) :
    (flipQuadLabelled (flipQuadLabelled L hflip) hflip.rotate).EqOnActive L := by
  refine ⟨flipQuadTriangulation_involutive L.triangulation hflip, ?_⟩
  intro c hc
  simp only [flipQuadLabelled]
  have h13_24 : diagonalToChord (quadDiag13 hflip.hq.rotate) =
      diagonalToChord (quadDiag24 hflip.hq) := rfl
  have h24_13 : diagonalToChord (quadDiag24 hflip.hq.rotate) =
      diagonalToChord (quadDiag13 hflip.hq) := by
    simp only [diagonalToChord_quadDiag24, diagonalToChord_quadDiag13]
    exact polygonChordOfNe_comm v₃ v₁ hflip.hq.rotate.ne₂₄
  have hs12 : quadSide12 hflip.hq.rotate = quadSide23 hflip.hq := rfl
  have hs23 : quadSide23 hflip.hq.rotate = quadSide34 hflip.hq := rfl
  have hs34 : quadSide34 hflip.hq.rotate = quadSide41 hflip.hq := rfl
  have hs41 : quadSide41 hflip.hq.rotate = quadSide12 hflip.hq := rfl
  rw [h13_24, h24_13, hs12, hs23, hs34, hs41]
  have hne12 : quadSide12 hflip.hq ≠ diagonalToChord (quadDiag24 hflip.hq) := by
    rw [ne_eq, diagonalToChord_quadDiag24, polygonChord_eq_iff_lo_hi]
    simp only [quadSide12, polygonChordLo_ofNe, polygonChordHi_ofNe]
    rcases hflip.hq with h | h | h | h <;> omega
  have hne23 : quadSide23 hflip.hq ≠ diagonalToChord (quadDiag24 hflip.hq) := by
    rw [ne_eq, diagonalToChord_quadDiag24, polygonChord_eq_iff_lo_hi]
    simp only [quadSide23, polygonChordLo_ofNe, polygonChordHi_ofNe]
    rcases hflip.hq with h | h | h | h <;> omega
  have hne34 : quadSide34 hflip.hq ≠ diagonalToChord (quadDiag24 hflip.hq) := by
    rw [ne_eq, diagonalToChord_quadDiag24, polygonChord_eq_iff_lo_hi]
    simp only [quadSide34, polygonChordLo_ofNe, polygonChordHi_ofNe]
    rcases hflip.hq with h | h | h | h <;> omega
  have hne41 : quadSide41 hflip.hq ≠ diagonalToChord (quadDiag24 hflip.hq) := by
    rw [ne_eq, diagonalToChord_quadDiag24, polygonChord_eq_iff_lo_hi]
    simp only [quadSide41, polygonChordLo_ofNe, polygonChordHi_ofNe]
    rcases hflip.hq with h | h | h | h <;> omega
  by_cases hc13 : c = diagonalToChord (quadDiag13 hflip.hq)
  · subst hc13
    simp only [↓reduceIte, hne12, hne23, hne34, hne41]
    rw [ptolemyTransform_cyclic, ptolemyTransform_involutive he hnum]
  · have hc24 : c ≠ diagonalToChord (quadDiag24 hflip.hq) := by
      intro heq
      subst heq
      have hcL : HasChord L.triangulation (diagonalToChord (quadDiag24 hflip.hq)) := by
        dsimp only [flipQuadLabelled] at hc
        rw [flipQuadTriangulation_involutive] at hc
        exact hc
      exact L.triangulation.not_crosses_of_mem hflip.hdiag (diagonal_mem_of_hasChord hcL)
        (crosses_quadDiag13_quadDiag24 hflip.hq)
    simp only [hc13, hc24, ↓reduceIte]

/-- Flipping back across `(v₂, v₃, v₄, v₁)` restores `L` identically whenever `L.label e ≠ 0`,
`L.label e₁₂ * L.label e₃₄ + L.label e₂₃ * L.label e₄₁ ≠ 0`, and `L.label e'` equals the
Ptolemy transform of `L.label e`. -/
theorem flipQuadLabelled_involutive {m : ℕ} {K : Type*} [Field K]
    (L : LabelledTriangulation m K) {v₁ v₂ v₃ v₄ : Fin m}
    (hflip : FlippableQuad L.triangulation v₁ v₂ v₃ v₄)
    (he : L.label (diagonalToChord (quadDiag13 hflip.hq)) ≠ 0)
    (hnum : L.label (quadSide12 hflip.hq) * L.label (quadSide34 hflip.hq) +
      L.label (quadSide23 hflip.hq) * L.label (quadSide41 hflip.hq) ≠ 0)
    (hoff : L.label (diagonalToChord (quadDiag24 hflip.hq)) =
      ptolemyTransform (L.label (quadSide12 hflip.hq)) (L.label (quadSide23 hflip.hq))
        (L.label (quadSide34 hflip.hq)) (L.label (quadSide41 hflip.hq))
        (L.label (diagonalToChord (quadDiag13 hflip.hq)))) :
    flipQuadLabelled (flipQuadLabelled L hflip) hflip.rotate = L := by
  have hact := flipQuadLabelled_involutive_eq_on_active L hflip he hnum
  ext c
  · rw [congrArg PolygonTriangulation.diagonals hact.1]
  · have h24_13 : diagonalToChord (quadDiag24 hflip.hq.rotate) =
        diagonalToChord (quadDiag13 hflip.hq) := by
      simp only [diagonalToChord_quadDiag24, diagonalToChord_quadDiag13]
      exact polygonChordOfNe_comm v₃ v₁ hflip.hq.rotate.ne₂₄
    by_cases hc24 : c = diagonalToChord (quadDiag24 hflip.hq)
    · subst hc24
      have h13_ne_24 : diagonalToChord (quadDiag24 hflip.hq) ≠
          diagonalToChord (quadDiag13 hflip.hq) := by
        intro heq
        have h' : quadDiag24 hflip.hq = quadDiag13 hflip.hq := diagonalToChord_injective heq
        have hcr := crosses_quadDiag13_quadDiag24 hflip.hq
        rw [← h'] at hcr
        exact PolygonDiagonal.not_crosses_self _ hcr
      have h13_24 : diagonalToChord (quadDiag13 hflip.hq.rotate) =
          diagonalToChord (quadDiag24 hflip.hq) := rfl
      simp only [flipQuadLabelled, h24_13, h13_24, h13_ne_24, ↓reduceIte, hoff]
    · by_cases hc13 : c = diagonalToChord (quadDiag13 hflip.hq)
      · have hcMem : HasChord
            (flipQuadLabelled (flipQuadLabelled L hflip) hflip.rotate).triangulation c := by
          dsimp only [flipQuadLabelled]
          rw [flipQuadTriangulation_involutive]
          exact Or.inr ⟨quadDiag13 hflip.hq, hflip.hdiag, hc13.symm⟩
        exact hact.2 c hcMem
      · simp only [flipQuadLabelled, h24_13, hc13, hc24, ↓reduceIte]

end QuadrilateralFlips

end

end Papers.arxiv_2305_11945
