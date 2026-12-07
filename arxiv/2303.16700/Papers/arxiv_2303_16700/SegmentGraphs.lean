module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v2), https://arxiv.org/abs/2303.16700v2.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_16700.Defs

/-!
# Closed Segments, Disjointness Graphs, and Crossing Geometry

Closed straight-line segments `SegmentOf P`, edge disjointness graphs $D(P)$
(`segmentDisjointnessGraph P`), proper segment crossings, and the four-point crossing exclusion
lemma, adapted from Section 1 of J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
*Disjointness graphs of segments in $\mathbb{R}^2$ are almost all hamiltonian*
(`arXiv:2303.16700v2`).

## Main declarations

- **Closed straight-line segments and edge disjointness graphs**:
  - `pointSegments`, `SegmentOf`, `segment_eq_segment_iff`, `mkSegmentOf`, `sym2Segment`,
    `offDiagSym2EquivSegmentOf`, `card_segmentOf`, `natCard_segmentOf`.
  - `segmentDisjointnessGraph`, `pairDisjointnessGraph`, `segmentDisjointnessGraphIsoPair`.
- **Proper segment crossings and four-point crossing exclusion**:
  - `SegmentsCrossProperly`, `not_disjoint_segment_iff_cross`,
    `segmentsCrossProperly_of_orientDet_mul_neg`, `segmentsCrossProperly_iff_orientDet`,
    `segmentsCrossProperly_iff_tripleOrientation`, `disjoint_segment_iff_tripleOrientation`,
    `disjoint_opposite_of_segmentsCrossProperly`.

## Source correspondence

- Section 1 (`Hamiltonicity.tex`, lines 199–256):
  - Segments $\mathcal{P}$ and edge disjointness graph $D(P)$: `pointSegments`, `SegmentOf`,
    `segmentDisjointnessGraph`.
  - Orientation-sign crossing criterion and four-point crossing exclusion:
    `SegmentsCrossProperly`, `segmentsCrossProperly_iff_tripleOrientation`,
    `disjoint_segment_iff_tripleOrientation`, `disjoint_opposite_of_segmentsCrossProperly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_16700

open SimpleGraph

/-! ### 1. Closed Straight-Line Segments and Edge Disjointness Graphs -/

section SegmentsAndGraph

/-- Set $\mathcal{P}$ of all closed straight-line segments `segment ℝ x y` joining two distinct
endpoints `x, y ∈ P`. -/
def pointSegments (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {s | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ s = segment ℝ x y}

/-- Definitional unfolding of `pointSegments`. -/
theorem pointSegments_def (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    pointSegments P = {s | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ s = segment ℝ x y} := rfl

@[simp, grind =]
theorem mem_pointSegments_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {s : Set (EuclideanSpace ℝ (Fin 2))} :
    s ∈ pointSegments P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ s = segment ℝ x y := Iff.rfl

/-- Type of closed straight-line segments determined by pairs of distinct points in `P`. -/
def SegmentOf (P : Finset (EuclideanSpace ℝ (Fin 2))) : Type :=
  ↥(pointSegments P)

@[ext]
theorem SegmentOf.ext {P : Finset (EuclideanSpace ℝ (Fin 2))} {s t : SegmentOf P}
    (h : s.1 = t.1) : s = t :=
  Subtype.ext h

private lemma dist_le_of_mem_segment {u v z w : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ segment ℝ u v) (hw : w ∈ segment ℝ u v) :
    dist z w ≤ dist u v := by
  rw [segment_eq_image'] at hz hw
  rcases hz with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rcases hw with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hsub : (u + s • (v - u)) - (u + t • (v - u)) = (s - t) • (v - u) := by rw [sub_smul]; abel
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, dist_comm u v, dist_eq_norm]
  have habs : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [norm_nonneg (v - u)]

private lemma endpoints_of_mem_segment_of_dist_eq {u v z w : EuclideanSpace ℝ (Fin 2)}
    (huv : u ≠ v) (hz : z ∈ segment ℝ u v) (hw : w ∈ segment ℝ u v)
    (hd : dist z w = dist u v) :
    (z = u ∧ w = v) ∨ (z = v ∧ w = u) := by
  rw [segment_eq_image'] at hz hw
  rcases hz with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rcases hw with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hsub : (u + s • (v - u)) - (u + t • (v - u)) = (s - t) • (v - u) := by rw [sub_smul]; abel
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, dist_comm u v, dist_eq_norm] at hd
  have hpos : 0 < ‖v - u‖ := norm_sub_pos_iff.mpr huv.symm
  have habs : |s - t| = 1 := by nlinarith
  rcases abs_eq (zero_le_one' ℝ) |>.mp habs with hst | hst
  · right
    have hs : s = 1 := by linarith
    have ht : t = 0 := by linarith
    subst hs ht; simp
  · left
    have hs : s = 0 := by linarith
    have ht : t = 1 := by linarith
    subst hs ht; simp

/-- Two nondegenerate closed segments in the Euclidean plane are equal as sets if and only if they
have the same unordered pair of endpoints. -/
theorem segment_eq_segment_iff {x y u v : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) (huv : u ≠ v) :
    segment ℝ x y = segment ℝ u v ↔ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) = {u, v} := by
  constructor
  · intro hseg
    have hxuv : x ∈ segment ℝ u v := hseg ▸ left_mem_segment ℝ x y
    have hyuv : y ∈ segment ℝ u v := hseg ▸ right_mem_segment ℝ x y
    have huvxy : u ∈ segment ℝ x y := hseg.symm ▸ left_mem_segment ℝ u v
    have hvvxy : v ∈ segment ℝ x y := hseg.symm ▸ right_mem_segment ℝ u v
    have hd : dist x y = dist u v :=
      le_antisymm (dist_le_of_mem_segment hxuv hyuv) (dist_le_of_mem_segment huvxy hvvxy)
    rcases endpoints_of_mem_segment_of_dist_eq huv hxuv hyuv hd with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]
    · rw [hx, hy, Set.pair_comm]
  · intro hset
    have hx : x ∈ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))) := hset ▸ Set.mem_insert x {y}
    have hy : y ∈ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hset ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
    · exact False.elim (hxy (hxu.trans hyu.symm))
    · rw [hxu, hyv]
    · rw [hxv, hyu, segment_symm]
    · exact False.elim (hxy (hxv.trans hyv.symm))

/-- Constructs the segment of `P` with distinct endpoints `x, y ∈ P`. -/
def mkSegmentOf {P : Finset (EuclideanSpace ℝ (Fin 2))} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) : SegmentOf P :=
  ⟨segment ℝ x y, x, hx, y, hy, hxy, rfl⟩

/-- Definitional unfolding of `mkSegmentOf`. -/
theorem mkSegmentOf_def {P : Finset (EuclideanSpace ℝ (Fin 2))} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    mkSegmentOf hx hy hxy = ⟨segment ℝ x y, x, hx, y, hy, hxy, rfl⟩ := rfl

@[simp, grind =]
theorem mkSegmentOf_val {P : Finset (EuclideanSpace ℝ (Fin 2))} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    (mkSegmentOf hx hy hxy).1 = segment ℝ x y := rfl

/-- Reversing the endpoint order yields the same `SegmentOf P`. -/
theorem mkSegmentOf_comm {P : Finset (EuclideanSpace ℝ (Fin 2))} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    mkSegmentOf hx hy hxy = mkSegmentOf hy hx hxy.symm :=
  SegmentOf.ext (segment_symm ℝ x y)

@[simp, grind =]
theorem mkSegmentOf_eq_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y u v : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v) :
    mkSegmentOf hx hy hxy = mkSegmentOf hu hv huv ↔
      ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) = {u, v} := by
  rw [SegmentOf.ext_iff, mkSegmentOf_val, mkSegmentOf_val, segment_eq_segment_iff hxy huv]

/-- Closed segment in `ℝ²` associated to an unordered pair `e : Sym2 ↥P`. -/
def sym2Segment (P : Finset (EuclideanSpace ℝ (Fin 2))) (e : Sym2 ↥P) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Sym2.lift ⟨fun a b : ↥P ↦ segment ℝ a.1 b.1, fun a b ↦ segment_symm ℝ a.1 b.1⟩ e

/-- Definitional unfolding of `sym2Segment`. -/
theorem sym2Segment_def (P : Finset (EuclideanSpace ℝ (Fin 2))) (e : Sym2 ↥P) :
    sym2Segment P e =
      Sym2.lift ⟨fun a b : ↥P ↦ segment ℝ a.1 b.1, fun a b ↦ segment_symm ℝ a.1 b.1⟩ e := rfl

@[simp, grind =]
theorem sym2Segment_mk (P : Finset (EuclideanSpace ℝ (Fin 2))) (a b : ↥P) :
    sym2Segment P s(a, b) = segment ℝ a.1 b.1 := rfl

private lemma ne_val_of_not_isDiag {P : Finset (EuclideanSpace ℝ (Fin 2))} {a b : ↥P}
    (h : ¬ (s(a, b) : Sym2 ↥P).IsDiag) : a.1 ≠ b.1 :=
  fun hab ↦ h (Sym2.mk_isDiag_iff.mpr (Subtype.ext hab))

private lemma not_isDiag_of_ne_val {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    ¬ (s(⟨x, hx⟩, ⟨y, hy⟩) : Sym2 ↥P).IsDiag :=
  fun h ↦ hxy (congrArg Subtype.val (Sym2.mk_isDiag_iff.mp h))

/-- Canonical bijection between non-diagonal unordered pairs of points in `P` and `SegmentOf P`. -/
noncomputable def offDiagSym2EquivSegmentOf (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    {e : Sym2 ↥P // ¬ e.IsDiag} ≃ SegmentOf P :=
  Equiv.ofBijective
    (fun e : {e : Sym2 ↥P // ¬ e.IsDiag} ↦ (⟨sym2Segment P e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b => exact ⟨a.1, a.2, b.1, b.2, ne_val_of_not_isDiag he, rfl⟩⟩ : SegmentOf P))
    ⟨by
      rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ heq
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          have h₁' := ne_val_of_not_isDiag h₁
          have hseg : segment ℝ a.1 b.1 = segment ℝ c.1 d.1 := congrArg Subtype.val heq
          rw [segment_eq_segment_iff h₁' (ne_val_of_not_isDiag h₂)] at hseg
          have ha : a.1 ∈ ({c.1, d.1} : Set (EuclideanSpace ℝ (Fin 2))) :=
            hseg ▸ Set.mem_insert a.1 {b.1}
          have hb : b.1 ∈ ({c.1, d.1} : Set (EuclideanSpace ℝ (Fin 2))) :=
            hseg ▸ Set.mem_insert_of_mem a.1 (Set.mem_singleton b.1)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          apply Subtype.ext
          rw [Sym2.eq_iff]
          rcases ha with hac | had <;> rcases hb with hbc | hbd
          · exact False.elim (h₁' (hac.trans hbc.symm))
          · exact Or.inl ⟨Subtype.ext hac, Subtype.ext hbd⟩
          · exact Or.inr ⟨Subtype.ext had, Subtype.ext hbc⟩
          · exact False.elim (h₁' (had.trans hbd.symm)),
     by
      rintro ⟨_, x, hx, y, hy, hxy, rfl⟩
      exact ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), not_isDiag_of_ne_val hx hy hxy⟩, rfl⟩⟩

@[simp]
theorem offDiagSym2EquivSegmentOf_val (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (e : {e : Sym2 ↥P // ¬ e.IsDiag}) :
    (offDiagSym2EquivSegmentOf P e).1 = sym2Segment P e.1 :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ e)

@[simp]
theorem offDiagSym2EquivSegmentOf_apply_mk (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {a b : ↥P} (h : ¬ (s(a, b) : Sym2 ↥P).IsDiag) :
    offDiagSym2EquivSegmentOf P ⟨s(a, b), h⟩ =
      mkSegmentOf a.2 b.2 (fun hab ↦ h (Sym2.mk_isDiag_iff.mpr (Subtype.ext hab))) := by
  apply SegmentOf.ext
  rw [offDiagSym2EquivSegmentOf_val, sym2Segment_mk, mkSegmentOf_val]

@[simp]
theorem offDiagSym2EquivSegmentOf_symm_mkSegmentOf {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    (offDiagSym2EquivSegmentOf P).symm (mkSegmentOf hx hy hxy) =
      ⟨s(⟨x, hx⟩, ⟨y, hy⟩),
        fun h ↦ hxy (congrArg Subtype.val (Sym2.mk_isDiag_iff.mp h))⟩ := by
  apply (offDiagSym2EquivSegmentOf P).injective
  rw [Equiv.apply_symm_apply, offDiagSym2EquivSegmentOf_apply_mk]

/-- Canonical `Fintype` instance on `SegmentOf P` transported along `offDiagSym2EquivSegmentOf P`.
-/
noncomputable instance instFintypeSegmentOf (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Fintype (SegmentOf P) :=
  let _ := Classical.decEq ↥P
  Fintype.ofEquiv {e : Sym2 ↥P // ¬ e.IsDiag} (offDiagSym2EquivSegmentOf P)

/-- Canonical `DecidableEq` instance on `SegmentOf P`. -/
noncomputable instance instDecidableEqSegmentOf (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    DecidableEq (SegmentOf P) :=
  Classical.decEq _

@[simp]
theorem card_segmentOf (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Fintype.card (SegmentOf P) = P.card.choose 2 := by
  classical
  have hcard : Fintype.card (SegmentOf P) = Fintype.card {e : Sym2 ↥P // ¬ e.IsDiag} :=
    Fintype.card_congr (offDiagSym2EquivSegmentOf P).symm
  rw [hcard, Sym2.card_subtype_not_diag, Fintype.card_coe]

/-- The `Nat.card` of `SegmentOf P` equals `P.card.choose 2`. -/
theorem natCard_segmentOf (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Nat.card (SegmentOf P) = P.card.choose 2 := by
  rw [Nat.card_eq_fintype_card, card_segmentOf]

/-- Edge disjointness graph $D(P)$ on the closed segments `SegmentOf P`, where two segments are
adjacent if and only if they are disjoint subsets of the plane. -/
def segmentDisjointnessGraph (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    SimpleGraph (SegmentOf P) where
  Adj s t := Disjoint s.1 t.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun s hs ↦ by
    rcases s with ⟨_, x, _, y, _, _, rfl⟩
    exact Set.disjoint_left.mp hs (left_mem_segment ℝ x y) (left_mem_segment ℝ x y)⟩

/-- Definitional characterization of adjacency in `segmentDisjointnessGraph P`. -/
theorem segmentDisjointnessGraph_def (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (s t : SegmentOf P) :
    (segmentDisjointnessGraph P).Adj s t = Disjoint s.1 t.1 := rfl

@[simp, grind =]
theorem segmentDisjointnessGraph_adj (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (s t : SegmentOf P) :
    (segmentDisjointnessGraph P).Adj s t ↔ Disjoint s.1 t.1 := Iff.rfl

/-- Combinatorial presentation of the edge disjointness graph $D(P)$ on
`{e : Sym2 ↥P // ¬ e.IsDiag}`. -/
def pairDisjointnessGraph (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    SimpleGraph {e : Sym2 ↥P // ¬ e.IsDiag} where
  Adj e₁ e₂ := Disjoint (sym2Segment P e₁.1) (sym2Segment P e₂.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun ⟨e, _⟩ hs ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      exact Set.disjoint_left.mp hs (left_mem_segment ℝ a.1 b.1) (left_mem_segment ℝ a.1 b.1)⟩

@[simp, grind =]
theorem pairDisjointnessGraph_adj (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (e₁ e₂ : {e : Sym2 ↥P // ¬ e.IsDiag}) :
    (pairDisjointnessGraph P).Adj e₁ e₂ ↔ Disjoint (sym2Segment P e₁.1) (sym2Segment P e₂.1) :=
  Iff.rfl

/-- Canonical graph isomorphism between `segmentDisjointnessGraph P` and `pairDisjointnessGraph P`.
-/
noncomputable def segmentDisjointnessGraphIsoPair (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    segmentDisjointnessGraph P ≃g pairDisjointnessGraph P where
  toEquiv := (offDiagSym2EquivSegmentOf P).symm
  map_rel_iff' := by
    intro s t
    rw [pairDisjointnessGraph_adj, segmentDisjointnessGraph_adj]
    have hs : sym2Segment P ((offDiagSym2EquivSegmentOf P).symm s).1 = s.1 := by
      rw [← offDiagSym2EquivSegmentOf_val, Equiv.apply_symm_apply]
    have ht : sym2Segment P ((offDiagSym2EquivSegmentOf P).symm t).1 = t.1 := by
      rw [← offDiagSym2EquivSegmentOf_val, Equiv.apply_symm_apply]
    rw [hs, ht]

@[simp]
theorem segmentDisjointnessGraphIsoPair_apply (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (s : SegmentOf P) :
    segmentDisjointnessGraphIsoPair P s = (offDiagSym2EquivSegmentOf P).symm s := rfl

@[simp]
theorem segmentDisjointnessGraphIsoPair_symm_apply (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (e : {e : Sym2 ↥P // ¬ e.IsDiag}) :
    (segmentDisjointnessGraphIsoPair P).symm e = offDiagSym2EquivSegmentOf P e := rfl

end SegmentsAndGraph

/-! ### 2. Geometric Crossing Criterion and Four-Point Crossing Exclusion -/

section CrossingGeometry

/-- Two closed segments with endpoints `(a, b)` and `(c, d)` cross properly if all four endpoints
are pairwise distinct and their open interiors `openSegment ℝ a b` and `openSegment ℝ c d`
intersect. -/
def SegmentsCrossProperly (a b c d : EuclideanSpace ℝ (Fin 2)) : Prop :=
  a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty

/-- Definitional unfolding of `SegmentsCrossProperly`. -/
theorem segmentsCrossProperly_def (a b c d : EuclideanSpace ℝ (Fin 2)) :
    SegmentsCrossProperly a b c d =
      (a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
        (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty) := rfl

/-- Proper crossing is symmetric under swapping the endpoints of the first segment. -/
theorem SegmentsCrossProperly.symm_left {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsCrossProperly a b c d) : SegmentsCrossProperly b a c d := by
  rcases h with ⟨hab, hcd, hac, had, hbc, hbd, z, hzab, hzcd⟩
  exact ⟨hab.symm, hcd, hbc, hbd, hac, had, z, openSegment_symm ℝ a b ▸ hzab, hzcd⟩

/-- Proper crossing is symmetric under swapping the endpoints of the second segment. -/
theorem SegmentsCrossProperly.symm_right {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsCrossProperly a b c d) : SegmentsCrossProperly a b d c := by
  rcases h with ⟨hab, hcd, hac, had, hbc, hbd, z, hzab, hzcd⟩
  exact ⟨hab, hcd.symm, had, hac, hbd, hbc, z, hzab, openSegment_symm ℝ c d ▸ hzcd⟩

/-- Proper crossing is symmetric between the two segments. -/
theorem SegmentsCrossProperly.comm {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsCrossProperly a b c d) : SegmentsCrossProperly c d a b := by
  rcases h with ⟨hab, hcd, hac, had, hbc, hbd, z, hzab, hzcd⟩
  exact ⟨hcd, hab, hac.symm, hbc.symm, had.symm, hbd.symm, z, hzcd, hzab⟩

/-- Properly crossing segments are not disjoint. -/
theorem SegmentsCrossProperly.not_disjoint_segment {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsCrossProperly a b c d) :
    ¬ Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rcases h with ⟨_, _, _, _, _, _, z, hzab, hzcd⟩
  exact Set.not_disjoint_iff.mpr ⟨z, openSegment_subset_segment ℝ a b hzab,
    openSegment_subset_segment ℝ c d hzcd⟩

private lemma eq_or_mem_openSegment_of_mem_segment {x y z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ segment ℝ x y) :
    z = x ∨ z = y ∨ z ∈ openSegment ℝ x y := by
  rw [segment_eq_image] at hz
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · left; simp
  · rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · right; left; simp
    · right; right; rw [openSegment_eq_image]; exact ⟨t, ⟨ht0', ht1'⟩, rfl⟩

/-- For four pairwise distinct points `a, b, c, d` in a general-position planar set `P`, the closed
segments `segment ℝ a b` and `segment ℝ c d` intersect if and only if they cross properly. -/
theorem not_disjoint_segment_iff_cross {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) {a b c d : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ¬ Disjoint (segment ℝ a b) (segment ℝ c d) ↔ SegmentsCrossProperly a b c d := by
  refine ⟨fun hnd ↦ ?_, SegmentsCrossProperly.not_disjoint_segment⟩
  rw [Set.not_disjoint_iff] at hnd
  rcases hnd with ⟨z, hzab, hzcd⟩
  have hgp := isInGeneralPosition_iff_orientDet_ne_zero.mp hP
  have hzab_open : z ∈ openSegment ℝ a b := by
    rcases eq_or_mem_openSegment_of_mem_segment hzab with rfl | rfl | hopen
    · exact False.elim (hgp hc hd ha hcd had.symm hac.symm (orientDet_eq_zero_of_mem_segment hzcd))
    · exact False.elim (hgp hc hd hb hcd hbd.symm hbc.symm (orientDet_eq_zero_of_mem_segment hzcd))
    · exact hopen
  have hzcd_open : z ∈ openSegment ℝ c d := by
    rcases eq_or_mem_openSegment_of_mem_segment hzcd with rfl | rfl | hopen
    · exact False.elim (hgp ha hb hc hab hbc hac (orientDet_eq_zero_of_mem_segment hzab))
    · exact False.elim (hgp ha hb hd hab hbd had (orientDet_eq_zero_of_mem_segment hzab))
    · exact hopen
  exact ⟨hab, hcd, hac, had, hbc, hbd, z, hzab_open, hzcd_open⟩

private lemma div_sub_mem_Ioo_of_mul_neg {x y : ℝ} (hxy : x * y < 0) :
    x / (x - y) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hne : x - y ≠ 0 := fun h ↦ by rw [sub_eq_zero.mp h] at hxy; nlinarith [sq_nonneg y]
  have h1 : 1 - x / (x - y) = (-y) / (x - y) := by field_simp [hne]; ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ⟨div_pos_of_neg_of_neg hx (by nlinarith), sub_pos.mp ?_⟩
    rw [h1]; exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
  · simp at hxy
  · refine ⟨div_pos hx (by nlinarith), sub_pos.mp ?_⟩
    rw [h1]; exact div_pos (by nlinarith) (by nlinarith)

/-- Opposite orientation determinants on both pairs `(a, b; c, d)` and `(c, d; a, b)` force proper
crossing of `segment ℝ a b` and `segment ℝ c d`. -/
theorem segmentsCrossProperly_of_orientDet_mul_neg {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab_det : orientDet a b c * orientDet a b d < 0)
    (hcd_det : orientDet c d a * orientDet c d b < 0) :
    SegmentsCrossProperly a b c d := by
  have hab : a ≠ b := fun h ↦ by
    rw [h, orientDet_self_left, zero_mul] at hab_det; exact lt_irrefl 0 hab_det
  have hcd : c ≠ d := fun h ↦ by
    rw [h, orientDet_self_left, zero_mul] at hcd_det; exact lt_irrefl 0 hcd_det
  have hac : a ≠ c := fun h ↦ by
    rw [← h, orientDet_self_mid, zero_mul] at hab_det; exact lt_irrefl 0 hab_det
  have had : a ≠ d := fun h ↦ by
    rw [← h, orientDet_self_mid, mul_zero] at hab_det; exact lt_irrefl 0 hab_det
  have hbc : b ≠ c := fun h ↦ by
    rw [← h, orientDet_self_right, zero_mul] at hab_det; exact lt_irrefl 0 hab_det
  have hbd : b ≠ d := fun h ↦ by
    rw [← h, orientDet_self_right, mul_zero] at hab_det; exact lt_irrefl 0 hab_det
  let D : ℝ := orientDet a b c - orientDet a b d
  have hD_eq : (-orientDet c d a) - (-orientDet c d b) = D := by simp only [D, orientDet_eq]; ring
  have hD_ne : D ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h] at hab_det; nlinarith [sq_nonneg (orientDet a b d)]
  let t : ℝ := (-orientDet c d a) / D
  let s : ℝ := orientDet a b c / D
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hmul : (-orientDet c d a) * (-orientDet c d b) < 0 := by linarith
    simpa only [t, hD_eq] using div_sub_mem_Ioo_of_mul_neg hmul
  have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := div_sub_mem_Ioo_of_mul_neg hab_det
  refine ⟨hab, hcd, hac, had, hbc, hbd, (1 - t) • a + t • b, ?_, ?_⟩
  · rw [openSegment_eq_image]; exact ⟨t, ht_mem, rfl⟩
  · rw [openSegment_eq_image]
    refine ⟨s, hs_mem, planePoint_ext ?_ ?_⟩ <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t, s];
       field_simp [hD_ne]; simp only [D, orientDet_eq]; ring)

/-- For points `a, b, c, d` in a general-position planar set `P`, the segments `segment ℝ a b` and
`segment ℝ c d` cross properly if and only if `c, d` lie on strictly opposite sides of line `ab`
and `a, b` lie on strictly opposite sides of line `cd`. -/
theorem segmentsCrossProperly_iff_orientDet {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) {a b c d : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) :
    SegmentsCrossProperly a b c d ↔
      orientDet a b c * orientDet a b d < 0 ∧ orientDet c d a * orientDet c d b < 0 := by
  refine ⟨fun hcross ↦ ?_, fun ⟨h₁, h₂⟩ ↦ segmentsCrossProperly_of_orientDet_mul_neg h₁ h₂⟩
  rcases hcross with ⟨hab, hcd, hac, had, hbc, _, z, hzab, hzcd⟩
  rw [openSegment_eq_image] at hzab hzcd
  rcases hzab with ⟨t, ⟨ht0, ht1⟩, hzt⟩
  rcases hzcd with ⟨s, ⟨hs0, hs1⟩, hzs⟩
  dsimp only at hzt hzs
  have hgp := isInGeneralPosition_iff_orientDet_ne_zero.mp hP
  have habc_sq : 0 < orientDet a b c ^ 2 := sq_pos_of_ne_zero (hgp ha hb hc hab hbc hac)
  have hcda_sq : 0 < orientDet c d a ^ 2 :=
    sq_pos_of_ne_zero (hgp hc hd ha hcd had.symm hac.symm)
  have hz_ab : orientDet a b z = 0 := by
    rw [← hzt, orientDet_affineComb_right, orientDet_self_mid, orientDet_self_right]; ring
  have hz_cd : orientDet c d z = 0 := by
    rw [← hzs, orientDet_affineComb_right, orientDet_self_mid, orientDet_self_right]; ring
  have hs_rel : (1 - s) * orientDet a b c + s * orientDet a b d = 0 := by
    rw [← orientDet_affineComb_right, hzs, hz_ab]
  have ht_rel : (1 - t) * orientDet c d a + t * orientDet c d b = 0 := by
    rw [← orientDet_affineComb_right, hzt, hz_cd]
  constructor
  · have hprod : s * (orientDet a b c * orientDet a b d) = -(1 - s) * orientDet a b c ^ 2 := by
      linear_combination orientDet a b c * hs_rel
    nlinarith
  · have hprod : t * (orientDet c d a * orientDet c d b) = -(1 - t) * orientDet c d a ^ 2 := by
      linear_combination orientDet c d a * ht_rel
    nlinarith

private lemma mul_neg_iff_tripleOrientation_eq_neg {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hc : orientDet a b c ≠ 0) (hd : orientDet a b d ≠ 0) :
    orientDet a b c * orientDet a b d < 0 ↔
      tripleOrientation a b c = -tripleOrientation a b d := by
  rw [tripleOrientation_def, tripleOrientation_def]
  dsimp only
  rcases lt_or_gt_of_ne hc with hc' | hc' <;> rcases lt_or_gt_of_ne hd with hd' | hd'
  · rw [sign_neg hc', sign_neg hd']
    exact iff_of_false (not_lt_of_gt (mul_pos_of_neg_of_neg hc' hd')) (by decide)
  · rw [sign_neg hc', sign_pos hd']
    exact iff_of_true (mul_neg_of_neg_of_pos hc' hd') (by decide)
  · rw [sign_pos hc', sign_neg hd']
    exact iff_of_true (mul_neg_of_pos_of_neg hc' hd') (by decide)
  · rw [sign_pos hc', sign_pos hd']
    exact iff_of_false (not_lt_of_gt (mul_pos hc' hd')) (by decide)

/-- Orientation-sign characterization of proper crossing for four pairwise distinct points in a
general-position planar set `P`. -/
theorem segmentsCrossProperly_iff_tripleOrientation {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) {a b c d : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    SegmentsCrossProperly a b c d ↔
      tripleOrientation a b c = -tripleOrientation a b d ∧
        tripleOrientation c d a = -tripleOrientation c d b := by
  have hgp := isInGeneralPosition_iff_orientDet_ne_zero.mp hP
  rw [segmentsCrossProperly_iff_orientDet hP ha hb hc hd,
    mul_neg_iff_tripleOrientation_eq_neg (hgp ha hb hc hab hbc hac) (hgp ha hb hd hab hbd had),
    mul_neg_iff_tripleOrientation_eq_neg (hgp hc hd ha hcd had.symm hac.symm)
      (hgp hc hd hb hcd hbd.symm hbc.symm)]

/-- Purely combinatorial orientation-sign criterion for disjointness of two closed segments of a
general-position planar point set `P`: `segment ℝ x y` and `segment ℝ u v` are disjoint if and only
if they share no endpoint and fail the proper-crossing sign condition. -/
theorem disjoint_segment_iff_tripleOrientation {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) {x y u v : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
    (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v) :
    Disjoint (segment ℝ x y) (segment ℝ u v) ↔
      Disjoint ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) {u, v} ∧
        ¬ (tripleOrientation x y u = -tripleOrientation x y v ∧
          tripleOrientation u v x = -tripleOrientation u v y) := by
  by_cases hend : Disjoint ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) {u, v}
  · have hsep := hend
    simp only [Set.disjoint_insert_left, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.disjoint_singleton_left, not_or] at hsep
    rcases hsep with ⟨⟨hxu, hxv⟩, ⟨hyu, hyv⟩⟩
    rw [← not_iff_not]
    push Not
    rw [not_disjoint_segment_iff_cross hP hx hy hu hv hxy huv hxu hxv hyu hyv,
      segmentsCrossProperly_iff_tripleOrientation hP hx hy hu hv hxy huv hxu hxv hyu hyv]
    exact ⟨fun ⟨h1, h2⟩ _ ↦ ⟨h1, h2⟩, fun h ↦ h hend⟩
  · refine ⟨fun hdisj ↦ False.elim (hend ?_), fun ⟨h, _⟩ ↦ False.elim (hend h)⟩
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    have hzxy : z ∈ segment ℝ x y := by
      rcases Set.mem_insert_iff.mp hz₁ with rfl | hzy
      · exact left_mem_segment ℝ z y
      · rw [Set.mem_singleton_iff.mp hzy]; exact right_mem_segment ℝ x y
    have hzuv : z ∈ segment ℝ u v := by
      rcases Set.mem_insert_iff.mp hz₂ with rfl | hzv
      · exact left_mem_segment ℝ z v
      · rw [Set.mem_singleton_iff.mp hzv]; exact right_mem_segment ℝ u v
    exact Set.disjoint_left.mp hdisj hzxy hzuv

/-- Four-point crossing exclusion: if segments `pq` and `p'r` cross properly among points of a
general-position planar set `P`, then the opposite segments `p'q` and `pr` are disjoint. -/
theorem disjoint_opposite_of_segmentsCrossProperly {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) {p p' q r : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ P) (hp' : p' ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (hcross : SegmentsCrossProperly p q p' r) :
    Disjoint (segment ℝ p' q) (segment ℝ p r) := by
  by_contra hnd
  rcases hcross with ⟨hpq, hp'r, hpp', hpr, hqp', hqr, z, hzp, hzp'⟩
  have hcross1 : SegmentsCrossProperly p q p' r :=
    ⟨hpq, hp'r, hpp', hpr, hqp', hqr, z, hzp, hzp'⟩
  have hcross2 : SegmentsCrossProperly p' q p r :=
    (not_disjoint_segment_iff_cross hP hp' hq hp hr hqp'.symm hpr hpp'.symm hp'r hpq.symm hqr).mp
      hnd
  obtain ⟨h1, h2⟩ := (segmentsCrossProperly_iff_orientDet hP hp hq hp' hr).mp hcross1
  obtain ⟨h3, _⟩ := (segmentsCrossProperly_iff_orientDet hP hp' hq hp hr).mp hcross2
  have hfour := orientDet_four_point p p' q r
  rw [orientDet_swap_right p p' q] at h1
  rw [orientDet_cycle p p' r, orientDet_swap_right p' q r] at h2
  rw [orientDet_cycle p p' q] at h3
  rcases lt_trichotomy (orientDet p' q r) 0 with hB | hB | hB
  · have hA : orientDet p p' r < 0 := by nlinarith
    have hD : 0 < orientDet p p' q := by nlinarith
    have hC : 0 < orientDet p q r := by nlinarith
    linarith
  · rw [hB, mul_zero] at h3; exact lt_irrefl 0 h3
  · have hA : 0 < orientDet p p' r := by nlinarith
    have hD : orientDet p p' q < 0 := by nlinarith
    have hC : orientDet p q r < 0 := by nlinarith
    linarith

end CrossingGeometry

end Papers.arxiv_2303_16700
