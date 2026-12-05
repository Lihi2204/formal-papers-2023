module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Zemlyanoy, "Fine shape of
   metrizable spaces as a left fraction localization", arXiv:2311.11624,
   https://arxiv.org/abs/2311.11624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.DeformationNegligible
public import PaperLib.Topology.Metrizable.Join
public import Papers.arxiv_2311_11624.Approaching

import Mathlib.Topology.Sequences

/-!
# Mrozik's Approaching Cylinder and Its Compact Sufficiency

This module formalizes Mrozik's approaching cylinder $(D(\varphi, H), C(\varphi, H))$ from the
Appendix of Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*
(`arXiv:2311.11624`, `fSh_frac.tex:2203-2236, 2291-2296`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Mrozik's approaching cylinder $(D(\varphi, H), C(\varphi, H))$**: subspace `mrozikAmbientSet`
   (`MrozikAmbientCylinder`) of `MetrizableJoin M N`, subcylinder `mrozikSubSet`, complement
   decomposition `mrozikComplEquiv`, and retraction function `mrozikRetractionFun`.
2. **Compact sufficiency**: when `CompactSpace M`, `mrozikSubSet` is closed
   (`isClosed_mrozikSubSet_of_compactSpace`) and `mrozikRetraction` is continuous and
   $C(\varphi, H)$-$Y$-approaching (`isApproachingMap_mrozikRetraction_of_compactSpace`).

## Main declarations

- `Papers.arxiv_2311_11624.mrozikAmbientSet`, `Papers.arxiv_2311_11624.MrozikAmbientCylinder`,
  `Papers.arxiv_2311_11624.mrozikSubSet`, `Papers.arxiv_2311_11624.mrozikComplEquiv`,
  `Papers.arxiv_2311_11624.mrozikRetractionFun`, `Papers.arxiv_2311_11624.mrozikRetraction`,
  `Papers.arxiv_2311_11624.isClosed_mrozikSubSet_of_compactSpace`,
  `Papers.arxiv_2311_11624.isApproachingMap_mrozikRetraction_of_compactSpace`

## Source correspondence

- `fSh_frac.tex:2209-2236`: `mrozikAmbientSet`, `MrozikAmbientCylinder`, `mrozikSubSet`,
  `mrozikCylinderInsert`, `mrozikComplEquiv`, `mrozikRetractionFun`
- `fSh_frac.tex:2291-2296`: `isClosed_mrozikSubSet_of_compactSpace`, `mrozikRetraction`,
  `isApproachingMap_mrozikRetraction_of_compactSpace`
-/

public section

namespace Papers.arxiv_2311_11624

open Filter Set Topology TopologicalSpace
open scoped unitInterval

/-! ### 1. Mrozik's Approaching Cylinder $(D(\varphi, H), C(\varphi, H))$ -/

/-- Rescaled parameter $s = (r + 1) / 2 \in [0, 1]$ associated to $r \in (-1, 1)$. -/
noncomputable def mrozikJoinScale (r : Ioo (-1 : ℝ) 1) : unitInterval :=
  ⟨(r.1 + 1) / 2, by linarith [r.2.1], by linarith [r.2.2]⟩

/-- Real coercion of `mrozikJoinScale`. -/
@[simp, grind =]
theorem coe_mrozikJoinScale (r : Ioo (-1 : ℝ) 1) :
    (mrozikJoinScale r : ℝ) = (r.1 + 1) / 2 := by rfl

/-- Strict positivity of `mrozikJoinScale`. -/
theorem mrozikJoinScale_pos (r : Ioo (-1 : ℝ) 1) : 0 < (mrozikJoinScale r : ℝ) := by
  rw [coe_mrozikJoinScale]; linarith [r.2.1]

/-- Upper bound `mrozikJoinScale r < 1`. -/
theorem mrozikJoinScale_lt_one (r : Ioo (-1 : ℝ) 1) : (mrozikJoinScale r : ℝ) < 1 := by
  rw [coe_mrozikJoinScale]; linarith [r.2.2]

/-- Join coordinate $2s - 1 \in (-1, 1)$ associated to $s \in (0, 1)$. -/
noncomputable def mrozikToJoinCoord (s : Ioo (0 : ℝ) 1) : Ioo (-1 : ℝ) 1 :=
  ⟨2 * s.1 - 1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩

/-- Real coercion of `mrozikToJoinCoord`. -/
@[simp, grind =]
theorem coe_mrozikToJoinCoord (s : Ioo (0 : ℝ) 1) :
    (mrozikToJoinCoord s : ℝ) = 2 * s.1 - 1 := by rfl

/-- Round-trip identity `mrozikJoinScale (mrozikToJoinCoord s) = s`. -/
@[simp, grind =]
theorem mrozikJoinScale_mrozikToJoinCoord (s : Ioo (0 : ℝ) 1) :
    mrozikJoinScale (mrozikToJoinCoord s) = ⟨s.1, s.2.1.le, s.2.2.le⟩ := by
  ext; simp [mrozikJoinScale, mrozikToJoinCoord]

/-- Underlying subset $D(\varphi, H) \subseteq M \star N$ of Mrozik's approaching cylinder. -/
def mrozikAmbientSet {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) : Set (MetrizableJoin M N) :=
  { z | match z with
    | .left _ | .right _ => True
    | .mid m r n =>
        n = (φ ⟨H (m, mrozikJoinScale r),
          hH_pos m (mrozikJoinScale r) (mrozikJoinScale_pos r)⟩).1 }

/-- Membership characterization for interior join points in `mrozikAmbientSet`. -/
@[simp, grind =]
theorem mid_mem_mrozikAmbientSet_iff {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : M) (r : Ioo (-1 : ℝ) 1) (n : N) :
    MetrizableJoin.mid m r n ∈ mrozikAmbientSet φ H hH_pos ↔
      n = (φ ⟨H (m, mrozikJoinScale r),
        hH_pos m (mrozikJoinScale r) (mrozikJoinScale_pos r)⟩).1 := by rfl

/-- Mrozik's ambient cylinder $D(\varphi, H)$ as a subspace of $M \star N$. -/
abbrev MrozikAmbientCylinder {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) : Type _ :=
  ↥(mrozikAmbientSet φ H hH_pos)

/-- Top-level point $(m, 1) \in D(\varphi, H)$. -/
def mrozikLeft {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) (m : M) :
    MrozikAmbientCylinder φ H hH_pos := ⟨.left m, trivial⟩

/-- Base point $\mathrm{right}(n) \in D(\varphi, H)$. -/
def mrozikRight {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) (n : N) :
    MrozikAmbientCylinder φ H hH_pos := ⟨.right n, trivial⟩

/-- Interior cylinder point $(m, 2s - 1, \varphi(H_s(m))) \in D(\varphi, H)$ for $s \in (0, 1)$. -/
noncomputable def mrozikMid {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : M) (s : Ioo (0 : ℝ) 1) : MrozikAmbientCylinder φ H hH_pos :=
  ⟨.mid m (mrozikToJoinCoord s)
      (φ ⟨H (m, ⟨s.1, s.2.1.le, s.2.2.le⟩), hH_pos m ⟨s.1, s.2.1.le, s.2.2.le⟩ s.2.1⟩).1, by
    simp only [mid_mem_mrozikAmbientSet_iff, mrozikJoinScale_mrozikToJoinCoord]⟩

/-- Coercion of `mrozikLeft` to `MetrizableJoin M N`. -/
@[simp, grind =]
theorem coe_mrozikLeft {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) (m : M) :
    (mrozikLeft φ H hH_pos m : MetrizableJoin M N) = .left m := by rfl

/-- Coercion of `mrozikRight` to `MetrizableJoin M N`. -/
@[simp, grind =]
theorem coe_mrozikRight {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) (n : N) :
    (mrozikRight φ H hH_pos n : MetrizableJoin M N) = .right n := by rfl

/-- Coercion of `mrozikMid` to `MetrizableJoin M N`. -/
@[simp, grind =]
theorem coe_mrozikMid {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : M) (s : Ioo (0 : ℝ) 1) :
    (mrozikMid φ H hH_pos m s : MetrizableJoin M N) =
      .mid m (mrozikToJoinCoord s)
        (φ ⟨H (m, ⟨s.1, s.2.1.le, s.2.2.le⟩),
          hH_pos m ⟨s.1, s.2.1.le, s.2.2.le⟩ s.2.1⟩).1 := by rfl

/-- Top points `.left m` always lie in `mrozikAmbientSet`. -/
@[simp]
theorem left_mem_mrozikAmbientSet {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) (m : M) :
    MetrizableJoin.left m ∈ mrozikAmbientSet φ H hH_pos := trivial

/-- Base points `.right n` always lie in `mrozikAmbientSet`. -/
@[simp]
theorem right_mem_mrozikAmbientSet {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) (n : N) :
    MetrizableJoin.right n ∈ mrozikAmbientSet φ H hH_pos := trivial

/-- Insertion of $M \times (0, 1]$ into $D(\varphi, H)$. -/
noncomputable def mrozikCylinderInsert {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (p : M × Ioc (0 : ℝ) 1) : MrozikAmbientCylinder φ H hH_pos := by
  classical
  exact if hs : (p.2 : ℝ) = 1 then mrozikLeft φ H hH_pos p.1
  else mrozikMid φ H hH_pos p.1 ⟨p.2.1, p.2.2.1, lt_of_le_of_ne p.2.2.2 hs⟩

/-- `mrozikAmbientSet` is the union of the images of $M \times (0, 1]$ and $N$ in $M \star N$. -/
theorem mrozikAmbientSet_eq_union_range {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) :
    mrozikAmbientSet φ H hH_pos =
      Set.range (fun p : M × Ioc (0 : ℝ) 1 ↦
        (mrozikCylinderInsert φ H hH_pos p : MetrizableJoin M N)) ∪
      Set.range (MetrizableJoin.right : N → MetrizableJoin M N) := by
  ext z; constructor
  · intro hz; match z with
    | .left m =>
        exact Or.inl ⟨(m, ⟨1, ⟨zero_lt_one, le_rfl⟩⟩), by simp [mrozikCylinderInsert, mrozikLeft]⟩
    | .right n => exact Or.inr ⟨n, rfl⟩
    | .mid m r n =>
        rw [mid_mem_mrozikAmbientSet_iff] at hz; subst hz
        refine Or.inl ⟨(m, ⟨(mrozikJoinScale r : ℝ),
          ⟨mrozikJoinScale_pos r, (mrozikJoinScale_lt_one r).le⟩⟩), ?_⟩
        dsimp only [mrozikCylinderInsert]
        split_ifs with h1
        · exact absurd h1 (ne_of_lt (mrozikJoinScale_lt_one r))
        · rw [coe_mrozikMid]; congr 1; ext; simp [mrozikToJoinCoord, mrozikJoinScale]; ring
  · rintro (⟨p, rfl⟩ | ⟨n, rfl⟩); exacts [(mrozikCylinderInsert φ H hH_pos p).2, trivial]

/-- Mrozik's subcylinder $C(\varphi, H) \subseteq D(\varphi, H)$, corresponding to
$(X \times (0, 1]) \cup Y$. -/
def mrozikSubSet {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) :
    Set (MrozikAmbientCylinder φ H hH_pos) :=
  { z | match z.1 with | .left m | .mid m _ _ => m ∈ X | .right n => n ∈ Y }

/-- Membership of `mrozikLeft` in `mrozikSubSet`. -/
@[simp, grind =]
theorem mrozikLeft_mem_mrozikSubSet_iff {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) (m : M) :
    mrozikLeft φ H hH_pos m ∈ mrozikSubSet φ H hH_pos ↔ m ∈ X := by rfl

/-- Membership of `mrozikRight` in `mrozikSubSet`. -/
@[simp, grind =]
theorem mrozikRight_mem_mrozikSubSet_iff {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) (n : N) :
    mrozikRight φ H hH_pos n ∈ mrozikSubSet φ H hH_pos ↔ n ∈ Y := by rfl

/-- Membership of `mrozikMid` in `mrozikSubSet`. -/
@[simp, grind =]
theorem mrozikMid_mem_mrozikSubSet_iff {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : M) (s : Ioo (0 : ℝ) 1) :
    mrozikMid φ H hH_pos m s ∈ mrozikSubSet φ H hH_pos ↔ m ∈ X := by rfl

/-- General membership characterization in `mrozikSubSet` by underlying join case. -/
theorem mem_mrozikSubSet_iff {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (z : MrozikAmbientCylinder φ H hH_pos) :
    z ∈ mrozikSubSet φ H hH_pos ↔
      match z.1 with | .left m | .mid m _ _ => m ∈ X | .right n => n ∈ Y := Iff.rfl

/-- Interior complement point $(m, s) \in D(\varphi, H) \setminus C(\varphi, H)$. -/
noncomputable def mrozikComplMid {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : ↥(Xᶜ)) (s : Ioo (0 : ℝ) 1) : ↥((mrozikSubSet φ H hH_pos)ᶜ) :=
  ⟨mrozikMid φ H hH_pos m.1 s, m.2⟩

/-- Coercion of `mrozikComplMid` to `MrozikAmbientCylinder`. -/
@[simp, grind =]
theorem coe_mrozikComplMid {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : ↥(Xᶜ)) (s : Ioo (0 : ℝ) 1) :
    (mrozikComplMid φ H hH_pos m s : MrozikAmbientCylinder φ H hH_pos) =
      mrozikMid φ H hH_pos m.1 s := by rfl

/-- `mrozikCylinderInsert` at `s = 1` equals `mrozikLeft`. -/
@[simp]
theorem mrozikCylinderInsert_one {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) (m : M) :
    mrozikCylinderInsert φ H hH_pos (m, ⟨1, ⟨zero_lt_one, le_rfl⟩⟩) =
      mrozikLeft φ H hH_pos m := by
  dsimp [mrozikCylinderInsert]; split_ifs with h
  · rfl
  · exact absurd rfl h

/-- `mrozikCylinderInsert` for `s < 1` equals `mrozikMid`. -/
theorem mrozikCylinderInsert_of_ne_one {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : M) (s : Ioc (0 : ℝ) 1) (hs : (s : ℝ) ≠ 1) :
    mrozikCylinderInsert φ H hH_pos (m, s) =
      mrozikMid φ H hH_pos m ⟨s.1, s.2.1, lt_of_le_of_ne s.2.2 hs⟩ := by
  dsimp [mrozikCylinderInsert]; split_ifs with h
  · exact absurd h hs
  · rfl

/-- Complement membership criterion for `mrozikCylinderInsert`. -/
theorem mrozikCylinderInsert_mem_compl {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : ↥(Xᶜ)) (s : Ioc (0 : ℝ) 1) :
    mrozikCylinderInsert φ H hH_pos (m.1, s) ∈ (mrozikSubSet φ H hH_pos)ᶜ := by
  by_cases hs : (s : ℝ) = 1
  · have hs1 : s = ⟨1, ⟨zero_lt_one, le_rfl⟩⟩ := Subtype.ext hs
    subst hs1; rw [mrozikCylinderInsert_one]; exact m.2
  · rw [mrozikCylinderInsert_of_ne_one φ H hH_pos m.1 s hs]; exact m.2

private noncomputable def mrozikComplInvFun {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (z : ↥((mrozikSubSet φ H hH_pos)ᶜ)) : (↥(Xᶜ) × Ioc (0 : ℝ) 1) ⊕ ↥(Yᶜ) :=
  match hz : z.1.1 with
  | .left m =>
      .inl (⟨m, fun hm ↦ z.2 (by dsimp [mrozikSubSet]; rw [hz]; exact hm)⟩,
        ⟨1, ⟨zero_lt_one, le_rfl⟩⟩)
  | .right n => .inr ⟨n, fun hn ↦ z.2 (by dsimp [mrozikSubSet]; rw [hz]; exact hn)⟩
  | .mid m r _ =>
      .inl (⟨m, fun hm ↦ z.2 (by dsimp [mrozikSubSet]; rw [hz]; exact hm)⟩,
        ⟨(mrozikJoinScale r : ℝ), ⟨mrozikJoinScale_pos r, (mrozikJoinScale_lt_one r).le⟩⟩)

/-- Canonical bijection $((M \setminus X) \times (0, 1]) \sqcup (N \setminus Y) \simeq
D(\varphi, H) \setminus C(\varphi, H)$. -/
noncomputable def mrozikComplEquiv {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) :
    (↥(Xᶜ) × Ioc (0 : ℝ) 1) ⊕ ↥(Yᶜ) ≃ ↥((mrozikSubSet φ H hH_pos)ᶜ) where
  toFun
    | .inl (m, s) =>
        ⟨mrozikCylinderInsert φ H hH_pos (m.1, s),
          mrozikCylinderInsert_mem_compl φ H hH_pos m s⟩
    | .inr n => ⟨mrozikRight φ H hH_pos n.1, n.2⟩
  invFun := mrozikComplInvFun φ H hH_pos
  left_inv
    | .inl (m, s) => by
        dsimp only
        by_cases hs : (s : ℝ) = 1
        · have hs_eq : s = ⟨1, ⟨zero_lt_one, le_rfl⟩⟩ := Subtype.ext hs
          subst hs_eq
          have hsub : (⟨mrozikCylinderInsert φ H hH_pos (m.1, ⟨1, ⟨zero_lt_one, le_rfl⟩⟩),
              mrozikCylinderInsert_mem_compl φ H hH_pos m _⟩ :
              ↥((mrozikSubSet φ H hH_pos)ᶜ)) = ⟨mrozikLeft φ H hH_pos m.1, m.2⟩ :=
            Subtype.ext (mrozikCylinderInsert_one φ H hH_pos m.1)
          rw [hsub]; rfl
        · have hsub : (⟨mrozikCylinderInsert φ H hH_pos (m.1, s),
              mrozikCylinderInsert_mem_compl φ H hH_pos m s⟩ :
              ↥((mrozikSubSet φ H hH_pos)ᶜ)) =
              ⟨mrozikMid φ H hH_pos m.1 ⟨s.1, s.2.1, lt_of_le_of_ne s.2.2 hs⟩, m.2⟩ :=
            Subtype.ext (mrozikCylinderInsert_of_ne_one φ H hH_pos m.1 s hs)
          rw [hsub]; dsimp only [mrozikComplInvFun, mrozikMid]
          rw [Sum.inl.injEq, Prod.mk.injEq]
          exact ⟨rfl, Subtype.ext (by simp [mrozikJoinScale, mrozikToJoinCoord])⟩
    | .inr _ => rfl
  right_inv z := by
    rcases z with ⟨⟨z₀, hz₀⟩, hz_compl⟩
    cases z₀ with
    | left m =>
        exact Subtype.ext (mrozikCylinderInsert_one φ H hH_pos m)
    | right _ => rfl
    | mid m r n =>
        rw [mid_mem_mrozikAmbientSet_iff] at hz₀; subst hz₀
        apply Subtype.ext; dsimp only [mrozikComplInvFun]
        rw [mrozikCylinderInsert_of_ne_one φ H hH_pos m _ (ne_of_lt (mrozikJoinScale_lt_one r))]
        apply Subtype.ext; rw [coe_mrozikMid]; congr 1; ext
        simp [mrozikToJoinCoord, mrozikJoinScale]; ring

/-- Mrozik's retraction function $D(\varphi, H) \setminus C(\varphi, H) \to N \setminus Y$. -/
def mrozikRetractionFun {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (z : ↥((mrozikSubSet φ H hH_pos)ᶜ)) : ↥(Yᶜ) :=
  match hz : z.1.1 with
  | .left m => φ ⟨m, fun hm ↦ z.2 (by simp [mrozikSubSet, hz, hm])⟩
  | .right n => ⟨n, fun hn ↦ z.2 (by simp [mrozikSubSet, hz, hn])⟩
  | .mid m _ _ => φ ⟨m, fun hm ↦ z.2 (by simp [mrozikSubSet, hz, hm])⟩

/-- `mrozikRetractionFun` sends `mrozikComplMid` points $(m, s)$ to $\varphi(m)$. -/
@[simp, grind =]
theorem mrozikRetractionFun_complMid {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : ↥(Xᶜ)) (s : Ioo (0 : ℝ) 1) :
    mrozikRetractionFun φ H hH_pos (mrozikComplMid φ H hH_pos m s) = φ m := by rfl

/-- `mrozikRetractionFun` sends top points `mrozikLeft m` to $\varphi(m)$. -/
@[simp, grind =]
theorem mrozikRetractionFun_left {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    {m : M} (hm : mrozikLeft φ H hH_pos m ∈ (mrozikSubSet φ H hH_pos)ᶜ) :
    mrozikRetractionFun φ H hH_pos ⟨mrozikLeft φ H hH_pos m, hm⟩ =
      φ ⟨m, fun h ↦ hm ((mrozikLeft_mem_mrozikSubSet_iff φ H hH_pos m).mpr h)⟩ := by rfl

/-- `mrozikRetractionFun` sends interior points `mrozikMid m s` to $\varphi(m)$. -/
@[simp, grind =]
theorem mrozikRetractionFun_mid {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    {m : M} {s : Ioo (0 : ℝ) 1} (hm : mrozikMid φ H hH_pos m s ∈ (mrozikSubSet φ H hH_pos)ᶜ) :
    mrozikRetractionFun φ H hH_pos ⟨mrozikMid φ H hH_pos m s, hm⟩ =
      φ ⟨m, fun h ↦ hm ((mrozikMid_mem_mrozikSubSet_iff φ H hH_pos m s).mpr h)⟩ := by rfl

/-- `mrozikRetractionFun` fixes base points `mrozikRight n`. -/
@[simp, grind =]
theorem mrozikRetractionFun_right {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    {n : N} (hn : mrozikRight φ H hH_pos n ∈ (mrozikSubSet φ H hH_pos)ᶜ) :
    mrozikRetractionFun φ H hH_pos ⟨mrozikRight φ H hH_pos n, hn⟩ =
      ⟨n, fun h ↦ hn ((mrozikRight_mem_mrozikSubSet_iff φ H hH_pos n).mpr h)⟩ := by rfl

/-! ### 2. Sufficiency of Mrozik's Cylinder in the Compact Case -/

private lemma mrozikSubSet_leftProj_mem {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} {φ : C(↥(Xᶜ), ↥(Yᶜ))} {H : C(M × unitInterval, M)}
    {hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X}
    {z : MrozikAmbientCylinder φ H hH_pos} (hz : z ∈ mrozikSubSet φ H hH_pos)
    (hcoord : -1 < z.1.coord) (m₀ : M) : z.1.leftProj m₀ ∈ X := by
  rcases z with ⟨z₀, _⟩; dsimp [mrozikSubSet] at hz
  cases z₀ with
  | left m => rwa [MetrizableJoin.leftProj_left]
  | right _ => simp only [MetrizableJoin.coord_right, lt_self_iff_false] at hcoord
  | mid m _ _ => rwa [MetrizableJoin.leftProj_mid]

/-- Evaluation of `mrozikRetractionFun` via `leftProj` away from base points (`-1 < coord`). -/
theorem mrozikRetractionFun_eq_of_neg_one_lt_coord {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} {φ : C(↥(Xᶜ), ↥(Yᶜ))}
    {H : C(M × unitInterval, M)}
    {hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X}
    (z : ↥((mrozikSubSet φ H hH_pos)ᶜ)) (hcoord : -1 < z.1.1.coord) (m₀ : M) :
    ∃ hm : z.1.1.leftProj m₀ ∉ X,
      mrozikRetractionFun φ H hH_pos z = φ ⟨z.1.1.leftProj m₀, hm⟩ := by
  rcases z with ⟨⟨z₀, hz₀⟩, hz_compl⟩
  cases z₀ with
  | left m =>
      have hm : m ∉ X := hz_compl
      exact ⟨by simpa [MetrizableJoin.leftProj_left] using hm, by simp [mrozikRetractionFun]⟩
  | right _ => simp only [MetrizableJoin.coord_right, lt_self_iff_false] at hcoord
  | mid m _ _ =>
      have hm : m ∉ X := hz_compl
      exact ⟨by simpa [MetrizableJoin.leftProj_mid] using hm, by simp [mrozikRetractionFun]⟩

private lemma tendsto_half_add_one {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 (-1))) :
    Tendsto (fun k ↦ (u k + 1) / 2) atTop (𝓝 0) := by
  have h : ((-1 : ℝ) + 1) / 2 = 0 := by norm_num
  rw [← h]; exact (hu.add_const 1).div_const 2

private lemma mrozikAmbient_rightProj_mid_eq {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} {φ : C(↥(Xᶜ), ↥(Yᶜ))}
    {H : C(M × unitInterval, M)}
    {hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X}
    (z : MrozikAmbientCylinder φ H hH_pos) (hgt : -1 < z.1.coord) (hlt : z.1.coord < 1)
    (m₀ : M) (n₀ : N) :
    let s : unitInterval := ⟨(z.1.coord + 1) / 2,
      by linarith [MetrizableJoin.neg_one_le_coord z.1],
      by linarith [MetrizableJoin.coord_le_one z.1]⟩
    ∃ hs : 0 < (s : ℝ),
      z.1.rightProj n₀ = (φ ⟨H (z.1.leftProj m₀, s), hH_pos _ s hs⟩).1 := by
  intro s
  refine ⟨by dsimp [s]; linarith, ?_⟩
  rcases z with ⟨w, hw⟩
  cases w with
  | left _ => simp only [MetrizableJoin.coord_left, lt_self_iff_false] at hlt
  | right _ => simp only [MetrizableJoin.coord_right, lt_self_iff_false] at hgt
  | mid m r n =>
      rw [mid_mem_mrozikAmbientSet_iff] at hw
      have hsr : s = mrozikJoinScale r := by
        ext; simp [s, MetrizableJoin.coord_mid, mrozikJoinScale]
      simp only [MetrizableJoin.rightProj_mid, MetrizableJoin.leftProj_mid, hsr]
      exact hw

private lemma extract_mid_subseq_of_compact {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] [CompactSpace M]
    {X : Set M} {Y : Set N} {φ : C(↥(Xᶜ), ↥(Yᶜ))} {H : C(M × unitInterval, M)}
    (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (zSeq : ℕ → MrozikAmbientCylinder φ H hH_pos) (n : N)
    (hmid : ∀ j, -1 < (zSeq j).1.coord ∧ (zSeq j).1.coord < 1)
    (hc_lim : Tendsto (fun j ↦ (zSeq j).1.coord) atTop (𝓝 (-1)))
    (hr_lim : Tendsto (fun j ↦ (zSeq j).1.rightProj n) atTop (𝓝 n)) :
    ∃ (m_def m₀ : M) (θ : ℕ → ℕ) (v : ℕ → ↥(Xᶜ)), StrictMono θ ∧
      Tendsto (fun j ↦ (zSeq (θ j)).1.leftProj m_def) atTop (𝓝 m₀) ∧
      Tendsto (fun j ↦ (v j : M)) atTop (𝓝 m₀) ∧
      Tendsto (fun j ↦ (φ (v j) : N)) atTop (𝓝 n) := by
  have hne_M : Nonempty M := by
    have hk0 := (hmid 0).1
    rcases h0 : zSeq 0 with ⟨w, _⟩; rw [h0] at hk0
    cases w with
    | left m | mid m _ _ => exact ⟨m⟩
    | right _ => simp only [MetrizableJoin.coord_right, lt_self_iff_false] at hk0
  let m_def : M := Classical.choice hne_M
  obtain ⟨m₀, _, θ, hθ, hm_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun j ↦ (zSeq j).1.leftProj m_def) (fun _ ↦ mem_univ _)
  let sSeq : ℕ → unitInterval := fun j ↦
    ⟨((zSeq (θ j)).1.coord + 1) / 2,
      by linarith [(hmid (θ j)).1], by linarith [(hmid (θ j)).2]⟩
  have hs_lim : Tendsto sSeq atTop (𝓝 (0 : unitInterval)) :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr
      (tendsto_half_add_one (hc_lim.comp hθ.tendsto_atTop))
  let v : ℕ → ↥(Xᶜ) := fun j ↦
    ⟨H ((zSeq (θ j)).1.leftProj m_def, sSeq j),
      hH_pos _ (sSeq j) (mrozikAmbient_rightProj_mid_eq (zSeq (θ j))
        (hmid (θ j)).1 (hmid (θ j)).2 m_def n).choose⟩
  have hv_lim : Tendsto (fun j ↦ (v j : M)) atTop (𝓝 m₀) := by
    rw [← hH₀ m₀]; exact H.continuous.continuousAt.tendsto.comp (hm_lim.prodMk_nhds hs_lim)
  have hv_n : Tendsto (fun j ↦ (φ (v j) : N)) atTop (𝓝 n) :=
    (hr_lim.comp hθ.tendsto_atTop).congr fun j ↦
      (mrozikAmbient_rightProj_mid_eq (zSeq (θ j))
        (hmid (θ j)).1 (hmid (θ j)).2 m_def n).choose_spec
  exact ⟨m_def, m₀, θ, v, hθ, hm_lim, hv_lim, hv_n⟩

private lemma right_of_coord_eq_neg_one {M N : Type*} {z : MetrizableJoin M N}
    (hc : z.coord = -1) : ∃ n : N, z = .right n := by
  cases z with
  | left _ => rw [MetrizableJoin.coord_left] at hc; norm_num at hc
  | right n => exact ⟨n, rfl⟩
  | mid _ r _ => rw [MetrizableJoin.coord_mid] at hc; linarith [r.2.1]

private lemma tendsto_ret_of_leftProj {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} {φ : C(↥(Xᶜ), ↥(Yᶜ))} {H : C(M × unitInterval, M)}
    {hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X}
    {u : ℕ → ↥((mrozikSubSet φ H hH_pos)ᶜ)} {m_def m₀ : M} (hm₀ : m₀ ∉ X)
    (hcoord : ∀ᶠ k in atTop, -1 < (u k).1.1.coord)
    (hlp : Tendsto (fun k ↦ (u k).1.1.leftProj m_def) atTop (𝓝 m₀)) :
    Tendsto (fun k ↦ mrozikRetractionFun φ H hH_pos (u k)) atTop (𝓝 (φ ⟨m₀, hm₀⟩)) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hcoord
  rw [← tendsto_add_atTop_iff_nat K₀]
  let xSeq : ℕ → ↥(Xᶜ) := fun j ↦
    ⟨(u (j + K₀)).1.1.leftProj m_def,
      (mrozikRetractionFun_eq_of_neg_one_lt_coord (u (j + K₀))
        (hK₀ (j + K₀) (Nat.le_add_left K₀ j)) m_def).choose⟩
  have hx_lim : Tendsto xSeq atTop (𝓝 ⟨m₀, hm₀⟩) :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr (hlp.comp (tendsto_add_atTop_nat K₀))
  exact (φ.continuous.continuousAt.tendsto.comp hx_lim).congr fun j ↦
    ((mrozikRetractionFun_eq_of_neg_one_lt_coord (u (j + K₀))
      (hK₀ (j + K₀) (Nat.le_add_left K₀ j)) m_def).choose_spec).symm

private lemma exists_approaching_subseq_of_leftProj {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} {φ : C(↥(Xᶜ), ↥(Yᶜ))}
    {H : C(M × unitInterval, M)}
    {hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X}
    (hφ : IsApproachingMap X Y φ) {u : ℕ → ↥((mrozikSubSet φ H hH_pos)ᶜ)} {m_def x₀ : M}
    (hx₀ : x₀ ∈ X) (hcoord : ∀ᶠ k in atTop, -1 < (u k).1.1.coord)
    (hlp : Tendsto (fun k ↦ (u k).1.1.leftProj m_def) atTop (𝓝 x₀)) :
    ∃ y ∈ Y, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun j ↦ (mrozikRetractionFun φ H hH_pos (u (ns j)) : N)) atTop (𝓝 y) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hcoord
  let xSeq : ℕ → ↥(Xᶜ) := fun j ↦
    ⟨(u (j + K₀)).1.1.leftProj m_def,
      (mrozikRetractionFun_eq_of_neg_one_lt_coord (u (j + K₀))
        (hK₀ (j + K₀) (Nat.le_add_left K₀ j)) m_def).choose⟩
  obtain ⟨y, hy, ns, hns, hy_lim⟩ := (isApproachingMap_iff X Y φ).mp hφ xSeq x₀ hx₀
    (hlp.comp (tendsto_add_atTop_nat K₀))
  refine ⟨y, hy, fun j ↦ ns j + K₀, fun a b hab ↦ Nat.add_lt_add_right (hns hab) K₀,
    hy_lim.congr fun j ↦ congrArg Subtype.val
      ((mrozikRetractionFun_eq_of_neg_one_lt_coord (u (ns j + K₀))
        (hK₀ (ns j + K₀) (Nat.le_add_left K₀ (ns j))) m_def).choose_spec).symm⟩

/-- In the compact ambient case `[CompactSpace M]`, $C(\varphi, H)$ is closed in $D(\varphi, H)$. -/
theorem isClosed_mrozikSubSet_of_compactSpace {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N] [CompactSpace M]
    {X : Set M} {Y : Set N} {φ : C(↥(Xᶜ), ↥(Yᶜ))} {H : C(M × unitInterval, M)}
    (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (hX : IsClosed X) (hY : IsClosed Y) (hφ : IsApproachingMap X Y φ) :
    IsClosed (mrozikSubSet φ H hH_pos) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hz_lim
  have hz_join : Tendsto (fun k ↦ (u k : MetrizableJoin M N)) atTop (𝓝 z.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hz_lim
  rcases z with ⟨z₀, hz₀⟩
  cases z₀ with
  | left m =>
      rw [MetrizableJoin.tendsto_left_iff_seq] at hz_join
      exact hX.mem_of_tendsto hz_join.2
        ((hz_join.1.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 1))).mono fun k hk ↦
          mrozikSubSet_leftProj_mem (hu k) hk m)
  | mid m r _ =>
      rw [MetrizableJoin.tendsto_mid_iff_seq] at hz_join
      exact hX.mem_of_tendsto hz_join.2.1
        ((hz_join.1.eventually (lt_mem_nhds r.2.1)).mono fun k hk ↦
          mrozikSubSet_leftProj_mem (hu k) hk m)
  | right n =>
      rw [MetrizableJoin.tendsto_right_iff_seq] at hz_join
      by_cases h_inf : ∃ᶠ k in atTop, (u k).1.coord = -1
      · obtain ⟨ns, hns, hcoord_eq⟩ := extraction_of_frequently_atTop h_inf
        refine hY.mem_of_tendsto (hz_join.2.comp hns.tendsto_atTop)
          (Filter.Eventually.of_forall fun j ↦ ?_)
        obtain ⟨n', hn'⟩ := right_of_coord_eq_neg_one (hcoord_eq j)
        have huj := hu (ns j); dsimp [mrozikSubSet] at huj
        rw [hn'] at huj
        dsimp only [Function.comp_apply]; rw [hn', MetrizableJoin.rightProj_right]; exact huj
      · rw [not_frequently] at h_inf
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
          (h_inf.and (hz_join.1.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 1))))
        have hmid_j : ∀ j, -1 < (u (j + K₀)).1.coord ∧ (u (j + K₀)).1.coord < 1 := fun j ↦
          ⟨lt_of_le_of_ne (MetrizableJoin.neg_one_le_coord _)
            (Ne.symm (hK₀ (j + K₀) (Nat.le_add_left K₀ j)).1),
            (hK₀ (j + K₀) (Nat.le_add_left K₀ j)).2⟩
        obtain ⟨m_def, m₀, θ, v, hθ, hm_lim, hv_lim, hv_n⟩ :=
          extract_mid_subseq_of_compact hH₀ hH_pos (fun j ↦ u (j + K₀)) n hmid_j
            (hz_join.1.comp (tendsto_add_atTop_nat K₀))
            (hz_join.2.comp (tendsto_add_atTop_nat K₀))
        have hm₀ : m₀ ∈ X := hX.mem_of_tendsto hm_lim (Filter.Eventually.of_forall fun j ↦
          mrozikSubSet_leftProj_mem (hu (θ j + K₀)) (hmid_j (θ j)).1 m_def)
        obtain ⟨y, hy, η, hη, hy_lim⟩ := (isApproachingMap_iff X Y φ).mp hφ v m₀ hm₀ hv_lim
        exact (tendsto_nhds_unique (hv_n.comp hη.tendsto_atTop) hy_lim) ▸ hy

/-- When $M$ is compact, `mrozikRetractionFun` is continuous on
$D(\varphi, H) \setminus C(\varphi, H)$. -/
theorem continuous_mrozikRetractionFun_of_compactSpace {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N] [CompactSpace M]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (hφ : IsApproachingMap X Y φ) :
    Continuous (mrozikRetractionFun φ H hH_pos) := by
  rw [continuous_iff_seqContinuous]
  intro u z hu_lim
  have hz_join : Tendsto (fun k ↦ (u k).1.1) atTop (𝓝 z.1.1) :=
    (continuous_subtype_val.comp continuous_subtype_val).continuousAt.tendsto.comp hu_lim
  rcases z with ⟨⟨z₀, hz₀⟩, hz_compl⟩
  cases z₀ with
  | left m =>
      have hm : m ∉ X := hz_compl
      rw [MetrizableJoin.tendsto_left_iff_seq] at hz_join
      exact tendsto_ret_of_leftProj hm
        (hz_join.1.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 1))) hz_join.2
  | mid m r _ =>
      have hm : m ∉ X := hz_compl
      rw [MetrizableJoin.tendsto_mid_iff_seq] at hz_join
      exact tendsto_ret_of_leftProj hm
        (hz_join.1.eventually (lt_mem_nhds r.2.1)) hz_join.2.1
  | right n =>
      have hn : n ∉ Y := hz_compl
      rw [MetrizableJoin.tendsto_right_iff_seq] at hz_join
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      change Tendsto (fun k ↦ (mrozikRetractionFun φ H hH_pos (u k) : N)) atTop (𝓝 n)
      by_contra hnot
      rw [(nhds_basis_opens n).tendsto_right_iff] at hnot; push Not at hnot
      obtain ⟨U, ⟨hnU, hU_open⟩, hfreq⟩ := hnot
      have h_lt1 := hz_join.1.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 1))
      have h_right_in : ∀ᶠ k in atTop, (u k).1.1.coord = -1 →
          (mrozikRetractionFun φ H hH_pos (u k) : N) ∈ U := by
        refine (hz_join.2.eventually (hU_open.mem_nhds hnU)).mono fun k hk hc ↦ ?_
        obtain ⟨n', hn'⟩ := right_of_coord_eq_neg_one hc
        rcases huk : u k with ⟨⟨w, hw⟩, hu_c⟩
        rw [huk] at hn' hk; dsimp at hn'; subst hn'
        simpa [mrozikRetractionFun, MetrizableJoin.rightProj_right] using hk
      have h_freq_mid : ∃ᶠ k in atTop,
          (mrozikRetractionFun φ H hH_pos (u k) : N) ∉ U ∧
          -1 < (u k).1.1.coord ∧ (u k).1.1.coord < 1 :=
        (hfreq.and_eventually (h_right_in.and h_lt1)).mono fun _ ⟨hkU, hk_imp, hk1⟩ ↦
          ⟨hkU, lt_of_le_of_ne (MetrizableJoin.neg_one_le_coord _)
            (fun hc ↦ hkU (hk_imp hc.symm)), hk1⟩
      obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop h_freq_mid
      obtain ⟨m_def, m₀, θ, v, hθ, hm_lim, hv_lim, hv_n⟩ :=
        extract_mid_subseq_of_compact hH₀ hH_pos (fun j ↦ (u (ns j)).1) n
          (fun j ↦ (hbad j).2) (hz_join.1.comp hns.tendsto_atTop)
          (hz_join.2.comp hns.tendsto_atTop)
      by_cases hm₀ : m₀ ∈ X
      · obtain ⟨y, hy, η, hη, hy_lim⟩ := (isApproachingMap_iff X Y φ).mp hφ v m₀ hm₀ hv_lim
        exact hn ((tendsto_nhds_unique (hv_n.comp hη.tendsto_atTop) hy_lim) ▸ hy)
      · have hv_phi : Tendsto (fun j ↦ (φ (v j) : N)) atTop (𝓝 (φ ⟨m₀, hm₀⟩ : N)) :=
          (continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp
            (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hv_lim)
        have hret_lim : Tendsto
            (fun j ↦ (mrozikRetractionFun φ H hH_pos (u (ns (θ j))) : N)) atTop (𝓝 n) := by
          rw [← tendsto_nhds_unique hv_phi hv_n]
          exact continuous_subtype_val.continuousAt.tendsto.comp
            (tendsto_ret_of_leftProj hm₀ (Filter.Eventually.of_forall fun j ↦ (hbad (θ j)).2.1)
              hm_lim)
        obtain ⟨J, hJ⟩ := (hret_lim.eventually (hU_open.mem_nhds hnU)).exists
        exact (hbad (θ J)).1 hJ

/-- Bundled continuous Mrozik retraction $D(\varphi, H) \setminus C(\varphi, H) \to N \setminus Y$
when $M$ is compact. -/
def mrozikRetraction {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] [CompactSpace M]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (hφ : IsApproachingMap X Y φ) : C(↥((mrozikSubSet φ H hH_pos)ᶜ), ↥(Yᶜ)) :=
  ⟨mrozikRetractionFun φ H hH_pos,
    continuous_mrozikRetractionFun_of_compactSpace φ H hH₀ hH_pos hφ⟩

/-- Coercion of `mrozikRetraction` to `mrozikRetractionFun`. -/
@[simp, grind =]
theorem coe_mrozikRetraction {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] [CompactSpace M]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (hφ : IsApproachingMap X Y φ) :
    ⇑(mrozikRetraction φ H hH₀ hH_pos hφ) = mrozikRetractionFun φ H hH_pos := by rfl

/-- When $M$ is compact, `mrozikRetraction` is a $C(\varphi, H)$-$Y$-approaching map. -/
theorem isApproachingMap_mrozikRetraction_of_compactSpace {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N] [CompactSpace M]
    {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (hφ : IsApproachingMap X Y φ) :
    IsApproachingMap (mrozikSubSet φ H hH_pos) Y (mrozikRetraction φ H hH₀ hH_pos hφ) := by
  rw [isApproachingMap_iff]
  intro u z hz hu_lim; simp only [coe_mrozikRetraction]
  have hz_join : Tendsto (fun k ↦ (u k).1.1) atTop (𝓝 z.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hu_lim
  rcases z with ⟨z₀, hz₀⟩
  cases z₀ with
  | left x =>
      have hx : x ∈ X := hz
      rw [MetrizableJoin.tendsto_left_iff_seq] at hz_join
      exact exists_approaching_subseq_of_leftProj hφ hx
        (hz_join.1.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 1))) hz_join.2
  | mid x r _ =>
      have hx : x ∈ X := hz
      rw [MetrizableJoin.tendsto_mid_iff_seq] at hz_join
      exact exists_approaching_subseq_of_leftProj hφ hx
        (hz_join.1.eventually (lt_mem_nhds r.2.1)) hz_join.2.1
  | right y =>
      have hy : y ∈ Y := hz
      rw [MetrizableJoin.tendsto_right_iff_seq] at hz_join
      by_cases h_inf : ∃ᶠ k in atTop, (u k).1.1.coord = -1
      · obtain ⟨ns, hns, hcoord_eq⟩ := extraction_of_frequently_atTop h_inf
        refine ⟨y, hy, ns, hns, (hz_join.2.comp hns.tendsto_atTop).congr fun j ↦ ?_⟩
        obtain ⟨n', hn'⟩ := right_of_coord_eq_neg_one (hcoord_eq j)
        rcases huk : u (ns j) with ⟨⟨w, hw⟩, hu_c⟩
        rw [huk] at hn'; dsimp at hn'; subst hn'
        dsimp only [Function.comp_apply]; rw [huk]
        simp [mrozikRetractionFun, MetrizableJoin.rightProj_right]
      · rw [not_frequently] at h_inf
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
          (h_inf.and (hz_join.1.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 1))))
        have hmid_j : ∀ j, -1 < (u (j + K₀)).1.1.coord ∧ (u (j + K₀)).1.1.coord < 1 := fun j ↦
          ⟨lt_of_le_of_ne (MetrizableJoin.neg_one_le_coord _)
            (Ne.symm (hK₀ (j + K₀) (Nat.le_add_left K₀ j)).1),
            (hK₀ (j + K₀) (Nat.le_add_left K₀ j)).2⟩
        obtain ⟨m_def, m₀, θ, v, hθ, hm_lim, hv_lim, hv_y⟩ :=
          extract_mid_subseq_of_compact hH₀ hH_pos (fun j ↦ (u (j + K₀)).1) y hmid_j
            (hz_join.1.comp (tendsto_add_atTop_nat K₀))
            (hz_join.2.comp (tendsto_add_atTop_nat K₀))
        by_cases hm₀ : m₀ ∈ X
        · obtain ⟨y', hy', η, hη, hy'_lim⟩ :=
            exists_approaching_subseq_of_leftProj hφ (u := fun j ↦ u (θ j + K₀)) hm₀
              (Filter.Eventually.of_forall fun j ↦ (hmid_j (θ j)).1) hm_lim
          exact ⟨y', hy', fun j ↦ θ (η j) + K₀,
            fun a b hab ↦ Nat.add_lt_add_right (hθ (hη hab)) K₀, hy'_lim⟩
        · exfalso
          have hv_phi : Tendsto (fun j ↦ (φ (v j) : N)) atTop (𝓝 (φ ⟨m₀, hm₀⟩ : N)) :=
            (continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp
              (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hv_lim)
          exact (φ ⟨m₀, hm₀⟩).2 ((tendsto_nhds_unique hv_phi hv_y) ▸ hy)

end Papers.arxiv_2311_11624

end
