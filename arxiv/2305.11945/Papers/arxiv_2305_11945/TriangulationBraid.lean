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

public import Papers.arxiv_2305_11945.TriangulationFlip

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pentagon Triangulation Coherence and Non-Vacuity Witnesses

This module formalizes the five-flip pentagon coherence theorem (Lemma `lm1`) for convex
`m`-gon triangulations and provides canonical non-vacuity witnesses for `FlippableQuad` and
`FlippablePent`, building directly on `Papers.arxiv_2305_11945.TriangulationFlip`.

## Main declarations

- `IsCyclicPent`, `pentSide12`..`pentSide51`, `pentDiag13`..`pentDiag24`, `FlippablePent`:
  cyclic pentagons embedded inside a canonical triangulation `PolygonTriangulation m`.
- `FlippablePent.step1`..`FlippablePent.step5`: step-by-step combinatorial flippability along
  the five-step pentagon Whitehead flip cycle.
- `pentagonFlipSeq`, `pentagonFlipSeq_def`: five-step Whitehead flip sequence on
  `LabelledTriangulation m K`.
- `flipQuadLabelled_pentagon_eq_on_active`, `flipQuadLabelled_pentagon`: five-step pentagon
  coherence (Lemma `lm1`).
- `flippableQuad_fan4`, `flippablePent_fan5`: concrete non-vacuity witnesses on the canonical
  fan triangulations `fanTriangulation 4` and `fanTriangulation 5`.

## Source correspondence

- Lemma `\ref{lm1}` (Section 2, lines 667–683): `flipQuadLabelled_pentagon` and
  `flipQuadLabelled_pentagon_eq_on_active`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_11945

@[expose] public section

section PentagonCoherence

/-- Five vertices `(v₁, v₂, v₃, v₄, v₅)` of a convex `m`-gon lie in strict cyclic order around
`Fin m`. -/
def IsCyclicPent {m : ℕ} (v₁ v₂ v₃ v₄ v₅ : Fin m) : Prop :=
  (v₁.val < v₂.val ∧ v₂.val < v₃.val ∧ v₃.val < v₄.val ∧ v₄.val < v₅.val) ∨
  (v₂.val < v₃.val ∧ v₃.val < v₄.val ∧ v₄.val < v₅.val ∧ v₅.val < v₁.val) ∨
  (v₃.val < v₄.val ∧ v₄.val < v₅.val ∧ v₅.val < v₁.val ∧ v₁.val < v₂.val) ∨
  (v₄.val < v₅.val ∧ v₅.val < v₁.val ∧ v₁.val < v₂.val ∧ v₂.val < v₃.val) ∨
  (v₅.val < v₁.val ∧ v₁.val < v₂.val ∧ v₂.val < v₃.val ∧ v₃.val < v₄.val)

/-- Sub-quadrilateral `(v₁, v₃, v₄, v₅)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)`. -/
theorem IsCyclicPent.quad1345 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) : IsCyclicQuad v₁ v₃ v₄ v₅ := by
  rcases hp with h | h | h | h | h <;> simp only [isCyclicQuad_iff] <;> omega

/-- Sub-quadrilateral `(v₁, v₂, v₃, v₅)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)`. -/
theorem IsCyclicPent.quad1235 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) : IsCyclicQuad v₁ v₂ v₃ v₅ := by
  rcases hp with h | h | h | h | h <;> simp only [isCyclicQuad_iff] <;> omega

/-- Sub-quadrilateral `(v₃, v₄, v₅, v₂)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)`. -/
theorem IsCyclicPent.quad3452 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) : IsCyclicQuad v₃ v₄ v₅ v₂ := by
  rcases hp with h | h | h | h | h <;> simp only [isCyclicQuad_iff] <;> omega

/-- Sub-quadrilateral `(v₂, v₄, v₅, v₁)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)`. -/
theorem IsCyclicPent.quad2451 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) : IsCyclicQuad v₂ v₄ v₅ v₁ := by
  rcases hp with h | h | h | h | h <;> simp only [isCyclicQuad_iff] <;> omega

/-- Sub-quadrilateral `(v₂, v₃, v₄, v₁)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)`. -/
theorem IsCyclicPent.quad2341 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) : IsCyclicQuad v₂ v₃ v₄ v₁ := by
  rcases hp with h | h | h | h | h <;> simp only [isCyclicQuad_iff] <;> omega

/-- Side `(v₁, v₂)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)`. -/
def pentSide12 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m} (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) :
    PolygonChord m :=
  quadSide12 hp.quad1235

/-- Side `(v₂, v₃)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)`. -/
def pentSide23 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m} (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) :
    PolygonChord m :=
  quadSide23 hp.quad1235

/-- Side `(v₃, v₄)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)`. -/
def pentSide34 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m} (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) :
    PolygonChord m :=
  quadSide23 hp.quad1345

/-- Side `(v₄, v₅)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)`. -/
def pentSide45 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m} (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) :
    PolygonChord m :=
  quadSide34 hp.quad1345

/-- Side `(v₅, v₁)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)`. -/
def pentSide51 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m} (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) :
    PolygonChord m :=
  quadSide41 hp.quad1345

/-- Diagonal `(v₁, v₃)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)` as `PolygonDiagonal m`. -/
def pentDiag13 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m} (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) :
    PolygonDiagonal m :=
  quadDiag13 hp.quad1235

/-- Diagonal `(v₁, v₄)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)` as `PolygonDiagonal m`. -/
def pentDiag14 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m} (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) :
    PolygonDiagonal m :=
  quadDiag13 hp.quad1345

/-- Diagonal `(v₃, v₅)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)` as `PolygonDiagonal m`. -/
def pentDiag35 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m} (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) :
    PolygonDiagonal m :=
  quadDiag24 hp.quad1345

/-- Diagonal `(v₂, v₅)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)` as `PolygonDiagonal m`. -/
def pentDiag25 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m} (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) :
    PolygonDiagonal m :=
  quadDiag24 hp.quad1235

/-- Diagonal `(v₂, v₄)` of a cyclic pentagon `(v₁, v₂, v₃, v₄, v₅)` as `PolygonDiagonal m`. -/
def pentDiag24 {m : ℕ} {v₁ v₂ v₃ v₄ v₅ : Fin m} (hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅) :
    PolygonDiagonal m :=
  quadDiag24 hp.quad3452

/-- Witness that `(v₁, v₂, v₃, v₄, v₅)` is a flippable triangulated pentagon inside `T` with
initial diagonals `pentDiag13 hp` and `pentDiag14 hp`. -/
structure FlippablePent {m : ℕ} (T : PolygonTriangulation m)
    (v₁ v₂ v₃ v₄ v₅ : Fin m) : Prop where
  /-- The five vertices are in cyclic order around `Fin m`. -/
  hp : IsCyclicPent v₁ v₂ v₃ v₄ v₅
  /-- Diagonal `(v₁, v₃)` lies in `T.diagonals`. -/
  hdiag13 : pentDiag13 hp ∈ T.diagonals
  /-- Diagonal `(v₁, v₄)` lies in `T.diagonals`. -/
  hdiag14 : pentDiag14 hp ∈ T.diagonals
  /-- Side `(v₁, v₂)` belongs to `T`. -/
  h12 : HasChord T (pentSide12 hp)
  /-- Side `(v₂, v₃)` belongs to `T`. -/
  h23 : HasChord T (pentSide23 hp)
  /-- Side `(v₃, v₄)` belongs to `T`. -/
  h34 : HasChord T (pentSide34 hp)
  /-- Side `(v₄, v₅)` belongs to `T`. -/
  h45 : HasChord T (pentSide45 hp)
  /-- Side `(v₅, v₁)` belongs to `T`. -/
  h51 : HasChord T (pentSide51 hp)

/-- Step 1 of the pentagon flip sequence is flippable in `T`. -/
theorem FlippablePent.step1 {m : ℕ} {T : PolygonTriangulation m} {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hpent : FlippablePent T v₁ v₂ v₃ v₄ v₅) :
    FlippableQuad T v₁ v₃ v₄ v₅ where
  hq := hpent.hp.quad1345
  hdiag := hpent.hdiag14
  h12 := Or.inr ⟨pentDiag13 hpent.hp, hpent.hdiag13, by
    rw [pentDiag13, diagonalToChord_quadDiag13, quadSide12_def]⟩
  h23 := hpent.h34
  h34 := hpent.h45
  h41 := hpent.h51

/-- Step 2 of the pentagon flip sequence is flippable after Step 1. -/
theorem FlippablePent.step2 {m : ℕ} {T : PolygonTriangulation m} {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hpent : FlippablePent T v₁ v₂ v₃ v₄ v₅) :
    FlippableQuad (flipQuadTriangulation T hpent.step1) v₁ v₂ v₃ v₅ where
  hq := hpent.hp.quad1235
  hdiag := by
    refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hpent.hdiag13⟩)
    intro h
    have hc := congrArg diagonalToChord h
    simp only [diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi,
      polygonChordLo_ofNe, polygonChordHi_ofNe] at hc
    rcases hpent.hp with h | h | h | h | h <;> omega
  h12 := by
    refine hasChord_of_flipQuadTriangulation hpent.step1 hpent.h12 ?_
    rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
    simp only [quadSide12_def, polygonChordLo_ofNe, polygonChordHi_ofNe]
    rcases hpent.hp with h | h | h | h | h <;> omega
  h23 := by
    refine hasChord_of_flipQuadTriangulation hpent.step1 hpent.h23 ?_
    rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
    simp only [quadSide23_def, polygonChordLo_ofNe, polygonChordHi_ofNe]
    rcases hpent.hp with h | h | h | h | h <;> omega
  h34 := Or.inr ⟨quadDiag24 hpent.step1.hq, Finset.mem_insert_self _ _, by
    rw [diagonalToChord_quadDiag24, quadSide34_def]⟩
  h41 := by
    refine hasChord_of_flipQuadTriangulation hpent.step1 hpent.h51 ?_
    rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
    simp only [quadSide41_def, polygonChordLo_ofNe, polygonChordHi_ofNe]
    rcases hpent.hp with h | h | h | h | h <;> omega

/-- Step 3 of the pentagon flip sequence is flippable after Step 2. -/
theorem FlippablePent.step3 {m : ℕ} {T : PolygonTriangulation m} {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hpent : FlippablePent T v₁ v₂ v₃ v₄ v₅) :
    FlippableQuad (flipQuadTriangulation (flipQuadTriangulation T hpent.step1) hpent.step2)
      v₃ v₄ v₅ v₂ where
  hq := hpent.hp.quad3452
  hdiag := by
    simp only [flipQuadTriangulation_diags]
    refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩)
    · intro h
      have hc := congrArg diagonalToChord h
      simp only [diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi,
        polygonChordLo_ofNe, polygonChordHi_ofNe, Nat.min_def, Nat.max_def] at hc
      rcases hpent.hp with h | h | h | h | h <;> split_ifs at hc <;> omega
    · exact Finset.mem_insert_self _ _
  h12 := by
    refine hasChord_of_flipQuadTriangulation hpent.step2
      (hasChord_of_flipQuadTriangulation hpent.step1 hpent.h34 ?_) ?_
    all_goals
      rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
      simp only [quadSide12_def, polygonChordLo_ofNe, polygonChordHi_ofNe, Nat.min_def, Nat.max_def]
      rcases hpent.hp with h | h | h | h | h <;> split_ifs <;> omega
  h23 := by
    refine hasChord_of_flipQuadTriangulation hpent.step2
      (hasChord_of_flipQuadTriangulation hpent.step1 hpent.h45 ?_) ?_
    all_goals
      rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
      simp only [quadSide23_def, polygonChordLo_ofNe, polygonChordHi_ofNe, Nat.min_def, Nat.max_def]
      rcases hpent.hp with h | h | h | h | h <;> split_ifs <;> omega
  h34 := by
    refine Or.inr ⟨quadDiag24 hpent.step2.hq, ?_, ?_⟩
    · rw [flipQuadTriangulation_diags]
      exact Finset.mem_insert_self _ _
    · rw [diagonalToChord_quadDiag24, quadSide34_def]
      exact polygonChordOfNe_comm v₂ v₅ hpent.hp.quad3452.ne₃₄.symm
  h41 := by
    refine hasChord_of_flipQuadTriangulation hpent.step2
      (hasChord_of_flipQuadTriangulation hpent.step1 hpent.h23 ?_) ?_
    all_goals
      rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
      simp only [quadSide41_def, polygonChordLo_ofNe, polygonChordHi_ofNe, Nat.min_def, Nat.max_def]
      rcases hpent.hp with h | h | h | h | h <;> split_ifs <;> omega

/-- Step 4 of the pentagon flip sequence is flippable after Step 3. -/
theorem FlippablePent.step4 {m : ℕ} {T : PolygonTriangulation m} {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hpent : FlippablePent T v₁ v₂ v₃ v₄ v₅) :
    FlippableQuad
      (flipQuadTriangulation
        (flipQuadTriangulation (flipQuadTriangulation T hpent.step1) hpent.step2) hpent.step3)
      v₂ v₄ v₅ v₁ where
  hq := hpent.hp.quad2451
  hdiag := by
    refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.mem_insert_self _ _⟩)
    intro h
    have hc := congrArg diagonalToChord h
    simp only [diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi,
      polygonChordLo_ofNe, polygonChordHi_ofNe, Nat.min_def, Nat.max_def] at hc
    rcases hpent.hp with h | h | h | h | h <;> split_ifs at hc <;> omega
  h12 := by
    refine Or.inr ⟨quadDiag24 hpent.step3.hq, Finset.mem_insert_self _ _, ?_⟩
    rw [diagonalToChord_quadDiag24, quadSide12_def]
    exact polygonChordOfNe_comm v₄ v₂ hpent.hp.quad2451.ne₁₂.symm
  h23 := by
    refine hasChord_of_flipQuadTriangulation hpent.step3
      (hasChord_of_flipQuadTriangulation hpent.step2
        (hasChord_of_flipQuadTriangulation hpent.step1 hpent.h45 ?_) ?_) ?_
    all_goals
      rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
      simp only [quadSide23_def, polygonChordLo_ofNe, polygonChordHi_ofNe, Nat.min_def, Nat.max_def]
      rcases hpent.hp with h | h | h | h | h <;> split_ifs <;> omega
  h34 := by
    refine hasChord_of_flipQuadTriangulation hpent.step3
      (hasChord_of_flipQuadTriangulation hpent.step2
        (hasChord_of_flipQuadTriangulation hpent.step1 hpent.h51 ?_) ?_) ?_
    all_goals
      rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
      simp only [quadSide34_def, polygonChordLo_ofNe, polygonChordHi_ofNe, Nat.min_def, Nat.max_def]
      rcases hpent.hp with h | h | h | h | h <;> split_ifs <;> omega
  h41 := by
    refine hasChord_of_flipQuadTriangulation hpent.step3
      (hasChord_of_flipQuadTriangulation hpent.step2
        (hasChord_of_flipQuadTriangulation hpent.step1 hpent.h12 ?_) ?_) ?_
    all_goals
      rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
      simp only [quadSide41_def, polygonChordLo_ofNe, polygonChordHi_ofNe, Nat.min_def, Nat.max_def]
      rcases hpent.hp with h | h | h | h | h <;> split_ifs <;> omega

/-- Step 5 of the pentagon flip sequence is flippable after Step 4. -/
theorem FlippablePent.step5 {m : ℕ} {T : PolygonTriangulation m} {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hpent : FlippablePent T v₁ v₂ v₃ v₄ v₅) :
    FlippableQuad
      (flipQuadTriangulation
        (flipQuadTriangulation
          (flipQuadTriangulation (flipQuadTriangulation T hpent.step1) hpent.step2) hpent.step3)
        hpent.step4)
      v₂ v₃ v₄ v₁ where
  hq := hpent.hp.quad2341
  hdiag := by
    have hstep3_has :
        HasChord
          (flipQuadTriangulation
            (flipQuadTriangulation (flipQuadTriangulation T hpent.step1) hpent.step2)
            hpent.step3) (diagonalToChord (quadDiag13 hpent.hp.quad2341)) := by
      refine Or.inr ⟨quadDiag24 hpent.step3.hq, Finset.mem_insert_self _ _, ?_⟩
      simp only [diagonalToChord_quadDiag24, diagonalToChord_quadDiag13]
      exact polygonChordOfNe_comm v₄ v₂ hpent.hp.quad2341.ne₁₃.symm
    have hstep4_has := hasChord_of_flipQuadTriangulation hpent.step4 hstep3_has (by
      rw [ne_eq, diagonalToChord_quadDiag13, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
      simp only [polygonChordLo_ofNe, polygonChordHi_ofNe, Nat.min_def, Nat.max_def]
      rcases hpent.hp with h | h | h | h | h <;> split_ifs <;> omega)
    exact diagonal_mem_of_hasChord hstep4_has
  h12 := by
    refine hasChord_of_flipQuadTriangulation hpent.step4
      (hasChord_of_flipQuadTriangulation hpent.step3 (hasChord_of_flipQuadTriangulation hpent.step2
        (hasChord_of_flipQuadTriangulation hpent.step1 hpent.h23 ?_) ?_) ?_) ?_
    all_goals
      rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
      simp only [quadSide12_def, polygonChordLo_ofNe, polygonChordHi_ofNe, Nat.min_def, Nat.max_def]
      rcases hpent.hp with h | h | h | h | h <;> split_ifs <;> omega
  h23 := by
    refine hasChord_of_flipQuadTriangulation hpent.step4
      (hasChord_of_flipQuadTriangulation hpent.step3 (hasChord_of_flipQuadTriangulation hpent.step2
        (hasChord_of_flipQuadTriangulation hpent.step1 hpent.h34 ?_) ?_) ?_) ?_
    all_goals
      rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
      simp only [quadSide23_def, polygonChordLo_ofNe, polygonChordHi_ofNe, Nat.min_def, Nat.max_def]
      rcases hpent.hp with h | h | h | h | h <;> split_ifs <;> omega
  h34 := by
    refine Or.inr ⟨quadDiag24 hpent.step4.hq, ?_, by rw [diagonalToChord_quadDiag24,
      quadSide34_def]⟩
    rw [flipQuadTriangulation_diags]
    exact Finset.mem_insert_self _ _
  h41 := by
    refine hasChord_of_flipQuadTriangulation hpent.step4
      (hasChord_of_flipQuadTriangulation hpent.step3 (hasChord_of_flipQuadTriangulation hpent.step2
        (hasChord_of_flipQuadTriangulation hpent.step1 hpent.h12 ?_) ?_) ?_) ?_
    all_goals
      rw [ne_eq, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
      simp only [quadSide41_def, polygonChordLo_ofNe, polygonChordHi_ofNe, Nat.min_def, Nat.max_def]
      rcases hpent.hp with h | h | h | h | h <;> split_ifs <;> omega

/-- The composition of the five Whitehead diagonal flips around a convex pentagon
`(v₁, v₂, v₃, v₄, v₅)` inside a labelled triangulation `L`. -/
def pentagonFlipSeq {m : ℕ} {K : Type*} [Field K] (L : LabelledTriangulation m K)
    {v₁ v₂ v₃ v₄ v₅ : Fin m} (hpent : FlippablePent L.triangulation v₁ v₂ v₃ v₄ v₅) :
    LabelledTriangulation m K :=
  let L₁ := flipQuadLabelled L hpent.step1
  let L₂ := flipQuadLabelled L₁ hpent.step2
  let L₃ := flipQuadLabelled L₂ hpent.step3
  let L₄ := flipQuadLabelled L₃ hpent.step4
  flipQuadLabelled L₄ hpent.step5

/-- Unfolding lemma for the five-step pentagon Whitehead flip sequence `pentagonFlipSeq`. -/
theorem pentagonFlipSeq_def {m : ℕ} {K : Type*} [Field K] (L : LabelledTriangulation m K)
    {v₁ v₂ v₃ v₄ v₅ : Fin m} (hpent : FlippablePent L.triangulation v₁ v₂ v₃ v₄ v₅) :
    pentagonFlipSeq L hpent =
      flipQuadLabelled
        (flipQuadLabelled
          (flipQuadLabelled
            (flipQuadLabelled
              (flipQuadLabelled L hpent.step1) hpent.step2) hpent.step3) hpent.step4)
        hpent.step5 :=
  rfl

private lemma pentagonFlipSeq_eval {m : ℕ} {K : Type*} [Field K]
    (L : LabelledTriangulation m K) {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hpent : FlippablePent L.triangulation v₁ v₂ v₃ v₄ v₅)
    (hx : L.label (diagonalToChord (pentDiag13 hpent.hp)) ≠ 0)
    (hy : L.label (diagonalToChord (pentDiag14 hpent.hp)) ≠ 0)
    (hz : L.label (diagonalToChord (pentDiag13 hpent.hp)) * L.label (pentSide45 hpent.hp) +
      L.label (pentSide34 hpent.hp) * L.label (pentSide51 hpent.hp) ≠ 0)
    (hw : L.label (pentSide12 hpent.hp) * L.label (diagonalToChord (pentDiag13 hpent.hp)) *
        L.label (pentSide45 hpent.hp) +
      L.label (pentSide12 hpent.hp) * L.label (pentSide34 hpent.hp) *
        L.label (pentSide51 hpent.hp) +
      L.label (pentSide23 hpent.hp) * L.label (pentSide51 hpent.hp) *
        L.label (diagonalToChord (pentDiag14 hpent.hp)) ≠ 0)
    (hu : L.label (pentSide12 hpent.hp) * L.label (pentSide34 hpent.hp) +
      L.label (pentSide23 hpent.hp) * L.label (diagonalToChord (pentDiag14 hpent.hp)) ≠ 0) :
    (pentagonFlipSeq L hpent).triangulation = L.triangulation ∧
    (pentagonFlipSeq L hpent).label (diagonalToChord (pentDiag13 hpent.hp)) =
      L.label (diagonalToChord (pentDiag13 hpent.hp)) ∧
    (pentagonFlipSeq L hpent).label (diagonalToChord (pentDiag14 hpent.hp)) =
      L.label (diagonalToChord (pentDiag14 hpent.hp)) ∧
    (pentagonFlipSeq L hpent).label (diagonalToChord (pentDiag35 hpent.hp)) =
      (pentagonStep1 (L.label (pentSide12 hpent.hp)) (L.label (pentSide23 hpent.hp))
        (L.label (pentSide34 hpent.hp)) (L.label (pentSide45 hpent.hp))
        (L.label (pentSide51 hpent.hp)) (L.label (diagonalToChord (pentDiag13 hpent.hp)))
        (L.label (diagonalToChord (pentDiag14 hpent.hp)))).2 ∧
    (pentagonFlipSeq L hpent).label (diagonalToChord (pentDiag25 hpent.hp)) =
      (pentagonStep2 (L.label (pentSide12 hpent.hp)) (L.label (pentSide23 hpent.hp))
        (L.label (pentSide34 hpent.hp)) (L.label (pentSide45 hpent.hp))
        (L.label (pentSide51 hpent.hp)) (L.label (diagonalToChord (pentDiag13 hpent.hp)))
        ((pentagonFlipSeq L hpent).label (diagonalToChord (pentDiag35 hpent.hp)))).1 ∧
    (pentagonFlipSeq L hpent).label (diagonalToChord (pentDiag24 hpent.hp)) =
      (pentagonStep3 (L.label (pentSide12 hpent.hp)) (L.label (pentSide23 hpent.hp))
        (L.label (pentSide34 hpent.hp)) (L.label (pentSide45 hpent.hp))
        (L.label (pentSide51 hpent.hp))
        ((pentagonFlipSeq L hpent).label (diagonalToChord (pentDiag25 hpent.hp)))
        ((pentagonFlipSeq L hpent).label (diagonalToChord (pentDiag35 hpent.hp)))).2 ∧
    (∀ c, c ≠ diagonalToChord (pentDiag13 hpent.hp) →
      c ≠ diagonalToChord (pentDiag14 hpent.hp) →
      c ≠ diagonalToChord (pentDiag35 hpent.hp) →
      c ≠ diagonalToChord (pentDiag25 hpent.hp) →
      c ≠ diagonalToChord (pentDiag24 hpent.hp) →
      (pentagonFlipSeq L hpent).label c = L.label c) := by
  let a := L.label (pentSide12 hpent.hp)
  let b := L.label (pentSide23 hpent.hp)
  let c := L.label (pentSide34 hpent.hp)
  let d := L.label (pentSide45 hpent.hp)
  let e := L.label (pentSide51 hpent.hp)
  let x := L.label (diagonalToChord (pentDiag13 hpent.hp))
  let y := L.label (diagonalToChord (pentDiag14 hpent.hp))
  have h4_diag : quadDiag24 hpent.step4.hq = pentDiag14 hpent.hp := by
    apply diagonalToChord_injective
    simp only [diagonalToChord_quadDiag24, pentDiag14, diagonalToChord_quadDiag13]
    exact polygonChordOfNe_comm v₄ v₁ hpent.step4.hq.ne₂₄
  have h5_diag : quadDiag24 hpent.step5.hq = pentDiag13 hpent.hp := by
    apply diagonalToChord_injective
    simp only [diagonalToChord_quadDiag24, pentDiag13, diagonalToChord_quadDiag13]
    exact polygonChordOfNe_comm v₃ v₁ hpent.step5.hq.ne₂₄
  have hne_diags : diagonalToChord (pentDiag13 hpent.hp) ≠
        diagonalToChord (pentDiag14 hpent.hp) ∧
      diagonalToChord (pentDiag35 hpent.hp) ≠ diagonalToChord (pentDiag25 hpent.hp) ∧
      diagonalToChord (pentDiag35 hpent.hp) ≠ diagonalToChord (pentDiag24 hpent.hp) ∧
      diagonalToChord (pentDiag25 hpent.hp) ≠ diagonalToChord (pentDiag24 hpent.hp) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [ne_eq, polygonChord_eq_iff_lo_hi] <;>
      simp only [pentDiag13, pentDiag14, pentDiag35, pentDiag25, pentDiag24,
        diagonalToChord_quadDiag13, diagonalToChord_quadDiag24,
        polygonChordLo_ofNe, polygonChordHi_ofNe] <;>
      rcases hpent.hp with h | h | h | h | h <;> omega
  have hne : ∀ s ∈ ({pentSide12 hpent.hp, pentSide23 hpent.hp, pentSide34 hpent.hp,
      pentSide45 hpent.hp, pentSide51 hpent.hp, diagonalToChord (pentDiag13 hpent.hp),
      diagonalToChord (pentDiag14 hpent.hp)} : Finset (PolygonChord m)),
      s ≠ diagonalToChord (pentDiag35 hpent.hp) ∧
      s ≠ diagonalToChord (pentDiag25 hpent.hp) ∧
      s ≠ diagonalToChord (pentDiag24 hpent.hp) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      rw [ne_eq, polygonChord_eq_iff_lo_hi] <;>
      simp only [pentSide12, pentSide23, pentSide34, pentSide45, pentSide51,
        pentDiag13, pentDiag14, pentDiag35, pentDiag25, pentDiag24,
        quadSide12_def, quadSide23_def, quadSide34_def, quadSide41_def,
        diagonalToChord_quadDiag13, diagonalToChord_quadDiag24,
        polygonChordLo_ofNe, polygonChordHi_ofNe] <;>
      rcases hpent.hp with h | h | h | h | h <;> omega
  have hne14 : ∀ s ∈ ({pentSide12 hpent.hp, pentSide23 hpent.hp, pentSide34 hpent.hp} :
      Finset (PolygonChord m)), s ≠ diagonalToChord (pentDiag14 hpent.hp) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;>
      rw [ne_eq, polygonChord_eq_iff_lo_hi] <;>
      simp only [pentSide12, pentSide23, pentSide34, quadSide12_def, quadSide23_def,
        pentDiag14, diagonalToChord_quadDiag13, polygonChordLo_ofNe, polygonChordHi_ofNe] <;>
      rcases hpent.hp with h | h | h | h | h <;> omega
  let L₁ := flipQuadLabelled L hpent.step1
  let L₂ := flipQuadLabelled L₁ hpent.step2
  let L₃ := flipQuadLabelled L₂ hpent.step3
  let L₄ := flipQuadLabelled L₃ hpent.step4
  let L₅ := flipQuadLabelled L₄ hpent.step5
  have htri : L₅.triangulation = L.triangulation := by
    ext ch
    have hstep5_diag13 : quadDiag13 hpent.step5.hq = pentDiag24 hpent.hp := by
      apply diagonalToChord_injective
      simp only [diagonalToChord_quadDiag13, pentDiag24, diagonalToChord_quadDiag24]
      exact polygonChordOfNe_comm v₂ v₄ hpent.hp.quad2341.ne₁₃
    have hmem_flip : ∀ (M : LabelledTriangulation m K) {u₁ u₂ u₃ u₄ : Fin m}
        (hf : FlippableQuad M.triangulation u₁ u₂ u₃ u₄) (d : PolygonDiagonal m),
        d ∈ (flipQuadLabelled M hf).triangulation.diagonals ↔
          d = quadDiag24 hf.hq ∨ d ≠ quadDiag13 hf.hq ∧ d ∈ M.triangulation.diagonals := by
      intro M u₁ u₂ u₃ u₄ hf d
      simp only [flipQuadLabelled_triangulation, flipQuadTriangulation_diags,
        Finset.mem_insert, Finset.mem_erase]
    rw [hmem_flip L₄ hpent.step5, hmem_flip L₃ hpent.step4, hmem_flip L₂ hpent.step3,
      hmem_flip L₁ hpent.step2, hmem_flip L hpent.step1, h4_diag, h5_diag, hstep5_diag13]
    have hne_14_24 : pentDiag14 hpent.hp ≠ pentDiag24 hpent.hp :=
      fun h => (hne (diagonalToChord (pentDiag14 hpent.hp)) (by simp)).2.2
        (congrArg diagonalToChord h)
    constructor
    · rintro (rfl | ⟨h24, rfl | ⟨h25, rfl | ⟨h35, rfl | ⟨h13, rfl | ⟨h14, hc⟩⟩⟩⟩⟩)
      · exact hpent.hdiag13
      · exact hpent.hdiag14
      · exact absurd rfl h24
      · exact absurd rfl h25
      · exact absurd rfl h35
      · exact hc
    · intro hc
      by_cases hc13 : ch = pentDiag13 hpent.hp
      · exact Or.inl hc13
      by_cases hc14 : ch = pentDiag14 hpent.hp
      · exact Or.inr ⟨hc14 ▸ hne_14_24, Or.inl hc14⟩
      have hnc35 : ch ≠ pentDiag35 hpent.hp := by
        intro heq; subst heq
        exact L.triangulation.not_crosses_of_mem hpent.hdiag14 hc
          (crosses_quadDiag13_quadDiag24 hpent.hp.quad1345)
      have hnc25 : ch ≠ pentDiag25 hpent.hp := by
        intro heq; subst heq
        exact L.triangulation.not_crosses_of_mem hpent.hdiag13 hc
          (crosses_quadDiag13_quadDiag24 hpent.hp.quad1235)
      have hnc24 : ch ≠ pentDiag24 hpent.hp := by
        intro heq; subst heq
        refine L.triangulation.not_crosses_of_mem hpent.hdiag13 hc ?_
        rw [← chordCrosses_diagonalToChord_iff]
        have hcr := (crosses_quadDiag13_quadDiag24 hpent.hp.quad2341).symm
        rw [← chordCrosses_diagonalToChord_iff] at hcr
        simp only [pentDiag13, pentDiag24, diagonalToChord_quadDiag13,
          diagonalToChord_quadDiag24] at hcr ⊢
        rw [polygonChordOfNe_comm v₃ v₁ hpent.hp.quad2341.ne₂₄,
          polygonChordOfNe_comm v₂ v₄ hpent.hp.quad3452.ne₂₄.symm] at hcr
        exact hcr
      exact Or.inr ⟨hnc24, Or.inr ⟨hnc25, Or.inr ⟨hnc35, Or.inr ⟨hc13, Or.inr ⟨hc14, hc⟩⟩⟩⟩⟩
  have hL1_other : ∀ s, s ≠ diagonalToChord (pentDiag35 hpent.hp) → L₁.label s = L.label s :=
    fun s hs => flipQuadLabelled_label_of_ne L hpent.step1 hs
  have hL2_other : ∀ s, s ≠ diagonalToChord (pentDiag25 hpent.hp) → L₂.label s = L₁.label s :=
    fun s hs => flipQuadLabelled_label_of_ne L₁ hpent.step2 hs
  have hL3_other : ∀ s, s ≠ diagonalToChord (pentDiag24 hpent.hp) → L₃.label s = L₂.label s :=
    fun s hs => flipQuadLabelled_label_of_ne L₂ hpent.step3 hs
  have hL4_other : ∀ s, s ≠ diagonalToChord (pentDiag14 hpent.hp) → L₄.label s = L₃.label s :=
    fun s hs => flipQuadLabelled_label_of_ne L₃ hpent.step4 (h4_diag ▸ hs)
  have hL5_other : ∀ s, s ≠ diagonalToChord (pentDiag13 hpent.hp) → L₅.label s = L₄.label s :=
    fun s hs => flipQuadLabelled_label_of_ne L₄ hpent.step5 (h5_diag ▸ hs)
  have hL1_z : L₁.label (diagonalToChord (pentDiag35 hpent.hp)) =
      (pentagonStep1 a b c d e x y).2 := by
    dsimp only [L₁, pentagonStep1_def, pentDiag35]
    rw [Subsingleton.elim hpent.hp.quad1345 hpent.step1.hq, flipQuadLabelled_label_new]
    simp only [pentDiag13, pentDiag14, diagonalToChord_quadDiag13,
      quadSide12_def, quadSide23_def, quadSide34_def, quadSide41_def,
      pentSide34, pentSide45, pentSide51, c, d, e, x, y]
  have hL2_w : L₂.label (diagonalToChord (pentDiag25 hpent.hp)) =
      (pentagonStep2 a b c d e x (L₁.label (diagonalToChord (pentDiag35 hpent.hp)))).1 := by
    dsimp only [L₂, pentDiag25]
    rw [flipQuadLabelled_label_new L₁ hpent.step2]
    have hs12_ne := hne (pentSide12 hpent.hp) (by simp)
    have hs23_ne := hne (pentSide23 hpent.hp) (by simp)
    have hs51_ne := hne (pentSide51 hpent.hp) (by simp)
    have hd13_ne := hne (diagonalToChord (pentDiag13 hpent.hp)) (by simp)
    have hs34_eq : quadSide34 hpent.step2.hq = diagonalToChord (pentDiag35 hpent.hp) := by
      simp only [quadSide34_def, pentDiag35, diagonalToChord_quadDiag24]
    change ptolemyTransform (L₁.label (pentSide12 hpent.hp)) (L₁.label (pentSide23 hpent.hp))
      (L₁.label (quadSide34 hpent.step2.hq)) (L₁.label (pentSide51 hpent.hp))
      (L₁.label (diagonalToChord (pentDiag13 hpent.hp))) = _
    rw [hs34_eq, hL1_other _ hs12_ne.1, hL1_other _ hs23_ne.1,
      hL1_other _ hs51_ne.1, hL1_other _ hd13_ne.1, pentagonStep2_def]
  have hL3_u : L₃.label (diagonalToChord (pentDiag24 hpent.hp)) =
      (pentagonStep3 a b c d e (L₂.label (diagonalToChord (pentDiag25 hpent.hp)))
        (L₁.label (diagonalToChord (pentDiag35 hpent.hp)))).2 := by
    dsimp only [L₃]
    have hq3 : hpent.step3.hq = hpent.hp.quad3452 := Subsingleton.elim _ _
    have hd3 : pentDiag24 hpent.hp = quadDiag24 hpent.step3.hq := by
      rw [pentDiag24, hq3]
    rw [hd3, flipQuadLabelled_label_new L₂ hpent.step3]
    have hs23_ne := hne (pentSide23 hpent.hp) (by simp)
    have hs34_ne := hne (pentSide34 hpent.hp) (by simp)
    have hs45_ne := hne (pentSide45 hpent.hp) (by simp)
    have hs34_eq : quadSide34 hpent.step3.hq = diagonalToChord (pentDiag25 hpent.hp) := by
      simp only [quadSide34_def, pentDiag25, diagonalToChord_quadDiag24]
      exact polygonChordOfNe_comm v₅ v₂ hpent.step3.hq.ne₃₄
    change ptolemyTransform (L₂.label (pentSide34 hpent.hp)) (L₂.label (pentSide45 hpent.hp))
      (L₂.label (quadSide34 hpent.step3.hq)) (L₂.label (pentSide23 hpent.hp))
      (L₂.label (diagonalToChord (pentDiag35 hpent.hp))) = _
    rw [hs34_eq, hL2_other _ hs34_ne.2.1, hL1_other _ hs34_ne.1,
      hL2_other _ hs45_ne.2.1, hL1_other _ hs45_ne.1,
      hL2_other _ hs23_ne.2.1, hL1_other _ hs23_ne.1,
      hL2_other _ hne_diags.2.1, pentagonStep3_def]
    simp only [ptolemyTransform_def, b, c, d]
    ring
  have hL2_w' : L₂.label (diagonalToChord (pentDiag25 hpent.hp)) =
      (pentagonStep2 a b c d e (pentagonStep1 a b c d e x y).1
        (pentagonStep1 a b c d e x y).2).1 := by
    rw [hL2_w, hL1_z, pentagonStep1_def]
  have hL3_u' : L₃.label (diagonalToChord (pentDiag24 hpent.hp)) =
      (pentagonStep3 a b c d e
        (pentagonStep2 a b c d e (pentagonStep1 a b c d e x y).1
          (pentagonStep1 a b c d e x y).2).1
        (pentagonStep2 a b c d e (pentagonStep1 a b c d e x y).1
          (pentagonStep1 a b c d e x y).2).2).2 := by
    rw [hL3_u, hL2_w', hL1_z, pentagonStep2_def, pentagonStep1_def]
  have hL4_v : L₄.label (diagonalToChord (pentDiag14 hpent.hp)) = y := by
    dsimp only [L₄]
    rw [← h4_diag, flipQuadLabelled_label_new L₃ hpent.step4]
    have hs12_ne := hne (pentSide12 hpent.hp) (by simp)
    have hs45_ne := hne (pentSide45 hpent.hp) (by simp)
    have hs51_ne := hne (pentSide51 hpent.hp) (by simp)
    have hs12_eq : quadSide12 hpent.step4.hq = diagonalToChord (pentDiag24 hpent.hp) := by
      simp only [quadSide12_def, pentDiag24, diagonalToChord_quadDiag24]
      exact polygonChordOfNe_comm v₂ v₄ hpent.step4.hq.ne₁₂
    change ptolemyTransform (L₃.label (quadSide12 hpent.step4.hq))
      (L₃.label (pentSide45 hpent.hp)) (L₃.label (pentSide51 hpent.hp))
      (L₃.label (pentSide12 hpent.hp)) (L₃.label (diagonalToChord (pentDiag25 hpent.hp))) = y
    rw [hs12_eq, hL3_other _ hs45_ne.2.2, hL2_other _ hs45_ne.2.1, hL1_other _ hs45_ne.1,
      hL3_other _ hs51_ne.2.2, hL2_other _ hs51_ne.2.1, hL1_other _ hs51_ne.1,
      hL3_other _ hs12_ne.2.2, hL2_other _ hs12_ne.2.1, hL1_other _ hs12_ne.1,
      hL3_other _ hne_diags.2.2.2, hL3_u', hL2_w']
    have hv4 := pentagonStep4_fst_eq (a := a) (b := b) (c := c) (d := d) (e := e)
      (x := x) (y := y) hx hy hz hw
    dsimp only [pentagonStep4_def, pentagonStep3_def, pentagonStep2_def, pentagonStep1_def] at hv4 ⊢
    rw [ptolemyTransform_cyclic]
    exact hv4
  have hL5_x : L₅.label (diagonalToChord (pentDiag13 hpent.hp)) = x := by
    dsimp only [L₅]
    rw [← h5_diag, flipQuadLabelled_label_new L₄ hpent.step5]
    have hs12_ne := hne (pentSide12 hpent.hp) (by simp)
    have hs23_ne := hne (pentSide23 hpent.hp) (by simp)
    have hs34_ne := hne (pentSide34 hpent.hp) (by simp)
    have hs12_ne14 := hne14 (pentSide12 hpent.hp) (by simp)
    have hs23_ne14 := hne14 (pentSide23 hpent.hp) (by simp)
    have hs34_ne14 := hne14 (pentSide34 hpent.hp) (by simp)
    have hd24_ne14 : diagonalToChord (pentDiag24 hpent.hp) ≠
        diagonalToChord (pentDiag14 hpent.hp) :=
      (hne (diagonalToChord (pentDiag14 hpent.hp)) (by simp)).2.2.symm
    have hs34_eq : quadSide34 hpent.step5.hq = diagonalToChord (pentDiag14 hpent.hp) := by
      simp only [quadSide34_def, pentDiag14, diagonalToChord_quadDiag13]
      exact polygonChordOfNe_comm v₄ v₁ hpent.step5.hq.ne₃₄
    have hd13_eq : diagonalToChord (quadDiag13 hpent.step5.hq) =
        diagonalToChord (pentDiag24 hpent.hp) := by
      simp only [diagonalToChord_quadDiag13, pentDiag24, diagonalToChord_quadDiag24]
      exact polygonChordOfNe_comm v₂ v₄ hpent.step5.hq.ne₁₃
    change ptolemyTransform (L₄.label (pentSide23 hpent.hp))
      (L₄.label (pentSide34 hpent.hp)) (L₄.label (quadSide34 hpent.step5.hq))
      (L₄.label (pentSide12 hpent.hp))
      (L₄.label (diagonalToChord (quadDiag13 hpent.step5.hq))) = x
    rw [hs34_eq, hd13_eq, hL4_other _ hs23_ne14, hL3_other _ hs23_ne.2.2,
      hL2_other _ hs23_ne.2.1, hL1_other _ hs23_ne.1,
      hL4_other _ hs34_ne14, hL3_other _ hs34_ne.2.2,
      hL2_other _ hs34_ne.2.1, hL1_other _ hs34_ne.1,
      hL4_other _ hs12_ne14, hL3_other _ hs12_ne.2.2,
      hL2_other _ hs12_ne.2.1, hL1_other _ hs12_ne.1,
      hL4_other _ hd24_ne14, hL4_v, hL3_u']
    have hv4 := pentagonStep4_fst_eq (a := a) (b := b) (c := c) (d := d) (e := e)
      (x := x) (y := y) hx hy hz hw
    have hv5 := pentagonStep5_fst_eq (a := a) (b := b) (c := c) (d := d) (e := e)
      (x := x) (y := y) hx hy hz hw hu
    rw [pentagonFiveFlips_def] at hv5
    dsimp only [pentagonStep5_def, pentagonStep4_def, pentagonStep3_def, pentagonStep2_def,
      pentagonStep1_def] at hv4 hv5 ⊢
    rw [hv4] at hv5
    rw [← ptolemyTransform_cyclic] at hv5
    exact hv5
  have h13_ne_35 := (hne (diagonalToChord (pentDiag13 hpent.hp)) (by simp)).1
  have h13_ne_25 := (hne (diagonalToChord (pentDiag13 hpent.hp)) (by simp)).2.1
  have h13_ne_24 := (hne (diagonalToChord (pentDiag13 hpent.hp)) (by simp)).2.2
  have h14_ne_35 := (hne (diagonalToChord (pentDiag14 hpent.hp)) (by simp)).1
  have h14_ne_25 := (hne (diagonalToChord (pentDiag14 hpent.hp)) (by simp)).2.1
  have h14_ne_24 := (hne (diagonalToChord (pentDiag14 hpent.hp)) (by simp)).2.2
  have hL5_14 : L₅.label (diagonalToChord (pentDiag14 hpent.hp)) = y := by
    rw [hL5_other _ hne_diags.1.symm, hL4_v]
  have hL5_35 : L₅.label (diagonalToChord (pentDiag35 hpent.hp)) =
      (pentagonStep1 a b c d e x y).2 := by
    rw [hL5_other _ h13_ne_35.symm, hL4_other _ h14_ne_35.symm,
      hL3_other _ hne_diags.2.2.1, hL2_other _ hne_diags.2.1]
    exact hL1_z
  have hL5_25 : L₅.label (diagonalToChord (pentDiag25 hpent.hp)) =
      (pentagonStep2 a b c d e x (L₅.label (diagonalToChord (pentDiag35 hpent.hp)))).1 := by
    rw [hL5_35, hL5_other _ h13_ne_25.symm, hL4_other _ h14_ne_25.symm,
      hL3_other _ hne_diags.2.2.2]
    exact hL2_w.trans (by rw [hL1_z])
  have hL5_24 : L₅.label (diagonalToChord (pentDiag24 hpent.hp)) =
      (pentagonStep3 a b c d e (L₅.label (diagonalToChord (pentDiag25 hpent.hp)))
        (L₅.label (diagonalToChord (pentDiag35 hpent.hp)))).2 := by
    rw [hL5_25, hL5_35, hL5_other _ h13_ne_24.symm, hL4_other _ h14_ne_24.symm]
    exact hL3_u.trans (by rw [hL2_w, hL1_z])
  refine ⟨htri, hL5_x, hL5_14, hL5_35, hL5_25, hL5_24, ?_⟩
  intro ch hc13 hc14 hc35 hc25 hc24
  change L₅.label ch = L.label ch
  rw [hL5_other ch hc13, hL4_other ch hc14, hL3_other ch hc24, hL2_other ch hc25,
    hL1_other ch hc35]

/-- Five-step pentagon coherence on active chords (Lemma `lm1`): performing the five Whitehead
flips around `(v₁, v₂, v₃, v₄, v₅)` restores the underlying canonical `PolygonTriangulation m`
and every active chord label whenever all intermediate Ptolemy denominators are nonzero. -/
theorem flipQuadLabelled_pentagon_eq_on_active {m : ℕ} {K : Type*} [Field K]
    (L : LabelledTriangulation m K) {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hpent : FlippablePent L.triangulation v₁ v₂ v₃ v₄ v₅)
    (hx : L.label (diagonalToChord (pentDiag13 hpent.hp)) ≠ 0)
    (hy : L.label (diagonalToChord (pentDiag14 hpent.hp)) ≠ 0)
    (hz : L.label (diagonalToChord (pentDiag13 hpent.hp)) * L.label (pentSide45 hpent.hp) +
      L.label (pentSide34 hpent.hp) * L.label (pentSide51 hpent.hp) ≠ 0)
    (hw : L.label (pentSide12 hpent.hp) * L.label (diagonalToChord (pentDiag13 hpent.hp)) *
        L.label (pentSide45 hpent.hp) +
      L.label (pentSide12 hpent.hp) * L.label (pentSide34 hpent.hp) *
        L.label (pentSide51 hpent.hp) +
      L.label (pentSide23 hpent.hp) * L.label (pentSide51 hpent.hp) *
        L.label (diagonalToChord (pentDiag14 hpent.hp)) ≠ 0)
    (hu : L.label (pentSide12 hpent.hp) * L.label (pentSide34 hpent.hp) +
      L.label (pentSide23 hpent.hp) * L.label (diagonalToChord (pentDiag14 hpent.hp)) ≠ 0) :
    (pentagonFlipSeq L hpent).EqOnActive L := by
  obtain ⟨htri, h13, h14, _, _, _, hother⟩ := pentagonFlipSeq_eval L hpent hx hy hz hw hu
  refine ⟨htri, fun c hc => ?_⟩
  rw [htri] at hc
  by_cases hc13 : c = diagonalToChord (pentDiag13 hpent.hp)
  · exact hc13 ▸ h13
  by_cases hc14 : c = diagonalToChord (pentDiag14 hpent.hp)
  · exact hc14 ▸ h14
  have hc35 : c ≠ diagonalToChord (pentDiag35 hpent.hp) := by
    intro heq; subst heq
    exact L.triangulation.not_crosses_of_mem hpent.hdiag14 (diagonal_mem_of_hasChord hc)
      (crosses_quadDiag13_quadDiag24 hpent.hp.quad1345)
  have hc25 : c ≠ diagonalToChord (pentDiag25 hpent.hp) := by
    intro heq; subst heq
    exact L.triangulation.not_crosses_of_mem hpent.hdiag13 (diagonal_mem_of_hasChord hc)
      (crosses_quadDiag13_quadDiag24 hpent.hp.quad1235)
  have hc24 : c ≠ diagonalToChord (pentDiag24 hpent.hp) := by
    intro heq; subst heq
    refine L.triangulation.not_crosses_of_mem hpent.hdiag13 (diagonal_mem_of_hasChord hc) ?_
    rw [← chordCrosses_diagonalToChord_iff]
    have hcr := (crosses_quadDiag13_quadDiag24 hpent.hp.quad2341).symm
    rw [← chordCrosses_diagonalToChord_iff] at hcr
    simp only [pentDiag13, pentDiag24, diagonalToChord_quadDiag13,
      diagonalToChord_quadDiag24] at hcr ⊢
    rw [polygonChordOfNe_comm v₃ v₁ hpent.hp.quad2341.ne₂₄,
      polygonChordOfNe_comm v₂ v₄ hpent.hp.quad3452.ne₂₄.symm] at hcr
    exact hcr
  exact hother c hc13 hc14 hc35 hc25 hc24

/-- Five-step pentagon coherence (Lemma `lm1`): performing the five Whitehead flips around a
convex pentagon `(v₁, v₂, v₃, v₄, v₅)` restores the exact `LabelledTriangulation m K` whenever
all intermediate Ptolemy denominators are nonzero and the three off-triangulation pentagon
diagonals carry their compatible Ptolemy labels. -/
theorem flipQuadLabelled_pentagon {m : ℕ} {K : Type*} [Field K]
    (L : LabelledTriangulation m K) {v₁ v₂ v₃ v₄ v₅ : Fin m}
    (hpent : FlippablePent L.triangulation v₁ v₂ v₃ v₄ v₅)
    (hx : L.label (diagonalToChord (pentDiag13 hpent.hp)) ≠ 0)
    (hy : L.label (diagonalToChord (pentDiag14 hpent.hp)) ≠ 0)
    (hz : L.label (diagonalToChord (pentDiag13 hpent.hp)) * L.label (pentSide45 hpent.hp) +
      L.label (pentSide34 hpent.hp) * L.label (pentSide51 hpent.hp) ≠ 0)
    (hw : L.label (pentSide12 hpent.hp) * L.label (diagonalToChord (pentDiag13 hpent.hp)) *
        L.label (pentSide45 hpent.hp) +
      L.label (pentSide12 hpent.hp) * L.label (pentSide34 hpent.hp) *
        L.label (pentSide51 hpent.hp) +
      L.label (pentSide23 hpent.hp) * L.label (pentSide51 hpent.hp) *
        L.label (diagonalToChord (pentDiag14 hpent.hp)) ≠ 0)
    (hu : L.label (pentSide12 hpent.hp) * L.label (pentSide34 hpent.hp) +
      L.label (pentSide23 hpent.hp) * L.label (diagonalToChord (pentDiag14 hpent.hp)) ≠ 0)
    (hoff35 : L.label (diagonalToChord (pentDiag35 hpent.hp)) =
      (pentagonStep1 (L.label (pentSide12 hpent.hp)) (L.label (pentSide23 hpent.hp))
        (L.label (pentSide34 hpent.hp)) (L.label (pentSide45 hpent.hp))
        (L.label (pentSide51 hpent.hp)) (L.label (diagonalToChord (pentDiag13 hpent.hp)))
        (L.label (diagonalToChord (pentDiag14 hpent.hp)))).2)
    (hoff25 : L.label (diagonalToChord (pentDiag25 hpent.hp)) =
      (pentagonStep2 (L.label (pentSide12 hpent.hp)) (L.label (pentSide23 hpent.hp))
        (L.label (pentSide34 hpent.hp)) (L.label (pentSide45 hpent.hp))
        (L.label (pentSide51 hpent.hp)) (L.label (diagonalToChord (pentDiag13 hpent.hp)))
        (L.label (diagonalToChord (pentDiag35 hpent.hp)))).1)
    (hoff24 : L.label (diagonalToChord (pentDiag24 hpent.hp)) =
      (pentagonStep3 (L.label (pentSide12 hpent.hp)) (L.label (pentSide23 hpent.hp))
        (L.label (pentSide34 hpent.hp)) (L.label (pentSide45 hpent.hp))
        (L.label (pentSide51 hpent.hp)) (L.label (diagonalToChord (pentDiag25 hpent.hp)))
        (L.label (diagonalToChord (pentDiag35 hpent.hp)))).2) :
    pentagonFlipSeq L hpent = L := by
  obtain ⟨htri, h13, h14, h35, h25, h24, hother⟩ := pentagonFlipSeq_eval L hpent hx hy hz hw hu
  ext c
  · rw [congrArg PolygonTriangulation.diagonals htri]
  · by_cases hc13 : c = diagonalToChord (pentDiag13 hpent.hp)
    · exact hc13 ▸ h13
    by_cases hc14 : c = diagonalToChord (pentDiag14 hpent.hp)
    · exact hc14 ▸ h14
    by_cases hc35 : c = diagonalToChord (pentDiag35 hpent.hp)
    · exact hc35 ▸ h35.trans hoff35.symm
    by_cases hc25 : c = diagonalToChord (pentDiag25 hpent.hp)
    · exact hc25 ▸ h25.trans (by rw [h35, ← hoff35, hoff25])
    by_cases hc24 : c = diagonalToChord (pentDiag24 hpent.hp)
    · exact hc24 ▸ h24.trans (by rw [h25, h35, ← hoff35, ← hoff25, hoff24])
    exact hother c hc13 hc14 hc35 hc25 hc24

end PentagonCoherence

section NonVacuityWitnesses

/-- Non-vacuity witness: the canonical 4-gon fan triangulation `fanTriangulation 4 _` realizes
`FlippableQuad` on `(0, 1, 2, 3)`. -/
theorem flippableQuad_fan4 :
    FlippableQuad (fanTriangulation 4 (by omega))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ := by
  have hq : IsCyclicQuad (⟨0, by omega⟩ : Fin 4)
      ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ :=
    Or.inl ⟨by decide, by decide, by decide⟩
  refine ⟨hq, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    apply diagonalToChord_injective
    rw [diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
    simp [polygonChordLo_ofNe, polygonChordHi_ofNe]
  · exact Or.inl (by
      simp [isBoundaryEdge_iff, quadSide12_def, polygonChordLo_ofNe, polygonChordHi_ofNe])
  · exact Or.inl (by
      simp [isBoundaryEdge_iff, quadSide23_def, polygonChordLo_ofNe, polygonChordHi_ofNe])
  · exact Or.inl (by
      simp [isBoundaryEdge_iff, quadSide34_def, polygonChordLo_ofNe, polygonChordHi_ofNe])
  · exact Or.inl (by
      simp [isBoundaryEdge_iff, quadSide41_def, polygonChordLo_ofNe, polygonChordHi_ofNe])

/-- Non-vacuity witness: the canonical 5-gon fan triangulation `fanTriangulation 5 _` realizes
`FlippablePent` on `(0, 1, 2, 3, 4)`. -/
theorem flippablePent_fan5 :
    FlippablePent (fanTriangulation 5 (by omega))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ := by
  have hp : IsCyclicPent (⟨0, by omega⟩ : Fin 5)
      ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ :=
    Or.inl ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    apply diagonalToChord_injective
    rw [pentDiag13, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
    simp [polygonChordLo_ofNe, polygonChordHi_ofNe]
  · refine Finset.mem_image.mpr ⟨⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    apply diagonalToChord_injective
    rw [pentDiag14, diagonalToChord_quadDiag13, polygonChord_eq_iff_lo_hi]
    simp [polygonChordLo_ofNe, polygonChordHi_ofNe]
  · exact Or.inl (by
      simp [isBoundaryEdge_iff, pentSide12, quadSide12_def, polygonChordLo_ofNe,
        polygonChordHi_ofNe])
  · exact Or.inl (by
      simp [isBoundaryEdge_iff, pentSide23, quadSide23_def, polygonChordLo_ofNe,
        polygonChordHi_ofNe])
  · exact Or.inl (by
      simp [isBoundaryEdge_iff, pentSide34, quadSide23_def, polygonChordLo_ofNe,
        polygonChordHi_ofNe])
  · exact Or.inl (by
      simp [isBoundaryEdge_iff, pentSide45, quadSide34_def, polygonChordLo_ofNe,
        polygonChordHi_ofNe])
  · exact Or.inl (by
      simp [isBoundaryEdge_iff, pentSide51, quadSide41_def, polygonChordLo_ofNe,
        polygonChordHi_ofNe])

end NonVacuityWitnesses

end

end Papers.arxiv_2305_11945
