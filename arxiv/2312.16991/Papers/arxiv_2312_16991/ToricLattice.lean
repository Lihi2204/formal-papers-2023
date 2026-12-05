module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchen Zhao, Dong E. Liu, "Extracting
   Error Thresholds through the Framework of Approximate Quantum Error Correction Condition",
   arXiv:2312.16991 (v1), https://arxiv.org/abs/2312.16991, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.043258. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16991/README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.MultiBodyGKS
public import Mathlib.Data.ZMod.Basic

/-!
# 2D Periodic Toric Code Lattice, Coboundaries, and Non-Contractible Loops

Formalizes the geometric `L × L` periodic square torus lattice (`ToricSite`, `ToricEdge`,
`ToricConfig`), plaquette boundary and dual coboundary operators (`plaquetteBoundary`,
`coboundary`, `plaquetteSetEdgeBoundary`), vertex star neighborhoods (`vertexStar`),
non-contractible primal `Z`-loops and dual `X`-loops (`logicalZLoop1`, `logicalZLoop2`,
`dualXLoop1`, `dualXLoop2`), homology classes (`logicalClass`), and commutation signs
(`commSign`) used by the imperfectly prepared 2D toric code. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.ToricSite`, `ToricEdge`, `ToricConfig`: vertices/plaquettes
  `ZMod L × ZMod L`, edges `Bool × ZMod L × ZMod L` (`2 * L ^ 2` data qubits), and computational
  `Z`-eigenbasis configurations.
- `Papers.arxiv_2312_16991.plaquetteBoundary`, `coboundary`, `vertexStar`,
  `plaquetteSetEdgeBoundary`: primal/dual lattice operators, coboundary homomorphism `∂*`, and
  plaquette-set edge boundaries.
- `Papers.arxiv_2312_16991.logicalZLoop1`, `logicalZLoop2`, `dualXLoop1`, `dualXLoop2`,
  `logicalZSupport`, `logicalClass`, `commSign`: non-contractible loops, homology classes, and
  logical commutation signs.

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text Eq. (12) and
Supplemental Information Sec. SIII, Eqs. (S66) and (S73)–(S80).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_16991

/-! ### Section 1: 2D Periodic Square Lattice, Coboundaries, and Non-Contractible Loops -/

/-- Plaquette and vertex index type `(x, y)` of the `L × L` periodic square torus. -/
abbrev ToricSite (L : ℕ) : Type := ZMod L × ZMod L

/-- Edge (data-qubit) index type `(dir, x, y)` of the `L × L` periodic square torus, where
`dir = false` denotes the horizontal edge at `(x, y)` and `dir = true` denotes the vertical edge
at `(x, y)`. -/
abbrev ToricEdge (L : ℕ) : Type := Bool × ZMod L × ZMod L

/-- Computational Pauli-`Z` basis configuration on the `2 * L ^ 2` edges of the torus. -/
abbrev ToricConfig (L : ℕ) : Type := ToricEdge L → Bool

/-- Number of vertices (or plaquettes) on the `L × L` torus equals `L ^ 2`. -/
theorem card_toricSite (L : ℕ) [NeZero L] : Fintype.card (ToricSite L) = L ^ 2 := by
  simp [ToricSite, sq]

/-- Number of data-qubit edges on the `L × L` torus equals `2 * L ^ 2`. -/
theorem card_toricEdge (L : ℕ) [NeZero L] : Fintype.card (ToricEdge L) = 2 * L ^ 2 := by
  simp [ToricEdge, sq]

/-- Number of computational basis configurations equals `2 ^ (2 * L ^ 2)`. -/
theorem card_toricConfig (L : ℕ) [NeZero L] :
    Fintype.card (ToricConfig L) = 2 ^ (2 * L ^ 2) := by
  simp [ToricConfig, sq]

private lemma zmod_one_ne_zero {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := fun h ↦ by
  have h1 : L = 1 := ZMod.one_eq_zero_iff.mp h; omega

private lemma zmod_add_one_ne_self {L : ℕ} (hL : 2 ≤ L) (x : ZMod L) : x + 1 ≠ x := fun h ↦
  zmod_one_ne_zero hL (add_eq_left.mp h)

private lemma zmod_sub_one_ne_self {L : ℕ} (hL : 2 ≤ L) (x : ZMod L) : x - 1 ≠ x := fun h ↦
  zmod_add_one_ne_self hL x (eq_add_of_sub_eq h).symm

/-- The four boundary edges around plaquette `p = (x, y)` on the `L × L` torus. -/
def plaquetteBoundary {L : ℕ} (p : ToricSite L) : Finset (ToricEdge L) :=
  {(false, p.1, p.2), (false, p.1, p.2 + 1), (true, p.1, p.2), (true, p.1 + 1, p.2)}

/-- Definitional expansion of `plaquetteBoundary`. -/
theorem plaquetteBoundary_def {L : ℕ} (p : ToricSite L) :
    plaquetteBoundary p =
      {(false, p.1, p.2), (false, p.1, p.2 + 1), (true, p.1, p.2), (true, p.1 + 1, p.2)} := by
  rfl

/-- Membership characterization for `plaquetteBoundary`. -/
@[simp, grind =]
theorem mem_plaquetteBoundary_iff {L : ℕ} (p : ToricSite L) (e : ToricEdge L) :
    e ∈ plaquetteBoundary p ↔
      e = (false, p.1, p.2) ∨ e = (false, p.1, p.2 + 1) ∨
        e = (true, p.1, p.2) ∨ e = (true, p.1 + 1, p.2) := by
  simp [plaquetteBoundary_def]

/-- Every plaquette boundary has cardinality `4` when `2 ≤ L`. -/
@[simp]
theorem plaquetteBoundary_card {L : ℕ} (hL : 2 ≤ L) (p : ToricSite L) :
    (plaquetteBoundary p).card = 4 := by
  rw [plaquetteBoundary_def]
  have hy : (false, p.1, p.2) ≠ (false, p.1, p.2 + 1) := fun h ↦
    zmod_add_one_ne_self hL p.2 (Prod.mk.inj (Prod.mk.inj h).2).2.symm
  have hx : (true, p.1, p.2) ≠ (true, p.1 + 1, p.2) := fun h ↦
    zmod_add_one_ne_self hL p.1 (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  rw [Finset.card_insert_of_notMem (by simp [hy]), Finset.card_insert_of_notMem (by simp),
    Finset.card_pair hx]

/-- Horizontal edge `(false, x, y)` lies only in plaquettes `(x, y)` and `(x, y - 1)`. -/
theorem mem_plaquetteBoundary_false_iff {L : ℕ} (x y : ZMod L) (p : ToricSite L) :
    (false, x, y) ∈ plaquetteBoundary p ↔ p = (x, y) ∨ p = (x, y - 1) := by
  rcases p with ⟨px, py⟩
  rw [mem_plaquetteBoundary_iff]
  simp only [Prod.mk.injEq, reduceCtorEq, false_and, or_false, true_and]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, (add_sub_cancel_right py 1).symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, (sub_add_cancel y 1).symm⟩

/-- Vertical edge `(true, x, y)` lies only in plaquettes `(x, y)` and `(x - 1, y)`. -/
theorem mem_plaquetteBoundary_true_iff {L : ℕ} (x y : ZMod L) (p : ToricSite L) :
    (true, x, y) ∈ plaquetteBoundary p ↔ p = (x, y) ∨ p = (x - 1, y) := by
  rcases p with ⟨px, py⟩
  rw [mem_plaquetteBoundary_iff]
  simp only [Prod.mk.injEq, reduceCtorEq, false_and, false_or, true_and]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨(add_sub_cancel_right px 1).symm, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨(sub_add_cancel x 1).symm, rfl⟩

/-- Dual coboundary `∂* c*` of an edge subset `c`, consisting of plaquettes intersecting `c` in
an odd number of boundary edges (SI Eq. S73). -/
def coboundary {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) : Finset (ToricSite L) :=
  Finset.univ.filter fun p ↦ Odd (c ∩ plaquetteBoundary p).card

/-- Definitional expansion of `coboundary`. -/
theorem coboundary_def {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) :
    coboundary c = Finset.univ.filter fun p ↦ Odd (c ∩ plaquetteBoundary p).card := by rfl

/-- Membership characterization for `coboundary`. -/
@[simp, grind =]
theorem mem_coboundary_iff {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) (p : ToricSite L) :
    p ∈ coboundary c ↔ Odd (c ∩ plaquetteBoundary p).card := by simp [coboundary_def]

/-- The coboundary of the empty edge set is empty. -/
@[simp]
theorem coboundary_empty {L : ℕ} [NeZero L] : coboundary (∅ : Finset (ToricEdge L)) = ∅ := by
  ext p; simp [mem_coboundary_iff]

private lemma card_symmDiff_add_two_mul_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2; omega

private lemma odd_card_symmDiff_iff {α : Type*} [DecidableEq α] (A B : Finset α) :
    Odd (symmDiff A B).card ↔ (Odd A.card ↔ ¬ Odd B.card) := by
  have hcard := card_symmDiff_add_two_mul_inter A B
  simp only [Nat.odd_iff]; omega

/-- `ℤ₂`-linearity of `coboundary` with respect to symmetric difference. -/
theorem coboundary_symmDiff {L : ℕ} [NeZero L] (c₁ c₂ : Finset (ToricEdge L)) :
    coboundary (symmDiff c₁ c₂) = symmDiff (coboundary c₁) (coboundary c₂) := by
  ext p
  have hinter : symmDiff c₁ c₂ ∩ plaquetteBoundary p =
      symmDiff (c₁ ∩ plaquetteBoundary p) (c₂ ∩ plaquetteBoundary p) := by
    ext e; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto
  rw [mem_coboundary_iff, hinter, odd_card_symmDiff_iff, Finset.mem_symmDiff,
    mem_coboundary_iff, mem_coboundary_iff]
  tauto

/-- Two error cochains have equal coboundary iff their symmetric difference is coboundary-free. -/
theorem coboundary_symmDiff_eq_empty_iff {L : ℕ} [NeZero L] (c₁ c₂ : Finset (ToricEdge L)) :
    coboundary (symmDiff c₁ c₂) = ∅ ↔ coboundary c₁ = coboundary c₂ := by
  rw [coboundary_symmDiff, ← Finset.bot_eq_empty, symmDiff_eq_bot]

private lemma odd_singleton_inter_iff {α : Type*} [DecidableEq α] (a : α) (B : Finset α) :
    Odd ({a} ∩ B).card ↔ a ∈ B := by
  by_cases ha : a ∈ B
  · rw [Finset.singleton_inter_of_mem ha, Finset.card_singleton]; simp [ha]
  · rw [Finset.singleton_inter_of_notMem ha, Finset.card_empty]; simp [ha]

/-- Coboundary of a single horizontal edge `(false, x, y)`. -/
theorem coboundary_singleton_false {L : ℕ} [NeZero L] (x y : ZMod L) :
    coboundary ({(false, x, y)} : Finset (ToricEdge L)) = {(x, y), (x, y - 1)} := by
  ext p
  rw [mem_coboundary_iff, odd_singleton_inter_iff, mem_plaquetteBoundary_false_iff]
  simp

/-- Coboundary of a single vertical edge `(true, x, y)`. -/
theorem coboundary_singleton_true {L : ℕ} [NeZero L] (x y : ZMod L) :
    coboundary ({(true, x, y)} : Finset (ToricEdge L)) = {(x, y), (x - 1, y)} := by
  ext p
  rw [mem_coboundary_iff, odd_singleton_inter_iff, mem_plaquetteBoundary_true_iff]
  simp

/-- Every single-edge error creates exactly `2` plaquette syndrome defects when `2 ≤ L`. -/
@[simp]
theorem coboundary_singleton_card {L : ℕ} [NeZero L] (hL : 2 ≤ L) (e : ToricEdge L) :
    (coboundary {e}).card = 2 := by
  rcases e with ⟨_ | _, x, y⟩
  · rw [coboundary_singleton_false]
    exact Finset.card_pair fun h ↦ zmod_sub_one_ne_self hL y (Prod.mk.inj h).2.symm
  · rw [coboundary_singleton_true]
    exact Finset.card_pair fun h ↦ zmod_sub_one_ne_self hL x (Prod.mk.inj h).1.symm

/-- A single-edge error has non-empty coboundary when `2 ≤ L`. -/
theorem coboundary_singleton_ne_empty {L : ℕ} [NeZero L] (hL : 2 ≤ L) (e : ToricEdge L) :
    coboundary {e} ≠ ∅ := by
  intro h; have hc := coboundary_singleton_card hL e
  rw [h, Finset.card_empty] at hc; omega

/-- Every error cochain has an even number of plaquette syndrome defects when `2 ≤ L`. -/
theorem even_card_coboundary {L : ℕ} [NeZero L] (hL : 2 ≤ L) (c : Finset (ToricEdge L)) :
    Even (coboundary c).card := by
  induction c using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have hins : insert e s = symmDiff {e} s := by
      ext x; simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun hxe ↦ Or.inl ⟨hxe, fun hxs ↦ he (hxe ▸ hxs)⟩)
          (fun hxs ↦ Or.inr ⟨hxs, fun hxe ↦ he (hxe ▸ hxs)⟩),
        fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1)⟩
    rw [hins, coboundary_symmDiff]
    have hcard := card_symmDiff_add_two_mul_inter (coboundary {e}) (coboundary s)
    rw [coboundary_singleton_card hL e] at hcard
    rw [Nat.even_iff] at ih ⊢; omega

/-- The four edges incident to vertex `v = (x, y)` on the `L × L` torus. -/
def vertexStar {L : ℕ} (v : ToricSite L) : Finset (ToricEdge L) :=
  {(false, v.1, v.2), (false, v.1 - 1, v.2), (true, v.1, v.2), (true, v.1, v.2 - 1)}

/-- Definitional expansion of `vertexStar`. -/
theorem vertexStar_def {L : ℕ} (v : ToricSite L) :
    vertexStar v =
      {(false, v.1, v.2), (false, v.1 - 1, v.2), (true, v.1, v.2), (true, v.1, v.2 - 1)} := by
  rfl

/-- Membership characterization for `vertexStar`. -/
@[simp, grind =]
theorem mem_vertexStar_iff {L : ℕ} (v : ToricSite L) (e : ToricEdge L) :
    e ∈ vertexStar v ↔
      e = (false, v.1, v.2) ∨ e = (false, v.1 - 1, v.2) ∨
        e = (true, v.1, v.2) ∨ e = (true, v.1, v.2 - 1) := by simp [vertexStar_def]

/-- Every vertex star has cardinality `4` when `2 ≤ L`. -/
@[simp]
theorem vertexStar_card {L : ℕ} (hL : 2 ≤ L) (v : ToricSite L) :
    (vertexStar v).card = 4 := by
  rw [vertexStar_def]
  have hx : (false, v.1, v.2) ≠ (false, v.1 - 1, v.2) := fun h ↦
    zmod_sub_one_ne_self hL v.1 (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  have hy : (true, v.1, v.2) ≠ (true, v.1, v.2 - 1) := fun h ↦
    zmod_sub_one_ne_self hL v.2 (Prod.mk.inj (Prod.mk.inj h).2).2.symm
  rw [Finset.card_insert_of_notMem (by simp [hx]), Finset.card_insert_of_notMem (by simp),
    Finset.card_pair hy]

/-- Every vertex star has empty coboundary (`∂* (star v) = ∅`) when `2 ≤ L`. -/
@[simp]
theorem coboundary_vertexStar {L : ℕ} [NeZero L] (hL : 2 ≤ L) (v : ToricSite L) :
    coboundary (vertexStar v) = ∅ := by
  have hdecomp : vertexStar v =
      symmDiff (symmDiff {(false, v.1, v.2)} {(false, v.1 - 1, v.2)})
        (symmDiff {(true, v.1, v.2)} {(true, v.1, v.2 - 1)}) := by
    ext ⟨_ | _, ex, ey⟩ <;>
      simp only [mem_vertexStar_iff, Finset.mem_symmDiff, Finset.mem_singleton, Prod.mk.injEq,
        reduceCtorEq, false_and, or_false, false_or, true_and, not_false_eq_true, and_true]
    · constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨⟨rfl, rfl⟩, fun h ↦ zmod_sub_one_ne_self hL v.1 h.1.symm⟩
        · exact Or.inr ⟨⟨rfl, rfl⟩, fun h ↦ zmod_sub_one_ne_self hL v.1 h.1⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr h
    · constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨⟨rfl, rfl⟩, fun h ↦ zmod_sub_one_ne_self hL v.2 h.2.symm⟩
        · exact Or.inr ⟨⟨rfl, rfl⟩, fun h ↦ zmod_sub_one_ne_self hL v.2 h.2⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr h
  rw [hdecomp, coboundary_symmDiff, coboundary_symmDiff, coboundary_symmDiff,
    coboundary_singleton_false, coboundary_singleton_false,
    coboundary_singleton_true, coboundary_singleton_true]
  ext ⟨px, py⟩
  rcases v with ⟨vx, vy⟩
  have hvx : vx - 1 ≠ vx := zmod_sub_one_ne_self hL vx
  have hvy : vy - 1 ≠ vy := zmod_sub_one_ne_self hL vy
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    iff_false, Prod.mk.injEq]
  by_cases h1 : px = vx ∧ py = vy
  · simp [h1, hvx.symm, hvy.symm]
  · by_cases h2 : px = vx ∧ py = vy - 1
    · simp [h2, hvy, hvx.symm]
    · by_cases h3 : px = vx - 1 ∧ py = vy
      · simp [h3, hvx, hvy.symm]
      · by_cases h4 : px = vx - 1 ∧ py = vy - 1 <;>
          simp [h1, h2, h3, h4]

/-- First non-contractible primal `Z`-loop `l₁ = {(false, x, 0) | x : ZMod L}` (SI Eq. S66). -/
def logicalZLoop1 (L : ℕ) [NeZero L] : Finset (ToricEdge L) :=
  Finset.univ.image fun x : ZMod L ↦ (false, x, 0)

/-- Definitional expansion of `logicalZLoop1`. -/
theorem logicalZLoop1_def (L : ℕ) [NeZero L] :
    logicalZLoop1 L = Finset.univ.image fun x : ZMod L ↦ (false, x, 0) := by rfl

/-- Membership characterization for `logicalZLoop1`. -/
@[simp, grind =]
theorem mem_logicalZLoop1_iff {L : ℕ} [NeZero L] (e : ToricEdge L) :
    e ∈ logicalZLoop1 L ↔ e.1 = false ∧ e.2.2 = 0 := by
  rcases e with ⟨b, x, y⟩; simp [logicalZLoop1_def, eq_comm]

/-- Second non-contractible primal `Z`-loop `l₂ = {(true, 0, y) | y : ZMod L}` (SI Eq. S66). -/
def logicalZLoop2 (L : ℕ) [NeZero L] : Finset (ToricEdge L) :=
  Finset.univ.image fun y : ZMod L ↦ (true, 0, y)

/-- Definitional expansion of `logicalZLoop2`. -/
theorem logicalZLoop2_def (L : ℕ) [NeZero L] :
    logicalZLoop2 L = Finset.univ.image fun y : ZMod L ↦ (true, 0, y) := by rfl

/-- Membership characterization for `logicalZLoop2`. -/
@[simp, grind =]
theorem mem_logicalZLoop2_iff {L : ℕ} [NeZero L] (e : ToricEdge L) :
    e ∈ logicalZLoop2 L ↔ e.1 = true ∧ e.2.1 = 0 := by
  rcases e with ⟨b, x, y⟩; simp [logicalZLoop2_def, eq_comm]

/-- First non-contractible dual `X`-loop `l₁* = {(true, x, 0) | x : ZMod L}` (SI Eq. S66). -/
def dualXLoop1 (L : ℕ) [NeZero L] : Finset (ToricEdge L) :=
  Finset.univ.image fun x : ZMod L ↦ (true, x, 0)

/-- Definitional expansion of `dualXLoop1`. -/
theorem dualXLoop1_def (L : ℕ) [NeZero L] :
    dualXLoop1 L = Finset.univ.image fun x : ZMod L ↦ (true, x, 0) := by rfl

/-- Membership characterization for `dualXLoop1`. -/
@[simp, grind =]
theorem mem_dualXLoop1_iff {L : ℕ} [NeZero L] (e : ToricEdge L) :
    e ∈ dualXLoop1 L ↔ e.1 = true ∧ e.2.2 = 0 := by
  rcases e with ⟨b, x, y⟩; simp [dualXLoop1_def, eq_comm]

/-- Second non-contractible dual `X`-loop `l₂* = {(false, 0, y) | y : ZMod L}` (SI Eq. S66). -/
def dualXLoop2 (L : ℕ) [NeZero L] : Finset (ToricEdge L) :=
  Finset.univ.image fun y : ZMod L ↦ (false, 0, y)

/-- Definitional expansion of `dualXLoop2`. -/
theorem dualXLoop2_def (L : ℕ) [NeZero L] :
    dualXLoop2 L = Finset.univ.image fun y : ZMod L ↦ (false, 0, y) := by rfl

/-- Membership characterization for `dualXLoop2`. -/
@[simp, grind =]
theorem mem_dualXLoop2_iff {L : ℕ} [NeZero L] (e : ToricEdge L) :
    e ∈ dualXLoop2 L ↔ e.1 = false ∧ e.2.1 = 0 := by
  rcases e with ⟨b, x, y⟩; simp [dualXLoop2_def, eq_comm]

/-- Cardinality of `logicalZLoop1 L` equals the code distance `L`. -/
@[simp]
theorem card_logicalZLoop1 (L : ℕ) [NeZero L] : (logicalZLoop1 L).card = L := by
  rw [logicalZLoop1_def, Finset.card_image_of_injective _ fun x₁ x₂ h ↦ by simpa using h,
    Finset.card_univ, ZMod.card]

/-- Cardinality of `logicalZLoop2 L` equals the code distance `L`. -/
@[simp]
theorem card_logicalZLoop2 (L : ℕ) [NeZero L] : (logicalZLoop2 L).card = L := by
  rw [logicalZLoop2_def, Finset.card_image_of_injective _ fun y₁ y₂ h ↦ by simpa using h,
    Finset.card_univ, ZMod.card]

/-- Cardinality of `dualXLoop1 L` equals `L`. -/
@[simp]
theorem card_dualXLoop1 (L : ℕ) [NeZero L] : (dualXLoop1 L).card = L := by
  rw [dualXLoop1_def, Finset.card_image_of_injective _ fun x₁ x₂ h ↦ by simpa using h,
    Finset.card_univ, ZMod.card]

/-- Cardinality of `dualXLoop2 L` equals `L`. -/
@[simp]
theorem card_dualXLoop2 (L : ℕ) [NeZero L] : (dualXLoop2 L).card = L := by
  rw [dualXLoop2_def, Finset.card_image_of_injective _ fun y₁ y₂ h ↦ by simpa using h,
    Finset.card_univ, ZMod.card]

/-- The two primal `Z`-loops are disjoint. -/
theorem disjoint_logicalZLoop1_logicalZLoop2 (L : ℕ) [NeZero L] :
    Disjoint (logicalZLoop1 L) (logicalZLoop2 L) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  exact Bool.false_ne_true ((mem_logicalZLoop1_iff e).mp he1 |>.1.symm.trans
    ((mem_logicalZLoop2_iff e).mp he2).1)

/-- The union of `logicalZLoop1 L` and `logicalZLoop2 L` has cardinality `2 * L`. -/
@[simp]
theorem card_logicalZLoop1_union_logicalZLoop2 (L : ℕ) [NeZero L] :
    (logicalZLoop1 L ∪ logicalZLoop2 L).card = 2 * L := by
  rw [Finset.card_union_of_disjoint (disjoint_logicalZLoop1_logicalZLoop2 L),
    card_logicalZLoop1, card_logicalZLoop2, two_mul]

/-- `dualXLoop1 L` is a dual cycle (`coboundary = ∅`) when `2 ≤ L`. -/
@[simp]
theorem coboundary_dualXLoop1 {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    coboundary (dualXLoop1 L) = ∅ := by
  ext ⟨px, py⟩
  rw [mem_coboundary_iff]; simp only [Finset.notMem_empty, iff_false]
  by_cases hpy : py = 0
  · subst hpy
    have hi : dualXLoop1 L ∩ plaquetteBoundary (px, 0) =
        {(true, px, 0), (true, px + 1, 0)} := by
      ext ⟨_ | _, x, y⟩
      · simp [mem_plaquetteBoundary_iff]
      · simp only [Finset.mem_inter, mem_dualXLoop1_iff, mem_plaquetteBoundary_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and,
          false_or, true_and]
        tauto
    rw [hi, Finset.card_pair
      fun h ↦ zmod_add_one_ne_self hL px (Prod.mk.inj (Prod.mk.inj h).2).1.symm]
    decide
  · have hi : dualXLoop1 L ∩ plaquetteBoundary (px, py) = ∅ := by
      ext ⟨_ | _, x, y⟩
      · simp [mem_plaquetteBoundary_iff]
      · simp only [Finset.mem_inter, mem_dualXLoop1_iff, mem_plaquetteBoundary_iff,
          Finset.notMem_empty, iff_false, Prod.mk.injEq, reduceCtorEq, false_and, false_or,
          true_and]
        rintro ⟨rfl, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> exact hpy h.symm
    rw [hi, Finset.card_empty]; exact Nat.not_odd_zero

/-- `dualXLoop2 L` is a dual cycle (`coboundary = ∅`) when `2 ≤ L`. -/
@[simp]
theorem coboundary_dualXLoop2 {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    coboundary (dualXLoop2 L) = ∅ := by
  ext ⟨px, py⟩
  rw [mem_coboundary_iff]; simp only [Finset.notMem_empty, iff_false]
  by_cases hpx : px = 0
  · subst hpx
    have hi : dualXLoop2 L ∩ plaquetteBoundary (0, py) =
        {(false, 0, py), (false, 0, py + 1)} := by
      ext ⟨_ | _, x, y⟩
      · simp only [Finset.mem_inter, mem_dualXLoop2_iff, mem_plaquetteBoundary_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and,
          or_false, true_and]
        tauto
      · simp [mem_plaquetteBoundary_iff]
    rw [hi, Finset.card_pair
      fun h ↦ zmod_add_one_ne_self hL py (Prod.mk.inj (Prod.mk.inj h).2).2.symm]
    decide
  · have hi : dualXLoop2 L ∩ plaquetteBoundary (px, py) = ∅ := by
      ext ⟨_ | _, x, y⟩
      · simp only [Finset.mem_inter, mem_dualXLoop2_iff, mem_plaquetteBoundary_iff,
          Finset.notMem_empty, iff_false, Prod.mk.injEq, reduceCtorEq, false_and, or_false,
          true_and]
        rintro ⟨rfl, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> exact hpx h.symm
      · simp [mem_plaquetteBoundary_iff]
    rw [hi, Finset.card_empty]; exact Nat.not_odd_zero

/-- `dualXLoop1 L` and `logicalZLoop1 L` have empty intersection. -/
@[simp]
theorem dualXLoop1_inter_logicalZLoop1 (L : ℕ) [NeZero L] :
    dualXLoop1 L ∩ logicalZLoop1 L = ∅ := by ext ⟨_ | _, x, y⟩ <;> simp

/-- `dualXLoop1 L` and `logicalZLoop2 L` intersect in the single edge `(true, 0, 0)`. -/
@[simp]
theorem dualXLoop1_inter_logicalZLoop2 (L : ℕ) [NeZero L] :
    dualXLoop1 L ∩ logicalZLoop2 L = {(true, 0, 0)} := by
  ext ⟨b, x, y⟩
  simp only [Finset.mem_inter, mem_dualXLoop1_iff, mem_logicalZLoop2_iff, Finset.mem_singleton,
    Prod.mk.injEq]
  tauto

/-- `dualXLoop2 L` and `logicalZLoop1 L` intersect in the single edge `(false, 0, 0)`. -/
@[simp]
theorem dualXLoop2_inter_logicalZLoop1 (L : ℕ) [NeZero L] :
    dualXLoop2 L ∩ logicalZLoop1 L = {(false, 0, 0)} := by
  ext ⟨b, x, y⟩
  simp only [Finset.mem_inter, mem_dualXLoop2_iff, mem_logicalZLoop1_iff, Finset.mem_singleton,
    Prod.mk.injEq]
  tauto

/-- `dualXLoop2 L` and `logicalZLoop2 L` have empty intersection. -/
@[simp]
theorem dualXLoop2_inter_logicalZLoop2 (L : ℕ) [NeZero L] :
    dualXLoop2 L ∩ logicalZLoop2 L = ∅ := by ext ⟨_ | _, x, y⟩ <;> simp

/-- Support edge set of the logical `Z` operator `Z_q` for `q = (q₁, q₂) : Bool × Bool`. -/
def logicalZSupport (L : ℕ) [NeZero L] (q : Bool × Bool) : Finset (ToricEdge L) :=
  (if q.1 then logicalZLoop1 L else ∅) ∪ (if q.2 then logicalZLoop2 L else ∅)

/-- Definitional expansion of `logicalZSupport`. -/
theorem logicalZSupport_def (L : ℕ) [NeZero L] (q : Bool × Bool) :
    logicalZSupport L q =
      (if q.1 then logicalZLoop1 L else ∅) ∪ (if q.2 then logicalZLoop2 L else ∅) := by rfl

/-- `logicalZSupport` at `(false, false)` is empty. -/
@[simp]
theorem logicalZSupport_false_false (L : ℕ) [NeZero L] :
    logicalZSupport L (false, false) = ∅ := by simp [logicalZSupport_def]

/-- `logicalZSupport` at `(true, false)` is `logicalZLoop1 L`. -/
@[simp]
theorem logicalZSupport_true_false (L : ℕ) [NeZero L] :
    logicalZSupport L (true, false) = logicalZLoop1 L := by simp [logicalZSupport_def]

/-- `logicalZSupport` at `(false, true)` is `logicalZLoop2 L`. -/
@[simp]
theorem logicalZSupport_false_true (L : ℕ) [NeZero L] :
    logicalZSupport L (false, true) = logicalZLoop2 L := by simp [logicalZSupport_def]

/-- `logicalZSupport` at `(true, true)` is `logicalZLoop1 L ∪ logicalZLoop2 L`. -/
@[simp]
theorem logicalZSupport_true_true (L : ℕ) [NeZero L] :
    logicalZSupport L (true, true) = logicalZLoop1 L ∪ logicalZLoop2 L := by
  simp [logicalZSupport_def]

/-- Homological intersection class `([c]_1, [c]_2) : Bool × Bool` of an error cochain `c`
against `logicalZLoop1 L` and `logicalZLoop2 L` (SI Eq. S80). -/
def logicalClass {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) : Bool × Bool :=
  (decide (Odd (c ∩ logicalZLoop1 L).card), decide (Odd (c ∩ logicalZLoop2 L).card))

/-- Definitional expansion of `logicalClass`. -/
theorem logicalClass_def {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) :
    logicalClass c =
      (decide (Odd (c ∩ logicalZLoop1 L).card), decide (Odd (c ∩ logicalZLoop2 L).card)) := by
  rfl

/-- `logicalClass` of the empty cochain is `(false, false)`. -/
@[simp]
theorem logicalClass_empty {L : ℕ} [NeZero L] :
    logicalClass (∅ : Finset (ToricEdge L)) = (false, false) := by simp [logicalClass_def]

/-- `logicalClass` of `symmDiff c₁ c₂` is componentwise Boolean XOR. -/
theorem logicalClass_symmDiff {L : ℕ} [NeZero L] (c₁ c₂ : Finset (ToricEdge L)) :
    logicalClass (symmDiff c₁ c₂) =
      (Bool.xor (logicalClass c₁).1 (logicalClass c₂).1,
        Bool.xor (logicalClass c₁).2 (logicalClass c₂).2) := by
  have hi : ∀ A : Finset (ToricEdge L),
      decide (Odd (symmDiff c₁ c₂ ∩ A).card) =
        Bool.xor (decide (Odd (c₁ ∩ A).card)) (decide (Odd (c₂ ∩ A).card)) := fun A ↦ by
    have hA : symmDiff c₁ c₂ ∩ A = symmDiff (c₁ ∩ A) (c₂ ∩ A) := by
      ext e; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto
    rw [hA]
    simp only [odd_card_symmDiff_iff]
    by_cases h1 : Odd (c₁ ∩ A).card <;> by_cases h2 : Odd (c₂ ∩ A).card <;>
      simp [h1, h2]
  rw [logicalClass_def, logicalClass_def, logicalClass_def, hi, hi]

/-- `logicalClass (symmDiff c₁ c₂) = (false, false)` iff `logicalClass c₁ = logicalClass c₂`. -/
theorem logicalClass_symmDiff_eq_false_iff {L : ℕ} [NeZero L]
    (c₁ c₂ : Finset (ToricEdge L)) :
    logicalClass (symmDiff c₁ c₂) = (false, false) ↔ logicalClass c₁ = logicalClass c₂ := by
  rw [logicalClass_symmDiff, Prod.ext_iff, Prod.ext_iff]
  rcases h1 : logicalClass c₁ with ⟨a1, b1⟩
  rcases h2 : logicalClass c₂ with ⟨a2, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

/-- Commutation sign `(-1)^{|c ∩ l_q|} ∈ {-1, 1}` between `pauliXString c` and `Z_q`
(SI Eqs. S76–S77). -/
def commSign {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) (q : Bool × Bool) : ℝ :=
  (-1 : ℝ) ^ (c ∩ logicalZSupport L q).card

/-- Definitional expansion of `commSign`. -/
theorem commSign_def {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) (q : Bool × Bool) :
    commSign c q = (-1 : ℝ) ^ (c ∩ logicalZSupport L q).card := by rfl

/-- `commSign` at `q = (false, false)` is `1`. -/
@[simp]
theorem commSign_false_false {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) :
    commSign c (false, false) = 1 := by simp [commSign_def]

/-- `commSign` at `c = ∅` is `1`. -/
@[simp]
theorem commSign_empty {L : ℕ} [NeZero L] (q : Bool × Bool) :
    commSign (∅ : Finset (ToricEdge L)) q = 1 := by simp [commSign_def]

/-- Explicit evaluation of `commSign c q` in terms of `logicalClass c`. -/
theorem commSign_eq_ite {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) (q : Bool × Bool) :
    commSign c q =
      (if q.1 && (logicalClass c).1 then -1 else 1) *
        (if q.2 && (logicalClass c).2 then -1 else 1) := by
  have h1 : ((-1 : ℝ) ^ (c ∩ logicalZLoop1 L).card) =
      if (logicalClass c).1 then -1 else 1 := by
    rw [logicalClass_def]
    by_cases h : Odd (c ∩ logicalZLoop1 L).card
    · simp [h, Odd.neg_one_pow h]
    · simp [h, (Nat.not_odd_iff_even.mp h).neg_one_pow]
  have h2 : ((-1 : ℝ) ^ (c ∩ logicalZLoop2 L).card) =
      if (logicalClass c).2 then -1 else 1 := by
    rw [logicalClass_def]
    by_cases h : Odd (c ∩ logicalZLoop2 L).card
    · simp [h, Odd.neg_one_pow h]
    · simp [h, (Nat.not_odd_iff_even.mp h).neg_one_pow]
  rcases q with ⟨_ | _, _ | _⟩
  · simp [commSign_def]
  · simp [commSign_def, h2]
  · simp [commSign_def, h1]
  · rw [commSign_def, logicalZSupport_true_true, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint
        ((disjoint_logicalZLoop1_logicalZLoop2 L).mono Finset.inter_subset_right
          Finset.inter_subset_right),
      pow_add, h1, h2]
    simp

/-- Multiplicativity of `commSign` in the error cochain under `symmDiff`. -/
theorem commSign_symmDiff {L : ℕ} [NeZero L] (c₁ c₂ : Finset (ToricEdge L))
    (q : Bool × Bool) :
    commSign (symmDiff c₁ c₂) q = commSign c₁ q * commSign c₂ q := by
  rw [commSign_eq_ite, commSign_eq_ite, commSign_eq_ite, logicalClass_symmDiff]
  rcases q with ⟨_ | _, _ | _⟩ <;>
    rcases logicalClass c₁ with ⟨_ | _, _ | _⟩ <;>
    rcases logicalClass c₂ with ⟨_ | _, _ | _⟩ <;> norm_num

/-- Character sum of `commSign c q` over all `4` logical labels `q : Bool × Bool`. -/
theorem sum_commSign_univ {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) :
    (∑ q : Bool × Bool, commSign c q) =
      if logicalClass c = (false, false) then 4 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, commSign_eq_ite]
  rcases h : logicalClass c with ⟨_ | _, _ | _⟩ <;> norm_num

/-- Character sum of `commSign (symmDiff c₁ c₂) q` detects homological equivalence (SI Eq. S80). -/
theorem sum_commSign_symmDiff {L : ℕ} [NeZero L] (c₁ c₂ : Finset (ToricEdge L)) :
    (∑ q : Bool × Bool, commSign (symmDiff c₁ c₂) q) =
      if logicalClass c₁ = logicalClass c₂ then 4 else 0 := by
  simp only [sum_commSign_univ, logicalClass_symmDiff_eq_false_iff]

/-- Edge boundary of a plaquette subset `S` on the `L × L` torus, consisting of edges shared by
an odd number of plaquettes in `S`. -/
def plaquetteSetEdgeBoundary {L : ℕ} [NeZero L]
    (S : Finset (ToricSite L)) : Finset (ToricEdge L) :=
  Finset.univ.filter fun e ↦ Odd (S.filter fun p ↦ e ∈ plaquetteBoundary p).card

/-- Definitional expansion of `plaquetteSetEdgeBoundary`. -/
theorem plaquetteSetEdgeBoundary_def {L : ℕ} [NeZero L] (S : Finset (ToricSite L)) :
    plaquetteSetEdgeBoundary S =
      Finset.univ.filter fun e ↦ Odd (S.filter fun p ↦ e ∈ plaquetteBoundary p).card := by
  rfl

/-- Membership characterization for `plaquetteSetEdgeBoundary`. -/
@[simp, grind =]
theorem mem_plaquetteSetEdgeBoundary_iff {L : ℕ} [NeZero L] (S : Finset (ToricSite L))
    (e : ToricEdge L) :
    e ∈ plaquetteSetEdgeBoundary S ↔ Odd (S.filter fun p ↦ e ∈ plaquetteBoundary p).card := by
  simp [plaquetteSetEdgeBoundary_def]

/-- Product of plaquette spin products over `S` equals the spin product on
`plaquetteSetEdgeBoundary S`. -/
theorem prod_isingSpinProd_plaquetteBoundary {L : ℕ} [NeZero L]
    (S : Finset (ToricSite L)) (σ : ToricConfig L) :
    (∏ p ∈ S, ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) =
      ProbabilityTheory.isingSpinProd (plaquetteSetEdgeBoundary S) σ := by
  induction S using Finset.induction_on with
  | empty =>
    have hempty : plaquetteSetEdgeBoundary (∅ : Finset (ToricSite L)) = ∅ := by
      ext e; simp
    rw [Finset.prod_empty, hempty, ProbabilityTheory.isingSpinProd_empty]
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp, ih, ProbabilityTheory.isingSpinProd_mul_isingSpinProd]
    congr 1; ext e
    simp only [Finset.mem_symmDiff, mem_plaquetteSetEdgeBoundary_iff, Finset.filter_insert]
    by_cases he : e ∈ plaquetteBoundary p
    · have hnot : p ∉ T.filter (fun q ↦ e ∈ plaquetteBoundary q) := by simp [hp]
      simp only [he, ↓reduceIte, Finset.card_insert_of_notMem hnot, Nat.odd_add_one]
      tauto
    · simp [he]

private lemma not_odd_card_inter_pair {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (h : ¬ Odd (S ∩ {a, b}).card) : a ∈ S ↔ b ∈ S := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp [ha, hb]
  · exfalso; apply h
    have hi : S ∩ {a, b} = {a} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hxS, hx⟩ ↦ hx.resolve_right fun hxb ↦ hb (hxb ▸ hxS),
        fun hxa ↦ ⟨hxa ▸ ha, Or.inl hxa⟩⟩
    rw [hi, Finset.card_singleton]; exact odd_one
  · exfalso; apply h
    have hi : S ∩ {a, b} = {b} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hxS, hx⟩ ↦ hx.resolve_left fun hxa ↦ ha (hxa ▸ hxS),
        fun hxb ↦ ⟨hxb ▸ hb, Or.inr hxb⟩⟩
    rw [hi, Finset.card_singleton]; exact odd_one
  · simp [ha, hb]

/-- `plaquetteSetEdgeBoundary S = ∅` iff `S = ∅` or `S = Finset.univ` when `2 ≤ L`. -/
theorem plaquetteSetEdgeBoundary_eq_empty_iff {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (S : Finset (ToricSite L)) :
    plaquetteSetEdgeBoundary S = ∅ ↔ S = ∅ ∨ S = Finset.univ := by
  constructor
  · intro hS
    have hfalse : ∀ x y : ZMod L, (x, y) ∈ S ↔ (x, y - 1) ∈ S := fun x y ↦ by
      have he : (false, x, y) ∉ plaquetteSetEdgeBoundary S := by simp [hS]
      rw [mem_plaquetteSetEdgeBoundary_iff] at he
      have hsub : S.filter (fun p ↦ (false, x, y) ∈ plaquetteBoundary p) =
          S ∩ {(x, y), (x, y - 1)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          mem_plaquetteBoundary_false_iff]
      rw [hsub] at he; exact not_odd_card_inter_pair he
    have htrue : ∀ x y : ZMod L, (x, y) ∈ S ↔ (x - 1, y) ∈ S := fun x y ↦ by
      have he : (true, x, y) ∉ plaquetteSetEdgeBoundary S := by simp [hS]
      rw [mem_plaquetteSetEdgeBoundary_iff] at he
      have hsub : S.filter (fun p ↦ (true, x, y) ∈ plaquetteBoundary p) =
          S ∩ {(x, y), (x - 1, y)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          mem_plaquetteBoundary_true_iff]
      rw [hsub] at he; exact not_odd_card_inter_pair he
    have hx_step : ∀ n : ℕ, ((n : ZMod L), (0 : ZMod L)) ∈ S ↔ ((0 : ZMod L), 0) ∈ S := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        have hstep := htrue ((k : ZMod L) + 1) 0
        rw [add_sub_cancel_right] at hstep; rw [Nat.cast_succ, hstep, ih]
    have hy_step : ∀ (x : ZMod L) (m : ℕ), (x, (m : ZMod L)) ∈ S ↔ (x, 0) ∈ S := by
      intro x m; induction m with
      | zero => simp
      | succ k ih =>
        have hstep := hfalse x ((k : ZMod L) + 1)
        rw [add_sub_cancel_right] at hstep; rw [Nat.cast_succ, hstep, ih]
    have hall : ∀ p : ToricSite L, p ∈ S ↔ ((0 : ZMod L), 0) ∈ S := fun ⟨x, y⟩ ↦ by
      rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y,
        hy_step (x.val : ZMod L) y.val, hx_step x.val]
    by_cases h0 : ((0 : ZMod L), (0 : ZMod L)) ∈ S
    · right; ext p; simp [hall p, h0]
    · left; ext p; simp [hall p, h0]
  · rintro (rfl | rfl)
    · ext e; simp
    · ext ⟨_ | _, x, y⟩ <;>
        simp only [mem_plaquetteSetEdgeBoundary_iff, Finset.notMem_empty, iff_false]
      · have hsub : (Finset.univ : Finset (ToricSite L)).filter
            (fun p ↦ (false, x, y) ∈ plaquetteBoundary p) = {(x, y), (x, y - 1)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, mem_plaquetteBoundary_false_iff]
        rw [hsub, Finset.card_pair fun h ↦ zmod_sub_one_ne_self hL y (Prod.mk.inj h).2.symm]
        decide
      · have hsub : (Finset.univ : Finset (ToricSite L)).filter
            (fun p ↦ (true, x, y) ∈ plaquetteBoundary p) = {(x, y), (x - 1, y)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, mem_plaquetteBoundary_true_iff]
        rw [hsub, Finset.card_pair fun h ↦ zmod_sub_one_ne_self hL x (Prod.mk.inj h).1.symm]
        decide

end Papers.arxiv_2312_16991
