module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Porupsánszki, "On edge-girth-regular
   graphs: lower bounds and new families", arXiv:2305.17014, https://arxiv.org/abs/2305.17014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17014.EvenLowerBounds
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import Mathlib.Algebra.IsPrimePow

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Biaffine Planes and Extremal Girth-Six Edge-Girth-Regular Graphs

This module formalizes biaffine planes of Type 1 ($P \in \ell$) and Type 2 ($P \notin \ell$)
obtained from a finite projective plane of order $q \ge 3$, establishes their vertex orders,
$q$-regularity, girth $6$, and exact $6$-cycle incidence counts, and proves their bipartite
extremality via the DFJR bound (as well as unconditional extremality when $q$ is odd in Type 1 or
$4 \nmid q$ in Type 2) in Lean under standard Lean axioms.

## Main declarations

- **Biaffine planes and Levi graphs**:
  `Papers.arxiv_2305_17014.BiaffinePoint`, `Papers.arxiv_2305_17014.BiaffineLine`,
  `Papers.arxiv_2305_17014.IsBiaffineType1`, `Papers.arxiv_2305_17014.IsBiaffineType2`,
  `Papers.arxiv_2305_17014.biaffineGraph`, `Papers.arxiv_2305_17014.biaffineDualIso`.
- **Type 1 biaffine plane ($\mathrm{egr}(2 q^2, q, 6, (q - 1)^2 (q - 2))$)**:
  `Papers.arxiv_2305_17014.isBipartiteEGR_biaffineGraph_type1`,
  `Papers.arxiv_2305_17014.isExtremalBipartiteEGR_biaffineGraph_type1`,
  `Papers.arxiv_2305_17014.extremalBipartiteOrder_biaffine_type1`,
  `Papers.arxiv_2305_17014.isExtremalEGR_biaffineGraph_type1_of_odd`,
  `Papers.arxiv_2305_17014.exists_extremalBipartiteEGR_biaffine_type1`,
  `Papers.arxiv_2305_17014.exists_extremalEGR_biaffine_type1_of_odd`.
- **Type 2 biaffine plane ($\mathrm{egr}(2 q^2 - 2, q, 6, (q - 1)(q^2 - 3 q + 3))$)**:
  `Papers.arxiv_2305_17014.isBipartiteEGR_biaffineGraph_type2`,
  `Papers.arxiv_2305_17014.isExtremalBipartiteEGR_biaffineGraph_type2`,
  `Papers.arxiv_2305_17014.extremalBipartiteOrder_biaffine_type2`,
  `Papers.arxiv_2305_17014.isExtremalEGR_biaffineGraph_type2_of_not_four_dvd`,
  `Papers.arxiv_2305_17014.exists_extremalBipartiteEGR_biaffine_type2`,
  `Papers.arxiv_2305_17014.exists_extremalEGR_biaffine_type2_of_not_four_dvd`.

## Source correspondence

Corresponds to `main.tex` (`\label{two}`, lines 70–88):
- Definition 2.1 (lines 72–74): `BiaffinePoint`, `BiaffineLine`, `IsBiaffineType1`,
  `IsBiaffineType2`, `biaffineGraph`.
- Theorem 2.2 (Araujo-Pardo and Leemans, lines 75–78): `isBipartiteEGR_biaffineGraph_type1`,
  `isExtremalBipartiteEGR_biaffineGraph_type1`, `extremalBipartiteOrder_biaffine_type1`,
  `isExtremalEGR_biaffineGraph_type1_of_odd`, `exists_extremalBipartiteEGR_biaffine_type1`.
- Theorem 2.3 (lines 79–88): `isBipartiteEGR_biaffineGraph_type2`,
  `isExtremalBipartiteEGR_biaffineGraph_type2`, `extremalBipartiteOrder_biaffine_type2`,
  `isExtremalEGR_biaffineGraph_type2_of_not_four_dvd`,
  `exists_extremalBipartiteEGR_biaffine_type2`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset
open SimpleGraph Configuration

namespace Papers.arxiv_2305_17014

/-! ### 1. Biaffine Planes and Their Incidence Graphs -/

section BiaffineDefinitions

/-- Point carrier of the biaffine plane obtained from `(P, L)` by deleting point `p₀`, line `ℓ₀`,
all lines through `p₀`, and all points on `ℓ₀`. -/
def BiaffinePoint (P L : Type*) [Membership P L] (p₀ : P) (ℓ₀ : L) : Type _ :=
  {p : P // p ≠ p₀ ∧ p ∉ ℓ₀}

/-- Line carrier of the biaffine plane obtained from `(P, L)` by deleting point `p₀`, line `ℓ₀`,
all lines through `p₀`, and all points on `ℓ₀`. -/
def BiaffineLine (P L : Type*) [Membership P L] (p₀ : P) (ℓ₀ : L) : Type _ :=
  {m : L // m ≠ ℓ₀ ∧ p₀ ∉ m}

lemma biaffinePoint_def (P L : Type*) [Membership P L] (p₀ : P) (ℓ₀ : L) :
    BiaffinePoint P L p₀ ℓ₀ = {p : P // p ≠ p₀ ∧ p ∉ ℓ₀} := rfl

lemma biaffineLine_def (P L : Type*) [Membership P L] (p₀ : P) (ℓ₀ : L) :
    BiaffineLine P L p₀ ℓ₀ = {m : L // m ≠ ℓ₀ ∧ p₀ ∉ m} := rfl

@[ext] lemma BiaffinePoint.ext {P L : Type*} [Membership P L] {p₀ : P} {ℓ₀ : L}
    {x y : BiaffinePoint P L p₀ ℓ₀} (h : x.1 = y.1) : x = y := Subtype.ext h

@[ext] lemma BiaffineLine.ext {P L : Type*} [Membership P L] {p₀ : P} {ℓ₀ : L}
    {x y : BiaffineLine P L p₀ ℓ₀} (h : x.1 = y.1) : x = y := Subtype.ext h

instance instDecidableEqBiaffinePoint {P L : Type*} [Membership P L] {p₀ : P} {ℓ₀ : L}
    [DecidableEq P] : DecidableEq (BiaffinePoint P L p₀ ℓ₀) := Subtype.instDecidableEq

instance instDecidableEqBiaffineLine {P L : Type*} [Membership P L] {p₀ : P} {ℓ₀ : L}
    [DecidableEq L] : DecidableEq (BiaffineLine P L p₀ ℓ₀) := Subtype.instDecidableEq

instance instFiniteBiaffinePoint {P L : Type*} [Membership P L] (p₀ : P) (ℓ₀ : L)
    [Finite P] : Finite (BiaffinePoint P L p₀ ℓ₀) := Subtype.finite

instance instFiniteBiaffineLine {P L : Type*} [Membership P L] (p₀ : P) (ℓ₀ : L)
    [Finite L] : Finite (BiaffineLine P L p₀ ℓ₀) := Subtype.finite

instance instFintypeBiaffinePoint {P L : Type*} [Membership P L] (p₀ : P) (ℓ₀ : L)
    [Fintype P] [DecidableEq P] [∀ p : P, Decidable (p ∈ ℓ₀)] :
    Fintype (BiaffinePoint P L p₀ ℓ₀) := Subtype.fintype (fun p : P ↦ p ≠ p₀ ∧ p ∉ ℓ₀)

instance instFintypeBiaffineLine {P L : Type*} [Membership P L] (p₀ : P) (ℓ₀ : L)
    [Fintype L] [DecidableEq L] [∀ l : L, Decidable (p₀ ∈ l)] :
    Fintype (BiaffineLine P L p₀ ℓ₀) := Subtype.fintype (fun m : L ↦ m ≠ ℓ₀ ∧ p₀ ∉ m)

/-- Induced point-line incidence on a biaffine plane
`(BiaffinePoint P L p₀ ℓ₀, BiaffineLine P L p₀ ℓ₀)`. -/
instance instMembershipBiaffine (P L : Type*) [Membership P L] (p₀ : P) (ℓ₀ : L) :
    Membership (BiaffinePoint P L p₀ ℓ₀) (BiaffineLine P L p₀ ℓ₀) := ⟨fun m p ↦ p.1 ∈ m.1⟩

@[simp, grind =] lemma biaffine_mem_iff {P L : Type*} [Membership P L] {p₀ : P} {ℓ₀ : L}
    (p : BiaffinePoint P L p₀ ℓ₀) (m : BiaffineLine P L p₀ ℓ₀) : p ∈ m ↔ p.1 ∈ m.1 := Iff.rfl

instance instDecidableMemBiaffine {P L : Type*} [Membership P L] {p₀ : P} {ℓ₀ : L}
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (p : BiaffinePoint P L p₀ ℓ₀) (m : BiaffineLine P L p₀ ℓ₀) : Decidable (p ∈ m) :=
  inferInstanceAs (Decidable (p.1 ∈ m.1))

/-- Predicate asserting that the deleted pair `(p₀, ℓ₀)` gives a Type 1 biaffine plane
(`p₀ ∈ ℓ₀`). -/
def IsBiaffineType1 {P L : Type*} [Membership P L] (p₀ : P) (ℓ₀ : L) : Prop := p₀ ∈ ℓ₀

lemma isBiaffineType1_def {P L : Type*} [Membership P L] (p₀ : P) (ℓ₀ : L) :
    IsBiaffineType1 p₀ ℓ₀ = (p₀ ∈ ℓ₀) := rfl

@[simp, grind =] lemma isBiaffineType1_iff {P L : Type*} [Membership P L] (p₀ : P) (ℓ₀ : L) :
    IsBiaffineType1 p₀ ℓ₀ ↔ p₀ ∈ ℓ₀ := Iff.rfl

/-- Predicate asserting that the deleted pair `(p₀, ℓ₀)` gives a Type 2 biaffine plane
(`p₀ ∉ ℓ₀`). -/
def IsBiaffineType2 {P L : Type*} [Membership P L] (p₀ : P) (ℓ₀ : L) : Prop := p₀ ∉ ℓ₀

lemma isBiaffineType2_def {P L : Type*} [Membership P L] (p₀ : P) (ℓ₀ : L) :
    IsBiaffineType2 p₀ ℓ₀ = (p₀ ∉ ℓ₀) := rfl

@[simp, grind =] lemma isBiaffineType2_iff {P L : Type*} [Membership P L] (p₀ : P) (ℓ₀ : L) :
    IsBiaffineType2 p₀ ℓ₀ ↔ p₀ ∉ ℓ₀ := Iff.rfl

/-- Levi incidence graph $\mathcal{B}_q$ of the biaffine plane obtained from `(P, L)` at
`(p₀, ℓ₀)`. -/
abbrev biaffineGraph (P L : Type*) [Membership P L] (p₀ : P) (ℓ₀ : L) :
    SimpleGraph (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀) :=
  Configuration.leviGraph (BiaffinePoint P L p₀ ℓ₀) (BiaffineLine P L p₀ ℓ₀)

/-- Every biaffine plane constructed from a partial linear configuration is partial linear. -/
instance instPartialLinearBiaffine {P L : Type*} [Membership P L] [Configuration.PartialLinear P L]
    (p₀ : P) (ℓ₀ : L) :
    Configuration.PartialLinear (BiaffinePoint P L p₀ ℓ₀) (BiaffineLine P L p₀ ℓ₀) where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ :=
    have h₁₁' : p₁.1 ∈ l₁.1 := h₁₁
    have h₂₁' : p₂.1 ∈ l₁.1 := h₂₁
    have h₁₂' : p₁.1 ∈ l₂.1 := h₁₂
    have h₂₂' : p₂.1 ∈ l₂.1 := h₂₂
    (Configuration.PartialLinear.eq_or_eq h₁₁' h₂₁' h₁₂' h₂₂').imp
      BiaffinePoint.ext BiaffineLine.ext

/-- The Levi incidence graph of any biaffine plane is bipartite. -/
theorem isBipartite_biaffineGraph (P L : Type*) [Membership P L] (p₀ : P) (ℓ₀ : L) :
    (biaffineGraph P L p₀ ℓ₀).IsBipartite :=
  Configuration.isBipartite_leviGraph _ _

/-- The extended girth of `biaffineGraph P L p₀ ℓ₀` is at least `6` whenever `(P, L)` is partial
linear. -/
theorem six_le_egirth_biaffineGraph {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] (p₀ : P) (ℓ₀ : L) :
    6 ≤ (biaffineGraph P L p₀ ℓ₀).egirth :=
  Configuration.six_le_egirth_leviGraph_iff_partialLinear.mpr inferInstance

/-- Canonical incidence isomorphism identifying the dual of a biaffine plane `(P, L)` at `(p₀, ℓ₀)`
with the biaffine plane of `(Dual L, Dual P)` at `(Dual.toDual ℓ₀, Dual.toDual p₀)`. -/
def biaffineDualIso (P L : Type*) [Membership P L] (p₀ : P) (ℓ₀ : L) :
    Configuration.Iso
      (Configuration.Dual (BiaffineLine P L p₀ ℓ₀))
      (Configuration.Dual (BiaffinePoint P L p₀ ℓ₀))
      (BiaffinePoint (Configuration.Dual L) (Configuration.Dual P)
        (Configuration.Dual.toDual ℓ₀) (Configuration.Dual.toDual p₀))
      (BiaffineLine (Configuration.Dual L) (Configuration.Dual P)
        (Configuration.Dual.toDual ℓ₀) (Configuration.Dual.toDual p₀)) where
  pointEquiv :=
    { toFun := fun m ↦ ⟨Configuration.Dual.toDual (Configuration.Dual.ofDual m).1,
        ⟨fun h ↦ (Configuration.Dual.ofDual m).2.1 (Configuration.Dual.toDual.injective h),
          fun h ↦ (Configuration.Dual.ofDual m).2.2 h⟩⟩
      invFun := fun m ↦ Configuration.Dual.toDual
        ⟨Configuration.Dual.ofDual m.1,
          ⟨fun h ↦ m.2.1 (congrArg Configuration.Dual.toDual h), fun h ↦ m.2.2 h⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  lineEquiv :=
    { toFun := fun p ↦ ⟨Configuration.Dual.toDual (Configuration.Dual.ofDual p).1,
        ⟨fun h ↦ (Configuration.Dual.ofDual p).2.1 (Configuration.Dual.toDual.injective h),
          fun h ↦ (Configuration.Dual.ofDual p).2.2 h⟩⟩
      invFun := fun p ↦ Configuration.Dual.toDual
        ⟨Configuration.Dual.ofDual p.1,
          ⟨fun h ↦ p.2.1 (congrArg Configuration.Dual.toDual h), fun h ↦ p.2.2 h⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  mem_iff' := Iff.rfl

end BiaffineDefinitions

/-! ### 2. Vertex Cardinalities and $q$-Regularity -/

private lemma fintype_card_ne {α : Type*} [Fintype α] (a : α) [inst : Fintype {x : α // x ≠ a}] :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  classical
  rw [Subsingleton.elim inst (Subtype.fintype (fun x ↦ x ≠ a)), Fintype.card_subtype]
  have h : Finset.univ.filter (fun x : α ↦ x ≠ a) = Finset.univ.erase a := by
    ext x; simp [and_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

section BiaffineCountingAndRegularity

variable {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.ProjectivePlane P L]

/-- In a Type 1 biaffine plane (`p₀ ∈ ℓ₀`) of order `q`, there are `q ^ 2` points. -/
theorem biaffinePoint_natCard_type1 {p₀ : P} {ℓ₀ : L} (hinc : p₀ ∈ ℓ₀) :
    Nat.card (BiaffinePoint P L p₀ ℓ₀) = Configuration.ProjectivePlane.order P L ^ 2 := by
  classical
  cases nonempty_fintype P; cases nonempty_fintype L
  let q := Configuration.ProjectivePlane.order P L
  have e : BiaffinePoint P L p₀ ℓ₀ ≃ {p : P // p ∉ ℓ₀} :=
    { toFun := fun p ↦ ⟨p.1, p.2.2⟩
      invFun := fun p ↦ ⟨p.1, fun h ↦ p.2 (h ▸ hinc), p.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have hcomp := Fintype.card_subtype_compl (fun p : P ↦ p ∈ ℓ₀)
  have hmem : Fintype.card {p : P // p ∈ ℓ₀} = q + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact Configuration.ProjectivePlane.pointCount_eq P ℓ₀
  have hpts : Fintype.card P = q ^ 2 + q + 1 := Configuration.ProjectivePlane.card_points P L
  change Fintype.card {p : P // p ∉ ℓ₀} = q ^ 2; omega

/-- In a Type 1 biaffine plane (`p₀ ∈ ℓ₀`) of order `q`, there are `q ^ 2` lines. -/
theorem biaffineLine_natCard_type1 {p₀ : P} {ℓ₀ : L} (hinc : p₀ ∈ ℓ₀) :
    Nat.card (BiaffineLine P L p₀ ℓ₀) = Configuration.ProjectivePlane.order P L ^ 2 := by
  have heq : Nat.card (BiaffineLine P L p₀ ℓ₀) =
      Nat.card (BiaffinePoint (Configuration.Dual L) (Configuration.Dual P)
        (Configuration.Dual.toDual ℓ₀) (Configuration.Dual.toDual p₀)) := by
    rw [Nat.card_congr (Configuration.Dual.toDual (α := BiaffineLine P L p₀ ℓ₀)),
      Nat.card_congr (biaffineDualIso P L p₀ ℓ₀).pointEquiv]
  rw [heq, biaffinePoint_natCard_type1 (P := Configuration.Dual L) (L := Configuration.Dual P)
    (p₀ := Configuration.Dual.toDual ℓ₀) (ℓ₀ := Configuration.Dual.toDual p₀) hinc,
    Configuration.ProjectivePlane.Dual.order P L]

/-- The Levi incidence graph of a Type 1 biaffine plane of order `q` has `2 * q ^ 2` vertices. -/
theorem biaffineGraph_card_type1 {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀)] (hinc : p₀ ∈ ℓ₀) :
    Fintype.card (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀) =
      2 * Configuration.ProjectivePlane.order P L ^ 2 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_sum, biaffinePoint_natCard_type1 hinc,
    biaffineLine_natCard_type1 hinc, two_mul]

/-- In a Type 2 biaffine plane (`p₀ ∉ ℓ₀`) of order `q`, there are `q ^ 2 - 1` points. -/
theorem biaffinePoint_natCard_type2 {p₀ : P} {ℓ₀ : L} (hninc : p₀ ∉ ℓ₀) :
    Nat.card (BiaffinePoint P L p₀ ℓ₀) = Configuration.ProjectivePlane.order P L ^ 2 - 1 := by
  classical
  cases nonempty_fintype P; cases nonempty_fintype L
  let q := Configuration.ProjectivePlane.order P L
  let p₀' : {p : P // p ∉ ℓ₀} := ⟨p₀, hninc⟩
  have e : BiaffinePoint P L p₀ ℓ₀ ≃ {x : {p : P // p ∉ ℓ₀} // x ≠ p₀'} :=
    { toFun := fun p ↦ ⟨⟨p.1, p.2.2⟩, fun h ↦ p.2.1 (congrArg Subtype.val h)⟩
      invFun := fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h), x.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, fintype_card_ne p₀']
  have hcomp := Fintype.card_subtype_compl (fun p : P ↦ p ∈ ℓ₀)
  have hmem : Fintype.card {p : P // p ∈ ℓ₀} = q + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact Configuration.ProjectivePlane.pointCount_eq P ℓ₀
  have hpts : Fintype.card P = q ^ 2 + q + 1 := Configuration.ProjectivePlane.card_points P L
  change Fintype.card {p : P // p ∉ ℓ₀} - 1 = q ^ 2 - 1; omega

/-- In a Type 2 biaffine plane (`p₀ ∉ ℓ₀`) of order `q`, there are `q ^ 2 - 1` lines. -/
theorem biaffineLine_natCard_type2 {p₀ : P} {ℓ₀ : L} (hninc : p₀ ∉ ℓ₀) :
    Nat.card (BiaffineLine P L p₀ ℓ₀) = Configuration.ProjectivePlane.order P L ^ 2 - 1 := by
  have heq : Nat.card (BiaffineLine P L p₀ ℓ₀) =
      Nat.card (BiaffinePoint (Configuration.Dual L) (Configuration.Dual P)
        (Configuration.Dual.toDual ℓ₀) (Configuration.Dual.toDual p₀)) := by
    rw [Nat.card_congr (Configuration.Dual.toDual (α := BiaffineLine P L p₀ ℓ₀)),
      Nat.card_congr (biaffineDualIso P L p₀ ℓ₀).pointEquiv]
  rw [heq, biaffinePoint_natCard_type2 (P := Configuration.Dual L) (L := Configuration.Dual P)
    (p₀ := Configuration.Dual.toDual ℓ₀) (ℓ₀ := Configuration.Dual.toDual p₀) hninc,
    Configuration.ProjectivePlane.Dual.order P L]

/-- The Levi incidence graph of a Type 2 biaffine plane of order `q` has `2 * q ^ 2 - 2`
vertices. -/
theorem biaffineGraph_card_type2 {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀)] (hninc : p₀ ∉ ℓ₀) :
    Fintype.card (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀) =
      2 * Configuration.ProjectivePlane.order P L ^ 2 - 2 := by
  have hq : 1 < Configuration.ProjectivePlane.order P L :=
    Configuration.ProjectivePlane.one_lt_order P L
  have hsq : 1 ≤ Configuration.ProjectivePlane.order P L ^ 2 := by nlinarith
  rw [← Nat.card_eq_fintype_card, Nat.card_sum, biaffinePoint_natCard_type2 hninc,
    biaffineLine_natCard_type2 hninc]
  omega

/-- In any biaffine plane (Type 1 or Type 2) of order `q`, every biaffine point lies on `q`
biaffine lines. -/
theorem biaffine_lineCount_eq (p₀ : P) (ℓ₀ : L) (p : BiaffinePoint P L p₀ ℓ₀) :
    Configuration.lineCount (BiaffineLine P L p₀ ℓ₀) p =
      Configuration.ProjectivePlane.order P L := by
  classical
  let m₀ : {m : L // p.1 ∈ m} :=
    ⟨Configuration.HasLines.mkLine p.2.1, (Configuration.HasLines.mkLine_ax p.2.1).1⟩
  have hp₀_m₀ : p₀ ∈ m₀.1 := (Configuration.HasLines.mkLine_ax p.2.1).2
  let e : {m : BiaffineLine P L p₀ ℓ₀ // p ∈ m} ≃ {m : {m : L // p.1 ∈ m} // m ≠ m₀} :=
    { toFun := fun m ↦ ⟨⟨m.1.1, m.2⟩, fun h ↦ m.1.2.2 (by
        have hm : m.1.1 = m₀.1 := congrArg Subtype.val h; rwa [hm])⟩
      invFun := fun m ↦ ⟨⟨m.1.1, fun h ↦ p.2.2 (by have hm := m.1.2; rwa [h] at hm), fun hp₀ ↦
        m.2 (Subtype.ext (Configuration.PartialLinear.eq_of_ne_point p.2.1
          m.1.2 hp₀ (Configuration.HasLines.mkLine_ax p.2.1).1 hp₀_m₀))⟩, m.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  cases nonempty_fintype {m : L // p.1 ∈ m}
  rw [Configuration.lineCount, Nat.card_congr e, Nat.card_eq_fintype_card, fintype_card_ne m₀,
    ← Nat.card_eq_fintype_card, ← Configuration.lineCount,
    Configuration.ProjectivePlane.lineCount_eq L p.1]
  omega

/-- In any biaffine plane (Type 1 or Type 2) of order `q`, every biaffine line contains `q`
biaffine points. -/
theorem biaffine_pointCount_eq (p₀ : P) (ℓ₀ : L) (m : BiaffineLine P L p₀ ℓ₀) :
    Configuration.pointCount (BiaffinePoint P L p₀ ℓ₀) m =
      Configuration.ProjectivePlane.order P L := by
  have h1 := (biaffineDualIso P L p₀ ℓ₀).lineCount_eq (Configuration.Dual.toDual m)
  have h2 := biaffine_lineCount_eq (Configuration.Dual.toDual ℓ₀) (Configuration.Dual.toDual p₀)
    ((biaffineDualIso P L p₀ ℓ₀).pointEquiv (Configuration.Dual.toDual m))
  rw [Configuration.ProjectivePlane.Dual.order P L] at h2
  have hdual : Configuration.pointCount (BiaffinePoint P L p₀ ℓ₀) m =
      Configuration.lineCount (Configuration.Dual (BiaffinePoint P L p₀ ℓ₀))
        (Configuration.Dual.toDual m) :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨Configuration.Dual.toDual x.1, x.2⟩
        invFun := fun x ↦ ⟨Configuration.Dual.ofDual x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact hdual.trans (h1.symm.trans h2)

/-- The Levi incidence graph of any biaffine plane (Type 1 or Type 2) of order `q` is
`q`-regular. -/
theorem biaffineGraph_isRegularOfDegree (p₀ : P) (ℓ₀ : L)
    [(biaffineGraph P L p₀ ℓ₀).LocallyFinite] :
    (biaffineGraph P L p₀ ℓ₀).IsRegularOfDegree (Configuration.ProjectivePlane.order P L) := by
  rw [Configuration.isRegularOfDegree_leviGraph_iff, Configuration.isSymmetricConfig_iff]
  refine ⟨⟨fun p ↦ ?_, biaffine_lineCount_eq p₀ ℓ₀⟩,
    fun m ↦ ?_, biaffine_pointCount_eq p₀ ℓ₀⟩
  · have : Finite ((biaffineGraph P L p₀ ℓ₀).neighborSet (Sum.inl p)) :=
      @Fintype.finite _ inferInstance
    exact Finite.of_equiv _ (Configuration.leviGraphNeighborInlEquiv p)
  · have : Finite ((biaffineGraph P L p₀ ℓ₀).neighborSet (Sum.inr m)) :=
      @Fintype.finite _ inferInstance
    exact Finite.of_equiv _ (Configuration.leviGraphNeighborInrEquiv m)

end BiaffineCountingAndRegularity

/-! ### 3. Unoriented 6-Cycle Bijection and Type 1 Biaffine Planes (Theorem 2.2) -/

section CycleBijectionHelpers

private lemma isCycle_eq_of_ofWalk_eq_of_snd_eq {V : Type*}
    {G : SimpleGraph V} {u : V} {c₁ c₂ : G.Walk u u} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hsnd : c₁.snd = c₂.snd) (hof : SimpleCycle.ofWalk c₁ hc₁ = SimpleCycle.ofWalk c₂ hc₂) :
    c₁ = c₂ := by
  classical
  obtain ⟨hw, hc₂_eq⟩ := (SimpleCycle.ofWalk_eq_ofWalk_iff c₁ hc₁ c₂ hc₂).mp hof
  have hrot : c₁.rotate u hw = c₁ := by
    cases c₁ with
    | nil => simp [Walk.rotate]
    | cons h q => simp [Walk.rotate]
  rw [hrot] at hc₂_eq
  rcases hc₂_eq with rfl | rfl
  · rfl
  · exfalso
    have hpen : c₁.reverse.snd = c₁.penultimate := by
      cases c₁ with
      | nil => exact (hc₁.ne_nil rfl).elim
      | cons _ _ => exact Walk.snd_reverse _
    exact hc₁.snd_ne_penultimate (hsnd.trans hpen)

private lemma walk_length_six_eq {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hw : w.length = 6) :
    ∃ v₁ v₂ v₃ v₄ v₅,
      ∃ (h₁ : G.Adj u v₁) (h₂ : G.Adj v₁ v₂) (h₃ : G.Adj v₂ v₃)
        (h₄ : G.Adj v₃ v₄) (h₅ : G.Adj v₄ v₅) (h₆ : G.Adj v₅ u),
      w = Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃
        (Walk.cons h₄ (Walk.cons h₅ (Walk.cons h₆ .nil))))) := by
  cases w with
  | nil => simp at hw
  | @cons _ v₁ _ h₁ r₁ =>
    cases r₁ with
    | nil => simp at hw
    | @cons _ v₂ _ h₂ r₂ =>
      cases r₂ with
      | nil => simp at hw
      | @cons _ v₃ _ h₃ r₃ =>
        cases r₃ with
        | nil => simp at hw
        | @cons _ v₄ _ h₄ r₄ =>
          cases r₄ with
          | nil => simp at hw
          | @cons _ v₅ _ h₅ r₅ =>
            cases r₅ with
            | nil => simp at hw
            | @cons _ v₆ _ h₆ r₆ =>
              cases r₆ with
              | nil => exact ⟨v₁, v₂, v₃, v₄, v₅, h₁, h₂, h₃, h₄, h₅, h₆, rfl⟩
              | cons _ _ => simp at hw

private lemma edgeCycleCount_biaffine_eq_triple_card {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffinePoint P L p₀ ℓ₀)] [Fintype (BiaffineLine P L p₀ ℓ₀)]
    [DecidableEq (BiaffinePoint P L p₀ ℓ₀)] [DecidableEq (BiaffineLine P L p₀ ℓ₀)]
    [∀ (p : BiaffinePoint P L p₀ ℓ₀) (l : BiaffineLine P L p₀ ℓ₀), Decidable (p ∈ l)]
    (p₁ : BiaffinePoint P L p₀ ℓ₀) (l₁ : BiaffineLine P L p₀ ℓ₀) (hp₁l₁ : p₁ ∈ l₁) :
    edgeCycleCount (biaffineGraph P L p₀ ℓ₀) 6 s(Sum.inl p₁, Sum.inr l₁) =
      ((Finset.univ : Finset (BiaffinePoint P L p₀ ℓ₀ ×
        BiaffineLine P L p₀ ℓ₀ × BiaffineLine P L p₀ ℓ₀)).filter fun t ↦
        t.1 ∈ l₁ ∧ t.1 ≠ p₁ ∧ t.1 ∈ t.2.1 ∧ t.2.1 ≠ l₁ ∧
          p₁ ∈ t.2.2 ∧ t.2.2 ≠ l₁ ∧
          ∃ p₃ : BiaffinePoint P L p₀ ℓ₀, p₃ ∈ t.2.1 ∧ p₃ ∈ t.2.2).card := by
  classical
  let G := biaffineGraph P L p₀ ℓ₀
  let P' := BiaffinePoint P L p₀ ℓ₀
  let L' := BiaffineLine P L p₀ ℓ₀
  let S : Finset (P' × L' × L') :=
    Finset.univ.filter fun t ↦
      t.1 ∈ l₁ ∧ t.1 ≠ p₁ ∧ t.1 ∈ t.2.1 ∧ t.2.1 ≠ l₁ ∧
      p₁ ∈ t.2.2 ∧ t.2.2 ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ t.2.1 ∧ p₃ ∈ t.2.2
  rw [edgeCycleCount_eq_card_filter]
  have hp₃_uniq : ∀ {p₂ : P'} {l₂ l₃ : L'},
      p₂ ∈ l₁ → p₂ ≠ p₁ → p₂ ∈ l₂ → l₂ ≠ l₁ → p₁ ∈ l₃ → l₃ ≠ l₁ →
      ∀ {p₃ : P'}, p₃ ∈ l₂ → p₃ ∈ l₃ → p₃ ≠ p₁ ∧ p₃ ≠ p₂ ∧ l₂ ≠ l₃ := by
    intro p₂ l₂ l₃ hp₂₁ hp₂_ne hp₂₂ hl₂₁ hp₁₃ hl₃₁ p₃ hp₃₂ hp₃₃
    have h₃₁ : p₃ ≠ p₁ := fun h ↦ hl₂₁ (Configuration.PartialLinear.eq_of_ne_point hp₂_ne
      hp₂₂ (by rwa [h] at hp₃₂) hp₂₁ hp₁l₁)
    have h₃₂ : p₃ ≠ p₂ := fun h ↦ hl₃₁ (Configuration.PartialLinear.eq_of_ne_point hp₂_ne
      (by rwa [h] at hp₃₃) hp₁₃ hp₂₁ hp₁l₁)
    have hl₂₃ : l₂ ≠ l₃ := fun h ↦ hl₂₁ (Configuration.PartialLinear.eq_of_ne_point hp₂_ne
      hp₂₂ (by rwa [h]) hp₂₁ hp₁l₁)
    exact ⟨h₃₁, h₃₂, hl₂₃⟩
  let mkWalk : ∀ t ∈ S, G.Walk (Sum.inl p₁) (Sum.inl p₁) := fun t ht ↦
    let hmem := (Finset.mem_filter.mp ht).2
    let p₃ := Classical.choose hmem.2.2.2.2.2.2
    let hp₃ := Classical.choose_spec hmem.2.2.2.2.2.2
    Walk.cons (Configuration.leviGraph_adj_inl_inr.mpr hp₁l₁)
      (Walk.cons (Configuration.leviGraph_adj_inr_inl.mpr hmem.1)
        (Walk.cons (Configuration.leviGraph_adj_inl_inr.mpr hmem.2.2.1)
          (Walk.cons (Configuration.leviGraph_adj_inr_inl.mpr hp₃.1)
            (Walk.cons (Configuration.leviGraph_adj_inl_inr.mpr hp₃.2)
              (Walk.cons (Configuration.leviGraph_adj_inr_inl.mpr hmem.2.2.2.2.1) .nil)))))
  have hmk_cyc : ∀ t (ht : t ∈ S), (mkWalk t ht).IsCycle := fun t ht ↦ by
    have hmem := (Finset.mem_filter.mp ht).2
    have hp₃ := Classical.choose_spec hmem.2.2.2.2.2.2
    obtain ⟨h₃₁, h₃₂, hl₂₃⟩ := hp₃_uniq hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2.1
      hmem.2.2.2.2.1 hmem.2.2.2.2.2.1 hp₃.1 hp₃.2
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [mkWalk]⟩
    simp [mkWalk, Walk.isPath_def, hmem.2.1, h₃₁, h₃₂.symm, hmem.2.2.2.1.symm,
      hmem.2.2.2.2.2.1.symm, hl₂₃]
  let fwd : ∀ t ∈ S, SimpleCycle G := fun t ht ↦ SimpleCycle.ofWalk (mkWalk t ht) (hmk_cyc t ht)
  have hS_eq : ((Finset.univ : Finset (P' × L' × L')).filter fun t ↦
      t.1 ∈ l₁ ∧ t.1 ≠ p₁ ∧ t.1 ∈ t.2.1 ∧ t.2.1 ≠ l₁ ∧
        p₁ ∈ t.2.2 ∧ t.2.2 ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ t.2.1 ∧ p₃ ∈ t.2.2) = S := by
    ext t; simp [S, P', L']
  rw [hS_eq]; symm
  refine Finset.card_bij fwd ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, mem_cyclesOfLength, SimpleCycle.length_ofWalk,
      SimpleCycle.mem_edges_ofWalk_iff]
    exact ⟨by simp [mkWalk], by simp [mkWalk]⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have hwalk := isCycle_eq_of_ofWalk_eq_of_snd_eq (hmk_cyc t₁ ht₁) (hmk_cyc t₂ ht₂) rfl heq
    have h1 := congrArg (fun w : G.Walk (Sum.inl p₁) (Sum.inl p₁) ↦ w.getVert 2) hwalk
    have h2 := congrArg (fun w : G.Walk (Sum.inl p₁) (Sum.inl p₁) ↦ w.getVert 3) hwalk
    have h3 := congrArg (fun w : G.Walk (Sum.inl p₁) (Sum.inl p₁) ↦ w.getVert 5) hwalk
    simp only [mkWalk] at h1 h2 h3
    exact Prod.ext (Sum.inl.inj h1) (Prod.ext (Sum.inr.inj h2) (Sum.inr.inj h3))
  · intro γ hγ
    simp only [Finset.mem_filter, mem_cyclesOfLength] at hγ
    obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk] at hγ
    have hp₁_mem : Sum.inl p₁ ∈ c₀.support := c₀.mem_support_of_mem_edges
      ((SimpleCycle.mem_edges_ofWalk_iff c₀ hc₀ s(Sum.inl p₁, Sum.inr l₁)).mp hγ.2)
      (Sym2.mem_mk_left _ _)
    let c₁ := c₀.rotate (Sum.inl p₁) hp₁_mem
    have hc₁ : c₁.IsCycle := hc₀.rotate hp₁_mem
    have hc₁l : c₁.length = 6 := (c₀.length_rotate (Sum.inl p₁) hp₁_mem).trans hγ.1
    have he_c₁ : s(Sum.inl p₁, Sum.inr l₁) ∈ c₁.edges := by
      rw [← SimpleCycle.mem_edges_ofWalk_iff c₁ hc₁, SimpleCycle.ofWalk_rotate c₀ hc₀ hp₁_mem]
      exact hγ.2
    have hc₁_snd : c₁.snd = Sum.inr l₁ ∨ c₁.penultimate = Sum.inr l₁ := by
      cases hc₁_eq : c₁ with
      | nil => exfalso; rw [hc₁_eq] at hc₁l; simp at hc₁l
      | @cons _ w _ hadj rest =>
        have hrest_path : rest.IsPath := by
          have := hc₁.isPath_tail; rw [hc₁_eq] at this; simpa using this
        have hmem' : s(Sum.inl p₁, Sum.inr l₁) ∈ (Walk.cons hadj rest).edges := hc₁_eq ▸ he_c₁
        rw [Walk.edges_cons, List.mem_cons] at hmem'
        rcases hmem' with he0 | herest
        · left; simp only [Walk.snd_cons]
          rcases Sym2.eq_iff.mp he0 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2.symm
          · exact absurd h1 hadj.ne
        · right
          have hrest_nn : ¬ rest.Nil := fun hn ↦ by cases hn; simp at herest
          have hpen := (hrest_path.eq_penultimate_of_mem_edges herest).symm
          exact (Walk.penultimate_cons_of_not_nil hadj rest hrest_nn).trans hpen
    let c := if c₁.snd = Sum.inr l₁ then c₁ else c₁.reverse
    have hc : c.IsCycle := by dsimp only [c]; split_ifs; exacts [hc₁, hc₁.reverse]
    have hcl : c.length = 6 := by dsimp only [c]; split_ifs <;> simp [hc₁l]
    have hc_snd : c.snd = Sum.inr l₁ := by
      dsimp only [c]; split_ifs with h1
      · exact h1
      · have hsnd_rev : c₁.reverse.snd = c₁.penultimate := by
          cases hc₁_eq : c₁ with
          | nil => exfalso; rw [hc₁_eq] at hc₁l; simp at hc₁l
          | cons _ _ => exact Walk.snd_reverse _
        rw [hsnd_rev]; exact hc₁_snd.resolve_left h1
    have hof : SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk c₀ hc₀ := by
      dsimp only [c]; split_ifs
      · exact SimpleCycle.ofWalk_rotate c₀ hc₀ hp₁_mem
      · rw [SimpleCycle.ofWalk_reverse]; exact SimpleCycle.ofWalk_rotate c₀ hc₀ hp₁_mem
    obtain ⟨w₁, w₂, w₃, w₄, w₅, hw₁, hw₂, hw₃, hw₄, hw₅, hw₆, hc_eq⟩ := walk_length_six_eq c hcl
    have hw₁_eq : w₁ = Sum.inr l₁ := by rw [hc_eq, Walk.snd_cons] at hc_snd; exact hc_snd
    subst hw₁_eq
    rcases w₂ with p₂ | l'; · exact (id (by
      rcases w₃ with p' | l₂
      · exact False.elim hw₃
      · rcases w₄ with p₃ | l''
        · rcases w₅ with p''' | l₃
          · exact False.elim hw₅
          · have hnd := hc.support_nodup
            rw [hc_eq] at hnd
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
            obtain ⟨⟨_, hl₁l₂, _, hl₁l₃, -⟩, ⟨_, _, _, hp₂p₁⟩, ⟨_, hl₂l₃, _⟩, -, -, _⟩ := hnd
            have ht_mem : (p₂, l₂, l₃) ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hw₂, fun h ↦ hp₂p₁ (congrArg Sum.inl h), hw₃,
                fun h ↦ hl₁l₂ (congrArg Sum.inr h.symm), hw₆,
                fun h ↦ hl₁l₃ (congrArg Sum.inr h.symm), ⟨p₃, hw₄, hw₅⟩⟩
            refine ⟨(p₂, l₂, l₃), ht_mem, ?_⟩
            rw [← hof]
            apply SimpleCycle.ext
            ext e'
            have hp₃_eq :
                Classical.choose (Finset.mem_filter.mp ht_mem).2.2.2.2.2.2.2 = p₃ := by
              have hspec := Classical.choose_spec (Finset.mem_filter.mp ht_mem).2.2.2.2.2.2.2
              exact Configuration.PartialLinear.eq_of_ne_line
                (fun h ↦ hl₂l₃ (congrArg Sum.inr h)) hspec.1 hw₄ hspec.2 hw₅
            simp only [fwd, mkWalk, SimpleCycle.mem_edges_ofWalk_iff, hc_eq,
              hp₃_eq, Walk.edges_cons, List.mem_cons]
        · exact False.elim hw₄))
    · exact False.elim hw₂

private lemma card_triple_filter_eq_sum {P' L' : Type*} [Fintype P'] [Fintype L']
    [DecidableEq P'] [DecidableEq L'] [Membership P' L']
    [∀ (p : P') (l : L'), Decidable (p ∈ l)] (p₁ : P') (l₁ : L') :
    ((Finset.univ : Finset (P' × L' × L')).filter fun t ↦
      t.1 ∈ l₁ ∧ t.1 ≠ p₁ ∧ t.1 ∈ t.2.1 ∧ t.2.1 ≠ l₁ ∧
      p₁ ∈ t.2.2 ∧ t.2.2 ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ t.2.1 ∧ p₃ ∈ t.2.2).card =
      ∑ p₂ ∈ Finset.univ.filter (fun p₂ : P' ↦ p₂ ∈ l₁ ∧ p₂ ≠ p₁),
        ∑ l₂ ∈ Finset.univ.filter (fun l₂ : L' ↦ p₂ ∈ l₂ ∧ l₂ ≠ l₁),
          (Finset.univ.filter fun l₃ : L' ↦
            p₁ ∈ l₃ ∧ l₃ ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ l₂ ∧ p₃ ∈ l₃).card := by
  let P₂ := Finset.univ.filter (fun p₂ : P' ↦ p₂ ∈ l₁ ∧ p₂ ≠ p₁)
  let L₂ : P' → Finset L' := fun p₂ ↦ Finset.univ.filter (fun l₂ : L' ↦ p₂ ∈ l₂ ∧ l₂ ≠ l₁)
  let L₃ : L' → Finset L' := fun l₂ ↦
    Finset.univ.filter (fun l₃ : L' ↦ p₁ ∈ l₃ ∧ l₃ ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ l₂ ∧ p₃ ∈ l₃)
  have h1 : (Finset.univ.filter fun t : P' × L' × L' ↦
      t.1 ∈ l₁ ∧ t.1 ≠ p₁ ∧ t.1 ∈ t.2.1 ∧ t.2.1 ≠ l₁ ∧
      p₁ ∈ t.2.2 ∧ t.2.2 ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ t.2.1 ∧ p₃ ∈ t.2.2) =
      P₂.biUnion fun p₂ ↦ (L₂ p₂).biUnion fun l₂ ↦ (L₃ l₂).map
        ⟨fun l₃ ↦ (p₂, l₂, l₃), fun _ _ h ↦ (Prod.ext_iff.mp h).2 |> Prod.ext_iff.mp |>.2⟩ := by
    ext ⟨p₂, l₂, l₃⟩
    simp only [P₂, L₂, L₃, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨p₂, ⟨h1, h2⟩, l₂, ⟨h3, h4⟩, l₃, ⟨h5, h6, h7⟩, rfl⟩
    · rintro ⟨p₂', hp₂', l₂', hl₂', l₃', hl₃', heq⟩
      cases heq
      exact ⟨hp₂'.1, hp₂'.2, hl₂'.1, hl₂'.2, hl₃'.1, hl₃'.2.1, hl₃'.2.2⟩
  rw [h1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun l₂ _ ↦ Finset.card_map _
    · intro l₂ _ l₂' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_map] at ht₁ ht₂
      rcases ht₁ with ⟨_, _, rfl⟩
      rcases ht₂ with ⟨_, _, heq⟩
      cases heq
      exact hne rfl
  · intro p₂ _ p₂' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_biUnion, Finset.mem_map] at ht₁ ht₂
    rcases ht₁ with ⟨_, _, _, _, rfl⟩
    rcases ht₂ with ⟨_, _, _, _, heq⟩
    cases heq
    exact hne rfl

private lemma card_biaffine_pointsOn_erase {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [Configuration.ProjectivePlane P L] {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffinePoint P L p₀ ℓ₀)] [DecidableEq (BiaffinePoint P L p₀ ℓ₀)]
    (l₁ : BiaffineLine P L p₀ ℓ₀) [∀ p : BiaffinePoint P L p₀ ℓ₀, Decidable (p ∈ l₁)]
    (p₁ : BiaffinePoint P L p₀ ℓ₀) (hp₁ : p₁ ∈ l₁) :
    (Finset.univ.filter (fun p₂ : BiaffinePoint P L p₀ ℓ₀ ↦ p₂ ∈ l₁ ∧ p₂ ≠ p₁)).card =
      Configuration.ProjectivePlane.order P L - 1 := by
  classical
  have e : {p₂ : BiaffinePoint P L p₀ ℓ₀ // p₂ ∈ l₁ ∧ p₂ ≠ p₁} ≃
      {p₂ : {p : BiaffinePoint P L p₀ ℓ₀ // p ∈ l₁} // p₂ ≠ ⟨p₁, hp₁⟩} :=
    { toFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, fun h ↦ p.2.2 (congrArg Subtype.val h)⟩
      invFun := fun p ↦ ⟨p.1.1, p.1.2, fun h ↦ p.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : (Finset.univ.filter (fun p₂ : BiaffinePoint P L p₀ ℓ₀ ↦ p₂ ∈ l₁ ∧ p₂ ≠ p₁)).card =
      Fintype.card {p₂ : BiaffinePoint P L p₀ ℓ₀ // p₂ ∈ l₁ ∧ p₂ ≠ p₁} := by
    rw [Fintype.card_subtype]
  have hf : Finite {p : BiaffinePoint P L p₀ ℓ₀ // p ∈ l₁} := Subtype.finite
  cases nonempty_fintype {p : BiaffinePoint P L p₀ ℓ₀ // p ∈ l₁}
  rw [h1, Fintype.card_congr e,
    fintype_card_ne (⟨p₁, hp₁⟩ : {p : BiaffinePoint P L p₀ ℓ₀ // p ∈ l₁}),
    ← Nat.card_eq_fintype_card, ← Configuration.pointCount, biaffine_pointCount_eq p₀ ℓ₀ l₁]

private lemma card_biaffine_linesThrough_erase {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [Configuration.ProjectivePlane P L] {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffineLine P L p₀ ℓ₀)] [DecidableEq (BiaffineLine P L p₀ ℓ₀)]
    (p₂ : BiaffinePoint P L p₀ ℓ₀) [∀ l : BiaffineLine P L p₀ ℓ₀, Decidable (p₂ ∈ l)]
    (l₁ : BiaffineLine P L p₀ ℓ₀) (hp₂ : p₂ ∈ l₁) :
    (Finset.univ.filter (fun l₂ : BiaffineLine P L p₀ ℓ₀ ↦ p₂ ∈ l₂ ∧ l₂ ≠ l₁)).card =
      Configuration.ProjectivePlane.order P L - 1 := by
  classical
  have e : {l₂ : BiaffineLine P L p₀ ℓ₀ // p₂ ∈ l₂ ∧ l₂ ≠ l₁} ≃
      {l₂ : {l : BiaffineLine P L p₀ ℓ₀ // p₂ ∈ l} // l₂ ≠ ⟨l₁, hp₂⟩} :=
    { toFun := fun l ↦ ⟨⟨l.1, l.2.1⟩, fun h ↦ l.2.2 (congrArg Subtype.val h)⟩
      invFun := fun l ↦ ⟨l.1.1, l.1.2, fun h ↦ l.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : (Finset.univ.filter (fun l₂ : BiaffineLine P L p₀ ℓ₀ ↦ p₂ ∈ l₂ ∧ l₂ ≠ l₁)).card =
      Fintype.card {l₂ : BiaffineLine P L p₀ ℓ₀ // p₂ ∈ l₂ ∧ l₂ ≠ l₁} := by
    rw [Fintype.card_subtype]
  have hf : Finite {l : BiaffineLine P L p₀ ℓ₀ // p₂ ∈ l} := Subtype.finite
  cases nonempty_fintype {l : BiaffineLine P L p₀ ℓ₀ // p₂ ∈ l}
  rw [h1, Fintype.card_congr e,
    fintype_card_ne (⟨l₁, hp₂⟩ : {l : BiaffineLine P L p₀ ℓ₀ // p₂ ∈ l}),
    ← Nat.card_eq_fintype_card, ← Configuration.lineCount, biaffine_lineCount_eq p₀ ℓ₀ p₂]

end CycleBijectionHelpers

section Type1Biaffine

variable {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.ProjectivePlane P L]

/-- In a Type 1 biaffine plane (`p₀ ∈ ℓ₀`) of order `q ≥ 3`, every edge of
`biaffineGraph P L p₀ ℓ₀` lies in exactly `(q - 1) ^ 2 * (q - 2)` unoriented `6`-cycles. -/
theorem edgeCycleCount_biaffineGraph_type1 {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀)]
    (hinc : p₀ ∈ ℓ₀) {e : Sym2 (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀)}
    (he : e ∈ (biaffineGraph P L p₀ ℓ₀).edgeSet) :
    edgeCycleCount (biaffineGraph P L p₀ ℓ₀) 6 e =
      (Configuration.ProjectivePlane.order P L - 1) ^ 2 *
        (Configuration.ProjectivePlane.order P L - 2) := by
  classical
  cases nonempty_fintype (BiaffinePoint P L p₀ ℓ₀)
  cases nonempty_fintype (BiaffineLine P L p₀ ℓ₀)
  obtain ⟨p₁, l₁, hp₁l₁, rfl⟩ :
      ∃ (p₁ : BiaffinePoint P L p₀ ℓ₀) (l₁ : BiaffineLine P L p₀ ℓ₀),
        p₁ ∈ l₁ ∧ e = s(Sum.inl p₁, Sum.inr l₁) := by
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet] at he
    rcases x with p | l <;> rcases y with p' | l'
    · exact False.elim he
    · exact ⟨p, l', he, rfl⟩
    · exact ⟨p', l, he, Sym2.eq_swap⟩
    · exact False.elim he
  let P' := BiaffinePoint P L p₀ ℓ₀
  let L' := BiaffineLine P L p₀ ℓ₀
  have hsum : edgeCycleCount (biaffineGraph P L p₀ ℓ₀) 6 s(Sum.inl p₁, Sum.inr l₁) =
      ∑ p₂ ∈ Finset.univ.filter (fun p₂ : P' ↦ p₂ ∈ l₁ ∧ p₂ ≠ p₁),
        ∑ l₂ ∈ Finset.univ.filter (fun l₂ : L' ↦ p₂ ∈ l₂ ∧ l₂ ≠ l₁),
          (Finset.univ.filter fun l₃ : L' ↦
            p₁ ∈ l₃ ∧ l₃ ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ l₂ ∧ p₃ ∈ l₃).card :=
    (edgeCycleCount_biaffine_eq_triple_card p₁ l₁ hp₁l₁).trans
      (card_triple_filter_eq_sum p₁ l₁)
  rw [hsum]
  let q := Configuration.ProjectivePlane.order P L
  have hl₃_card : ∀ p₂ ∈ Finset.univ.filter (fun p₂ : P' ↦ p₂ ∈ l₁ ∧ p₂ ≠ p₁),
      ∀ l₂ ∈ Finset.univ.filter (fun l₂ : L' ↦ p₂ ∈ l₂ ∧ l₂ ≠ l₁),
      (Finset.univ.filter fun l₃ : L' ↦
        p₁ ∈ l₃ ∧ l₃ ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ l₂ ∧ p₃ ∈ l₃).card = q - 2 := by
    intro p₂ hp₂ l₂ hl₂
    rw [Finset.mem_filter] at hp₂ hl₂
    obtain ⟨_, hp₂l₁, hp₂₁⟩ := hp₂
    obtain ⟨_, hp₂l₂, hl₂₁⟩ := hl₂
    have hl₂_ell : l₂.1 ≠ ℓ₀ := l₂.2.1
    let x₀ : P := Configuration.HasPoints.mkPoint hl₂_ell
    have hx₀ : x₀ ∈ l₂.1 ∧ x₀ ∈ ℓ₀ := Configuration.HasPoints.mkPoint_ax hl₂_ell
    have hp₁x₀ : p₁.1 ≠ x₀ := fun h ↦ p₁.2.2 (h ▸ hx₀.2)
    have hx₀p₀ : x₀ ≠ p₀ := fun h ↦ l₂.2.2 (by have hx := hx₀.1; rwa [h] at hx)
    let m_bad_val : L := Configuration.HasLines.mkLine hp₁x₀
    have hm_bad_ax : p₁.1 ∈ m_bad_val ∧ x₀ ∈ m_bad_val := Configuration.HasLines.mkLine_ax hp₁x₀
    have hm_bad_ell : m_bad_val ≠ ℓ₀ := fun h ↦ p₁.2.2 (by have hm := hm_bad_ax.1; rwa [h] at hm)
    have hm_bad_p₀ : p₀ ∉ m_bad_val := fun hp₀m ↦ hm_bad_ell
      (Configuration.PartialLinear.eq_of_ne_point hx₀p₀.symm hp₀m hm_bad_ax.2 hinc hx₀.2)
    let m_bad : L' := ⟨m_bad_val, hm_bad_ell, hm_bad_p₀⟩
    have hm_bad_mem : m_bad ∈ Finset.univ.filter (fun l₃ : L' ↦ p₁ ∈ l₃ ∧ l₃ ≠ l₁) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_bad_ax.1, fun hl ↦ ?_⟩
      have hx₀l₁ : x₀ ∈ l₁.1 := (congrArg Subtype.val hl) ▸ hm_bad_ax.2
      have hx₀p₂ : x₀ = p₂.1 := Configuration.PartialLinear.eq_of_ne_line
        (fun h ↦ hl₂₁ (BiaffineLine.ext h)) hx₀.1 hp₂l₂ hx₀l₁ hp₂l₁
      exact p₂.2.2 (hx₀p₂ ▸ hx₀.2)
    have heq : (Finset.univ.filter fun l₃ : L' ↦
        p₁ ∈ l₃ ∧ l₃ ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ l₂ ∧ p₃ ∈ l₃) =
        (Finset.univ.filter (fun l₃ : L' ↦ p₁ ∈ l₃ ∧ l₃ ≠ l₁)).erase m_bad := by
      ext l₃
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Ne]
      refine ⟨fun ⟨hp₁₃, hl₃₁, p₃, hp₃₂, hp₃₃⟩ ↦ ⟨fun hbad ↦ ?_, hp₁₃, hl₃₁⟩,
        fun ⟨hnbad, hp₁₃, hl₃₁⟩ ↦ ⟨hp₁₃, hl₃₁, ?_⟩⟩
      · have hm : l₃.1 = m_bad_val := congrArg Subtype.val hbad
        have hl₂₃ : l₂.1 ≠ l₃.1 := fun h ↦ p₁.2.2 (by
          have : p₁.1 ∈ l₂.1 := h ▸ hp₁₃
          exact absurd (Configuration.PartialLinear.eq_of_ne_point
            (fun h' ↦ hp₂₁ (BiaffinePoint.ext h'))
            hp₂l₂ this hp₂l₁ hp₁l₁) (fun h' ↦ hl₂₁ (BiaffineLine.ext h')))
        have hp₃_eq : p₃.1 = x₀ := Configuration.PartialLinear.eq_of_ne_line hl₂₃
          hp₃₂ hx₀.1 hp₃₃ (hm ▸ hm_bad_ax.2)
        exact p₃.2.2 (hp₃_eq ▸ hx₀.2)
      · have hl₂₃ : l₂.1 ≠ l₃.1 := fun h ↦ hl₂₁ (BiaffineLine.ext
          (Configuration.PartialLinear.eq_of_ne_point (fun h' ↦ hp₂₁ (BiaffinePoint.ext h'))
            hp₂l₂ (h ▸ hp₁₃) hp₂l₁ hp₁l₁))
        let p₃_val : P := Configuration.HasPoints.mkPoint hl₂₃
        have hp₃_ax : p₃_val ∈ l₂.1 ∧ p₃_val ∈ l₃.1 := Configuration.HasPoints.mkPoint_ax hl₂₃
        have hp₃_ne : p₃_val ≠ p₀ := fun h ↦ l₂.2.2 (by have hp := hp₃_ax.1; rwa [h] at hp)
        have hp₃_ell : p₃_val ∉ ℓ₀ := fun hp₃_ell ↦ hnbad (BiaffineLine.ext (by
          have hp₃x₀ : p₃_val = x₀ := Configuration.PartialLinear.eq_of_ne_line hl₂_ell
            hp₃_ax.1 hx₀.1 hp₃_ell hx₀.2
          exact Configuration.PartialLinear.eq_of_ne_point hp₁x₀
            hp₁₃ (hp₃x₀ ▸ hp₃_ax.2) hm_bad_ax.1 hm_bad_ax.2))
        exact ⟨⟨p₃_val, hp₃_ne, hp₃_ell⟩, hp₃_ax.1, hp₃_ax.2⟩
    rw [heq, Finset.card_erase_of_mem hm_bad_mem, card_biaffine_linesThrough_erase p₁ l₁ hp₁l₁]
    change Configuration.ProjectivePlane.order P L - 1 - 1 =
      Configuration.ProjectivePlane.order P L - 2
    omega
  have hinner : ∀ p₂ ∈ Finset.univ.filter (fun p₂ : P' ↦ p₂ ∈ l₁ ∧ p₂ ≠ p₁),
      (∑ l₂ ∈ Finset.univ.filter (fun l₂ : L' ↦ p₂ ∈ l₂ ∧ l₂ ≠ l₁),
        (Finset.univ.filter fun l₃ : L' ↦
          p₁ ∈ l₃ ∧ l₃ ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ l₂ ∧ p₃ ∈ l₃).card) =
        (q - 1) * (q - 2) := fun p₂ hp₂ ↦ by
    rw [Finset.sum_congr rfl (hl₃_card p₂ hp₂), Finset.sum_const,
      card_biaffine_linesThrough_erase p₂ l₁ (Finset.mem_filter.mp hp₂).2.1, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const,
    card_biaffine_pointsOn_erase l₁ p₁ hp₁l₁, smul_eq_mul]
  ring

/-- Every Type 1 biaffine plane of order `q ≥ 3` has Levi incidence graph of girth `6`. -/
theorem biaffineGraph_girth_type1 {p₀ : P} {ℓ₀ : L}
    (hq : 3 ≤ Configuration.ProjectivePlane.order P L) (hinc : p₀ ∈ ℓ₀) :
    ¬ (biaffineGraph P L p₀ ℓ₀).IsAcyclic ∧
      (biaffineGraph P L p₀ ℓ₀).egirth = 6 ∧
      (biaffineGraph P L p₀ ℓ₀).girth = 6 := by
  classical
  let _ : Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀) := Fintype.ofFinite _
  let _ : DecidableRel (biaffineGraph P L p₀ ℓ₀).Adj := Classical.decRel _
  let G := biaffineGraph P L p₀ ℓ₀
  have hcard : Fintype.card (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀) =
      2 * Configuration.ProjectivePlane.order P L ^ 2 := biaffineGraph_card_type1 hinc
  have hne : Nonempty (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀) := by
    rw [← Fintype.card_pos_iff, hcard]
    nlinarith
  obtain ⟨u⟩ := hne
  have hreg := biaffineGraph_isRegularOfDegree p₀ ℓ₀
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree u, hreg u]; omega)
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  have hcnt := edgeCycleCount_biaffineGraph_type1 hinc (G.mem_edgeSet.mpr huv)
  have hpos : 0 < edgeCycleCount G 6 s(u, v) := by
    rw [hcnt]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  rw [edgeCycleCount_eq_card_filter, Finset.card_pos] at hpos
  obtain ⟨γ, hγ⟩ := hpos
  rw [Finset.mem_filter, mem_cyclesOfLength] at hγ
  obtain ⟨w0, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hγ
  have hnot_acyc : ¬ G.IsAcyclic := fun h ↦ h c hc
  have heg_le : G.egirth ≤ 6 := hc.egirth_le_length.trans (by simp [hγ.1])
  have heg_ge : (6 : ℕ∞) ≤ G.egirth := six_le_egirth_biaffineGraph p₀ ℓ₀
  have heg : G.egirth = 6 := le_antisymm heg_le heg_ge
  have hg : G.girth = 6 := by rw [SimpleGraph.girth, heg]; rfl
  exact ⟨hnot_acyc, heg, hg⟩

/-- The Levi incidence graph of a Type 1 biaffine plane of order `q ≥ 3` is a bipartite
$\mathrm{egr}(2 q^2, q, 6, (q - 1)^2 (q - 2))$ graph. -/
theorem isBipartiteEGR_biaffineGraph_type1 {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀)]
    [DecidableRel (biaffineGraph P L p₀ ℓ₀).Adj]
    (hq : 3 ≤ Configuration.ProjectivePlane.order P L) (hinc : p₀ ∈ ℓ₀) :
    IsBipartiteEGR (biaffineGraph P L p₀ ℓ₀)
      (2 * Configuration.ProjectivePlane.order P L ^ 2)
      (Configuration.ProjectivePlane.order P L) 6
      ((Configuration.ProjectivePlane.order P L - 1) ^ 2 *
        (Configuration.ProjectivePlane.order P L - 2)) := by
  classical
  have hg := biaffineGraph_girth_type1 hq hinc
  exact ⟨isBipartite_biaffineGraph P L p₀ ℓ₀,
    biaffineGraph_card_type1 hinc,
    biaffineGraph_isRegularOfDegree p₀ ℓ₀,
    hg.1, hg.2.2, fun e he ↦ edgeCycleCount_biaffineGraph_type1 hinc he⟩

private lemma ceilDiv_sq_sub_one {q : ℕ} (hq : 3 ≤ q) :
    (q - 1) ^ 2 ⌈/⌉ q = q - 1 := by
  have hlt : q * (q - 2) < (q - 1) ^ 2 := by
    zify [show 1 ≤ q by omega, show 2 ≤ q by omega]
    have : ((q : ℤ) - 1) ^ 2 - q * (q - 2) = 1 := by ring
    linarith
  have hle : (q - 1) ^ 2 ≤ q * (q - 1) :=
    Nat.le_trans (Nat.pow_two (q - 1) ▸ Nat.mul_le_mul_right (q - 1) (by omega)) le_rfl
  refine le_antisymm ((ceilDiv_le_iff_le_mul (by omega : 0 < q)).mpr hle) ?_
  by_contra hnot
  have hle' : (q - 1) ^ 2 ⌈/⌉ q ≤ q - 2 := by omega
  have hbad := (ceilDiv_le_iff_le_mul (by omega : 0 < q)).mp hle'
  omega

private lemma mooreOrderBound_six_eq {q : ℕ} (hq : 3 ≤ q) :
    mooreOrderBound q 6 = 2 * (q ^ 2 - q + 1) := by
  rw [mooreOrderBound_of_even (by decide), SimpleGraph.mooreBoundEven_def]
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    pow_one]
  zify [show 1 ≤ q by omega, show q ≤ q ^ 2 by nlinarith]; ring

private lemma sub_biaffine_type1_lam {q : ℕ} (hq : 3 ≤ q) :
    (q - 1) ^ (6 / 2) - (q - 1) ^ 2 * (q - 2) = (q - 1) ^ 2 := by
  have hsub : (q - 1) ^ 2 * (q - 2) ≤ (q - 1) ^ 3 := by
    rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  change (q - 1) ^ 3 - (q - 1) ^ 2 * (q - 2) = (q - 1) ^ 2
  zify [show 1 ≤ q by omega, show 2 ≤ q by omega, hsub]; ring

/-- DFJR bipartite order lower bound for Type 1 biaffine parameters
`(q, 6, (q - 1)^2 (q - 2))`: every bipartite $\mathrm{egr}(m, q, 6, (q - 1)^2 (q - 2))$ graph has
at least `2 * q ^ 2` vertices. -/
theorem dfjr_bipartite_biaffine_type1_le {q m : ℕ} (hq : 3 ≤ q)
    (hm : ExistsBipartiteEGR m q 6 ((q - 1) ^ 2 * (q - 2))) :
    2 * q ^ 2 ≤ m := by
  rcases hm with ⟨G, _, hG⟩
  have hdfjr := hG.dfjr_bipartite_le_order
  rw [mooreOrderBound_six_eq hq, sub_biaffine_type1_lam hq, ceilDiv_sq_sub_one hq] at hdfjr
  zify [show 1 ≤ q by omega, show q ≤ q ^ 2 by nlinarith] at hdfjr ⊢
  linarith

/-- The Levi incidence graph of a Type 1 biaffine plane of order `q ≥ 3` is an extremal bipartite
$\mathrm{egr}(2 q^2, q, 6, (q - 1)^2 (q - 2))$ graph. -/
theorem isExtremalBipartiteEGR_biaffineGraph_type1 {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀)]
    [DecidableRel (biaffineGraph P L p₀ ℓ₀).Adj]
    (hq : 3 ≤ Configuration.ProjectivePlane.order P L) (hinc : p₀ ∈ ℓ₀) :
    IsExtremalBipartiteEGR (biaffineGraph P L p₀ ℓ₀)
      (2 * Configuration.ProjectivePlane.order P L ^ 2)
      (Configuration.ProjectivePlane.order P L) 6
      ((Configuration.ProjectivePlane.order P L - 1) ^ 2 *
        (Configuration.ProjectivePlane.order P L - 2)) :=
  IsExtremalBipartiteEGR.of_le_of_isBipartiteEGR (isBipartiteEGR_biaffineGraph_type1 hq hinc)
    fun _ hm ↦ dfjr_bipartite_biaffine_type1_le hq hm

/-- Extremal bipartite order $n_2(q, 6, (q - 1)^2 (q - 2)) = 2 q^2$ whenever a finite projective
plane of order `q ≥ 3` exists. -/
theorem extremalBipartiteOrder_biaffine_type1 {p₀ : P} {ℓ₀ : L}
    (hq : 3 ≤ Configuration.ProjectivePlane.order P L) (hinc : p₀ ∈ ℓ₀) :
    extremalBipartiteOrder (Configuration.ProjectivePlane.order P L) 6
      ((Configuration.ProjectivePlane.order P L - 1) ^ 2 *
        (Configuration.ProjectivePlane.order P L - 2)) =
      2 * Configuration.ProjectivePlane.order P L ^ 2 := by
  classical
  let _ : Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀) := Fintype.ofFinite _
  let _ : DecidableRel (biaffineGraph P L p₀ ℓ₀).Adj := Classical.decRel _
  exact (isExtremalBipartiteEGR_biaffineGraph_type1 hq hinc).extremalBipartiteOrder_eq

private lemma dfjr_even_biaffine_type1_le_of_odd {q m : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (hm : ExistsEGR m q 6 ((q - 1) ^ 2 * (q - 2))) :
    2 * q ^ 2 ≤ m := by
  rcases hm with ⟨G, _, hG⟩
  have hdfjr := hG.dfjr_even_le_order (by decide)
  have hceil_ge : 2 * q - 3 ≤ 2 * (q - 1) ^ 2 ⌈/⌉ q := by
    have hlt : q * (2 * q - 4) < 2 * (q - 1) ^ 2 := by
      zify [show 1 ≤ q by omega, show 4 ≤ 2 * q by omega]
      have : 2 * ((q : ℤ) - 1) ^ 2 - q * (2 * q - 4) = 2 := by ring
      linarith
    by_contra hnot
    have hbad := (ceilDiv_le_iff_le_mul (by omega : 0 < q)).mp
      (by omega : 2 * (q - 1) ^ 2 ⌈/⌉ q ≤ 2 * q - 4)
    omega
  rw [mooreOrderBound_six_eq hq, sub_biaffine_type1_lam hq] at hdfjr
  have hle1 : 2 * q ^ 2 - 1 ≤ m := by
    zify [show q ≤ q ^ 2 by nlinarith, show 3 ≤ 2 * q by omega,
      show 1 ≤ 2 * q ^ 2 by nlinarith] at hdfjr hceil_ge ⊢
    linarith
  have h2dvd : 2 ∣ m * q := ⟨G.edgeFinset.card, hG.two_mul_card_edgeFinset.symm⟩
  have heven_m : Even m := by
    by_contra hnot
    exact absurd (Nat.even_iff.mpr (Nat.dvd_iff_mod_eq_zero.mp h2dvd))
      (Nat.not_even_iff_odd.mpr ((Nat.not_even_iff_odd.mp hnot).mul hodd))
  rcases heven_m with ⟨r, rfl⟩
  omega

/-- When `q ≥ 3` is odd, the Type 1 biaffine plane graph $\mathcal{B}_q$ is unconditionally an
extremal $\mathrm{egr}(2 q^2, q, 6, (q - 1)^2 (q - 2))$ graph among all graphs. -/
theorem isExtremalEGR_biaffineGraph_type1_of_odd {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀)]
    [DecidableRel (biaffineGraph P L p₀ ℓ₀).Adj]
    (hq : 3 ≤ Configuration.ProjectivePlane.order P L)
    (hodd : Odd (Configuration.ProjectivePlane.order P L)) (hinc : p₀ ∈ ℓ₀) :
    IsExtremalEGR (biaffineGraph P L p₀ ℓ₀)
      (2 * Configuration.ProjectivePlane.order P L ^ 2)
      (Configuration.ProjectivePlane.order P L) 6
      ((Configuration.ProjectivePlane.order P L - 1) ^ 2 *
        (Configuration.ProjectivePlane.order P L - 2)) :=
  IsExtremalEGR.of_le_of_isEGR (isBipartiteEGR_biaffineGraph_type1 hq hinc).2
    fun _ hm ↦ dfjr_even_biaffine_type1_le_of_odd hq hodd hm

end Type1Biaffine

/-! ### 4. Type 2 Biaffine Planes and Extremality (Theorem 2.3) -/

section Type2Biaffine

variable {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.ProjectivePlane P L]

/-- In a Type 2 biaffine plane (`p₀ ∉ ℓ₀`) of order `q ≥ 3`, every edge of `biaffineGraph P L p₀ ℓ₀`
lies in exactly `(q - 1) * (q ^ 2 - 3 * q + 3)` unoriented `6`-cycles. -/
theorem edgeCycleCount_biaffineGraph_type2 {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀)]
    (hq : 3 ≤ Configuration.ProjectivePlane.order P L) (hninc : p₀ ∉ ℓ₀)
    {e : Sym2 (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀)}
    (he : e ∈ (biaffineGraph P L p₀ ℓ₀).edgeSet) :
    edgeCycleCount (biaffineGraph P L p₀ ℓ₀) 6 e =
      (Configuration.ProjectivePlane.order P L - 1) *
        (Configuration.ProjectivePlane.order P L ^ 2 -
          3 * Configuration.ProjectivePlane.order P L + 3) := by
  classical
  cases nonempty_fintype (BiaffinePoint P L p₀ ℓ₀)
  cases nonempty_fintype (BiaffineLine P L p₀ ℓ₀)
  obtain ⟨p₁, l₁, hp₁l₁, rfl⟩ :
      ∃ (p₁ : BiaffinePoint P L p₀ ℓ₀) (l₁ : BiaffineLine P L p₀ ℓ₀),
        p₁ ∈ l₁ ∧ e = s(Sum.inl p₁, Sum.inr l₁) := by
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet] at he
    rcases x with p | l <;> rcases y with p' | l'
    · exact False.elim he
    · exact ⟨p, l', he, rfl⟩
    · exact ⟨p', l, he, Sym2.eq_swap⟩
    · exact False.elim he
  let P' := BiaffinePoint P L p₀ ℓ₀
  let L' := BiaffineLine P L p₀ ℓ₀
  have hsum : edgeCycleCount (biaffineGraph P L p₀ ℓ₀) 6 s(Sum.inl p₁, Sum.inr l₁) =
      ∑ p₂ ∈ Finset.univ.filter (fun p₂ : P' ↦ p₂ ∈ l₁ ∧ p₂ ≠ p₁),
        ∑ l₂ ∈ Finset.univ.filter (fun l₂ : L' ↦ p₂ ∈ l₂ ∧ l₂ ≠ l₁),
          (Finset.univ.filter fun l₃ : L' ↦
            p₁ ∈ l₃ ∧ l₃ ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ l₂ ∧ p₃ ∈ l₃).card :=
    (edgeCycleCount_biaffine_eq_triple_card p₁ l₁ hp₁l₁).trans
      (card_triple_filter_eq_sum p₁ l₁)
  rw [hsum]
  let q := Configuration.ProjectivePlane.order P L
  let L_p1p0 : L := Configuration.HasLines.mkLine p₁.2.1
  have hLp1p0_ax : p₁.1 ∈ L_p1p0 ∧ p₀ ∈ L_p1p0 := Configuration.HasLines.mkLine_ax p₁.2.1
  have hLp1p0_ell : L_p1p0 ≠ ℓ₀ := fun h ↦ p₁.2.2 (by have hp := hLp1p0_ax.1; rwa [h] at hp)
  let z₀ : P := Configuration.HasPoints.mkPoint hLp1p0_ell
  have hz₀_ax : z₀ ∈ L_p1p0 ∧ z₀ ∈ ℓ₀ := Configuration.HasPoints.mkPoint_ax hLp1p0_ell
  have hinner : ∀ p₂ ∈ Finset.univ.filter (fun p₂ : P' ↦ p₂ ∈ l₁ ∧ p₂ ≠ p₁),
      (∑ l₂ ∈ Finset.univ.filter (fun l₂ : L' ↦ p₂ ∈ l₂ ∧ l₂ ≠ l₁),
        (Finset.univ.filter fun l₃ : L' ↦
          p₁ ∈ l₃ ∧ l₃ ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ l₂ ∧ p₃ ∈ l₃).card) =
        q ^ 2 - 3 * q + 3 := by
    intro p₂ hp₂
    rw [Finset.mem_filter] at hp₂
    obtain ⟨_, hp₂l₁, hp₂₁⟩ := hp₂
    have hp₂z₀ : p₂.1 ≠ z₀ := fun h ↦ p₂.2.2 (h ▸ hz₀_ax.2)
    let l₂_sp_val : L := Configuration.HasLines.mkLine hp₂z₀
    have hl₂_sp_ax : p₂.1 ∈ l₂_sp_val ∧ z₀ ∈ l₂_sp_val :=
      Configuration.HasLines.mkLine_ax hp₂z₀
    have hl₂_sp_ell : l₂_sp_val ≠ ℓ₀ := fun h ↦ p₂.2.2 (by have hp := hl₂_sp_ax.1; rwa [h] at hp)
    have hl₂_sp_p₀ : p₀ ∉ l₂_sp_val := fun hp₀ ↦ by
      have hp₀z₀ : p₀ ≠ z₀ := fun h ↦ hninc (h ▸ hz₀_ax.2)
      have heq_line : l₂_sp_val = L_p1p0 := Configuration.PartialLinear.eq_of_ne_point hp₀z₀
        hp₀ hl₂_sp_ax.2 hLp1p0_ax.2 hz₀_ax.1
      have hp₂_Lp1p0 : p₂.1 ∈ L_p1p0 := heq_line ▸ hl₂_sp_ax.1
      have hl₁_Lp1p0 : l₁.1 = L_p1p0 := Configuration.PartialLinear.eq_of_ne_point
        (fun h ↦ hp₂₁ (BiaffinePoint.ext h)) hp₂l₁ hp₁l₁ hp₂_Lp1p0 hLp1p0_ax.1
      exact l₁.2.2 (hl₁_Lp1p0 ▸ hLp1p0_ax.2)
    let l₂_sp : L' := ⟨l₂_sp_val, hl₂_sp_ell, hl₂_sp_p₀⟩
    have hl₂_sp_mem : l₂_sp ∈ Finset.univ.filter (fun l₂ : L' ↦ p₂ ∈ l₂ ∧ l₂ ≠ l₁) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₂_sp_ax.1, fun hl ↦ ?_⟩
      have hz₀_l1 : z₀ ∈ l₁.1 := (congrArg Subtype.val hl) ▸ hl₂_sp_ax.2
      have hl₁_Lp1p0 : l₁.1 ≠ L_p1p0 := fun h ↦ l₁.2.2 (h ▸ hLp1p0_ax.2)
      have hz₀_p1 : z₀ = p₁.1 := Configuration.PartialLinear.eq_of_ne_line hl₁_Lp1p0
        hz₀_l1 hp₁l₁ hz₀_ax.1 hLp1p0_ax.1
      exact p₁.2.2 (hz₀_p1 ▸ hz₀_ax.2)
    have hsp_card : (Finset.univ.filter fun l₃ : L' ↦
        p₁ ∈ l₃ ∧ l₃ ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ l₂_sp ∧ p₃ ∈ l₃).card = q - 1 := by
      have heq : (Finset.univ.filter fun l₃ : L' ↦
          p₁ ∈ l₃ ∧ l₃ ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ l₂_sp ∧ p₃ ∈ l₃) =
          Finset.univ.filter (fun l₃ : L' ↦ p₁ ∈ l₃ ∧ l₃ ≠ l₁) := by
        ext l₃
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hp₁₃, hl₃₁⟩ ↦ ⟨hp₁₃, hl₃₁, ?_⟩⟩
        have hl₂₃ : l₂_sp.1 ≠ l₃.1 := fun h ↦ absurd
          (Configuration.PartialLinear.eq_of_ne_point (fun h' ↦ hp₂₁ (BiaffinePoint.ext h'))
            hl₂_sp_ax.1 (by change p₁.1 ∈ l₂_sp.1; rwa [h]) hp₂l₁ hp₁l₁)
          (fun h' ↦ hl₂_sp_mem |> Finset.mem_filter.mp |>.2.2 <| BiaffineLine.ext h')
        let p₃_val : P := Configuration.HasPoints.mkPoint hl₂₃
        have hp₃_ax : p₃_val ∈ l₂_sp.1 ∧ p₃_val ∈ l₃.1 := Configuration.HasPoints.mkPoint_ax hl₂₃
        have hp₃_p₀ : p₃_val ≠ p₀ := fun h ↦ l₂_sp.2.2 (by have hp := hp₃_ax.1; rwa [h] at hp)
        have hp₃_ell : p₃_val ∉ ℓ₀ := fun hp₃_ell ↦ by
          have hp₃z₀ : p₃_val = z₀ := Configuration.PartialLinear.eq_of_ne_line hl₂_sp_ell
            hp₃_ax.1 hl₂_sp_ax.2 hp₃_ell hz₀_ax.2
          have hp₁z₀ : p₁.1 ≠ z₀ := fun h ↦ p₁.2.2 (h ▸ hz₀_ax.2)
          have heq_line : l₃.1 = L_p1p0 := Configuration.PartialLinear.eq_of_ne_point hp₁z₀
            hp₁₃ (hp₃z₀ ▸ hp₃_ax.2) hLp1p0_ax.1 hz₀_ax.1
          exact l₃.2.2 (heq_line ▸ hLp1p0_ax.2)
        exact ⟨⟨p₃_val, hp₃_p₀, hp₃_ell⟩, hp₃_ax.1, hp₃_ax.2⟩
      rw [heq, card_biaffine_linesThrough_erase p₁ l₁ hp₁l₁]
    have hother_card : ∀ l₂ ∈
        (Finset.univ.filter (fun l₂ : L' ↦ p₂ ∈ l₂ ∧ l₂ ≠ l₁)).erase l₂_sp,
        (Finset.univ.filter fun l₃ : L' ↦
          p₁ ∈ l₃ ∧ l₃ ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ l₂ ∧ p₃ ∈ l₃).card = q - 2 := by
      intro l₂ hl₂
      rw [Finset.mem_erase, Finset.mem_filter] at hl₂
      obtain ⟨hl₂_sp, _, hp₂l₂, hl₂₁⟩ := hl₂
      have hl₂_ell : l₂.1 ≠ ℓ₀ := l₂.2.1
      let x₀ : P := Configuration.HasPoints.mkPoint hl₂_ell
      have hx₀ : x₀ ∈ l₂.1 ∧ x₀ ∈ ℓ₀ := Configuration.HasPoints.mkPoint_ax hl₂_ell
      have hx₀z₀ : x₀ ≠ z₀ := fun h ↦ hl₂_sp (BiaffineLine.ext
        (Configuration.PartialLinear.eq_of_ne_point hp₂z₀ hp₂l₂ (h ▸ hx₀.1)
          hl₂_sp_ax.1 hl₂_sp_ax.2))
      have hp₁x₀ : p₁.1 ≠ x₀ := fun h ↦ p₁.2.2 (h ▸ hx₀.2)
      let m_bad_val : L := Configuration.HasLines.mkLine hp₁x₀
      have hm_bad_ax : p₁.1 ∈ m_bad_val ∧ x₀ ∈ m_bad_val := Configuration.HasLines.mkLine_ax hp₁x₀
      have hm_bad_ell : m_bad_val ≠ ℓ₀ := fun h ↦ p₁.2.2 (by have hm := hm_bad_ax.1; rwa [h] at hm)
      have hm_bad_p₀ : p₀ ∉ m_bad_val := fun hp₀m ↦ by
        have heq_line : m_bad_val = L_p1p0 := Configuration.PartialLinear.eq_of_ne_point
          p₁.2.1 hm_bad_ax.1 hp₀m hLp1p0_ax.1 hLp1p0_ax.2
        exact hx₀z₀ (Configuration.PartialLinear.eq_of_ne_line hLp1p0_ell
          (heq_line ▸ hm_bad_ax.2) hz₀_ax.1 hx₀.2 hz₀_ax.2)
      let m_bad : L' := ⟨m_bad_val, hm_bad_ell, hm_bad_p₀⟩
      have hm_bad_mem : m_bad ∈ Finset.univ.filter (fun l₃ : L' ↦ p₁ ∈ l₃ ∧ l₃ ≠ l₁) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_bad_ax.1, fun hl ↦ ?_⟩
        have hx₀l₁ : x₀ ∈ l₁.1 := (congrArg Subtype.val hl) ▸ hm_bad_ax.2
        have hx₀p₂ : x₀ = p₂.1 := Configuration.PartialLinear.eq_of_ne_line
          (fun h ↦ hl₂₁ (BiaffineLine.ext h)) hx₀.1 hp₂l₂ hx₀l₁ hp₂l₁
        exact p₂.2.2 (hx₀p₂ ▸ hx₀.2)
      have heq : (Finset.univ.filter fun l₃ : L' ↦
          p₁ ∈ l₃ ∧ l₃ ≠ l₁ ∧ ∃ p₃ : P', p₃ ∈ l₂ ∧ p₃ ∈ l₃) =
          (Finset.univ.filter (fun l₃ : L' ↦ p₁ ∈ l₃ ∧ l₃ ≠ l₁)).erase m_bad := by
        ext l₃
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Ne]
        refine ⟨fun ⟨hp₁₃, hl₃₁, p₃, hp₃₂, hp₃₃⟩ ↦ ⟨fun hbad ↦ ?_, hp₁₃, hl₃₁⟩,
          fun ⟨hnbad, hp₁₃, hl₃₁⟩ ↦ ⟨hp₁₃, hl₃₁, ?_⟩⟩
        · have hm : l₃.1 = m_bad_val := congrArg Subtype.val hbad
          have hl₂₃ : l₂.1 ≠ l₃.1 := fun h ↦ hl₂₁ (BiaffineLine.ext
            (Configuration.PartialLinear.eq_of_ne_point (fun h' ↦ hp₂₁ (BiaffinePoint.ext h'))
              hp₂l₂ (h ▸ hp₁₃) hp₂l₁ hp₁l₁))
          have hp₃_eq : p₃.1 = x₀ := Configuration.PartialLinear.eq_of_ne_line hl₂₃
            hp₃₂ hx₀.1 hp₃₃ (hm ▸ hm_bad_ax.2)
          exact p₃.2.2 (hp₃_eq ▸ hx₀.2)
        · have hl₂₃ : l₂.1 ≠ l₃.1 := fun h ↦ hl₂₁ (BiaffineLine.ext
            (Configuration.PartialLinear.eq_of_ne_point (fun h' ↦ hp₂₁ (BiaffinePoint.ext h'))
              hp₂l₂ (h ▸ hp₁₃) hp₂l₁ hp₁l₁))
          let p₃_val : P := Configuration.HasPoints.mkPoint hl₂₃
          have hp₃_ax : p₃_val ∈ l₂.1 ∧ p₃_val ∈ l₃.1 := Configuration.HasPoints.mkPoint_ax hl₂₃
          have hp₃_ne : p₃_val ≠ p₀ := fun h ↦ l₂.2.2 (by have hp := hp₃_ax.1; rwa [h] at hp)
          have hp₃_ell : p₃_val ∉ ℓ₀ := fun hp₃_ell ↦ hnbad (BiaffineLine.ext (by
            have hp₃x₀ : p₃_val = x₀ := Configuration.PartialLinear.eq_of_ne_line hl₂_ell
              hp₃_ax.1 hx₀.1 hp₃_ell hx₀.2
            exact Configuration.PartialLinear.eq_of_ne_point hp₁x₀
              hp₁₃ (hp₃x₀ ▸ hp₃_ax.2) hm_bad_ax.1 hm_bad_ax.2))
          exact ⟨⟨p₃_val, hp₃_ne, hp₃_ell⟩, hp₃_ax.1, hp₃_ax.2⟩
      rw [heq, Finset.card_erase_of_mem hm_bad_mem, card_biaffine_linesThrough_erase p₁ l₁ hp₁l₁]
      change Configuration.ProjectivePlane.order P L - 1 - 1 =
        Configuration.ProjectivePlane.order P L - 2
      omega
    let L₂_set := Finset.univ.filter (fun l₂ : L' ↦ p₂ ∈ l₂ ∧ l₂ ≠ l₁)
    rw [← Finset.add_sum_erase L₂_set _ hl₂_sp_mem, hsp_card,
      Finset.sum_congr rfl hother_card, Finset.sum_const,
      Finset.card_erase_of_mem hl₂_sp_mem,
      card_biaffine_linesThrough_erase p₂ l₁ hp₂l₁, smul_eq_mul]
    change q - 1 + (q - 1 - 1) * (q - 2) = q ^ 2 - 3 * q + 3
    have hq_le : 3 ≤ q := hq
    zify [show 1 ≤ q by omega, show 1 ≤ q - 1 by omega, show 2 ≤ q by omega,
      show 3 * q ≤ q ^ 2 by nlinarith]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const,
    card_biaffine_pointsOn_erase l₁ p₁ hp₁l₁, smul_eq_mul]

/-- Every Type 2 biaffine plane of order `q ≥ 3` has Levi incidence graph of girth `6`. -/
theorem biaffineGraph_girth_type2 {p₀ : P} {ℓ₀ : L}
    (hq : 3 ≤ Configuration.ProjectivePlane.order P L) (hninc : p₀ ∉ ℓ₀) :
    ¬ (biaffineGraph P L p₀ ℓ₀).IsAcyclic ∧
      (biaffineGraph P L p₀ ℓ₀).egirth = 6 ∧
      (biaffineGraph P L p₀ ℓ₀).girth = 6 := by
  classical
  let _ : Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀) := Fintype.ofFinite _
  let _ : DecidableRel (biaffineGraph P L p₀ ℓ₀).Adj := Classical.decRel _
  let G := biaffineGraph P L p₀ ℓ₀
  have hcard : Fintype.card (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀) =
      2 * Configuration.ProjectivePlane.order P L ^ 2 - 2 := biaffineGraph_card_type2 hninc
  have hne : Nonempty (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀) := by
    rw [← Fintype.card_pos_iff, hcard]
    have hq2 : 9 ≤ Configuration.ProjectivePlane.order P L ^ 2 := by nlinarith
    omega
  obtain ⟨u⟩ := hne
  have hreg := biaffineGraph_isRegularOfDegree p₀ ℓ₀
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree u, hreg u]; omega)
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  have hcnt := edgeCycleCount_biaffineGraph_type2 hq hninc (G.mem_edgeSet.mpr huv)
  have hpos : 0 < edgeCycleCount G 6 s(u, v) := by
    rw [hcnt]
    exact Nat.mul_pos (by omega) (by omega)
  rw [edgeCycleCount_eq_card_filter, Finset.card_pos] at hpos
  obtain ⟨γ, hγ⟩ := hpos
  rw [Finset.mem_filter, mem_cyclesOfLength] at hγ
  obtain ⟨w0, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hγ
  have hnot_acyc : ¬ G.IsAcyclic := fun h ↦ h c hc
  have heg_le : G.egirth ≤ 6 := hc.egirth_le_length.trans (by simp [hγ.1])
  have heg_ge : (6 : ℕ∞) ≤ G.egirth := six_le_egirth_biaffineGraph p₀ ℓ₀
  have heg : G.egirth = 6 := le_antisymm heg_le heg_ge
  have hg : G.girth = 6 := by rw [SimpleGraph.girth, heg]; rfl
  exact ⟨hnot_acyc, heg, hg⟩

/-- The Levi incidence graph of a Type 2 biaffine plane of order `q ≥ 3` is a bipartite
$\mathrm{egr}(2 q^2 - 2, q, 6, (q - 1)(q^2 - 3 q + 3))$ graph. -/
theorem isBipartiteEGR_biaffineGraph_type2 {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀)]
    [DecidableRel (biaffineGraph P L p₀ ℓ₀).Adj]
    (hq : 3 ≤ Configuration.ProjectivePlane.order P L) (hninc : p₀ ∉ ℓ₀) :
    IsBipartiteEGR (biaffineGraph P L p₀ ℓ₀)
      (2 * Configuration.ProjectivePlane.order P L ^ 2 - 2)
      (Configuration.ProjectivePlane.order P L) 6
      ((Configuration.ProjectivePlane.order P L - 1) *
        (Configuration.ProjectivePlane.order P L ^ 2 -
          3 * Configuration.ProjectivePlane.order P L + 3)) := by
  classical
  have hg := biaffineGraph_girth_type2 hq hninc
  exact ⟨isBipartite_biaffineGraph P L p₀ ℓ₀,
    biaffineGraph_card_type2 hninc,
    biaffineGraph_isRegularOfDegree p₀ ℓ₀,
    hg.1, hg.2.2, fun e he ↦ edgeCycleCount_biaffineGraph_type2 hq hninc he⟩

private lemma ceilDiv_mul_sub_one_two {q : ℕ} (hq : 3 ≤ q) :
    ((q - 1) * (q - 2)) ⌈/⌉ q = q - 2 := by
  have hlt : q * (q - 3) < (q - 1) * (q - 2) := by
    zify [hq, show 1 ≤ q by omega, show 2 ≤ q by omega]
    have : ((q : ℤ) - 1) * (q - 2) - q * (q - 3) = 2 := by ring
    linarith
  have hle : (q - 1) * (q - 2) ≤ q * (q - 2) :=
    Nat.mul_le_mul_right (q - 2) (by omega)
  refine le_antisymm ((ceilDiv_le_iff_le_mul (by omega : 0 < q)).mpr hle) ?_
  by_contra hnot
  have hbad := (ceilDiv_le_iff_le_mul (by omega : 0 < q)).mp
    (by omega : (q - 1) * (q - 2) ⌈/⌉ q ≤ q - 3)
  omega

private lemma sub_biaffine_type2_lam {q : ℕ} (hq : 3 ≤ q) :
    (q - 1) ^ (6 / 2) - (q - 1) * (q ^ 2 - 3 * q + 3) = (q - 1) * (q - 2) := by
  have hq1 : 1 ≤ q := by omega
  have hq2_le : 2 ≤ q := by omega
  have hq3 : 3 * q ≤ q ^ 2 := by nlinarith
  have hinner_le : q ^ 2 - 3 * q + 3 ≤ (q - 1) ^ 2 := by
    zify [hq1, hq3]
    have : ((q : ℤ) - 1) ^ 2 - (q ^ 2 - 3 * q + 3) = q - 2 := by ring
    linarith
  have hsub : (q - 1) * (q ^ 2 - 3 * q + 3) ≤ (q - 1) ^ 3 := by
    rw [show (q - 1) ^ 3 = (q - 1) * (q - 1) ^ 2 by ring]
    exact Nat.mul_le_mul_left _ hinner_le
  change (q - 1) ^ 3 - (q - 1) * (q ^ 2 - 3 * q + 3) = (q - 1) * (q - 2)
  zify [hq1, hq2_le, hq3, hsub]; ring

/-- DFJR bipartite order lower bound for Type 2 biaffine parameters
`(q, 6, (q - 1)(q^2 - 3 q + 3))`: every bipartite $\mathrm{egr}(m, q, 6, (q - 1)(q^2 - 3 q + 3))$
graph has at least `2 * q ^ 2 - 2` vertices. -/
theorem dfjr_bipartite_biaffine_type2_le {q m : ℕ} (hq : 3 ≤ q)
    (hm : ExistsBipartiteEGR m q 6 ((q - 1) * (q ^ 2 - 3 * q + 3))) :
    2 * q ^ 2 - 2 ≤ m := by
  rcases hm with ⟨G, _, hG⟩
  have hdfjr := hG.dfjr_bipartite_le_order
  rw [mooreOrderBound_six_eq hq, sub_biaffine_type2_lam hq, ceilDiv_mul_sub_one_two hq] at hdfjr
  zify [show 2 ≤ q by omega, show q ≤ q ^ 2 by nlinarith,
    show 2 ≤ 2 * q ^ 2 by nlinarith] at hdfjr ⊢
  linarith

/-- The Levi incidence graph of a Type 2 biaffine plane of order `q ≥ 3` is an extremal bipartite
$\mathrm{egr}(2 q^2 - 2, q, 6, (q - 1)(q^2 - 3 q + 3))$ graph. -/
theorem isExtremalBipartiteEGR_biaffineGraph_type2 {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀)]
    [DecidableRel (biaffineGraph P L p₀ ℓ₀).Adj]
    (hq : 3 ≤ Configuration.ProjectivePlane.order P L) (hninc : p₀ ∉ ℓ₀) :
    IsExtremalBipartiteEGR (biaffineGraph P L p₀ ℓ₀)
      (2 * Configuration.ProjectivePlane.order P L ^ 2 - 2)
      (Configuration.ProjectivePlane.order P L) 6
      ((Configuration.ProjectivePlane.order P L - 1) *
        (Configuration.ProjectivePlane.order P L ^ 2 -
          3 * Configuration.ProjectivePlane.order P L + 3)) :=
  IsExtremalBipartiteEGR.of_le_of_isBipartiteEGR (isBipartiteEGR_biaffineGraph_type2 hq hninc)
    fun _ hm ↦ dfjr_bipartite_biaffine_type2_le hq hm

/-- Extremal bipartite order $n_2(q, 6, (q - 1)(q^2 - 3 q + 3)) = 2 q^2 - 2$ whenever a finite
projective plane of order `q ≥ 3` exists. -/
theorem extremalBipartiteOrder_biaffine_type2 {p₀ : P} {ℓ₀ : L}
    (hq : 3 ≤ Configuration.ProjectivePlane.order P L) (hninc : p₀ ∉ ℓ₀) :
    extremalBipartiteOrder (Configuration.ProjectivePlane.order P L) 6
      ((Configuration.ProjectivePlane.order P L - 1) *
        (Configuration.ProjectivePlane.order P L ^ 2 -
          3 * Configuration.ProjectivePlane.order P L + 3)) =
      2 * Configuration.ProjectivePlane.order P L ^ 2 - 2 := by
  classical
  let _ : Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀) := Fintype.ofFinite _
  let _ : DecidableRel (biaffineGraph P L p₀ ℓ₀).Adj := Classical.decRel _
  exact (isExtremalBipartiteEGR_biaffineGraph_type2 hq hninc).extremalBipartiteOrder_eq

private lemma dfjr_even_biaffine_type2_le_of_not_four_dvd {q m : ℕ} (hq : 3 ≤ q)
    (h4 : ¬ 4 ∣ q) (hm : ExistsEGR m q 6 ((q - 1) * (q ^ 2 - 3 * q + 3))) :
    2 * q ^ 2 - 2 ≤ m := by
  rcases hm with ⟨G, _, hG⟩
  have hdfjr := hG.dfjr_even_le_order (by decide)
  have hlam : 2 * ((q - 1) ^ (6 / 2) - (q - 1) * (q ^ 2 - 3 * q + 3)) =
      2 * (q - 1) * (q - 2) := by rw [sub_biaffine_type2_lam hq]; ring
  have hceil_ge : 2 * q - 5 ≤ (2 * (q - 1) * (q - 2)) ⌈/⌉ q := by
    have hlt : q * (2 * q - 6) < 2 * (q - 1) * (q - 2) := by
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega, show 6 ≤ 2 * q by omega]
      have : 2 * ((q : ℤ) - 1) * (q - 2) - q * (2 * q - 6) = 4 := by ring
      linarith
    by_contra hnot
    have hbad := (ceilDiv_le_iff_le_mul (by omega : 0 < q)).mp
      (by omega : (2 * (q - 1) * (q - 2)) ⌈/⌉ q ≤ 2 * q - 6)
    omega
  rw [mooreOrderBound_six_eq hq, hlam] at hdfjr
  have hle3 : 2 * q ^ 2 - 3 ≤ m := by
    zify [show q ≤ q ^ 2 by nlinarith, show 5 ≤ 2 * q by omega,
      show 3 ≤ 2 * q ^ 2 by nlinarith] at hdfjr hceil_ge ⊢
    linarith
  have heven_m : Even m := by
    by_contra hnot
    have hoddm : Odd m := Nat.not_even_iff_odd.mp hnot
    have h2dvd : 2 ∣ m * q := ⟨G.edgeFinset.card, hG.two_mul_card_edgeFinset.symm⟩
    have heven_q : Even q := by
      by_contra hnq
      exact absurd (Nat.even_iff.mpr (Nat.dvd_iff_mod_eq_zero.mp h2dvd))
        (Nat.not_even_iff_odd.mpr (hoddm.mul (Nat.not_even_iff_odd.mp hnq)))
    rcases heven_q with ⟨r, hr⟩
    have hq_eq : q = 2 * r := by omega
    have hoddr : Odd r := Nat.not_even_iff_odd.mp fun ⟨s, hs⟩ ↦ h4 ⟨s, by omega⟩
    have hlam_odd : Odd ((q - 1) * (q ^ 2 - 3 * q + 3)) := by
      refine Odd.mul ⟨r - 1, by omega⟩ ⟨2 * r ^ 2 - 3 * r + 1, ?_⟩
      have hr2 : 3 * r ≤ 2 * r ^ 2 := by
        have : 2 ≤ r := by omega
        nlinarith
      rw [hq_eq]; zify [hr2, show 3 * (2 * r) ≤ (2 * r) ^ 2 by nlinarith]; ring
    have h12dvd := hG.two_mul_girth_mul_cycleCount_girth
    have h4dvd : 4 ∣ m * q * ((q - 1) * (q ^ 2 - 3 * q + 3)) :=
      dvd_trans (by decide : 4 ∣ 2 * 6) ⟨G.cycleCount 6, h12dvd.symm⟩
    rw [hq_eq] at h4dvd
    have h2dvd_odd : 2 ∣ m * r * ((2 * r - 1) * ((2 * r) ^ 2 - 3 * (2 * r) + 3)) := by
      rcases h4dvd with ⟨c, hc⟩; exact ⟨c, by linarith⟩
    have hprod_odd : Odd (m * r * ((2 * r - 1) * ((2 * r) ^ 2 - 3 * (2 * r) + 3))) :=
      (hoddm.mul hoddr).mul (hq_eq ▸ hlam_odd)
    exact absurd (Nat.even_iff.mpr (Nat.dvd_iff_mod_eq_zero.mp h2dvd_odd))
      (Nat.not_even_iff_odd.mpr hprod_odd)
  rcases heven_m with ⟨k, rfl⟩
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  omega

/-- When `4 ∣ q` fails (`¬ 4 ∣ q`), the Type 2 biaffine plane graph $\mathcal{B}_q$ (`q ≥ 3`) is
unconditionally an extremal $\mathrm{egr}(2 q^2 - 2, q, 6, (q - 1)(q^2 - 3 q + 3))$ graph among
all graphs. -/
theorem isExtremalEGR_biaffineGraph_type2_of_not_four_dvd {p₀ : P} {ℓ₀ : L}
    [Fintype (BiaffinePoint P L p₀ ℓ₀ ⊕ BiaffineLine P L p₀ ℓ₀)]
    [DecidableRel (biaffineGraph P L p₀ ℓ₀).Adj]
    (hq : 3 ≤ Configuration.ProjectivePlane.order P L)
    (h4 : ¬ 4 ∣ Configuration.ProjectivePlane.order P L) (hninc : p₀ ∉ ℓ₀) :
    IsExtremalEGR (biaffineGraph P L p₀ ℓ₀)
      (2 * Configuration.ProjectivePlane.order P L ^ 2 - 2)
      (Configuration.ProjectivePlane.order P L) 6
      ((Configuration.ProjectivePlane.order P L - 1) *
        (Configuration.ProjectivePlane.order P L ^ 2 -
          3 * Configuration.ProjectivePlane.order P L + 3)) :=
  IsExtremalEGR.of_le_of_isEGR (isBipartiteEGR_biaffineGraph_type2 hq hninc).2
    fun _ hm ↦ dfjr_even_biaffine_type2_le_of_not_four_dvd hq h4 hm

end Type2Biaffine

/-! ### 5. Prime-Power Existence and Concrete Order-3 Benchmarks -/

section PrimePowerBiaffine

private lemma exists_projectivePlane_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L)
      (_ : Configuration.ProjectivePlane P L),
      Configuration.ProjectivePlane.order P L = q := by
  classical
  open scoped LinearAlgebra.Projectivization in
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let K : Type := GaloisField p k
  let P : Type := ℙ K (Fin 3 → K)
  let fP : Fintype P := Fintype.ofFinite P
  have hcardP : Fintype.card P = (p ^ k) ^ 2 + p ^ k + 1 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank K (Fin 3 → K) (Module.finrank_fin_fun K),
      GaloisField.card p k hk.ne', Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    ring
  have hord_eq : Configuration.ProjectivePlane.order P P = p ^ k := by
    have hcp := Configuration.ProjectivePlane.card_points (P := P) P
    rw [hcardP] at hcp
    by_cases hlt : Configuration.ProjectivePlane.order P P < p ^ k
    · have hsq : Configuration.ProjectivePlane.order P P ^ 2 ≤ (p ^ k) ^ 2 := by
        simpa [sq] using Nat.mul_le_mul hlt.le hlt.le
      omega
    · by_cases hgt : p ^ k < Configuration.ProjectivePlane.order P P
      · have hsq : (p ^ k) ^ 2 ≤ Configuration.ProjectivePlane.order P P ^ 2 := by
          simpa [sq] using Nat.mul_le_mul hgt.le hgt.le
        omega
      · omega
  exact ⟨P, P, fP, fP, inferInstance, inferInstance, hord_eq⟩

/-- For every prime power `q ≥ 3`, there exists a bipartite
$\mathrm{egr}(2 q^2, q, 6, (q - 1)^2 (q - 2))$ graph, and
$n_2(q, 6, (q - 1)^2 (q - 2)) = 2 q^2$. -/
theorem exists_extremalBipartiteEGR_biaffine_type1 {q : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q) :
    ExistsBipartiteEGR (2 * q ^ 2) q 6 ((q - 1) ^ 2 * (q - 2)) ∧
      extremalBipartiteOrder q 6 ((q - 1) ^ 2 * (q - 2)) = 2 * q ^ 2 := by
  classical
  obtain ⟨P, L, _, _, _, _, hord⟩ := exists_projectivePlane_of_isPrimePow hq_pp
  obtain ⟨_, p₂, _, _, l₂, _, _, _, _, hinc, -⟩ :=
    Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  let _ : Fintype (BiaffinePoint P L p₂ l₂ ⊕ BiaffineLine P L p₂ l₂) := Fintype.ofFinite _
  let _ : DecidableRel (biaffineGraph P L p₂ l₂).Adj := Classical.decRel _
  have hb := isBipartiteEGR_biaffineGraph_type1 (p₀ := p₂) (ℓ₀ := l₂) (hord ▸ hq) hinc
  rw [hord] at hb
  have hext := extremalBipartiteOrder_biaffine_type1 (p₀ := p₂) (ℓ₀ := l₂) (hord ▸ hq) hinc
  rw [hord] at hext
  exact ⟨hb.existsBipartiteEGR, hext⟩

/-- For every odd prime power `q ≥ 3`, there exists an extremal
$\mathrm{egr}(2 q^2, q, 6, (q - 1)^2 (q - 2))$ graph, and
$n(q, 6, (q - 1)^2 (q - 2)) = 2 q^2$. -/
theorem exists_extremalEGR_biaffine_type1_of_odd {q : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q)
    (hodd : Odd q) :
    ExistsEGR (2 * q ^ 2) q 6 ((q - 1) ^ 2 * (q - 2)) ∧
      extremalOrder q 6 ((q - 1) ^ 2 * (q - 2)) = 2 * q ^ 2 := by
  classical
  obtain ⟨P, L, _, _, _, _, hord⟩ := exists_projectivePlane_of_isPrimePow hq_pp
  obtain ⟨_, p₂, _, _, l₂, _, _, _, _, hinc, -⟩ :=
    Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  let _ : Fintype (BiaffinePoint P L p₂ l₂ ⊕ BiaffineLine P L p₂ l₂) := Fintype.ofFinite _
  let _ : DecidableRel (biaffineGraph P L p₂ l₂).Adj := Classical.decRel _
  have hext := isExtremalEGR_biaffineGraph_type1_of_odd (p₀ := p₂) (ℓ₀ := l₂)
    (hord ▸ hq) (hord ▸ hodd) hinc
  rw [hord] at hext
  exact ⟨hext.1.existsEGR, hext.extremalOrder_eq⟩

/-- For every prime power `q ≥ 3`, there exists a bipartite
$\mathrm{egr}(2 q^2 - 2, q, 6, (q - 1)(q^2 - 3 q + 3))$ graph, and
$n_2(q, 6, (q - 1)(q^2 - 3 q + 3)) = 2 q^2 - 2$. -/
theorem exists_extremalBipartiteEGR_biaffine_type2 {q : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q) :
    ExistsBipartiteEGR (2 * q ^ 2 - 2) q 6 ((q - 1) * (q ^ 2 - 3 * q + 3)) ∧
      extremalBipartiteOrder q 6 ((q - 1) * (q ^ 2 - 3 * q + 3)) = 2 * q ^ 2 - 2 := by
  classical
  obtain ⟨P, L, _, _, _, _, hord⟩ := exists_projectivePlane_of_isPrimePow hq_pp
  obtain ⟨p₁, _, _, _, l₂, _, hninc, -⟩ :=
    Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  let _ : Fintype (BiaffinePoint P L p₁ l₂ ⊕ BiaffineLine P L p₁ l₂) := Fintype.ofFinite _
  let _ : DecidableRel (biaffineGraph P L p₁ l₂).Adj := Classical.decRel _
  have hb := isBipartiteEGR_biaffineGraph_type2 (p₀ := p₁) (ℓ₀ := l₂) (hord ▸ hq) hninc
  rw [hord] at hb
  have hext := extremalBipartiteOrder_biaffine_type2 (p₀ := p₁) (ℓ₀ := l₂) (hord ▸ hq) hninc
  rw [hord] at hext
  exact ⟨hb.existsBipartiteEGR, hext⟩

/-- For every prime power `q ≥ 3` not divisible by `4`, there exists an extremal
$\mathrm{egr}(2 q^2 - 2, q, 6, (q - 1)(q^2 - 3 q + 3))$ graph, and
$n(q, 6, (q - 1)(q^2 - 3 q + 3)) = 2 q^2 - 2$. -/
theorem exists_extremalEGR_biaffine_type2_of_not_four_dvd {q : ℕ} (hq_pp : IsPrimePow q)
    (hq : 3 ≤ q) (h4 : ¬ 4 ∣ q) :
    ExistsEGR (2 * q ^ 2 - 2) q 6 ((q - 1) * (q ^ 2 - 3 * q + 3)) ∧
      extremalOrder q 6 ((q - 1) * (q ^ 2 - 3 * q + 3)) = 2 * q ^ 2 - 2 := by
  classical
  obtain ⟨P, L, _, _, _, _, hord⟩ := exists_projectivePlane_of_isPrimePow hq_pp
  obtain ⟨p₁, _, _, _, l₂, _, hninc, -⟩ :=
    Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  let _ : Fintype (BiaffinePoint P L p₁ l₂ ⊕ BiaffineLine P L p₁ l₂) := Fintype.ofFinite _
  let _ : DecidableRel (biaffineGraph P L p₁ l₂).Adj := Classical.decRel _
  have hext := isExtremalEGR_biaffineGraph_type2_of_not_four_dvd (p₀ := p₁) (ℓ₀ := l₂)
    (hord ▸ hq) (hord ▸ h4) hninc
  rw [hord] at hext
  exact ⟨hext.1.existsEGR, hext.extremalOrder_eq⟩

/-- Concrete order-`3` benchmark for Type 1 biaffine extremality:
$n_2(3, 6, 4) = n(3, 6, 4) = 18$. -/
theorem extremalOrder_biaffine_type1_three :
    ExistsBipartiteEGR 18 3 6 4 ∧
      extremalBipartiteOrder 3 6 4 = 18 ∧
      extremalOrder 3 6 4 = 18 := by
  have h1 := exists_extremalBipartiteEGR_biaffine_type1 (Nat.Prime.isPrimePow (by decide)) le_rfl
  have h2 := exists_extremalEGR_biaffine_type1_of_odd (Nat.Prime.isPrimePow (by decide)) le_rfl
    (by decide)
  exact ⟨h1.1, h1.2, h2.2⟩

/-- Concrete order-`3` benchmark for Type 2 biaffine extremality:
$n_2(3, 6, 6) = n(3, 6, 6) = 16$. -/
theorem extremalOrder_biaffine_type2_three :
    ExistsBipartiteEGR 16 3 6 6 ∧
      extremalBipartiteOrder 3 6 6 = 16 ∧
      extremalOrder 3 6 6 = 16 := by
  have h1 := exists_extremalBipartiteEGR_biaffine_type2 (Nat.Prime.isPrimePow (by decide)) le_rfl
  have h2 := exists_extremalEGR_biaffine_type2_of_not_four_dvd (Nat.Prime.isPrimePow (by decide))
    le_rfl (by decide)
  exact ⟨h1.1, h1.2, h2.2⟩

end PrimePowerBiaffine

end Papers.arxiv_2305_17014
