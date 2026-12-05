module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov,
   "Classification of Frobenius algebra structures on two-dimensional vector space over any base
   field", arXiv:2308.05246, https://arxiv.org/abs/2308.05246. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2308_05246.AssocAut
public import Papers.arxiv_2308_05246.BilinearOrbits
public import Papers.arxiv_2308_05246.CanonicalModels
public import Papers.arxiv_2308_05246.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fixed-Algebra Congruence Orbits of Nondegenerate Bilinear Forms

Fixed-algebra congruence orbit classifications `AlgPairOrbit M S T` for every canonical
two-dimensional associative algebra model `M` equipped with an invertible `2 × 2` bilinear-form
matrix across all characteristics, together with concrete counterexamples over `ℚ`, `ZMod 2`,
`GF4`, and `ZMod 3` for `arXiv:2308.05246`, proved under standard Lean axioms.

## Main declarations

- Characteristic-independent and `char(F) ≠ 2` pair orbits: `exists_algPairOrbit_algA3_100`,
  `algPairOrbit_algA3_100_iff`, `exists_algPairOrbit_algA3_101`, `algPairOrbit_algA3_101_iff`,
  `exists_algPairOrbit_algA3_half00`, `algPairOrbit_algA3_half00_iff`,
  `exists_algPairOrbit_algA3_half_0_half`, `algPairOrbit_algA3_half_0_half_iff`,
  `exists_algPairOrbit_algA3_half_a4_half_ne_zero`, `algPairOrbit_algA3_half_a4_half_ne_zero_iff`,
  `exists_algPairOrbit_algA13`, `algPairOrbit_algA13_iff`.
- Characteristic `2` pair orbits: `exists_algPairOrbit_algA4_2`, `algPairOrbit_algA4_2_iff`,
  `exists_algPairOrbit_algA6_2`, `algPairOrbit_algA6_2_iff`, `exists_algPairOrbit_algA11_2_zero`,
  `algPairOrbit_algA11_2_zero_iff`, `exists_algPairOrbit_algA11_2_sq`,
  `algPairOrbit_algA11_2_sq_iff`, `algPairOrbit_algA11_2_nonsquare_iff`.
- Characteristic `3` pair orbits: `exists_algPairOrbit_algA3_3_200`,
  `algPairOrbit_algA3_3_200_iff`, `exists_algPairOrbit_algA3_3_2_0_2`,
  `algPairOrbit_algA3_3_2_0_2_iff`, `exists_algPairOrbit_algA3_3_2a42_ne_zero`,
  `algPairOrbit_algA3_3_2a42_ne_zero_iff`.
- Source discrepancy counterexamples: `l1_item17_overlap_rat`, `l2_a12_overlap_zmod2`,
  `l2_a6_overlap_zmod2`, `l2_a4_missed_gf4`, `l2_a11_erratum_gf4`, `l3_a3_200_overlap_zmod3`,
  `l3_a3_202_overlap_zmod3`, `l3_a3_2a42_erratum_zmod3`.

## Source correspondence and errata

- `main.tex` Section 3, Lemmas `\ref{L1}`, `\ref{L2}`, and
  `\ref{L3}`: repaired fixed-algebra pair classifications and finite-field / rational witnesses
  documenting overlaps, omitted orbits, and invalid equivalence claims in the source lists.
-/

public section

namespace Papers.arxiv_2308_05246

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

/-! ### Characteristic-independent and `char(F) ≠ 2` pair orbits -/

section CharNeTwoOrbits

variable {F : Type*} [Field F]

/-- Every invertible `2 × 2` matrix over `F` lies in the `A_3(1, 0, 0)` pair-congruence orbit of
a `G1Form` representative (also covering `A_{3,2}(1, 0, 0)` and `A_{3,3}(1, 0, 0)`). -/
theorem exists_algPairOrbit_algA3_100 {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G1Form F, AlgPairOrbit (algA3_100 F) S r.toMatrix := by
  simp_rw [algPairOrbit_iff_of_autSubgroup mem_autSubgroup_algA3_100_iff]
  exact exists_bilinOrbitEquiv_g1 hS

/-- Exact `A_3(1, 0, 0)` pair-congruence orbit characterization on `G1Form` representatives. -/
theorem algPairOrbit_algA3_100_iff (r₁ r₂ : G1Form F) :
    AlgPairOrbit (algA3_100 F) r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  rw [algPairOrbit_iff_of_autSubgroup mem_autSubgroup_algA3_100_iff, bilinOrbitEquiv_g1_iff]

/-- Every invertible `2 × 2` matrix over `F` lies in the `A_3(1, 0, 1)` pair-congruence orbit of
a `G2Form` representative (also covering `A_{3,2}(1, 0, 1)` and `A_{3,3}(1, 0, 1)`). -/
theorem exists_algPairOrbit_algA3_101 {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G2Form F, AlgPairOrbit (algA3_101 F) S r.toMatrix := by
  simp_rw [algPairOrbit_iff_of_autSubgroup mem_autSubgroup_algA3_101_iff]
  exact exists_bilinOrbitEquiv_g2 hS

/-- Exact `A_3(1, 0, 1)` pair-congruence orbit characterization on `G2Form` representatives. -/
theorem algPairOrbit_algA3_101_iff (r₁ r₂ : G2Form F) :
    AlgPairOrbit (algA3_101 F) r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  rw [algPairOrbit_iff_of_autSubgroup mem_autSubgroup_algA3_101_iff, bilinOrbitEquiv_g2_iff]

/-- In characteristic `≠ 2`, every invertible `2 × 2` matrix over `F` lies in the
`A_3(1/2, 0, 0)` pair-congruence orbit of a `G2Form` representative. -/
theorem exists_algPairOrbit_algA3_half00 (h2 : (2 : F) ≠ 0) {S : Matrix (Fin 2) (Fin 2) F}
    (hS : S.det ≠ 0) :
    ∃ r : G2Form F, AlgPairOrbit (algA3_half00 F) S r.toMatrix := by
  simp_rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_half00_iff h2)]
  exact exists_bilinOrbitEquiv_g2 hS

/-- In characteristic `≠ 2`, exact `A_3(1/2, 0, 0)` pair-congruence orbit characterization on
`G2Form` representatives. -/
theorem algPairOrbit_algA3_half00_iff (h2 : (2 : F) ≠ 0) (r₁ r₂ : G2Form F) :
    AlgPairOrbit (algA3_half00 F) r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_half00_iff h2),
    bilinOrbitEquiv_g2_iff]

/-- In characteristic `≠ 2`, every invertible `2 × 2` matrix over `F` lies in the
`A_3(1/2, 0, 1/2)` pair-congruence orbit of a `G1Form` representative. -/
theorem exists_algPairOrbit_algA3_half_0_half (h2 : (2 : F) ≠ 0) {S : Matrix (Fin 2) (Fin 2) F}
    (hS : S.det ≠ 0) :
    ∃ r : G1Form F, AlgPairOrbit (algA3_half_a4_half (0 : F)) S r.toMatrix := by
  simp_rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_half_0_half_iff h2)]
  exact exists_bilinOrbitEquiv_g1 hS

/-- In characteristic `≠ 2`, exact `A_3(1/2, 0, 1/2)` pair-congruence orbit characterization on
`G1Form` representatives. -/
theorem algPairOrbit_algA3_half_0_half_iff (h2 : (2 : F) ≠ 0) (r₁ r₂ : G1Form F) :
    AlgPairOrbit (algA3_half_a4_half (0 : F)) r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_half_0_half_iff h2),
    bilinOrbitEquiv_g1_iff]

/-- In characteristic `≠ 2` with `α₄ ≠ 0`, every invertible `2 × 2` matrix over `F` lies in the
`A_3(1/2, α₄, 1/2)` pair-congruence orbit of a `G8Form` representative. -/
theorem exists_algPairOrbit_algA3_half_a4_half_ne_zero (h2 : (2 : F) ≠ 0) {α₄ : F}
    (hα₄ : α₄ ≠ 0) {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G8Form F, AlgPairOrbit (algA3_half_a4_half α₄) S r.toMatrix := by
  simp_rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_half_a4_half_iff h2 hα₄)]
  exact exists_bilinOrbitEquiv_g8 hS

/-- In characteristic `≠ 2` with `α₄ ≠ 0`, exact `A_3(1/2, α₄, 1/2)` pair-congruence orbit
characterization on `G8Form` representatives. -/
theorem algPairOrbit_algA3_half_a4_half_ne_zero_iff (h2 : (2 : F) ≠ 0) {α₄ : F}
    (hα₄ : α₄ ≠ 0) (r₁ r₂ : G8Form F) :
    AlgPairOrbit (algA3_half_a4_half α₄) r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_half_a4_half_iff h2 hα₄),
    bilinOrbitEquiv_g8_iff]

/-- Every invertible `2 × 2` matrix over `F` lies in the `A_{13}` pair-congruence orbit of a
`G4Form` representative (also covering `A_{12,2}` and `A_{13,3}`, with `b + c ≠ 0` on type 2). -/
theorem exists_algPairOrbit_algA13 {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G4Form F, AlgPairOrbit (algA13 F) S r.toMatrix := by
  simp_rw [algPairOrbit_iff_of_autSubgroup mem_autSubgroup_algA13_iff]
  exact exists_bilinOrbitEquiv_g4 hS

/-- Exact `A_{13}` pair-congruence orbit characterization on `G4Form` representatives. -/
theorem algPairOrbit_algA13_iff (r₁ r₂ : G4Form F) :
    AlgPairOrbit (algA13 F) r₁.toMatrix r₂.toMatrix ↔ G4Form.SameOrbit r₁ r₂ := by
  rw [algPairOrbit_iff_of_autSubgroup mem_autSubgroup_algA13_iff, bilinOrbitEquiv_g4_iff]

end CharNeTwoOrbits

/-! ### Characteristic `2` pair orbits -/

section CharTwoOrbits

variable {F : Type*} [Field F]

/-- In characteristic `2`, every invertible `2 × 2` matrix over `F` lies in the
`A_{4,2}(1, β₁, 0)` pair-congruence orbit of an `A42Form` representative. -/
theorem exists_algPairOrbit_algA4_2 (h2 : (2 : F) = 0) (β₁ : F)
    {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : A42Form F, AlgPairOrbit (algA4_2 β₁) S r.toMatrix := by
  simp_rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA4_2_iff h2 β₁)]
  exact exists_bilinOrbitEquiv_a42 hS

/-- In characteristic `2`, exact `A_{4,2}(1, β₁, 0)` pair-congruence orbit characterization on
`A42Form` representatives. -/
theorem algPairOrbit_algA4_2_iff (h2 : (2 : F) = 0) (β₁ : F) (r₁ r₂ : A42Form F) :
    AlgPairOrbit (algA4_2 β₁) r₁.toMatrix r₂.toMatrix ↔ A42Form.SameOrbit r₁ r₂ := by
  rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA4_2_iff h2 β₁),
    bilinOrbitEquiv_a42_iff]

/-- Every invertible `2 × 2` matrix over `F` lies in the `A_{6,2}(1, 0)` pair-congruence orbit
of a `G2Form` representative. -/
theorem exists_algPairOrbit_algA6_2 {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G2Form F, AlgPairOrbit (algA6_2 F) S r.toMatrix := by
  simp_rw [algPairOrbit_iff_of_autSubgroup mem_autSubgroup_algA6_2_iff]
  exact exists_bilinOrbitEquiv_g2 hS

/-- Exact `A_{6,2}(1, 0)` pair-congruence orbit characterization on `G2Form` representatives. -/
theorem algPairOrbit_algA6_2_iff (r₁ r₂ : G2Form F) :
    AlgPairOrbit (algA6_2 F) r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  rw [algPairOrbit_iff_of_autSubgroup mem_autSubgroup_algA6_2_iff, bilinOrbitEquiv_g2_iff]

/-- In characteristic `2`, every invertible `2 × 2` matrix over `F` lies in the `A_{11,2}(0)`
pair-congruence orbit of a `G6ZeroForm` representative. -/
theorem exists_algPairOrbit_algA11_2_zero (h2 : (2 : F) = 0) {S : Matrix (Fin 2) (Fin 2) F}
    (hS : S.det ≠ 0) :
    ∃ r : G6ZeroForm F, AlgPairOrbit (algA11_2 (0 : F)) S r.toMatrix := by
  have hAut (g : GL (Fin 2) F) : g ∈ autSubgroup (algA11_2 (0 : F)) ↔ isInG6 0 g :=
    (mem_autSubgroup_algA11_2_iff h2 0 g).trans (isInAutA11_2_eq_zero_iff rfl g)
  simp_rw [algPairOrbit_iff_of_autSubgroup hAut]
  exact exists_bilinOrbitEquiv_g6_zero hS

/-- In characteristic `2`, exact `A_{11,2}(0)` pair-congruence orbit characterization on
`G6ZeroForm` representatives. -/
theorem algPairOrbit_algA11_2_zero_iff (h2 : (2 : F) = 0) (r₁ r₂ : G6ZeroForm F) :
    AlgPairOrbit (algA11_2 (0 : F)) r₁.toMatrix r₂.toMatrix ↔ G6ZeroForm.SameOrbit r₁ r₂ := by
  have hAut (g : GL (Fin 2) F) : g ∈ autSubgroup (algA11_2 (0 : F)) ↔ isInG6 0 g :=
    (mem_autSubgroup_algA11_2_iff h2 0 g).trans (isInAutA11_2_eq_zero_iff rfl g)
  rw [algPairOrbit_iff_of_autSubgroup hAut, bilinOrbitEquiv_g6_zero_iff]

/-- In characteristic `2`, when `β₁ = γ ^ 2` with `γ ≠ 0`, every invertible `2 × 2` matrix over
`F` lies in the `A_{11,2}(β₁)` pair-congruence orbit of a `G6Form γ` representative. -/
theorem exists_algPairOrbit_algA11_2_sq (h2 : (2 : F) = 0) {β₁ γ : F} (hγ0 : γ ≠ 0)
    (hγ : γ ^ 2 = β₁) {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G6Form γ, AlgPairOrbit (algA11_2 β₁) S r.toMatrix := by
  have hAut (g : GL (Fin 2) F) : g ∈ autSubgroup (algA11_2 β₁) ↔ isInG6 γ g :=
    (mem_autSubgroup_algA11_2_iff h2 β₁ g).trans (isInAutA11_2_sq_iff h2 hγ g)
  simp_rw [algPairOrbit_iff_of_autSubgroup hAut]
  exact exists_bilinOrbitEquiv_g6 hγ0 hS

/-- In characteristic `2`, when `β₁ = γ ^ 2` with `γ ≠ 0`, exact `A_{11,2}(β₁)` pair-congruence
orbit characterization on `G6Form γ` representatives. -/
theorem algPairOrbit_algA11_2_sq_iff (h2 : (2 : F) = 0) {β₁ γ : F} (hγ0 : γ ≠ 0)
    (hγ : γ ^ 2 = β₁) (r₁ r₂ : G6Form γ) :
    AlgPairOrbit (algA11_2 β₁) r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  have hAut (g : GL (Fin 2) F) : g ∈ autSubgroup (algA11_2 β₁) ↔ isInG6 γ g :=
    (mem_autSubgroup_algA11_2_iff h2 β₁ g).trans (isInAutA11_2_sq_iff h2 hγ g)
  rw [algPairOrbit_iff_of_autSubgroup hAut, bilinOrbitEquiv_g6_iff h2 hγ0]

/-- In characteristic `2`, when `β₁` is not a square in `F`, the `A_{11,2}(β₁)` pair-congruence
orbit of every `2 × 2` matrix is a singleton. -/
theorem algPairOrbit_algA11_2_nonsquare_iff (h2 : (2 : F) = 0) {β₁ : F}
    (hns : ¬ ∃ γ : F, γ ^ 2 = β₁) (S T : Matrix (Fin 2) (Fin 2) F) :
    AlgPairOrbit (algA11_2 β₁) S T ↔ T = S := by
  have hAut (g : GL (Fin 2) F) : g ∈ autSubgroup (algA11_2 β₁) ↔ g = 1 :=
    (mem_autSubgroup_algA11_2_iff h2 β₁ g).trans (isInAutA11_2_nonsquare_iff hns g)
  rw [algPairOrbit_iff_of_autSubgroup hAut, bilinOrbitEquiv_iff]
  exact ⟨fun ⟨g, hg, hT⟩ ↦ by subst hg; simpa using hT, fun hT ↦ ⟨1, rfl, by simp [hT]⟩⟩

end CharTwoOrbits

/-! ### Characteristic `3` pair orbits -/

section CharThreeOrbits

variable {F : Type*} [Field F]

/-- In characteristic `3`, every invertible `2 × 2` matrix over `F` lies in the
`A_{3,3}(2, 0, 0)` pair-congruence orbit of a `G2Form` representative. -/
theorem exists_algPairOrbit_algA3_3_200 (h3 : (3 : F) = 0) {S : Matrix (Fin 2) (Fin 2) F}
    (hS : S.det ≠ 0) :
    ∃ r : G2Form F, AlgPairOrbit (algA3_3_200 F) S r.toMatrix := by
  simp_rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_3_200_iff h3)]
  exact exists_bilinOrbitEquiv_g2 hS

/-- In characteristic `3`, exact `A_{3,3}(2, 0, 0)` pair-congruence orbit characterization on
`G2Form` representatives. -/
theorem algPairOrbit_algA3_3_200_iff (h3 : (3 : F) = 0) (r₁ r₂ : G2Form F) :
    AlgPairOrbit (algA3_3_200 F) r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_3_200_iff h3),
    bilinOrbitEquiv_g2_iff]

/-- In characteristic `3`, every invertible `2 × 2` matrix over `F` lies in the
`A_{3,3}(2, 0, 2)` pair-congruence orbit of a `G1Form` representative. -/
theorem exists_algPairOrbit_algA3_3_2_0_2 (h3 : (3 : F) = 0) {S : Matrix (Fin 2) (Fin 2) F}
    (hS : S.det ≠ 0) :
    ∃ r : G1Form F, AlgPairOrbit (algA3_3_2a42 (0 : F)) S r.toMatrix := by
  simp_rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_3_2_0_2_iff h3)]
  exact exists_bilinOrbitEquiv_g1 hS

/-- In characteristic `3`, exact `A_{3,3}(2, 0, 2)` pair-congruence orbit characterization on
`G1Form` representatives. -/
theorem algPairOrbit_algA3_3_2_0_2_iff (h3 : (3 : F) = 0) (r₁ r₂ : G1Form F) :
    AlgPairOrbit (algA3_3_2a42 (0 : F)) r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_3_2_0_2_iff h3),
    bilinOrbitEquiv_g1_iff]

/-- In characteristic `3` with `α₄ ≠ 0`, every invertible `2 × 2` matrix over `F` lies in the
`A_{3,3}(2, α₄, 2)` pair-congruence orbit of a `G8Form` representative. -/
theorem exists_algPairOrbit_algA3_3_2a42_ne_zero (h3 : (3 : F) = 0) {α₄ : F} (hα₄ : α₄ ≠ 0)
    {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G8Form F, AlgPairOrbit (algA3_3_2a42 α₄) S r.toMatrix := by
  simp_rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_3_2a42_iff h3 hα₄)]
  exact exists_bilinOrbitEquiv_g8 hS

/-- In characteristic `3` with `α₄ ≠ 0`, exact `A_{3,3}(2, α₄, 2)` pair-congruence orbit
characterization on `G8Form` representatives. -/
theorem algPairOrbit_algA3_3_2a42_ne_zero_iff (h3 : (3 : F) = 0) {α₄ : F} (hα₄ : α₄ ≠ 0)
    (r₁ r₂ : G8Form F) :
    AlgPairOrbit (algA3_3_2a42 α₄) r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_3_2a42_iff h3 hα₄),
    bilinOrbitEquiv_g8_iff]

end CharThreeOrbits

/-! ### Source discrepancy counterexamples over `ℚ`, `ZMod 2`, `GF4`, and `ZMod 3` -/

section ErrataCounterexamples

/-- Over `ℚ`, `[[0, 1], [-1, 0]]` is invertible and satisfies the unguarded off-diagonal
conditions `S 0 1 * S 1 0 ≠ 0`, `S 0 0 = 0`, `S 1 1 = 0` while simultaneously belonging to the
skew family `[[a, b], [-b, 0]]` with `b ^ 2 ≠ 0`. -/
theorem l1_item17_overlap_rat :
    let S : Matrix (Fin 2) (Fin 2) ℚ := mat2 0 1 (-1) 0
    S.det ≠ 0 ∧ S 0 1 * S 1 0 ≠ 0 ∧ S 0 0 = 0 ∧ S 1 1 = 0 ∧
      ∃ a b : ℚ, b ^ 2 ≠ 0 ∧ S = mat2 a b (-b) 0 := by
  refine ⟨by rw [mat2_det]; norm_num, by simp, mat2_0_0 _ _ _ _, mat2_1_1 _ _ _ _,
    0, 1, by norm_num, rfl⟩

/-- Over `ZMod 2`, `[[0, 1], [1, 0]]` is invertible and simultaneously belongs to both the
unguarded off-diagonal family `[[0, b], [c, 0]]` (`b * c ≠ 0`) and the skew family
`[[a, b], [-b, 0]]` (`b ^ 2 ≠ 0`) on `A_{12,2}`. -/
theorem l2_a12_overlap_zmod2 :
    let S : Matrix (Fin 2) (Fin 2) (ZMod 2) := mat2 0 1 1 0
    S.det ≠ 0 ∧ (∃ b c : ZMod 2, b * c ≠ 0 ∧ S = mat2 0 b c 0) ∧
      (∃ a b : ZMod 2, b ^ 2 ≠ 0 ∧ S = mat2 a b (-b) 0) := by
  refine ⟨by rw [mat2_det]; decide, ⟨1, 1, by decide, rfl⟩, ⟨0, 1, by decide, ?_⟩⟩
  rw [mat2_eq_iff]; decide

/-- Over `ZMod 2`, `[[0, 1], [1, 1]]` and `[[1, 0], [0, 1]]` are distinct invertible matrices
lying in the same congruence orbit on `A_{6,2}(1, 0)`. -/
theorem l2_a6_overlap_zmod2 :
    let S₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := mat2 0 1 1 1
    let S₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := mat2 1 0 0 1
    S₁ ≠ S₂ ∧ S₁.det ≠ 0 ∧ S₂.det ≠ 0 ∧ AlgPairOrbit (algA6_2 (ZMod 2)) S₁ S₂ := by
  refine ⟨by rw [ne_eq, mat2_eq_iff]; decide, by rw [mat2_det]; decide,
    by rw [mat2_det]; decide, ?_⟩
  rw [algPairOrbit_iff_of_autSubgroup mem_autSubgroup_algA6_2_iff, bilinOrbitEquiv_iff]
  let g : GL (Fin 2) (ZMod 2) := gl2Mk 1 0 1 1 one_ne_zero
  refine ⟨g, (isInG2_iff g).mpr ⟨gl2Mk_0_0 _ _ _ _ _, gl2Mk_0_1 _ _ _ _ _⟩, ?_⟩
  rw [congMat_gl_lower g (gl2Mk_0_1 _ _ _ _ _), mat2_eq_iff]
  simp only [g, gl2Mk_0_0, gl2Mk_1_0, gl2Mk_1_1, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1]; decide

private theorem a42_orbit_entries {β₁ : GF4} {S T : Matrix (Fin 2) (Fin 2) GF4}
    (h : AlgPairOrbit (algA4_2 β₁) S T) :
    ∃ c : GF4, (c = 0 ∨ c = 1) ∧
      T 0 0 = S 0 0 + c * (S 0 1 + S 1 0) + c ^ 2 * S 1 1 ∧
      T 0 1 = S 0 1 + c * S 1 1 ∧ T 1 0 = S 1 0 + c * S 1 1 ∧ T 1 1 = S 1 1 := by
  rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA4_2_iff gf4_two_eq_zero β₁),
    bilinOrbitEquiv_iff] at h
  rcases h with ⟨g, hg, heq⟩; rcases (isInAutA4_2_iff g).mp hg with ⟨ha, hb, hsq, hd⟩
  have hc : g 1 0 = 0 ∨ g 1 0 = 1 :=
    (mul_eq_zero.mp (show g 1 0 * (g 1 0 - 1) = 0 by linear_combination hsq)).imp id
      sub_eq_zero.mp
  rw [congMat_gl_lower_iff hb] at heq
  exact ⟨g 1 0, hc, by rw [heq.1, ha]; ring, by rw [heq.2.1, ha, hd]; ring,
    by rw [heq.2.2.1, ha, hd]; ring, by rw [heq.2.2.2, hd]; ring⟩

/-- Over `GF(4)` (`t = gf4Root`), `[[t, 0], [t, 1]]` on `A_{4,2}(1, 0, 0)` is invertible yet its
congruence orbit avoids `(T 0 1 = 0 ∧ T 1 0 = 1) ∨ (T 0 1 = 0 ∧ T 1 0 = 0) ∨ T 1 1 = 0`;
`[[1, 0], [0, 1]]` and `[[t^2, 0], [0, 1]]` lie in distinct `A_{4,2}(1, 0, 0)` orbits; and
`[[0, t], [1, 1]]` on `A_{4,2}(1, 1, 0)` is invertible yet its congruence orbit avoids
`T 0 1 = 0 ∨ T 1 1 = 0`. -/
theorem l2_a4_missed_gf4 :
    let t := gf4Root
    let S₀ : Matrix (Fin 2) (Fin 2) GF4 := mat2 t 0 t 1
    let S₁ : Matrix (Fin 2) (Fin 2) GF4 := mat2 0 t 1 1
    (S₀.det ≠ 0 ∧ ∀ T : Matrix (Fin 2) (Fin 2) GF4, AlgPairOrbit (algA4_2 (0 : GF4)) S₀ T →
        ¬ ((T 0 1 = 0 ∧ T 1 0 = 1) ∨ (T 0 1 = 0 ∧ T 1 0 = 0) ∨ T 1 1 = 0)) ∧
      ¬ AlgPairOrbit (algA4_2 (0 : GF4)) (mat2 1 0 0 1) (mat2 (t ^ 2) 0 0 1) ∧
      (S₁.det ≠ 0 ∧ ∀ T : Matrix (Fin 2) (Fin 2) GF4, AlgPairOrbit (algA4_2 (1 : GF4)) S₁ T →
        ¬ (T 0 1 = 0 ∨ T 1 1 = 0)) := by
  refine ⟨⟨by simpa [mat2_det] using gf4Root_ne_zero, fun T hT hbad ↦ ?_⟩, fun h ↦ ?_,
    ⟨by simpa [mat2_det] using gf4Root_ne_zero, fun T hT hbad ↦ ?_⟩⟩
  · obtain ⟨c, -, -, h01, h10, h11⟩ := a42_orbit_entries hT
    simp only [mat2_0_1, mat2_1_0, mat2_1_1, zero_add, mul_one] at h01 h10 h11
    rcases hbad with ⟨hb0, hc1⟩ | ⟨hb0, hc0⟩ | hd0
    · rw [h01] at hb0; rw [hb0, add_zero] at h10; exact gf4Root_ne_one (h10.symm.trans hc1)
    · rw [h01] at hb0; rw [hb0, add_zero] at h10; exact gf4Root_ne_zero (h10.symm.trans hc0)
    · exact one_ne_zero (h11.symm.trans hd0)
  · obtain ⟨c, -, h00, h01, -, -⟩ := a42_orbit_entries h
    simp only [mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, zero_add, mul_one] at h00 h01
    rw [← h01] at h00
    exact gf4Root_ne_zero (by linear_combination gf4Root_sq - h00 - gf4_two_eq_zero)
  · obtain ⟨c, rfl | rfl, -, h01, -, h11⟩ := a42_orbit_entries hT <;>
      simp only [mat2_0_1, mat2_1_1, zero_mul, one_mul, add_zero] at h01 h11
    · exact hbad.elim (fun h0 ↦ gf4Root_ne_zero (h01.symm.trans h0))
        (fun h0 ↦ one_ne_zero (h11.symm.trans h0))
    · exact hbad.elim (fun h0 ↦ gf4Root_ne_one
        (by linear_combination (h01.symm.trans h0) - gf4_two_eq_zero))
        (fun h0 ↦ one_ne_zero (h11.symm.trans h0))

/-- Over `GF(4)` (`β₁ = gf4Root`), `[[1, β₁], [β₁, 1]]` and `[[β₁, β₁], [β₁, 1]]` are invertible
yet lie in distinct `A_{11,2}(β₁)` congruence orbits, while `[[1, β₁^2], [β₁^2, 1]]` is invertible
yet outside the `A_{11,2}(β₁)` congruence orbit of every `G6Form β₁` representative. -/
theorem l2_a11_erratum_gf4 :
    let β₁ := gf4Root
    let S₁ : Matrix (Fin 2) (Fin 2) GF4 := mat2 1 β₁ β₁ 1
    let S₂ : Matrix (Fin 2) (Fin 2) GF4 := mat2 β₁ β₁ β₁ 1
    let S : Matrix (Fin 2) (Fin 2) GF4 := mat2 1 (β₁ ^ 2) (β₁ ^ 2) 1
    (S₁.det ≠ 0 ∧ S₂.det ≠ 0 ∧ ¬ AlgPairOrbit (algA11_2 β₁) S₁ S₂) ∧
      (S.det ≠ 0 ∧ ∀ r : G6Form β₁, ¬ AlgPairOrbit (algA11_2 β₁) S r.toMatrix) := by
  have hγ : (gf4Root ^ 2) ^ 2 = gf4Root := by
    linear_combination gf4Root * (gf4Root - 1) * gf4Root_sq
  have hAut (g : GL (Fin 2) GF4) : g ∈ autSubgroup (algA11_2 gf4Root) ↔ isInG6 (gf4Root ^ 2) g :=
    (mem_autSubgroup_algA11_2_iff gf4_two_eq_zero gf4Root g).trans
      (isInAutA11_2_sq_iff gf4_two_eq_zero hγ g)
  refine ⟨⟨fun hz ↦ gf4Root_ne_zero
      (by rw [mat2_det] at hz; linear_combination hz + gf4Root_sq - gf4_two_eq_zero),
    fun hz ↦ one_ne_zero
      (by rw [mat2_det] at hz; linear_combination hz + gf4Root_sq - gf4Root * gf4_two_eq_zero),
    fun h ↦ ?_⟩, ⟨fun hz ↦ gf4Root_ne_one (sub_eq_zero.mp <| by
      rw [mat2_det] at hz; linear_combination -hz - gf4Root * (gf4Root - 1) * gf4Root_sq),
    fun r h ↦ ?_⟩⟩
  · rw [algPairOrbit_iff_of_autSubgroup hAut, bilinOrbitEquiv_iff] at h
    rcases h with ⟨g, hg, heq⟩; rcases (isInG6_iff _ g).mp hg with ⟨hb, hc, hd⟩
    rw [congMat_gl_lower_iff hb] at heq; rcases heq with ⟨h00, h01, -, -⟩
    simp only [mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, hc, hd, mul_one] at h00 h01
    have hp1 : g 0 0 = 1 := sub_eq_zero.mp (by linear_combination (g 0 0 - 1) * gf4Root_sq + h01)
    rw [hp1] at h00; exact gf4Root_ne_one (by linear_combination h00)
  · rw [algPairOrbit_iff_of_autSubgroup hAut, bilinOrbitEquiv_iff] at h
    rcases h with ⟨g, hg, heq⟩; rcases (isInG6_iff _ g).mp hg with ⟨hb, hc, hd⟩
    rw [congMat_gl_lower_iff hb] at heq; rcases heq with ⟨-, h01, h10, h11⟩
    simp only [mat2_0_1, mat2_1_0, mat2_1_1, hc, hd, one_pow, mul_one] at h01 h10 h11
    have hb2 : r.toMatrix 0 1 = gf4Root ^ 2 := by
      linear_combination h01 + (g 0 0 - 1) * gf4Root ^ 2 * gf4_two_eq_zero
    have hc2 : r.toMatrix 1 0 = gf4Root ^ 2 := by
      linear_combination h10 + (g 0 0 - 1) * gf4Root ^ 2 * gf4_two_eq_zero
    cases r with
    | type1 a c d _ =>
      simp only [G6Form.toMatrix_type1, mat2_0_1] at hb2
      exact pow_ne_zero 2 gf4Root_ne_zero hb2.symm
    | type2 a d _ =>
      simp only [G6Form.toMatrix_type2, mat2_1_0] at hc2
      exact pow_ne_zero 2 gf4Root_ne_zero hc2.symm
    | type3 a d _ =>
      simp only [G6Form.toMatrix_type3, mat2_0_1, mat2_1_1] at hb2 h11
      exact gf4Root_sq_ne (sub_eq_zero.mp
        (by linear_combination -hb2 - gf4Root * h11 - gf4Root * gf4_two_eq_zero))
    | type4 a c _ =>
      simp only [G6Form.toMatrix_type4, mat2_1_1] at h11; exact one_ne_zero h11.symm

/-- Over `ZMod 3`, `[[1, 2], [0, 1]]` is congruent to `[[1, 0], [1, 1]]` and `[[2, 2], [2, 1]]`
is congruent to `[[1, 0], [0, 1]]` on `A_{3,3}(2, 0, 0)`. -/
theorem l3_a3_200_overlap_zmod3 :
    let S₁ : Matrix (Fin 2) (Fin 2) (ZMod 3) := mat2 1 2 0 1
    let T₁ : Matrix (Fin 2) (Fin 2) (ZMod 3) := mat2 1 0 1 1
    let S₂ : Matrix (Fin 2) (Fin 2) (ZMod 3) := mat2 2 2 2 1
    let T₂ : Matrix (Fin 2) (Fin 2) (ZMod 3) := mat2 1 0 0 1
    S₁ ≠ T₁ ∧ S₁.det ≠ 0 ∧ AlgPairOrbit (algA3_3_200 (ZMod 3)) S₁ T₁ ∧
      S₂ ≠ T₂ ∧ S₂.det ≠ 0 ∧ AlgPairOrbit (algA3_3_200 (ZMod 3)) S₂ T₂ := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  let g : GL (Fin 2) (ZMod 3) := gl2Mk 1 0 1 1 one_ne_zero
  refine ⟨by rw [ne_eq, mat2_eq_iff]; decide, by rw [mat2_det]; decide, ?_,
    by rw [ne_eq, mat2_eq_iff]; decide, by rw [mat2_det]; decide, ?_⟩ <;>
  · rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_3_200_iff h3), bilinOrbitEquiv_iff]
    refine ⟨g, (isInG2_iff g).mpr ⟨gl2Mk_0_0 _ _ _ _ _, gl2Mk_0_1 _ _ _ _ _⟩, ?_⟩
    rw [congMat_gl_lower g (gl2Mk_0_1 _ _ _ _ _), mat2_eq_iff]
    simp only [g, gl2Mk_0_0, gl2Mk_1_0, gl2Mk_1_1, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1]; decide

/-- Over `ZMod 3`, `[[0, 1], [1, 0]]` and `[[0, 2], [2, 0]]` are distinct invertible matrices
lying in the same congruence orbit on `A_{3,3}(2, 0, 2)`. -/
theorem l3_a3_202_overlap_zmod3 :
    let S₁ : Matrix (Fin 2) (Fin 2) (ZMod 3) := mat2 0 1 1 0
    let S₂ : Matrix (Fin 2) (Fin 2) (ZMod 3) := mat2 0 2 2 0
    S₁ ≠ S₂ ∧ S₁.det ≠ 0 ∧ S₂.det ≠ 0 ∧ AlgPairOrbit (algA3_3_2a42 (0 : ZMod 3)) S₁ S₂ := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  let g : GL (Fin 2) (ZMod 3) := gl2Mk 1 0 0 2 (by decide)
  refine ⟨by rw [ne_eq, mat2_eq_iff]; decide, by rw [mat2_det]; decide,
    by rw [mat2_det]; decide, ?_⟩
  rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_3_2_0_2_iff h3), bilinOrbitEquiv_iff]
  refine ⟨g, (isInG1_iff g).mpr ⟨gl2Mk_0_0 _ _ _ _ _, gl2Mk_0_1 _ _ _ _ _, gl2Mk_1_0 _ _ _ _ _⟩,
    ?_⟩
  rw [congMat_gl_lower g (gl2Mk_0_1 _ _ _ _ _), mat2_eq_iff]
  simp only [g, gl2Mk_0_0, gl2Mk_1_0, gl2Mk_1_1, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1]; decide

/-- Over `ZMod 3`, `[[1, 1], [1, 2]]` on `A_{3,3}(2, 1, 2)` is invertible yet its congruence orbit
avoids `T 0 1 = 0 ∨ (T 0 0 = 0 ∧ T 1 1 = 0) ∨ T 1 1 = 0`, while distinct invertible matrices
`[[0, 1], [1, 0]]` and `[[0, 2], [2, 0]]` lie in the same `A_{3,3}(2, 1, 2)` congruence orbit. -/
theorem l3_a3_2a42_erratum_zmod3 :
    let S : Matrix (Fin 2) (Fin 2) (ZMod 3) := mat2 1 1 1 2
    let S₁ : Matrix (Fin 2) (Fin 2) (ZMod 3) := mat2 0 1 1 0
    let S₂ : Matrix (Fin 2) (Fin 2) (ZMod 3) := mat2 0 2 2 0
    (S.det ≠ 0 ∧ ∀ T : Matrix (Fin 2) (Fin 2) (ZMod 3),
        AlgPairOrbit (algA3_3_2a42 (1 : ZMod 3)) S T →
        ¬ (T 0 1 = 0 ∨ (T 0 0 = 0 ∧ T 1 1 = 0) ∨ T 1 1 = 0)) ∧
      S₁ ≠ S₂ ∧ S₁.det ≠ 0 ∧ AlgPairOrbit (algA3_3_2a42 (1 : ZMod 3)) S₁ S₂ := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨⟨by rw [mat2_det]; decide, fun T hT hbad ↦ ?_⟩,
    by rw [ne_eq, mat2_eq_iff]; decide, by rw [mat2_det]; decide, ?_⟩
  · rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_3_2a42_iff h3 one_ne_zero),
      bilinOrbitEquiv_iff] at hT
    rcases hT with ⟨g, hg, heq⟩
    rcases (isInG8_iff g).mp hg with ⟨ha, hb, hc, hd | hd⟩ <;>
      rw [congMat_gl_lower_iff hb] at heq <;> rcases heq with ⟨-, h01, -, h11⟩ <;>
      simp only [ha, hc, hd, mat2_0_1, mat2_1_1] at h01 h11 <;>
      (rcases hbad with h0 | ⟨-, h0⟩ | h0 <;> [rw [h01] at h0; rw [h11] at h0; rw [h11] at h0] <;>
        revert h0 <;> decide)
  · rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_3_2a42_iff h3 one_ne_zero),
      bilinOrbitEquiv_iff]
    let g : GL (Fin 2) (ZMod 3) := gl2Mk 1 0 0 2 (by decide)
    refine ⟨g, (isInG8_iff g).mpr ⟨gl2Mk_0_0 _ _ _ _ _, gl2Mk_0_1 _ _ _ _ _, gl2Mk_1_0 _ _ _ _ _,
      Or.inr ((gl2Mk_1_1 _ _ _ _ _).trans (by decide))⟩, ?_⟩
    rw [congMat_gl_lower g (gl2Mk_0_1 _ _ _ _ _), mat2_eq_iff]
    simp only [g, gl2Mk_0_0, gl2Mk_1_0, gl2Mk_1_1, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1]; decide

end ErrataCounterexamples

end Papers.arxiv_2308_05246
