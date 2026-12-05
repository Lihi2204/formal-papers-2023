module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, P. Niroomand, "On the
   Schur multipliers of Lie superalgebras of maximal class", arXiv:2309.05415v2,
   https://arxiv.org/abs/2309.05415v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05415/README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.HomQuotient
public import PaperLib.Algebra.LieSuperalgebra.Heisenberg
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Core Definitions for Lie Superalgebras, Nilpotency, and Schur Multipliers

This module establishes the shared `Papers.arxiv_2309_05415` definitions on top of
`PaperLib.Algebra.LieSuperalgebra.HomQuotient` (graded ideals, quotients, `Hom`, `Equiv`,
`IsCapable`, and `epicenter`) and `PaperLib.Algebra.LieSuperalgebra.Heisenberg`
(`abelianGrading`, `abelianModel`, and Heisenberg Lie superalgebras):
- superdimension `(evenDim, oddDim)` over fields (`superDim`);
- bracket submodules `bracketSubmodule`, descending central series `lowerCentralSeries`,
  nilpotency (`IsNilpotent`, `HasNilpotencyClass`), and maximal class (`IsMaximalClass`,
  `IsStrictMaximalClass`);
- the non-abelian exterior square `SuperExteriorSquare R ℒ`, canonical bracket homomorphism
  `exteriorKappa ℒ`, and Schur multiplier `SchurMultiplier R ℒ` (kernel of `exteriorKappa ℒ`)
  with its inherited `ZMod 2`-grading;
- super-2-cocycles `SuperTwoCocycle`, and invariants `tInvariant` (`t(L)`) and
  `sInvariant` (`s(L)`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): Definition `d2.1` (L74-98),
  `t(L)` (L107-110), `s(L)` (L130-133), and maximal class (`dim L^2 = m + n - 2`, L166, L192).

## Formalization notes
- `main.tex:94`: center membership `[z, x] = 0` coincides with `LieSuperalgebra.centerSubmodule`.
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra
open scoped TensorProduct

/-! ### Superdimension, descending central series, nilpotency, and maximal class -/

section NilpotencyAndDim

/-- The superdimension `(evenDim, oddDim)` of a `ZMod 2`-graded vector space over a field `K`. -/
noncomputable def superDim (K : Type*) {L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) : ℕ × ℕ :=
  (Module.finrank K ↥(ℒ 0), Module.finrank K ↥(ℒ 1))

theorem superDim_def (K : Type*) {L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) :
    superDim K ℒ = (Module.finrank K ↥(ℒ 0), Module.finrank K ↥(ℒ 1)) := by rfl

/-- Total vector-space dimension of a finite-dimensional superspace equals `m + n`. -/
theorem finrank_eq_even_add_odd {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] :
    Module.finrank K L = Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) :=
  (Submodule.finrank_add_eq_of_isCompl (Superalgebra.isCompl ℒ)).symm

/-- Superbracket of two submodules `[A, B]`. -/
def bracketSubmodule {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (A B : Submodule R L) : Submodule R L :=
  Submodule.span R {z | ∃ a ∈ A, ∃ b ∈ B, LieSuperalgebra.bracket ℒ a b = z}

theorem bracketSubmodule_def {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (A B : Submodule R L) :
    bracketSubmodule ℒ A B =
      Submodule.span R {z | ∃ a ∈ A, ∃ b ∈ B, LieSuperalgebra.bracket ℒ a b = z} := by rfl

@[simp, grind =]
theorem bracketSubmodule_le_iff {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {A B C : Submodule R L} :
    bracketSubmodule ℒ A B ≤ C ↔
      ∀ a ∈ A, ∀ b ∈ B, LieSuperalgebra.bracket ℒ a b ∈ C := by
  rw [bracketSubmodule_def, Submodule.span_le]
  exact ⟨fun h a ha b hb ↦ h ⟨a, ha, b, hb, rfl⟩, fun h _ ⟨a, ha, b, hb, hz⟩ ↦ hz ▸ h a ha b hb⟩

/-- Descending central sequence `L¹ = ⊤, L^{c+1} = [L^c, L]`, matching `main.tex:96` for
`c ≥ 1` (with `0 ↦ ⊤`). -/
def lowerCentralSeries {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    ℕ → Submodule R L
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 => bracketSubmodule ℒ (lowerCentralSeries ℒ (n + 1)) ⊤

@[simp]
theorem lowerCentralSeries_one {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    lowerCentralSeries ℒ 1 = ⊤ := by rfl

theorem lowerCentralSeries_two {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    lowerCentralSeries ℒ 2 = derivedSubmodule ℒ := by
  rw [lowerCentralSeries, lowerCentralSeries_one, bracketSubmodule_def, derivedSubmodule_def]
  congr 1; ext z; simp

@[simp]
theorem lowerCentralSeries_add_one {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] (c : ℕ)
    (hc : 1 ≤ c) :
    lowerCentralSeries ℒ (c + 1) = bracketSubmodule ℒ (lowerCentralSeries ℒ c) ⊤ := by
  rcases Nat.exists_eq_add_of_le' hc with ⟨k, rfl⟩
  rfl

/-- Nilpotency: there exists `c ≥ 1` with `L^{c+1} = ⊥`. -/
def IsNilpotent {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ lowerCentralSeries ℒ (c + 1) = ⊥

theorem isNilpotent_def {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    IsNilpotent ℒ = (∃ c : ℕ, 1 ≤ c ∧ lowerCentralSeries ℒ (c + 1) = ⊥) := by rfl

@[simp]
theorem isNilpotent_iff {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    IsNilpotent ℒ ↔ ∃ c : ℕ, 1 ≤ c ∧ lowerCentralSeries ℒ (c + 1) = ⊥ := by rfl

/-- Nilpotency of exact class `c`: `L^{c+1} = ⊥` and `L^c ≠ ⊥` (`c ≥ 1`). -/
def HasNilpotencyClass {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (c : ℕ) : Prop :=
  1 ≤ c ∧ lowerCentralSeries ℒ (c + 1) = ⊥ ∧ lowerCentralSeries ℒ c ≠ ⊥

theorem hasNilpotencyClass_def {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] (c : ℕ) :
    HasNilpotencyClass ℒ c =
      (1 ≤ c ∧ lowerCentralSeries ℒ (c + 1) = ⊥ ∧ lowerCentralSeries ℒ c ≠ ⊥) := by rfl

@[simp]
theorem hasNilpotencyClass_iff {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] {c : ℕ} :
    HasNilpotencyClass ℒ c ↔
      1 ≤ c ∧ lowerCentralSeries ℒ (c + 1) = ⊥ ∧ lowerCentralSeries ℒ c ≠ ⊥ := by rfl

theorem HasNilpotencyClass.isNilpotent {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] {c : ℕ}
    (hc : HasNilpotencyClass ℒ c) : IsNilpotent ℒ := by
  have ⟨h1, h2, _⟩ := hasNilpotencyClass_iff.mp hc
  exact isNilpotent_iff.mpr ⟨c, h1, h2⟩

theorem IsAbelianSubalgebra.hasNilpotencyClass_one {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Nontrivial L] (h : IsAbelianSubalgebra ℒ ⊤) : HasNilpotencyClass ℒ 1 := by
  rw [hasNilpotencyClass_iff]
  refine ⟨le_rfl, ?_, top_ne_bot⟩
  rw [lowerCentralSeries_two, eq_bot_iff, derivedSubmodule_le_iff]
  intro x y; exact (Submodule.mem_bot R).mpr (h x trivial y trivial)

/-- Maximal class in the sense of `main.tex:166,192`: `dim L² = m + n - 2`. -/
def IsMaximalClass {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] : Prop :=
  Module.finrank K ↥(derivedSubmodule ℒ) =
    Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) - 2

theorem isMaximalClass_def {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] :
    IsMaximalClass ℒ =
      (Module.finrank K ↥(derivedSubmodule ℒ) =
        Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) - 2) := by rfl

@[simp]
theorem isMaximalClass_iff {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {ℒ : ZMod 2 → Submodule K L} [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] :
    IsMaximalClass ℒ ↔
      Module.finrank K ↥(derivedSubmodule ℒ) =
        Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) - 2 := by rfl

/-- Strict (filiform) maximal class: nilpotency class equals `dim L - 1`. -/
def IsStrictMaximalClass {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] : Prop :=
  HasNilpotencyClass ℒ (Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) - 1)

theorem isStrictMaximalClass_def {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] :
    IsStrictMaximalClass ℒ =
      HasNilpotencyClass ℒ (Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) - 1) := by rfl

@[simp]
theorem isStrictMaximalClass_iff {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {ℒ : ZMod 2 → Submodule K L} [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] :
    IsStrictMaximalClass ℒ ↔
      HasNilpotencyClass ℒ (Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) - 1) := by rfl

end NilpotencyAndDim

/-! ### Non-abelian exterior square, Schur multiplier `M(L)`, and super-2-cocycles -/

section SchurMultiplier

/-- Defining relation submodule of the non-abelian exterior square `(L ⊗[R] L) ⧸ superWedgeRel`. -/
def superWedgeRel {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    Submodule R (L ⊗[R] L) :=
  Submodule.span R
    ({z | ∃ (i j : ZMod 2) (x y : L), x ∈ ℒ i ∧ y ∈ ℒ j ∧
        z = x ⊗ₜ[R] y + koszulSign i j • (y ⊗ₜ[R] x)} ∪
     {z | ∃ x ∈ ℒ 0, z = x ⊗ₜ[R] x} ∪
     {z | ∃ (i j : ZMod 2) (x y w : L), x ∈ ℒ i ∧ y ∈ ℒ j ∧
        z = (LieSuperalgebra.bracket ℒ x y) ⊗ₜ[R] w -
            x ⊗ₜ[R] (LieSuperalgebra.bracket ℒ y w) +
            koszulSign i j • (y ⊗ₜ[R] (LieSuperalgebra.bracket ℒ x w))})

/-- The non-abelian exterior square `L ∧ L` of a Lie superalgebra `(L, ℒ)` over `R`
(`(L ⊗[R] L) ⧸ superWedgeRel ℒ`, `[1', Def 1.3]`). -/
abbrev SuperExteriorSquare (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] : Type _ :=
  (L ⊗[R] L) ⧸ superWedgeRel ℒ

/-- Canonical bilinear exterior product `x ∧ y` in `SuperExteriorSquare R ℒ`. -/
noncomputable def superWedge {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    L →ₗ[R] L →ₗ[R] SuperExteriorSquare R ℒ :=
  LinearMap.mk₂ R (fun x y ↦ (superWedgeRel ℒ).mkQ (x ⊗ₜ[R] y))
    (fun x₁ x₂ y ↦ by rw [TensorProduct.add_tmul, map_add])
    (fun r x y ↦ by rw [← TensorProduct.smul_tmul', map_smul])
    (fun x y₁ y₂ ↦ by rw [TensorProduct.tmul_add, map_add])
    (fun r x y ↦ by rw [TensorProduct.tmul_smul, map_smul])

theorem superWedge_apply {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] (x y : L) :
    superWedge ℒ x y = (superWedgeRel ℒ).mkQ (x ⊗ₜ[R] y) := by rfl

private lemma mkQ_units_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (u : ℤˣ) (t : M) : S.mkQ (u • t) = u • S.mkQ t := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul' {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (t : M) : f (u • t) = u • f t := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem superWedge_skew {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    superWedge ℒ x y = -(koszulSign i j • superWedge ℒ y x) := by
  have hmem : x ⊗ₜ[R] y + koszulSign i j • (y ⊗ₜ[R] x) ∈ superWedgeRel ℒ :=
    Submodule.subset_span (Or.inl (Or.inl ⟨i, j, x, y, hx, hy, rfl⟩))
  have hq : (superWedgeRel ℒ).mkQ (x ⊗ₜ[R] y + koszulSign i j • (y ⊗ₜ[R] x)) = 0 :=
    (Submodule.mkQ_apply _ _).trans ((Submodule.Quotient.mk_eq_zero _).mpr hmem)
  rw [map_add, mkQ_units_smul] at hq
  exact eq_neg_of_add_eq_zero_left hq

theorem superWedge_self_even {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {x : L} (hx : x ∈ ℒ 0) : superWedge ℒ x x = 0 := by
  have hmem : x ⊗ₜ[R] x ∈ superWedgeRel ℒ :=
    Submodule.subset_span (Or.inl (Or.inr ⟨x, hx, rfl⟩))
  exact (Submodule.mkQ_apply _ _).trans ((Submodule.Quotient.mk_eq_zero _).mpr hmem)

theorem superWedge_jacobi {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {i j : ZMod 2} {x y : L} (w : L) (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    superWedge ℒ (LieSuperalgebra.bracket ℒ x y) w =
      superWedge ℒ x (LieSuperalgebra.bracket ℒ y w) -
        koszulSign i j • superWedge ℒ y (LieSuperalgebra.bracket ℒ x w) := by
  have hmem : (LieSuperalgebra.bracket ℒ x y) ⊗ₜ[R] w -
      x ⊗ₜ[R] (LieSuperalgebra.bracket ℒ y w) +
      koszulSign i j • (y ⊗ₜ[R] (LieSuperalgebra.bracket ℒ x w)) ∈ superWedgeRel ℒ :=
    Submodule.subset_span (Or.inr ⟨i, j, x, y, w, hx, hy, rfl⟩)
  have hq : (superWedgeRel ℒ).mkQ ((LieSuperalgebra.bracket ℒ x y) ⊗ₜ[R] w -
      x ⊗ₜ[R] (LieSuperalgebra.bracket ℒ y w) +
      koszulSign i j • (y ⊗ₜ[R] (LieSuperalgebra.bracket ℒ x w))) = 0 :=
    (Submodule.mkQ_apply _ _).trans ((Submodule.Quotient.mk_eq_zero _).mpr hmem)
  rw [map_add, map_sub, mkQ_units_smul] at hq
  simp only [← superWedge_apply] at hq
  have hq' := eq_of_sub_eq_zero (a := superWedge ℒ (LieSuperalgebra.bracket ℒ x y) w)
    (b := superWedge ℒ x (LieSuperalgebra.bracket ℒ y w) -
      koszulSign i j • superWedge ℒ y (LieSuperalgebra.bracket ℒ x w))
  exact hq' (by rw [← hq]; abel)

/-- `superWedgeRel ℒ` lies in the kernel of `TensorProduct.lift (LieSuperalgebra.bracket ℒ)`. -/
theorem superWedgeRel_le_ker_tensorBracket {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] :
    superWedgeRel ℒ ≤ LinearMap.ker (TensorProduct.lift (LieSuperalgebra.bracket ℒ)) := by
  rw [superWedgeRel, Submodule.span_le]
  rintro z ((⟨i, j, x, y, hx, hy, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨i, j, x, y, w, hx, hy, rfl⟩)
  · change TensorProduct.lift (LieSuperalgebra.bracket ℒ)
      (x ⊗ₜ[R] y + koszulSign i j • (y ⊗ₜ[R] x)) = 0
    rw [map_add, map_units_smul', TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      bracket_swap ℒ hx hy, add_neg_cancel]
  · change TensorProduct.lift (LieSuperalgebra.bracket ℒ) (x ⊗ₜ[R] x) = 0
    rw [TensorProduct.lift.tmul]
    exact bracket_self_eq_zero_of_mem_zero ℒ hx
  · change TensorProduct.lift (LieSuperalgebra.bracket ℒ)
      ((LieSuperalgebra.bracket ℒ x y) ⊗ₜ[R] w -
        x ⊗ₜ[R] (LieSuperalgebra.bracket ℒ y w) +
        koszulSign i j • (y ⊗ₜ[R] (LieSuperalgebra.bracket ℒ x w))) = 0
    rw [map_add, map_sub, map_units_smul', TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, bracket_jacobi w hx hy]
    abel

/-- Canonical bracket map `κ : L ∧ L →ₗ[R] L` sending `x ∧ y` to `[x, y]`. -/
noncomputable def exteriorKappa {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] :
    SuperExteriorSquare R ℒ →ₗ[R] L :=
  (superWedgeRel ℒ).liftQ (TensorProduct.lift (LieSuperalgebra.bracket ℒ))
    (superWedgeRel_le_ker_tensorBracket ℒ)

@[simp]
theorem exteriorKappa_superWedge {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] (x y : L) :
    exteriorKappa ℒ (superWedge ℒ x y) = LieSuperalgebra.bracket ℒ x y := by
  rw [superWedge_apply, exteriorKappa, Submodule.mkQ_apply, Submodule.liftQ_apply,
    TensorProduct.lift.tmul]

/-- Universal property of `SuperExteriorSquare R ℒ`: any graded-skew, Jacobi-compatible bilinear
map `φ : L →ₗ[R] L →ₗ[R] M` descends uniquely to `SuperExteriorSquare R ℒ →ₗ[R] M`. -/
noncomputable def SuperExteriorSquare.lift {R L M : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [AddCommGroup M] [Module R M] (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] (φ : L →ₗ[R] L →ₗ[R] M)
    (hskew : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
      φ x y = -(koszulSign i j • φ y x))
    (hself : ∀ ⦃x : L⦄, x ∈ ℒ 0 → φ x x = 0)
    (hjac : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄ (w : L), x ∈ ℒ i → y ∈ ℒ j →
      φ (LieSuperalgebra.bracket ℒ x y) w =
        φ x (LieSuperalgebra.bracket ℒ y w) -
          koszulSign i j • φ y (LieSuperalgebra.bracket ℒ x w)) :
    SuperExteriorSquare R ℒ →ₗ[R] M :=
  (superWedgeRel ℒ).liftQ (TensorProduct.lift φ) <| by
    rw [superWedgeRel, Submodule.span_le]
    rintro z ((⟨i, j, x, y, hx, hy, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨i, j, x, y, w, hx, hy, rfl⟩)
    · change TensorProduct.lift φ (x ⊗ₜ[R] y + koszulSign i j • (y ⊗ₜ[R] x)) = 0
      rw [map_add, map_units_smul', TensorProduct.lift.tmul, TensorProduct.lift.tmul,
        hskew hx hy, neg_add_cancel]
    · change TensorProduct.lift φ (x ⊗ₜ[R] x) = 0
      rw [TensorProduct.lift.tmul]; exact hself hx
    · change TensorProduct.lift φ ((LieSuperalgebra.bracket ℒ x y) ⊗ₜ[R] w -
        x ⊗ₜ[R] (LieSuperalgebra.bracket ℒ y w) +
        koszulSign i j • (y ⊗ₜ[R] (LieSuperalgebra.bracket ℒ x w))) = 0
      rw [map_add, map_sub, map_units_smul', TensorProduct.lift.tmul, TensorProduct.lift.tmul,
        TensorProduct.lift.tmul, hjac w hx hy]
      abel

@[simp]
theorem SuperExteriorSquare.lift_superWedge {R L M : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [AddCommGroup M] [Module R M] {ℒ : ZMod 2 → Submodule R L}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] (φ : L →ₗ[R] L →ₗ[R] M)
    (hskew : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
      φ x y = -(koszulSign i j • φ y x))
    (hself : ∀ ⦃x : L⦄, x ∈ ℒ 0 → φ x x = 0)
    (hjac : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄ (w : L), x ∈ ℒ i → y ∈ ℒ j →
      φ (LieSuperalgebra.bracket ℒ x y) w =
        φ x (LieSuperalgebra.bracket ℒ y w) -
          koszulSign i j • φ y (LieSuperalgebra.bracket ℒ x w))
    (x y : L) :
    SuperExteriorSquare.lift ℒ φ hskew hself hjac (superWedge ℒ x y) = φ x y := by
  rw [superWedge_apply, lift, Submodule.mkQ_apply, Submodule.liftQ_apply, TensorProduct.lift.tmul]

theorem SuperExteriorSquare.ext {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] {f g : SuperExteriorSquare R ℒ →ₗ[R] M}
    (h : ∀ x y : L, f (superWedge ℒ x y) = g (superWedge ℒ x y)) : f = g := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨t, rfl⟩ := (superWedgeRel ℒ).mkQ_surjective q
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The parity-`k` submodule of `SuperExteriorSquare R ℒ`, spanned by `x ∧ y` with
`x ∈ ℒ i`, `y ∈ ℒ j`, `i + j = k`. -/
noncomputable def superExteriorGrading {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (k : ZMod 2) : Submodule R (SuperExteriorSquare R ℒ) :=
  Submodule.span R {u | ∃ (i j : ZMod 2) (x y : L),
    x ∈ ℒ i ∧ y ∈ ℒ j ∧ i + j = k ∧ superWedge ℒ x y = u}

theorem superExteriorGrading_def {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (k : ZMod 2) :
    superExteriorGrading ℒ k = Submodule.span R {u | ∃ (i j : ZMod 2) (x y : L),
      x ∈ ℒ i ∧ y ∈ ℒ j ∧ i + j = k ∧ superWedge ℒ x y = u} := by rfl

theorem superWedge_mem_grading {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    superWedge ℒ x y ∈ superExteriorGrading ℒ (i + j) := by
  rw [superExteriorGrading_def]
  exact Submodule.subset_span ⟨i, j, x, y, hx, hy, rfl, rfl⟩

private lemma zmod2_ne_zero_one : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_ne_one_zero : (1 : ZMod 2) ≠ 0 := by decide
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private noncomputable def extProjEval {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (k : ZMod 2) (x y : L) : SuperExteriorSquare R ℒ :=
  if k = 0 then
    superWedge ℒ (proj ℒ 0 x) (proj ℒ 0 y) + superWedge ℒ (proj ℒ 1 x) (proj ℒ 1 y)
  else
    superWedge ℒ (proj ℒ 0 x) (proj ℒ 1 y) + superWedge ℒ (proj ℒ 1 x) (proj ℒ 0 y)

private lemma extProjEval_hom {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (k a b : ZMod 2) {u v : L} (hu : u ∈ ℒ a) (hv : v ∈ ℒ b) :
    extProjEval ℒ k u v = if a + b = k then superWedge ℒ u v else 0 := by
  dsimp only [extProjEval]
  rcases eq_zero_or_eq_one a with rfl | rfl <;>
    rcases eq_zero_or_eq_one b with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl
  · simp [proj_of_mem_same ℒ hu, proj_of_mem_same ℒ hv,
      proj_of_mem_ne ℒ hu zmod2_ne_zero_one, proj_of_mem_ne ℒ hv zmod2_ne_zero_one]
  · simp [proj_of_mem_ne ℒ hu zmod2_ne_zero_one, proj_of_mem_ne ℒ hv zmod2_ne_zero_one]
  · simp [proj_of_mem_ne ℒ hu zmod2_ne_zero_one, proj_of_mem_ne ℒ hv zmod2_ne_one_zero]
  · simp [proj_of_mem_same ℒ hu, proj_of_mem_same ℒ hv,
      proj_of_mem_ne ℒ hu zmod2_ne_zero_one, proj_of_mem_ne ℒ hv zmod2_ne_one_zero]
  · simp [proj_of_mem_ne ℒ hu zmod2_ne_one_zero, proj_of_mem_ne ℒ hv zmod2_ne_zero_one]
  · simp [proj_of_mem_same ℒ hu, proj_of_mem_same ℒ hv,
      proj_of_mem_ne ℒ hu zmod2_ne_one_zero, proj_of_mem_ne ℒ hv zmod2_ne_zero_one]
  · simp [proj_of_mem_same ℒ hu, proj_of_mem_same ℒ hv,
      proj_of_mem_ne ℒ hu zmod2_ne_one_zero, proj_of_mem_ne ℒ hv zmod2_ne_one_zero,
      zmod2_one_add_one]
  · simp [proj_of_mem_ne ℒ hu zmod2_ne_one_zero, proj_of_mem_ne ℒ hv zmod2_ne_one_zero,
      zmod2_one_add_one]

private noncomputable def extProjEvalLM {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (k : ZMod 2) : L →ₗ[R] L →ₗ[R] SuperExteriorSquare R ℒ :=
  LinearMap.mk₂ R (extProjEval ℒ k)
    (fun _ _ _ ↦ by
      dsimp only [extProjEval]; split_ifs <;> simp only [map_add, LinearMap.add_apply] <;> abel)
    (fun _ _ _ ↦ by
      dsimp only [extProjEval]; split_ifs <;>
        simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by dsimp only [extProjEval]; split_ifs <;> simp only [map_add] <;> abel)
    (fun _ _ _ ↦ by dsimp only [extProjEval]; split_ifs <;> simp only [map_smul, smul_add])

private lemma extProjEvalLM_apply {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (k : ZMod 2) (x y : L) :
    extProjEvalLM ℒ k x y = extProjEval ℒ k x y := by rfl

private lemma extProjEval_skew {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (k : ZMod 2) ⦃i j : ZMod 2⦄ ⦃x y : L⦄ (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    extProjEvalLM ℒ k x y = -(koszulSign i j • extProjEvalLM ℒ k y x) := by
  simp only [extProjEvalLM_apply]
  rw [extProjEval_hom ℒ k i j hx hy, extProjEval_hom ℒ k j i hy hx, add_comm j i]
  split_ifs
  · exact superWedge_skew ℒ hx hy
  · simp

private lemma extProjEval_self {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (k : ZMod 2) ⦃x : L⦄ (hx : x ∈ ℒ 0) :
    extProjEvalLM ℒ k x x = 0 := by
  simp only [extProjEvalLM_apply]
  rw [extProjEval_hom ℒ k 0 0 hx hx]
  split_ifs
  · exact superWedge_self_even ℒ hx
  · rfl

private lemma extProjEval_jacobi {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (k : ZMod 2) ⦃i j : ZMod 2⦄ ⦃x y : L⦄ (w : L) (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    extProjEvalLM ℒ k (LieSuperalgebra.bracket ℒ x y) w =
      extProjEvalLM ℒ k x (LieSuperalgebra.bracket ℒ y w) -
        koszulSign i j • extProjEvalLM ℒ k y (LieSuperalgebra.bracket ℒ x w) := by
  simp only [extProjEvalLM_apply]
  have hadd : ∀ u v₁ v₂ : L,
      extProjEval ℒ k u (v₁ + v₂) = extProjEval ℒ k u v₁ + extProjEval ℒ k u v₂ := by
    intro u v₁ v₂; dsimp only [extProjEval]; split_ifs <;> simp only [map_add] <;> abel
  have step : ∀ (c : ZMod 2) {wc : L}, wc ∈ ℒ c →
      extProjEval ℒ k (LieSuperalgebra.bracket ℒ x y) wc =
        extProjEval ℒ k x (LieSuperalgebra.bracket ℒ y wc) -
          koszulSign i j • extProjEval ℒ k y (LieSuperalgebra.bracket ℒ x wc) := by
    intro c wc hwc
    rw [extProjEval_hom ℒ k (i + j) c (bracket_mem_grading hx hy) hwc,
      extProjEval_hom ℒ k i (j + c) hx (bracket_mem_grading hy hwc),
      extProjEval_hom ℒ k j (i + c) hy (bracket_mem_grading hx hwc)]
    have h1 : i + (j + c) = i + j + c := by ring
    have h2 : j + (i + c) = i + j + c := by ring
    rw [h1, h2]
    split_ifs
    · exact superWedge_jacobi ℒ wc hx hy
    · simp
  rw [← proj_zero_add_proj_one ℒ w, hadd, map_add, map_add, hadd, hadd, smul_add,
    step 0 (proj_mem ℒ 0 w), step 1 (proj_mem ℒ 1 w)]
  abel

private noncomputable def superExteriorProjMap {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (k : ZMod 2) : SuperExteriorSquare R ℒ →ₗ[R] SuperExteriorSquare R ℒ :=
  SuperExteriorSquare.lift ℒ (extProjEvalLM ℒ k)
    (extProjEval_skew ℒ k) (extProjEval_self ℒ k) (extProjEval_jacobi ℒ k)

private lemma superExteriorProjMap_superWedge {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (k : ZMod 2) (x y : L) :
    superExteriorProjMap ℒ k (superWedge ℒ x y) = extProjEval ℒ k x y := by
  dsimp only [superExteriorProjMap]
  rw [SuperExteriorSquare.lift_superWedge, extProjEvalLM_apply]

/-- `SuperExteriorSquare R ℒ` admits an internal `ZMod 2`-decomposition along
`superExteriorGrading ℒ`. -/
@[instance_reducible]
noncomputable def decompositionSuperExteriorGrading {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    DirectSum.Decomposition (superExteriorGrading ℒ) := by
  let projMap := superExteriorProjMap ℒ
  have hmem : ∀ u, projMap 0 u ∈ superExteriorGrading ℒ 0 ∧
      projMap 1 u ∈ superExteriorGrading ℒ 1 := by
    intro u
    obtain ⟨t, rfl⟩ := (superWedgeRel ℒ).mkQ_surjective u
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      refine ⟨?_, ?_⟩
      · change projMap 0 (superWedge ℒ x y) ∈ superExteriorGrading ℒ 0
        rw [show projMap 0 (superWedge ℒ x y) = extProjEval ℒ 0 x y from
            superExteriorProjMap_superWedge ℒ 0 x y]
        simp only [extProjEval, ↓reduceIte]
        have h00 : superWedge ℒ (proj ℒ 0 x) (proj ℒ 0 y) ∈ superExteriorGrading ℒ 0 := by
          simpa using superWedge_mem_grading ℒ (proj_mem ℒ 0 x) (proj_mem ℒ 0 y)
        have h11 : superWedge ℒ (proj ℒ 1 x) (proj ℒ 1 y) ∈ superExteriorGrading ℒ 0 := by
          simpa [zmod2_one_add_one] using
            superWedge_mem_grading ℒ (proj_mem ℒ 1 x) (proj_mem ℒ 1 y)
        exact add_mem h00 h11
      · change projMap 1 (superWedge ℒ x y) ∈ superExteriorGrading ℒ 1
        rw [show projMap 1 (superWedge ℒ x y) = extProjEval ℒ 1 x y from
            superExteriorProjMap_superWedge ℒ 1 x y]
        simp only [extProjEval, zmod2_ne_one_zero, ↓reduceIte]
        have h01 : superWedge ℒ (proj ℒ 0 x) (proj ℒ 1 y) ∈ superExteriorGrading ℒ 1 := by
          simpa using superWedge_mem_grading ℒ (proj_mem ℒ 0 x) (proj_mem ℒ 1 y)
        have h10 : superWedge ℒ (proj ℒ 1 x) (proj ℒ 0 y) ∈ superExteriorGrading ℒ 1 := by
          simpa using superWedge_mem_grading ℒ (proj_mem ℒ 1 x) (proj_mem ℒ 0 y)
        exact add_mem h01 h10
    | add a b ha hb =>
      simp only [map_add]
      exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  have hsum : projMap 0 + projMap 1 = LinearMap.id := by
    refine SuperExteriorSquare.ext fun x y ↦ ?_
    rw [LinearMap.add_apply, LinearMap.id_apply]
    rw [show projMap 0 (superWedge ℒ x y) = extProjEval ℒ 0 x y from
        superExteriorProjMap_superWedge ℒ 0 x y,
      show projMap 1 (superWedge ℒ x y) = extProjEval ℒ 1 x y from
        superExteriorProjMap_superWedge ℒ 1 x y]
    simp only [extProjEval, zmod2_ne_one_zero, ↓reduceIte]
    conv_rhs => rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply]; abel
  have hfix : ∀ (k : ZMod 2) {u : SuperExteriorSquare R ℒ}, u ∈ superExteriorGrading ℒ k →
      projMap k u = u ∧ projMap (k + 1) u = 0 := by
    intro k u hu
    rw [superExteriorGrading_def] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, j, x, y, hx, hy, rfl, rfl⟩ := h
      rw [show projMap (i + j) (superWedge ℒ x y) = extProjEval ℒ (i + j) x y from
          superExteriorProjMap_superWedge ℒ (i + j) x y,
        show projMap (i + j + 1) (superWedge ℒ x y) = extProjEval ℒ (i + j + 1) x y from
          superExteriorProjMap_superWedge ℒ (i + j + 1) x y,
        extProjEval_hom ℒ (i + j) i j hx hy, extProjEval_hom ℒ (i + j + 1) i j hx hy]
      have hne : i + j ≠ i + j + 1 := by
        rcases eq_zero_or_eq_one (i + j) with heq | heq <;> rw [heq] <;> decide
      simp [hne]
    | zero => simp
    | add a b _ _ ha hb => simp [ha.1, ha.2, hb.1, hb.2]
    | smul r a _ ha => simp [ha.1, ha.2]
  let p0 : SuperExteriorSquare R ℒ →ₗ[R] ↥(superExteriorGrading ℒ 0) :=
    (projMap 0).codRestrict _ fun u ↦ (hmem u).1
  let p1 : SuperExteriorSquare R ℒ →ₗ[R] ↥(superExteriorGrading ℒ 1) :=
    (projMap 1).codRestrict _ fun u ↦ (hmem u).2
  exact DirectSum.Decomposition.ofLinearMap (superExteriorGrading ℒ)
    ((DirectSum.lof R (ZMod 2) (fun k ↦ ↥(superExteriorGrading ℒ k)) 0).comp p0 +
      (DirectSum.lof R (ZMod 2) (fun k ↦ ↥(superExteriorGrading ℒ k)) 1).comp p1)
    (LinearMap.ext fun u ↦ by
      have hu := LinearMap.congr_fun hsum u
      simpa [p0, p1] using hu)
    (DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one k with rfl | rfl
      · have h := hfix 0 y.2
        have h0 : p0 y = y := Subtype.ext h.1
        have h1 : p1 y = 0 := Subtype.ext (by
          change projMap 1 (y : SuperExteriorSquare R ℒ) = 0
          simpa using h.2)
        rw [h0, h1, map_zero, add_zero]
      · have h := hfix 1 y.2
        have h0 : p0 y = 0 := Subtype.ext (by
          change projMap 0 (y : SuperExteriorSquare R ℒ) = 0
          simpa [zmod2_one_add_one] using h.2)
        have h1 : p1 y = y := Subtype.ext h.1
        rw [h0, h1, map_zero, zero_add])

/-- The Schur multiplier `M(L) = ker(κ : L ∧ L → L)` of `(L, ℒ)` (`main.tex:104,322`). -/
noncomputable def SchurMultiplier (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] : Submodule R (SuperExteriorSquare R ℒ) :=
  LinearMap.ker (exteriorKappa ℒ)

theorem schurMultiplier_def (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] :
    SchurMultiplier R ℒ = LinearMap.ker (exteriorKappa ℒ) := by rfl

@[simp]
theorem mem_schurMultiplier_iff {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] {x : SuperExteriorSquare R ℒ} :
    x ∈ SchurMultiplier R ℒ ↔ exteriorKappa ℒ x = 0 := by
  rw [schurMultiplier_def, LinearMap.mem_ker]

/-- The `ZMod 2`-grading on `SchurMultiplier R ℒ` induced from `superExteriorGrading ℒ`. -/
noncomputable def schurMultiplierGrading (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] : ZMod 2 → Submodule R ↥(SchurMultiplier R ℒ) :=
  Superalgebra.subGrading (superExteriorGrading ℒ) (SchurMultiplier R ℒ)

theorem schurMultiplierGrading_def (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] :
    schurMultiplierGrading R ℒ =
      Superalgebra.subGrading (superExteriorGrading ℒ) (SchurMultiplier R ℒ) := by rfl

theorem isGradedSubmodule_schurMultiplier {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] :
    @Superalgebra.IsGradedSubmodule R (SuperExteriorSquare R ℒ) _ _ _ (superExteriorGrading ℒ)
      (decompositionSuperExteriorGrading ℒ) (SchurMultiplier R ℒ) := by
  let _ := decompositionSuperExteriorGrading ℒ
  intro k u hu
  rw [mem_schurMultiplier_iff] at hu ⊢
  have hkappa_hom : ∀ (j : ZMod 2) (v : SuperExteriorSquare R ℒ),
      v ∈ superExteriorGrading ℒ j → exteriorKappa ℒ v ∈ ℒ j := by
    intro j v hv
    rw [superExteriorGrading_def] at hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, b, x, y, hx, hy, rfl, rfl⟩ := h
      rw [exteriorKappa_superWedge]
      exact bracket_mem_grading hx hy
    | zero => simp [zero_mem]
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  have hsum : exteriorKappa ℒ (proj (superExteriorGrading ℒ) 0 u) +
      exteriorKappa ℒ (proj (superExteriorGrading ℒ) 1 u) = 0 := by
    rw [← map_add, proj_zero_add_proj_one, hu]
  have hm0 := hkappa_hom 0 _ (proj_mem (superExteriorGrading ℒ) 0 u)
  have hm1 := hkappa_hom 1 _ (proj_mem (superExteriorGrading ℒ) 1 u)
  have hp := congrArg (proj ℒ k) hsum
  rw [map_add, map_zero] at hp
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rwa [proj_of_mem_same ℒ hm0, proj_of_mem_ne ℒ hm1 zmod2_ne_one_zero, add_zero] at hp
  · rwa [proj_of_mem_ne ℒ hm0 zmod2_ne_zero_one, proj_of_mem_same ℒ hm1, zero_add] at hp

/-- `SchurMultiplier R ℒ` inherits an internal `ZMod 2`-decomposition (`main.tex:322-323`). -/
@[instance_reducible]
noncomputable def decompositionSchurMultiplier {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] :
    DirectSum.Decomposition (schurMultiplierGrading R ℒ) :=
  let _ := decompositionSuperExteriorGrading ℒ
  Superalgebra.decompositionSubGrading (superExteriorGrading ℒ)
    (isGradedSubmodule_schurMultiplier ℒ)

/-- Abelian Lie superalgebra structure on `SchurMultiplier R ℒ`. -/
@[instance_reducible]
noncomputable def schurMultiplierLieSuperalgebra {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] :
    let _ := decompositionSchurMultiplier ℒ
    LieSuperalgebra R (schurMultiplierGrading R ℒ) :=
  let _ := decompositionSchurMultiplier ℒ
  { bracket := 0
    bracket_mem_grading _ _ _ _ _ _ := by simp [zero_mem]
    bracket_skew _ _ _ _ _ _ := by simp
    bracket_jacobi _ _ _ _ _ _ _ := by simp }

@[simp]
theorem schurMultiplierLieSuperalgebra_bracket {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [Invertible (2 : R)] (x y : ↥(SchurMultiplier R ℒ)) :
    let _ := decompositionSchurMultiplier ℒ
    (schurMultiplierLieSuperalgebra ℒ).bracket x y = 0 := by rfl

/-- Over a field `K`, vector-space dimension of `SchurMultiplier K ℒ`. -/
noncomputable def schurDim {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] : ℕ :=
  Module.finrank K ↥(SchurMultiplier K ℒ)

theorem schurDim_def {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] :
    schurDim ℒ = Module.finrank K ↥(SchurMultiplier K ℒ) := by rfl

/-- Even and odd dimensions `(dim M(L)_0, dim M(L)_1)` of `SchurMultiplier K ℒ`. -/
noncomputable def schurSuperDim {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] : ℕ × ℕ :=
  (Module.finrank K ↥(schurMultiplierGrading K ℒ 0),
   Module.finrank K ↥(schurMultiplierGrading K ℒ 1))

theorem schurSuperDim_def {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] :
    schurSuperDim ℒ =
      (Module.finrank K ↥(schurMultiplierGrading K ℒ 0),
       Module.finrank K ↥(schurMultiplierGrading K ℒ 1)) := by rfl

theorem schurDim_eq_even_add_odd {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] [FiniteDimensional K ↥(SchurMultiplier K ℒ)] :
    schurDim ℒ =
      Module.finrank K ↥(schurMultiplierGrading K ℒ 0) +
        Module.finrank K ↥(schurMultiplierGrading K ℒ 1) := by
  let _ := decompositionSchurMultiplier ℒ
  rw [schurDim_def]
  exact finrank_eq_even_add_odd (schurMultiplierGrading K ℒ)

/-! ### Super-2-cocycles, `t(L)`, and `s(L)` -/

/-- The `R`-module of graded-alternating, Jacobi-cocycle bilinear forms `L →ₗ[R] L →ₗ[R] R` of
parity `d : ZMod 2`, dual to `(SuperExteriorSquare R ℒ)_d`. -/
def SuperTwoCocycle (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (d : ZMod 2) : Submodule R (L →ₗ[R] L →ₗ[R] R) where
  carrier := {c |
    (∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → i + j ≠ d → c x y = 0) ∧
    (∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
      c x y = -(koszulSign i j • c y x)) ∧
    (∀ ⦃x : L⦄, x ∈ ℒ 0 → c x x = 0) ∧
    (∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄ (w : L), x ∈ ℒ i → y ∈ ℒ j →
      c (LieSuperalgebra.bracket ℒ x y) w =
        c x (LieSuperalgebra.bracket ℒ y w) -
          koszulSign i j • c y (LieSuperalgebra.bracket ℒ x w))}
  zero_mem' := ⟨fun _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ by simp, fun _ _ ↦ rfl,
    fun _ _ _ _ _ _ _ ↦ by simp⟩
  add_mem' {a b} ha hb := ⟨
    fun _ _ _ _ hx hy hne ↦ by simp [ha.1 hx hy hne, hb.1 hx hy hne],
    fun _ _ _ _ hx hy ↦ by simp [ha.2.1 hx hy, hb.2.1 hx hy, smul_add]; abel,
    fun _ hx ↦ by simp [ha.2.2.1 hx, hb.2.2.1 hx],
    fun _ _ _ _ w hx hy ↦ by
      simp only [LinearMap.add_apply, ha.2.2.2 w hx hy, hb.2.2.2 w hx hy, smul_add]; abel⟩
  smul_mem' r {a} ha := ⟨
    fun _ _ _ _ hx hy hne ↦ by simp [ha.1 hx hy hne],
    fun {i j} _ _ hx hy ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul, ha.2.1 hx hy, mul_neg]
      rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h],
    fun _ hx ↦ by simp [ha.2.2.1 hx],
    fun {i j} _ _ w hx hy ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul, ha.2.2.2 w hx hy, mul_sub]
      rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]⟩

@[simp]
theorem mem_superTwoCocycle_iff {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {d : ZMod 2} {c : L →ₗ[R] L →ₗ[R] R} :
    c ∈ SuperTwoCocycle R ℒ d ↔
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → i + j ≠ d → c x y = 0) ∧
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
        c x y = -(koszulSign i j • c y x)) ∧
      (∀ ⦃x : L⦄, x ∈ ℒ 0 → c x x = 0) ∧
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄ (w : L), x ∈ ℒ i → y ∈ ℒ j →
        c (LieSuperalgebra.bracket ℒ x y) w =
          c x (LieSuperalgebra.bracket ℒ y w) -
            koszulSign i j • c y (LieSuperalgebra.bracket ℒ x w)) := by rfl

/-- The `t(L)` invariant (`main.tex:109`): `t(L) = ((m + n)^2 + (n - m))/2 - dim M(L)`. -/
noncomputable def tInvariant {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] : ℤ :=
  let m : ℤ := (Module.finrank K ↥(ℒ 0) : ℤ)
  let n : ℤ := (Module.finrank K ↥(ℒ 1) : ℤ)
  ((n + m) ^ 2 + (n - m)) / 2 - (schurDim ℒ : ℤ)

theorem tInvariant_def {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] :
    tInvariant ℒ =
      (((Module.finrank K ↥(ℒ 1) : ℤ) + (Module.finrank K ↥(ℒ 0) : ℤ)) ^ 2 +
        ((Module.finrank K ↥(ℒ 1) : ℤ) - (Module.finrank K ↥(ℒ 0) : ℤ))) / 2 -
          (schurDim ℒ : ℤ) := by rfl

/-- The `s(L)` invariant (`main.tex:131`): `s(L) = (m + n - 2)(m + n - 1)/2 + n + 1 - dim M(L)`. -/
noncomputable def sInvariant {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] : ℤ :=
  let m : ℤ := (Module.finrank K ↥(ℒ 0) : ℤ)
  let n : ℤ := (Module.finrank K ↥(ℒ 1) : ℤ)
  ((m + n - 2) * (m + n - 1)) / 2 + n + 1 - (schurDim ℒ : ℤ)

theorem sInvariant_def {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] :
    sInvariant ℒ =
      (((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - 2) *
        ((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - 1)) / 2 +
          (Module.finrank K ↥(ℒ 1) : ℤ) + 1 - (schurDim ℒ : ℤ) := by rfl

theorem tInvariant_eq_add_sInvariant {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] :
    tInvariant ℒ =
      (Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - 2 + sInvariant ℒ := by
  simp only [tInvariant_def, sInvariant_def]
  set m : ℤ := (Module.finrank K ↥(ℒ 0) : ℤ)
  set n : ℤ := (Module.finrank K ↥(ℒ 1) : ℤ)
  have h1 : (n + m) ^ 2 + (n - m) =
      2 * (m + n - 2) + ((m + n - 2) * (m + n - 1) + 2 * (n + 1)) := by ring
  rw [h1, Int.add_ediv_of_dvd_left (dvd_mul_right 2 _),
    Int.add_ediv_of_dvd_right (dvd_mul_right 2 _)]
  omega

end SchurMultiplier

end Papers.arxiv_2309_05415
