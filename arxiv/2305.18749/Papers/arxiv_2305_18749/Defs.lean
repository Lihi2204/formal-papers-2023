module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Dinh, Miguel A. Goberna, M. Volle, "Around a Farkas type Lemma", arXiv:2305.18749 (v1,
2023-05-30), https://arxiv.org/abs/2305.18749v1. Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.Convex.WeakStarEpigraph

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Core Definitions for the Reverse Farkas Lemma (arXiv:2305.18749v1)

Core mathematical definitions and definitional characterizations for N. Dinh, M. A. Goberna, and
M. Volle, *Around a Farkas type Lemma* (`arXiv:2305.18749v1`), built on
`PaperLib.Analysis.Convex.WeakStarEpigraph` and `TauCeti.Analysis.Convex`.

## Main declarations

* `Papers.arxiv_2305_18749.IsLscConvexProper`: the class `\Gamma(X)` of proper, lower
  semicontinuous extended-real functionals with convex real epigraph.
* `Papers.arxiv_2305_18749.inequalitySolutionSet`, `Papers.arxiv_2305_18749.solutionSet`:
  solution sets `B = {x | ∀ i, f_i x ≤ 0}` and `A = B ∩ C` of the system `\sigma`.
* `Papers.arxiv_2305_18749.barrierCone`, `Papers.arxiv_2305_18749.negPolar`: the barrier cone
  `\mathrm{barr}\, D` and negative polar `D^-` with respect to a bilinear pairing.
* `Papers.arxiv_2305_18749.epiUnion`, `Papers.arxiv_2305_18749.charCone`,
  `Papers.arxiv_2305_18749.domUnion`, `Papers.arxiv_2305_18749.IsFarkasMinkowski`: the epigraph
  union `\Delta`, characteristic cone `K`, conjugate-domain union `\Omega`, and Farkas–Minkowski
  constraint qualification.
* `Papers.arxiv_2305_18749.normalCone`, `Papers.arxiv_2305_18749.IsOptimalPerturbed`: the
  normal cone `N_D(a)` and optimality for the linearly perturbed problem `(P_{x^*})`.

## Source correspondence

`main.tex` (Sections 1–5):
* Section 1 (`\label{1.2}`, lines 1204–1210): `IsLscConvexProper`, `inequalitySolutionSet`,
  `solutionSet`.
* Section 2 (lines 1261–1321, 1417–1428): `negPolar`, `barrierCone`, `normalCone`, `epiUnion`,
  `charCone`.
* Section 3 (lines 1448–1450): `IsFarkasMinkowski`.
* Section 4 (lines 1843–1848): `domUnion`.
* Section 5 (lines 2149–2165): `IsOptimalPerturbed`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_18749

open Filter Set Topology TauCeti
open scoped BigOperators Pointwise

/-! ### Lower semicontinuous convex proper functionals `\Gamma(X)` -/

section IsLscConvexProper

variable {X : Type*} [AddCommMonoid X] [SMul ℝ X] [TopologicalSpace X]

/-- An extended-real functional `f : X → EReal` belongs to `\Gamma(X)`, i.e., is proper, has
convex real epigraph, and is lower semicontinuous. -/
def IsLscConvexProper (f : X → EReal) : Prop :=
  IsProper f ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous f

/-- Defining equivalence for `IsLscConvexProper`. -/
theorem isLscConvexProper_def (f : X → EReal) :
    IsLscConvexProper f ↔
      IsProper f ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous f :=
  (Iff.rfl)

/-- Simp characterization of `IsLscConvexProper`. -/
@[simp, grind =]
theorem isLscConvexProper_iff {f : X → EReal} :
    IsLscConvexProper f ↔
      IsProper f ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous f :=
  (Iff.rfl)

end IsLscConvexProper

/-! ### Solution sets of convex inequality systems -/

section SolutionSets

variable {I X : Type*}

/-- The solution set `B = {x ∈ X | ∀ i ∈ I, f_i x ≤ 0}` of the inequality constraints. -/
def inequalitySolutionSet (f_ : I → X → EReal) : Set X :=
  {x : X | ∀ i : I, f_ i x ≤ 0}

/-- Defining set-comprehension for `inequalitySolutionSet`. -/
theorem inequalitySolutionSet_def (f_ : I → X → EReal) :
    inequalitySolutionSet f_ = {x : X | ∀ i : I, f_ i x ≤ 0} := (rfl)

/-- Simp characterization of membership in `inequalitySolutionSet`. -/
@[simp, grind =]
theorem mem_inequalitySolutionSet_iff {f_ : I → X → EReal} {x : X} :
    x ∈ inequalitySolutionSet f_ ↔ ∀ i : I, f_ i x ≤ 0 := (Iff.rfl)

/-- The solution set `A = {x ∈ C | ∀ i ∈ I, f_i x ≤ 0}` of the constrained inequality system
`\sigma = {f_i(x) ≤ 0, i ∈ I; x ∈ C}`. -/
def solutionSet (C : Set X) (f_ : I → X → EReal) : Set X :=
  {x ∈ C | ∀ i : I, f_ i x ≤ 0}

/-- Defining set-comprehension for `solutionSet`. -/
theorem solutionSet_def (C : Set X) (f_ : I → X → EReal) :
    solutionSet C f_ = {x ∈ C | ∀ i : I, f_ i x ≤ 0} := (rfl)

/-- Simp characterization of membership in `solutionSet`. -/
@[simp, grind =]
theorem mem_solutionSet_iff {C : Set X} {f_ : I → X → EReal} {x : X} :
    x ∈ solutionSet C f_ ↔ x ∈ C ∧ ∀ i : I, f_ i x ≤ 0 := (Iff.rfl)

end SolutionSets

/-! ### Barrier cones and negative polars -/

section BarrierAndPolar

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The barrier cone `\mathrm{barr}\, D = \{y \in F \mid \delta_D^\star y \neq \top\}` of `D`
with respect to a bilinear pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`. -/
def barrierCone (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E) : Set F :=
  {y : F | fenchelConjugate B (erealIndicator D) y ≠ ⊤}

/-- Defining set-comprehension for `barrierCone`. -/
theorem barrierCone_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E) :
    barrierCone B D = {y : F | fenchelConjugate B (erealIndicator D) y ≠ ⊤} := (rfl)

/-- Simp characterization of membership in `barrierCone`. -/
@[simp, grind =]
theorem mem_barrierCone_iff {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {D : Set E} {y : F} :
    y ∈ barrierCone B D ↔ fenchelConjugate B (erealIndicator D) y ≠ ⊤ := (Iff.rfl)

/-- The negative polar cone `D^- = \{y \in F \mid \forall x \in D, B x y \le 0\}` of `D` with
respect to a bilinear pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`. -/
def negPolar (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E) : Set F :=
  {y : F | ∀ x ∈ D, B x y ≤ 0}

/-- Defining set-comprehension for `negPolar`. -/
theorem negPolar_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E) :
    negPolar B D = {y : F | ∀ x ∈ D, B x y ≤ 0} := (rfl)

/-- Simp characterization of membership in `negPolar`. -/
@[simp, grind =]
theorem mem_negPolar_iff {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {D : Set E} {y : F} :
    y ∈ negPolar B D ↔ ∀ x ∈ D, B x y ≤ 0 := (Iff.rfl)

end BarrierAndPolar

/-! ### Characteristic cone, normal cone, and perturbed optimality -/

section CharacteristicConeAndOpt

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The union `\Delta = \bigcup_{i \in I} \mathrm{epi}\, f_i^\star` in `WeakDual ℝ X × ℝ`. -/
def epiUnion (f_ : I → X → EReal) : Set (WeakDual ℝ X × ℝ) :=
  ⋃ i : I, {p : WeakDual ℝ X × ℝ |
    fenchelConjugate (weakDualPairing ℝ X).flip (f_ i) p.1 ≤ (p.2 : EReal)}

/-- Defining `iUnion` formula for `epiUnion`. -/
theorem epiUnion_def (f_ : I → X → EReal) :
    epiUnion f_ = ⋃ i : I, {p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip (f_ i) p.1 ≤ (p.2 : EReal)} := (rfl)

/-- Simp characterization of membership in `epiUnion`. -/
@[simp, grind =]
theorem mem_epiUnion_iff {f_ : I → X → EReal} {p : WeakDual ℝ X × ℝ} :
    p ∈ epiUnion f_ ↔
      ∃ i : I, fenchelConjugate (weakDualPairing ℝ X).flip (f_ i) p.1 ≤ (p.2 : EReal) := by
  simp [epiUnion_def]

/-- The characteristic cone `K = \mathrm{cone}(\mathrm{epi}\,\delta_C^\star \cup \Delta)` of the
convex inequality system `\sigma = \{f_i(x) \le 0, i \in I; x \in C\}`. -/
def charCone (C : Set X) (f_ : I → X → EReal) : Set (WeakDual ℝ X × ℝ) :=
  (PointedCone.hull ℝ
    ({p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)} ∪
      epiUnion f_) : Set (WeakDual ℝ X × ℝ))

/-- Defining `PointedCone.hull` formula for `charCone`. -/
theorem charCone_def (C : Set X) (f_ : I → X → EReal) :
    charCone C f_ = (PointedCone.hull ℝ
      ({p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)} ∪
        epiUnion f_) : Set (WeakDual ℝ X × ℝ)) := (rfl)

/-- Simp characterization of membership in `charCone`. -/
@[simp, grind =]
theorem mem_charCone_iff {C : Set X} {f_ : I → X → EReal} {p : WeakDual ℝ X × ℝ} :
    p ∈ charCone C f_ ↔ p ∈ PointedCone.hull ℝ
      ({p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)} ∪
        epiUnion f_) := (Iff.rfl)

/-- The union `\Omega = \bigcup_{i \in I} \mathrm{dom}\, f_i^\star` of effective domains of
conjugates in `WeakDual ℝ X`. -/
def domUnion (f_ : I → X → EReal) : Set (WeakDual ℝ X) :=
  ⋃ i : I, {φ : WeakDual ℝ X |
    fenchelConjugate (weakDualPairing ℝ X).flip (f_ i) φ ≠ ⊤}

/-- Defining `iUnion` formula for `domUnion`. -/
theorem domUnion_def (f_ : I → X → EReal) :
    domUnion f_ = ⋃ i : I, {φ : WeakDual ℝ X |
      fenchelConjugate (weakDualPairing ℝ X).flip (f_ i) φ ≠ ⊤} := (rfl)

/-- Simp characterization of membership in `domUnion`. -/
@[simp, grind =]
theorem mem_domUnion_iff {f_ : I → X → EReal} {φ : WeakDual ℝ X} :
    φ ∈ domUnion f_ ↔
      ∃ i : I, fenchelConjugate (weakDualPairing ℝ X).flip (f_ i) φ ≠ ⊤ := by
  simp [domUnion_def]

/-- The Farkas–Minkowski constraint qualification: the solution set `solutionSet C f_` is
nonempty and the characteristic cone `charCone C f_` is weak-$*$ × `ℝ` closed. -/
def IsFarkasMinkowski (C : Set X) (f_ : I → X → EReal) : Prop :=
  (solutionSet C f_).Nonempty ∧ IsClosed (charCone C f_)

/-- Defining equivalence for `IsFarkasMinkowski`. -/
theorem isFarkasMinkowski_def (C : Set X) (f_ : I → X → EReal) :
    IsFarkasMinkowski C f_ ↔ (solutionSet C f_).Nonempty ∧ IsClosed (charCone C f_) := (Iff.rfl)

/-- Simp characterization of `IsFarkasMinkowski`. -/
@[simp, grind =]
theorem isFarkasMinkowski_iff {C : Set X} {f_ : I → X → EReal} :
    IsFarkasMinkowski C f_ ↔ (solutionSet C f_).Nonempty ∧ IsClosed (charCone C f_) := (Iff.rfl)

/-- The normal cone `N_D(a) = \partial \delta_D(a)` of a set `D ⊆ X` at `a ∈ X` in
`WeakDual ℝ X`. -/
def normalCone (D : Set X) (a : X) : Set (WeakDual ℝ X) :=
  subdifferential (weakDualPairing ℝ X).flip (erealIndicator D) a

/-- Defining subdifferential formula for `normalCone`. -/
theorem normalCone_def (D : Set X) (a : X) :
    normalCone D a = subdifferential (weakDualPairing ℝ X).flip (erealIndicator D) a := (rfl)

/-- Optimality of `xBar` for the linearly perturbed optimization problem `(P_{x^*})`:
minimizing `f x - xStar x` subject to `x ∈ solutionSet C f_`. -/
def IsOptimalPerturbed (C : Set X) (f_ : I → X → EReal) (f : X → EReal)
    (xStar : WeakDual ℝ X) (xBar : X) : Prop :=
  xBar ∈ solutionSet C f_ ∧
    IsMinOn (fun x ↦ f x - (xStar x : EReal)) (solutionSet C f_) xBar

/-- Defining equivalence for `IsOptimalPerturbed`. -/
theorem isOptimalPerturbed_def (C : Set X) (f_ : I → X → EReal) (f : X → EReal)
    (xStar : WeakDual ℝ X) (xBar : X) :
    IsOptimalPerturbed C f_ f xStar xBar ↔
      xBar ∈ solutionSet C f_ ∧
        IsMinOn (fun x ↦ f x - (xStar x : EReal)) (solutionSet C f_) xBar :=
  (Iff.rfl)

/-- Simp characterization of `IsOptimalPerturbed`. -/
@[simp, grind =]
theorem isOptimalPerturbed_iff {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    {xStar : WeakDual ℝ X} {xBar : X} :
    IsOptimalPerturbed C f_ f xStar xBar ↔
      xBar ∈ solutionSet C f_ ∧
        IsMinOn (fun x ↦ f x - (xStar x : EReal)) (solutionSet C f_) xBar :=
  (Iff.rfl)

end CharacteristicConeAndOpt

end Papers.arxiv_2305_18749

end
end
