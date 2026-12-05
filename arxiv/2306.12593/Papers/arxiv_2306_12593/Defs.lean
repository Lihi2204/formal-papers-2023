module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Vander Woude, Peter Dixon, A. Pavan,
   Jamie Radcliffe, N. V. Vinodchandran, "Neighborhood Variants of the KKM Lemma, Lebesgue
   Covering Theorem, and Sperner's Lemma on the Cube", arXiv:2306.12593v1,
   https://arxiv.org/abs/2306.12593v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.CubicalKKM
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Neighborhood KKM, Lebesgue, and Sperner Theorems

This module formalizes the foundational definitions and basic equivalences from Section 1
(`1_introduction.tex:23-35, 50-52, 60, 221-232, 249-251`) and Section 2 (`2_proof.tex:32`) of
Vander Woude, Dixon, Pavan, Radcliffe, and Vinodchandran, *Neighborhood Variants of the KKM Lemma,
Lebesgue Covering Theorem, and Sperner's Lemma on the Cube* (`arXiv:2306.12593`), building
directly on `PaperLib.Topology.FixedPoint.CubicalKKM`.

## Main declarations

- `NoOppositeFaces`: sets avoiding opposite faces of `[0, 1]^d`, characterized both via
  `CubicalKKM.OppositeFaces` and via `ℓ_∞` distances `dist x y ≠ 1`.
- `IsSLKKMColoring`, `IsFiniteSLKKMColoring`: Sperner–Lebesgue–Knaster–Kuratowski–Mazurkiewicz
  colorings `χ : Λ → C` and their finite-codomain specialization, together with injective
  relabeling, range restriction, and the `2 ^ d ≤ (Set.range χ).encard` corner lower bound.
- `centeredCube`, `centeredToUnit`, `unitToCentered`: the centered cube `[-1 / 2, 1 / 2]^d` and
  its isometric coordinate shift bijection with `CubicalKKM.unitCube d`.
- `openBallColors`, `closedBallColors`: color sets intersected by open and closed `ℓ_∞` balls.
- `IsProximate`, `proximateGrid`: `ρ`-proximate subsets of `[0, 1]^d`, all three equivalent
  rephrasings, corner inclusion, `[0, 1]^d` at `ρ = 0`, and the `ρ`-grid witness.
- `orthantColoring`: explicit `2 ^ d`-color finite SLKKM coloring witnessing non-vacuity.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2306_12593

open Set CubicalKKM
open scoped Pointwise

section OppositeFacesSets

/-- A subset `S ⊆ Fin d → ℝ` contains no pair of points lying on opposite faces of `[0, 1]^d`. -/
def NoOppositeFaces {d : ℕ} (S : Set (Fin d → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ OnOppositeFaces x y

/-- Unfolding identity for `NoOppositeFaces`. -/
theorem noOppositeFaces_def {d : ℕ} (S : Set (Fin d → ℝ)) :
    NoOppositeFaces S = (∀ x ∈ S, ∀ y ∈ S, ¬ OnOppositeFaces x y) := (rfl)

/-- Characterization of `NoOppositeFaces`. -/
theorem noOppositeFaces_iff {d : ℕ} {S : Set (Fin d → ℝ)} :
    NoOppositeFaces S ↔ ∀ x ∈ S, ∀ y ∈ S, ¬ OnOppositeFaces x y := Iff.rfl

/-- `NoOppositeFaces S` holds iff for every pair of opposite faces `F, F'` of `[0, 1]^d`, at
least one of `S ∩ F` and `S ∩ F'` is empty. -/
theorem noOppositeFaces_iff_oppositeFaces {d : ℕ} {S : Set (Fin d → ℝ)} :
    NoOppositeFaces S ↔
      ∀ F F' : Set (Fin d → ℝ), OppositeFaces F F' → S ∩ F = ∅ ∨ S ∩ F' = ∅ := by
  rw [noOppositeFaces_iff]
  constructor
  · intro hS F F' hOpp
    by_contra hne
    push Not at hne
    obtain ⟨⟨x, hxS, hxF⟩, ⟨y, hyS, hyF'⟩⟩ := hne
    exact hS x hxS y hyS (onOppositeFaces_iff_exists_oppositeFaces.mpr ⟨F, F', hOpp, hxF, hyF'⟩)
  · intro hF x hxS y hyS hOpp
    obtain ⟨F, F', hOppF, hxF, hyF'⟩ := onOppositeFaces_iff_exists_oppositeFaces.mp hOpp
    rcases hF F F' hOppF with hEmpty | hEmpty
    · exact (Set.eq_empty_iff_forall_notMem.mp hEmpty) x ⟨hxS, hxF⟩
    · exact (Set.eq_empty_iff_forall_notMem.mp hEmpty) y ⟨hyS, hyF'⟩

/-- For `S ⊆ unitCube d`, `NoOppositeFaces S` holds iff no two points of `S` are at `ℓ_∞`
distance `1`. -/
theorem noOppositeFaces_iff_dist_ne_one {d : ℕ} {S : Set (Fin d → ℝ)} (hS : S ⊆ unitCube d) :
    NoOppositeFaces S ↔ ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1 := by
  rw [noOppositeFaces_iff]
  refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ ?_
  rw [onOppositeFaces_iff_dist_eq_one (hS hx) (hS hy)]

end OppositeFacesSets

section SLKKMColorings

/-- An SLKKM coloring of `Λ ⊆ Fin d → ℝ` is a coloring `χ : Λ → C` that never assigns the same
color to two points lying on opposite faces of `[0, 1]^d`. -/
def IsSLKKMColoring {d : ℕ} {C : Type*} (Λ : Set (Fin d → ℝ)) (χ : Λ → C) : Prop :=
  ∀ x y : Λ, OnOppositeFaces x.1 y.1 → χ x ≠ χ y

/-- Unfolding identity for `IsSLKKMColoring`. -/
theorem isSLKKMColoring_def {d : ℕ} {C : Type*} (Λ : Set (Fin d → ℝ)) (χ : Λ → C) :
    IsSLKKMColoring Λ χ = (∀ x y : Λ, OnOppositeFaces x.1 y.1 → χ x ≠ χ y) := (rfl)

/-- Characterization of `IsSLKKMColoring`. -/
theorem isSLKKMColoring_iff {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} {χ : Λ → C} :
    IsSLKKMColoring Λ χ ↔ ∀ x y : Λ, OnOppositeFaces x.1 y.1 → χ x ≠ χ y := Iff.rfl

/-- An SLKKM coloring assigns distinct colors to points on opposite faces. -/
theorem IsSLKKMColoring.ne_of_onOppositeFaces {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)}
    {χ : Λ → C} (hχ : IsSLKKMColoring Λ χ) {x y : Λ} (hxy : OnOppositeFaces x.1 y.1) :
    χ x ≠ χ y :=
  hχ x y hxy

/-- An SLKKM coloring assigns distinct colors to two points of `[0, 1]^d` differing as `0` and
`1` in some coordinate. -/
theorem IsSLKKMColoring.ne_of_coord_zero_one {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)}
    {χ : Λ → C} (hχ : IsSLKKMColoring Λ χ) {x y : Λ} (hx : x.1 ∈ unitCube d)
    (hy : y.1 ∈ unitCube d) {i : Fin d} (h0 : x.1 i = 0) (h1 : y.1 i = 1) :
    χ x ≠ χ y :=
  hχ x y (onOppositeFaces_iff.mpr ⟨hx, hy, i, Or.inl ⟨h0, h1⟩⟩)

/-- Post-composing an SLKKM coloring with an injective map yields an SLKKM coloring. -/
theorem IsSLKKMColoring.comp_inj {d : ℕ} {C C' : Type*} {Λ : Set (Fin d → ℝ)} {χ : Λ → C}
    (hχ : IsSLKKMColoring Λ χ) {f : C → C'} (hf : Function.Injective f) :
    IsSLKKMColoring Λ (f ∘ χ) :=
  fun x y hxy h ↦ hχ x y hxy (hf h)

/-- Restricting the codomain of an SLKKM coloring to `Set.range χ` preserves `IsSLKKMColoring`. -/
theorem IsSLKKMColoring.rangeRestrict {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} {χ : Λ → C}
    (hχ : IsSLKKMColoring Λ χ) : IsSLKKMColoring Λ (Set.rangeFactorization χ) :=
  fun x y hxy h ↦ hχ x y hxy (congrArg Subtype.val h)

/-- Every color class of an SLKKM coloring avoids opposite faces. -/
theorem IsSLKKMColoring.noOppositeFaces_preimage {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)}
    {χ : Λ → C} (hχ : IsSLKKMColoring Λ χ) (c : C) :
    NoOppositeFaces (Subtype.val '' (χ ⁻¹' {c})) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  exact hχ x y hxy (hx.trans hy.symm)

/-- If `Λ` contains all Boolean vertices of `[0, 1]^d`, any SLKKM coloring of `Λ` uses at least
`2 ^ d` colors. -/
theorem IsSLKKMColoring.two_pow_le_encard_range {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)}
    {χ : Λ → C} (hχ : IsSLKKMColoring Λ χ) (hV : ∀ v : Fin d → Bool, vertexVec v ∈ Λ) :
    (2 ^ d : ℕ∞) ≤ (Set.range χ).encard := by
  let f : (Fin d → Bool) → C := fun v ↦ χ ⟨vertexVec v, hV v⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_contra hne
    exact hχ ⟨vertexVec u, hV u⟩ ⟨vertexVec v, hV v⟩
      (onOppositeFaces_vertexVec_of_ne hne) huv
  have hsub : Set.range f ⊆ Set.range χ := by
    rintro c ⟨v, rfl⟩
    exact ⟨⟨vertexVec v, hV v⟩, rfl⟩
  have henc : (Set.range f).encard = (2 ^ d : ℕ∞) := by
    rw [← Set.image_univ, hf_inj.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard,
      Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact henc ▸ Set.encard_le_encard hsub

/-- A finite SLKKM coloring is an SLKKM coloring whose codomain is finite. -/
def IsFiniteSLKKMColoring {d : ℕ} {C : Type*} (Λ : Set (Fin d → ℝ)) (χ : Λ → C) : Prop :=
  Finite C ∧ IsSLKKMColoring Λ χ

/-- Unfolding identity for `IsFiniteSLKKMColoring`. -/
theorem isFiniteSLKKMColoring_def {d : ℕ} {C : Type*} (Λ : Set (Fin d → ℝ)) (χ : Λ → C) :
    IsFiniteSLKKMColoring Λ χ = (Finite C ∧ IsSLKKMColoring Λ χ) := (rfl)

/-- Characterization of `IsFiniteSLKKMColoring`. -/
theorem isFiniteSLKKMColoring_iff {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} {χ : Λ → C} :
    IsFiniteSLKKMColoring Λ χ ↔ Finite C ∧ IsSLKKMColoring Λ χ := Iff.rfl

/-- Extract the underlying `IsSLKKMColoring` from `IsFiniteSLKKMColoring`. -/
theorem IsFiniteSLKKMColoring.isSLKKMColoring {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)}
    {χ : Λ → C} (hχ : IsFiniteSLKKMColoring Λ χ) : IsSLKKMColoring Λ χ :=
  hχ.2

/-- Extract `Finite C` from `IsFiniteSLKKMColoring`. -/
theorem IsFiniteSLKKMColoring.finite {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)}
    {χ : Λ → C} (hχ : IsFiniteSLKKMColoring Λ χ) : Finite C :=
  hχ.1

end SLKKMColorings

section CenteredCube

/-- The centered unit $d$-cube `[-1 / 2, 1 / 2]^d` in `Fin d → ℝ`. -/
noncomputable def centeredCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.Icc (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))

/-- Unfolding identity for `centeredCube`. -/
theorem centeredCube_def (d : ℕ) :
    centeredCube d = Set.Icc (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) := (rfl)

/-- Coordinatewise characterization of membership in `centeredCube d`. -/
@[simp, grind =]
theorem mem_centeredCube_iff {d : ℕ} {y : Fin d → ℝ} :
    y ∈ centeredCube d ↔ ∀ i : Fin d, -1 / 2 ≤ y i ∧ y i ≤ 1 / 2 := by
  rw [centeredCube_def, Set.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- Translation from the centered cube `[-1 / 2, 1 / 2]^d` to the unit cube `[0, 1]^d`. -/
noncomputable def centeredToUnit {d : ℕ} (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ y i + 1 / 2

/-- Unfolding identity for `centeredToUnit`. -/
theorem centeredToUnit_def {d : ℕ} (y : Fin d → ℝ) :
    centeredToUnit y = fun i ↦ y i + 1 / 2 := (rfl)

/-- Coordinatewise evaluation of `centeredToUnit`. -/
@[simp, grind =]
theorem centeredToUnit_apply {d : ℕ} (y : Fin d → ℝ) (i : Fin d) :
    centeredToUnit y i = y i + 1 / 2 := (rfl)

/-- Translation from the unit cube `[0, 1]^d` to the centered cube `[-1 / 2, 1 / 2]^d`. -/
noncomputable def unitToCentered {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ x i - 1 / 2

/-- Unfolding identity for `unitToCentered`. -/
theorem unitToCentered_def {d : ℕ} (x : Fin d → ℝ) :
    unitToCentered x = fun i ↦ x i - 1 / 2 := (rfl)

/-- Coordinatewise evaluation of `unitToCentered`. -/
@[simp, grind =]
theorem unitToCentered_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    unitToCentered x i = x i - 1 / 2 := (rfl)

/-- `centeredToUnit` and `unitToCentered` are right inverses. -/
@[simp]
theorem centeredToUnit_unitToCentered {d : ℕ} (x : Fin d → ℝ) :
    centeredToUnit (unitToCentered x) = x := by
  ext i
  simp [centeredToUnit_apply, unitToCentered_apply]

/-- `unitToCentered` and `centeredToUnit` are right inverses. -/
@[simp]
theorem unitToCentered_centeredToUnit {d : ℕ} (y : Fin d → ℝ) :
    unitToCentered (centeredToUnit y) = y := by
  ext i
  simp [centeredToUnit_apply, unitToCentered_apply]

/-- `centeredToUnit y ∈ unitCube d` iff `y ∈ centeredCube d`. -/
theorem mem_unitCube_centeredToUnit_iff {d : ℕ} {y : Fin d → ℝ} :
    centeredToUnit y ∈ unitCube d ↔ y ∈ centeredCube d := by
  simp only [mem_unitCube_iff, mem_centeredCube_iff, centeredToUnit_apply]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> constructor <;> linarith

/-- `unitToCentered x ∈ centeredCube d` iff `x ∈ unitCube d`. -/
theorem mem_centeredCube_unitToCentered_iff {d : ℕ} {x : Fin d → ℝ} :
    unitToCentered x ∈ centeredCube d ↔ x ∈ unitCube d := by
  simp only [mem_unitCube_iff, mem_centeredCube_iff, unitToCentered_apply]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> constructor <;> linarith

/-- `centeredToUnit` is an isometry. -/
@[simp]
theorem dist_centeredToUnit {d : ℕ} (y₁ y₂ : Fin d → ℝ) :
    dist (centeredToUnit y₁) (centeredToUnit y₂) = dist y₁ y₂ := by
  have h₁ : centeredToUnit y₁ = y₁ + fun _ ↦ (1 / 2 : ℝ) := rfl
  have h₂ : centeredToUnit y₂ = y₂ + fun _ ↦ (1 / 2 : ℝ) := rfl
  rw [h₁, h₂, dist_add_right]

/-- `unitToCentered` is an isometry. -/
@[simp]
theorem dist_unitToCentered {d : ℕ} (x₁ x₂ : Fin d → ℝ) :
    dist (unitToCentered x₁) (unitToCentered x₂) = dist x₁ x₂ := by
  have h₁ : unitToCentered x₁ = x₁ - fun _ ↦ (1 / 2 : ℝ) := rfl
  have h₂ : unitToCentered x₂ = x₂ - fun _ ↦ (1 / 2 : ℝ) := rfl
  rw [h₁, h₂, dist_sub_right]

/-- `centeredToUnit` maps `centeredCube d` onto `unitCube d`. -/
@[simp]
theorem image_centeredToUnit_centeredCube (d : ℕ) :
    centeredToUnit '' centeredCube d = unitCube d := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨unitToCentered x, mem_centeredCube_unitToCentered_iff.mpr hx,
    centeredToUnit_unitToCentered x⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact mem_unitCube_centeredToUnit_iff.mpr hy

/-- `unitToCentered` maps `unitCube d` onto `centeredCube d`. -/
@[simp]
theorem image_unitToCentered_unitCube (d : ℕ) :
    unitToCentered '' unitCube d = centeredCube d := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨centeredToUnit y, mem_unitCube_centeredToUnit_iff.mpr hy,
    unitToCentered_centeredToUnit y⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact mem_centeredCube_unitToCentered_iff.mpr hx

/-- `centeredToUnit` maps open balls to translated open balls. -/
@[simp]
theorem centeredToUnit_ball {d : ℕ} (p : Fin d → ℝ) (ε : ℝ) :
    centeredToUnit '' Metric.ball p ε = Metric.ball (centeredToUnit p) ε := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Metric.mem_ball, dist_centeredToUnit]
    exact hy
  · intro hx
    refine ⟨unitToCentered x, ?_, centeredToUnit_unitToCentered x⟩
    rw [Metric.mem_ball, ← dist_centeredToUnit, centeredToUnit_unitToCentered]
    exact hx

/-- `unitToCentered` maps open balls to translated open balls. -/
@[simp]
theorem unitToCentered_ball {d : ℕ} (p : Fin d → ℝ) (ε : ℝ) :
    unitToCentered '' Metric.ball p ε = Metric.ball (unitToCentered p) ε := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_unitToCentered]
    exact hx
  · intro hy
    refine ⟨centeredToUnit y, ?_, unitToCentered_centeredToUnit y⟩
    rw [Metric.mem_ball, ← dist_unitToCentered, unitToCentered_centeredToUnit]
    exact hy

/-- `centeredToUnit` maps closed balls to translated closed balls. -/
@[simp]
theorem centeredToUnit_closedBall {d : ℕ} (p : Fin d → ℝ) (ε : ℝ) :
    centeredToUnit '' Metric.closedBall p ε = Metric.closedBall (centeredToUnit p) ε := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_centeredToUnit]
    exact hy
  · intro hx
    refine ⟨unitToCentered x, ?_, centeredToUnit_unitToCentered x⟩
    rw [Metric.mem_closedBall, ← dist_centeredToUnit, centeredToUnit_unitToCentered]
    exact hx

/-- `unitToCentered` maps closed balls to translated closed balls. -/
@[simp]
theorem unitToCentered_closedBall {d : ℕ} (p : Fin d → ℝ) (ε : ℝ) :
    unitToCentered '' Metric.closedBall p ε = Metric.closedBall (unitToCentered p) ε := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_unitToCentered]
    exact hx
  · intro hy
    refine ⟨centeredToUnit y, ?_, unitToCentered_centeredToUnit y⟩
    rw [Metric.mem_closedBall, ← dist_unitToCentered, unitToCentered_centeredToUnit]
    exact hy

end CenteredCube

section BallColors

/-- The set of colors appearing at points of `Λ` inside the open `ℓ_∞` ball `Metric.ball p ε`. -/
def openBallColors {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} (χ : Λ → C)
    (p : Fin d → ℝ) (ε : ℝ) : Set C :=
  {c : C | ∃ x : Λ, x.1 ∈ Metric.ball p ε ∧ χ x = c}

/-- Unfolding identity for `openBallColors`. -/
theorem openBallColors_def {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} (χ : Λ → C)
    (p : Fin d → ℝ) (ε : ℝ) :
    openBallColors χ p ε = {c : C | ∃ x : Λ, x.1 ∈ Metric.ball p ε ∧ χ x = c} := (rfl)

/-- Membership characterization for `openBallColors`. -/
@[simp, grind =]
theorem mem_openBallColors_iff {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} (χ : Λ → C)
    (p : Fin d → ℝ) (ε : ℝ) (c : C) :
    c ∈ openBallColors χ p ε ↔ ∃ x : Λ, x.1 ∈ Metric.ball p ε ∧ χ x = c := Iff.rfl

/-- The set of colors appearing at points of `Λ` inside the closed `ℓ_∞` ball
`Metric.closedBall p ε`. -/
def closedBallColors {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} (χ : Λ → C)
    (p : Fin d → ℝ) (ε : ℝ) : Set C :=
  {c : C | ∃ x : Λ, x.1 ∈ Metric.closedBall p ε ∧ χ x = c}

/-- Unfolding identity for `closedBallColors`. -/
theorem closedBallColors_def {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} (χ : Λ → C)
    (p : Fin d → ℝ) (ε : ℝ) :
    closedBallColors χ p ε = {c : C | ∃ x : Λ, x.1 ∈ Metric.closedBall p ε ∧ χ x = c} := (rfl)

/-- Membership characterization for `closedBallColors`. -/
@[simp, grind =]
theorem mem_closedBallColors_iff {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} (χ : Λ → C)
    (p : Fin d → ℝ) (ε : ℝ) (c : C) :
    c ∈ closedBallColors χ p ε ↔ ∃ x : Λ, x.1 ∈ Metric.closedBall p ε ∧ χ x = c := Iff.rfl

/-- Every color hit by an open ball is also hit by the closed ball of the same radius. -/
theorem openBallColors_subset_closedBallColors {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)}
    (χ : Λ → C) (p : Fin d → ℝ) (ε : ℝ) :
    openBallColors χ p ε ⊆ closedBallColors χ p ε := by
  rintro c ⟨x, hx, rfl⟩
  exact ⟨x, Metric.ball_subset_closedBall hx, rfl⟩

/-- `openBallColors χ p` is monotone in the radius `ε`. -/
theorem openBallColors_mono {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} (χ : Λ → C)
    (p : Fin d → ℝ) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    openBallColors χ p ε₁ ⊆ openBallColors χ p ε₂ := by
  rintro c ⟨x, hx, rfl⟩
  exact ⟨x, Metric.ball_subset_ball h hx, rfl⟩

/-- `closedBallColors χ p` is monotone in the radius `ε`. -/
theorem closedBallColors_mono {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} (χ : Λ → C)
    (p : Fin d → ℝ) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    closedBallColors χ p ε₁ ⊆ closedBallColors χ p ε₂ := by
  rintro c ⟨x, hx, rfl⟩
  exact ⟨x, Metric.closedBall_subset_closedBall h hx, rfl⟩

/-- `openBallColors χ p ε` is a subset of `Set.range χ`. -/
theorem openBallColors_subset_range {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} (χ : Λ → C)
    (p : Fin d → ℝ) (ε : ℝ) :
    openBallColors χ p ε ⊆ Set.range χ := by
  rintro c ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

/-- `closedBallColors χ p ε` is a subset of `Set.range χ`. -/
theorem closedBallColors_subset_range {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)} (χ : Λ → C)
    (p : Fin d → ℝ) (ε : ℝ) :
    closedBallColors χ p ε ⊆ Set.range χ := by
  rintro c ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

/-- If `ε' < ε`, every color hit by `Metric.closedBall p ε'` is hit by `Metric.ball p ε`. -/
theorem closedBallColors_subset_openBallColors_of_lt {d : ℕ} {C : Type*} {Λ : Set (Fin d → ℝ)}
    (χ : Λ → C) (p : Fin d → ℝ) {ε' ε : ℝ} (h : ε' < ε) :
    closedBallColors χ p ε' ⊆ openBallColors χ p ε := by
  rintro c ⟨x, hx, rfl⟩
  exact ⟨x, Metric.closedBall_subset_ball h hx, rfl⟩

end BallColors

section Proximate

/-- A subset `Λ ⊆ [0, 1]^d` is `ρ`-proximate (`0 ≤ ρ`) if every point `x` in any cube face `F`
lies at `ℓ_∞` distance at most `ρ` from some point `y ∈ F ∩ Λ`. -/
def IsProximate {d : ℕ} (Λ : Set (Fin d → ℝ)) (ρ : ℝ) : Prop :=
  Λ ⊆ unitCube d ∧ 0 ≤ ρ ∧
    ∀ F : Set (Fin d → ℝ), IsCubeFace F → ∀ x ∈ F, ∃ y ∈ F ∩ Λ, dist x y ≤ ρ

/-- Unfolding identity for `IsProximate`. -/
theorem isProximate_def {d : ℕ} (Λ : Set (Fin d → ℝ)) (ρ : ℝ) :
    IsProximate Λ ρ = (Λ ⊆ unitCube d ∧ 0 ≤ ρ ∧
      ∀ F : Set (Fin d → ℝ), IsCubeFace F → ∀ x ∈ F, ∃ y ∈ F ∩ Λ, dist x y ≤ ρ) := (rfl)

/-- Characterization of `IsProximate`. -/
theorem isProximate_iff {d : ℕ} {Λ : Set (Fin d → ℝ)} {ρ : ℝ} :
    IsProximate Λ ρ ↔ Λ ⊆ unitCube d ∧ 0 ≤ ρ ∧
      ∀ F : Set (Fin d → ℝ), IsCubeFace F → ∀ x ∈ F, ∃ y ∈ F ∩ Λ, dist x y ≤ ρ := Iff.rfl

/-- Equivalent rephrasing of `IsProximate` via nonemptiness of `F ∩ Λ ∩ Metric.closedBall x ρ`. -/
theorem isProximate_iff_inter_closedBall_nonempty {d : ℕ} {Λ : Set (Fin d → ℝ)} {ρ : ℝ} :
    IsProximate Λ ρ ↔ Λ ⊆ unitCube d ∧ 0 ≤ ρ ∧
      ∀ F : Set (Fin d → ℝ), IsCubeFace F →
        ∀ x ∈ F, (F ∩ Λ ∩ Metric.closedBall x ρ).Nonempty := by
  rw [isProximate_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun F _ ↦ forall₂_congr fun x _ ↦ ?_
  constructor
  · rintro ⟨y, hy, hdist⟩
    exact ⟨y, hy, by rwa [Metric.mem_closedBall, dist_comm]⟩
  · rintro ⟨y, hy, hyb⟩
    exact ⟨y, hy, by rwa [dist_comm, ← Metric.mem_closedBall]⟩

/-- Equivalent rephrasing of `IsProximate` via covering every face `F` by closed balls centered
at `F ∩ Λ`. -/
theorem isProximate_iff_subset_iUnion_closedBall {d : ℕ} {Λ : Set (Fin d → ℝ)} {ρ : ℝ} :
    IsProximate Λ ρ ↔ Λ ⊆ unitCube d ∧ 0 ≤ ρ ∧
      ∀ F : Set (Fin d → ℝ), IsCubeFace F → F ⊆ ⋃ p ∈ F ∩ Λ, Metric.closedBall p ρ := by
  rw [isProximate_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun F _ ↦ ?_
  simp only [Set.subset_def, Set.mem_iUnion, exists_prop, Metric.mem_closedBall]

/-- Equivalent rephrasing of `IsProximate` via Minkowski sum `(F ∩ Λ) + Metric.closedBall 0 ρ`. -/
theorem isProximate_iff_subset_add_closedBall {d : ℕ} {Λ : Set (Fin d → ℝ)} {ρ : ℝ} :
    IsProximate Λ ρ ↔ Λ ⊆ unitCube d ∧ 0 ≤ ρ ∧
      ∀ F : Set (Fin d → ℝ), IsCubeFace F →
        F ⊆ (F ∩ Λ) + Metric.closedBall (0 : Fin d → ℝ) ρ := by
  rw [isProximate_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun F _ ↦ ?_
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · rintro ⟨y, hy, hdist⟩
    refine ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
    rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  · rintro ⟨y, hy, b, hb, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    change dist (y + b) y ≤ ρ
    rwa [dist_eq_norm, add_sub_cancel_left]

/-- Every `ρ`-proximate set contains all Boolean vertices `vertexVec v` of `[0, 1]^d`. -/
theorem IsProximate.vertexVec_mem {d : ℕ} {Λ : Set (Fin d → ℝ)} {ρ : ℝ}
    (hΛ : IsProximate Λ ρ) (v : Fin d → Bool) : vertexVec v ∈ Λ := by
  obtain ⟨y, ⟨hy_eq, hyΛ⟩, _⟩ :=
    hΛ.2.2 {vertexVec v} (isCubeFace_singleton_vertex v) (vertexVec v) rfl
  rw [Set.mem_singleton_iff] at hy_eq
  exact hy_eq ▸ hyΛ

/-- Every `ρ`-proximate set is nonempty (it contains the origin `vertexVec (fun _ ↦ false)`). -/
theorem IsProximate.nonempty {d : ℕ} {Λ : Set (Fin d → ℝ)} {ρ : ℝ}
    (hΛ : IsProximate Λ ρ) : Λ.Nonempty :=
  ⟨vertexVec (fun _ ↦ false), hΛ.vertexVec_mem _⟩

/-- The unit cube `[0, 1]^d` itself is `0`-proximate. -/
theorem isProximate_unitCube_zero (d : ℕ) : IsProximate (unitCube d) 0 :=
  ⟨Subset.rfl, le_rfl, fun _ hF x hx ↦ ⟨x, ⟨hx, isCubeFace_subset_unitCube hF hx⟩, by simp⟩⟩

/-- The uniform `ρ`-grid `{0, ρ, 2ρ, ..., ⌊1 / ρ⌋ρ, 1}^d` inside `[0, 1]^d`. -/
noncomputable def proximateGrid {d : ℕ} (ρ : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i = 1 ∨ ∃ k : ℕ, k ≤ Nat.floor (1 / ρ) ∧ x i = (k : ℝ) * ρ}

/-- Unfolding identity for `proximateGrid`. -/
theorem proximateGrid_def {d : ℕ} (ρ : ℝ) :
    proximateGrid ρ =
      {x : Fin d → ℝ | ∀ i, x i = 1 ∨ ∃ k : ℕ, k ≤ Nat.floor (1 / ρ) ∧ x i = (k : ℝ) * ρ} :=
  (rfl)

/-- Membership characterization for `proximateGrid`. -/
@[simp, grind =]
theorem mem_proximateGrid_iff {d : ℕ} {ρ : ℝ} {x : Fin d → ℝ} :
    x ∈ proximateGrid ρ ↔
      ∀ i, x i = 1 ∨ ∃ k : ℕ, k ≤ Nat.floor (1 / ρ) ∧ x i = (k : ℝ) * ρ :=
  Iff.rfl

/-- For `0 < ρ`, `proximateGrid ρ` is a `ρ`-proximate subset of `[0, 1]^d` (in particular for
every `ρ ∈ (0, 1]`). -/
theorem isProximate_proximateGrid {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    IsProximate (proximateGrid (d := d) ρ) ρ := by
  refine ⟨?_, hρ.le, fun F hF x hx ↦ ?_⟩
  · intro x hx
    refine mem_unitCube_iff.mpr fun i ↦ ?_
    rcases hx i with hi1 | ⟨k, hk, hxk⟩
    · rw [hi1]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [hxk]
      refine ⟨mul_nonneg (Nat.cast_nonneg k) hρ.le, ?_⟩
      have hk_le : (k : ℝ) ≤ 1 / ρ :=
        (Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg zero_le_one hρ.le))
      calc
        (k : ℝ) * ρ ≤ (1 / ρ) * ρ := mul_le_mul_of_nonneg_right hk_le hρ.le
        _ = 1 := one_div_mul_cancel hρ.ne'
  · obtain ⟨S, hS, rfl⟩ := isCubeFace_iff.mp hF
    have hx_mem : x ∈ unitCube d := isCubeFace_subset_unitCube (isCubeFace_iff.mpr ⟨S, hS, rfl⟩) hx
    have hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := mem_unitCube_iff.mp hx_mem
    let y : Fin d → ℝ := fun i ↦
      if S i = {1} then 1
      else if S i = {0} then 0
      else (Nat.floor (x i / ρ) : ℝ) * ρ
    have hyF : y ∈ Set.pi Set.univ S := by
      intro i _
      dsimp only [y]
      rcases hS i with h0 | h1 | hI
      · have hne : S i ≠ ({1} : Set ℝ) := fun h ↦ by
          have : (0 : ℝ) ∈ ({1} : Set ℝ) := (h0.symm.trans h) ▸ Set.mem_singleton 0
          norm_num at this
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_left_iff.mpr fun h ↦ absurd h0 h, h0]
        exact Set.mem_singleton 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, h1]
        exact Set.mem_singleton 1
      · have hne1 : S i ≠ ({1} : Set ℝ) := fun h ↦ by
          have : (0 : ℝ) ∈ ({1} : Set ℝ) := (hI.symm.trans h) ▸ ⟨le_rfl, zero_le_one⟩
          norm_num at this
        have hne0 : S i ≠ ({0} : Set ℝ) := fun h ↦ by
          have : (1 : ℝ) ∈ ({0} : Set ℝ) := (hI.symm.trans h) ▸ ⟨zero_le_one, le_rfl⟩
          norm_num at this
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne0, hI]
        refine ⟨mul_nonneg (Nat.cast_nonneg _) hρ.le, ?_⟩
        have hle : (Nat.floor (x i / ρ) : ℝ) ≤ x i / ρ :=
          Nat.floor_le (div_nonneg (hx01 i).1 hρ.le)
        calc
          (Nat.floor (x i / ρ) : ℝ) * ρ ≤ (x i / ρ) * ρ :=
              mul_le_mul_of_nonneg_right hle hρ.le
          _ = x i := div_mul_cancel₀ (x i) hρ.ne'
          _ ≤ 1 := (hx01 i).2
    have hy_grid : y ∈ proximateGrid (d := d) ρ := by
      intro i
      dsimp only [y]
      split_ifs with h1 h0
      · exact Or.inl rfl
      · exact Or.inr ⟨0, Nat.zero_le _, by simp⟩
      · refine Or.inr ⟨Nat.floor (x i / ρ), ?_, rfl⟩
        exact Nat.floor_mono (div_le_div_of_nonneg_right (hx01 i).2 hρ.le)
    have hdist : dist x y ≤ ρ := by
      rw [dist_pi_le_iff hρ.le]
      intro i
      have hxi : x i ∈ S i := hx i trivial
      dsimp only [y]
      rcases hS i with h0 | h1 | hI
      · have hne : S i ≠ ({1} : Set ℝ) := fun h ↦ by
          have : (0 : ℝ) ∈ ({1} : Set ℝ) := (h0.symm.trans h) ▸ Set.mem_singleton 0
          norm_num at this
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
        rw [h0, Set.mem_singleton_iff] at hxi
        rw [hxi, dist_self]
        exact hρ.le
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        rw [h1, Set.mem_singleton_iff] at hxi
        rw [hxi, dist_self]
        exact hρ.le
      · have hne1 : S i ≠ ({1} : Set ℝ) := fun h ↦ by
          have : (0 : ℝ) ∈ ({1} : Set ℝ) := (hI.symm.trans h) ▸ ⟨le_rfl, zero_le_one⟩
          norm_num at this
        have hne0 : S i ≠ ({0} : Set ℝ) := fun h ↦ by
          have : (1 : ℝ) ∈ ({0} : Set ℝ) := (hI.symm.trans h) ▸ ⟨zero_le_one, le_rfl⟩
          norm_num at this
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
        have hle : (Nat.floor (x i / ρ) : ℝ) * ρ ≤ x i := by
          have hfl := Nat.floor_le (div_nonneg (hx01 i).1 hρ.le)
          calc
            (Nat.floor (x i / ρ) : ℝ) * ρ ≤ (x i / ρ) * ρ :=
                mul_le_mul_of_nonneg_right hfl hρ.le
            _ = x i := div_mul_cancel₀ (x i) hρ.ne'
        have hlt : x i < (Nat.floor (x i / ρ) : ℝ) * ρ + ρ := by
          have hlt' : x i / ρ < (Nat.floor (x i / ρ) : ℝ) + 1 :=
            Nat.lt_floor_add_one (x i / ρ)
          have hmul := mul_lt_mul_of_pos_right hlt' hρ
          rw [div_mul_cancel₀ (x i) hρ.ne', add_mul, one_mul] at hmul
          exact hmul
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith, by linarith⟩
    exact ⟨y, ⟨hyF, hy_grid⟩, hdist⟩

end Proximate

section OrthantColoring

/-- The orthant coloring `unitCube d → (Fin d → Bool)` sending `x` to the indicator of which
coordinates satisfy `1 / 2 ≤ x i`. -/
noncomputable def orthantColoring (d : ℕ) : unitCube d → (Fin d → Bool) :=
  fun x i ↦ decide (1 / 2 ≤ x.1 i)

/-- Unfolding identity for `orthantColoring`. -/
theorem orthantColoring_def (d : ℕ) :
    orthantColoring d = fun x i ↦ decide (1 / 2 ≤ x.1 i) := (rfl)

/-- Coordinatewise evaluation of `orthantColoring`. -/
@[simp, grind =]
theorem orthantColoring_apply {d : ℕ} (x : unitCube d) (i : Fin d) :
    orthantColoring d x i = decide (1 / 2 ≤ x.1 i) := (rfl)

/-- `orthantColoring d` is a finite SLKKM coloring of `unitCube d`. -/
theorem isFiniteSLKKMColoring_orthantColoring (d : ℕ) :
    IsFiniteSLKKMColoring (unitCube d) (orthantColoring d) := by
  refine ⟨inferInstance, fun x y hxy hEq ↦ ?_⟩
  obtain ⟨_, _, i, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩ := onOppositeFaces_iff.mp hxy
  · have hi := congrFun hEq i
    simp only [orthantColoring_apply, h0, h1] at hi
    norm_num at hi
  · have hi := congrFun hEq i
    simp only [orthantColoring_apply, h0, h1] at hi
    norm_num at hi

/-- `orthantColoring d` is surjective onto `Fin d → Bool`. -/
theorem range_orthantColoring (d : ℕ) :
    Set.range (orthantColoring d) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  refine ⟨⟨vertexVec v, vertexVec_mem_unitCube v⟩, ?_⟩
  ext i
  cases hvi : v i
  · simp [orthantColoring_apply, hvi]
  · simp [orthantColoring_apply, hvi]; norm_num

/-- `orthantColoring d` uses exactly `2 ^ d` colors. -/
theorem encard_range_orthantColoring (d : ℕ) :
    (Set.range (orthantColoring d)).encard = 2 ^ d := by
  rw [range_orthantColoring, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fun,
    Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

end OrthantColoring

end Papers.arxiv_2306_12593
