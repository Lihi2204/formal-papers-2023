module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v2, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05156.SystemDefs

/-!
# Controllability and Stabilizability Definitions for Descriptor Systems

This module defines the five controllability concepts, three stabilizability concepts, and their
induced subsets on unconstrained and port-Hamiltonian descriptor system spaces studied in
Subsection 2.2 of `arXiv:2302.05156v2` (Ilchmann, Kirchhoff, and Schaller, *Port-Hamiltonian
descriptor systems are relative generically controllable and stabilizable*).

## Main declarations

* `Papers.arxiv_2302_05156.IsFreelyInitializable`, `IsImpulseControllable`,
  `IsBehaviourallyControllable`, `IsCompletelyControllable`, `IsStronglyControllable`: trajectory
  predicates for the five linear DAE controllability concepts.
* `Papers.arxiv_2302_05156.IsCompletelyStabilizable`, `IsStronglyStabilizable`,
  `IsBehaviourallyStabilizable`: trajectory predicates for the three linear DAE stabilizability
  concepts.
* `Papers.arxiv_2302_05156.ControllabilityConcept`, `StabilizabilityConcept`,
  `controllableSet*`, `stabilizableSet*`: enumerations and induced system subsets.

## Source correspondence

* Subsection 2.2 (`Def-Prop:Contr`, `eq:Hcontr`, `eq:dHcontr`, `Prop:Stab`)

## Formalization Notes

None in definitions; routine formalization conventions for locally integrable trajectories
(requiring continuity at evaluation instants `0` and `T` when prescribing pointwise state values
`x(0)` and `x(T)`, and measuring asymptotic essential suprema via `MeasureTheory.eLpNorm` at `⊤`
in `ℝ≥0∞`) are made explicit directly in the trajectory predicates.
-/

public section

namespace Papers.arxiv_2302_05156

open Matrix MeasureTheory Filter Topology
open scoped ENNReal

/-- Free initializability of `(E, A, B)`: for every initial state `x₀ ∈ 𝕜ⁿ`, there exists a
trajectory `(x, u) ∈ 𝔅_{[E, A, B]}` continuous at `0` with `x(0) = x₀`. -/
def IsFreelyInitializable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) : Prop :=
  ∀ x₀ : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B, ContinuousAt xu.1 0 ∧ xu.1 0 = x₀

theorem isFreelyInitializable_def {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsFreelyInitializable E A B =
      ∀ x₀ : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B, ContinuousAt xu.1 0 ∧ xu.1 0 = x₀ := by
  rfl

@[simp]
lemma isFreelyInitializable_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜} :
    IsFreelyInitializable E A B ↔
      ∀ x₀ : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B, ContinuousAt xu.1 0 ∧ xu.1 0 = x₀ := by
  rfl

/-- Impulse controllability of `(E, A, B)`: for every `x₀ ∈ 𝕜ⁿ`, there exists a trajectory
`(x, u) ∈ 𝔅_{[E, A, B]}` satisfying `E x₀ = E x(0)`. -/
def IsImpulseControllable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) : Prop :=
  ∀ x₀ : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B, E *ᵥ x₀ = E *ᵥ xu.1 0

theorem isImpulseControllable_def {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsImpulseControllable E A B =
      ∀ x₀ : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B, E *ᵥ x₀ = E *ᵥ xu.1 0 := by
  rfl

@[simp]
lemma isImpulseControllable_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜} :
    IsImpulseControllable E A B ↔
      ∀ x₀ : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B, E *ᵥ x₀ = E *ᵥ xu.1 0 := by
  rfl

/-- Behavioural controllability of `(E, A, B)`: any two trajectories `(x₁, u₁), (x₂, u₂)` in
`𝔅_{[E, A, B]}` can be concatenated via some `(x, u) ∈ 𝔅_{[E, A, B]}` over `[0, T]` for some
`T > 0`. -/
def IsBehaviourallyControllable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) : Prop :=
  ∀ xu₁ ∈ daeBehavior E A B, ∀ xu₂ ∈ daeBehavior E A B,
    ∃ T > (0 : ℝ), ∃ xu ∈ daeBehavior E A B,
      (∀ t : ℝ, t < 0 → xu.1 t = xu₁.1 t ∧ xu.2 t = xu₁.2 t) ∧
      (∀ t : ℝ, T < t → xu.1 t = xu₂.1 t ∧ xu.2 t = xu₂.2 t)

theorem isBehaviourallyControllable_def {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsBehaviourallyControllable E A B =
      ∀ xu₁ ∈ daeBehavior E A B, ∀ xu₂ ∈ daeBehavior E A B,
        ∃ T > (0 : ℝ), ∃ xu ∈ daeBehavior E A B,
          (∀ t : ℝ, t < 0 → xu.1 t = xu₁.1 t ∧ xu.2 t = xu₁.2 t) ∧
          (∀ t : ℝ, T < t → xu.1 t = xu₂.1 t ∧ xu.2 t = xu₂.2 t) := by
  rfl

@[simp]
lemma isBehaviourallyControllable_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜} :
    IsBehaviourallyControllable E A B ↔
      ∀ xu₁ ∈ daeBehavior E A B, ∀ xu₂ ∈ daeBehavior E A B,
        ∃ T > (0 : ℝ), ∃ xu ∈ daeBehavior E A B,
          (∀ t : ℝ, t < 0 → xu.1 t = xu₁.1 t ∧ xu.2 t = xu₁.2 t) ∧
          (∀ t : ℝ, T < t → xu.1 t = xu₂.1 t ∧ xu.2 t = xu₂.2 t) := by
  rfl

/-- Complete controllability of `(E, A, B)`: there exists a horizon `T > 0` such that for all
`x₀, x_T ∈ 𝕜ⁿ` there is a trajectory `(x, u) ∈ 𝔅_{[E, A, B]}` continuous at `0` and `T` with
`x(0) = x₀` and `x(T) = x_T`. -/
def IsCompletelyControllable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) : Prop :=
  ∃ T > (0 : ℝ), ∀ x₀ x_T : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B,
    ContinuousAt xu.1 0 ∧ ContinuousAt xu.1 T ∧ xu.1 0 = x₀ ∧ xu.1 T = x_T

theorem isCompletelyControllable_def {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsCompletelyControllable E A B =
      ∃ T > (0 : ℝ), ∀ x₀ x_T : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B,
        ContinuousAt xu.1 0 ∧ ContinuousAt xu.1 T ∧ xu.1 0 = x₀ ∧ xu.1 T = x_T := by
  rfl

@[simp]
lemma isCompletelyControllable_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜} :
    IsCompletelyControllable E A B ↔
      ∃ T > (0 : ℝ), ∀ x₀ x_T : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B,
        ContinuousAt xu.1 0 ∧ ContinuousAt xu.1 T ∧ xu.1 0 = x₀ ∧ xu.1 T = x_T := by
  rfl

/-- Strong controllability of `(E, A, B)`: there exists a horizon `T > 0` such that for all
`x₀, x_T ∈ 𝕜ⁿ` there is a trajectory `(x, u) ∈ 𝔅_{[E, A, B]}` satisfying `E x(0) = E x₀` and
`E x(T) = E x_T`. -/
def IsStronglyControllable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) : Prop :=
  ∃ T > (0 : ℝ), ∀ x₀ x_T : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B,
    E *ᵥ xu.1 0 = E *ᵥ x₀ ∧ E *ᵥ xu.1 T = E *ᵥ x_T

theorem isStronglyControllable_def {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsStronglyControllable E A B =
      ∃ T > (0 : ℝ), ∀ x₀ x_T : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B,
        E *ᵥ xu.1 0 = E *ᵥ x₀ ∧ E *ᵥ xu.1 T = E *ᵥ x_T := by
  rfl

@[simp]
lemma isStronglyControllable_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜} :
    IsStronglyControllable E A B ↔
      ∃ T > (0 : ℝ), ∀ x₀ x_T : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B,
        E *ᵥ xu.1 0 = E *ᵥ x₀ ∧ E *ᵥ xu.1 T = E *ᵥ x_T := by
  rfl

/-- Complete stabilizability of `(E, A, B)`: for every initial state `x₀ ∈ 𝕜ⁿ`, there exists a
trajectory `(x, u) ∈ 𝔅_{[E, A, B]}` continuous at `0` with `x(0) = x₀` and essential-supremum tail
`ess sup_{τ ≥ t} ‖x(τ)‖ → 0` as `t → ∞` (measured in `ℝ≥0∞` via `eLpNorm · ⊤`). -/
def IsCompletelyStabilizable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) : Prop :=
  ∀ x₀ : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B,
    ContinuousAt xu.1 0 ∧ xu.1 0 = x₀ ∧
      Tendsto (fun t : ℝ ↦ eLpNorm xu.1 ⊤ (volume.restrict (Set.Ici t))) atTop (𝓝 0)

theorem isCompletelyStabilizable_def {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsCompletelyStabilizable E A B =
      ∀ x₀ : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B,
        ContinuousAt xu.1 0 ∧ xu.1 0 = x₀ ∧
          Tendsto (fun t : ℝ ↦ eLpNorm xu.1 ⊤ (volume.restrict (Set.Ici t))) atTop (𝓝 0) := by
  rfl

@[simp]
lemma isCompletelyStabilizable_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜} :
    IsCompletelyStabilizable E A B ↔
      ∀ x₀ : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B,
        ContinuousAt xu.1 0 ∧ xu.1 0 = x₀ ∧
          Tendsto (fun t : ℝ ↦ eLpNorm xu.1 ⊤ (volume.restrict (Set.Ici t))) atTop (𝓝 0) := by
  rfl

/-- Strong stabilizability of `(E, A, B)`: for every `x₀ ∈ 𝕜ⁿ`, there exists
`(x, u) ∈ 𝔅_{[E, A, B]}` satisfying `E x(0) = E x₀` and `lim_{t → ∞} E x(t) = 0`. -/
def IsStronglyStabilizable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) : Prop :=
  ∀ x₀ : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B,
    E *ᵥ xu.1 0 = E *ᵥ x₀ ∧ Tendsto (fun t : ℝ ↦ E *ᵥ xu.1 t) atTop (𝓝 0)

theorem isStronglyStabilizable_def {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsStronglyStabilizable E A B =
      ∀ x₀ : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B,
        E *ᵥ xu.1 0 = E *ᵥ x₀ ∧ Tendsto (fun t : ℝ ↦ E *ᵥ xu.1 t) atTop (𝓝 0) := by
  rfl

@[simp]
lemma isStronglyStabilizable_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜} :
    IsStronglyStabilizable E A B ↔
      ∀ x₀ : Fin n → 𝕜, ∃ xu ∈ daeBehavior E A B,
        E *ᵥ xu.1 0 = E *ᵥ x₀ ∧ Tendsto (fun t : ℝ ↦ E *ᵥ xu.1 t) atTop (𝓝 0) := by
  rfl

/-- Behavioural stabilizability of `(E, A, B)`: every trajectory `(x, u) ∈ 𝔅_{[E, A, B]}` admits a
continuation `(x₁, u₁) ∈ 𝔅_{[E, A, B]}` agreeing with `(x, u)` on `(-∞, 0)` and satisfying
`lim_{t → ∞} ess sup_{τ ≥ t} ‖(x₁(τ), u₁(τ))‖ = 0`. -/
def IsBehaviourallyStabilizable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) : Prop :=
  ∀ xu ∈ daeBehavior E A B, ∃ xu₁ ∈ daeBehavior E A B,
    (∀ t : ℝ, t < 0 → xu.1 t = xu₁.1 t ∧ xu.2 t = xu₁.2 t) ∧
      Tendsto (fun t : ℝ ↦ eLpNorm (fun τ : ℝ ↦ (xu₁.1 τ, xu₁.2 τ)) ⊤
        (volume.restrict (Set.Ici t))) atTop (𝓝 0)

theorem isBehaviourallyStabilizable_def {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsBehaviourallyStabilizable E A B =
      ∀ xu ∈ daeBehavior E A B, ∃ xu₁ ∈ daeBehavior E A B,
        (∀ t : ℝ, t < 0 → xu.1 t = xu₁.1 t ∧ xu.2 t = xu₁.2 t) ∧
          Tendsto (fun t : ℝ ↦ eLpNorm (fun τ : ℝ ↦ (xu₁.1 τ, xu₁.2 τ)) ⊤
            (volume.restrict (Set.Ici t))) atTop (𝓝 0) := by
  rfl

@[simp]
lemma isBehaviourallyStabilizable_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜} :
    IsBehaviourallyStabilizable E A B ↔
      ∀ xu ∈ daeBehavior E A B, ∃ xu₁ ∈ daeBehavior E A B,
        (∀ t : ℝ, t < 0 → xu.1 t = xu₁.1 t ∧ xu.2 t = xu₁.2 t) ∧
          Tendsto (fun t : ℝ ↦ eLpNorm (fun τ : ℝ ↦ (xu₁.1 τ, xu₁.2 τ)) ⊤
            (volume.restrict (Set.Ici t))) atTop (𝓝 0) := by
  rfl

/-- Enumeration of the five controllability concepts for linear differential-algebraic systems. -/
inductive ControllabilityConcept : Type
  /-- Free initializability. -/
  | freelyInitializable
  /-- Impulse controllability. -/
  | impulse
  /-- Behavioural controllability. -/
  | behavioural
  /-- Complete controllability. -/
  | complete
  /-- Strong controllability. -/
  | strong
  deriving DecidableEq

/-- Predicate dispatching each of the five controllability concepts on a DAE triple `(E, A, B)`. -/
def IsDAEControllable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (c : ControllabilityConcept)
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) : Prop :=
  match c with
  | .freelyInitializable => IsFreelyInitializable E A B
  | .impulse => IsImpulseControllable E A B
  | .behavioural => IsBehaviourallyControllable E A B
  | .complete => IsCompletelyControllable E A B
  | .strong => IsStronglyControllable E A B

@[simp]
lemma isDAEControllable_freelyInitializable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsDAEControllable .freelyInitializable E A B ↔ IsFreelyInitializable E A B := by
  rfl

@[simp]
lemma isDAEControllable_impulse {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsDAEControllable .impulse E A B ↔ IsImpulseControllable E A B := by
  rfl

@[simp]
lemma isDAEControllable_behavioural {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsDAEControllable .behavioural E A B ↔ IsBehaviourallyControllable E A B := by
  rfl

@[simp]
lemma isDAEControllable_complete {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsDAEControllable .complete E A B ↔ IsCompletelyControllable E A B := by
  rfl

@[simp]
lemma isDAEControllable_strong {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsDAEControllable .strong E A B ↔ IsStronglyControllable E A B := by
  rfl

/-- Subset `S_{controllable} ⊆ Σ_{ℓ,n,m}` of unconstrained DAE triples satisfying `c`. -/
def controllableSet (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (c : ControllabilityConcept) :
    Set (DAETuple 𝕜 ℓ n m) :=
  { S | IsDAEControllable c S.1 S.2.1 S.2.2 }

theorem controllableSet_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (c : ControllabilityConcept) :
    controllableSet 𝕜 ℓ n m c = { S | IsDAEControllable c S.1 S.2.1 S.2.2 } := by
  rfl

@[simp]
lemma mem_controllableSet_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {c : ControllabilityConcept} {S : DAETuple 𝕜 ℓ n m} :
    S ∈ controllableSet 𝕜 ℓ n m c ↔ IsDAEControllable c S.1 S.2.1 S.2.2 := by
  rfl

/-- Subset `S_{controllable}^H ⊆ Σ_{ℓ,n,m}^H` of conservative port-Hamiltonian systems
satisfying `c`. -/
def controllableSetH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (c : ControllabilityConcept) :
    Set (ConservativePHTuple 𝕜 ℓ n m) :=
  { S ∈ sigmaH 𝕜 ℓ n m | conservativeToDAE S ∈ controllableSet 𝕜 ℓ n m c }

theorem controllableSetH_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (c : ControllabilityConcept) :
    controllableSetH 𝕜 ℓ n m c =
      { S ∈ sigmaH 𝕜 ℓ n m | conservativeToDAE S ∈ controllableSet 𝕜 ℓ n m c } := by
  rfl

@[simp]
lemma mem_controllableSetH_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {c : ControllabilityConcept} {S : ConservativePHTuple 𝕜 ℓ n m} :
    S ∈ controllableSetH 𝕜 ℓ n m c ↔
      S ∈ sigmaH 𝕜 ℓ n m ∧ IsDAEControllable c S.1 (S.2.1 * S.2.2.1) S.2.2.2 := by
  simp [controllableSetH, conservativeToDAE_def]

/-- Subset `S_{controllable}^{sdH} ⊆ Σ_{ℓ,n,m}^{sdH}` of semi-dissipative port-Hamiltonian systems
satisfying `c`. -/
def controllableSetSDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (c : ControllabilityConcept) :
    Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S ∈ sigmaSDH 𝕜 ℓ n m | dissipativeToDAE S ∈ controllableSet 𝕜 ℓ n m c }

theorem controllableSetSDH_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (c : ControllabilityConcept) :
    controllableSetSDH 𝕜 ℓ n m c =
      { S ∈ sigmaSDH 𝕜 ℓ n m | dissipativeToDAE S ∈ controllableSet 𝕜 ℓ n m c } := by
  rfl

@[simp]
lemma mem_controllableSetSDH_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {c : ControllabilityConcept} {S : DissipativePHTuple 𝕜 ℓ n m} :
    S ∈ controllableSetSDH 𝕜 ℓ n m c ↔
      S ∈ sigmaSDH 𝕜 ℓ n m ∧
        IsDAEControllable c S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2 := by
  simp [controllableSetSDH, dissipativeToDAE_def]

/-- Subset `S_{controllable}^{dH} ⊆ Σ_{ℓ,n,m}^{dH}` of dissipative port-Hamiltonian systems
satisfying `c`. -/
def controllableSetDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (c : ControllabilityConcept) :
    Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S ∈ sigmaDH 𝕜 ℓ n m | dissipativeToDAE S ∈ controllableSet 𝕜 ℓ n m c }

theorem controllableSetDH_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (c : ControllabilityConcept) :
    controllableSetDH 𝕜 ℓ n m c =
      { S ∈ sigmaDH 𝕜 ℓ n m | dissipativeToDAE S ∈ controllableSet 𝕜 ℓ n m c } := by
  rfl

@[simp]
lemma mem_controllableSetDH_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {c : ControllabilityConcept} {S : DissipativePHTuple 𝕜 ℓ n m} :
    S ∈ controllableSetDH 𝕜 ℓ n m c ↔
      S ∈ sigmaDH 𝕜 ℓ n m ∧
        IsDAEControllable c S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2 := by
  simp [controllableSetDH, dissipativeToDAE_def]

/-- Enumeration of the three stabilizability concepts for linear differential-algebraic systems. -/
inductive StabilizabilityConcept : Type
  /-- Complete stabilizability. -/
  | complete
  /-- Strong stabilizability. -/
  | strong
  /-- Behavioural stabilizability. -/
  | behavioural
  deriving DecidableEq

/-- Predicate dispatching each of the three stabilizability concepts on a DAE triple `(E, A, B)`. -/
def IsDAEStabilizable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (s : StabilizabilityConcept)
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) : Prop :=
  match s with
  | .complete => IsCompletelyStabilizable E A B
  | .strong => IsStronglyStabilizable E A B
  | .behavioural => IsBehaviourallyStabilizable E A B

@[simp]
lemma isDAEStabilizable_complete {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsDAEStabilizable .complete E A B ↔ IsCompletelyStabilizable E A B := by
  rfl

@[simp]
lemma isDAEStabilizable_strong {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsDAEStabilizable .strong E A B ↔ IsStronglyStabilizable E A B := by
  rfl

@[simp]
lemma isDAEStabilizable_behavioural {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsDAEStabilizable .behavioural E A B ↔ IsBehaviourallyStabilizable E A B := by
  rfl

/-- Subset `S_{stabilizable} ⊆ Σ_{ℓ,n,m}` of unconstrained DAE triples satisfying `s`. -/
def stabilizableSet (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (s : StabilizabilityConcept) :
    Set (DAETuple 𝕜 ℓ n m) :=
  { S | IsDAEStabilizable s S.1 S.2.1 S.2.2 }

theorem stabilizableSet_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (s : StabilizabilityConcept) :
    stabilizableSet 𝕜 ℓ n m s = { S | IsDAEStabilizable s S.1 S.2.1 S.2.2 } := by
  rfl

@[simp]
lemma mem_stabilizableSet_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {s : StabilizabilityConcept} {S : DAETuple 𝕜 ℓ n m} :
    S ∈ stabilizableSet 𝕜 ℓ n m s ↔ IsDAEStabilizable s S.1 S.2.1 S.2.2 := by
  rfl

/-- Subset `S_{stabilizable}^H ⊆ Σ_{ℓ,n,m}^H` of conservative port-Hamiltonian systems
satisfying `s`. -/
def stabilizableSetH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (s : StabilizabilityConcept) :
    Set (ConservativePHTuple 𝕜 ℓ n m) :=
  { S ∈ sigmaH 𝕜 ℓ n m | conservativeToDAE S ∈ stabilizableSet 𝕜 ℓ n m s }

theorem stabilizableSetH_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (s : StabilizabilityConcept) :
    stabilizableSetH 𝕜 ℓ n m s =
      { S ∈ sigmaH 𝕜 ℓ n m | conservativeToDAE S ∈ stabilizableSet 𝕜 ℓ n m s } := by
  rfl

@[simp]
lemma mem_stabilizableSetH_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {s : StabilizabilityConcept} {S : ConservativePHTuple 𝕜 ℓ n m} :
    S ∈ stabilizableSetH 𝕜 ℓ n m s ↔
      S ∈ sigmaH 𝕜 ℓ n m ∧ IsDAEStabilizable s S.1 (S.2.1 * S.2.2.1) S.2.2.2 := by
  simp [stabilizableSetH, conservativeToDAE_def]

/-- Subset `S_{stabilizable}^{sdH} ⊆ Σ_{ℓ,n,m}^{sdH}` of semi-dissipative port-Hamiltonian systems
satisfying `s`. -/
def stabilizableSetSDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (s : StabilizabilityConcept) :
    Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S ∈ sigmaSDH 𝕜 ℓ n m | dissipativeToDAE S ∈ stabilizableSet 𝕜 ℓ n m s }

theorem stabilizableSetSDH_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (s : StabilizabilityConcept) :
    stabilizableSetSDH 𝕜 ℓ n m s =
      { S ∈ sigmaSDH 𝕜 ℓ n m | dissipativeToDAE S ∈ stabilizableSet 𝕜 ℓ n m s } := by
  rfl

@[simp]
lemma mem_stabilizableSetSDH_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {s : StabilizabilityConcept} {S : DissipativePHTuple 𝕜 ℓ n m} :
    S ∈ stabilizableSetSDH 𝕜 ℓ n m s ↔
      S ∈ sigmaSDH 𝕜 ℓ n m ∧
        IsDAEStabilizable s S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2 := by
  simp [stabilizableSetSDH, dissipativeToDAE_def]

/-- Subset `S_{stabilizable}^{dH} ⊆ Σ_{ℓ,n,m}^{dH}` of dissipative port-Hamiltonian systems
satisfying `s`. -/
def stabilizableSetDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (s : StabilizabilityConcept) :
    Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S ∈ sigmaDH 𝕜 ℓ n m | dissipativeToDAE S ∈ stabilizableSet 𝕜 ℓ n m s }

theorem stabilizableSetDH_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) (s : StabilizabilityConcept) :
    stabilizableSetDH 𝕜 ℓ n m s =
      { S ∈ sigmaDH 𝕜 ℓ n m | dissipativeToDAE S ∈ stabilizableSet 𝕜 ℓ n m s } := by
  rfl

@[simp]
lemma mem_stabilizableSetDH_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {s : StabilizabilityConcept} {S : DissipativePHTuple 𝕜 ℓ n m} :
    S ∈ stabilizableSetDH 𝕜 ℓ n m s ↔
      S ∈ sigmaDH 𝕜 ℓ n m ∧
        IsDAEStabilizable s S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2 := by
  simp [stabilizableSetDH, dissipativeToDAE_def]

end Papers.arxiv_2302_05156
