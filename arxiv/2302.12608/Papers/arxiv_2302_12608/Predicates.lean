module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Cherniha, "Comments on the paper
   \"Solutions of Multitime Reaction-Diffusion PDE\"", arXiv:2302.12608,
   https://arxiv.org/abs/2302.12608v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12608/README.md.
-/

public import Papers.arxiv_2302_12608.Operators

/-!
# Classical Solution Predicates for Multitime Reaction-Diffusion PDEs and ODE Reductions

This module defines classical domain-restricted (`*On`) and global solution predicates on
`TauCeti.CoordinateSpace m × ℝ` and `TauCeti.CoordinateSpace m` for the multitime
reaction-diffusion-convection PDEs, linear first-order differential constraints, and reduced
ordinary differential equations studied in `arXiv:2302.12608`.

## Main declarations

* `Papers.arxiv_2302_12608.IsMultitimeRDSolOn`, `Papers.arxiv_2302_12608.IsMultitimeRDSol`:
  variable-coefficient multitime reaction-diffusion PDE.
* `Papers.arxiv_2302_12608.IsCanonicalRDSolOn`, `Papers.arxiv_2302_12608.IsCanonicalRDSol`:
  canonical constant-coefficient multitime reaction-diffusion PDE.
* `Papers.arxiv_2302_12608.IsConvectiveRDSolOn`, `Papers.arxiv_2302_12608.IsConvectiveRDSol`:
  canonical multitime reaction-diffusion-convection PDE.
* `Papers.arxiv_2302_12608.IsMultitimeConvectiveRDSolOn`,
  `Papers.arxiv_2302_12608.IsMultitimeConvectiveRDSol`: variable-coefficient convective PDE.
* `Papers.arxiv_2302_12608.IsHomogTransportSolOn`,
  `Papers.arxiv_2302_12608.IsHomogTransportSol`,
  `Papers.arxiv_2302_12608.IsMultitimeHomogTransportSolOn`,
  `Papers.arxiv_2302_12608.IsMultitimeHomogTransportSol`: homogeneous linear differential
  constraints.
* `Papers.arxiv_2302_12608.IsUnitTransportSolOn`, `Papers.arxiv_2302_12608.IsUnitTransportSol`,
  `Papers.arxiv_2302_12608.IsMultitimeUnitTransportSolOn`,
  `Papers.arxiv_2302_12608.IsMultitimeUnitTransportSol`: unit-rhs linear differential
  constraints.
* `Papers.arxiv_2302_12608.IsReductionODESolOn`, `Papers.arxiv_2302_12608.IsReductionODESol`:
  reduced ODE $\mu Y^{(n)}(y) - k Y'(y) + f(Y(y), \dots, Y^{(n-1)}(y)) = 0$.

## Source correspondence

* Source file: `main.tex`.
* `\label{1}`: `IsMultitimeRDSolOn`, `IsMultitimeRDSol`, `isMultitimeRDSolOn_two_iff`.
* `\label{2}`: `IsCanonicalRDSolOn`, `IsCanonicalRDSol`, `isCanonicalRDSolOn_two_iff`.
* `\label{2*}`: `IsConvectiveRDSolOn`, `IsConvectiveRDSol`, `IsMultitimeConvectiveRDSolOn`.
* `\label{4}`, `\label{8}`: `IsHomogTransportSolOn`, `IsHomogTransportSol`.
* `\label{5}`: `IsUnitTransportSolOn`, `IsUnitTransportSol`.
* `\label{10}`: `IsReductionODESolOn`, `IsReductionODESol`, `isReductionODESolOn_two_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12608

open Set TauCeti

section SolutionPredicates

variable {m n : ℕ} {h : Fin m → CoordinateSpace m → ℝ} {μ k : ℝ} {f : CoordinateSpace n → ℝ}
  {Ω Ω₁ Ω₂ : Set (CoordinateSpace m × ℝ)} {U U₁ U₂ : Set (CoordinateSpace m)} {S S₁ S₂ : Set ℝ}
  {u : CoordinateSpace m → ℝ → ℝ} {w v : CoordinateSpace m → ℝ} {Y : ℝ → ℝ}

/-- Classical solution predicate on `Ω ⊆ CoordinateSpace m × ℝ` for the variable-coefficient
multitime reaction-diffusion PDE
$\sum_{i=1}^m h^i(t)\,\partial_{t^i} u = \mu\,\partial_x^n u + f(u, \dots, \partial_x^{n-1} u)$,
guarded by joint differentiability in `(t, x)` and spatial $C^n$ regularity at `x`. -/
def IsMultitimeRDSolOn {m : ℕ} (n : ℕ) (h : Fin m → CoordinateSpace m → ℝ) (μ : ℝ)
    (f : CoordinateSpace n → ℝ) (Ω : Set (CoordinateSpace m × ℝ))
    (u : CoordinateSpace m → ℝ → ℝ) : Prop :=
  ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ n (u p.1) p.2 ∧
    multitimeTransportOp h (fun t ↦ u t p.2) p.1 =
      μ * iteratedDeriv n (u p.1) p.2 + f (spatialJet n (u p.1) p.2)

variable (n h μ f Ω u) in
theorem isMultitimeRDSolOn_def :
    IsMultitimeRDSolOn n h μ f Ω u =
      ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ n (u p.1) p.2 ∧
        multitimeTransportOp h (fun t ↦ u t p.2) p.1 =
          μ * iteratedDeriv n (u p.1) p.2 + f (spatialJet n (u p.1) p.2) := (rfl)

@[grind =] theorem isMultitimeRDSolOn_iff :
    IsMultitimeRDSolOn n h μ f Ω u ↔
      ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ n (u p.1) p.2 ∧
        multitimeTransportOp h (fun t ↦ u t p.2) p.1 =
          μ * iteratedDeriv n (u p.1) p.2 + f (spatialJet n (u p.1) p.2) := Iff.rfl

theorem IsMultitimeRDSolOn.mono (hu : IsMultitimeRDSolOn n h μ f Ω₂ u) (hΩ : Ω₁ ⊆ Ω₂) :
    IsMultitimeRDSolOn n h μ f Ω₁ u := fun p hp ↦ hu p (hΩ hp)

/-- Global classical solution predicate on `CoordinateSpace m × ℝ` for the variable-coefficient
multitime reaction-diffusion PDE. -/
def IsMultitimeRDSol {m : ℕ} (n : ℕ) (h : Fin m → CoordinateSpace m → ℝ) (μ : ℝ)
    (f : CoordinateSpace n → ℝ) (u : CoordinateSpace m → ℝ → ℝ) : Prop :=
  IsMultitimeRDSolOn n h μ f Set.univ u

variable (n h μ f u) in
theorem isMultitimeRDSol_def :
    IsMultitimeRDSol n h μ f u = IsMultitimeRDSolOn n h μ f Set.univ u := (rfl)

@[simp, grind =] theorem isMultitimeRDSolOn_univ_iff :
    IsMultitimeRDSolOn n h μ f Set.univ u ↔ IsMultitimeRDSol n h μ f u := Iff.rfl

@[grind =] theorem isMultitimeRDSol_iff :
    IsMultitimeRDSol n h μ f u ↔
      ∀ (t : CoordinateSpace m) (x : ℝ),
        DifferentiableAt ℝ (Function.uncurry u) (t, x) ∧ ContDiffAt ℝ n (u t) x ∧
          multitimeTransportOp h (fun s ↦ u s x) t =
            μ * iteratedDeriv n (u t) x + f (spatialJet n (u t) x) :=
  ⟨fun hu t x ↦ hu (t, x) trivial, fun hu p _ ↦ hu p.1 p.2⟩

theorem IsMultitimeRDSol.on_set (hu : IsMultitimeRDSol n h μ f u)
    (Ω : Set (CoordinateSpace m × ℝ)) : IsMultitimeRDSolOn n h μ f Ω u := hu.mono (subset_univ Ω)

/-- Ultra-parabolic $n = 2$ characterization of `IsMultitimeRDSolOn`, expanding the second-order
spatial derivative `iteratedDeriv 2 (u p.1) p.2` and the jet entries `u p.1 p.2` and
`deriv (u p.1) p.2`. -/
theorem isMultitimeRDSolOn_two_iff {f : CoordinateSpace 2 → ℝ} :
    IsMultitimeRDSolOn 2 h μ f Ω u ↔
      ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ 2 (u p.1) p.2 ∧
        multitimeTransportOp h (fun t ↦ u t p.2) p.1 =
          μ * iteratedDeriv 2 (u p.1) p.2 +
            f (WithLp.toLp 2 ![u p.1 p.2, deriv (u p.1) p.2]) := by
  simp only [isMultitimeRDSolOn_iff, Nat.cast_ofNat, spatialJet_two_eq]

/-- Classical solution predicate on `Ω ⊆ CoordinateSpace m × ℝ` for the canonical multitime
reaction-diffusion PDE
$\sum_{i=1}^m \partial_{\tau^i} u = \mu\,\partial_x^n u + f(u, \dots, \partial_x^{n-1} u)$. -/
def IsCanonicalRDSolOn {m : ℕ} (n : ℕ) (μ : ℝ) (f : CoordinateSpace n → ℝ)
    (Ω : Set (CoordinateSpace m × ℝ)) (u : CoordinateSpace m → ℝ → ℝ) : Prop :=
  ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ n (u p.1) p.2 ∧
    canonicalMultitimeOp (fun τ ↦ u τ p.2) p.1 =
      μ * iteratedDeriv n (u p.1) p.2 + f (spatialJet n (u p.1) p.2)

variable (n μ f Ω u) in
theorem isCanonicalRDSolOn_def :
    IsCanonicalRDSolOn n μ f Ω u =
      ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ n (u p.1) p.2 ∧
        canonicalMultitimeOp (fun τ ↦ u τ p.2) p.1 =
          μ * iteratedDeriv n (u p.1) p.2 + f (spatialJet n (u p.1) p.2) := (rfl)

@[grind =] theorem isCanonicalRDSolOn_iff :
    IsCanonicalRDSolOn n μ f Ω u ↔
      ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ n (u p.1) p.2 ∧
        canonicalMultitimeOp (fun τ ↦ u τ p.2) p.1 =
          μ * iteratedDeriv n (u p.1) p.2 + f (spatialJet n (u p.1) p.2) := Iff.rfl

theorem IsCanonicalRDSolOn.mono (hu : IsCanonicalRDSolOn n μ f Ω₂ u) (hΩ : Ω₁ ⊆ Ω₂) :
    IsCanonicalRDSolOn n μ f Ω₁ u := fun p hp ↦ hu p (hΩ hp)

/-- Global classical solution predicate on `CoordinateSpace m × ℝ` for the canonical multitime
reaction-diffusion PDE. -/
def IsCanonicalRDSol {m : ℕ} (n : ℕ) (μ : ℝ) (f : CoordinateSpace n → ℝ)
    (u : CoordinateSpace m → ℝ → ℝ) : Prop :=
  IsCanonicalRDSolOn n μ f Set.univ u

variable (n μ f u) in
theorem isCanonicalRDSol_def :
    IsCanonicalRDSol n μ f u = IsCanonicalRDSolOn n μ f Set.univ u := (rfl)

@[simp, grind =] theorem isCanonicalRDSolOn_univ_iff :
    IsCanonicalRDSolOn n μ f Set.univ u ↔ IsCanonicalRDSol n μ f u := Iff.rfl

@[grind =] theorem isCanonicalRDSol_iff :
    IsCanonicalRDSol n μ f u ↔
      ∀ (τ : CoordinateSpace m) (x : ℝ),
        DifferentiableAt ℝ (Function.uncurry u) (τ, x) ∧ ContDiffAt ℝ n (u τ) x ∧
          canonicalMultitimeOp (fun s ↦ u s x) τ =
            μ * iteratedDeriv n (u τ) x + f (spatialJet n (u τ) x) :=
  ⟨fun hu τ x ↦ hu (τ, x) trivial, fun hu p _ ↦ hu p.1 p.2⟩

theorem IsCanonicalRDSol.on_set (hu : IsCanonicalRDSol n μ f u)
    (Ω : Set (CoordinateSpace m × ℝ)) : IsCanonicalRDSolOn n μ f Ω u := hu.mono (subset_univ Ω)

/-- Ultra-parabolic $n = 2$ characterization of `IsCanonicalRDSolOn`. -/
theorem isCanonicalRDSolOn_two_iff {f : CoordinateSpace 2 → ℝ} :
    IsCanonicalRDSolOn 2 μ f Ω u ↔
      ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ 2 (u p.1) p.2 ∧
        canonicalMultitimeOp (fun τ ↦ u τ p.2) p.1 =
          μ * iteratedDeriv 2 (u p.1) p.2 +
            f (WithLp.toLp 2 ![u p.1 p.2, deriv (u p.1) p.2]) := by
  simp only [isCanonicalRDSolOn_iff, Nat.cast_ofNat, spatialJet_two_eq]

@[simp, grind =] theorem isMultitimeRDSolOn_const_one_iff :
    IsMultitimeRDSolOn n (fun _ _ ↦ 1) μ f Ω u ↔ IsCanonicalRDSolOn n μ f Ω u := by
  simp only [isMultitimeRDSolOn_iff, isCanonicalRDSolOn_iff, multitimeTransportOp_const_one]

@[simp, grind =] theorem isMultitimeRDSol_const_one_iff :
    IsMultitimeRDSol n (fun _ _ ↦ 1) μ f u ↔ IsCanonicalRDSol n μ f u :=
  isMultitimeRDSolOn_const_one_iff

/-- Classical solution predicate on `Ω ⊆ CoordinateSpace m × ℝ` for the canonical multitime
reaction-diffusion-convection PDE
$\sum_{i=1}^m \partial_{\tau^i} u = \mu\,\partial_x^n u - k\,\partial_x u +
f(u, \dots, \partial_x^{n-1} u)$. -/
def IsConvectiveRDSolOn {m : ℕ} (n : ℕ) (μ k : ℝ) (f : CoordinateSpace n → ℝ)
    (Ω : Set (CoordinateSpace m × ℝ)) (u : CoordinateSpace m → ℝ → ℝ) : Prop :=
  ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ n (u p.1) p.2 ∧
    canonicalMultitimeOp (fun τ ↦ u τ p.2) p.1 =
      μ * iteratedDeriv n (u p.1) p.2 - k * deriv (u p.1) p.2 + f (spatialJet n (u p.1) p.2)

variable (n μ k f Ω u) in
theorem isConvectiveRDSolOn_def :
    IsConvectiveRDSolOn n μ k f Ω u =
      ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ n (u p.1) p.2 ∧
        canonicalMultitimeOp (fun τ ↦ u τ p.2) p.1 =
          μ * iteratedDeriv n (u p.1) p.2 - k * deriv (u p.1) p.2 +
            f (spatialJet n (u p.1) p.2) := (rfl)

@[grind =] theorem isConvectiveRDSolOn_iff :
    IsConvectiveRDSolOn n μ k f Ω u ↔
      ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ n (u p.1) p.2 ∧
        canonicalMultitimeOp (fun τ ↦ u τ p.2) p.1 =
          μ * iteratedDeriv n (u p.1) p.2 - k * deriv (u p.1) p.2 +
            f (spatialJet n (u p.1) p.2) := Iff.rfl

theorem IsConvectiveRDSolOn.mono (hu : IsConvectiveRDSolOn n μ k f Ω₂ u) (hΩ : Ω₁ ⊆ Ω₂) :
    IsConvectiveRDSolOn n μ k f Ω₁ u := fun p hp ↦ hu p (hΩ hp)

/-- Global classical solution predicate on `CoordinateSpace m × ℝ` for the canonical multitime
reaction-diffusion-convection PDE. -/
def IsConvectiveRDSol {m : ℕ} (n : ℕ) (μ k : ℝ) (f : CoordinateSpace n → ℝ)
    (u : CoordinateSpace m → ℝ → ℝ) : Prop :=
  IsConvectiveRDSolOn n μ k f Set.univ u

variable (n μ k f u) in
theorem isConvectiveRDSol_def :
    IsConvectiveRDSol n μ k f u = IsConvectiveRDSolOn n μ k f Set.univ u := (rfl)

@[simp, grind =] theorem isConvectiveRDSolOn_univ_iff :
    IsConvectiveRDSolOn n μ k f Set.univ u ↔ IsConvectiveRDSol n μ k f u := Iff.rfl

@[grind =] theorem isConvectiveRDSol_iff :
    IsConvectiveRDSol n μ k f u ↔
      ∀ (τ : CoordinateSpace m) (x : ℝ),
        DifferentiableAt ℝ (Function.uncurry u) (τ, x) ∧ ContDiffAt ℝ n (u τ) x ∧
          canonicalMultitimeOp (fun s ↦ u s x) τ =
            μ * iteratedDeriv n (u τ) x - k * deriv (u τ) x + f (spatialJet n (u τ) x) :=
  ⟨fun hu τ x ↦ hu (τ, x) trivial, fun hu p _ ↦ hu p.1 p.2⟩

theorem IsConvectiveRDSol.on_set (hu : IsConvectiveRDSol n μ k f u)
    (Ω : Set (CoordinateSpace m × ℝ)) : IsConvectiveRDSolOn n μ k f Ω u := hu.mono (subset_univ Ω)

@[simp, grind =] theorem isConvectiveRDSolOn_zero_convection_iff :
    IsConvectiveRDSolOn n μ 0 f Ω u ↔ IsCanonicalRDSolOn n μ f Ω u := by
  simp only [isConvectiveRDSolOn_iff, isCanonicalRDSolOn_iff, zero_mul, sub_zero]

@[simp, grind =] theorem isConvectiveRDSol_zero_convection_iff :
    IsConvectiveRDSol n μ 0 f u ↔ IsCanonicalRDSol n μ f u :=
  isConvectiveRDSolOn_zero_convection_iff

/-- Classical solution predicate on `Ω ⊆ CoordinateSpace m × ℝ` for the $h^i(t)$-weighted
multitime reaction-diffusion-convection PDE
$\sum_{i=1}^m h^i(t)\,\partial_{t^i} u = \mu\,\partial_x^n u - k\,\partial_x u +
f(u, \dots, \partial_x^{n-1} u)$. -/
def IsMultitimeConvectiveRDSolOn {m : ℕ} (n : ℕ) (h : Fin m → CoordinateSpace m → ℝ) (μ k : ℝ)
    (f : CoordinateSpace n → ℝ) (Ω : Set (CoordinateSpace m × ℝ))
    (u : CoordinateSpace m → ℝ → ℝ) : Prop :=
  ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ n (u p.1) p.2 ∧
    multitimeTransportOp h (fun t ↦ u t p.2) p.1 =
      μ * iteratedDeriv n (u p.1) p.2 - k * deriv (u p.1) p.2 + f (spatialJet n (u p.1) p.2)

variable (n h μ k f Ω u) in
theorem isMultitimeConvectiveRDSolOn_def :
    IsMultitimeConvectiveRDSolOn n h μ k f Ω u =
      ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ n (u p.1) p.2 ∧
        multitimeTransportOp h (fun t ↦ u t p.2) p.1 =
          μ * iteratedDeriv n (u p.1) p.2 - k * deriv (u p.1) p.2 +
            f (spatialJet n (u p.1) p.2) := (rfl)

@[grind =] theorem isMultitimeConvectiveRDSolOn_iff :
    IsMultitimeConvectiveRDSolOn n h μ k f Ω u ↔
      ∀ p ∈ Ω, DifferentiableAt ℝ (Function.uncurry u) p ∧ ContDiffAt ℝ n (u p.1) p.2 ∧
        multitimeTransportOp h (fun t ↦ u t p.2) p.1 =
          μ * iteratedDeriv n (u p.1) p.2 - k * deriv (u p.1) p.2 +
            f (spatialJet n (u p.1) p.2) := Iff.rfl

theorem IsMultitimeConvectiveRDSolOn.mono (hu : IsMultitimeConvectiveRDSolOn n h μ k f Ω₂ u)
    (hΩ : Ω₁ ⊆ Ω₂) : IsMultitimeConvectiveRDSolOn n h μ k f Ω₁ u := fun p hp ↦ hu p (hΩ hp)

/-- Global classical solution predicate on `CoordinateSpace m × ℝ` for the $h^i(t)$-weighted
multitime reaction-diffusion-convection PDE. -/
def IsMultitimeConvectiveRDSol {m : ℕ} (n : ℕ) (h : Fin m → CoordinateSpace m → ℝ) (μ k : ℝ)
    (f : CoordinateSpace n → ℝ) (u : CoordinateSpace m → ℝ → ℝ) : Prop :=
  IsMultitimeConvectiveRDSolOn n h μ k f Set.univ u

variable (n h μ k f u) in
theorem isMultitimeConvectiveRDSol_def :
    IsMultitimeConvectiveRDSol n h μ k f u = IsMultitimeConvectiveRDSolOn n h μ k f Set.univ u :=
  (rfl)

@[simp, grind =] theorem isMultitimeConvectiveRDSolOn_univ_iff :
    IsMultitimeConvectiveRDSolOn n h μ k f Set.univ u ↔ IsMultitimeConvectiveRDSol n h μ k f u :=
  Iff.rfl

@[grind =] theorem isMultitimeConvectiveRDSol_iff :
    IsMultitimeConvectiveRDSol n h μ k f u ↔
      ∀ (t : CoordinateSpace m) (x : ℝ),
        DifferentiableAt ℝ (Function.uncurry u) (t, x) ∧ ContDiffAt ℝ n (u t) x ∧
          multitimeTransportOp h (fun s ↦ u s x) t =
            μ * iteratedDeriv n (u t) x - k * deriv (u t) x + f (spatialJet n (u t) x) :=
  ⟨fun hu t x ↦ hu (t, x) trivial, fun hu p _ ↦ hu p.1 p.2⟩

theorem IsMultitimeConvectiveRDSol.on_set (hu : IsMultitimeConvectiveRDSol n h μ k f u)
    (Ω : Set (CoordinateSpace m × ℝ)) : IsMultitimeConvectiveRDSolOn n h μ k f Ω u :=
  hu.mono (subset_univ Ω)

@[simp, grind =] theorem isMultitimeConvectiveRDSolOn_const_one_iff :
    IsMultitimeConvectiveRDSolOn n (fun _ _ ↦ 1) μ k f Ω u ↔ IsConvectiveRDSolOn n μ k f Ω u := by
  simp only [isMultitimeConvectiveRDSolOn_iff, isConvectiveRDSolOn_iff,
    multitimeTransportOp_const_one]

@[simp, grind =] theorem isMultitimeConvectiveRDSol_const_one_iff :
    IsMultitimeConvectiveRDSol n (fun _ _ ↦ 1) μ k f u ↔ IsConvectiveRDSol n μ k f u :=
  isMultitimeConvectiveRDSolOn_const_one_iff

@[simp, grind =] theorem isMultitimeConvectiveRDSolOn_zero_convection_iff :
    IsMultitimeConvectiveRDSolOn n h μ 0 f Ω u ↔ IsMultitimeRDSolOn n h μ f Ω u := by
  simp only [isMultitimeConvectiveRDSolOn_iff, isMultitimeRDSolOn_iff, zero_mul, sub_zero]

/-- Classical solution predicate on `U ⊆ CoordinateSpace m` for the canonical homogeneous
multitime transport constraint $\sum_{i=1}^m \partial_{\tau^i} w = 0$. -/
def IsHomogTransportSolOn (U : Set (CoordinateSpace m)) (w : CoordinateSpace m → ℝ) : Prop :=
  ∀ τ ∈ U, DifferentiableAt ℝ w τ ∧ canonicalMultitimeOp w τ = 0

variable (U w) in
theorem isHomogTransportSolOn_def :
    IsHomogTransportSolOn U w = ∀ τ ∈ U, DifferentiableAt ℝ w τ ∧ canonicalMultitimeOp w τ = 0 :=
  (rfl)

@[grind =] theorem isHomogTransportSolOn_iff :
    IsHomogTransportSolOn U w ↔ ∀ τ ∈ U, DifferentiableAt ℝ w τ ∧ canonicalMultitimeOp w τ = 0 :=
  Iff.rfl

theorem IsHomogTransportSolOn.mono (hw : IsHomogTransportSolOn U₂ w) (hU : U₁ ⊆ U₂) :
    IsHomogTransportSolOn U₁ w := fun τ hτ ↦ hw τ (hU hτ)

/-- Global classical solution predicate on `CoordinateSpace m` for the canonical homogeneous
multitime transport constraint $\sum_{i=1}^m \partial_{\tau^i} w = 0$. -/
def IsHomogTransportSol (w : CoordinateSpace m → ℝ) : Prop := IsHomogTransportSolOn Set.univ w

variable (w) in
theorem isHomogTransportSol_def :
    IsHomogTransportSol w = IsHomogTransportSolOn Set.univ w := (rfl)

@[simp, grind =] theorem isHomogTransportSolOn_univ_iff :
    IsHomogTransportSolOn Set.univ w ↔ IsHomogTransportSol w := Iff.rfl

@[grind =] theorem isHomogTransportSol_iff :
    IsHomogTransportSol w ↔
      ∀ τ : CoordinateSpace m, DifferentiableAt ℝ w τ ∧ canonicalMultitimeOp w τ = 0 :=
  ⟨fun hw τ ↦ hw τ trivial, fun hw τ _ ↦ hw τ⟩

theorem IsHomogTransportSol.on_set (hw : IsHomogTransportSol w) (U : Set (CoordinateSpace m)) :
    IsHomogTransportSolOn U w := hw.mono (subset_univ U)

/-- Classical solution predicate on `U ⊆ CoordinateSpace m` for the $h^i(t)$-weighted homogeneous
multitime transport constraint $\sum_{i=1}^m h^i(t)\,\partial_{t^i} w = 0$. -/
def IsMultitimeHomogTransportSolOn (h : Fin m → CoordinateSpace m → ℝ)
    (U : Set (CoordinateSpace m)) (w : CoordinateSpace m → ℝ) : Prop :=
  ∀ t ∈ U, DifferentiableAt ℝ w t ∧ multitimeTransportOp h w t = 0

variable (h U w) in
theorem isMultitimeHomogTransportSolOn_def :
    IsMultitimeHomogTransportSolOn h U w =
      ∀ t ∈ U, DifferentiableAt ℝ w t ∧ multitimeTransportOp h w t = 0 := (rfl)

@[grind =] theorem isMultitimeHomogTransportSolOn_iff :
    IsMultitimeHomogTransportSolOn h U w ↔
      ∀ t ∈ U, DifferentiableAt ℝ w t ∧ multitimeTransportOp h w t = 0 := Iff.rfl

theorem IsMultitimeHomogTransportSolOn.mono (hw : IsMultitimeHomogTransportSolOn h U₂ w)
    (hU : U₁ ⊆ U₂) : IsMultitimeHomogTransportSolOn h U₁ w := fun t ht ↦ hw t (hU ht)

/-- Global classical solution predicate on `CoordinateSpace m` for the $h^i(t)$-weighted
homogeneous multitime transport constraint. -/
def IsMultitimeHomogTransportSol (h : Fin m → CoordinateSpace m → ℝ)
    (w : CoordinateSpace m → ℝ) : Prop := IsMultitimeHomogTransportSolOn h Set.univ w

variable (h w) in
theorem isMultitimeHomogTransportSol_def :
    IsMultitimeHomogTransportSol h w = IsMultitimeHomogTransportSolOn h Set.univ w := (rfl)

@[simp, grind =] theorem isMultitimeHomogTransportSolOn_univ_iff :
    IsMultitimeHomogTransportSolOn h Set.univ w ↔ IsMultitimeHomogTransportSol h w := Iff.rfl

@[grind =] theorem isMultitimeHomogTransportSol_iff :
    IsMultitimeHomogTransportSol h w ↔
      ∀ t : CoordinateSpace m, DifferentiableAt ℝ w t ∧ multitimeTransportOp h w t = 0 :=
  ⟨fun hw t ↦ hw t trivial, fun hw t _ ↦ hw t⟩

theorem IsMultitimeHomogTransportSol.on_set (hw : IsMultitimeHomogTransportSol h w)
    (U : Set (CoordinateSpace m)) : IsMultitimeHomogTransportSolOn h U w :=
  hw.mono (subset_univ U)

@[simp, grind =] theorem isMultitimeHomogTransportSolOn_const_one_iff :
    IsMultitimeHomogTransportSolOn (fun _ _ ↦ 1) U w ↔ IsHomogTransportSolOn U w := by
  simp only [isMultitimeHomogTransportSolOn_iff, isHomogTransportSolOn_iff,
    multitimeTransportOp_const_one]

@[simp, grind =] theorem isMultitimeHomogTransportSol_const_one_iff :
    IsMultitimeHomogTransportSol (fun _ _ ↦ 1) w ↔ IsHomogTransportSol w :=
  isMultitimeHomogTransportSolOn_const_one_iff

/-- Classical solution predicate on `U ⊆ CoordinateSpace m` for the canonical unit-rhs multitime
transport constraint $\sum_{i=1}^m \partial_{\tau^i} v = 1$. -/
def IsUnitTransportSolOn (U : Set (CoordinateSpace m)) (v : CoordinateSpace m → ℝ) : Prop :=
  ∀ τ ∈ U, DifferentiableAt ℝ v τ ∧ canonicalMultitimeOp v τ = 1

variable (U v) in
theorem isUnitTransportSolOn_def :
    IsUnitTransportSolOn U v = ∀ τ ∈ U, DifferentiableAt ℝ v τ ∧ canonicalMultitimeOp v τ = 1 :=
  (rfl)

@[grind =] theorem isUnitTransportSolOn_iff :
    IsUnitTransportSolOn U v ↔ ∀ τ ∈ U, DifferentiableAt ℝ v τ ∧ canonicalMultitimeOp v τ = 1 :=
  Iff.rfl

theorem IsUnitTransportSolOn.mono (hv : IsUnitTransportSolOn U₂ v) (hU : U₁ ⊆ U₂) :
    IsUnitTransportSolOn U₁ v := fun τ hτ ↦ hv τ (hU hτ)

/-- Global classical solution predicate on `CoordinateSpace m` for the canonical unit-rhs multitime
transport constraint $\sum_{i=1}^m \partial_{\tau^i} v = 1$. -/
def IsUnitTransportSol (v : CoordinateSpace m → ℝ) : Prop := IsUnitTransportSolOn Set.univ v

variable (v) in
theorem isUnitTransportSol_def :
    IsUnitTransportSol v = IsUnitTransportSolOn Set.univ v := (rfl)

@[simp, grind =] theorem isUnitTransportSolOn_univ_iff :
    IsUnitTransportSolOn Set.univ v ↔ IsUnitTransportSol v := Iff.rfl

@[grind =] theorem isUnitTransportSol_iff :
    IsUnitTransportSol v ↔
      ∀ τ : CoordinateSpace m, DifferentiableAt ℝ v τ ∧ canonicalMultitimeOp v τ = 1 :=
  ⟨fun hv τ ↦ hv τ trivial, fun hv τ _ ↦ hv τ⟩

theorem IsUnitTransportSol.on_set (hv : IsUnitTransportSol v) (U : Set (CoordinateSpace m)) :
    IsUnitTransportSolOn U v := hv.mono (subset_univ U)

/-- Classical solution predicate on `U ⊆ CoordinateSpace m` for the $h^i(t)$-weighted unit-rhs
multitime transport constraint $\sum_{i=1}^m h^i(t)\,\partial_{t^i} v = 1$. -/
def IsMultitimeUnitTransportSolOn (h : Fin m → CoordinateSpace m → ℝ)
    (U : Set (CoordinateSpace m)) (v : CoordinateSpace m → ℝ) : Prop :=
  ∀ t ∈ U, DifferentiableAt ℝ v t ∧ multitimeTransportOp h v t = 1

variable (h U v) in
theorem isMultitimeUnitTransportSolOn_def :
    IsMultitimeUnitTransportSolOn h U v =
      ∀ t ∈ U, DifferentiableAt ℝ v t ∧ multitimeTransportOp h v t = 1 := (rfl)

@[grind =] theorem isMultitimeUnitTransportSolOn_iff :
    IsMultitimeUnitTransportSolOn h U v ↔
      ∀ t ∈ U, DifferentiableAt ℝ v t ∧ multitimeTransportOp h v t = 1 := Iff.rfl

theorem IsMultitimeUnitTransportSolOn.mono (hv : IsMultitimeUnitTransportSolOn h U₂ v)
    (hU : U₁ ⊆ U₂) : IsMultitimeUnitTransportSolOn h U₁ v := fun t ht ↦ hv t (hU ht)

/-- Global classical solution predicate on `CoordinateSpace m` for the $h^i(t)$-weighted unit-rhs
multitime transport constraint. -/
def IsMultitimeUnitTransportSol (h : Fin m → CoordinateSpace m → ℝ)
    (v : CoordinateSpace m → ℝ) : Prop := IsMultitimeUnitTransportSolOn h Set.univ v

variable (h v) in
theorem isMultitimeUnitTransportSol_def :
    IsMultitimeUnitTransportSol h v = IsMultitimeUnitTransportSolOn h Set.univ v := (rfl)

@[simp, grind =] theorem isMultitimeUnitTransportSolOn_univ_iff :
    IsMultitimeUnitTransportSolOn h Set.univ v ↔ IsMultitimeUnitTransportSol h v := Iff.rfl

@[grind =] theorem isMultitimeUnitTransportSol_iff :
    IsMultitimeUnitTransportSol h v ↔
      ∀ t : CoordinateSpace m, DifferentiableAt ℝ v t ∧ multitimeTransportOp h v t = 1 :=
  ⟨fun hv t ↦ hv t trivial, fun hv t _ ↦ hv t⟩

theorem IsMultitimeUnitTransportSol.on_set (hv : IsMultitimeUnitTransportSol h v)
    (U : Set (CoordinateSpace m)) : IsMultitimeUnitTransportSolOn h U v :=
  hv.mono (subset_univ U)

@[simp, grind =] theorem isMultitimeUnitTransportSolOn_const_one_iff :
    IsMultitimeUnitTransportSolOn (fun _ _ ↦ 1) U v ↔ IsUnitTransportSolOn U v := by
  simp only [isMultitimeUnitTransportSolOn_iff, isUnitTransportSolOn_iff,
    multitimeTransportOp_const_one]

@[simp, grind =] theorem isMultitimeUnitTransportSol_const_one_iff :
    IsMultitimeUnitTransportSol (fun _ _ ↦ 1) v ↔ IsUnitTransportSol v :=
  isMultitimeUnitTransportSolOn_const_one_iff

/-- Classical solution predicate on `S ⊆ ℝ` for the reduced ordinary differential equation
$\mu Y^{(n)}(y) - k Y'(y) + f(Y(y), \dots, Y^{(n-1)}(y)) = 0$. -/
def IsReductionODESolOn (n : ℕ) (μ k : ℝ) (f : CoordinateSpace n → ℝ) (S : Set ℝ)
    (Y : ℝ → ℝ) : Prop :=
  ∀ y ∈ S, DifferentiableAt ℝ Y y ∧ ContDiffAt ℝ n Y y ∧
    μ * iteratedDeriv n Y y - k * deriv Y y + f (spatialJet n Y y) = 0

theorem isReductionODESolOn_def (n : ℕ) (μ k : ℝ) (f : CoordinateSpace n → ℝ) (S : Set ℝ)
    (Y : ℝ → ℝ) :
    IsReductionODESolOn n μ k f S Y =
      ∀ y ∈ S, DifferentiableAt ℝ Y y ∧ ContDiffAt ℝ n Y y ∧
        μ * iteratedDeriv n Y y - k * deriv Y y + f (spatialJet n Y y) = 0 := (rfl)

@[grind =]
theorem isReductionODESolOn_iff :
    IsReductionODESolOn n μ k f S Y ↔
      ∀ y ∈ S, DifferentiableAt ℝ Y y ∧ ContDiffAt ℝ n Y y ∧
        μ * iteratedDeriv n Y y - k * deriv Y y + f (spatialJet n Y y) = 0 := Iff.rfl

theorem IsReductionODESolOn.mono (hY : IsReductionODESolOn n μ k f S₂ Y) (hS : S₁ ⊆ S₂) :
    IsReductionODESolOn n μ k f S₁ Y := fun y hy ↦ hY y (hS hy)

/-- Global classical solution predicate on `ℝ` for the reduced ordinary differential equation
$\mu Y^{(n)}(y) - k Y'(y) + f(Y(y), \dots, Y^{(n-1)}(y)) = 0$. -/
def IsReductionODESol (n : ℕ) (μ k : ℝ) (f : CoordinateSpace n → ℝ) (Y : ℝ → ℝ) : Prop :=
  IsReductionODESolOn n μ k f Set.univ Y

theorem isReductionODESol_def (n : ℕ) (μ k : ℝ) (f : CoordinateSpace n → ℝ) (Y : ℝ → ℝ) :
    IsReductionODESol n μ k f Y = IsReductionODESolOn n μ k f Set.univ Y := (rfl)

@[simp, grind =]
theorem isReductionODESolOn_univ_iff :
    IsReductionODESolOn n μ k f Set.univ Y ↔ IsReductionODESol n μ k f Y := Iff.rfl

@[grind =]
theorem isReductionODESol_iff :
    IsReductionODESol n μ k f Y ↔
      ∀ y : ℝ, DifferentiableAt ℝ Y y ∧ ContDiffAt ℝ n Y y ∧
        μ * iteratedDeriv n Y y - k * deriv Y y + f (spatialJet n Y y) = 0 :=
  ⟨fun hY y ↦ hY y trivial, fun hY y _ ↦ hY y⟩

theorem IsReductionODESol.on_set (hY : IsReductionODESol n μ k f Y) (S : Set ℝ) :
    IsReductionODESolOn n μ k f S Y := hY.mono (subset_univ S)

/-- Second-order $n = 2$ characterization of `IsReductionODESolOn`. -/
theorem isReductionODESolOn_two_iff {f : CoordinateSpace 2 → ℝ} :
    IsReductionODESolOn 2 μ k f S Y ↔
      ∀ y ∈ S, DifferentiableAt ℝ Y y ∧ ContDiffAt ℝ 2 Y y ∧
        μ * iteratedDeriv 2 Y y - k * deriv Y y +
          f (WithLp.toLp 2 ![Y y, deriv Y y]) = 0 := by
  simp only [isReductionODESolOn_iff, Nat.cast_ofNat, spatialJet_two_eq]

end SolutionPredicates

end Papers.arxiv_2302_12608
