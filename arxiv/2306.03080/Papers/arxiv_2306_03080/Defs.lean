module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Valenzuela, "Quantization of
   counterexamples to Dirac's conjecture", arXiv:2306.03080 (v2),
   https://arxiv.org/abs/2306.03080. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Definitions for Total Hamiltonian Dynamics and Constrained Systems

Core definitions for the constrained Lagrangian-to-Hamiltonian formalism of Mauricio Valenzuela,
*Quantization of counterexamples to Dirac's conjecture* (`arXiv:2306.03080v2`, Section 2), using
canonical `TauCeti` symplectic carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_03080.primaryConstraintSurface`,
  `Papers.arxiv_2306_03080.PrimaryConstrained`,
  `Papers.arxiv_2306_03080.canonicalEnergy`: primary constraint surface, constrained state
  predicate, and Lagrangian canonical energy.
* `Papers.arxiv_2306_03080.totalHamiltonian`,
  `Papers.arxiv_2306_03080.IsTotalHamiltonianTraj`,
  `Papers.arxiv_2306_03080.totalHamiltonianAction`: total Hamiltonian, constrained integral
  curves, and first-order Hamiltonian action functional.
* `Papers.arxiv_2306_03080.diracSecondaryConstraint`,
  `Papers.arxiv_2306_03080.timeDerivConstraint`,
  `Papers.arxiv_2306_03080.castellaniGenerator`,
  `Papers.arxiv_2306_03080.IsFirstClassOn`,
  `Papers.arxiv_2306_03080.IsIneffectiveOn`: secondary constraint chain, Poisson-bracket time
  derivatives, Castellani chains, first-class constraints, and ineffective constraints.

## Source correspondence

`main.tex` (Section 2, `arXiv:2306.03080v2`):
* Lines 148–168: `canonicalEnergy`, `primaryConstraintSurface`, `PrimaryConstrained`,
  `totalHamiltonian`, `totalHamiltonianAction`.
* Lines 170–204: `IsTotalHamiltonianTraj`, `diracSecondaryConstraint`, `timeDerivConstraint`,
  `castellaniGenerator`, `IsFirstClassOn`, `IsIneffectiveOn`.

## Formalization Notes

See `README.md#formalization-notes` for the sign convention in Eq. (7) (`main.tex:182`).
-/

public section

namespace Papers.arxiv_2306_03080

noncomputable section

open TauCeti

section ConstraintsAndHamiltonian

variable {V ι : Type*}

/-- The **primary constraint surface** cut out by a family of constraint functions `c₀`. -/
@[nolint defsWithUnderscore]
def primaryConstraintSurface (c₀ : ι → V → ℝ) : Set V :=
  {x | ∀ i, c₀ i x = 0}

theorem mem_primaryConstraintSurface_iff (c₀ : ι → V → ℝ) (x : V) :
    x ∈ primaryConstraintSurface c₀ ↔ ∀ i, c₀ i x = 0 :=
  Iff.rfl

/-- Predicate expressing that a phase-space point satisfies all primary constraints `c₀`. -/
@[nolint defsWithUnderscore]
def PrimaryConstrained (c₀ : ι → V → ℝ) (x : V) : Prop :=
  ∀ i, c₀ i x = 0

theorem primaryConstrained_iff (c₀ : ι → V → ℝ) (x : V) :
    PrimaryConstrained c₀ x ↔ ∀ i, c₀ i x = 0 :=
  Iff.rfl

theorem primaryConstrained_iff_mem_surface (c₀ : ι → V → ℝ) (x : V) :
    PrimaryConstrained c₀ x ↔ x ∈ primaryConstraintSurface c₀ :=
  Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Lagrangian canonical energy** `E_L(q, v) = (∂_v L)(q, v)(v) - L(q, v)`. -/
@[nolint defsWithUnderscore]
def canonicalEnergy (L : E × E → ℝ) (q v : E) : ℝ :=
  fderiv ℝ (fun u ↦ L (q, u)) v v - L (q, v)

@[simp]
theorem canonicalEnergy_apply (L : E × E → ℝ) (q v : E) :
    canonicalEnergy L q v = fderiv ℝ (fun u ↦ L (q, u)) v v - L (q, v) :=
  (rfl)

variable [Fintype ι]

/-- The **total Hamiltonian** `H_T(x) = H_C(x) + ∑ i, μ i * c₀ i x` formed from a canonical
Hamiltonian `H_C`, primary constraints `c₀`, and Lagrange multipliers `μ`. -/
@[nolint defsWithUnderscore]
def totalHamiltonian (H_C : V → ℝ) (c₀ : ι → V → ℝ) (μ : ι → ℝ) (x : V) : ℝ :=
  H_C x + ∑ i, μ i * c₀ i x

theorem totalHamiltonian_def (H_C : V → ℝ) (c₀ : ι → V → ℝ) (μ : ι → ℝ) :
    totalHamiltonian H_C c₀ μ = fun x ↦ H_C x + ∑ i, μ i * c₀ i x :=
  (rfl)

@[simp]
theorem totalHamiltonian_apply (H_C : V → ℝ) (c₀ : ι → V → ℝ) (μ : ι → ℝ) (x : V) :
    totalHamiltonian H_C c₀ μ x = H_C x + ∑ i, μ i * c₀ i x :=
  (rfl)

/-- The **total Hamiltonian action** `S_T(q, p, μ) = ∫_a^b (p(t)(q'(t)) - H_T(q(t), p(t))) dt`
on `E × StrongDual ℝ E`. -/
@[nolint defsWithUnderscore]
def totalHamiltonianAction (H_C : E × StrongDual ℝ E → ℝ)
    (c₀ : ι → E × StrongDual ℝ E → ℝ) (q : ℝ → E) (p : ℝ → StrongDual ℝ E)
    (μ : ℝ → ι → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (p t (deriv q t) - totalHamiltonian H_C c₀ (μ t) (q t, p t))

theorem totalHamiltonianAction_def (H_C : E × StrongDual ℝ E → ℝ)
    (c₀ : ι → E × StrongDual ℝ E → ℝ) (q : ℝ → E) (p : ℝ → StrongDual ℝ E)
    (μ : ℝ → ι → ℝ) (a b : ℝ) :
    totalHamiltonianAction H_C c₀ q p μ a b =
      ∫ t in a..b, (p t (deriv q t) - totalHamiltonian H_C c₀ (μ t) (q t, p t)) :=
  (rfl)

@[simp]
theorem totalHamiltonianAction_same (H_C : E × StrongDual ℝ E → ℝ)
    (c₀ : ι → E × StrongDual ℝ E → ℝ) (q : ℝ → E) (p : ℝ → StrongDual ℝ E)
    (μ : ℝ → ι → ℝ) (a : ℝ) :
    totalHamiltonianAction H_C c₀ q p μ a a = 0 :=
  intervalIntegral.integral_same

end ConstraintsAndHamiltonian

section TrajectoriesAndChain

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A curve `γ : ℝ → V` is a **total Hamiltonian trajectory** for `(σ, H_C, c₀, μ)` when it is
an integral curve of the time-dependent total Hamiltonian vector field `X_{H_T(μ t)}` and stays
on the primary constraint surface `c₀ i (γ t) = 0` at all times. -/
structure IsTotalHamiltonianTraj [Fintype ι] (σ : SymplecticForm V) (H_C : V → ℝ)
    (c₀ : ι → V → ℝ) (μ : ℝ → ι → ℝ) (γ : ℝ → V) : Prop where
  /-- At each time `t`, `γ'(t) = X_{H_T(μ t)}(γ t)`. -/
  hasDerivAt : ∀ t,
    HasDerivAt γ (σ.hamiltonianVectorField (totalHamiltonian H_C c₀ (μ t)) (γ t)) t
  /-- At each time `t`, `γ t` lies on the primary constraint surface. -/
  primary_eq_zero : ∀ t i, c₀ i (γ t) = 0

theorem isTotalHamiltonianTraj_iff [Fintype ι] (σ : SymplecticForm V) (H_C : V → ℝ)
    (c₀ : ι → V → ℝ) (μ : ℝ → ι → ℝ) (γ : ℝ → V) :
    IsTotalHamiltonianTraj σ H_C c₀ μ γ ↔
      (∀ t, HasDerivAt γ (σ.hamiltonianVectorField (totalHamiltonian H_C c₀ (μ t)) (γ t)) t) ∧
      (∀ t i, c₀ i (γ t) = 0) :=
  ⟨fun h ↦ ⟨h.hasDerivAt, h.primary_eq_zero⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The **Dirac secondary constraint chain** generated iteratively by `H_T` from a constraint
`c₀`: `c_{(0)} = c₀` and `c_{(n+1)} = {H_T, c_{(n)}}`. -/
@[nolint defsWithUnderscore]
def diracSecondaryConstraint (σ : SymplecticForm V) (H_T : V → ℝ) (c₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => c₀
  | n + 1 => fun x ↦ σ.poissonBracket H_T (diracSecondaryConstraint σ H_T c₀ n) x

@[simp]
theorem diracSecondaryConstraint_zero (σ : SymplecticForm V) (H_T : V → ℝ) (c₀ : V → ℝ) :
    diracSecondaryConstraint σ H_T c₀ 0 = c₀ :=
  (rfl)

@[simp]
theorem diracSecondaryConstraint_zero_apply (σ : SymplecticForm V) (H_T : V → ℝ) (c₀ : V → ℝ)
    (x : V) : diracSecondaryConstraint σ H_T c₀ 0 x = c₀ x :=
  (rfl)

@[simp]
theorem diracSecondaryConstraint_succ (σ : SymplecticForm V) (H_T : V → ℝ) (c₀ : V → ℝ)
    (n : ℕ) :
    diracSecondaryConstraint σ H_T c₀ (n + 1) =
      fun x ↦ σ.poissonBracket H_T (diracSecondaryConstraint σ H_T c₀ n) x :=
  (rfl)

@[simp]
theorem diracSecondaryConstraint_succ_apply (σ : SymplecticForm V) (H_T : V → ℝ) (c₀ : V → ℝ)
    (n : ℕ) (x : V) :
    diracSecondaryConstraint σ H_T c₀ (n + 1) x =
      σ.poissonBracket H_T (diracSecondaryConstraint σ H_T c₀ n) x :=
  (rfl)

/-- The Poisson-bracket time derivative `{c_{(n)}, H_T}` of the `n`-th constraint. -/
@[nolint defsWithUnderscore]
def timeDerivConstraint (σ : SymplecticForm V) (H_T : V → ℝ) (c₀ : V → ℝ) (n : ℕ)
    (x : V) : ℝ :=
  σ.poissonBracket (diracSecondaryConstraint σ H_T c₀ n) H_T x

@[simp]
theorem timeDerivConstraint_apply (σ : SymplecticForm V) (H_T : V → ℝ) (c₀ : V → ℝ) (n : ℕ)
    (x : V) :
    timeDerivConstraint σ H_T c₀ n x =
      σ.poissonBracket (diracSecondaryConstraint σ H_T c₀ n) H_T x :=
  (rfl)

/-- A family `Φ` of constraints is **first-class on `S`** when all pairwise Poisson brackets
vanish on `S`. -/
@[nolint defsWithUnderscore]
def IsFirstClassOn (σ : SymplecticForm V) (Φ : ι → V → ℝ) (S : Set V) : Prop :=
  ∀ i j, ∀ x ∈ S, σ.poissonBracket (Φ i) (Φ j) x = 0

theorem isFirstClassOn_iff (σ : SymplecticForm V) (Φ : ι → V → ℝ) (S : Set V) :
    IsFirstClassOn σ Φ S ↔ ∀ i j, ∀ x ∈ S, σ.poissonBracket (Φ i) (Φ j) x = 0 :=
  Iff.rfl

end TrajectoriesAndChain

section CastellaniAndIneffective

variable {V : Type*}

/-- The **Castellani gauge-symmetry generator chain**
`G(t, x) = ∑ n : Fin (k + 1), ε^{(k - n)}(t) * G_n(x)`. -/
@[nolint defsWithUnderscore]
def castellaniGenerator {k : ℕ} (G : Fin (k + 1) → V → ℝ) (ε : ℝ → ℝ) (t : ℝ) (x : V) : ℝ :=
  ∑ n : Fin (k + 1), iteratedDeriv (k - n.val) ε t * G n x

theorem castellaniGenerator_def {k : ℕ} (G : Fin (k + 1) → V → ℝ) (ε : ℝ → ℝ) (t : ℝ) :
    castellaniGenerator G ε t =
      fun x ↦ ∑ n : Fin (k + 1), iteratedDeriv (k - n.val) ε t * G n x :=
  (rfl)

@[simp]
theorem castellaniGenerator_apply {k : ℕ} (G : Fin (k + 1) → V → ℝ) (ε : ℝ → ℝ) (t : ℝ)
    (x : V) :
    castellaniGenerator G ε t x =
      ∑ n : Fin (k + 1), iteratedDeriv (k - n.val) ε t * G n x :=
  (rfl)

theorem castellaniGenerator_zero_order (G : Fin 1 → V → ℝ) (ε : ℝ → ℝ) (t : ℝ) (x : V) :
    castellaniGenerator G ε t x = ε t * G 0 x := by
  simp [castellaniGenerator_apply]

/-- A constraint `Φ` is **ineffective on `S`** when its exterior derivative `fderiv ℝ Φ x`
vanishes at every point `x ∈ S`. -/
@[nolint defsWithUnderscore]
def IsIneffectiveOn [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : V → ℝ) (S : Set V) : Prop :=
  ∀ x ∈ S, fderiv ℝ Φ x = 0

theorem isIneffectiveOn_iff [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : V → ℝ) (S : Set V) :
    IsIneffectiveOn Φ S ↔ ∀ x ∈ S, fderiv ℝ Φ x = 0 :=
  Iff.rfl

end CastellaniAndIneffective

end

end Papers.arxiv_2306_03080
