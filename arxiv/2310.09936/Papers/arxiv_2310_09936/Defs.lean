module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions and Standing Hypotheses for Nonautonomous $C^r$-Topological Equivalence

This module formalizes the core systems, standing hypotheses, Palmer--Lin integral iterates, and
topological equivalence definitions from Álvaro Castañeda and Fernanda Torres,
*A nonautonomous $C^r-$topological equivalence involving contractions and unbounded
nonlinearities* (`arXiv:2310.09936v1`).

## Main declarations

* `Papers.arxiv_2310_09936.Vec`: canonical state space `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2310_09936.LinOp`: space of continuous linear operators `Vec n →L[ℝ] Vec n`.
* `Papers.arxiv_2310_09936.IsTransitionMatrix`: transition matrix `Φ(t, s)` of the linear system
  (2.1) `x' = A(t) x`.
* `Papers.arxiv_2310_09936.linearSol`: linear solution `x(t, τ, ξ) = Φ(t, τ) ξ`.
* `Papers.arxiv_2310_09936.IsUniformlyBoundedMatrix`: uniform bound (2.3)
  `sup_{s ∈ ℝ⁺} ‖A(s)‖ = M` with `M > 1`.
* `Papers.arxiv_2310_09936.IsNonlinearFlow`: solution flow `y(t, τ, η)` of the nonlinear system
  (2.2) `y' = A(t) y + f(t, y)`.
* `Papers.arxiv_2310_09936.SatisfiesP1` -- `Papers.arxiv_2310_09936.SatisfiesP5`: standing
  hypotheses **(P1)--(P5)** from Section 2 (`main.tex:116-148`).
* `Papers.arxiv_2310_09936.HasExponentialDichotomy` and
  `Papers.arxiv_2310_09936.remark_2_1_exponentialDichotomy_id`: Remark 2.1 (`main.tex:149-159`).
* `Papers.arxiv_2310_09936.IsRPlusTopologicallyEquivalent`: Definition 3.1 (`\label{TopEq}`,
  `main.tex:229-238`).
* `Papers.arxiv_2310_09936.zStarIter`, `Papers.arxiv_2310_09936.wStar`,
  `Papers.arxiv_2310_09936.mapG`, `Papers.arxiv_2310_09936.SatisfiesN`: recursive approximations
  (3.5), map `G` (3.6), and hypothesis **(N)** (`main.tex:273-352`).
* `Papers.arxiv_2310_09936.IsRPlusContinuouslyTopologicallyEquivalent`: Definition 4.1
  (`main.tex:757-768`).
* `Papers.arxiv_2310_09936.IsCrContinuouslyTopologicallyEquivalent`: Definition 5.1
  (`\label{TopEqCr}`, `main.tex:873-882`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

noncomputable section

namespace Papers.arxiv_2310_09936

/-- Canonical Euclidean state space `ℝ^n` modeled as `EuclideanSpace ℝ (Fin n)`. -/
abbrev Vec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Canonical space of continuous linear operators on `ℝ^n` equipped with the operator norm. -/
abbrev LinOp (n : ℕ) : Type := Vec n →L[ℝ] Vec n

/-- The transition matrix `Φ(t, s)` of the linear system (2.1) `x' = A(t) x` on `ℝ⁺ = [0, +∞)`
(`main.tex:95-104`, `main.tex:916`). -/
structure IsTransitionMatrix {n : ℕ} (A : ℝ → LinOp n) (Φ : ℝ → ℝ → LinOp n) : Prop where
  /-- Joint continuity of `(t, s) ↦ Φ(t, s)`. -/
  continuous_phi : Continuous (fun p : ℝ × ℝ ↦ Φ p.1 p.2)
  /-- Identity at `t = s`: `Φ(t, t) = I_n`. -/
  phi_self : ∀ t : ℝ, 0 ≤ t → Φ t t = ContinuousLinearMap.id ℝ (Vec n)
  /-- Cocycle / evolution property `Φ(t, s) Φ(s, r) = Φ(t, r)`. -/
  phi_comp : ∀ t s r : ℝ, 0 ≤ t → 0 ≤ s → 0 ≤ r → (Φ t s).comp (Φ s r) = Φ t r
  /-- Forward differential equation `(∂/∂t) Φ(t, s) ξ = A(t) Φ(t, s) ξ`. -/
  hasDerivAt_left : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ ξ : Vec n,
    HasDerivAt (fun τ ↦ Φ τ s ξ) (A t (Φ t s ξ)) t
  /-- Backward differential equation `(∂/∂s) Φ(t, s) ξ = - Φ(t, s) A(s) ξ` (`main.tex:916`). -/
  hasDerivAt_right : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ ξ : Vec n,
    HasDerivAt (fun σ ↦ Φ t σ ξ) (-(Φ t s (A s ξ))) s

/-- The solution `x(t, τ, ξ) = Φ(t, τ) ξ` of the linear system (2.1) `x' = A(t) x` passing through
`ξ` at `t = τ` (`main.tex:104`). -/
def linearSol {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (t τ : ℝ) (ξ : Vec n) : Vec n :=
  Φ t τ ξ

theorem linearSol_def {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (t τ : ℝ) (ξ : Vec n) :
    linearSol Φ t τ ξ = Φ t τ ξ := by rfl

@[simp]
theorem linearSol_apply {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (t τ : ℝ) (ξ : Vec n) :
    linearSol Φ t τ ξ = Φ t τ ξ := by rfl

theorem linearSol_self {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    (hΦ : IsTransitionMatrix A Φ) {τ : ℝ} (hτ : 0 ≤ τ) (ξ : Vec n) :
    linearSol Φ τ τ ξ = ξ := by
  simp [linearSol, hΦ.phi_self τ hτ]

theorem linearSol_zero {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (t τ : ℝ) :
    linearSol Φ t τ 0 = 0 := by
  simp [linearSol]

theorem linearSol_comp {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    (hΦ : IsTransitionMatrix A Φ) {t s τ : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hτ : 0 ≤ τ)
    (ξ : Vec n) :
    linearSol Φ t s (linearSol Φ s τ ξ) = linearSol Φ t τ ξ := by
  have h := congr_arg (fun L : LinOp n ↦ L ξ) (hΦ.phi_comp t s τ ht hs hτ)
  simpa [linearSol] using h

theorem linearSol_sub {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (t τ : ℝ) (ξ₁ ξ₂ : Vec n) :
    linearSol Φ t τ ξ₁ - linearSol Φ t τ ξ₂ = linearSol Φ t τ (ξ₁ - ξ₂) := by
  simp [linearSol, map_sub]

/-- Uniform boundedness condition (2.3) (`\label{acotamiento-A}`, `main.tex:104-107`):
`A : ℝ⁺ → M_n(ℝ)` is continuous and `sup_{s ∈ ℝ⁺} ‖A(s)‖ = M < +∞` with `M > 1`. -/
structure IsUniformlyBoundedMatrix {n : ℕ} (A : ℝ → LinOp n) (M : ℝ) : Prop where
  /-- Continuity of `A`. -/
  continuous_A : Continuous A
  /-- Standing hypothesis `M > 1` (`main.tex:104`). -/
  one_lt_M : 1 < M
  /-- `M` is the least upper bound of `{‖A(s)‖ : s ∈ ℝ⁺}` (guarding `sSup` via `IsLUB`). -/
  isLUB_norm_A : IsLUB ((fun s : ℝ ↦ ‖A s‖) '' Ici (0 : ℝ)) M

theorem IsUniformlyBoundedMatrix.norm_le {n : ℕ} {A : ℝ → LinOp n} {M : ℝ}
    (hA : IsUniformlyBoundedMatrix A M) {s : ℝ} (hs : 0 ≤ s) :
    ‖A s‖ ≤ M :=
  hA.isLUB_norm_A.1 ⟨s, hs, rfl⟩

theorem IsUniformlyBoundedMatrix.M_pos {n : ℕ} {A : ℝ → LinOp n} {M : ℝ}
    (hA : IsUniformlyBoundedMatrix A M) :
    0 < M :=
   zero_lt_one.trans hA.one_lt_M

/-- Solution flow `y(t, τ, η)` of the nonlinear system (2.2) `y' = A(t) y + f(t, y)` passing
through `η` at `t = τ` (`main.tex:100-104`). -/
structure IsNonlinearFlow {n : ℕ} (A : ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (y : ℝ → ℝ → Vec n → Vec n) : Prop where
  /-- Joint continuity of `(t, τ, η) ↦ y(t, τ, η)`. -/
  continuous_y : Continuous (fun p : ℝ × ℝ × Vec n ↦ y p.1 p.2.1 p.2.2)
  /-- Initial condition `y(τ, τ, η) = η`. -/
  y_self : ∀ τ : ℝ, 0 ≤ τ → ∀ η : Vec n, y τ τ η = η
  /-- Flow evolution property `y(t, s, y(s, τ, η)) = y(t, τ, η)`. -/
  y_comp : ∀ t s τ : ℝ, 0 ≤ t → 0 ≤ s → 0 ≤ τ → ∀ η : Vec n,
    y t s (y s τ η) = y t τ η
  /-- Differential equation `(d/dt) y(t, τ, η) = A(t) y(t, τ, η) + f(t, y(t, τ, η))`. -/
  hasDerivAt_y : ∀ t τ : ℝ, 0 ≤ t → 0 ≤ τ → ∀ η : Vec n,
    HasDerivAt (fun s ↦ y s τ η) (A t (y t τ η) + f t (y t τ η)) t

/-- Property **(P1)** (`main.tex:116-121`): uniform exponential stability of the linear system
(2.1), `‖Φ(t, s)‖ ≤ K e^{-α(t - s)}` for all `t ≥ s ≥ 0`, with `K ≥ 0` and `α > 0`. -/
def SatisfiesP1 {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (K α : ℝ) : Prop :=
  0 ≤ K ∧ 0 < α ∧ ∀ t s : ℝ, 0 ≤ s → s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-α * (t - s))

theorem satisfiesP1_def {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (K α : ℝ) :
    SatisfiesP1 Φ K α ↔
      0 ≤ K ∧ 0 < α ∧ ∀ t s : ℝ, 0 ≤ s → s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-α * (t - s)) :=
  Iff.rfl

@[simp]
theorem satisfiesP1_iff {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (K α : ℝ) :
    SatisfiesP1 Φ K α ↔
      0 ≤ K ∧ 0 < α ∧ ∀ t s : ℝ, 0 ≤ s → s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-α * (t - s)) :=
  Iff.rfl

/-- Property **(P2)** (`main.tex:124-128`): `f` is continuous in `(t, y)` and globally `γ`-Lipschitz
in the spatial variable on `ℝ⁺ × ℝ^n` with `γ ≥ 0`. -/
def SatisfiesP2 {n : ℕ} (f : ℝ → Vec n → Vec n) (γ : ℝ) : Prop :=
  Continuous (Function.uncurry f) ∧ 0 ≤ γ ∧
    ∀ t : ℝ, 0 ≤ t → ∀ y₁ y₂ : Vec n, ‖f t y₁ - f t y₂‖ ≤ γ * ‖y₁ - y₂‖

theorem satisfiesP2_def {n : ℕ} (f : ℝ → Vec n → Vec n) (γ : ℝ) :
    SatisfiesP2 f γ ↔
      Continuous (Function.uncurry f) ∧ 0 ≤ γ ∧
        ∀ t : ℝ, 0 ≤ t → ∀ y₁ y₂ : Vec n, ‖f t y₁ - f t y₂‖ ≤ γ * ‖y₁ - y₂‖ :=
  Iff.rfl

@[simp]
theorem satisfiesP2_iff {n : ℕ} (f : ℝ → Vec n → Vec n) (γ : ℝ) :
    SatisfiesP2 f γ ↔
      Continuous (Function.uncurry f) ∧ 0 ≤ γ ∧
        ∀ t : ℝ, 0 ≤ t → ∀ y₁ y₂ : Vec n, ‖f t y₁ - f t y₂‖ ≤ γ * ‖y₁ - y₂‖ :=
  Iff.rfl

/-- Property **(P3)** (`main.tex:136`): there exists `μ ≥ 0` such that `sup_{t ≥ 0} |f(t, 0)| ≤ μ`
and `t ↦ f(t, x)` is bounded on `ℝ⁺` for each fixed `x ∈ ℝ^n`. -/
def SatisfiesP3 {n : ℕ} (f : ℝ → Vec n → Vec n) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ (∀ t : ℝ, 0 ≤ t → ‖f t 0‖ ≤ μ) ∧
    ∀ x : Vec n, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖f t x‖ ≤ C

theorem satisfiesP3_def {n : ℕ} (f : ℝ → Vec n → Vec n) (μ : ℝ) :
    SatisfiesP3 f μ ↔
      0 ≤ μ ∧ (∀ t : ℝ, 0 ≤ t → ‖f t 0‖ ≤ μ) ∧
        ∀ x : Vec n, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖f t x‖ ≤ C :=
  Iff.rfl

@[simp]
theorem satisfiesP3_iff {n : ℕ} (f : ℝ → Vec n → Vec n) (μ : ℝ) :
    SatisfiesP3 f μ ↔
      0 ≤ μ ∧ (∀ t : ℝ, 0 ≤ t → ‖f t 0‖ ≤ μ) ∧
        ∀ x : Vec n, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖f t x‖ ≤ C :=
  Iff.rfl

/-- Under **(P2)** and **(P3)**, `‖f(t, x)‖ ≤ γ ‖x‖ + μ` for all `t ≥ 0` and `x ∈ ℝ^n`
(`main.tex:458`). -/
theorem norm_f_le_of_satisfiesP2_satisfiesP3 {n : ℕ} {f : ℝ → Vec n → Vec n} {γ μ : ℝ}
    (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ) {t : ℝ} (ht : 0 ≤ t) (x : Vec n) :
    ‖f t x‖ ≤ γ * ‖x‖ + μ := by
  have hsub : ‖f t x - f t 0‖ ≤ γ * ‖x - 0‖ := hP2.2.2 t ht x 0
  have h0 : ‖f t 0‖ ≤ μ := hP3.2.1 t ht
  calc ‖f t x‖ = ‖(f t x - f t 0) + f t 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f t x - f t 0‖ + ‖f t 0‖ := norm_add_le _ _
    _ ≤ γ * ‖x‖ + μ := by
      rw [sub_zero] at hsub
      exact add_le_add hsub h0

/-- Property **(P4)** (`main.tex:140`): `|f(t, x)| → +∞` as `|x| → +∞` for any fixed `t ≥ 0`. -/
def SatisfiesP4 {n : ℕ} (f : ℝ → Vec n → Vec n) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ R : ℝ, ∃ M_R : ℝ, ∀ x : Vec n, M_R ≤ ‖x‖ → R ≤ ‖f t x‖

theorem satisfiesP4_def {n : ℕ} (f : ℝ → Vec n → Vec n) :
    SatisfiesP4 f ↔
      ∀ t : ℝ, 0 ≤ t → ∀ R : ℝ, ∃ M_R : ℝ, ∀ x : Vec n, M_R ≤ ‖x‖ → R ≤ ‖f t x‖ :=
  Iff.rfl

@[simp]
theorem satisfiesP4_iff {n : ℕ} (f : ℝ → Vec n → Vec n) :
    SatisfiesP4 f ↔
      ∀ t : ℝ, 0 ≤ t → ∀ R : ℝ, ∃ M_R : ℝ, ∀ x : Vec n, M_R ≤ ‖x‖ → R ≤ ‖f t x‖ :=
  Iff.rfl

/-- Property **(P5)** (`main.tex:147`): `f(t, x)` and its spatial derivatives with respect to `x`
up to order `r` (`r ≥ 1`) are continuous functions of `(t, x) ∈ ℝ⁺ × ℝ^n`. -/
def SatisfiesP5 {n : ℕ} (f : ℝ → Vec n → Vec n) (r : ℕ) : Prop :=
  1 ≤ r ∧ Continuous (Function.uncurry f) ∧
    (∀ t : ℝ, 0 ≤ t → ContDiff ℝ r (f t)) ∧
    ∀ k : ℕ, k ≤ r →
      ContinuousOn (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (f p.1) p.2)
        (Ici (0 : ℝ) ×ˢ univ)

theorem satisfiesP5_def {n : ℕ} (f : ℝ → Vec n → Vec n) (r : ℕ) :
    SatisfiesP5 f r ↔
      1 ≤ r ∧ Continuous (Function.uncurry f) ∧
        (∀ t : ℝ, 0 ≤ t → ContDiff ℝ r (f t)) ∧
        ∀ k : ℕ, k ≤ r →
          ContinuousOn (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (f p.1) p.2)
            (Ici (0 : ℝ) ×ˢ univ) :=
  Iff.rfl

@[simp]
theorem satisfiesP5_iff {n : ℕ} (f : ℝ → Vec n → Vec n) (r : ℕ) :
    SatisfiesP5 f r ↔
      1 ≤ r ∧ Continuous (Function.uncurry f) ∧
        (∀ t : ℝ, 0 ≤ t → ContDiff ℝ r (f t)) ∧
        ∀ k : ℕ, k ≤ r →
          ContinuousOn (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (f p.1) p.2)
            (Ici (0 : ℝ) ×ˢ univ) :=
  Iff.rfl

/-- Exponential dichotomy on `ℝ⁺` with projection family `P(t)` and constants `K ≥ 1`, `α > 0`
as recalled in Remark 2.1 (`main.tex:149-159`). -/
def HasExponentialDichotomy {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (P : ℝ → LinOp n) (K α : ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → (P t).comp (P t) = P t) ∧ 1 ≤ K ∧ 0 < α ∧
    (∀ t s : ℝ, 0 ≤ s → s ≤ t → ‖(Φ t s).comp (P t)‖ ≤ K * Real.exp (-α * (t - s))) ∧
    (∀ t s : ℝ, 0 ≤ t → t ≤ s →
      ‖(Φ t s).comp (ContinuousLinearMap.id ℝ (Vec n) - P t)‖ ≤ K * Real.exp (α * (t - s)))

theorem hasExponentialDichotomy_def {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (P : ℝ → LinOp n) (K α : ℝ) :
    HasExponentialDichotomy Φ P K α ↔
      (∀ t : ℝ, 0 ≤ t → (P t).comp (P t) = P t) ∧ 1 ≤ K ∧ 0 < α ∧
        (∀ t s : ℝ, 0 ≤ s → s ≤ t → ‖(Φ t s).comp (P t)‖ ≤ K * Real.exp (-α * (t - s))) ∧
        (∀ t s : ℝ, 0 ≤ t → t ≤ s →
          ‖(Φ t s).comp (ContinuousLinearMap.id ℝ (Vec n) - P t)‖ ≤
            K * Real.exp (α * (t - s))) :=
  Iff.rfl

@[simp]
theorem hasExponentialDichotomy_iff {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (P : ℝ → LinOp n) (K α : ℝ) :
    HasExponentialDichotomy Φ P K α ↔
      (∀ t : ℝ, 0 ≤ t → (P t).comp (P t) = P t) ∧ 1 ≤ K ∧ 0 < α ∧
        (∀ t s : ℝ, 0 ≤ s → s ≤ t → ‖(Φ t s).comp (P t)‖ ≤ K * Real.exp (-α * (t - s))) ∧
        (∀ t s : ℝ, 0 ≤ t → t ≤ s →
          ‖(Φ t s).comp (ContinuousLinearMap.id ℝ (Vec n) - P t)‖ ≤
            K * Real.exp (α * (t - s))) :=
  Iff.rfl

/-- **Remark 2.1** (`main.tex:149-159`): Property **(P1)** with `K ≥ 1` says that the linear system
(2.1) has uniform exponential dichotomy on `ℝ⁺` with projection `P(t) = I_n`. -/
theorem remark_2_1_exponentialDichotomy_id {n : ℕ} {Φ : ℝ → ℝ → LinOp n} {K α : ℝ}
    (hP1 : SatisfiesP1 Φ K α) (hK : 1 ≤ K) :
    HasExponentialDichotomy Φ (fun _ ↦ ContinuousLinearMap.id ℝ (Vec n)) K α := by
  refine ⟨fun _ _ ↦ ContinuousLinearMap.comp_id _, hK, hP1.2.1, ?_, ?_⟩
  · intro t s hs hst
    simpa using hP1.2.2 t s hs hst
  · intro t s _ _
    rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]
    positivity

/-- Predicate stating that `H : ℝ × ℝ^n → ℝ^n` maps every solution of `x' = A(t) x + f₁(t, x)` on
`ℝ⁺` to a solution of `y' = A(t) y + f₂(t, y)` on `ℝ⁺` (`main.tex:232, 237`). -/
def MapsSolutions {n : ℕ} (A : ℝ → LinOp n) (f₁ f₂ : ℝ → Vec n → Vec n)
    (H : ℝ → Vec n → Vec n) : Prop :=
  ∀ x : ℝ → Vec n,
    (∀ t : ℝ, 0 ≤ t → HasDerivAt x (A t (x t) + f₁ t (x t)) t) →
    ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s ↦ H s (x s)) (A t (H t (x t)) + f₂ t (H t (x t))) t

theorem mapsSolutions_def {n : ℕ} (A : ℝ → LinOp n) (f₁ f₂ : ℝ → Vec n → Vec n)
    (H : ℝ → Vec n → Vec n) :
    MapsSolutions A f₁ f₂ H ↔
      ∀ x : ℝ → Vec n,
        (∀ t : ℝ, 0 ≤ t → HasDerivAt x (A t (x t) + f₁ t (x t)) t) →
        ∀ t : ℝ, 0 ≤ t →
          HasDerivAt (fun s ↦ H s (x s)) (A t (H t (x t)) + f₂ t (H t (x t))) t :=
  Iff.rfl

@[simp]
theorem mapsSolutions_iff {n : ℕ} (A : ℝ → LinOp n) (f₁ f₂ : ℝ → Vec n → Vec n)
    (H : ℝ → Vec n → Vec n) :
    MapsSolutions A f₁ f₂ H ↔
      ∀ x : ℝ → Vec n,
        (∀ t : ℝ, 0 ≤ t → HasDerivAt x (A t (x t) + f₁ t (x t)) t) →
        ∀ t : ℝ, 0 ≤ t →
          HasDerivAt (fun s ↦ H s (x s)) (A t (H t (x t)) + f₂ t (H t (x t))) t :=
  Iff.rfl

/-- Condition (ii) of Definition 3.1 (`main.tex:233`): `H(t, x) → H(t, x₀)` as `x → x₀`,
uniformly with respect to `t ∈ ℝ⁺`. -/
def IsUniformInTimeContinuous {n : ℕ} (H : ℝ → Vec n → Vec n) : Prop :=
  ∀ x₀ : Vec n, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : Vec n, ‖x - x₀‖ < δ → ∀ t : ℝ, 0 ≤ t → ‖H t x - H t x₀‖ < ε

theorem isUniformInTimeContinuous_def {n : ℕ} (H : ℝ → Vec n → Vec n) :
    IsUniformInTimeContinuous H ↔
      ∀ x₀ : Vec n, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : Vec n, ‖x - x₀‖ < δ → ∀ t : ℝ, 0 ≤ t → ‖H t x - H t x₀‖ < ε :=
  Iff.rfl

@[simp]
theorem isUniformInTimeContinuous_iff {n : ℕ} (H : ℝ → Vec n → Vec n) :
    IsUniformInTimeContinuous H ↔
      ∀ x₀ : Vec n, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : Vec n, ‖x - x₀‖ < δ → ∀ t : ℝ, 0 ≤ t → ‖H t x - H t x₀‖ < ε :=
  Iff.rfl

/-- Condition (iii) of Definition 3.1 (`main.tex:234`): `|H(t, x)| → +∞` as `|x| → +∞`,
uniformly with respect to `t ∈ ℝ⁺`. -/
def IsUniformInTimeCoercive {n : ℕ} (H : ℝ → Vec n → Vec n) : Prop :=
  ∀ R : ℝ, ∃ M_R : ℝ, ∀ x : Vec n, M_R ≤ ‖x‖ → ∀ t : ℝ, 0 ≤ t → R ≤ ‖H t x‖

theorem isUniformInTimeCoercive_def {n : ℕ} (H : ℝ → Vec n → Vec n) :
    IsUniformInTimeCoercive H ↔
      ∀ R : ℝ, ∃ M_R : ℝ, ∀ x : Vec n, M_R ≤ ‖x‖ → ∀ t : ℝ, 0 ≤ t → R ≤ ‖H t x‖ :=
  Iff.rfl

@[simp]
theorem isUniformInTimeCoercive_iff {n : ℕ} (H : ℝ → Vec n → Vec n) :
    IsUniformInTimeCoercive H ↔
      ∀ R : ℝ, ∃ M_R : ℝ, ∀ x : Vec n, M_R ≤ ‖x‖ → ∀ t : ℝ, 0 ≤ t → R ≤ ‖H t x‖ :=
  Iff.rfl

/-- Condition (iv) of Definition 3.1 (`main.tex:235-237`): for every fixed `τ ∈ ℝ⁺`, `u ↦ H(τ, u)`
is a homeomorphism of `ℝ^n` with inverse `u ↦ G(τ, u)`. -/
def IsSpatialHomeomorphismPair {n : ℕ} (H G : ℝ → Vec n → Vec n) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ →
    Continuous (H τ) ∧ Continuous (G τ) ∧
      (∀ u : Vec n, G τ (H τ u) = u) ∧ (∀ v : Vec n, H τ (G τ v) = v)

theorem isSpatialHomeomorphismPair_def {n : ℕ} (H G : ℝ → Vec n → Vec n) :
    IsSpatialHomeomorphismPair H G ↔
      ∀ τ : ℝ, 0 ≤ τ →
        Continuous (H τ) ∧ Continuous (G τ) ∧
          (∀ u : Vec n, G τ (H τ u) = u) ∧ (∀ v : Vec n, H τ (G τ v) = v) :=
  Iff.rfl

@[simp]
theorem isSpatialHomeomorphismPair_iff {n : ℕ} (H G : ℝ → Vec n → Vec n) :
    IsSpatialHomeomorphismPair H G ↔
      ∀ τ : ℝ, 0 ≤ τ →
        Continuous (H τ) ∧ Continuous (G τ) ∧
          (∀ u : Vec n, G τ (H τ u) = u) ∧ (∀ v : Vec n, H τ (G τ v) = v) :=
  Iff.rfl

/-- **Definition 3.1** (`\label{TopEq}`, `main.tex:229-238`): `(H, G)` witnesses an
`ℝ⁺`-topological equivalence between the linear system (2.1) `x' = A(t) x` and the nonlinear
system (2.2) `y' = A(t) y + f(t, y)`. -/
structure IsRPlusTopologicallyEquivalent {n : ℕ} (A : ℝ → LinOp n)
    (f H G : ℝ → Vec n → Vec n) : Prop where
  /-- (i) `H` maps solutions of (2.1) to solutions of (2.2). -/
  maps_lin_to_nonlin : MapsSolutions A (fun _ _ ↦ 0) f H
  /-- `G = H⁻¹` maps solutions of (2.2) to solutions of (2.1). -/
  maps_nonlin_to_lin : MapsSolutions A f (fun _ _ ↦ 0) G
  /-- (ii) `H(t, x) → H(t, x₀)` as `x → x₀`, uniformly with respect to `t ∈ ℝ⁺`. -/
  uniform_cont_H : IsUniformInTimeContinuous H
  /-- (ii) `G(t, y) → G(t, y₀)` as `y → y₀`, uniformly with respect to `t ∈ ℝ⁺`. -/
  uniform_cont_G : IsUniformInTimeContinuous G
  /-- (iii) `|H(t, x)| → +∞` as `|x| → +∞`, uniformly with respect to `t ∈ ℝ⁺`. -/
  coercive_H : IsUniformInTimeCoercive H
  /-- (iii) `|G(t, y)| → +∞` as `|y| → +∞`, uniformly with respect to `t ∈ ℝ⁺`. -/
  coercive_G : IsUniformInTimeCoercive G
  /-- (iv) For every fixed `τ ∈ ℝ⁺`, `H(τ, ·)` and `G(τ, ·)` are inverse homeomorphisms of `ℝ^n`. -/
  spatial_homeo : IsSpatialHomeomorphismPair H G

/-- Existential form of Definition 3.1 (`\label{TopEq}`, `main.tex:229-238`). -/
def AreRPlusTopologicallyEquivalent {n : ℕ} (A : ℝ → LinOp n) (f : ℝ → Vec n → Vec n) : Prop :=
  ∃ H G : ℝ → Vec n → Vec n, IsRPlusTopologicallyEquivalent A f H G

theorem areRPlusTopologicallyEquivalent_def {n : ℕ} (A : ℝ → LinOp n) (f : ℝ → Vec n → Vec n) :
    AreRPlusTopologicallyEquivalent A f ↔
      ∃ H G : ℝ → Vec n → Vec n, IsRPlusTopologicallyEquivalent A f H G :=
  Iff.rfl

@[simp]
theorem areRPlusTopologicallyEquivalent_iff {n : ℕ} (A : ℝ → LinOp n) (f : ℝ → Vec n → Vec n) :
    AreRPlusTopologicallyEquivalent A f ↔
      ∃ H G : ℝ → Vec n → Vec n, IsRPlusTopologicallyEquivalent A f H G :=
  Iff.rfl

/-- **Definition 4.1** (`main.tex:757-768`): `(H, G)` witnesses an `ℝ⁺`-continuous topological
equivalence between (2.1) and (2.2) if `(H, G)` is an `ℝ⁺`-topological equivalence and both `H` and
`G` are jointly continuous on `ℝ⁺ × ℝ^n`. -/
structure IsRPlusContinuouslyTopologicallyEquivalent {n : ℕ} (A : ℝ → LinOp n)
    (f H G : ℝ → Vec n → Vec n) : Prop where
  /-- Conditions (i)--(iv) of Definition 3.1. -/
  toTopEq : IsRPlusTopologicallyEquivalent A f H G
  /-- (v) Joint continuity of `H` on `ℝ⁺ × ℝ^n`. -/
  continuousOn_H : ContinuousOn (Function.uncurry H) (Ici (0 : ℝ) ×ˢ univ)
  /-- (v) Joint continuity of `G` on `ℝ⁺ × ℝ^n`. -/
  continuousOn_G : ContinuousOn (Function.uncurry G) (Ici (0 : ℝ) ×ˢ univ)

/-- Existential form of Definition 4.1 (`main.tex:757-768`). -/
def AreRPlusContinuouslyTopologicallyEquivalent {n : ℕ} (A : ℝ → LinOp n)
    (f : ℝ → Vec n → Vec n) : Prop :=
  ∃ H G : ℝ → Vec n → Vec n, IsRPlusContinuouslyTopologicallyEquivalent A f H G

theorem areRPlusContinuouslyTopologicallyEquivalent_def {n : ℕ} (A : ℝ → LinOp n)
    (f : ℝ → Vec n → Vec n) :
    AreRPlusContinuouslyTopologicallyEquivalent A f ↔
      ∃ H G : ℝ → Vec n → Vec n, IsRPlusContinuouslyTopologicallyEquivalent A f H G :=
  Iff.rfl

@[simp]
theorem areRPlusContinuouslyTopologicallyEquivalent_iff {n : ℕ} (A : ℝ → LinOp n)
    (f : ℝ → Vec n → Vec n) :
    AreRPlusContinuouslyTopologicallyEquivalent A f ↔
      ∃ H G : ℝ → Vec n → Vec n, IsRPlusContinuouslyTopologicallyEquivalent A f H G :=
  Iff.rfl

/-- **Definition 5.1** (`\label{TopEqCr}`, `main.tex:873-882`): `(H, G)` witnesses a
`C^r`-continuous topological equivalence on `ℝ⁺` (`r ≥ 1`) between (2.1) and (2.2). -/
structure IsCrContinuouslyTopologicallyEquivalent {n : ℕ} (A : ℝ → LinOp n)
    (f H G : ℝ → Vec n → Vec n) (r : ℕ) : Prop where
  /-- `r ≥ 1`. -/
  one_le_r : 1 ≤ r
  /-- (i) The systems are `ℝ⁺`-continuously topologically equivalent via `(H, G)`. -/
  toContTopEq : IsRPlusContinuouslyTopologicallyEquivalent A f H G
  /-- (ii) For any fixed `t ∈ ℝ⁺`, `u ↦ H(t, u)` is `C^r` on `ℝ^n`. -/
  contDiff_H : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ r (H t)
  /-- (ii) For any fixed `t ∈ ℝ⁺`, `v ↦ G(t, v) = H⁻¹(t, v)` is `C^r` on `ℝ^n`. -/
  contDiff_G : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ r (G t)
  /-- (iii) Spatial derivatives of `H` up to order `r` are continuous on `ℝ⁺ × ℝ^n`. -/
  continuousOn_iteratedFDeriv_H : ∀ k : ℕ, k ≤ r →
    ContinuousOn (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (H p.1) p.2)
      (Ici (0 : ℝ) ×ˢ univ)
  /-- (iii) Spatial derivatives of `G` up to order `r` are continuous on `ℝ⁺ × ℝ^n`. -/
  continuousOn_iteratedFDeriv_G : ∀ k : ℕ, k ≤ r →
    ContinuousOn (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (G p.1) p.2)
      (Ici (0 : ℝ) ×ˢ univ)

/-- Existential form of Definition 5.1 (`\label{TopEqCr}`, `main.tex:873-882`). -/
def AreCrContinuouslyTopologicallyEquivalent {n : ℕ} (A : ℝ → LinOp n)
    (f : ℝ → Vec n → Vec n) (r : ℕ) : Prop :=
  ∃ H G : ℝ → Vec n → Vec n, IsCrContinuouslyTopologicallyEquivalent A f H G r

theorem areCrContinuouslyTopologicallyEquivalent_def {n : ℕ} (A : ℝ → LinOp n)
    (f : ℝ → Vec n → Vec n) (r : ℕ) :
    AreCrContinuouslyTopologicallyEquivalent A f r ↔
      ∃ H G : ℝ → Vec n → Vec n, IsCrContinuouslyTopologicallyEquivalent A f H G r :=
  Iff.rfl

@[simp]
theorem areCrContinuouslyTopologicallyEquivalent_iff {n : ℕ} (A : ℝ → LinOp n)
    (f : ℝ → Vec n → Vec n) (r : ℕ) :
    AreCrContinuouslyTopologicallyEquivalent A f r ↔
      ∃ H G : ℝ → Vec n → Vec n, IsCrContinuouslyTopologicallyEquivalent A f H G r :=
  Iff.rfl

/-- Recursive Picard sequence `z_j^*(s; (t, ξ))` defined in equation (3.5) (`\label{induccion}`,
`main.tex:273-278`):
* `z_0^*(s; (t, ξ)) = ∫_0^s Φ(s, r) f(r, x(r, t, ξ)) dr`
* `z_{j+1}^*(s; (t, ξ)) = ∫_0^s Φ(s, r) f(r, x(r, t, ξ) + z_j^*(r; (t, ξ))) dr`. -/
def zStarIter {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n) :
    ℕ → ℝ → ℝ → Vec n → Vec n
  | 0, s, t, ξ => ∫ r in (0 : ℝ)..s, Φ s r (f r (linearSol Φ r t ξ))
  | j + 1, s, t, ξ =>
      ∫ r in (0 : ℝ)..s, Φ s r (f r (linearSol Φ r t ξ + zStarIter Φ f j r t ξ))

@[simp]
theorem zStarIter_zero {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (s t : ℝ) (ξ : Vec n) :
    zStarIter Φ f 0 s t ξ = ∫ r in (0 : ℝ)..s, Φ s r (f r (linearSol Φ r t ξ)) := by rfl

@[simp]
theorem zStarIter_succ {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (j : ℕ) (s t : ℝ) (ξ : Vec n) :
    zStarIter Φ f (j + 1) s t ξ =
      ∫ r in (0 : ℝ)..s, Φ s r (f r (linearSol Φ r t ξ + zStarIter Φ f j r t ξ)) := by rfl

@[simp]
theorem zStarIter_at_zero {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (j : ℕ) (t : ℝ) (ξ : Vec n) :
    zStarIter Φ f j 0 t ξ = 0 := by
  cases j <;> simp [zStarIter]

/-- The function `w^*(s; (τ, η)) = - ∫_0^s Φ(s, r) f(r, y(r, τ, η)) dr` solving the system (3.7)
(`\label{pivote2}`, `main.tex:318-327`). -/
def wStar {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (y : ℝ → ℝ → Vec n → Vec n) (s τ : ℝ) (η : Vec n) : Vec n :=
  - ∫ r in (0 : ℝ)..s, Φ s r (f r (y r τ η))

theorem wStar_def {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (y : ℝ → ℝ → Vec n → Vec n) (s τ : ℝ) (η : Vec n) :
    wStar Φ f y s τ η = - ∫ r in (0 : ℝ)..s, Φ s r (f r (y r τ η)) := by rfl

@[simp]
theorem wStar_apply {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (y : ℝ → ℝ → Vec n → Vec n) (s τ : ℝ) (η : Vec n) :
    wStar Φ f y s τ η = - ∫ r in (0 : ℝ)..s, Φ s r (f r (y r τ η)) := by rfl

theorem wStar_at_zero {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (y : ℝ → ℝ → Vec n → Vec n) (τ : ℝ) (η : Vec n) :
    wStar Φ f y 0 τ η = 0 := by
  simp [wStar]

/-- The Palmer--Lin map `G(t, η) = η + w^*(t; (t, η)) = η - ∫_0^t Φ(t, s) f(s, y(s, t, η)) ds`
defined in equation (3.6) (`\label{Homeo-G}`, `main.tex:309-314`). -/
def mapG {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (y : ℝ → ℝ → Vec n → Vec n) (t : ℝ) (η : Vec n) : Vec n :=
  η + wStar Φ f y t t η

theorem mapG_def {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (y : ℝ → ℝ → Vec n → Vec n) (t : ℝ) (η : Vec n) :
    mapG Φ f y t η = η + wStar Φ f y t t η := by rfl

@[simp]
theorem mapG_apply {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (y : ℝ → ℝ → Vec n → Vec n) (t : ℝ) (η : Vec n) :
    mapG Φ f y t η = η - ∫ s in (0 : ℝ)..t, Φ t s (f s (y s t η)) := by
  simp [mapG, wStar, sub_eq_add_neg]

theorem mapG_at_zero {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (y : ℝ → ℝ → Vec n → Vec n) (η : Vec n) :
    mapG Φ f y 0 η = η := by
  simp [mapG]

/-- Property **(N)** (`main.tex:350-352`): for any `j ∈ ℕ` and any fixed `s, t ∈ ℝ⁺`,
`|x(s, t, ξ) + z_j^*(s; (t, ξ))| → +∞` as `|ξ| → +∞`. -/
def SatisfiesN {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n) : Prop :=
  ∀ j : ℕ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    ∀ R : ℝ, ∃ M_R : ℝ, ∀ ξ : Vec n, M_R ≤ ‖ξ‖ →
      R ≤ ‖linearSol Φ s t ξ + zStarIter Φ f j s t ξ‖

theorem satisfiesN_def {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n) :
    SatisfiesN Φ f ↔
      ∀ j : ℕ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        ∀ R : ℝ, ∃ M_R : ℝ, ∀ ξ : Vec n, M_R ≤ ‖ξ‖ →
          R ≤ ‖linearSol Φ s t ξ + zStarIter Φ f j s t ξ‖ :=
  Iff.rfl

@[simp]
theorem satisfiesN_iff {n : ℕ} (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n) :
    SatisfiesN Φ f ↔
      ∀ j : ℕ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        ∀ R : ℝ, ∃ M_R : ℝ, ∀ ξ : Vec n, M_R ≤ ‖ξ‖ →
          R ≤ ‖linearSol Φ s t ξ + zStarIter Φ f j s t ξ‖ :=
  Iff.rfl

/-- Auxiliary function `θ₀(t)` introduced in the proof of Lemma 3.5 (`main.tex:498-501`):
`θ₀(t) = K γ t` if `α = M`, and `K γ (e^{(M - α) t} - 1) / (M - α)` otherwise. -/
def theta0 (K γ α M t : ℝ) : ℝ :=
  if α = M then K * γ * t else K * γ * ((Real.exp ((M - α) * t) - 1) / (M - α))

theorem theta0_def (K γ α M t : ℝ) :
    theta0 K γ α M t =
      if α = M then K * γ * t else K * γ * ((Real.exp ((M - α) * t) - 1) / (M - α)) := by rfl

@[simp]
theorem theta0_of_eq {K γ α M : ℝ} (h : α = M) (t : ℝ) :
    theta0 K γ α M t = K * γ * t := by
  simp [theta0, h]

theorem theta0_of_ne {K γ α M : ℝ} (h : α ≠ M) (t : ℝ) :
    theta0 K γ α M t = K * γ * ((Real.exp ((M - α) * t) - 1) / (M - α)) := by
  simp [theta0, h]

/-- Auxiliary function `θ(t)` introduced in the proof of Theorem 3.6 (`main.tex:633`):
`θ(t) = 1 + K γ t` if `M + γ = α`, and `1 + K γ (e^{(M + γ - α) t} - 1) / (M + γ - α)` otherwise. -/
def theta (K γ α M t : ℝ) : ℝ :=
  1 + theta0 K γ α (M + γ) t

theorem theta_def (K γ α M t : ℝ) :
    theta K γ α M t = 1 + theta0 K γ α (M + γ) t := by rfl

end Papers.arxiv_2310_09936

end
