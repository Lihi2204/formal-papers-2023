module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carl Leake, "The Theory of Functional Connections on Vector Spaces", arXiv:2302.10223 (2023-02-20),
https://arxiv.org/abs/2302.10223. Original paper copyright (c) 2023 Carl Leake, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.FunctionalConnections.Multivariate
public import PaperLib.NumericalAnalysis.Approximation.FunctionalConnections.PointConstraint
public import Papers.arxiv_2302_10223.SliceOperators

/-!
# Multivariate Theory of Functional Connections on Vector Spaces

This module formalizes the full `n`-dimensional recursive Theory of Functional Connections (TFC)
construction from Section 3 of Carl Leake, *The Theory of Functional Connections on Vector Spaces*
(`arXiv:2302.10223`), building on the slice constraint operators and partial constrained expressions
in `Papers.«arxiv-2302.10223».SliceOperators`.

Folding `Papers.«arxiv-2302.10223».partialConstrainedExprWith` (and field-level
`Papers.«arxiv-2302.10223».partialConstrainedExpr`) across `List.finRange n` defines the full
multivariate constrained expression `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith` /
`Papers.«arxiv-2302.10223».multivariateConstrainedExpr`. Under pairwise Fubini commutation of
coordinate-slice operators, boundary compatibility of the target slice functions `κ`, scalar-action
compatibility, and invertible scalar support matrices, it simultaneously satisfies all constraints
across all `n` dimensions, reproduces simultaneous solutions, is idempotent, and parametrizes the
full constrained affine subspace. For `Finsupp` point-evaluation constraints, scalar compatibility
and Fubini commutation are discharged automatically.

## Main declarations

- Ring-level `n`-dimensional recursive multivariate constrained expression:
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith_def`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith_eq_recursiveWith`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith_eq_foldl`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith_reproduces`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith_satisfies_all`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith_idempotent`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith_parametrizes`.
- Field-level `n`-dimensional recursive multivariate constrained expression:
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_def`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_eq_recursive`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_eq_with`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_eq_foldl`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_satisfies_all`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_reproduces`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_idempotent`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_parametrizes`.
- Finite-support point-evaluation constraints across `n` coordinates:
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_pointConstraint_satisfies_all`.

## Source correspondence

From `main.tex` (`arXiv:2302.10223`, Section 3, lines 95–107):

- Lines 96–106 (non-interfering input types `A_j` for `j : Fin n`, vector space `V` over `F`,
  recursive multivariate TFC composition, simultaneous constraint satisfaction, reproduction,
  idempotence, and affine-subspace parametrization):
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith_eq_foldl`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith_satisfies_all`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith_reproduces`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith_idempotent`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith_parametrizes`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_eq_foldl`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_satisfies_all`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_reproduces`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_idempotent`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_parametrizes`,
  `Papers.«arxiv-2302.10223».multivariateConstrainedExpr_pointConstraint_satisfies_all`.

-/

@[expose] public section

namespace Papers.arxiv_2302_10223

section MultivariateConstrainedExprWith

section CommRing

variable {n : ℕ} {A : Fin n → Type*} {ι : Fin n → Type*} [∀ k, Fintype (ι k)]
variable {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]

/-- Full `n`-dimensional recursive multivariate TFC constrained expression over a commutative ring
`F` and `F`-module `V`, folding `FunctionalConnections.coordStepWith` across `List.finRange n`. -/
def multivariateConstrainedExprWith (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (α : (k : Fin n) → Matrix (ι k) (ι k) F)
    (x : ∀ j, A j) (g : (∀ j, A j) → V) : V :=
  FunctionalConnections.recursiveWith C κ s α g x

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith` in
terms of `FunctionalConnections.recursiveWith`. -/
theorem multivariateConstrainedExprWith_def (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (α : (k : Fin n) → Matrix (ι k) (ι k) F)
    (x : ∀ j, A j) (g : (∀ j, A j) → V) :
    multivariateConstrainedExprWith C κ s α x g =
      FunctionalConnections.recursiveWith C κ s α g x :=
  rfl

/-- As a function of `x : ∀ j, A j` for fixed `g`,
`Papers.«arxiv-2302.10223».multivariateConstrainedExprWith` coincides with
`FunctionalConnections.recursiveWith C κ s α g`. -/
theorem multivariateConstrainedExprWith_eq_recursiveWith
    (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (α : (k : Fin n) → Matrix (ι k) (ι k) F)
    (g : (∀ j, A j) → V) :
    (fun x ↦ multivariateConstrainedExprWith C κ s α x g) =
      FunctionalConnections.recursiveWith C κ s α g :=
  rfl

/-- Expresses `Papers.«arxiv-2302.10223».multivariateConstrainedExprWith` explicitly as a
sequential fold of `Papers.«arxiv-2302.10223».partialConstrainedExprWith` over
`List.finRange n`. -/
theorem multivariateConstrainedExprWith_eq_foldl (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (α : (k : Fin n) → Matrix (ι k) (ι k) F)
    (x : ∀ j, A j) (g : (∀ j, A j) → V) :
    multivariateConstrainedExprWith C κ s α x g =
      ((List.finRange n).foldl
        (fun u k y ↦ partialConstrainedExprWith k (C k) (κ k) (s k) (α k) y u) g) x := by
  rw [multivariateConstrainedExprWith_def, FunctionalConnections.recursiveWith_def,
    FunctionalConnections.recursiveFoldWith_def]
  have hstep :
      (fun u k ↦ FunctionalConnections.coordStepWith k (C k) (κ k) (s k) (α k) u) =
        (fun u k y ↦ partialConstrainedExprWith k (C k) (κ k) (s k) (α k) y u) := by
    ext u k y
    exact (partialConstrainedExprWith_def k (C k) (κ k) (s k) (α k) y u).symm
  rw [hstep]

/-- **Simultaneous solution reproduction over a commutative ring**: if `g` already satisfies all
constraints across all `n` dimensions, `multivariateConstrainedExprWith` reproduces `g` unchanged.
-/
theorem multivariateConstrainedExprWith_reproduces {C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V}
    {κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V}
    {s : (k : Fin n) → ι k → A k → F} {α : (k : Fin n) → Matrix (ι k) (ι k) F}
    {g : (∀ j, A j) → V} (hg : ∀ k i, sliceConstraintOp k (C k i) g = κ k i) :
    (fun x ↦ multivariateConstrainedExprWith C κ s α x g) = g := by
  rw [multivariateConstrainedExprWith_eq_recursiveWith]
  exact FunctionalConnections.recursiveWith_eq_self fun k i ↦ by
    rw [← sliceConstraintOp_def]
    exact hg k i

end CommRing

section Decidable

variable {n : ℕ} {A : Fin n → Type*} {ι : Fin n → Type*}
variable [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
variable {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]

/-- **Ring-level simultaneous `n`-dimensional constraint satisfaction**: under scalar-action
compatibility, right-invertible scalar support matrices, pairwise commutation, and boundary
compatibility, `multivariateConstrainedExprWith` satisfies every constraint across all `n`
coordinates. -/
theorem multivariateConstrainedExprWith_satisfies_all
    {C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V}
    {C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F}
    {κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V}
    {s : (k : Fin n) → ι k → A k → F} {α : (k : Fin n) → Matrix (ι k) (ι k) F}
    (hcompat : ∀ k i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hα : ∀ k, FunctionalConnections.supportMatrix (C_F k) (s k) * α k = 1)
    (hcomm : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : (∀ r, A r) → V) (x : ∀ r, A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : ∀ r, A r),
        C l j (fun a_l ↦ κ k i (FunctionalConnections.removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (FunctionalConnections.removeCoord l (Function.update x k a_k))))
    (g : (∀ j, A j) → V) :
    ∀ k i, sliceConstraintOp k (C k i)
      (fun x ↦ multivariateConstrainedExprWith C κ s α x g) = κ k i := by
  intro k i
  rw [multivariateConstrainedExprWith_eq_recursiveWith, sliceConstraintOp_def]
  exact FunctionalConnections.apply_recursiveWith hcompat hα hcomm hbdry g k i

/-- **Idempotence of `multivariateConstrainedExprWith`** under scalar compatibility,
right-invertible support matrices, pairwise commutation, and boundary compatibility. -/
theorem multivariateConstrainedExprWith_idempotent
    {C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V}
    {C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F}
    {κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V}
    {s : (k : Fin n) → ι k → A k → F} {α : (k : Fin n) → Matrix (ι k) (ι k) F}
    (hcompat : ∀ k i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hα : ∀ k, FunctionalConnections.supportMatrix (C_F k) (s k) * α k = 1)
    (hcomm : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : (∀ r, A r) → V) (x : ∀ r, A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : ∀ r, A r),
        C l j (fun a_l ↦ κ k i (FunctionalConnections.removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (FunctionalConnections.removeCoord l (Function.update x k a_k))))
    (g : (∀ j, A j) → V) (x : ∀ j, A j) :
    multivariateConstrainedExprWith C κ s α x
        (fun y ↦ multivariateConstrainedExprWith C κ s α y g) =
      multivariateConstrainedExprWith C κ s α x g := by
  rw [multivariateConstrainedExprWith_def, multivariateConstrainedExprWith_eq_recursiveWith]
  exact congrFun (FunctionalConnections.recursiveWith_idempotent hcompat hα hcomm hbdry g) x

/-- **Ring-level affine-subspace parametrization**: the range of
`fun g x ↦ multivariateConstrainedExprWith C κ s α x g` equals the joint constrained subspace
`{u | ∀ k i, sliceConstraintOp k (C k i) u = κ k i}`. -/
theorem multivariateConstrainedExprWith_parametrizes
    {C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V}
    {C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F}
    {κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V}
    {s : (k : Fin n) → ι k → A k → F} {α : (k : Fin n) → Matrix (ι k) (ι k) F}
    (hcompat : ∀ k i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hα : ∀ k, FunctionalConnections.supportMatrix (C_F k) (s k) * α k = 1)
    (hcomm : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : (∀ r, A r) → V) (x : ∀ r, A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : ∀ r, A r),
        C l j (fun a_l ↦ κ k i (FunctionalConnections.removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (FunctionalConnections.removeCoord l (Function.update x k a_k)))) :
    {u : (∀ j, A j) → V | ∀ k i, sliceConstraintOp k (C k i) u = κ k i} =
      Set.range (fun g x ↦ multivariateConstrainedExprWith C κ s α x g) := by
  have hfun : (fun g x ↦ multivariateConstrainedExprWith C κ s α x g) =
      FunctionalConnections.recursiveWith C κ s α := by
    ext g x
    exact multivariateConstrainedExprWith_def C κ s α x g
  rw [hfun]
  simp only [sliceConstraintOp_def]
  exact (FunctionalConnections.range_recursiveWith_eq hcompat hα hcomm hbdry).symm

end Decidable

end MultivariateConstrainedExprWith

section MultivariateConstrainedExpr

variable {n : ℕ} {A : Fin n → Type*} {ι : Fin n → Type*}
variable [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Full `n`-dimensional recursive multivariate TFC constrained expression over a field `F` and
`F`-vector space `V`, inverting each coordinate scalar support matrix
`FunctionalConnections.supportMatrix (C_F k) (s k)`. -/
noncomputable def multivariateConstrainedExpr (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F)
    (κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (x : ∀ j, A j) (g : (∀ j, A j) → V) : V :=
  FunctionalConnections.recursive C C_F κ s g x

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».multivariateConstrainedExpr` in terms
of `FunctionalConnections.recursive`. -/
theorem multivariateConstrainedExpr_def (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F)
    (κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (x : ∀ j, A j) (g : (∀ j, A j) → V) :
    multivariateConstrainedExpr C C_F κ s x g =
      FunctionalConnections.recursive C C_F κ s g x :=
  rfl

/-- As a function of `x : ∀ j, A j` for fixed `g`,
`Papers.«arxiv-2302.10223».multivariateConstrainedExpr` coincides with
`FunctionalConnections.recursive C C_F κ s g`. -/
theorem multivariateConstrainedExpr_eq_recursive (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F)
    (κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (g : (∀ j, A j) → V) :
    (fun x ↦ multivariateConstrainedExpr C C_F κ s x g) =
      FunctionalConnections.recursive C C_F κ s g :=
  rfl

/-- `Papers.«arxiv-2302.10223».multivariateConstrainedExpr` specializes
`Papers.«arxiv-2302.10223».multivariateConstrainedExprWith` to
`α k = (FunctionalConnections.supportMatrix (C_F k) (s k))⁻¹`. -/
theorem multivariateConstrainedExpr_eq_with (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F)
    (κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (x : ∀ j, A j) (g : (∀ j, A j) → V) :
    multivariateConstrainedExpr C C_F κ s x g =
      multivariateConstrainedExprWith C κ s
        (fun k ↦ (FunctionalConnections.supportMatrix (C_F k) (s k))⁻¹) x g := by
  rw [multivariateConstrainedExpr_def, FunctionalConnections.recursive_def,
    multivariateConstrainedExprWith_def]

/-- Expresses `Papers.«arxiv-2302.10223».multivariateConstrainedExpr` explicitly as a
sequential fold of `Papers.«arxiv-2302.10223».partialConstrainedExpr` over `List.finRange n`.
-/
theorem multivariateConstrainedExpr_eq_foldl (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F)
    (κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (x : ∀ j, A j) (g : (∀ j, A j) → V) :
    multivariateConstrainedExpr C C_F κ s x g =
      ((List.finRange n).foldl
        (fun u k y ↦ partialConstrainedExpr k (C k) (C_F k) (κ k) (s k) y u) g) x := by
  rw [multivariateConstrainedExpr_eq_with, multivariateConstrainedExprWith_eq_foldl]
  simp only [partialConstrainedExpr_eq_with]

/-- **Simultaneous `n`-dimensional constraint satisfaction over a field**: under scalar-action
compatibility, nonsingular scalar support matrices, pairwise commutation, and boundary
compatibility, `multivariateConstrainedExpr` satisfies all constraints across every coordinate
`k : Fin n`. -/
theorem multivariateConstrainedExpr_satisfies_all
    {C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V}
    {C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F}
    {κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V}
    {s : (k : Fin n) → ι k → A k → F}
    (hcompat : ∀ k i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hdet : ∀ k, (FunctionalConnections.supportMatrix (C_F k) (s k)).det ≠ 0)
    (hcomm : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : (∀ r, A r) → V) (x : ∀ r, A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : ∀ r, A r),
        C l j (fun a_l ↦ κ k i (FunctionalConnections.removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (FunctionalConnections.removeCoord l (Function.update x k a_k))))
    (g : (∀ j, A j) → V) :
    ∀ k i, sliceConstraintOp k (C k i)
      (fun x ↦ multivariateConstrainedExpr C C_F κ s x g) = κ k i := by
  intro k i
  rw [multivariateConstrainedExpr_eq_recursive, sliceConstraintOp_def]
  exact FunctionalConnections.apply_recursive hcompat hdet hcomm hbdry g k i

/-- **Simultaneous solution reproduction over a field**: if `g` already satisfies all constraints
across all `n` dimensions, `multivariateConstrainedExpr` reproduces `g` unchanged. -/
theorem multivariateConstrainedExpr_reproduces {C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V}
    {C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F}
    {κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V}
    {s : (k : Fin n) → ι k → A k → F} {g : (∀ j, A j) → V}
    (hg : ∀ k i, sliceConstraintOp k (C k i) g = κ k i) :
    (fun x ↦ multivariateConstrainedExpr C C_F κ s x g) = g := by
  rw [multivariateConstrainedExpr_eq_recursive]
  exact FunctionalConnections.recursive_eq_self fun k i ↦ by
    rw [← sliceConstraintOp_def]
    exact hg k i

/-- **Idempotence of `multivariateConstrainedExpr`** under scalar compatibility, nonsingular
support matrices, pairwise commutation, and boundary compatibility. -/
theorem multivariateConstrainedExpr_idempotent
    {C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V}
    {C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F}
    {κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V}
    {s : (k : Fin n) → ι k → A k → F}
    (hcompat : ∀ k i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hdet : ∀ k, (FunctionalConnections.supportMatrix (C_F k) (s k)).det ≠ 0)
    (hcomm : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : (∀ r, A r) → V) (x : ∀ r, A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : ∀ r, A r),
        C l j (fun a_l ↦ κ k i (FunctionalConnections.removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (FunctionalConnections.removeCoord l (Function.update x k a_k))))
    (g : (∀ j, A j) → V) (x : ∀ j, A j) :
    multivariateConstrainedExpr C C_F κ s x
        (fun y ↦ multivariateConstrainedExpr C C_F κ s y g) =
      multivariateConstrainedExpr C C_F κ s x g := by
  rw [multivariateConstrainedExpr_def, multivariateConstrainedExpr_eq_recursive]
  exact congrFun (FunctionalConnections.recursive_idempotent hcompat hdet hcomm hbdry g) x

/-- **Affine-subspace parametrization for multivariate TFC**: the range of
`fun g x ↦ multivariateConstrainedExpr C C_F κ s x g` over all free functions `g` equals the
simultaneous constrained subspace `{u | ∀ k i, sliceConstraintOp k (C k i) u = κ k i}`. -/
theorem multivariateConstrainedExpr_parametrizes
    {C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V}
    {C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F}
    {κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V}
    {s : (k : Fin n) → ι k → A k → F}
    (hcompat : ∀ k i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hdet : ∀ k, (FunctionalConnections.supportMatrix (C_F k) (s k)).det ≠ 0)
    (hcomm : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : (∀ r, A r) → V) (x : ∀ r, A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : ∀ r, A r),
        C l j (fun a_l ↦ κ k i (FunctionalConnections.removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (FunctionalConnections.removeCoord l (Function.update x k a_k)))) :
    {u : (∀ j, A j) → V | ∀ k i, sliceConstraintOp k (C k i) u = κ k i} =
      Set.range (fun g x ↦ multivariateConstrainedExpr C C_F κ s x g) := by
  have hfun : (fun g x ↦ multivariateConstrainedExpr C C_F κ s x g) =
      FunctionalConnections.recursive C C_F κ s := by
    ext g x
    exact multivariateConstrainedExpr_def C C_F κ s x g
  rw [hfun]
  simp only [sliceConstraintOp_def]
  exact (FunctionalConnections.range_recursive_eq hcompat hdet hcomm hbdry).symm

end MultivariateConstrainedExpr

section PointConstraint

variable {n : ℕ} {A : Fin n → Type*} {ι : Fin n → Type*}
variable [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Simultaneous `n`-dimensional point-constraint satisfaction**: for finitely supported
point-evaluation weights `w : (k : Fin n) → ι k → A k →₀ F` on arbitrary types `A k`, scalar-action
compatibility and pairwise Fubini commutation hold automatically, so invertible support matrices and
boundary compatibility suffice for `multivariateConstrainedExpr` to satisfy all constraints across
all `n` coordinates. -/
theorem multivariateConstrainedExpr_pointConstraint_satisfies_all
    {w : (k : Fin n) → ι k → A k →₀ F}
    {κ : (k : Fin n) → ι k → FunctionalConnections.CoordComplement A k → V}
    {s : (k : Fin n) → ι k → A k → F}
    (hdet : ∀ k,
      (FunctionalConnections.supportMatrix
        (fun i ↦ FunctionalConnections.pointConstraint (w k i)) (s k)).det ≠ 0)
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : ∀ r, A r),
        FunctionalConnections.pointConstraint (w l j)
          (fun a_l ↦ κ k i (FunctionalConnections.removeCoord k (Function.update x l a_l))) =
          FunctionalConnections.pointConstraint (w k i)
            (fun a_k ↦ κ l j (FunctionalConnections.removeCoord l (Function.update x k a_k))))
    (g : (∀ j, A j) → V) :
    ∀ k i, sliceConstraintOp k (FunctionalConnections.pointConstraint (w k i))
      (fun x ↦ multivariateConstrainedExpr
        (fun k i ↦ FunctionalConnections.pointConstraint (w k i))
        (fun k i ↦ FunctionalConnections.pointConstraint (w k i)) κ s x g) = κ k i := by
  refine multivariateConstrainedExpr_satisfies_all
    (fun k i f v ↦ FunctionalConnections.pointConstraint_smul_const (w k i) f v) hdet ?_ hbdry g
  intro k l hkl i j h x
  have hswap := FunctionalConnections.pointConstraint_prod_comm (w l j) (w k i)
    (fun p : A l × A k ↦ h (Function.update (Function.update x l p.1) k p.2))
  simpa only [Function.update_comm hkl.symm] using hswap

end PointConstraint

end Papers.arxiv_2302_10223

end
