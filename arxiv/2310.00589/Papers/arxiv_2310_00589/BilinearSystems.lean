module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sanand Amita Dilip, Chirayu D. Athalye,
   "Structural Controllability of Bilinear Systems on $\mathbb{SE(n)}$", arXiv:2310.00589,
   https://arxiv.org/abs/2310.00589, DOI: https://doi.org/10.1007/s00498-026-00442-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.SpecialEuclidean.LieGroup
public import PaperLib.Optimization.Control.BilinearLieGroup.Basic
public import Papers.arxiv_2310_00589.PatternSE
public import TauCeti.Geometry.Lie.Subgroup.Differential

import PaperLib.Geometry.Lie.SpecialEuclidean.Topology
import PaperLib.Optimization.Control.BilinearLieGroup.Sufficiency
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Subgroup.Units

/-!
# Matrix Bilinear Control Systems, LARC Bridges, and Structural Controllability

This module formalizes continuous piecewise-$C^1$ matrix ODE trajectories, attainable sets,
controllability, accessibility, and structural controllability and accessibility for bilinear
control systems on closed matrix Lie subgroups $G \le \mathrm{GL}_N(\mathbb{R})$ and on
$\mathrm{SE}(n)$. It proves the exact set equality between piecewise-$C^1$ matrix ODE attainable
sets and Lie-group exponential-word attainable sets, establishes the Jurdjevic--Sussmann Lie
Algebraic Rank Conditions together with the disconnected $\mathrm{GL}_1(\mathbb{R})$
counterexample, and derives the Lie-span characterizations on $\mathfrak{se}(n)$ pattern
subspaces.

## Main declarations

* `Papers.arxiv_2310_00589.IsMatrixBilinearODETrajectory`,
  `Papers.arxiv_2310_00589.matrixODEAttainableSetAt`,
  `Papers.arxiv_2310_00589.matrixODEAttainableSet`,
  `Papers.arxiv_2310_00589.IsMatrixODEControllable`,
  `Papers.arxiv_2310_00589.IsMatrixODEAccessible`.
* `Papers.arxiv_2310_00589.matrixLieSubalgebra`,
  `Papers.arxiv_2310_00589.matrixODEAttainableSetAt_eq_bilinearAttainableSetAt`,
  `Papers.arxiv_2310_00589.matrixODEAttainableSet_eq_bilinearAttainableSet`,
  `Papers.arxiv_2310_00589.thm_larc_driftless`,
  `Papers.arxiv_2310_00589.prop_accessibility_iff`,
  `Papers.arxiv_2310_00589.accessible_gl_one_not_connected`.
* `Papers.arxiv_2310_00589.IsMatrixMStructurallyControllable`,
  `Papers.arxiv_2310_00589.IsMatrixStructurallyControllable`,
  `Papers.arxiv_2310_00589.IsMatrixMStructurallyAccessible`,
  `Papers.arxiv_2310_00589.IsMatrixStructurallyAccessible`.
* `Papers.arxiv_2310_00589.IsSEDriftlessControllable`,
  `Papers.arxiv_2310_00589.IsSEDriftAccessible`,
  `Papers.arxiv_2310_00589.IsSEMStructurallyControllable`,
  `Papers.arxiv_2310_00589.IsSEStructurallyControllable`,
  `Papers.arxiv_2310_00589.IsSEMStructurallyAccessible`,
  `Papers.arxiv_2310_00589.IsSEStructurallyAccessible`,
  `Papers.arxiv_2310_00589.isSEStructurallyControllable_iff_lieSpan_eq_top`,
  `Papers.arxiv_2310_00589.isSEStructurallyAccessible_iff_lieSpan_eq_top`.

## Source correspondence

Formalized from `struct_ctrl_bilinear1.tex` (`arXiv:2310.00589`):
* Section 2.1:
  `IsMatrixBilinearODETrajectory`, `matrixODEAttainableSetAt`, `matrixODEAttainableSet`,
  `IsMatrixODEControllable`, `IsMatrixODEAccessible`, `thm_larc_driftless`,
  `thm_larc_driftless_lieGroup`, `prop_accessibility_iff`, `prop_accessibility_iff_of_connected`,
  `accessible_gl_one_not_connected`.
* Section 2.2--2.3:
  `IsMatrixMStructurallyControllable`, `IsMatrixStructurallyControllable`,
  `IsMatrixMStructurallyAccessible`, `IsMatrixStructurallyAccessible`,
  `IsSEDriftlessControllable`, `isSEDriftlessControllable_iff_ode`, `IsSEDriftAccessible`,
  `isSEDriftAccessible_iff_ode`, `IsSEMStructurallyControllable`, `IsSEStructurallyControllable`,
  `IsSEMStructurallyAccessible`, `IsSEStructurallyAccessible`,
  `isSEDriftlessControllable_iff_lieSpan_eq_top`, `isSEDriftAccessible_iff_lieSpan_eq_top`,
  `isSEStructurallyControllable_iff_lieSpan_eq_top`,
  `isSEStructurallyAccessible_iff_lieSpan_eq_top`.

## Formalization Notes

1. In `\label{prop:accessibility}`, connectedness of $\mathbb{LG}$ is asserted as necessary for
   accessibility. On the disconnected Lie group $\mathrm{GL}_1(\mathbb{R})$ with $m = 1$,
   $B_0 = 0$, and $B_1 = 1$, the system is accessible from all initial states
   (`accessible_gl_one_not_connected`). The unconditional characterization requires only the
   Lie-algebra rank condition (`prop_accessibility_iff`), matching the conjunction under
   `[ConnectedSpace G]` (`prop_accessibility_iff_of_connected`).
-/

public section

namespace Papers.arxiv_2310_00589

open Matrix Manifold LieAlgebra.SpecialEuclidean
open PaperLib.Matrix PaperLib.LieAlgebra.SpecialEuclidean
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

/-! ### Continuous piecewise-$C^1$ matrix ODE trajectories and attainable sets -/

section MatrixODE

variable {N m : ℕ}

/-- Continuous piecewise-$C^1$ matrix trajectory `X` on `[0, T]` in `G ≤ GL (Fin N) ℝ` from `X₀`
solving $\dot{X}(t) = \bigl(B_0 + \sum_{i=1}^m u_i(t) B_i\bigr) X(t)$ under piecewise-constant
controls. -/
def IsMatrixBilinearODETrajectory (G : Subgroup (GL (Fin N) ℝ)) (B₀ : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin m → Matrix (Fin N) (Fin N) ℝ) (X₀ : G) (T : ℝ)
    (X : ℝ → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  0 ≤ T ∧ X 0 = ((X₀ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) ∧
    ContinuousOn X (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, ∃ g : G, ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = X t) ∧
    ∃ (k : ℕ) (τ : Fin (k + 1) → ℝ) (u : Fin k → Fin m → ℝ),
      τ 0 = 0 ∧ τ (Fin.last k) = T ∧ Monotone τ ∧
      ∀ r : Fin k, τ r.castSucc < τ r.succ → ∀ t ∈ Set.Icc (τ r.castSucc) (τ r.succ),
        HasDerivWithinAt X ((B₀ + ∑ i : Fin m, u r i • B i) * X t)
          (Set.Icc (τ r.castSucc) (τ r.succ)) t

theorem isMatrixBilinearODETrajectory_def (G : Subgroup (GL (Fin N) ℝ))
    (B₀ : Matrix (Fin N) (Fin N) ℝ) (B : Fin m → Matrix (Fin N) (Fin N) ℝ) (X₀ : G) (T : ℝ)
    (X : ℝ → Matrix (Fin N) (Fin N) ℝ) :
    IsMatrixBilinearODETrajectory G B₀ B X₀ T X ↔
      0 ≤ T ∧ X 0 = ((X₀ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) ∧
        ContinuousOn X (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, ∃ g : G, ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = X t) ∧
        ∃ (k : ℕ) (τ : Fin (k + 1) → ℝ) (u : Fin k → Fin m → ℝ),
          τ 0 = 0 ∧ τ (Fin.last k) = T ∧ Monotone τ ∧
          ∀ r : Fin k, τ r.castSucc < τ r.succ → ∀ t ∈ Set.Icc (τ r.castSucc) (τ r.succ),
            HasDerivWithinAt X ((B₀ + ∑ i : Fin m, u r i • B i) * X t)
              (Set.Icc (τ r.castSucc) (τ r.succ)) t := by rfl

/-- Finite-time attainable set $\mathcal{A}(X_0, T) \subseteq G$ of piecewise-$C^1$ matrix ODE
trajectories. -/
def matrixODEAttainableSetAt (G : Subgroup (GL (Fin N) ℝ)) (B₀ : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin m → Matrix (Fin N) (Fin N) ℝ) (X₀ : G) (T : ℝ) : Set G :=
  {Y : G | ∃ X, IsMatrixBilinearODETrajectory G B₀ B X₀ T X ∧
    X T = ((Y : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)}

theorem matrixODEAttainableSetAt_def (G : Subgroup (GL (Fin N) ℝ)) (B₀ : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin m → Matrix (Fin N) (Fin N) ℝ) (X₀ : G) (T : ℝ) :
    matrixODEAttainableSetAt G B₀ B X₀ T =
      {Y : G | ∃ X, IsMatrixBilinearODETrajectory G B₀ B X₀ T X ∧
        X T = ((Y : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)} := by rfl

@[simp, grind =]
theorem mem_matrixODEAttainableSetAt_iff {G : Subgroup (GL (Fin N) ℝ)}
    {B₀ : Matrix (Fin N) (Fin N) ℝ} {B : Fin m → Matrix (Fin N) (Fin N) ℝ} {X₀ Y : G} {T : ℝ} :
    Y ∈ matrixODEAttainableSetAt G B₀ B X₀ T ↔
      ∃ X, IsMatrixBilinearODETrajectory G B₀ B X₀ T X ∧
        X T = ((Y : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) := by rfl

/-- Total attainable set $\mathcal{A}(X_0) = \bigcup_{t \in [0, \infty)} \mathcal{A}(X_0, t)$. -/
def matrixODEAttainableSet (G : Subgroup (GL (Fin N) ℝ)) (B₀ : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin m → Matrix (Fin N) (Fin N) ℝ) (X₀ : G) : Set G :=
  ⋃ t ∈ Set.Ici (0 : ℝ), matrixODEAttainableSetAt G B₀ B X₀ t

theorem matrixODEAttainableSet_def (G : Subgroup (GL (Fin N) ℝ)) (B₀ : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin m → Matrix (Fin N) (Fin N) ℝ) (X₀ : G) :
    matrixODEAttainableSet G B₀ B X₀ =
      ⋃ t ∈ Set.Ici (0 : ℝ), matrixODEAttainableSetAt G B₀ B X₀ t := by rfl

@[simp, grind =]
theorem mem_matrixODEAttainableSet_iff {G : Subgroup (GL (Fin N) ℝ)}
    {B₀ : Matrix (Fin N) (Fin N) ℝ} {B : Fin m → Matrix (Fin N) (Fin N) ℝ} {X₀ Y : G} :
    Y ∈ matrixODEAttainableSet G B₀ B X₀ ↔
      ∃ t ≥ (0 : ℝ), Y ∈ matrixODEAttainableSetAt G B₀ B X₀ t := by simp [matrixODEAttainableSet]

/-- Matrix ODE controllability from `X₀ : G`. -/
def IsMatrixODEControllableFrom (G : Subgroup (GL (Fin N) ℝ)) (B₀ : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin m → Matrix (Fin N) (Fin N) ℝ) (X₀ : G) : Prop :=
  matrixODEAttainableSet G B₀ B X₀ = Set.univ

@[simp, grind =]
theorem isMatrixODEControllableFrom_iff {G : Subgroup (GL (Fin N) ℝ)}
    {B₀ : Matrix (Fin N) (Fin N) ℝ} {B : Fin m → Matrix (Fin N) (Fin N) ℝ} {X₀ : G} :
    IsMatrixODEControllableFrom G B₀ B X₀ ↔ matrixODEAttainableSet G B₀ B X₀ = Set.univ := by rfl

/-- Matrix ODE controllability from every initial state `X₀ : G`. -/
def IsMatrixODEControllable (G : Subgroup (GL (Fin N) ℝ)) (B₀ : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin m → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ X₀ : G, IsMatrixODEControllableFrom G B₀ B X₀

@[simp, grind =]
theorem isMatrixODEControllable_iff {G : Subgroup (GL (Fin N) ℝ)} {B₀ : Matrix (Fin N) (Fin N) ℝ}
    {B : Fin m → Matrix (Fin N) (Fin N) ℝ} :
    IsMatrixODEControllable G B₀ B ↔ ∀ X₀ : G, IsMatrixODEControllableFrom G B₀ B X₀ := by rfl

/-- Matrix ODE accessibility from `X₀ : G`: `matrixODEAttainableSet` has nonempty interior. -/
def IsMatrixODEAccessibleFrom (G : Subgroup (GL (Fin N) ℝ)) (B₀ : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin m → Matrix (Fin N) (Fin N) ℝ) (X₀ : G) : Prop :=
  (interior (matrixODEAttainableSet G B₀ B X₀)).Nonempty

@[simp, grind =]
theorem isMatrixODEAccessibleFrom_iff {G : Subgroup (GL (Fin N) ℝ)}
    {B₀ : Matrix (Fin N) (Fin N) ℝ} {B : Fin m → Matrix (Fin N) (Fin N) ℝ} {X₀ : G} :
    IsMatrixODEAccessibleFrom G B₀ B X₀ ↔
      (interior (matrixODEAttainableSet G B₀ B X₀)).Nonempty := by rfl

/-- Matrix ODE accessibility from every initial state `X₀ : G`. -/
def IsMatrixODEAccessible (G : Subgroup (GL (Fin N) ℝ)) (B₀ : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin m → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ X₀ : G, IsMatrixODEAccessibleFrom G B₀ B X₀

@[simp, grind =]
theorem isMatrixODEAccessible_iff {G : Subgroup (GL (Fin N) ℝ)} {B₀ : Matrix (Fin N) (Fin N) ℝ}
    {B : Fin m → Matrix (Fin N) (Fin N) ℝ} :
    IsMatrixODEAccessible G B₀ B ↔ ∀ X₀ : G, IsMatrixODEAccessibleFrom G B₀ B X₀ := by rfl

private abbrev subgroupStdTop (G : Subgroup (GL (Fin N) ℝ)) : TopologicalSpace G := inferInstance

end MatrixODE

/-! ### Exact ODE--word equivalence, LARC bridges, and structural definitions -/

section Main

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private lemma coe_subgroup_gl_injective {N : ℕ} {G : Subgroup (GL (Fin N) ℝ)} :
    Function.Injective (fun g : G ↦ ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)) :=
  fun _ _ h ↦ Subtype.ext (Units.ext h)

private lemma continuousOn_Icc_union {α : Type*} [TopologicalSpace α] {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ → α}
    (h1 : ContinuousOn f (Set.Icc a b)) (h2 : ContinuousOn f (Set.Icc b c)) :
    ContinuousOn f (Set.Icc a c) := by
  have hunion := (Set.Icc_union_Icc_eq_Icc hab hbc).symm
  rw [continuousOn_iff_isClosed] at h1 h2 ⊢
  intro C hC
  obtain ⟨U₁, hU₁, hpre₁⟩ := h1 C hC
  obtain ⟨U₂, hU₂, hpre₂⟩ := h2 C hC
  have hsub : (U₁ ∩ Set.Icc a b) ∪ (U₂ ∩ Set.Icc b c) ⊆ Set.Icc a c :=
    hunion ▸ Set.union_subset_union Set.inter_subset_right Set.inter_subset_right
  refine ⟨(U₁ ∩ Set.Icc a b) ∪ (U₂ ∩ Set.Icc b c),
    (hU₁.inter isClosed_Icc).union (hU₂.inter isClosed_Icc), ?_⟩
  rw [Set.inter_eq_self_of_subset_left hsub, ← hpre₁, ← hpre₂, ← Set.inter_union_distrib_left,
    ← hunion]

private lemma monotone_snoc_of_le_last {k : ℕ} {τ : Fin (k + 1) → ℝ} {c : ℝ}
    (hmono : Monotone τ) (hc : τ (Fin.last k) ≤ c) :
    Monotone (@Fin.snoc (k + 1) (fun _ ↦ ℝ) τ c) := fun i j hij ↦ by
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact le_rfl
    | cast j' => exact absurd hij (not_le_of_gt (Fin.castSucc_lt_last j'))
  | cast i' =>
    cases j using Fin.lastCases with
    | last => rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (hmono (Fin.le_last i')).trans hc
    | cast j' =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hmono (Fin.castSucc_le_castSucc_iff.mp hij)

private lemma exp_linftyOp_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ
     NormedSpace.exp A) = NormedSpace.exp A := by
  have ht : Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ =
      (inferInstance : TopologicalSpace (Matrix (Fin N) (Fin N) ℝ)) :=
    Matrix.linftyOpTopologicalSpace_eq (Fin N) (Fin N) ℝ
  have h : ∀ (t₁ t₂ : TopologicalSpace (Matrix (Fin N) (Fin N) ℝ)), t₁ = t₂ →
      ∀ (r₁ : @IsTopologicalRing (Matrix (Fin N) (Fin N) ℝ) t₁ _)
        (r₂ : @IsTopologicalRing (Matrix (Fin N) (Fin N) ℝ) t₂ _),
        @NormedSpace.exp (Matrix (Fin N) (Fin N) ℝ) _ t₁ r₁ A =
          @NormedSpace.exp (Matrix (Fin N) (Fin N) ℝ) _ t₂ r₂ A := by
    rintro _ _ rfl _ _; rfl
  exact h _ _ ht _ _

private lemma continuous_matrix_of_linftyOp {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (h : let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ; Continuous f) :
    Continuous f := by
  have ht : Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ =
      (inferInstance : TopologicalSpace (Matrix (Fin N) (Fin N) ℝ)) :=
    Matrix.linftyOpTopologicalSpace_eq (Fin N) (Fin N) ℝ
  have hc : ∀ (t₁ t₂ : TopologicalSpace (Matrix (Fin N) (Fin N) ℝ)), t₁ = t₂ →
      @Continuous ℝ (Matrix (Fin N) (Fin N) ℝ) _ t₁ f →
      @Continuous ℝ (Matrix (Fin N) (Fin N) ℝ) _ t₂ f := by
    rintro _ _ rfl hf; exact hf
  exact hc _ _ ht h

private lemma hasDerivAt_matrix_of_linftyOp {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {f' : Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    (h : let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ
         HasDerivAt f f' t) :
    HasDerivAt f f' t := by
  have ht : Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ =
      (inferInstance : TopologicalSpace (Matrix (Fin N) (Fin N) ℝ)) :=
    Matrix.linftyOpTopologicalSpace_eq (Fin N) (Fin N) ℝ
  have hc : ∀ (t₁ t₂ : TopologicalSpace (Matrix (Fin N) (Fin N) ℝ)), t₁ = t₂ →
      ∀ (s₁ : @ContinuousSMul ℝ (Matrix (Fin N) (Fin N) ℝ) _ _ t₁)
        (s₂ : @ContinuousSMul ℝ (Matrix (Fin N) (Fin N) ℝ) _ _ t₂),
        @HasDerivAt ℝ _ (Matrix (Fin N) (Fin N) ℝ) _ _ t₁ s₁ f f' t →
        @HasDerivAt ℝ _ (Matrix (Fin N) (Fin N) ℝ) _ _ t₂ s₂ f f' t := by
    rintro _ _ rfl _ _ hf; exact hf
  exact hc _ _ ht _ _ h

private lemma hasDerivWithinAt_matrix_linftyOp_of_std {N : ℕ}
    {f : ℝ → Matrix (Fin N) (Fin N) ℝ} {f' : Matrix (Fin N) (Fin N) ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f f' s t) :
    let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ
    HasDerivWithinAt f f' s t := by
  have ht : (inferInstance : TopologicalSpace (Matrix (Fin N) (Fin N) ℝ)) =
      Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ :=
    (Matrix.linftyOpTopologicalSpace_eq (Fin N) (Fin N) ℝ).symm
  have hc : ∀ (t₁ t₂ : TopologicalSpace (Matrix (Fin N) (Fin N) ℝ)), t₁ = t₂ →
      ∀ (s₁ : @ContinuousSMul ℝ (Matrix (Fin N) (Fin N) ℝ) _ _ t₁)
        (s₂ : @ContinuousSMul ℝ (Matrix (Fin N) (Fin N) ℝ) _ _ t₂),
        @HasDerivWithinAt ℝ _ (Matrix (Fin N) (Fin N) ℝ) _ _ t₁ s₁ f f' s t →
        @HasDerivWithinAt ℝ _ (Matrix (Fin N) (Fin N) ℝ) _ _ t₂ s₂ f f' s t := by
    rintro _ _ rfl _ _ hf; exact hf
  exact hc _ _ ht _ _ h

private lemma exp_smul_mul_exp_neg_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) :
    NormedSpace.exp (s • A) * NormedSpace.exp ((-s) • A) = 1 := by
  rw [← exp_linftyOp_eq (s • A), ← exp_linftyOp_eq ((-s) • A)]
  let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ
  simpa only [add_neg_cancel, zero_smul, TauCeti.expUnit_zero, Units.val_one, Units.val_mul,
    TauCeti.expUnit_coe] using (congrArg Units.val (TauCeti.expUnit_add_smul A s (-s))).symm

private lemma ode_subinterval_exp_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (X : ℝ → Matrix (Fin N) (Fin N) ℝ) {a b : ℝ} (hab : a ≤ b)
    (hderiv : a < b → ∀ t ∈ Set.Icc a b, HasDerivWithinAt X (A * X t) (Set.Icc a b) t) :
    X b = NormedSpace.exp ((b - a) • A) * X a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [← exp_linftyOp_eq ((b - a) • A)]
    let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ
    let s := Set.Icc a b
    let E : ℝ → Matrix (Fin N) (Fin N) ℝ := fun t ↦ NormedSpace.exp ((a - t) • A)
    let Z : ℝ → Matrix (Fin N) (Fin N) ℝ := fun t ↦ E t * X t
    have hZ : ∀ t ∈ s, HasDerivWithinAt Z 0 s t := fun t ht ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ a - r) (0 - 1 : ℝ) t :=
        (hasDerivAt_const t a).sub (hasDerivAt_id t)
      rw [zero_sub] at hlin
      have hexp' : HasDerivWithinAt E (-(E t * A)) s t := by
        simpa only [E, Function.comp_def, neg_one_smul] using
          ((hasDerivAt_exp_smul_const A (a - t)).scomp t hlin).hasDerivWithinAt (s := s)
      have hmul := hexp'.mul (hasDerivWithinAt_matrix_linftyOp_of_std (hderiv hlt t ht))
      rwa [show E * X = Z from rfl, neg_mul, Matrix.mul_assoc, neg_add_cancel] at hmul
    have hfderiv : ∀ t ∈ s, fderivWithin ℝ Z s t = 0 := fun t ht ↦ by
      have hf : HasFDerivWithinAt Z (0 : ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ) s t := by
        simpa using (hZ t ht).hasFDerivWithinAt
      exact hf.fderivWithin (uniqueDiffOn_Icc hlt t ht)
    have hconst : Z b = Z a :=
      Convex.is_const_of_fderivWithin_eq_zero (convex_Icc a b)
        (fun t ht ↦ (hZ t ht).differentiableWithinAt) hfderiv
        (Set.right_mem_Icc.mpr hab) (Set.left_mem_Icc.mpr hab)
    have hZb : NormedSpace.exp ((b - a) • A) * Z b = X b := by
      dsimp only [Z, E]
      rw [← neg_sub b a, ← Matrix.mul_assoc]
      have hexp_inv :
          NormedSpace.exp ((b - a) • A) * NormedSpace.exp ((-(b - a)) • A) = 1 := by
        rw [exp_linftyOp_eq, exp_linftyOp_eq]
        exact exp_smul_mul_exp_neg_smul A (b - a)
      rw [hexp_inv, Matrix.one_mul]
    rw [← hZb, hconst]; simp [Z, E]

section FlowBridge

variable {N m : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {G : Subgroup (GL (Fin N) ℝ)} [TopologicalSpace G] [ChartedSpace E' G]
  [LieGroup 𝓘(ℝ, E') ∞ G]

private lemma map_bilinearGenerator_eq (φ : LeftInvariantDerivation 𝓘(ℝ, E') G →ₗ[ℝ]
    Matrix (Fin N) (Fin N) ℝ) (ξ₀ : LeftInvariantDerivation 𝓘(ℝ, E') G)
    (ξ : Fin m → LeftInvariantDerivation 𝓘(ℝ, E') G) (u : Fin m →₀ ℝ) :
    φ (Dynamics.bilinearGenerator ξ₀ ξ u) = φ ξ₀ + ∑ i : Fin m, u i • φ (ξ i) := by
  rw [Dynamics.bilinearGenerator_def, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℝ (ξ i)), map_add, map_sum]
  simp only [map_smul]

variable [FiniteDimensional ℝ E'] [T2Space G]

private theorem mem_matrixODEAttainableSetAt_of_bilinearAttainableAtTime
    (φ : LeftInvariantDerivation 𝓘(ℝ, E') G →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ)
    (hexp : ∀ (X : LeftInvariantDerivation 𝓘(ℝ, E') G) (t : ℝ),
      (((lieExp (t • X) : G) : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
        NormedSpace.exp (t • φ X))
    {ξ₀ : LeftInvariantDerivation 𝓘(ℝ, E') G} {ξ : Fin m → LeftInvariantDerivation 𝓘(ℝ, E') G}
    {X₀ Y : G} {T : ℝ} (h : Dynamics.BilinearAttainableAtTime ξ₀ ξ X₀ T Y) :
    Y ∈ matrixODEAttainableSetAt G (φ ξ₀) (fun i ↦ φ (ξ i)) X₀ T := by
  induction h with
  | zero =>
    exact ⟨fun _ ↦ ((X₀ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ),
      ⟨le_rfl, rfl, continuousOn_const, fun _ _ ↦ ⟨X₀, rfl⟩,
        0, fun _ ↦ 0, Fin.elim0, rfl, rfl, monotone_const, fun r ↦ r.elim0⟩, rfl⟩
  | @step s t y ht u₀ _ ih =>
    obtain ⟨X₁, ⟨hs, hX₁0, hX₁cont, hX₁mem, k, τ₁, u₁, hτ₁0, hτ₁last, hτ₁mono, hX₁deriv⟩,
      hX₁s⟩ := ih
    let v : Fin m → ℝ := fun i ↦ u₀ i
    let A : Matrix (Fin N) (Fin N) ℝ := φ ξ₀ + ∑ i : Fin m, v i • φ (ξ i)
    have hφgen : φ (Dynamics.bilinearGenerator ξ₀ ξ u₀) = A := map_bilinearGenerator_eq φ ξ₀ ξ u₀
    let X : ℝ → Matrix (Fin N) (Fin N) ℝ :=
      fun θ ↦ if θ ≤ s then X₁ θ else NormedSpace.exp ((θ - s) • A) * X₁ s
    have hX_left : ∀ θ ≤ s, X θ = X₁ θ :=
      fun θ hθ ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hθ hnot
    have hX_right : ∀ θ, s ≤ θ → X θ = NormedSpace.exp ((θ - s) • A) * X₁ s := fun θ hθ ↦ by
      rcases eq_or_lt_of_le hθ with rfl | hlt
      · simp [X]
      · exact ite_eq_right_iff.mpr fun hle ↦ absurd hlt (not_lt_of_ge hle)
    have hexp_cont : Continuous (fun θ : ℝ ↦ NormedSpace.exp ((θ - s) • A) * X₁ s) := by
      refine continuous_matrix_of_linftyOp ?_
      have hc :
          let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ
          Continuous (fun θ : ℝ ↦ NormedSpace.exp ((θ - s) • A) * X₁ s) :=
        (NormedSpace.exp_continuous.comp
          ((continuous_id.sub continuous_const).smul continuous_const)).mul continuous_const
      simpa only [exp_linftyOp_eq] using hc
    have hcont : ContinuousOn X (Set.Icc 0 (s + t)) :=
      continuousOn_Icc_union hs (le_add_of_nonneg_right ht)
        (hX₁cont.congr fun θ hθ ↦ hX_left θ hθ.2)
        (hexp_cont.continuousOn.congr fun θ hθ ↦ hX_right θ hθ.1)
    have hmem : ∀ θ ∈ Set.Icc 0 (s + t),
        ∃ g : G, ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = X θ := fun θ hθ ↦ by
      by_cases hle : θ ≤ s
      · obtain ⟨g, hg⟩ := hX₁mem θ ⟨hθ.1, hle⟩; exact ⟨g, hg.trans (hX_left θ hle).symm⟩
      · refine ⟨lieExp ((θ - s) • Dynamics.bilinearGenerator ξ₀ ξ u₀) * y, ?_⟩
        rw [hX_right θ (le_of_not_ge hle), Subgroup.coe_mul, Units.val_mul, hexp, hφgen, hX₁s]
    let τ : Fin ((k + 1) + 1) → ℝ := @Fin.snoc (k + 1) (fun _ ↦ ℝ) τ₁ (s + t)
    let u : Fin (k + 1) → Fin m → ℝ := @Fin.snoc k (fun _ ↦ Fin m → ℝ) u₁ v
    have hτ0 : τ 0 = 0 := by
      change @Fin.snoc (k + 1) (fun _ ↦ ℝ) τ₁ (s + t) (0 : Fin (k + 1)).castSucc = 0
      rw [Fin.snoc_castSucc, hτ₁0]
    have hderiv : ∀ r : Fin (k + 1), τ r.castSucc < τ r.succ →
        ∀ θ ∈ Set.Icc (τ r.castSucc) (τ r.succ),
          HasDerivWithinAt X ((φ ξ₀ + ∑ i : Fin m, u r i • φ (ξ i)) * X θ)
            (Set.Icc (τ r.castSucc) (τ r.succ)) θ := fun r hlt θ hθ ↦ by
      cases r using Fin.lastCases with
      | cast r' =>
        have hτL : τ r'.castSucc.castSucc = τ₁ r'.castSucc := Fin.snoc_castSucc _ _ _
        have hτR : τ r'.castSucc.succ = τ₁ r'.succ := by
          rw [← Fin.castSucc_succ r']; exact Fin.snoc_castSucc _ _ _
        rw [hτL, hτR] at hlt hθ ⊢
        rw [show u r'.castSucc = u₁ r' from Fin.snoc_castSucc _ _ _]
        have hθs : θ ≤ s := hθ.2.trans (hτ₁last ▸ hτ₁mono (Fin.le_last r'.succ))
        have hd := hX₁deriv r' hlt θ hθ
        rw [← hX_left θ hθs] at hd
        exact hd.congr (fun z hz ↦ hX_left z
          (hz.2.trans (hτ₁last ▸ hτ₁mono (Fin.le_last r'.succ)))) (hX_left θ hθs)
      | last =>
        have hτL : τ (Fin.last k).castSucc = s := by
          dsimp only [τ]; rw [Fin.snoc_castSucc, hτ₁last]
        have hτR : τ (Fin.last k).succ = s + t := by
          dsimp only [τ]; rw [Fin.succ_last, Fin.snoc_last]
        rw [hτL, hτR] at hθ ⊢
        rw [show u (Fin.last k) = v from Fin.snoc_last _ _]
        have hexp_d : HasDerivAt (fun z : ℝ ↦ NormedSpace.exp ((z - s) • A) * X₁ s)
            (A * (NormedSpace.exp ((θ - s) • A) * X₁ s)) θ := by
          refine hasDerivAt_matrix_of_linftyOp ?_
          let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ
          have hlin : HasDerivAt (fun z : ℝ ↦ z - s) (1 - 0 : ℝ) θ :=
            (hasDerivAt_id θ).sub (hasDerivAt_const θ s)
          rw [sub_zero] at hlin
          have hd0 : HasDerivAt (fun z : ℝ ↦ NormedSpace.exp ((z - s) • A) * X₁ s)
              (A * (NormedSpace.exp ((θ - s) • A) * X₁ s)) θ := by
            simpa only [Function.comp_def, one_smul, Matrix.mul_assoc] using
              ((hasDerivAt_exp_smul_const' A (θ - s)).scomp θ hlin).mul_const (X₁ s)
          simpa only [exp_linftyOp_eq] using hd0
        have hd := hexp_d.hasDerivWithinAt (s := Set.Icc s (s + t))
        rw [← hX_right θ hθ.1] at hd
        exact hd.congr (fun z hz ↦ hX_right z hz.1) (hX_right θ hθ.1)
    rw [add_comm t s]
    refine ⟨X, ⟨add_nonneg hs ht, by rw [hX_left 0 hs, hX₁0], hcont, hmem, k + 1, τ, u, hτ0,
      Fin.snoc_last _ _,
      monotone_snoc_of_le_last hτ₁mono (hτ₁last.symm ▸ le_add_of_nonneg_right ht), hderiv⟩, ?_⟩
    rw [hX_right (s + t) (le_add_of_nonneg_right ht), add_sub_cancel_left, Subgroup.coe_mul,
      Units.val_mul, hexp, hφgen, hX₁s]

private theorem bilinearAttainableAtTime_of_mem_matrixODEAttainableSetAt
    (φ : LeftInvariantDerivation 𝓘(ℝ, E') G →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ)
    (hexp : ∀ (X : LeftInvariantDerivation 𝓘(ℝ, E') G) (t : ℝ),
      (((lieExp (t • X) : G) : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
        NormedSpace.exp (t • φ X))
    {ξ₀ : LeftInvariantDerivation 𝓘(ℝ, E') G} {ξ : Fin m → LeftInvariantDerivation 𝓘(ℝ, E') G}
    {X₀ Y : G} {T : ℝ} (h : Y ∈ matrixODEAttainableSetAt G (φ ξ₀) (fun i ↦ φ (ξ i)) X₀ T) :
    Dynamics.BilinearAttainableAtTime ξ₀ ξ X₀ T Y := by
  obtain ⟨X, ⟨_, hX0, _, hmem, k, τ, u, hτ0, hτlast, hmono, hderiv⟩, hXT⟩ := h
  have hnode : ∀ (r : ℕ) (hr : r ≤ k) (g : G),
      ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = X (τ ⟨r, Nat.lt_succ_of_le hr⟩) →
      Dynamics.BilinearAttainableAtTime ξ₀ ξ X₀ (τ ⟨r, Nat.lt_succ_of_le hr⟩) g := by
    intro r; induction r with
    | zero =>
      intro hr g hg
      have hj0 : (⟨0, Nat.lt_succ_of_le hr⟩ : Fin (k + 1)) = 0 := rfl
      rw [hj0, hτ0] at hg ⊢
      exact coe_subgroup_gl_injective (hg.trans hX0) ▸ .zero
    | succ r ih =>
      intro hr g hg
      let idx : Fin k := ⟨r, hr⟩
      obtain ⟨g_prev, hg_prev⟩ := hmem (τ idx.castSucc)
        ⟨hτ0 ▸ hmono (Fin.zero_le idx.castSucc), hτlast ▸ hmono (Fin.le_last idx.castSucc)⟩
      let u_r : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm (u idx)
      let A_r : Matrix (Fin N) (Fin N) ℝ := φ ξ₀ + ∑ i : Fin m, u idx i • φ (ξ i)
      have hφgen : φ (Dynamics.bilinearGenerator ξ₀ ξ u_r) = A_r := by
        rw [map_bilinearGenerator_eq]; rfl
      have hstep := ode_subinterval_exp_eq A_r X (hmono (Fin.castSucc_le_succ idx)) (hderiv idx)
      have hg_eq : g = lieExp
          ((τ idx.succ - τ idx.castSucc) • Dynamics.bilinearGenerator ξ₀ ξ u_r) * g_prev := by
        apply coe_subgroup_gl_injective; dsimp only
        rw [Subgroup.coe_mul, Units.val_mul, hexp, hφgen, hg_prev, ← hstep]; exact hg
      rw [show τ ⟨r + 1, Nat.lt_succ_of_le hr⟩ =
        (τ idx.succ - τ idx.castSucc) + τ idx.castSucc from (sub_add_cancel _ _).symm, hg_eq]
      exact .step (sub_nonneg.mpr (hmono (Fin.castSucc_le_succ idx))) u_r
        (ih (Nat.le_of_succ_le hr) g_prev hg_prev)
  have hlast_eq : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
  have hatt := hnode k le_rfl Y (by rw [hlast_eq, hτlast, hXT])
  rwa [hlast_eq, hτlast] at hatt

private lemma matrixODEAttainableSetAt_eq_of_lieEquiv
    {𝔤 : LieSubalgebra ℝ (Matrix (Fin N) (Fin N) ℝ)}
    (ψ : LeftInvariantDerivation 𝓘(ℝ, E') G ≃ₗ⁅ℝ⁆ 𝔤)
    (hexp : ∀ (ξ : LeftInvariantDerivation 𝓘(ℝ, E') G) (t : ℝ),
      (((lieExp (t • ξ) : G) : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
        NormedSpace.exp (t • (ψ ξ).1))
    (B₀ : 𝔤) (B : Fin m → 𝔤) (X₀ : G) (T : ℝ) :
    matrixODEAttainableSetAt G B₀.1 (fun i ↦ (B i).1) X₀ T =
      Dynamics.bilinearAttainableSetAt (I := 𝓘(ℝ, E')) (G := G)
        (ψ.symm B₀) (fun i ↦ ψ.symm (B i)) X₀ T := by
  let φ : LeftInvariantDerivation 𝓘(ℝ, E') G →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    𝔤.toSubmodule.subtype.comp ψ.toLinearEquiv.toLinearMap
  have hφ : ∀ ξ, φ ξ = (ψ ξ).1 := fun _ ↦ rfl
  rw [show B₀.1 = φ (ψ.symm B₀) by simp [hφ],
    show (fun i ↦ (B i).1) = fun i ↦ φ (ψ.symm (B i)) by ext i; simp [hφ]]
  ext Y; rw [Dynamics.mem_bilinearAttainableSetAt_iff]
  exact ⟨bilinearAttainableAtTime_of_mem_matrixODEAttainableSetAt φ hexp,
    mem_matrixODEAttainableSetAt_of_bilinearAttainableAtTime φ hexp⟩

end FlowBridge

private lemma lieSpan_insert_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L] (S : Set L) :
    LieSubalgebra.lieSpan ℝ L (insert (0 : L) S) = LieSubalgebra.lieSpan ℝ L S := by
  refine le_antisymm (LieSubalgebra.lieSpan_le.mpr ?_)
    (LieSubalgebra.lieSpan_mono (Set.subset_insert _ _))
  rintro X (rfl | hX)
  · exact zero_mem _
  · exact LieSubalgebra.subset_lieSpan hX

private lemma insert_range_comp_symm {α β ι : Type*} [LieRing α] [LieAlgebra ℝ α]
    [LieRing β] [LieAlgebra ℝ β] (ψ : α ≃ₗ⁅ℝ⁆ β) (B₀ : β) (B : ι → β) :
    insert (ψ (ψ.symm B₀)) (Set.range (ψ ∘ fun i ↦ ψ.symm (B i))) = insert B₀ (Set.range B) := by
  congr 1
  · exact ψ.apply_symm_apply B₀
  · ext X; simp only [Set.mem_range, Function.comp_apply, LieEquiv.apply_symm_apply]

private lemma lieSpan_range_symm_eq_top_iff {α β ι : Type*} [LieRing α] [LieAlgebra ℝ α]
    [LieRing β] [LieAlgebra ℝ β] (ψ : α ≃ₗ⁅ℝ⁆ β) (B : ι → β) :
    LieSubalgebra.lieSpan ℝ α (Set.range (fun i ↦ ψ.symm (B i))) = ⊤ ↔
      LieSubalgebra.lieSpan ℝ β (Set.range B) = ⊤ := by
  have hmap : (LieSubalgebra.lieSpan ℝ α (Set.range (fun i ↦ ψ.symm (B i)))).map ψ.toLieHom =
      LieSubalgebra.lieSpan ℝ β (Set.range B) := by
    refine le_antisymm (LieSubalgebra.map_le_iff_le_comap.mpr (LieSubalgebra.lieSpan_le.mpr ?_))
      (LieSubalgebra.lieSpan_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      change ψ (ψ.symm (B i)) ∈ LieSubalgebra.lieSpan ℝ β (Set.range B)
      rw [ψ.apply_symm_apply]; exact LieSubalgebra.subset_lieSpan (Set.mem_range_self i)
    · rintro _ ⟨i, rfl⟩
      exact ⟨ψ.symm (B i), LieSubalgebra.subset_lieSpan (Set.mem_range_self i),
        ψ.apply_symm_apply (B i)⟩
  rw [← hmap]
  refine ⟨fun h ↦ eq_top_iff.mpr fun y _ ↦ ?_, fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  · rw [h]; exact ⟨ψ.symm y, trivial, ψ.apply_symm_apply y⟩
  · obtain ⟨x', hx', hxx'⟩ :
        ψ x ∈ (LieSubalgebra.lieSpan ℝ α (Set.range (fun i ↦ ψ.symm (B i)))).map ψ.toLieHom := by
      rw [h]; trivial
    exact ψ.injective hxx' ▸ hx'

private lemma nonempty_interior_iff_of_eq {α : Type*} {t₁ t₂ : TopologicalSpace α}
    (ht : t₁ = t₂) {S₁ S₂ : Set α} (hS : S₁ = S₂) :
    (@interior α t₁ S₁).Nonempty ↔ (@interior α t₂ S₂).Nonempty := by subst ht hS; rfl

private lemma connectedSpace_iff_of_eq {α : Type*} {t₁ t₂ : TopologicalSpace α}
    (ht : t₁ = t₂) : @ConnectedSpace α t₁ ↔ @ConnectedSpace α t₂ := by
  subst ht; rfl

private lemma isClosed_of_topologicalSpace_eq {α : Type*} {t₁ t₂ : TopologicalSpace α}
    (ht : t₁ = t₂) {S : Set α} (hS : @IsClosed α t₁ S) : @IsClosed α t₂ S := by
  subst ht; exact hS

private lemma gl_isClosed_linftyOp {N : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    (hG : IsClosed (G : Set (GL (Fin N) ℝ))) :
    let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ
    IsClosed (G : Set (GL (Fin N) ℝ)) := by
  have heq :
      (inferInstance : TopologicalSpace (GL (Fin N) ℝ)) =
        (let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ
         (inferInstance : TopologicalSpace (GL (Fin N) ℝ))) :=
    congrArg (fun t : TopologicalSpace (Matrix (Fin N) (Fin N) ℝ) ↦
        let _ := t; (inferInstance : TopologicalSpace (GL (Fin N) ℝ)))
      (Matrix.linftyOpTopologicalSpace_eq (Fin N) (Fin N) ℝ).symm
  exact isClosed_of_topologicalSpace_eq heq hG

section LinftyBridge

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- The matrix Lie subalgebra $\mathfrak{g} \le \mathfrak{gl}_N(\mathbb{R})$ of a subgroup
`G : Subgroup (GL (Fin N) ℝ)`. -/
noncomputable def matrixLieSubalgebra {N : ℕ} (G : Subgroup (GL (Fin N) ℝ)) :
    LieSubalgebra ℝ (Matrix (Fin N) (Fin N) ℝ) :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G).map
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin N) (Fin N) ℝ)).toLieHom

theorem matrixLieSubalgebra_def {N : ℕ} (G : Subgroup (GL (Fin N) ℝ)) :
    matrixLieSubalgebra G =
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G).map
        (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin N) (Fin N) ℝ)).toLieHom := by rfl

@[simp]
theorem matrixLieSubalgebra_top (N : ℕ) :
    matrixLieSubalgebra (⊤ : Subgroup (GL (Fin N) ℝ)) = ⊤ := by
  let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin N) (Fin N) ℝ)
  rw [matrixLieSubalgebra_def, TauCeti.Lie.lieSubalgebraOfSubgroup_top, eq_top_iff]
  exact fun A _ ↦ ⟨e.symm A, trivial, e.apply_symm_apply A⟩

/-- Canonical Lie algebra isomorphism from left-invariant derivations on an embedded matrix Lie
subgroup `G ≤ GL (Fin N) ℝ` to `matrixLieSubalgebra G`. -/
noncomputable def embeddedMatrixLieEquiv {N : ℕ} {G : Subgroup (GL (Fin N) ℝ)} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (d : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) G E') :
    let _ : ChartedSpace E' G := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ G := d.lieGroup
    LeftInvariantDerivation 𝓘(ℝ, E') G ≃ₗ⁅ℝ⁆ matrixLieSubalgebra G := by
  let _ : ChartedSpace E' G := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ G := d.lieGroup
  let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin N) (Fin N) ℝ)
  refine d.lieEquivLieSubalgebraOfSubgroup.trans
    { toFun := fun X ↦ ⟨e X.1, ⟨X.1, X.2, rfl⟩⟩
      invFun := fun A ↦ ⟨e.symm A.1, by
        rcases A.2 with ⟨X, hX, heq⟩; change e.symm A.1 ∈ _
        rw [show A.1 = e X from heq.symm, e.symm_apply_apply]; exact hX⟩
      left_inv := fun X ↦ Subtype.ext (e.symm_apply_apply X.1)
      right_inv := fun A ↦ Subtype.ext (e.apply_symm_apply A.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      map_lie' := fun {x y} ↦ Subtype.ext (e.map_lie x.1 y.1) }

@[simp]
theorem coe_embeddedMatrixLieEquiv_apply {N : ℕ} {G : Subgroup (GL (Fin N) ℝ)} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (d : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) G E') :
    let _ : ChartedSpace E' G := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ G := d.lieGroup
    ∀ ξ : LeftInvariantDerivation 𝓘(ℝ, E') G,
      (embeddedMatrixLieEquiv d ξ : Matrix (Fin N) (Fin N) ℝ) =
        TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin N) (Fin N) ℝ)
          (d.lieMapSubtypeVal ξ) := by
  let _ : ChartedSpace E' G := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ G := d.lieGroup
  dsimp only; intro ξ
  change (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin N) (Fin N) ℝ))
    ((d.lieEquivLieSubalgebraOfSubgroup ξ) :
      LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) (GL (Fin N) ℝ)) = _
  rw [TauCeti.Lie.EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup_apply]

/-- Exact finite-horizon attainable-set equality between piecewise-$C^1$ matrix ODE trajectories
and `Dynamics.bilinearAttainableSetAt` for any embedded matrix Lie subgroup. -/
theorem matrixODEAttainableSetAt_eq_bilinearAttainableSetAt {N m : ℕ}
    {G : Subgroup (GL (Fin N) ℝ)} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (d : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) G E')
    (B₀ : matrixLieSubalgebra G) (B : Fin m → matrixLieSubalgebra G) (X₀ : G) (T : ℝ) :
    let _ : ChartedSpace E' G := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ G := d.lieGroup
    matrixODEAttainableSetAt G B₀.1 (fun i ↦ (B i).1) X₀ T =
      Dynamics.bilinearAttainableSetAt (I := 𝓘(ℝ, E')) (G := G)
        ((embeddedMatrixLieEquiv d).symm B₀)
        (fun i ↦ (embeddedMatrixLieEquiv d).symm (B i)) X₀ T := by
  let _ : ChartedSpace E' G := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ G := d.lieGroup
  dsimp only
  refine matrixODEAttainableSetAt_eq_of_lieEquiv (embeddedMatrixLieEquiv d)
    (fun ξ t ↦ ?_) B₀ B X₀ T
  have hcoe := d.coe_lieExp_smul ξ t
  rw [TauCeti.Lie.EmbeddedLieSubgroupData.subtypeVal_apply] at hcoe
  refine hcoe.trans ?_
  simpa only [coe_embeddedMatrixLieEquiv_apply, TauCeti.Lie.unitsLieAlgebraLieEquiv_apply] using
    exp_linftyOp_eq (t • (embeddedMatrixLieEquiv d ξ : Matrix (Fin N) (Fin N) ℝ))

/-- Exact total attainable-set equality between piecewise-$C^1$ matrix ODE trajectories and
`Dynamics.bilinearAttainableSet` for any embedded matrix Lie subgroup. -/
theorem matrixODEAttainableSet_eq_bilinearAttainableSet {N m : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (d : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) G E')
    (B₀ : matrixLieSubalgebra G) (B : Fin m → matrixLieSubalgebra G) (X₀ : G) :
    let _ : ChartedSpace E' G := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ G := d.lieGroup
    matrixODEAttainableSet G B₀.1 (fun i ↦ (B i).1) X₀ =
      Dynamics.bilinearAttainableSet (I := 𝓘(ℝ, E')) (G := G)
        ((embeddedMatrixLieEquiv d).symm B₀)
        (fun i ↦ (embeddedMatrixLieEquiv d).symm (B i)) X₀ := by
  let _ : ChartedSpace E' G := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ G := d.lieGroup
  dsimp only; ext Y
  simp only [mem_matrixODEAttainableSet_iff, Dynamics.mem_bilinearAttainableSet_iff,
    ← Dynamics.mem_bilinearAttainableSetAt_iff,
    matrixODEAttainableSetAt_eq_bilinearAttainableSetAt d B₀ B X₀]

private lemma subgroup_topologicalSpace_linftyOp_eq {N : ℕ} (G : Subgroup (GL (Fin N) ℝ)) :
    (inferInstance : TopologicalSpace G) = subgroupStdTop G := by
  dsimp only [subgroupStdTop]; rw [Matrix.linftyOpTopologicalSpace_eq]

private theorem thm_larc_driftless_of_embedded {N m : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (d : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) G E')
    (B : Fin m → matrixLieSubalgebra G) :
    IsMatrixODEControllable G 0 (fun i ↦ (B i).1) ↔
      @ConnectedSpace G (subgroupStdTop G) ∧
        LieSubalgebra.lieSpan ℝ (matrixLieSubalgebra G) (Set.range B) = ⊤ := by
  let _ : ChartedSpace E' G := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ G := d.lieGroup
  let ψ := embeddedMatrixLieEquiv d
  have hctrl : IsMatrixODEControllable G 0 (fun i ↦ (B i).1) ↔
      Dynamics.IsBilinearControllable (I := 𝓘(ℝ, E')) (G := G) 0 (fun i ↦ ψ.symm (B i)) := by
    rw [isMatrixODEControllable_iff, Dynamics.isBilinearControllable_iff]
    refine forall_congr' fun X₀ ↦ ?_
    rw [isMatrixODEControllableFrom_iff, Dynamics.isBilinearControllableFrom_iff]
    have heq := matrixODEAttainableSet_eq_bilinearAttainableSet d 0 B X₀
    rw [ZeroMemClass.coe_zero, map_zero] at heq; rw [heq]
  rw [hctrl, Dynamics.isBilinearControllable_driftless_iff, lieSpan_range_symm_eq_top_iff ψ B,
    connectedSpace_iff_of_eq (subgroup_topologicalSpace_linftyOp_eq G)]

private theorem prop_accessibility_iff_of_embedded {N m : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (d : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) G E')
    (B₀ : matrixLieSubalgebra G) (B : Fin m → matrixLieSubalgebra G) :
    IsMatrixODEAccessible G B₀.1 (fun i ↦ (B i).1) ↔
      LieSubalgebra.lieSpan ℝ (matrixLieSubalgebra G) (insert B₀ (Set.range B)) = ⊤ := by
  let _ : ChartedSpace E' G := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ G := d.lieGroup
  let ψ := embeddedMatrixLieEquiv d
  have hacc : IsMatrixODEAccessible G B₀.1 (fun i ↦ (B i).1) ↔
      Dynamics.IsBilinearAccessible (I := 𝓘(ℝ, E')) (G := G)
        (ψ.symm B₀) (fun i ↦ ψ.symm (B i)) := by
    rw [isMatrixODEAccessible_iff, Dynamics.isBilinearAccessible_iff]
    refine forall_congr' fun X₀ ↦ ?_
    rw [isMatrixODEAccessibleFrom_iff, Dynamics.isBilinearAccessibleFrom_iff]
    exact nonempty_interior_iff_of_eq (subgroup_topologicalSpace_linftyOp_eq G).symm
      (matrixODEAttainableSet_eq_bilinearAttainableSet d B₀ B X₀)
  rw [hacc, Dynamics.isBilinearAccessible_iff_lieSubalgebra_eq_top,
    Dynamics.bilinearGeneratedLieSubalgebra_eq_top_iff_map ψ, insert_range_comp_symm ψ B₀ B]

end LinftyBridge

/-- For a closed matrix Lie subgroup `G ≤ GL (Fin N) ℝ`, `A ∈ matrixLieSubalgebra G` iff
`expUnit (t • A) ∈ G` for all `t : ℝ`. -/
theorem mem_matrixLieSubalgebra_iff_of_isClosed {N : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    (hG : IsClosed (G : Set (GL (Fin N) ℝ))) (A : Matrix (Fin N) (Fin N) ℝ) :
    A ∈ matrixLieSubalgebra G ↔ ∀ t : ℝ, TauCeti.expUnit (t • A) ∈ G := by
  let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ
  let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin N) (Fin N) ℝ)
  rw [← TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
      (gl_isClosed_linftyOp hG) A,
    matrixLieSubalgebra_def]
  refine ⟨?_, fun h ↦ ⟨e.symm A, h, e.apply_symm_apply A⟩⟩
  rintro ⟨X, hX, rfl⟩; change e.symm (e X) ∈ _; rwa [e.symm_apply_apply]

@[simp]
theorem matrixLieSubalgebra_specialEuclideanSubgroup (n : ℕ) :
    matrixLieSubalgebra (Matrix.specialEuclideanSubgroup n) = se n := by
  ext A
  rw [mem_matrixLieSubalgebra_iff_of_isClosed (Matrix.isClosed_specialEuclideanSubgroup n),
    forall_expUnit_smul_mem_specialEuclideanSubgroup_iff_mem_se]

/-- Exact finite-horizon attainable-set equality on `Matrix.specialEuclideanSubgroup n`. -/
theorem matrixODEAttainableSetAt_specialEuclidean_eq {n m : ℕ} (B₀ : se n) (B : Fin m → se n)
    (X₀ : Matrix.specialEuclideanSubgroup n) (T : ℝ) :
    matrixODEAttainableSetAt (Matrix.specialEuclideanSubgroup n) B₀.1 (fun i ↦ (B i).1) X₀ T =
      Dynamics.bilinearAttainableSetAt
        (I := 𝓘(ℝ, Matrix.specialEuclideanModel n)) (G := Matrix.specialEuclideanSubgroup n)
        ((Matrix.specialEuclideanLieEquiv n).symm B₀)
        (fun i ↦ (Matrix.specialEuclideanLieEquiv n).symm (B i)) X₀ T :=
  matrixODEAttainableSetAt_eq_of_lieEquiv (Matrix.specialEuclideanLieEquiv n)
    (Matrix.coe_specialEuclideanLieExp n) B₀ B X₀ T

/-- Exact total attainable-set equality on `Matrix.specialEuclideanSubgroup n`. -/
theorem matrixODEAttainableSet_specialEuclidean_eq {n m : ℕ} (B₀ : se n) (B : Fin m → se n)
    (X₀ : Matrix.specialEuclideanSubgroup n) :
    matrixODEAttainableSet (Matrix.specialEuclideanSubgroup n) B₀.1 (fun i ↦ (B i).1) X₀ =
      Dynamics.bilinearAttainableSet
        (I := 𝓘(ℝ, Matrix.specialEuclideanModel n)) (G := Matrix.specialEuclideanSubgroup n)
        ((Matrix.specialEuclideanLieEquiv n).symm B₀)
        (fun i ↦ (Matrix.specialEuclideanLieEquiv n).symm (B i)) X₀ := by
  ext Y
  simp only [mem_matrixODEAttainableSet_iff, Dynamics.mem_bilinearAttainableSet_iff,
    ← Dynamics.mem_bilinearAttainableSetAt_iff, matrixODEAttainableSetAt_specialEuclidean_eq]

/-- Lie Algebraic Rank Condition for driftless bilinear systems on an abstract smooth real Lie
group. -/
theorem thm_larc_driftless_lieGroup {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (B : Fin m → LeftInvariantDerivation I G) :
    Dynamics.IsBilinearControllable (I := I) (G := G) 0 B ↔
      ConnectedSpace G ∧
        LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I G) (Set.range B) = ⊤ :=
  Dynamics.isBilinearControllable_driftless_iff B

/-- Lie Algebraic Rank Condition for driftless matrix bilinear ODE systems on a closed matrix Lie
subgroup `G ≤ GL (Fin N) ℝ`. -/
theorem thm_larc_driftless {N m : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    (hG : IsClosed (G : Set (GL (Fin N) ℝ))) (B : Fin m → matrixLieSubalgebra G) :
    IsMatrixODEControllable G 0 (fun i ↦ (B i).1) ↔
      ConnectedSpace G ∧ LieSubalgebra.lieSpan ℝ (matrixLieSubalgebra G) (Set.range B) = ⊤ :=
  let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ
  thm_larc_driftless_of_embedded
    (TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed
      (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (G := GL (Fin N) ℝ)
      (gl_isClosed_linftyOp hG)) B

/-- Sharp unconditional Lie Algebraic Rank Condition for accessibility of matrix bilinear ODE
systems with drift on any closed matrix Lie subgroup `G ≤ GL (Fin N) ℝ`. -/
theorem prop_accessibility_iff {N m : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    (hG : IsClosed (G : Set (GL (Fin N) ℝ)))
    (B₀ : matrixLieSubalgebra G) (B : Fin m → matrixLieSubalgebra G) :
    IsMatrixODEAccessible G B₀.1 (fun i ↦ (B i).1) ↔
      LieSubalgebra.lieSpan ℝ (matrixLieSubalgebra G) (insert B₀ (Set.range B)) = ⊤ :=
  let _ := Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ
  prop_accessibility_iff_of_embedded
    (TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed
      (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (G := GL (Fin N) ℝ)
      (gl_isClosed_linftyOp hG)) B₀ B

/-- Connected-group form of the accessibility rank criterion on a closed connected matrix Lie
subgroup `G ≤ GL (Fin N) ℝ`. -/
theorem prop_accessibility_iff_of_connected {N m : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    [ConnectedSpace G] (hG : IsClosed (G : Set (GL (Fin N) ℝ)))
    (B₀ : matrixLieSubalgebra G) (B : Fin m → matrixLieSubalgebra G) :
    IsMatrixODEAccessible G B₀.1 (fun i ↦ (B i).1) ↔
      ConnectedSpace G ∧
        LieSubalgebra.lieSpan ℝ (matrixLieSubalgebra G) (insert B₀ (Set.range B)) = ⊤ := by
  rw [prop_accessibility_iff hG B₀ B]; exact ⟨fun h ↦ ⟨inferInstance, h⟩, fun h ↦ h.2⟩

/-- Counterexample on `GL (Fin 1) ℝ`: the single-input driftless system with `B₀ = 0` and
`B 0 = 1` is accessible in both the matrix-ODE and Lie-group senses and generates `gl(1, ℝ)`, yet
neither `GL (Fin 1) ℝ` nor `(⊤ : Subgroup (GL (Fin 1) ℝ))` is connected. -/
theorem accessible_gl_one_not_connected :
    IsMatrixODEAccessible (⊤ : Subgroup (GL (Fin 1) ℝ)) 0
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (let _ := Matrix.linftyOpTopologicalSpace (Fin 1) (Fin 1) ℝ
       Dynamics.IsBilinearAccessible
         (I := 𝓘(ℝ, Matrix (Fin 1) (Fin 1) ℝ)) (G := GL (Fin 1) ℝ)
         0 (fun _ : Fin 1 ↦
           (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 1) (Fin 1) ℝ)).symm 1)) ∧
      LieSubalgebra.lieSpan ℝ (Matrix (Fin 1) (Fin 1) ℝ)
        (insert (0 : Matrix (Fin 1) (Fin 1) ℝ)
          (Set.range (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)))) = ⊤ ∧
      ¬ ConnectedSpace (GL (Fin 1) ℝ) ∧ ¬ ConnectedSpace (⊤ : Subgroup (GL (Fin 1) ℝ)) := by
  obtain ⟨hacc_gl, hnot_conn_gl_linfty⟩ := Dynamics.isBilinearAccessible_gl_one_not_connected
  have hgl_top_eq :
      (let _ := Matrix.linftyOpTopologicalSpace (Fin 1) (Fin 1) ℝ
       (inferInstance : TopologicalSpace (GL (Fin 1) ℝ))) =
        (inferInstance : TopologicalSpace (GL (Fin 1) ℝ)) :=
    congrArg (fun t : TopologicalSpace (Matrix (Fin 1) (Fin 1) ℝ) ↦
        let _ := t; (inferInstance : TopologicalSpace (GL (Fin 1) ℝ)))
      (Matrix.linftyOpTopologicalSpace_eq (Fin 1) (Fin 1) ℝ)
  have hnot_conn_gl : ¬ ConnectedSpace (GL (Fin 1) ℝ) := fun hconn ↦
    hnot_conn_gl_linfty ((connectedSpace_iff_of_eq hgl_top_eq).mpr hconn)
  let Gtop : Subgroup (GL (Fin 1) ℝ) := ⊤
  let B_sub : Fin 1 → matrixLieSubalgebra Gtop :=
    fun _ ↦ ⟨1, by rw [matrixLieSubalgebra_top]; trivial⟩
  have h1_mat : ∀ A : Matrix (Fin 1) (Fin 1) ℝ, A = A 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    fun A ↦ by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  have hspan_mat : LieSubalgebra.lieSpan ℝ (Matrix (Fin 1) (Fin 1) ℝ)
      (insert (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (Set.range (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)))) = ⊤ :=
    eq_top_iff.mpr fun A _ ↦ h1_mat A ▸ Submodule.smul_mem _ (A 0 0)
      (LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
  have hspan_sub : LieSubalgebra.lieSpan ℝ (matrixLieSubalgebra Gtop)
      (insert (0 : matrixLieSubalgebra Gtop) (Set.range B_sub)) = ⊤ :=
    eq_top_iff.mpr fun A _ ↦
      (Subtype.ext (h1_mat A.1) : A = A.1 0 0 • B_sub 0) ▸ Submodule.smul_mem _ (A.1 0 0)
        (LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
  refine ⟨(prop_accessibility_iff isClosed_univ 0 B_sub).mpr hspan_sub, hacc_gl, hspan_mat,
    hnot_conn_gl, fun hconn ↦ hnot_conn_gl ?_⟩
  exact (Homeomorph.Set.univ (GL (Fin 1) ℝ)).connectedSpace_iff.mp hconn

/-- `m`-structural controllability of a matrix pattern `Λ` on `G ≤ GL (Fin N) ℝ`. -/
def IsMatrixMStructurallyControllable {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (Λ : Set (Fin N × Fin N)) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ B : Fin m → matrixLieSubalgebra G,
    (∀ i, B i ∈ structuredMatrixSubspace (matrixLieSubalgebra G) Λ) ∧
      IsMatrixODEControllable G 0 (fun i ↦ (B i).1)

theorem isMatrixMStructurallyControllable_def {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (Λ : Set (Fin N × Fin N)) (m : ℕ) :
    IsMatrixMStructurallyControllable G Λ m ↔
      1 ≤ m ∧ ∃ B : Fin m → matrixLieSubalgebra G,
        (∀ i, B i ∈ structuredMatrixSubspace (matrixLieSubalgebra G) Λ) ∧
          IsMatrixODEControllable G 0 (fun i ↦ (B i).1) := by rfl

/-- Structural controllability of a matrix pattern `Λ` on `G ≤ GL (Fin N) ℝ`. -/
def IsMatrixStructurallyControllable {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (Λ : Set (Fin N × Fin N)) : Prop :=
  ∃ m : ℕ, IsMatrixMStructurallyControllable G Λ m

theorem isMatrixStructurallyControllable_def {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (Λ : Set (Fin N × Fin N)) :
    IsMatrixStructurallyControllable G Λ ↔ ∃ m : ℕ, IsMatrixMStructurallyControllable G Λ m := by
  rfl

/-- `m`-structural accessibility of a matrix pattern `Λ` on `G ≤ GL (Fin N) ℝ`. -/
def IsMatrixMStructurallyAccessible {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (Λ : Set (Fin N × Fin N)) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ (B₀ : matrixLieSubalgebra G) (B : Fin m → matrixLieSubalgebra G),
    B₀ ∈ structuredMatrixSubspace (matrixLieSubalgebra G) Λ ∧
      (∀ i, B i ∈ structuredMatrixSubspace (matrixLieSubalgebra G) Λ) ∧
      IsMatrixODEAccessible G B₀.1 (fun i ↦ (B i).1)

theorem isMatrixMStructurallyAccessible_def {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (Λ : Set (Fin N × Fin N)) (m : ℕ) :
    IsMatrixMStructurallyAccessible G Λ m ↔
      1 ≤ m ∧ ∃ (B₀ : matrixLieSubalgebra G) (B : Fin m → matrixLieSubalgebra G),
        B₀ ∈ structuredMatrixSubspace (matrixLieSubalgebra G) Λ ∧
          (∀ i, B i ∈ structuredMatrixSubspace (matrixLieSubalgebra G) Λ) ∧
          IsMatrixODEAccessible G B₀.1 (fun i ↦ (B i).1) := by rfl

/-- Structural accessibility of a matrix pattern `Λ` on `G ≤ GL (Fin N) ℝ`. -/
def IsMatrixStructurallyAccessible {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (Λ : Set (Fin N × Fin N)) : Prop :=
  ∃ m : ℕ, IsMatrixMStructurallyAccessible G Λ m

theorem isMatrixStructurallyAccessible_def {N : ℕ} (G : Subgroup (GL (Fin N) ℝ))
    (Λ : Set (Fin N × Fin N)) :
    IsMatrixStructurallyAccessible G Λ ↔ ∃ m : ℕ, IsMatrixMStructurallyAccessible G Λ m := by rfl

/-- Controllability of the driftless bilinear system on `Matrix.specialEuclideanSubgroup n` with
input generators `B : Fin m → se n`. -/
def IsSEDriftlessControllable {n m : ℕ} (B : Fin m → se n) : Prop :=
  Dynamics.IsBilinearControllable
    (I := 𝓘(ℝ, Matrix.specialEuclideanModel n)) (G := Matrix.specialEuclideanSubgroup n)
    0 (fun i ↦ (Matrix.specialEuclideanLieEquiv n).symm (B i))

theorem isSEDriftlessControllable_def {n m : ℕ} (B : Fin m → se n) :
    IsSEDriftlessControllable B ↔
      Dynamics.IsBilinearControllable
        (I := 𝓘(ℝ, Matrix.specialEuclideanModel n)) (G := Matrix.specialEuclideanSubgroup n)
        0 (fun i ↦ (Matrix.specialEuclideanLieEquiv n).symm (B i)) := by rfl

/-- Equivalence between `IsSEDriftlessControllable` and piecewise-$C^1$ matrix ODE controllability
on `Matrix.specialEuclideanSubgroup n`. -/
theorem isSEDriftlessControllable_iff_ode {n m : ℕ} (B : Fin m → se n) :
    IsSEDriftlessControllable B ↔
      IsMatrixODEControllable (Matrix.specialEuclideanSubgroup n) 0 (fun i ↦ (B i).1) := by
  rw [isSEDriftlessControllable_def, Dynamics.isBilinearControllable_iff,
    isMatrixODEControllable_iff]
  refine forall_congr' fun X₀ ↦ ?_
  rw [Dynamics.isBilinearControllableFrom_iff, isMatrixODEControllableFrom_iff]
  have heq := matrixODEAttainableSet_specialEuclidean_eq (0 : se n) B X₀
  simpa only [ZeroMemClass.coe_zero, map_zero] using iff_of_eq (congrArg (· = Set.univ) heq.symm)

/-- Accessibility of the bilinear system with drift `B₀ : se n` and inputs `B : Fin m → se n` on
`Matrix.specialEuclideanSubgroup n`. -/
def IsSEDriftAccessible {n m : ℕ} (B₀ : se n) (B : Fin m → se n) : Prop :=
  Dynamics.IsBilinearAccessible
    (I := 𝓘(ℝ, Matrix.specialEuclideanModel n)) (G := Matrix.specialEuclideanSubgroup n)
    ((Matrix.specialEuclideanLieEquiv n).symm B₀)
    (fun i ↦ (Matrix.specialEuclideanLieEquiv n).symm (B i))

theorem isSEDriftAccessible_def {n m : ℕ} (B₀ : se n) (B : Fin m → se n) :
    IsSEDriftAccessible B₀ B ↔
      Dynamics.IsBilinearAccessible
        (I := 𝓘(ℝ, Matrix.specialEuclideanModel n)) (G := Matrix.specialEuclideanSubgroup n)
        ((Matrix.specialEuclideanLieEquiv n).symm B₀)
        (fun i ↦ (Matrix.specialEuclideanLieEquiv n).symm (B i)) := by rfl

/-- Equivalence between `IsSEDriftAccessible` and piecewise-$C^1$ matrix ODE accessibility on
`Matrix.specialEuclideanSubgroup n`. -/
theorem isSEDriftAccessible_iff_ode {n m : ℕ} (B₀ : se n) (B : Fin m → se n) :
    IsSEDriftAccessible B₀ B ↔
      IsMatrixODEAccessible (Matrix.specialEuclideanSubgroup n) B₀.1 (fun i ↦ (B i).1) := by
  rw [isSEDriftAccessible_def, Dynamics.isBilinearAccessible_iff, isMatrixODEAccessible_iff]
  refine forall_congr' fun X₀ ↦ ?_
  rw [Dynamics.isBilinearAccessibleFrom_iff, isMatrixODEAccessibleFrom_iff,
    matrixODEAttainableSet_specialEuclidean_eq]

/-- `m`-structural controllability of a pattern `Λ : SEPattern n` on `SE(n)`. -/
def IsSEMStructurallyControllable {n : ℕ} (Λ : SEPattern n) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ B : Fin m → se n, (∀ i, B i ∈ patternSubspace Λ) ∧ IsSEDriftlessControllable B

theorem isSEMStructurallyControllable_def {n : ℕ} (Λ : SEPattern n) (m : ℕ) :
    IsSEMStructurallyControllable Λ m ↔
      1 ≤ m ∧ ∃ B : Fin m → se n, (∀ i, B i ∈ patternSubspace Λ) ∧ IsSEDriftlessControllable B :=
  by rfl

/-- Structural controllability of a pattern `Λ : SEPattern n` on `SE(n)`. -/
def IsSEStructurallyControllable {n : ℕ} (Λ : SEPattern n) : Prop :=
  ∃ m : ℕ, IsSEMStructurallyControllable Λ m

theorem isSEStructurallyControllable_def {n : ℕ} (Λ : SEPattern n) :
    IsSEStructurallyControllable Λ ↔ ∃ m : ℕ, IsSEMStructurallyControllable Λ m := by rfl

/-- `m`-structural accessibility of a pattern `Λ : SEPattern n` on `SE(n)`. -/
def IsSEMStructurallyAccessible {n : ℕ} (Λ : SEPattern n) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ (B₀ : se n) (B : Fin m → se n),
    B₀ ∈ patternSubspace Λ ∧ (∀ i, B i ∈ patternSubspace Λ) ∧ IsSEDriftAccessible B₀ B

theorem isSEMStructurallyAccessible_def {n : ℕ} (Λ : SEPattern n) (m : ℕ) :
    IsSEMStructurallyAccessible Λ m ↔
      1 ≤ m ∧ ∃ (B₀ : se n) (B : Fin m → se n),
        B₀ ∈ patternSubspace Λ ∧ (∀ i, B i ∈ patternSubspace Λ) ∧ IsSEDriftAccessible B₀ B := by
  rfl

/-- Structural accessibility of a pattern `Λ : SEPattern n` on `SE(n)`. -/
def IsSEStructurallyAccessible {n : ℕ} (Λ : SEPattern n) : Prop :=
  ∃ m : ℕ, IsSEMStructurallyAccessible Λ m

theorem isSEStructurallyAccessible_def {n : ℕ} (Λ : SEPattern n) :
    IsSEStructurallyAccessible Λ ↔ ∃ m : ℕ, IsSEMStructurallyAccessible Λ m := by rfl

/-- For any `n, m : ℕ`, the driftless bilinear system on `SE(n)` with inputs `B : Fin m → se n` is
controllable if and only if `Set.range B` generates `se n`. -/
theorem isSEDriftlessControllable_iff_lieSpan_eq_top {n m : ℕ} (B : Fin m → se n) :
    IsSEDriftlessControllable B ↔ LieSubalgebra.lieSpan ℝ (se n) (Set.range B) = ⊤ := by
  rw [isSEDriftlessControllable_def, Dynamics.isBilinearControllable_driftless_iff,
    and_iff_right (Matrix.connectedSpace_specialEuclideanSubgroup n),
    lieSpan_range_symm_eq_top_iff (Matrix.specialEuclideanLieEquiv n) B]

/-- For any `n, m : ℕ`, the bilinear system on `SE(n)` with drift `B₀` and inputs `B` is
accessible if and only if `insert B₀ (Set.range B)` generates `se n`. -/
theorem isSEDriftAccessible_iff_lieSpan_eq_top {n m : ℕ} (B₀ : se n) (B : Fin m → se n) :
    IsSEDriftAccessible B₀ B ↔ LieSubalgebra.lieSpan ℝ (se n) (insert B₀ (Set.range B)) = ⊤ := by
  let ψ := Matrix.specialEuclideanLieEquiv n
  rw [isSEDriftAccessible_def, Dynamics.isBilinearAccessible_iff_lieSubalgebra_eq_top,
    Dynamics.bilinearGeneratedLieSubalgebra_eq_top_iff_map ψ, insert_range_comp_symm ψ B₀ B]

/-- A pattern `Λ : SEPattern n` is structurally controllable on `SE(n)` if and only if
`patternSubspace Λ` generates the full Lie algebra `se n`. -/
theorem isSEStructurallyControllable_iff_lieSpan_eq_top {n : ℕ} (Λ : SEPattern n) :
    IsSEStructurallyControllable Λ ↔
      LieSubalgebra.lieSpan ℝ (se n) (patternSubspace Λ : Set (se n)) = ⊤ := by
  constructor
  · rintro ⟨m, _, B, hB, hctrl⟩
    rw [isSEDriftlessControllable_iff_lieSpan_eq_top] at hctrl; rw [eq_top_iff, ← hctrl]
    exact LieSubalgebra.lieSpan_mono (by rintro _ ⟨i, rfl⟩; exact hB i)
  · intro hspan; classical
    let k := Fintype.card (PatternBasisIdx Λ)
    let e := Fintype.equivFin (PatternBasisIdx Λ)
    let B : Fin (k + 1) → se n := Fin.cons 0 (fun j ↦ (patternBasis Λ (e.symm j) : se n))
    refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), B, ?_, ?_⟩
    · intro i; cases i using Fin.cases with
      | zero => exact zero_mem _
      | succ j => exact (patternBasis Λ (e.symm j)).2
    · rw [isSEDriftlessControllable_iff_lieSpan_eq_top, eq_top_iff, ← hspan,
        LieSubalgebra.lieSpan_le]
      intro X hX
      let X' : patternSubspace Λ := ⟨X, hX⟩
      have hX_eq : X = ∑ idx : PatternBasisIdx Λ,
          (patternBasis Λ).repr X' idx • (patternBasis Λ idx : se n) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val ((patternBasis Λ).sum_repr X').symm
      rw [hX_eq]
      exact Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _
        (LieSubalgebra.subset_lieSpan ⟨(e idx).succ, by simp [B]⟩)

/-- A pattern `Λ : SEPattern n` is structurally accessible on `SE(n)` if and only if
`patternSubspace Λ` generates the full Lie algebra `se n`. -/
theorem isSEStructurallyAccessible_iff_lieSpan_eq_top {n : ℕ} (Λ : SEPattern n) :
    IsSEStructurallyAccessible Λ ↔
      LieSubalgebra.lieSpan ℝ (se n) (patternSubspace Λ : Set (se n)) = ⊤ := by
  constructor
  · rintro ⟨m, _, B₀, B, hB₀, hB, hacc⟩
    rw [isSEDriftAccessible_iff_lieSpan_eq_top] at hacc; rw [eq_top_iff, ← hacc]
    refine LieSubalgebra.lieSpan_mono ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hB₀
    · exact hB i
  · intro hspan
    obtain ⟨m, hm, B, hB, hctrl⟩ := (isSEStructurallyControllable_iff_lieSpan_eq_top Λ).mpr hspan
    rw [isSEDriftlessControllable_iff_lieSpan_eq_top] at hctrl
    refine ⟨m, hm, 0, B, zero_mem _, hB, ?_⟩
    rwa [isSEDriftAccessible_iff_lieSpan_eq_top, lieSpan_insert_zero]

/-- On `SE(n)`, structural accessibility and structural controllability of any pattern
`Λ : SEPattern n` are equivalent. -/
theorem isSEStructurallyAccessible_iff_isSEStructurallyControllable {n : ℕ} (Λ : SEPattern n) :
    IsSEStructurallyAccessible Λ ↔ IsSEStructurallyControllable Λ := by
  rw [isSEStructurallyAccessible_iff_lieSpan_eq_top,
    isSEStructurallyControllable_iff_lieSpan_eq_top]

@[simp]
theorem isSEStructurallyControllable_upperSEPattern {n : ℕ} (Λ : SEPattern n) :
    IsSEStructurallyControllable (upperSEPattern Λ) ↔ IsSEStructurallyControllable Λ := by
  rw [isSEStructurallyControllable_iff_lieSpan_eq_top,
    isSEStructurallyControllable_iff_lieSpan_eq_top, patternSubspace_upperSEPattern]

@[simp]
theorem isSEStructurallyAccessible_upperSEPattern {n : ℕ} (Λ : SEPattern n) :
    IsSEStructurallyAccessible (upperSEPattern Λ) ↔ IsSEStructurallyAccessible Λ := by
  rw [isSEStructurallyAccessible_iff_lieSpan_eq_top,
    isSEStructurallyAccessible_iff_lieSpan_eq_top, patternSubspace_upperSEPattern]

/-- Monotonicity of `IsSEStructurallyControllable` under pattern inclusion `Λ₁ ⊆ Λ₂`. -/
theorem IsSEStructurallyControllable.mono {n : ℕ} {Λ₁ Λ₂ : SEPattern n} (h : Λ₁ ⊆ Λ₂)
    (hc : IsSEStructurallyControllable Λ₁) :
    IsSEStructurallyControllable Λ₂ := by
  rw [isSEStructurallyControllable_iff_lieSpan_eq_top] at hc ⊢
  rw [eq_top_iff, ← hc]; exact LieSubalgebra.lieSpan_mono (patternSubspace_mono h)

/-- Monotonicity of `IsSEStructurallyAccessible` under pattern inclusion `Λ₁ ⊆ Λ₂`. -/
theorem IsSEStructurallyAccessible.mono {n : ℕ} {Λ₁ Λ₂ : SEPattern n} (h : Λ₁ ⊆ Λ₂)
    (ha : IsSEStructurallyAccessible Λ₁) :
    IsSEStructurallyAccessible Λ₂ := by
  rw [isSEStructurallyAccessible_iff_isSEStructurallyControllable] at ha ⊢
  exact ha.mono h

end Main

end Papers.arxiv_2310_00589
