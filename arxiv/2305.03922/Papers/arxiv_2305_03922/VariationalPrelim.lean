module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Liu, Xiaoqing Ou, Jiawei Chen, "A New
   Penalty Dual-Primal Augmented Lagrangian Method and Its Extensions", arXiv:2305.03922 (v1),
   https://arxiv.org/abs/2305.03922. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03922.QuadraticForms
public import PaperLib.Optimization.ADMM.Convergence
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Variational Preliminaries: Single-Block and Multi-Block Saddle-Point Operators

This module re-exports `Papers.«arxiv-2305.03922».QuadraticForms` and develops the single-block
and multi-block saddle-point formulations, skew-symmetric affine variational inequality operators,
feasibility and global optimality theorems, and ergodic-average projections in Lean with standard
axioms for `arXiv:2305.03922v1`:

- **Single-block primal-dual formulation**: `PrimalDual`, isometric flattener `primalDualEquiv`,
  `omegaSet`, `eqFeasibleSet`, `ineqFeasibleSet`, `lagrangian`, `IsSaddlePoint`,
  `saddleOperator`, `viSolutionSet`, skew-symmetry `inner_saddleOperator_sub_self`, equivalence
  `mem_viSolutionSet_iff_isSaddlePoint`, primal optimality `IsSaddlePoint.eqFeasible_and_isMinOn`
  and `IsSaddlePoint.ineqFeasible_and_isMinOn`, and `ADMM.ergodicAvg` projections.
- **Multi-block separable primal-dual formulation**: `MultiPrimal`, `MultiPrimalDual`, isometric
  flattener `multiPrimalDualEquiv`, `multiObj`, `multiResidual`, `multiOmegaSet`,
  `multiEqFeasibleSet`, `multiIneqFeasibleSet`, `multiLagrangian`, `IsMultiSaddlePoint`,
  `multiSaddleOperator`, `multiViSolutionSet`, blockwise VI equivalence
  `isMultiSaddlePoint_iff_blockwise_vi`, `mem_multiViSolutionSet_iff_isMultiSaddlePoint`, primal
  optimality `IsMultiSaddlePoint.eqFeasible_and_isMinOn` and
  `IsMultiSaddlePoint.ineqFeasible_and_isMinOn`, and `ADMM.ergodicAvg` coordinate projections.

## Main declarations

- `Papers.«arxiv-2305.03922».PrimalDual`, `Papers.«arxiv-2305.03922».primalDualEquiv`,
  `Papers.«arxiv-2305.03922».lagrangian`, `Papers.«arxiv-2305.03922».IsSaddlePoint`,
  `Papers.«arxiv-2305.03922».saddleOperator`, `Papers.«arxiv-2305.03922».viSolutionSet`,
  `Papers.«arxiv-2305.03922».mem_viSolutionSet_iff_isSaddlePoint`,
  `Papers.«arxiv-2305.03922».IsSaddlePoint.eqFeasible_and_isMinOn`,
  `Papers.«arxiv-2305.03922».IsSaddlePoint.ineqFeasible_and_isMinOn`.
- `Papers.«arxiv-2305.03922».MultiPrimal`, `Papers.«arxiv-2305.03922».MultiPrimalDual`,
  `Papers.«arxiv-2305.03922».multiPrimalDualEquiv`,
  `Papers.«arxiv-2305.03922».multiLagrangian`, `Papers.«arxiv-2305.03922».IsMultiSaddlePoint`,
  `Papers.«arxiv-2305.03922».multiSaddleOperator`, `Papers.«arxiv-2305.03922».multiViSolutionSet`,
  `Papers.«arxiv-2305.03922».mem_multiViSolutionSet_iff_isMultiSaddlePoint`,
  `Papers.«arxiv-2305.03922».IsMultiSaddlePoint.eqFeasible_and_isMinOn`,
  `Papers.«arxiv-2305.03922».IsMultiSaddlePoint.ineqFeasible_and_isMinOn`.

## Source correspondence

Anchored to `BALM-JANO.tex` (`arXiv:2305.03922v1`):
- `\label{1.1}`, `\label{2.1}`, `\label{2.2}`, `\label{2.3}`, `\label{2.4}`:
  single-block constrained convex problem, Lagrangian `lagrangian`, saddle-point predicate
  `IsSaddlePoint`, affine skew-symmetric operator `saddleOperator`, solution set `viSolutionSet`,
  skew-symmetry `inner_saddleOperator_sub_self`, equivalence `mem_viSolutionSet_iff_isSaddlePoint`,
  and primal optimality on `eqFeasibleSet` and `ineqFeasibleSet`.
- `\label{4.1}`, `\label{4.3}`, `\label{4.4}`, `\label{4.5}`: multi-block separable
  problem, `multiLagrangian`, `IsMultiSaddlePoint`, `multiSaddleOperator`, `multiViSolutionSet`,
  `inner_multiSaddleOperator_sub_self`, `mem_multiViSolutionSet_iff_isMultiSaddlePoint`, and primal
  optimality on `multiEqFeasibleSet` and `multiIneqFeasibleSet`.

## Formalization notes

None in the preliminary variational results formalized in this module.
-/

@[expose] public section

open Bornology Filter Finset Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2305_03922

private lemma continuous_sum_aux_saddle {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 5. Single-Block Saddle Points and Skew-Symmetric Affine Variational Inequalities -/

section SingleBlock

/-- Single-block primal-dual Hilbert space
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`. -/
abbrev PrimalDual (n m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))

/-- Constructor pairing primal `x` and dual `lam` into `PrimalDual n m`. -/
def mkPrimalDual {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    PrimalDual n m :=
  WithLp.toLp 2 (x, lam)

/-- Definitional unfolding of `mkPrimalDual`. -/
theorem mkPrimalDual_def {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    mkPrimalDual x lam = WithLp.toLp 2 (x, lam) :=
  rfl

@[simp, grind =]
theorem ofLp_mkPrimalDual {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    (mkPrimalDual x lam).ofLp = (x, lam) :=
  rfl

@[simp, grind =]
theorem fst_mkPrimalDual {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    (mkPrimalDual x lam).fst = x :=
  rfl

@[simp, grind =]
theorem snd_mkPrimalDual {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    (mkPrimalDual x lam).snd = lam :=
  rfl

@[simp, grind =]
theorem mkPrimalDual_fst_snd {n m : ℕ} (ω : PrimalDual n m) :
    mkPrimalDual ω.fst ω.snd = ω :=
  rfl

@[simp, grind =]
theorem mkPrimalDual_zero {n m : ℕ} : mkPrimalDual (0 : EuclideanSpace ℝ (Fin n))
    (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
  rfl

theorem mkPrimalDual_add {n m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin m)) :
    mkPrimalDual (x₁ + x₂) (lam₁ + lam₂) = mkPrimalDual x₁ lam₁ + mkPrimalDual x₂ lam₂ :=
  rfl

theorem mkPrimalDual_sub {n m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin m)) :
    mkPrimalDual (x₁ - x₂) (lam₁ - lam₂) = mkPrimalDual x₁ lam₁ - mkPrimalDual x₂ lam₂ :=
  rfl

theorem mkPrimalDual_smul {n m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    mkPrimalDual (c • x) (c • lam) = c • mkPrimalDual x lam :=
  rfl

/-- Linear isometric equivalence between `PrimalDual n m` and the flattened Euclidean space
`EuclideanSpace ℝ (Fin n ⊕ Fin m)`. -/
noncomputable def primalDualEquiv (n m : ℕ) :
    PrimalDual n m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m) where
  toFun ω := WithLp.toLp 2 (Sum.elim ω.fst.ofLp ω.snd.ofLp)
  map_add' ω₁ ω₂ := by
    ext k
    rcases k with i | j <;> rfl
  map_smul' c ω := by
    ext k
    rcases k with i | j <;> rfl
  invFun v := mkPrimalDual (WithLp.toLp 2 fun i ↦ v.ofLp (Sum.inl i))
    (WithLp.toLp 2 fun j ↦ v.ofLp (Sum.inr j))
  left_inv ω := by
    apply WithLp.ofLp_injective 2
    ext <;> rfl
  right_inv v := by
    ext k
    rcases k with i | j <;> rfl
  norm_map' ω := by
    have hsq : ‖WithLp.toLp 2 (Sum.elim ω.fst.ofLp ω.snd.ofLp)‖ ^ 2 = ‖ω‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp, grind =]
theorem ofLp_primalDualEquiv {n m : ℕ} (ω : PrimalDual n m) :
    (primalDualEquiv n m ω).ofLp = Sum.elim ω.fst.ofLp ω.snd.ofLp :=
  rfl

@[simp, grind =]
theorem primalDualEquiv_inl {n m : ℕ} (ω : PrimalDual n m) (i : Fin n) :
    (primalDualEquiv n m ω).ofLp (Sum.inl i) = ω.fst.ofLp i :=
  rfl

@[simp, grind =]
theorem primalDualEquiv_inr {n m : ℕ} (ω : PrimalDual n m) (j : Fin m) :
    (primalDualEquiv n m ω).ofLp (Sum.inr j) = ω.snd.ofLp j :=
  rfl

/-- Primal-dual constraint set `Ω = X × Λ` inside `PrimalDual n m`. -/
def omegaSet {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Λ : Set (EuclideanSpace ℝ (Fin m))) : Set (PrimalDual n m) :=
  {ω | ω.fst ∈ X ∧ ω.snd ∈ Λ}

/-- Definitional unfolding of `omegaSet`. -/
theorem omegaSet_def {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Λ : Set (EuclideanSpace ℝ (Fin m))) :
    omegaSet X Λ = {ω | ω.fst ∈ X ∧ ω.snd ∈ Λ} :=
  rfl

@[simp, grind =]
theorem mem_omegaSet_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))} {ω : PrimalDual n m} :
    ω ∈ omegaSet X Λ ↔ ω.fst ∈ X ∧ ω.snd ∈ Λ :=
  Iff.rfl

/-- Nonemptiness of `omegaSet X Λ` when `X` and `Λ` are nonempty. -/
theorem omegaSet_nonempty {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))} (hX : X.Nonempty) (hΛ : Λ.Nonempty) :
    (omegaSet X Λ).Nonempty := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨lam, hlam⟩ := hΛ
  exact ⟨mkPrimalDual x lam, hx, hlam⟩

/-- Closedness of `omegaSet X Λ` when `X` and `Λ` are closed. -/
theorem isClosed_omegaSet {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))} (hX : IsClosed X) (hΛ : IsClosed Λ) :
    IsClosed (omegaSet X Λ) :=
  (hX.preimage (WithLp.fstL 2 ℝ _ _).continuous).inter
    (hΛ.preimage (WithLp.sndL 2 ℝ _ _).continuous)

/-- Convexity of `omegaSet X Λ` when `X` and `Λ` are convex. -/
theorem convex_omegaSet {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))} (hX : Convex ℝ X) (hΛ : Convex ℝ Λ) :
    Convex ℝ (omegaSet X Λ) := by
  intro ω₁ h₁ ω₂ h₂ a b ha hb hab
  exact ⟨hX h₁.1 h₂.1 ha hb hab, hΛ h₁.2 h₂.2 ha hb hab⟩

/-- Linear equality feasible set `{x ∈ X | A x = b}`. -/
def eqFeasibleSet {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ X ∧ Matrix.toEuclideanLin A x = b}

/-- Definitional unfolding of `eqFeasibleSet`. -/
theorem eqFeasibleSet_def {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    eqFeasibleSet X A b = {x | x ∈ X ∧ Matrix.toEuclideanLin A x = b} :=
  rfl

@[simp, grind =]
theorem mem_eqFeasibleSet_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ eqFeasibleSet X A b ↔ x ∈ X ∧ Matrix.toEuclideanLin A x = b :=
  Iff.rfl

/-- Linear inequality feasible set `{x ∈ X | ∀ j, b j ≤ (A x) j}` (`A x ≥ b`). -/
def ineqFeasibleSet {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ X ∧ ∀ j : Fin m, b.ofLp j ≤ (Matrix.toEuclideanLin A x).ofLp j}

/-- Definitional unfolding of `ineqFeasibleSet`. -/
theorem ineqFeasibleSet_def {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ineqFeasibleSet X A b =
      {x | x ∈ X ∧ ∀ j : Fin m, b.ofLp j ≤ (Matrix.toEuclideanLin A x).ofLp j} :=
  rfl

@[simp, grind =]
theorem mem_ineqFeasibleSet_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ineqFeasibleSet X A b ↔
      x ∈ X ∧ ∀ j : Fin m, b.ofLp j ≤ (Matrix.toEuclideanLin A x).ofLp j :=
  Iff.rfl

/-- Classical Lagrangian `L(x, λ) = θ(x) - ⟪λ, A x - b⟫_ℝ` of the single-block problem. -/
noncomputable def lagrangian {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  θ x - ⟪lam, Matrix.toEuclideanLin A x - b⟫_ℝ

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    lagrangian θ A b x lam = θ x - ⟪lam, Matrix.toEuclideanLin A x - b⟫_ℝ :=
  rfl

/-- Saddle-point predicate on `X × Λ`: `(xStar, lamStar) ∈ X × Λ` satisfies
`L(xStar, lam) ≤ L(xStar, lamStar) ≤ L(x, lamStar)` for all `x ∈ X` and `lam ∈ Λ`. -/
def IsSaddlePoint {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  xStar ∈ X ∧ lamStar ∈ Λ ∧
    (∀ lam ∈ Λ, lagrangian θ A b xStar lam ≤ lagrangian θ A b xStar lamStar) ∧
    (∀ x ∈ X, lagrangian θ A b xStar lamStar ≤ lagrangian θ A b x lamStar)

/-- Definitional unfolding of `IsSaddlePoint`. -/
theorem isSaddlePoint_def {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) :
    IsSaddlePoint θ X Λ A b xStar lamStar =
      (xStar ∈ X ∧ lamStar ∈ Λ ∧
        (∀ lam ∈ Λ, lagrangian θ A b xStar lam ≤ lagrangian θ A b xStar lamStar) ∧
        (∀ x ∈ X, lagrangian θ A b xStar lamStar ≤ lagrangian θ A b x lamStar)) :=
  rfl

@[simp, grind =]
theorem isSaddlePoint_iff {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)} :
    IsSaddlePoint θ X Λ A b xStar lamStar ↔
      xStar ∈ X ∧ lamStar ∈ Λ ∧
        (∀ lam ∈ Λ, lagrangian θ A b xStar lam ≤ lagrangian θ A b xStar lamStar) ∧
        (∀ x ∈ X, lagrangian θ A b xStar lamStar ≤ lagrangian θ A b x lamStar) :=
  Iff.rfl

/-- Skew-symmetric affine saddle operator `F(x, λ) = (-Aᵀ λ, A x - b)`. -/
noncomputable def saddleOperator {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ω : PrimalDual n m) : PrimalDual n m :=
  mkPrimalDual (-(Matrix.toEuclideanLin Aᵀ ω.snd)) (Matrix.toEuclideanLin A ω.fst - b)

/-- Definitional unfolding of `saddleOperator`. -/
theorem saddleOperator_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ω : PrimalDual n m) :
    saddleOperator A b ω =
      mkPrimalDual (-(Matrix.toEuclideanLin Aᵀ ω.snd)) (Matrix.toEuclideanLin A ω.fst - b) :=
  rfl

@[simp, grind =]
theorem fst_saddleOperator {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ω : PrimalDual n m) :
    (saddleOperator A b ω).fst = -(Matrix.toEuclideanLin Aᵀ ω.snd) :=
  rfl

@[simp, grind =]
theorem snd_saddleOperator {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ω : PrimalDual n m) :
    (saddleOperator A b ω).snd = Matrix.toEuclideanLin A ω.fst - b :=
  rfl

/-- Continuity of the affine operator `saddleOperator A b`. -/
theorem continuous_saddleOperator {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (saddleOperator A b) := by
  let L₁ : PrimalDual n m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -((Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap.comp (WithLp.sndL 2 ℝ _ _))
  let L₂ : PrimalDual n m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap.comp (WithLp.fstL 2 ℝ _ _)
  have heq : saddleOperator A b = fun ω ↦
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm (L₁ ω, L₂ ω - b) := by
    ext ω : 1
    rfl
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
    (L₁.continuous.prodMk (L₂.continuous.sub continuous_const))

/-- Skew-symmetry identity `⟪ω - ω', saddleOperator A b ω - saddleOperator A b ω'⟫_ℝ = 0`. -/
theorem inner_saddleOperator_sub_self {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ω ω' : PrimalDual n m) :
    ⟪ω - ω', saddleOperator A b ω - saddleOperator A b ω'⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪ω.fst - ω'.fst,
      -(Matrix.toEuclideanLin Aᵀ ω.snd) - -(Matrix.toEuclideanLin Aᵀ ω'.snd)⟫_ℝ +
    ⟪ω.snd - ω'.snd,
      (Matrix.toEuclideanLin A ω.fst - b) - (Matrix.toEuclideanLin A ω'.fst - b)⟫_ℝ = 0
  have h1 : -(Matrix.toEuclideanLin Aᵀ ω.snd) - -(Matrix.toEuclideanLin Aᵀ ω'.snd) =
      -(Matrix.toEuclideanLin Aᵀ (ω.snd - ω'.snd)) := by
    rw [map_sub]
    abel
  have h2 : (Matrix.toEuclideanLin A ω.fst - b) - (Matrix.toEuclideanLin A ω'.fst - b) =
      Matrix.toEuclideanLin A (ω.fst - ω'.fst) := by
    rw [sub_sub_sub_cancel_right, map_sub]
  rw [h1, h2, inner_neg_right, ← inner_toEuclideanLin_transpose, real_inner_comm]
  ring

/-- Skew-symmetry invariance
`⟪ω - ω', saddleOperator A b ω'⟫_ℝ = ⟪ω - ω', saddleOperator A b ω⟫_ℝ`. -/
theorem inner_saddleOperator_eq {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ω ω' : PrimalDual n m) :
    ⟪ω - ω', saddleOperator A b ω'⟫_ℝ = ⟪ω - ω', saddleOperator A b ω⟫_ℝ := by
  have h := inner_saddleOperator_sub_self A b ω ω'
  rw [inner_sub_right, sub_eq_zero] at h
  exact h.symm

/-- Variational inequality solution set `Ω*` for the single-block saddle-point problem:
`ωStar ∈ Ω` such that `∀ ω ∈ Ω, 0 ≤ θ(ω.fst) - θ(ωStar.fst) + ⟪ω - ωStar, F(ωStar)⟫_ℝ`. -/
def viSolutionSet {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Set (PrimalDual n m) :=
  {ωStar | ωStar ∈ omegaSet X Λ ∧
    ∀ ω ∈ omegaSet X Λ,
      0 ≤ θ ω.fst - θ ωStar.fst + ⟪ω - ωStar, saddleOperator A b ωStar⟫_ℝ}

/-- Definitional unfolding of `viSolutionSet`. -/
theorem viSolutionSet_def {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    viSolutionSet θ X Λ A b =
      {ωStar | ωStar ∈ omegaSet X Λ ∧
        ∀ ω ∈ omegaSet X Λ,
          0 ≤ θ ω.fst - θ ωStar.fst + ⟪ω - ωStar, saddleOperator A b ωStar⟫_ℝ} :=
  rfl

@[simp, grind =]
theorem mem_viSolutionSet_iff {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {ωStar : PrimalDual n m} :
    ωStar ∈ viSolutionSet θ X Λ A b ↔
      ωStar ∈ omegaSet X Λ ∧
        ∀ ω ∈ omegaSet X Λ,
          0 ≤ θ ω.fst - θ ωStar.fst + ⟪ω - ωStar, saddleOperator A b ωStar⟫_ℝ :=
  Iff.rfl

/-- Decoupled primal-dual variational inequality characterization of `IsSaddlePoint`. -/
theorem isSaddlePoint_iff_decoupled_vi {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)} :
    IsSaddlePoint θ X Λ A b xStar lamStar ↔
      xStar ∈ X ∧ lamStar ∈ Λ ∧
        (∀ x ∈ X, 0 ≤ θ x - θ xStar + ⟪x - xStar, -(Matrix.toEuclideanLin Aᵀ lamStar)⟫_ℝ) ∧
        (∀ lam ∈ Λ, 0 ≤ ⟪lam - lamStar, Matrix.toEuclideanLin A xStar - b⟫_ℝ) := by
  rw [isSaddlePoint_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hdual : (∀ lam ∈ Λ, lagrangian θ A b xStar lam ≤ lagrangian θ A b xStar lamStar) ↔
      ∀ lam ∈ Λ, 0 ≤ ⟪lam - lamStar, Matrix.toEuclideanLin A xStar - b⟫_ℝ := by
    refine forall₂_congr fun lam _ ↦ ?_
    simp only [lagrangian_def, inner_sub_left]
    constructor <;> intro h <;> linarith
  have hprimal : (∀ x ∈ X, lagrangian θ A b xStar lamStar ≤ lagrangian θ A b x lamStar) ↔
      ∀ x ∈ X, 0 ≤ θ x - θ xStar + ⟪x - xStar, -(Matrix.toEuclideanLin Aᵀ lamStar)⟫_ℝ := by
    refine forall₂_congr fun x _ ↦ ?_
    simp only [lagrangian_def]
    have hid : ⟪x - xStar, -(Matrix.toEuclideanLin Aᵀ lamStar)⟫_ℝ =
        -⟪lamStar, Matrix.toEuclideanLin A x - b⟫_ℝ +
          ⟪lamStar, Matrix.toEuclideanLin A xStar - b⟫_ℝ := by
      rw [inner_neg_right, ← inner_toEuclideanLin_transpose, map_sub, real_inner_comm]
      have hsub : Matrix.toEuclideanLin A x - Matrix.toEuclideanLin A xStar =
          (Matrix.toEuclideanLin A x - b) - (Matrix.toEuclideanLin A xStar - b) := by abel
      rw [hsub, inner_sub_right]
      ring
    rw [hid]
    constructor <;> intro h <;> linarith
  rw [hdual, hprimal, and_comm]

/-- Equivalence between compact variational inequality solutions `ωStar ∈ viSolutionSet θ X Λ A b`
and Lagrangian saddle points `IsSaddlePoint θ X Λ A b ωStar.fst ωStar.snd`. -/
theorem mem_viSolutionSet_iff_isSaddlePoint {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {ωStar : PrimalDual n m} :
    ωStar ∈ viSolutionSet θ X Λ A b ↔
      IsSaddlePoint θ X Λ A b ωStar.fst ωStar.snd := by
  rw [mem_viSolutionSet_iff, isSaddlePoint_iff_decoupled_vi, mem_omegaSet_iff]
  refine ⟨fun ⟨⟨hxS, hlamS⟩, hvi⟩ ↦ ⟨hxS, hlamS, ?_, ?_⟩,
    fun ⟨hxS, hlamS, hprimal, hdual⟩ ↦ ⟨⟨hxS, hlamS⟩, fun ω ⟨hx, hlam⟩ ↦ ?_⟩⟩
  · intro x hx
    have h := hvi (mkPrimalDual x ωStar.snd) ⟨hx, hlamS⟩
    rw [WithLp.prod_inner_apply] at h
    simpa using h
  · intro lam hlam
    have h := hvi (mkPrimalDual ωStar.fst lam) ⟨hxS, hlam⟩
    rw [WithLp.prod_inner_apply] at h
    simpa using h
  · rw [WithLp.prod_inner_apply]
    have hp := hprimal ω.fst hx
    have hd := hdual ω.snd hlam
    change 0 ≤ θ ω.fst - θ ωStar.fst +
      (⟪ω.fst - ωStar.fst, -(Matrix.toEuclideanLin Aᵀ ωStar.snd)⟫_ℝ +
        ⟪ω.snd - ωStar.snd, Matrix.toEuclideanLin A ωStar.fst - b⟫_ℝ)
    linarith

/-- Primal feasibility and global optimality on `eqFeasibleSet X A b` for any saddle point with
respect to `eqDualCone m`. -/
theorem IsSaddlePoint.eqFeasible_and_isMinOn {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint θ X (eqDualCone m) A b xStar lamStar) :
    xStar ∈ eqFeasibleSet X A b ∧ IsMinOn θ (eqFeasibleSet X A b) xStar := by
  obtain ⟨hxS, _, _, hdu⟩ := isSaddlePoint_iff_decoupled_vi.mp hsaddle
  set r := Matrix.toEuclideanLin A xStar - b
  have hr_nonneg : 0 ≤ ⟪r, r⟫_ℝ := real_inner_self_nonneg
  have hr_nonpos : ⟪r, r⟫_ℝ ≤ 0 := by
    have h := hdu (lamStar - r) (mem_eqDualCone _)
    have hsub : (lamStar - r) - lamStar = -r := by abel
    rw [hsub, inner_neg_left] at h
    linarith
  have hr_zero : r = 0 := inner_self_eq_zero.mp (le_antisymm hr_nonpos hr_nonneg)
  have hfeas : xStar ∈ eqFeasibleSet X A b := ⟨hxS, sub_eq_zero.mp hr_zero⟩
  refine ⟨hfeas, fun x hx ↦ ?_⟩
  have hL := (isSaddlePoint_iff.mp hsaddle).2.2.2 x hx.1
  simp only [lagrangian_def, hfeas.2, hx.2, sub_self, inner_zero_right, sub_zero] at hL
  exact hL

/-- Primal feasibility, complementary slackness, and global optimality on `ineqFeasibleSet X A b`
for any saddle point with respect to `ineqDualCone m`. -/
theorem IsSaddlePoint.ineqFeasible_and_isMinOn {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint θ X (ineqDualCone m) A b xStar lamStar) :
    xStar ∈ ineqFeasibleSet X A b ∧
      ⟪lamStar, Matrix.toEuclideanLin A xStar - b⟫_ℝ = 0 ∧
      IsMinOn θ (ineqFeasibleSet X A b) xStar := by
  obtain ⟨hxS, hlamS, _, hdu⟩ := isSaddlePoint_iff_decoupled_vi.mp hsaddle
  set r := Matrix.toEuclideanLin A xStar - b
  have hr_nonneg : ∀ j : Fin m, 0 ≤ r.ofLp j := by
    intro j
    let ej : EuclideanSpace ℝ (Fin m) := PiLp.single 2 j 1
    have hmem : lamStar + ej ∈ ineqDualCone m := by
      intro k
      have hk1 : 0 ≤ lamStar.ofLp k := hlamS k
      have hk2 : 0 ≤ ej.ofLp k := by
        simp only [ej, PiLp.single_apply]
        split_ifs <;> norm_num
      exact add_nonneg hk1 hk2
    have h := hdu (lamStar + ej) hmem
    have hsub : (lamStar + ej) - lamStar = ej := by abel
    rw [hsub] at h
    simpa [ej, PiLp.inner_apply, PiLp.single_apply] using h
  have hfeas : xStar ∈ ineqFeasibleSet X A b :=
    ⟨hxS, fun j ↦ sub_nonneg.mp (hr_nonneg j)⟩
  have hcs_le : ⟪lamStar, r⟫_ℝ ≤ 0 := by
    have h0 := hdu 0 (fun _ ↦ le_rfl)
    rw [zero_sub, inner_neg_left] at h0
    linarith
  have hcs_ge : 0 ≤ ⟪lamStar, r⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hr_nonneg j) (hlamS j)
  have hcs : ⟪lamStar, r⟫_ℝ = 0 := le_antisymm hcs_le hcs_ge
  refine ⟨hfeas, hcs, fun x hx ↦ ?_⟩
  have hL := (isSaddlePoint_iff.mp hsaddle).2.2.2 x hx.1
  simp only [lagrangian_def] at hL
  have hrx_nn : 0 ≤ ⟪lamStar, Matrix.toEuclideanLin A x - b⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hx.2 j)) (hlamS j)
  change θ xStar ≤ θ x
  have hcr : ⟪lamStar, Matrix.toEuclideanLin A xStar - b⟫_ℝ = 0 := hcs
  linarith

/-- Compatibility of `ADMM.ergodicAvg` with `.fst` on `PrimalDual n m`. -/
@[simp, grind =]
theorem fst_ergodicAvg_primalDual {n m : ℕ} (ω : ℕ → PrimalDual n m) (N : ℕ) :
    (ADMM.ergodicAvg ω N).fst = ADMM.ergodicAvg (fun k ↦ (ω k).fst) N :=
  ADMM.map_ergodicAvg (WithLp.fstₗ 2 ℝ _ _) ω N

/-- Compatibility of `ADMM.ergodicAvg` with `.snd` on `PrimalDual n m`. -/
@[simp, grind =]
theorem snd_ergodicAvg_primalDual {n m : ℕ} (ω : ℕ → PrimalDual n m) (N : ℕ) :
    (ADMM.ergodicAvg ω N).snd = ADMM.ergodicAvg (fun k ↦ (ω k).snd) N :=
  ADMM.map_ergodicAvg (WithLp.sndₗ 2 ℝ _ _) ω N

end SingleBlock

/-! ### 6. Multi-Block Saddle Points and Skew-Symmetric Affine Variational Inequalities -/

section MultiBlock

/-- Multi-block primal Hilbert space `PiLp 2 (fun i : Fin p ↦ EuclideanSpace ℝ (Fin (d i)))`. -/
abbrev MultiPrimal (p : ℕ) (d : Fin p → ℕ) : Type :=
  PiLp 2 (fun i : Fin p ↦ EuclideanSpace ℝ (Fin (d i)))

/-- Multi-block primal-dual Hilbert space
`WithLp 2 (MultiPrimal p d × EuclideanSpace ℝ (Fin m))`. -/
abbrev MultiPrimalDual (p : ℕ) (d : Fin p → ℕ) (m : ℕ) : Type :=
  WithLp 2 (MultiPrimal p d × EuclideanSpace ℝ (Fin m))

/-- Constructor pairing multi-block primal `x` and dual `lam` into `MultiPrimalDual p d m`. -/
def mkMultiPrimalDual {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (x : MultiPrimal p d) (lam : EuclideanSpace ℝ (Fin m)) : MultiPrimalDual p d m :=
  WithLp.toLp 2 (x, lam)

/-- Definitional unfolding of `mkMultiPrimalDual`. -/
theorem mkMultiPrimalDual_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (x : MultiPrimal p d) (lam : EuclideanSpace ℝ (Fin m)) :
    mkMultiPrimalDual x lam = WithLp.toLp 2 (x, lam) :=
  rfl

@[simp, grind =]
theorem ofLp_mkMultiPrimalDual {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (x : MultiPrimal p d) (lam : EuclideanSpace ℝ (Fin m)) :
    (mkMultiPrimalDual x lam).ofLp = (x, lam) :=
  rfl

@[simp, grind =]
theorem fst_mkMultiPrimalDual {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (x : MultiPrimal p d) (lam : EuclideanSpace ℝ (Fin m)) :
    (mkMultiPrimalDual x lam).fst = x :=
  rfl

@[simp, grind =]
theorem snd_mkMultiPrimalDual {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (x : MultiPrimal p d) (lam : EuclideanSpace ℝ (Fin m)) :
    (mkMultiPrimalDual x lam).snd = lam :=
  rfl

@[simp, grind =]
theorem mkMultiPrimalDual_fst_snd {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (ω : MultiPrimalDual p d m) :
    mkMultiPrimalDual ω.fst ω.snd = ω :=
  rfl

/-- Linear isometric equivalence between `MultiPrimalDual p d m` and the flattened Euclidean space
`EuclideanSpace ℝ ((Σ i : Fin p, Fin (d i)) ⊕ Fin m)`. -/
noncomputable def multiPrimalDualEquiv (p : ℕ) (d : Fin p → ℕ) (m : ℕ) :
    MultiPrimalDual p d m ≃ₗᵢ[ℝ] EuclideanSpace ℝ ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) where
  toFun ω := WithLp.toLp 2 (Sum.elim (fun s ↦ (ω.fst.ofLp s.1).ofLp s.2) ω.snd.ofLp)
  map_add' ω₁ ω₂ := by
    ext k
    rcases k with s | j <;> rfl
  map_smul' c ω := by
    ext k
    rcases k with s | j <;> rfl
  invFun v := mkMultiPrimalDual
    (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun r ↦ v.ofLp (Sum.inl ⟨i, r⟩))
    (WithLp.toLp 2 fun j ↦ v.ofLp (Sum.inr j))
  left_inv ω := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    apply WithLp.ofLp_injective 2
    ext i r
    rfl
  right_inv v := by
    ext k
    rcases k with ⟨i, r⟩ | j <;> rfl
  norm_map' ω := by
    have hsq : ‖WithLp.toLp 2 (Sum.elim (fun s : Σ i : Fin p, Fin (d i) ↦
        (ω.fst.ofLp s.1).ofLp s.2) ω.snd.ofLp)‖ ^ 2 = ‖ω‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
        Fintype.sum_sigma]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp, grind =]
theorem ofLp_multiPrimalDualEquiv {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (ω : MultiPrimalDual p d m) :
    (multiPrimalDualEquiv p d m ω).ofLp =
      Sum.elim (fun s ↦ (ω.fst.ofLp s.1).ofLp s.2) ω.snd.ofLp :=
  rfl

@[simp, grind =]
theorem multiPrimalDualEquiv_inl {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (ω : MultiPrimalDual p d m) (i : Fin p) (r : Fin (d i)) :
    (multiPrimalDualEquiv p d m ω).ofLp (Sum.inl ⟨i, r⟩) = (ω.fst.ofLp i).ofLp r :=
  rfl

@[simp, grind =]
theorem multiPrimalDualEquiv_inr {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (ω : MultiPrimalDual p d m) (j : Fin m) :
    (multiPrimalDualEquiv p d m ω).ofLp (Sum.inr j) = ω.snd.ofLp j :=
  rfl

/-- Separable multi-block objective `∑ i : Fin p, θ i (x i)`. -/
def multiObj {p : ℕ} {d : Fin p → ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ) (x : MultiPrimal p d) : ℝ :=
  ∑ i : Fin p, θ i (x.ofLp i)

/-- Definitional unfolding of `multiObj`. -/
theorem multiObj_def {p : ℕ} {d : Fin p → ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ) (x : MultiPrimal p d) :
    multiObj θ x = ∑ i : Fin p, θ i (x.ofLp i) :=
  rfl

/-- Multi-block linear constraint residual `(∑ i : Fin p, A i (x i)) - b`. -/
noncomputable def multiResidual {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : MultiPrimal p d) : EuclideanSpace ℝ (Fin m) :=
  (∑ i : Fin p, Matrix.toEuclideanLin (A i) (x.ofLp i)) - b

/-- Definitional unfolding of `multiResidual`. -/
theorem multiResidual_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : MultiPrimal p d) :
    multiResidual A b x = (∑ i : Fin p, Matrix.toEuclideanLin (A i) (x.ofLp i)) - b :=
  rfl

/-- Difference formula `multiResidual A b x - multiResidual A b y = ∑ i, A_i (x_i - y_i)`. -/
theorem multiResidual_sub {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x y : MultiPrimal p d) :
    multiResidual A b x - multiResidual A b y =
      ∑ i : Fin p, Matrix.toEuclideanLin (A i) (x.ofLp i - y.ofLp i) := by
  simp only [multiResidual_def, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, map_sub]

/-- Product primal constraint set `{x : MultiPrimal p d | ∀ i, x i ∈ X i}`. -/
def multiPrimalSet {p : ℕ} {d : Fin p → ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))) : Set (MultiPrimal p d) :=
  {x | ∀ i : Fin p, x.ofLp i ∈ X i}

/-- Definitional unfolding of `multiPrimalSet`. -/
theorem multiPrimalSet_def {p : ℕ} {d : Fin p → ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))) :
    multiPrimalSet X = {x | ∀ i : Fin p, x.ofLp i ∈ X i} :=
  rfl

@[simp, grind =]
theorem mem_multiPrimalSet_iff {p : ℕ} {d : Fin p → ℕ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))} {x : MultiPrimal p d} :
    x ∈ multiPrimalSet X ↔ ∀ i : Fin p, x.ofLp i ∈ X i :=
  Iff.rfl

/-- Multi-block primal-dual constraint set `Ω = X₁ × ⋯ × X_p × Λ`. -/
def multiOmegaSet {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m))) : Set (MultiPrimalDual p d m) :=
  {ω | (∀ i : Fin p, ω.fst.ofLp i ∈ X i) ∧ ω.snd ∈ Λ}

/-- Definitional unfolding of `multiOmegaSet`. -/
theorem multiOmegaSet_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m))) :
    multiOmegaSet X Λ = {ω | (∀ i : Fin p, ω.fst.ofLp i ∈ X i) ∧ ω.snd ∈ Λ} :=
  rfl

@[simp, grind =]
theorem mem_multiOmegaSet_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))} {ω : MultiPrimalDual p d m} :
    ω ∈ multiOmegaSet X Λ ↔ (∀ i : Fin p, ω.fst.ofLp i ∈ X i) ∧ ω.snd ∈ Λ :=
  Iff.rfl

/-- Nonemptiness of `multiOmegaSet X Λ` when every `X i` and `Λ` are nonempty. -/
theorem multiOmegaSet_nonempty {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))} (hX : ∀ i, (X i).Nonempty) (hΛ : Λ.Nonempty) :
    (multiOmegaSet X Λ).Nonempty := by
  obtain ⟨lam, hlam⟩ := hΛ
  exact ⟨mkMultiPrimalDual (WithLp.toLp 2 fun i ↦ (hX i).some) lam,
    fun i ↦ (hX i).some_mem, hlam⟩

/-- Closedness of `multiOmegaSet X Λ` when every `X i` and `Λ` are closed. -/
theorem isClosed_multiOmegaSet {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))} (hX : ∀ i, IsClosed (X i)) (hΛ : IsClosed Λ) :
    IsClosed (multiOmegaSet X Λ) := by
  have heq : multiOmegaSet X Λ =
      (⋂ i : Fin p, (fun ω : MultiPrimalDual p d m ↦ ω.fst.ofLp i) ⁻¹' X i) ∩
        ((WithLp.sndL 2 ℝ _ _) ⁻¹' Λ) := by
    ext ω
    simp [multiOmegaSet_def]
  rw [heq]
  refine (isClosed_iInter fun i ↦ ?_).inter (hΛ.preimage (WithLp.sndL 2 ℝ _ _).continuous)
  exact (hX i).preimage
    (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (WithLp.fstL 2 ℝ _ _).continuous)

/-- Convexity of `multiOmegaSet X Λ` when every `X i` and `Λ` are convex. -/
theorem convex_multiOmegaSet {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))} (hX : ∀ i, Convex ℝ (X i)) (hΛ : Convex ℝ Λ) :
    Convex ℝ (multiOmegaSet X Λ) := by
  intro ω₁ h₁ ω₂ h₂ a b ha hb hab
  exact ⟨fun i ↦ hX i (h₁.1 i) (h₂.1 i) ha hb hab, hΛ h₁.2 h₂.2 ha hb hab⟩

/-- Convexity of `multiObj θ` on `multiPrimalSet X` when every block `θ i` is convex on `X i`. -/
theorem convexOn_multiObj {p : ℕ} {d : Fin p → ℕ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i)) :
    ConvexOn ℝ (multiPrimalSet X) (multiObj θ) := by
  refine ⟨fun x hx y hy a b ha hb hab i ↦ (hθ i).1 (hx i) (hy i) ha hb hab, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [multiObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [smul_eq_mul] using (hθ i).2 (hx i) (hy i) ha hb hab

/-- Multi-block equality feasible set `{x ∈ multiPrimalSet X | multiResidual A b x = 0}`. -/
def multiEqFeasibleSet {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Set (MultiPrimal p d) :=
  {x | (∀ i : Fin p, x.ofLp i ∈ X i) ∧
    ∑ i : Fin p, Matrix.toEuclideanLin (A i) (x.ofLp i) = b}

/-- Definitional unfolding of `multiEqFeasibleSet`. -/
theorem multiEqFeasibleSet_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    multiEqFeasibleSet X A b =
      {x | (∀ i : Fin p, x.ofLp i ∈ X i) ∧
        ∑ i : Fin p, Matrix.toEuclideanLin (A i) (x.ofLp i) = b} :=
  rfl

@[simp, grind =]
theorem mem_multiEqFeasibleSet_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : MultiPrimal p d} :
    x ∈ multiEqFeasibleSet X A b ↔
      (∀ i : Fin p, x.ofLp i ∈ X i) ∧
        ∑ i : Fin p, Matrix.toEuclideanLin (A i) (x.ofLp i) = b :=
  Iff.rfl

/-- Multi-block inequality feasible set (`∑ i, A_i x_i ≥ b`). -/
def multiIneqFeasibleSet {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Set (MultiPrimal p d) :=
  {x | (∀ i : Fin p, x.ofLp i ∈ X i) ∧
    ∀ j : Fin m, b.ofLp j ≤ (∑ i : Fin p, Matrix.toEuclideanLin (A i) (x.ofLp i)).ofLp j}

/-- Definitional unfolding of `multiIneqFeasibleSet`. -/
theorem multiIneqFeasibleSet_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    multiIneqFeasibleSet X A b =
      {x | (∀ i : Fin p, x.ofLp i ∈ X i) ∧
        ∀ j : Fin m, b.ofLp j ≤ (∑ i : Fin p, Matrix.toEuclideanLin (A i) (x.ofLp i)).ofLp j} :=
  rfl

@[simp, grind =]
theorem mem_multiIneqFeasibleSet_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : MultiPrimal p d} :
    x ∈ multiIneqFeasibleSet X A b ↔
      (∀ i : Fin p, x.ofLp i ∈ X i) ∧
        ∀ j : Fin m, b.ofLp j ≤ (∑ i : Fin p, Matrix.toEuclideanLin (A i) (x.ofLp i)).ofLp j :=
  Iff.rfl

/-- Multi-block Lagrangian `L(x, λ) = ∑ i, θ_i(x_i) - ⟪λ, ∑ i, A_i x_i - b⟫_ℝ`. -/
noncomputable def multiLagrangian {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d)
    (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  multiObj θ x - ⟪lam, multiResidual A b x⟫_ℝ

/-- Definitional unfolding of `multiLagrangian`. -/
theorem multiLagrangian_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d)
    (lam : EuclideanSpace ℝ (Fin m)) :
    multiLagrangian θ A b x lam = multiObj θ x - ⟪lam, multiResidual A b x⟫_ℝ :=
  rfl

/-- Multi-block saddle-point predicate on `(∏ i, X i) × Λ`. -/
def IsMultiSaddlePoint {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xStar : MultiPrimal p d)
    (lamStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ i : Fin p, xStar.ofLp i ∈ X i) ∧ lamStar ∈ Λ ∧
    (∀ lam ∈ Λ, multiLagrangian θ A b xStar lam ≤ multiLagrangian θ A b xStar lamStar) ∧
    (∀ x : MultiPrimal p d, (∀ i, x.ofLp i ∈ X i) →
      multiLagrangian θ A b xStar lamStar ≤ multiLagrangian θ A b x lamStar)

/-- Definitional unfolding of `IsMultiSaddlePoint`. -/
theorem isMultiSaddlePoint_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xStar : MultiPrimal p d)
    (lamStar : EuclideanSpace ℝ (Fin m)) :
    IsMultiSaddlePoint θ X Λ A b xStar lamStar =
      ((∀ i : Fin p, xStar.ofLp i ∈ X i) ∧ lamStar ∈ Λ ∧
        (∀ lam ∈ Λ, multiLagrangian θ A b xStar lam ≤ multiLagrangian θ A b xStar lamStar) ∧
        (∀ x : MultiPrimal p d, (∀ i, x.ofLp i ∈ X i) →
          multiLagrangian θ A b xStar lamStar ≤ multiLagrangian θ A b x lamStar)) :=
  rfl

@[simp, grind =]
theorem isMultiSaddlePoint_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : MultiPrimal p d}
    {lamStar : EuclideanSpace ℝ (Fin m)} :
    IsMultiSaddlePoint θ X Λ A b xStar lamStar ↔
      (∀ i : Fin p, xStar.ofLp i ∈ X i) ∧ lamStar ∈ Λ ∧
        (∀ lam ∈ Λ, multiLagrangian θ A b xStar lam ≤ multiLagrangian θ A b xStar lamStar) ∧
        (∀ x : MultiPrimal p d, (∀ i, x.ofLp i ∈ X i) →
          multiLagrangian θ A b xStar lamStar ≤ multiLagrangian θ A b x lamStar) :=
  Iff.rfl

/-- Multi-block skew-symmetric affine saddle operator
`F(x, λ) = ((-A_1ᵀ λ, ..., -A_pᵀ λ), ∑ i, A_i x_i - b)`. -/
noncomputable def multiSaddleOperator {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ω : MultiPrimalDual p d m) : MultiPrimalDual p d m :=
  mkMultiPrimalDual
    (WithLp.toLp 2 fun i ↦ -(Matrix.toEuclideanLin (A i)ᵀ ω.snd))
    (multiResidual A b ω.fst)

/-- Definitional unfolding of `multiSaddleOperator`. -/
theorem multiSaddleOperator_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ω : MultiPrimalDual p d m) :
    multiSaddleOperator A b ω =
      mkMultiPrimalDual
        (WithLp.toLp 2 fun i ↦ -(Matrix.toEuclideanLin (A i)ᵀ ω.snd))
        (multiResidual A b ω.fst) :=
  rfl

@[simp, grind =]
theorem fst_multiSaddleOperator_apply {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ω : MultiPrimalDual p d m) (i : Fin p) :
    (multiSaddleOperator A b ω).fst.ofLp i = -(Matrix.toEuclideanLin (A i)ᵀ ω.snd) :=
  rfl

@[simp, grind =]
theorem snd_multiSaddleOperator {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ω : MultiPrimalDual p d m) :
    (multiSaddleOperator A b ω).snd = multiResidual A b ω.fst :=
  rfl

/-- Continuity of the affine multi-block operator `multiSaddleOperator A b`. -/
theorem continuous_multiSaddleOperator {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (multiSaddleOperator A b) := by
  have hfst : Continuous (fun ω : MultiPrimalDual p d m ↦ (multiSaddleOperator A b ω).fst) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact (((Matrix.toEuclideanLin (A i)ᵀ).toContinuousLinearMap.comp
      (WithLp.sndL 2 ℝ _ _)).continuous).neg
  have hsnd : Continuous (fun ω : MultiPrimalDual p d m ↦ (multiSaddleOperator A b ω).snd) := by
    simp only [snd_multiSaddleOperator, multiResidual_def]
    refine (continuous_sum_aux_saddle _ _ fun i _ ↦ ?_).sub continuous_const
    exact (Matrix.toEuclideanLin (A i)).toContinuousLinearMap.continuous.comp
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
        (WithLp.fstL 2 ℝ _ _).continuous)
  have heq : multiSaddleOperator A b = fun ω ↦
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
        ((multiSaddleOperator A b ω).fst, (multiSaddleOperator A b ω).snd) := by
    ext ω : 1
    rfl
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp (hfst.prodMk hsnd)

/-- Skew-symmetry identity
`⟪ω - ω', multiSaddleOperator A b ω - multiSaddleOperator A b ω'⟫_ℝ = 0`. -/
theorem inner_multiSaddleOperator_sub_self {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ω ω' : MultiPrimalDual p d m) :
    ⟪ω - ω', multiSaddleOperator A b ω - multiSaddleOperator A b ω'⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪ω.fst - ω'.fst, (multiSaddleOperator A b ω).fst - (multiSaddleOperator A b ω').fst⟫_ℝ +
    ⟪ω.snd - ω'.snd, multiResidual A b ω.fst - multiResidual A b ω'.fst⟫_ℝ = 0
  rw [PiLp.inner_apply, multiResidual_sub, inner_sum]
  have hsum_eq : (∑ i : Fin p,
      ⟪(ω.fst - ω'.fst).ofLp i,
        ((multiSaddleOperator A b ω).fst - (multiSaddleOperator A b ω').fst).ofLp i⟫_ℝ) =
      -(∑ i : Fin p, ⟪ω.snd - ω'.snd,
        Matrix.toEuclideanLin (A i) (ω.fst.ofLp i - ω'.fst.ofLp i)⟫_ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪ω.fst.ofLp i - ω'.fst.ofLp i,
        -(Matrix.toEuclideanLin (A i)ᵀ ω.snd) - -(Matrix.toEuclideanLin (A i)ᵀ ω'.snd)⟫_ℝ =
      -⟪ω.snd - ω'.snd, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i - ω'.fst.ofLp i)⟫_ℝ
    have h1 : -(Matrix.toEuclideanLin (A i)ᵀ ω.snd) - -(Matrix.toEuclideanLin (A i)ᵀ ω'.snd) =
        -(Matrix.toEuclideanLin (A i)ᵀ (ω.snd - ω'.snd)) := by
      rw [map_sub]
      abel
    rw [h1, inner_neg_right, ← inner_toEuclideanLin_transpose, real_inner_comm]
  rw [hsum_eq, neg_add_cancel]

/-- Skew-symmetry invariance
`⟪ω - ω', multiSaddleOperator A b ω'⟫_ℝ = ⟪ω - ω', multiSaddleOperator A b ω⟫_ℝ`. -/
theorem inner_multiSaddleOperator_eq {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ω ω' : MultiPrimalDual p d m) :
    ⟪ω - ω', multiSaddleOperator A b ω'⟫_ℝ = ⟪ω - ω', multiSaddleOperator A b ω⟫_ℝ := by
  have h := inner_multiSaddleOperator_sub_self A b ω ω'
  rw [inner_sub_right, sub_eq_zero] at h
  exact h.symm

/-- Variational inequality solution set `Ω*` for the multi-block separable problem. -/
def multiViSolutionSet {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Set (MultiPrimalDual p d m) :=
  {ωStar | ωStar ∈ multiOmegaSet X Λ ∧
    ∀ ω ∈ multiOmegaSet X Λ,
      0 ≤ multiObj θ ω.fst - multiObj θ ωStar.fst +
        ⟪ω - ωStar, multiSaddleOperator A b ωStar⟫_ℝ}

/-- Definitional unfolding of `multiViSolutionSet`. -/
theorem multiViSolutionSet_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    multiViSolutionSet θ X Λ A b =
      {ωStar | ωStar ∈ multiOmegaSet X Λ ∧
        ∀ ω ∈ multiOmegaSet X Λ,
          0 ≤ multiObj θ ω.fst - multiObj θ ωStar.fst +
            ⟪ω - ωStar, multiSaddleOperator A b ωStar⟫_ℝ} :=
  rfl

@[simp, grind =]
theorem mem_multiViSolutionSet_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ωStar : MultiPrimalDual p d m} :
    ωStar ∈ multiViSolutionSet θ X Λ A b ↔
      ωStar ∈ multiOmegaSet X Λ ∧
        ∀ ω ∈ multiOmegaSet X Λ,
          0 ≤ multiObj θ ω.fst - multiObj θ ωStar.fst +
            ⟪ω - ωStar, multiSaddleOperator A b ωStar⟫_ℝ :=
  Iff.rfl

/-- Blockwise decoupled variational inequality characterization of `IsMultiSaddlePoint`. -/
theorem isMultiSaddlePoint_iff_blockwise_vi {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : MultiPrimal p d}
    {lamStar : EuclideanSpace ℝ (Fin m)} :
    IsMultiSaddlePoint θ X Λ A b xStar lamStar ↔
      (∀ i : Fin p, xStar.ofLp i ∈ X i) ∧ lamStar ∈ Λ ∧
        (∀ i : Fin p, ∀ xi ∈ X i,
          0 ≤ θ i xi - θ i (xStar.ofLp i) +
            ⟪xi - xStar.ofLp i, -(Matrix.toEuclideanLin (A i)ᵀ lamStar)⟫_ℝ) ∧
        (∀ lam ∈ Λ, 0 ≤ ⟪lam - lamStar, multiResidual A b xStar⟫_ℝ) := by
  classical
  rw [isMultiSaddlePoint_iff]
  refine ⟨fun ⟨hxS, hlamS, hdual, hprimal⟩ ↦ ⟨hxS, hlamS, ?_, ?_⟩,
    fun ⟨hxS, hlamS, hblock, hdual⟩ ↦ ⟨hxS, hlamS, ?_, ?_⟩⟩
  · intro i xi hxi
    let xUpd : MultiPrimal p d := WithLp.toLp 2 (Function.update xStar.ofLp i xi)
    have hxUpd : ∀ j : Fin p, xUpd.ofLp j ∈ X j := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa [xUpd] using hxi
      · simpa [xUpd, hj] using hxS j
    have hL := hprimal xUpd hxUpd
    simp only [multiLagrangian_def] at hL
    have hobj : multiObj θ xUpd - multiObj θ xStar = θ i xi - θ i (xStar.ofLp i) := by
      rw [multiObj_def, multiObj_def, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp [xUpd]
      · intro j _ hj
        simp [xUpd, hj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hres : multiResidual A b xUpd - multiResidual A b xStar =
        Matrix.toEuclideanLin (A i) (xi - xStar.ofLp i) := by
      rw [multiResidual_sub, Finset.sum_eq_single i]
      · simp [xUpd]
      · intro j _ hj
        simp [xUpd, hj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hinner : -⟪lamStar, multiResidual A b xUpd⟫_ℝ + ⟪lamStar, multiResidual A b xStar⟫_ℝ =
        ⟪xi - xStar.ofLp i, -(Matrix.toEuclideanLin (A i)ᵀ lamStar)⟫_ℝ := by
      have hsub : -⟪lamStar, multiResidual A b xUpd⟫_ℝ + ⟪lamStar, multiResidual A b xStar⟫_ℝ =
          -⟪lamStar, multiResidual A b xUpd - multiResidual A b xStar⟫_ℝ := by
        rw [inner_sub_right]
        ring
      rw [hsub, hres, real_inner_comm, inner_toEuclideanLin_transpose, ← inner_neg_right]
    linarith
  · intro lam hlam
    have h := hdual lam hlam
    simp only [multiLagrangian_def, inner_sub_left] at h ⊢
    linarith
  · intro lam hlam
    have h := hdual lam hlam
    simp only [multiLagrangian_def, inner_sub_left] at h ⊢
    linarith
  · intro x hx
    simp only [multiLagrangian_def]
    have hsum : 0 ≤ ∑ i : Fin p, (θ i (x.ofLp i) - θ i (xStar.ofLp i) +
        ⟪x.ofLp i - xStar.ofLp i, -(Matrix.toEuclideanLin (A i)ᵀ lamStar)⟫_ℝ) :=
      Finset.sum_nonneg fun i _ ↦ hblock i (x.ofLp i) (hx i)
    have hid : (∑ i : Fin p, (θ i (x.ofLp i) - θ i (xStar.ofLp i) +
        ⟪x.ofLp i - xStar.ofLp i, -(Matrix.toEuclideanLin (A i)ᵀ lamStar)⟫_ℝ)) =
        (multiObj θ x - multiObj θ xStar) -
          ⟪lamStar, multiResidual A b x - multiResidual A b xStar⟫_ℝ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← multiObj_def, ← multiObj_def,
        multiResidual_sub, inner_sum]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_neg_right, ← inner_toEuclideanLin_transpose, real_inner_comm]
    rw [hid, inner_sub_right] at hsum
    linarith

/-- Equivalence between `ωStar ∈ multiViSolutionSet θ X Λ A b` and
`IsMultiSaddlePoint θ X Λ A b ωStar.fst ωStar.snd`. -/
theorem mem_multiViSolutionSet_iff_isMultiSaddlePoint {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ωStar : MultiPrimalDual p d m} :
    ωStar ∈ multiViSolutionSet θ X Λ A b ↔
      IsMultiSaddlePoint θ X Λ A b ωStar.fst ωStar.snd := by
  rw [mem_multiViSolutionSet_iff, isMultiSaddlePoint_iff, mem_multiOmegaSet_iff]
  have hinner_fst : ∀ x : MultiPrimal p d,
      ⟪x - ωStar.fst, (multiSaddleOperator A b ωStar).fst⟫_ℝ =
        -⟪ωStar.snd, multiResidual A b x - multiResidual A b ωStar.fst⟫_ℝ := by
    intro x
    rw [PiLp.inner_apply, multiResidual_sub, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪x.ofLp i - ωStar.fst.ofLp i, -(Matrix.toEuclideanLin (A i)ᵀ ωStar.snd)⟫_ℝ =
      -⟪ωStar.snd, Matrix.toEuclideanLin (A i) (x.ofLp i - ωStar.fst.ofLp i)⟫_ℝ
    rw [inner_neg_right, ← inner_toEuclideanLin_transpose, real_inner_comm]
  refine ⟨fun ⟨⟨hxS, hlamS⟩, hvi⟩ ↦ ⟨hxS, hlamS, ?_, ?_⟩,
    fun ⟨hxS, hlamS, hdual, hprimal⟩ ↦ ⟨⟨hxS, hlamS⟩, fun ω ⟨hx, hlam⟩ ↦ ?_⟩⟩
  · intro lam hlam
    have h := hvi (mkMultiPrimalDual ωStar.fst lam) ⟨hxS, hlam⟩
    rw [WithLp.prod_inner_apply] at h
    have hf : (mkMultiPrimalDual ωStar.fst lam - ωStar).fst = 0 := sub_self _
    have hs : (mkMultiPrimalDual ωStar.fst lam - ωStar).snd = lam - ωStar.snd := rfl
    change 0 ≤ multiObj θ ωStar.fst - multiObj θ ωStar.fst +
      (⟪(mkMultiPrimalDual ωStar.fst lam - ωStar).fst,
          (multiSaddleOperator A b ωStar).fst⟫_ℝ +
        ⟪(mkMultiPrimalDual ωStar.fst lam - ωStar).snd,
          (multiSaddleOperator A b ωStar).snd⟫_ℝ) at h
    rw [hf, hs, inner_zero_left, zero_add, snd_multiSaddleOperator, inner_sub_left] at h
    simp only [multiLagrangian_def]
    linarith
  · intro x hx
    have h := hvi (mkMultiPrimalDual x ωStar.snd) ⟨hx, hlamS⟩
    rw [WithLp.prod_inner_apply] at h
    have hf : (mkMultiPrimalDual x ωStar.snd - ωStar).fst = x - ωStar.fst := rfl
    have hs : (mkMultiPrimalDual x ωStar.snd - ωStar).snd = 0 := sub_self _
    change 0 ≤ multiObj θ x - multiObj θ ωStar.fst +
      (⟪(mkMultiPrimalDual x ωStar.snd - ωStar).fst,
          (multiSaddleOperator A b ωStar).fst⟫_ℝ +
        ⟪(mkMultiPrimalDual x ωStar.snd - ωStar).snd,
          (multiSaddleOperator A b ωStar).snd⟫_ℝ) at h
    rw [hf, hs, inner_zero_left, add_zero, hinner_fst x, inner_sub_right] at h
    simp only [multiLagrangian_def]
    linarith
  · rw [WithLp.prod_inner_apply]
    change 0 ≤ multiObj θ ω.fst - multiObj θ ωStar.fst +
      (⟪ω.fst - ωStar.fst, (multiSaddleOperator A b ωStar).fst⟫_ℝ +
        ⟪ω.snd - ωStar.snd, multiResidual A b ωStar.fst⟫_ℝ)
    rw [hinner_fst ω.fst]
    have hp := hprimal ω.fst hx
    have hd := hdual ω.snd hlam
    simp only [multiLagrangian_def] at hp hd
    rw [inner_sub_right]
    have hd' : 0 ≤ ⟪ω.snd - ωStar.snd, multiResidual A b ωStar.fst⟫_ℝ := by
      rw [inner_sub_left]
      linarith
    linarith

/-- Primal feasibility and global optimality of `xStar` on `multiEqFeasibleSet X A b` for any
multi-block saddle point with respect to `eqDualCone m`. -/
theorem IsMultiSaddlePoint.eqFeasible_and_isMinOn {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : MultiPrimal p d}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsMultiSaddlePoint θ X (eqDualCone m) A b xStar lamStar) :
    xStar ∈ multiEqFeasibleSet X A b ∧
      IsMinOn (multiObj θ) (multiEqFeasibleSet X A b) xStar := by
  obtain ⟨hxS, -, -, hdu⟩ := isMultiSaddlePoint_iff_blockwise_vi.mp hsaddle
  set r := multiResidual A b xStar
  have hr_nonpos : ⟪r, r⟫_ℝ ≤ 0 := by
    have h := hdu (lamStar - r) (mem_eqDualCone _)
    have hsub : (lamStar - r) - lamStar = -r := by abel
    rw [hsub, inner_neg_left] at h
    linarith
  have hr_zero : r = 0 := inner_self_eq_zero.mp (le_antisymm hr_nonpos real_inner_self_nonneg)
  have hfeas : xStar ∈ multiEqFeasibleSet X A b := ⟨hxS, sub_eq_zero.mp hr_zero⟩
  refine ⟨hfeas, fun x hx ↦ ?_⟩
  have hL := (isMultiSaddlePoint_iff.mp hsaddle).2.2.2 x hx.1
  have hrx : multiResidual A b x = 0 := sub_eq_zero.mpr hx.2
  simp only [multiLagrangian_def, hrx, inner_zero_right, sub_zero] at hL
  change multiObj θ xStar - ⟪lamStar, r⟫_ℝ ≤ multiObj θ x at hL
  rw [hr_zero, inner_zero_right, sub_zero] at hL
  exact hL

/-- Primal feasibility, complementary slackness, and global optimality of `xStar` on
`multiIneqFeasibleSet X A b` for any multi-block saddle point with respect to `ineqDualCone m`. -/
theorem IsMultiSaddlePoint.ineqFeasible_and_isMinOn {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : MultiPrimal p d}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsMultiSaddlePoint θ X (ineqDualCone m) A b xStar lamStar) :
    xStar ∈ multiIneqFeasibleSet X A b ∧
      ⟪lamStar, multiResidual A b xStar⟫_ℝ = 0 ∧
      IsMinOn (multiObj θ) (multiIneqFeasibleSet X A b) xStar := by
  obtain ⟨hxS, hlamS, -, hdu⟩ := isMultiSaddlePoint_iff_blockwise_vi.mp hsaddle
  set r := multiResidual A b xStar
  have hr_nonneg : ∀ j : Fin m, 0 ≤ r.ofLp j := by
    intro j
    let ej : EuclideanSpace ℝ (Fin m) := PiLp.single 2 j 1
    have hmem : lamStar + ej ∈ ineqDualCone m := by
      intro k
      have hk1 : 0 ≤ lamStar.ofLp k := hlamS k
      have hk2 : 0 ≤ ej.ofLp k := by
        simp only [ej, PiLp.single_apply]
        split_ifs <;> norm_num
      exact add_nonneg hk1 hk2
    have h := hdu (lamStar + ej) hmem
    have hsub : (lamStar + ej) - lamStar = ej := by abel
    rw [hsub] at h
    simpa [ej, PiLp.inner_apply, PiLp.single_apply] using h
  have hfeas : xStar ∈ multiIneqFeasibleSet X A b :=
    ⟨hxS, fun j ↦ sub_nonneg.mp (hr_nonneg j)⟩
  have hcs_le : ⟪lamStar, r⟫_ℝ ≤ 0 := by
    have h0 := hdu 0 (fun _ ↦ le_rfl)
    rw [zero_sub, inner_neg_left] at h0
    linarith
  have hcs_ge : 0 ≤ ⟪lamStar, r⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hr_nonneg j) (hlamS j)
  have hcs : ⟪lamStar, r⟫_ℝ = 0 := le_antisymm hcs_le hcs_ge
  refine ⟨hfeas, hcs, fun x hx ↦ ?_⟩
  have hL := (isMultiSaddlePoint_iff.mp hsaddle).2.2.2 x hx.1
  simp only [multiLagrangian_def] at hL
  have hrx_nn : 0 ≤ ⟪lamStar, multiResidual A b x⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hx.2 j)) (hlamS j)
  change multiObj θ xStar ≤ multiObj θ x
  have hcr : ⟪lamStar, multiResidual A b xStar⟫_ℝ = 0 := hcs
  linarith

/-- Compatibility of `ADMM.ergodicAvg` with `.fst` on `MultiPrimalDual p d m`. -/
@[simp, grind =]
theorem fst_ergodicAvg_multiPrimalDual {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (ω : ℕ → MultiPrimalDual p d m) (N : ℕ) :
    (ADMM.ergodicAvg ω N).fst = ADMM.ergodicAvg (fun k ↦ (ω k).fst) N :=
  ADMM.map_ergodicAvg (WithLp.fstₗ 2 ℝ _ _) ω N

/-- Compatibility of `ADMM.ergodicAvg` with `.snd` on `MultiPrimalDual p d m`. -/
@[simp, grind =]
theorem snd_ergodicAvg_multiPrimalDual {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (ω : ℕ → MultiPrimalDual p d m) (N : ℕ) :
    (ADMM.ergodicAvg ω N).snd = ADMM.ergodicAvg (fun k ↦ (ω k).snd) N :=
  ADMM.map_ergodicAvg (WithLp.sndₗ 2 ℝ _ _) ω N

/-- Block-coordinate compatibility of `ADMM.ergodicAvg` on `MultiPrimal p d`. -/
@[simp, grind =]
theorem ofLp_ergodicAvg_multiPrimal {p : ℕ} {d : Fin p → ℕ}
    (x : ℕ → MultiPrimal p d) (N : ℕ) (i : Fin p) :
    (ADMM.ergodicAvg x N).ofLp i = ADMM.ergodicAvg (fun k ↦ (x k).ofLp i) N := by
  let projLin : MultiPrimal p d →ₗ[ℝ] EuclideanSpace ℝ (Fin (d i)) :=
    (LinearMap.proj (R := ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (∀ j : Fin p, EuclideanSpace ℝ (Fin (d j)))).toLinearMap
  exact ADMM.map_ergodicAvg projLin x N

end MultiBlock

end Papers.arxiv_2305_03922
