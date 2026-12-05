module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Nozawa, Pierre-Louis Poirion, Akiko
   Takeda, "Randomized subspace gradient method for constrained optimization", arXiv:2307.03335,
   https://arxiv.org/abs/2307.03335, DOI: https://doi.org/10.1287/moor.2024.0664. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Probability.RandomMatrix.GaussianSubspace
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions, Standing Assumptions, and Key Lemma for RSG-LC and RSG-NC

Foundational definitions, canonical-carrier bridges, standing assumptions, compactness bounds,
and the Johnson–Lindenstrauss key lemma for the randomized subspace gradient methods RSG-LC and
RSG-NC of Nozawa, Poirion, and Takeda (`arXiv:2307.03335`).

## Main declarations

* `Papers.arxiv_2307_03335.posPartVec`, `stepNonpos`, `stepPos`, `stepNonposVec`, `stepPosVec`.
* `Papers.arxiv_2307_03335.feasibleSet`, `levelSet`, `activeSet`, `IsApproxKKT`,
  `toNonlinearProgram`, `isApproxKKT_zero_iff_isKKTPoint`, `liftMultiplier`.
* `Papers.arxiv_2307_03335.IsAffineConstraint`, `HasActiveLICQ`, `HasInteriorPoint`,
  `HasNonzeroBoundaryExtrema`, `exists_grad_bound_of_compact_levelSet`,
  `exists_constraint_grad_bound_of_compact_levelSet`, `exists_boundary_constants`.
* `Papers.arxiv_2307_03335.lemma_johnson`.

## Source correspondence

Read against `main.tex` (`arXiv:2307.03335`):
* Section 1, Eq.: `feasibleSet`, `toNonlinearProgram`.
* Section 2.1: `posPartVec`, `stepNonpos`, `stepPos`, `stepNonposVec`, `stepPosVec`.
* Section 2.2, Lemma 1: `lemma_johnson`.
* Section 3, Eq.: `activeSet`.
* Section 3.2, Assumptions 1–2:
  `TauCeti.HasLipschitzGrad`, `levelSet`, `HasActiveLICQ`, `IsAffineConstraint`.
* Section 3.4, Definition 1 (`\label{definite:epsilon kkt 1}`–`\label{definite:epsilon kkt 3}`):
  `IsApproxKKT`, `liftMultiplier`.
* Section 4.2, Assumptions 3–4: `HasInteriorPoint`, `HasNonzeroBoundaryExtrema`,
  `exists_constraint_grad_bound_of_compact_levelSet`, `exists_boundary_constants`.

## Formalization Notes

None in the definitions and Lemma 1; see
`README.md#formalization-notes` for discrepancies in later propositions and theorems.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2307_03335

/-! ### 1. Componentwise positive part and step functions -/

section VectorNotations

/-- Coordinatewise positive part `[a]_+` with entries `max 0 (a i)`. -/
def posPartVec {ι : Type*} (a : ι → ℝ) : ι → ℝ := fun i ↦ max 0 (a i)

/-- Definitional unfolding of `posPartVec`. -/
theorem posPartVec_def {ι : Type*} (a : ι → ℝ) :
    posPartVec a = fun i ↦ max 0 (a i) := by rfl

@[simp]
theorem posPartVec_apply {ι : Type*} (a : ι → ℝ) (i : ι) :
    posPartVec a i = max 0 (a i) := by rfl

/-- Indicator `χ_-(x)` of `(-∞, 0]`: equals `1` if `x ≤ 0` and `0` otherwise. -/
def stepNonpos (x : ℝ) : ℝ := if x ≤ 0 then 1 else 0

/-- Definitional unfolding of `stepNonpos`. -/
theorem stepNonpos_def (x : ℝ) : stepNonpos x = if x ≤ 0 then 1 else 0 := by rfl

/-- Indicator `χ_+(x)` of `(0, ∞)`: equals `1` if `0 < x` and `0` otherwise. -/
def stepPos (x : ℝ) : ℝ := if 0 < x then 1 else 0

/-- Definitional unfolding of `stepPos`. -/
theorem stepPos_def (x : ℝ) : stepPos x = if 0 < x then 1 else 0 := by rfl

/-- Coordinatewise non-positive step function `χ_-(a)`. -/
def stepNonposVec {ι : Type*} (a : ι → ℝ) : ι → ℝ := fun i ↦ stepNonpos (a i)

/-- Definitional unfolding of `stepNonposVec`. -/
theorem stepNonposVec_def {ι : Type*} (a : ι → ℝ) :
    stepNonposVec a = fun i ↦ stepNonpos (a i) := by rfl

@[simp]
theorem stepNonposVec_apply {ι : Type*} (a : ι → ℝ) (i : ι) :
    stepNonposVec a i = stepNonpos (a i) := by rfl

/-- Coordinatewise positive step function `χ_+(a)`. -/
def stepPosVec {ι : Type*} (a : ι → ℝ) : ι → ℝ := fun i ↦ stepPos (a i)

/-- Definitional unfolding of `stepPosVec`. -/
theorem stepPosVec_def {ι : Type*} (a : ι → ℝ) :
    stepPosVec a = fun i ↦ stepPos (a i) := by rfl

@[simp]
theorem stepPosVec_apply {ι : Type*} (a : ι → ℝ) (i : ι) :
    stepPosVec a i = stepPos (a i) := by rfl

/-- Every coordinate of `posPartVec a` is nonnegative. -/
theorem posPartVec_nonneg {ι : Type*} (a : ι → ℝ) (i : ι) :
    0 ≤ posPartVec a i := le_max_left 0 _

/-- `stepNonpos x` equals `1` when `x ≤ 0`. -/
theorem stepNonpos_of_nonpos {x : ℝ} (hx : x ≤ 0) : stepNonpos x = 1 := by simp [stepNonpos, hx]

/-- `stepNonpos x` equals `0` when `0 < x`. -/
theorem stepNonpos_of_pos {x : ℝ} (hx : 0 < x) : stepNonpos x = 0 := by
  simp [stepNonpos, not_le.mpr hx]

/-- `stepPos x` equals `1` when `0 < x`. -/
theorem stepPos_of_pos {x : ℝ} (hx : 0 < x) : stepPos x = 1 := by simp [stepPos, hx]

/-- `stepPos x` equals `0` when `x ≤ 0`. -/
theorem stepPos_of_nonpos {x : ℝ} (hx : x ≤ 0) : stepPos x = 0 := by
  simp [stepPos, not_lt.mpr hx]

/-- `‖[a]_+‖₂² ≤ ‖a‖₂²` for every finite-dimensional real vector `a`. -/
theorem norm_sq_posPartVec_le {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ‖WithLp.toLp 2 (posPartVec a)‖ ^ 2 ≤ ‖WithLp.toLp 2 a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, posPartVec_apply]
  rcases le_total 0 (a i) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _

/-- `‖[a]_+‖₂ ≤ ‖a‖₂` for every finite-dimensional real vector `a`. -/
theorem norm_posPartVec_le {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ‖WithLp.toLp 2 (posPartVec a)‖ ≤ ‖WithLp.toLp 2 a‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_posPartVec_le a)

/-- Exact identity `lam ⬝ᵥ [-lam]_+ = -‖[-lam]_+‖₂²`. -/
theorem dotProduct_posPartVec_neg {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    lam ⬝ᵥ posPartVec (-lam) = -‖WithLp.toLp 2 (posPartVec (-lam))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs, posPartVec_apply, Pi.neg_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total (lam i) 0 with h | h
  · rw [max_eq_right (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left (neg_nonpos.mpr h)]; ring

/-- If some entry satisfies `lam i ≤ -ε₂` with `0 ≤ ε₂`, then `ε₂ ^ 2 ≤ ‖[-lam]_+‖₂²`. -/
theorem sq_le_norm_sq_posPartVec_neg {ι : Type*} [Fintype ι] {lam : ι → ℝ} {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    {i₀ : ι} (hi₀ : lam i₀ ≤ -ε₂) :
    ε₂ ^ 2 ≤ ‖WithLp.toLp 2 (posPartVec (-lam))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ε₂ ^ 2 ≤ ‖WithLp.toLp 2 (posPartVec (-lam)) i₀‖ ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs, posPartVec_apply, Pi.neg_apply]
    have hle : ε₂ ≤ max 0 (-lam i₀) := le_trans (by linarith) (le_max_right 0 _)
    exact pow_le_pow_left₀ hε₂ hle 2
  exact hterm.trans (Finset.single_le_sum (f := fun i ↦ ‖WithLp.toLp 2 (posPartVec (-lam)) i‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))

end VectorNotations

/-! ### 2. Constrained problem, active sets, approximate KKT pairs, and assumptions -/

section ProblemAndAssumptions

variable {n m : ℕ}

/-- The feasible set `C = {x ∈ ℝ^n | ∀ i, g_i(x) ≤ 0}` of the inequality-constrained problem. -/
def feasibleSet (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, g i x ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    feasibleSet g = {x | ∀ i, g i x ≤ 0} := by rfl

@[simp]
theorem mem_feasibleSet_iff (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet g ↔ ∀ i, g i x ≤ 0 := by rfl

/-- The feasible sublevel set `{x ∈ C | f(x) ≤ f(x₀)}` starting from `x₀`. -/
def levelSet (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ feasibleSet g ∧ f x ≤ f x₀}

/-- Definitional unfolding of `levelSet`. -/
theorem levelSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    levelSet f g x₀ = {x | x ∈ feasibleSet g ∧ f x ≤ f x₀} := by rfl

@[simp]
theorem mem_levelSet_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    x ∈ levelSet f g x₀ ↔ (∀ i, g i x ≤ 0) ∧ f x ≤ f x₀ := by rfl

/-- Loose `ε₀`-active constraint index set `A(x) = {i | [-g_i(x)]_+ ≤ ε₀ ‖∇ g_i(x)‖}`. -/
def activeSet (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦ max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖

/-- Membership characterization for `activeSet`. -/
@[simp]
theorem mem_activeSet_iff (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    i ∈ activeSet g ε₀ x ↔ max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖ := by
  classical
  simp [activeSet]

/-- An `(ε₁, ε₂, ε₃)`-KKT pair `(x, η) ∈ ℝ^n × ℝ^m` (Definition 1). -/
def IsApproxKKT (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₁ ε₂ ε₃ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (η : Fin m → ℝ) : Prop :=
  ‖gradient f x + ∑ i : Fin m, η i • gradient (g i) x‖ ≤ ε₁ ∧
    (∀ i : Fin m, g i x ≤ 0) ∧
    (∀ i : Fin m, -ε₂ ≤ η i) ∧
    (∀ i : Fin m, |η i * g i x| ≤ ε₃)

/-- Definitional unfolding of `IsApproxKKT`. -/
theorem isApproxKKT_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₁ ε₂ ε₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (η : Fin m → ℝ) :
    IsApproxKKT f g ε₁ ε₂ ε₃ x η =
      (‖gradient f x + ∑ i : Fin m, η i • gradient (g i) x‖ ≤ ε₁ ∧
        (∀ i : Fin m, g i x ≤ 0) ∧
        (∀ i : Fin m, -ε₂ ≤ η i) ∧
        (∀ i : Fin m, |η i * g i x| ≤ ε₃)) := by rfl

@[simp]
theorem isApproxKKT_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₁ ε₂ ε₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (η : Fin m → ℝ) :
    IsApproxKKT f g ε₁ ε₂ ε₃ x η ↔
      ‖gradient f x + ∑ i : Fin m, η i • gradient (g i) x‖ ≤ ε₁ ∧
        (∀ i : Fin m, g i x ≤ 0) ∧
        (∀ i : Fin m, -ε₂ ≤ η i) ∧
        (∀ i : Fin m, |η i * g i x| ≤ ε₃) := by rfl

/-- Canonical `Optimization.NonlinearProgram` corresponding to `min f(x)` s.t. `g_i(x) ≤ 0`
(represented as `-g_i(x) ≥ 0`). -/
def toNonlinearProgram (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) Empty (Fin m) where
  obj := f
  eqCon := Empty.elim
  ineqCon := fun i x ↦ -g i x

/-- Exact equivalence between `(0, 0, 0)`-KKT pairs and canonical
`Optimization.NonlinearProgram.IsKKTPoint`. -/
theorem isApproxKKT_zero_iff_isKKTPoint (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (η : Fin m → ℝ) :
    IsApproxKKT f g 0 0 0 x η ↔ (toNonlinearProgram f g).IsKKTPoint x Empty.elim η := by
  rw [isApproxKKT_iff, Optimization.NonlinearProgram.isKKTPoint_iff_gradient]
  simp only [toNonlinearProgram, Optimization.NonlinearProgram.isFeasible_iff, neg_zero,
    norm_le_zero_iff, abs_nonpos_iff, mul_neg, neg_eq_zero, Finset.univ_eq_empty,
    Finset.sum_empty, sub_zero, neg_nonneg, IsEmpty.forall_iff, true_and]
  have hgrad : ∀ i : Fin m, gradient (fun y ↦ -g i y) x = -gradient (g i) x := fun i ↦ by
    change gradient (-g i) x = -gradient (g i) x
    simp only [gradient, fderiv_neg, map_neg]
  simp_rw [hgrad, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  tauto

/-- Zero-extension of an active-set multiplier `lam` on `activeSet g ε₀ x` to `Fin m → ℝ`. -/
def liftMultiplier (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ) :
    Fin m → ℝ := by
  classical
  exact fun i ↦ if hi : i ∈ activeSet g ε₀ x then lam ⟨i, hi⟩ else 0

/-- Evaluation of `liftMultiplier` on an active index. -/
@[simp]
theorem liftMultiplier_of_mem (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ)
    {i : Fin m} (hi : i ∈ activeSet g ε₀ x) :
    liftMultiplier g ε₀ x lam i = lam ⟨i, hi⟩ := by
  classical
  simp [liftMultiplier, hi]

/-- Evaluation of `liftMultiplier` on an inactive index. -/
@[simp]
theorem liftMultiplier_of_not_mem (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ)
    {i : Fin m} (hi : i ∉ activeSet g ε₀ x) :
    liftMultiplier g ε₀ x lam i = 0 := by
  classical
  simp [liftMultiplier, hi]

/-- Affine constraint predicate (`g_i(x) = ⟪a, x⟫ + b`), modeling linear inequality constraints. -/
def IsAffineConstraint (gi : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ), ∀ x, gi x = ⟪a, x⟫_ℝ + b

/-- Definitional unfolding of `IsAffineConstraint`. -/
theorem isAffineConstraint_def (gi : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAffineConstraint gi =
      ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ), ∀ x, gi x = ⟪a, x⟫_ℝ + b := by rfl

/-- Exact first-order identity `g_i(x + v) = g_i(x) + ⟪∇ g_i(x), v⟫_ℝ` for an affine constraint. -/
theorem IsAffineConstraint.apply_add_eq {gi : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAffineConstraint gi) (x v : EuclideanSpace ℝ (Fin n)) :
    gi (x + v) = gi x + ⟪gradient gi x, v⟫_ℝ := by
  obtain ⟨a, b, hab⟩ := h
  have hfderiv : HasFDerivAt gi (innerSL ℝ a) x := by
    have hfun : gi = fun y ↦ innerSL ℝ a y + b := funext hab
    rw [hfun]
    exact ((innerSL ℝ a).hasFDerivAt).add_const b
  have hgrad : gradient gi x = a := by
    rw [gradient, hfderiv.fderiv]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply a
  rw [hgrad, hab (x + v), hab x, inner_add_right]; ring

/-- Every affine constraint is `0`-smooth (`TauCeti.HasLipschitzGrad 0 gi (gradient gi)`). -/
theorem IsAffineConstraint.hasLipschitzGrad_zero {gi : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAffineConstraint gi) : TauCeti.HasLipschitzGrad 0 gi (gradient gi) := by
  obtain ⟨a, b, hab⟩ := h
  have hfderiv : ∀ x, HasFDerivAt gi (innerSL ℝ a) x := fun x ↦ by
    have hfun : gi = fun y ↦ innerSL ℝ a y + b := funext hab
    rw [hfun]
    exact ((innerSL ℝ a).hasFDerivAt).add_const b
  have hgrad : ∀ x, gradient gi x = a := fun x ↦ by
    rw [gradient, (hfderiv x).fderiv]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply a
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hgrad x]; exact hfderiv x
  · rw [hgrad x, hgrad y, sub_self, norm_zero, zero_mul]

/-- Assumption 2 (`\label{Assumption:MatRank}` / `\label{Assumption:existence of inverse}`):
the active constraint gradients at `x` are linearly independent and `|A(x)| < d`. -/
def HasActiveLICQ (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ) (d : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ (fun i : {i : Fin m // i ∈ activeSet g ε₀ x} ↦ gradient (g i.1) x) ∧
    (activeSet g ε₀ x).card < d

/-- Definitional unfolding of `HasActiveLICQ`. -/
theorem hasActiveLICQ_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ) (d : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasActiveLICQ g ε₀ d x =
      (LinearIndependent ℝ (fun i : {i : Fin m // i ∈ activeSet g ε₀ x} ↦ gradient (g i.1) x) ∧
        (activeSet g ε₀ x).card < d) := by rfl

@[simp]
theorem hasActiveLICQ_iff (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ) (d : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasActiveLICQ g ε₀ d x ↔
      LinearIndependent ℝ (fun i : {i : Fin m // i ∈ activeSet g ε₀ x} ↦ gradient (g i.1) x) ∧
        (activeSet g ε₀ x).card < d := by rfl

/-- Assumption 3(ii): existence of a strictly feasible interior
point `x` with `g_i(x) < 0` for all `i`. -/
def HasInteriorPoint (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, g i x < 0

/-- Definitional unfolding of `HasInteriorPoint`. -/
theorem hasInteriorPoint_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    HasInteriorPoint g = ∃ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, g i x < 0 := by rfl

/-- Assumption 4: on the feasible level set
`levelSet f g x₀`, near-boundary points satisfy `‖∇ g_i(x)‖ > 0` and away-from-boundary points
satisfy `g_i(x) < 0`. -/
def HasNonzeroBoundaryExtrema (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ε₀ : ℝ) : Prop :=
  (∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
      max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖ → 0 < ‖gradient (g i) x‖) ∧
    (∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
      ε₀ * ‖gradient (g i) x‖ ≤ max 0 (-g i x) → g i x < 0)

/-- Definitional unfolding of `HasNonzeroBoundaryExtrema`. -/
theorem hasNonzeroBoundaryExtrema_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ε₀ : ℝ) :
    HasNonzeroBoundaryExtrema f g x₀ ε₀ =
      ((∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
          max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖ → 0 < ‖gradient (g i) x‖) ∧
        (∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
          ε₀ * ‖gradient (g i) x‖ ≤ max 0 (-g i x) → g i x < 0)) := by rfl

/-- Compactness consequence (Section 3.2): `L`-smoothness and a compact feasible sublevel set
yield a positive uniform gradient upper bound `U_f > 0` on `levelSet f g x₀`. -/
theorem exists_grad_bound_of_compact_levelSet {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hcomp : IsCompact (levelSet f g x₀)) :
    ∃ Uf : ℝ, 0 < Uf ∧ ∀ x ∈ levelSet f g x₀, ‖gradient f x‖ ≤ Uf := by
  by_cases hne : (levelSet f g x₀).Nonempty
  · obtain ⟨x_max, _, hmax⟩ :=
      hcomp.exists_isMaxOn hne hf.continuous_grad.norm.continuousOn
    refine ⟨‖gradient f x_max‖ + 1, by positivity, fun x hx ↦ ?_⟩
    linarith [show ‖gradient f x‖ ≤ ‖gradient f x_max‖ from hmax hx]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun x hx ↦ absurd (hne ▸ hx) (Set.notMem_empty x)⟩

/-- Compactness consequence (Section 4.2): `L_g`-smooth constraints and a compact feasible sublevel
set yield a positive uniform constraint-gradient upper bound `U_g > 0` on `levelSet f g x₀`. -/
theorem exists_constraint_grad_bound_of_compact_levelSet {Lg : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hcomp : IsCompact (levelSet f g x₀)) :
    ∃ Ug : ℝ, 0 < Ug ∧ ∀ i : Fin m, ∀ x ∈ levelSet f g x₀, ‖gradient (g i) x‖ ≤ Ug := by
  have hi : ∀ i : Fin m, ∃ U : ℝ, 0 < U ∧
      ∀ x ∈ levelSet f g x₀, ‖gradient (g i) x‖ ≤ U := fun i ↦ by
    by_cases hne : (levelSet f g x₀).Nonempty
    · obtain ⟨x_max, _, hmax⟩ :=
        hcomp.exists_isMaxOn hne (hg i).continuous_grad.norm.continuousOn
      refine ⟨‖gradient (g i) x_max‖ + 1, by positivity, fun x hx ↦ ?_⟩
      linarith [show ‖gradient (g i) x‖ ≤ ‖gradient (g i) x_max‖ from hmax hx]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun x hx ↦ absurd (hne ▸ hx) (Set.notMem_empty x)⟩
  choose U hUpos hUle using hi
  refine ⟨1 + ∑ i : Fin m, U i, ?_, fun i x hx ↦ ?_⟩
  · have hsum : 0 ≤ ∑ i : Fin m, U i := Finset.sum_nonneg fun i _ ↦ (hUpos i).le
    linarith
  · have hle : U i ≤ ∑ j : Fin m, U j :=
      Finset.single_le_sum (fun j _ ↦ (hUpos j).le) (Finset.mem_univ i)
    linarith [hUle i x hx]

/-- Existence of positive `l_g^{ε₀} > 0` and negative `g_* ≤ u_g^{ε₀} < 0` uniform boundary
constants under compactness of `levelSet f g x₀`, `L_g`-smoothness, and Assumption 4. -/
theorem exists_boundary_constants {Lg ε₀ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hcomp : IsCompact (levelSet f g x₀))
    (hbdy : HasNonzeroBoundaryExtrema f g x₀ ε₀) :
    ∃ lg ug gStar : ℝ, 0 < lg ∧ ug < 0 ∧ gStar ≤ ug ∧
      (∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
        max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖ → lg ≤ ‖gradient (g i) x‖) ∧
      (∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
        ε₀ * ‖gradient (g i) x‖ ≤ max 0 (-g i x) → g i x ≤ ug) ∧
      (∀ i : Fin m, ∀ x ∈ levelSet f g x₀, gStar ≤ g i x) := by
  have hlg_i : ∀ i : Fin m, ∃ l : ℝ, 0 < l ∧ ∀ x ∈ levelSet f g x₀,
      max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖ → l ≤ ‖gradient (g i) x‖ := fun i ↦ by
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      levelSet f g x₀ ∩ {x | max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖}
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) |
        max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖} :=
      isClosed_le (continuous_const.max (hg i).continuous.neg)
        (continuous_const.mul (hg i).continuous_grad.norm)
    have hScomp : IsCompact S := hcomp.inter_right hclosed
    by_cases hne : S.Nonempty
    · obtain ⟨xm, hxm, hmin⟩ :=
        hScomp.exists_isMinOn hne (hg i).continuous_grad.norm.continuousOn
      exact ⟨‖gradient (g i) xm‖, hbdy.1 i xm hxm.1 hxm.2, fun x hx hact ↦ hmin ⟨hx, hact⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun x hx hact ↦
        absurd (hne ▸ (⟨hx, hact⟩ : x ∈ S)) (Set.notMem_empty x)⟩
  have hug_i : ∀ i : Fin m, ∃ u : ℝ, u < 0 ∧ ∀ x ∈ levelSet f g x₀,
      ε₀ * ‖gradient (g i) x‖ ≤ max 0 (-g i x) → g i x ≤ u := fun i ↦ by
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      levelSet f g x₀ ∩ {x | ε₀ * ‖gradient (g i) x‖ ≤ max 0 (-g i x)}
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) |
        ε₀ * ‖gradient (g i) x‖ ≤ max 0 (-g i x)} :=
      isClosed_le (continuous_const.mul (hg i).continuous_grad.norm)
        (continuous_const.max (hg i).continuous.neg)
    have hScomp : IsCompact S := hcomp.inter_right hclosed
    by_cases hne : S.Nonempty
    · obtain ⟨xm, hxm, hmax⟩ := hScomp.exists_isMaxOn hne (hg i).continuous.continuousOn
      exact ⟨g i xm, hbdy.2 i xm hxm.1 hxm.2, fun x hx hact ↦ hmax ⟨hx, hact⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨-1, by norm_num, fun x hx hact ↦
        absurd (hne ▸ (⟨hx, hact⟩ : x ∈ S)) (Set.notMem_empty x)⟩
  have hgStar_i : ∀ i : Fin m, ∃ s : ℝ, ∀ x ∈ levelSet f g x₀, s ≤ g i x := fun i ↦ by
    by_cases hne : (levelSet f g x₀).Nonempty
    · obtain ⟨xm, _, hmin⟩ := hcomp.exists_isMinOn hne (hg i).continuous.continuousOn
      exact ⟨g i xm, fun x hx ↦ hmin hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨-1, fun x hx ↦ absurd (hne ▸ hx) (Set.notMem_empty x)⟩
  choose l hl_pos hl_le using hlg_i
  choose u hu_neg hu_le using hug_i
  choose s hs_le using hgStar_i
  let lg : ℝ := (Finset.univ.image l ∪ {1}).min' (by simp)
  let ug : ℝ := (Finset.univ.image u ∪ {-1}).max' (by simp)
  let gStar : ℝ := (Finset.univ.image s ∪ {ug}).min' (by simp)
  refine ⟨lg, ug, gStar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    intro r hr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hr
    rcases hr with ⟨i, rfl⟩ | rfl
    · exact hl_pos i
    · norm_num
  · rw [Finset.max'_lt_iff]
    intro r hr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hr
    rcases hr with ⟨i, rfl⟩ | rfl
    · exact hu_neg i
    · norm_num
  · exact Finset.min'_le _ ug (by simp)
  · intro i x hx hact
    exact (Finset.min'_le _ (l i) (by simp)).trans (hl_le i x hx hact)
  · intro i x hx hact
    exact (hu_le i x hx hact).trans (Finset.le_max' _ (u i) (by simp))
  · intro i x hx
    exact (Finset.min'_le _ (s i) (by simp)).trans (hs_le i x hx)

end ProblemAndAssumptions

/-! ### 3. Key Lemma (Lemma 1) -/

section KeyLemma

/-- **Lemma 1**: for any standard Gaussian matrix `P ∈ ℝ^{d × n}`,
any vector `x ∈ ℝ^n`, and any `ε ∈ (0, 1)`, `(1 / d) ‖P x‖²` lies in `[(1 - ε) ‖x‖², (1 + ε) ‖x‖²]`
with probability at least `1 - 2 exp(-C₀ ε² d)` for the absolute constant `C₀ = 1 / 12`. -/
theorem lemma_johnson :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d n : ℕ) (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ},
      0 < ε → ε < 1 →
      1 - 2 * Real.exp (-C₀ * ε ^ 2 * (d : ℝ)) ≤
        (stdGaussianMatrix d n).real
          {P : Matrix (Fin d) (Fin n) ℝ |
            (1 - ε) * ‖x‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ∧
              (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2} :=
  ⟨ProbabilityTheory.johnsonConst, ProbabilityTheory.johnsonConst_pos, fun d _ x _ hε0 hε1 ↦
    ProbabilityTheory.measureReal_norm_sq_mulVec_stdGaussianMatrix_mem_Icc_ge d hε0 hε1 x⟩

end KeyLemma

end Papers.arxiv_2307_03335
