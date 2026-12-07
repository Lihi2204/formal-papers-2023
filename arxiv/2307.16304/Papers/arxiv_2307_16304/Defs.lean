module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Veviurko, Wendelin Böhmer, Mathijs
   de Weerdt, "You Shall Pass: Dealing with the Zero-Gradient Problem in Predict and Optimize
   for Convex Optimization", arXiv:2307.16304 (v2), https://arxiv.org/abs/2307.16304. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Core Definitions for Predict and Optimize in Convex Optimization

This module formalizes the foundational definitions, standing regularity assumptions, Karush–Kuhn–
Tucker (KKT) conditions, gradient cones, quadratic programming (QP) approximations, and local
smoothing constructions from Grigorii Veviurko, Wendelin Böhmer, and Mathijs de Weerdt,
*You Shall Pass: Dealing with the Zero-Gradient Problem in Predict and Optimize for Convex
Optimization* (`arXiv:2307.16304v2`).

All definitions and basic structural properties are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16304.feasibleSet`: the convex inequality-constrained feasible region
  $\mathcal{C} = \{x \in \mathbb{R}^n \mid \forall i,\, g_i(x) \le 0\}$.
* `Papers.arxiv_2307_16304.IsInternalSolution`: optimality predicate for the internal problem
  $x^\ast(\hat{w}) \in \arg\max_{x \in \mathcal{C}} f(x, \hat{w})$.
* `Papers.arxiv_2307_16304.poLoss`: the empirical Predict-and-Optimize task loss $L(\theta)$ on a
  finite dataset $\mathcal{D}$.
* `Papers.arxiv_2307_16304.activeIndices`, `Papers.arxiv_2307_16304.constraintNormal`: the
  active constraint index set $I(x) = \{i \mid g_i(x) = 0\}$ and constraint normal vectors
  $n_i(x) = \nabla_x g_i(x)$.
* `Papers.arxiv_2307_16304.IsKKTMultiplier`, `Papers.arxiv_2307_16304.gradientCone`,
  `Papers.arxiv_2307_16304.gradientConeSpan`,
  `Papers.arxiv_2307_16304.HasStrictComplementarySlackness`: KKT multiplier conditions, the
  positive normal cone $G(x)$, its linear span
  $\mathcal{N}(x) = \mathrm{span}\{n_i \mid i \in I(x)\}$,
  and strict complementary slackness $\alpha_i > 0$ for all $i \in I(x)$.
* `Papers.arxiv_2307_16304.SatisfiesAssumption1`,
  `Papers.arxiv_2307_16304.SatisfiesAssumption2`,
  `Papers.arxiv_2307_16304.SatisfiesAssumption3`: the standing concavity, smoothness, convexity,
  and linear independence constraint qualification (LICQ) assumptions.
* `Papers.arxiv_2307_16304.qpObjective`, `Papers.arxiv_2307_16304.IsQPSolution`: the quadratic
  programming internal objective $f_{\mathrm{QP}}(x, \hat{w}) = -\|x - \hat{w}\|_2^2$ and its
  Euclidean projection solution predicate.
* `Papers.arxiv_2307_16304.smoothCenter`,
  `Papers.arxiv_2307_16304.localSmoothedFeasibleSet`,
  `Papers.arxiv_2307_16304.IsLocalSmoothedSolution`,
  `Papers.arxiv_2307_16304.localSmoothedSolution`,
  `Papers.arxiv_2307_16304.projDistPenalty`: the local smoothing ball
  $\mathcal{C}_r(\hat{x}, \hat{w})$, its closed-form projection solution $x^\ast_r(w)$, and the
  projection distance penalty $p(\hat{w}) = \alpha \|\hat{x} - \hat{w}\|_2^2$.

## Source correspondence

* Section 2.2: `feasibleSet`,
  `IsInternalSolution`, `poLoss`.
* Section 3 & Section 3.1 (Assumptions 3.1–3.3, Definition 3.4 `\label{def:zg-cone}`):
  `SatisfiesAssumption1`, `SatisfiesAssumption2`, `SatisfiesAssumption3`, `activeIndices`,
  `constraintNormal`, `IsKKTMultiplier`, `gradientCone`, `gradientConeSpan`,
  `HasStrictComplementarySlackness`.
* Section 3.2: `qpObjective`, `IsQPSolution`, `hasGradientAt_qpObjective`,
  `gradient_qpObjective`.
* Section 3.3 & Section 3.4 (Definition 3.10): `smoothCenter`,
  `localSmoothedFeasibleSet`, `IsLocalSmoothedSolution`, `localSmoothedSolution`,
  `projDistPenalty`.

## Formalization Notes

No mathematical discrepancies arise in the definitions of this module; see
`README.md#formalization-notes` for full details on sensitivity analysis and Jacobian statements
in subsequent modules.
-/

@[expose] public section

namespace Papers.arxiv_2307_16304

open Set Finset InnerProductSpace
open scoped Gradient RealInnerProductSpace

/-! ### Feasible Set and Internal Problem (Section 2.2 & Section 3) -/

/-- The inequality-constrained feasible set
$\mathcal{C} = \{x \in \mathbb{R}^n \mid \forall i \in \{1, \dots, l\},\, g_i(x) \le 0\}$
determined by a family of constraint functions $g_i : \mathbb{R}^n \to \mathbb{R}$. -/
def feasibleSet {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, g i x ≤ 0}

theorem feasibleSet_def {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) :
    feasibleSet g = {x | ∀ i, g i x ≤ 0} :=
  rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet g ↔ ∀ i, g i x ≤ 0 :=
  Iff.rfl

/-- A decision vector $x \in \mathbb{R}^n$ is an optimal solution of the internal optimization
problem $\arg\max_{y \in \mathcal{C}} f(y, \hat{w})$ for parameter prediction $\hat{w}$ if $x$ lies
in the feasible set $\mathcal{C}$ and maximizes $y \mapsto f(y, \hat{w})$ over $\mathcal{C}$. -/
def IsInternalSolution {n l : ℕ} {W : Type*} (f : EuclideanSpace ℝ (Fin n) → W → ℝ)
    (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (what : W) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ feasibleSet g ∧ ∀ y ∈ feasibleSet g, f y what ≤ f x what

theorem isInternalSolution_def {n l : ℕ} {W : Type*} (f : EuclideanSpace ℝ (Fin n) → W → ℝ)
    (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (what : W) (x : EuclideanSpace ℝ (Fin n)) :
    IsInternalSolution f g what x ↔
      x ∈ feasibleSet g ∧ ∀ y ∈ feasibleSet g, f y what ≤ f x what :=
  Iff.rfl

@[simp, grind =]
theorem isInternalSolution_iff {n l : ℕ} {W : Type*} {f : EuclideanSpace ℝ (Fin n) → W → ℝ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {what : W} {x : EuclideanSpace ℝ (Fin n)} :
    IsInternalSolution f g what x ↔
      x ∈ feasibleSet g ∧ ∀ y ∈ feasibleSet g, f y what ≤ f x what :=
  Iff.rfl

/-- Characterization of `IsInternalSolution` in terms of `IsMaxOn` on `feasibleSet g`. -/
theorem isInternalSolution_iff_isMaxOn {n l : ℕ} {W : Type*}
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (what : W) (x : EuclideanSpace ℝ (Fin n)) :
    IsInternalSolution f g what x ↔
      x ∈ feasibleSet g ∧ IsMaxOn (fun y ↦ f y what) (feasibleSet g) x :=
  Iff.rfl

/-- The empirical Predict-and-Optimize task performance loss
$L(\theta) = -\frac{1}{|\mathcal{D}|} \sum_{(o, w) \in \mathcal{D}} f(x^\ast(\phi_\theta(o)), w)$
evaluated on a finite dataset $\mathcal{D}$ for prediction model $\phi_\theta$ and decision map
$x^\ast$. -/
noncomputable def poLoss {n : ℕ} {Θ O W : Type*} (D : Finset (O × W))
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) (xStar : W → EuclideanSpace ℝ (Fin n))
    (φ : Θ → O → W) (θ : Θ) : ℝ :=
  -(1 / (D.card : ℝ)) * ∑ ow ∈ D, f (xStar (φ θ ow.1)) ow.2

theorem poLoss_def {n : ℕ} {Θ O W : Type*} (D : Finset (O × W))
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) (xStar : W → EuclideanSpace ℝ (Fin n))
    (φ : Θ → O → W) (θ : Θ) :
    poLoss D f xStar φ θ = -(1 / (D.card : ℝ)) * ∑ ow ∈ D, f (xStar (φ θ ow.1)) ow.2 :=
  rfl

@[simp, grind =]
theorem poLoss_apply {n : ℕ} {Θ O W : Type*} (D : Finset (O × W))
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) (xStar : W → EuclideanSpace ℝ (Fin n))
    (φ : Θ → O → W) (θ : Θ) :
    poLoss D f xStar φ θ = -(1 / (D.card : ℝ)) * ∑ ow ∈ D, f (xStar (φ θ ow.1)) ow.2 :=
  rfl

/-! ### Active Constraints, Normals, KKT Multipliers, and Gradient Cone (Section 3.1) -/

/-- The set of indices $I(x) = \{i \in \{1, \dots, l\} \mid g_i(x) = 0\}$ of constraints active
at a point $x \in \mathbb{R}^n$. -/
def activeIndices {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (Fin l) :=
  {i | g i x = 0}

theorem activeIndices_def {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeIndices g x = {i | g i x = 0} :=
  rfl

@[simp, grind =]
theorem mem_activeIndices_iff {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin l} :
    i ∈ activeIndices g x ↔ g i x = 0 :=
  Iff.rfl

/-- The outward normal vector $n_i(x) = \nabla_x g_i(x) \in \mathbb{R}^n$ of the $i$-th constraint
at $x \in \mathbb{R}^n$. -/
noncomputable def constraintNormal {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin l) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∇ (g i) x

theorem constraintNormal_def {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin l) (x : EuclideanSpace ℝ (Fin n)) :
    constraintNormal g i x = ∇ (g i) x :=
  rfl

@[simp, grind =]
theorem constraintNormal_apply {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin l) (x : EuclideanSpace ℝ (Fin n)) :
    constraintNormal g i x = ∇ (g i) x :=
  rfl

/-- The Karush–Kuhn–Tucker (KKT) multiplier predicate at decision $x \in \mathbb{R}^n$ and
parameter $\hat{w}$: $x$ is feasible ($g_i(x) \le 0$), the multipliers $\alpha_i \ge 0$ satisfy
complementary slackness $\alpha_i g_i(x) = 0$, and the internal objective gradient decomposes as
$\nabla_x f(x, \hat{w}) = \sum_{i=1}^l \alpha_i n_i(x)$. -/
def IsKKTMultiplier {n l : ℕ} {W : Type*} (f : EuclideanSpace ℝ (Fin n) → W → ℝ)
    (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (what : W)
    (α : Fin l → ℝ) : Prop :=
  x ∈ feasibleSet g ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, α i * g i x = 0) ∧
    ∇ (fun y ↦ f y what) x = ∑ i : Fin l, α i • constraintNormal g i x

theorem isKKTMultiplier_def {n l : ℕ} {W : Type*} (f : EuclideanSpace ℝ (Fin n) → W → ℝ)
    (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (what : W)
    (α : Fin l → ℝ) :
    IsKKTMultiplier f g x what α ↔
      x ∈ feasibleSet g ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, α i * g i x = 0) ∧
        ∇ (fun y ↦ f y what) x = ∑ i : Fin l, α i • constraintNormal g i x :=
  Iff.rfl

@[simp, grind =]
theorem isKKTMultiplier_iff {n l : ℕ} {W : Type*} {f : EuclideanSpace ℝ (Fin n) → W → ℝ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {what : W}
    {α : Fin l → ℝ} :
    IsKKTMultiplier f g x what α ↔
      x ∈ feasibleSet g ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, α i * g i x = 0) ∧
        ∇ (fun y ↦ f y what) x = ∑ i : Fin l, α i • constraintNormal g i x :=
  Iff.rfl

/-- Complementary slackness forces the KKT multiplier $\alpha_i$ of any inactive constraint
$i \notin I(x)$ to vanish. -/
theorem IsKKTMultiplier.eq_zero_of_not_mem_activeIndices {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {what : W} {α : Fin l → ℝ}
    (h : IsKKTMultiplier f g x what α) {i : Fin l} (hi : i ∉ activeIndices g x) :
    α i = 0 := by
  have hcs := h.2.2.1 i
  rw [mem_activeIndices_iff] at hi
  exact (mul_eq_zero.mp hcs).resolve_right hi

/-- The gradient cone $G(x) = \{\sum_{i \in I(x)} \alpha_i n_i(x) \mid \alpha_i \ge 0\}$ at a point
$x \in \mathbb{R}^n$, defined as the conical hull (nonnegative linear combinations) of the active
constraint normal vectors at $x$. -/
def gradientCone {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ α : Fin l → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, i ∉ activeIndices g x → α i = 0) ∧
    v = ∑ i : Fin l, α i • constraintNormal g i x}

theorem gradientCone_def {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradientCone g x =
      {v | ∃ α : Fin l → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, i ∉ activeIndices g x → α i = 0) ∧
        v = ∑ i : Fin l, α i • constraintNormal g i x} :=
  rfl

@[simp, grind =]
theorem mem_gradientCone_iff {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ gradientCone g x ↔
      ∃ α : Fin l → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, i ∉ activeIndices g x → α i = 0) ∧
        v = ∑ i : Fin l, α i • constraintNormal g i x :=
  Iff.rfl

/-- The zero vector belongs to the gradient cone $G(x)$ at every point $x$. -/
theorem zero_mem_gradientCone {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ gradientCone g x := by
  refine ⟨0, fun _ ↦ le_refl 0, fun _ _ ↦ rfl, ?_⟩
  simp

/-- The gradient cone $G(x)$ is a convex subset of $\mathbb{R}^n$. -/
theorem convex_gradientCone {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (gradientCone g x) := by
  rintro v₁ ⟨α₁, hα₁, hact₁, rfl⟩ v₂ ⟨α₂, hα₂, hact₂, rfl⟩ a b ha hb _
  refine ⟨fun i ↦ a * α₁ i + b * α₂ i, fun i ↦ add_nonneg (mul_nonneg ha (hα₁ i))
    (mul_nonneg hb (hα₂ i)), fun i hi ↦ by simp [hact₁ i hi, hact₂ i hi], ?_⟩
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- The linear subspace $\mathcal{N}(x) = \mathrm{span}_{\mathbb{R}}\{n_i(x) \mid i \in I(x)\}$
spanned by the active constraint normals at $x \in \mathbb{R}^n$. -/
noncomputable def gradientConeSpan {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.image (fun i : Fin l ↦ constraintNormal g i x) (activeIndices g x))

theorem gradientConeSpan_def {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradientConeSpan g x =
      Submodule.span ℝ (Set.image (fun i : Fin l ↦ constraintNormal g i x) (activeIndices g x)) :=
  rfl

/-- Every active constraint normal $n_i(x)$ ($i \in I(x)$) belongs to `gradientConeSpan g x`. -/
theorem constraintNormal_mem_gradientConeSpan {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin l}
    (hi : i ∈ activeIndices g x) :
    constraintNormal g i x ∈ gradientConeSpan g x :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- The gradient cone $G(x)$ is contained in its linear span $\mathcal{N}(x)$. -/
theorem gradientCone_subset_gradientConeSpan {n l : ℕ}
    (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradientCone g x ⊆ (gradientConeSpan g x : Set (EuclideanSpace ℝ (Fin n))) := by
  rintro v ⟨α, -, hact, rfl⟩
  change ∑ i : Fin l, α i • constraintNormal g i x ∈ gradientConeSpan g x
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : i ∈ activeIndices g x
  · exact Submodule.smul_mem _ (α i) (constraintNormal_mem_gradientConeSpan hi)
  · rw [hact i hi, zero_smul]
    exact Submodule.zero_mem _

/-- Strict complementary slackness at $(x, \hat{w})$ with multiplier vector $\alpha$: $\alpha$ is a
valid KKT multiplier vector and $\alpha_i > 0$ for every active constraint $i \in I(x)$. -/
def HasStrictComplementarySlackness {n l : ℕ} {W : Type*}
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (what : W) (α : Fin l → ℝ) : Prop :=
  IsKKTMultiplier f g x what α ∧ ∀ i ∈ activeIndices g x, 0 < α i

theorem hasStrictComplementarySlackness_def {n l : ℕ} {W : Type*}
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (what : W) (α : Fin l → ℝ) :
    HasStrictComplementarySlackness f g x what α ↔
      IsKKTMultiplier f g x what α ∧ ∀ i ∈ activeIndices g x, 0 < α i :=
  Iff.rfl

@[simp, grind =]
theorem hasStrictComplementarySlackness_iff {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {what : W} {α : Fin l → ℝ} :
    HasStrictComplementarySlackness f g x what α ↔
      IsKKTMultiplier f g x what α ∧ ∀ i ∈ activeIndices g x, 0 < α i :=
  Iff.rfl

/-! ### Standing Assumptions (Section 3) -/

/-- Standing regularity assumption on the objective in the decision variable: for every parameter
value $w$, the map $x \mapsto f(x, w)$ is concave on $\mathbb{R}^n$ and twice continuously
differentiable ($C^2$). -/
def SatisfiesAssumption1 {n : ℕ} {W : Type*} (f : EuclideanSpace ℝ (Fin n) → W → ℝ) : Prop :=
  ∀ w : W, ConcaveOn ℝ Set.univ (fun x ↦ f x w) ∧ ContDiff ℝ 2 (fun x ↦ f x w)

theorem satisfiesAssumption1_def {n : ℕ} {W : Type*}
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) :
    SatisfiesAssumption1 f ↔
      ∀ w : W, ConcaveOn ℝ Set.univ (fun x ↦ f x w) ∧ ContDiff ℝ 2 (fun x ↦ f x w) :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesAssumption1_iff {n : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} :
    SatisfiesAssumption1 f ↔
      ∀ w : W, ConcaveOn ℝ Set.univ (fun x ↦ f x w) ∧ ContDiff ℝ 2 (fun x ↦ f x w) :=
  Iff.rfl

/-- Standing regularity assumption on the constraint family $g_1, \dots, g_l$: each $g_i$ is convex
and differentiable on $\mathbb{R}^n$, and at every feasible point $x \in \mathcal{C}$ the gradients
$\{\nabla_x g_i(x) \mid i \in I(x)\}$ of the active constraints are linearly independent (LICQ). -/
def SatisfiesAssumption2 {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ i : Fin l, ConvexOn ℝ Set.univ (g i) ∧ Differentiable ℝ (g i)) ∧
    ∀ x ∈ feasibleSet g,
      LinearIndependent ℝ (fun i : activeIndices g x ↦ constraintNormal g i.1 x)

theorem satisfiesAssumption2_def {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesAssumption2 g ↔
      (∀ i : Fin l, ConvexOn ℝ Set.univ (g i) ∧ Differentiable ℝ (g i)) ∧
        ∀ x ∈ feasibleSet g,
          LinearIndependent ℝ (fun i : activeIndices g x ↦ constraintNormal g i.1 x) :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesAssumption2_iff {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} :
    SatisfiesAssumption2 g ↔
      (∀ i : Fin l, ConvexOn ℝ Set.univ (g i) ∧ Differentiable ℝ (g i)) ∧
        ∀ x ∈ feasibleSet g,
          LinearIndependent ℝ (fun i : activeIndices g x ↦ constraintNormal g i.1 x) :=
  Iff.rfl

/-- Under `SatisfiesAssumption2`, the feasible set
$\mathcal{C} = \{x \mid \forall i,\, g_i(x) \le 0\}$ is convex. -/
theorem convex_feasibleSet_of_assumption2 {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} (hg : SatisfiesAssumption2 g) :
    Convex ℝ (feasibleSet g) := by
  intro x hx y hy a b ha hb hab i
  calc
    g i (a • x + b • y) ≤ a • g i x + b • g i y :=
      (hg.1 i).1.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    _ ≤ a • (0 : ℝ) + b • (0 : ℝ) :=
      add_le_add (smul_le_smul_of_nonneg_left (hx i) ha)
        (smul_le_smul_of_nonneg_left (hy i) hb)
    _ = 0 := by simp

/-- Under `SatisfiesAssumption2`, the feasible set
$\mathcal{C} = \{x \mid \forall i,\, g_i(x) \le 0\}$ is closed. -/
theorem isClosed_feasibleSet_of_assumption2 {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} (hg : SatisfiesAssumption2 g) :
    IsClosed (feasibleSet g) := by
  have h_eq : feasibleSet g = ⋂ i : Fin l, {x | g i x ≤ 0} := by
    ext x
    simp [feasibleSet]
  rw [h_eq]
  exact isClosed_iInter fun i ↦ isClosed_le (hg.1 i).2.continuous continuous_const

/-- Standing regularity assumption on the objective in the parameter variable: for every decision
vector $x \in \mathbb{R}^n$, the map $w \mapsto f(x, w)$ is twice continuously differentiable
($C^2$). -/
def SatisfiesAssumption3 {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), ContDiff ℝ 2 (fun w ↦ f x w)

theorem satisfiesAssumption3_def {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) :
    SatisfiesAssumption3 f ↔ ∀ x : EuclideanSpace ℝ (Fin n), ContDiff ℝ 2 (fun w ↦ f x w) :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesAssumption3_iff {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} :
    SatisfiesAssumption3 f ↔ ∀ x : EuclideanSpace ℝ (Fin n), ContDiff ℝ 2 (fun w ↦ f x w) :=
  Iff.rfl

/-! ### Quadratic Programming Approximation & Local Smoothing (Sections 3.2, 3.3, 3.4) -/

/-- The quadratic programming internal objective
$f_{\mathrm{QP}}(x, \hat{w}) = -\|x - \hat{w}\|_2^2$. -/
noncomputable def qpObjective {n : ℕ} (x what : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -‖x - what‖ ^ 2

theorem qpObjective_def {n : ℕ} (x what : EuclideanSpace ℝ (Fin n)) :
    qpObjective x what = -‖x - what‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem qpObjective_apply {n : ℕ} (x what : EuclideanSpace ℝ (Fin n)) :
    qpObjective x what = -‖x - what‖ ^ 2 :=
  rfl

/-- The objective $y \mapsto f_{\mathrm{QP}}(y, \hat{w}) = -\|y - \hat{w}\|_2^2$ has gradient
$2 (\hat{w} - x)$ at every $x \in \mathbb{R}^n$. -/
theorem hasGradientAt_qpObjective {n : ℕ} (x what : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ qpObjective y what) ((2 : ℝ) • (what - x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - what)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const what
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - what‖ ^ 2)
      (2 • (innerSL ℝ (x - what)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    hsub.norm_sq
  have hneg := hnorm.neg
  refine hneg.congr_fderiv ?_
  ext v
  simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, toDual_apply_apply,
    real_inner_smul_left, inner_sub_left, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The gradient $\nabla_x f_{\mathrm{QP}}(x, \hat{w})$ equals $2 (\hat{w} - x)$. -/
theorem gradient_qpObjective {n : ℕ} (x what : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ qpObjective y what) x = (2 : ℝ) • (what - x) :=
  (hasGradientAt_qpObjective x what).gradient

/-- A point $x \in \mathbb{R}^n$ is an optimal solution of the QP internal problem
$x^\ast_{\mathrm{QP}}(\hat{w}) = \arg\max_{y \in \mathcal{C}} -\|y - \hat{w}\|_2^2$ if it solves
the internal problem with objective `qpObjective`. -/
def IsQPSolution {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (what x : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsInternalSolution qpObjective g what x

theorem isQPSolution_def {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (what x : EuclideanSpace ℝ (Fin n)) :
    IsQPSolution g what x ↔ IsInternalSolution qpObjective g what x :=
  Iff.rfl

@[simp, grind =]
theorem isQPSolution_iff {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {what x : EuclideanSpace ℝ (Fin n)} :
    IsQPSolution g what x ↔ IsInternalSolution qpObjective g what x :=
  Iff.rfl

/-- Solving the QP internal problem is equivalent to being the Euclidean nearest point
(minimum-norm projection) of $\hat{w}$ onto the feasible set $\mathcal{C}$. -/
theorem isQPSolution_iff_norm_sub_le {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (what x : EuclideanSpace ℝ (Fin n)) :
    IsQPSolution g what x ↔
      x ∈ feasibleSet g ∧ ∀ y ∈ feasibleSet g, ‖x - what‖ ≤ ‖y - what‖ := by
  simp only [IsQPSolution, IsInternalSolution, qpObjective, neg_le_neg_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]

/-- The center $c = \hat{x} - r \frac{\nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})}
{\|\nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})\|_2}$ of the local smoothed feasible ball
$\mathcal{C}_r(\hat{x}, \hat{w})$ of radius $r$. -/
noncomputable def smoothCenter {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  xhat - (r / ‖∇ (fun x ↦ qpObjective x what) xhat‖) • ∇ (fun x ↦ qpObjective x what) xhat

theorem smoothCenter_def {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    smoothCenter xhat what r =
      xhat - (r / ‖∇ (fun x ↦ qpObjective x what) xhat‖) • ∇ (fun x ↦ qpObjective x what) xhat :=
  rfl

@[simp, grind =]
theorem smoothCenter_apply {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    smoothCenter xhat what r =
      xhat - (r / ‖∇ (fun x ↦ qpObjective x what) xhat‖) • ∇ (fun x ↦ qpObjective x what) xhat :=
  rfl

/-- Explicit formula for `smoothCenter` after simplifying the positive scalar factor $2$ in
$\nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w}) = 2(\hat{w} - \hat{x})$. -/
theorem smoothCenter_eq_sub_smul_sub {n : ℕ} {xhat what : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (h : what ≠ xhat) :
    smoothCenter xhat what r = xhat - (r / ‖what - xhat‖) • (what - xhat) := by
  have hne : ‖what - xhat‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [smoothCenter_def, gradient_qpObjective, norm_smul, Real.norm_ofNat, smul_smul]
  congr 2
  field_simp [hne]

/-- The local smoothed feasible set
$\mathcal{C}_r(\hat{x}, \hat{w}) = \{y \in \mathbb{R}^n \mid \|y - c\|_2 \le r\}$,
a closed Euclidean ball of radius $r$ centered at
$c = \mathrm{smoothCenter}(\hat{x}, \hat{w}, r)$. -/
def localSmoothedFeasibleSet {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ‖y - smoothCenter xhat what r‖ ≤ r}

theorem localSmoothedFeasibleSet_def {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    localSmoothedFeasibleSet xhat what r = {y | ‖y - smoothCenter xhat what r‖ ≤ r} :=
  rfl

@[simp, grind =]
theorem mem_localSmoothedFeasibleSet_iff {n : ℕ} {xhat what : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ localSmoothedFeasibleSet xhat what r ↔ ‖y - smoothCenter xhat what r‖ ≤ r :=
  Iff.rfl

/-- The local smoothed feasible set $\mathcal{C}_r(\hat{x}, \hat{w})$ coincides with the metric
closed ball `Metric.closedBall (smoothCenter xhat what r) r`. -/
theorem localSmoothedFeasibleSet_eq_closedBall {n : ℕ}
    (xhat what : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    localSmoothedFeasibleSet xhat what r = Metric.closedBall (smoothCenter xhat what r) r := by
  ext y
  simp [localSmoothedFeasibleSet, dist_eq_norm]

/-- Optimality predicate for the local smoothed QP problem $P_r(\hat{x}, \hat{w})$ evaluated at a
target prediction vector $w \in \mathbb{R}^n$:
$x \in \arg\max_{y \in \mathcal{C}_r(\hat{x}, \hat{w})} f_{\mathrm{QP}}(y, w)$. -/
def IsLocalSmoothedSolution {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (w x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ localSmoothedFeasibleSet xhat what r ∧
    ∀ y ∈ localSmoothedFeasibleSet xhat what r, qpObjective y w ≤ qpObjective x w

theorem isLocalSmoothedSolution_def {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (w x : EuclideanSpace ℝ (Fin n)) :
    IsLocalSmoothedSolution xhat what r w x ↔
      x ∈ localSmoothedFeasibleSet xhat what r ∧
        ∀ y ∈ localSmoothedFeasibleSet xhat what r, qpObjective y w ≤ qpObjective x w :=
  Iff.rfl

@[simp, grind =]
theorem isLocalSmoothedSolution_iff {n : ℕ} {xhat what : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {w x : EuclideanSpace ℝ (Fin n)} :
    IsLocalSmoothedSolution xhat what r w x ↔
      x ∈ localSmoothedFeasibleSet xhat what r ∧
        ∀ y ∈ localSmoothedFeasibleSet xhat what r, qpObjective y w ≤ qpObjective x w :=
  Iff.rfl

/-- Explicit closed-form solution map $x^\ast_r(w)$ for the local smoothed problem
$P_r(\hat{x}, \hat{w})$, given by Euclidean projection onto the closed ball
$\mathcal{C}_r(\hat{x}, \hat{w})$ of radius $r > 0$ centered at
$c = \mathrm{smoothCenter}(\hat{x}, \hat{w}, r)$. -/
noncomputable def localSmoothedSolution {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if ‖w - smoothCenter xhat what r‖ ≤ r then w
  else smoothCenter xhat what r +
    (r / ‖w - smoothCenter xhat what r‖) • (w - smoothCenter xhat what r)

theorem localSmoothedSolution_def {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    localSmoothedSolution xhat what r w =
      if ‖w - smoothCenter xhat what r‖ ≤ r then w
      else smoothCenter xhat what r +
        (r / ‖w - smoothCenter xhat what r‖) • (w - smoothCenter xhat what r) :=
  rfl

/-- The projection distance regularization penalty $p(\hat{w}) = \alpha \|\hat{x} - \hat{w}\|_2^2$
with hyperparameter $\alpha \in \mathbb{R}$. -/
noncomputable def projDistPenalty {n : ℕ} (α : ℝ) (xhat what : EuclideanSpace ℝ (Fin n)) : ℝ :=
  α * ‖xhat - what‖ ^ 2

theorem projDistPenalty_def {n : ℕ} (α : ℝ) (xhat what : EuclideanSpace ℝ (Fin n)) :
    projDistPenalty α xhat what = α * ‖xhat - what‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem projDistPenalty_apply {n : ℕ} (α : ℝ) (xhat what : EuclideanSpace ℝ (Fin n)) :
    projDistPenalty α xhat what = α * ‖xhat - what‖ ^ 2 :=
  rfl

end Papers.arxiv_2307_16304
