module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Angelia Nedić,
"Accelerating Distributed Nash Equilibrium Seeking", arXiv:2310.15384 (v1),
https://arxiv.org/abs/2310.15384. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity
public import PaperLib.Optimization.GameTheory.NormalMap

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Smooth Convex Games, Pseudo-Gradients, and Coordinatewise Lipschitz Regularity

This module formalizes the game-theoretic foundations of Section II of Tatiana Tatarenko and
Angelia Nedić, *"Accelerating Distributed Nash Equilibrium Seeking"* (`arXiv:2310.15384v1`),
for $n$-player non-cooperative cost-minimization games with scalar player action sets
$\Omega_i \subseteq \mathbb{R}$ and joint action space $\Omega = \prod_{i=1}^n \Omega_i \subseteq
\mathbb{R}^n$: unilateral partial derivatives (`partialDerivJ`) and the game pseudo-gradient
(`pseudoGradient`), smooth convex games (`IsConvexGame`) and Stampacchia variational inequality
equivalence, solution-anchored restricted strong monotonicity (`IsRestrictedStronglyMonotoneOn`,
`IsRestrictedStronglyMonotoneGame`) with equilibrium uniqueness and bounded-domain existence,
coordinatewise Lipschitz regularity (`IsCoordLipschitzGame`, `IsGlobalCoordLipschitzGame`) with
aggregate Lipschitz constant $L = \max_{i \in [n]} \sqrt{L_i^2 + L_{-i}^2}$ (`pseudoGradLipConst`)
and modulus bound $\mu \le L$, and the coupled quadratic witness `skewQuadraticCost`.

## Main declarations

- `GameTheory.partialDerivJ`, `GameTheory.hasDerivAt_partialDerivJ`,
  `GameTheory.pseudoGradient`, `GameTheory.inner_pseudoGradient_left`,
  `GameTheory.pseudoGradient_eq_costPseudoGradient`: unilateral partial derivatives and the
  Euclidean pseudo-gradient operator.
- `GameTheory.IsCostNashEquilibriumOn.mem`,
  `GameTheory.IsCostNashEquilibriumOn.mem_piLpStrategySet`,
  `GameTheory.IsCostNashEquilibriumOn.le`: feasibility and unilateral optimality projections for
  cost-minimization Nash equilibria.
- `GameTheory.IsConvexGame`,
  `GameTheory.isCostNashEquilibriumOn_iff_isVariationalInequalitySol`,
  `GameTheory.isCostNashEquilibriumOn_iff_forall_inner_nonneg`: smooth convex games and their
  variational inequality characterization.
- `GameTheory.IsRestrictedStronglyMonotoneOn`,
  `GameTheory.isRestrictedStronglyMonotoneOn_iff_isStarStronglyMonotoneAt`,
  `GameTheory.IsStronglyMonotoneOperatorOn.isRestrictedStronglyMonotoneOn`,
  `GameTheory.IsRestrictedStronglyMonotoneGame`,
  `GameTheory.eq_of_isCostNashEquilibriumOn`,
  `GameTheory.existsUnique_isCostNashEquilibriumOn`,
  `GameTheory.exists_isCostNashEquilibriumOn_of_isBounded`: restricted strong monotonicity,
  equilibrium uniqueness, and bounded-domain equilibrium existence.
- `GameTheory.otherCoords`, `GameTheory.sq_sub_add_norm_otherCoords_sub_sq`,
  `GameTheory.IsCoordLipschitzGame`, `GameTheory.IsGlobalCoordLipschitzGame`,
  `GameTheory.abs_partialDerivJ_sub_le`, `GameTheory.abs_partialDerivJ_sub_le_sqrt`,
  `GameTheory.IsCoordLipschitzGame.continuousOn_pseudoGradient`,
  `GameTheory.pseudoGradLipConst`, `GameTheory.mu_le_pseudoGradLipConst`,
  `GameTheory.pseudoGradLipConst_pos`: coordinatewise Lipschitz regularity and the aggregate
  Lipschitz constant $L = \max_{i \in [n]} \sqrt{L_i^2 + L_{-i}^2}$.
- `GameTheory.skewQuadraticCost`, `GameTheory.isConvexGame_Icc_skewQuadraticCost`,
  `GameTheory.isRestrictedStronglyMonotoneGame_Icc_skewQuadraticCost`,
  `GameTheory.isGlobalCoordLipschitzGame_skewQuadraticCost`: coupled two-player quadratic convex
  game witness.

## Source correspondence

Anchored to `root.tex` (`arXiv:2310.15384v1`):

- `\label{def:gamemapping}` (Notations line 226 and Definition 1, lines 267–271):
  `GameTheory.partialDerivJ`, `GameTheory.partialDerivJ_def`,
  `GameTheory.hasDerivAt_partialDerivJ`, `GameTheory.pseudoGradient`,
  `GameTheory.pseudoGradient_def`, `GameTheory.pseudoGradient_apply`,
  `GameTheory.inner_pseudoGradient_left`, `GameTheory.pseudoGradient_eq_costPseudoGradient`.
- `\label{def:NE}` (Definition 2, lines 277–280):
  `GameTheory.IsCostNashEquilibriumOn.mem`,
  `GameTheory.IsCostNashEquilibriumOn.mem_piLpStrategySet`,
  `GameTheory.IsCostNashEquilibriumOn.le` (extending `GameTheory.IsCostNashEquilibriumOn` from
  `PaperLib.Optimization.GameTheory.NormalMap`).
- `\label{assum:convex}` (Assumption 1, lines 262–265):
  `GameTheory.IsConvexGame`, `GameTheory.isConvexGame_def`, `GameTheory.isConvexGame_iff`,
  `GameTheory.IsConvexGame.isClosed`, `GameTheory.IsConvexGame.convex`,
  `GameTheory.IsConvexGame.convexOn`, `GameTheory.IsConvexGame.contDiff`,
  `GameTheory.IsConvexGame.differentiable`, `GameTheory.IsConvexGame.differentiableAt`,
  `GameTheory.IsConvexGame.isClosed_piLpStrategySet`,
  `GameTheory.IsConvexGame.convex_piLpStrategySet`.
- `\label{eq:NE}` (Eq. (1), lines 282–288):
  `GameTheory.isCostNashEquilibriumOn_iff_isVariationalInequalitySol`,
  `GameTheory.isCostNashEquilibriumOn_iff_forall_inner_nonneg`.
- `\label{assum:str_monotone}` (Notations lines 230–233, Assumption 2 lines 290–294, and
  uniqueness remark line 327):
  `GameTheory.IsRestrictedStronglyMonotoneOn`, `GameTheory.isRestrictedStronglyMonotoneOn_def`,
  `GameTheory.isRestrictedStronglyMonotoneOn_iff`,
  `GameTheory.isRestrictedStronglyMonotoneOn_iff_isStarStronglyMonotoneAt`,
  `GameTheory.IsStronglyMonotoneOperatorOn.isRestrictedStronglyMonotoneOn`,
  `GameTheory.IsRestrictedStronglyMonotoneOn.mono`,
  `GameTheory.IsRestrictedStronglyMonotoneGame`, `GameTheory.isRestrictedStronglyMonotoneGame_def`,
  `GameTheory.isRestrictedStronglyMonotoneGame_iff`,
  `GameTheory.IsRestrictedStronglyMonotoneGame.mu_pos`,
  `GameTheory.IsRestrictedStronglyMonotoneGame.isCostNashEquilibriumOn`,
  `GameTheory.IsRestrictedStronglyMonotoneGame.restrictedStrongMono`,
  `GameTheory.IsRestrictedStronglyMonotoneGame.mul_norm_sub_sq_le_inner`,
  `GameTheory.eq_of_isCostNashEquilibriumOn`,
  `GameTheory.existsUnique_isCostNashEquilibriumOn`,
  `GameTheory.exists_isCostNashEquilibriumOn_of_isBounded`.
- `\label{assum:Lipschitz}` (Assumption 3, lines 295–307, and Lemma 1 constant $L$, line 412):
  `GameTheory.otherCoords`, `GameTheory.otherCoords_def`, `GameTheory.otherCoords_apply`,
  `GameTheory.otherCoords_update_self`, `GameTheory.sq_sub_add_norm_otherCoords_sub_sq`,
  `GameTheory.IsCoordLipschitzGame`, `GameTheory.isCoordLipschitzGame_def`,
  `GameTheory.isCoordLipschitzGame_iff`, `GameTheory.IsCoordLipschitzGame.nonneg_self`,
  `GameTheory.IsCoordLipschitzGame.nonneg_opp`, `GameTheory.IsCoordLipschitzGame.lip_self`,
  `GameTheory.IsCoordLipschitzGame.lip_opp`, `GameTheory.IsCoordLipschitzGame.mono`,
  `GameTheory.IsGlobalCoordLipschitzGame`, `GameTheory.isGlobalCoordLipschitzGame_def`,
  `GameTheory.isGlobalCoordLipschitzGame_iff`,
  `GameTheory.IsGlobalCoordLipschitzGame.isCoordLipschitzGame`,
  `GameTheory.abs_partialDerivJ_sub_le`, `GameTheory.abs_partialDerivJ_sub_le_sqrt`,
  `GameTheory.IsCoordLipschitzGame.continuousOn_pseudoGradient`,
  `GameTheory.exists_isCostNashEquilibriumOn_of_isBounded_of_isCoordLipschitzGame`,
  `GameTheory.pseudoGradLipConst`, `GameTheory.pseudoGradLipConst_def`,
  `GameTheory.pseudoGradLipConst_nonneg`, `GameTheory.sqrt_sq_add_sq_le_pseudoGradLipConst`,
  `GameTheory.sq_add_sq_le_pseudoGradLipConst_sq`, `GameTheory.pseudoGradLipConst_le_iff`,
  `GameTheory.mu_le_pseudoGradLipConst`, `GameTheory.pseudoGradLipConst_pos`.

## Formalization notes

None.
-/

@[expose] public section

open GameTheory

namespace Papers.arxiv_2310_15384

/-! ### 1. Partial Derivatives and Game Pseudo-Gradient -/

section PseudoGradient

/-- Unilateral partial derivative $\nabla_i J_i(x) = \frac{\partial J_i(x_i, x_{-i})}{\partial x_i}$
of player $i$'s cost function $J_i : (\mathrm{Fin}\ n \to \mathbb{R}) \to \mathbb{R}$ with respect
to player $i$'s own scalar coordinate $x_i$. -/
noncomputable def partialDerivJ {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  deriv (fun y ↦ J i (Function.update x i y)) (x i)

/-- Definitional unfolding of `GameTheory.partialDerivJ`. -/
theorem partialDerivJ_def {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    partialDerivJ J i x = deriv (fun y ↦ J i (Function.update x i y)) (x i) :=
  rfl

/-- When player $i$'s unilateral cost slice $y \mapsto J_i(y, x_{-i})$ is differentiable at $x_i$,
it has derivative `partialDerivJ J i x` at $x_i$. -/
theorem hasDerivAt_partialDerivJ {n : ℕ} {J : Fin n → (Fin n → ℝ) → ℝ} {i : Fin n}
    {x : Fin n → ℝ} (hdiff : DifferentiableAt ℝ (fun y ↦ J i (Function.update x i y)) (x i)) :
    HasDerivAt (fun y ↦ J i (Function.update x i y)) (partialDerivJ J i x) (x i) :=
  hdiff.hasDerivAt

/-- The game pseudo-gradient $F(x) = [\nabla_1 J_1(x), \dots, \nabla_n J_n(x)]^\top$ in
`EuclideanSpace ℝ (Fin n)` assembling each player's own-action partial derivative. -/
noncomputable def pseudoGradient {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ partialDerivJ J i (WithLp.ofLp x))

/-- Definitional unfolding of `GameTheory.pseudoGradient`. -/
theorem pseudoGradient_def {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pseudoGradient J x = WithLp.toLp 2 (fun i ↦ partialDerivJ J i (WithLp.ofLp x)) :=
  rfl

@[simp, grind =]
theorem pseudoGradient_apply {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    pseudoGradient J x i = partialDerivJ J i (WithLp.ofLp x) :=
  rfl

/-- Euclidean inner product expansion of `pseudoGradient J x` against any vector
`z : EuclideanSpace ℝ (Fin n)`. -/
theorem inner_pseudoGradient_left {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (pseudoGradient J x) z = ∑ i, partialDerivJ J i (WithLp.ofLp x) * z i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pseudoGradient_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- On one-dimensional real action spaces, `pseudoGradient J` coincides pointwise with the general
Hilbert-space Riesz `costPseudoGradient J`. -/
theorem pseudoGradient_eq_costPseudoGradient {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pseudoGradient J x = costPseudoGradient J x := by
  ext i
  rw [pseudoGradient_apply, costPseudoGradient_apply, gradient_eq_deriv', partialDerivJ_def]

end PseudoGradient

/-! ### 2. Cost-Minimization Nash Equilibrium Projections -/

section CostNashProjections

variable {ι : Type*} {E : ι → Type*}

/-- Every coordinate $x_i$ of a cost-minimization Nash equilibrium belongs to player $i$'s feasible
action set $S_i$. -/
theorem IsCostNashEquilibriumOn.mem [DecidableEq ι] {S : ∀ i, Set (E i)}
    {f : ι → (∀ j, E j) → ℝ} {x : ∀ j, E j} (h : IsCostNashEquilibriumOn S f x) :
    ∀ i, x i ∈ S i :=
  h.1

/-- An $\ell^2$ joint action `x : PiLp 2 E` whose underlying coordinate map is a cost-minimization
Nash equilibrium on $S$ lies in `piLpStrategySet S`. -/
theorem IsCostNashEquilibriumOn.mem_piLpStrategySet [DecidableEq ι] {S : ∀ i, Set (E i)}
    {f : ι → (∀ j, E j) → ℝ} {x : PiLp 2 E}
    (h : IsCostNashEquilibriumOn S f (WithLp.ofLp x)) :
    x ∈ piLpStrategySet S :=
  h.1

/-- Unilateral cost-minimization optimality inequality at a cost Nash equilibrium against any
feasible deviation $y \in S_i$. -/
theorem IsCostNashEquilibriumOn.le [DecidableEq ι] {S : ∀ i, Set (E i)}
    {f : ι → (∀ j, E j) → ℝ} {x : ∀ j, E j} (h : IsCostNashEquilibriumOn S f x)
    {i : ι} {y : E i} (hy : y ∈ S i) :
    f i x ≤ f i (Function.update x i y) :=
  h.2 i y hy

end CostNashProjections

/-! ### 3. Smooth Convex Games and Variational Inequality Equivalence -/

section ConvexGame

/-- An $n$-player scalar-action game with feasible sets $\Omega : \mathrm{Fin}\ n \to
\mathrm{Set}\ \mathbb{R}$ and cost functions $J : \mathrm{Fin}\ n \to (\mathrm{Fin}\ n \to
\mathbb{R}) \to \mathbb{R}$ is a convex game if each $\Omega_i$ is closed and convex, and for each
player $i$ and joint action $x$ the unilateral slice $y \mapsto J_i(y, x_{-i})$ is convex on
$\Omega_i$ and continuously differentiable on $\mathbb{R}$. -/
def IsConvexGame {n : ℕ} (Ω : Fin n → Set ℝ) (J : Fin n → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ i, IsClosed (Ω i)) ∧
    (∀ i, Convex ℝ (Ω i)) ∧
    (∀ i (x : Fin n → ℝ), ConvexOn ℝ (Ω i) (fun y ↦ J i (Function.update x i y))) ∧
    (∀ i (x : Fin n → ℝ), ContDiff ℝ 1 (fun y ↦ J i (Function.update x i y)))

/-- Definitional unfolding of `GameTheory.IsConvexGame`. -/
theorem isConvexGame_def {n : ℕ} (Ω : Fin n → Set ℝ) (J : Fin n → (Fin n → ℝ) → ℝ) :
    IsConvexGame Ω J =
      ((∀ i, IsClosed (Ω i)) ∧
        (∀ i, Convex ℝ (Ω i)) ∧
        (∀ i (x : Fin n → ℝ), ConvexOn ℝ (Ω i) (fun y ↦ J i (Function.update x i y))) ∧
        (∀ i (x : Fin n → ℝ), ContDiff ℝ 1 (fun y ↦ J i (Function.update x i y)))) :=
  rfl

@[simp, grind =]
theorem isConvexGame_iff {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ} :
    IsConvexGame Ω J ↔
      (∀ i, IsClosed (Ω i)) ∧
        (∀ i, Convex ℝ (Ω i)) ∧
        (∀ i (x : Fin n → ℝ), ConvexOn ℝ (Ω i) (fun y ↦ J i (Function.update x i y))) ∧
        (∀ i (x : Fin n → ℝ), ContDiff ℝ 1 (fun y ↦ J i (Function.update x i y))) :=
  Iff.rfl

/-- Each player's feasible action set $\Omega_i$ in a convex game is closed. -/
theorem IsConvexGame.isClosed {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) : IsClosed (Ω i) :=
  h.1 i

/-- Each player's feasible action set $\Omega_i$ in a convex game is convex over $\mathbb{R}$. -/
theorem IsConvexGame.convex {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) : Convex ℝ (Ω i) :=
  h.2.1 i

/-- Each player's unilateral cost slice $y \mapsto J_i(y, x_{-i})$ in a convex game is convex on
$\Omega_i$. -/
theorem IsConvexGame.convexOn {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) (x : Fin n → ℝ) :
    ConvexOn ℝ (Ω i) (fun y ↦ J i (Function.update x i y)) :=
  h.2.2.1 i x

/-- Each player's unilateral cost slice $y \mapsto J_i(y, x_{-i})$ in a convex game is $C^1$ on
$\mathbb{R}$. -/
theorem IsConvexGame.contDiff {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) (x : Fin n → ℝ) :
    ContDiff ℝ 1 (fun y ↦ J i (Function.update x i y)) :=
  h.2.2.2 i x

/-- Each player's unilateral cost slice $y \mapsto J_i(y, x_{-i})$ in a convex game is everywhere
differentiable on $\mathbb{R}$. -/
theorem IsConvexGame.differentiable {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) (x : Fin n → ℝ) :
    Differentiable ℝ (fun y ↦ J i (Function.update x i y)) :=
  (h.contDiff i x).differentiable_one

/-- Differentiability of player $i$'s unilateral cost slice $w \mapsto J_i(w, x_{-i})$ at any
scalar point $y \in \mathbb{R}$ in a convex game. -/
theorem IsConvexGame.differentiableAt {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) (x : Fin n → ℝ) (y : ℝ) :
    DifferentiableAt ℝ (fun w ↦ J i (Function.update x i w)) y :=
  h.differentiable i x y

/-- The joint feasible set `piLpStrategySet Ω` of a convex game is closed in
`EuclideanSpace ℝ (Fin n)`. -/
theorem IsConvexGame.isClosed_piLpStrategySet {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} (h : IsConvexGame Ω J) :
    IsClosed (piLpStrategySet Ω) :=
  GameTheory.isClosed_piLpStrategySet h.isClosed

/-- The joint feasible set `piLpStrategySet Ω` of a convex game is convex in
`EuclideanSpace ℝ (Fin n)`. -/
theorem IsConvexGame.convex_piLpStrategySet {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} (h : IsConvexGame Ω J) :
    Convex ℝ (piLpStrategySet Ω) :=
  GameTheory.convex_piLpStrategySet h.convex

/-- **Variational inequality characterization of Nash equilibria in convex games**: under
`IsConvexGame Ω J`, a joint action `xStar : EuclideanSpace ℝ (Fin n)` is a cost-minimization Nash
equilibrium on $\Omega$ if and only if `xStar` solves the Stampacchia variational inequality for
`pseudoGradient J` over `piLpStrategySet Ω`. -/
theorem isCostNashEquilibriumOn_iff_isVariationalInequalitySol {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} (hconv : IsConvexGame Ω J)
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsCostNashEquilibriumOn Ω J (WithLp.ofLp xStar) ↔
      IsVariationalInequalitySol (piLpStrategySet Ω) (pseudoGradient J) xStar := by
  rw [isCostNashEquilibriumOn_iff_isQuasiNashEquilibriumOn_of_convexOn
      (fun i ↦ hconv.convexOn i (WithLp.ofLp xStar))
      (fun i ↦ hconv.differentiableAt i (WithLp.ofLp xStar) (xStar i)),
    isQuasiNashEquilibriumOn_iff,
    show costPseudoGradient J = pseudoGradient J from
      (funext (pseudoGradient_eq_costPseudoGradient J)).symm]

/-- Explicit inner-product variational characterization of cost Nash equilibria in a convex game:
`xStar` is a cost Nash equilibrium on $\Omega$ if and only if $x^* \in \Omega$ and
$\langle F(x^*), x - x^* \rangle \ge 0$ for every $x \in \Omega$. -/
theorem isCostNashEquilibriumOn_iff_forall_inner_nonneg {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} (hconv : IsConvexGame Ω J)
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsCostNashEquilibriumOn Ω J (WithLp.ofLp xStar) ↔
      xStar ∈ piLpStrategySet Ω ∧
        ∀ x ∈ piLpStrategySet Ω, 0 ≤ inner ℝ (pseudoGradient J xStar) (x - xStar) :=
  (isCostNashEquilibriumOn_iff_isVariationalInequalitySol hconv).trans
    isVariationalInequalitySol_iff

end ConvexGame

/-! ### 4. Restricted Strong Monotonicity, Uniqueness, and Bounded Existence -/

section RestrictedStrongMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator `g : E → E` on a real inner product space is restricted strongly monotone with
respect to an anchor `uStar : E` on `Q : Set E` with constant `μ : ℝ` if
$\langle g(u) - g(u^*), u - u^* \rangle \ge \mu \|u - u^*\|^2$ for all $u \in Q$. -/
def IsRestrictedStronglyMonotoneOn (Q : Set E) (μ : ℝ) (uStar : E) (g : E → E) : Prop :=
  ∀ u ∈ Q, μ * ‖u - uStar‖ ^ 2 ≤ inner ℝ (g u - g uStar) (u - uStar)

/-- Definitional unfolding of `GameTheory.IsRestrictedStronglyMonotoneOn`. -/
theorem isRestrictedStronglyMonotoneOn_def (Q : Set E) (μ : ℝ) (uStar : E) (g : E → E) :
    IsRestrictedStronglyMonotoneOn Q μ uStar g =
      (∀ u ∈ Q, μ * ‖u - uStar‖ ^ 2 ≤ inner ℝ (g u - g uStar) (u - uStar)) :=
  rfl

@[simp, grind =]
theorem isRestrictedStronglyMonotoneOn_iff {Q : Set E} {μ : ℝ} {uStar : E} {g : E → E} :
    IsRestrictedStronglyMonotoneOn Q μ uStar g ↔
      ∀ u ∈ Q, μ * ‖u - uStar‖ ^ 2 ≤ inner ℝ (g u - g uStar) (u - uStar) :=
  Iff.rfl

/-- Restricted strong monotonicity on `Q` with respect to `uStar` is equivalent to `1`-star strong
monotonicity (`GameTheory.IsStarStronglyMonotoneAt` at exponent $\sigma = 1$). -/
theorem isRestrictedStronglyMonotoneOn_iff_isStarStronglyMonotoneAt {Q : Set E} {μ : ℝ}
    {uStar : E} {g : E → E} :
    IsRestrictedStronglyMonotoneOn Q μ uStar g ↔ IsStarStronglyMonotoneAt Q μ 1 uStar g :=
  isStarStronglyMonotoneAt_one_iff.symm

/-- Every `μ`-strongly monotone operator on `Q` is restricted strongly monotone on `Q` with respect
to any anchor `uStar ∈ Q`. -/
theorem IsStronglyMonotoneOperatorOn.isRestrictedStronglyMonotoneOn {Q : Set E} {μ : ℝ}
    {g : E → E} (h : IsStronglyMonotoneOperatorOn Q μ g) {uStar : E} (huStar : uStar ∈ Q) :
    IsRestrictedStronglyMonotoneOn Q μ uStar g :=
  isRestrictedStronglyMonotoneOn_iff_isStarStronglyMonotoneAt.mpr
    (h.isStarStronglyMonotoneAt huStar)

/-- Restricted strong monotonicity is hereditary under passing to subsets of `Q`. -/
theorem IsRestrictedStronglyMonotoneOn.mono {Q₁ Q₂ : Set E} {μ : ℝ} {uStar : E} {g : E → E}
    (h : IsRestrictedStronglyMonotoneOn Q₂ μ uStar g) (hsub : Q₁ ⊆ Q₂) :
    IsRestrictedStronglyMonotoneOn Q₁ μ uStar g :=
  fun u hu ↦ h u (hsub hu)

end RestrictedStrongMonotonicity

section RestrictedStronglyMonotoneGame

/-- A game $(\Omega, J)$ is restricted strongly monotone at a Nash equilibrium `xStar` with modulus
`μ` if $\mu > 0$, `xStar` is a cost-minimization Nash equilibrium on $\Omega$, and the
pseudo-gradient `pseudoGradient J` is restricted strongly monotone with respect to `xStar` across
the entire ambient space $\mathbb{R}^n$. -/
def IsRestrictedStronglyMonotoneGame {n : ℕ} (Ω : Fin n → Set ℝ)
    (J : Fin n → (Fin n → ℝ) → ℝ) (μ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < μ ∧
    IsCostNashEquilibriumOn Ω J (WithLp.ofLp xStar) ∧
    IsRestrictedStronglyMonotoneOn Set.univ μ xStar (pseudoGradient J)

/-- Definitional unfolding of `GameTheory.IsRestrictedStronglyMonotoneGame`. -/
theorem isRestrictedStronglyMonotoneGame_def {n : ℕ} (Ω : Fin n → Set ℝ)
    (J : Fin n → (Fin n → ℝ) → ℝ) (μ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsRestrictedStronglyMonotoneGame Ω J μ xStar =
      (0 < μ ∧
        IsCostNashEquilibriumOn Ω J (WithLp.ofLp xStar) ∧
        IsRestrictedStronglyMonotoneOn Set.univ μ xStar (pseudoGradient J)) :=
  rfl

@[simp, grind =]
theorem isRestrictedStronglyMonotoneGame_iff {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    IsRestrictedStronglyMonotoneGame Ω J μ xStar ↔
      0 < μ ∧
        IsCostNashEquilibriumOn Ω J (WithLp.ofLp xStar) ∧
        IsRestrictedStronglyMonotoneOn Set.univ μ xStar (pseudoGradient J) :=
  Iff.rfl

/-- Positivity of the restricted strong monotonicity constant $\mu > 0$. -/
theorem IsRestrictedStronglyMonotoneGame.mu_pos {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsRestrictedStronglyMonotoneGame Ω J μ xStar) : 0 < μ :=
  h.1

/-- The anchor `xStar` of a restricted strongly monotone game is a cost-minimization Nash
equilibrium on $\Omega$. -/
theorem IsRestrictedStronglyMonotoneGame.isCostNashEquilibriumOn {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsRestrictedStronglyMonotoneGame Ω J μ xStar) :
    IsCostNashEquilibriumOn Ω J (WithLp.ofLp xStar) :=
  h.2.1

/-- Global restricted strong monotonicity of `pseudoGradient J` with respect to `xStar`. -/
theorem IsRestrictedStronglyMonotoneGame.restrictedStrongMono {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsRestrictedStronglyMonotoneGame Ω J μ xStar) :
    IsRestrictedStronglyMonotoneOn Set.univ μ xStar (pseudoGradient J) :=
  h.2.2

/-- Pointwise quadratic lower bound $\mu \|x - x^*\|^2 \le \langle F(x) - F(x^*), x - x^* \rangle$
for every $x \in \mathbb{R}^n$ in a restricted strongly monotone game. -/
theorem IsRestrictedStronglyMonotoneGame.mul_norm_sub_sq_le_inner {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsRestrictedStronglyMonotoneGame Ω J μ xStar) (x : EuclideanSpace ℝ (Fin n)) :
    μ * ‖x - xStar‖ ^ 2 ≤ inner ℝ (pseudoGradient J x - pseudoGradient J xStar) (x - xStar) :=
  h.restrictedStrongMono x (Set.mem_univ x)

/-- **Uniqueness of Nash equilibrium under convexity and restricted strong monotonicity**: in a
convex game that is restricted strongly monotone with respect to `xStar`, every cost-minimization
Nash equilibrium `y` equals `xStar`. -/
theorem eq_of_isCostNashEquilibriumOn {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar y : EuclideanSpace ℝ (Fin n)}
    (hconv : IsConvexGame Ω J) (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hy : IsCostNashEquilibriumOn Ω J (WithLp.ofLp y)) :
    y = xStar := by
  have hxStar_vi : IsVariationalInequalitySol (piLpStrategySet Ω) (pseudoGradient J) xStar :=
    (isCostNashEquilibriumOn_iff_isVariationalInequalitySol hconv).mp hrsm.isCostNashEquilibriumOn
  have hy_vi : IsVariationalInequalitySol (piLpStrategySet Ω) (pseudoGradient J) y :=
    (isCostNashEquilibriumOn_iff_isVariationalInequalitySol hconv).mp hy
  have hstar : IsStarStronglyMonotoneAt (piLpStrategySet Ω) μ 1 xStar (pseudoGradient J) :=
    (isRestrictedStronglyMonotoneOn_iff_isStarStronglyMonotoneAt.mp hrsm.restrictedStrongMono).mono
      (Set.subset_univ _)
  exact eq_of_isVariationalInequalitySol_of_isStarStronglyMonotoneAt hxStar_vi hstar hrsm.mu_pos
    hy_vi

/-- Unique existence of the cost-minimization Nash equilibrium in a convex game satisfying
`IsRestrictedStronglyMonotoneGame`. -/
theorem existsUnique_isCostNashEquilibriumOn {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hconv : IsConvexGame Ω J) (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar) :
    ∃! x : EuclideanSpace ℝ (Fin n), IsCostNashEquilibriumOn Ω J (WithLp.ofLp x) :=
  ⟨xStar, hrsm.isCostNashEquilibriumOn, fun _ hy ↦ eq_of_isCostNashEquilibriumOn hconv hrsm hy⟩

/-- **Existence of a cost-minimization Nash equilibrium on bounded action sets**: if $(\Omega, J)$
is a convex game whose feasible sets $\Omega_i$ are nonempty and bounded and whose pseudo-gradient
is continuous on `piLpStrategySet Ω`, then $(\Omega, J)$ admits at least one cost-minimization Nash
equilibrium. -/
theorem exists_isCostNashEquilibriumOn_of_isBounded {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} (hconv : IsConvexGame Ω J)
    (hne : ∀ i, (Ω i).Nonempty) (hbdd : ∀ i, Bornology.IsBounded (Ω i))
    (hcont : ContinuousOn (pseudoGradient J) (piLpStrategySet Ω)) :
    ∃ xStar : EuclideanSpace ℝ (Fin n), IsCostNashEquilibriumOn Ω J (WithLp.ofLp xStar) := by
  have hcomp : ∀ i, IsCompact (Ω i) :=
    fun i ↦ Metric.isCompact_of_isClosed_isBounded (hconv.isClosed i) (hbdd i)
  obtain ⟨xStar, hxStar⟩ := exists_isVariationalInequalitySol_of_compact_convex
    (nonempty_piLpStrategySet hne) (isCompact_piLpStrategySet hcomp)
    hconv.convex_piLpStrategySet hcont
  exact ⟨xStar, (isCostNashEquilibriumOn_iff_isVariationalInequalitySol hconv).mpr hxStar⟩

end RestrictedStronglyMonotoneGame

/-! ### 5. Coordinatewise Lipschitz Continuity and Aggregate Constant $L$ -/

section CoordLipschitz

/-- Restriction $x_{-i} \in \mathbb{R}^{n-1}$ of a joint action $x : \mathrm{Fin}\ n \to \mathbb{R}$
to the Euclidean space indexed by all players $j \ne i$. -/
def otherCoords {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    EuclideanSpace ℝ {j : Fin n // j ≠ i} :=
  WithLp.toLp 2 (fun j ↦ x j.1)

/-- Definitional unfolding of `GameTheory.otherCoords`. -/
theorem otherCoords_def {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    otherCoords i x = WithLp.toLp 2 (fun j ↦ x j.1) :=
  rfl

@[simp, grind =]
theorem otherCoords_apply {n : ℕ} (i : Fin n) (x : Fin n → ℝ) (j : {j : Fin n // j ≠ i}) :
    otherCoords i x j = x j.1 :=
  rfl

/-- Updating player $i$'s own coordinate leaves `otherCoords i` unchanged. -/
@[simp]
theorem otherCoords_update_self {n : ℕ} (i : Fin n) (x : Fin n → ℝ) (u : ℝ) :
    otherCoords i (Function.update x i u) = otherCoords i x := by
  ext j
  simp [Function.update_of_ne j.2]

/-- Orthogonal coordinate decomposition of squared Euclidean differences into player $i$'s own
coordinate $(x_i - y_i)^2$ and the opponent vector norm $\|x_{-i} - y_{-i}\|^2$. -/
theorem sq_sub_add_norm_otherCoords_sub_sq {n : ℕ} (i : Fin n) (x y : Fin n → ℝ) :
    (x i - y i) ^ 2 + ‖otherCoords i x - otherCoords i y‖ ^ 2 =
      ∑ j : Fin n, (x j - y j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsub : (∑ j : {j : Fin n // j ≠ i}, (otherCoords i x - otherCoords i y).ofLp j ^ 2) =
      ∑ j ∈ Finset.univ.erase i, (x j - y j) ^ 2 :=
    (Finset.sum_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i)
      (fun j ↦ by simp [Finset.mem_erase]) (fun j ↦ (x j - y j) ^ 2)).symm
  rw [hsub, Finset.add_sum_erase Finset.univ (fun j ↦ (x j - y j) ^ 2) (Finset.mem_univ i)]

/-- Coordinatewise Lipschitz regularity of each player's own-action partial derivative
$\nabla_i J_i(x_i, x_{-i})$: Lipschitz with constant $L_i \ge 0$ in $x_i \in \Omega_i$ for fixed
$x_{-i}$, and Lipschitz with constant $L_{-i} \ge 0$ in $x_{-i} \in \mathbb{R}^{n-1}$ for fixed
$x_i \in \Omega_i$. -/
def IsCoordLipschitzGame {n : ℕ} (Ω : Fin n → Set ℝ) (J : Fin n → (Fin n → ℝ) → ℝ)
    (L_self L_opp : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ L_self i) ∧
    (∀ i, 0 ≤ L_opp i) ∧
    (∀ i (x : Fin n → ℝ), ∀ u ∈ Ω i, ∀ v ∈ Ω i,
      |partialDerivJ J i (Function.update x i u) - partialDerivJ J i (Function.update x i v)| ≤
        L_self i * |u - v|) ∧
    (∀ i (x y : Fin n → ℝ), x i ∈ Ω i →
      |partialDerivJ J i x - partialDerivJ J i (Function.update y i (x i))| ≤
        L_opp i * ‖otherCoords i x - otherCoords i y‖)

/-- Definitional unfolding of `GameTheory.IsCoordLipschitzGame`. -/
theorem isCoordLipschitzGame_def {n : ℕ} (Ω : Fin n → Set ℝ) (J : Fin n → (Fin n → ℝ) → ℝ)
    (L_self L_opp : Fin n → ℝ) :
    IsCoordLipschitzGame Ω J L_self L_opp =
      ((∀ i, 0 ≤ L_self i) ∧
        (∀ i, 0 ≤ L_opp i) ∧
        (∀ i (x : Fin n → ℝ), ∀ u ∈ Ω i, ∀ v ∈ Ω i,
          |partialDerivJ J i (Function.update x i u) -
              partialDerivJ J i (Function.update x i v)| ≤
            L_self i * |u - v|) ∧
        (∀ i (x y : Fin n → ℝ), x i ∈ Ω i →
          |partialDerivJ J i x - partialDerivJ J i (Function.update y i (x i))| ≤
            L_opp i * ‖otherCoords i x - otherCoords i y‖)) :=
  rfl

@[simp, grind =]
theorem isCoordLipschitzGame_iff {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_self L_opp : Fin n → ℝ} :
    IsCoordLipschitzGame Ω J L_self L_opp ↔
      (∀ i, 0 ≤ L_self i) ∧
        (∀ i, 0 ≤ L_opp i) ∧
        (∀ i (x : Fin n → ℝ), ∀ u ∈ Ω i, ∀ v ∈ Ω i,
          |partialDerivJ J i (Function.update x i u) -
              partialDerivJ J i (Function.update x i v)| ≤
            L_self i * |u - v|) ∧
        (∀ i (x y : Fin n → ℝ), x i ∈ Ω i →
          |partialDerivJ J i x - partialDerivJ J i (Function.update y i (x i))| ≤
            L_opp i * ‖otherCoords i x - otherCoords i y‖) :=
  Iff.rfl

/-- Nonnegativity $0 \le L_i$ of player $i$'s own-coordinate Lipschitz constant. -/
theorem IsCoordLipschitzGame.nonneg_self {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_self L_opp : Fin n → ℝ}
    (h : IsCoordLipschitzGame Ω J L_self L_opp) (i : Fin n) : 0 ≤ L_self i :=
  h.1 i

/-- Nonnegativity $0 \le L_{-i}$ of player $i$'s opponent-coordinate Lipschitz constant. -/
theorem IsCoordLipschitzGame.nonneg_opp {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_self L_opp : Fin n → ℝ}
    (h : IsCoordLipschitzGame Ω J L_self L_opp) (i : Fin n) : 0 ≤ L_opp i :=
  h.2.1 i

/-- Own-coordinate Lipschitz bound $|\nabla_i J_i(u, x_{-i}) - \nabla_i J_i(v, x_{-i})| \le
L_i |u - v|$ for $u, v \in \Omega_i$. -/
theorem IsCoordLipschitzGame.lip_self {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_self L_opp : Fin n → ℝ}
    (h : IsCoordLipschitzGame Ω J L_self L_opp) (i : Fin n) (x : Fin n → ℝ) {u v : ℝ}
    (hu : u ∈ Ω i) (hv : v ∈ Ω i) :
    |partialDerivJ J i (Function.update x i u) - partialDerivJ J i (Function.update x i v)| ≤
      L_self i * |u - v| :=
  h.2.2.1 i x u hu v hv

/-- Opponent-coordinate Lipschitz bound $|\nabla_i J_i(x_i, x_{-i}) - \nabla_i J_i(x_i, y_{-i})|
\le L_{-i} \|x_{-i} - y_{-i}\|$ for $x_i \in \Omega_i$. -/
theorem IsCoordLipschitzGame.lip_opp {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_self L_opp : Fin n → ℝ}
    (h : IsCoordLipschitzGame Ω J L_self L_opp) (i : Fin n) (x y : Fin n → ℝ) (hx : x i ∈ Ω i) :
    |partialDerivJ J i x - partialDerivJ J i (Function.update y i (x i))| ≤
      L_opp i * ‖otherCoords i x - otherCoords i y‖ :=
  h.2.2.2 i x y hx

/-- `IsCoordLipschitzGame` is hereditary under shrinking the feasible action sets $\Omega_i$. -/
theorem IsCoordLipschitzGame.mono {n : ℕ} {Ω₁ Ω₂ : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_self L_opp : Fin n → ℝ}
    (h : IsCoordLipschitzGame Ω₂ J L_self L_opp) (hsub : ∀ i, Ω₁ i ⊆ Ω₂ i) :
    IsCoordLipschitzGame Ω₁ J L_self L_opp :=
  ⟨h.nonneg_self, h.nonneg_opp,
    fun i x u hu v hv ↦ h.lip_self i x (u := u) (v := v) (hsub i hu) (hsub i hv),
    fun i x y hx ↦ h.lip_opp i x y (hsub i hx)⟩

/-- Unconstrained coordinatewise Lipschitz regularity of $J$ across the entire space $\mathbb{R}$
for each player's own action. -/
def IsGlobalCoordLipschitzGame {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (L_self L_opp : Fin n → ℝ) : Prop :=
  IsCoordLipschitzGame (fun _ ↦ Set.univ) J L_self L_opp

/-- Definitional unfolding of `GameTheory.IsGlobalCoordLipschitzGame`. -/
theorem isGlobalCoordLipschitzGame_def {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (L_self L_opp : Fin n → ℝ) :
    IsGlobalCoordLipschitzGame J L_self L_opp =
      IsCoordLipschitzGame (fun _ ↦ Set.univ) J L_self L_opp :=
  rfl

@[simp, grind =]
theorem isGlobalCoordLipschitzGame_iff {n : ℕ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_self L_opp : Fin n → ℝ} :
    IsGlobalCoordLipschitzGame J L_self L_opp ↔
      IsCoordLipschitzGame (fun _ ↦ Set.univ) J L_self L_opp :=
  Iff.rfl

/-- Every globally coordinatewise Lipschitz game satisfies `IsCoordLipschitzGame Ω J L_self L_opp`
on any collection of feasible action sets $\Omega$. -/
theorem IsGlobalCoordLipschitzGame.isCoordLipschitzGame {n : ℕ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_self L_opp : Fin n → ℝ} (h : IsGlobalCoordLipschitzGame J L_self L_opp)
    (Ω : Fin n → Set ℝ) : IsCoordLipschitzGame Ω J L_self L_opp :=
  h.mono fun _ ↦ Set.subset_univ _

/-- **Combined squared Lipschitz bound on player $i$'s partial derivative**: under
`IsCoordLipschitzGame Ω J L_self L_opp`, for any $x, y : \mathrm{Fin}\ n \to \mathbb{R}$ with
$x_i \in \Omega_i$ and $y_i \in \Omega_i$,
$|\nabla_i J_i(x) - \nabla_i J_i(y)|^2 \le (L_i^2 + L_{-i}^2) \sum_{j=1}^n (x_j - y_j)^2$. -/
theorem abs_partialDerivJ_sub_le {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_self L_opp : Fin n → ℝ} (hlip : IsCoordLipschitzGame Ω J L_self L_opp) (i : Fin n)
    {x y : Fin n → ℝ} (hx : x i ∈ Ω i) (hy : y i ∈ Ω i) :
    |partialDerivJ J i x - partialDerivJ J i y| ^ 2 ≤
      (L_self i ^ 2 + L_opp i ^ 2) * ∑ j : Fin n, (x j - y j) ^ 2 := by
  set z := Function.update y i (x i)
  have hsplit : partialDerivJ J i x - partialDerivJ J i y =
      (partialDerivJ J i x - partialDerivJ J i z) +
        (partialDerivJ J i z - partialDerivJ J i (Function.update y i (y i))) := by
    rw [Function.update_eq_self]
    ring
  have h1 : |partialDerivJ J i x - partialDerivJ J i z| ≤
      L_opp i * ‖otherCoords i x - otherCoords i y‖ :=
    hlip.lip_opp i x y hx
  have h2 : |partialDerivJ J i z - partialDerivJ J i (Function.update y i (y i))| ≤
      L_self i * |x i - y i| :=
    hlip.lip_self i y hx hy
  have hsum : |partialDerivJ J i x - partialDerivJ J i y| ≤
      L_self i * |x i - y i| + L_opp i * ‖otherCoords i x - otherCoords i y‖ := by
    rw [hsplit]
    linarith [abs_add_le (partialDerivJ J i x - partialDerivJ J i z)
      (partialDerivJ J i z - partialDerivJ J i (Function.update y i (y i)))]
  have hsq1 : |partialDerivJ J i x - partialDerivJ J i y| ^ 2 ≤
      (L_self i * |x i - y i| + L_opp i * ‖otherCoords i x - otherCoords i y‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hsum 2
  have hcs : (L_self i * |x i - y i| + L_opp i * ‖otherCoords i x - otherCoords i y‖) ^ 2 ≤
      (L_self i ^ 2 + L_opp i ^ 2) *
        (|x i - y i| ^ 2 + ‖otherCoords i x - otherCoords i y‖ ^ 2) := by
    nlinarith [sq_nonneg (L_self i * ‖otherCoords i x - otherCoords i y‖ -
      L_opp i * |x i - y i|)]
  rw [sq_abs, sq_sub_add_norm_otherCoords_sub_sq] at hcs
  exact hsq1.trans hcs

/-- Square-root corollary of `GameTheory.abs_partialDerivJ_sub_le`: for $x_i, y_i \in \Omega_i$,
$|\nabla_i J_i(x) - \nabla_i J_i(y)| \le \sqrt{L_i^2 + L_{-i}^2} \cdot
\sqrt{\sum_{j=1}^n (x_j - y_j)^2}$. -/
theorem abs_partialDerivJ_sub_le_sqrt {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_self L_opp : Fin n → ℝ}
    (hlip : IsCoordLipschitzGame Ω J L_self L_opp) (i : Fin n) {x y : Fin n → ℝ}
    (hx : x i ∈ Ω i) (hy : y i ∈ Ω i) :
    |partialDerivJ J i x - partialDerivJ J i y| ≤
      Real.sqrt (L_self i ^ 2 + L_opp i ^ 2) * Real.sqrt (∑ j : Fin n, (x j - y j) ^ 2) := by
  have hsq := abs_partialDerivJ_sub_le hlip i hx hy
  rw [← Real.sqrt_sq (abs_nonneg _),
    ← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

/-- Coordinatewise Lipschitz regularity implies continuity of `pseudoGradient J` on the joint
action set `piLpStrategySet Ω`. -/
theorem IsCoordLipschitzGame.continuousOn_pseudoGradient {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_self L_opp : Fin n → ℝ}
    (hlip : IsCoordLipschitzGame Ω J L_self L_opp) :
    ContinuousOn (pseudoGradient J) (piLpStrategySet Ω) := by
  let C : NNReal :=
    ⟨Real.sqrt (∑ i : Fin n, (L_self i ^ 2 + L_opp i ^ 2)), Real.sqrt_nonneg _⟩
  suffices LipschitzOnWith C (pseudoGradient J) (piLpStrategySet Ω) from this.continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  change ‖pseudoGradient J x - pseudoGradient J y‖ ≤
    Real.sqrt (∑ i : Fin n, (L_self i ^ 2 + L_opp i ^ 2)) * ‖x - y‖
  have hsq : ‖pseudoGradient J x - pseudoGradient J y‖ ^ 2 ≤
      (∑ i : Fin n, (L_self i ^ 2 + L_opp i ^ 2)) * ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ((pseudoGradient J x - pseudoGradient J y).ofLp i) ^ 2
        = |partialDerivJ J i (WithLp.ofLp x) - partialDerivJ J i (WithLp.ofLp y)| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (L_self i ^ 2 + L_opp i ^ 2) * ∑ j : Fin n, ((x - y).ofLp j) ^ 2 :=
          abs_partialDerivJ_sub_le hlip i (hx i) (hy i)
  rw [← Real.sqrt_sq (norm_nonneg (pseudoGradient J x - pseudoGradient J y)),
    ← Real.sqrt_sq (norm_nonneg (x - y)),
    ← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

/-- Existence of a cost-minimization Nash equilibrium on nonempty bounded action sets under
`IsConvexGame` and `IsCoordLipschitzGame`. -/
theorem exists_isCostNashEquilibriumOn_of_isBounded_of_isCoordLipschitzGame {n : ℕ}
    {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ} {L_self L_opp : Fin n → ℝ}
    (hconv : IsConvexGame Ω J) (hlip : IsCoordLipschitzGame Ω J L_self L_opp)
    (hne : ∀ i, (Ω i).Nonempty) (hbdd : ∀ i, Bornology.IsBounded (Ω i)) :
    ∃ xStar : EuclideanSpace ℝ (Fin n), IsCostNashEquilibriumOn Ω J (WithLp.ofLp xStar) :=
  exists_isCostNashEquilibriumOn_of_isBounded hconv hne hbdd hlip.continuousOn_pseudoGradient

/-- Aggregate Lipschitz constant $L = \max_{i \in [n]} \sqrt{L_i^2 + L_{-i}^2}$ of the diagonal
pseudo-gradient estimation mapping over $n \ge 1$ players. -/
noncomputable def pseudoGradLipConst {n : ℕ} [NeZero n] (L_self L_opp : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Real.sqrt (L_self i ^ 2 + L_opp i ^ 2))

/-- Definitional unfolding of `GameTheory.pseudoGradLipConst`. -/
theorem pseudoGradLipConst_def {n : ℕ} [NeZero n] (L_self L_opp : Fin n → ℝ) :
    pseudoGradLipConst L_self L_opp =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Real.sqrt (L_self i ^ 2 + L_opp i ^ 2)) :=
  rfl

/-- The aggregate Lipschitz constant `pseudoGradLipConst L_self L_opp` is always nonnegative. -/
theorem pseudoGradLipConst_nonneg {n : ℕ} [NeZero n] (L_self L_opp : Fin n → ℝ) :
    0 ≤ pseudoGradLipConst L_self L_opp :=
  (Real.sqrt_nonneg _).trans
    (Finset.le_sup' (fun i ↦ Real.sqrt (L_self i ^ 2 + L_opp i ^ 2))
      (Finset.mem_univ (0 : Fin n)))

/-- Every player's combined Lipschitz factor $\sqrt{L_i^2 + L_{-i}^2}$ is bounded above by
`pseudoGradLipConst L_self L_opp`. -/
theorem sqrt_sq_add_sq_le_pseudoGradLipConst {n : ℕ} [NeZero n] (L_self L_opp : Fin n → ℝ)
    (i : Fin n) :
    Real.sqrt (L_self i ^ 2 + L_opp i ^ 2) ≤ pseudoGradLipConst L_self L_opp :=
  Finset.le_sup' (fun j ↦ Real.sqrt (L_self j ^ 2 + L_opp j ^ 2)) (Finset.mem_univ i)

/-- Every player's squared Lipschitz sum $L_i^2 + L_{-i}^2$ is bounded above by
`pseudoGradLipConst L_self L_opp ^ 2`. -/
theorem sq_add_sq_le_pseudoGradLipConst_sq {n : ℕ} [NeZero n] (L_self L_opp : Fin n → ℝ)
    (i : Fin n) :
    L_self i ^ 2 + L_opp i ^ 2 ≤ pseudoGradLipConst L_self L_opp ^ 2 := by
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (sqrt_sq_add_sq_le_pseudoGradLipConst L_self L_opp i) 2
  rwa [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at h1

/-- Universal upper-bound characterization of `pseudoGradLipConst L_self L_opp`. -/
@[simp, grind =]
theorem pseudoGradLipConst_le_iff {n : ℕ} [NeZero n] {L_self L_opp : Fin n → ℝ} {c : ℝ} :
    pseudoGradLipConst L_self L_opp ≤ c ↔
      ∀ i, Real.sqrt (L_self i ^ 2 + L_opp i ^ 2) ≤ c := by
  simp only [pseudoGradLipConst_def, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- **Modulus bound $\mu \le L$**: whenever a restricted strongly monotone game with constant $\mu$
at `xStar` satisfies `IsCoordLipschitzGame Ω J L_self L_opp` and `piLpStrategySet Ω` contains at
least one feasible point distinct from `xStar`, the strong monotonicity modulus satisfies
`μ ≤ pseudoGradLipConst L_self L_opp` (hence $\gamma = L / \mu \ge 1$). -/
theorem mu_le_pseudoGradLipConst {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {L_self L_opp : Fin n → ℝ}
    (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hlip : IsCoordLipschitzGame Ω J L_self L_opp)
    (hx : ∃ x ∈ piLpStrategySet Ω, x ≠ xStar) :
    μ ≤ pseudoGradLipConst L_self L_opp := by
  obtain ⟨x, hx_mem, hne⟩ := hx
  have hex_i : ∃ i : Fin n, x i ≠ xStar i := by
    by_contra! hall
    exact hne (PiLp.ext hall)
  obtain ⟨i, hi_ne⟩ := hex_i
  let u : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (Function.update (WithLp.ofLp xStar) i (x i))
  have hu_sub_sq : ‖u - xStar‖ ^ 2 = (x i - xStar i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single i]
    · simp [u]
    · intro j _ hji
      simp [u, Function.update_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hu_inner :
      inner ℝ (pseudoGradient J u - pseudoGradient J xStar) (u - xStar) =
        (partialDerivJ J i (WithLp.ofLp u) - partialDerivJ J i (WithLp.ofLp xStar)) *
          (x i - xStar i) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [u, RCLike.inner_apply, mul_comm]
    · intro j _ hji
      simp [u, Function.update_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hmono := hrsm.mul_norm_sub_sq_le_inner u
  rw [hu_sub_sq, hu_inner] at hmono
  have hlip_i :
      |partialDerivJ J i (WithLp.ofLp u) - partialDerivJ J i (WithLp.ofLp xStar)| ≤
        L_self i * |x i - xStar i| := by
    have hself := hlip.lip_self i (WithLp.ofLp xStar) (hx_mem i)
      (IsCostNashEquilibriumOn.mem hrsm.isCostNashEquilibriumOn i)
    rwa [Function.update_eq_self] at hself
  have habs_pos : 0 < |x i - xStar i| := abs_pos.mpr (sub_ne_zero.mpr hi_ne)
  have hsq_pos : 0 < (x i - xStar i) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi_ne)
  have hprod_le :
      (partialDerivJ J i (WithLp.ofLp u) - partialDerivJ J i (WithLp.ofLp xStar)) *
          (x i - xStar i) ≤
        L_self i * (x i - xStar i) ^ 2 := by
    calc
      (partialDerivJ J i (WithLp.ofLp u) - partialDerivJ J i (WithLp.ofLp xStar)) *
            (x i - xStar i)
          ≤ |(partialDerivJ J i (WithLp.ofLp u) - partialDerivJ J i (WithLp.ofLp xStar)) *
              (x i - xStar i)| := le_abs_self _
      _ = |partialDerivJ J i (WithLp.ofLp u) - partialDerivJ J i (WithLp.ofLp xStar)| *
            |x i - xStar i| := abs_mul _ _
      _ ≤ (L_self i * |x i - xStar i|) * |x i - xStar i| :=
          mul_le_mul_of_nonneg_right hlip_i habs_pos.le
      _ = L_self i * (x i - xStar i) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hmu_le_self : μ ≤ L_self i :=
    le_of_mul_le_mul_right (hmono.trans hprod_le) hsq_pos
  have hself_le_sqrt : L_self i ≤ Real.sqrt (L_self i ^ 2 + L_opp i ^ 2) :=
    calc L_self i = Real.sqrt (L_self i ^ 2) := (Real.sqrt_sq (hlip.nonneg_self i)).symm
      _ ≤ Real.sqrt (L_self i ^ 2 + L_opp i ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact (hmu_le_self.trans hself_le_sqrt).trans
    (sqrt_sq_add_sq_le_pseudoGradLipConst L_self L_opp i)

/-- Strict positivity $0 < L$ of `pseudoGradLipConst L_self L_opp` under restricted strong
monotonicity, coordinatewise Lipschitz regularity, and nontriviality of `piLpStrategySet Ω`. -/
theorem pseudoGradLipConst_pos {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {L_self L_opp : Fin n → ℝ}
    (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hlip : IsCoordLipschitzGame Ω J L_self L_opp)
    (hx : ∃ x ∈ piLpStrategySet Ω, x ≠ xStar) :
    0 < pseudoGradLipConst L_self L_opp :=
  hrsm.mu_pos.trans_le (mu_le_pseudoGradLipConst hrsm hlip hx)

end CoordLipschitz

/-! ### 6. Coupled Quadratic Convex Game Witness -/

section QuadraticConvexGameWitness

/-- Non-potential skew-coupled two-player quadratic cost game with costs
$J_0(x) = \frac{1}{2} x_0^2 - \frac{1}{2} x_0 x_1$ and
$J_1(x) = \frac{1}{2} x_1^2 + \frac{1}{2} x_0 x_1$, obtained by negating
`GameTheory.skewQuadraticPayoff`. -/
noncomputable def skewQuadraticCost (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  -skewQuadraticPayoff i x

/-- Definitional unfolding of `GameTheory.skewQuadraticCost`. -/
theorem skewQuadraticCost_def (i : Fin 2) (x : Fin 2 → ℝ) :
    skewQuadraticCost i x = -skewQuadraticPayoff i x :=
  rfl

@[simp, grind =]
theorem skewQuadraticCost_zero (x : Fin 2 → ℝ) :
    skewQuadraticCost 0 x = (1 / 2) * (x 0) ^ 2 - (1 / 2) * (x 0 * x 1) := by
  simp only [skewQuadraticCost_def, skewQuadraticPayoff_zero]
  ring

@[simp, grind =]
theorem skewQuadraticCost_one (x : Fin 2 → ℝ) :
    skewQuadraticCost 1 x = (1 / 2) * (x 1) ^ 2 + (1 / 2) * (x 0 * x 1) := by
  simp only [skewQuadraticCost_def, skewQuadraticPayoff_one]
  ring

private lemma partialDerivJ_skewQuadraticCost_zero (x : Fin 2 → ℝ) :
    partialDerivJ skewQuadraticCost 0 x = x 0 - (1 / 2) * x 1 := by
  have h := weightedNegPseudogradient_skewQuadraticPayoff_zero (WithLp.toLp 2 x)
  rw [weightedNegPseudogradient_apply, neg_one_smul, gradient_eq_deriv'] at h
  have hfun : (fun y ↦ skewQuadraticCost 0 (Function.update x 0 y)) =
      -(fun y ↦ skewQuadraticPayoff 0 (Function.update x 0 y)) := rfl
  rw [partialDerivJ_def, hfun, deriv.neg]
  exact h

private lemma partialDerivJ_skewQuadraticCost_one (x : Fin 2 → ℝ) :
    partialDerivJ skewQuadraticCost 1 x = x 1 + (1 / 2) * x 0 := by
  have h := weightedNegPseudogradient_skewQuadraticPayoff_one (WithLp.toLp 2 x)
  rw [weightedNegPseudogradient_apply, neg_one_smul, gradient_eq_deriv'] at h
  have hfun : (fun y ↦ skewQuadraticCost 1 (Function.update x 1 y)) =
      -(fun y ↦ skewQuadraticPayoff 1 (Function.update x 1 y)) := rfl
  rw [partialDerivJ_def, hfun, deriv.neg]
  exact h

/-- `skewQuadraticCost` on $[-1, 1]^2$ satisfies `IsConvexGame`. -/
theorem isConvexGame_Icc_skewQuadraticCost :
    IsConvexGame (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) skewQuadraticCost := by
  refine ⟨fun _ ↦ isClosed_Icc, fun _ ↦ convex_Icc (-1) 1, fun i x ↦ ?_, fun i x ↦ ?_⟩
  · exact (strictConcaveOn_skewQuadraticPayoff i x (convex_Icc (-1) 1)).concaveOn.neg
  · revert i
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · have hfun : (fun y ↦ skewQuadraticCost 0 (Function.update x 0 y)) =
          fun y : ℝ ↦ (1 / 2) * y ^ 2 - (1 / 2) * (y * x 1) := by
        ext y
        simp only [skewQuadraticCost_zero, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [hfun]
      exact (contDiff_const.mul (contDiff_id.pow 2)).sub
        (contDiff_const.mul (contDiff_id.mul contDiff_const))
    · have hfun : (fun y ↦ skewQuadraticCost 1 (Function.update x 1 y)) =
          fun y : ℝ ↦ (1 / 2) * y ^ 2 + (1 / 2) * (x 0 * y) := by
        ext y
        simp only [skewQuadraticCost_one, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [hfun]
      exact (contDiff_const.mul (contDiff_id.pow 2)).add
        (contDiff_const.mul (contDiff_const.mul contDiff_id))

/-- `skewQuadraticCost` on $[-1, 1]^2$ is restricted strongly monotone with modulus $\mu = 1$ at
the equilibrium $x^* = 0$. -/
theorem isRestrictedStronglyMonotoneGame_Icc_skewQuadraticCost :
    IsRestrictedStronglyMonotoneGame (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)
      skewQuadraticCost 1 0 := by
  refine ⟨one_pos, ?_, ?_⟩
  · have h0 : IsNashEquilibrium skewQuadraticPayoff 0 :=
      (isNashEquilibrium_skewQuadraticPayoff_iff 0).mpr rfl
    rw [isCostNashEquilibriumOn_iff]
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun i y _ ↦ ?_⟩
    have hle : skewQuadraticPayoff i (Function.update 0 i y) ≤ skewQuadraticPayoff i 0 := h0 i y
    have hz : WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2)) = 0 := rfl
    rw [hz, skewQuadraticCost_def, skewQuadraticCost_def, neg_le_neg_iff]
    exact hle
  · have hpg : pseudoGradient skewQuadraticCost =
        weightedNegPseudogradient (fun _ ↦ 1) skewQuadraticPayoff := by
      ext x i
      revert i
      rw [Fin.forall_fin_two]
      exact ⟨(partialDerivJ_skewQuadraticCost_zero (WithLp.ofLp x)).trans
          (weightedNegPseudogradient_skewQuadraticPayoff_zero x).symm,
        (partialDerivJ_skewQuadraticCost_one (WithLp.ofLp x)).trans
          (weightedNegPseudogradient_skewQuadraticPayoff_one x).symm⟩
    have hstrong : IsStronglyMonotoneOperatorOn Set.univ 1 (pseudoGradient skewQuadraticCost) := by
      have hdsc := isDiagonallyStronglyConcaveOn_skewQuadraticPayoff (fun _ ↦ Set.univ)
      rw [isDiagonallyStronglyConcaveOn_iff, ← hpg] at hdsc
      have huniv : piLpStrategySet (fun _ : Fin 2 ↦ (Set.univ : Set ℝ)) = Set.univ := by
        ext z
        simp
      rwa [huniv] at hdsc
    exact IsStronglyMonotoneOperatorOn.isRestrictedStronglyMonotoneOn hstrong (Set.mem_univ 0)

/-- `skewQuadraticCost` is globally coordinatewise Lipschitz with own-action constants $L_i = 1$
and coupled opponent-action constants $L_{-i} = \frac{1}{2}$, jointly inhabiting every standing
hypothesis of Section II of `arXiv:2310.15384v1`. -/
theorem isGlobalCoordLipschitzGame_skewQuadraticCost :
    IsGlobalCoordLipschitzGame skewQuadraticCost (fun _ ↦ 1) (fun _ ↦ 1 / 2) := by
  rw [isGlobalCoordLipschitzGame_iff, isCoordLipschitzGame_iff]
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    refine ⟨fun x u _ v _ ↦ ?_, fun x u _ v _ ↦ ?_⟩
    · rw [partialDerivJ_skewQuadraticCost_zero, partialDerivJ_skewQuadraticCost_zero]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        one_mul]
      rw [show (u - 1 / 2 * x 1) - (v - 1 / 2 * x 1) = u - v by ring]
    · rw [partialDerivJ_skewQuadraticCost_one, partialDerivJ_skewQuadraticCost_one]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        one_mul]
      rw [show (u + 1 / 2 * x 0) - (v + 1 / 2 * x 0) = u - v by ring]
  · rw [Fin.forall_fin_two]
    refine ⟨fun x y _ ↦ ?_, fun x y _ ↦ ?_⟩
    · rw [partialDerivJ_skewQuadraticCost_zero, partialDerivJ_skewQuadraticCost_zero]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      let j1 : {j : Fin 2 // j ≠ 0} := ⟨1, by decide⟩
      have hnorm : |x 1 - y 1| ≤ ‖otherCoords 0 x - otherCoords 0 y‖ := by
        simpa [otherCoords_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (otherCoords 0 x - otherCoords 0 y) j1
      have heq : |(x 0 - 1 / 2 * x 1) - (x 0 - 1 / 2 * y 1)| = (1 / 2) * |x 1 - y 1| := by
        rw [show (x 0 - 1 / 2 * x 1) - (x 0 - 1 / 2 * y 1) = -(1 / 2 : ℝ) * (x 1 - y 1) by ring,
          abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · rw [partialDerivJ_skewQuadraticCost_one, partialDerivJ_skewQuadraticCost_one]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      let j0 : {j : Fin 2 // j ≠ 1} := ⟨0, by decide⟩
      have hnorm : |x 0 - y 0| ≤ ‖otherCoords 1 x - otherCoords 1 y‖ := by
        simpa [otherCoords_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (otherCoords 1 x - otherCoords 1 y) j0
      have heq : |(x 1 + 1 / 2 * x 0) - (x 1 + 1 / 2 * y 0)| = (1 / 2) * |x 0 - y 0| := by
        rw [show (x 1 + 1 / 2 * x 0) - (x 1 + 1 / 2 * y 0) = (1 / 2 : ℝ) * (x 0 - y 0) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 1 / 2)

end QuadraticConvexGameWitness

end Papers.arxiv_2310_15384
