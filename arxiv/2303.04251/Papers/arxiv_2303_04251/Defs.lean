module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangmin Jiao, "Optimal Solutions of
   Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and
   Backward Stabilization", arXiv:2303.04251, https://arxiv.org/abs/2303.04251. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedGMRES
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Definitions for Essential Forward-and-Backward Stability and Stabilized RP-GMRES

This module defines the mathematical objects of Xiangmin Jiao, *Optimal Solutions of Well-Posed
Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and Backward
Stabilization* (`arXiv:2303.04251v1`), stated over `RCLike` scalar fields (`ℝ` and `ℂ`) on
canonical Euclidean and matrix carriers under standard Lean axioms:

1. **Hadamard well-posedness and forward/backward errors**: topological Hadamard well-posedness for
   direct maps and inverse equations, together with relative forward and backward errors via local
   inverses `Function.invFunOn`.
2. **Intrinsic condition numbers and singular value decompositions**: directional perturbation
   amplification suprema, the intrinsic condition number $\kappa_{\delta x}(f, x)$ as a right-hand
   limit as $\epsilon \to 0^+$, intrinsic well-conditioning predicates guarding boundedness and
   limit existence, linear-system specializations $\kappa_{\delta b}(A, b)$ and
   $\kappa_{\delta x}(A, x)$, and unitary singular value decompositions $A = U \Sigma V^H$.
3. **Pollution sensitivity, correlation regimes, and EFBS**: the pollution condition number
   $\hat{\kappa}_{\delta A}(A, b)$, the intermediate sensitivity $\tilde{\kappa}_{\delta A}(A, b)$,
   asymptotic strong/weak/uncorrelated rounding-error predicates via `Asymptotics.IsBigO` and
   `Asymptotics.IsLittleO`, and Essential Forward-and-Backward Stability (`IsEFBS`).
4. **Arnoldi–Krylov subspaces, Petrov–Galerkin quasi-minimization, Givens rotations, and FBSMR**:
   orthogonal projectors $P_m^\perp = I - Q Q^H$, Arnoldi generating sequences, primal and dual
   Krylov subspaces for right-preconditioned GMRES, weighted seminorms $\|v\|_W = \|W^H v\|$,
   complex Givens rotations via `Matrix.householderPhase` and `Matrix.givensMatrix`, two-sided
   preconditioned GMRES updates, and the restarted FBSMR iteration.

## Main declarations

- `Papers.«arxiv-2303.04251».IsHadamardWellPosedBijOn`,
  `Papers.«arxiv-2303.04251».IsHadamardWellPosedProblem`
- `Papers.«arxiv-2303.04251».relativeForwardError`,
  `Papers.«arxiv-2303.04251».relativeBackwardError`
- `Papers.«arxiv-2303.04251».intrinsicCondNumber`,
  `Papers.«arxiv-2303.04251».HasIntrinsicCondNumber`,
  `Papers.«arxiv-2303.04251».IsIntrinsicallyWellConditionedWith`,
  `Papers.«arxiv-2303.04251».IsIntrinsicallyWellConditioned`,
  `Papers.«arxiv-2303.04251».linearIntrinsicCondRhs`,
  `Papers.«arxiv-2303.04251».linearIntrinsicCondMatVec`,
  `Papers.«arxiv-2303.04251».IsMatrixSVD`, `Papers.«arxiv-2303.04251».svdVec`
- `Papers.«arxiv-2303.04251».pollutionCondNumber`,
  `Papers.«arxiv-2303.04251».HasPollutionCondNumber`,
  `Papers.«arxiv-2303.04251».intermediatePollutionCondNumber`,
  `Papers.«arxiv-2303.04251».HasIntermediatePollutionCondNumber`,
  `Papers.«arxiv-2303.04251».IsStronglyCorrelated`,
  `Papers.«arxiv-2303.04251».IsWeaklyCorrelated`,
  `Papers.«arxiv-2303.04251».IsUncorrelated`,
  `Papers.«arxiv-2303.04251».IsComponentwiseRounded`,
  `Papers.«arxiv-2303.04251».IsEssentiallyForwardStable`,
  `Papers.«arxiv-2303.04251».IsEssentiallyBackwardStable`,
  `Papers.«arxiv-2303.04251».IsEFBS`
- `Papers.«arxiv-2303.04251».orthProjectorAway`,
  `Papers.«arxiv-2303.04251».IsArnoldiGeneratingSeq`,
  `Papers.«arxiv-2303.04251».arnoldiKrylovSubspace`,
  `Papers.«arxiv-2303.04251».primalArnoldiKrylovSubspace`,
  `Papers.«arxiv-2303.04251».dualKrylovSubspace`,
  `Papers.«arxiv-2303.04251».weightedSeminorm`,
  `Papers.«arxiv-2303.04251».IsPetrovGalerkinSol`,
  `Papers.«arxiv-2303.04251».IsQuasiMinimizer`
- `Papers.«arxiv-2303.04251».fbsmrGivens2x2`,
  `Papers.«arxiv-2303.04251».fbsmrEmbeddedGivens`,
  `Papers.«arxiv-2303.04251».pgmresEffectiveOp`,
  `Papers.«arxiv-2303.04251».pgmresResidualUpdate`,
  `Papers.«arxiv-2303.04251».rpgmresQmStep`,
  `Papers.«arxiv-2303.04251».fbsmrCycleStep`,
  `Papers.«arxiv-2303.04251».fbsmrIterate`

## Source correspondence

- `fbsmr.tex` (`arXiv:2303.04251v1`):
  - `\label{alg:PGMRES}` (lines 334–390): `pgmresEffectiveOp`, `pgmresResidualUpdate`,
    `rpgmresQmStep`.
  - `\label{def:Hadamard-well-posedness}` (lines 490–494): `IsHadamardWellPosedBijOn`,
    `IsHadamardWellPosedProblem`.
  - `\label{def:forward-backward-error}` (lines 501–514): `relativeForwardError`,
    `relativeBackwardError`.
  - `\label{def:condition-number}` and `\label{eq:cond-number}` (lines 520–532, 560):
    `perturbationRatio`, `perturbationAmpSet`, `perturbationAmpSup`, `intrinsicCondNumber`,
    `HasIntrinsicCondNumber`, `IsIntrinsicallyWellConditionedWith`,
    `IsIntrinsicallyWellConditioned`, `linearIntrinsicCondRhs`, `linearIntrinsicCondMatVec`,
    `IsMatrixSVD`, `svdVec`.
  - `\label{def:ecn}` and `\label{eq:intemediate-cond}` (lines 749–756, 786): `pollutionRatio`,
    `pollutionAmpSet`, `pollutionAmpSup`, `pollutionCondNumber`, `HasPollutionCondNumber`,
    `intermediatePollutionRatio`, `intermediatePollutionAmpSet`, `intermediatePollutionAmpSup`,
    `intermediatePollutionCondNumber`, `HasIntermediatePollutionCondNumber`.
  - `\label{def:correlation}` (lines 795–800): `IsStronglyCorrelated`, `IsWeaklyCorrelated`,
    `IsUncorrelated`.
  - `\label{def:fs-ebs}` (lines 834–852): `IsComponentwiseRounded`,
    `IsEssentiallyForwardStable`, `IsEssentiallyBackwardStable`, `IsEFBS`.
  - `\label{def:Arnoldi-Krylov}`, `\label{def:primal-dual}`, `\label{eq:petrov-galerkin}`, and
    `\label{eq:leastsq-alt}` (lines 881, 909–940, 981): `orthProjectorAway`, `basisMatrixOfSeq`,
    `IsArnoldiGeneratingSeq`, `arnoldiKrylovSubspace`, `primalArnoldiKrylovSubspace`,
    `dualKrylovSubspace`, `weightedSeminorm`, `IsPetrovGalerkinSol`, `IsQuasiMinimizer`.
  - `\label{alg:FBSMR}` and Givens rotations (lines 1054–1118, 1167–1189): `fbsmrGivensNorm`,
    `fbsmrGivensR`, `fbsmrGivensCos`, `fbsmrGivensSin`, `fbsmrGivens2x2`, `fbsmrEmbeddedGivens`,
    `fbsmrInitialGuess`, `fbsmrRelativeResidual`, `fbsmrCycleStep`, `fbsmrIterate`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv-2303.04251/ErrataCounterexamples.lean`
for statement discrepancies in `def:Arnoldi-Krylov` and `def:primal-dual` (projector subspace index
and Krylov generator exponents, repaired in `IsArnoldiGeneratingSeq` and
`primalArnoldiKrylovSubspace`).
-/

public section

namespace Papers.arxiv_2303_04251

open Matrix Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace Asymptotics Topology

/-! ### Section 2.2: Hadamard well-posedness and relative forward/backward errors -/

section WellPosednessAndErrors

/-- A direct problem $y = f(x)$ between subsets $S \subseteq X$ and $T \subseteq Y$ of topological
spaces is Hadamard well-posed as a bijection when $f$ maps $S$ bijectively onto $T$ and is
continuous on $S$. -/
def IsHadamardWellPosedBijOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (S : Set X) (T : Set Y) : Prop :=
  Set.BijOn f S T ∧ ContinuousOn f S

theorem isHadamardWellPosedBijOn_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (S : Set X) (T : Set Y) :
    IsHadamardWellPosedBijOn f S T ↔ Set.BijOn f S T ∧ ContinuousOn f S := by rfl

@[simp, grind =] theorem isHadamardWellPosedBijOn_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {S : Set X} {T : Set Y} :
    IsHadamardWellPosedBijOn f S T ↔ Set.BijOn f S T ∧ ContinuousOn f S := by rfl

/-- An inverse problem $G(x) = b$ with solution domain $T \subseteq Y$ and data set $S \subseteq X$
is Hadamard well-posed if every $b \in S$ admits a unique solution $x \in T$ with $G(x) = b$ and
any map selecting that solution on $S$ is continuous on $S$. -/
def IsHadamardWellPosedProblem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Y → X) (T : Set Y) (S : Set X) : Prop :=
  (∀ b ∈ S, ∃! x, x ∈ T ∧ G x = b) ∧
    ∀ sol : X → Y, (∀ b ∈ S, sol b ∈ T ∧ G (sol b) = b) → ContinuousOn sol S

theorem isHadamardWellPosedProblem_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Y → X) (T : Set Y) (S : Set X) :
    IsHadamardWellPosedProblem G T S ↔
      (∀ b ∈ S, ∃! x, x ∈ T ∧ G x = b) ∧
        ∀ sol : X → Y, (∀ b ∈ S, sol b ∈ T ∧ G (sol b) = b) → ContinuousOn sol S := by rfl

@[simp, grind =] theorem isHadamardWellPosedProblem_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {G : Y → X} {T : Set Y} {S : Set X} :
    IsHadamardWellPosedProblem G T S ↔
      (∀ b ∈ S, ∃! x, x ∈ T ∧ G x = b) ∧
        ∀ sol : X → Y, (∀ b ∈ S, sol b ∈ T ∧ G (sol b) = b) → ContinuousOn sol S := by rfl

/-- Relative forward error $\|\tilde{f}(\tilde{x}) - f(x)\| / \|f(x)\|$ comparing a perturbed
evaluation $\tilde{f}(\tilde{x})$ to the exact output $f(x)$. -/
noncomputable def relativeForwardError {E F : Type*} [SeminormedAddCommGroup F]
    (f fTilde : E → F) (x xTilde : E) : ℝ :=
  ‖fTilde xTilde - f x‖ / ‖f x‖

theorem relativeForwardError_def {E F : Type*} [SeminormedAddCommGroup F] (f fTilde : E → F) :
    relativeForwardError f fTilde = fun x xTilde ↦ ‖fTilde xTilde - f x‖ / ‖f x‖ := by rfl

@[simp, grind =] theorem relativeForwardError_apply {E F : Type*} [SeminormedAddCommGroup F]
    (f fTilde : E → F) (x xTilde : E) :
    relativeForwardError f fTilde x xTilde = ‖fTilde xTilde - f x‖ / ‖f x‖ := by rfl

/-- Relative backward error $\|f^{-1}(\tilde{f}(\tilde{x})) - f^{-1}(f(x))\| / \|f^{-1}(f(x))\|$
defined as the relative forward error of the local inverse `Function.invFunOn f S` on $S$. -/
noncomputable def relativeBackwardError {E F : Type*} [SeminormedAddCommGroup E] [Nonempty E]
    (f : E → F) (S : Set E) (x : E) (fTilde : E → F) (xTilde : E) : ℝ :=
  ‖Function.invFunOn f S (fTilde xTilde) - Function.invFunOn f S (f x)‖ /
    ‖Function.invFunOn f S (f x)‖

theorem relativeBackwardError_def {E F : Type*} [SeminormedAddCommGroup E] [Nonempty E]
    (f : E → F) (S : Set E) :
    relativeBackwardError f S = fun x fTilde xTilde ↦
      ‖Function.invFunOn f S (fTilde xTilde) - Function.invFunOn f S (f x)‖ /
        ‖Function.invFunOn f S (f x)‖ := by rfl

@[simp, grind =] theorem relativeBackwardError_apply {E F : Type*} [SeminormedAddCommGroup E]
    [Nonempty E] (f : E → F) (S : Set E) (x : E) (fTilde : E → F) (xTilde : E) :
    relativeBackwardError f S x fTilde xTilde =
      ‖Function.invFunOn f S (fTilde xTilde) - Function.invFunOn f S (f x)‖ /
        ‖Function.invFunOn f S (f x)‖ := by rfl

end WellPosednessAndErrors

/-! ### Section 2.2: Intrinsic condition numbers and SVD carriers -/

section IntrinsicConditionNumber

/-- Pointwise relative forward-to-backward amplification ratio
$\frac{\|f(x + \delta x) - f(x)\| / \|f(x)\|}{\|\delta x\| / \|x\|}$ for a perturbation $\delta x$
at $x$. -/
noncomputable def perturbationRatio {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x δx : E) : ℝ :=
  (‖f (x + δx) - f x‖ / ‖f x‖) / (‖δx‖ / ‖x‖)

theorem perturbationRatio_def {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (f : E → F) (x : E) :
    perturbationRatio f x = fun δx ↦ (‖f (x + δx) - f x‖ / ‖f x‖) / (‖δx‖ / ‖x‖) := by rfl

@[simp, grind =] theorem perturbationRatio_apply {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x δx : E) :
    perturbationRatio f x δx = (‖f (x + δx) - f x‖ / ‖f x‖) / (‖δx‖ / ‖x‖) := by rfl

/-- Set of relative amplification ratios attained over the sphere
$\{\delta x \mid \|\delta x\| = \epsilon\}$. -/
noncomputable def perturbationAmpSet {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) (ε : ℝ) : Set ℝ :=
  perturbationRatio f x '' {δx : E | ‖δx‖ = ε}

theorem perturbationAmpSet_def {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (f : E → F) (x : E) :
    perturbationAmpSet f x = fun ε ↦ perturbationRatio f x '' {δx : E | ‖δx‖ = ε} := by rfl

@[simp, grind =] theorem mem_perturbationAmpSet_iff {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {x : E} {ε r : ℝ} :
    r ∈ perturbationAmpSet f x ε ↔ ∃ δx : E, ‖δx‖ = ε ∧ perturbationRatio f x δx = r := by rfl

/-- Spherical supremum $\sup_{\|\delta x\| = \epsilon} \mathrm{perturbationRatio}(f, x, \delta x)$
at perturbation radius $\epsilon$. -/
noncomputable def perturbationAmpSup {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) (ε : ℝ) : ℝ :=
  sSup (perturbationAmpSet f x ε)

theorem perturbationAmpSup_def {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (f : E → F) (x : E) :
    perturbationAmpSup f x = fun ε ↦ sSup (perturbationAmpSet f x ε) := by rfl

@[simp, grind =] theorem perturbationAmpSup_apply {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) (ε : ℝ) :
    perturbationAmpSup f x ε = sSup (perturbationAmpSet f x ε) := by rfl

/-- The intrinsic condition number $\kappa_{\delta x}(f, x) = \lim_{\epsilon \to 0^+}
\sup_{\|\delta x\| = \epsilon} \frac{\|f(x + \delta x) - f(x)\| / \|f(x)\|}{\|\delta x\| / \|x\|}$
of a map $f$ at $x$. -/
noncomputable def intrinsicCondNumber {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (perturbationAmpSup f x)

theorem intrinsicCondNumber_def {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) :
    intrinsicCondNumber f x = limUnder (𝓝[>] (0 : ℝ)) (perturbationAmpSup f x) := by rfl

/-- Predicate certifying that the spherical amplification sets are bounded above for small
$\epsilon > 0$ and that their suprema converge to $\kappa$ as $\epsilon \to 0^+$. -/
def HasIntrinsicCondNumber {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (f : E → F) (x : E) (κ : ℝ) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (perturbationAmpSet f x ε)) ∧
    Tendsto (perturbationAmpSup f x) (𝓝[>] (0 : ℝ)) (𝓝 κ)

theorem hasIntrinsicCondNumber_def {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) (κ : ℝ) :
    HasIntrinsicCondNumber f x κ ↔
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (perturbationAmpSet f x ε)) ∧
        Tendsto (perturbationAmpSup f x) (𝓝[>] (0 : ℝ)) (𝓝 κ) := by rfl

@[simp, grind =] theorem hasIntrinsicCondNumber_iff {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {x : E} {κ : ℝ} :
    HasIntrinsicCondNumber f x κ ↔
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (perturbationAmpSet f x ε)) ∧
        Tendsto (perturbationAmpSup f x) (𝓝[>] (0 : ℝ)) (𝓝 κ) := by rfl

/-- Quantitative intrinsic well-conditioning of $f$ at $x$ with constant $C > 0$: $f$ admits a
finite intrinsic condition number $\kappa \le C$. -/
def IsIntrinsicallyWellConditionedWith {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) (C : ℝ) : Prop :=
  0 < C ∧ ∃ κ : ℝ, HasIntrinsicCondNumber f x κ ∧ κ ≤ C

theorem isIntrinsicallyWellConditionedWith_def {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) (C : ℝ) :
    IsIntrinsicallyWellConditionedWith f x C ↔
      0 < C ∧ ∃ κ : ℝ, HasIntrinsicCondNumber f x κ ∧ κ ≤ C := by rfl

@[simp, grind =] theorem isIntrinsicallyWellConditionedWith_iff {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {f : E → F} {x : E} {C : ℝ} :
    IsIntrinsicallyWellConditionedWith f x C ↔
      0 < C ∧ ∃ κ : ℝ, HasIntrinsicCondNumber f x κ ∧ κ ≤ C := by rfl

/-- Pointwise intrinsic well-conditioning of $f$ at $x$: there exists $C > 0$ such that
`IsIntrinsicallyWellConditionedWith f x C`. -/
def IsIntrinsicallyWellConditioned {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) : Prop :=
  ∃ C : ℝ, IsIntrinsicallyWellConditionedWith f x C

theorem isIntrinsicallyWellConditioned_def {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) :
    IsIntrinsicallyWellConditioned f x ↔ ∃ C : ℝ, IsIntrinsicallyWellConditionedWith f x C := by
  rfl

@[simp, grind =] theorem isIntrinsicallyWellConditioned_iff {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {f : E → F} {x : E} :
    IsIntrinsicallyWellConditioned f x ↔ ∃ C : ℝ, IsIntrinsicallyWellConditionedWith f x C := by
  rfl

/-- Intrinsic condition number $\kappa_{\delta b}(A, b)$ of the linear system $A x = b$ with
respect to right-hand-side perturbations $\delta b$, i.e., `intrinsicCondNumber` of
$b \mapsto A^{-1} b$ at $b$. -/
noncomputable def linearIntrinsicCondRhs {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  intrinsicCondNumber A⁻¹.toEuclideanLin b

theorem linearIntrinsicCondRhs_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) :
    linearIntrinsicCondRhs A b = intrinsicCondNumber A⁻¹.toEuclideanLin b := by rfl

/-- Intrinsic condition number $\kappa_{\delta x}(A, x)$ of matrix-vector multiplication
$x \mapsto A x$ at $x$. -/
noncomputable def linearIntrinsicCondMatVec {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  intrinsicCondNumber A.toEuclideanLin x

theorem linearIntrinsicCondMatVec_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) :
    linearIntrinsicCondMatVec A x = intrinsicCondNumber A.toEuclideanLin x := by rfl

/-- Unitary singular value decomposition $A = U \Sigma V^H$ of a square matrix
$A \in \mathbb{K}^{n \times n}$, with unitary factors $U, V \in \mathrm{U}(n, \mathbb{K})$ and
nonnegative nonincreasing singular values $\sigma_0 \ge \dots \ge \sigma_{n-1} \ge 0$. -/
def IsMatrixSVD {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (U V : unitaryGroup (Fin n) 𝕜) (σ : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
    A = (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) *
      (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ

theorem isMatrixSVD_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (U V : unitaryGroup (Fin n) 𝕜) (σ : Fin n → ℝ) :
    IsMatrixSVD A U V σ ↔
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
        A = (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) *
          (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by rfl

@[simp, grind =] theorem isMatrixSVD_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {U V : unitaryGroup (Fin n) 𝕜} {σ : Fin n → ℝ} :
    IsMatrixSVD A U V σ ↔
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
        A = (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) *
          (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by rfl

/-- The $i$th singular vector extracted as the $i$th column of a unitary matrix
$W \in \mathrm{U}(n, \mathbb{K})$ in `EuclideanSpace 𝕜 (Fin n)`. -/
def svdVec {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (W : unitaryGroup (Fin n) 𝕜) (i : Fin n) :
    EuclideanSpace 𝕜 (Fin n) :=
  WithLp.toLp 2 fun j ↦ (W : Matrix (Fin n) (Fin n) 𝕜) j i

theorem svdVec_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (W : unitaryGroup (Fin n) 𝕜) :
    svdVec W = fun i ↦ WithLp.toLp 2 fun j ↦ (W : Matrix (Fin n) (Fin n) 𝕜) j i := by rfl

@[simp, grind =] theorem svdVec_ofLp_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (W : unitaryGroup (Fin n) 𝕜) (i j : Fin n) :
    (svdVec W i).ofLp j = (W : Matrix (Fin n) (Fin n) 𝕜) j i := by rfl

end IntrinsicConditionNumber

/-! ### Section 2.3 & 2.4: Pollution condition numbers, correlation regimes, and EFBS -/

section PollutionAndEFBS

/-- Pointwise amplification ratio
$\frac{\|(A + \delta A)^{-1} b - x\| / \|x\|}{\|\delta A x\| / \|b\|}$ measuring sensitivity to a
matrix perturbation $\delta A$ relative to the correlated residual $\delta A x$ ($x = A^{-1} b$). -/
noncomputable def pollutionRatio {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (b : EuclideanSpace 𝕜 (Fin n)) (δA : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  (‖(A + δA)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b‖ / ‖A⁻¹.toEuclideanLin b‖) /
    (‖δA.toEuclideanLin (A⁻¹.toEuclideanLin b)‖ / ‖b‖)

theorem pollutionRatio_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (b : EuclideanSpace 𝕜 (Fin n)) :
    pollutionRatio A b = fun δA ↦
      (‖(A + δA)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b‖ / ‖A⁻¹.toEuclideanLin b‖) /
        (‖δA.toEuclideanLin (A⁻¹.toEuclideanLin b)‖ / ‖b‖) := by rfl

@[simp, grind =] theorem pollutionRatio_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (δA : Matrix (Fin n) (Fin n) 𝕜) :
    pollutionRatio A b δA =
      (‖(A + δA)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b‖ / ‖A⁻¹.toEuclideanLin b‖) /
        (‖δA.toEuclideanLin (A⁻¹.toEuclideanLin b)‖ / ‖b‖) := by rfl

/-- Set of pollution amplification ratios over $\{\delta A \mid \|\delta A\| = \epsilon\}$. -/
noncomputable def pollutionAmpSet {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (b : EuclideanSpace 𝕜 (Fin n)) (ε : ℝ) : Set ℝ :=
  pollutionRatio A b '' {δA : Matrix (Fin n) (Fin n) 𝕜 | ‖δA‖ = ε}

@[simp, grind =] theorem mem_pollutionAmpSet_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {b : EuclideanSpace 𝕜 (Fin n)} {ε r : ℝ} :
    r ∈ pollutionAmpSet A b ε ↔
      ∃ δA : Matrix (Fin n) (Fin n) 𝕜, ‖δA‖ = ε ∧ pollutionRatio A b δA = r := by rfl

/-- Spherical supremum $\sup_{\|\delta A\| = \epsilon} \mathrm{pollutionRatio}(A, b, \delta A)$. -/
noncomputable def pollutionAmpSup {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (b : EuclideanSpace 𝕜 (Fin n)) (ε : ℝ) : ℝ :=
  sSup (pollutionAmpSet A b ε)

@[simp, grind =] theorem pollutionAmpSup_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) (ε : ℝ) :
    pollutionAmpSup A b ε = sSup (pollutionAmpSet A b ε) := by rfl

/-- Intrinsic condition number $\hat{\kappa}_{\delta A}(A, b) = \lim_{\epsilon \to 0^+}
\sup_{\|\delta A\| = \epsilon} \frac{\|(A + \delta A)^{-1} b - x\| / \|x\|}{\|\delta A x\| / \|b\|}$
with respect to matrix pollution $\delta A$. -/
noncomputable def pollutionCondNumber {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (pollutionAmpSup A b)

theorem pollutionCondNumber_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) :
    pollutionCondNumber A b = limUnder (𝓝[>] (0 : ℝ)) (pollutionAmpSup A b) := by rfl

/-- Predicate certifying boundedness of `pollutionAmpSet A b ε` near $0^+$ and convergence of
`pollutionAmpSup A b` to $\kappa$ as $\epsilon \to 0^+$. -/
def HasPollutionCondNumber {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (b : EuclideanSpace 𝕜 (Fin n)) (κ : ℝ) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (pollutionAmpSet A b ε)) ∧
    Tendsto (pollutionAmpSup A b) (𝓝[>] (0 : ℝ)) (𝓝 κ)

@[simp, grind =] theorem hasPollutionCondNumber_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {b : EuclideanSpace 𝕜 (Fin n)} {κ : ℝ} :
    HasPollutionCondNumber A b κ ↔
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (pollutionAmpSet A b ε)) ∧
        Tendsto (pollutionAmpSup A b) (𝓝[>] (0 : ℝ)) (𝓝 κ) := by rfl

/-- Intermediate pollution ratio
$\frac{\|(A + \delta A)^{-1} b - x\| / \|x\|}{\|(I + \delta A A^{-1})^{-1} b - b\| / \|b\|}$
used to compare $\hat{\kappa}_{\delta A}$ with $\kappa_{\delta b}$. -/
noncomputable def intermediatePollutionRatio {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (δA : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  (‖(A + δA)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b‖ / ‖A⁻¹.toEuclideanLin b‖) /
    (‖(1 + δA * A⁻¹)⁻¹.toEuclideanLin b - b‖ / ‖b‖)

@[simp, grind =] theorem intermediatePollutionRatio_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (δA : Matrix (Fin n) (Fin n) 𝕜) :
    intermediatePollutionRatio A b δA =
      (‖(A + δA)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b‖ / ‖A⁻¹.toEuclideanLin b‖) /
        (‖(1 + δA * A⁻¹)⁻¹.toEuclideanLin b - b‖ / ‖b‖) := by rfl

/-- Set of intermediate pollution ratios over $\{\delta A \mid \|\delta A\| = \epsilon\}$. -/
noncomputable def intermediatePollutionAmpSet {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) (ε : ℝ) : Set ℝ :=
  intermediatePollutionRatio A b '' {δA : Matrix (Fin n) (Fin n) 𝕜 | ‖δA‖ = ε}

@[simp, grind =] theorem mem_intermediatePollutionAmpSet_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {b : EuclideanSpace 𝕜 (Fin n)} {ε r : ℝ} :
    r ∈ intermediatePollutionAmpSet A b ε ↔
      ∃ δA : Matrix (Fin n) (Fin n) 𝕜, ‖δA‖ = ε ∧ intermediatePollutionRatio A b δA = r := by rfl

/-- Spherical supremum of `intermediatePollutionRatio` at radius $\epsilon$. -/
noncomputable def intermediatePollutionAmpSup {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) (ε : ℝ) : ℝ :=
  sSup (intermediatePollutionAmpSet A b ε)

@[simp, grind =] theorem intermediatePollutionAmpSup_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) (ε : ℝ) :
    intermediatePollutionAmpSup A b ε = sSup (intermediatePollutionAmpSet A b ε) := by rfl

/-- Intermediate pollution condition number $\tilde{\kappa}_{\delta A}(A, b) =
\lim_{\epsilon \to 0^+} \sup_{\|\delta A\| = \epsilon} \mathrm{intermediatePollutionRatio}(A, b,
\delta A)$. -/
noncomputable def intermediatePollutionCondNumber {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (intermediatePollutionAmpSup A b)

theorem intermediatePollutionCondNumber_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) :
    intermediatePollutionCondNumber A b =
      limUnder (𝓝[>] (0 : ℝ)) (intermediatePollutionAmpSup A b) := by rfl

/-- Predicate certifying boundedness of `intermediatePollutionAmpSet A b ε` near $0^+$ and
convergence of `intermediatePollutionAmpSup A b` to $\kappa$ as $\epsilon \to 0^+$. -/
def HasIntermediatePollutionCondNumber {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) (κ : ℝ) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (intermediatePollutionAmpSet A b ε)) ∧
    Tendsto (intermediatePollutionAmpSup A b) (𝓝[>] (0 : ℝ)) (𝓝 κ)

@[simp, grind =] theorem hasIntermediatePollutionCondNumber_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {b : EuclideanSpace 𝕜 (Fin n)} {κ : ℝ} :
    HasIntermediatePollutionCondNumber A b κ ↔
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (intermediatePollutionAmpSet A b ε)) ∧
        Tendsto (intermediatePollutionAmpSup A b) (𝓝[>] (0 : ℝ)) (𝓝 κ) := by rfl

/-- Rounding perturbations $\delta A$ are strongly correlated (unpolluted) along a filter $l$ when
$\|\delta A x\| / \|b\| = \mathcal{O}(\varepsilon_w)$ with $x = A^{-1} b$. -/
def IsStronglyCorrelated {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (l : Filter ι)
    (A : ι → Matrix (Fin n) (Fin n) 𝕜) (b : ι → EuclideanSpace 𝕜 (Fin n))
    (δA : ι → Matrix (Fin n) (Fin n) 𝕜) (εw : ι → ℝ) : Prop :=
  (fun i ↦ ‖(δA i).toEuclideanLin ((A i)⁻¹.toEuclideanLin (b i))‖ / ‖b i‖) =O[l] εw

@[simp, grind =] theorem isStronglyCorrelated_iff {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) 𝕜} {b : ι → EuclideanSpace 𝕜 (Fin n)}
    {δA : ι → Matrix (Fin n) (Fin n) 𝕜} {εw : ι → ℝ} :
    IsStronglyCorrelated l A b δA εw ↔
      (fun i ↦ ‖(δA i).toEuclideanLin ((A i)⁻¹.toEuclideanLin (b i))‖ / ‖b i‖) =O[l] εw := by rfl

/-- Rounding perturbations $\delta A$ are weakly correlated along $l$ when
$\|\delta A x\| / \|b\| = o(\kappa(A) \varepsilon_w)$ with $x = A^{-1} b$. -/
def IsWeaklyCorrelated {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (l : Filter ι)
    (A : ι → Matrix (Fin n) (Fin n) 𝕜) (b : ι → EuclideanSpace 𝕜 (Fin n))
    (δA : ι → Matrix (Fin n) (Fin n) 𝕜) (εw : ι → ℝ) : Prop :=
  (fun i ↦ ‖(δA i).toEuclideanLin ((A i)⁻¹.toEuclideanLin (b i))‖ / ‖b i‖) =o[l]
    fun i ↦ (A i).l2CondNumber * εw i

@[simp, grind =] theorem isWeaklyCorrelated_iff {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) 𝕜} {b : ι → EuclideanSpace 𝕜 (Fin n)}
    {δA : ι → Matrix (Fin n) (Fin n) 𝕜} {εw : ι → ℝ} :
    IsWeaklyCorrelated l A b δA εw ↔
      (fun i ↦ ‖(δA i).toEuclideanLin ((A i)⁻¹.toEuclideanLin (b i))‖ / ‖b i‖) =o[l]
        fun i ↦ (A i).l2CondNumber * εw i := by rfl

/-- Rounding perturbations $\delta A$ are uncorrelated along $l$ when
$\|\delta A x\| / \|b\| = \Omega(\kappa(A) \varepsilon_w)$, i.e.,
$\kappa(A) \varepsilon_w = \mathcal{O}(\|\delta A x\| / \|b\|)$. -/
def IsUncorrelated {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (l : Filter ι)
    (A : ι → Matrix (Fin n) (Fin n) 𝕜) (b : ι → EuclideanSpace 𝕜 (Fin n))
    (δA : ι → Matrix (Fin n) (Fin n) 𝕜) (εw : ι → ℝ) : Prop :=
  (fun i ↦ (A i).l2CondNumber * εw i) =O[l]
    fun i ↦ ‖(δA i).toEuclideanLin ((A i)⁻¹.toEuclideanLin (b i))‖ / ‖b i‖

@[simp, grind =] theorem isUncorrelated_iff {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) 𝕜} {b : ι → EuclideanSpace 𝕜 (Fin n)}
    {δA : ι → Matrix (Fin n) (Fin n) 𝕜} {εw : ι → ℝ} :
    IsUncorrelated l A b δA εw ↔
      (fun i ↦ (A i).l2CondNumber * εw i) =O[l]
        fun i ↦ ‖(δA i).toEuclideanLin ((A i)⁻¹.toEuclideanLin (b i))‖ / ‖b i‖ := by rfl

/-- Componentwise working-precision rounding relation $|\tilde{x}_j - \hat{x}_j| =
\mathcal{O}(\varepsilon_w |x_{*,j}|)$ for every coordinate $j \in \mathrm{Fin}\ n$. -/
def IsComponentwiseRounded {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (l : Filter ι)
    (xExact xHat xTilde : ι → EuclideanSpace 𝕜 (Fin n)) (εw : ι → ℝ) : Prop :=
  ∀ j : Fin n, (fun i ↦ ‖(xTilde i - xHat i).ofLp j‖) =O[l]
    fun i ↦ εw i * ‖(xExact i).ofLp j‖

@[simp, grind =] theorem isComponentwiseRounded_iff {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {l : Filter ι} {xExact xHat xTilde : ι → EuclideanSpace 𝕜 (Fin n)} {εw : ι → ℝ} :
    IsComponentwiseRounded l xExact xHat xTilde εw ↔
      ∀ j : Fin n, (fun i ↦ ‖(xTilde i - xHat i).ofLp j‖) =O[l]
        fun i ↦ εw i * ‖(xExact i).ofLp j‖ := by rfl

/-- Essential Forward Stability (EFS): the working-precision output $\hat{x}$ satisfies
$\|\hat{x} - x_*\| = \mathcal{O}(\varepsilon_w \|x_*\|)$ where $x_* = A^{-1} b$. -/
def IsEssentiallyForwardStable {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (l : Filter ι)
    (A : ι → Matrix (Fin n) (Fin n) 𝕜) (b xHat : ι → EuclideanSpace 𝕜 (Fin n))
    (εw : ι → ℝ) : Prop :=
  (fun i ↦ ‖xHat i - (A i)⁻¹.toEuclideanLin (b i)‖) =O[l]
    fun i ↦ εw i * ‖(A i)⁻¹.toEuclideanLin (b i)‖

@[simp, grind =] theorem isEssentiallyForwardStable_iff {ι : Type*} {n : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b xHat : ι → EuclideanSpace 𝕜 (Fin n)} {εw : ι → ℝ} :
    IsEssentiallyForwardStable l A b xHat εw ↔
      (fun i ↦ ‖xHat i - (A i)⁻¹.toEuclideanLin (b i)‖) =O[l]
        fun i ↦ εw i * ‖(A i)⁻¹.toEuclideanLin (b i)‖ := by rfl

/-- Essential Backward Stability (EBS): the residual $\tilde{r} = b - A \tilde{x}$ evaluated at
the higher-precision iterate $\tilde{x}$ satisfies
$\|\tilde{r}\| = \mathcal{O}(\varepsilon_w \|b\|)$. -/
def IsEssentiallyBackwardStable {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (l : Filter ι)
    (A : ι → Matrix (Fin n) (Fin n) 𝕜) (b xTilde : ι → EuclideanSpace 𝕜 (Fin n))
    (εw : ι → ℝ) : Prop :=
  (fun i ↦ ‖(A i).linearResidual (b i) (xTilde i)‖) =O[l] fun i ↦ εw i * ‖b i‖

@[simp, grind =] theorem isEssentiallyBackwardStable_iff {ι : Type*} {n : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b xTilde : ι → EuclideanSpace 𝕜 (Fin n)} {εw : ι → ℝ} :
    IsEssentiallyBackwardStable l A b xTilde εw ↔
      (fun i ↦ ‖(A i).linearResidual (b i) (xTilde i)‖) =O[l] fun i ↦ εw i * ‖b i‖ := by rfl

/-- Essential Forward-and-Backward Stability (EFBS): $\hat{x}$ is componentwise rounded from
$\tilde{x}$ within $\mathcal{O}(\varepsilon_w)$ relative to $x_* = A^{-1} b$, and the pair
$(\hat{x}, \tilde{x})$ satisfies both `IsEssentiallyForwardStable` and
`IsEssentiallyBackwardStable`. -/
def IsEFBS {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (l : Filter ι)
    (A : ι → Matrix (Fin n) (Fin n) 𝕜) (b xHat xTilde : ι → EuclideanSpace 𝕜 (Fin n))
    (εw : ι → ℝ) : Prop :=
  IsComponentwiseRounded l (fun i ↦ (A i)⁻¹.toEuclideanLin (b i)) xHat xTilde εw ∧
    IsEssentiallyForwardStable l A b xHat εw ∧
    IsEssentiallyBackwardStable l A b xTilde εw

@[simp, grind =] theorem isEFBS_iff {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b xHat xTilde : ι → EuclideanSpace 𝕜 (Fin n)} {εw : ι → ℝ} :
    IsEFBS l A b xHat xTilde εw ↔
      IsComponentwiseRounded l (fun i ↦ (A i)⁻¹.toEuclideanLin (b i)) xHat xTilde εw ∧
        IsEssentiallyForwardStable l A b xHat εw ∧
        IsEssentiallyBackwardStable l A b xTilde εw := by rfl

end PollutionAndEFBS

/-! ### Section 3 & 4: Arnoldi–Krylov subspaces, quasi-minimization, Givens rotations, FBSMR -/

section KrylovAndFBSMR

/-- Matrix $I - Q Q^H$ representing the complementary projector away from the columns of $Q$. -/
def orthProjectorAway {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜] (Q : Matrix (Fin n) (Fin m) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  1 - Q * Qᴴ

theorem orthProjectorAway_def {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜] (Q : Matrix (Fin n) (Fin m) 𝕜) :
    orthProjectorAway Q = 1 - Q * Qᴴ := by rfl

@[simp, grind =] theorem orthProjectorAway_apply {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix (Fin n) (Fin m) 𝕜) (i j : Fin n) :
    orthProjectorAway Q i j = (1 : Matrix (Fin n) (Fin n) 𝕜) i j - (Q * Qᴴ) i j := by rfl

/-- Matrix $Q_{k-1} = [q_0, \dots, q_{k-1}] \in \mathbb{K}^{n \times k}$ assembled from the first
$k$ vectors of $q : \mathbb{N} \to \mathrm{EuclideanSpace}\ \mathbb{K}\ (\mathrm{Fin}\ n)$. -/
def basisMatrixOfSeq {n : ℕ} {𝕜 : Type*} (k : ℕ)
    (q : ℕ → EuclideanSpace 𝕜 (Fin n)) : Matrix (Fin n) (Fin k) 𝕜 :=
  Matrix.of fun r (c : Fin k) ↦ (q c).ofLp r

theorem basisMatrixOfSeq_def {n : ℕ} {𝕜 : Type*} (k : ℕ)
    (q : ℕ → EuclideanSpace 𝕜 (Fin n)) :
    basisMatrixOfSeq k q = Matrix.of fun r (c : Fin k) ↦ (q c).ofLp r := by rfl

@[simp, grind =] theorem basisMatrixOfSeq_apply {n : ℕ} {𝕜 : Type*} (k : ℕ)
    (q : ℕ → EuclideanSpace 𝕜 (Fin n)) (r : Fin n) (c : Fin k) :
    basisMatrixOfSeq k q r c = (q c).ofLp r := by rfl

/-- Generating-vector condition for a $k$-step Arnoldi–Krylov basis of $(A, v)$: $q_0 = v / \|v\|$
(for $k \ge 1$), $\|q_i\| = 1$ for $0 \le i < k$, and for each $1 \le i < k$,
$q_i \in P_i^\perp \mathcal{K}_{i+1}(A, v)$ where $P_i^\perp = I - Q_{i-1} Q_{i-1}^H$. -/
def IsArnoldiGeneratingSeq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) (q : ℕ → EuclideanSpace 𝕜 (Fin n)) : Prop :=
  (1 ≤ k → q 0 = (‖v‖ : 𝕜)⁻¹ • v) ∧
    (∀ i < k, ‖q i‖ = 1) ∧
    ∀ i, 1 ≤ i → i < k →
      q i ∈ (Module.End.krylovSubspace A.toEuclideanLin v (i + 1)).map
        (orthProjectorAway (basisMatrixOfSeq i q)).toEuclideanLin

@[simp, grind =] theorem isArnoldiGeneratingSeq_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {v : EuclideanSpace 𝕜 (Fin n)} {k : ℕ}
    {q : ℕ → EuclideanSpace 𝕜 (Fin n)} :
    IsArnoldiGeneratingSeq A v k q ↔
      (1 ≤ k → q 0 = (‖v‖ : 𝕜)⁻¹ • v) ∧
        (∀ i < k, ‖q i‖ = 1) ∧
        ∀ i, 1 ≤ i → i < k →
          q i ∈ (Module.End.krylovSubspace A.toEuclideanLin v (i + 1)).map
            (orthProjectorAway (basisMatrixOfSeq i q)).toEuclideanLin := by rfl

/-- Subspace $\langle q_0, \dots, q_{k-1} \rangle$ spanned by the first $k$ Arnoldi generating
vectors. -/
def arnoldiKrylovSubspace {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (q : ℕ → EuclideanSpace 𝕜 (Fin n)) : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  Submodule.span 𝕜 (Set.range fun i : Fin k ↦ q i)

theorem arnoldiKrylovSubspace_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (q : ℕ → EuclideanSpace 𝕜 (Fin n)) :
    arnoldiKrylovSubspace k q = Submodule.span 𝕜 (Set.range fun i : Fin k ↦ q i) := by rfl

/-- Primal Arnoldi–Krylov subspace $\mathcal{K}_k(A M^{-1}, v)$ for right-preconditioned GMRES. -/
noncomputable def primalArnoldiKrylovSubspace {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  Module.End.krylovSubspace (A * M⁻¹).toEuclideanLin v k

theorem primalArnoldiKrylovSubspace_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    primalArnoldiKrylovSubspace A M v k =
      Module.End.krylovSubspace (A * M⁻¹).toEuclideanLin v k := by rfl

/-- Dual Krylov subspace $\mathcal{D}_k(A, M, v) = M^{-1} \mathcal{K}_k(A M^{-1}, v)$ forming the
RP-GMRES trial space. -/
noncomputable def dualKrylovSubspace {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  Submodule.map M⁻¹.toEuclideanLin (primalArnoldiKrylovSubspace A M v k)

theorem dualKrylovSubspace_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    dualKrylovSubspace A M v k =
      Submodule.map M⁻¹.toEuclideanLin (primalArnoldiKrylovSubspace A M v k) := by rfl

/-- Weighted seminorm $\|v\|_W = \|W^H v\|_2$ induced by a test-basis matrix
$W \in \mathbb{K}^{n \times m}$. -/
noncomputable def weightedSeminorm {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (W : Matrix (Fin n) (Fin m) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  ‖Wᴴ.toEuclideanLin v‖

theorem weightedSeminorm_def {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜] (W : Matrix (Fin n) (Fin m) 𝕜) :
    weightedSeminorm W = fun v ↦ ‖Wᴴ.toEuclideanLin v‖ := by rfl

@[simp, grind =] theorem weightedSeminorm_apply {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (W : Matrix (Fin n) (Fin m) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    weightedSeminorm W v = ‖Wᴴ.toEuclideanLin v‖ := by rfl

/-- Petrov–Galerkin projected condition $Q^H A Z y = Q^H r$ for trial matrix $Z$ and test matrix
$Q$. -/
def IsPetrovGalerkinSol {n m k : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (Q : Matrix (Fin n) (Fin m) 𝕜) (Z : Matrix (Fin n) (Fin k) 𝕜)
    (r : EuclideanSpace 𝕜 (Fin n)) (y : EuclideanSpace 𝕜 (Fin k)) : Prop :=
  (Qᴴ * A * Z).toEuclideanLin y = Qᴴ.toEuclideanLin r

@[simp, grind =] theorem isPetrovGalerkinSol_iff {n m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {Q : Matrix (Fin n) (Fin m) 𝕜} {Z : Matrix (Fin n) (Fin k) 𝕜}
    {r : EuclideanSpace 𝕜 (Fin n)} {y : EuclideanSpace 𝕜 (Fin k)} :
    IsPetrovGalerkinSol A Q Z r y ↔ (Qᴴ * A * Z).toEuclideanLin y = Qᴴ.toEuclideanLin r := by rfl

/-- Quasi-minimization optimality of $y \in \mathbb{K}^k$ with respect to the weighted seminorm
$\|\cdot\|_W$: $\|r - A Z y\|_W \le \|r - A Z y'\|_W$ for all $y' \in \mathbb{K}^k$. -/
def IsQuasiMinimizer {n m k : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (W : Matrix (Fin n) (Fin m) 𝕜) (Z : Matrix (Fin n) (Fin k) 𝕜)
    (r : EuclideanSpace 𝕜 (Fin n)) (y : EuclideanSpace 𝕜 (Fin k)) : Prop :=
  ∀ y' : EuclideanSpace 𝕜 (Fin k),
    weightedSeminorm W (r - (A * Z).toEuclideanLin y) ≤
      weightedSeminorm W (r - (A * Z).toEuclideanLin y')

@[simp, grind =] theorem isQuasiMinimizer_iff {n m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {W : Matrix (Fin n) (Fin m) 𝕜} {Z : Matrix (Fin n) (Fin k) 𝕜}
    {r : EuclideanSpace 𝕜 (Fin n)} {y : EuclideanSpace 𝕜 (Fin k)} :
    IsQuasiMinimizer A W Z r y ↔
      ∀ y' : EuclideanSpace 𝕜 (Fin k),
        weightedSeminorm W (r - (A * Z).toEuclideanLin y) ≤
          weightedSeminorm W (r - (A * Z).toEuclideanLin y') := by rfl

/-- Euclidean hypot norm $r_0 = \sqrt{\|h\|^2 + \alpha^2}$ for complex Givens rotations. -/
noncomputable def fbsmrGivensNorm {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) : ℝ :=
  Real.sqrt (‖h‖ ^ 2 + α ^ 2)

@[simp, grind =] theorem fbsmrGivensNorm_apply {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) :
    fbsmrGivensNorm h α = Real.sqrt (‖h‖ ^ 2 + α ^ 2) := by rfl

/-- Rotated diagonal entry $r = \mathrm{sign}(h) \sqrt{\|h\|^2 + \alpha^2}$ produced by complex
Givens elimination of $(h, \alpha)^T$, using `Matrix.householderPhase` for $\mathrm{sign}(h)$. -/
noncomputable def fbsmrGivensR {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) : 𝕜 :=
  Matrix.householderPhase h * (fbsmrGivensNorm h α : 𝕜)

@[simp, grind =] theorem fbsmrGivensR_apply {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) :
    fbsmrGivensR h α = Matrix.householderPhase h * (fbsmrGivensNorm h α : 𝕜) := by rfl

/-- Real cosine parameter $c = \|h\| / \sqrt{\|h\|^2 + \alpha^2}$ (equal to $1$ when
$h = 0 \land \alpha = 0$) of the complex Givens rotation. -/
noncomputable def fbsmrGivensCos {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) : ℝ :=
  if h = 0 ∧ α = 0 then 1 else ‖h‖ / fbsmrGivensNorm h α

theorem fbsmrGivensCos_def {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) :
    fbsmrGivensCos h α = if h = 0 ∧ α = 0 then 1 else ‖h‖ / fbsmrGivensNorm h α := by rfl

/-- Complex sine parameter $s = \mathrm{sign}(h) \alpha / \sqrt{\|h\|^2 + \alpha^2}$ (equal to $0$
when $h = 0 \land \alpha = 0$) of the complex Givens rotation. -/
noncomputable def fbsmrGivensSin {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) : 𝕜 :=
  if h = 0 ∧ α = 0 then 0 else Matrix.householderPhase h * ((α / fbsmrGivensNorm h α : ℝ) : 𝕜)

theorem fbsmrGivensSin_def {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) :
    fbsmrGivensSin h α =
      if h = 0 ∧ α = 0 then 0
      else Matrix.householderPhase h * ((α / fbsmrGivensNorm h α : ℝ) : 𝕜) := by rfl

/-- Two-by-two complex Givens rotation $\Omega(h, \alpha) = \begin{bmatrix} c & s \\ -\bar{s} & c
\end{bmatrix}$ constructed via `Matrix.givensMatrix`. -/
noncomputable def fbsmrGivens2x2 {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) :
    Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.givensMatrix 0 1 (fbsmrGivensCos h α : 𝕜) (fbsmrGivensSin h α)

theorem fbsmrGivens2x2_def {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) :
    fbsmrGivens2x2 h α =
      Matrix.givensMatrix 0 1 (fbsmrGivensCos h α : 𝕜) (fbsmrGivensSin h α) := by rfl

/-- Embedded $(k + 1) \times (k + 1)$ Givens rotation $\hat{\Omega}_i$ acting in coordinates
$(i, i + 1)$ for $i \in \mathrm{Fin}\ k$. -/
noncomputable def fbsmrEmbeddedGivens {k : ℕ} {𝕜 : Type*} [RCLike 𝕜] (i : Fin k) (h : 𝕜)
    (α : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 :=
  Matrix.givensMatrix i.castSucc i.succ (fbsmrGivensCos h α : 𝕜) (fbsmrGivensSin h α)

theorem fbsmrEmbeddedGivens_def {k : ℕ} {𝕜 : Type*} [RCLike 𝕜] (i : Fin k) (h : 𝕜) (α : ℝ) :
    fbsmrEmbeddedGivens i h α =
      Matrix.givensMatrix i.castSucc i.succ (fbsmrGivensCos h α : 𝕜) (fbsmrGivensSin h α) := by
  rfl

/-- Effective two-sided preconditioned operator $M_\ell^{-1} A M_r^{-1}$ whose Arnoldi basis
is generated in generic two-sided preconditioned GMRES. -/
noncomputable def pgmresEffectiveOp {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Ml A Mr : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Ml⁻¹ * A * Mr⁻¹

@[simp, grind =] theorem pgmresEffectiveOp_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Ml A Mr : Matrix (Fin n) (Fin n) 𝕜) :
    pgmresEffectiveOp Ml A Mr = Ml⁻¹ * A * Mr⁻¹ := by rfl

/-- Two-sided preconditioned GMRES correction update $\hat{x} \leftarrow \hat{x} + Z_k y_k$ and
corresponding true residual $r = b - A \hat{x}$. -/
noncomputable def pgmresResidualUpdate {n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b xHat : EuclideanSpace 𝕜 (Fin n))
    (Z : Matrix (Fin n) (Fin k) 𝕜) (y : EuclideanSpace 𝕜 (Fin k)) : EuclideanSpace 𝕜 (Fin n) :=
  A.linearResidual b (xHat + Z.toEuclideanLin y)

@[simp, grind =] theorem pgmresResidualUpdate_apply {n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b xHat : EuclideanSpace 𝕜 (Fin n))
    (Z : Matrix (Fin n) (Fin k) 𝕜) (y : EuclideanSpace 𝕜 (Fin k)) :
    pgmresResidualUpdate A b xHat Z y = A.linearResidual b (xHat + Z.toEuclideanLin y) := by rfl

/-- Exact-arithmetic right-preconditioned GMRES cycle correction $r \mapsto M^{-1} u_m$, where
$u_m = (A M^{-1}).\mathrm{gmresIterate}(r, 0, m)$ minimizes $\|r - A M^{-1} u\|_2$ over
$\mathcal{K}_m(A M^{-1}, r)$. -/
noncomputable def rpgmresQmStep {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (restart : ℕ) (r : EuclideanSpace 𝕜 (Fin n)) :
    EuclideanSpace 𝕜 (Fin n) :=
  M⁻¹.toEuclideanLin ((A * M⁻¹).gmresIterate r 0 restart)

theorem rpgmresQmStep_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (restart : ℕ) :
    rpgmresQmStep A M restart = fun r ↦ M⁻¹.toEuclideanLin ((A * M⁻¹).gmresIterate r 0 restart) :=
  by rfl

@[simp, grind =] theorem rpgmresQmStep_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (restart : ℕ) (r : EuclideanSpace 𝕜 (Fin n)) :
    rpgmresQmStep A M restart r = M⁻¹.toEuclideanLin ((A * M⁻¹).gmresIterate r 0 restart) := by
  rfl

/-- Initial solution guess $x_0 = M^{-1} b$ used at the start of FBSMR. -/
noncomputable def fbsmrInitialGuess {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) : EuclideanSpace 𝕜 (Fin n) :=
  M⁻¹.toEuclideanLin b

@[simp, grind =] theorem fbsmrInitialGuess_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) :
    fbsmrInitialGuess M b = M⁻¹.toEuclideanLin b := by rfl

/-- Relative backward error $\gamma = \|b - A \tilde{x}\| / \|b\|$ monitored at each FBSMR restart
check. -/
noncomputable def fbsmrRelativeResidual {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b xTilde : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  ‖A.linearResidual b xTilde‖ / ‖b‖

@[simp, grind =] theorem fbsmrRelativeResidual_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b xTilde : EuclideanSpace 𝕜 (Fin n)) :
    fbsmrRelativeResidual A b xTilde = ‖A.linearResidual b xTilde‖ / ‖b‖ := by rfl

/-- Single outer restart cycle of FBSMR with tolerance $\tau$ and inner quasi-minimization step
`qmStep`: halts at $\tilde{x}$ once $\gamma = \|b - A \tilde{x}\| / \|b\| \le \tau$, and otherwise
updates $\tilde{x} \leftarrow \tilde{x} + \mathrm{qmStep}(b - A \tilde{x})$ in stabilized
arithmetic. -/
noncomputable def fbsmrCycleStep {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (qmStep : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin n)) (τ : ℝ)
    (xTilde : EuclideanSpace 𝕜 (Fin n)) : EuclideanSpace 𝕜 (Fin n) :=
  if fbsmrRelativeResidual A b xTilde ≤ τ then xTilde
  else xTilde + qmStep (A.linearResidual b xTilde)

theorem fbsmrCycleStep_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (qmStep : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin n)) (τ : ℝ)
    (xTilde : EuclideanSpace 𝕜 (Fin n)) :
    fbsmrCycleStep A b qmStep τ xTilde =
      if fbsmrRelativeResidual A b xTilde ≤ τ then xTilde
      else xTilde + qmStep (A.linearResidual b xTilde) := by rfl

/-- Stabilized solution iterate $\tilde{x}^{(q)}$ of FBSMR after $q$ outer restart cycles starting
from $\tilde{x}^{(0)} = M^{-1} b$. -/
noncomputable def fbsmrIterate {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (qmStep : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin n)) (τ : ℝ) (cycles : ℕ) :
    EuclideanSpace 𝕜 (Fin n) :=
  (fbsmrCycleStep A b qmStep τ)^[cycles] (fbsmrInitialGuess M b)

theorem fbsmrIterate_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (qmStep : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin n)) (τ : ℝ) (cycles : ℕ) :
    fbsmrIterate A M b qmStep τ cycles =
      (fbsmrCycleStep A b qmStep τ)^[cycles] (fbsmrInitialGuess M b) := by rfl

@[simp, grind =] theorem fbsmrIterate_zero {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (qmStep : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin n)) (τ : ℝ) :
    fbsmrIterate A M b qmStep τ 0 = fbsmrInitialGuess M b := by rfl

@[simp, grind =] theorem fbsmrIterate_succ {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (qmStep : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin n)) (τ : ℝ) (cycles : ℕ) :
    fbsmrIterate A M b qmStep τ (cycles + 1) =
      fbsmrCycleStep A b qmStep τ (fbsmrIterate A M b qmStep τ cycles) :=
  Function.iterate_succ_apply' _ _ _

end KrylovAndFBSMR

end Papers.arxiv_2303_04251
