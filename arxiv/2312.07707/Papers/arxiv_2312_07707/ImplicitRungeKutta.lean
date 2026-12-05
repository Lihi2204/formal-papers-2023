module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Mei, Muhammad Nadeem, MirSaleh
   Bahavarnia, Ahmad F. Taha, "Learning for System Identification of NDAE-modeled Power
   Systems", arXiv:2312.07707 (v1), https://arxiv.org/abs/2312.07707v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2312_07707.Defs

/-!
# Implicit Runge-Kutta Discretization and Penalty-Loss Parameter Estimation

This module formalizes the $\nu$-stage Implicit Runge-Kutta (IRK) discretization of the 4th-order
power system nonlinear differential-algebraic equation (NDAE) model, its equivalence with standard
`ButcherTableau` Runge-Kutta stage equations on the index-1 reduced nonlinear ODE, contraction
existence and uniqueness of IRK iterates for sufficiently small step sizes $\Delta$, and the
physics-informed penalty-loss parameter estimation framework from Sections 3.1 and 3.3 of
Wenjie Mei, Muhammad Nadeem, MirSaleh Bahavarnia, and Ahmad F. Taha, *Learning for System
Identification of NDAE-modeled Power Systems* (`arXiv:2312.07707v1`), formalized under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2312_07707.irkStageTime` and
  `Papers.arxiv_2312_07707.irkStageTime_eq_add_mul_node_of_isNodeConsistent`: internal stage
  sampling instants $t_n + \Delta \sum_{k=1}^\nu b_{j,k}$ and their agreement with
  $t_n + \Delta c_j$ for node-consistent Butcher tableaus.
* `Papers.arxiv_2312_07707.PowerSystemNDAE.IsIRKStepSolution`,
  `Papers.arxiv_2312_07707.PowerSystemNDAE.isIRKStepSolution_of_delta_eq_zero`, and
  `Papers.arxiv_2312_07707.PowerSystemNDAE.isIRKStepSolution_iff_isStageSolution`: coupled
  dynamic-algebraic IRK step equations and canonical equivalence with
  `ButcherTableau.IsStageSolution` and `ButcherTableau.stageOut`.
* `Papers.arxiv_2312_07707.PowerSystemNDAE.existsUnique_irkStepIterate_of_lipschitz` and
  `Papers.arxiv_2312_07707.PowerSystemNDAE.exists_delta_pos_existsUnique_irkStepIterate`:
  unique existence of the coupled IRK iterate $(\alpha, \beta, x_d^{n+1}, x_a^{n+1})$ for
  sufficiently small step size $\Delta$.
* `Papers.arxiv_2312_07707.PowerSystemNDAE.irkStageReconstructedInit`,
  `Papers.arxiv_2312_07707.PowerSystemNDAE.irkStepReconstructedInit`,
  `Papers.arxiv_2312_07707.PowerSystemNDAE.irkReconstructedInit`,
  `Papers.arxiv_2312_07707.PowerSystemNDAE.dynamicLoss`,
  `Papers.arxiv_2312_07707.PowerSystemNDAE.algebraicResidualSum`,
  `Papers.arxiv_2312_07707.PowerSystemNDAE.algebraicLoss`, and
  `Papers.arxiv_2312_07707.PowerSystemNDAE.batchAlgebraicLoss`: reconstructed initial dynamic
  states $\hat{x}_d^{n, j}(\theta)$, dynamic loss $\mathcal{L}_d(\theta, \eta)$, and single-sample
  and batch algebraic losses $\mathcal{L}_a(\theta, \eta)$.
* `Papers.arxiv_2312_07707.IsLossAggregator`, `Papers.arxiv_2312_07707.penaltyLoss`,
  `Papers.arxiv_2312_07707.IsOptimalParameter`,
  `Papers.arxiv_2312_07707.PowerSystemNDAE.singlePenaltyLoss_eq_zero_iff_isIRKStepSolution`,
  `Papers.arxiv_2312_07707.PowerSystemNDAE.penaltyLoss_eq_zero_iff_isIRKStepSolution`, and
  `Papers.arxiv_2312_07707.PowerSystemNDAE.isIRKStepSolution_of_isOptimalParameter`: loss
  aggregation operators, weighted recurrent penalty loss $w_d \mathcal{L}_d + w_a \mathcal{L}_a$,
  and exact IRK characterization of zero penalty loss and globally optimal parameters $\hat{\theta}$
  (including $\theta \in \mathbb{R}^{n_\theta}$).

## Source correspondence

* Section 3.1 (`\label{sec:pro_method}`, `l4dc2024-sample.tex`, lines 207–230): `irkStageTime`,
  `irkStageTime_eq_add_mul_node_of_isNodeConsistent`, `PowerSystemNDAE.IsIRKStepSolution`,
  `PowerSystemNDAE.isIRKStepSolution_of_delta_eq_zero`,
  `PowerSystemNDAE.isIRKStepSolution_iff_isStageSolution`,
  `PowerSystemNDAE.existsUnique_irkStepIterate_of_lipschitz`,
  `PowerSystemNDAE.exists_delta_pos_existsUnique_irkStepIterate`.
* Section 3.3 (`l4dc2024-sample.tex`, lines 242–280):
  `PowerSystemNDAE.irkStageReconstructedInit`, `PowerSystemNDAE.irkStepReconstructedInit`,
  `PowerSystemNDAE.irkReconstructedInit`, `PowerSystemNDAE.irkReconstructedInit_eq_iff`,
  `PowerSystemNDAE.dynamicLoss`, `PowerSystemNDAE.algebraicResidualSum`,
  `PowerSystemNDAE.algebraicLoss`, `PowerSystemNDAE.batchAlgebraicLoss`, `IsLossAggregator`,
  `penaltyLoss`, `IsOptimalParameter`,
  `PowerSystemNDAE.singlePenaltyLoss_eq_zero_iff_isIRKStepSolution`,
  `PowerSystemNDAE.penaltyLoss_eq_zero_iff_isIRKStepSolution`,
  `PowerSystemNDAE.isIRKStepSolution_of_isOptimalParameter`,
  `PowerSystemNDAE.isIRKStepSolution_of_isOptimalParameter_euclidean`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2312_07707

open Set

/-! ### Section 3.1: Implicit Runge-Kutta Stage Times and NDAE Step Solvability -/

/-- Internal stage evaluation time $t_n + \Delta \sum_{k=1}^\nu b_{j,k}$ for stage $j$ of a
$\nu$-stage Butcher tableau at step size $\Delta$ and base instant $t_n$. -/
def irkStageTime {ν : ℕ} (tab : ButcherTableau ν) (Δ t_n : ℝ) (j : Fin ν) : ℝ :=
  t_n + Δ * ∑ k : Fin ν, tab.matrix j k
theorem irkStageTime_def {ν : ℕ} (tab : ButcherTableau ν) (Δ t_n : ℝ) :
    irkStageTime tab Δ t_n = fun j ↦ t_n + Δ * ∑ k : Fin ν, tab.matrix j k := by rfl
@[simp, grind =] theorem irkStageTime_apply {ν : ℕ} (tab : ButcherTableau ν) (Δ t_n : ℝ)
    (j : Fin ν) : irkStageTime tab Δ t_n j = t_n + Δ * ∑ k : Fin ν, tab.matrix j k := by rfl
/-- At zero step size $\Delta = 0$, every internal stage time coincides with $t_n$. -/
theorem irkStageTime_zero_delta {ν : ℕ} (tab : ButcherTableau ν) (t_n : ℝ) (j : Fin ν) :
    irkStageTime tab 0 t_n j = t_n := by simp
/-- When `tab` is node-consistent ($c_j = \sum_{k=1}^\nu b_{j,k}$), `irkStageTime tab Δ t_n j`
equals $t_n + \Delta c_j$. -/
theorem irkStageTime_eq_add_mul_node_of_isNodeConsistent {ν : ℕ} {tab : ButcherTableau ν}
    (htab : tab.IsNodeConsistent) (Δ t_n : ℝ) (j : Fin ν) :
    irkStageTime tab Δ t_n j = t_n + Δ * tab.nodes j := by
  rw [irkStageTime_apply, ButcherTableau.isNodeConsistent_iff.mp htab j]

namespace PowerSystemNDAE

variable {n_d n_a m n_f n_g ν η : ℕ} (sys : PowerSystemNDAE n_d n_a m n_f n_g)

/-- Predicate stating that $(\alpha, \beta, x_d^{n+1}, x_a^{n+1})$ solves one $\nu$-stage IRK step
of the power system NDAE from $x_d^n$ under control input $u$ and step size $\Delta$:
$\alpha_j = x_d^n + \Delta \sum_{i=1}^\nu b_{j,i} \tilde{f}(\alpha_i, \beta_i, u)$ with
$0 = \tilde{g}(\alpha_j, \beta_j)$ for all $j$, and
$x_d^{n+1} = x_d^n + \Delta \sum_{j=1}^\nu c_j \tilde{f}(\alpha_j, \beta_j, u)$ with
$0 = \tilde{g}(x_d^{n+1}, x_a^{n+1})$. -/
def IsIRKStepSolution (tab : ButcherTableau ν) (Δ : ℝ) (xdInit : EuclideanSpace ℝ (Fin n_d))
    (u : EuclideanSpace ℝ (Fin m)) (iter : IRKStepIterate n_d n_a ν) : Prop :=
  (∀ j : Fin ν,
    iter.α j = xdInit + Δ • ∑ i : Fin ν, tab.matrix j i • sys.tildeF (iter.α i) (iter.β i) u ∧
      sys.tildeG (iter.α j) (iter.β j) = 0) ∧
    iter.xdNext = xdInit + Δ • ∑ j : Fin ν, tab.weights j • sys.tildeF (iter.α j) (iter.β j) u ∧
    sys.tildeG iter.xdNext iter.xaNext = 0
theorem isIRKStepSolution_def (tab : ButcherTableau ν) (Δ : ℝ)
    (xdInit : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m))
    (iter : IRKStepIterate n_d n_a ν) :
    sys.IsIRKStepSolution tab Δ xdInit u iter =
      ((∀ j : Fin ν,
        iter.α j = xdInit + Δ • ∑ i : Fin ν, tab.matrix j i • sys.tildeF (iter.α i) (iter.β i) u ∧
          sys.tildeG (iter.α j) (iter.β j) = 0) ∧
        iter.xdNext = xdInit + Δ • ∑ j : Fin ν, tab.weights j • sys.tildeF (iter.α j) (iter.β j) u ∧
        sys.tildeG iter.xdNext iter.xaNext = 0) := by rfl
@[simp, grind =] theorem isIRKStepSolution_iff {tab : ButcherTableau ν} {Δ : ℝ}
    {xdInit : EuclideanSpace ℝ (Fin n_d)} {u : EuclideanSpace ℝ (Fin m)}
    {iter : IRKStepIterate n_d n_a ν} :
    sys.IsIRKStepSolution tab Δ xdInit u iter ↔
      (∀ j : Fin ν,
        iter.α j = xdInit + Δ • ∑ i : Fin ν, tab.matrix j i • sys.tildeF (iter.α i) (iter.β i) u ∧
          sys.tildeG (iter.α j) (iter.β j) = 0) ∧
        iter.xdNext = xdInit + Δ • ∑ j : Fin ν, tab.weights j • sys.tildeF (iter.α j) (iter.β j) u ∧
        sys.tildeG iter.xdNext iter.xaNext = 0 := by rw [isIRKStepSolution_def]
/-- Every internal stage pair $(\alpha_j, \beta_j)$ of an exact IRK step solution lies in $M$. -/
theorem IsIRKStepSolution.mem_algebraicManifold_stage {sys : PowerSystemNDAE n_d n_a m n_f n_g}
    {tab : ButcherTableau ν} {Δ : ℝ} {xdInit : EuclideanSpace ℝ (Fin n_d)}
    {u : EuclideanSpace ℝ (Fin m)} {iter : IRKStepIterate n_d n_a ν}
    (h : sys.IsIRKStepSolution tab Δ xdInit u iter) (j : Fin ν) :
    (iter.α j, iter.β j) ∈ sys.algebraicManifold :=
  sys.mem_algebraicManifold_iff.mpr ((sys.isIRKStepSolution_iff.mp h).1 j).2
/-- The next-step pair $(x_d^{n+1}, x_a^{n+1})$ of an exact IRK step solution lies in $M$. -/
theorem IsIRKStepSolution.mem_algebraicManifold_next {sys : PowerSystemNDAE n_d n_a m n_f n_g}
    {tab : ButcherTableau ν} {Δ : ℝ} {xdInit : EuclideanSpace ℝ (Fin n_d)}
    {u : EuclideanSpace ℝ (Fin m)} {iter : IRKStepIterate n_d n_a ν}
    (h : sys.IsIRKStepSolution tab Δ xdInit u iter) :
    (iter.xdNext, iter.xaNext) ∈ sys.algebraicManifold :=
  sys.mem_algebraicManifold_iff.mpr (sys.isIRKStepSolution_iff.mp h).2.2
/-- At zero step size $\Delta = 0$, the stationary iterate at any consistent pair $(x_d^n, x_a^n)$
satisfying $\tilde{g}(x_d^n, x_a^n) = 0$ solves the IRK step equations. -/
theorem isIRKStepSolution_of_delta_eq_zero (tab : ButcherTableau ν)
    {xdInit : EuclideanSpace ℝ (Fin n_d)} {xaInit : EuclideanSpace ℝ (Fin n_a)}
    (hg : sys.tildeG xdInit xaInit = 0) (u : EuclideanSpace ℝ (Fin m)) :
    sys.IsIRKStepSolution tab 0 xdInit u
      { α := fun _ ↦ xdInit, β := fun _ ↦ xaInit, xdNext := xdInit, xaNext := xaInit } := by
  simp only [isIRKStepSolution_iff, zero_smul, add_zero, hg, and_self, implies_true]

/-- **Index-1 Butcher-Tableau Reduction of IRK Step Equations**:
When $\tilde{g}(x_d, x_a) = 0 \iff x_a = \ell(x_d)$, an iterate solves the coupled NDAE IRK
equations if and only if $\alpha$ solves `tab.IsStageSolution` for the reduced NODE vector field
$x_d \mapsto \tilde{f}(x_d, \ell(x_d), u)$, $\beta_j = \ell(\alpha_j)$ for all $j$, $x_d^{n+1}$ is
given by `tab.stageOut`, and $x_a^{n+1} = \ell(x_d^{n+1})$. -/
theorem isIRKStepSolution_iff_isStageSolution (tab : ButcherTableau ν) (Δ : ℝ)
    (xdInit : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m))
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    (hℓ : ∀ x_d x_a, sys.tildeG x_d x_a = 0 ↔ x_a = ℓ x_d) (iter : IRKStepIterate n_d n_a ν) :
    sys.IsIRKStepSolution tab Δ xdInit u iter ↔
      tab.IsStageSolution (fun x ↦ sys.reducedNODEField ℓ x u) Δ xdInit iter.α ∧
        (∀ j, iter.β j = ℓ (iter.α j)) ∧
        iter.xdNext = tab.stageOut (fun x ↦ sys.reducedNODEField ℓ x u) Δ xdInit iter.α ∧
        iter.xaNext = ℓ iter.xdNext := by
  rw [isIRKStepSolution_iff, ButcherTableau.isStageSolution_iff_forall,
    ButcherTableau.stageOut_apply]
  constructor
  · rintro ⟨hstage, hxd, hxa⟩
    have hβ : ∀ j : Fin ν, iter.β j = ℓ (iter.α j) := fun j ↦
      (hℓ (iter.α j) (iter.β j)).mp (hstage j).2
    refine ⟨fun j ↦ ?_, hβ, ?_, (hℓ iter.xdNext iter.xaNext).mp hxa⟩
    · simp only [reducedNODEField_apply, ← hβ]; exact ((hstage j).1).symm
    · simp only [reducedNODEField_apply, ← hβ]; exact hxd
  · rintro ⟨hstage, hβ, hxd, hxa⟩
    refine ⟨fun j ↦ ⟨?_, (hℓ (iter.α j) (iter.β j)).mpr (hβ j)⟩, ?_,
      (hℓ iter.xdNext iter.xaNext).mpr hxa⟩
    · have hj := (hstage j).symm; simp only [reducedNODEField_apply] at hj; simpa only [hβ] using hj
    · simp only [reducedNODEField_apply] at hxd; simpa only [hβ] using hxd

/-- **Existence and Uniqueness of Coupled IRK Step Iterates under Contraction Step Bounds**:
When $\tilde{g}(x_d, x_a) = 0 \iff x_a = \ell(x_d)$, the reduced NODE vector field is $L$-Lipschitz
($L \ge 0$), and $|\Delta| \, \|B\|_\infty L \le \theta < 1$, there exists a unique coupled IRK
iterate $(\alpha, \beta, x_d^{n+1}, x_a^{n+1})$ solving the NDAE IRK equations from $x_d^n$. -/
theorem existsUnique_irkStepIterate_of_lipschitz (tab : ButcherTableau ν) {Δ L θ : ℝ}
    (xdInit : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m))
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    (hℓ : ∀ x_d x_a, sys.tildeG x_d x_a = 0 ↔ x_a = ℓ x_d)
    (hf : ∀ x y, ‖sys.reducedNODEField ℓ x u - sys.reducedNODEField ℓ y u‖ ≤ L * ‖x - y‖)
    (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΔ : |Δ| * tab.rowSumNorm * L ≤ θ) :
    ∃! iter : IRKStepIterate n_d n_a ν, sys.IsIRKStepSolution tab Δ xdInit u iter := by
  obtain ⟨αStar, hαStar, hαUnique⟩ := tab.existsUnique_isStageSolution hf hL hθ hΔ xdInit
  let xdStar := tab.stageOut (fun x ↦ sys.reducedNODEField ℓ x u) Δ xdInit αStar
  refine ⟨{ α := αStar, β := fun j ↦ ℓ (αStar j), xdNext := xdStar, xaNext := ℓ xdStar }, ?_, ?_⟩
  · dsimp only
    rw [sys.isIRKStepSolution_iff_isStageSolution tab Δ xdInit u hℓ]
    exact ⟨hαStar, fun _ ↦ rfl, rfl, rfl⟩
  · rintro iter (hiter : sys.IsIRKStepSolution tab Δ xdInit u iter)
    rw [sys.isIRKStepSolution_iff_isStageSolution tab Δ xdInit u hℓ] at hiter
    rcases hiter with ⟨hstage, hβ, hxd, hxa⟩
    have hαEq : iter.α = αStar := hαUnique iter.α hstage
    ext : 1
    · exact hαEq
    · funext j; rw [hβ j, hαEq]
    · rw [hxd, hαEq]
    · rw [hxa, hxd, hαEq]

/-- **Small Positive Step-Size Solvability of the NDAE IRK Scheme**:
Whenever $\tilde{g}(x_d, x_a) = 0 \iff x_a = \ell(x_d)$ and the reduced NODE vector field is
$L$-Lipschitz ($L \ge 0$), there exists $\Delta_0 > 0$ such that every step size
$\Delta \in (0, \Delta_0]$ admits a unique IRK iterate solving the coupled NDAE discretization. -/
theorem exists_delta_pos_existsUnique_irkStepIterate (tab : ButcherTableau ν) {L : ℝ}
    (xdInit : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m))
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    (hℓ : ∀ x_d x_a, sys.tildeG x_d x_a = 0 ↔ x_a = ℓ x_d)
    (hf : ∀ x y, ‖sys.reducedNODEField ℓ x u - sys.reducedNODEField ℓ y u‖ ≤ L * ‖x - y‖)
    (hL : 0 ≤ L) :
    ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀,
      ∃! iter : IRKStepIterate n_d n_a ν, sys.IsIRKStepSolution tab Δ xdInit u iter := by
  have hrowL : 0 ≤ tab.rowSumNorm * L := mul_nonneg tab.rowSumNorm_nonneg hL
  have hden : 0 < 2 * (tab.rowSumNorm * L + 1) := by positivity
  refine ⟨1 / (2 * (tab.rowSumNorm * L + 1)), by positivity, fun Δ hΔ ↦ ?_⟩
  have hθ : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbound : |Δ| * tab.rowSumNorm * L ≤ 1 / 2 := by
    rw [abs_of_pos hΔ.1, mul_assoc]
    calc
      Δ * (tab.rowSumNorm * L)
          ≤ (1 / (2 * (tab.rowSumNorm * L + 1))) * (tab.rowSumNorm * L) :=
            mul_le_mul_of_nonneg_right hΔ.2 hrowL
      _ ≤ (1 / (2 * (tab.rowSumNorm * L + 1))) * (tab.rowSumNorm * L + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hden.ne']
  exact sys.existsUnique_irkStepIterate_of_lipschitz tab xdInit u hℓ hf hL hθ hbound

/-! ### Section 3.3: Reconstructed Initial States and Dynamic / Algebraic Losses -/

/-- Reconstructed initial dynamic state from internal stage $j \in \{1, \dots, \nu\}$:
$\hat{x}_d^{n, j}(\theta) :=
\alpha_j^\theta - \Delta \sum_{i=1}^\nu b_{j,i} \tilde{f}(\alpha_i^\theta, \beta_i^\theta, u)$. -/
noncomputable def irkStageReconstructedInit (tab : ButcherTableau ν) (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (iter : IRKStepIterate n_d n_a ν)
    (j : Fin ν) : EuclideanSpace ℝ (Fin n_d) :=
  iter.α j - Δ • ∑ i : Fin ν, tab.matrix j i • sys.tildeF (iter.α i) (iter.β i) u
theorem irkStageReconstructedInit_def (tab : ButcherTableau ν) (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (iter : IRKStepIterate n_d n_a ν) :
    sys.irkStageReconstructedInit tab Δ u iter =
      fun j ↦ iter.α j - Δ • ∑ i : Fin ν, tab.matrix j i • sys.tildeF (iter.α i) (iter.β i) u := by
  rfl
@[simp, grind =] theorem irkStageReconstructedInit_apply (tab : ButcherTableau ν) (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (iter : IRKStepIterate n_d n_a ν) (j : Fin ν) :
    sys.irkStageReconstructedInit tab Δ u iter j =
      iter.α j - Δ • ∑ i : Fin ν, tab.matrix j i • sys.tildeF (iter.α i) (iter.β i) u := by rfl

/-- Reconstructed initial dynamic state from the $(\nu + 1)$-st next-step readout:
$\hat{x}_d^{n, \nu+1}(\theta) :=
x_d^{n+1, \theta} - \Delta \sum_{j=1}^\nu c_j \tilde{f}(\alpha_j^\theta, \beta_j^\theta, u)$. -/
noncomputable def irkStepReconstructedInit (tab : ButcherTableau ν) (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (iter : IRKStepIterate n_d n_a ν) : EuclideanSpace ℝ (Fin n_d) :=
  iter.xdNext - Δ • ∑ j : Fin ν, tab.weights j • sys.tildeF (iter.α j) (iter.β j) u
theorem irkStepReconstructedInit_def (tab : ButcherTableau ν) (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    sys.irkStepReconstructedInit tab Δ u = fun iter ↦
      iter.xdNext - Δ • ∑ j : Fin ν, tab.weights j • sys.tildeF (iter.α j) (iter.β j) u := by rfl
@[simp, grind =] theorem irkStepReconstructedInit_apply (tab : ButcherTableau ν) (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (iter : IRKStepIterate n_d n_a ν) :
    sys.irkStepReconstructedInit tab Δ u iter =
      iter.xdNext - Δ • ∑ j : Fin ν, tab.weights j • sys.tildeF (iter.α j) (iter.β j) u := by rfl

/-- Combined $(\nu + 1)$-tuple of reconstructed initial dynamic states
$(\hat{x}_d^{n, 1}(\theta), \dots, \hat{x}_d^{n, \nu}(\theta), \hat{x}_d^{n, \nu+1}(\theta))$
indexed by `Fin (ν + 1)` via `Fin.lastCases`. -/
noncomputable def irkReconstructedInit (tab : ButcherTableau ν) (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (iter : IRKStepIterate n_d n_a ν)
    (j : Fin (ν + 1)) : EuclideanSpace ℝ (Fin n_d) :=
  Fin.lastCases (sys.irkStepReconstructedInit tab Δ u iter)
    (sys.irkStageReconstructedInit tab Δ u iter) j
theorem irkReconstructedInit_def (tab : ButcherTableau ν) (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (iter : IRKStepIterate n_d n_a ν) :
    sys.irkReconstructedInit tab Δ u iter =
      Fin.lastCases (sys.irkStepReconstructedInit tab Δ u iter)
        (sys.irkStageReconstructedInit tab Δ u iter) := by rfl
theorem irkReconstructedInit_apply (tab : ButcherTableau ν) (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (iter : IRKStepIterate n_d n_a ν) (j : Fin (ν + 1)) :
    sys.irkReconstructedInit tab Δ u iter j =
      Fin.lastCases (sys.irkStepReconstructedInit tab Δ u iter)
        (sys.irkStageReconstructedInit tab Δ u iter) j := by rfl
@[simp, grind =] theorem irkReconstructedInit_castSucc (tab : ButcherTableau ν) (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (iter : IRKStepIterate n_d n_a ν) (j : Fin ν) :
    sys.irkReconstructedInit tab Δ u iter j.castSucc =
      sys.irkStageReconstructedInit tab Δ u iter j := by
  rw [irkReconstructedInit_apply, Fin.lastCases_castSucc]
@[simp, grind =] theorem irkReconstructedInit_last (tab : ButcherTableau ν) (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (iter : IRKStepIterate n_d n_a ν) :
    sys.irkReconstructedInit tab Δ u iter (Fin.last ν) =
      sys.irkStepReconstructedInit tab Δ u iter := by
  rw [irkReconstructedInit_apply, Fin.lastCases_last]

/-- All $\nu + 1$ reconstructed initial states $\hat{x}_d^{n, j}(\theta)$ equal $x_d^n$ iff the
iterate satisfies all $\nu$ dynamic stage equations and the next-step dynamic readout equation. -/
theorem irkReconstructedInit_eq_iff (tab : ButcherTableau ν) (Δ : ℝ)
    (xdInit : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m))
    (iter : IRKStepIterate n_d n_a ν) :
    (∀ j : Fin (ν + 1), sys.irkReconstructedInit tab Δ u iter j = xdInit) ↔
      (∀ j : Fin ν,
        iter.α j = xdInit + Δ • ∑ i : Fin ν, tab.matrix j i • sys.tildeF (iter.α i) (iter.β i) u) ∧
      iter.xdNext =
        xdInit + Δ • ∑ j : Fin ν, tab.weights j • sys.tildeF (iter.α j) (iter.β j) u := by
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hstage, hstep⟩ j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
  · simpa [irkReconstructedInit_castSucc, irkStageReconstructedInit_apply, sub_eq_iff_eq_add]
      using h j.castSucc
  · simpa [irkReconstructedInit_last, irkStepReconstructedInit_apply, sub_eq_iff_eq_add]
      using h (Fin.last ν)
  · simpa [irkReconstructedInit_last, irkStepReconstructedInit_apply, sub_eq_iff_eq_add]
      using hstep
  · simpa [irkReconstructedInit_castSucc, irkStageReconstructedInit_apply, sub_eq_iff_eq_add]
      using hstage i

/-- Dynamic training loss over $D_\eta^d = \{x_d^{n,1}, \dots, x_d^{n,\eta}\}$ given by
$\mathcal{L}_d(\theta, \eta) := \frac{1}{\eta(\nu + 1)} \sum_{k=1}^\eta \sum_{j=1}^{\nu+1}
\|x_d^{n,k} - \hat{x}_d^{n,j}(\theta)\|^2$. -/
noncomputable def dynamicLoss (tab : ButcherTableau ν) (Δ : ℝ)
    (xdSamples : Fin η → EuclideanSpace ℝ (Fin n_d)) (uSamples : Fin η → EuclideanSpace ℝ (Fin m))
    (iterSamples : Fin η → IRKStepIterate n_d n_a ν) : ℝ :=
  (1 / ((η : ℝ) * ((ν : ℝ) + 1))) * ∑ k : Fin η, ∑ j : Fin (ν + 1),
    ‖xdSamples k - sys.irkReconstructedInit tab Δ (uSamples k) (iterSamples k) j‖ ^ 2
theorem dynamicLoss_def (tab : ButcherTableau ν) (Δ : ℝ)
    (xdSamples : Fin η → EuclideanSpace ℝ (Fin n_d))
    (uSamples : Fin η → EuclideanSpace ℝ (Fin m)) :
    sys.dynamicLoss tab Δ xdSamples uSamples = fun iterSamples ↦
      (1 / ((η : ℝ) * ((ν : ℝ) + 1))) * ∑ k : Fin η, ∑ j : Fin (ν + 1),
        ‖xdSamples k - sys.irkReconstructedInit tab Δ (uSamples k) (iterSamples k) j‖ ^ 2 := by
  rfl
@[simp, grind =] theorem dynamicLoss_apply (tab : ButcherTableau ν) (Δ : ℝ)
    (xdSamples : Fin η → EuclideanSpace ℝ (Fin n_d)) (uSamples : Fin η → EuclideanSpace ℝ (Fin m))
    (iterSamples : Fin η → IRKStepIterate n_d n_a ν) :
    sys.dynamicLoss tab Δ xdSamples uSamples iterSamples =
      (1 / ((η : ℝ) * ((ν : ℝ) + 1))) * ∑ k : Fin η, ∑ j : Fin (ν + 1),
        ‖xdSamples k - sys.irkReconstructedInit tab Δ (uSamples k) (iterSamples k) j‖ ^ 2 := by
  rfl
/-- The dynamic loss $\mathcal{L}_d(\theta, \eta)$ is non-negative for all datasets and iterates. -/
theorem dynamicLoss_nonneg (tab : ButcherTableau ν) (Δ : ℝ)
    (xdSamples : Fin η → EuclideanSpace ℝ (Fin n_d)) (uSamples : Fin η → EuclideanSpace ℝ (Fin m))
    (iterSamples : Fin η → IRKStepIterate n_d n_a ν) :
    0 ≤ sys.dynamicLoss tab Δ xdSamples uSamples iterSamples := by
  rw [dynamicLoss_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- For $\eta > 0$, $\mathcal{L}_d(\theta, \eta) = 0$ iff every sample $k$ satisfies all $\nu$
dynamic stage equations and the next-step dynamic update equation of the IRK scheme. -/
theorem dynamicLoss_eq_zero_iff [NeZero η] (tab : ButcherTableau ν) (Δ : ℝ)
    (xdSamples : Fin η → EuclideanSpace ℝ (Fin n_d)) (uSamples : Fin η → EuclideanSpace ℝ (Fin m))
    (iterSamples : Fin η → IRKStepIterate n_d n_a ν) :
    sys.dynamicLoss tab Δ xdSamples uSamples iterSamples = 0 ↔
      ∀ k : Fin η,
        (∀ j : Fin ν,
          (iterSamples k).α j = xdSamples k + Δ • ∑ i : Fin ν,
            tab.matrix j i •
              sys.tildeF ((iterSamples k).α i) ((iterSamples k).β i) (uSamples k)) ∧
        (iterSamples k).xdNext = xdSamples k + Δ • ∑ j : Fin ν,
          tab.weights j • sys.tildeF ((iterSamples k).α j) ((iterSamples k).β j) (uSamples k) := by
  have hη : (0 : ℝ) < (η : ℝ) := Nat.cast_pos.mpr (NeZero.pos η)
  have hcoef : (1 / ((η : ℝ) * ((ν : ℝ) + 1))) ≠ 0 := by positivity
  rw [dynamicLoss_apply, mul_eq_zero, or_iff_right hcoef,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, @eq_comm _ (xdSamples _),
    sys.irkReconstructedInit_eq_iff]

/-- Total norm residual across all $\nu$ internal algebraic stage constraints and the next-step
algebraic constraint: $\sum_{j=1}^\nu \|\tilde{g}(\alpha_j^\theta, \beta_j^\theta)\| +
\|\tilde{g}(x_d^{n+1,\theta}, x_a^{n+1,\theta})\|$. -/
noncomputable def algebraicResidualSum (iter : IRKStepIterate n_d n_a ν) : ℝ :=
  (∑ j : Fin ν, ‖sys.tildeG (iter.α j) (iter.β j)‖) + ‖sys.tildeG iter.xdNext iter.xaNext‖
theorem algebraicResidualSum_def :
    sys.algebraicResidualSum = fun (iter : IRKStepIterate n_d n_a ν) ↦
      (∑ j : Fin ν, ‖sys.tildeG (iter.α j) (iter.β j)‖) +
        ‖sys.tildeG iter.xdNext iter.xaNext‖ := by rfl
@[simp, grind =] theorem algebraicResidualSum_apply (iter : IRKStepIterate n_d n_a ν) :
    sys.algebraicResidualSum iter =
      (∑ j : Fin ν, ‖sys.tildeG (iter.α j) (iter.β j)‖) +
        ‖sys.tildeG iter.xdNext iter.xaNext‖ := by rfl
/-- The algebraic residual sum is non-negative for every IRK iterate. -/
theorem algebraicResidualSum_nonneg (iter : IRKStepIterate n_d n_a ν) :
    0 ≤ sys.algebraicResidualSum iter := by
  rw [algebraicResidualSum_apply]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
/-- The algebraic residual sum vanishes iff every stage pair $(\alpha_j^\theta, \beta_j^\theta)$
and the next-step pair $(x_d^{n+1,\theta}, x_a^{n+1,\theta})$ belong to $M$. -/
theorem algebraicResidualSum_eq_zero_iff (iter : IRKStepIterate n_d n_a ν) :
    sys.algebraicResidualSum iter = 0 ↔
      (∀ j : Fin ν, (iter.α j, iter.β j) ∈ sys.algebraicManifold) ∧
        (iter.xdNext, iter.xaNext) ∈ sys.algebraicManifold := by
  rw [algebraicResidualSum_apply,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  simp [mem_algebraicManifold_iff]

/-- Single-iterate algebraic loss transformed by $\tilde{\ell} : \mathbb{R} \to \mathbb{R}$:
$\mathcal{L}_a(\theta, \eta) := \frac{1}{\nu + 1} \tilde{\ell}\left(\sum_{j=1}^\nu
\|\tilde{g}(\alpha_j^\theta, \beta_j^\theta)\| +
\|\tilde{g}(x_d^{n+1,\theta}, x_a^{n+1,\theta})\|\right)$. -/
noncomputable def algebraicLoss (ellTilde : ℝ → ℝ) (iter : IRKStepIterate n_d n_a ν) : ℝ :=
  (1 / ((ν : ℝ) + 1)) * ellTilde (sys.algebraicResidualSum iter)
theorem algebraicLoss_def (ellTilde : ℝ → ℝ) :
    sys.algebraicLoss ellTilde = fun (iter : IRKStepIterate n_d n_a ν) ↦
      (1 / ((ν : ℝ) + 1)) * ellTilde (sys.algebraicResidualSum iter) := by rfl
@[simp, grind =] theorem algebraicLoss_apply (ellTilde : ℝ → ℝ) (iter : IRKStepIterate n_d n_a ν) :
    sys.algebraicLoss ellTilde iter =
      (1 / ((ν : ℝ) + 1)) * ellTilde (sys.algebraicResidualSum iter) := by rfl
/-- The algebraic loss $\mathcal{L}_a$ is non-negative whenever $\tilde{\ell}$ is non-negative on
$\mathbb{R}_{\ge 0}$. -/
theorem algebraicLoss_nonneg {ellTilde : ℝ → ℝ} (hℓ : ∀ s ≥ 0, 0 ≤ ellTilde s)
    (iter : IRKStepIterate n_d n_a ν) : 0 ≤ sys.algebraicLoss ellTilde iter := by
  rw [algebraicLoss_apply]
  exact mul_nonneg (by positivity) (hℓ _ (sys.algebraicResidualSum_nonneg iter))
/-- When $\tilde{\ell}(0) = 0$ and $\tilde{\ell}$ is strictly increasing on $\mathbb{R}_{\ge 0}$,
`algebraicLoss` vanishes iff all internal stage pairs and the next-step pair belong to $M$. -/
theorem algebraicLoss_eq_zero_iff {ellTilde : ℝ → ℝ}
    (hℓ0 : ellTilde 0 = 0) (hmono : StrictMonoOn ellTilde (Set.Ici 0))
    (iter : IRKStepIterate n_d n_a ν) :
    sys.algebraicLoss ellTilde iter = 0 ↔
      (∀ j : Fin ν, (iter.α j, iter.β j) ∈ sys.algebraicManifold) ∧
        (iter.xdNext, iter.xaNext) ∈ sys.algebraicManifold := by
  have hcoef : (1 / ((ν : ℝ) + 1)) ≠ 0 := by positivity
  rw [algebraicLoss_apply, mul_eq_zero, or_iff_right hcoef, ← sys.algebraicResidualSum_eq_zero_iff]
  refine ⟨fun h ↦ hmono.injOn (sys.algebraicResidualSum_nonneg iter)
    (Set.mem_Ici.mpr le_rfl) (h.trans hℓ0.symm), fun h ↦ by rw [h, hℓ0]⟩

/-- Empirical batch average of the algebraic loss across an $\eta$-sample dataset:
$\frac{1}{\eta} \sum_{k=1}^\eta \mathcal{L}_a(\theta, k)$. -/
noncomputable def batchAlgebraicLoss (ellTilde : ℝ → ℝ)
    (iterSamples : Fin η → IRKStepIterate n_d n_a ν) : ℝ :=
  (1 / (η : ℝ)) * ∑ k : Fin η, sys.algebraicLoss ellTilde (iterSamples k)
theorem batchAlgebraicLoss_def (ellTilde : ℝ → ℝ) :
    sys.batchAlgebraicLoss (η := η) ellTilde =
      fun (iterSamples : Fin η → IRKStepIterate n_d n_a ν) ↦
        (1 / (η : ℝ)) * ∑ k : Fin η, sys.algebraicLoss ellTilde (iterSamples k) := by rfl
@[grind =] theorem batchAlgebraicLoss_apply (ellTilde : ℝ → ℝ)
    (iterSamples : Fin η → IRKStepIterate n_d n_a ν) :
    sys.batchAlgebraicLoss ellTilde iterSamples =
      (1 / (η : ℝ)) * ∑ k : Fin η, sys.algebraicLoss ellTilde (iterSamples k) := by rfl
/-- For a single-sample batch ($\eta = 1$), `batchAlgebraicLoss` coincides with `algebraicLoss`
at sample `0 : Fin 1`. -/
@[simp, grind =] theorem batchAlgebraicLoss_fin_one (ellTilde : ℝ → ℝ)
    (iterSamples : Fin 1 → IRKStepIterate n_d n_a ν) :
    sys.batchAlgebraicLoss ellTilde iterSamples = sys.algebraicLoss ellTilde (iterSamples 0) := by
  rw [batchAlgebraicLoss_apply, Nat.cast_one, div_one, one_mul, Fin.sum_univ_one]
/-- The batch algebraic loss is non-negative whenever $\tilde{\ell}$ is non-negative on
$\mathbb{R}_{\ge 0}$. -/
theorem batchAlgebraicLoss_nonneg {ellTilde : ℝ → ℝ} (hℓ : ∀ s ≥ 0, 0 ≤ ellTilde s)
    (iterSamples : Fin η → IRKStepIterate n_d n_a ν) :
    0 ≤ sys.batchAlgebraicLoss ellTilde iterSamples := by
  rw [batchAlgebraicLoss_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ sys.algebraicLoss_nonneg hℓ (iterSamples k))
/-- For $\eta > 0$ and strictly increasing $\tilde{\ell}$ on $\mathbb{R}_{\ge 0}$ with
$\tilde{\ell}(0) = 0$, `batchAlgebraicLoss` vanishes iff every sample's stage and step pairs lie
in $M$. -/
theorem batchAlgebraicLoss_eq_zero_iff [NeZero η] {ellTilde : ℝ → ℝ}
    (hℓ0 : ellTilde 0 = 0) (hmono : StrictMonoOn ellTilde (Set.Ici 0))
    (iterSamples : Fin η → IRKStepIterate n_d n_a ν) :
    sys.batchAlgebraicLoss ellTilde iterSamples = 0 ↔
      ∀ k : Fin η,
        (∀ j : Fin ν, ((iterSamples k).α j, (iterSamples k).β j) ∈ sys.algebraicManifold) ∧
          ((iterSamples k).xdNext, (iterSamples k).xaNext) ∈ sys.algebraicManifold := by
  have hη : (0 : ℝ) < (η : ℝ) := Nat.cast_pos.mpr (NeZero.pos η)
  have hcoef : (1 / (η : ℝ)) ≠ 0 := by positivity
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hℓnonneg : ∀ s ≥ 0, 0 ≤ ellTilde s := fun s hs ↦ by
    rw [← hℓ0]; exact hmono.monotoneOn h0mem hs hs
  rw [batchAlgebraicLoss_apply, mul_eq_zero, or_iff_right hcoef,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ sys.algebraicLoss_nonneg hℓnonneg (iterSamples k))]
  simp only [Finset.mem_univ, forall_true_left, sys.algebraicLoss_eq_zero_iff hℓ0 hmono]

end PowerSystemNDAE

/-! ### Section 3.3: Loss Aggregation Operators, Penalty Loss, and Optimal Parameters -/

/-- Predicate for a two-argument loss aggregation operator
$l : \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ satisfying
$l(0, 0) = 0$, non-negativity on $\mathbb{R}_{\ge 0}^2$, and coordinatewise monotonicity. -/
def IsLossAggregator (l : ℝ → ℝ → ℝ) : Prop :=
  l 0 0 = 0 ∧ (∀ s₁ ≥ 0, ∀ s₂ ≥ 0, 0 ≤ l s₁ s₂) ∧
    (∀ s₂ ≥ 0, MonotoneOn (fun s₁ ↦ l s₁ s₂) (Set.Ici 0)) ∧
    (∀ s₁ ≥ 0, MonotoneOn (fun s₂ ↦ l s₁ s₂) (Set.Ici 0))
theorem isLossAggregator_def (l : ℝ → ℝ → ℝ) :
    IsLossAggregator l =
      (l 0 0 = 0 ∧ (∀ s₁ ≥ 0, ∀ s₂ ≥ 0, 0 ≤ l s₁ s₂) ∧
        (∀ s₂ ≥ 0, MonotoneOn (fun s₁ ↦ l s₁ s₂) (Set.Ici 0)) ∧
        (∀ s₁ ≥ 0, MonotoneOn (fun s₂ ↦ l s₁ s₂) (Set.Ici 0))) := by rfl
@[simp, grind =] theorem isLossAggregator_iff {l : ℝ → ℝ → ℝ} :
    IsLossAggregator l ↔
      l 0 0 = 0 ∧ (∀ s₁ ≥ 0, ∀ s₂ ≥ 0, 0 ≤ l s₁ s₂) ∧
        (∀ s₂ ≥ 0, MonotoneOn (fun s₁ ↦ l s₁ s₂) (Set.Ici 0)) ∧
        (∀ s₁ ≥ 0, MonotoneOn (fun s₂ ↦ l s₁ s₂) (Set.Ici 0)) := by rw [isLossAggregator_def]
/-- Any loss aggregator $l$ with strictly increasing boundary sections $s_1 \mapsto l(s_1, 0)$ and
$s_2 \mapsto l(0, s_2)$ on $\mathbb{R}_{\ge 0}$ vanishes at $(L_d, L_a) \in \mathbb{R}_{\ge 0}^2$
iff $L_d = 0$ and $L_a = 0$. -/
theorem IsLossAggregator.eq_zero_iff_of_strictMonoOn {l : ℝ → ℝ → ℝ} (hl : IsLossAggregator l)
    (hstrict₁ : StrictMonoOn (fun s₁ ↦ l s₁ 0) (Set.Ici 0))
    (hstrict₂ : StrictMonoOn (fun s₂ ↦ l 0 s₂) (Set.Ici 0))
    {Ld La : ℝ} (hLd : 0 ≤ Ld) (hLa : 0 ≤ La) :
    l Ld La = 0 ↔ Ld = 0 ∧ La = 0 := by
  rcases isLossAggregator_iff.mp hl with ⟨h00, hnonneg, hmono₁, hmono₂⟩
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  refine ⟨fun hzero ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, h00]⟩
  have hLd0 : l Ld 0 = 0 := le_antisymm
    ((hmono₂ Ld hLd h0mem hLa hLa).trans_eq hzero) (hnonneg Ld hLd 0 le_rfl)
  have hLa0 : l 0 La = 0 := le_antisymm
    ((hmono₁ La hLa h0mem hLd hLd).trans_eq hzero) (hnonneg 0 le_rfl La hLa)
  exact ⟨hstrict₁.injOn hLd h0mem (hLd0.trans h00.symm),
    hstrict₂.injOn hLa h0mem (hLa0.trans h00.symm)⟩

/-- Weighted linear penalty loss $\mathcal{L}(\theta, \eta) :=
w_d \mathcal{L}_d(\theta, \eta) + w_a \mathcal{L}_a(\theta, \eta)$. -/
def penaltyLoss (wd wa Ld La : ℝ) : ℝ := wd * Ld + wa * La
theorem penaltyLoss_def (wd wa : ℝ) : penaltyLoss wd wa = fun Ld La ↦ wd * Ld + wa * La := by rfl
@[simp, grind =] theorem penaltyLoss_apply (wd wa Ld La : ℝ) :
    penaltyLoss wd wa Ld La = wd * Ld + wa * La := by rfl
/-- Evaluating `penaltyLoss` at $(0, 0)$ yields $0$ for any weights $w_d, w_a$. -/
theorem penaltyLoss_zero_zero (wd wa : ℝ) : penaltyLoss wd wa 0 0 = 0 := by simp [penaltyLoss_apply]
/-- For $w_d, w_a \ge 0$ and $L_d, L_a \ge 0$, `penaltyLoss wd wa Ld La` is non-negative. -/
theorem penaltyLoss_nonneg {wd wa Ld La : ℝ}
    (hwd : 0 ≤ wd) (hwa : 0 ≤ wa) (hLd : 0 ≤ Ld) (hLa : 0 ≤ La) :
    0 ≤ penaltyLoss wd wa Ld La := by
  rw [penaltyLoss_apply]; exact add_nonneg (mul_nonneg hwd hLd) (mul_nonneg hwa hLa)
/-- For $w_d, w_a \ge 0$, $(L_d, L_a) \mapsto w_d L_d + w_a L_a$ satisfies `IsLossAggregator`. -/
theorem isLossAggregator_penaltyLoss {wd wa : ℝ} (hwd : 0 ≤ wd) (hwa : 0 ≤ wa) :
    IsLossAggregator (penaltyLoss wd wa) := by
  rw [isLossAggregator_iff]
  refine ⟨penaltyLoss_zero_zero wd wa,
    fun s₁ hs₁ s₂ hs₂ ↦ penaltyLoss_nonneg hwd hwa hs₁ hs₂, ?_, ?_⟩
  · intro s₂ _ a _ b _ hab; simp only [penaltyLoss_apply]; nlinarith
  · intro s₁ _ a _ b _ hab; simp only [penaltyLoss_apply]; nlinarith
/-- For strictly positive penalty weights $w_d, w_a > 0$ and non-negative component losses
$L_d, L_a \ge 0$, `penaltyLoss wd wa Ld La` vanishes iff $L_d = 0$ and $L_a = 0$. -/
theorem penaltyLoss_eq_zero_iff {wd wa Ld La : ℝ}
    (hwd : 0 < wd) (hwa : 0 < wa) (hLd : 0 ≤ Ld) (hLa : 0 ≤ La) :
    penaltyLoss wd wa Ld La = 0 ↔ Ld = 0 ∧ La = 0 := by
  rw [penaltyLoss_apply,
    add_eq_zero_iff_of_nonneg (mul_nonneg hwd.le hLd) (mul_nonneg hwa.le hLa),
    mul_eq_zero, mul_eq_zero, or_iff_right hwd.ne', or_iff_right hwa.ne']

/-- Global optimality predicate $\hat{\theta} \in \arg\min_{\theta \in \Theta} \mathcal{L}(\theta)$
for neural network parameter estimation. -/
def IsOptimalParameter {Θ : Type*} (loss : Θ → ℝ) (thetaHat : Θ) : Prop :=
  ∀ θ : Θ, loss thetaHat ≤ loss θ
theorem isOptimalParameter_def {Θ : Type*} (loss : Θ → ℝ) (thetaHat : Θ) :
    IsOptimalParameter loss thetaHat = ∀ θ : Θ, loss thetaHat ≤ loss θ := by rfl
@[simp, grind =] theorem isOptimalParameter_iff {Θ : Type*} {loss : Θ → ℝ} {thetaHat : Θ} :
    IsOptimalParameter loss thetaHat ↔ ∀ θ : Θ, loss thetaHat ≤ loss θ := by
  rw [isOptimalParameter_def]
/-- Equivalence between `IsOptimalParameter` and Mathlib's `IsMinOn` on `Set.univ`. -/
theorem isOptimalParameter_iff_isMinOn_univ {Θ : Type*} (loss : Θ → ℝ) (thetaHat : Θ) :
    IsOptimalParameter loss thetaHat ↔ IsMinOn loss Set.univ thetaHat :=
  ⟨fun h θ _ ↦ h θ, fun h θ ↦ h (Set.mem_univ θ)⟩

namespace PowerSystemNDAE

variable {n_d n_a m n_f n_g ν η : ℕ} (sys : PowerSystemNDAE n_d n_a m n_f n_g)

/-- **Zero Batch Penalty Loss Characterizes Exact IRK NDAE Step Solutions**:
For $w_d, w_a > 0$, $\eta > 0$, and strictly increasing $\tilde{\ell}$ on $\mathbb{R}_{\ge 0}$ with
$\tilde{\ell}(0) = 0$, the batch penalty loss vanishes iff every sample satisfies
`sys.IsIRKStepSolution`. -/
theorem penaltyLoss_eq_zero_iff_isIRKStepSolution [NeZero η]
    {wd wa : ℝ} (hwd : 0 < wd) (hwa : 0 < wa)
    {ellTilde : ℝ → ℝ} (hℓ0 : ellTilde 0 = 0) (hmono : StrictMonoOn ellTilde (Set.Ici 0))
    (tab : ButcherTableau ν) (Δ : ℝ) (xdSamples : Fin η → EuclideanSpace ℝ (Fin n_d))
    (uSamples : Fin η → EuclideanSpace ℝ (Fin m))
    (iterSamples : Fin η → IRKStepIterate n_d n_a ν) :
    penaltyLoss wd wa (sys.dynamicLoss tab Δ xdSamples uSamples iterSamples)
        (sys.batchAlgebraicLoss ellTilde iterSamples) = 0 ↔
      ∀ k : Fin η, sys.IsIRKStepSolution tab Δ (xdSamples k) (uSamples k) (iterSamples k) := by
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hℓnonneg : ∀ s ≥ 0, 0 ≤ ellTilde s := fun s hs ↦ by
    rw [← hℓ0]; exact hmono.monotoneOn h0mem hs hs
  rw [penaltyLoss_eq_zero_iff hwd hwa
    (sys.dynamicLoss_nonneg tab Δ xdSamples uSamples iterSamples)
    (sys.batchAlgebraicLoss_nonneg hℓnonneg iterSamples),
    sys.dynamicLoss_eq_zero_iff, sys.batchAlgebraicLoss_eq_zero_iff hℓ0 hmono]
  simp only [isIRKStepSolution_iff, mem_algebraicManifold_iff]
  exact ⟨fun ⟨hdyn, halg⟩ k ↦ ⟨fun j ↦ ⟨(hdyn k).1 j, (halg k).1 j⟩, (hdyn k).2, (halg k).2⟩,
    fun h ↦ ⟨fun k ↦ ⟨fun j ↦ ((h k).1 j).1, (h k).2.1⟩,
      fun k ↦ ⟨fun j ↦ ((h k).1 j).2, (h k).2.2⟩⟩⟩

/-- **Single-Sample Zero Penalty Loss Characterizes Exact IRK NDAE Step Solutions**:
Evaluating `dynamicLoss` on a singleton sample ($\eta = 1$) and `algebraicLoss` directly on `iter`,
the penalty loss $w_d \mathcal{L}_d + w_a \mathcal{L}_a$ vanishes iff `iter` satisfies
`sys.IsIRKStepSolution`. -/
theorem singlePenaltyLoss_eq_zero_iff_isIRKStepSolution
    {wd wa : ℝ} (hwd : 0 < wd) (hwa : 0 < wa)
    {ellTilde : ℝ → ℝ} (hℓ0 : ellTilde 0 = 0) (hmono : StrictMonoOn ellTilde (Set.Ici 0))
    (tab : ButcherTableau ν) (Δ : ℝ) (xdInit : EuclideanSpace ℝ (Fin n_d))
    (u : EuclideanSpace ℝ (Fin m)) (iter : IRKStepIterate n_d n_a ν) :
    penaltyLoss wd wa
        (sys.dynamicLoss tab Δ (fun _ : Fin 1 ↦ xdInit) (fun _ : Fin 1 ↦ u)
          (fun _ : Fin 1 ↦ iter))
        (sys.algebraicLoss ellTilde iter) = 0 ↔
      sys.IsIRKStepSolution tab Δ xdInit u iter := by
  rw [← sys.batchAlgebraicLoss_fin_one ellTilde (fun _ : Fin 1 ↦ iter),
    sys.penaltyLoss_eq_zero_iff_isIRKStepSolution hwd hwa hℓ0 hmono]
  exact ⟨fun h ↦ h 0, fun h k ↦ by fin_cases k; exact h⟩

/-- **Optimal Parameter Characterization of Exact IRK NDAE Satisfaction**:
If a realizable parameter $\theta^\star \in \Theta$ generates exact IRK step solutions across all
$\eta > 0$ samples, then every global minimizer $\hat{\theta} \in \Theta$ of the penalty loss
satisfies the exact IRK NDAE equations on every sample. -/
theorem isIRKStepSolution_of_isOptimalParameter [NeZero η] {Θ : Type*}
    {wd wa : ℝ} (hwd : 0 < wd) (hwa : 0 < wa)
    {ellTilde : ℝ → ℝ} (hℓ0 : ellTilde 0 = 0) (hmono : StrictMonoOn ellTilde (Set.Ici 0))
    (tab : ButcherTableau ν) (Δ : ℝ) (xdSamples : Fin η → EuclideanSpace ℝ (Fin n_d))
    (uSamples : Fin η → EuclideanSpace ℝ (Fin m))
    (iterParam : Θ → Fin η → IRKStepIterate n_d n_a ν) {thetaStar thetaHat : Θ}
    (hexact : ∀ k : Fin η,
      sys.IsIRKStepSolution tab Δ (xdSamples k) (uSamples k) (iterParam thetaStar k))
    (hopt : IsOptimalParameter (fun θ ↦
      penaltyLoss wd wa (sys.dynamicLoss tab Δ xdSamples uSamples (iterParam θ))
        (sys.batchAlgebraicLoss ellTilde (iterParam θ))) thetaHat) :
    ∀ k : Fin η,
      sys.IsIRKStepSolution tab Δ (xdSamples k) (uSamples k) (iterParam thetaHat k) := by
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hℓnonneg : ∀ s ≥ 0, 0 ≤ ellTilde s := fun s hs ↦ by
    rw [← hℓ0]; exact hmono.monotoneOn h0mem hs hs
  have hLNonneg : 0 ≤ penaltyLoss wd wa
      (sys.dynamicLoss tab Δ xdSamples uSamples (iterParam thetaHat))
      (sys.batchAlgebraicLoss ellTilde (iterParam thetaHat)) :=
    penaltyLoss_nonneg hwd.le hwa.le
      (sys.dynamicLoss_nonneg tab Δ xdSamples uSamples (iterParam thetaHat))
      (sys.batchAlgebraicLoss_nonneg hℓnonneg (iterParam thetaHat))
  have hLStar : penaltyLoss wd wa
      (sys.dynamicLoss tab Δ xdSamples uSamples (iterParam thetaStar))
      (sys.batchAlgebraicLoss ellTilde (iterParam thetaStar)) = 0 :=
    (sys.penaltyLoss_eq_zero_iff_isIRKStepSolution hwd hwa hℓ0 hmono tab Δ
      xdSamples uSamples (iterParam thetaStar)).mpr hexact
  rw [isOptimalParameter_iff] at hopt
  have hLHat : penaltyLoss wd wa
      (sys.dynamicLoss tab Δ xdSamples uSamples (iterParam thetaHat))
      (sys.batchAlgebraicLoss ellTilde (iterParam thetaHat)) = 0 :=
    le_antisymm ((hopt thetaStar).trans_eq hLStar) hLNonneg
  exact (sys.penaltyLoss_eq_zero_iff_isIRKStepSolution hwd hwa hℓ0 hmono tab Δ
    xdSamples uSamples (iterParam thetaHat)).mp hLHat

/-- Euclidean parameter-space specialization ($\theta \in \mathbb{R}^{n_\theta}$) of
`isIRKStepSolution_of_isOptimalParameter`: any global minimizer
$\hat{\theta} \in \mathbb{R}^{n_\theta}$ of the penalty loss over a realizable Euclidean parameter
family produces exact IRK NDAE step solutions across all $\eta$ samples. -/
theorem isIRKStepSolution_of_isOptimalParameter_euclidean [NeZero η] {n_θ : ℕ}
    {wd wa : ℝ} (hwd : 0 < wd) (hwa : 0 < wa)
    {ellTilde : ℝ → ℝ} (hℓ0 : ellTilde 0 = 0) (hmono : StrictMonoOn ellTilde (Set.Ici 0))
    (tab : ButcherTableau ν) (Δ : ℝ) (xdSamples : Fin η → EuclideanSpace ℝ (Fin n_d))
    (uSamples : Fin η → EuclideanSpace ℝ (Fin m))
    (iterParam : EuclideanSpace ℝ (Fin n_θ) → Fin η → IRKStepIterate n_d n_a ν)
    {thetaStar thetaHat : EuclideanSpace ℝ (Fin n_θ)}
    (hexact : ∀ k : Fin η,
      sys.IsIRKStepSolution tab Δ (xdSamples k) (uSamples k) (iterParam thetaStar k))
    (hopt : IsOptimalParameter (fun θ ↦
      penaltyLoss wd wa (sys.dynamicLoss tab Δ xdSamples uSamples (iterParam θ))
        (sys.batchAlgebraicLoss ellTilde (iterParam θ))) thetaHat) :
    ∀ k : Fin η,
      sys.IsIRKStepSolution tab Δ (xdSamples k) (uSamples k) (iterParam thetaHat k) :=
  sys.isIRKStepSolution_of_isOptimalParameter hwd hwa hℓ0 hmono tab Δ
    xdSamples uSamples iterParam hexact hopt

end PowerSystemNDAE

end Papers.arxiv_2312_07707
