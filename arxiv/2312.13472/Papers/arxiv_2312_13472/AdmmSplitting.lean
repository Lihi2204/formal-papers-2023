module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin Zheng, "Task Planning for Multiple
   Item Insertion using ADMM", arXiv:2312.13472 (v1, 2023-12-20),
   https://arxiv.org/abs/2312.13472. Original paper copyright (c) 2023 Gavin Zheng, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import PaperLib.Optimization.ADMM.Convergence
public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Metric-Weighted Consensus ADMM for Mixed-Integer Nonlinear Programs

This module formalizes the mathematical optimization foundations and metric-weighted consensus
Alternating Direction Method of Multipliers (ADMM) splitting scheme for parameterized mixed-integer
nonlinear programs (MINLPs) presented in Gavin Zheng, *Task Planning for Multiple Item Insertion
using ADMM*, `arXiv:2312.13472v1`:

1. **Joint primal carrier and parameterized MINLP formulation**: continuous/discrete block
   projections `contPart`, `binPart`, constructor `mkPrimal`, isometric block equivalence
   `primalEquiv`, parameterized `MinlpProblem` families, exact feasibility predicates
   (`IsMinlpFeasible`, `IsMipSubFeasible`, `IsNlpSubFeasible`, `IsMicpRelaxFeasible`), convex
   relaxation geometry (`IsMicpProperty`, `convex_micpRelaxFeasibleSet`), and guarded optimal-value
   relaxation lower bounds (`nlpSub_sInf_le_minlp_sInf`, `nlpSub_sInf_eq_minlp_sInf_of_isBinary`).
2. **MPCC complementarity reformulation and degeneracy**: binary complementarity reformulation
   `IsMpccFeasible` via `Complementarity.IsNCPSolution`, exact equivalence with `IsMinlpFeasible`,
   empty strict Slater interior (`mpcc_strict_slater_empty`), and failure of the Linear
   Independence Constraint Qualification at every binary coordinate (`binaryCompl_licq_failure`).
3. **Metric-weighted scaled consensus ADMM**: quadratic penalty `metricNormSq` induced by a
   symmetric positive-definite matrix `G`, Rayleigh coercivity lower bound
   (`exists_pos_mul_norm_sq_le_metricNormSq`), subproblem norm symmetry (`metricNormSq_mip_eq_nlp`),
   scaled completion of the square (`consensusAugLag_scaled_eq`), equivalence of the MIP and NLP
   ADMM subproblems with augmented-Lagrangian minimization, consensus splitting optimality, and
   exact specialization to `ADMM.admmAugLagrangian`, `ADMM.IsAdmmXMin`, `ADMM.IsAdmmZMin`,
   `ADMM.admmDualUpdate`, and $O(1/K)$ ergodic convergence (`convex_consensus_ergodic_rate`) via
   `ADMM.exact_admm_ergodic_rate`.
4. **Adaptive penalty rescaling, consensus certificates, and fuel-bounded runner**: coupled weight
   and scaled-dual update `admmWeightDualUpdate` preserving the unscaled multiplier `G w` and
   positive definiteness of `G`, zero-threshold and fixed-point exactness, sub-half-threshold
   exact binary rounding and Lipschitz nonlinear-constraint bounds
   (`sub_half_consensus_certificate`), and fuel-bounded execution `runAdmmSteps` with
   early-stopping soundness (`runAdmmSteps_sound`).
5. **Non-vacuity and sharpness witnesses**: a concrete mixed-binary problem (`n_x = 1, n_z = 1`)
   reaching exact consensus at the unique global MINLP optimum in one ADMM iteration from a
   fractional initial iterate, and a concrete mixed-integer nonconvex instance (`n_x = 0, n_z = 1`)
   proving that ADMM iterates maintain constant consensus gap `1 / 2` across all iterations, dual
   vectors, and positive-definite penalty matrices.

## Main declarations

- `Papers.arxiv_2312_13472.PrimalVec`, `Papers.arxiv_2312_13472.contPart`,
  `Papers.arxiv_2312_13472.binPart`, `Papers.arxiv_2312_13472.mkPrimal`,
  `Papers.arxiv_2312_13472.primalEquiv`.
- `Papers.arxiv_2312_13472.MinlpProblem`, `Papers.arxiv_2312_13472.IsMinlpFeasible`,
  `Papers.arxiv_2312_13472.IsMipSubFeasible`, `Papers.arxiv_2312_13472.IsNlpSubFeasible`,
  `Papers.arxiv_2312_13472.IsMicpRelaxFeasible`, `Papers.arxiv_2312_13472.IsMicpProperty`,
  `Papers.arxiv_2312_13472.isMinlpFeasible_iff_mip_and_nlp`,
  `Papers.arxiv_2312_13472.convex_micpRelaxFeasibleSet`,
  `Papers.arxiv_2312_13472.nlpSub_sInf_le_minlp_sInf`.
- `Papers.arxiv_2312_13472.IsMpccFeasible`,
  `Papers.arxiv_2312_13472.isBinaryVec_iff_isNCPSolution`,
  `Papers.arxiv_2312_13472.isMpccFeasible_iff_isMinlpFeasible`,
  `Papers.arxiv_2312_13472.mpcc_strict_slater_empty`,
  `Papers.arxiv_2312_13472.binaryCompl_licq_failure`.
- `Papers.arxiv_2312_13472.metricNormSq`, `Papers.arxiv_2312_13472.metricNormSq_mip_eq_nlp`,
  `Papers.arxiv_2312_13472.consensusAugLag`,
  `Papers.arxiv_2312_13472.consensusAugLag_scaled_eq`,
  `Papers.arxiv_2312_13472.mipSubObj`, `Papers.arxiv_2312_13472.IsMipStepMin`,
  `Papers.arxiv_2312_13472.nlpSubObj`, `Papers.arxiv_2312_13472.IsNlpStepMin`,
  `Papers.arxiv_2312_13472.isMipStepMin_iff_consensusAugLag`,
  `Papers.arxiv_2312_13472.isNlpStepMin_iff_consensusAugLag`,
  `Papers.arxiv_2312_13472.convex_consensus_ergodic_rate`.
- `Papers.arxiv_2312_13472.admmDualStep`, `Papers.arxiv_2312_13472.admmWeightDualUpdate`,
  `Papers.arxiv_2312_13472.toEuclideanCLM_admmWeightDualUpdate`,
  `Papers.arxiv_2312_13472.IsConsensusPair`, `Papers.arxiv_2312_13472.consensus_zero_exact`,
  `Papers.arxiv_2312_13472.sub_half_consensus_certificate`,
  `Papers.arxiv_2312_13472.AdmmIterate`, `Papers.arxiv_2312_13472.runAdmmSteps`,
  `Papers.arxiv_2312_13472.runAdmmSteps_sound`.
- `Papers.arxiv_2312_13472.oneStepConsensus_witness`,
  `Papers.arxiv_2312_13472.nonconvexAdmm_nonconvergence_witness`.

## Source correspondence

- `sect_related_work.tex` (Section II-A/B/C):
  - Section II-A (`sect_related_work.tex:2`): ADMM decomposition, convex ergodic convergence
    `convex_consensus_ergodic_rate`, and mixed-integer nonconvex non-convergence witness
    `nonconvexAdmm_nonconvergence_witness`.
  - Section II-B (`sect_related_work.tex:10`): mixed-integer convex relaxation property
    `IsMicpProperty` and `convex_micpRelaxFeasibleSet`.
  - Section II-C (`sect_related_work.tex:16-21`) and Section IV (`sect_learning_algorithm.tex:15`):
    MPCC binary complementarity `IsMpccFeasible`, `isMpccFeasible_iff_isMinlpFeasible`,
    `mpcc_strict_slater_empty`, and `binaryCompl_licq_failure`.
- `sect_learning_algorithm.tex` (Section IV):
  - Equation (8): `MinlpProblem`, `IsMinlpFeasible`,
    `isMinlpFeasible_iff_mip_and_nlp`, `nlpSub_sInf_le_minlp_sInf`.
  - Equations (9)–(11) (`\label{Eqn:Aug_eqn1}`–`\label{Eqn:Aug_eqn3}`): `consensusAugLag`,
    `consensusAugLag_scaled_eq`, `admmDualStep`.
  - Equations (12)–(13):
    `metricNormSq`, `metricNormSq_mip_eq_nlp`, `mipSubObj`, `IsMipStepMin`, `nlpSubObj`,
    `IsNlpStepMin`, `isMipStepMin_iff_consensusAugLag`, `isNlpStepMin_iff_consensusAugLag`.
  - Equation (14) and Algorithm 1:
    `admmWeightDualUpdate`, `toEuclideanCLM_admmWeightDualUpdate`, `IsConsensusPair`,
    `consensus_zero_exact`, `sub_half_consensus_certificate`, `AdmmIterate`, `runAdmmSteps`,
    `runAdmmSteps_sound`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2312_13472

/-! ### Joint Primal Carrier and Block Isometric Decomposition -/

section PrimalCarrier

/-- Joint Euclidean primal variable space `ℝ^{n_x + n_z}` concatenating `n_x` continuous decision
variables and `n_z` binary (or relaxed `[0, 1]`) decision variables. -/
abbrev PrimalVec (n_x n_z : ℕ) : Type := EuclideanSpace ℝ (Fin (n_x + n_z))
theorem primalVec_def (n_x n_z : ℕ) : PrimalVec n_x n_z = EuclideanSpace ℝ (Fin (n_x + n_z)) := rfl

variable {n_x n_z : ℕ}

/-- Continuous coordinate block `x ∈ ℝ^{n_x}` extracted from `y ∈ PrimalVec n_x n_z`. -/
noncomputable def contPart (y : PrimalVec n_x n_z) : EuclideanSpace ℝ (Fin n_x) :=
  WithLp.toLp 2 fun i ↦ y (Fin.castAdd n_z i)
theorem contPart_def (y : PrimalVec n_x n_z) :
    contPart y = WithLp.toLp 2 fun i ↦ y (Fin.castAdd n_z i) := rfl
@[simp, grind =] theorem contPart_apply (y : PrimalVec n_x n_z) (i : Fin n_x) :
    contPart y i = y (Fin.castAdd n_z i) := rfl

/-- Discrete coordinate block `z ∈ ℝ^{n_z}` extracted from `y ∈ PrimalVec n_x n_z`. -/
noncomputable def binPart (y : PrimalVec n_x n_z) : EuclideanSpace ℝ (Fin n_z) :=
  WithLp.toLp 2 fun k ↦ y (Fin.natAdd n_x k)
theorem binPart_def (y : PrimalVec n_x n_z) :
    binPart y = WithLp.toLp 2 fun k ↦ y (Fin.natAdd n_x k) := rfl
@[simp, grind =] theorem binPart_apply (y : PrimalVec n_x n_z) (k : Fin n_z) :
    binPart y k = y (Fin.natAdd n_x k) := rfl

/-- Block constructor assembling `x ∈ ℝ^{n_x}` and `z ∈ ℝ^{n_z}` into `PrimalVec n_x n_z`. -/
noncomputable def mkPrimal (x : EuclideanSpace ℝ (Fin n_x))
    (z : EuclideanSpace ℝ (Fin n_z)) : PrimalVec n_x n_z :=
  WithLp.toLp 2 (Fin.append x.ofLp z.ofLp)
theorem mkPrimal_def (x : EuclideanSpace ℝ (Fin n_x)) (z : EuclideanSpace ℝ (Fin n_z)) :
    mkPrimal x z = WithLp.toLp 2 (Fin.append x.ofLp z.ofLp) := rfl

@[simp, grind =] theorem mkPrimal_castAdd (x : EuclideanSpace ℝ (Fin n_x))
    (z : EuclideanSpace ℝ (Fin n_z)) (i : Fin n_x) :
    mkPrimal x z (Fin.castAdd n_z i) = x i := by simp [mkPrimal_def]
@[simp, grind =] theorem mkPrimal_natAdd (x : EuclideanSpace ℝ (Fin n_x))
    (z : EuclideanSpace ℝ (Fin n_z)) (k : Fin n_z) :
    mkPrimal x z (Fin.natAdd n_x k) = z k := by simp [mkPrimal_def]
@[simp, grind =] theorem contPart_mkPrimal (x : EuclideanSpace ℝ (Fin n_x))
    (z : EuclideanSpace ℝ (Fin n_z)) : contPart (mkPrimal x z) = x := by ext i; simp
@[simp, grind =] theorem binPart_mkPrimal (x : EuclideanSpace ℝ (Fin n_x))
    (z : EuclideanSpace ℝ (Fin n_z)) : binPart (mkPrimal x z) = z := by ext k; simp
@[simp, grind =] theorem mkPrimal_contPart_binPart (y : PrimalVec n_x n_z) :
    mkPrimal (contPart y) (binPart y) = y := by
  ext idx; exact Fin.addCases (fun i ↦ by simp) (fun k ↦ by simp) idx

@[simp, grind =] theorem contPart_zero : contPart (0 : PrimalVec n_x n_z) = 0 := by ext i; simp
@[simp, grind =] theorem binPart_zero : binPart (0 : PrimalVec n_x n_z) = 0 := by ext k; simp
@[simp, grind =] theorem contPart_add (y₁ y₂ : PrimalVec n_x n_z) :
    contPart (y₁ + y₂) = contPart y₁ + contPart y₂ := by ext i; simp
@[simp, grind =] theorem binPart_add (y₁ y₂ : PrimalVec n_x n_z) :
    binPart (y₁ + y₂) = binPart y₁ + binPart y₂ := by ext k; simp
@[simp, grind =] theorem contPart_sub (y₁ y₂ : PrimalVec n_x n_z) :
    contPart (y₁ - y₂) = contPart y₁ - contPart y₂ := by ext i; simp
@[simp, grind =] theorem binPart_sub (y₁ y₂ : PrimalVec n_x n_z) :
    binPart (y₁ - y₂) = binPart y₁ - binPart y₂ := by ext k; simp
@[simp, grind =] theorem contPart_smul (c : ℝ) (y : PrimalVec n_x n_z) :
    contPart (c • y) = c • contPart y := by ext i; simp
@[simp, grind =] theorem binPart_smul (c : ℝ) (y : PrimalVec n_x n_z) :
    binPart (c • y) = c • binPart y := by ext k; simp

@[simp, grind =] theorem mkPrimal_zero :
    mkPrimal (0 : EuclideanSpace ℝ (Fin n_x)) (0 : EuclideanSpace ℝ (Fin n_z)) = 0 := by
  ext idx; exact Fin.addCases (fun i ↦ by simp) (fun k ↦ by simp) idx
theorem mkPrimal_add (x₁ x₂ : EuclideanSpace ℝ (Fin n_x)) (z₁ z₂ : EuclideanSpace ℝ (Fin n_z)) :
    mkPrimal (x₁ + x₂) (z₁ + z₂) = mkPrimal x₁ z₁ + mkPrimal x₂ z₂ := by
  ext idx; exact Fin.addCases (fun i ↦ by simp) (fun k ↦ by simp) idx
theorem mkPrimal_sub (x₁ x₂ : EuclideanSpace ℝ (Fin n_x)) (z₁ z₂ : EuclideanSpace ℝ (Fin n_z)) :
    mkPrimal (x₁ - x₂) (z₁ - z₂) = mkPrimal x₁ z₁ - mkPrimal x₂ z₂ := by
  ext idx; exact Fin.addCases (fun i ↦ by simp) (fun k ↦ by simp) idx
theorem mkPrimal_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n_x)) (z : EuclideanSpace ℝ (Fin n_z)) :
    mkPrimal (c • x) (c • z) = c • mkPrimal x z := by
  ext idx; exact Fin.addCases (fun i ↦ by simp) (fun k ↦ by simp) idx

/-- Inner product decomposition for `mkPrimal` across continuous and discrete blocks. -/
theorem inner_mkPrimal (x₁ x₂ : EuclideanSpace ℝ (Fin n_x)) (z₁ z₂ : EuclideanSpace ℝ (Fin n_z)) :
    ⟪mkPrimal x₁ z₁, mkPrimal x₂ z₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]; simp

/-- Block inner product decomposition of two joint primal vectors. -/
theorem inner_contPart_binPart (y₁ y₂ : PrimalVec n_x n_z) :
    ⟪y₁, y₂⟫_ℝ = ⟪contPart y₁, contPart y₂⟫_ℝ + ⟪binPart y₁, binPart y₂⟫_ℝ := by
  conv_lhs => rw [← mkPrimal_contPart_binPart y₁, ← mkPrimal_contPart_binPart y₂]
  exact inner_mkPrimal _ _ _ _

/-- Squared Euclidean norm identity for `mkPrimal x z`. -/
theorem norm_mkPrimal_sq (x : EuclideanSpace ℝ (Fin n_x)) (z : EuclideanSpace ℝ (Fin n_z)) :
    ‖mkPrimal x z‖ ^ 2 = ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkPrimal, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Pythagorean norm decomposition of a joint primal vector into `contPart` and `binPart`. -/
theorem norm_primalVec_sq (y : PrimalVec n_x n_z) :
    ‖y‖ ^ 2 = ‖contPart y‖ ^ 2 + ‖binPart y‖ ^ 2 := by
  conv_lhs => rw [← mkPrimal_contPart_binPart y]
  exact norm_mkPrimal_sq _ _

theorem norm_contPart_le (y : PrimalVec n_x n_z) : ‖contPart y‖ ≤ ‖y‖ := by
  nlinarith [norm_primalVec_sq y, sq_nonneg ‖binPart y‖, norm_nonneg (contPart y), norm_nonneg y]

theorem norm_binPart_le (y : PrimalVec n_x n_z) : ‖binPart y‖ ≤ ‖y‖ := by
  nlinarith [norm_primalVec_sq y, sq_nonneg ‖contPart y‖, norm_nonneg (binPart y), norm_nonneg y]

/-- Every discrete coordinate magnitude `|binPart y k|` is bounded above by `‖y‖`. -/
theorem abs_binPart_apply_le_norm (y : PrimalVec n_x n_z) (k : Fin n_z) : |binPart y k| ≤ ‖y‖ := by
  have hk : |binPart y k| ≤ ‖binPart y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (binPart y) k
  exact hk.trans (norm_binPart_le y)

/-- Canonical `ℝ`-linear isometric equivalence between
`WithLp 2 (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_z))` and `PrimalVec n_x n_z`. -/
noncomputable def primalEquiv (n_x n_z : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_z)) ≃ₗᵢ[ℝ]
      PrimalVec n_x n_z where
  toFun p := mkPrimal p.ofLp.1 p.ofLp.2
  invFun y := WithLp.toLp 2 (contPart y, binPart y)
  left_inv p := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (contPart_mkPrimal _ _) (binPart_mkPrimal _ _)
  right_inv y := mkPrimal_contPart_binPart y
  map_add' p q := by simpa using mkPrimal_add p.ofLp.1 q.ofLp.1 p.ofLp.2 q.ofLp.2
  map_smul' c p := by simpa using mkPrimal_smul c p.ofLp.1 p.ofLp.2
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖mkPrimal p.ofLp.1 p.ofLp.2‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_mkPrimal_sq, WithLp.prod_norm_sq_eq_of_L2]; rfl

@[simp, grind =] theorem primalEquiv_apply
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_z))) :
    primalEquiv n_x n_z p = mkPrimal p.ofLp.1 p.ofLp.2 := rfl

@[simp, grind =] theorem primalEquiv_symm_apply (y : PrimalVec n_x n_z) :
    (primalEquiv n_x n_z).symm y = WithLp.toLp 2 (contPart y, binPart y) := rfl

end PrimalCarrier

/-! ### Parameterized MINLP Formulation, Subproblems, and Convex Relaxations -/

section MinlpFormulation

/-- Mixed-integer nonlinear program over `PrimalVec n_x n_z` with objective `fObj`, `m_f`
mixed-integer convex inequality constraints `fConv i y ≤ 0`, and `m_b` mixed-integer nonlinear
inequality constraints `bNonlin j y ≤ 0`. Parameterized problem families over `σ` are represented
directly as functions `σ → MinlpProblem n_x n_z m_f m_b`. -/
@[ext]
structure MinlpProblem (n_x n_z m_f m_b : ℕ) where
  /-- Objective function `f_{\mathrm{obj}}(x, z)` to minimize. -/
  fObj : PrimalVec n_x n_z → ℝ
  /-- Mixed-integer convex inequality constraint functions `f_i(x, z) ≤ 0`. -/
  fConv : Fin m_f → PrimalVec n_x n_z → ℝ
  /-- Mixed-integer nonlinear inequality constraint functions `b_j(x, z) ≤ 0`. -/
  bNonlin : Fin m_b → PrimalVec n_x n_z → ℝ

variable {n_x n_z m_f m_b : ℕ}

/-- Full MINLP feasibility: `binPart y ∈ {0, 1}^{n_z}`, `fConv ≤ 0`, and `bNonlin ≤ 0`. -/
def IsMinlpFeasible (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) : Prop :=
  Optimization.IsBinaryVec (WithLp.ofLp (binPart y)) ∧
    (∀ i, P.fConv i y ≤ 0) ∧ ∀ j, P.bNonlin j y ≤ 0
theorem isMinlpFeasible_def (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) :
    IsMinlpFeasible P y = (Optimization.IsBinaryVec (WithLp.ofLp (binPart y)) ∧
      (∀ i, P.fConv i y ≤ 0) ∧ ∀ j, P.bNonlin j y ≤ 0) := rfl
@[simp, grind =] theorem isMinlpFeasible_iff {P : MinlpProblem n_x n_z m_f m_b}
    {y : PrimalVec n_x n_z} : IsMinlpFeasible P y ↔
      Optimization.IsBinaryVec (WithLp.ofLp (binPart y)) ∧
        (∀ i, P.fConv i y ≤ 0) ∧ ∀ j, P.bNonlin j y ≤ 0 := Iff.rfl

/-- MIP ADMM subproblem feasibility: `binPart y ∈ {0, 1}^{n_z}` and `fConv ≤ 0`. -/
def IsMipSubFeasible (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) : Prop :=
  Optimization.IsBinaryVec (WithLp.ofLp (binPart y)) ∧ ∀ i, P.fConv i y ≤ 0
theorem isMipSubFeasible_def (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) :
    IsMipSubFeasible P y =
      (Optimization.IsBinaryVec (WithLp.ofLp (binPart y)) ∧ ∀ i, P.fConv i y ≤ 0) := rfl
@[simp, grind =] theorem isMipSubFeasible_iff {P : MinlpProblem n_x n_z m_f m_b}
    {y : PrimalVec n_x n_z} : IsMipSubFeasible P y ↔
      Optimization.IsBinaryVec (WithLp.ofLp (binPart y)) ∧ ∀ i, P.fConv i y ≤ 0 := Iff.rfl

/-- NLP ADMM subproblem feasibility: `binPart y ∈ [0, 1]^{n_z}`, `fConv ≤ 0`, and `bNonlin ≤ 0`. -/
def IsNlpSubFeasible (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) : Prop :=
  Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y)) ∧
    (∀ i, P.fConv i y ≤ 0) ∧ ∀ j, P.bNonlin j y ≤ 0
theorem isNlpSubFeasible_def (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) :
    IsNlpSubFeasible P y = (Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y)) ∧
      (∀ i, P.fConv i y ≤ 0) ∧ ∀ j, P.bNonlin j y ≤ 0) := rfl
@[simp, grind =] theorem isNlpSubFeasible_iff {P : MinlpProblem n_x n_z m_f m_b}
    {y : PrimalVec n_x n_z} : IsNlpSubFeasible P y ↔
      Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y)) ∧
        (∀ i, P.fConv i y ≤ 0) ∧ ∀ j, P.bNonlin j y ≤ 0 := Iff.rfl

/-- Continuous relaxation feasibility of the MIP subproblem: `binPart y ∈ [0, 1]^{n_z}` and
`fConv ≤ 0`. -/
def IsMicpRelaxFeasible (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) : Prop :=
  Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y)) ∧ ∀ i, P.fConv i y ≤ 0
theorem isMicpRelaxFeasible_def (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) :
    IsMicpRelaxFeasible P y =
      (Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y)) ∧ ∀ i, P.fConv i y ≤ 0) := rfl
@[simp, grind =] theorem isMicpRelaxFeasible_iff {P : MinlpProblem n_x n_z m_f m_b}
    {y : PrimalVec n_x n_z} : IsMicpRelaxFeasible P y ↔
      Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y)) ∧ ∀ i, P.fConv i y ≤ 0 := Iff.rfl

theorem IsMinlpFeasible.isMipSubFeasible {P : MinlpProblem n_x n_z m_f m_b}
    {y : PrimalVec n_x n_z} (h : IsMinlpFeasible P y) : IsMipSubFeasible P y := ⟨h.1, h.2.1⟩
theorem IsMinlpFeasible.isNlpSubFeasible {P : MinlpProblem n_x n_z m_f m_b}
    {y : PrimalVec n_x n_z} (h : IsMinlpFeasible P y) : IsNlpSubFeasible P y :=
  ⟨h.1.isUnitIntervalVec, h.2.1, h.2.2⟩
theorem IsMipSubFeasible.isMicpRelaxFeasible {P : MinlpProblem n_x n_z m_f m_b}
    {y : PrimalVec n_x n_z} (h : IsMipSubFeasible P y) : IsMicpRelaxFeasible P y :=
  ⟨h.1.isUnitIntervalVec, h.2⟩
theorem IsNlpSubFeasible.isMicpRelaxFeasible {P : MinlpProblem n_x n_z m_f m_b}
    {y : PrimalVec n_x n_z} (h : IsNlpSubFeasible P y) : IsMicpRelaxFeasible P y := ⟨h.1, h.2.1⟩

/-- **Exact consensus intersection of ADMM subproblem feasible sets**: `IsMinlpFeasible P y` holds
if and only if `y` is both MIP-subproblem feasible and NLP-subproblem feasible. -/
theorem isMinlpFeasible_iff_mip_and_nlp {P : MinlpProblem n_x n_z m_f m_b}
    {y : PrimalVec n_x n_z} : IsMinlpFeasible P y ↔ IsMipSubFeasible P y ∧ IsNlpSubFeasible P y :=
  ⟨fun h ↦ ⟨h.isMipSubFeasible, h.isNlpSubFeasible⟩,
    fun ⟨hM, hN⟩ ↦ ⟨hM.1, hM.2, hN.2.2⟩⟩

/-- Mixed-integer convex constraint property: each `P.fConv i` is convex on the cylinder where
`binPart y ∈ [0, 1]^{n_z}`. -/
def IsMicpProperty (P : MinlpProblem n_x n_z m_f m_b) : Prop :=
  ∀ i, ConvexOn ℝ
    {y : PrimalVec n_x n_z | Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y))} (P.fConv i)
theorem isMicpProperty_def (P : MinlpProblem n_x n_z m_f m_b) : IsMicpProperty P =
    ∀ i, ConvexOn ℝ
      {y : PrimalVec n_x n_z | Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y))}
      (P.fConv i) := rfl
@[simp, grind =] theorem isMicpProperty_iff {P : MinlpProblem n_x n_z m_f m_b} :
    IsMicpProperty P ↔ ∀ i, ConvexOn ℝ
      {y : PrimalVec n_x n_z | Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y))}
      (P.fConv i) := Iff.rfl

/-- Convexity of `{y | binPart y ∈ [0, 1]^{n_z}}` in `PrimalVec n_x n_z`. -/
theorem convex_unitIntervalBinSet (n_x n_z : ℕ) :
    Convex ℝ
      {y : PrimalVec n_x n_z | Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y))} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab k
  simp only [Set.mem_ofPred_eq, Optimization.isUnitIntervalVec_iff] at hy₁ hy₂
  have h1 := hy₁ k
  have h2 := hy₂ k
  simp only [binPart_add, binPart_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Under `IsMicpProperty P`, the continuous MICP relaxation feasible set is convex. -/
theorem convex_micpRelaxFeasibleSet {P : MinlpProblem n_x n_z m_f m_b} (hMicp : IsMicpProperty P) :
    Convex ℝ {y : PrimalVec n_x n_z | IsMicpRelaxFeasible P y} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨convex_unitIntervalBinSet n_x n_z hy₁.1 hy₂.1 ha hb hab, fun i ↦ ?_⟩
  have hconv := (hMicp i).2 hy₁.1 hy₂.1 ha hb hab
  simp only [smul_eq_mul] at hconv
  nlinarith [hy₁.2 i, hy₂.2 i]

/-- Guarded continuous-relaxation lower bound: when `P` is MINLP-feasible and `P.fObj` is bounded
below on the NLP subproblem feasible set, the NLP optimal value is at most the MINLP optimal value.
-/
theorem nlpSub_sInf_le_minlp_sInf {P : MinlpProblem n_x n_z m_f m_b}
    (hNe : {y : PrimalVec n_x n_z | IsMinlpFeasible P y}.Nonempty)
    (hBdd : BddBelow (P.fObj '' {y : PrimalVec n_x n_z | IsNlpSubFeasible P y})) :
    sInf (P.fObj '' {y | IsNlpSubFeasible P y}) ≤ sInf (P.fObj '' {y | IsMinlpFeasible P y}) :=
  csInf_le_csInf hBdd (hNe.image P.fObj) (Set.image_mono fun _ h ↦ h.isNlpSubFeasible)

/-- Relaxation exactness when an NLP-subproblem global minimizer `yStar` has binary `binPart`. -/
theorem nlpSub_sInf_eq_minlp_sInf_of_isBinary {P : MinlpProblem n_x n_z m_f m_b}
    {yStar : PrimalVec n_x n_z} (hFeas : IsNlpSubFeasible P yStar)
    (hMin : IsMinOn P.fObj {y | IsNlpSubFeasible P y} yStar)
    (hBin : Optimization.IsBinaryVec (WithLp.ofLp (binPart yStar))) :
    IsMinlpFeasible P yStar ∧ IsMinOn P.fObj {y | IsMinlpFeasible P y} yStar ∧
      sInf (P.fObj '' {y | IsNlpSubFeasible P y}) = sInf (P.fObj '' {y | IsMinlpFeasible P y}) := by
  have hMinlp : IsMinlpFeasible P yStar := ⟨hBin, hFeas.2.1, hFeas.2.2⟩
  have hMinMinlp : IsMinOn P.fObj {y | IsMinlpFeasible P y} yStar :=
    isMinOn_iff.mpr fun y hy ↦ isMinOn_iff.mp hMin y hy.isNlpSubFeasible
  have hBddNlp : BddBelow (P.fObj '' {y | IsNlpSubFeasible P y}) :=
    ⟨P.fObj yStar, by rintro _ ⟨y, hy, rfl⟩; exact isMinOn_iff.mp hMin y hy⟩
  have hBddMinlp : BddBelow (P.fObj '' {y | IsMinlpFeasible P y}) :=
    hBddNlp.mono (Set.image_mono fun _ h ↦ h.isNlpSubFeasible)
  have hle₁ := nlpSub_sInf_le_minlp_sInf ⟨yStar, hMinlp⟩ hBddNlp
  have hle₂ : sInf (P.fObj '' {y | IsMinlpFeasible P y}) ≤ P.fObj yStar :=
    csInf_le hBddMinlp ⟨yStar, hMinlp, rfl⟩
  have hge₁ : P.fObj yStar ≤ sInf (P.fObj '' {y | IsNlpSubFeasible P y}) :=
    le_csInf ⟨P.fObj yStar, yStar, hFeas, rfl⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact isMinOn_iff.mp hMin y hy)
  exact ⟨hMinlp, hMinMinlp, le_antisymm hle₁ (hle₂.trans hge₁)⟩

end MinlpFormulation

/-! ### MPCC Binary Complementarity Reformulation and Degeneracy -/

section MpccComplementarity

variable {n_x n_z m_f m_b : ℕ}

/-- Scalar equivalence between `t ∈ {0, 1}` and complementarity `0 ≤ t`, `0 ≤ 1 - t`,
`t * (1 - t) = 0`. -/
theorem isBinary_iff_compl_scalar (t : ℝ) :
    Optimization.IsBinary t ↔ 0 ≤ t ∧ 0 ≤ 1 - t ∧ t * (1 - t) = 0 := by
  rw [Optimization.isBinary_iff]
  refine ⟨by rintro (rfl | rfl) <;> norm_num, ?_⟩
  rintro ⟨_, _, hmul⟩
  exact (mul_eq_zero.mp hmul).imp id fun h1 ↦ by linarith

/-- Exact vector equivalence between `Optimization.IsBinaryVec z` and
`Complementarity.IsNCPSolution (fun u k ↦ 1 - u k) z`. -/
theorem isBinaryVec_iff_isNCPSolution {ι : Type*} {z : ι → ℝ} :
    Optimization.IsBinaryVec z ↔ Complementarity.IsNCPSolution (fun u k ↦ 1 - u k) z := by
  rw [Optimization.isBinaryVec_iff, Complementarity.isNCPSolution_iff]
  exact ⟨fun h ↦ ⟨fun k ↦ ((isBinary_iff_compl_scalar (z k)).mp (h k)).1,
      fun k ↦ ((isBinary_iff_compl_scalar (z k)).mp (h k)).2.1,
      fun k ↦ ((isBinary_iff_compl_scalar (z k)).mp (h k)).2.2⟩,
    fun ⟨hz, h1z, hmul⟩ k ↦ (isBinary_iff_compl_scalar (z k)).mpr ⟨hz k, h1z k, hmul k⟩⟩

/-- MPCC reformulation feasibility replacing binary integrality by `Complementarity.IsNCPSolution`.
-/
def IsMpccFeasible (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) : Prop :=
  Complementarity.IsNCPSolution (fun z k ↦ 1 - z k) (WithLp.ofLp (binPart y)) ∧
    (∀ i, P.fConv i y ≤ 0) ∧ ∀ j, P.bNonlin j y ≤ 0
theorem isMpccFeasible_def (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) :
    IsMpccFeasible P y =
      (Complementarity.IsNCPSolution (fun z k ↦ 1 - z k) (WithLp.ofLp (binPart y)) ∧
        (∀ i, P.fConv i y ≤ 0) ∧ ∀ j, P.bNonlin j y ≤ 0) := rfl
@[simp, grind =] theorem isMpccFeasible_iff {P : MinlpProblem n_x n_z m_f m_b}
    {y : PrimalVec n_x n_z} : IsMpccFeasible P y ↔
      Complementarity.IsNCPSolution (fun z k ↦ 1 - z k) (WithLp.ofLp (binPart y)) ∧
        (∀ i, P.fConv i y ≤ 0) ∧ ∀ j, P.bNonlin j y ≤ 0 := Iff.rfl

/-- Exact feasibility equivalence between the MPCC complementarity reformulation and the MINLP. -/
theorem isMpccFeasible_iff_isMinlpFeasible {P : MinlpProblem n_x n_z m_f m_b}
    {y : PrimalVec n_x n_z} : IsMpccFeasible P y ↔ IsMinlpFeasible P y := by
  rw [isMpccFeasible_iff, isMinlpFeasible_iff, isBinaryVec_iff_isNCPSolution]

/-- Global-minimizer equivalence between the MPCC complementarity reformulation and the MINLP. -/
theorem isMinOn_mpcc_iff_isMinOn_minlp {P : MinlpProblem n_x n_z m_f m_b}
    {yStar : PrimalVec n_x n_z} :
    IsMinOn P.fObj {y | IsMpccFeasible P y} yStar ↔
      IsMinOn P.fObj {y | IsMinlpFeasible P y} yStar := by
  have hset : {y | IsMpccFeasible P y} = {y | IsMinlpFeasible P y} := by
    ext y; exact isMpccFeasible_iff_isMinlpFeasible
  rw [hset]

/-- **Empty strict Slater interior for binary complementarity** (`0 < n_z`). -/
theorem mpcc_strict_slater_empty (hnz : 0 < n_z) :
    {z : Fin n_z → ℝ | (∀ k, 0 < z k ∧ z k < 1) ∧ ∀ k, z k * (1 - z k) < 0} = ∅ := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hbox, hcomp⟩
  let k₀ : Fin n_z := ⟨0, hnz⟩
  linarith [mul_pos (hbox k₀).1 (sub_pos.mpr (hbox k₀).2), hcomp k₀]

/-- Exact derivative of the scalar complementarity map `s ↦ s * (1 - s)` at `t : ℝ`. -/
theorem hasDerivAt_binaryCompl (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
  have h2 : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 * (1 - t) + t * (0 - 1)) t :=
    (hasDerivAt_id' t).mul h1
  exact h2.congr_deriv (by ring)

/-- **Failure of the Linear Independence Constraint Qualification (LICQ)** for the NLP binary
complementarity constraints `{-s ≤ 0, s - 1 ≤ 0, s * (1 - s) ≤ 0}` at every binary point
`t ∈ ({0, 1} : Set ℝ)`: both the complementarity constraint and a box bound are active with nonzero
derivatives, yet their active constraint gradients in `ℝ` are linearly dependent. -/
theorem binaryCompl_licq_failure {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * t) t ∧
      1 - 2 * t ≠ 0 ∧
      ∃ (g : ℝ → ℝ) (g' : ℝ),
        (g = (fun s ↦ -s) ∨ g = (fun s ↦ s - 1)) ∧
        g t = 0 ∧ HasDerivAt g g' t ∧ g' ≠ 0 ∧ ¬ LinearIndependent ℝ ![1 - 2 * t, g'] := by
  refine ⟨hasDerivAt_binaryCompl t, by rcases ht with rfl | rfl <;> norm_num, ?_⟩
  rcases ht with rfl | rfl
  · refine ⟨fun s ↦ -s, -1, Or.inl rfl, by norm_num, ?_, by norm_num, ?_⟩
    · have h0 : HasDerivAt (fun s : ℝ ↦ 0 - s) (0 - 1) (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).sub (hasDerivAt_id' (0 : ℝ))
      simpa only [zero_sub] using h0
    · intro hli
      have hrel : (1 : ℝ) • (![1 - 2 * (0 : ℝ), (-1 : ℝ)] 0) +
          (1 : ℝ) • (![1 - 2 * (0 : ℝ), (-1 : ℝ)] 1) = 0 := by norm_num
      have hzero := (Fintype.linearIndependent_iff.mp hli) ![1, 1]
        (by rw [Fin.sum_univ_two]; exact hrel) 0
      norm_num at hzero
  · refine ⟨fun s ↦ s - 1, 1, Or.inr rfl, by norm_num, ?_, by norm_num, ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ ↦ s - 1) (1 - 0) (1 : ℝ) :=
        (hasDerivAt_id' (1 : ℝ)).sub (hasDerivAt_const (1 : ℝ) (1 : ℝ))
      simpa only [sub_zero] using h1
    · intro hli
      have hrel : (1 : ℝ) • (![1 - 2 * (1 : ℝ), (1 : ℝ)] 0) +
          (1 : ℝ) • (![1 - 2 * (1 : ℝ), (1 : ℝ)] 1) = 0 := by norm_num
      have hzero := (Fintype.linearIndependent_iff.mp hli) ![1, 1]
        (by rw [Fin.sum_univ_two]; exact hrel) 0
      norm_num at hzero

end MpccComplementarity

/-! ### Metric-Weighted Scaled Consensus ADMM and Layer 3 Bridge -/

section MetricWeightedAdmm

section MetricNorm
variable {n : ℕ}

/-- Quadratic form `‖u‖_G^2 = ⟪u, G u⟫_ℝ` on `EuclideanSpace ℝ (Fin n)` weighted by `G`. -/
noncomputable def metricNormSq (G : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) G u⟫_ℝ
theorem metricNormSq_def (G : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    metricNormSq G u = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) G u⟫_ℝ := rfl
theorem metricNormSq_eq_dotProduct (G : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    metricNormSq G u = u.ofLp ⬝ᵥ (G *ᵥ u.ofLp) := Matrix.inner_toEuclideanCLM G u u

@[simp, grind =] theorem metricNormSq_zero (G : Matrix (Fin n) (Fin n) ℝ) :
    metricNormSq G 0 = 0 := by simp [metricNormSq_def]
@[simp, grind =] theorem metricNormSq_zero_matrix (u : EuclideanSpace ℝ (Fin n)) :
    metricNormSq (0 : Matrix (Fin n) (Fin n) ℝ) u = 0 := by simp [metricNormSq_def]
@[simp, grind =] theorem metricNormSq_neg (G : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : metricNormSq G (-u) = metricNormSq G u := by
  simp [metricNormSq_def]

@[simp, grind =] theorem metricNormSq_smul_left (c : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : metricNormSq (c • G) u = c * metricNormSq G u := by
  rw [metricNormSq_eq_dotProduct, metricNormSq_eq_dotProduct, smul_mulVec, dotProduct_smul,
    smul_eq_mul]

theorem metricNormSq_smul_right (G : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : metricNormSq G (c • u) = c ^ 2 * metricNormSq G u := by
  rw [metricNormSq_def, map_smul, real_inner_smul_left, real_inner_smul_right, metricNormSq_def]
  ring

@[simp, grind =] theorem metricNormSq_one_eq_norm_sq (u : EuclideanSpace ℝ (Fin n)) :
    metricNormSq (1 : Matrix (Fin n) (Fin n) ℝ) u = ‖u‖ ^ 2 := by
  rw [metricNormSq_eq_dotProduct, one_mulVec, EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

theorem metricNormSq_smul_one (ρ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    metricNormSq (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) u = ρ * ‖u‖ ^ 2 := by
  rw [metricNormSq_smul_left, metricNormSq_one_eq_norm_sq]

theorem metricNormSq_nonneg_of_posSemidef {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef)
    (u : EuclideanSpace ℝ (Fin n)) : 0 ≤ metricNormSq G u := by
  simpa [metricNormSq_eq_dotProduct] using hG.re_dotProduct_nonneg u.ofLp

theorem metricNormSq_pos_of_posDef {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) : 0 < metricNormSq G u := by
  have hu' : u.ofLp ≠ 0 := fun h ↦ hu (WithLp.ofLp_injective 2 h)
  simpa [metricNormSq_eq_dotProduct] using hG.re_dotProduct_pos hu'

theorem metricNormSq_eq_zero_iff_of_posDef {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {u : EuclideanSpace ℝ (Fin n)} : metricNormSq G u = 0 ↔ u = 0 :=
  ⟨fun h0 ↦ by by_contra hne; exact (metricNormSq_pos_of_posDef hG hne).ne' h0,
    fun hu ↦ by simp [hu]⟩

/-- **Rayleigh coercivity lower bound**: for positive definite `G : Matrix (Fin n) (Fin n) ℝ`,
there exists `c > 0` such that `c * ‖u‖ ^ 2 ≤ metricNormSq G u` for all `u`. -/
theorem exists_pos_mul_norm_sq_le_metricNormSq {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : EuclideanSpace ℝ (Fin n), c * ‖u‖ ^ 2 ≤ metricNormSq G u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, fun u ↦ by simp [Subsingleton.elim u 0]⟩
  · let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp [S]⟩
    have hcont : ContinuousOn (metricNormSq G) S :=
      (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) G).continuous).continuousOn
    obtain ⟨u₀, hu₀S, hu₀Min⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hcont
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀S
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
    refine ⟨metricNormSq G u₀, metricNormSq_pos_of_posDef hG hu₀_ne, fun u ↦ ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · have hn_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hunit : ‖u‖⁻¹ • u ∈ S := by
        simp [S, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
          inv_mul_cancel₀ hn_pos.ne']
      have hle : metricNormSq G u₀ ≤ metricNormSq G (‖u‖⁻¹ • u) :=
        isMinOn_iff.mp hu₀Min _ hunit
      rw [metricNormSq_smul_right] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u‖)
      have hcancel : (‖u‖⁻¹) ^ 2 * metricNormSq G u * ‖u‖ ^ 2 = metricNormSq G u := by
        field_simp [hn_pos.ne']
      rwa [hcancel] at hmul

/-- **Norm symmetry identity bridging the MIP and NLP ADMM subproblems**:
`metricNormSq G (yM - yN + w) = metricNormSq G (yN - (yM + w))`. -/
theorem metricNormSq_mip_eq_nlp (G : Matrix (Fin n) (Fin n) ℝ)
    (yM yN w : EuclideanSpace ℝ (Fin n)) :
    metricNormSq G (yM - yN + w) = metricNormSq G (yN - (yM + w)) := by
  rw [show yN - (yM + w) = -(yM - yN + w) by abel, metricNormSq_neg]

/-- Self-adjointness of `Matrix.toEuclideanCLM (𝕜 := ℝ) G` when `G.IsSymm`. -/
theorem inner_toEuclideanCLM_symm {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) G v⟫_ℝ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G u, v⟫_ℝ := by
  calc ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) G v⟫_ℝ
      = u.ofLp ⬝ᵥ (G *ᵥ v.ofLp) := Matrix.inner_toEuclideanCLM G u v
    _ = v.ofLp ⬝ᵥ (G *ᵥ u.ofLp) := by
        conv_lhs => rw [← hG.eq, dotProduct_transpose_mulVec]
    _ = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) G u⟫_ℝ := (Matrix.inner_toEuclideanCLM G v u).symm
    _ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G u, v⟫_ℝ := real_inner_comm _ _

/-- Quadratic expansion of `metricNormSq G (u + v)` for symmetric `G`. -/
theorem metricNormSq_add_of_isSymm {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    metricNormSq G (u + v) =
      metricNormSq G u + 2 * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G v, u⟫_ℝ + metricNormSq G v := by
  rw [metricNormSq_def, map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_toEuclideanCLM_symm hG v u, real_inner_comm u (Matrix.toEuclideanCLM (𝕜 := ℝ) G v),
    ← metricNormSq_def, ← metricNormSq_def]
  ring

/-- Scaled ADMM dual update `w + yM - yN`. -/
noncomputable def admmDualStep (w yM yN : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  w + yM - yN
theorem admmDualStep_def (w yM yN : EuclideanSpace ℝ (Fin n)) :
    admmDualStep w yM yN = w + yM - yN := rfl
@[simp, grind =] theorem admmDualStep_apply (w yM yN : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    admmDualStep w yM yN i = w i + yM i - yN i := by simp [admmDualStep_def]
@[simp, grind =] theorem admmDualStep_self (w y : EuclideanSpace ℝ (Fin n)) :
    admmDualStep w y y = w := by rw [admmDualStep_def]; abel

theorem admmDualStep_eq_self_iff {w yM yN : EuclideanSpace ℝ (Fin n)} :
    admmDualStep w yM yN = w ↔ yM = yN := by
  rw [admmDualStep_def]
  exact ⟨fun h ↦ sub_eq_zero.mp (by
      have hsub : yM - yN = (w + yM - yN) - w := by abel
      rw [hsub, h, sub_self]),
    fun h ↦ by subst h; abel⟩

end MetricNorm

variable {n_x n_z m_f m_b : ℕ}

/-- Metric-weighted consensus augmented Lagrangian with unscaled dual multiplier `lam`:
`P.fObj yM + P.fObj yN + ⟪lam, yM - yN⟫_ℝ + (1 / 2) * metricNormSq G (yM - yN)`. -/
noncomputable def consensusAugLag (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (yM yN lam : PrimalVec n_x n_z) : ℝ :=
  P.fObj yM + P.fObj yN + ⟪lam, yM - yN⟫_ℝ + (1 / 2) * metricNormSq G (yM - yN)
theorem consensusAugLag_def (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (yM yN lam : PrimalVec n_x n_z) :
    consensusAugLag P G yM yN lam =
      P.fObj yM + P.fObj yN + ⟪lam, yM - yN⟫_ℝ + (1 / 2) * metricNormSq G (yM - yN) := rfl
@[simp, grind =] theorem consensusAugLag_self (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (y lam : PrimalVec n_x n_z) :
    consensusAugLag P G y y lam = 2 * P.fObj y := by simp [consensusAugLag_def]; ring

/-- **Scaled completion-of-the-square identity**: for symmetric `G` and scaled dual vector `w`
with unscaled multiplier `lam = G w`, `consensusAugLag` rewrites as the metric-penalized consensus
residual minus `(1 / 2) * metricNormSq G w`. -/
theorem consensusAugLag_scaled_eq (P : MinlpProblem n_x n_z m_f m_b)
    {G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ} (hG : G.IsSymm)
    (yM yN w : PrimalVec n_x n_z) :
    consensusAugLag P G yM yN (Matrix.toEuclideanCLM (𝕜 := ℝ) G w) =
      P.fObj yM + P.fObj yN + (1 / 2) * metricNormSq G (yM - yN + w) -
        (1 / 2) * metricNormSq G w := by
  rw [consensusAugLag_def, metricNormSq_add_of_isSymm hG (yM - yN) w]; ring

/-- MIP ADMM subproblem objective `P.fObj yM + (1 / 2) * metricNormSq G (yM - yN + w)`. -/
noncomputable def mipSubObj (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (yN w yM : PrimalVec n_x n_z) : ℝ :=
  P.fObj yM + (1 / 2) * metricNormSq G (yM - yN + w)
theorem mipSubObj_def (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (yN w yM : PrimalVec n_x n_z) :
    mipSubObj P G yN w yM = P.fObj yM + (1 / 2) * metricNormSq G (yM - yN + w) := rfl
@[simp, grind =] theorem mipSubObj_apply (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (yN w yM : PrimalVec n_x n_z) :
    mipSubObj P G yN w yM = P.fObj yM + (1 / 2) * metricNormSq G (yM - yN + w) := rfl

/-- MIP ADMM step optimality predicate over `{y | IsMipSubFeasible P y}`. -/
def IsMipStepMin (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (yN w yM : PrimalVec n_x n_z) : Prop :=
  IsMinOn (mipSubObj P G yN w) {y | IsMipSubFeasible P y} yM
theorem isMipStepMin_def (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (yN w yM : PrimalVec n_x n_z) :
    IsMipStepMin P G yN w yM = IsMinOn (mipSubObj P G yN w) {y | IsMipSubFeasible P y} yM := rfl
@[simp, grind =] theorem isMipStepMin_iff {P : MinlpProblem n_x n_z m_f m_b}
    {G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ} {yN w yM : PrimalVec n_x n_z} :
    IsMipStepMin P G yN w yM ↔ IsMinOn (mipSubObj P G yN w) {y | IsMipSubFeasible P y} yM := Iff.rfl

/-- NLP ADMM subproblem objective `P.fObj yN + (1 / 2) * metricNormSq G (yN - (yM + w))`. -/
noncomputable def nlpSubObj (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (yM w yN : PrimalVec n_x n_z) : ℝ :=
  P.fObj yN + (1 / 2) * metricNormSq G (yN - (yM + w))
theorem nlpSubObj_def (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (yM w yN : PrimalVec n_x n_z) :
    nlpSubObj P G yM w yN = P.fObj yN + (1 / 2) * metricNormSq G (yN - (yM + w)) := rfl
@[simp, grind =] theorem nlpSubObj_apply (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (yM w yN : PrimalVec n_x n_z) :
    nlpSubObj P G yM w yN = P.fObj yN + (1 / 2) * metricNormSq G (yN - (yM + w)) := rfl

/-- NLP ADMM step optimality predicate over `{y | IsNlpSubFeasible P y}`. -/
def IsNlpStepMin (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (yM w yN : PrimalVec n_x n_z) : Prop :=
  IsMinOn (nlpSubObj P G yM w) {y | IsNlpSubFeasible P y} yN
theorem isNlpStepMin_def (P : MinlpProblem n_x n_z m_f m_b)
    (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (yM w yN : PrimalVec n_x n_z) :
    IsNlpStepMin P G yM w yN = IsMinOn (nlpSubObj P G yM w) {y | IsNlpSubFeasible P y} yN := rfl
@[simp, grind =] theorem isNlpStepMin_iff {P : MinlpProblem n_x n_z m_f m_b}
    {G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ} {yM w yN : PrimalVec n_x n_z} :
    IsNlpStepMin P G yM w yN ↔ IsMinOn (nlpSubObj P G yM w) {y | IsNlpSubFeasible P y} yN := Iff.rfl

/-- **MIP subproblem equivalence**: for symmetric `G`, `IsMipStepMin P G yN w yM` is equivalent to
minimizing `y ↦ consensusAugLag P G y yN (toEuclideanCLM G w)` over `{y | IsMipSubFeasible P y}`. -/
theorem isMipStepMin_iff_consensusAugLag (P : MinlpProblem n_x n_z m_f m_b)
    {G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ} (hG : G.IsSymm)
    (yN w yM : PrimalVec n_x n_z) :
    IsMipStepMin P G yN w yM ↔
      IsMinOn (fun y ↦ consensusAugLag P G y yN (Matrix.toEuclideanCLM (𝕜 := ℝ) G w))
        {y | IsMipSubFeasible P y} yM := by
  rw [isMipStepMin_iff, isMinOn_iff, isMinOn_iff]
  refine forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  rw [consensusAugLag_scaled_eq P hG yM yN w, consensusAugLag_scaled_eq P hG y yN w,
    mipSubObj_apply, mipSubObj_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **NLP subproblem equivalence**: for symmetric `G`, `IsNlpStepMin P G yM w yN` is equivalent to
minimizing `y ↦ consensusAugLag P G yM y (toEuclideanCLM G w)` over `{y | IsNlpSubFeasible P y}`. -/
theorem isNlpStepMin_iff_consensusAugLag (P : MinlpProblem n_x n_z m_f m_b)
    {G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ} (hG : G.IsSymm)
    (yM w yN : PrimalVec n_x n_z) :
    IsNlpStepMin P G yM w yN ↔
      IsMinOn (fun y ↦ consensusAugLag P G yM y (Matrix.toEuclideanCLM (𝕜 := ℝ) G w))
        {y | IsNlpSubFeasible P y} yN := by
  rw [isNlpStepMin_iff, isMinOn_iff, isMinOn_iff]
  refine forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  rw [consensusAugLag_scaled_eq P hG yM yN w, consensusAugLag_scaled_eq P hG yM y w,
    nlpSubObj_apply, nlpSubObj_apply, ← metricNormSq_mip_eq_nlp G yM yN w,
    ← metricNormSq_mip_eq_nlp G yM y w]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Consensus splitting optimality**: minimizing `(yM, yN) ↦ P.fObj yM + P.fObj yN` over
`{ (yM, yN) | IsMipSubFeasible P yM ∧ IsNlpSubFeasible P yN ∧ yM = yN }` at `(yStar, yStar)` is
equivalent to `IsMinOn P.fObj {y | IsMinlpFeasible P y} yStar`. -/
theorem isMinOn_consensusSplit_iff_isMinOn_minlp (P : MinlpProblem n_x n_z m_f m_b)
    (yStar : PrimalVec n_x n_z) :
    IsMinOn (fun p : PrimalVec n_x n_z × PrimalVec n_x n_z ↦ P.fObj p.1 + P.fObj p.2)
        {p | IsMipSubFeasible P p.1 ∧ IsNlpSubFeasible P p.2 ∧ p.1 = p.2} (yStar, yStar) ↔
      IsMinOn P.fObj {y | IsMinlpFeasible P y} yStar := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro h y hy
    have hpair := h (y, y) ⟨hy.isMipSubFeasible, hy.isNlpSubFeasible, rfl⟩
    dsimp only at hpair; linarith
  · rintro h ⟨yM, yN⟩ ⟨hM, hN, heq⟩
    dsimp only at hM hN heq ⊢
    subst heq
    linarith [h yM (isMinlpFeasible_iff_mip_and_nlp.mpr ⟨hM, hN⟩)]

/-- Extended-real MIP subproblem objective embedding `IsMipSubFeasible P` via
`VariationalAnalysis.charIndicator`. -/
noncomputable def mipExtObj (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) : EReal :=
  (P.fObj y : EReal) + VariationalAnalysis.charIndicator {u | IsMipSubFeasible P u} y
theorem mipExtObj_def (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) : mipExtObj P y =
    (P.fObj y : EReal) + VariationalAnalysis.charIndicator {u | IsMipSubFeasible P u} y := rfl
theorem mipExtObj_of_feasible {P : MinlpProblem n_x n_z m_f m_b} {y : PrimalVec n_x n_z}
    (h : IsMipSubFeasible P y) : mipExtObj P y = (P.fObj y : EReal) := by
  rw [mipExtObj_def, VariationalAnalysis.charIndicator_of_mem h, add_zero]
theorem mipExtObj_of_not_feasible {P : MinlpProblem n_x n_z m_f m_b} {y : PrimalVec n_x n_z}
    (h : ¬ IsMipSubFeasible P y) : mipExtObj P y = ⊤ := by
  rw [mipExtObj_def, VariationalAnalysis.charIndicator_of_notMem h, EReal.coe_add_top]
theorem mipExtObj_ne_bot (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) :
    mipExtObj P y ≠ ⊥ := by
  by_cases h : IsMipSubFeasible P y
  · rw [mipExtObj_of_feasible h]; exact EReal.coe_ne_bot _
  · rw [mipExtObj_of_not_feasible h]; simp

/-- Extended-real NLP subproblem objective embedding `IsNlpSubFeasible P` via
`VariationalAnalysis.charIndicator`. -/
noncomputable def nlpExtObj (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) : EReal :=
  (P.fObj y : EReal) + VariationalAnalysis.charIndicator {u | IsNlpSubFeasible P u} y
theorem nlpExtObj_def (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) : nlpExtObj P y =
    (P.fObj y : EReal) + VariationalAnalysis.charIndicator {u | IsNlpSubFeasible P u} y := rfl
theorem nlpExtObj_of_feasible {P : MinlpProblem n_x n_z m_f m_b} {y : PrimalVec n_x n_z}
    (h : IsNlpSubFeasible P y) : nlpExtObj P y = (P.fObj y : EReal) := by
  rw [nlpExtObj_def, VariationalAnalysis.charIndicator_of_mem h, add_zero]
theorem nlpExtObj_of_not_feasible {P : MinlpProblem n_x n_z m_f m_b} {y : PrimalVec n_x n_z}
    (h : ¬ IsNlpSubFeasible P y) : nlpExtObj P y = ⊤ := by
  rw [nlpExtObj_def, VariationalAnalysis.charIndicator_of_notMem h, EReal.coe_add_top]
theorem nlpExtObj_ne_bot (P : MinlpProblem n_x n_z m_f m_b) (y : PrimalVec n_x n_z) :
    nlpExtObj P y ≠ ⊥ := by
  by_cases h : IsNlpSubFeasible P y
  · rw [nlpExtObj_of_feasible h]; exact EReal.coe_ne_bot _
  · rw [nlpExtObj_of_not_feasible h]; simp

theorem nlpExtObj_ne_top_iff {P : MinlpProblem n_x n_z m_f m_b} {y : PrimalVec n_x n_z} :
    nlpExtObj P y ≠ ⊤ ↔ IsNlpSubFeasible P y := by
  by_cases h : IsNlpSubFeasible P y
  · rw [nlpExtObj_of_feasible h]; exact ⟨fun _ ↦ h, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [nlpExtObj_of_not_feasible h]; exact ⟨fun ht ↦ absurd rfl ht, fun hf ↦ absurd hf h⟩

/-- **Isotropic augmented-Lagrangian specialization**: for scalar isotropic weight `G = ρ • 1`,
`ADMM.admmAugLagrangian` on `(mipExtObj P, nlpExtObj P)` with `A = id`, `B = -id`, `c = 0`
equals `(consensusAugLag P (ρ • 1) yM yN lam : EReal)` plus the `0`/`⊤` characteristic indicators
of `IsMipSubFeasible P` and `IsNlpSubFeasible P`. -/
theorem admmAugLagrangian_isotropic_eq (P : MinlpProblem n_x n_z m_f m_b) (ρ : ℝ)
    (yM yN lam : PrimalVec n_x n_z) :
    ADMM.admmAugLagrangian (mipExtObj P) (nlpExtObj P)
        (ContinuousLinearMap.id ℝ (PrimalVec n_x n_z))
        (-ContinuousLinearMap.id ℝ (PrimalVec n_x n_z)) 0 ρ yM yN lam =
      VariationalAnalysis.charIndicator {u | IsMipSubFeasible P u} yM +
        VariationalAnalysis.charIndicator {u | IsNlpSubFeasible P u} yN +
        (consensusAugLag P (ρ • 1) yM yN lam : EReal) := by
  by_cases hM : IsMipSubFeasible P yM
  · by_cases hN : IsNlpSubFeasible P yN
    · rw [ADMM.admmAugLagrangian_eq, mipExtObj_of_feasible hM, nlpExtObj_of_feasible hN,
        VariationalAnalysis.charIndicator_of_mem hM, VariationalAnalysis.charIndicator_of_mem hN]
      simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg, zero_add,
        ← EReal.coe_add, EReal.coe_eq_coe_iff, consensusAugLag_def, metricNormSq_smul_one]
      ring
    · rw [ADMM.admmAugLagrangian_eq, mipExtObj_of_feasible hM, nlpExtObj_of_not_feasible hN,
        VariationalAnalysis.charIndicator_of_mem hM,
        VariationalAnalysis.charIndicator_of_notMem hN, EReal.coe_add_top, EReal.top_add_coe,
        zero_add, EReal.top_add_coe]
  · rw [ADMM.admmAugLagrangian_eq, mipExtObj_of_not_feasible hM,
      EReal.top_add_of_ne_bot (nlpExtObj_ne_bot P yN), EReal.top_add_coe,
      VariationalAnalysis.charIndicator_of_notMem hM,
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ yN), EReal.top_add_coe]

/-- On any subproblem-feasible pair `(yM, yN)`, `ADMM.admmAugLagrangian` at `G = ρ • 1` reduces to
`(consensusAugLag P (ρ • 1) yM yN lam : EReal)`. -/
theorem admmAugLagrangian_isotropic_of_feasible {P : MinlpProblem n_x n_z m_f m_b}
    {yM yN : PrimalVec n_x n_z} (hM : IsMipSubFeasible P yM) (hN : IsNlpSubFeasible P yN)
    (ρ : ℝ) (lam : PrimalVec n_x n_z) :
    ADMM.admmAugLagrangian (mipExtObj P) (nlpExtObj P)
        (ContinuousLinearMap.id ℝ (PrimalVec n_x n_z))
        (-ContinuousLinearMap.id ℝ (PrimalVec n_x n_z)) 0 ρ yM yN lam =
      (consensusAugLag P (ρ • 1) yM yN lam : EReal) := by
  rw [admmAugLagrangian_isotropic_eq, VariationalAnalysis.charIndicator_of_mem hM,
    VariationalAnalysis.charIndicator_of_mem hN, zero_add, zero_add]

/-- **Isotropic `x`-subproblem bridge**: `ADMM.IsAdmmXMin` with `A = id`, `B = -id`, `c = 0`, and
`lam = ρ • w` is equivalent to unconstrained minimization of `mipSubObj P (ρ • 1) yN w`. -/
theorem isAdmmXMin_isotropic_iff_mipSubObj (P : MinlpProblem n_x n_z m_f m_b) (ρ : ℝ)
    (yN w yM : PrimalVec n_x n_z) :
    ADMM.IsAdmmXMin P.fObj (ContinuousLinearMap.id ℝ (PrimalVec n_x n_z))
        (-ContinuousLinearMap.id ℝ (PrimalVec n_x n_z)) 0 ρ yN (ρ • w) yM ↔
      ∀ y, mipSubObj P (ρ • 1) yN w yM ≤ mipSubObj P (ρ • 1) yN w y := by
  have hterm : ∀ u : PrimalVec n_x n_z,
      P.fObj u + ⟪ρ • w, u⟫_ℝ + (ρ / 2) * ‖u - yN‖ ^ 2 =
        mipSubObj P (ρ • 1) yN w u + ρ * ⟪w, yN⟫_ℝ - (ρ / 2) * ‖w‖ ^ 2 := fun u ↦ by
    rw [mipSubObj_apply, metricNormSq_smul_one, norm_add_sq_real (u - yN) w, inner_sub_left,
      real_inner_smul_left, real_inner_comm u w, real_inner_comm yN w]
    ring
  rw [ADMM.isAdmmXMin_iff]
  refine forall_congr' fun y ↦ ?_
  simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg]
  rw [hterm yM, hterm y]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Isotropic `z`-subproblem bridge**: when `{y | IsNlpSubFeasible P y}` is nonempty,
`ADMM.IsAdmmZMin (nlpExtObj P)` with `A = id`, `B = -id`, `c = 0`, and `lam = ρ • w` is equivalent
to `IsNlpSubFeasible P yN ∧ IsNlpStepMin P (ρ • 1) yM w yN`. -/
theorem isAdmmZMin_isotropic_iff_isNlpStepMin {P : MinlpProblem n_x n_z m_f m_b}
    (hDom : ∃ y₀, IsNlpSubFeasible P y₀) (ρ : ℝ) (yM w yN : PrimalVec n_x n_z) :
    ADMM.IsAdmmZMin (nlpExtObj P) (ContinuousLinearMap.id ℝ (PrimalVec n_x n_z))
        (-ContinuousLinearMap.id ℝ (PrimalVec n_x n_z)) 0 ρ yM (ρ • w) yN ↔
      IsNlpSubFeasible P yN ∧ IsNlpStepMin P (ρ • 1) yM w yN := by
  have hterm : ∀ u : PrimalVec n_x n_z,
      P.fObj u + (⟪ρ • w, -u⟫_ℝ + (ρ / 2) * ‖yM + -u - 0‖ ^ 2) =
        nlpSubObj P (ρ • 1) yM w u - (ρ * ⟪w, yM⟫_ℝ + (ρ / 2) * ‖w‖ ^ 2) := fun u ↦ by
    rw [nlpSubObj_apply, metricNormSq_smul_one,
      show u - (yM + w) = (u - yM) - w by abel, norm_sub_sq_real (u - yM) w,
      show yM + -u - 0 = -(u - yM) by abel, norm_neg, inner_neg_right, real_inner_smul_left,
      inner_sub_left, real_inner_comm u w, real_inner_comm yM w]
    ring
  constructor
  · intro hmin
    obtain ⟨y₀, hy₀⟩ := hDom
    have hyN_feas : IsNlpSubFeasible P yN :=
      nlpExtObj_ne_top_iff.mp (hmin.ne_top_of_ne_top (nlpExtObj_ne_top_iff.mpr hy₀))
    refine ⟨hyN_feas, isMinOn_iff.mpr fun u hu ↦ ?_⟩
    have hle := hmin u
    rw [nlpExtObj_of_feasible hyN_feas, nlpExtObj_of_feasible hu] at hle
    simp only [ContinuousLinearMap.id_apply, neg_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    rw [hterm yN, hterm u] at hle; linarith
  · rintro ⟨hyN_feas, hmin⟩ u
    by_cases hu : IsNlpSubFeasible P u
    · rw [nlpExtObj_of_feasible hyN_feas, nlpExtObj_of_feasible hu]
      simp only [ContinuousLinearMap.id_apply, neg_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [hterm yN, hterm u]; linarith [isMinOn_iff.mp hmin u hu]
    · rw [nlpExtObj_of_not_feasible hu, EReal.top_add_coe]; exact le_top

/-- **Isotropic dual-step bridge**: `ADMM.admmDualUpdate` with `A = id`, `B = -id`, `c = 0`, and
`lam = ρ • w` equals `ρ • admmDualStep w yM yN`. -/
theorem admmDualUpdate_isotropic_eq (ρ : ℝ) (w yM yN : PrimalVec n_x n_z) :
    ADMM.admmDualUpdate (ContinuousLinearMap.id ℝ (PrimalVec n_x n_z))
        (-ContinuousLinearMap.id ℝ (PrimalVec n_x n_z)) 0 ρ yM yN (ρ • w) =
      ρ • admmDualStep w yM yN := by
  rw [ADMM.admmDualUpdate_def, admmDualStep_def]
  simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero]; module

/-- Convexity of the NLP subproblem feasible set when both `fConv` and `bNonlin` are convex on the
relaxed `[0, 1]^{n_z}` cylinder. -/
theorem convex_nlpSubFeasibleSet {P : MinlpProblem n_x n_z m_f m_b} (hMicp : IsMicpProperty P)
    (hbConv : ∀ j, ConvexOn ℝ
      {y : PrimalVec n_x n_z | Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y))}
      (P.bNonlin j)) :
    Convex ℝ {y : PrimalVec n_x n_z | IsNlpSubFeasible P y} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have hMicpFeas := convex_micpRelaxFeasibleSet hMicp hy₁.isMicpRelaxFeasible
    hy₂.isMicpRelaxFeasible ha hb hab
  refine ⟨hMicpFeas.1, hMicpFeas.2, fun j ↦ ?_⟩
  have hconv := (hbConv j).2 hy₁.1 hy₂.1 ha hb hab
  simp only [smul_eq_mul] at hconv
  nlinarith [hy₁.2.2 j, hy₂.2.2 j]

/-- Epigraph convexity of `nlpExtObj P` on convexified instances. -/
theorem convex_epigraph_nlpExtObj {P : MinlpProblem n_x n_z m_f m_b}
    (hfConv : ConvexOn ℝ Set.univ P.fObj) (hMicp : IsMicpProperty P)
    (hbConv : ∀ j, ConvexOn ℝ
      {y : PrimalVec n_x n_z | Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y))}
      (P.bNonlin j)) :
    Convex ℝ {p : PrimalVec n_x n_z × ℝ | nlpExtObj P p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨y₁, r₁⟩ hp₁ ⟨y₂, r₂⟩ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hy₁ : IsNlpSubFeasible P y₁ := by
    by_contra h1; rw [nlpExtObj_of_not_feasible h1, top_le_iff] at hp₁
    exact EReal.coe_ne_top r₁ hp₁
  have hy₂ : IsNlpSubFeasible P y₂ := by
    by_contra h2; rw [nlpExtObj_of_not_feasible h2, top_le_iff] at hp₂
    exact EReal.coe_ne_top r₂ hp₂
  rw [nlpExtObj_of_feasible hy₁, EReal.coe_le_coe_iff] at hp₁
  rw [nlpExtObj_of_feasible hy₂, EReal.coe_le_coe_iff] at hp₂
  have hy_comb := convex_nlpSubFeasibleSet hMicp hbConv hy₁ hy₂ ha hb hab
  change nlpExtObj P (a • y₁ + b • y₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  rw [nlpExtObj_of_feasible hy_comb, EReal.coe_le_coe_iff]
  have hf := hfConv.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
  simp only [smul_eq_mul] at hf
  nlinarith

/-- **$O(1/K)$ ergodic convergence on convexified consensus instances**: when `P.fObj`, `P.fConv`,
and `P.bNonlin` are convex on the relaxed domain and `(yStar, yStar, lamStar)` is a consensus
saddle point, isotropic ADMM (`G = ρ • 1`, `0 < ρ`) achieves $O(1/K)$ ergodic convergence in both
consensus residual and objective value gap via `ADMM.exact_admm_ergodic_rate`. -/
theorem convex_consensus_ergodic_rate {P : MinlpProblem n_x n_z m_f m_b} {ρ : ℝ} (hρ : 0 < ρ)
    (hfConv : ConvexOn ℝ Set.univ P.fObj) (hMicp : IsMicpProperty P)
    (hbConv : ∀ j, ConvexOn ℝ
      {y : PrimalVec n_x n_z | Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y))}
      (P.bNonlin j))
    {yM yN w : ℕ → PrimalVec n_x n_z}
    (hXStep : ∀ k y,
      mipSubObj P (ρ • 1) (yN k) (w k) (yM (k + 1)) ≤ mipSubObj P (ρ • 1) (yN k) (w k) y)
    (hZStep : ∀ k,
      IsNlpSubFeasible P (yN (k + 1)) ∧ IsNlpStepMin P (ρ • 1) (yM (k + 1)) (w k) (yN (k + 1)))
    (hWStep : ∀ k, w (k + 1) = admmDualStep (w k) (yM (k + 1)) (yN (k + 1)))
    {yStar lamStar : PrimalVec n_x n_z} (hStarFeas : IsNlpSubFeasible P yStar)
    (hSad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.fObj u : EReal)) (nlpExtObj P)
      (ContinuousLinearMap.id ℝ (PrimalVec n_x n_z))
      (-ContinuousLinearMap.id ℝ (PrimalVec n_x n_z)) 0 yStar yStar lamStar)
    {K : ℕ} (hK : 0 < K) :
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖ρ • w 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖yN 0 - yStar‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖ρ • w 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖yN 0 - yStar‖ ^ 2
    IsNlpSubFeasible P (ADMM.ergodicAvg yN K) ∧
      ‖ADMM.ergodicAvg yM K - ADMM.ergodicAvg yN K‖ ≤ D₀Plus / (K : ℝ) ∧
      |P.fObj (ADMM.ergodicAvg yM K) + P.fObj (ADMM.ergodicAvg yN K) - 2 * P.fObj yStar| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (K : ℝ) := by
  dsimp only
  let A := ContinuousLinearMap.id ℝ (PrimalVec n_x n_z)
  let B := -ContinuousLinearMap.id ℝ (PrimalVec n_x n_z)
  let lam : ℕ → PrimalVec n_x n_z := fun k ↦ ρ • w k
  have hDom : ∃ y₀, IsNlpSubFeasible P y₀ := ⟨yStar, hStarFeas⟩
  have htraj : ADMM.IsInexactAdmmTraj P.fObj (nlpExtObj P) A B 0 ρ
      yM yN yN (fun _ ↦ 0) lam := fun k ↦ by
    refine ⟨(isAdmmXMin_isotropic_iff_mipSubObj P ρ (yN k) (w k) (yM (k + 1))).mpr (hXStep k),
      ?_, ?_⟩
    · rw [ADMM.isInexactZUpdate_zero_err]
      exact ⟨(isAdmmZMin_isotropic_iff_isNlpStepMin hDom ρ (yM (k + 1)) (w k) (yN (k + 1))).mpr
        (hZStep k), rfl⟩
    · dsimp only [lam, A, B]; rw [hWStep k, ← admmDualUpdate_isotropic_eq]
  have hrate := ADMM.exact_admm_ergodic_rate hρ hfConv
    (convex_epigraph_nlpExtObj hfConv hMicp hbConv) (nlpExtObj_ne_bot P)
    ⟨yStar, nlpExtObj_ne_top_iff.mpr hStarFeas⟩ htraj (fun _ ↦ rfl) hSad hK
  have hyNBar : IsNlpSubFeasible P (ADMM.ergodicAvg yN K) := nlpExtObj_ne_top_iff.mp hrate.1
  have hBn : ‖B (yN 0 - yStar)‖ = ‖yN 0 - yStar‖ := by
    rw [show B (yN 0 - yStar) = -(yN 0 - yStar) from rfl, norm_neg]
  have hres : ‖A (ADMM.ergodicAvg yM K) + B (ADMM.ergodicAvg yN K) - 0‖ =
      ‖ADMM.ergodicAvg yM K - ADMM.ergodicAvg yN K‖ := by simp [A, B, sub_eq_add_neg]
  have htoRealBar : (nlpExtObj P (ADMM.ergodicAvg yN K)).toReal =
      P.fObj (ADMM.ergodicAvg yN K) := by rw [nlpExtObj_of_feasible hyNBar, EReal.toReal_coe]
  have htoRealStar : (nlpExtObj P yStar).toReal = P.fObj yStar := by
    rw [nlpExtObj_of_feasible hStarFeas, EReal.toReal_coe]
  refine ⟨hyNBar, ?_, ?_⟩
  · have h1 := hrate.2.2.1; rwa [hres, hBn] at h1
  · have h2 := hrate.2.2.2; rw [htoRealBar, htoRealStar, hBn] at h2
    convert h2 using 2; ring

end MetricWeightedAdmm

/-! ### Adaptive Penalty Rescaling, Consensus Certificates, and Fuel-Bounded Runner -/

section AdaptiveRescalingAndCertificates

section WeightUpdate
variable {n : ℕ}

/-- Coupled ADMM penalty-weight and scaled-dual update composing `w ← w + yM - yN`,
`G ← γ • G`, and `w ← γ⁻¹ • w` into `(γ • G, γ⁻¹ • (w + yM - yN))`. -/
noncomputable def admmWeightDualUpdate (γ : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (w yM yN : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) :=
  (γ • G, γ⁻¹ • (w + yM - yN))
theorem admmWeightDualUpdate_def (γ : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (w yM yN : EuclideanSpace ℝ (Fin n)) :
    admmWeightDualUpdate γ G w yM yN = (γ • G, γ⁻¹ • (w + yM - yN)) := rfl
@[simp, grind =] theorem admmWeightDualUpdate_fst (γ : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (w yM yN : EuclideanSpace ℝ (Fin n)) : (admmWeightDualUpdate γ G w yM yN).1 = γ • G := rfl
@[simp, grind =] theorem admmWeightDualUpdate_snd (γ : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (w yM yN : EuclideanSpace ℝ (Fin n)) :
    (admmWeightDualUpdate γ G w yM yN).2 = γ⁻¹ • (w + yM - yN) := rfl
@[simp, grind =] theorem admmWeightDualUpdate_one (G : Matrix (Fin n) (Fin n) ℝ)
    (w yM yN : EuclideanSpace ℝ (Fin n)) :
    admmWeightDualUpdate 1 G w yM yN = (G, admmDualStep w yM yN) := by
  simp [admmWeightDualUpdate_def, admmDualStep_def]

/-- **Unscaled dual multiplier invariance** (`0 < γ`):
`(γ • G) (γ⁻¹ • (w + yM - yN)) = G w + G (yM - yN)`. -/
theorem toEuclideanCLM_admmWeightDualUpdate {γ : ℝ} (hγ : 0 < γ) (G : Matrix (Fin n) (Fin n) ℝ)
    (w yM yN : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (γ • G) (γ⁻¹ • (w + yM - yN)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) G w + Matrix.toEuclideanCLM (𝕜 := ℝ) G (yM - yN) := by
  apply WithLp.ofLp_injective 2
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul,
    smul_mulVec, mulVec_smul, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, ← mulVec_add]
  congr 1
  abel

/-- Positive scalar multiples of positive-definite matrices remain positive definite. -/
theorem posDef_smul_of_pos {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {γ : ℝ} (hγ : 0 < γ) :
    (γ • G).PosDef := by
  rw [posDef_iff_dotProduct_mulVec] at hG ⊢
  refine ⟨by simpa [IsHermitian, conjTranspose_smul] using congrArg (γ • ·) hG.1, fun x hx ↦ ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hγ (hG.2 hx)

/-- Geometric weight scaling `γ ^ k • G` preserves positive definiteness for all `k : ℕ`. -/
theorem posDef_pow_smul {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (k : ℕ) : (γ ^ k • G).PosDef := posDef_smul_of_pos hG (pow_pos hγ k)

end WeightUpdate

variable {n_x n_z m_f m_b : ℕ}

/-- Consensus threshold predicate `‖yM - yN‖ ≤ Δ`. -/
def IsConsensusPair (Δ : ℝ) (yM yN : PrimalVec n_x n_z) : Prop := ‖yM - yN‖ ≤ Δ
theorem isConsensusPair_def (Δ : ℝ) (yM yN : PrimalVec n_x n_z) :
    IsConsensusPair Δ yM yN = (‖yM - yN‖ ≤ Δ) := rfl
@[simp, grind =] theorem isConsensusPair_iff {Δ : ℝ} {yM yN : PrimalVec n_x n_z} :
    IsConsensusPair Δ yM yN ↔ ‖yM - yN‖ ≤ Δ := Iff.rfl

theorem IsConsensusPair.symm {Δ : ℝ} {yM yN : PrimalVec n_x n_z} (h : IsConsensusPair Δ yM yN) :
    IsConsensusPair Δ yN yM := by rwa [isConsensusPair_iff, norm_sub_rev]

theorem IsConsensusPair.mono {Δ₁ Δ₂ : ℝ} {yM yN : PrimalVec n_x n_z}
    (h : IsConsensusPair Δ₁ yM yN) (hΔ : Δ₁ ≤ Δ₂) : IsConsensusPair Δ₂ yM yN := h.trans hΔ

/-- **Zero-threshold consensus exactness**: `IsConsensusPair 0 yM yN` forces `yM = yN` and full
MINLP feasibility. -/
theorem consensus_zero_exact {P : MinlpProblem n_x n_z m_f m_b} {yM yN : PrimalVec n_x n_z}
    (hM : IsMipSubFeasible P yM) (hN : IsNlpSubFeasible P yN) (hC : IsConsensusPair 0 yM yN) :
    yM = yN ∧ IsMinlpFeasible P yM := by
  have heq : yM = yN := sub_eq_zero.mp (norm_le_zero_iff.mp hC)
  subst heq
  exact ⟨rfl, isMinlpFeasible_iff_mip_and_nlp.mpr ⟨hM, hN⟩⟩

/-- **Constant-penalty ADMM fixed-point theorem**: if `admmDualStep w yM yN = w` on
subproblem-feasible iterates, then `yM = yN` and `IsMinlpFeasible P yM`. -/
theorem admm_fixedPoint_minlpFeasible {P : MinlpProblem n_x n_z m_f m_b}
    {w yM yN : PrimalVec n_x n_z} (hM : IsMipSubFeasible P yM) (hN : IsNlpSubFeasible P yN)
    (hfp : admmDualStep w yM yN = w) : yM = yN ∧ IsMinlpFeasible P yM := by
  have heq : yM = yN := admmDualStep_eq_self_iff.mp hfp
  subst heq
  exact ⟨rfl, isMinlpFeasible_iff_mip_and_nlp.mpr ⟨hM, hN⟩⟩

/-- **Consensus saddle-point global MINLP optimality**: any saddle point `(yM, yN, lam)` of
`ADMM.admmLagrangian (mipExtObj P) (nlpExtObj P) id (-id) 0` on a feasible MINLP satisfies
`yM = yN`, `IsMinlpFeasible P yM`, and global MINLP optimality. -/
theorem saddlePoint_minlp_optimal {P : MinlpProblem n_x n_z m_f m_b}
    (hFeasDom : ∃ y₀, IsMinlpFeasible P y₀) {yM yN lam : PrimalVec n_x n_z}
    (hSad : ADMM.IsAdmmSaddlePoint (mipExtObj P) (nlpExtObj P)
      (ContinuousLinearMap.id ℝ (PrimalVec n_x n_z))
      (-ContinuousLinearMap.id ℝ (PrimalVec n_x n_z)) 0 yM yN lam) :
    yM = yN ∧ IsMinlpFeasible P yM ∧ IsMinOn P.fObj {y | IsMinlpFeasible P y} yM := by
  obtain ⟨y₀, hy₀⟩ := hFeasDom
  have hdom : ∃ u v, mipExtObj P u ≠ ⊤ ∧ nlpExtObj P v ≠ ⊤ :=
    ⟨y₀, y₀, by rw [mipExtObj_of_feasible hy₀.isMipSubFeasible]; exact EReal.coe_ne_top _,
      nlpExtObj_ne_top_iff.mpr hy₀.isNlpSubFeasible⟩
  have hpf := hSad.primal_feasible (mipExtObj_ne_bot P) (nlpExtObj_ne_bot P) hdom
  have hyM_mip : IsMipSubFeasible P yM := by
    by_contra h; exact hpf.2.1 (mipExtObj_of_not_feasible h)
  have hyN_nlp : IsNlpSubFeasible P yN := nlpExtObj_ne_top_iff.mp hpf.2.2.2.1
  have heq : yM = yN := by
    have h0 := hpf.2.2.2.2
    simp only [ContinuousLinearMap.id_apply, neg_apply] at h0
    exact sub_eq_zero.mp (by rwa [← sub_eq_add_neg] at h0)
  subst heq
  refine ⟨rfl, isMinlpFeasible_iff_mip_and_nlp.mpr ⟨hyM_mip, hyN_nlp⟩,
    isMinOn_iff.mpr fun y hy ↦ ?_⟩
  have hopt := hSad.primal_optimal (mipExtObj_ne_bot P) (nlpExtObj_ne_bot P) hdom
    (x := y) (z := y) (by simp)
  rw [mipExtObj_of_feasible hyM_mip, nlpExtObj_of_feasible hyN_nlp,
    mipExtObj_of_feasible hy.isMipSubFeasible, nlpExtObj_of_feasible hy.isNlpSubFeasible,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hopt
  linarith

/-- **Sub-half-threshold binary rounding and Lipschitz feasibility certificate**: whenever
`IsMipSubFeasible P yM`, `IsNlpSubFeasible P yN`, and `IsConsensusPair Δ yM yN` with `Δ < 1 / 2`:
1. Every relaxed discrete coordinate satisfies `|binPart yN r - binPart yM r| ≤ Δ`, and midpoint
   rounding `(if binPart yN r < 1 / 2 then 0 else 1)` recovers `binPart yM r` exactly.
2. Every `L`-Lipschitz nonlinear constraint `P.bNonlin j` satisfies `P.bNonlin j yM ≤ L * Δ`. -/
theorem sub_half_consensus_certificate {P : MinlpProblem n_x n_z m_f m_b} {Δ : ℝ}
    {yM yN : PrimalVec n_x n_z} (hM : IsMipSubFeasible P yM) (hN : IsNlpSubFeasible P yN)
    (hC : IsConsensusPair Δ yM yN) (hΔ : Δ < 1 / 2) :
    (∀ r : Fin n_z, |binPart yN r - binPart yM r| ≤ Δ ∧
        (if binPart yN r < 1 / 2 then (0 : ℝ) else 1) = binPart yM r) ∧
      ∀ (j : Fin m_b) (L : ℝ≥0), LipschitzWith L (P.bNonlin j) →
        P.bNonlin j yM ≤ (L : ℝ) * Δ := by
  refine ⟨fun r ↦ ?_, fun j L hLip ↦ ?_⟩
  · have hdev : |binPart yN r - binPart yM r| ≤ Δ := by
      have h1 := abs_binPart_apply_le_norm (yN - yM) r
      rw [binPart_sub, PiLp.sub_apply, norm_sub_rev] at h1
      exact h1.trans hC
    refine ⟨hdev, ?_⟩
    rcases hM.1 r with h0 | h1
    · have hlt : binPart yN r < 1 / 2 := by
        rw [abs_le] at hdev; linarith [show binPart yM r = 0 from h0]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; exact h0.symm
    · have hnlt : ¬ binPart yN r < 1 / 2 := by
        rw [abs_le] at hdev; linarith [show binPart yM r = 1 from h1]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnlt]; exact h1.symm
  · have hdist := hLip.dist_le_mul yM yN
    rw [Real.dist_eq, dist_eq_norm] at hdist
    have hsub : P.bNonlin j yM - P.bNonlin j yN ≤ (L : ℝ) * ‖yM - yN‖ :=
      (le_abs_self _).trans hdist
    have hmul : (L : ℝ) * ‖yM - yN‖ ≤ (L : ℝ) * Δ :=
      mul_le_mul_of_nonneg_left hC L.coe_nonneg
    linarith [hN.2.2 j]

/-- State record produced by the fuel-bounded ADMM runner `runAdmmSteps`. -/
@[ext]
structure AdmmIterate (n_x n_z : ℕ) where
  /-- Current MIP primal iterate `y_M`. -/
  yM : PrimalVec n_x n_z
  /-- Current NLP primal iterate `y_N`. -/
  yN : PrimalVec n_x n_z
  /-- Current scaled dual vector `w`. -/
  w : PrimalVec n_x n_z
  /-- Current penalty weight matrix `G`. -/
  G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ
  /-- Boolean flag indicating whether early stopping `‖yM - yN‖ ≤ Δ` occurred within fuel. -/
  converged : Bool

/-- Fuel-bounded ADMM execution loop alternating `solveMip`, `solveNlp`, and
`admmWeightDualUpdate γ`, halting as soon as `‖yM - yN‖ ≤ Δ`. -/
noncomputable def runAdmmSteps
    (solveMip solveNlp :
      Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ →
        PrimalVec n_x n_z → PrimalVec n_x n_z → PrimalVec n_x n_z)
    (γ Δ : ℝ) :
    ℕ → Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ →
      PrimalVec n_x n_z → PrimalVec n_x n_z → PrimalVec n_x n_z → AdmmIterate n_x n_z
  | 0, G, w, yM, yN => { yM := yM, yN := yN, w := w, G := G, converged := false }
  | fuel + 1, G, w, _, yN =>
      let yM' := solveMip G yN w
      let yN' := solveNlp G yM' w
      let upd := admmWeightDualUpdate γ G w yM' yN'
      by
        classical
        exact if ‖yM' - yN'‖ ≤ Δ then
          { yM := yM', yN := yN', w := upd.2, G := upd.1, converged := true }
        else
          runAdmmSteps solveMip solveNlp γ Δ fuel upd.1 upd.2 yM' yN'

theorem runAdmmSteps_def_zero
    (solveMip solveNlp :
      Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ →
        PrimalVec n_x n_z → PrimalVec n_x n_z → PrimalVec n_x n_z)
    (γ Δ : ℝ) (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (w yM yN : PrimalVec n_x n_z) :
    runAdmmSteps solveMip solveNlp γ Δ 0 G w yM yN =
      { yM := yM, yN := yN, w := w, G := G, converged := false } := rfl

@[simp, grind =] theorem runAdmmSteps_zero_converged
    (solveMip solveNlp :
      Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ →
        PrimalVec n_x n_z → PrimalVec n_x n_z → PrimalVec n_x n_z)
    (γ Δ : ℝ) (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ) (w yM yN : PrimalVec n_x n_z) :
    (runAdmmSteps solveMip solveNlp γ Δ 0 G w yM yN).converged = false := rfl

theorem runAdmmSteps_def_succ
    (solveMip solveNlp :
      Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ →
        PrimalVec n_x n_z → PrimalVec n_x n_z → PrimalVec n_x n_z)
    (γ Δ : ℝ) (fuel : ℕ) (G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ)
    (w yM yN : PrimalVec n_x n_z) :
    runAdmmSteps solveMip solveNlp γ Δ (fuel + 1) G w yM yN =
      let yM' := solveMip G yN w
      let yN' := solveNlp G yM' w
      let upd := admmWeightDualUpdate γ G w yM' yN'
      (by
        classical
        exact if ‖yM' - yN'‖ ≤ Δ then
          { yM := yM', yN := yN', w := upd.2, G := upd.1, converged := true }
        else
          runAdmmSteps solveMip solveNlp γ Δ fuel upd.1 upd.2 yM' yN') := rfl

/-- **Early-stopping soundness of `runAdmmSteps`**: whenever `runAdmmSteps` halts with
`converged = true` from a positive-definite initial weight `G` (`0 < γ`) and subproblem-feasible
step solvers `solveMip`, `solveNlp`, the returned iterate satisfies `out.G.PosDef`,
`IsMipSubFeasible P out.yM`, `IsNlpSubFeasible P out.yN`, and `IsConsensusPair Δ out.yM out.yN`. -/
theorem runAdmmSteps_sound (P : MinlpProblem n_x n_z m_f m_b)
    {solveMip solveNlp :
      Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ →
        PrimalVec n_x n_z → PrimalVec n_x n_z → PrimalVec n_x n_z}
    {γ Δ : ℝ} (hγ : 0 < γ)
    (hMip : ∀ G yN w, G.PosDef → IsMipSubFeasible P (solveMip G yN w))
    (hNlp : ∀ G yM w, G.PosDef → IsNlpSubFeasible P (solveNlp G yM w)) (fuel : ℕ) :
    ∀ {G : Matrix (Fin (n_x + n_z)) (Fin (n_x + n_z)) ℝ} (_ : G.PosDef)
      (w yM yN : PrimalVec n_x n_z),
      let out := runAdmmSteps solveMip solveNlp γ Δ fuel G w yM yN
      out.converged = true →
        out.G.PosDef ∧ IsMipSubFeasible P out.yM ∧ IsNlpSubFeasible P out.yN ∧
          IsConsensusPair Δ out.yM out.yN := by
  induction fuel with
  | zero =>
    intro G _ w yM yN
    dsimp only
    intro hconv
    rw [runAdmmSteps_zero_converged] at hconv
    cases hconv
  | succ fuel ih =>
    intro G hG w yM yN
    classical
    rw [runAdmmSteps_def_succ]
    dsimp only
    set yM' := solveMip G yN w
    set yN' := solveNlp G yM' w
    have hG' : (admmWeightDualUpdate γ G w yM' yN').1.PosDef := posDef_smul_of_pos hG hγ
    split_ifs with hle
    · intro _; exact ⟨hG', hMip G yN w hG, hNlp G yM' w hG, hle⟩
    · exact ih hG' (admmWeightDualUpdate γ G w yM' yN').2 yM' yN'

end AdaptiveRescalingAndCertificates

/-! ### Non-Vacuity and Mixed-Integer Nonconvex Non-Convergence Witnesses -/

section Witnesses

private noncomputable def oneStepWitnessProb : MinlpProblem 1 1 1 1 where
  fObj y := (contPart y 0 - 1) ^ 2 - 2 * binPart y 0
  fConv _ y := 1 - contPart y 0 - binPart y 0
  bNonlin _ y := (contPart y 0) ^ 2 - binPart y 0

/-- **Positive one-step exact consensus witness**: on `oneStepWitnessProb` (`n_x = 1, n_z = 1`)
with identity penalty `G = 1`, zero initial dual `w₀ = 0`, and fractional initial NLP iterate
`yN₀ = (1, 1/2)`, a single ADMM iteration reaches exact consensus `yM₁ = yN₁ = (1, 1)` at the
unique global MINLP minimizer. -/
theorem oneStepConsensus_witness :
    ∃ (P : MinlpProblem 1 1 1 1) (yN₀ yStar : PrimalVec 1 1),
      ¬ Optimization.IsBinaryVec (WithLp.ofLp (binPart yN₀)) ∧
      IsMicpProperty P ∧ IsMinlpFeasible P yStar ∧
      (∀ y, IsMinlpFeasible P y →
        P.fObj yStar ≤ P.fObj y ∧ (P.fObj y = P.fObj yStar ↔ y = yStar)) ∧
      IsMipStepMin P 1 yN₀ 0 yStar ∧ IsNlpStepMin P 1 yStar 0 yStar ∧
      IsConsensusPair 0 yStar yStar := by
  let P := oneStepWitnessProb
  let yN₀ : PrimalVec 1 1 := mkPrimal (WithLp.toLp 2 ![(1 : ℝ)]) (WithLp.toLp 2 ![(1 / 2 : ℝ)])
  let yStar : PrimalVec 1 1 := mkPrimal (WithLp.toLp 2 ![(1 : ℝ)]) (WithLp.toLp 2 ![(1 : ℝ)])
  have hxStar : contPart yStar 0 = 1 := by dsimp only [yStar]; rw [contPart_mkPrimal]; simp
  have hzStar : binPart yStar 0 = 1 := by dsimp only [yStar]; rw [binPart_mkPrimal]; simp
  have hxN₀ : contPart yN₀ 0 = 1 := by dsimp only [yN₀]; rw [contPart_mkPrimal]; simp
  have hzN₀ : binPart yN₀ 0 = 1 / 2 := by dsimp only [yN₀]; rw [binPart_mkPrimal]; simp
  have hyStar_feas : IsMinlpFeasible P yStar := by
    refine ⟨fun k ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases k; change Optimization.IsBinary (binPart yStar 0); rw [hzStar]
      exact Optimization.isBinary_one
    · fin_cases i; dsimp only [P, oneStepWitnessProb]; rw [hxStar, hzStar]; norm_num
    · fin_cases j; dsimp only [P, oneStepWitnessProb]; rw [hxStar, hzStar]; norm_num
  have hcx : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ ^ 2 = (u 0) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  refine ⟨P, yN₀, yStar, ?_, ?_, hyStar_feas, ?_, ?_, ?_, ?_⟩
  · intro hbin
    have h0 : binPart yN₀ 0 = 0 ∨ binPart yN₀ 0 = 1 := hbin 0
    rw [hzN₀] at h0; norm_num at h0
  · intro i
    refine ⟨convex_unitIntervalBinSet 1 1, fun u _ v _ a b _ _ hab ↦ ?_⟩
    simp only [P, oneStepWitnessProb, contPart_add, contPart_smul, binPart_add, binPart_smul,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  · intro y hy
    have hz_le : binPart y 0 ≤ 1 := (hy.1 0).le_one
    have hval : P.fObj yStar = -2 := by
      dsimp only [P, oneStepWitnessProb]; rw [hxStar, hzStar]; norm_num
    have hdiff : P.fObj y - P.fObj yStar = (contPart y 0 - 1) ^ 2 + 2 * (1 - binPart y 0) := by
      rw [hval]; dsimp only [P, oneStepWitnessProb]; ring
    refine ⟨by nlinarith [sq_nonneg (contPart y 0 - 1)], ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
    have hx1 : contPart y 0 = 1 := by
      have hsq : (contPart y 0 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (contPart y 0 - 1)]
      linarith [sq_eq_zero_iff.mp hsq]
    have hz1 : binPart y 0 = 1 := by nlinarith [sq_nonneg (contPart y 0 - 1)]
    rw [← mkPrimal_contPart_binPart y]; dsimp only [yStar]
    congr 1
    · ext i; fin_cases i; simpa using hx1
    · ext k; fin_cases k; simpa using hz1
  · rw [isMipStepMin_iff, isMinOn_iff]
    intro y hy
    rw [mipSubObj_apply, mipSubObj_apply, metricNormSq_one_eq_norm_sq, metricNormSq_one_eq_norm_sq]
    simp only [add_zero, norm_primalVec_sq, contPart_sub, binPart_sub, hcx, PiLp.sub_apply]
    dsimp only [P, oneStepWitnessProb]; rw [hxStar, hzStar, hxN₀, hzN₀]
    rcases hy.1 0 with hz0 | hz1
    · rw [show binPart y 0 = 0 from hz0]; nlinarith [sq_nonneg (contPart y 0 - 1)]
    · rw [show binPart y 0 = 1 from hz1]; nlinarith [sq_nonneg (contPart y 0 - 1)]
  · rw [isNlpStepMin_iff, isMinOn_iff]
    intro y hy
    rw [nlpSubObj_apply, nlpSubObj_apply, metricNormSq_one_eq_norm_sq, metricNormSq_one_eq_norm_sq]
    simp only [add_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, norm_primalVec_sq, contPart_sub, binPart_sub, hcx, PiLp.sub_apply]
    dsimp only [P, oneStepWitnessProb]; rw [hxStar, hzStar]
    have hz_le : binPart y 0 ≤ 1 := (hy.1 0).2
    nlinarith [sq_nonneg (contPart y 0 - 1), sq_nonneg (binPart y 0 - 1)]
  · simp [IsConsensusPair]

private noncomputable def nonconvWitnessProb : MinlpProblem 0 1 0 1 where
  fObj y := (binPart y 0) ^ 2
  fConv i := Fin.elim0 i
  bNonlin _ y := (binPart y 0 - 1 / 2) ^ 2 - 3 * (binPart y 0 - 1 / 2) ^ 4

/-- **Mixed-integer nonconvex ADMM non-convergence witness**: there exists a concrete `n_x = 0,
n_z = 1` MINLP with a genuinely nonconvex constraint `bNonlin 0` on `[0, 1]` such that:
1. Both the MIP and NLP ADMM subproblems are feasible and attain exact global minimizers
   (`IsMipStepMin`, `IsNlpStepMin`) for *every* matrix `G`, *every* dual `w`, and *every* previous
   iterate;
2. Every MIP-feasible iterate `yM` and NLP-feasible iterate `yN` satisfy `‖yM - yN‖ = 1 / 2`;
3. Consequently, for every `Δ < 1 / 2`, consensus `IsConsensusPair Δ yM yN` is never reached, and
   `runAdmmSteps` returns `converged = false` for every fuel budget `fuel : ℕ`. -/
theorem nonconvexAdmm_nonconvergence_witness :
    ∃ P : MinlpProblem 0 1 0 1,
      ¬ ConvexOn ℝ {y : PrimalVec 0 1 | Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart y))}
          (P.bNonlin 0) ∧
      (∀ (G : Matrix (Fin 1) (Fin 1) ℝ) (yN w : PrimalVec 0 1),
        ∃ yM, IsMipSubFeasible P yM ∧ IsMipStepMin P G yN w yM) ∧
      (∀ (G : Matrix (Fin 1) (Fin 1) ℝ) (yM w : PrimalVec 0 1),
        ∃ yN, IsNlpSubFeasible P yN ∧ IsNlpStepMin P G yM w yN) ∧
      (∀ yM yN : PrimalVec 0 1,
        IsMipSubFeasible P yM → IsNlpSubFeasible P yN → ‖yM - yN‖ = 1 / 2) ∧
      ∀ (solveMip solveNlp : Matrix (Fin 1) (Fin 1) ℝ → PrimalVec 0 1 → PrimalVec 0 1 →
          PrimalVec 0 1),
        (∀ G yN w, IsMipSubFeasible P (solveMip G yN w)) →
        (∀ G yM w, IsNlpSubFeasible P (solveNlp G yM w)) →
        ∀ (γ Δ : ℝ), Δ < 1 / 2 → ∀ (fuel : ℕ) (G : Matrix (Fin 1) (Fin 1) ℝ)
          (w yM yN : PrimalVec 0 1),
          (runAdmmSteps solveMip solveNlp γ Δ fuel G w yM yN).converged = false := by
  let P := nonconvWitnessProb
  let yZero : PrimalVec 0 1 := WithLp.toLp 2 ![(0 : ℝ)]
  let yOne : PrimalVec 0 1 := WithLp.toLp 2 ![(1 : ℝ)]
  let yHalf : PrimalVec 0 1 := WithLp.toLp 2 ![(1 / 2 : ℝ)]
  have hbin0 : ∀ v : PrimalVec 0 1, binPart v 0 = v 0 := fun _ ↦ rfl
  have hyZero0 : yZero 0 = 0 := rfl
  have hyOne0 : yOne 0 = 1 := rfl
  have hyHalf0 : yHalf 0 = 1 / 2 := rfl
  have hyZero_mip : IsMipSubFeasible P yZero :=
    ⟨fun k ↦ by fin_cases k; change Optimization.IsBinary (binPart yZero 0); rw [hbin0, hyZero0]
                exact Optimization.isBinary_zero,
      fun i ↦ Fin.elim0 i⟩
  have hyOne_mip : IsMipSubFeasible P yOne :=
    ⟨fun k ↦ by fin_cases k; change Optimization.IsBinary (binPart yOne 0); rw [hbin0, hyOne0]
                exact Optimization.isBinary_one,
      fun i ↦ Fin.elim0 i⟩
  have hyHalf_nlp : IsNlpSubFeasible P yHalf := by
    refine ⟨fun k ↦ ?_, fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    · fin_cases k; change 0 ≤ binPart yHalf 0 ∧ binPart yHalf 0 ≤ 1; rw [hbin0, hyHalf0]; norm_num
    · fin_cases j; dsimp only [P, nonconvWitnessProb]; rw [hbin0, hyHalf0]; norm_num
  have hMipEq : ∀ y : PrimalVec 0 1, IsMipSubFeasible P y → y = yZero ∨ y = yOne := fun y hy ↦ by
    rcases hy.1 0 with h0 | h1
    · left; ext idx; fin_cases idx; exact (hbin0 y).symm.trans (h0.trans hyZero0.symm)
    · right; ext idx; fin_cases idx; exact (hbin0 y).symm.trans (h1.trans hyOne0.symm)
  have hNlpEq : ∀ y : PrimalVec 0 1, IsNlpSubFeasible P y → y = yHalf := fun y hy ↦ by
    have hb := hy.2.2 0
    have hbox := hy.1 0
    dsimp only [P, nonconvWitnessProb] at hb
    set u : ℝ := binPart y 0 - 1 / 2
    have hu_sq : u ^ 2 ≤ 1 / 4 := by
      have h0 : 0 ≤ binPart y 0 := hbox.1
      have h1 : binPart y 0 ≤ 1 := hbox.2
      dsimp only [u]; nlinarith
    have hfac : u ^ 2 - 3 * u ^ 4 = u ^ 2 * (1 - 3 * u ^ 2) := by ring
    have hpos : 0 < 1 - 3 * u ^ 2 := by linarith
    have hu0 : u = 0 := sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_left (hfac ▸ hb) hpos) (sq_nonneg u))
    have hy0 : binPart y 0 = 1 / 2 := by dsimp only [u] at hu0; linarith
    ext idx; fin_cases idx; exact (hbin0 y).symm.trans (hy0.trans hyHalf0.symm)
  have hDist : ∀ yM yN : PrimalVec 0 1,
      IsMipSubFeasible P yM → IsNlpSubFeasible P yN → ‖yM - yN‖ = 1 / 2 := by
    intro yM yN hM hN
    rw [hNlpEq yN hN]
    have hnorm1 : ∀ v : PrimalVec 0 1, ‖v‖ = |v 0| := fun v ↦ by
      have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg v) (abs_nonneg _)).mp hsq
    rcases hMipEq yM hM with rfl | rfl
    · rw [hnorm1, PiLp.sub_apply, hyZero0, hyHalf0]; norm_num
    · rw [hnorm1, PiLp.sub_apply, hyOne0, hyHalf0]; norm_num
  refine ⟨P, ?_, ?_, ?_, hDist, ?_⟩
  · rintro ⟨-, hconv⟩
    let u₁ : PrimalVec 0 1 := WithLp.toLp 2 ![(3 / 4 : ℝ)]
    let u₂ : PrimalVec 0 1 := WithLp.toLp 2 ![(1 : ℝ)]
    have hu₁0 : binPart u₁ 0 = 3 / 4 := rfl
    have hu₂0 : binPart u₂ 0 = 1 := rfl
    have hu₁ : Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart u₁)) := fun k ↦ by
      fin_cases k; change 0 ≤ binPart u₁ 0 ∧ binPart u₁ 0 ≤ 1; rw [hu₁0]; norm_num
    have hu₂ : Optimization.IsUnitIntervalVec (WithLp.ofLp (binPart u₂)) := fun k ↦ by
      fin_cases k; change 0 ≤ binPart u₂ 0 ∧ binPart u₂ 0 ≤ 1; rw [hu₂0]; norm_num
    have hmid := hconv hu₁ hu₂ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hcomb : binPart ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) 0 = 7 / 8 := by
      rw [binPart_add, binPart_smul, binPart_smul, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hu₁0, hu₂0]
      norm_num
    dsimp only [P, nonconvWitnessProb] at hmid
    rw [hcomb, hu₁0, hu₂0, smul_eq_mul, smul_eq_mul] at hmid
    norm_num at hmid
  · intro G yN w
    rcases le_total (mipSubObj P G yN w yZero) (mipSubObj P G yN w yOne) with hle | hle
    · refine ⟨yZero, hyZero_mip, isMinOn_iff.mpr fun y hy ↦ ?_⟩
      rcases hMipEq y hy with rfl | rfl <;> [exact le_rfl; exact hle]
    · refine ⟨yOne, hyOne_mip, isMinOn_iff.mpr fun y hy ↦ ?_⟩
      rcases hMipEq y hy with rfl | rfl <;> [exact hle; exact le_rfl]
  · intro G yM w
    refine ⟨yHalf, hyHalf_nlp, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    rw [hNlpEq y hy]
  · intro solveMip solveNlp hMip hNlp γ Δ hΔ fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro G w yM yN
      classical
      rw [runAdmmSteps_def_succ]
      dsimp only
      have hnorm : ‖solveMip G yN w - solveNlp G (solveMip G yN w) w‖ = 1 / 2 :=
        hDist _ _ (hMip G yN w) (hNlp G (solveMip G yN w) w)
      have hnle : ¬ ‖solveMip G yN w - solveNlp G (solveMip G yN w) w‖ ≤ Δ := by
        rw [hnorm]; linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnle]
      exact ih _ _ _ _

end Witnesses

end Papers.arxiv_2312_13472
