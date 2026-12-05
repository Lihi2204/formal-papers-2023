module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Wen Peng, Jen-Chih Yao, "The
   Quasi-Newton Method for the Composite Multiobjective Optimization Problems",
   arXiv:2309.04966 (v1), https://arxiv.org/abs/2309.04966v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2309_04966.Subproblem

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multiobjective BFGS Quasi-Newton Algorithm, Armijo Backtracking, and Global Convergence

This module formalizes the Armijo backtracking line-search multiobjective BFGS quasi-Newton method
and its global convergence theory for composite multiobjective optimization problems on
`EuclideanSpace ℝ (Fin n)`:

1. **Iterate-level subproblem and Armijo backtracking line search**: fixed-matrix iterate bridges
   `iterSubproblemObj`, `iterQuasiNewtonDir`, and `iterQuasiNewtonVal`, the componentwise Armijo
   sufficient-decrease condition `SatisfiesArmijo`, the backtracking trial set `armijoStepSet`,
   existence of an accepted power `ζ ^ j` (`j : ℕ`), and the step-length selector `armijoStepSize`
   realizing the greatest element of `armijoStepSet`.
2. **Multiobjective BFGS quasi-Newton iteration**: algorithmic state `BFGSState`, single-step
   transition `bfgsNextState` with zero-direction stopping and componentwise primal BFGS matrix
   updates `Optimization.bfgsUpdate`, entrywise equivalence `bfgsUpdate_eq_paper_formula` with the
   rank-two update formula, and trajectory projections `bfgsTrajectory`, `bfgsIterX`, `bfgsIterB`,
   `bfgsIterDir`, `bfgsIterVal`, and `bfgsIterStepSize`. Note that the scalar `ω > 0` listed in the
   initialization step of the preprint is an unused carryover from a proximal-regularized family
   specialized here to `ω = 0`, and is therefore omitted from Lean signatures.
3. **Hereditary positive definiteness and strict multiobjective descent**: preservation of matrix
   symmetry (`isSymm_bfgsIterB`) and positive definiteness (`posDef_bfgsIterB`) under strong
   convexity of the smooth components, unconditional componentwise monotonicity
   (`antitone_cmopComp_bfgsIterX`), and the dichotomy between finite termination at a Pareto
   stationary and Pareto-optimal iterate versus infinite strict vector descent
   (`bfgsTrajectory_stops_or_strictly_decreases`).
4. **Uniform curvature, square-summable search directions, and global convergence**: uniform
   quadratic lower curvature `HasUniformIterCurvature` and `SatisfiesCondition41`, telescoping
   objective-decrease bounds, summability and vanishing of `λ_k * ‖d^k‖ ^ 2`, Pareto stationarity
   and Pareto optimality of every cluster point
   (`isParetoStationary_and_isParetoOptimum_of_mapClusterPt`), and existence and Pareto optimality
   of cluster points under bounded initial sublevel sets
   (`exists_mapClusterPt_and_all_paretoOptimum_of_bounded_sublevel`, `isBounded_cmop_sublevel`).
5. **Intended-domain composite benchmark witness**: an explicit `n = 2, m = 2` composite problem
   with distinct `C²` `1`-strongly convex smooth objectives and nonsmooth `ℓ₁` regularizers whose
   trajectory executes nontrivial BFGS/Armijo steps from a nonstationary initial point while
   satisfying all global convergence hypotheses (`exists_intended_domain_bfgs_convergence_witness`).

## Main declarations

- `Papers.arxiv_2309_04966.iterSubproblemObj`, `Papers.arxiv_2309_04966.iterQuasiNewtonDir`,
  `Papers.arxiv_2309_04966.iterQuasiNewtonVal`, `Papers.arxiv_2309_04966.SatisfiesArmijo`,
  `Papers.arxiv_2309_04966.armijoStepSet`, `Papers.arxiv_2309_04966.exists_nat_satisfiesArmijo`,
  `Papers.arxiv_2309_04966.armijoStepSize`, `Papers.arxiv_2309_04966.armijoStepSize_pos`,
  `Papers.arxiv_2309_04966.armijoStepSize_le_one`,
  `Papers.arxiv_2309_04966.satisfiesArmijo_armijoStepSize`,
  `Papers.arxiv_2309_04966.isGreatest_armijoStepSet`.
- `Papers.arxiv_2309_04966.BFGSState`, `Papers.arxiv_2309_04966.bfgsNextState`,
  `Papers.arxiv_2309_04966.bfgsUpdate_eq_paper_formula`,
  `Papers.arxiv_2309_04966.bfgsTrajectory`, `Papers.arxiv_2309_04966.bfgsIterX`,
  `Papers.arxiv_2309_04966.bfgsIterB`, `Papers.arxiv_2309_04966.bfgsIterDir`,
  `Papers.arxiv_2309_04966.bfgsIterVal`, `Papers.arxiv_2309_04966.bfgsIterStepSize`.
- `Papers.arxiv_2309_04966.isSymm_bfgsIterB`, `Papers.arxiv_2309_04966.posDef_bfgsIterB`,
  `Papers.arxiv_2309_04966.antitone_cmopComp_bfgsIterX`,
  `Papers.arxiv_2309_04966.bfgsTrajectory_stops_or_strictly_decreases`.
- `Papers.arxiv_2309_04966.HasUniformIterCurvature`,
  `Papers.arxiv_2309_04966.SatisfiesCondition41`,
  `Papers.arxiv_2309_04966.summable_stepSize_mul_norm_dir_sq`,
  `Papers.arxiv_2309_04966.tendsto_stepSize_mul_norm_dir_sq_zero`,
  `Papers.arxiv_2309_04966.isParetoStationary_and_isParetoOptimum_of_mapClusterPt`,
  `Papers.arxiv_2309_04966.isBounded_cmop_sublevel`,
  `Papers.arxiv_2309_04966.exists_mapClusterPt_and_all_paretoOptimum_of_bounded_sublevel`,
  `Papers.arxiv_2309_04966.exists_intended_domain_bfgs_convergence_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2309.04966v1`):

- Section 3, Armijo rule (Equation (20)) and Lemma 3.6: `iterSubproblemObj`, `iterQuasiNewtonDir`,
  `iterQuasiNewtonVal`, `SatisfiesArmijo`, `armijoStepSet`, `exists_nat_satisfiesArmijo`,
  `armijoStepSize`, `armijoStepSize_pos`, `armijoStepSize_le_one`,
  `satisfiesArmijo_armijoStepSize`, `armijoStepSize_ge_of_satisfiesArmijo`,
  `isGreatest_armijoStepSet`.
- Section 3, Algorithm 3.1 and Equation (21): `BFGSState`, `bfgsNextState`,
  `bfgsUpdate_eq_paper_formula`, `bfgsTrajectory`, `bfgsIterX`, `bfgsIterB`, `bfgsIterDir`,
  `bfgsIterVal`, `bfgsIterStepSize`, `bfgsIterStepSize_pos`, `bfgsIterStepSize_le_one`,
  `bfgsIterX_succ_eq`, `bfgsTrajectory_eq_of_dir_eq_zero`.
- Section 3, Remark 3.6(1)–(2): `isSymm_bfgsIterB`, `posDef_bfgsIterB`,
  `antitone_cmopComp_bfgsIterX`, `bfgsTrajectory_stops_or_strictly_decreases`.
- Section 4, Condition 4.1 and Lemma 4.1 (Equations (22)–(23)): `HasUniformIterCurvature`,
  `SatisfiesCondition41`, `cmopComp_bfgsIterX_le_add_sum`,
  `cmopComp_bfgsIterX_le_sub_sum_norm_sq`, `summable_stepSize_mul_norm_dir_sq`,
  `tendsto_stepSize_mul_norm_dir_sq_zero`.
- Section 4, Theorem 4.1(i)–(ii): `isParetoStationary_and_isParetoOptimum_of_mapClusterPt`,
  `isBounded_cmop_sublevel`, `exists_mapClusterPt_and_all_paretoOptimum_of_bounded_sublevel`,
  `exists_intended_domain_bfgs_convergence_witness`.

## Formalization Notes

Anchored to `main.tex` (`arXiv:2309.04966v1`):

1. **Proof of Theorem 4.1(i) (`main.tex` line 596)**: The proof in the preprint writes
   `d^{k_j} → d(x̄)` along a convergent subsequence `x^{k_j} → x̄` by appealing to continuity of
   `d(·)`, whereas the BFGS matrices `B_i^k` vary with the iteration index `k` rather than
   continuously with `x^k`. Under the standing composite multiobjective assumptions (`C²` strongly
   convex `g_i`, convex `h_i`, positive-definite `B_i^0`, and Condition 4.1), the theorem statement
   itself holds without extra hypotheses: we establish uniform boundedness of `d^k`, a uniform
   positive Armijo step-size bound, and linear trace growth `(B_i^k).trace ≤ C₀ + C₁ * k`, ruling
   out nonstationary cluster points by harmonic-series divergence.
2. **Minor notation**: Step 1 of Algorithm 3.1 (`main.tex` line 473) lists an unused parameter
   `ω > 0` (specialized to `ω = 0` per Remark 3.3(i)), and the proof of Theorem 4.1(ii)
   (`main.tex` line 618) writes `Remark 4.1(1)` for `Remark 3.6(1)`.
-/

@[expose] public section

namespace Papers.arxiv_2309_04966

open Filter Set Matrix
open scoped Topology InnerProductSpace

/-! ### Iterate-Level Subproblem and Armijo Backtracking Line Search -/

section ArmijoLineSearch

private lemma pow_antitone_of_mem_Icc {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    Antitone (fun j : ℕ ↦ ζ ^ j) :=
  antitone_nat_of_succ_le fun j ↦ by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hζ0 j) hζ1

private lemma pow_le_one_of_mem_Icc {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (j : ℕ) : ζ ^ j ≤ 1 := by
  simpa using pow_antitone_of_mem_Icc hζ0 hζ1 (Nat.zero_le j)

variable {m n : ℕ} [NeZero m]

section IterSubproblemDefs

variable (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
  (Bk : Fin m → Matrix (Fin n) (Fin n) ℝ) (xk : EuclideanSpace ℝ (Fin n))

/-- Iterate-level composite max-subproblem objective `θ_k(d) = max_i θ_{i,k}(d)` associated with a
fixed tuple of matrices `Bk : Fin m → Matrix (Fin n) (Fin n) ℝ` at iterate `xk`. -/
noncomputable def iterSubproblemObj (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  subproblemObj g h (fun i _ ↦ Bk i) xk d

/-- Function-level unfolding of `iterSubproblemObj`. -/
theorem iterSubproblemObj_def :
    iterSubproblemObj g h Bk xk = subproblemObj g h (fun i _ ↦ Bk i) xk := rfl

/-- Pointwise evaluation of `iterSubproblemObj`. -/
@[simp, grind =]
theorem iterSubproblemObj_apply (d : EuclideanSpace ℝ (Fin n)) :
    iterSubproblemObj g h Bk xk d = subproblemObj g h (fun i _ ↦ Bk i) xk d := rfl

/-- Iterate-level quasi-Newton search direction `d^k = argmin_d iterSubproblemObj g h Bk xk d`. -/
noncomputable def iterQuasiNewtonDir : EuclideanSpace ℝ (Fin n) :=
  quasiNewtonDir g h (fun i _ ↦ Bk i) xk

/-- Definitional unfolding of `iterQuasiNewtonDir`. -/
theorem iterQuasiNewtonDir_def :
    iterQuasiNewtonDir g h Bk xk = quasiNewtonDir g h (fun i _ ↦ Bk i) xk := rfl

/-- Iterate-level optimal subproblem value `α_k = iterSubproblemObj g h Bk xk d^k`. -/
noncomputable def iterQuasiNewtonVal : ℝ := quasiNewtonVal g h (fun i _ ↦ Bk i) xk

/-- Definitional unfolding of `iterQuasiNewtonVal`. -/
theorem iterQuasiNewtonVal_def :
    iterQuasiNewtonVal g h Bk xk = quasiNewtonVal g h (fun i _ ↦ Bk i) xk := rfl

end IterSubproblemDefs

/-- Multiobjective Armijo sufficient-decrease condition at iterate `(xk, Bk)` with parameter `ρ`:
every composite component satisfies `f_i(xk + lam • d^k) ≤ f_i(xk) + lam * ρ * α_k`. -/
def SatisfiesArmijo (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (Bk : Fin m → Matrix (Fin n) (Fin n) ℝ) (xk : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Prop :=
  ∀ i : Fin m, cmopComp g h i (xk + lam • iterQuasiNewtonDir g h Bk xk) ≤
    cmopComp g h i xk + lam * ρ * iterQuasiNewtonVal g h Bk xk

/-- Definitional unfolding of `SatisfiesArmijo`. -/
theorem satisfiesArmijo_def (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (Bk : Fin m → Matrix (Fin n) (Fin n) ℝ) (xk : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    SatisfiesArmijo g h ρ Bk xk lam =
      (∀ i : Fin m, cmopComp g h i (xk + lam • iterQuasiNewtonDir g h Bk xk) ≤
        cmopComp g h i xk + lam * ρ * iterQuasiNewtonVal g h Bk xk) := rfl

/-- Componentwise characterization of `SatisfiesArmijo`. -/
@[simp, grind =]
theorem satisfiesArmijo_iff {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ}
    {Bk : Fin m → Matrix (Fin n) (Fin n) ℝ} {xk : EuclideanSpace ℝ (Fin n)} {lam : ℝ} :
    SatisfiesArmijo g h ρ Bk xk lam ↔
      ∀ i : Fin m, cmopComp g h i (xk + lam • iterQuasiNewtonDir g h Bk xk) ≤
        cmopComp g h i xk + lam * ρ * iterQuasiNewtonVal g h Bk xk := Iff.rfl

/-- Backtracking trial set `{ζ ^ j | j : ℕ, SatisfiesArmijo g h ρ Bk xk (ζ ^ j)}`. Since `j : ℕ`
includes `0`, unit step size `ζ ^ 0 = 1` is tested first. -/
def armijoStepSet (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
    (Bk : Fin m → Matrix (Fin n) (Fin n) ℝ) (xk : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {lam | ∃ j : ℕ, lam = ζ ^ j ∧ SatisfiesArmijo g h ρ Bk xk lam}

/-- Definitional unfolding of `armijoStepSet`. -/
theorem armijoStepSet_def (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
    (Bk : Fin m → Matrix (Fin n) (Fin n) ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    armijoStepSet g h ρ ζ Bk xk =
      {lam | ∃ j : ℕ, lam = ζ ^ j ∧ SatisfiesArmijo g h ρ Bk xk lam} := rfl

/-- Membership characterization for `armijoStepSet`. -/
@[simp, grind =]
theorem mem_armijoStepSet_iff {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {Bk : Fin m → Matrix (Fin n) (Fin n) ℝ} {xk : EuclideanSpace ℝ (Fin n)} {lam : ℝ} :
    lam ∈ armijoStepSet g h ρ ζ Bk xk ↔
      ∃ j : ℕ, lam = ζ ^ j ∧ SatisfiesArmijo g h ρ Bk xk lam := Iff.rfl

/-- Finite termination of Armijo backtracking: for `ρ, ζ ∈ (0, 1)`, smooth differentiable `g i` at
`xk`, convex `h i`, and positive-definite matrices `Bk i`, there exists `j : ℕ` such that `ζ ^ j`
satisfies `SatisfiesArmijo` (both at Pareto-stationary and at nonstationary points). -/
theorem exists_nat_satisfiesArmijo {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {Bk : Fin m → Matrix (Fin n) (Fin n) ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xk)
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hBk : ∀ i : Fin m, (Bk i).PosDef) :
    ∃ j : ℕ, SatisfiesArmijo g h ρ Bk xk (ζ ^ j) := by
  have hB_unif : IsUniformlyPosDefApprox (fun i _ ↦ Bk i) xk :=
    isUniformlyPosDefApprox_iff_forall_posDef.mpr hBk
  by_cases hstat : IsParetoStationary (cmopObj g h) xk
  · obtain ⟨hd0, hval0⟩ :=
      (isParetoStationary_iff_quasiNewtonDir_and_val_eq_zero hg hh hB_unif).mp hstat
    refine ⟨0, satisfiesArmijo_iff.mpr fun i ↦ ?_⟩
    rw [iterQuasiNewtonDir_def, iterQuasiNewtonVal_def, hd0, hval0]; simp
  · obtain ⟨lamBar, hlamBar_pos, hlamBar⟩ :=
      exists_pos_armijo_interval_of_not_isParetoStationary hρ hg hh hB_unif hstat
    obtain ⟨j, hj_lt⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hζ.1.le hζ.2).eventually
      (Iio_mem_nhds hlamBar_pos)).exists
    refine ⟨j, satisfiesArmijo_iff.mpr fun i ↦ ?_⟩
    rw [iterQuasiNewtonDir_def, iterQuasiNewtonVal_def]
    exact hlamBar (ζ ^ j) ⟨pow_pos hζ.1 j, le_of_lt hj_lt⟩ i

/-- Backtracking Armijo step length `ζ ^ j_min` where `j_min` is the least natural number satisfying
`SatisfiesArmijo g h ρ Bk xk (ζ ^ j_min)`, defaulting to `1` if none exists. -/
noncomputable def armijoStepSize (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
    (Bk : Fin m → Matrix (Fin n) (Fin n) ℝ) (xk : EuclideanSpace ℝ (Fin n)) : ℝ :=
  @dite _ (∃ j : ℕ, SatisfiesArmijo g h ρ Bk xk (ζ ^ j)) (Classical.dec _)
    (fun hEx ↦ ζ ^ @Nat.find _ (Classical.decPred _) hEx) (fun _ ↦ 1)

/-- Definitional unfolding of `armijoStepSize`. -/
theorem armijoStepSize_def (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
    (Bk : Fin m → Matrix (Fin n) (Fin n) ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    armijoStepSize g h ρ ζ Bk xk =
      @dite _ (∃ j : ℕ, SatisfiesArmijo g h ρ Bk xk (ζ ^ j)) (Classical.dec _)
        (fun hEx ↦ ζ ^ @Nat.find _ (Classical.decPred _) hEx) (fun _ ↦ 1) := rfl

/-- Whenever `0 < ζ`, the Armijo step length is strictly positive. -/
theorem armijoStepSize_pos (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) {ζ : ℝ}
    (Bk : Fin m → Matrix (Fin n) (Fin n) ℝ) (xk : EuclideanSpace ℝ (Fin n)) (hζ : 0 < ζ) :
    0 < armijoStepSize g h ρ ζ Bk xk := by
  rw [armijoStepSize_def]; split_ifs; exacts [pow_pos hζ _, zero_lt_one]

/-- Whenever `0 ≤ ζ ≤ 1`, the Armijo step length is at most `1`. -/
theorem armijoStepSize_le_one (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) {ζ : ℝ}
    (Bk : Fin m → Matrix (Fin n) (Fin n) ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) : armijoStepSize g h ρ ζ Bk xk ≤ 1 := by
  rw [armijoStepSize_def]; split_ifs; exacts [pow_le_one_of_mem_Icc hζ0 hζ1 _, le_rfl]

/-- Under the line-search hypotheses, `armijoStepSize g h ρ ζ Bk xk` satisfies `SatisfiesArmijo`. -/
theorem satisfiesArmijo_armijoStepSize {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {Bk : Fin m → Matrix (Fin n) (Fin n) ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xk)
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hBk : ∀ i : Fin m, (Bk i).PosDef) :
    SatisfiesArmijo g h ρ Bk xk (armijoStepSize g h ρ ζ Bk xk) := by
  have hEx := exists_nat_satisfiesArmijo hρ hζ hg hh hBk
  rw [armijoStepSize_def]; split_ifs
  exact @Nat.find_spec _ (Classical.decPred _) hEx

/-- Any accepted backtracking power `ζ ^ j` with `0 ≤ ζ ≤ 1` is at most `armijoStepSize`. -/
theorem armijoStepSize_ge_of_satisfiesArmijo {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {Bk : Fin m → Matrix (Fin n) (Fin n) ℝ} {xk : EuclideanSpace ℝ (Fin n)} {j : ℕ}
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hj : SatisfiesArmijo g h ρ Bk xk (ζ ^ j)) :
    ζ ^ j ≤ armijoStepSize g h ρ ζ Bk xk := by
  have hEx : ∃ j' : ℕ, SatisfiesArmijo g h ρ Bk xk (ζ ^ j') := ⟨j, hj⟩
  rw [armijoStepSize_def]; split_ifs
  exact pow_antitone_of_mem_Icc hζ0 hζ1 (@Nat.find_min' _ (Classical.decPred _) hEx j hj)

/-- `armijoStepSize g h ρ ζ Bk xk` is the greatest element of `armijoStepSet g h ρ ζ Bk xk`. -/
theorem isGreatest_armijoStepSet {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {Bk : Fin m → Matrix (Fin n) (Fin n) ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xk)
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hBk : ∀ i : Fin m, (Bk i).PosDef) :
    IsGreatest (armijoStepSet g h ρ ζ Bk xk) (armijoStepSize g h ρ ζ Bk xk) := by
  have hEx := exists_nat_satisfiesArmijo hρ hζ hg hh hBk
  refine ⟨mem_armijoStepSet_iff.mpr ⟨@Nat.find _ (Classical.decPred _) hEx, ?_,
    satisfiesArmijo_armijoStepSize hρ hζ hg hh hBk⟩, ?_⟩
  · rw [armijoStepSize_def]; split_ifs; rfl
  · rintro lam hlam
    obtain ⟨j, rfl, hj⟩ := mem_armijoStepSet_iff.mp hlam
    exact armijoStepSize_ge_of_satisfiesArmijo hζ.1.le hζ.2.le hj

end ArmijoLineSearch

/-! ### Multiobjective BFGS Quasi-Newton Iteration -/

section BFGSIteration

/-- Iterate state of the multiobjective BFGS quasi-Newton algorithm, pairing the current point `x`
with the tuple `B` of `m` Hessian-approximation matrices. -/
@[ext]
structure BFGSState (m n : ℕ) where
  /-- Current iterate in `EuclideanSpace ℝ (Fin n)`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current tuple of `n × n` Hessian-approximation matrices for the `m` smooth components. -/
  B : Fin m → Matrix (Fin n) (Fin n) ℝ

/-- Entrywise identity between `Optimization.bfgsUpdate (Bk i) sk.ofLp yk.ofLp` and the symmetric
rank-two BFGS update formula `B_i - (B_i s sᵀ B_i) / (sᵀ B_i s) + (y_i y_iᵀ) / (sᵀ y_i)`. -/
theorem bfgsUpdate_eq_paper_formula {m n : ℕ} {Bk : Fin m → Matrix (Fin n) (Fin n) ℝ} {i : Fin m}
    (hB : (Bk i).IsSymm) (sk yk : EuclideanSpace ℝ (Fin n)) (p q : Fin n) :
    Optimization.bfgsUpdate (Bk i) sk.ofLp yk.ofLp p q =
      (Bk i - (1 / (sk.ofLp ⬝ᵥ (Bk i *ᵥ sk.ofLp))) •
          (Bk i * Matrix.vecMulVec sk.ofLp sk.ofLp * Bk i) +
        (1 / (sk.ofLp ⬝ᵥ yk.ofLp)) • Matrix.vecMulVec yk.ofLp yk.ofLp) p q := by
  rw [Optimization.bfgsUpdate_apply]
  have hprod : (Bk i * Matrix.vecMulVec sk.ofLp sk.ofLp * Bk i) p q =
      (Bk i *ᵥ sk.ofLp) p * (Bk i *ᵥ sk.ofLp) q := by
    rw [mul_vecMulVec, vecMulVec_mul, Matrix.vecMulVec_apply, ← mulVec_transpose, hB.eq]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, hprod, dotProduct_comm yk.ofLp sk.ofLp]

variable {m n : ℕ} [NeZero m]

/-- One step of the multiobjective BFGS quasi-Newton method with Armijo backtracking: stops in place
when `iterQuasiNewtonDir g h st.B st.x = 0`, and otherwise advances along `armijoStepSize` and
updates every `st.B i` by `Optimization.bfgsUpdate`. -/
noncomputable def bfgsNextState (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
    (st : BFGSState m n) : BFGSState m n :=
  @ite _ (iterQuasiNewtonDir g h st.B st.x = 0) (Classical.dec _) st
    (let lam := armijoStepSize g h ρ ζ st.B st.x
     let xNext := st.x + lam • iterQuasiNewtonDir g h st.B st.x
     let sk := xNext - st.x
     { x := xNext
       B := fun i ↦ Optimization.bfgsUpdate (st.B i) sk.ofLp
         (gradient (g i) xNext - gradient (g i) st.x).ofLp })

/-- Definitional unfolding of `bfgsNextState`. -/
theorem bfgsNextState_def (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
    (st : BFGSState m n) :
    bfgsNextState g h ρ ζ st =
      @ite _ (iterQuasiNewtonDir g h st.B st.x = 0) (Classical.dec _) st
        (let lam := armijoStepSize g h ρ ζ st.B st.x
         let xNext := st.x + lam • iterQuasiNewtonDir g h st.B st.x
         let sk := xNext - st.x
         { x := xNext
           B := fun i ↦ Optimization.bfgsUpdate (st.B i) sk.ofLp
             (gradient (g i) xNext - gradient (g i) st.x).ofLp }) := rfl

/-- When the search direction vanishes, `bfgsNextState` leaves the state unchanged. -/
theorem bfgsNextState_of_dir_eq_zero {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {st : BFGSState m n} (hd : iterQuasiNewtonDir g h st.B st.x = 0) :
    bfgsNextState g h ρ ζ st = st := by
  rw [bfgsNextState_def]; split_ifs; rfl

/-- When the search direction is nonzero, `bfgsNextState` performs the Armijo step and componentwise
BFGS matrix update. -/
theorem bfgsNextState_of_dir_ne_zero {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {st : BFGSState m n} (hd : iterQuasiNewtonDir g h st.B st.x ≠ 0) :
    bfgsNextState g h ρ ζ st =
      (let lam := armijoStepSize g h ρ ζ st.B st.x
       let xNext := st.x + lam • iterQuasiNewtonDir g h st.B st.x
       let sk := xNext - st.x
       { x := xNext
         B := fun i ↦ Optimization.bfgsUpdate (st.B i) sk.ofLp
           (gradient (g i) xNext - gradient (g i) st.x).ofLp }) := by
  rw [bfgsNextState_def]; split_ifs with h0; exacts [False.elim (hd h0), rfl]

/-- Unconditional iterate-position step formula `(bfgsNextState g h ρ ζ st).x = st.x + λ • d`,
valid both when `d = 0` and when `d ≠ 0`. -/
theorem bfgsNextState_x_eq (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
    (st : BFGSState m n) :
    (bfgsNextState g h ρ ζ st).x =
      st.x + armijoStepSize g h ρ ζ st.B st.x • iterQuasiNewtonDir g h st.B st.x := by
  rw [bfgsNextState_def]
  split_ifs with hd
  · simp [hd]
  · rfl

section TrajectoryProjections

variable (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ)

/-- Infinite state sequence `(x^k, B^k)` generated by the multiobjective BFGS algorithm from
initial point `x₀` and initial Hessian-approximation tuple `B₀`. -/
noncomputable def bfgsTrajectory : ℕ → BFGSState m n
  | 0 => ⟨x₀, B₀⟩
  | k + 1 => bfgsNextState g h ρ ζ (bfgsTrajectory k)

/-- Initial state of `bfgsTrajectory`. -/
@[simp, grind =]
theorem bfgsTrajectory_zero : bfgsTrajectory g h ρ ζ x₀ B₀ 0 = ⟨x₀, B₀⟩ := rfl

/-- Step recurrence of `bfgsTrajectory`. -/
@[simp, grind =]
theorem bfgsTrajectory_succ (k : ℕ) :
    bfgsTrajectory g h ρ ζ x₀ B₀ (k + 1) =
      bfgsNextState g h ρ ζ (bfgsTrajectory g h ρ ζ x₀ B₀ k) := rfl

/-- Point iterate `x^k` at step `k` of `bfgsTrajectory`. -/
noncomputable def bfgsIterX (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (bfgsTrajectory g h ρ ζ x₀ B₀ k).x

/-- Definitional unfolding of `bfgsIterX`. -/
theorem bfgsIterX_def (k : ℕ) : bfgsIterX g h ρ ζ x₀ B₀ k = (bfgsTrajectory g h ρ ζ x₀ B₀ k).x :=
  rfl

/-- Initial iterate `bfgsIterX g h ρ ζ x₀ B₀ 0 = x₀`. -/
@[simp, grind =]
theorem bfgsIterX_zero : bfgsIterX g h ρ ζ x₀ B₀ 0 = x₀ := rfl

/-- Matrix-tuple iterate `B^k` at step `k` of `bfgsTrajectory`. -/
noncomputable def bfgsIterB (k : ℕ) : Fin m → Matrix (Fin n) (Fin n) ℝ :=
  (bfgsTrajectory g h ρ ζ x₀ B₀ k).B

/-- Definitional unfolding of `bfgsIterB`. -/
theorem bfgsIterB_def (k : ℕ) : bfgsIterB g h ρ ζ x₀ B₀ k = (bfgsTrajectory g h ρ ζ x₀ B₀ k).B :=
  rfl

/-- Initial matrix tuple `bfgsIterB g h ρ ζ x₀ B₀ 0 = B₀`. -/
@[simp, grind =]
theorem bfgsIterB_zero : bfgsIterB g h ρ ζ x₀ B₀ 0 = B₀ := rfl

/-- Quasi-Newton search direction `d^k` at step `k` of `bfgsTrajectory`. -/
noncomputable def bfgsIterDir (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  iterQuasiNewtonDir g h (bfgsIterB g h ρ ζ x₀ B₀ k) (bfgsIterX g h ρ ζ x₀ B₀ k)

/-- Definitional unfolding of `bfgsIterDir`. -/
theorem bfgsIterDir_def (k : ℕ) : bfgsIterDir g h ρ ζ x₀ B₀ k =
    iterQuasiNewtonDir g h (bfgsIterB g h ρ ζ x₀ B₀ k) (bfgsIterX g h ρ ζ x₀ B₀ k) := rfl

/-- Initial search direction `bfgsIterDir g h ρ ζ x₀ B₀ 0 = iterQuasiNewtonDir g h B₀ x₀`. -/
@[simp, grind =]
theorem bfgsIterDir_zero : bfgsIterDir g h ρ ζ x₀ B₀ 0 = iterQuasiNewtonDir g h B₀ x₀ := rfl

/-- Optimal subproblem value `α_k` at step `k` of `bfgsTrajectory`. -/
noncomputable def bfgsIterVal (k : ℕ) : ℝ :=
  iterQuasiNewtonVal g h (bfgsIterB g h ρ ζ x₀ B₀ k) (bfgsIterX g h ρ ζ x₀ B₀ k)

/-- Definitional unfolding of `bfgsIterVal`. -/
theorem bfgsIterVal_def (k : ℕ) : bfgsIterVal g h ρ ζ x₀ B₀ k =
    iterQuasiNewtonVal g h (bfgsIterB g h ρ ζ x₀ B₀ k) (bfgsIterX g h ρ ζ x₀ B₀ k) := rfl

/-- Initial subproblem value `bfgsIterVal g h ρ ζ x₀ B₀ 0 = iterQuasiNewtonVal g h B₀ x₀`. -/
@[simp, grind =]
theorem bfgsIterVal_zero : bfgsIterVal g h ρ ζ x₀ B₀ 0 = iterQuasiNewtonVal g h B₀ x₀ := rfl

/-- Armijo step length `λ_k` at step `k` of `bfgsTrajectory`. -/
noncomputable def bfgsIterStepSize (k : ℕ) : ℝ :=
  armijoStepSize g h ρ ζ (bfgsIterB g h ρ ζ x₀ B₀ k) (bfgsIterX g h ρ ζ x₀ B₀ k)

/-- Definitional unfolding of `bfgsIterStepSize`. -/
theorem bfgsIterStepSize_def (k : ℕ) : bfgsIterStepSize g h ρ ζ x₀ B₀ k =
    armijoStepSize g h ρ ζ (bfgsIterB g h ρ ζ x₀ B₀ k) (bfgsIterX g h ρ ζ x₀ B₀ k) := rfl

/-- Initial step size `bfgsIterStepSize g h ρ ζ x₀ B₀ 0 = armijoStepSize g h ρ ζ B₀ x₀`. -/
@[simp, grind =]
theorem bfgsIterStepSize_zero : bfgsIterStepSize g h ρ ζ x₀ B₀ 0 = armijoStepSize g h ρ ζ B₀ x₀ :=
  rfl

/-- Unconditional iterate step relation `x^{k+1} = x^k + λ_k • d^k` for every `k : ℕ`. -/
theorem bfgsIterX_succ_eq (k : ℕ) : bfgsIterX g h ρ ζ x₀ B₀ (k + 1) =
    bfgsIterX g h ρ ζ x₀ B₀ k + bfgsIterStepSize g h ρ ζ x₀ B₀ k • bfgsIterDir g h ρ ζ x₀ B₀ k :=
  bfgsNextState_x_eq g h ρ ζ (bfgsTrajectory g h ρ ζ x₀ B₀ k)

end TrajectoryProjections

/-- Whenever `0 < ζ`, every iterate step size `bfgsIterStepSize` is strictly positive. -/
theorem bfgsIterStepSize_pos (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) {ζ : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hζ : 0 < ζ) (k : ℕ) : 0 < bfgsIterStepSize g h ρ ζ x₀ B₀ k :=
  armijoStepSize_pos g h ρ _ _ hζ

/-- Whenever `0 ≤ ζ ≤ 1`, every iterate step size `bfgsIterStepSize` is at most `1`. -/
theorem bfgsIterStepSize_le_one (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) {ζ : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (k : ℕ) : bfgsIterStepSize g h ρ ζ x₀ B₀ k ≤ 1 :=
  armijoStepSize_le_one g h ρ _ _ hζ0 hζ1

/-- Once `bfgsIterDir g h ρ ζ x₀ B₀ k₀ = 0`, the BFGS state trajectory stays constant for all
`k ≥ k₀`. -/
theorem bfgsTrajectory_eq_of_dir_eq_zero {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {k₀ k : ℕ} (hd : bfgsIterDir g h ρ ζ x₀ B₀ k₀ = 0) (hk : k₀ ≤ k) :
    bfgsTrajectory g h ρ ζ x₀ B₀ k = bfgsTrajectory g h ρ ζ x₀ B₀ k₀ := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [bfgsTrajectory_succ, ih]; exact bfgsNextState_of_dir_eq_zero hd

end BFGSIteration

/-! ### Hereditary Positive Definiteness and Strict Multiobjective Descent -/

section TrajectoryProperties

variable {m n : ℕ} [NeZero m]

/-- Symmetry of every `B_i^0` is preserved across all iterations `k : ℕ` of `bfgsTrajectory`. -/
theorem isSymm_bfgsIterB (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : ∀ i : Fin m, (B₀ i).IsSymm) (k : ℕ) (i : Fin m) :
    (bfgsIterB g h ρ ζ x₀ B₀ k i).IsSymm := by
  induction k with
  | zero => exact hB₀ i
  | succ _ ih =>
    rw [bfgsIterB_def, bfgsTrajectory_succ, bfgsNextState_def]
    split_ifs; exacts [ih, Optimization.isSymm_bfgsUpdate ih _ _]

/-- Hereditary positive definiteness of the multiobjective BFGS matrices: when `0 < ζ`, each `g i`
is differentiable and strongly convex with a positive modulus on `ℝⁿ`, and each `B₀ i` is positive
definite, `(bfgsIterB g h ρ ζ x₀ B₀ k i).PosDef` holds for every `k : ℕ` and `i : Fin m`. -/
theorem posDef_bfgsIterB {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hζ : 0 < ζ) (hg_diff : ∀ i : Fin m, Differentiable ℝ (g i))
    (hg_sc : ∀ i : Fin m, ∃ η > 0, StrongConvexOn Set.univ η (g i))
    (hB₀ : ∀ i : Fin m, (B₀ i).PosDef) (k : ℕ) (i : Fin m) :
    (bfgsIterB g h ρ ζ x₀ B₀ k i).PosDef := by
  induction k with
  | zero => exact hB₀ i
  | succ k ih =>
    rw [bfgsIterB_def, bfgsTrajectory_succ]
    let st := bfgsTrajectory g h ρ ζ x₀ B₀ k
    by_cases hd : iterQuasiNewtonDir g h st.B st.x = 0
    · rw [bfgsNextState_of_dir_eq_zero hd]; exact ih
    · rw [bfgsNextState_of_dir_ne_zero hd]
      let lam := armijoStepSize g h ρ ζ st.B st.x
      let xNext := st.x + lam • iterQuasiNewtonDir g h st.B st.x
      let sk := xNext - st.x
      let yk := gradient (g i) xNext - gradient (g i) st.x
      have hlam_pos : 0 < lam := armijoStepSize_pos g h ρ st.B st.x hζ
      have hsk_ne : sk ≠ 0 := by
        rw [show sk = lam • iterQuasiNewtonDir g h st.B st.x by simp [sk, xNext]]
        exact smul_ne_zero hlam_pos.ne' hd
      have hsk_ofLp_ne : sk.ofLp ≠ 0 := fun h0 ↦ hsk_ne (by ext p; exact congrFun h0 p)
      obtain ⟨η, hη_pos, hsc_i⟩ := hg_sc i
      have hmono := inner_gradient_sub_ge_of_strongConvexOn hsc_i
        ((hg_diff i).differentiableAt (x := st.x)) ((hg_diff i).differentiableAt (x := xNext))
      have hsk_pos : 0 < ‖sk‖ := norm_pos_iff.mpr hsk_ne
      have hcurv_pos : 0 < yk.ofLp ⬝ᵥ sk.ofLp := by
        rw [show yk.ofLp ⬝ᵥ sk.ofLp = ⟪yk, sk⟫_ℝ by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
        exact lt_of_lt_of_le (by positivity) hmono
      exact Optimization.posDef_bfgsUpdate ih hsk_ofLp_ne hcurv_pos

private lemma cmopComp_bfgsIterX_succ_le_add
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hg_diff : ∀ i : Fin m, Differentiable ℝ (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hPD : ∀ (k : ℕ) (i : Fin m), (bfgsIterB g h ρ ζ x₀ B₀ k i).PosDef) (k : ℕ) (i : Fin m) :
    cmopComp g h i (bfgsIterX g h ρ ζ x₀ B₀ (k + 1)) ≤
      cmopComp g h i (bfgsIterX g h ρ ζ x₀ B₀ k) +
        bfgsIterStepSize g h ρ ζ x₀ B₀ k * ρ * bfgsIterVal g h ρ ζ x₀ B₀ k := by
  rw [bfgsIterX_succ_eq]
  exact satisfiesArmijo_iff.mp
    (satisfiesArmijo_armijoStepSize hρ hζ (fun j ↦ (hg_diff j).differentiableAt) hh (hPD k)) i

/-- Every component objective `k ↦ cmopComp g h i (bfgsIterX g h ρ ζ x₀ B₀ k)` is nonincreasing
along the BFGS trajectory. -/
theorem antitone_cmopComp_bfgsIterX {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hg_diff : ∀ i : Fin m, Differentiable ℝ (g i))
    (hg_sc : ∀ i : Fin m, ∃ η > 0, StrongConvexOn Set.univ η (g i))
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB₀ : ∀ i : Fin m, (B₀ i).PosDef) (i : Fin m) :
    Antitone (fun k ↦ cmopComp g h i (bfgsIterX g h ρ ζ x₀ B₀ k)) := by
  have hPD := posDef_bfgsIterB (h := h) (ρ := ρ) (x₀ := x₀) hζ.1 hg_diff hg_sc hB₀
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := cmopComp_bfgsIterX_succ_le_add hρ hζ hg_diff hh hPD k i
  have hlam_pos := bfgsIterStepSize_pos g h ρ x₀ B₀ hζ.1 k
  have hval_le : bfgsIterVal g h ρ ζ x₀ B₀ k ≤ 0 := by
    rw [bfgsIterVal_def, iterQuasiNewtonVal_def]
    exact quasiNewtonVal_nonpos hh (isUniformlyPosDefApprox_iff_forall_posDef.mpr (hPD k))
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hlam_pos hρ.1).le hval_le]

/-- Trajectory dichotomy for the multiobjective BFGS algorithm: either there exists an iteration `k`
at which `d^k = 0` and `x^k` is both Pareto stationary and a Pareto optimum, or every iterate `x^k`
is nonstationary with `d^k ≠ 0` and the vector objective strictly decreases in every component
(`F(x^{k+1}) < F(x^k)`) at every step `k : ℕ`. -/
theorem bfgsTrajectory_stops_or_strictly_decreases
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hg_diff : ∀ i : Fin m, Differentiable ℝ (g i))
    (hg_sc : ∀ i : Fin m, ∃ η > 0, StrongConvexOn Set.univ η (g i))
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB₀ : ∀ i : Fin m, (B₀ i).PosDef) :
    (∃ k : ℕ, bfgsIterDir g h ρ ζ x₀ B₀ k = 0 ∧
      IsParetoStationary (cmopObj g h) (bfgsIterX g h ρ ζ x₀ B₀ k) ∧
      IsParetoOptimum (cmopObj g h) (bfgsIterX g h ρ ζ x₀ B₀ k)) ∨
    (∀ k : ℕ, bfgsIterDir g h ρ ζ x₀ B₀ k ≠ 0 ∧
      ¬ IsParetoStationary (cmopObj g h) (bfgsIterX g h ρ ζ x₀ B₀ k) ∧
      Multiobjective.StronglyDominates
        (cmopObj g h (bfgsIterX g h ρ ζ x₀ B₀ (k + 1)))
        (cmopObj g h (bfgsIterX g h ρ ζ x₀ B₀ k))) := by
  have hPD := posDef_bfgsIterB (h := h) (ρ := ρ) (x₀ := x₀) hζ.1 hg_diff hg_sc hB₀
  have hsconv : ∀ i : Fin m, StrictConvexOn ℝ Set.univ (fun y ↦ cmopObj g h y i) := fun i ↦ by
    obtain ⟨η, hη_pos, hsc_i⟩ := hg_sc i; exact strictConvexOn_cmopComp hη_pos hsc_i (hh i)
  by_cases hex : ∃ k : ℕ, bfgsIterDir g h ρ ζ x₀ B₀ k = 0
  · left
    obtain ⟨k, hk⟩ := hex
    have hB_unif : IsUniformlyPosDefApprox
        (fun i _ ↦ bfgsIterB g h ρ ζ x₀ B₀ k i) (bfgsIterX g h ρ ζ x₀ B₀ k) :=
      isUniformlyPosDefApprox_iff_forall_posDef.mpr (hPD k)
    have hstat : IsParetoStationary (cmopObj g h) (bfgsIterX g h ρ ζ x₀ B₀ k) := by
      rw [isParetoStationary_iff_quasiNewtonDir_eq_zero
        (fun i ↦ (hg_diff i).differentiableAt) hh hB_unif]
      simpa [bfgsIterDir_def, iterQuasiNewtonDir_def] using hk
    exact ⟨k, hk, hstat, hstat.isParetoOptimum_of_strictConvex hsconv⟩
  · right
    push Not at hex
    intro k
    have hd_ne := hex k
    have hB_unif : IsUniformlyPosDefApprox
        (fun i _ ↦ bfgsIterB g h ρ ζ x₀ B₀ k i) (bfgsIterX g h ρ ζ x₀ B₀ k) :=
      isUniformlyPosDefApprox_iff_forall_posDef.mpr (hPD k)
    have hval_neg : bfgsIterVal g h ρ ζ x₀ B₀ k < 0 := by
      rw [bfgsIterVal_def, iterQuasiNewtonVal_def]
      exact (quasiNewtonDir_ne_zero_iff_quasiNewtonVal_neg hh hB_unif).mp
        (by simpa [bfgsIterDir_def, iterQuasiNewtonDir_def] using hd_ne)
    have hnot_stat : ¬ IsParetoStationary (cmopObj g h) (bfgsIterX g h ρ ζ x₀ B₀ k) := by
      rw [not_isParetoStationary_iff_quasiNewtonDir_ne_zero_and_val_neg
        (fun i ↦ (hg_diff i).differentiableAt) hh hB_unif]
      exact ⟨by simpa [bfgsIterDir_def, iterQuasiNewtonDir_def] using hd_ne,
        by simpa [bfgsIterVal_def, iterQuasiNewtonVal_def] using hval_neg⟩
    refine ⟨hd_ne, hnot_stat, Multiobjective.stronglyDominates_iff.mpr fun i ↦ ?_⟩
    rw [cmopObj_eq_cmopComp, cmopObj_eq_cmopComp]
    have hstep := cmopComp_bfgsIterX_succ_le_add hρ hζ hg_diff hh hPD k i
    have hlam_pos := bfgsIterStepSize_pos g h ρ x₀ B₀ hζ.1 k
    linarith [mul_neg_of_pos_of_neg (mul_pos hlam_pos hρ.1) hval_neg]

end TrajectoryProperties

/-! ### Uniform Curvature, Square-Summability, and Global Convergence -/

section GlobalConvergence

variable {m n : ℕ} [NeZero m]

/-- Uniform positive-definite lower-curvature modulus `σ > 0` across all iterations `k : ℕ` and
all components `j : Fin m` of `bfgsIterB`. -/
def HasUniformIterCurvature (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ (k : ℕ) (j : Fin m) (z : EuclideanSpace ℝ (Fin n)),
    σ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (bfgsIterB g h ρ ζ x₀ B₀ k j *ᵥ z.ofLp)

/-- Definitional unfolding of `HasUniformIterCurvature`. -/
theorem hasUniformIterCurvature_def (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    HasUniformIterCurvature g h ρ ζ x₀ B₀ σ =
      (0 < σ ∧ ∀ (k : ℕ) (j : Fin m) (z : EuclideanSpace ℝ (Fin n)),
        σ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (bfgsIterB g h ρ ζ x₀ B₀ k j *ᵥ z.ofLp)) := rfl

/-- Existential uniform positive-definiteness condition along the BFGS trajectory: there exists
`σ > 0` satisfying `HasUniformIterCurvature g h ρ ζ x₀ B₀ σ`. -/
def SatisfiesCondition41 (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ σ : ℝ, HasUniformIterCurvature g h ρ ζ x₀ B₀ σ

/-- Definitional unfolding of `SatisfiesCondition41`. -/
theorem satisfiesCondition41_def (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ ζ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesCondition41 g h ρ ζ x₀ B₀ = ∃ σ : ℝ, HasUniformIterCurvature g h ρ ζ x₀ B₀ σ := rfl

section CurvatureLemmas

variable {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ}

/-- Logical characterization of `HasUniformIterCurvature`. -/
@[simp, grind =]
theorem hasUniformIterCurvature_iff {σ : ℝ} :
    HasUniformIterCurvature g h ρ ζ x₀ B₀ σ ↔
      0 < σ ∧ ∀ (k : ℕ) (j : Fin m) (z : EuclideanSpace ℝ (Fin n)),
        σ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (bfgsIterB g h ρ ζ x₀ B₀ k j *ᵥ z.ofLp) := Iff.rfl

/-- Existential characterization of `SatisfiesCondition41`. -/
@[simp, grind =]
theorem satisfiesCondition41_iff :
    SatisfiesCondition41 g h ρ ζ x₀ B₀ ↔
      ∃ σ : ℝ, HasUniformIterCurvature g h ρ ζ x₀ B₀ σ := Iff.rfl

private lemma hasPosDefModuli_bfgsIterB_of_curv {σ : ℝ}
    (hB₀ : ∀ i : Fin m, (B₀ i).PosDef)
    (hcurv : HasUniformIterCurvature g h ρ ζ x₀ B₀ σ) (k : ℕ) :
    HasPosDefModuli (fun j _ ↦ bfgsIterB g h ρ ζ x₀ B₀ k j)
      (bfgsIterX g h ρ ζ x₀ B₀ k) (fun _ ↦ σ) := by
  obtain ⟨hσ_pos, hσ_le⟩ := hasUniformIterCurvature_iff.mp hcurv
  exact hasPosDefModuli_iff.mpr fun j ↦ ⟨isSymm_bfgsIterB g h ρ ζ x₀
    (fun i ↦ isHermitian_iff_isSymm.mp (hB₀ i).isHermitian) k j, hσ_pos, hσ_le k j⟩

private lemma minModulus_const (σ : ℝ) : minModulus (fun _ : Fin m ↦ σ) = σ := by
  rw [minModulus_def]
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)

private lemma bfgsIterVal_le_neg_half_mul_norm_sq {σ : ℝ}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB₀ : ∀ i : Fin m, (B₀ i).PosDef)
    (hcurv : HasUniformIterCurvature g h ρ ζ x₀ B₀ σ) (k : ℕ) :
    bfgsIterVal g h ρ ζ x₀ B₀ k ≤ -(σ / 2) * ‖bfgsIterDir g h ρ ζ x₀ B₀ k‖ ^ 2 := by
  have hle := quasiNewtonVal_le_neg_half_minModulus_mul_norm_sq (g := g) hh
    (hasPosDefModuli_bfgsIterB_of_curv hB₀ hcurv k)
  rwa [minModulus_const σ, ← iterQuasiNewtonVal_def, ← bfgsIterVal_def,
    ← iterQuasiNewtonDir_def, ← bfgsIterDir_def] at hle

/-- Telescoping Armijo decrease bound across `N` iterations:
`f_i(x^N) ≤ f_i(x₀) + ρ * ∑ k ∈ Finset.range N, λ_k * α_k`. -/
theorem cmopComp_bfgsIterX_le_add_sum (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hg_diff : ∀ i : Fin m, Differentiable ℝ (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB₀ : ∀ i : Fin m, (B₀ i).PosDef) (hcond : SatisfiesCondition41 g h ρ ζ x₀ B₀)
    (i : Fin m) (N : ℕ) :
    cmopComp g h i (bfgsIterX g h ρ ζ x₀ B₀ N) ≤ cmopComp g h i x₀ +
      ρ * ∑ k ∈ Finset.range N, bfgsIterStepSize g h ρ ζ x₀ B₀ k * bfgsIterVal g h ρ ζ x₀ B₀ k := by
  obtain ⟨σ, hcurv⟩ := satisfiesCondition41_iff.mp hcond
  have hPD : ∀ (k : ℕ) (j : Fin m), (bfgsIterB g h ρ ζ x₀ B₀ k j).PosDef :=
    fun k j ↦ (hasPosDefModuli_bfgsIterB_of_curv hB₀ hcurv k).posDef j
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := cmopComp_bfgsIterX_succ_le_add hρ hζ hg_diff hh hPD N i
    rw [Finset.sum_range_succ, mul_add]; linarith

/-- Telescoping quadratic sufficient-decrease bound across `N` iterations under
`HasUniformIterCurvature`:
`f_i(x^N) ≤ f_i(x₀) - (σ / 2) * ρ * ∑ k ∈ Finset.range N, λ_k * ‖d^k‖ ^ 2`. -/
theorem cmopComp_bfgsIterX_le_sub_sum_norm_sq {σ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hg_diff : ∀ i : Fin m, Differentiable ℝ (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB₀ : ∀ i : Fin m, (B₀ i).PosDef) (hcurv : HasUniformIterCurvature g h ρ ζ x₀ B₀ σ)
    (i : Fin m) (N : ℕ) :
    cmopComp g h i (bfgsIterX g h ρ ζ x₀ B₀ N) ≤ cmopComp g h i x₀ - (σ / 2) * ρ *
      ∑ k ∈ Finset.range N,
        bfgsIterStepSize g h ρ ζ x₀ B₀ k * ‖bfgsIterDir g h ρ ζ x₀ B₀ k‖ ^ 2 := by
  have htele := cmopComp_bfgsIterX_le_add_sum hρ hζ hg_diff hh hB₀ ⟨σ, hcurv⟩ i N
  have hsum_le :
      ∑ k ∈ Finset.range N, bfgsIterStepSize g h ρ ζ x₀ B₀ k * bfgsIterVal g h ρ ζ x₀ B₀ k ≤
        -(σ / 2) * ∑ k ∈ Finset.range N,
          bfgsIterStepSize g h ρ ζ x₀ B₀ k * ‖bfgsIterDir g h ρ ζ x₀ B₀ k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hlam_pos := bfgsIterStepSize_pos g h ρ x₀ B₀ hζ.1 k
    have hmul := mul_le_mul_of_nonneg_left (bfgsIterVal_le_neg_half_mul_norm_sq hh hB₀ hcurv k)
      hlam_pos.le
    have hr : bfgsIterStepSize g h ρ ζ x₀ B₀ k * (-(σ / 2) * ‖bfgsIterDir g h ρ ζ x₀ B₀ k‖ ^ 2) =
        -(σ / 2) * (bfgsIterStepSize g h ρ ζ x₀ B₀ k * ‖bfgsIterDir g h ρ ζ x₀ B₀ k‖ ^ 2) := by
      ring
    linarith
  linarith [mul_le_mul_of_nonneg_left hsum_le hρ.1.le]

private lemma summable_neg_mul_stepSize_mul_val
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hg_diff : ∀ i : Fin m, Differentiable ℝ (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB₀ : ∀ i : Fin m, (B₀ i).PosDef) (hcond : SatisfiesCondition41 g h ρ ζ x₀ B₀)
    (hbdd : ∀ i : Fin m, BddBelow (Set.range fun k ↦ cmopComp g h i (bfgsIterX g h ρ ζ x₀ B₀ k))) :
    Summable (fun k ↦ -ρ * bfgsIterStepSize g h ρ ζ x₀ B₀ k * bfgsIterVal g h ρ ζ x₀ B₀ k) := by
  obtain ⟨σ, hcurv⟩ := satisfiesCondition41_iff.mp hcond
  have hPD : ∀ (k : ℕ) (j : Fin m), (bfgsIterB g h ρ ζ x₀ B₀ k j).PosDef :=
    fun k j ↦ (hasPosDefModuli_bfgsIterB_of_curv hB₀ hcurv k).posDef j
  refine summable_of_sum_range_le
    (c := cmopComp g h 0 x₀ - sInf (Set.range fun k ↦ cmopComp g h 0 (bfgsIterX g h ρ ζ x₀ B₀ k)))
    (fun k ↦ ?_) (fun N ↦ ?_)
  · have hlam_pos := bfgsIterStepSize_pos g h ρ x₀ B₀ hζ.1 k
    have hval_le : bfgsIterVal g h ρ ζ x₀ B₀ k ≤ 0 := by
      rw [bfgsIterVal_def, iterQuasiNewtonVal_def]
      exact quasiNewtonVal_nonpos hh (isUniformlyPosDefApprox_iff_forall_posDef.mpr (hPD k))
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hρ.1 hlam_pos).le hval_le]
  · have htele := cmopComp_bfgsIterX_le_add_sum hρ hζ hg_diff hh hB₀ ⟨σ, hcurv⟩ 0 N
    have hinf_le := csInf_le (hbdd 0) ⟨N, rfl⟩
    have hsum_eq : ∑ k ∈ Finset.range N,
        (-ρ * bfgsIterStepSize g h ρ ζ x₀ B₀ k * bfgsIterVal g h ρ ζ x₀ B₀ k) =
        -(ρ * ∑ k ∈ Finset.range N,
          bfgsIterStepSize g h ρ ζ x₀ B₀ k * bfgsIterVal g h ρ ζ x₀ B₀ k) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

/-- Summability of `λ_k * ‖d^k‖ ^ 2` along the multiobjective BFGS trajectory under
`SatisfiesCondition41` and componentwise lower boundedness of the objective sequence. -/
theorem summable_stepSize_mul_norm_dir_sq (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hg_diff : ∀ i : Fin m, Differentiable ℝ (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB₀ : ∀ i : Fin m, (B₀ i).PosDef) (hcond : SatisfiesCondition41 g h ρ ζ x₀ B₀)
    (hbdd : ∀ i : Fin m, BddBelow (Set.range fun k ↦ cmopComp g h i (bfgsIterX g h ρ ζ x₀ B₀ k))) :
    Summable (fun k ↦ bfgsIterStepSize g h ρ ζ x₀ B₀ k * ‖bfgsIterDir g h ρ ζ x₀ B₀ k‖ ^ 2) := by
  have hsum_val := summable_neg_mul_stepSize_mul_val hρ hζ hg_diff hh hB₀ hcond hbdd
  obtain ⟨σ, hcurv⟩ := satisfiesCondition41_iff.mp hcond
  have hσ_pos := (hasUniformIterCurvature_iff.mp hcurv).1
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (bfgsIterStepSize_pos g h ρ x₀ B₀ hζ.1 k).le (sq_nonneg _))
    (fun k ↦ ?_) (hsum_val.mul_left (2 / (ρ * σ)))
  have hlam_pos := bfgsIterStepSize_pos g h ρ x₀ B₀ hζ.1 k
  have hmul := mul_le_mul_of_nonneg_left
    (bfgsIterVal_le_neg_half_mul_norm_sq hh hB₀ hcurv k) (mul_pos hρ.1 hlam_pos).le
  have hpos : 0 < 2 / (ρ * σ) := div_pos zero_lt_two (mul_pos hρ.1 hσ_pos)
  have hmul2 := mul_le_mul_of_nonneg_left hmul hpos.le
  have hρ_ne : ρ ≠ 0 := hρ.1.ne'
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have hid1 : (2 / (ρ * σ)) *
      (ρ * bfgsIterStepSize g h ρ ζ x₀ B₀ k * (-(σ / 2) * ‖bfgsIterDir g h ρ ζ x₀ B₀ k‖ ^ 2)) =
      -(bfgsIterStepSize g h ρ ζ x₀ B₀ k * ‖bfgsIterDir g h ρ ζ x₀ B₀ k‖ ^ 2) := by
    field_simp [hρ_ne, hσ_ne]
  have hid2 : (2 / (ρ * σ)) *
      (-ρ * bfgsIterStepSize g h ρ ζ x₀ B₀ k * bfgsIterVal g h ρ ζ x₀ B₀ k) =
      -((2 / (ρ * σ)) *
        (ρ * bfgsIterStepSize g h ρ ζ x₀ B₀ k * bfgsIterVal g h ρ ζ x₀ B₀ k)) := by ring
  linarith

/-- Under `SatisfiesCondition41` and componentwise lower boundedness of `cmopComp g h i (x^k)`,
`lim_{k → ∞} λ_k * ‖d^k‖ ^ 2 = 0`. -/
theorem tendsto_stepSize_mul_norm_dir_sq_zero
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hg_diff : ∀ i : Fin m, Differentiable ℝ (g i)) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB₀ : ∀ i : Fin m, (B₀ i).PosDef) (hcond : SatisfiesCondition41 g h ρ ζ x₀ B₀)
    (hbdd : ∀ i : Fin m, BddBelow (Set.range fun k ↦ cmopComp g h i (bfgsIterX g h ρ ζ x₀ B₀ k))) :
    Tendsto (fun k ↦ bfgsIterStepSize g h ρ ζ x₀ B₀ k * ‖bfgsIterDir g h ρ ζ x₀ B₀ k‖ ^ 2)
      atTop (𝓝 0) :=
  (summable_stepSize_mul_norm_dir_sq hρ hζ hg_diff hh hB₀ hcond hbdd).tendsto_atTop_zero

end CurvatureLemmas

/-! #### Single-Iterate Analytical Helpers for Cluster-Point Convergence -/

private lemma euclidean_dot_self_eq_norm_sq {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 := by
  have h1 := real_inner_self_eq_norm_sq z
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1

private lemma dotProduct_mulVec_le_trace_mul_dotProduct
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (v : Fin n → ℝ) :
    v ⬝ᵥ (B *ᵥ v) ≤ B.trace * (v ⬝ᵥ v) := by
  have htr_nn : 0 ≤ B.trace := Finset.sum_nonneg fun r _ ↦ by
    simpa [single_dotProduct, mulVec_single_one] using
      hB.posSemidef.dotProduct_mulVec_nonneg (Pi.single r (1 : ℝ))
  have hBv_sq : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ B.trace * (v ⬝ᵥ (B *ᵥ v)) := by
    calc (B *ᵥ v) ⬝ᵥ (B *ᵥ v)
        = ∑ r : Fin n, ((B *ᵥ v) r) ^ 2 := by
          simp only [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
      _ ≤ ∑ r : Fin n, B r r * (v ⬝ᵥ (B *ᵥ v)) := Finset.sum_le_sum fun r _ ↦ by
          simpa [single_dotProduct, mulVec_single_one] using
            Optimization.sq_dotProduct_mulVec_le_of_posDef hB (Pi.single r (1 : ℝ)) v
      _ = B.trace * (v ⬝ᵥ (B *ᵥ v)) := by rw [← Finset.sum_mul]; rfl
  have hcs_euc : (v ⬝ᵥ (B *ᵥ v)) ^ 2 ≤ (v ⬝ᵥ v) * ((B *ᵥ v) ⬝ᵥ (B *ᵥ v)) := by
    simpa [one_mulVec] using Optimization.sq_dotProduct_mulVec_le_of_posDef
      (Matrix.PosDef.one (n := Fin n) (R := ℝ)) v (B *ᵥ v)
  have hqv_nn : 0 ≤ v ⬝ᵥ (B *ᵥ v) := by simpa using hB.posSemidef.dotProduct_mulVec_nonneg v
  rcases eq_or_lt_of_le hqv_nn with hzero | hpos
  · rw [← hzero]; exact mul_nonneg htr_nn (Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (v r))
  · refine le_of_mul_le_mul_right ?_ hpos
    calc (v ⬝ᵥ (B *ᵥ v)) * (v ⬝ᵥ (B *ᵥ v))
        = (v ⬝ᵥ (B *ᵥ v)) ^ 2 := (sq _).symm
      _ ≤ (v ⬝ᵥ v) * ((B *ᵥ v) ⬝ᵥ (B *ᵥ v)) := hcs_euc
      _ ≤ (v ⬝ᵥ v) * (B.trace * (v ⬝ᵥ (B *ᵥ v))) :=
        mul_le_mul_of_nonneg_left hBv_sq (Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (v r))
      _ = (B.trace * (v ⬝ᵥ v)) * (v ⬝ᵥ (B *ᵥ v)) := by ring

private lemma smooth_descent_le_of_gradient_lip
    {g₀ : EuclideanSpace ℝ (Fin n) → ℝ} {x u : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hg : Differentiable ℝ g₀) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient g₀ (x + t • u) - gradient g₀ x‖ ≤ L * ‖(x + t • u) - x‖) :
    g₀ (x + u) - g₀ x ≤ ⟪gradient g₀ x, u⟫_ℝ + L * ‖u‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ g₀ (x + t • u) - t * ⟪gradient g₀ x, u⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪gradient g₀ (x + t • u) - gradient g₀ x, u⟫_ℝ
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Set.Icc 0 1) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x
    have hg_t : HasDerivAt (fun s : ℝ ↦ g₀ (x + s • u)) ⟪gradient g₀ (x + t • u), u⟫_ℝ t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hg (x + t • u)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
    have hsub := hg_t.sub ((hasDerivAt_id t).mul_const ⟪gradient g₀ x, u⟫_ℝ |>.congr_deriv
      (one_mul _))
    rw [← inner_sub_left] at hsub; exact hsub.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ' t‖ ≤ L * ‖u‖ ^ 2 := fun t ht ↦ by
    calc ‖φ' t‖ = |⟪gradient g₀ (x + t • u) - gradient g₀ x, u⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ ‖gradient g₀ (x + t • u) - gradient g₀ x‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * ‖(x + t • u) - x‖) * ‖u‖ := mul_le_mul_of_nonneg_right (hlip t ht) (norm_nonneg u)
      _ = L * |t| * ‖u‖ ^ 2 := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; ring
      _ ≤ L * 1 * ‖u‖ ^ 2 := by
        rw [abs_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hL) (sq_nonneg ‖u‖)
      _ = L * ‖u‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hφ0 : φ 0 = g₀ x := by simp [φ]
  have hφ1 : φ 1 = g₀ (x + u) - ⟪gradient g₀ x, u⟫_ℝ := by simp [φ]
  rw [hφ1, hφ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  linarith [(abs_le.mp hmvt).2]

private lemma norm_iterQuasiNewtonDir_le_of_bounds
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {Bk : Fin m → Matrix (Fin n) (Fin n) ℝ} {xk ξ₀ : EuclideanSpace ℝ (Fin n)}
    {σ M_x M_grad M_h : ℝ}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hBk : ∀ i : Fin m, (Bk i).PosDef)
    (hσ_pos : 0 < σ)
    (hσ0 : ∀ z : EuclideanSpace ℝ (Fin n), σ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (Bk 0 *ᵥ z.ofLp))
    (hξ₀ : ξ₀ ∈ convexSubdiff (h 0) 0)
    (hxk : ‖xk‖ ≤ M_x) (hgk : ‖gradient (g 0) xk‖ ≤ M_grad) (hhk : h 0 xk ≤ M_h) :
    ‖iterQuasiNewtonDir g h Bk xk‖ ≤
      max 1 ((2 / σ) * (max 1 (M_grad + ‖ξ₀‖) + max 0 (M_h - h 0 0 + ‖ξ₀‖ * M_x))) := by
  set dk := iterQuasiNewtonDir g h Bk xk
  let A_b : ℝ := max 1 (M_grad + ‖ξ₀‖)
  let C_b : ℝ := max 0 (M_h - h 0 0 + ‖ξ₀‖ * M_x)
  have hcomp_le : subproblemComp g h (fun i _ ↦ Bk i) 0 xk dk ≤ 0 :=
    (subproblemComp_quasiNewtonDir_le g h (fun i _ ↦ Bk i) 0 xk).trans
      (quasiNewtonVal_nonpos hh (isUniformlyPosDefApprox_iff_forall_posDef.mpr hBk))
  rw [subproblemComp_apply] at hcomp_le
  have hlin_low : -M_grad * ‖dk‖ ≤ ⟪gradient (g 0) xk, dk⟫_ℝ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm (gradient (g 0) xk) dk)).1,
      mul_le_mul_of_nonneg_right hgk (norm_nonneg dk)]
  have hsub0 : h 0 0 - ‖ξ₀‖ * M_x - ‖ξ₀‖ * ‖dk‖ ≤ h 0 (xk + dk) := by
    have h1 := mem_convexSubdiff_iff.mp hξ₀ (xk + dk); rw [sub_zero] at h1
    have htri : ‖xk + dk‖ ≤ M_x + ‖dk‖ := (norm_add_le xk dk).trans (add_le_add_left hxk ‖dk‖)
    linarith [(abs_le.mp (abs_real_inner_le_norm ξ₀ (xk + dk))).1,
      mul_le_mul_of_nonneg_left htri (norm_nonneg ξ₀)]
  have hquad_ineq : (σ / 2) * ‖dk‖ ^ 2 ≤ A_b * ‖dk‖ + C_b := by
    have hAd := mul_le_mul_of_nonneg_right (le_max_right 1 (M_grad + ‖ξ₀‖)) (norm_nonneg dk)
    have hC_ge : M_h - h 0 0 + ‖ξ₀‖ * M_x ≤ C_b := le_max_right _ _
    linarith [hσ0 dk]
  by_contra hgt; push Not at hgt
  have hdk1 : 1 < ‖dk‖ := (le_max_left _ _).trans_lt hgt
  have hdkR : (2 / σ) * (A_b + C_b) < ‖dk‖ := (le_max_right _ _).trans_lt hgt
  have hmul1 : A_b + C_b < (σ / 2) * ‖dk‖ := by
    have h := mul_lt_mul_of_pos_left hdkR (half_pos hσ_pos)
    have hcancel : (σ / 2) * ((2 / σ) * (A_b + C_b)) = A_b + C_b := by field_simp [hσ_pos.ne']
    rwa [hcancel] at h
  have hmul2 : (A_b + C_b) * ‖dk‖ < (σ / 2) * ‖dk‖ ^ 2 := by
    have h := mul_lt_mul_of_pos_right hmul1 (zero_lt_one.trans hdk1)
    rwa [mul_assoc, ← sq] at h
  linarith [le_mul_of_one_le_right (le_max_left 0 (M_h - h 0 0 + ‖ξ₀‖ * M_x)) hdk1.le]

private lemma satisfiesArmijo_of_le_min
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {Bk : Fin m → Matrix (Fin n) (Fin n) ℝ} {xk : EuclideanSpace ℝ (Fin n)} {ρ σ L lam : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hg_diff : ∀ i : Fin m, Differentiable ℝ (g i))
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hBk : ∀ i : Fin m, (Bk i).PosDef)
    (hσ : ∀ (i : Fin m) (z : EuclideanSpace ℝ (Fin n)), σ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (Bk i *ᵥ z.ofLp))
    (hL_pos : 0 < L)
    (hlip : ∀ (i : Fin m), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient (g i) (xk + s • iterQuasiNewtonDir g h Bk xk) - gradient (g i) xk‖ ≤
        L * ‖(xk + s • iterQuasiNewtonDir g h Bk xk) - xk‖)
    (hlam : lam ∈ Set.Ioc 0 (min 1 (σ / (2 * L)))) :
    SatisfiesArmijo g h ρ Bk xk lam := by
  obtain ⟨hlam_pos, hlam_le⟩ := hlam
  have hlam_le_1 : lam ≤ 1 := hlam_le.trans (min_le_left _ _)
  have hlam_le_σL : lam ≤ σ / (2 * L) := hlam_le.trans (min_le_right _ _)
  rw [satisfiesArmijo_iff]; intro i
  set dk := iterQuasiNewtonDir g h Bk xk
  set αk := iterQuasiNewtonVal g h Bk xk
  have hg_desc : g i (xk + lam • dk) - g i xk ≤
      lam * ⟪gradient (g i) xk, dk⟫_ℝ + L * lam ^ 2 * ‖dk‖ ^ 2 := by
    have hmvt := smooth_descent_le_of_gradient_lip (hg_diff i) hL_pos.le (x := xk) (u := lam • dk)
      fun t ht ↦ by
        rw [smul_smul]
        exact hlip i (t * lam) ⟨mul_nonneg ht.1 hlam_pos.le,
          (mul_le_of_le_one_right ht.1 hlam_le_1).trans ht.2⟩
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hlam_pos.le, mul_pow] at hmvt
    linarith
  have hh_desc : h i (xk + lam • dk) - h i xk ≤ lam * (h i (xk + dk) - h i xk) := by
    linarith [(div_le_iff₀ hlam_pos).mp (div_le_sub_of_convexOn (hh i) xk dk ⟨hlam_pos, hlam_le_1⟩)]
  have hsub_le : ⟪gradient (g i) xk, dk⟫_ℝ + h i (xk + dk) - h i xk ≤ αk - (σ / 2) * ‖dk‖ ^ 2 := by
    have hc := subproblemComp_quasiNewtonDir_le g h (fun j _ ↦ Bk j) i xk
    rw [← iterQuasiNewtonDir_def, ← iterQuasiNewtonVal_def, subproblemComp_apply] at hc
    linarith [hσ i dk]
  have hL_lam : L * lam ≤ σ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlam_le_σL hL_pos.le
    have hcancel : L * (σ / (2 * L)) = σ / 2 := by field_simp [hL_pos.ne']
    rwa [hcancel] at h1
  have hquad_cancel : L * lam ^ 2 * ‖dk‖ ^ 2 ≤ lam * ((σ / 2) * ‖dk‖ ^ 2) := by
    rw [show L * lam ^ 2 = lam * (L * lam) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hL_lam (sq_nonneg ‖dk‖)) hlam_pos.le
  have hα_nonpos : αk ≤ 0 := by
    dsimp only [αk]; rw [iterQuasiNewtonVal_def]
    exact quasiNewtonVal_nonpos hh (isUniformlyPosDefApprox_iff_forall_posDef.mpr hBk)
  have hρ_term : lam * αk ≤ lam * ρ * αk := by
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hlam_pos.le (sub_pos.mpr hρ.2).le) hα_nonpos]
  rw [cmopComp_apply, cmopComp_apply]
  linarith [mul_le_mul_of_nonneg_left hsub_le hlam_pos.le]

private lemma iterQuasiNewtonVal_le_neg_mul_min
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {Bk : Fin m → Matrix (Fin n) (Fin n) ℝ} {xk z : EuclideanSpace ℝ (Fin n)} {ε M_tr D : ℝ}
    (hg_diff : ∀ i : Fin m, Differentiable ℝ (g i))
    (hg_conv : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hBk : ∀ i : Fin m, (Bk i).PosDef)
    (hε_pos : 0 < ε) (hM_tr_pos : 0 < M_tr) (hD_pos : 0 < D)
    (hgap : ∀ i : Fin m, cmopComp g h i z - cmopComp g h i xk ≤ -ε)
    (htr : ∀ i : Fin m, (Bk i).trace ≤ M_tr) (hzxk : ‖z - xk‖ ^ 2 ≤ D ^ 2) :
    iterQuasiNewtonVal g h Bk xk ≤ -(ε / 2) * min 1 (ε / (M_tr * D ^ 2)) := by
  let tk : ℝ := min 1 (ε / (M_tr * D ^ 2))
  have hden_pos : 0 < M_tr * D ^ 2 := by positivity
  have htk_pos : 0 < tk := lt_min zero_lt_one (div_pos hε_pos hden_pos)
  have htk_den : tk * (M_tr * D ^ 2) ≤ ε := (le_div_iff₀ hden_pos).mp (min_le_right _ _)
  rw [iterQuasiNewtonVal_def]
  refine (quasiNewtonVal_le_subproblemObj hh
    (isUniformlyPosDefApprox_iff_forall_posDef.mpr hBk) (tk • (z - xk))).trans ?_
  rw [subproblemObj_le_iff]; intro i
  have hq_smul : (tk • (z - xk)).ofLp ⬝ᵥ (Bk i *ᵥ (tk • (z - xk)).ofLp) =
      tk ^ 2 * ((z - xk).ofLp ⬝ᵥ (Bk i *ᵥ (z - xk).ofLp)) := by
    change (tk • (z - xk).ofLp) ⬝ᵥ (Bk i *ᵥ (tk • (z - xk).ofLp)) = _
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [subproblemComp_apply, real_inner_smul_right, hq_smul]
  have hg_grad_mem : gradient (g i) xk ∈ convexSubdiff (g i) xk := by
    rw [convexSubdiff_eq_singleton_gradient_of_convexOn (hg_conv i) (hg_diff i).differentiableAt]
    exact Set.mem_singleton _
  have hg_sec := mem_convexSubdiff_iff.mp hg_grad_mem z
  have hh_sec : h i (xk + tk • (z - xk)) - h i xk ≤ tk * (h i z - h i xk) := by
    have hq := div_le_sub_of_convexOn (hh i) xk (z - xk) ⟨htk_pos, min_le_left _ _⟩
    rw [add_sub_cancel] at hq; linarith [(div_le_iff₀ htk_pos).mp hq]
  have hlin_h : ⟪gradient (g i) xk, z - xk⟫_ℝ + (h i z - h i xk) ≤ -ε := by
    have hgi := hgap i; rw [cmopComp_apply, cmopComp_apply] at hgi; linarith
  have hquad_le : (z - xk).ofLp ⬝ᵥ (Bk i *ᵥ (z - xk).ofLp) ≤ M_tr * D ^ 2 := by
    calc (z - xk).ofLp ⬝ᵥ (Bk i *ᵥ (z - xk).ofLp)
        ≤ (Bk i).trace * ((z - xk).ofLp ⬝ᵥ (z - xk).ofLp) :=
          dotProduct_mulVec_le_trace_mul_dotProduct (hBk i) (z - xk).ofLp
      _ = (Bk i).trace * ‖z - xk‖ ^ 2 := by rw [euclidean_dot_self_eq_norm_sq]
      _ ≤ M_tr * ‖z - xk‖ ^ 2 := mul_le_mul_of_nonneg_right (htr i) (sq_nonneg _)
      _ ≤ M_tr * D ^ 2 := mul_le_mul_of_nonneg_left hzxk hM_tr_pos.le
  have hhalf_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hquad_term : (1 / 2 : ℝ) * (tk ^ 2 * ((z - xk).ofLp ⬝ᵥ (Bk i *ᵥ (z - xk).ofLp))) ≤
      (1 / 2 : ℝ) * tk * ε := by
    have h1 := mul_le_mul_of_nonneg_left hquad_le (mul_nonneg hhalf_nn (sq_nonneg tk))
    have h2 : (1 / 2 : ℝ) * (tk ^ 2 * (M_tr * D ^ 2)) =
        ((1 / 2 : ℝ) * tk) * (tk * (M_tr * D ^ 2)) := by ring
    linarith [mul_le_mul_of_nonneg_left htk_den (mul_nonneg hhalf_nn htk_pos.le)]
  linarith [mul_le_mul_of_nonneg_left hlin_h htk_pos.le]

omit [NeZero m] in
private lemma isClosed_cmop_sublevel {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_sc : ∀ i : Fin m, ∃ η > 0, StrongConvexOn Set.univ η (g i))
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsClosed
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, cmopComp g h i x ≤ cmopComp g h i x₀} := by
  rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, cmopComp g h i x ≤ cmopComp g h i x₀} =
    ⋂ i : Fin m, {x | cmopComp g h i x ≤ cmopComp g h i x₀} by ext x; simp]
  refine isClosed_iInter fun i ↦ ?_
  obtain ⟨_, _, hsc_i⟩ := hg_sc i
  exact isClosed_le (continuous_cmopComp hsc_i (hh i)) continuous_const

/-- Initial multiobjective sublevel set `{x | ∀ i, f_i(x) ≤ f_i(x₀)}` is automatically bounded
whenever each smooth component `g i` is strongly convex with positive modulus and each `h i` is
convex on `ℝⁿ`. -/
theorem isBounded_cmop_sublevel {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_sc : ∀ i : Fin m, ∃ η > 0, StrongConvexOn Set.univ η (g i))
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Bornology.IsBounded
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, cmopComp g h i x ≤ cmopComp g h i x₀} := by
  obtain ⟨η₀, hη₀_pos, hg0_sc⟩ := hg_sc 0
  exact (PaperLib.Optimization.FirstOrder.isCompact_sublevel_of_strongConvexOn hη₀_pos
    (strongConvexOn_cmopComp hg0_sc (hh 0)) (cmopComp g h 0 x₀)).isBounded.subset fun x hx ↦ hx 0

/-- Every accumulation point `xBar` of the multiobjective BFGS iterate sequence `bfgsIterX` under
`SatisfiesCondition41` and componentwise lower boundedness is both Pareto stationary and a Pareto
optimum of `cmopObj g h`. -/
theorem isParetoStationary_and_isParetoOptimum_of_mapClusterPt
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {x₀ xBar : EuclideanSpace ℝ (Fin n)} {B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hg_c2 : ∀ i : Fin m, ContDiff ℝ 2 (g i))
    (hg_sc : ∀ i : Fin m, ∃ η > 0, StrongConvexOn Set.univ η (g i))
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hB₀ : ∀ i : Fin m, (B₀ i).PosDef) (hcond : SatisfiesCondition41 g h ρ ζ x₀ B₀)
    (hbdd : ∀ i : Fin m, BddBelow (Set.range fun k ↦ cmopComp g h i (bfgsIterX g h ρ ζ x₀ B₀ k)))
    (hcl : MapClusterPt xBar atTop (bfgsIterX g h ρ ζ x₀ B₀)) :
    IsParetoStationary (cmopObj g h) xBar ∧ IsParetoOptimum (cmopObj g h) xBar := by
  have hg_diff : ∀ i : Fin m, Differentiable ℝ (g i) :=
    fun i ↦ (hg_c2 i).differentiable (by norm_num)
  have hsconv : ∀ i : Fin m, StrictConvexOn ℝ Set.univ (fun y ↦ cmopObj g h y i) := fun i ↦ by
    obtain ⟨η, hη_pos, hsc_i⟩ := hg_sc i; exact strictConvexOn_cmopComp hη_pos hsc_i (hh i)
  have hsum_val := summable_neg_mul_stepSize_mul_val hρ hζ hg_diff hh hB₀ hcond hbdd
  obtain ⟨σ, hcurv⟩ := satisfiesCondition41_iff.mp hcond
  obtain ⟨hσ_pos, hσ_le⟩ := hasUniformIterCurvature_iff.mp hcurv
  have hPD := posDef_bfgsIterB (h := h) (ρ := ρ) (x₀ := x₀) hζ.1 hg_diff hg_sc hB₀
  suffices hstat : IsParetoStationary (cmopObj g h) xBar from
    ⟨hstat, hstat.isParetoOptimum_of_strictConvex hsconv⟩
  by_cases hex_stop : ∃ k₀ : ℕ, bfgsIterDir g h ρ ζ x₀ B₀ k₀ = 0
  · obtain ⟨k₀, hk₀⟩ := hex_stop
    have hev_const : ∀ᶠ k in atTop, bfgsIterX g h ρ ζ x₀ B₀ k = bfgsIterX g h ρ ζ x₀ B₀ k₀ :=
      Filter.eventually_atTop.mpr
        ⟨k₀, fun _ hk ↦ congrArg BFGSState.x (bfgsTrajectory_eq_of_dir_eq_zero hk₀ hk)⟩
    have htend : Tendsto (bfgsIterX g h ρ ζ x₀ B₀) atTop (𝓝 (bfgsIterX g h ρ ζ x₀ B₀ k₀)) :=
      tendsto_const_nhds.congr' (hev_const.mono fun _ hk ↦ hk.symm)
    rw [eq_of_nhds_neBot (NeBot.mono hcl.clusterPt (inf_le_inf_left _ htend))]
    rw [isParetoStationary_iff_quasiNewtonDir_eq_zero (fun i ↦ (hg_diff i).differentiableAt) hh
      ((isUniformlyPosDefApprox_iff_forall_posDef
        (B := fun i _ ↦ bfgsIterB g h ρ ζ x₀ B₀ k₀ i)).mpr (hPD k₀))]
    simpa [bfgsIterDir_def, iterQuasiNewtonDir_def] using hk₀
  · push Not at hex_stop
    let K : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | ∀ i : Fin m, cmopComp g h i x ≤ cmopComp g h i x₀}
    have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded
      (isClosed_cmop_sublevel hg_sc hh x₀) (isBounded_cmop_sublevel hg_sc hh x₀)
    have hx₀_K : x₀ ∈ K := fun _ ↦ le_rfl
    have hx_add_anti := antitone_cmopComp_bfgsIterX (x₀ := x₀) hρ hζ hg_diff hg_sc hh hB₀
    have hx_mem_K : ∀ k : ℕ, bfgsIterX g h ρ ζ x₀ B₀ k ∈ K := fun k i ↦
      hx_add_anti i (Nat.zero_le k)
    obtain ⟨xMax, _, hxMax⟩ := hK_cpt.exists_isMaxOn ⟨x₀, hx₀_K⟩ continuous_norm.continuousOn
    let M_x : ℝ := ‖xMax‖
    have hMx_nn : 0 ≤ M_x := norm_nonneg xMax
    have hnorm_xk : ∀ k : ℕ, ‖bfgsIterX g h ρ ζ x₀ B₀ k‖ ≤ M_x := fun k ↦ hxMax (hx_mem_K k)
    obtain ⟨xG, _, hxG⟩ := hK_cpt.exists_isMaxOn ⟨x₀, hx₀_K⟩
      (continuous_norm.comp (((hg_c2 0).gradient_right (m := 1) le_rfl).continuous)).continuousOn
    obtain ⟨xH, _, hxH⟩ := hK_cpt.exists_isMaxOn ⟨x₀, hx₀_K⟩
      (((hh 0).continuousOn isOpen_univ).mono (subset_univ K))
    obtain ⟨ξ₀, hξ₀⟩ := nonempty_convexSubdiff_of_convexOn (hh 0) (x := 0)
    let R_d : ℝ := max 1
      ((2 / σ) * (max 1 (‖gradient (g 0) xG‖ + ‖ξ₀‖) + max 0 (h 0 xH - h 0 0 + ‖ξ₀‖ * M_x)))
    have hRd_ge_one : 1 ≤ R_d := le_max_left _ _
    have hdir_le : ∀ k : ℕ, ‖bfgsIterDir g h ρ ζ x₀ B₀ k‖ ≤ R_d := fun k ↦
      norm_iterQuasiNewtonDir_le_of_bounds hh (hPD k) hσ_pos (hσ_le k 0) hξ₀
        (hnorm_xk k) (hxG (hx_mem_K k)) (hxH (hx_mem_K k))
    let R_ball : ℝ := M_x + R_d
    have hRball_pos : 0 < R_ball := by linarith
    let B_ball : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R_ball
    have hseg_mem : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        bfgsIterX g h ρ ζ x₀ B₀ k + t • bfgsIterDir g h ρ ζ x₀ B₀ k ∈ B_ball := fun k {t} ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖bfgsIterX g h ρ ζ x₀ B₀ k + t • bfgsIterDir g h ρ ζ x₀ B₀ k‖
          ≤ ‖bfgsIterX g h ρ ζ x₀ B₀ k‖ + ‖t • bfgsIterDir g h ρ ζ x₀ B₀ k‖ := norm_add_le _ _
        _ = ‖bfgsIterX g h ρ ζ x₀ B₀ k‖ + |t| * ‖bfgsIterDir g h ρ ζ x₀ B₀ k‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M_x + 1 * R_d := by
          rw [abs_of_nonneg ht.1]
          exact add_le_add (hnorm_xk k) (mul_le_mul ht.2 (hdir_le k) (norm_nonneg _) zero_le_one)
        _ = R_ball := by ring
    have hex_lip : ∀ i : Fin m, ∃ L_i : ℝ,
        ∀ x ∈ B_ball, ∀ y ∈ B_ball, ‖gradient (g i) y - gradient (g i) x‖ ≤ L_i * ‖y - x‖ := by
      intro i
      have hgrad_c1 : ContDiff ℝ 1 (gradient (g i)) := (hg_c2 i).gradient_right (m := 1) le_rfl
      obtain ⟨yM, _, hyM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_ball)
        |>.exists_isMaxOn ⟨0, by simp [hRball_pos.le]⟩
          (continuous_norm.comp (hgrad_c1.continuous_fderiv one_ne_zero)).continuousOn
      exact ⟨‖fderiv ℝ (gradient (g i)) yM‖, fun x hx y hy ↦
        Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun _ _ ↦ (hgrad_c1.differentiable one_ne_zero).differentiableAt)
          (fun _ hz ↦ hyM hz) (convex_closedBall 0 R_ball) hx hy⟩
    choose L_vec hL_vec using hex_lip
    let L : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty L_vec)
    have hL_pos : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
    have hgrad_lip : ∀ (i : Fin m), ∀ x ∈ B_ball, ∀ y ∈ B_ball,
        ‖gradient (g i) y - gradient (g i) x‖ ≤ L * ‖y - x‖ := fun i x hx y hy ↦
      (hL_vec i x hx y hy).trans <| mul_le_mul_of_nonneg_right
        ((Finset.le_sup' L_vec (Finset.mem_univ i)).trans (le_max_right _ _)) (norm_nonneg _)
    have hlam_thr_pos : 0 < min 1 (σ / (2 * L)) := lt_min zero_lt_one (by positivity)
    obtain ⟨j₀, hj₀_lt⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hζ.1.le hζ.2).eventually
      (Iio_mem_nhds hlam_thr_pos)).exists
    let lam_min : ℝ := ζ ^ j₀
    have hlam_min_pos : 0 < lam_min := pow_pos hζ.1 j₀
    have hstep_ge : ∀ k : ℕ, lam_min ≤ bfgsIterStepSize g h ρ ζ x₀ B₀ k := fun k ↦
      armijoStepSize_ge_of_satisfiesArmijo hζ.1.le hζ.2.le <|
        satisfiesArmijo_of_le_min hρ hg_diff hh (hPD k) (hσ_le k) hL_pos
          (fun i s hs ↦ hgrad_lip i _ (by simpa using hseg_mem k ⟨le_rfl, zero_le_one⟩)
            _ (hseg_mem k hs)) ⟨hlam_min_pos, hj₀_lt.le⟩
    choose ηVec hη_pos hη_sc using hg_sc
    have hη_min_pos : 0 < minModulus ηVec := minModulus_pos hη_pos
    let C₀ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (B₀ i).trace)
    let C₁ : ℝ := L ^ 2 / minModulus ηVec
    have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le (le_max_left _ _)
    have hC₁_pos : 0 < C₁ := div_pos (sq_pos_of_pos hL_pos) hη_min_pos
    have htrace_le : ∀ (k : ℕ) (i : Fin m),
        (bfgsIterB g h ρ ζ x₀ B₀ k i).trace ≤ C₀ + C₁ * (k : ℝ) := by
      intro k; induction k with
      | zero =>
        intro i; rw [bfgsIterB_zero, Nat.cast_zero, mul_zero, add_zero]
        exact (Finset.le_sup' (fun j ↦ (B₀ j).trace) (Finset.mem_univ i)).trans (le_max_right _ _)
      | succ k ih =>
        intro i
        have hd_ne : bfgsIterDir g h ρ ζ x₀ B₀ k ≠ 0 := hex_stop k
        have hd_st : iterQuasiNewtonDir g h (bfgsTrajectory g h ρ ζ x₀ B₀ k).B
            (bfgsTrajectory g h ρ ζ x₀ B₀ k).x ≠ 0 := by
          rwa [← bfgsIterB_def, ← bfgsIterX_def, ← bfgsIterDir_def]
        rw [bfgsIterB_def, bfgsTrajectory_succ, bfgsNextState_of_dir_ne_zero hd_st]
        set xk := bfgsIterX g h ρ ζ x₀ B₀ k
        set dk := bfgsIterDir g h ρ ζ x₀ B₀ k
        set Bk := bfgsIterB g h ρ ζ x₀ B₀ k i
        set lam := bfgsIterStepSize g h ρ ζ x₀ B₀ k
        let xNext := xk + lam • dk
        let sk := xNext - xk
        let yk := gradient (g i) xNext - gradient (g i) xk
        change (Optimization.bfgsUpdate Bk sk.ofLp yk.ofLp).trace ≤ C₀ + C₁ * ((k + 1 : ℕ) : ℝ)
        rw [Optimization.trace_bfgsUpdate]
        have hlam_pos : 0 < lam := bfgsIterStepSize_pos g h ρ x₀ B₀ hζ.1 k
        have hlam_le_1 : lam ≤ 1 := bfgsIterStepSize_le_one g h ρ x₀ B₀ hζ.1.le hζ.2.le k
        have hsk_ne : sk ≠ 0 := by
          rw [show sk = lam • dk by simp [sk, xNext]]; exact smul_ne_zero hlam_pos.ne' hd_ne
        have hsk_sq_pos : 0 < ‖sk‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsk_ne)
        have hdrop_nn : 0 ≤ (Bk *ᵥ sk.ofLp) ⬝ᵥ (Bk *ᵥ sk.ofLp) / (sk.ofLp ⬝ᵥ (Bk *ᵥ sk.ofLp)) :=
          div_nonneg (Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _)
            (by simpa using (hPD k i).posSemidef.dotProduct_mulVec_nonneg sk.ofLp)
        have hyk_norm : ‖yk‖ ≤ L * ‖sk‖ :=
          hgrad_lip i xk (by simpa using hseg_mem k ⟨le_rfl, zero_le_one⟩)
            xNext (hseg_mem k ⟨hlam_pos.le, hlam_le_1⟩)
        have hyk_sq : yk.ofLp ⬝ᵥ yk.ofLp ≤ L ^ 2 * ‖sk‖ ^ 2 := by
          rw [euclidean_dot_self_eq_norm_sq]
          nlinarith [mul_self_le_mul_self (norm_nonneg yk) hyk_norm]
        have hcurv_low : ηVec i * ‖sk‖ ^ 2 ≤ yk.ofLp ⬝ᵥ sk.ofLp := by
          rw [show yk.ofLp ⬝ᵥ sk.ofLp = ⟪yk, sk⟫_ℝ by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
          exact inner_gradient_sub_ge_of_strongConvexOn (hη_sc i)
            ((hg_diff i).differentiableAt (x := xk)) ((hg_diff i).differentiableAt (x := xNext))
        have hcurv_min : minModulus ηVec * ‖sk‖ ^ 2 ≤ yk.ofLp ⬝ᵥ sk.ofLp :=
          (mul_le_mul_of_nonneg_right (minModulus_le ηVec i) (sq_nonneg ‖sk‖)).trans hcurv_low
        have hcurv_pos : 0 < minModulus ηVec * ‖sk‖ ^ 2 := mul_pos hη_min_pos hsk_sq_pos
        have hratio_le : (yk.ofLp ⬝ᵥ yk.ofLp) / (yk.ofLp ⬝ᵥ sk.ofLp) ≤ C₁ :=
          (div_le_div_of_nonneg_right hyk_sq (hcurv_pos.trans_le hcurv_min).le).trans <|
            (div_le_div_of_nonneg_left (by positivity) hcurv_pos hcurv_min).trans_eq
              (mul_div_mul_right (L ^ 2) (minModulus ηVec) hsk_sq_pos.ne')
        rw [Nat.cast_add, Nat.cast_one]; linarith [ih i]
    by_contra hnot_stat
    have hnot_weak : ¬ IsWeaklyParetoOptimum (cmopObj g h) xBar := fun hw ↦
      hnot_stat (hw.isParetoStationary_cmop (fun i ↦ (hg_diff i).differentiableAt) hh)
    rw [isWeaklyParetoOptimum_iff, not_not] at hnot_weak
    obtain ⟨z, hz_lt⟩ := hnot_weak
    have hxBar_le_xk : ∀ (i : Fin m) (k : ℕ),
        cmopComp g h i xBar ≤ cmopComp g h i (bfgsIterX g h ρ ζ x₀ B₀ k) := fun i k ↦
      (isClosed_le (continuous_cmopComp (hη_sc i) (hh i)) continuous_const).mem_of_mapClusterPt
        hcl (Filter.eventually_atTop.mpr ⟨k, fun _ hm' ↦ hx_add_anti i hm'⟩)
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ cmopComp g h i xBar - cmopComp g h i z)
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]; intro i _
      have hi := hz_lt i; rw [cmopObj_eq_cmopComp, cmopObj_eq_cmopComp] at hi; linarith
    let D : ℝ := ‖z‖ + M_x + 1
    have hD_pos : 0 < D := by positivity
    let tSeq : ℕ → ℝ := fun k ↦ min 1 (ε / ((C₀ + C₁ * (k : ℝ)) * D ^ 2))
    have hα_upper : ∀ k : ℕ, bfgsIterVal g h ρ ζ x₀ B₀ k ≤ -(ε / 2) * tSeq k := fun k ↦ by
      rw [bfgsIterVal_def]
      refine iterQuasiNewtonVal_le_neg_mul_min (z := z) hg_diff
        (fun i ↦ strongConvexOn_zero.mp ((hη_sc i).mono (hη_pos i).le)) hh (hPD k)
        hε_pos (add_pos_of_pos_of_nonneg hC₀_pos (mul_nonneg hC₁_pos.le (Nat.cast_nonneg k)))
        hD_pos (fun i ↦ ?_) (htrace_le k) ?_
      · linarith [Finset.inf'_le (fun j ↦ cmopComp g h j xBar - cmopComp g h j z)
          (Finset.mem_univ i), hxBar_le_xk i k]
      · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        linarith [norm_sub_le z (bfgsIterX g h ρ ζ x₀ B₀ k), hnorm_xk k]
    let M_den : ℝ := max (C₀ * D ^ 2) (C₁ * D ^ 2)
    have hM_den_pos : 0 < M_den := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let c₀ : ℝ := min 1 (ε / M_den)
    have hc₀_pos : 0 < c₀ := lt_min zero_lt_one (div_pos hε_pos hM_den_pos)
    have htSeq_ge : ∀ k : ℕ, c₀ / ((k : ℝ) + 1) ≤ tSeq k := fun k ↦ by
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk1_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      refine le_min ((div_le_div_of_nonneg_left hc₀_pos.le zero_lt_one hk1_ge).trans
        ((div_one c₀).trans_le (min_le_left _ _))) ?_
      have hden_le : (C₀ + C₁ * (k : ℝ)) * D ^ 2 ≤ M_den * ((k : ℝ) + 1) := by
        linarith [le_max_left (C₀ * D ^ 2) (C₁ * D ^ 2),
          mul_le_mul_of_nonneg_right (le_max_right (C₀ * D ^ 2) (C₁ * D ^ 2))
            (Nat.cast_nonneg (α := ℝ) k)]
      exact (div_le_div_of_nonneg_right (min_le_right _ _) hk1_pos.le).trans <|
        (div_div ε M_den ((k : ℝ) + 1)).trans_le <|
          div_le_div_of_nonneg_left hε_pos.le (by positivity) hden_le
    let c : ℝ := ρ * lam_min * (ε / 2) * c₀
    have hc_pos : 0 < c := mul_pos (mul_pos (mul_pos hρ.1 hlam_min_pos) (half_pos hε_pos)) hc₀_pos
    have hharm_le : ∀ k : ℕ, c * (1 / ((k : ℝ) + 1)) ≤
        -ρ * bfgsIterStepSize g h ρ ζ x₀ B₀ k * bfgsIterVal g h ρ ζ x₀ B₀ k := fun k ↦ by
      have hneg_α : (ε / 2) * (c₀ / ((k : ℝ) + 1)) ≤ -bfgsIterVal g h ρ ζ x₀ B₀ k := by
        linarith [mul_le_mul_of_nonneg_left (htSeq_ge k) (half_pos hε_pos).le, hα_upper k]
      have hlam_ge := hstep_ge k
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul hlam_ge hneg_α (by positivity) (hlam_min_pos.trans_le hlam_ge).le) hρ.1.le
      have hid1 : ρ * (lam_min * ((ε / 2) * (c₀ / ((k : ℝ) + 1)))) = c * (1 / ((k : ℝ) + 1)) := by
        dsimp [c]; ring
      have hid2 : ρ * (bfgsIterStepSize g h ρ ζ x₀ B₀ k * (-bfgsIterVal g h ρ ζ x₀ B₀ k)) =
          -ρ * bfgsIterStepSize g h ρ ζ x₀ B₀ k * bfgsIterVal g h ρ ζ x₀ B₀ k := by ring
      linarith
    have hsum_succ : Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + 1) : ℝ)) :=
      ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hharm_le hsum_val).mul_left c⁻¹).congr
        fun _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    exact Real.not_summable_one_div_natCast
      ((_root_.summable_nat_add_iff 1).mp (hsum_succ.congr fun _ ↦ by push_cast; rfl))

/-- Existence and Pareto optimality of accumulation points under boundedness of the initial
sublevel set `{x | ∀ i, f_i(x) ≤ f_i(x₀)}`: the multiobjective BFGS sequence `bfgsIterX` admits at
least one accumulation point, and every accumulation point is both Pareto stationary and a Pareto
optimum of `cmopObj g h`. -/
theorem exists_mapClusterPt_and_all_paretoOptimum_of_bounded_sublevel
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ ζ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hg_c2 : ∀ i : Fin m, ContDiff ℝ 2 (g i))
    (hg_sc : ∀ i : Fin m, ∃ η > 0, StrongConvexOn Set.univ η (g i))
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hB₀ : ∀ i : Fin m, (B₀ i).PosDef) (hcond : SatisfiesCondition41 g h ρ ζ x₀ B₀)
    (hsub_bdd : Bornology.IsBounded
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, cmopComp g h i x ≤ cmopComp g h i x₀}) :
    (∃ xBar : EuclideanSpace ℝ (Fin n), MapClusterPt xBar atTop (bfgsIterX g h ρ ζ x₀ B₀)) ∧
      ∀ xBar : EuclideanSpace ℝ (Fin n),
        MapClusterPt xBar atTop (bfgsIterX g h ρ ζ x₀ B₀) →
          IsParetoStationary (cmopObj g h) xBar ∧ IsParetoOptimum (cmopObj g h) xBar := by
  have hg_diff : ∀ i : Fin m, Differentiable ℝ (g i) :=
    fun i ↦ (hg_c2 i).differentiable (by norm_num)
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∀ i : Fin m, cmopComp g h i x ≤ cmopComp g h i x₀}
  have hK_cpt : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_cmop_sublevel hg_sc hh x₀) hsub_bdd
  have hmem_K : ∀ k : ℕ, bfgsIterX g h ρ ζ x₀ B₀ k ∈ K := fun k i ↦
    antitone_cmopComp_bfgsIterX hρ hζ hg_diff hg_sc hh hB₀ i (Nat.zero_le k)
  have hbdd : ∀ i : Fin m,
      BddBelow (Set.range fun k ↦ cmopComp g h i (bfgsIterX g h ρ ζ x₀ B₀ k)) := fun i ↦ by
    obtain ⟨_, _, hsc_i⟩ := hg_sc i
    exact (hK_cpt.bddBelow_image (continuous_cmopComp hsc_i (hh i)).continuousOn).mono <| by
      rintro _ ⟨k, rfl⟩; exact ⟨bfgsIterX g h ρ ζ x₀ B₀ k, hmem_K k, rfl⟩
  refine ⟨?_, fun xBar hcl ↦
    isParetoStationary_and_isParetoOptimum_of_mapClusterPt hg_c2 hg_sc hh hρ hζ hB₀ hcond hbdd hcl⟩
  obtain ⟨xBar, _, hxBar_cl⟩ := hK_cpt (f := Filter.map (bfgsIterX g h ρ ζ x₀ B₀) atTop)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hmem_K)))
  exact ⟨xBar, hxBar_cl⟩

end GlobalConvergence

/-! ### Joint Intended-Domain Nonsmooth Composite Multiobjective BFGS Witness -/

section ConvergenceWitness

private lemma convexOn_l1_fin2 :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x.ofLp 0| + |x.ofLp 1|) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h0 : |a * u.ofLp 0 + b * v.ofLp 0| ≤ a * |u.ofLp 0| + b * |v.ofLp 0| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h1 : |a * u.ofLp 1 + b * v.ofLp 1| ≤ a * |u.ofLp 1| + b * |v.ofLp 1| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith

private lemma not_differentiableAt_l1_fin2_zero :
    ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x.ofLp 0| + |x.ofLp 1|) 0 := by
  intro hdiff
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x.ofLp 0| + |x.ofLp 1|
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hz0 : (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 := rfl
  have hz1 : (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := rfl
  have hpos : HasDirectionalDerivAt φ 1 0 e₀ :=
    hasDirectionalDerivAt_iff_tendsto.mpr <| tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have h0 : (0 + α • e₀).ofLp 0 = α := by simp [e₀]
      have h1 : (0 + α • e₀).ofLp 1 = 0 := by simp [e₀]
      dsimp only [φ]
      rw [h0, h1, hz0, hz1, abs_zero, add_zero, add_zero, sub_zero, abs_of_pos hα, div_self hα.ne']
  have hneg : HasDirectionalDerivAt φ 1 0 (-e₀) :=
    hasDirectionalDerivAt_iff_tendsto.mpr <| tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have h0 : (0 + α • -e₀).ofLp 0 = -α := by simp [e₀]
      have h1 : (0 + α • -e₀).ofLp 1 = 0 := by simp [e₀]
      dsimp only [φ]
      rw [h0, h1, hz0, hz1, abs_zero, add_zero, add_zero, sub_zero, abs_neg, abs_of_pos hα,
        div_self hα.ne']
  have eq1 := (hasDirectionalDerivAt_of_differentiableAt (d := e₀) hdiff).directionalDeriv_eq.symm
    |>.trans hpos.directionalDeriv_eq
  have eq2 := (hasDirectionalDerivAt_of_differentiableAt (d := -e₀) hdiff).directionalDeriv_eq.symm
    |>.trans hneg.directionalDeriv_eq
  rw [inner_neg_right] at eq2; linarith

/-- Joint intended-domain witness on `n = 2, m = 2` with distinct `C²` `1`-strongly convex shifted
quadratic smooth parts `g 0 ≠ g 1`, nonsmooth convex `ℓ₁` regularizers `h i`, identity initial
matrices `B₀ i = 1`, parameters `ρ = 1 / 2` and `ζ = 1 / 2`, and a nonstationary initial iterate
`x₀ = !₂[3, 3]` where `d^0 ≠ 0`, jointly satisfying all hypotheses of the multiobjective BFGS
convergence theorems and admitting a Pareto-stationary, Pareto-optimal cluster point. -/
theorem exists_intended_domain_bfgs_convergence_witness :
    ∃ (g h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (B₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      g 0 ≠ g 1 ∧
      (∀ i, ContDiff ℝ 2 (g i)) ∧
      (∀ i, StrongConvexOn Set.univ 1 (g i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (h i)) ∧
      ¬ DifferentiableAt ℝ (h 0) 0 ∧
      (∀ i, (B₀ i).PosDef) ∧
      HasUniformIterCurvature g h (1 / 2) (1 / 2) x₀ B₀ 1 ∧
      SatisfiesCondition41 g h (1 / 2) (1 / 2) x₀ B₀ ∧
      Bornology.IsBounded
        {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, cmopComp g h i x ≤ cmopComp g h i x₀} ∧
      ¬ IsParetoStationary (cmopObj g h) x₀ ∧
      bfgsIterDir g h (1 / 2) (1 / 2) x₀ B₀ 0 ≠ 0 ∧
      (∃ xBar : EuclideanSpace ℝ (Fin 2),
        MapClusterPt xBar atTop (bfgsIterX g h (1 / 2) (1 / 2) x₀ B₀) ∧
          IsParetoStationary (cmopObj g h) xBar ∧ IsParetoOptimum (cmopObj g h) xBar) := by
  let a₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  let a₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 2
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![a₀, a₁]
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ (1 / 2 : ℝ) * ‖x - a i‖ ^ 2
  let h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ |x.ofLp 0| + |x.ofLp 1|
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
  let B₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hg_ne : g 0 ≠ g 1 := fun heq ↦ by
    have hval := congrFun heq a₀
    have hg0 : g 0 a₀ = 0 := by simp [g, a]
    have ha_diff_sq : ‖a₀ - a₁‖ ^ 2 = 8 := by
      rw [← euclidean_dot_self_eq_norm_sq]; simp [a₀, a₁, dotProduct, Fin.sum_univ_two]; norm_num
    have hg1 : g 1 a₀ = 4 := by change (1 / 2 : ℝ) * ‖a₀ - a₁‖ ^ 2 = 4; rw [ha_diff_sq]; norm_num
    linarith
  have hg_c2 : ∀ i : Fin 2, ContDiff ℝ 2 (g i) := fun _ ↦
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hg_sc : ∀ i : Fin 2, StrongConvexOn Set.univ 1 (g i) := fun i ↦ by
    rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun u _ v _ t₁ t₂ _ _ ht ↦ ?_⟩
    dsimp only [g]
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [smul_eq_mul]
    linarith [show (1 : ℝ) * ‖a i‖ ^ 2 = (t₁ + t₂) * ‖a i‖ ^ 2 by rw [ht]]
  have hg_grad : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), gradient (g i) x = x - a i := by
    intro i x
    have hsmul : g i = (1 / 2 : ℝ) • fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - a i‖ ^ 2 := rfl
    rw [hsmul, TauCeti.gradient_const_smul, TauCeti.gradient_norm_sq_sub]; simp [smul_smul]
  have hh_cvx : ∀ i : Fin 2, ConvexOn ℝ Set.univ (h i) := fun _ ↦ convexOn_l1_fin2
  have hB₀_pd : ∀ i : Fin 2, (B₀ i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hB_eq_one : ∀ (k : ℕ) (i : Fin 2), bfgsIterB g h (1 / 2) (1 / 2) x₀ B₀ k i = 1 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro i; rw [bfgsIterB_def, bfgsTrajectory_succ, bfgsNextState_def]
      split_ifs
      · exact ih i
      · change Optimization.bfgsUpdate (bfgsIterB g h (1 / 2) (1 / 2) x₀ B₀ k i) _ _ = 1
        rw [ih i]
        let st := bfgsTrajectory g h (1 / 2) (1 / 2) x₀ B₀ k
        let xNext := st.x + armijoStepSize g h (1 / 2) (1 / 2) st.B st.x •
          iterQuasiNewtonDir g h st.B st.x
        have hy_eq : gradient (g i) xNext - gradient (g i) st.x = xNext - st.x := by
          rw [hg_grad, hg_grad]; abel
        rw [hy_eq, Optimization.bfgsUpdate_def, one_mulVec, sub_add_cancel]
  have hcurv : HasUniformIterCurvature g h (1 / 2) (1 / 2) x₀ B₀ 1 :=
    hasUniformIterCurvature_iff.mpr ⟨zero_lt_one, fun k j z ↦ by
      rw [hB_eq_one k j, one_mulVec, one_mul, euclidean_dot_self_eq_norm_sq]⟩
  have hcond : SatisfiesCondition41 g h (1 / 2) (1 / 2) x₀ B₀ := ⟨1, hcurv⟩
  have hsub_bdd := isBounded_cmop_sublevel (fun i ↦ ⟨1, zero_lt_one, hg_sc i⟩) hh_cvx x₀
  let dTest : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  have htest_neg : subproblemObj g h (fun i _ ↦ B₀ i) x₀ dTest < 0 := by
    rw [subproblemObj_def, Finset.sup'_lt_iff]; intro i _; rw [subproblemComp_apply, hg_grad]
    have hinner : ⟪x₀ - a i, dTest⟫_ℝ = -4 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      fin_cases i <;> simp [x₀, dTest, a, a₀, a₁, dotProduct, Fin.sum_univ_two] <;> norm_num
    have hquad : dTest.ofLp ⬝ᵥ (B₀ i *ᵥ dTest.ofLp) = 2 := by
      simp [B₀, dTest, dotProduct, Fin.sum_univ_two]; norm_num
    have hh_diff : h i (x₀ + dTest) - h i x₀ = -2 := by
      have hx0 : (x₀ + dTest).ofLp 0 = 2 := by simp [x₀, dTest]; norm_num
      have hx1 : (x₀ + dTest).ofLp 1 = 2 := by simp [x₀, dTest]; norm_num
      dsimp only [h]; rw [hx0, hx1, show x₀.ofLp 0 = 3 from rfl, show x₀.ofLp 1 = 3 from rfl]
      norm_num
    linarith
  have hB₀_unif := isUniformlyPosDefApprox_iff_forall_posDef (B := fun i _ ↦ B₀ i) (x := x₀) |>.mpr
    hB₀_pd
  have hval0_neg := (quasiNewtonVal_le_subproblemObj hh_cvx hB₀_unif dTest).trans_lt htest_neg
  have hd0_ne : bfgsIterDir g h (1 / 2) (1 / 2) x₀ B₀ 0 ≠ 0 := by
    rw [bfgsIterDir_zero, iterQuasiNewtonDir_def]
    exact (quasiNewtonDir_ne_zero_iff_quasiNewtonVal_neg hh_cvx hB₀_unif).mpr hval0_neg
  have hnot_stat0 : ¬ IsParetoStationary (cmopObj g h) x₀ := by
    rw [not_isParetoStationary_iff_quasiNewtonDir_ne_zero_and_val_neg
      (fun i ↦ ((hg_c2 i).differentiable (by norm_num)).differentiableAt) hh_cvx hB₀_unif]
    exact ⟨by simpa [bfgsIterDir_zero, iterQuasiNewtonDir_def] using hd0_ne, hval0_neg⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨⟨xBar, hxBar_cl⟩, hall_opt⟩ :=
    exists_mapClusterPt_and_all_paretoOptimum_of_bounded_sublevel
      hg_c2 (fun i ↦ ⟨1, zero_lt_one, hg_sc i⟩) hh_cvx hhalf_mem hhalf_mem hB₀_pd hcond hsub_bdd
  obtain ⟨hxBar_stat, hxBar_opt⟩ := hall_opt xBar hxBar_cl
  exact ⟨g, h, x₀, B₀, hg_ne, hg_c2, hg_sc, hh_cvx, not_differentiableAt_l1_fin2_zero,
    hB₀_pd, hcurv, hcond, hsub_bdd, hnot_stat0, hd0_ne, xBar, hxBar_cl, hxBar_stat, hxBar_opt⟩

end ConvergenceWitness

end Papers.arxiv_2309_04966
