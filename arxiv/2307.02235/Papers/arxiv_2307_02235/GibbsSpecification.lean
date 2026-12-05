module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Obid Sh.
   Karshiboev, "The phase transition for the three-state SOS model with one-level competing
   interactions on the binary tree", arXiv:2307.02235 (v1), https://arxiv.org/abs/2307.02235.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02235.TreeRecursion
public import Mathlib.Logic.Function.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Discrete

/-!
# Boundary-Law Gibbs Measures, DLR Consistency, and Infinite-Volume Existence

This module bridges the finite-volume tree-recursion equations of Section 3 (`\label{recur}`,
eqs. `\eqref{eq61}`–`\eqref{eq6}`) of Muzaffar M. Rahmatullaev and Obid Sh. Karshiboev, *The phase
transition for the three-state SOS model with one-level competing interactions on the binary tree*
(`arXiv:2307.02235v1`), to honest infinite-volume Dobrushin–Lanford–Ruelle (DLR) probability
measures on `BinaryTreeVertex → SOSState`:

1. **Boundary-law finite-volume PMFs and projective Kolmogorov consistency**:
   Defines `boundaryLawWeights` (`(1, u, v)`), `boundaryLawGibbsPMF`, and `restrictBallCfg`; proves
   exact one-step marginal consistency `marginal_boundaryLawGibbsPMF_succ` and multi-step marginal
   consistency `marginal_boundaryLawGibbsPMF_le` for positive fixed points of `treeRecursionMap`.
2. **Finite-volume approximating measures and exact ball-level DLR compatibility**:
   Defines `boundaryLawApproxMeasure : ℕ → ProbabilityMeasure (BinaryTreeVertex → SOSState)`, proves
   exact cylinder probabilities on `ballCylinder m τ` for all `m ≤ n`, and proves via exact
   Boltzmann-weight factorization (`subtreeWeight_patchBallCfg`) that `boundaryLawApproxMeasure`
   satisfies exact `Γ`-DLR compatibility with `sosVolKernel 1 (Real.log θ) (Real.log θ₁)`
   whenever `Γ ⊆ ball 2 N` and `N + 1 ≤ n`.
3. **Infinite-volume DLR Gibbs measures and root-ratio characterization**:
   Applies `ProbabilityTheory.exists_isVolDLRCompatible_and_mapClusterPt` together with clopen
   cluster-point transfer to construct `exists_boundaryLawInfiniteGibbsMeasure` (producing an
   infinite-volume `ProbabilityMeasure` satisfying `IsVolDLRCompatible`, with exact ball-cylinder
   marginals and root probability ratios `(u, v)`), proves `boundaryLawInfiniteGibbs_ne_of_ne`,
   and establishes `tendsto_rootRatio_implies_fixedPt` (Section 3,
   eqs. `\eqref{eq61}`–`\eqref{eq6}`).

## Main declarations

- `boundaryLawWeights`, `weightsGibbsPMF`, `boundaryLawGibbsPMF`, `restrictBallCfg`,
  `finiteVolumeGibbsProb_rootSpin_ratio_ball_const`: boundary-law weights, finite-volume Gibbs
  probabilities on `ball 2 n`, and exact finite-volume root spin-probability ratios.
- `rootPartitionFunction_one_eq_mul_of_treeRecursionMap`,
  `sum_subtreeWeight_restrictBallCfg_of_map`, `marginal_boundaryLawGibbsPMF_succ_of_map`,
  `marginal_boundaryLawGibbsPMF_succ`, `marginal_boundaryLawGibbsPMF_le`,
  `boundaryLawGibbsPMF_ne_of_ne`: Kolmogorov marginal consistency and root-marginal distinction.
- `weightsApproxMeasure`, `boundaryLawApproxMeasure`, `ballCylinder`, `rootSpinEvent`,
  `weightsApproxMeasure_dlr_of_subset`, `boundaryLawApproxMeasure_dlr_of_subset`: finite-volume
  Gibbs probability measures and exact finite-volume DLR compatibility on large balls.
- `exists_boundaryLawInfiniteGibbsMeasure`, `boundaryLawInfiniteGibbs_ne_of_ne`,
  `tendsto_rootRatio_implies_fixedPt`: infinite-volume DLR Gibbs measures for positive fixed points
  of `treeRecursionMap` and convergence of root ratios to fixed points.

## Source correspondence

- Section 3 (`\label{recur}`, eqs. `\eqref{eq61}`–`\eqref{eq6}`):
  `boundaryLawWeights`, `weightsGibbsPMF`, `boundaryLawGibbsPMF`,
  `finiteVolumeGibbsProb_rootSpin_ratio_ball_const`, `marginal_boundaryLawGibbsPMF_succ`,
  `boundaryLawApproxMeasure`, `exists_boundaryLawInfiniteGibbsMeasure`,
  `boundaryLawInfiniteGibbs_ne_of_ne`, `tendsto_rootRatio_implies_fixedPt`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_02235

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology

section BoundaryLawPMF

public section

/-- Boundary weight vector `h = (1, u, v)` associated to a pair `(u, v) ∈ ℝ²`. -/
def boundaryLawWeights (u v : ℝ) : SOSState → ℝ := ![1, u, v]

@[simp] theorem boundaryLawWeights_zero (u v : ℝ) : boundaryLawWeights u v 0 = 1 := by
  rw [boundaryLawWeights]; rfl

@[simp] theorem boundaryLawWeights_one (u v : ℝ) : boundaryLawWeights u v 1 = u := by
  rw [boundaryLawWeights]; rfl

@[simp] theorem boundaryLawWeights_two (u v : ℝ) : boundaryLawWeights u v 2 = v := by
  rw [boundaryLawWeights]; rfl

theorem boundaryLawWeights_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (i : SOSState) :
    0 < boundaryLawWeights u v i := by
  fin_cases i <;> simp [hu, hv]

/-- Finite-volume Gibbs probability mass function on `V_n` induced by general boundary weights
`h : SOSState → ℝ` at inverse temperature `β = 1` with `J = log θ` and `J₁ = log θ₁`. -/
noncomputable def weightsGibbsPMF (θ θ₁ : ℝ) (h : SOSState → ℝ) (n : ℕ)
    (σ : ball 2 n → SOSState) : ℝ :=
  subtreeWeight 1 (Real.log θ) (Real.log θ₁) h n σ /
    totalBallPartitionFunction 1 (Real.log θ) (Real.log θ₁) h n

theorem weightsGibbsPMF_def (θ θ₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) (σ : ball 2 n → SOSState) :
    weightsGibbsPMF θ θ₁ h n σ =
      subtreeWeight 1 (Real.log θ) (Real.log θ₁) h n σ /
        totalBallPartitionFunction 1 (Real.log θ) (Real.log θ₁) h n := by
  rw [weightsGibbsPMF]

/-- Finite-volume Gibbs probability mass function on `V_n` induced by boundary weights `(1, u, v)`
at inverse temperature `β = 1` with `J = log θ` and `J₁ = log θ₁`. -/
noncomputable def boundaryLawGibbsPMF (θ θ₁ u v : ℝ) (n : ℕ) (σ : ball 2 n → SOSState) : ℝ :=
  weightsGibbsPMF θ θ₁ (boundaryLawWeights u v) n σ

theorem boundaryLawGibbsPMF_def (θ θ₁ u v : ℝ) (n : ℕ) (σ : ball 2 n → SOSState) :
    boundaryLawGibbsPMF θ θ₁ u v n σ =
      subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u v) n σ /
        totalBallPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u v) n := by
  rw [boundaryLawGibbsPMF, weightsGibbsPMF_def]

theorem boundaryLawGibbsPMF_eq_weightsGibbsPMF (θ θ₁ u v : ℝ) (n : ℕ)
    (σ : ball 2 n → SOSState) :
    boundaryLawGibbsPMF θ θ₁ u v n σ =
      weightsGibbsPMF θ θ₁ (boundaryLawWeights u v) n σ := by
  rw [boundaryLawGibbsPMF]

private lemma subtreeWeight_pos (β J J₁ : ℝ) {h : SOSState → ℝ} (hh : ∀ i, 0 < h i) (n : ℕ)
    (σ : ball 2 n → SOSState) :
    0 < subtreeWeight β J J₁ h n σ := by
  induction n with
  | zero => exact (subtreeWeight_zero β J J₁ h σ).symm ▸ hh _
  | succ n ih =>
    have hL := ih (leftSubtreeCfg σ)
    have hR := ih (rightSubtreeCfg σ)
    have heq := (ballCfgSuccEquiv n).symm_apply_apply σ
    rw [ballCfgSuccEquiv_apply, ballCfgSuccEquiv_symm_apply] at heq
    rw [← heq, subtreeWeight_assemble]
    positivity

private lemma totalBallPartitionFunction_pos (β J J₁ : ℝ) {h : SOSState → ℝ} (hh : ∀ i, 0 < h i)
    (n : ℕ) :
    0 < totalBallPartitionFunction β J J₁ h n := by
  rw [totalBallPartitionFunction_eq_sum_rootPartitionFunction]
  have hp0 := rootPartitionFunction_pos β J J₁ hh n 0
  have hp1 := rootPartitionFunction_pos β J J₁ hh n 1
  have hp2 := rootPartitionFunction_pos β J J₁ hh n 2
  linarith

theorem weightsGibbsPMF_pos {θ θ₁ : ℝ} {h : SOSState → ℝ} (hh : ∀ i, 0 < h i) (n : ℕ)
    (σ : ball 2 n → SOSState) :
    0 < weightsGibbsPMF θ θ₁ h n σ := by
  rw [weightsGibbsPMF_def]
  exact div_pos (subtreeWeight_pos _ _ _ hh n σ) (totalBallPartitionFunction_pos _ _ _ hh n)

theorem weightsGibbsPMF_nonneg {θ θ₁ : ℝ} {h : SOSState → ℝ} (hh : ∀ i, 0 < h i) (n : ℕ)
    (σ : ball 2 n → SOSState) :
    0 ≤ weightsGibbsPMF θ θ₁ h n σ :=
  (weightsGibbsPMF_pos hh n σ).le

theorem sum_weightsGibbsPMF_eq_one {θ θ₁ : ℝ} {h : SOSState → ℝ} (hh : ∀ i, 0 < h i) (n : ℕ) :
    ∑ σ : ball 2 n → SOSState, weightsGibbsPMF θ θ₁ h n σ = 1 := by
  have hden := (totalBallPartitionFunction_pos 1 (Real.log θ) (Real.log θ₁) hh n).ne'
  simp only [weightsGibbsPMF_def, ← Finset.sum_div, ← totalBallPartitionFunction_def]
  exact div_self hden

theorem boundaryLawGibbsPMF_pos {θ θ₁ u v : ℝ} (hu : 0 < u) (hv : 0 < v) (n : ℕ)
    (σ : ball 2 n → SOSState) :
    0 < boundaryLawGibbsPMF θ θ₁ u v n σ :=
  weightsGibbsPMF_pos (boundaryLawWeights_pos hu hv) n σ

theorem boundaryLawGibbsPMF_nonneg {θ θ₁ u v : ℝ} (hu : 0 < u) (hv : 0 < v) (n : ℕ)
    (σ : ball 2 n → SOSState) :
    0 ≤ boundaryLawGibbsPMF θ θ₁ u v n σ :=
  (boundaryLawGibbsPMF_pos hu hv n σ).le

theorem sum_boundaryLawGibbsPMF_eq_one {θ θ₁ u v : ℝ} (hu : 0 < u) (hv : 0 < v) (n : ℕ) :
    ∑ σ : ball 2 n → SOSState, boundaryLawGibbsPMF θ θ₁ u v n σ = 1 :=
  sum_weightsGibbsPMF_eq_one (boundaryLawWeights_pos hu hv) n

/-- Exact finite-volume root spin-probability ratio identity (Section 3, eq. on line 233):
under any homogeneous boundary configuration `σ̄ ≡ c`, the ratios of root spin probabilities under
`finiteVolumeGibbsProb` coincide with `rootRatioU` and `rootRatioV`. -/
theorem finiteVolumeGibbsProb_rootSpin_ratio_ball_const (β J J₁ : ℝ) (c : SOSState) (n : ℕ) :
    let h : SOSState → ℝ := fun j ↦ Real.exp (2 * β * J * spinDiff j c)
    ((∑ σ : ball 2 n → SOSState with rootSpin σ = 1,
        finiteVolumeGibbsProb 2 β J J₁ (ball 2 n) (fun _ ↦ c) σ) /
      (∑ σ : ball 2 n → SOSState with rootSpin σ = 0,
        finiteVolumeGibbsProb 2 β J J₁ (ball 2 n) (fun _ ↦ c) σ) =
      rootRatioU β J J₁ h n) ∧
    ((∑ σ : ball 2 n → SOSState with rootSpin σ = 2,
        finiteVolumeGibbsProb 2 β J J₁ (ball 2 n) (fun _ ↦ c) σ) /
      (∑ σ : ball 2 n → SOSState with rootSpin σ = 0,
        finiteVolumeGibbsProb 2 β J J₁ (ball 2 n) (fun _ ↦ c) σ) =
      rootRatioV β J J₁ h n) := by
  intro h
  have hh : ∀ j, 0 < h j := fun j ↦ Real.exp_pos _
  have hZpos : 0 < totalBallPartitionFunction β J J₁ h n :=
    totalBallPartitionFunction_pos β J J₁ hh n
  have hprob : ∀ i : SOSState,
      (∑ σ : ball 2 n → SOSState with rootSpin σ = i,
        finiteVolumeGibbsProb 2 β J J₁ (ball 2 n) (fun _ ↦ c) σ) =
      rootPartitionFunction β J J₁ h n i / totalBallPartitionFunction β J J₁ h n := by
    intro i
    simp only [finiteVolumeGibbsProb_def, finiteVolumePartitionFunction_ball_const_eq,
      exp_conditionalHamiltonian_ball_const_eq_subtreeWeight, ← Finset.sum_div,
      ← rootPartitionFunction_def]
    rfl
  rw [hprob 0, hprob 1, hprob 2, div_div_div_cancel_right₀ hZpos.ne',
    div_div_div_cancel_right₀ hZpos.ne']
  exact ⟨(rootRatioU_def β J J₁ h n).symm, (rootRatioV_def β J J₁ h n).symm⟩

/-- One-step scaling property of `Z_i^{(1)}(1, u₁, v₁)` when `F(u₁, v₁) = (u₀, v₀)`. -/
theorem rootPartitionFunction_one_eq_mul_of_treeRecursionMap {θ θ₁ u₁ v₁ u₀ v₀ : ℝ}
    (hθ : 0 < θ) (hθ₁ : 0 < θ₁) (hu₁ : 0 < u₁) (hv₁ : 0 < v₁)
    (hmap : treeRecursionMap θ θ₁ (u₁, v₁) = (u₀, v₀)) (i : SOSState) :
    rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) 1 i =
      rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) 1 0 *
        boundaryLawWeights u₀ v₀ i := by
  have hden : 0 < 1 + 2 * θ * θ₁ * u₁ + 2 * θ ^ 2 * θ₁ ^ 2 * v₁ +
      θ ^ 2 * u₁ ^ 2 + 2 * θ ^ 3 * θ₁ * u₁ * v₁ + θ ^ 4 * v₁ ^ 2 := by positivity
  have hz0 : rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) 1 0 =
      1 + 2 * θ * θ₁ * u₁ + 2 * θ ^ 2 * θ₁ ^ 2 * v₁ +
        θ ^ 2 * u₁ ^ 2 + 2 * θ ^ 3 * θ₁ * u₁ * v₁ + θ ^ 4 * v₁ ^ 2 := by
    rw [rootPartitionFunction_succ_zero]
    simp [one_mul, Real.exp_log hθ, Real.exp_log hθ₁]
  fin_cases i
  · simp [boundaryLawWeights_zero]
  · change rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) 1 1 =
      rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) 1 0 *
        boundaryLawWeights u₀ v₀ 1
    rw [rootPartitionFunction_succ_one]
    simp only [one_mul, Real.exp_log hθ, Real.exp_log hθ₁, rootPartitionFunction_zero,
      boundaryLawWeights_zero, boundaryLawWeights_one, boundaryLawWeights_two, hz0]
    have hu_eq := congrArg Prod.fst hmap
    simp only [treeRecursionMap_def] at hu_eq
    convert (div_eq_iff hden.ne').mp hu_eq using 1 <;> ring
  · change rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) 1 2 =
      rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) 1 0 *
        boundaryLawWeights u₀ v₀ 2
    rw [rootPartitionFunction_succ_two]
    simp only [one_mul, Real.exp_log hθ, Real.exp_log hθ₁, rootPartitionFunction_zero,
      boundaryLawWeights_zero, boundaryLawWeights_one, boundaryLawWeights_two, hz0]
    have hv_eq := congrArg Prod.snd hmap
    simp only [treeRecursionMap_def] at hv_eq
    convert (div_eq_iff hden.ne').mp hv_eq using 1 <;> ring

/-- Fixed-point scaling property of `Z_i^{(1)}(1, u, v)` when `F(u, v) = (u, v)`. -/
theorem rootPartitionFunction_one_eq_mul_of_fixedPoint {θ θ₁ u v : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hu : 0 < u) (hv : 0 < v) (hfix : Function.IsFixedPt (treeRecursionMap θ θ₁) (u, v))
    (i : SOSState) :
    rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u v) 1 i =
      rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u v) 1 0 *
        boundaryLawWeights u v i :=
  rootPartitionFunction_one_eq_mul_of_treeRecursionMap hθ hθ₁ hu hv hfix i

/-- Restrict a configuration on `V_{n+1}` to `V_n`. -/
@[expose] def restrictBallCfg {n : ℕ} (σ : ball 2 (n + 1) → SOSState) (x : ball 2 n) :
    SOSState :=
  σ ⟨x.1, ball_mono n.le_succ x.2⟩

theorem restrictBallCfg_def {n : ℕ} (σ : ball 2 (n + 1) → SOSState) (x : ball 2 n) :
    restrictBallCfg σ x = σ ⟨x.1, ball_mono n.le_succ x.2⟩ := rfl

private lemma rootSpin_restrictBallCfg {n : ℕ} (σ : ball 2 (n + 1) → SOSState) :
    rootSpin (restrictBallCfg σ) = rootSpin σ := rfl

private lemma leftSubtreeCfg_restrictBallCfg {n : ℕ} (σ : ball 2 (n + 2) → SOSState) :
    leftSubtreeCfg (restrictBallCfg σ) = restrictBallCfg (leftSubtreeCfg σ) := rfl

private lemma rightSubtreeCfg_restrictBallCfg {n : ℕ} (σ : ball 2 (n + 2) → SOSState) :
    rightSubtreeCfg (restrictBallCfg σ) = restrictBallCfg (rightSubtreeCfg σ) := rfl

private lemma restrictBallCfg_assembleBallCfg {n : ℕ} (i : SOSState)
    (σL σR : ball 2 (n + 1) → SOSState) :
    restrictBallCfg (assembleBallCfg i σL σR) =
      assembleBallCfg i (restrictBallCfg σL) (restrictBallCfg σR) := by
  have h1 :
      ballCfgSuccEquiv n (restrictBallCfg (assembleBallCfg i σL σR)) =
        (i, restrictBallCfg σL, restrictBallCfg σR) := by
    rw [ballCfgSuccEquiv_apply, rootSpin_restrictBallCfg, rootSpin_assembleBallCfg,
      leftSubtreeCfg_restrictBallCfg, leftSubtreeCfg_assembleBallCfg,
      rightSubtreeCfg_restrictBallCfg, rightSubtreeCfg_assembleBallCfg]
  have h2 := congrArg (ballCfgSuccEquiv n).symm h1
  rw [(ballCfgSuccEquiv n).symm_apply_apply, ballCfgSuccEquiv_symm_apply] at h2
  exact h2

/-- General one-step marginalization identity for `subtreeWeight`: summing over all extensions from
`V_n` to `V_{n+1}` pulls back boundary weights `(1, u₁, v₁)` along `F(u₁, v₁) = (u₀, v₀)`. -/
theorem sum_subtreeWeight_restrictBallCfg_of_map {θ θ₁ u₁ v₁ u₀ v₀ : ℝ}
    (hθ : 0 < θ) (hθ₁ : 0 < θ₁) (hu₁ : 0 < u₁) (hv₁ : 0 < v₁)
    (hmap : treeRecursionMap θ θ₁ (u₁, v₁) = (u₀, v₀))
    (n : ℕ) (σ₀ : ball 2 n → SOSState) :
    (∑ σ : ball 2 (n + 1) → SOSState with restrictBallCfg σ = σ₀,
      subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) (n + 1) σ) =
      (rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) 1 0) ^
          (2 ^ n) *
        subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₀ v₀) n σ₀ := by
  induction n with
  | zero =>
    have h1 :
        (∑ σ : ball 2 1 → SOSState with restrictBallCfg σ = σ₀,
          subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) 1 σ) =
          rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) 1
            (rootSpin σ₀) := by
      rw [rootPartitionFunction_def]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext σ
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h
        exact congrFun h ⟨cayleyRoot 2, root_mem_ball 2 0⟩
      · intro h
        funext ⟨x, hx⟩
        rw [mem_ball_iff, Nat.le_zero] at hx
        cases x with
        | nil => exact h
        | cons _ _ => simp [vertexDepth_def] at hx
    rw [h1, pow_zero, pow_one, subtreeWeight_zero,
      rootPartitionFunction_one_eq_mul_of_treeRecursionMap hθ hθ₁ hu₁ hv₁ hmap]
  | succ n ih =>
    let i := rootSpin σ₀
    let σL₀ := leftSubtreeCfg σ₀
    let σR₀ := rightSubtreeCfg σ₀
    let c := rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) 1 0
    let w := Real.exp (1 * Real.log θ * spinDiff i (rootSpin σL₀) +
      1 * Real.log θ * spinDiff i (rootSpin σR₀) +
      1 * Real.log θ₁ * spinDiff (rootSpin σL₀) (rootSpin σR₀))
    have hbij :
        (∑ σ : ball 2 (n + 2) → SOSState with restrictBallCfg σ = σ₀,
          subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) (n + 2) σ) =
          ∑ σL : ball 2 (n + 1) → SOSState with restrictBallCfg σL = σL₀,
            ∑ σR : ball 2 (n + 1) → SOSState with restrictBallCfg σR = σR₀,
              subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) (n + 2)
                (assembleBallCfg i σL σR) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun σ ↦ (leftSubtreeCfg σ, rightSubtreeCfg σ))
        (fun p ↦ assembleBallCfg i p.1 p.2) ?_ ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [mem_filter, mem_univ, true_and] at hσ
        simp only [mem_product, mem_filter, mem_univ, true_and]
        exact ⟨by rw [← leftSubtreeCfg_restrictBallCfg, hσ],
          by rw [← rightSubtreeCfg_restrictBallCfg, hσ]⟩
      · intro p hp
        simp only [mem_product, mem_filter, mem_univ, true_and] at hp
        simp only [mem_filter, mem_univ, true_and]
        rw [restrictBallCfg_assembleBallCfg, hp.1, hp.2]
        have heq := (ballCfgSuccEquiv n).symm_apply_apply σ₀
        rw [ballCfgSuccEquiv_apply, ballCfgSuccEquiv_symm_apply] at heq
        exact heq
      · intro σ hσ
        simp only [mem_filter, mem_univ, true_and] at hσ
        have hr : rootSpin σ = i := by rw [← rootSpin_restrictBallCfg σ, hσ]
        have heq := (ballCfgSuccEquiv (n + 1)).symm_apply_apply σ
        rw [ballCfgSuccEquiv_apply, ballCfgSuccEquiv_symm_apply, hr] at heq
        exact heq
      · intro p _
        ext1 <;> simp
      · intro σ hσ
        simp only [mem_filter, mem_univ, true_and] at hσ
        have hr : rootSpin σ = i := by rw [← rootSpin_restrictBallCfg σ, hσ]
        have heq := (ballCfgSuccEquiv (n + 1)).symm_apply_apply σ
        rw [ballCfgSuccEquiv_apply, ballCfgSuccEquiv_symm_apply, hr] at heq
        exact congrArg _ heq.symm
    rw [hbij]
    have hterm :
        ∀ σL ∈ Finset.univ.filter
            (fun τ : ball 2 (n + 1) → SOSState ↦ restrictBallCfg τ = σL₀),
          ∀ σR ∈ Finset.univ.filter
              (fun τ : ball 2 (n + 1) → SOSState ↦ restrictBallCfg τ = σR₀),
            subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) (n + 2)
              (assembleBallCfg i σL σR) =
              w * subtreeWeight 1 (Real.log θ) (Real.log θ₁)
                  (boundaryLawWeights u₁ v₁) (n + 1) σL *
                subtreeWeight 1 (Real.log θ) (Real.log θ₁)
                  (boundaryLawWeights u₁ v₁) (n + 1) σR := by
      intro σL hL σR hR
      simp only [mem_filter, mem_univ, true_and] at hL hR
      have hrL : rootSpin σL = rootSpin σL₀ := by rw [← rootSpin_restrictBallCfg σL, hL]
      have hrR : rootSpin σR = rootSpin σR₀ := by rw [← rootSpin_restrictBallCfg σR, hR]
      rw [subtreeWeight_assemble, hrL, hrR]
    calc
      ∑ σL with restrictBallCfg σL = σL₀, ∑ σR with restrictBallCfg σR = σR₀,
          subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) (n + 2)
            (assembleBallCfg i σL σR)
        = ∑ σL with restrictBallCfg σL = σL₀, ∑ σR with restrictBallCfg σR = σR₀,
            w * subtreeWeight 1 (Real.log θ) (Real.log θ₁)
                (boundaryLawWeights u₁ v₁) (n + 1) σL *
              subtreeWeight 1 (Real.log θ) (Real.log θ₁)
                (boundaryLawWeights u₁ v₁) (n + 1) σR := by
          refine Finset.sum_congr rfl fun σL hL ↦ Finset.sum_congr rfl fun σR hR ↦
            hterm σL hL σR hR
      _ = w * (∑ σL with restrictBallCfg σL = σL₀,
              subtreeWeight 1 (Real.log θ) (Real.log θ₁)
                (boundaryLawWeights u₁ v₁) (n + 1) σL) *
            (∑ σR with restrictBallCfg σR = σR₀,
              subtreeWeight 1 (Real.log θ) (Real.log θ₁)
                (boundaryLawWeights u₁ v₁) (n + 1) σR) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = w * (c ^ (2 ^ n) *
              subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₀ v₀) n σL₀) *
            (c ^ (2 ^ n) *
              subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₀ v₀) n σR₀) := by
          rw [ih σL₀, ih σR₀]
      _ = c ^ (2 ^ (n + 1)) *
            subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₀ v₀) (n + 1) σ₀ := by
          have heq := (ballCfgSuccEquiv n).symm_apply_apply σ₀
          rw [ballCfgSuccEquiv_apply, ballCfgSuccEquiv_symm_apply] at heq
          calc
            w * (c ^ (2 ^ n) *
                subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₀ v₀) n σL₀) *
              (c ^ (2 ^ n) *
                subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₀ v₀) n σR₀)
              = (c ^ (2 ^ n) * c ^ (2 ^ n)) *
                  (w * subtreeWeight 1 (Real.log θ) (Real.log θ₁)
                      (boundaryLawWeights u₀ v₀) n σL₀ *
                    subtreeWeight 1 (Real.log θ) (Real.log θ₁)
                      (boundaryLawWeights u₀ v₀) n σR₀) := by
                  ring
            _ = c ^ (2 ^ (n + 1)) *
                  subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₀ v₀) (n + 1)
                    (assembleBallCfg i σL₀ σR₀) := by
                  rw [← pow_add, ← two_mul, mul_comm 2 (2 ^ n), ← pow_succ,
                    ← subtreeWeight_assemble]
            _ = c ^ (2 ^ (n + 1)) *
                  subtreeWeight 1 (Real.log θ) (Real.log θ₁)
                    (boundaryLawWeights u₀ v₀) (n + 1) σ₀ := by
                  rw [heq]

/-- Marginalization identity for `subtreeWeight`: summing over all extensions from `V_n` to
`V_{n+1}` multiplies `subtreeWeight` at level `n` by `(Z_0^{(1)})^{2^n}` whenever `(u, v)` is a
positive fixed point of `treeRecursionMap θ θ₁`. -/
theorem sum_subtreeWeight_restrictBallCfg {θ θ₁ u v : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hu : 0 < u) (hv : 0 < v) (hfix : Function.IsFixedPt (treeRecursionMap θ θ₁) (u, v))
    (n : ℕ) (σ₀ : ball 2 n → SOSState) :
    (∑ σ : ball 2 (n + 1) → SOSState with restrictBallCfg σ = σ₀,
      subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u v) (n + 1) σ) =
      (rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u v) 1 0) ^ (2 ^ n) *
        subtreeWeight 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u v) n σ₀ :=
  sum_subtreeWeight_restrictBallCfg_of_map hθ hθ₁ hu hv hfix n σ₀

/-- One-step marginal pullback of `boundaryLawGibbsPMF` along `F(u₁, v₁) = (u₀, v₀)`. -/
theorem marginal_boundaryLawGibbsPMF_succ_of_map {θ θ₁ u₁ v₁ u₀ v₀ : ℝ}
    (hθ : 0 < θ) (hθ₁ : 0 < θ₁) (hu₁ : 0 < u₁) (hv₁ : 0 < v₁)
    (hmap : treeRecursionMap θ θ₁ (u₁, v₁) = (u₀, v₀))
    (n : ℕ) (σ₀ : ball 2 n → SOSState) :
    (∑ σ : ball 2 (n + 1) → SOSState with restrictBallCfg σ = σ₀,
      boundaryLawGibbsPMF θ θ₁ u₁ v₁ (n + 1) σ) =
      boundaryLawGibbsPMF θ θ₁ u₀ v₀ n σ₀ := by
  let c := rootPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) 1 0
  have hc_pos : 0 < c :=
    rootPartitionFunction_pos 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights_pos hu₁ hv₁) 1 0
  have hZ_succ :
      totalBallPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₁ v₁) (n + 1) =
        c ^ (2 ^ n) *
          totalBallPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights u₀ v₀) n := by
    have hpart :
        totalBallPartitionFunction 1 (Real.log θ) (Real.log θ₁)
            (boundaryLawWeights u₁ v₁) (n + 1) =
          ∑ τ : ball 2 n → SOSState,
            ∑ σ : ball 2 (n + 1) → SOSState with restrictBallCfg σ = τ,
              subtreeWeight 1 (Real.log θ) (Real.log θ₁)
                (boundaryLawWeights u₁ v₁) (n + 1) σ := by
      rw [totalBallPartitionFunction_def, ← Finset.sum_biUnion]
      · congr 1; ext σ; simp
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h₁ h₂
        simp only [mem_filter, mem_univ, true_and] at h₁ h₂
        exact hab (h₁.symm.trans h₂)
    rw [hpart]
    simp_rw [sum_subtreeWeight_restrictBallCfg_of_map hθ hθ₁ hu₁ hv₁ hmap n]
    rw [← Finset.mul_sum, totalBallPartitionFunction_def]
  simp only [boundaryLawGibbsPMF_def, ← Finset.sum_div,
    sum_subtreeWeight_restrictBallCfg_of_map hθ hθ₁ hu₁ hv₁ hmap n, hZ_succ]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hc_pos.ne')

/-- Projective Kolmogorov–DLR marginal consistency (Section 3, eq. `\eqref{eq6}`): for any
positive fixed point `(u, v)` of `treeRecursionMap θ θ₁`, the finite-volume Gibbs distributions
`boundaryLawGibbsPMF θ θ₁ u v n` are exact marginals of `boundaryLawGibbsPMF θ θ₁ u v (n + 1)`. -/
theorem marginal_boundaryLawGibbsPMF_succ {θ θ₁ u v : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hu : 0 < u) (hv : 0 < v) (hfix : Function.IsFixedPt (treeRecursionMap θ θ₁) (u, v))
    (n : ℕ) (σ₀ : ball 2 n → SOSState) :
    (∑ σ : ball 2 (n + 1) → SOSState with restrictBallCfg σ = σ₀,
      boundaryLawGibbsPMF θ θ₁ u v (n + 1) σ) =
      boundaryLawGibbsPMF θ θ₁ u v n σ₀ :=
  marginal_boundaryLawGibbsPMF_succ_of_map hθ hθ₁ hu hv hfix n σ₀

/-- Restrict a configuration on `V_n` to `V_m` whenever `m ≤ n`. -/
@[expose] def restrictBallCfgLe {m n : ℕ} (hmn : m ≤ n) (σ : ball 2 n → SOSState)
    (x : ball 2 m) : SOSState :=
  σ ⟨x.1, ball_mono hmn x.2⟩

/-- Multi-step projective marginal consistency for `boundaryLawGibbsPMF` across all `m ≤ n`. -/
theorem marginal_boundaryLawGibbsPMF_le {θ θ₁ u v : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hu : 0 < u) (hv : 0 < v) (hfix : Function.IsFixedPt (treeRecursionMap θ θ₁) (u, v))
    {m n : ℕ} (hmn : m ≤ n) (τ : ball 2 m → SOSState) :
    (∑ σ : ball 2 n → SOSState with restrictBallCfgLe hmn σ = τ,
      boundaryLawGibbsPMF θ θ₁ u v n σ) =
      boundaryLawGibbsPMF θ θ₁ u v m τ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero =>
    have huniv :
        (Finset.univ.filter fun σ : ball 2 (m + 0) → SOSState ↦
          restrictBallCfgLe hmn σ = τ) = {τ} := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h ↦ funext fun ⟨x, hx⟩ ↦ congrFun h ⟨x, hx⟩,
        fun h ↦ funext fun ⟨x, hx⟩ ↦ congrFun h ⟨x, hx⟩⟩
    rw [huniv, Finset.sum_singleton]
    rfl
  | succ k ih =>
    have hmnk : m ≤ m + k := Nat.le_add_right m k
    have hsplit :
        (∑ σ : ball 2 (m + (k + 1)) → SOSState with restrictBallCfgLe hmn σ = τ,
            boundaryLawGibbsPMF θ θ₁ u v (m + (k + 1)) σ) =
          ∑ ρ : ball 2 (m + k) → SOSState with restrictBallCfgLe hmnk ρ = τ,
            ∑ σ : ball 2 (m + k + 1) → SOSState with restrictBallCfg σ = ρ,
              boundaryLawGibbsPMF θ θ₁ u v (m + k + 1) σ := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext σ
        simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        constructor
        · intro h
          refine ⟨restrictBallCfg σ, ?_, rfl⟩
          funext x
          exact congrFun h x
        · rintro ⟨ρ, hρ, rfl⟩
          funext x
          exact congrFun hρ x
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h₁ h₂
        simp only [mem_filter, mem_univ, true_and] at h₁ h₂
        exact hab (h₁.symm.trans h₂)
    rw [hsplit]
    simp_rw [marginal_boundaryLawGibbsPMF_succ hθ hθ₁ hu hv hfix (m + k)]
    exact ih hmnk

/-- Distinct positive fixed points `(u, v) ≠ (u', v')` of `treeRecursionMap θ θ₁` induce distinct
root-level Gibbs marginals. -/
theorem boundaryLawGibbsPMF_ne_of_ne {θ θ₁ u v u' v' : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu' : 0 < u') (hv' : 0 < v') (hne : (u, v) ≠ (u', v')) :
    boundaryLawGibbsPMF θ θ₁ u v 0 ≠ boundaryLawGibbsPMF θ θ₁ u' v' 0 := by
  intro heq
  let σ₀ : ball 2 0 → SOSState := fun _ ↦ 0
  let σ₁ : ball 2 0 → SOSState := fun _ ↦ 1
  let σ₂ : ball 2 0 → SOSState := fun _ ↦ 2
  have hZ : ∀ a b : ℝ,
      totalBallPartitionFunction 1 (Real.log θ) (Real.log θ₁) (boundaryLawWeights a b) 0 =
        1 + a + b := by
    intro a b
    rw [totalBallPartitionFunction_eq_sum_rootPartitionFunction]
    simp [rootPartitionFunction_zero, boundaryLawWeights_zero, boundaryLawWeights_one,
      boundaryLawWeights_two]
  have hZ1 : 0 < 1 + u + v := by linarith
  have hZ2 : 0 < 1 + u' + v' := by linarith
  have e0 := congrFun heq σ₀
  have e1 := congrFun heq σ₁
  have e2 := congrFun heq σ₂
  have hr0 : rootSpin σ₀ = 0 := rfl
  have hr1 : rootSpin σ₁ = 1 := rfl
  have hr2 : rootSpin σ₂ = 2 := rfl
  simp only [boundaryLawGibbsPMF_def, subtreeWeight_zero, hZ, hr0, hr1, hr2,
    boundaryLawWeights_zero, boundaryLawWeights_one, boundaryLawWeights_two] at e0 e1 e2
  have hden_eq : 1 + u + v = 1 + u' + v' := by
    field_simp [hZ1.ne', hZ2.ne'] at e0
    exact e0.symm
  have hu_eq : u = u' := by
    rw [hden_eq] at e1
    exact (div_left_inj₀ hZ2.ne').mp e1
  have hv_eq : v = v' := by
    rw [hden_eq] at e2
    exact (div_left_inj₀ hZ2.ne').mp e2
  exact hne (Prod.ext hu_eq hv_eq)

end

end BoundaryLawPMF

section InfiniteVolumeGibbs

public section

private noncomputable def weightsApproxRaw (θ θ₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) :
    Measure (BinaryTreeVertex → SOSState) :=
  Measure.sum fun σ : ball 2 n → SOSState ↦
    ENNReal.ofReal (weightsGibbsPMF θ θ₁ h n σ) •
      Measure.dirac (extendZero (ball 2 n) σ)

private lemma isProbabilityMeasure_weightsApproxRaw {θ θ₁ : ℝ} {h : SOSState → ℝ}
    (hh : ∀ i, 0 < h i) (n : ℕ) :
    IsProbabilityMeasure (weightsApproxRaw θ θ₁ h n) := by
  refine ⟨?_⟩
  rw [weightsApproxRaw, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ weightsGibbsPMF_nonneg hh n σ),
    sum_weightsGibbsPMF_eq_one hh n, ENNReal.ofReal_one]

/-- Finite-volume approximating probability measure on `BinaryTreeVertex → SOSState` supported on
zero-extended configurations of `ball 2 n` distributed according to `weightsGibbsPMF θ θ₁ h n`. -/
noncomputable def weightsApproxMeasure (θ θ₁ : ℝ) (h : SOSState → ℝ) (hh : ∀ i, 0 < h i)
    (n : ℕ) : ProbabilityMeasure (BinaryTreeVertex → SOSState) :=
  ⟨weightsApproxRaw θ θ₁ h n, isProbabilityMeasure_weightsApproxRaw hh n⟩

theorem integral_weightsApproxMeasure {θ θ₁ : ℝ} {h : SOSState → ℝ} (hh : ∀ i, 0 < h i) (n : ℕ)
    {g : (BinaryTreeVertex → SOSState) → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M) :
    ∫ ξ, g ξ ∂(weightsApproxMeasure θ θ₁ h hh n : Measure (BinaryTreeVertex → SOSState)) =
      ∑ σ : ball 2 n → SOSState,
        weightsGibbsPMF θ θ₁ h n σ * g (extendZero (ball 2 n) σ) := by
  change ∫ ξ, g ξ ∂(weightsApproxRaw θ θ₁ h n) = _
  have : IsProbabilityMeasure (weightsApproxRaw θ θ₁ h n) :=
    isProbabilityMeasure_weightsApproxRaw hh n
  have hint : Integrable g (weightsApproxRaw θ θ₁ h n) :=
    Integrable.of_bound hg.aestronglyMeasurable M
      (Eventually.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hM ξ)
  rw [weightsApproxRaw, integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' g _ hg.stronglyMeasurable,
    ENNReal.toReal_ofReal (weightsGibbsPMF_nonneg hh n σ), smul_eq_mul]

/-- Finite-volume approximating probability measure on `BinaryTreeVertex → SOSState` supported on
zero-extended configurations of `ball 2 n` distributed according to `boundaryLawGibbsPMF`. -/
noncomputable def boundaryLawApproxMeasure (θ θ₁ u v : ℝ) (hu : 0 < u) (hv : 0 < v) (n : ℕ) :
    ProbabilityMeasure (BinaryTreeVertex → SOSState) :=
  weightsApproxMeasure θ θ₁ (boundaryLawWeights u v) (boundaryLawWeights_pos hu hv) n

theorem integral_boundaryLawApproxMeasure {θ θ₁ u v : ℝ} (hu : 0 < u) (hv : 0 < v) (n : ℕ)
    {g : (BinaryTreeVertex → SOSState) → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M) :
    ∫ ξ, g ξ ∂(boundaryLawApproxMeasure θ θ₁ u v hu hv n : Measure (BinaryTreeVertex → SOSState)) =
      ∑ σ : ball 2 n → SOSState,
        boundaryLawGibbsPMF θ θ₁ u v n σ * g (extendZero (ball 2 n) σ) :=
  integral_weightsApproxMeasure (boundaryLawWeights_pos hu hv) n hg hM

/-- Cylinder event `{ξ | ∀ x ∈ ball 2 m, ξ x = τ x}` on `BinaryTreeVertex → SOSState`. -/
def ballCylinder (m : ℕ) (τ : ball 2 m → SOSState) : Set (BinaryTreeVertex → SOSState) :=
  {ξ | ∀ x : ball 2 m, ξ x.1 = τ x}

theorem mem_ballCylinder_iff {m : ℕ} {τ : ball 2 m → SOSState} {ξ : BinaryTreeVertex → SOSState} :
    ξ ∈ ballCylinder m τ ↔ ∀ x : ball 2 m, ξ x.1 = τ x := by
  rw [ballCylinder]; rfl

theorem isClopen_ballCylinder (m : ℕ) (τ : ball 2 m → SOSState) :
    IsClopen (ballCylinder m τ) := by
  have heq :
      ballCylinder m τ =
        ((ball 2 m : Set BinaryTreeVertex).pi fun x ↦
          if hx : x ∈ ball 2 m then ({τ ⟨x, hx⟩} : Set SOSState) else Set.univ) := by
    ext ξ
    simp only [mem_ballCylinder_iff, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h x hx
      simp only [hx, ↓reduceDIte, Set.mem_singleton_iff]
      exact h ⟨x, hx⟩
    · intro h ⟨x, hx⟩
      have h' := h x hx
      simpa only [hx, ↓reduceDIte, Set.mem_singleton_iff] using h'
  rw [heq]
  exact isClopen_finset_pi_of_discrete (ball 2 m) _

theorem measureReal_ballCylinder_weightsApproxMeasure {θ θ₁ : ℝ} {h : SOSState → ℝ}
    (hh : ∀ i, 0 < h i) {m n : ℕ} (hmn : m ≤ n) (τ : ball 2 m → SOSState) :
    (weightsApproxMeasure θ θ₁ h hh n : Measure (BinaryTreeVertex → SOSState)).real
        (ballCylinder m τ) =
      ∑ σ : ball 2 n → SOSState with restrictBallCfgLe hmn σ = τ,
        weightsGibbsPMF θ θ₁ h n σ := by
  have hcl := isClopen_ballCylinder m τ
  have hmeas : Measurable ((ballCylinder m τ).indicator (1 : (BinaryTreeVertex → SOSState) → ℝ)) :=
    measurable_const.indicator hcl.isOpen.measurableSet
  have hbound : ∃ M, ∀ ξ, |(ballCylinder m τ).indicator (1 : (BinaryTreeVertex → SOSState) → ℝ) ξ| ≤
      M := ⟨1, fun ξ ↦ by by_cases hξ : ξ ∈ ballCylinder m τ <;> simp [hξ]⟩
  rcases hbound with ⟨M, hM⟩
  rw [← integral_indicator_one hcl.isOpen.measurableSet,
    integral_weightsApproxMeasure hh n hmeas hM]
  have hterm :
      ∀ σ : ball 2 n → SOSState,
        weightsGibbsPMF θ θ₁ h n σ *
            (ballCylinder m τ).indicator (1 : (BinaryTreeVertex → SOSState) → ℝ)
              (extendZero (ball 2 n) σ) =
          if restrictBallCfgLe hmn σ = τ then weightsGibbsPMF θ θ₁ h n σ else 0 := by
    intro σ
    have hmem_iff :
        extendZero (ball 2 n) σ ∈ ballCylinder m τ ↔ restrictBallCfgLe hmn σ = τ := by
      simp only [mem_ballCylinder_iff, restrictBallCfgLe, funext_iff]
      refine forall_congr' fun ⟨x, hx⟩ ↦ ?_
      rw [extendZero_of_mem σ (ball_mono hmn hx)]
    by_cases hmem : restrictBallCfgLe hmn σ = τ
    · have hmem' : extendZero (ball 2 n) σ ∈ ballCylinder m τ := hmem_iff.mpr hmem
      simp [hmem, hmem']
    · have hmem' : extendZero (ball 2 n) σ ∉ ballCylinder m τ := fun h ↦ hmem (hmem_iff.mp h)
      simp [hmem, hmem']
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← Finset.sum_filter]

theorem measureReal_ballCylinder_boundaryLawApproxMeasure {θ θ₁ u v : ℝ} (hθ : 0 < θ)
    (hθ₁ : 0 < θ₁) (hu : 0 < u) (hv : 0 < v)
    (hfix : Function.IsFixedPt (treeRecursionMap θ θ₁) (u, v))
    {m n : ℕ} (hmn : m ≤ n) (τ : ball 2 m → SOSState) :
    (boundaryLawApproxMeasure θ θ₁ u v hu hv n : Measure (BinaryTreeVertex → SOSState)).real
        (ballCylinder m τ) =
      boundaryLawGibbsPMF θ θ₁ u v m τ := by
  rw [boundaryLawApproxMeasure, measureReal_ballCylinder_weightsApproxMeasure]
  exact marginal_boundaryLawGibbsPMF_le hθ hθ₁ hu hv hfix hmn τ

private def patchBallCfg {n : ℕ} {Γ : Finset BinaryTreeVertex} (τ : Γ → SOSState)
    (σ : ball 2 n → SOSState) : ball 2 n → SOSState :=
  fun x ↦ if hx : x.1 ∈ Γ then τ ⟨x.1, hx⟩ else σ x

private def restrictToFinset {n : ℕ} {Γ : Finset BinaryTreeVertex} (hΓ : Γ ⊆ ball 2 n)
    (σ : ball 2 n → SOSState) : Γ → SOSState :=
  fun x ↦ σ ⟨x.1, hΓ x.2⟩

private lemma extendZero_patchBallCfg {n : ℕ} {Γ : Finset BinaryTreeVertex} (hΓ : Γ ⊆ ball 2 n)
    (τ : Γ → SOSState) (σ : ball 2 n → SOSState) :
    extendZero (ball 2 n) (patchBallCfg τ σ) =
      spliceConfig Γ (extendZero Γ τ) (extendZero (ball 2 n) σ) := by
  ext x
  by_cases hxΓ : x ∈ Γ
  · rw [extendZero_of_mem _ (hΓ hxΓ), spliceConfig_extendZero_of_mem _ _ hxΓ]
    simp [patchBallCfg, hxΓ]
  · rw [spliceConfig_extendZero_of_notMem _ _ hxΓ]
    by_cases hxn : x ∈ ball 2 n
    · rw [extendZero_of_mem _ hxn, extendZero_of_mem _ hxn]
      simp [patchBallCfg, hxΓ]
    · simp [extendZero_def, hxn]

private lemma sum_prod_split_subset {α : Type*} [DecidableEq α] (s t : Finset α) (hts : t ⊆ s)
    (F : α → α → ℝ) (hF : ∀ u v, F u v = F v u) :
    (∑ p ∈ s ×ˢ s, F p.1 p.2) =
      (∑ p ∈ t ×ˢ t, F p.1 p.2) + 2 * (∑ x ∈ t, ∑ y ∈ s \ t, F x y) +
        (∑ p ∈ (s \ t) ×ˢ (s \ t), F p.1 p.2) := by
  have hs : s = t ∪ (s \ t) := (Finset.union_sdiff_of_subset hts).symm
  have hd : Disjoint t (s \ t) := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    exact (Finset.mem_sdiff.mp hxs).2 hx
  have hswap : (∑ x ∈ s \ t, ∑ y ∈ t, F x y) = ∑ x ∈ t, ∑ y ∈ s \ t, F x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ hF x y
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
  conv_lhs =>
    rw [hs, Finset.sum_union hd]
    arg 1; arg 2; ext x
    rw [Finset.sum_union hd]
  conv_lhs =>
    arg 2; arg 2; ext x
    rw [Finset.sum_union hd]
  simp only [Finset.sum_add_distrib]
  rw [hswap]
  ring

private noncomputable def outerSubtreeWeight (J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ)
    (Γ : Finset BinaryTreeVertex) (σ : ball 2 n → SOSState) : ℝ :=
  Real.exp (-(1 * (-(J / 2) *
      (∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsNearestNeighbor 2 p.1 p.2,
        spinDiff (extendZero (ball 2 n) σ p.1) (extendZero (ball 2 n) σ p.2)) -
      (J₁ / 2) *
        (∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsOneLevelSecondNeighbor 2 p.1 p.2,
          spinDiff (extendZero (ball 2 n) σ p.1) (extendZero (ball 2 n) σ p.2))))) *
    ∏ w : sphere 2 n, h (σ ⟨w.1, sphere_subset_ball 2 n w.2⟩)

private lemma outerSubtreeWeight_patchBallCfg {J J₁ : ℝ} {h : SOSState → ℝ} {n : ℕ}
    {Γ : Finset BinaryTreeVertex} (hDisj : Disjoint Γ (sphere 2 n))
    (τ : Γ → SOSState) (σ : ball 2 n → SOSState) :
    outerSubtreeWeight J J₁ h n Γ (patchBallCfg τ σ) = outerSubtreeWeight J J₁ h n Γ σ := by
  have hext :
      ∀ x ∈ ball 2 n \ Γ,
        extendZero (ball 2 n) (patchBallCfg τ σ) x = extendZero (ball 2 n) σ x := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [extendZero_of_mem _ hx.1, extendZero_of_mem _ hx.1]
    simp [patchBallCfg, hx.2]
  have h1 :
      (∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsNearestNeighbor 2 p.1 p.2,
        spinDiff (extendZero (ball 2 n) (patchBallCfg τ σ) p.1)
          (extendZero (ball 2 n) (patchBallCfg τ σ) p.2)) =
        ∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsNearestNeighbor 2 p.1 p.2,
          spinDiff (extendZero (ball 2 n) σ p.1) (extendZero (ball 2 n) σ p.2) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [mem_filter, mem_product] at hp
    rw [hext p.1 hp.1.1, hext p.2 hp.1.2]
  have h2 :
      (∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsOneLevelSecondNeighbor 2 p.1 p.2,
        spinDiff (extendZero (ball 2 n) (patchBallCfg τ σ) p.1)
          (extendZero (ball 2 n) (patchBallCfg τ σ) p.2)) =
        ∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsOneLevelSecondNeighbor 2 p.1 p.2,
          spinDiff (extendZero (ball 2 n) σ p.1) (extendZero (ball 2 n) σ p.2) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [mem_filter, mem_product] at hp
    rw [hext p.1 hp.1.1, hext p.2 hp.1.2]
  have h3 :
      (∏ w : sphere 2 n, h (patchBallCfg τ σ ⟨w.1, sphere_subset_ball 2 n w.2⟩)) =
        ∏ w : sphere 2 n, h (σ ⟨w.1, sphere_subset_ball 2 n w.2⟩) := by
    refine Fintype.prod_congr _ _ fun w ↦ ?_
    have hw : w.1 ∉ Γ := Finset.disjoint_right.mp hDisj w.2
    simp [patchBallCfg, hw]
  simp only [outerSubtreeWeight, h1, h2, h3]

private lemma ball_geom_of_subset_pred {N n : ℕ} {Γ : Finset BinaryTreeVertex}
    (hΓN : Γ ⊆ ball 2 N) (hNn : N + 1 ≤ n) :
    Γ ⊆ ball 2 n ∧ Disjoint Γ (sphere 2 n) ∧ boundaryNeighbors 2 Γ ⊆ ball 2 n := by
  have hΓ : Γ ⊆ ball 2 n := hΓN.trans (ball_mono (by omega))
  have hDisj : Disjoint Γ (sphere 2 n) := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    have h1 := mem_ball_iff.mp (hΓN hx)
    have h2 := mem_sphere_iff.mp hxs
    omega
  have hBdry : boundaryNeighbors 2 Γ ⊆ ball 2 n := by
    intro y hy
    rcases mem_boundaryNeighbors_iff.mp hy with ⟨_, x, hx, hnn | h1l⟩
    · exact ball_mono hNn (isNearestNeighbor_mem_ball_succ (hΓN hx) hnn)
    · exact ball_mono (by omega) (isOneLevelSecondNeighbor_mem_ball (hΓN hx) h1l)
  exact ⟨hΓ, hDisj, hBdry⟩

private lemma subtreeWeight_patchBallCfg (J J₁ : ℝ) (h : SOSState → ℝ) {N n : ℕ}
    {Γ : Finset BinaryTreeVertex} (hΓN : Γ ⊆ ball 2 N) (hNn : N + 1 ≤ n)
    (τ : Γ → SOSState) (σ : ball 2 n → SOSState) :
    subtreeWeight 1 J J₁ h n (patchBallCfg τ σ) =
      Real.exp (-(1 * fullConditionalHamiltonian 2 J J₁ Γ τ (extendZero (ball 2 n) σ))) *
        outerSubtreeWeight J J₁ h n Γ σ := by
  obtain ⟨hΓ, hDisj, hBdry⟩ := ball_geom_of_subset_pred hΓN hNn
  rw [subtreeWeight_eq_subtreeBoltzmann, subtreeBoltzmann_def,
    ← outerSubtreeWeight_patchBallCfg hDisj τ σ]
  let ext : BinaryTreeVertex → SOSState := extendZero (ball 2 n) (patchBallCfg τ σ)
  let extOut : BinaryTreeVertex → SOSState := extendZero (ball 2 n) σ
  have hext_in : ∀ x, (hx : x ∈ Γ) → ext x = τ ⟨x, hx⟩ := fun x hx ↦ by
    simp [ext, extendZero_of_mem _ (hΓ hx), patchBallCfg, hx]
  have hext_out : ∀ x, x ∉ Γ → ext x = extOut x := fun x hx ↦ by
    by_cases hxn : x ∈ ball 2 n
    · simp [ext, extOut, extendZero_of_mem _ hxn, patchBallCfg, hx]
    · simp [ext, extOut, extendZero_def, hxn]
  let F1 : BinaryTreeVertex → BinaryTreeVertex → ℝ :=
    fun u v ↦ if IsNearestNeighbor 2 u v then spinDiff (ext u) (ext v) else 0
  let F2 : BinaryTreeVertex → BinaryTreeVertex → ℝ :=
    fun u v ↦ if IsOneLevelSecondNeighbor 2 u v then spinDiff (ext u) (ext v) else 0
  have hF1_symm : ∀ u v, F1 u v = F1 v u := fun u v ↦ by
    simp only [F1, isNearestNeighbor_comm, spinDiff_comm]
  have hF2_symm : ∀ u v, F2 u v = F2 v u := fun u v ↦ by
    simp only [F2, isOneLevelSecondNeighbor_comm, spinDiff_comm]
  have hS1 := sum_prod_split_subset (ball 2 n) Γ hΓ F1 hF1_symm
  have hS2 := sum_prod_split_subset (ball 2 n) Γ hΓ F2 hF2_symm
  have hF1_cross :
      (∑ x ∈ Γ, ∑ y ∈ ball 2 n \ Γ, F1 x y) =
        ∑ x ∈ Γ, ∑ y ∈ (finsetNeighbors x).filter (fun y ↦ y ∉ Γ),
          spinDiff (if hx : x ∈ Γ then τ ⟨x, hx⟩ else 0) (extOut y) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum1 :
        (∑ y ∈ ball 2 n \ Γ, F1 x y) =
          ∑ y ∈ (ball 2 n \ Γ).filter (fun y ↦ IsNearestNeighbor 2 x y),
            spinDiff (ext x) (ext y) := by
      simp [F1, Finset.sum_filter]
    have hflt :
        (ball 2 n \ Γ).filter (fun y ↦ IsNearestNeighbor 2 x y) =
          (finsetNeighbors x).filter (fun y ↦ y ∉ Γ) := by
      ext y
      simp only [mem_filter, Finset.mem_sdiff, mem_finsetNeighbors_iff]
      constructor
      · rintro ⟨⟨_, hyΓ⟩, hnn⟩
        exact ⟨hnn, hyΓ⟩
      · rintro ⟨hnn, hyΓ⟩
        have hyB : y ∈ ball 2 n :=
          hBdry (mem_boundaryNeighbors_iff.mpr ⟨hyΓ, x, hx, Or.inl hnn⟩)
        exact ⟨⟨hyB, hyΓ⟩, hnn⟩
    rw [hsum1, hflt]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [mem_filter] at hy
    rw [hext_in x hx, hext_out y hy.2]
    simp [hx]
  have hF2_cross :
      (∑ x ∈ Γ, ∑ y ∈ ball 2 n \ Γ, F2 x y) =
        ∑ x ∈ Γ, ∑ y ∈ (finsetOneLevelNeighbors 2 x).filter (fun y ↦ y ∉ Γ),
          spinDiff (if hx : x ∈ Γ then τ ⟨x, hx⟩ else 0) (extOut y) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum2 :
        (∑ y ∈ ball 2 n \ Γ, F2 x y) =
          ∑ y ∈ (ball 2 n \ Γ).filter (fun y ↦ IsOneLevelSecondNeighbor 2 x y),
            spinDiff (ext x) (ext y) := by
      simp [F2, Finset.sum_filter]
    have hflt :
        (ball 2 n \ Γ).filter (fun y ↦ IsOneLevelSecondNeighbor 2 x y) =
          (finsetOneLevelNeighbors 2 x).filter (fun y ↦ y ∉ Γ) := by
      ext y
      simp only [mem_filter, Finset.mem_sdiff, mem_finsetOneLevelNeighbors_iff]
      constructor
      · rintro ⟨⟨_, hyΓ⟩, h1l⟩
        exact ⟨h1l, hyΓ⟩
      · rintro ⟨h1l, hyΓ⟩
        have hyB : y ∈ ball 2 n :=
          hBdry (mem_boundaryNeighbors_iff.mpr ⟨hyΓ, x, hx, Or.inr h1l⟩)
        exact ⟨⟨hyB, hyΓ⟩, h1l⟩
    rw [hsum2, hflt]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [mem_filter] at hy
    rw [hext_in x hx, hext_out y hy.2]
    simp [hx]
  have hF1_in :
      (∑ p ∈ Γ ×ˢ Γ, F1 p.1 p.2) =
        ∑ p ∈ Γ ×ˢ Γ with IsNearestNeighbor 2 p.1 p.2,
          spinDiff (if hx : p.1 ∈ Γ then τ ⟨p.1, hx⟩ else 0)
            (if hy : p.2 ∈ Γ then τ ⟨p.2, hy⟩ else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [mem_product] at hp
    by_cases hnn : IsNearestNeighbor 2 p.1 p.2
    · simp [F1, hnn, hext_in p.1 hp.1, hext_in p.2 hp.2, hp.1, hp.2]
    · simp [F1, hnn]
  have hF2_in :
      (∑ p ∈ Γ ×ˢ Γ, F2 p.1 p.2) =
        ∑ p ∈ Γ ×ˢ Γ with IsOneLevelSecondNeighbor 2 p.1 p.2,
          spinDiff (if hx : p.1 ∈ Γ then τ ⟨p.1, hx⟩ else 0)
            (if hy : p.2 ∈ Γ then τ ⟨p.2, hy⟩ else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [mem_product] at hp
    by_cases h1l : IsOneLevelSecondNeighbor 2 p.1 p.2
    · simp [F2, h1l, hext_in p.1 hp.1, hext_in p.2 hp.2, hp.1, hp.2]
    · simp [F2, h1l]
  have hF1_ball :
      (∑ p ∈ ball 2 n ×ˢ ball 2 n with IsNearestNeighbor 2 p.1 p.2,
        spinDiff (if hx : p.1 ∈ ball 2 n then patchBallCfg τ σ ⟨p.1, hx⟩ else 0)
          (if hy : p.2 ∈ ball 2 n then patchBallCfg τ σ ⟨p.2, hy⟩ else 0)) =
        ∑ p ∈ ball 2 n ×ˢ ball 2 n, F1 p.1 p.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hnn : IsNearestNeighbor 2 p.1 p.2
    · simp [F1, hnn, ext, extendZero_def]
    · simp [F1, hnn]
  have hF2_ball :
      (∑ p ∈ ball 2 n ×ˢ ball 2 n with IsOneLevelSecondNeighbor 2 p.1 p.2,
        spinDiff (if hx : p.1 ∈ ball 2 n then patchBallCfg τ σ ⟨p.1, hx⟩ else 0)
          (if hy : p.2 ∈ ball 2 n then patchBallCfg τ σ ⟨p.2, hy⟩ else 0)) =
        ∑ p ∈ ball 2 n ×ˢ ball 2 n, F2 p.1 p.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1l : IsOneLevelSecondNeighbor 2 p.1 p.2
    · simp [F2, h1l, ext, extendZero_def]
    · simp [F2, h1l]
  have hF1_out :
      (∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ), F1 p.1 p.2) =
        ∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsNearestNeighbor 2 p.1 p.2,
          spinDiff (ext p.1) (ext p.2) := by
    rw [Finset.sum_filter]
  have hF2_out :
      (∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ), F2 p.1 p.2) =
        ∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsOneLevelSecondNeighbor 2 p.1 p.2,
          spinDiff (ext p.1) (ext p.2) := by
    rw [Finset.sum_filter]
  have hH_split :
      internalHamiltonian 2 J J₁ (ball 2 n) (patchBallCfg τ σ) =
        fullConditionalHamiltonian 2 J J₁ Γ τ extOut +
          (-(J / 2) * (∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsNearestNeighbor 2 p.1 p.2,
              spinDiff (ext p.1) (ext p.2)) -
            (J₁ / 2) *
              (∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsOneLevelSecondNeighbor 2 p.1 p.2,
                spinDiff (ext p.1) (ext p.2))) := by
    rw [internalHamiltonian_def, fullConditionalHamiltonian_eq_internalHamiltonian_sub,
      internalHamiltonian_def]
    dsimp only
    rw [hF1_ball, hF2_ball, hS1, hS2, hF1_in, hF2_in, hF1_cross, hF2_cross, hF1_out, hF2_out]
    ring
  rw [hH_split, outerSubtreeWeight]
  have hexp :
      Real.exp (-(1 * (fullConditionalHamiltonian 2 J J₁ Γ τ extOut +
          (-(J / 2) * (∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsNearestNeighbor 2 p.1 p.2,
              spinDiff (ext p.1) (ext p.2)) -
            (J₁ / 2) *
              (∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsOneLevelSecondNeighbor 2 p.1 p.2,
                spinDiff (ext p.1) (ext p.2)))))) =
        Real.exp (-(1 * fullConditionalHamiltonian 2 J J₁ Γ τ extOut)) *
          Real.exp (-(1 * (-(J / 2) *
              (∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsNearestNeighbor 2 p.1 p.2,
                spinDiff (ext p.1) (ext p.2)) -
              (J₁ / 2) *
                (∑ p ∈ (ball 2 n \ Γ) ×ˢ (ball 2 n \ Γ) with IsOneLevelSecondNeighbor 2 p.1 p.2,
                  spinDiff (ext p.1) (ext p.2))))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp, mul_assoc]

/-- Exact finite-volume `Γ`-DLR compatibility of `weightsApproxMeasure` on `ball 2 n` whenever
`Γ ⊆ ball 2 N` and `N + 1 ≤ n`. -/
theorem weightsApproxMeasure_dlr_of_subset {θ θ₁ : ℝ} {h : SOSState → ℝ} (hh : ∀ i, 0 < h i)
    {Γ : Finset BinaryTreeVertex} {N n : ℕ} (hΓN : Γ ⊆ ball 2 N) (hNn : N + 1 ≤ n)
    (f : C(BinaryTreeVertex → SOSState, ℝ)) :
    ∫ ξ, f ξ ∂(weightsApproxMeasure θ θ₁ h hh n : Measure (BinaryTreeVertex → SOSState)) =
      ∫ ξ, (∫ ξ', f (spliceConfig Γ ξ' ξ)
          ∂(sosVolKernel 1 (Real.log θ) (Real.log θ₁) Γ ξ))
        ∂(weightsApproxMeasure θ θ₁ h hh n : Measure (BinaryTreeVertex → SOSState)) := by
  obtain ⟨hΓ, hDisj, _⟩ := ball_geom_of_subset_pred hΓN hNn
  let fb := BoundedContinuousFunction.mkOfCompact f
  have hM : ∀ ξ, |f ξ| ≤ ‖fb‖ := fun ξ ↦ by
    simpa [fb, Real.norm_eq_abs] using fb.norm_coe_le_norm ξ
  let g : (BinaryTreeVertex → SOSState) → ℝ :=
    fun ξ ↦ ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(sosVolKernel 1 (Real.log θ) (Real.log θ₁) Γ ξ)
  have hg_cont : Continuous g := isFellerVolKernel_sosVolKernel 1 (Real.log θ) (Real.log θ₁) Γ f
  let gb := BoundedContinuousFunction.mkOfCompact (⟨g, hg_cont⟩ : C(BinaryTreeVertex → SOSState, ℝ))
  have hMg : ∀ ξ, |g ξ| ≤ ‖gb‖ := fun ξ ↦ by
    simpa [gb, Real.norm_eq_abs] using gb.norm_coe_le_norm ξ
  rw [integral_weightsApproxMeasure hh n f.continuous.measurable hM,
    integral_weightsApproxMeasure hh n hg_cont.measurable hMg]
  have hker :
      ∀ σ : ball 2 n → SOSState,
        g (extendZero (ball 2 n) σ) =
          ∑ τ : Γ → SOSState,
            fullFiniteVolumeGibbsProb 2 1 (Real.log θ) (Real.log θ₁) Γ
                (extendZero (ball 2 n) σ) τ *
              f (spliceConfig Γ (extendZero Γ τ) (extendZero (ball 2 n) σ)) := fun σ ↦
    integral_sosVolKernel 1 (Real.log θ) (Real.log θ₁) Γ (extendZero (ball 2 n) σ)
      f.continuous.measurable
  simp_rw [hker, Finset.mul_sum]
  let swapCfg : (ball 2 n → SOSState) × (Γ → SOSState) → (ball 2 n → SOSState) × (Γ → SOSState) :=
    fun p ↦ (patchBallCfg p.2 p.1, restrictToFinset hΓ p.1)
  have hswap_invol : Function.Involutive swapCfg := by
    rintro ⟨σ, τ⟩
    ext1
    · funext ⟨x, hx⟩
      by_cases hxΓ : x ∈ Γ <;> simp [swapCfg, patchBallCfg, restrictToFinset, hxΓ]
    · funext ⟨x, hx⟩
      simp [swapCfg, patchBallCfg, restrictToFinset, hx]
  have hbij :
      (∑ p : (ball 2 n → SOSState) × (Γ → SOSState),
        weightsGibbsPMF θ θ₁ h n p.1 *
          fullFiniteVolumeGibbsProb 2 1 (Real.log θ) (Real.log θ₁) Γ
            (extendZero (ball 2 n) p.1) p.2 *
          f (spliceConfig Γ (extendZero Γ p.2) (extendZero (ball 2 n) p.1))) =
        ∑ q : (ball 2 n → SOSState) × (Γ → SOSState),
          weightsGibbsPMF θ θ₁ h n q.1 *
            fullFiniteVolumeGibbsProb 2 1 (Real.log θ) (Real.log θ₁) Γ
              (extendZero (ball 2 n) q.1) q.2 *
            f (extendZero (ball 2 n) q.1) := by
    refine Fintype.sum_bijective swapCfg hswap_invol.bijective _ _ fun p ↦ ?_
    rcases p with ⟨σ, τ⟩
    dsimp only [swapCfg]
    have hext_splice :
        spliceConfig Γ (extendZero Γ τ) (extendZero (ball 2 n) σ) =
          extendZero (ball 2 n) (patchBallCfg τ σ) :=
      (extendZero_patchBallCfg hΓ τ σ).symm
    have hσ_eq : patchBallCfg (restrictToFinset hΓ σ) (patchBallCfg τ σ) = σ := by
      funext ⟨x, hx⟩
      by_cases hxΓ : x ∈ Γ <;> simp [patchBallCfg, restrictToFinset, hxΓ]
    have hout_eq :
        ∀ y, y ∉ Γ → extendZero (ball 2 n) σ y = extendZero (ball 2 n) (patchBallCfg τ σ) y := by
      intro y hy
      by_cases hyn : y ∈ ball 2 n
      · simp [extendZero_of_mem _ hyn, patchBallCfg, hy]
      · simp [extendZero_def, hyn]
    have hZ_eq :
        fullPartitionFunction 2 1 (Real.log θ) (Real.log θ₁) Γ (extendZero (ball 2 n) σ) =
          fullPartitionFunction 2 1 (Real.log θ) (Real.log θ₁) Γ
            (extendZero (ball 2 n) (patchBallCfg τ σ)) := by
      simp only [fullPartitionFunction_def]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [fullConditionalHamiltonian_congr_outside (Real.log θ) (Real.log θ₁) ρ hout_eq]
    have hH_τ :
        fullConditionalHamiltonian 2 (Real.log θ) (Real.log θ₁) Γ τ (extendZero (ball 2 n) σ) =
          fullConditionalHamiltonian 2 (Real.log θ) (Real.log θ₁) Γ τ
            (extendZero (ball 2 n) (patchBallCfg τ σ)) :=
      fullConditionalHamiltonian_congr_outside (Real.log θ) (Real.log θ₁) τ hout_eq
    have hW1 :
        subtreeWeight 1 (Real.log θ) (Real.log θ₁) h n σ =
          Real.exp (-(1 * fullConditionalHamiltonian 2 (Real.log θ) (Real.log θ₁) Γ
              (restrictToFinset hΓ σ) (extendZero (ball 2 n) (patchBallCfg τ σ)))) *
            outerSubtreeWeight (Real.log θ) (Real.log θ₁) h n Γ (patchBallCfg τ σ) := by
      conv_lhs => rw [← hσ_eq]
      exact subtreeWeight_patchBallCfg (Real.log θ) (Real.log θ₁) h
        hΓN hNn (restrictToFinset hΓ σ) (patchBallCfg τ σ)
    have hW2 :
        subtreeWeight 1 (Real.log θ) (Real.log θ₁) h n (patchBallCfg τ σ) =
          Real.exp (-(1 * fullConditionalHamiltonian 2 (Real.log θ) (Real.log θ₁) Γ τ
              (extendZero (ball 2 n) (patchBallCfg τ σ)))) *
            outerSubtreeWeight (Real.log θ) (Real.log θ₁) h n Γ (patchBallCfg τ σ) := by
      rw [outerSubtreeWeight_patchBallCfg hDisj τ σ, ← hH_τ]
      exact subtreeWeight_patchBallCfg (Real.log θ) (Real.log θ₁) h hΓN hNn τ σ
    rw [hext_splice, mul_assoc, mul_assoc]
    simp only [weightsGibbsPMF_def, fullFiniteVolumeGibbsProb_def]
    rw [hW1, hW2, hZ_eq, hH_τ]
    ring
  simp_rw [← mul_assoc]
  have hL :
      (∑ σ : ball 2 n → SOSState, ∑ τ : Γ → SOSState,
        weightsGibbsPMF θ θ₁ h n σ *
          fullFiniteVolumeGibbsProb 2 1 (Real.log θ) (Real.log θ₁) Γ
            (extendZero (ball 2 n) σ) τ *
          f (spliceConfig Γ (extendZero Γ τ) (extendZero (ball 2 n) σ))) =
        ∑ p : (ball 2 n → SOSState) × (Γ → SOSState),
          weightsGibbsPMF θ θ₁ h n p.1 *
            fullFiniteVolumeGibbsProb 2 1 (Real.log θ) (Real.log θ₁) Γ
              (extendZero (ball 2 n) p.1) p.2 *
            f (spliceConfig Γ (extendZero Γ p.2) (extendZero (ball 2 n) p.1)) :=
    (Fintype.sum_prod_type (fun p : (ball 2 n → SOSState) × (Γ → SOSState) ↦
      weightsGibbsPMF θ θ₁ h n p.1 *
        fullFiniteVolumeGibbsProb 2 1 (Real.log θ) (Real.log θ₁) Γ
          (extendZero (ball 2 n) p.1) p.2 *
        f (spliceConfig Γ (extendZero Γ p.2) (extendZero (ball 2 n) p.1)))).symm
  have hR :
      (∑ σ : ball 2 n → SOSState, ∑ τ : Γ → SOSState,
        weightsGibbsPMF θ θ₁ h n σ *
          fullFiniteVolumeGibbsProb 2 1 (Real.log θ) (Real.log θ₁) Γ
            (extendZero (ball 2 n) σ) τ *
          f (extendZero (ball 2 n) σ)) =
        ∑ q : (ball 2 n → SOSState) × (Γ → SOSState),
          weightsGibbsPMF θ θ₁ h n q.1 *
            fullFiniteVolumeGibbsProb 2 1 (Real.log θ) (Real.log θ₁) Γ
              (extendZero (ball 2 n) q.1) q.2 *
            f (extendZero (ball 2 n) q.1) :=
    (Fintype.sum_prod_type (fun q : (ball 2 n → SOSState) × (Γ → SOSState) ↦
      weightsGibbsPMF θ θ₁ h n q.1 *
        fullFiniteVolumeGibbsProb 2 1 (Real.log θ) (Real.log θ₁) Γ
          (extendZero (ball 2 n) q.1) q.2 *
        f (extendZero (ball 2 n) q.1))).symm
  rw [hL, hbij, ← hR]
  symm
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  calc
    (∑ τ : Γ → SOSState,
        weightsGibbsPMF θ θ₁ h n σ *
          fullFiniteVolumeGibbsProb 2 1 (Real.log θ) (Real.log θ₁) Γ
            (extendZero (ball 2 n) σ) τ *
          f (extendZero (ball 2 n) σ))
      = weightsGibbsPMF θ θ₁ h n σ * f (extendZero (ball 2 n) σ) *
          ∑ τ : Γ → SOSState,
            fullFiniteVolumeGibbsProb 2 1 (Real.log θ) (Real.log θ₁) Γ
              (extendZero (ball 2 n) σ) τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ by ring
    _ = weightsGibbsPMF θ θ₁ h n σ * f (extendZero (ball 2 n) σ) := by
        rw [sum_fullFiniteVolumeGibbsProb_eq_one, mul_one]

/-- Exact finite-volume `Γ`-DLR compatibility of `boundaryLawApproxMeasure` on `ball 2 n` whenever
`Γ ⊆ ball 2 N` and `N + 1 ≤ n`. -/
theorem boundaryLawApproxMeasure_dlr_of_subset {θ θ₁ u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {Γ : Finset BinaryTreeVertex} {N n : ℕ} (hΓN : Γ ⊆ ball 2 N) (hNn : N + 1 ≤ n)
    (f : C(BinaryTreeVertex → SOSState, ℝ)) :
    ∫ ξ, f ξ ∂(boundaryLawApproxMeasure θ θ₁ u v hu hv n : Measure (BinaryTreeVertex → SOSState)) =
      ∫ ξ, (∫ ξ', f (spliceConfig Γ ξ' ξ)
          ∂(sosVolKernel 1 (Real.log θ) (Real.log θ₁) Γ ξ))
        ∂(boundaryLawApproxMeasure θ θ₁ u v hu hv n : Measure (BinaryTreeVertex → SOSState)) :=
  weightsApproxMeasure_dlr_of_subset (boundaryLawWeights_pos hu hv) hΓN hNn f

/-- Single-site root spin event `{ξ | ξ (cayleyRoot 2) = i}`. -/
def rootSpinEvent (i : SOSState) : Set (BinaryTreeVertex → SOSState) :=
  {ξ | ξ (cayleyRoot 2) = i}

theorem rootSpinEvent_eq_ballCylinder (i : SOSState) :
    rootSpinEvent i = ballCylinder 0 (fun _ ↦ i) := by
  ext ξ
  simp only [rootSpinEvent, Set.mem_ofPred_eq, mem_ballCylinder_iff]
  constructor
  · intro h ⟨x, hx⟩
    rw [mem_ball_iff, Nat.le_zero] at hx
    cases x with
    | nil => exact h
    | cons _ _ => simp [vertexDepth_def] at hx
  · intro h
    exact h ⟨cayleyRoot 2, root_mem_ball 2 0⟩

theorem isClopen_rootSpinEvent (i : SOSState) : IsClopen (rootSpinEvent i) := by
  rw [rootSpinEvent_eq_ballCylinder]
  exact isClopen_ballCylinder 0 (fun _ ↦ i)

/-- Infinite-volume DLR Gibbs measure existence (Section 3, eq. `\eqref{eq6}`): every positive
fixed point `(u, v)` of `treeRecursionMap θ θ₁` induces an infinite-volume `ProbabilityMeasure` on
`BinaryTreeVertex → SOSState` satisfying `IsVolDLRCompatible (sosVolKernel 1 (log θ) (log θ₁))`,
with exact ball-cylinder marginals `boundaryLawGibbsPMF θ θ₁ u v m` and root spin-probability
ratios `(μ(σ(x⁰)=1)/μ(σ(x⁰)=0), μ(σ(x⁰)=2)/μ(σ(x⁰)=0)) = (u, v)`. -/
theorem exists_boundaryLawInfiniteGibbsMeasure {θ θ₁ u v : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hu : 0 < u) (hv : 0 < v) (hfix : Function.IsFixedPt (treeRecursionMap θ θ₁) (u, v)) :
    ∃ μ : ProbabilityMeasure (BinaryTreeVertex → SOSState),
      IsVolDLRCompatible (sosVolKernel 1 (Real.log θ) (Real.log θ₁))
        (μ : Measure (BinaryTreeVertex → SOSState)) ∧
      (∀ (m : ℕ) (τ : ball 2 m → SOSState),
        (μ : Measure (BinaryTreeVertex → SOSState)).real (ballCylinder m τ) =
          boundaryLawGibbsPMF θ θ₁ u v m τ) ∧
      ((μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 1) /
          (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = u) ∧
      ((μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 2) /
          (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = v) := by
  let μs := boundaryLawApproxMeasure θ θ₁ u v hu hv
  have hcompat :
      ∀ Γ : Finset BinaryTreeVertex, ∀ᶠ n in atTop, ∀ (f : C(BinaryTreeVertex → SOSState, ℝ)),
        ∫ ξ, f ξ ∂(μs n : Measure (BinaryTreeVertex → SOSState)) =
          ∫ ξ, (∫ ξ', f (spliceConfig Γ ξ' ξ)
              ∂(sosVolKernel 1 (Real.log θ) (Real.log θ₁) Γ ξ))
            ∂(μs n : Measure (BinaryTreeVertex → SOSState)) := by
    intro Γ
    obtain ⟨N, hΓN⟩ := exists_subset_ball (k := 2) Γ
    refine eventually_atTop.mpr ⟨N + 1, fun n hn f ↦ ?_⟩
    exact boundaryLawApproxMeasure_dlr_of_subset hu hv hΓN hn f
  obtain ⟨μ, hclus, hDLR⟩ :=
    exists_isVolDLRCompatible_and_mapClusterPt
      (isFellerVolKernel_sosVolKernel 1 (Real.log θ) (Real.log θ₁)) μs hcompat
  have hcyl :
      ∀ (m : ℕ) (τ : ball 2 m → SOSState),
        (μ : Measure (BinaryTreeVertex → SOSState)).real (ballCylinder m τ) =
          boundaryLawGibbsPMF θ θ₁ u v m τ := by
    intro m τ
    have hcl := isClopen_ballCylinder m τ
    have hev :
        ∀ᶠ n in atTop,
          (μs n : Measure (BinaryTreeVertex → SOSState)).real (ballCylinder m τ) =
            boundaryLawGibbsPMF θ θ₁ u v m τ :=
      eventually_atTop.mpr ⟨m, fun n hn ↦
        measureReal_ballCylinder_boundaryLawApproxMeasure hθ hθ₁ hu hv hfix hn τ⟩
    exact le_antisymm
      (clusterPt_measureReal_le_of_isClopen hclus hcl (hev.mono fun _ h ↦ h.le))
      (le_clusterPt_measureReal_of_isClopen hclus hcl (hev.mono fun _ h ↦ h.ge))
  have hroot :
      ∀ i : SOSState,
        (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent i) =
          boundaryLawWeights u v i / (1 + u + v) := by
    intro i
    have hri : rootSpin (fun _ : ball 2 0 ↦ i) = i := rfl
    rw [rootSpinEvent_eq_ballCylinder, hcyl 0 (fun _ ↦ i), boundaryLawGibbsPMF_def,
      subtreeWeight_zero, totalBallPartitionFunction_eq_sum_rootPartitionFunction, hri]
    simp [rootPartitionFunction_zero, boundaryLawWeights_zero,
      boundaryLawWeights_one, boundaryLawWeights_two, add_assoc]
  have hden_ne : (1 + u + v) ≠ 0 := by positivity
  have h0 : (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) =
      1 / (1 + u + v) := by
    simpa [boundaryLawWeights_zero] using hroot 0
  have h1 : (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 1) =
      u / (1 + u + v) := by
    simpa [boundaryLawWeights_one] using hroot 1
  have h2 : (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 2) =
      v / (1 + u + v) := by
    simpa [boundaryLawWeights_two] using hroot 2
  refine ⟨μ, hDLR, hcyl, ?_, ?_⟩
  · rw [h1, h0]
    field_simp [hden_ne]
  · rw [h2, h0]
    field_simp [hden_ne]

/-- Distinct positive fixed points `(u, v) ≠ (u', v')` of `treeRecursionMap θ θ₁` yield distinct
infinite-volume DLR Gibbs probability measures, already separated by their root spin-probability
ratios. -/
theorem boundaryLawInfiniteGibbs_ne_of_ne {u v u' v' : ℝ}
    {μ μ' : ProbabilityMeasure (BinaryTreeVertex → SOSState)}
    (hu₁ : (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 1) /
      (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = u)
    (hv₁ : (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 2) /
      (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = v)
    (hu₂ : (μ' : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 1) /
      (μ' : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = u')
    (hv₂ : (μ' : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 2) /
      (μ' : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = v')
    (hne : (u, v) ≠ (u', v')) :
    μ ≠ μ' := by
  intro h
  subst h
  exact hne (Prod.ext (hu₁.symm.trans hu₂) (hv₁.symm.trans hv₂))

/-- Convergence of finite-volume root ratios `(u_n, v_n)` implies that the limit `(u, v)` is a
fixed point of `treeRecursionMap` (Section 3, eq. `\eqref{eq6}`). -/
theorem tendsto_rootRatio_implies_fixedPt (β J J₁ u v : ℝ) {h : SOSState → ℝ}
    (hh : ∀ i, 0 < h i)
    (hu : Tendsto (rootRatioU β J J₁ h) atTop (𝓝 u))
    (hv : Tendsto (rootRatioV β J J₁ h) atTop (𝓝 v)) :
    Function.IsFixedPt (treeRecursionMap (Real.exp (β * J)) (Real.exp (β * J₁))) (u, v) := by
  let θ := Real.exp (β * J)
  let θ₁ := Real.exp (β * J₁)
  have hθ : 0 < θ := Real.exp_pos _
  have hθ₁ : 0 < θ₁ := Real.exp_pos _
  have hu_nonneg : 0 ≤ u := ge_of_tendsto hu (Eventually.of_forall fun n ↦ by
    rw [rootRatioU_def]
    exact div_nonneg (rootPartitionFunction_pos β J J₁ hh n 1).le
      (rootPartitionFunction_pos β J J₁ hh n 0).le)
  have hv_nonneg : 0 ≤ v := ge_of_tendsto hv (Eventually.of_forall fun n ↦ by
    rw [rootRatioV_def]
    exact div_nonneg (rootPartitionFunction_pos β J J₁ hh n 2).le
      (rootPartitionFunction_pos β J J₁ hh n 0).le)
  have hden_pos : 0 < 1 + 2 * θ * θ₁ * u + 2 * θ ^ 2 * θ₁ ^ 2 * v +
      θ ^ 2 * u ^ 2 + 2 * θ ^ 3 * θ₁ * u * v + θ ^ 4 * v ^ 2 := by positivity
  have hcont : ContinuousAt (treeRecursionMap θ θ₁) (u, v) := by
    have hfun :
        treeRecursionMap θ θ₁ = fun p : ℝ × ℝ ↦
          ((θ ^ 2 + 2 * θ * θ₁ * p.1 + 2 * θ ^ 2 * θ₁ ^ 2 * p.2 +
              p.1 ^ 2 + 2 * θ * θ₁ * p.1 * p.2 + θ ^ 2 * p.2 ^ 2) /
            (1 + 2 * θ * θ₁ * p.1 + 2 * θ ^ 2 * θ₁ ^ 2 * p.2 +
              θ ^ 2 * p.1 ^ 2 + 2 * θ ^ 3 * θ₁ * p.1 * p.2 + θ ^ 4 * p.2 ^ 2),
           (θ ^ 4 + 2 * θ ^ 3 * θ₁ * p.1 + 2 * θ ^ 2 * θ₁ ^ 2 * p.2 +
              θ ^ 2 * p.1 ^ 2 + 2 * θ * θ₁ * p.1 * p.2 + p.2 ^ 2) /
            (1 + 2 * θ * θ₁ * p.1 + 2 * θ ^ 2 * θ₁ ^ 2 * p.2 +
              θ ^ 2 * p.1 ^ 2 + 2 * θ ^ 3 * θ₁ * p.1 * p.2 + θ ^ 4 * p.2 ^ 2)) := by
      ext1 p
      exact treeRecursionMap_def θ θ₁ p.1 p.2
    rw [hfun]
    have hc1 : Continuous fun p : ℝ × ℝ ↦
        θ ^ 2 + 2 * θ * θ₁ * p.1 + 2 * θ ^ 2 * θ₁ ^ 2 * p.2 +
          p.1 ^ 2 + 2 * θ * θ₁ * p.1 * p.2 + θ ^ 2 * p.2 ^ 2 := by fun_prop
    have hc2 : Continuous fun p : ℝ × ℝ ↦
        θ ^ 4 + 2 * θ ^ 3 * θ₁ * p.1 + 2 * θ ^ 2 * θ₁ ^ 2 * p.2 +
          θ ^ 2 * p.1 ^ 2 + 2 * θ * θ₁ * p.1 * p.2 + p.2 ^ 2 := by fun_prop
    have hcd : Continuous fun p : ℝ × ℝ ↦
        1 + 2 * θ * θ₁ * p.1 + 2 * θ ^ 2 * θ₁ ^ 2 * p.2 +
          θ ^ 2 * p.1 ^ 2 + 2 * θ ^ 3 * θ₁ * p.1 * p.2 + θ ^ 4 * p.2 ^ 2 := by fun_prop
    exact (hc1.continuousAt.div hcd.continuousAt hden_pos.ne').prodMk
      (hc2.continuousAt.div hcd.continuousAt hden_pos.ne')
  have hpair : Tendsto (fun n ↦ (rootRatioU β J J₁ h n, rootRatioV β J J₁ h n)) atTop (𝓝 (u, v)) :=
    hu.prodMk_nhds hv
  have hshift :
      Tendsto (fun n ↦ (rootRatioU β J J₁ h (n + 1), rootRatioV β J J₁ h (n + 1)))
        atTop (𝓝 (u, v)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hpair
  have hmap :
      Tendsto (fun n ↦ (rootRatioU β J J₁ h (n + 1), rootRatioV β J J₁ h (n + 1)))
        atTop (𝓝 (treeRecursionMap θ θ₁ (u, v))) := by
    have heq :
        (fun n ↦ (rootRatioU β J J₁ h (n + 1), rootRatioV β J J₁ h (n + 1))) =
          fun n ↦ treeRecursionMap θ θ₁ (rootRatioU β J J₁ h n, rootRatioV β J J₁ h n) := by
      ext1 n
      exact rootRatio_succ_eq_treeRecursionMap β J J₁ hh n
    rw [heq]
    exact hcont.tendsto.comp hpair
  exact tendsto_nhds_unique hmap hshift

end

end InfiniteVolumeGibbs

end Papers.arxiv_2307_02235
