module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youcheng Niu, Jinming Xu, Ying Sun, Yan
   Huang, Li Chai, "Distributed Stochastic Bilevel Optimization: Improved Complexity and
   Heterogeneity Analysis", arXiv:2312.14690, https://arxiv.org/abs/2312.14690. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.DoublyStochasticMatrix

/-!
# Personalized Distributed Stochastic Bilevel Optimization Problem Setup

This module defines the multi-agent network model, personalized inner-level and global outer-level
bilevel objectives, first- and second-order differential operators, inner-level optimal solution
mappings, hypergradients, problem assumptions (`AssNetwork`, `AssOutlevel`, `AssInnerlevel`,
`AssHeterogeneity`), and fundamental spectral and Hessian contraction properties for `LoPA`
(`arXiv:2312.14690`).

## Main declarations

* `nodeAvg`, `consensusMix`: multi-agent average and doubly stochastic mixing operators.
* `AssNetwork`, `AssOutlevel`, `AssInnerlevel`, `AssHeterogeneity`: standing assumptions for
  personalized distributed bilevel optimization.
* `outerGradX`, `outerGradTheta`, `innerGradTheta`, `innerHessThetaTheta`, `innerHessXTheta`:
  partial gradients, Hessians, and mixed Jacobians of the outer- and inner-level objectives.
* `thetaStar`, `innerHessInv`, `innerHessInvVec`, `vStar`, `surrogateHypergrad`,
  `localObjective`, `localHypergrad`, `globalObjective`, `globalHypergrad`: exact implicit
  inner-level minimizers and hypergradients.
* `norm_sub_smul_innerHessThetaTheta_le`: Hessian-gradient step contraction for
  `0 ≤ λ ≤ 2 / (μg + Lgθ)`.
-/

@[expose] public section

open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_14690

private lemma hasFDerivAt_gradient_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {x : E} (h : DifferentiableAt ℝ φ x) :
    HasFDerivAt φ (innerSL ℝ (gradient φ x)) x := by
  have hf := h.hasFDerivAt
  have heq : innerSL ℝ (gradient φ x) = fderiv ℝ φ x := by
    ext y
    change ⟪gradient φ x, y⟫_ℝ = fderiv ℝ φ x y
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rwa [heq]

/-! ### Multi-node averaging and doubly stochastic network mixing -/

section NetworkOperators

/-- Multi-node vector space `Fin m → EuclideanSpace ℝ (Fin d)` equipped with the Hilbert `L²` norm
so that `‖u‖ ^ 2 = ∑ i, ‖u i‖ ^ 2`. -/
abbrev NodeVec (m d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))

/-- Node-wise average `x̄ = (1 / m) ∑ i, x i` across `m` agents. -/
def nodeAvg {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : Fin m → E) : E :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, x i

/-- Definitional expansion of `nodeAvg`. -/
theorem nodeAvg_def {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : Fin m → E) :
    nodeAvg x = (m : ℝ)⁻¹ • ∑ i : Fin m, x i := rfl

/-- Node-wise average of a constant family equals that constant when `0 < m`. -/
@[simp]
theorem nodeAvg_const {m : ℕ} (hm : 0 < m) {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : E) :
    nodeAvg (fun _ : Fin m ↦ c) = c := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [nodeAvg_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm0, one_smul]

/-- Additivity of `nodeAvg`. -/
@[simp]
theorem nodeAvg_add {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (x y : Fin m → E) :
    nodeAvg (fun i ↦ x i + y i) = nodeAvg x + nodeAvg y := by
  simp only [nodeAvg_def, Finset.sum_add_distrib, smul_add]

/-- Subtractivity of `nodeAvg`. -/
@[simp]
theorem nodeAvg_sub {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : Fin m → E) :
    nodeAvg (fun i ↦ x i - y i) = nodeAvg x - nodeAvg y := by
  simp only [nodeAvg_def, Finset.sum_sub_distrib, smul_sub]

/-- Real scalar homogeneity of `nodeAvg`. -/
@[simp]
theorem nodeAvg_smul {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : ℝ) (x : Fin m → E) :
    nodeAvg (fun i ↦ c • x i) = c • nodeAvg x := by
  rw [nodeAvg_def, nodeAvg_def, ← Finset.smul_sum, smul_comm]

/-- Doubly stochastic communication mixing operator `(W ⊗ I_d) x`. -/
def consensusMix {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (x : Fin m → E) : Fin m → E :=
  fun i ↦ ∑ j : Fin m, W i j • x j

/-- Definitional expansion of `consensusMix`. -/
theorem consensusMix_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (x : Fin m → E) :
    consensusMix W x = fun i ↦ ∑ j : Fin m, W i j • x j := rfl

/-- Additivity of `consensusMix`. -/
@[simp]
theorem consensusMix_add {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (x y : Fin m → E) :
    consensusMix W (fun i ↦ x i + y i) = fun i ↦ consensusMix W x i + consensusMix W y i := by
  ext i
  simp [consensusMix_def, smul_add, Finset.sum_add_distrib]

/-- Subtractivity of `consensusMix`. -/
@[simp]
theorem consensusMix_sub {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (x y : Fin m → E) :
    consensusMix W (fun i ↦ x i - y i) = fun i ↦ consensusMix W x i - consensusMix W y i := by
  ext i
  simp [consensusMix_def, smul_sub, Finset.sum_sub_distrib]

/-- Real scalar homogeneity of `consensusMix`. -/
@[simp]
theorem consensusMix_smul {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (c : ℝ) (x : Fin m → E) :
    consensusMix W (fun i ↦ c • x i) = fun i ↦ c • consensusMix W x i := by
  ext i
  simp [consensusMix_def, smul_comm (W i _), Finset.smul_sum]

/-- A doubly stochastic matrix preserves constant vectors across all nodes. -/
theorem consensusMix_const {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin m)) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : E) : consensusMix W (fun _ ↦ c) = fun _ ↦ c := by
  ext i
  rw [consensusMix_def]
  simp only [← Finset.sum_smul, sum_row_of_mem_doublyStochastic hW i, one_smul]

/-- Doubly stochastic communication mixing preserves the node-wise average `nodeAvg`. -/
theorem nodeAvg_consensusMix {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin m)) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : Fin m → E) : nodeAvg (consensusMix W x) = nodeAvg x := by
  rw [nodeAvg_def, nodeAvg_def]
  congr 1
  simp only [consensusMix_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hW j, one_smul]

/-- Orthogonality identity `∑ i, ‖x i - c‖^2 = ∑ i, ‖x i - x̄‖^2 + m * ‖x̄ - c‖^2` on real inner
product spaces. -/
theorem sum_norm_sub_eq_sum_norm_sub_nodeAvg {m : ℕ} (hm : 0 < m) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : Fin m → E) (c : E) :
    ∑ i : Fin m, ‖x i - c‖ ^ 2 =
      ∑ i : Fin m, ‖x i - nodeAvg x‖ ^ 2 + (m : ℝ) * ‖nodeAvg x - c‖ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum : ∑ i : Fin m, (x i - nodeAvg x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, nodeAvg_def, smul_smul, mul_inv_cancel₀ hm0, one_smul, sub_self]
  have hcross : ∑ i : Fin m, ⟪x i - nodeAvg x, nodeAvg x - c⟫_ℝ = 0 := by
    rw [← sum_inner, hsum, inner_zero_left]
  calc ∑ i : Fin m, ‖x i - c‖ ^ 2
      = ∑ i : Fin m, ‖(x i - nodeAvg x) + (nodeAvg x - c)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sub_add_sub_cancel]
    _ = ∑ i : Fin m, (‖x i - nodeAvg x‖ ^ 2 + 2 * ⟪x i - nodeAvg x, nodeAvg x - c⟫_ℝ +
          ‖nodeAvg x - c‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ norm_add_sq_real _ _
    _ = (∑ i : Fin m, ‖x i - nodeAvg x‖ ^ 2 +
          2 * ∑ i : Fin m, ⟪x i - nodeAvg x, nodeAvg x - c⟫_ℝ) +
          ∑ _i : Fin m, ‖nodeAvg x - c‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ i : Fin m, ‖x i - nodeAvg x‖ ^ 2 + (m : ℝ) * ‖nodeAvg x - c‖ ^ 2 := by
          rw [hcross, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]

/-- Centering at `nodeAvg` minimizes the sum of squared Euclidean distances:
`∑ i, ‖x i - nodeAvg x‖^2 ≤ ∑ i, ‖x i‖^2`. -/
theorem sum_norm_sub_nodeAvg_sq_le {m : ℕ} (hm : 0 < m) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : Fin m → E) :
    ∑ i : Fin m, ‖x i - nodeAvg x‖ ^ 2 ≤ ∑ i : Fin m, ‖x i‖ ^ 2 := by
  have h := sum_norm_sub_eq_sum_norm_sub_nodeAvg hm x 0
  simp only [sub_zero] at h
  linarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg ‖nodeAvg x‖)]

/-- Pairwise variance identity on real inner product spaces:
`∑ i, ‖x i - nodeAvg x‖^2 = (2 * m)⁻¹ * ∑ i, ∑ j, ‖x j - x i‖^2`. -/
theorem sum_norm_sub_nodeAvg_sq_eq_half_avg_sum {m : ℕ} (hm : 0 < m) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : Fin m → E) :
    ∑ i : Fin m, ‖x i - nodeAvg x‖ ^ 2 =
      (2 * (m : ℝ))⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖x j - x i‖ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum : ∑ i : Fin m, ∑ j : Fin m, ‖x j - x i‖ ^ 2 =
      2 * (m : ℝ) * ∑ i : Fin m, ‖x i - nodeAvg x‖ ^ 2 := by
    calc ∑ i : Fin m, ∑ j : Fin m, ‖x j - x i‖ ^ 2
        = ∑ i : Fin m, (∑ j : Fin m, ‖x j - nodeAvg x‖ ^ 2 +
            (m : ℝ) * ‖nodeAvg x - x i‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact sum_norm_sub_eq_sum_norm_sub_nodeAvg hm x (x i)
      _ = (∑ _i : Fin m, ∑ j : Fin m, ‖x j - nodeAvg x‖ ^ 2) +
            (m : ℝ) * ∑ i : Fin m, ‖x i - nodeAvg x‖ ^ 2 := by
          have hrev : ∑ i : Fin m, ‖nodeAvg x - x i‖ ^ 2 =
              ∑ i : Fin m, ‖x i - nodeAvg x‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
          rw [Finset.sum_add_distrib
            (f := fun _ : Fin m ↦ ∑ j : Fin m, ‖x j - nodeAvg x‖ ^ 2),
            ← Finset.mul_sum, hrev]
      _ = 2 * (m : ℝ) * ∑ i : Fin m, ‖x i - nodeAvg x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Network connectivity assumption (`Assumption 1`): the communication graph has `m > 0` nodes,
symmetric doubly stochastic mixing matrix `W`, and spectral contraction factor `ρ ∈ [0, 1)` on the
consensus-orthogonal subspace. -/
def AssNetwork (m : ℕ) (W : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) : Prop :=
  0 < m ∧ W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin m) ∧ (0 ≤ ρ ∧ ρ < 1) ∧
    ∀ z : Fin m → ℝ,
      ∑ i : Fin m, (∑ j : Fin m, W i j * z j - (m : ℝ)⁻¹ * ∑ j : Fin m, z j) ^ 2 ≤
        ρ * ∑ i : Fin m, z i ^ 2

/-- Definitional expansion of `AssNetwork`. -/
theorem assNetwork_def (m : ℕ) (W : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) :
    AssNetwork m W ρ = (0 < m ∧ W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin m) ∧
      (0 ≤ ρ ∧ ρ < 1) ∧ ∀ z : Fin m → ℝ,
        ∑ i : Fin m, (∑ j : Fin m, W i j * z j - (m : ℝ)⁻¹ * ∑ j : Fin m, z j) ^ 2 ≤
          ρ * ∑ i : Fin m, z i ^ 2) := rfl

/-- Characterization of `AssNetwork`. -/
@[simp]
theorem assNetwork_iff {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ} :
    AssNetwork m W ρ ↔
      0 < m ∧ W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin m) ∧ (0 ≤ ρ ∧ ρ < 1) ∧
        ∀ z : Fin m → ℝ,
          ∑ i : Fin m, (∑ j : Fin m, W i j * z j - (m : ℝ)⁻¹ * ∑ j : Fin m, z j) ^ 2 ≤
            ρ * ∑ i : Fin m, z i ^ 2 := Iff.rfl

/-- Contraction of consensus error under doubly stochastic mixing for arbitrary Euclidean dimension
`d`: `∑ i, ‖consensusMix W x i - nodeAvg x‖^2 ≤ ρ * ∑ i, ‖x i - nodeAvg x‖^2`. -/
theorem sum_norm_consensusMix_sub_nodeAvg_sq_le {m d : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ}
    (hNet : AssNetwork m W ρ) (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, ‖consensusMix W x i - nodeAvg x‖ ^ 2 ≤ ρ * ∑ i : Fin m, ‖x i - nodeAvg x‖ ^ 2 := by
  rcases hNet with ⟨hm, _, hW, _, hspec⟩
  let u : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ x i - nodeAvg x
  have hu_avg : nodeAvg u = 0 := by
    simp [u, nodeAvg_sub, nodeAvg_const hm]
  have hu_mix : ∀ i, consensusMix W x i - nodeAvg x =
      consensusMix W u i - nodeAvg u := by
    intro i
    have hconst := congrFun (consensusMix_const hW (nodeAvg x)) i
    simp [u, consensusMix_sub, hu_avg, hconst]
  simp_rw [hu_mix]
  calc ∑ i : Fin m, ‖consensusMix W u i - nodeAvg u‖ ^ 2
      = ∑ i : Fin m, ∑ k : Fin d, ‖(consensusMix W u i - nodeAvg u).ofLp k‖ ^ 2 := by
          simp_rw [EuclideanSpace.norm_sq_eq]
    _ = ∑ k : Fin d, ∑ i : Fin m, ‖(consensusMix W u i - nodeAvg u).ofLp k‖ ^ 2 :=
          Finset.sum_comm
    _ ≤ ∑ k : Fin d, ρ * ∑ i : Fin m, ‖(u i).ofLp k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hcoord := hspec (fun j ↦ (u j).ofLp k)
          simpa [consensusMix_def, nodeAvg_def, Real.norm_eq_abs, sq_abs] using hcoord
    _ = ρ * ∑ k : Fin d, ∑ i : Fin m, ‖(u i).ofLp k‖ ^ 2 := by
          rw [← Finset.mul_sum]
    _ = ρ * ∑ i : Fin m, ∑ k : Fin d, ‖(u i).ofLp k‖ ^ 2 := by
          rw [Finset.sum_comm]
    _ = ρ * ∑ i : Fin m, ‖u i‖ ^ 2 := by
          simp_rw [EuclideanSpace.norm_sq_eq]

end NetworkOperators

/-! ### Bilevel differential operators, inner-level solutions, and standing assumptions -/

section BilevelSetup

/-- Partial outer gradient `∇_x f_i(x, θ) ∈ ℝ^n`. -/
def outerGradX {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n) :=
  gradient (fun z ↦ f i z θ) x

/-- Definitional expansion of `outerGradX`. -/
theorem outerGradX_def {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    outerGradX f i x θ = gradient (fun z ↦ f i z θ) x := rfl

/-- Partial outer gradient `∇_θ f_i(x, θ) ∈ ℝ^p`. -/
def outerGradTheta {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  gradient (fun η ↦ f i x η) θ

/-- Definitional expansion of `outerGradTheta`. -/
theorem outerGradTheta_def {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    outerGradTheta f i x θ = gradient (fun η ↦ f i x η) θ := rfl

/-- Partial inner gradient `∇_θ g_i(x, θ) ∈ ℝ^p`. -/
def innerGradTheta {m n p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  gradient (fun η ↦ g i x η) θ

/-- Definitional expansion of `innerGradTheta`. -/
theorem innerGradTheta_def {m n p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    innerGradTheta g i x θ = gradient (fun η ↦ g i x η) θ := rfl

/-- Second-order inner Hessian `∇_{θθ}^2 g_i(x, θ) : ℝ^p →L[ℝ] ℝ^p`. -/
def innerHessThetaTheta {m n p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  TauCeti.hessianOperator (fun η ↦ g i x η) θ

/-- Definitional expansion of `innerHessThetaTheta`. -/
theorem innerHessThetaTheta_def {m n p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    innerHessThetaTheta g i x θ = TauCeti.hessianOperator (fun η ↦ g i x η) θ := rfl

/-- Second-order mixed Jacobian `∇_{xθ}^2 g_i(x, θ) : ℝ^p →L[ℝ] ℝ^n`, defined as the Hilbert
adjoint of `D_x(∇_θ g_i(·, θ))(x) : ℝ^n →L[ℝ] ℝ^p`. -/
def innerHessXTheta {m n p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (fderiv ℝ (fun z ↦ innerGradTheta g i z θ) x).adjoint

/-- Definitional expansion of `innerHessXTheta`. -/
theorem innerHessXTheta_def {m n p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    innerHessXTheta g i x θ = (fderiv ℝ (fun z ↦ innerGradTheta g i z θ) x).adjoint := rfl

/-- Global average outer gradient with respect to `x`. -/
def globalOuterGradX {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n) :=
  nodeAvg (fun i ↦ outerGradX f i x θ)

/-- Definitional expansion of `globalOuterGradX`. -/
theorem globalOuterGradX_def {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    globalOuterGradX f x θ = nodeAvg (fun i ↦ outerGradX f i x θ) := rfl

/-- Global average outer gradient with respect to `θ`. -/
def globalOuterGradTheta {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  nodeAvg (fun i ↦ outerGradTheta f i x θ)

/-- Definitional expansion of `globalOuterGradTheta`. -/
theorem globalOuterGradTheta_def {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    globalOuterGradTheta f x θ = nodeAvg (fun i ↦ outerGradTheta f i x θ) := rfl

/-- Outer-level regularity assumption (`Assumption 2`): differentiability, joint Euclidean
Lipschitz continuity of `∇_x f_i` and `∇_θ f_i` on `ℝ^n × ℝ^p`, and boundedness of `∇_θ f_i`
along every inner-level minimizer. -/
def AssOutlevel {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (Lfx Lfθ Cfθ : ℝ) : Prop :=
  (0 < Lfx ∧ 0 < Lfθ ∧ 0 < Cfθ) ∧
    (∀ i, Differentiable ℝ (Function.uncurry (f i))) ∧
    (∀ i x θ x' θ', ‖outerGradX f i x θ - outerGradX f i x' θ'‖ ≤
      Lfx * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
    (∀ i x θ x' θ', ‖outerGradTheta f i x θ - outerGradTheta f i x' θ'‖ ≤
      Lfθ * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
    (∀ i x η, (∀ η', g i x η ≤ g i x η') → ‖outerGradTheta f i x η‖ ≤ Cfθ)

/-- Definitional expansion of `AssOutlevel`. -/
theorem assOutlevel_def {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (Lfx Lfθ Cfθ : ℝ) :
    AssOutlevel f g Lfx Lfθ Cfθ =
      ((0 < Lfx ∧ 0 < Lfθ ∧ 0 < Cfθ) ∧
        (∀ i, Differentiable ℝ (Function.uncurry (f i))) ∧
        (∀ i x θ x' θ', ‖outerGradX f i x θ - outerGradX f i x' θ'‖ ≤
          Lfx * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
        (∀ i x θ x' θ', ‖outerGradTheta f i x θ - outerGradTheta f i x' θ'‖ ≤
          Lfθ * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
        (∀ i x η, (∀ η', g i x η ≤ g i x η') → ‖outerGradTheta f i x η‖ ≤ Cfθ)) := rfl

/-- Characterization of `AssOutlevel`. -/
@[simp]
theorem assOutlevel_iff {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ : ℝ} :
    AssOutlevel f g Lfx Lfθ Cfθ ↔
      (0 < Lfx ∧ 0 < Lfθ ∧ 0 < Cfθ) ∧
        (∀ i, Differentiable ℝ (Function.uncurry (f i))) ∧
        (∀ i x θ x' θ', ‖outerGradX f i x θ - outerGradX f i x' θ'‖ ≤
          Lfx * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
        (∀ i x θ x' θ', ‖outerGradTheta f i x θ - outerGradTheta f i x' θ'‖ ≤
          Lfθ * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
        (∀ i x η, (∀ η', g i x η ≤ g i x η') → ‖outerGradTheta f i x η‖ ≤ Cfθ) := Iff.rfl

/-- Inner-level regularity assumption (`Assumption 3`): `C²` regularity, `μg`-strong convexity in
`θ`, joint Euclidean Lipschitz continuity of `∇_θ g_i`, `∇_{xθ}^2 g_i`, and `∇_{θθ}^2 g_i`, and
boundedness of `‖∇_{xθ}^2 g_i(x, θ)‖ ≤ Cgxθ`. -/
def AssInnerlevel {m n p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ) : Prop :=
  (0 < μg ∧ 0 < Lgθ ∧ 0 < Lgxθ ∧ 0 < Lgθθ ∧ 0 < Cgxθ) ∧
    (∀ i, ContDiff ℝ 2 (Function.uncurry (g i))) ∧
    (∀ i x, StrongConvexOn univ μg (fun η ↦ g i x η)) ∧
    (∀ i x θ x' θ', ‖innerGradTheta g i x θ - innerGradTheta g i x' θ'‖ ≤
      Lgθ * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
    (∀ i x θ x' θ', ‖innerHessXTheta g i x θ - innerHessXTheta g i x' θ'‖ ≤
      Lgxθ * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
    (∀ i x θ x' θ', ‖innerHessThetaTheta g i x θ - innerHessThetaTheta g i x' θ'‖ ≤
      Lgθθ * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
    (∀ i x θ, ‖innerHessXTheta g i x θ‖ ≤ Cgxθ)

/-- Definitional expansion of `AssInnerlevel`. -/
theorem assInnerlevel_def {m n p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ) :
    AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ =
      ((0 < μg ∧ 0 < Lgθ ∧ 0 < Lgxθ ∧ 0 < Lgθθ ∧ 0 < Cgxθ) ∧
        (∀ i, ContDiff ℝ 2 (Function.uncurry (g i))) ∧
        (∀ i x, StrongConvexOn univ μg (fun η ↦ g i x η)) ∧
        (∀ i x θ x' θ', ‖innerGradTheta g i x θ - innerGradTheta g i x' θ'‖ ≤
          Lgθ * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
        (∀ i x θ x' θ', ‖innerHessXTheta g i x θ - innerHessXTheta g i x' θ'‖ ≤
          Lgxθ * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
        (∀ i x θ x' θ', ‖innerHessThetaTheta g i x θ - innerHessThetaTheta g i x' θ'‖ ≤
          Lgθθ * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
        (∀ i x θ, ‖innerHessXTheta g i x θ‖ ≤ Cgxθ)) := rfl

/-- Characterization of `AssInnerlevel`. -/
@[simp]
theorem assInnerlevel_iff {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} :
    AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ ↔
      (0 < μg ∧ 0 < Lgθ ∧ 0 < Lgxθ ∧ 0 < Lgθθ ∧ 0 < Cgxθ) ∧
        (∀ i, ContDiff ℝ 2 (Function.uncurry (g i))) ∧
        (∀ i x, StrongConvexOn univ μg (fun η ↦ g i x η)) ∧
        (∀ i x θ x' θ', ‖innerGradTheta g i x θ - innerGradTheta g i x' θ'‖ ≤
          Lgθ * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
        (∀ i x θ x' θ', ‖innerHessXTheta g i x θ - innerHessXTheta g i x' θ'‖ ≤
          Lgxθ * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
        (∀ i x θ x' θ', ‖innerHessThetaTheta g i x θ - innerHessThetaTheta g i x' θ'‖ ≤
          Lgθθ * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
        (∀ i x θ, ‖innerHessXTheta g i x θ‖ ≤ Cgxθ) := Iff.rfl

private lemma norm_sq_le_mul_sq_add_sq {E : Type*} [NormedAddCommGroup E] {u : E}
    {L a b : ℝ} (h : ‖u‖ ≤ L * Real.sqrt (a ^ 2 + b ^ 2)) :
    ‖u‖ ^ 2 ≤ L ^ 2 * (a ^ 2 + b ^ 2) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg u) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  exact hsq

private lemma norm_le_mul_add_of_sqrt {E : Type*} [NormedAddCommGroup E] {u : E}
    {L a b : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ‖u‖ ≤ L * Real.sqrt (a ^ 2 + b ^ 2)) :
    ‖u‖ ≤ L * (a + b) := by
  have hsqrt : Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  exact h.trans (mul_le_mul_of_nonneg_left hsqrt hL)

/-- Squared Lipschitz bound for `∇_x f_i` under `AssOutlevel`. -/
theorem outerGradX_sub_sq_le {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ : ℝ} (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) (θ' : EuclideanSpace ℝ (Fin p)) :
    ‖outerGradX f i x θ - outerGradX f i x' θ'‖ ^ 2 ≤
      Lfx ^ 2 * (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2) :=
  norm_sq_le_mul_sq_add_sq (hOut.2.2.1 i x θ x' θ')

/-- Sum-norm Lipschitz bound for `∇_x f_i` under `AssOutlevel`. -/
theorem outerGradX_sub_le_add {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ : ℝ} (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) (θ' : EuclideanSpace ℝ (Fin p)) :
    ‖outerGradX f i x θ - outerGradX f i x' θ'‖ ≤ Lfx * (‖x - x'‖ + ‖θ - θ'‖) :=
  norm_le_mul_add_of_sqrt hOut.1.1.le (norm_nonneg _) (norm_nonneg _) (hOut.2.2.1 i x θ x' θ')

/-- Squared Lipschitz bound for `∇_θ f_i` under `AssOutlevel`. -/
theorem outerGradTheta_sub_sq_le {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ : ℝ} (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) (θ' : EuclideanSpace ℝ (Fin p)) :
    ‖outerGradTheta f i x θ - outerGradTheta f i x' θ'‖ ^ 2 ≤
      Lfθ ^ 2 * (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2) :=
  norm_sq_le_mul_sq_add_sq (hOut.2.2.2.1 i x θ x' θ')

/-- Sum-norm Lipschitz bound for `∇_θ f_i` under `AssOutlevel`. -/
theorem outerGradTheta_sub_le_add {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ : ℝ} (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) (θ' : EuclideanSpace ℝ (Fin p)) :
    ‖outerGradTheta f i x θ - outerGradTheta f i x' θ'‖ ≤ Lfθ * (‖x - x'‖ + ‖θ - θ'‖) :=
  norm_le_mul_add_of_sqrt hOut.1.2.1.le (norm_nonneg _) (norm_nonneg _) (hOut.2.2.2.1 i x θ x' θ')

/-- Squared Lipschitz bound for `∇_θ g_i` under `AssInnerlevel`. -/
theorem innerGradTheta_sub_sq_le {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) (θ' : EuclideanSpace ℝ (Fin p)) :
    ‖innerGradTheta g i x θ - innerGradTheta g i x' θ'‖ ^ 2 ≤
      Lgθ ^ 2 * (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2) :=
  norm_sq_le_mul_sq_add_sq (hIn.2.2.2.1 i x θ x' θ')

/-- Sum-norm Lipschitz bound for `∇_θ g_i` under `AssInnerlevel`. -/
theorem innerGradTheta_sub_le_add {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) (θ' : EuclideanSpace ℝ (Fin p)) :
    ‖innerGradTheta g i x θ - innerGradTheta g i x' θ'‖ ≤ Lgθ * (‖x - x'‖ + ‖θ - θ'‖) :=
  norm_le_mul_add_of_sqrt hIn.1.2.1.le (norm_nonneg _) (norm_nonneg _) (hIn.2.2.2.1 i x θ x' θ')

/-- Squared Lipschitz bound for `∇_{xθ}^2 g_i` under `AssInnerlevel`. -/
theorem innerHessXTheta_sub_sq_le {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) (θ' : EuclideanSpace ℝ (Fin p)) :
    ‖innerHessXTheta g i x θ - innerHessXTheta g i x' θ'‖ ^ 2 ≤
      Lgxθ ^ 2 * (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2) :=
  norm_sq_le_mul_sq_add_sq (hIn.2.2.2.2.1 i x θ x' θ')

/-- Sum-norm Lipschitz bound for `∇_{xθ}^2 g_i` under `AssInnerlevel`. -/
theorem innerHessXTheta_sub_le_add {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) (θ' : EuclideanSpace ℝ (Fin p)) :
    ‖innerHessXTheta g i x θ - innerHessXTheta g i x' θ'‖ ≤ Lgxθ * (‖x - x'‖ + ‖θ - θ'‖) :=
  norm_le_mul_add_of_sqrt hIn.1.2.2.1.le (norm_nonneg _) (norm_nonneg _)
    (hIn.2.2.2.2.1 i x θ x' θ')

/-- Squared Lipschitz bound for `∇_{θθ}^2 g_i` under `AssInnerlevel`. -/
theorem innerHessThetaTheta_sub_sq_le {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) (θ' : EuclideanSpace ℝ (Fin p)) :
    ‖innerHessThetaTheta g i x θ - innerHessThetaTheta g i x' θ'‖ ^ 2 ≤
      Lgθθ ^ 2 * (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2) :=
  norm_sq_le_mul_sq_add_sq (hIn.2.2.2.2.2.1 i x θ x' θ')

/-- Sum-norm Lipschitz bound for `∇_{θθ}^2 g_i` under `AssInnerlevel`. -/
theorem innerHessThetaTheta_sub_le_add {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) (θ' : EuclideanSpace ℝ (Fin p)) :
    ‖innerHessThetaTheta g i x θ - innerHessThetaTheta g i x' θ'‖ ≤
      Lgθθ * (‖x - x'‖ + ‖θ - θ'‖) :=
  norm_le_mul_add_of_sqrt hIn.1.2.2.2.1.le (norm_nonneg _) (norm_nonneg _)
    (hIn.2.2.2.2.2.1 i x θ x' θ')

/-- Bounded cross-node data heterogeneity assumption (`Assumption 4`): outer-level gradient
heterogeneity `bfSq` everywhere and inner-level first- and second-order heterogeneity `bgSq`
evaluated at the inner-level optima. -/
def AssHeterogeneity {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (bfSq bgSq : ℝ) : Prop :=
  (0 ≤ bfSq ∧ 0 ≤ bgSq) ∧
    (∀ x θ, ∑ i : Fin m, ‖outerGradX f i x θ - globalOuterGradX f x θ‖ ^ 2 ≤ bfSq) ∧
    (∀ x θ, ∑ i : Fin m, ‖outerGradTheta f i x θ - globalOuterGradTheta f x θ‖ ^ 2 ≤ bfSq) ∧
    (∀ x (θOpt : Fin m → EuclideanSpace ℝ (Fin p)),
      (∀ j η', g j x (θOpt j) ≤ g j x η') →
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
          ‖innerGradTheta g i x (θOpt j) - innerGradTheta g j x (θOpt j)‖ ^ 2 ≤ bgSq) ∧
    (∀ x (θOpt : Fin m → EuclideanSpace ℝ (Fin p)),
      (∀ j η', g j x (θOpt j) ≤ g j x η') →
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
          ‖innerHessXTheta g i x (θOpt j) - innerHessXTheta g j x (θOpt j)‖ ^ 2 ≤ bgSq) ∧
    (∀ x (θOpt : Fin m → EuclideanSpace ℝ (Fin p)),
      (∀ j η', g j x (θOpt j) ≤ g j x η') →
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
          ‖innerHessThetaTheta g i x (θOpt j) - innerHessThetaTheta g j x (θOpt j)‖ ^ 2 ≤ bgSq)

/-- Definitional expansion of `AssHeterogeneity`. -/
theorem assHeterogeneity_def {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (bfSq bgSq : ℝ) :
    AssHeterogeneity f g bfSq bgSq =
      ((0 ≤ bfSq ∧ 0 ≤ bgSq) ∧
        (∀ x θ, ∑ i : Fin m, ‖outerGradX f i x θ - globalOuterGradX f x θ‖ ^ 2 ≤ bfSq) ∧
        (∀ x θ, ∑ i : Fin m, ‖outerGradTheta f i x θ - globalOuterGradTheta f x θ‖ ^ 2 ≤ bfSq) ∧
        (∀ x (θOpt : Fin m → EuclideanSpace ℝ (Fin p)),
          (∀ j η', g j x (θOpt j) ≤ g j x η') →
            (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
              ‖innerGradTheta g i x (θOpt j) - innerGradTheta g j x (θOpt j)‖ ^ 2 ≤ bgSq) ∧
        (∀ x (θOpt : Fin m → EuclideanSpace ℝ (Fin p)),
          (∀ j η', g j x (θOpt j) ≤ g j x η') →
            (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
              ‖innerHessXTheta g i x (θOpt j) - innerHessXTheta g j x (θOpt j)‖ ^ 2 ≤ bgSq) ∧
        (∀ x (θOpt : Fin m → EuclideanSpace ℝ (Fin p)),
          (∀ j η', g j x (θOpt j) ≤ g j x η') →
            (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
              ‖innerHessThetaTheta g i x (θOpt j) - innerHessThetaTheta g j x (θOpt j)‖ ^ 2 ≤
                bgSq)) := rfl

/-- Characterization of `AssHeterogeneity`. -/
@[simp]
theorem assHeterogeneity_iff {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {bfSq bgSq : ℝ} :
    AssHeterogeneity f g bfSq bgSq ↔
      (0 ≤ bfSq ∧ 0 ≤ bgSq) ∧
        (∀ x θ, ∑ i : Fin m, ‖outerGradX f i x θ - globalOuterGradX f x θ‖ ^ 2 ≤ bfSq) ∧
        (∀ x θ, ∑ i : Fin m, ‖outerGradTheta f i x θ - globalOuterGradTheta f x θ‖ ^ 2 ≤ bfSq) ∧
        (∀ x (θOpt : Fin m → EuclideanSpace ℝ (Fin p)),
          (∀ j η', g j x (θOpt j) ≤ g j x η') →
            (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
              ‖innerGradTheta g i x (θOpt j) - innerGradTheta g j x (θOpt j)‖ ^ 2 ≤ bgSq) ∧
        (∀ x (θOpt : Fin m → EuclideanSpace ℝ (Fin p)),
          (∀ j η', g j x (θOpt j) ≤ g j x η') →
            (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
              ‖innerHessXTheta g i x (θOpt j) - innerHessXTheta g j x (θOpt j)‖ ^ 2 ≤ bgSq) ∧
        (∀ x (θOpt : Fin m → EuclideanSpace ℝ (Fin p)),
          (∀ j η', g j x (θOpt j) ≤ g j x η') →
            (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
              ‖innerHessThetaTheta g i x (θOpt j) - innerHessThetaTheta g j x (θOpt j)‖ ^ 2 ≤
                bgSq) := Iff.rfl

end BilevelSetup

/-! ### Inner-level minimizers, Hessian inverses, hypergradients, and Lipschitz constants -/

section InnerMinimizerAndHessian

/-- Every strongly convex `L`-smooth function on a finite-dimensional Euclidean space attains a
unique global minimum. -/
theorem exists_unique_isMin_of_strongConvex_smooth {p : ℕ} {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    {μ L : ℝ} (hμ : 0 < μ) (hconv : StrongConvexOn univ μ φ)
    (hsmooth : TauCeti.HasLipschitzGrad L φ (gradient φ)) :
    ∃! ηStar : EuclideanSpace ℝ (Fin p), IsMinOn φ univ ηStar := by
  let R : ℝ := 2 * ‖gradient φ 0‖ / μ + 1
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨ηStar, _, hball⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) R).exists_isMinOn
      (nonempty_closedBall.2 hR0) hsmooth.continuous.continuousOn
  have hηStar_le_zero : φ ηStar ≤ φ 0 := hball (mem_closedBall_self hR0)
  have hmin : IsMinOn φ univ ηStar := by
    refine isMinOn_iff.2 fun η _ ↦ ?_
    by_cases hmem : η ∈ closedBall (0 : EuclideanSpace ℝ (Fin p)) R
    · exact hball hmem
    · rw [mem_closedBall_zero_iff, not_le] at hmem
      have hquad := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt 0) η
      simp only [sub_zero] at hquad
      have hcs : -⟪gradient φ 0, η⟫_ℝ ≤ ‖gradient φ 0‖ * ‖η‖ := by
        rw [← inner_neg_left, ← norm_neg (gradient φ 0)]
        exact real_inner_le_norm _ _
      have hmul : (2 * ‖gradient φ 0‖ / μ) * μ < ‖η‖ * μ :=
        mul_lt_mul_of_pos_right (by linarith) hμ
      have h2norm : 2 * ‖gradient φ 0‖ < μ * ‖η‖ := by
        rw [div_mul_cancel₀ _ hμ.ne'] at hmul
        linarith
      have hsq : ‖gradient φ 0‖ * ‖η‖ < (μ / 2) * ‖η‖ ^ 2 := by
        have hpos : 0 < ‖η‖ := hR0.trans_lt hmem
        nlinarith
      linarith
  refine ⟨ηStar, hmin, fun y hy ↦ ?_⟩
  have h1 := hconv.half_mul_norm_sub_sq_le_of_isMin hmin y
  have h2 := le_antisymm (hy (mem_univ ηStar)) (hmin (mem_univ y))
  have hsq : ‖y - ηStar‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖y - ηStar‖ ≤ 0 := by nlinarith [norm_nonneg (y - ηStar)]
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hnorm0 (norm_nonneg _)))

/-- Exact global minimizer `θ_i^*(x) = argmin_{θ} g_i(x, θ)` of the `i`-th inner-level
subproblem at outer variable `x`. -/
def thetaStar {m n p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  Classical.epsilon (fun ηStar ↦ IsMinOn (fun η ↦ g i x η) univ ηStar)

private lemma hasLipschitzGrad_inner {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.HasLipschitzGrad Lgθ (fun η ↦ g i x η) (innerGradTheta g i x) :=
  ⟨hg.1.2.1.le, fun η ↦ hasFDerivAt_gradient_of_differentiableAt
    (((hg.2.1 i).differentiable (by decide) |>.comp
      (differentiable_const x |>.prodMk differentiable_id)) η),
    fun η₁ η₂ ↦ by simpa using innerGradTheta_sub_le_add hg i x η₁ x η₂⟩

/-- Under `AssInnerlevel`, `θ_i^*(x)` is the unique global minimizer of `θ ↦ g_i(x, θ)`. -/
theorem thetaStar_isMin {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun η ↦ g i x η) univ (thetaStar g i x) := by
  obtain ⟨ηStar, hmin, _⟩ := exists_unique_isMin_of_strongConvex_smooth hg.1.1 (hg.2.2.1 i x)
    (hasLipschitzGrad_inner hg i x)
  exact Classical.epsilon_spec ⟨ηStar, hmin⟩

/-- Uniqueness of `θ_i^*(x)`: any global minimizer of `θ ↦ g_i(x, θ)` equals `thetaStar g i x`. -/
theorem thetaStar_eq_of_isMin {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    {i : Fin m} {x : EuclideanSpace ℝ (Fin n)} {η : EuclideanSpace ℝ (Fin p)}
    (hη : ∀ η', g i x η ≤ g i x η') : η = thetaStar g i x := by
  have hmin1 := thetaStar_isMin hg i x
  have hsq : μg / 2 * ‖η - thetaStar g i x‖ ^ 2 ≤ g i x η - g i x (thetaStar g i x) :=
    hg.2.2.1 i x |>.half_mul_norm_sub_sq_le_of_isMin hmin1 η
  have h0 : g i x η ≤ g i x (thetaStar g i x) := hη (thetaStar g i x)
  have hsq0 : ‖η - thetaStar g i x‖ ^ 2 ≤ 0 := by nlinarith [hg.1.1]
  have hnorm0 : ‖η - thetaStar g i x‖ ≤ 0 := by nlinarith [norm_nonneg (η - thetaStar g i x)]
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hnorm0 (norm_nonneg _)))

/-- First-order optimality condition: `∇_θ g_i(x, θ_i^*(x)) = 0`. -/
theorem innerGradTheta_thetaStar_eq_zero {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    innerGradTheta g i x (thetaStar g i x) = 0 :=
  (hasLipschitzGrad_inner hg i x).grad_eq_zero_of_isMin (thetaStar_isMin hg i x)

/-- Twice continuous differentiability of `η ↦ g_i(x, η)` under `AssInnerlevel`. -/
theorem contDiff_inner {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (fun η ↦ g i x η) :=
  (hg.2.1 i).comp (contDiff_const.prodMk contDiff_id)

/-- Self-adjointness of the inner Hessian `∇_{θθ}^2 g_i(x, θ)`. -/
theorem innerHessThetaTheta_isSelfAdjoint {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    IsSelfAdjoint (innerHessThetaTheta g i x θ) :=
  (contDiff_inner hg i x).contDiffAt.isSelfAdjoint_hessianOperator

/-- Fréchet differentiability of `θ ↦ ∇_θ g_i(x, θ)` with derivative `∇_{θθ}^2 g_i(x, θ)`. -/
theorem innerGradTheta_hasFDerivAt {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (innerGradTheta g i x) (innerHessThetaTheta g i x θ) θ := by
  convert (contDiff_inner hg i x).contDiffAt.hasFDerivAt_gradient <;> rfl

private lemma hasDerivAt_innerGradTheta_line {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ w : EuclideanSpace ℝ (Fin p)) :
    HasDerivAt (fun t : ℝ ↦ innerGradTheta g i x (θ + t • w))
      (innerHessThetaTheta g i x θ w) (0 : ℝ) := by
  have hF : HasFDerivAt (innerGradTheta g i x) (innerHessThetaTheta g i x θ)
      (θ + (0 : ℝ) • w) := by
    simpa using innerGradTheta_hasFDerivAt hg i x θ
  have hpath : HasDerivAt (fun t : ℝ ↦ θ + t • w) w (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add θ
  exact hF.comp_hasDerivAt (0 : ℝ) hpath

/-- Strong convexity lower curvature bound on the inner Hessian:
`μg * ‖w‖^2 ≤ ⟪∇_{θθ}^2 g_i(x, θ) w, w⟫_ℝ` for every `w : ℝ^p`. -/
theorem inner_innerHessThetaTheta_ge {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ w : EuclideanSpace ℝ (Fin p)) :
    μg * ‖w‖ ^ 2 ≤ ⟪innerHessThetaTheta g i x θ w, w⟫_ℝ := by
  have hdiff : Differentiable ℝ (fun η ↦ g i x η) :=
    (contDiff_inner hg i x).differentiable (by decide)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, μg * ‖w‖ ^ 2 ≤
      t⁻¹ * ⟪innerGradTheta g i x (θ + t • w) - innerGradTheta g i x θ, w⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have h1 := (hg.2.2.1 i x).add_inner_add_half_le_of_hasFDerivAt
      (hasFDerivAt_gradient_of_differentiableAt (hdiff θ)) (θ + t • w)
    have h2 := (hg.2.2.1 i x).add_inner_add_half_le_of_hasFDerivAt
      (hasFDerivAt_gradient_of_differentiableAt (hdiff (θ + t • w))) θ
    have hadd : μg * ‖t • w‖ ^ 2 ≤
        ⟪innerGradTheta g i x (θ + t • w) - innerGradTheta g i x θ, t • w⟫_ℝ := by
      have hsub1 : (θ + t • w) - θ = t • w := by abel
      have hsub2 : θ - (θ + t • w) = -(t • w) := by abel
      rw [hsub1] at h1
      rw [hsub2, norm_neg] at h2
      have hsub_in : ⟪innerGradTheta g i x (θ + t • w) - innerGradTheta g i x θ, t • w⟫_ℝ =
          ⟪innerGradTheta g i x (θ + t • w), t • w⟫_ℝ -
            ⟪innerGradTheta g i x θ, t • w⟫_ℝ :=
        inner_sub_left _ _ _
      simp only [innerGradTheta_def] at hsub_in ⊢
      have hneg : ⟪gradient (fun η ↦ g i x η) (θ + t • w), -(t • w)⟫_ℝ =
          -⟪gradient (fun η ↦ g i x η) (θ + t • w), t • w⟫_ℝ := inner_neg_right _ _
      linarith
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg htpos.le, mul_pow] at hadd
    rw [← div_eq_inv_mul, le_div_iff₀ htpos]
    nlinarith
  have hd : HasDerivAt (fun t : ℝ ↦ innerGradTheta g i x (θ + t • w))
      (innerHessThetaTheta g i x θ w) (0 : ℝ) :=
    hasDerivAt_innerGradTheta_line hg i x θ w
  have hlim : Tendsto
      (fun t : ℝ ↦ t⁻¹ * ⟪innerGradTheta g i x (θ + t • w) - innerGradTheta g i x θ, w⟫_ℝ)
      (𝓝[>] 0) (𝓝 ⟪innerHessThetaTheta g i x θ w, w⟫_ℝ) := by
    have hlin : Tendsto
        (fun t : ℝ ↦ ⟪t⁻¹ • (innerGradTheta g i x (θ + (0 + t) • w) -
          innerGradTheta g i x (θ + (0 : ℝ) • w)), w⟫_ℝ)
        (𝓝[>] 0) (𝓝 ⟪innerHessThetaTheta g i x θ w, w⟫_ℝ) :=
      (continuous_id.inner continuous_const).tendsto _ |>.comp hd.tendsto_slope_zero_right
    refine hlin.congr fun t ↦ ?_
    simp [real_inner_smul_left]
  exact ge_of_tendsto hlim hev

/-- Upper curvature bound on the inner Hessian: `‖∇_{θθ}^2 g_i(x, θ) w‖ ≤ Lgθ * ‖w‖`. -/
theorem norm_innerHessThetaTheta_apply_le {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ w : EuclideanSpace ℝ (Fin p)) :
    ‖innerHessThetaTheta g i x θ w‖ ≤ Lgθ * ‖w‖ := by
  have hd : HasDerivAt (fun t : ℝ ↦ innerGradTheta g i x (θ + t • w))
      (innerHessThetaTheta g i x θ w) (0 : ℝ) := by
    have hF : HasFDerivAt (innerGradTheta g i x) (innerHessThetaTheta g i x θ)
        (θ + (0 : ℝ) • w) := by
      simpa using innerGradTheta_hasFDerivAt hg i x θ
    have hpath : HasDerivAt (fun t : ℝ ↦ θ + t • w) w (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add θ
    exact hF.comp_hasDerivAt (0 : ℝ) hpath
  have hlim : Tendsto
      (fun t : ℝ ↦ ‖t⁻¹ • (innerGradTheta g i x (θ + (0 + t) • w) -
        innerGradTheta g i x (θ + (0 : ℝ) • w))‖)
      (𝓝[>] 0) (𝓝 ‖innerHessThetaTheta g i x θ w‖) :=
    continuous_norm.tendsto _ |>.comp hd.tendsto_slope_zero_right
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  simp only [zero_add, zero_smul, add_zero]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htpos.le)]
  have hlip := innerGradTheta_sub_le_add hg i x (θ + t • w) x θ
  have hsub : (θ + t • w) - θ = t • w := by abel
  rw [sub_self, norm_zero, zero_add, hsub, norm_smul, Real.norm_of_nonneg htpos.le] at hlip
  rw [← div_eq_inv_mul, div_le_iff₀ htpos]
  nlinarith

/-- Lower norm bound on the inner Hessian: `μg * ‖w‖ ≤ ‖∇_{θθ}^2 g_i(x, θ) w‖`. -/
theorem mul_norm_le_norm_innerHessThetaTheta_apply {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ w : EuclideanSpace ℝ (Fin p)) :
    μg * ‖w‖ ≤ ‖innerHessThetaTheta g i x θ w‖ := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hinner := inner_innerHessThetaTheta_ge hg i x θ w
    have hcs := real_inner_le_norm (innerHessThetaTheta g i x θ w) w
    have hmul : (μg * ‖w‖) * ‖w‖ ≤ ‖innerHessThetaTheta g i x θ w‖ * ‖w‖ := by nlinarith
    exact le_of_mul_le_mul_right hmul hwpos

/-- Under `AssInnerlevel`, `∇_{θθ}^2 g_i(x, θ)` is invertible. -/
theorem innerHessThetaTheta_isInvertible {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    (innerHessThetaTheta g i x θ).IsInvertible := by
  have hsep : LinearMap.SeparatingLeft
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin p))).comp
        (innerHessThetaTheta g i x θ)).toBilinForm := by
    intro u hu
    have hzero : ⟪innerHessThetaTheta g i x θ u, u⟫_ℝ = 0 := hu u
    have hge := inner_innerHessThetaTheta_ge hg i x θ u
    have hsq : ‖u‖ ^ 2 ≤ 0 := by nlinarith [hg.1.1, sq_nonneg ‖u‖]
    have hnorm : ‖u‖ ≤ 0 := by nlinarith [norm_nonneg u]
    exact norm_eq_zero.1 (le_antisymm hnorm (norm_nonneg u))
  obtain ⟨e, he⟩ := ContinuousLinearMap.isInvertible_iff_separatingLeft.mpr hsep
  refine ⟨e.trans
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm.toContinuousLinearEquiv, ?_⟩
  ext u j
  have heu : e u = innerSL ℝ (innerHessThetaTheta g i x θ u) := congrArg (fun f ↦ f u) he
  have hid : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm (e u) =
      innerHessThetaTheta g i x θ u := by
    rw [heu]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm_apply_apply _
  exact congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z.ofLp j) hid

/-- Under `AssInnerlevel`, `∇_{θθ}^2 g_i(x, θ)` is a continuous linear equivalence (invertible). -/
def innerHessEquiv {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) ≃L[ℝ] EuclideanSpace ℝ (Fin p) :=
  Classical.choose (innerHessThetaTheta_isInvertible hg i x θ)

private lemma innerHessEquiv_coe {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    (innerHessEquiv hg i x θ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) =
      innerHessThetaTheta g i x θ :=
  Classical.choose_spec (innerHessThetaTheta_isInvertible hg i x θ)

/-- Inverse Hessian operator `[∇_{θθ}^2 g_i(x, θ)]⁻¹ : ℝ^p →L[ℝ] ℝ^p`. -/
def innerHessInv {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (innerHessEquiv hg i x θ).symm.toContinuousLinearMap

/-- Definitional expansion of `innerHessInv`. -/
theorem innerHessInv_def {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    innerHessInv hg i x θ = (innerHessEquiv hg i x θ).symm.toContinuousLinearMap := rfl

/-- Left inverse identity: `∇_{θθ}^2 g_i(x, θ) ([∇_{θθ}^2 g_i(x, θ)]⁻¹ u) = u`. -/
@[simp]
theorem innerHessThetaTheta_innerHessInv_apply {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ u : EuclideanSpace ℝ (Fin p)) :
    innerHessThetaTheta g i x θ (innerHessInv hg i x θ u) = u := by
  have hc := congrArg (fun A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) ↦
    A ((innerHessEquiv hg i x θ).symm u)) (innerHessEquiv_coe hg i x θ)
  simpa [innerHessInv] using hc.symm.trans ((innerHessEquiv hg i x θ).apply_symm_apply u)

/-- Right inverse identity: `[∇_{θθ}^2 g_i(x, θ)]⁻¹ (∇_{θθ}^2 g_i(x, θ) u) = u`. -/
@[simp]
theorem innerHessInv_innerHessThetaTheta_apply {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ u : EuclideanSpace ℝ (Fin p)) :
    innerHessInv hg i x θ (innerHessThetaTheta g i x θ u) = u := by
  have hc := congrArg (fun A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) ↦
    (innerHessEquiv hg i x θ).symm (A u)) (innerHessEquiv_coe hg i x θ)
  simpa [innerHessInv] using hc.symm.trans ((innerHessEquiv hg i x θ).symm_apply_apply u)

/-- Operator norm bound on the inverse Hessian: `‖[∇_{θθ}^2 g_i(x, θ)]⁻¹‖ ≤ 1 / μg`. -/
theorem norm_innerHessInv_le {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    ‖innerHessInv hg i x θ‖ ≤ μg⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hg.1.1.le) fun u ↦ by
    have hlow := mul_norm_le_norm_innerHessThetaTheta_apply hg i x θ (innerHessInv hg i x θ u)
    rw [innerHessThetaTheta_innerHessInv_apply] at hlow
    have hdiv : ‖innerHessInv hg i x θ u‖ ≤ ‖u‖ / μg := (le_div_iff₀ hg.1.1).2 (by linarith)
    simpa [div_eq_inv_mul] using hdiv

/-- Self-adjointness of the inverse Hessian `[∇_{θθ}^2 g_i(x, θ)]⁻¹`. -/
theorem innerHessInv_isSelfAdjoint {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    IsSelfAdjoint (innerHessInv hg i x θ) := by
  refine LinearMap.IsSymmetric.isSelfAdjoint fun u v ↦ ?_
  have hsa := (innerHessThetaTheta_isSelfAdjoint hg i x θ).isSymmetric
  calc ⟪innerHessInv hg i x θ u, v⟫_ℝ
      = ⟪innerHessInv hg i x θ u, innerHessThetaTheta g i x θ (innerHessInv hg i x θ v)⟫_ℝ := by
          rw [innerHessThetaTheta_innerHessInv_apply]
    _ = ⟪innerHessThetaTheta g i x θ (innerHessInv hg i x θ u), innerHessInv hg i x θ v⟫_ℝ :=
          (hsa _ _).symm
    _ = ⟪u, innerHessInv hg i x θ v⟫_ℝ := by
          rw [innerHessThetaTheta_innerHessInv_apply]

/-- Hessian-gradient step contraction: for every `0 ≤ λ ≤ 2 / (μg + Lgθ)` and every `w : ℝ^p`,
`‖w - λ • ∇_{θθ}^2 g_i(x, θ) w‖ ≤ (1 - μg * λ) * ‖w‖`. -/
theorem norm_sub_smul_innerHessThetaTheta_le {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ w : EuclideanSpace ℝ (Fin p))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 2 / (μg + Lgθ)) :
    ‖w - s • innerHessThetaTheta g i x θ w‖ ≤ (1 - μg * s) * ‖w‖ := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hnt : Nontrivial (EuclideanSpace ℝ (Fin p)) := ⟨⟨w, 0, hw⟩⟩
    have hsmooth := hasLipschitzGrad_inner hg i x
    have hd : HasDerivAt (fun t : ℝ ↦ innerGradTheta g i x (θ + t • w))
        (innerHessThetaTheta g i x θ w) (0 : ℝ) :=
      hasDerivAt_innerGradTheta_line hg i x θ w
    have hlim : Tendsto
        (fun t : ℝ ↦ ‖w - s • (t⁻¹ • (innerGradTheta g i x (θ + (0 + t) • w) -
          innerGradTheta g i x (θ + (0 : ℝ) • w)))‖)
        (𝓝[>] 0) (𝓝 ‖w - s • innerHessThetaTheta g i x θ w‖) :=
      continuous_norm.tendsto _ |>.comp
        (tendsto_const_nhds.sub (hd.tendsto_slope_zero_right.const_smul s))
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    simp only [zero_add, zero_smul, add_zero]
    have hstep := @TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
      _ _ _ hnt _ _ _ _ _ hg.1.1 hg.1.2.1 (hg.2.2.1 i x) hsmooth hs0 hs1 (θ + t • w) θ
    have hsub : (θ + t • w) - θ = t • w := by abel
    have hdiff_eq : (θ + t • w - s • innerGradTheta g i x (θ + t • w)) -
        (θ - s • innerGradTheta g i x θ) =
        ((θ + t • w) - θ) - s • (innerGradTheta g i x (θ + t • w) -
          innerGradTheta g i x θ) := by
      rw [smul_sub]
      abel
    have heq : t⁻¹ • ((θ + t • w - s • innerGradTheta g i x (θ + t • w)) -
        (θ - s • innerGradTheta g i x θ)) =
        w - s • (t⁻¹ • (innerGradTheta g i x (θ + t • w) - innerGradTheta g i x θ)) := by
      rw [hdiff_eq, smul_sub, hsub, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul,
        smul_comm t⁻¹ s]
    have hnorm : ‖t⁻¹ • ((θ + t • w - s • innerGradTheta g i x (θ + t • w)) -
        (θ - s • innerGradTheta g i x θ))‖ ≤ (1 - μg * s) * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htpos.le)]
      rw [hsub, norm_smul, Real.norm_of_nonneg htpos.le] at hstep
      rw [← div_eq_inv_mul, div_le_iff₀ htpos]
      nlinarith [norm_nonneg w]
    rwa [heq] at hnorm

end InnerMinimizerAndHessian

/-! ### Hypergradient definitions and Lipschitz constants -/

section HypergradientDefinitions

/-- Local Hessian-inverse-vector operator `v_i(x, θ) = [∇_{θθ}^2 g_i(x, θ)]⁻¹ ∇_θ f_i(x, θ)`. -/
def innerHessInvVec {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  innerHessInv hg i x θ (outerGradTheta f i x θ)

/-- Definitional expansion of `innerHessInvVec`. -/
theorem innerHessInvVec_def {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    innerHessInvVec (f := f) hg i x θ = innerHessInv hg i x θ (outerGradTheta f i x θ) := rfl

/-- Exact inner Hessian-inverse-vector product at the optimum `v_i^*(x) = v_i(x, θ_i^*(x))`. -/
def vStar {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  innerHessInvVec (f := f) hg i x (thetaStar g i x)

/-- Definitional expansion of `vStar`. -/
theorem vStar_def {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    vStar (f := f) hg i x = innerHessInvVec (f := f) hg i x (thetaStar g i x) := rfl

/-- Surrogate local hypergradient `∇̄ f_i(x, θ) = ∇_x f_i(x, θ) - ∇_{xθ}^2 g_i(x, θ) v_i(x, θ)`. -/
def surrogateHypergrad {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n) :=
  outerGradX f i x θ - innerHessXTheta g i x θ (innerHessInvVec (f := f) hg i x θ)

/-- Definitional expansion of `surrogateHypergrad`. -/
theorem surrogateHypergrad_def {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    surrogateHypergrad (f := f) hg i x θ =
      outerGradX f i x θ - innerHessXTheta g i x θ (innerHessInvVec (f := f) hg i x θ) := rfl

/-- Exact local hypergradient `∇Φ_i(x) = ∇̄ f_i(x, θ_i^*(x))`. -/
def localHypergrad {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  surrogateHypergrad (f := f) hg i x (thetaStar g i x)

/-- Definitional expansion of `localHypergrad`. -/
theorem localHypergrad_def {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    localHypergrad (f := f) hg i x = surrogateHypergrad (f := f) hg i x (thetaStar g i x) := rfl

/-- Local bilevel objective `Φ_i(x) = f_i(x, θ_i^*(x))`. -/
def localObjective {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f i x (thetaStar g i x)

/-- Definitional expansion of `localObjective`. -/
theorem localObjective_def {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    localObjective f g i x = f i x (thetaStar g i x) := rfl

/-- Global bilevel objective `Φ(x) = (1 / m) ∑ i, f_i(x, θ_i^*(x))`. -/
def globalObjective {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  nodeAvg (fun i ↦ localObjective f g i x)

/-- Definitional expansion of `globalObjective`. -/
theorem globalObjective_def {m n p : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    globalObjective f g x = nodeAvg (fun i ↦ localObjective f g i x) := rfl

/-- Global hypergradient `∇Φ(x) = (1 / m) ∑ i, ∇Φ_i(x)`. -/
def globalHypergrad {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  nodeAvg (fun i ↦ localHypergrad (f := f) hg i x)

/-- Definitional expansion of `globalHypergrad`. -/
theorem globalHypergrad_def {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hg : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (x : EuclideanSpace ℝ (Fin n)) :
    globalHypergrad (f := f) hg x = nodeAvg (fun i ↦ localHypergrad (f := f) hg i x) := rfl

/-- Boundedness constant `M = C_{f,θ} / μ_g` for `v_i^*(x)` (`Proposition 2`). -/
def boundM (Cfθ μg : ℝ) : ℝ := Cfθ / μg

/-- Lipschitz constant `L_{θ^*} = C_{g,xθ} / μ_g` (`Proposition 1`). -/
def LThetaStar (Cgxθ μg : ℝ) : ℝ := Cgxθ / μg

/-- Lipschitz constant `L_v = L_{f,θ} / μ_g + C_{f,θ} L_{g,θθ} / μ_g^2` (`Proposition 1`). -/
def Lv (Lfθ Cfθ Lgθθ μg : ℝ) : ℝ := Lfθ / μg + Cfθ * Lgθθ / μg ^ 2

/-- Lipschitz constant `L_{v^*} = L_v (1 + L_{θ^*})` (`Proposition 1`). -/
def LvStar (Lfθ Cfθ Lgθθ Cgxθ μg : ℝ) : ℝ :=
  Lv Lfθ Cfθ Lgθθ μg * (1 + LThetaStar Cgxθ μg)

/-- Lipschitz constant `L_f = L_{f,x} + C_{g,xθ} L_v + C_{f,θ} L_{g,xθ} / μ_g` (`Proposition 1`). -/
def Lf (Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg : ℝ) : ℝ :=
  Lfx + Cgxθ * Lv Lfθ Cfθ Lgθθ μg + Cfθ * Lgxθ / μg

/-- Global hypergradient smoothness constant `L = L_f (1 + L_{θ^*})` (`Proposition 1`). -/
def LPhi (Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg : ℝ) : ℝ :=
  Lf Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * (1 + LThetaStar Cgxθ μg)

/-- Heterogeneity multiplier `C_1 = 4 + 4 C_{g,xθ}^2 / μ_g^2` (`Lemma 1`). -/
def heterogeneityC1 (μg Cgxθ : ℝ) : ℝ :=
  4 + 4 * (Cgxθ ^ 2 / μg ^ 2)

/-- Heterogeneity multiplier `C_2` (`Lemma 1`). -/
def heterogeneityC2 (μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ : ℝ) : ℝ :=
  4 * (4 * (Cfθ ^ 2 * Cgxθ ^ 2 / μg ^ 4) + 4 * (Cfθ ^ 2 / μg ^ 2) +
    (Lfx ^ 2 / μg ^ 2 + Lfθ ^ 2 * Cgxθ ^ 2 / μg ^ 4 +
      (4 * (Cfθ ^ 2 * Cgxθ ^ 2 * Lgθθ ^ 2 / μg ^ 6) +
        4 * (Cfθ ^ 2 * Lgxθ ^ 2 / μg ^ 4))))

/-- Overall hypergradient heterogeneity bound `b^2 = C_1 b_f^2 + C_2 b_g^2` (`Lemma 1`). -/
def heterogeneityB2 (μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq : ℝ) : ℝ :=
  heterogeneityC1 μg Cgxθ * bfSq +
    heterogeneityC2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ * bgSq

/-- Surrogate hypergradient difference constant `L_{fg,x} = 2 L_{f,x}^2 + 4 M^2 L_{g,xθ}^2`. -/
def Lfgx (Lfx Cfθ μg Lgxθ : ℝ) : ℝ :=
  2 * Lfx ^ 2 + 4 * (boundM Cfθ μg) ^ 2 * Lgxθ ^ 2

/-- Hv difference constant `L_{fg,θ} = 2 L_{f,θ}^2 + 4 M^2 L_{g,θθ}^2`. -/
def Lfgθ (Lfθ Cfθ μg Lgθθ : ℝ) : ℝ :=
  2 * Lfθ ^ 2 + 4 * (boundM Cfθ μg) ^ 2 * Lgθθ ^ 2

/-- Contraction rate parameter `ω_θ = μ_g L_{g,θ} / (2 (μ_g + L_{g,θ}))`. -/
def omegaTheta (μg Lgθ : ℝ) : ℝ :=
  μg * Lgθ / (2 * (μg + Lgθ))

/-- Combined Lyapunov constant `φ`. -/
def lyapunovPhi (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ : ℝ) : ℝ :=
  (Lfgx Lfx Cfθ μg Lgxθ +
      32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
    (1 + 4 * Lgθ ^ 2 / (omegaTheta μg Lgθ) ^ 2)

/-- Definitional expansion of `boundM`. -/
theorem boundM_def (Cfθ μg : ℝ) : boundM Cfθ μg = Cfθ / μg := rfl

/-- Definitional expansion of `LThetaStar`. -/
theorem lThetaStar_def (Cgxθ μg : ℝ) : LThetaStar Cgxθ μg = Cgxθ / μg := rfl

/-- Definitional expansion of `Lv`. -/
theorem lv_def (Lfθ Cfθ Lgθθ μg : ℝ) :
    Lv Lfθ Cfθ Lgθθ μg = Lfθ / μg + Cfθ * Lgθθ / μg ^ 2 := rfl

/-- Definitional expansion of `LvStar`. -/
theorem lvStar_def (Lfθ Cfθ Lgθθ Cgxθ μg : ℝ) :
    LvStar Lfθ Cfθ Lgθθ Cgxθ μg = Lv Lfθ Cfθ Lgθθ μg * (1 + LThetaStar Cgxθ μg) := rfl

/-- Definitional expansion of `Lf`. -/
theorem lf_def (Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg : ℝ) :
    Lf Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg =
      Lfx + Cgxθ * Lv Lfθ Cfθ Lgθθ μg + Cfθ * Lgxθ / μg := rfl

/-- Definitional expansion of `LPhi`. -/
theorem lPhi_def (Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg : ℝ) :
    LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg =
      Lf Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * (1 + LThetaStar Cgxθ μg) := rfl

/-- Definitional expansion of `heterogeneityC1`. -/
theorem heterogeneityC1_def (μg Cgxθ : ℝ) :
    heterogeneityC1 μg Cgxθ = 4 + 4 * (Cgxθ ^ 2 / μg ^ 2) := rfl

/-- Definitional expansion of `heterogeneityC2`. -/
theorem heterogeneityC2_def (μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ : ℝ) :
    heterogeneityC2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ =
      4 * (4 * (Cfθ ^ 2 * Cgxθ ^ 2 / μg ^ 4) + 4 * (Cfθ ^ 2 / μg ^ 2) +
        (Lfx ^ 2 / μg ^ 2 + Lfθ ^ 2 * Cgxθ ^ 2 / μg ^ 4 +
          (4 * (Cfθ ^ 2 * Cgxθ ^ 2 * Lgθθ ^ 2 / μg ^ 6) +
            4 * (Cfθ ^ 2 * Lgxθ ^ 2 / μg ^ 4)))) := rfl

/-- Definitional expansion of `heterogeneityB2`. -/
theorem heterogeneityB2_def (μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq : ℝ) :
    heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq =
      heterogeneityC1 μg Cgxθ * bfSq +
        heterogeneityC2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ * bgSq := rfl

/-- Definitional expansion of `Lfgx`. -/
theorem lfgx_def (Lfx Cfθ μg Lgxθ : ℝ) :
    Lfgx Lfx Cfθ μg Lgxθ = 2 * Lfx ^ 2 + 4 * (boundM Cfθ μg) ^ 2 * Lgxθ ^ 2 := rfl

/-- Definitional expansion of `Lfgθ`. -/
theorem lfgθ_def (Lfθ Cfθ μg Lgθθ : ℝ) :
    Lfgθ Lfθ Cfθ μg Lgθθ = 2 * Lfθ ^ 2 + 4 * (boundM Cfθ μg) ^ 2 * Lgθθ ^ 2 := rfl

/-- Definitional expansion of `omegaTheta`. -/
theorem omegaTheta_def (μg Lgθ : ℝ) :
    omegaTheta μg Lgθ = μg * Lgθ / (2 * (μg + Lgθ)) := rfl

/-- Definitional expansion of `lyapunovPhi`. -/
theorem lyapunovPhi_def (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ : ℝ) :
    lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ =
      (Lfgx Lfx Cfθ μg Lgxθ +
          32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
        (1 + 4 * Lgθ ^ 2 / (omegaTheta μg Lgθ) ^ 2) := rfl

end HypergradientDefinitions

end Papers.arxiv_2312_14690
