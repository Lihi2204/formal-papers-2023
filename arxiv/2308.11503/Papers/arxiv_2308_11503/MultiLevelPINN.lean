module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Aldirany, Régis Cottereau, Marc
   Laforest, and Serge Prudhomme, "Multi-level Neural Networks for Accurate Solutions of
   Boundary-Value Problems", arXiv:2308.11503, https://arxiv.org/abs/2308.11503. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import PaperLib.Analysis.PDE.RectangleSpectrum

import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Multi-Level Neural Networks for Linear Boundary-Value Problems

This module formalizes the mathematical foundations of multi-level Physics-Informed Neural Networks
(PINNs) for linear boundary-value problems, covering the residual formulation, the single-step
scaled error equation, the multi-level iterative residual-correction scheme, the fundamental
telescoping identity, exact multi-level error representation, norm contraction bounds under
stability, the inhomogeneous boundary-lift variant, continuous $L^2(\Omega)$ PINN loss
functionals, and an intended-domain instantiation on $C^2$ functions over the unit square
$(0, 1)^2$.

## Main declarations

* `pinnResidual`: PDE residual $R(u) = f - A u$ for a linear operator $A$, with
  `pinnResidual_def`, `@[simp]` lemmas, and linearity/scaling identities.
* `error_satisfies_residual_bvp`,
  `scaled_error_satisfies_residual_bvp`: unscaled and $\mu$-scaled error BVP
  equations for $e = u - \tilde{u}$.
* `scaleProd`, `levelSource`, `levelResidual`,
  `multiLevelApprox`: cumulative scaling product $\prod_{j=0}^i \mu_j$, level-$i$
  source and residual $R_i$, and multi-level approximation $\sum_{i=0}^L (\prod_{j=0}^i \mu_j)^{-1}
  \tilde{u}_i$.
* `boundary_multiLevelApprox_eq_zero`: preservation of homogeneous boundary
  conditions across all levels.
* `pinnResidual_multiLevelApprox_eq`: fundamental multi-level telescoping identity
  $R(\tilde{u}) = (\prod_{j=0}^L \mu_j)^{-1} R_L$.
* `exact_level_solution_formula`, `exact_sub_multiLevelApprox_eq`:
  exact level-$L$ solution formula and exact multi-level error representation.
* `norm_pinnResidual_multiLevelApprox_le`,
  `norm_sub_multiLevelApprox_le_of_coercive`: geometric residual and solution error
  decay bounds under per-level relative residual reduction and operator stability.
* `liftedMultiLevelApprox`, `boundary_liftedMultiLevelApprox_eq`,
  `pinnResidual_liftedMultiLevelApprox_eq`,
  `norm_sub_liftedMultiLevelApprox_le_of_coercive`: inhomogeneous boundary-lift
  formulation.
* `strongPinnLoss`, `weakPinnLoss`: continuous $L^2(\Omega)$ PINN
  loss functionals, with `strongPinnLoss_nonneg`,
  `strongPinnLoss_smul`, `strongPinnLoss_eq_zero_iff_ae`,
  `strongPinnLoss_eq_zero_iff_forall_of_continuousOn`,
  `isMinOn_strongPinnLoss_of_exact`,
  `weakPinnLoss_eq_strongPinnLoss_of_bc_zero`, and
  `strongPinnLoss_levelResidual_eq`.
* `unitSquareC2`, `unitSquareNegLaplacian`,
  `unitSquareBoundaryEval`, `norm_le_mul_norm_unitSquareNegLaplacian`,
  `unitSquare_multiLevel_witness`: concrete $C^2$ Poisson BVP instantiation on
  `TauCeti.PDE.unitSquareDomain` proving simultaneous non-vacuity of all hypotheses on a nonzero
  solution.

## Source correspondence

- Source preprint: `ms.tex`.
- Section 2.2 (`\label{subsec:PINNs}`, `\eqref{eq:residual}`, `\eqref{eq:bc}`):
  `pinnResidual`.
- Section 2.2 (`\eqref{eq:losspinn}`, `\eqref{eq:losspinn_strong_R}`):
  `weakPinnLoss`, `strongPinnLoss`,
  `weakPinnLoss_eq_strongPinnLoss_of_bc_zero`,
  `isMinOn_strongPinnLoss_of_exact`.
- Section 4 (`\label{sec:multi-nets}`, `\eqref{eq:losspinn_strong_Ri}`):
  `error_satisfies_residual_bvp`,
  `scaled_error_satisfies_residual_bvp`, `scaleProd`,
  `levelResidual`, `multiLevelApprox`,
  `boundary_multiLevelApprox_eq_zero`,
  `pinnResidual_multiLevelApprox_eq`, `exact_level_solution_formula`,
  `exact_sub_multiLevelApprox_eq`,
  `norm_pinnResidual_multiLevelApprox_le`,
  `norm_sub_multiLevelApprox_le_of_coercive`,
  `strongPinnLoss_levelResidual_eq`.
- Section 5.3 (inhomogeneous Dirichlet lift) and Section 5.4 (`\label{subsec:Poisson2D}`):
  `liftedMultiLevelApprox`, `unitSquare_multiLevel_witness`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_11503

open Filter Laplacian MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction InnerProductSpace Real Topology

/-! ### Linear BVP residuals and single-step error equations -/

section LinearBVP

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The PDE residual $f - A u$ associated with a linear operator $A : U \to_{\mathbb{R}} V$ and
source term $f \in V$. -/
def pinnResidual (A : U →ₗ[ℝ] V) (f : V) (u : U) : V := f - A u

/-- Definitional expansion of `pinnResidual` as a function. -/
theorem pinnResidual_def (A : U →ₗ[ℝ] V) (f : V) : pinnResidual A f = fun u ↦ f - A u := rfl

/-- Pointwise evaluation of `pinnResidual`. -/
theorem pinnResidual_apply (A : U →ₗ[ℝ] V) (f : V) (u : U) : pinnResidual A f u = f - A u := rfl

/-- Evaluating `pinnResidual` at $0$ recovers the source term $f$. -/
@[simp]
theorem pinnResidual_zero (A : U →ₗ[ℝ] V) (f : V) : pinnResidual A f 0 = f := by
  rw [pinnResidual_apply, map_zero, sub_zero]

/-- Evaluating `pinnResidual` at an exact solution $u$ with source $A u$ gives $0$.
-/
@[simp]
theorem pinnResidual_self (A : U →ₗ[ℝ] V) (u : U) : pinnResidual A (A u) u = 0 := by
  rw [pinnResidual_apply, sub_self]

/-- Scaling both the source term and candidate solution scales `pinnResidual`. -/
@[simp]
theorem pinnResidual_smul (A : U →ₗ[ℝ] V) (c : ℝ) (f : V) (u : U) :
    pinnResidual A (c • f) (c • u) = c • pinnResidual A f u := by
  rw [pinnResidual_apply, pinnResidual_apply, map_smul, smul_sub]

/-- Negating both the source term and candidate solution negates `pinnResidual`. -/
@[simp]
theorem pinnResidual_neg (A : U →ₗ[ℝ] V) (f : V) (u : U) :
    pinnResidual A (-f) (-u) = -pinnResidual A f u := by
  rw [pinnResidual_apply, pinnResidual_apply, map_neg, neg_sub_neg, sub_eq_add_neg, neg_sub,
    sub_eq_add_neg, add_comm]

/-- Additivity of `pinnResidual` in the source and candidate solution pair. -/
theorem pinnResidual_add (A : U →ₗ[ℝ] V) (f₁ f₂ : V) (u₁ u₂ : U) :
    pinnResidual A (f₁ + f₂) (u₁ + u₂) = pinnResidual A f₁ u₁ + pinnResidual A f₂ u₂ := by
  rw [pinnResidual_apply, pinnResidual_apply, pinnResidual_apply, map_add]; abel

/-- Subtraction property of `pinnResidual` in the source and candidate pair. -/
theorem pinnResidual_sub (A : U →ₗ[ℝ] V) (f₁ f₂ : V) (u₁ u₂ : U) :
    pinnResidual A (f₁ - f₂) (u₁ - u₂) = pinnResidual A f₁ u₁ - pinnResidual A f₂ u₂ := by
  rw [pinnResidual_apply, pinnResidual_apply, pinnResidual_apply, map_sub]; abel

/-- Updating the candidate solution by $v$ replaces the source by the residual at $u$. -/
theorem pinnResidual_pinnResidual (A : U →ₗ[ℝ] V) (f : V) (u v : U) :
    pinnResidual A (pinnResidual A f u) v = pinnResidual A f (u + v) := by
  rw [pinnResidual_apply, pinnResidual_apply, pinnResidual_apply, map_add, sub_sub]

/-- Residual of a shifted candidate $u + v$. -/
theorem pinnResidual_add_right (A : U →ₗ[ℝ] V) (f : V) (u v : U) :
    pinnResidual A f (u + v) = pinnResidual A f u - A v := by
  rw [← pinnResidual_pinnResidual, pinnResidual_apply]

/-- Residual of a difference $u - v$. -/
theorem pinnResidual_sub_right (A : U →ₗ[ℝ] V) (f : V) (u v : U) :
    pinnResidual A f (u - v) = pinnResidual A f u + A v := by
  rw [pinnResidual_apply, pinnResidual_apply, map_sub, sub_sub_eq_add_sub, add_sub_right_comm]

/-- Vanishing of `pinnResidual` characterizes exact solutions $A u = f$. -/
theorem pinnResidual_eq_zero_iff (A : U →ₗ[ℝ] V) (f : V) (u : U) :
    pinnResidual A f u = 0 ↔ A u = f := by rw [pinnResidual_apply, sub_eq_zero, eq_comm]

/-- For an exact solution $A u = f$, the residual of $\tilde{u}$ equals $A (u - \tilde{u})$. -/
theorem pinnResidual_sub_exact (A : U →ₗ[ℝ] V) {f : V} {u : U} (hu : A u = f) (uTilde : U) :
    pinnResidual A f uTilde = A (u - uTilde) := by rw [pinnResidual_apply, ← hu, map_sub]

/-- **Single-step error BVP equations.** If $u$ solves $A u = f$, $B u = 0$ and $\tilde{u}$
strongly satisfies $B \tilde{u} = 0$, then $e := u - \tilde{u}$ solves $A e = R(\tilde{u})$ with
$B e = 0$, and for every $\mu \in \mathbb{R}$ the scaled error $\mu e$ solves
$\mu R(\tilde{u}) - A(\mu e) = 0$ with $B(\mu e) = 0$. -/
theorem error_satisfies_residual_bvp (A : U →ₗ[ℝ] V) (B : U →ₗ[ℝ] W) (f : V)
    {u uTilde : U} (hAu : A u = f) (hBu : B u = 0) (hBuTilde : B uTilde = 0) :
    (A (u - uTilde) = pinnResidual A f uTilde ∧ B (u - uTilde) = 0) ∧
      ∀ μ : ℝ, μ • pinnResidual A f uTilde - A (μ • (u - uTilde)) = 0 ∧
        B (μ • (u - uTilde)) = 0 := by
  have hAe : A (u - uTilde) = pinnResidual A f uTilde := (pinnResidual_sub_exact A hAu uTilde).symm
  have hBe : B (u - uTilde) = 0 := by rw [map_sub, hBu, hBuTilde, sub_zero]
  refine ⟨⟨hAe, hBe⟩, fun μ ↦ ?_⟩
  rw [map_smul, map_smul, hAe, hBe, sub_self, smul_zero]; exact ⟨rfl, rfl⟩

/-- Scaled single-step error equation for a fixed scaling factor $\mu \in \mathbb{R}$. -/
theorem scaled_error_satisfies_residual_bvp (A : U →ₗ[ℝ] V) (B : U →ₗ[ℝ] W) (f : V)
    {u uTilde : U} (μ : ℝ) (hAu : A u = f) (hBu : B u = 0) (hBuTilde : B uTilde = 0) :
    μ • pinnResidual A f uTilde - A (μ • (u - uTilde)) = 0 ∧ B (μ • (u - uTilde)) = 0 :=
  (error_satisfies_residual_bvp A B f hAu hBu hBuTilde).2 μ

end LinearBVP

/-! ### Multi-level iterative residual-correction scheme -/

section MultiLevelScheme

/-- Cumulative scaling product $\prod_{j=0}^i \mu_j$ up to level $i$. -/
def scaleProd (μ : ℕ → ℝ) (i : ℕ) : ℝ := ∏ j ∈ Finset.range (i + 1), μ j

/-- Definitional expansion of `scaleProd`. -/
theorem scaleProd_def (μ : ℕ → ℝ) (i : ℕ) : scaleProd μ i = ∏ j ∈ Finset.range (i + 1), μ j := rfl

/-- At level $0$, `scaleProd` equals $\mu_0$. -/
@[simp]
theorem scaleProd_zero (μ : ℕ → ℝ) : scaleProd μ 0 = μ 0 := by simp [scaleProd_def]

/-- Inductive step for `scaleProd`. -/
@[simp]
theorem scaleProd_succ (μ : ℕ → ℝ) (i : ℕ) :
    scaleProd μ (i + 1) = scaleProd μ i * μ (i + 1) := by
  rw [scaleProd_def, scaleProd_def, Finset.prod_range_succ]

/-- `scaleProd μ i` vanishes iff some $\mu_j$ with $j \le i$ vanishes. -/
@[simp]
theorem scaleProd_eq_zero_iff (μ : ℕ → ℝ) (i : ℕ) : scaleProd μ i = 0 ↔ ∃ j ≤ i, μ j = 0 := by
  simp [scaleProd_def, Finset.prod_eq_zero_iff]

/-- If $\mu_j \neq 0$ for all $j \le i$, then `scaleProd μ i ≠ 0`. -/
theorem scaleProd_ne_zero {μ : ℕ → ℝ} {i : ℕ} (hμ : ∀ j ≤ i, μ j ≠ 0) : scaleProd μ i ≠ 0 := by
  intro h; obtain ⟨j, hj, h0⟩ := (scaleProd_eq_zero_iff μ i).1 h; exact hμ j hj h0

/-- If $\mu_j > 0$ for all $j \le i$, then `scaleProd μ i > 0`. -/
theorem scaleProd_pos {μ : ℕ → ℝ} {i : ℕ} (hμ : ∀ j ≤ i, 0 < μ j) : 0 < scaleProd μ i := by
  rw [scaleProd_def]
  exact Finset.prod_pos fun j hj ↦ hμ j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

section AlgebraicScheme

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Level-$i$ residual sequence $R_i$ defined recursively by $R_0 = \mu_0 f - A \tilde{u}_0$ and
$R_{i+1} = \mu_{i+1} R_i - A \tilde{u}_{i+1}$. -/
def levelResidual (A : U →ₗ[ℝ] V) (f : V) (μ : ℕ → ℝ) (uTilde : ℕ → U) : ℕ → V
  | 0 => μ 0 • f - A (uTilde 0)
  | i + 1 => μ (i + 1) • levelResidual A f μ uTilde i - A (uTilde (i + 1))

/-- Base-level residual $R_0 = \mu_0 f - A \tilde{u}_0$. -/
@[simp]
theorem levelResidual_zero (A : U →ₗ[ℝ] V) (f : V) (μ : ℕ → ℝ) (uTilde : ℕ → U) :
    levelResidual A f μ uTilde 0 = μ 0 • f - A (uTilde 0) := rfl

/-- Recursive step $R_{i+1} = \mu_{i+1} R_i - A \tilde{u}_{i+1}$. -/
@[simp]
theorem levelResidual_succ (A : U →ₗ[ℝ] V) (f : V) (μ : ℕ → ℝ) (uTilde : ℕ → U) (i : ℕ) :
    levelResidual A f μ uTilde (i + 1) =
      μ (i + 1) • levelResidual A f μ uTilde i - A (uTilde (i + 1)) := rfl

/-- Unscaled source term entering level $i$: $f$ at $i = 0$ and $R_{i-1}$ at $i \ge 1$. -/
def levelSource (A : U →ₗ[ℝ] V) (f : V) (μ : ℕ → ℝ) (uTilde : ℕ → U) : ℕ → V
  | 0 => f
  | i + 1 => levelResidual A f μ uTilde i

/-- At level $0$, `levelSource` is the original source $f$. -/
@[simp]
theorem levelSource_zero (A : U →ₗ[ℝ] V) (f : V) (μ : ℕ → ℝ) (uTilde : ℕ → U) :
    levelSource A f μ uTilde 0 = f := rfl

/-- At level $i + 1$, `levelSource` is the level-$i$ residual $R_i$. -/
@[simp]
theorem levelSource_succ (A : U →ₗ[ℝ] V) (f : V) (μ : ℕ → ℝ) (uTilde : ℕ → U) (i : ℕ) :
    levelSource A f μ uTilde (i + 1) = levelResidual A f μ uTilde i := rfl

/-- Every level residual equals the `pinnResidual` against the $\mu_i$-scaled level source. -/
theorem levelResidual_eq_pinnResidual (A : U →ₗ[ℝ] V) (f : V) (μ : ℕ → ℝ) (uTilde : ℕ → U)
    (i : ℕ) :
    levelResidual A f μ uTilde i =
      pinnResidual A (μ i • levelSource A f μ uTilde i) (uTilde i) := by cases i <;> rfl

/-- Multi-level approximation $\tilde{u}^{(L)} = \sum_{i=0}^L (\prod_{j=0}^i \mu_j)^{-1}
\tilde{u}_i$. -/
def multiLevelApprox (μ : ℕ → ℝ) (uTilde : ℕ → U) (L : ℕ) : U :=
  ∑ i ∈ Finset.range (L + 1), (scaleProd μ i)⁻¹ • uTilde i

/-- Definitional expansion of `multiLevelApprox`. -/
theorem multiLevelApprox_def (μ : ℕ → ℝ) (uTilde : ℕ → U) (L : ℕ) :
    multiLevelApprox μ uTilde L = ∑ i ∈ Finset.range (L + 1), (scaleProd μ i)⁻¹ • uTilde i := rfl

/-- At level $0$, `multiLevelApprox` is $\mu_0^{-1} \tilde{u}_0$. -/
@[simp]
theorem multiLevelApprox_zero (μ : ℕ → ℝ) (uTilde : ℕ → U) :
    multiLevelApprox μ uTilde 0 = (μ 0)⁻¹ • uTilde 0 := by simp [multiLevelApprox_def]

/-- Inductive update for `multiLevelApprox`. -/
@[simp]
theorem multiLevelApprox_succ (μ : ℕ → ℝ) (uTilde : ℕ → U) (L : ℕ) :
    multiLevelApprox μ uTilde (L + 1) =
      multiLevelApprox μ uTilde L + (scaleProd μ (L + 1))⁻¹ • uTilde (L + 1) := by
  rw [multiLevelApprox_def, multiLevelApprox_def, Finset.sum_range_succ]

/-- Strong boundary condition preservation: if $B \tilde{u}_i = 0$ for all $i \le L$, then
$B \tilde{u}^{(L)} = 0$. -/
theorem boundary_multiLevelApprox_eq_zero (B : U →ₗ[ℝ] W) (μ : ℕ → ℝ) (uTilde : ℕ → U)
    {L : ℕ} (hB : ∀ i ≤ L, B (uTilde i) = 0) : B (multiLevelApprox μ uTilde L) = 0 := by
  rw [multiLevelApprox_def, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [map_smul, hB i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), smul_zero]

/-- **Fundamental Multi-level Telescoping Theorem.** Whenever $\mu_i \neq 0$ for all $i \le L$,
the global PDE residual of `multiLevelApprox μ uTilde L` equals the level-$L$
residual divided by the cumulative scaling product $\prod_{j=0}^L \mu_j$. -/
theorem pinnResidual_multiLevelApprox_eq (A : U →ₗ[ℝ] V) (f : V) (μ : ℕ → ℝ) (uTilde : ℕ → U)
    {L : ℕ} (hμ : ∀ i ≤ L, μ i ≠ 0) :
    pinnResidual A f (multiLevelApprox μ uTilde L) =
      (scaleProd μ L)⁻¹ • levelResidual A f μ uTilde L := by
  induction L with
  | zero =>
    rw [multiLevelApprox_zero, pinnResidual_apply, map_smul, scaleProd_zero, levelResidual_zero,
      smul_sub, smul_smul, inv_mul_cancel₀ (hμ 0 le_rfl), one_smul]
  | succ k ih =>
    have hμk : ∀ i ≤ k, μ i ≠ 0 := fun i hi ↦ hμ i (Nat.le_succ_of_le hi)
    rw [multiLevelApprox_succ, pinnResidual_add_right, ih hμk, map_smul, levelResidual_succ,
      smul_sub, scaleProd_succ, mul_inv_rev]
    congr 1
    have hμs : μ (k + 1) ≠ 0 := hμ (k + 1) le_rfl
    rw [smul_smul]
    congr 1
    field_simp

/-- **Exact level-$L$ solution formula.** Under operator uniqueness $\ker A \cap \ker B = \{0\}$,
an exact level-$L$ solution $u_L$ of $A u_L = \mu_L \cdot \text{levelSource}_L$, $B u_L = 0$ equals
$(\prod_{j=0}^L \mu_j) (u - \sum_{i=0}^{L-1} (\prod_{j=0}^i \mu_j)^{-1} \tilde{u}_i)$. -/
theorem exact_level_solution_formula (A : U →ₗ[ℝ] V) (B : U →ₗ[ℝ] W) (f : V) (μ : ℕ → ℝ)
    (uTilde : ℕ → U) {L : ℕ} {u uL : U} (hAu : A u = f) (hBu : B u = 0)
    (hμ : ∀ i ≤ L, μ i ≠ 0) (hB : ∀ i ≤ L, B (uTilde i) = 0)
    (huniq : ∀ v : U, A v = 0 → B v = 0 → v = 0)
    (hAuL : A uL = μ L • levelSource A f μ uTilde L) (hBuL : B uL = 0) :
    uL = scaleProd μ L • (u - ∑ i ∈ Finset.range L, (scaleProd μ i)⁻¹ • uTilde i) := by
  have hAeq : A (uL - scaleProd μ L •
      (u - ∑ i ∈ Finset.range L, (scaleProd μ i)⁻¹ • uTilde i)) = 0 := by
    rw [map_sub, hAuL, map_smul, map_sub, hAu]
    cases L with
    | zero => simp [sub_self]
    | succ k =>
      have hμk : ∀ i ≤ k, μ i ≠ 0 := fun i hi ↦ hμ i (Nat.le_succ_of_le hi)
      have hpk : scaleProd μ k ≠ 0 := scaleProd_ne_zero hμk
      have hres := pinnResidual_multiLevelApprox_eq A f μ uTilde hμk
      rw [pinnResidual_apply, multiLevelApprox_def] at hres
      rw [Finset.sum_range_succ, ← Finset.sum_range_succ, hres, levelSource_succ, scaleProd_succ,
        smul_smul, mul_comm (scaleProd μ k), mul_assoc, mul_inv_cancel₀ hpk, mul_one, sub_self]
  have hBeq : B (uL - scaleProd μ L •
      (u - ∑ i ∈ Finset.range L, (scaleProd μ i)⁻¹ • uTilde i)) = 0 := by
    rw [map_sub, hBuL, map_smul, map_sub, hBu, map_sum]
    have hsum0 : ∑ i ∈ Finset.range L, B ((scaleProd μ i)⁻¹ • uTilde i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [map_smul, hB i ((Finset.mem_range.1 hi).trans_le (Nat.le_refl L)).le, smul_zero]
    rw [hsum0, sub_zero, smul_zero, sub_zero]
  exact sub_eq_zero.1 (huniq _ hAeq hBeq)

/-- At level $0$, the exact level-$0$ solution satisfies $u_0 = \mu_0 u$. -/
theorem exact_level_solution_formula_zero (A : U →ₗ[ℝ] V) (B : U →ₗ[ℝ] W) (f : V) (μ : ℕ → ℝ)
    {u u₀ : U} (hAu : A u = f) (hBu : B u = 0)
    (huniq : ∀ v : U, A v = 0 → B v = 0 → v = 0)
    (hAu₀ : A u₀ = μ 0 • f) (hBu₀ : B u₀ = 0) :
    u₀ = μ 0 • u := by
  have hA : A (u₀ - μ 0 • u) = 0 := by rw [map_sub, map_smul, hAu, hAu₀, sub_self]
  have hB : B (u₀ - μ 0 • u) = 0 := by rw [map_sub, map_smul, hBu, hBu₀, smul_zero, sub_zero]
  exact sub_eq_zero.1 (huniq _ hA hB)

/-- At level $k + 1$, the exact correction satisfies
$u_{k+1} = (\prod_{j=0}^{k+1} \mu_j)(u - \tilde{u}^{(k)})$. -/
theorem exact_level_solution_formula_succ (A : U →ₗ[ℝ] V) (B : U →ₗ[ℝ] W) (f : V) (μ : ℕ → ℝ)
    (uTilde : ℕ → U) {k : ℕ} {u uSucc : U} (hAu : A u = f) (hBu : B u = 0)
    (hμ : ∀ i ≤ k + 1, μ i ≠ 0) (hB : ∀ i ≤ k + 1, B (uTilde i) = 0)
    (huniq : ∀ v : U, A v = 0 → B v = 0 → v = 0)
    (hAuSucc : A uSucc = μ (k + 1) • levelResidual A f μ uTilde k) (hBuSucc : B uSucc = 0) :
    uSucc = scaleProd μ (k + 1) • (u - multiLevelApprox μ uTilde k) :=
  exact_level_solution_formula A B f μ uTilde hAu hBu hμ hB huniq hAuSucc hBuSucc

/-- **Exact Multi-level Error Representation.** Under operator uniqueness
$\ker A \cap \ker B = \{0\}$, if $u_L$ solves the exact level-$L$ BVP, then the total error
satisfies $u - \tilde{u}^{(L)} = (\prod_{j=0}^L \mu_j)^{-1} (u_L - \tilde{u}_L)$. -/
theorem exact_sub_multiLevelApprox_eq (A : U →ₗ[ℝ] V) (B : U →ₗ[ℝ] W) (f : V) (μ : ℕ → ℝ)
    (uTilde : ℕ → U) {L : ℕ} {u uL : U} (hAu : A u = f) (hBu : B u = 0)
    (hμ : ∀ i ≤ L, μ i ≠ 0) (hB : ∀ i ≤ L, B (uTilde i) = 0)
    (huniq : ∀ v : U, A v = 0 → B v = 0 → v = 0)
    (hAuL : A uL = μ L • levelSource A f μ uTilde L) (hBuL : B uL = 0) :
    u - multiLevelApprox μ uTilde L = (scaleProd μ L)⁻¹ • (uL - uTilde L) := by
  have huL := exact_level_solution_formula A B f μ uTilde hAu hBu hμ hB huniq hAuL hBuL
  rw [huL, smul_sub, smul_smul, inv_mul_cancel₀ (scaleProd_ne_zero hμ), one_smul, sub_sub]
  congr 1
  rw [multiLevelApprox_def, Finset.sum_range_succ]

end AlgebraicScheme

section NormedConvergence

variable {U V W : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup W] [Module ℝ W]

private lemma norm_levelResidual_le (A : U →ₗ[ℝ] V) (f : V) (μ : ℕ → ℝ) (uTilde : ℕ → U)
    (ρ : ℕ → ℝ) {L : ℕ} (hρ_nonneg : ∀ i ≤ L, 0 ≤ ρ i)
    (hρ : ∀ i ≤ L, ‖levelResidual A f μ uTilde i‖ ≤
      ρ i * ‖μ i • levelSource A f μ uTilde i‖) :
    ‖levelResidual A f μ uTilde L‖ ≤
      (∏ i ∈ Finset.range (L + 1), ρ i) * |scaleProd μ L| * ‖f‖ := by
  induction L with
  | zero =>
    have h0 := hρ 0 le_rfl
    rw [levelSource_zero, norm_smul, Real.norm_eq_abs] at h0
    simpa [scaleProd_zero, mul_assoc] using h0
  | succ k ih =>
    have ihk := ih (fun i hi ↦ hρ_nonneg i (Nat.le_succ_of_le hi))
      (fun i hi ↦ hρ i (Nat.le_succ_of_le hi))
    have hs : ‖levelResidual A f μ uTilde (k + 1)‖ ≤
        ρ (k + 1) * |μ (k + 1)| * ‖levelResidual A f μ uTilde k‖ := by
      simpa [levelSource_succ, norm_smul, Real.norm_eq_abs, mul_assoc] using hρ (k + 1) le_rfl
    have hmul := mul_le_mul_of_nonneg_left ihk
      (mul_nonneg (hρ_nonneg (k + 1) le_rfl) (abs_nonneg (μ (k + 1))))
    calc ‖levelResidual A f μ uTilde (k + 1)‖
        ≤ ρ (k + 1) * |μ (k + 1)| * ‖levelResidual A f μ uTilde k‖ := hs
      _ ≤ ρ (k + 1) * |μ (k + 1)| *
            ((∏ i ∈ Finset.range (k + 1), ρ i) * |scaleProd μ k| * ‖f‖) := hmul
      _ = (∏ i ∈ Finset.range (k + 1 + 1), ρ i) * |scaleProd μ (k + 1)| * ‖f‖ := by
          nth_rw 2 [Finset.prod_range_succ]
          rw [scaleProd_succ, abs_mul]; ring

/-- **Geometric decay of the multi-level PDE residual.** If each level $i \le L$ reduces the
scaled residual by relative factor $\rho_i \ge 0$, then
$\|R(\tilde{u}^{(L)})\| \le (\prod_{i=0}^L \rho_i) \|f\|$. -/
theorem norm_pinnResidual_multiLevelApprox_le (A : U →ₗ[ℝ] V) (f : V) (μ : ℕ → ℝ)
    (uTilde : ℕ → U) (ρ : ℕ → ℝ) {L : ℕ} (hμ : ∀ i ≤ L, μ i ≠ 0)
    (hρ_nonneg : ∀ i ≤ L, 0 ≤ ρ i)
    (hρ : ∀ i ≤ L, ‖levelResidual A f μ uTilde i‖ ≤
      ρ i * ‖μ i • levelSource A f μ uTilde i‖) :
    ‖pinnResidual A f (multiLevelApprox μ uTilde L)‖ ≤
      (∏ i ∈ Finset.range (L + 1), ρ i) * ‖f‖ := by
  rw [pinnResidual_multiLevelApprox_eq A f μ uTilde hμ, norm_smul, Real.norm_eq_abs, abs_inv]
  have hprod_ne : |scaleProd μ L| ≠ 0 := abs_ne_zero.2 (scaleProd_ne_zero hμ)
  have hle := mul_le_mul_of_nonneg_left (norm_levelResidual_le A f μ uTilde ρ hρ_nonneg hρ)
    (inv_nonneg.2 (abs_nonneg (scaleProd μ L)))
  refine hle.trans_eq ?_
  field_simp

/-- **Geometric error convergence under stability.** Under an a priori stability bound
$\|v\| \le C \|A v\|$ on $\ker B$ ($C \ge 0$), per-level relative residual reduction factors
$\rho_i \ge 0$ imply $\|u - \tilde{u}^{(L)}\| \le C (\prod_{i=0}^L \rho_i) \|f\|$. -/
theorem norm_sub_multiLevelApprox_le_of_coercive (A : U →ₗ[ℝ] V) (B : U →ₗ[ℝ] W) (f : V)
    (μ : ℕ → ℝ) (uTilde : ℕ → U) (ρ : ℕ → ℝ) {L : ℕ} {u : U} {C : ℝ}
    (hAu : A u = f) (hBu : B u = 0) (hBuTilde : ∀ i ≤ L, B (uTilde i) = 0)
    (hμ : ∀ i ≤ L, μ i ≠ 0) (hρ_nonneg : ∀ i ≤ L, 0 ≤ ρ i)
    (hρ : ∀ i ≤ L, ‖levelResidual A f μ uTilde i‖ ≤
      ρ i * ‖μ i • levelSource A f μ uTilde i‖)
    (hC_nonneg : 0 ≤ C) (hstab : ∀ v : U, B v = 0 → ‖v‖ ≤ C * ‖A v‖) :
    ‖u - multiLevelApprox μ uTilde L‖ ≤ C * (∏ i ∈ Finset.range (L + 1), ρ i) * ‖f‖ := by
  have hB_err : B (u - multiLevelApprox μ uTilde L) = 0 := by
    rw [map_sub, hBu, boundary_multiLevelApprox_eq_zero B μ uTilde hBuTilde, sub_zero]
  have hA_err : A (u - multiLevelApprox μ uTilde L) =
      pinnResidual A f (multiLevelApprox μ uTilde L) :=
    (pinnResidual_sub_exact A hAu _).symm
  have hst := hstab _ hB_err
  rw [hA_err] at hst
  have hres := mul_le_mul_of_nonneg_left
    (norm_pinnResidual_multiLevelApprox_le A f μ uTilde ρ hμ hρ_nonneg hρ) hC_nonneg
  refine hst.trans (hres.trans_eq ?_); ring

end NormedConvergence

section BoundaryLift

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Inhomogeneous boundary-lifted multi-level approximation $\bar{u} + \tilde{u}^{(L)}$. -/
def liftedMultiLevelApprox (uBar : U) (μ : ℕ → ℝ) (uTilde : ℕ → U) (L : ℕ) : U :=
  uBar + multiLevelApprox μ uTilde L

/-- Definitional expansion of `liftedMultiLevelApprox`. -/
theorem liftedMultiLevelApprox_def (uBar : U) (μ : ℕ → ℝ) (uTilde : ℕ → U) (L : ℕ) :
    liftedMultiLevelApprox uBar μ uTilde L = uBar + multiLevelApprox μ uTilde L := (rfl)

/-- If each correction satisfies $B \tilde{u}_i = 0$, the lifted approximation preserves
$B \bar{u}$. -/
theorem boundary_liftedMultiLevelApprox_eq (B : U →ₗ[ℝ] W) (uBar : U) (μ : ℕ → ℝ)
    (uTilde : ℕ → U) {L : ℕ} (hB : ∀ i ≤ L, B (uTilde i) = 0) :
    B (liftedMultiLevelApprox uBar μ uTilde L) = B uBar := by
  rw [liftedMultiLevelApprox_def, map_add, boundary_multiLevelApprox_eq_zero B μ uTilde hB,
    add_zero]

/-- **Telescoping identity for the lifted multi-level approximation.** The PDE residual of
$\bar{u} + \tilde{u}^{(L)}$ telescopes onto the lifted level residual with source $f - A \bar{u}$.
-/
theorem pinnResidual_liftedMultiLevelApprox_eq (A : U →ₗ[ℝ] V) (f : V) (uBar : U) (μ : ℕ → ℝ)
    (uTilde : ℕ → U) {L : ℕ} (hμ : ∀ i ≤ L, μ i ≠ 0) :
    pinnResidual A f (liftedMultiLevelApprox uBar μ uTilde L) =
      (scaleProd μ L)⁻¹ • levelResidual A (f - A uBar) μ uTilde L := by
  rw [liftedMultiLevelApprox_def, ← pinnResidual_pinnResidual, pinnResidual_apply A f uBar,
    pinnResidual_multiLevelApprox_eq A (f - A uBar) μ uTilde hμ]

end BoundaryLift

section NormedBoundaryLift

variable {U V W : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Geometric error convergence for inhomogeneous boundary lifts.** If $A u = f$,
$B u = B \bar{u}$, and each correction vanishes on $\ker B$, the lifted multi-level error decays
geometrically with respect to $\|f - A \bar{u}\|$. -/
theorem norm_sub_liftedMultiLevelApprox_le_of_coercive (A : U →ₗ[ℝ] V) (B : U →ₗ[ℝ] W) (f : V)
    (uBar : U) (μ : ℕ → ℝ) (uTilde : ℕ → U) (ρ : ℕ → ℝ) {L : ℕ} {u : U} {C : ℝ}
    (hAu : A u = f) (hBu : B u = B uBar) (hBuTilde : ∀ i ≤ L, B (uTilde i) = 0)
    (hμ : ∀ i ≤ L, μ i ≠ 0) (hρ_nonneg : ∀ i ≤ L, 0 ≤ ρ i)
    (hρ : ∀ i ≤ L, ‖levelResidual A (f - A uBar) μ uTilde i‖ ≤
      ρ i * ‖μ i • levelSource A (f - A uBar) μ uTilde i‖)
    (hC_nonneg : 0 ≤ C) (hstab : ∀ v : U, B v = 0 → ‖v‖ ≤ C * ‖A v‖) :
    ‖u - liftedMultiLevelApprox uBar μ uTilde L‖ ≤
      C * (∏ i ∈ Finset.range (L + 1), ρ i) * ‖f - A uBar‖ := by
  have hAu_lift : A (u - uBar) = f - A uBar := by rw [map_sub, hAu]
  have hBu_lift : B (u - uBar) = 0 := by rw [map_sub, hBu, sub_self]
  rw [liftedMultiLevelApprox_def, ← sub_sub]
  exact norm_sub_multiLevelApprox_le_of_coercive A B (f - A uBar) μ uTilde ρ
    hAu_lift hBu_lift hBuTilde hμ hρ_nonneg hρ hC_nonneg hstab

end NormedBoundaryLift

end MultiLevelScheme

/-! ### Continuous $L^2(\Omega)$ PINN loss functionals -/

section ContinuousPINNLoss

variable {d : ℕ}

/-- Continuous strong-BC $L^2(\Omega)$ PINN loss $\int_\Omega R(x)^2\,dx$ over an open domain
$\Omega \subseteq \mathbb{R}^d$. -/
def strongPinnLoss (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (R : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (R x) ^ 2

/-- Definitional expansion of `strongPinnLoss`. -/
theorem strongPinnLoss_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (R : EuclideanSpace ℝ (Fin d) → ℝ) :
    strongPinnLoss Ω R = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (R x) ^ 2 := rfl

/-- Continuous weak-BC PINN loss $w_r \int_\Omega R(x)^2\,dx + w_{bc} \cdot \mathrm{bcPenalty}$. -/
def weakPinnLoss (Ω : Opens (EuclideanSpace ℝ (Fin d))) (wr wbc : ℝ)
    (R : EuclideanSpace ℝ (Fin d) → ℝ) (bcPenalty : ℝ) : ℝ :=
  wr * strongPinnLoss Ω R + wbc * bcPenalty

/-- Definitional expansion of `weakPinnLoss`. -/
theorem weakPinnLoss_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (wr wbc : ℝ)
    (R : EuclideanSpace ℝ (Fin d) → ℝ) (bcPenalty : ℝ) :
    weakPinnLoss Ω wr wbc R bcPenalty = wr * strongPinnLoss Ω R + wbc * bcPenalty := rfl

/-- Nonnegativity of `strongPinnLoss`. -/
theorem strongPinnLoss_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (R : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ strongPinnLoss Ω R :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Quadratic scaling of `strongPinnLoss` under scalar multiplication. -/
theorem strongPinnLoss_smul (Ω : Opens (EuclideanSpace ℝ (Fin d))) (μ : ℝ)
    (R : EuclideanSpace ℝ (Fin d) → ℝ) :
    strongPinnLoss Ω (μ • R) = μ ^ 2 * strongPinnLoss Ω R := by
  simp only [strongPinnLoss_def, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]

/-- An integrable squared residual has zero `strongPinnLoss` iff it vanishes almost
everywhere on $\Omega$. -/
theorem strongPinnLoss_eq_zero_iff_ae (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {R : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : IntegrableOn (fun x ↦ (R x) ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    strongPinnLoss Ω R = 0 ↔
      ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), R x = 0 := by
  rw [strongPinnLoss_def, integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (R x)) hR]
  refine ⟨fun hae ↦ hae.mono fun x hx ↦ sq_eq_zero_iff.1 hx,
    fun hae ↦ hae.mono fun x hx ↦ ?_⟩; simp [hx]

/-- A residual that is continuous on the open set $\Omega$ with integrable square has zero
`strongPinnLoss` iff it vanishes pointwise everywhere on $\Omega$. -/
theorem strongPinnLoss_eq_zero_iff_forall_of_continuousOn (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {R : EuclideanSpace ℝ (Fin d) → ℝ}
    (hRint : IntegrableOn (fun x ↦ (R x) ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hRc : ContinuousOn R (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    strongPinnLoss Ω R = 0 ↔ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), R x = 0 := by
  rw [strongPinnLoss_eq_zero_iff_ae Ω hRint]
  refine ⟨fun hae x hx ↦ ?_, fun hall ↦ ?_⟩
  · exact Measure.eqOn_open_of_ae_eq (μ := volume) hae Ω.isOpen hRc continuousOn_const hx
  · exact (ae_restrict_iff' Ω.isOpen.measurableSet).2 (Eventually.of_forall hall)

/-- Any function solving $A u = f$ pointwise on $\Omega$ is a global minimizer of
`strongPinnLoss` over any candidate subset $S$. -/
theorem isMinOn_strongPinnLoss_of_exact {U : Type*} [AddCommGroup U] [Module ℝ U]
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (S : Set U) {u : U}
    (hu : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), A u x = f x) :
    IsMinOn (fun v ↦ strongPinnLoss Ω (pinnResidual A f v)) S u := by
  intro v _
  change strongPinnLoss Ω (pinnResidual A f u) ≤ strongPinnLoss Ω (pinnResidual A f v)
  have hzero : strongPinnLoss Ω (pinnResidual A f u) = 0 := by
    rw [strongPinnLoss_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [pinnResidual_apply, Pi.sub_apply, hu x hx, sub_self, sq, mul_zero]
  rw [hzero]; exact strongPinnLoss_nonneg Ω (pinnResidual A f v)

/-- When the boundary penalty vanishes and $w_r = 1$, `weakPinnLoss` reduces to
`strongPinnLoss`. -/
theorem weakPinnLoss_eq_strongPinnLoss_of_bc_zero (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (wbc : ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakPinnLoss Ω 1 wbc R 0 = strongPinnLoss Ω R := by
  rw [weakPinnLoss_def, one_mul, mul_zero, add_zero]

/-- **Multi-level loss proportionality.** The level-$L$ strong PINN loss equals
$(\prod_{j=0}^L \mu_j)^2$ times the strong PINN loss of the multi-level approximation. -/
theorem strongPinnLoss_levelResidual_eq {U : Type*} [AddCommGroup U] [Module ℝ U]
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ → ℝ) (uTilde : ℕ → U) {L : ℕ}
    (hμ : ∀ i ≤ L, μ i ≠ 0) :
    strongPinnLoss Ω (levelResidual A f μ uTilde L) =
      (scaleProd μ L) ^ 2 * strongPinnLoss Ω (pinnResidual A f (multiLevelApprox μ uTilde L)) := by
  have hscale : levelResidual A f μ uTilde L =
      scaleProd μ L • pinnResidual A f (multiLevelApprox μ uTilde L) := by
    rw [pinnResidual_multiLevelApprox_eq A f μ uTilde hμ, smul_smul,
      mul_inv_cancel₀ (scaleProd_ne_zero hμ), one_smul]
  rw [hscale, strongPinnLoss_smul]

end ContinuousPINNLoss

/-! ### Genuine 2D Poisson instantiation on the unit square -/

section UnitSquareInstantiation

open TauCeti.PDE

/-- Closure of `TauCeti.PDE.unitSquareDomain` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareClosure : Set (EuclideanSpace ℝ (Fin 2)) :=
  closure (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))

/-- Compactness of `unitSquareClosure`. -/
theorem isCompact_unitSquareClosure : IsCompact unitSquareClosure := by
  rw [unitSquareClosure, unitSquareDomain_def]
  exact (isBounded_openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)).isCompact_closure

private lemma mem_unitSquareDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ↔ ∀ i, 0 < x i ∧ x i < 1 := by
  rw [unitSquareDomain_def, coe_openBox, Set.mem_ofPred_eq]

private lemma convex_unitSquareDomain :
    Convex ℝ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx y hy a b ha hb hab; rw [mem_unitSquareDomain_iff] at hx hy ⊢; intro i
  have hxi := hx i; have hyi := hy i
  change 0 < a * x i + b * y i ∧ a * x i + b * y i < 1
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hyi
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using hxi
    · exact ⟨by nlinarith, by nlinarith⟩

private lemma interior_unitSquareClosure :
    interior unitSquareClosure = (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hmid : WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈
      interior (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [unitSquareDomain.isOpen.interior_eq, mem_unitSquareDomain_iff]
    intro i; change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num
  rw [unitSquareClosure, convex_unitSquareDomain.interior_closure_eq_interior_of_nonempty_interior
    ⟨_, hmid⟩, unitSquareDomain.isOpen.interior_eq]

private lemma frontier_unitSquareClosure :
    frontier unitSquareClosure = frontier (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [frontier, unitSquareClosure, closure_closure, ← unitSquareClosure,
    interior_unitSquareClosure, frontier, unitSquareDomain.isOpen.interior_eq]; rfl

/-- Space of continuous functions on `unitSquareClosure` admitting a global $C^2$
extension on `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareC2 : Submodule ℝ (↥unitSquareClosure →ᵇ ℝ) where
  carrier := {u | ∃ F : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 F ∧ ∀ x : unitSquareClosure,
    F x = u x}
  zero_mem' := ⟨0, contDiff_const, fun _ ↦ rfl⟩
  add_mem' := fun ⟨F₁, hF₁, h1⟩ ⟨F₂, hF₂, h2⟩ ↦
    ⟨F₁ + F₂, hF₁.add hF₂, fun x ↦ by simp [h1 x, h2 x]⟩
  smul_mem' := fun c _ ⟨F, hF, h⟩ ↦ ⟨c • F, hF.const_smul c, fun x ↦ by simp [h x]⟩

/-- Embed a global $C^2$ function on `EuclideanSpace ℝ (Fin 2)` into
`unitSquareC2`. -/
def unitSquareC2OfContDiff (F : EuclideanSpace ℝ (Fin 2) → ℝ) (hF : ContDiff ℝ 2 F) :
    unitSquareC2 :=
  ⟨⟨⟨fun x : unitSquareClosure ↦ F x, hF.continuous.comp continuous_subtype_val⟩, by
    obtain ⟨M, hM⟩ := isCompact_unitSquareClosure.exists_bound_of_continuousOn
      hF.continuous.continuousOn
    exact ⟨2 * M, fun x y ↦ BoundedContinuousFunction.dist_le_two_norm'
      (fun z : unitSquareClosure ↦ hM z.1 z.2) x y⟩⟩, F, hF, fun _ ↦ rfl⟩

/-- Pointwise evaluation of `unitSquareC2OfContDiff`. -/
@[simp]
theorem unitSquareC2OfContDiff_apply (F : EuclideanSpace ℝ (Fin 2) → ℝ) (hF : ContDiff ℝ 2 F)
    (x : unitSquareClosure) :
    (unitSquareC2OfContDiff F hF : ↥unitSquareClosure →ᵇ ℝ) x = F x := rfl

/-- Extension of $u \in \mathrm{unitSquareClosure} \to_b \mathbb{R}$ by $0$ off the closed unit
square. -/
def unitSquareExt (u : ↥unitSquareClosure →ᵇ ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  Function.extend Subtype.val u 0

private lemma unitSquareExt_apply_mem (u : ↥unitSquareClosure →ᵇ ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareClosure) : unitSquareExt u x = u ⟨x, hx⟩ :=
  Subtype.coe_injective.extend_apply u 0 ⟨x, hx⟩

private lemma unitSquareExt_eq_nhds (u : unitSquareC2) {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF_eq : ∀ x : unitSquareClosure, F x = u.1 x) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    unitSquareExt u.1 =ᶠ[𝓝 x] F := by
  filter_upwards [unitSquareDomain.isOpen.mem_nhds hx] with y hy
  have hyc : y ∈ unitSquareClosure := subset_closure hy
  rw [unitSquareExt_apply_mem u.1 hyc, hF_eq ⟨y, hyc⟩]

/-- On `TauCeti.PDE.unitSquareDomain`, the Laplacian of `unitSquareExt u.1`
matches that of any global $C^2$ representative $F$. -/
theorem laplacian_unitSquareExt_eq (u : unitSquareC2) {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF_eq : ∀ x : unitSquareClosure, F x = u.1 x) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    Δ (unitSquareExt u.1) x = Δ F x :=
  (InnerProductSpace.laplacian_congr_nhds (unitSquareExt_eq_nhds u hF_eq hx)).eq_of_nhds

/-- Continuity and boundedness of $-\Delta (\mathrm{unitSquareExt}\, u)$ on
`TauCeti.PDE.unitSquareDomain`. -/
theorem neg_laplacian_unitSquareExt_continuous_bounded (u : unitSquareC2) :
    Continuous (fun x : ↥(unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ↦
        -Δ (unitSquareExt u.1) x) ∧
      ∃ M : ℝ, ∀ x : ↥(unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        ‖-Δ (unitSquareExt u.1) x‖ ≤ M := by
  obtain ⟨F, hF, hF_eq⟩ := u.2
  have hpt : ∀ x : ↥(unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      -Δ (unitSquareExt u.1) x = -Δ F x.1 := fun x ↦ by
    rw [laplacian_unitSquareExt_eq u hF_eq x.2]
  have hcontF : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ -Δ F x) :=
    hF.continuous_laplacian.neg
  obtain ⟨M, hM⟩ := isCompact_unitSquareClosure.exists_bound_of_continuousOn hcontF.continuousOn
  refine ⟨(funext hpt).symm ▸ hcontF.comp continuous_subtype_val, M, fun x ↦ ?_⟩
  rw [hpt x]; exact hM x (subset_closure x.2)

/-- Negative Laplacian $-\Delta : \mathrm{unitSquareC2} \to_{\mathbb{R}} (\Omega \to_b \mathbb{R})$
on `TauCeti.PDE.unitSquareDomain`. -/
def unitSquareNegLaplacian :
    unitSquareC2 →ₗ[ℝ] (unitSquareDomain →ᵇ ℝ) where
  toFun u :=
    ⟨⟨fun x : unitSquareDomain ↦ -Δ (unitSquareExt u.1) x,
      (neg_laplacian_unitSquareExt_continuous_bounded u).1⟩, by
      obtain ⟨M, hM⟩ := (neg_laplacian_unitSquareExt_continuous_bounded u).2
      exact ⟨2 * M, fun x y ↦ BoundedContinuousFunction.dist_le_two_norm' hM x y⟩⟩
  map_add' u₁ u₂ := by
    obtain ⟨F₁, hF₁, h1⟩ := u₁.2
    obtain ⟨F₂, hF₂, h2⟩ := u₂.2
    have h12 : ∀ x : unitSquareClosure, (F₁ + F₂) x = (u₁ + u₂).1 x := fun x ↦ by
      simp [h1 x, h2 x]
    ext x
    change -Δ (unitSquareExt (u₁ + u₂).1) x.1 =
      -Δ (unitSquareExt u₁.1) x.1 + -Δ (unitSquareExt u₂.1) x.1
    rw [laplacian_unitSquareExt_eq (u₁ + u₂) h12 x.2, laplacian_unitSquareExt_eq u₁ h1 x.2,
      laplacian_unitSquareExt_eq u₂ h2 x.2, hF₁.contDiffAt.laplacian_add hF₂.contDiffAt]; ring
  map_smul' c u := by
    obtain ⟨F, hF, h⟩ := u.2
    have hcu : ∀ x : unitSquareClosure, (c • F) x = (c • u).1 x := fun x ↦ by simp [h x]
    ext x
    change -Δ (unitSquareExt (c • u).1) x.1 = c • -Δ (unitSquareExt u.1) x.1
    rw [laplacian_unitSquareExt_eq (c • u) hcu x.2, laplacian_unitSquareExt_eq u h x.2,
      InnerProductSpace.laplacian_smul c hF.contDiffAt, smul_eq_mul, smul_eq_mul]; ring

/-- Pointwise evaluation of `unitSquareNegLaplacian`. -/
theorem unitSquareNegLaplacian_apply (u : unitSquareC2) (x : unitSquareDomain) :
    unitSquareNegLaplacian u x = -Δ (unitSquareExt u.1) x := rfl

/-- Pointwise evaluation of `unitSquareNegLaplacian` on `unitSquareC2OfContDiff`.
-/
@[simp]
theorem unitSquareNegLaplacian_ofContDiff_apply (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hF : ContDiff ℝ 2 F) (x : unitSquareDomain) :
    unitSquareNegLaplacian (unitSquareC2OfContDiff F hF) x = -Δ F x := by
  rw [unitSquareNegLaplacian_apply,
    laplacian_unitSquareExt_eq (unitSquareC2OfContDiff F hF) (fun _ ↦ rfl) x.2]

private lemma not_mem_range_unitSquare_val {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    x ∉ Set.range (Subtype.val : unitSquareDomain → EuclideanSpace ℝ (Fin 2)) :=
  fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)

/-- Pointwise negative Laplacian extended by $0$ off `TauCeti.PDE.unitSquareDomain`, for
evaluating `strongPinnLoss`. -/
def unitSquareNegLaplacianFun : unitSquareC2 →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) where
  toFun u := Function.extend Subtype.val (unitSquareNegLaplacian u) 0
  map_add' u₁ u₂ := by
    ext x; by_cases hx : x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))
    · simp only [Pi.add_apply]
      rw [map_add, Subtype.coe_injective.extend_apply (⇑(unitSquareNegLaplacian u₁ +
          unitSquareNegLaplacian u₂)) 0 (⟨x, hx⟩ : unitSquareDomain),
        Subtype.coe_injective.extend_apply (unitSquareNegLaplacian u₁) 0 ⟨x, hx⟩,
        Subtype.coe_injective.extend_apply (unitSquareNegLaplacian u₂) 0 ⟨x, hx⟩]
      rfl
    · simp [Function.extend_apply' _ _ _ (not_mem_range_unitSquare_val hx)]
  map_smul' c u := by
    ext x; by_cases hx : x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [map_smul, Subtype.coe_injective.extend_apply (⇑(c • unitSquareNegLaplacian u)) 0
          (⟨x, hx⟩ : unitSquareDomain),
        Subtype.coe_injective.extend_apply (unitSquareNegLaplacian u) 0 ⟨x, hx⟩]
      rfl
    · simp [Function.extend_apply' _ _ _ (not_mem_range_unitSquare_val hx)]

/-- Pointwise evaluation of `unitSquareNegLaplacianFun` on
`TauCeti.PDE.unitSquareDomain`. -/
theorem unitSquareNegLaplacianFun_apply_of_mem (u : unitSquareC2)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    unitSquareNegLaplacianFun u x = unitSquareNegLaplacian u ⟨x, hx⟩ :=
  Subtype.coe_injective.extend_apply (unitSquareNegLaplacian u) 0 ⟨x, hx⟩

/-- Boundary restriction operator on `frontier unitSquareDomain`. -/
def unitSquareBoundaryEval :
    unitSquareC2 →ₗ[ℝ] (↥(frontier (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) → ℝ) where
  toFun u x := u.1 ⟨x.1, frontier_subset_closure x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `unitSquareBoundaryEval`. -/
@[simp]
theorem unitSquareBoundaryEval_apply (u : unitSquareC2)
    (x : ↥(frontier (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) :
    unitSquareBoundaryEval u x = u.1 ⟨x.1, frontier_subset_closure x.2⟩ := rfl

/-- **A priori sup-norm stability for $-\Delta$ on `TauCeti.PDE.unitSquareDomain`.** Every
$v \in \mathrm{unitSquareC2}$ vanishing on $\partial((0,1)^2)$ satisfies
$\|v\| \le (\exp(\mathrm{diam}([0,1]^2)) - 1) \|-\Delta v\|$. -/
theorem norm_le_mul_norm_unitSquareNegLaplacian (v : unitSquareC2)
    (hB : unitSquareBoundaryEval v = 0) :
    ‖v‖ ≤ (Real.exp (Metric.diam unitSquareClosure) - 1) * ‖unitSquareNegLaplacian v‖ := by
  obtain ⟨F, hF, hF_eq⟩ := v.2
  have hC : 0 ≤ (Real.exp (Metric.diam unitSquareClosure) - 1) * ‖unitSquareNegLaplacian v‖ :=
    mul_nonneg (sub_nonneg.2 (Real.one_le_exp Metric.diam_nonneg)) (norm_nonneg _)
  change ‖v.1‖ ≤ _; rw [BoundedContinuousFunction.norm_le hC]; intro x
  have hcont : ContinuousOn (unitSquareExt v.1) unitSquareClosure :=
    continuousOn_iff_continuous_domRestrict.2 (by
      convert v.1.continuous using 1; ext y; exact unitSquareExt_apply_mem v.1 y.2)
  have hmax :=
    TauCeti.PDE.abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_abs_le_frontier
      (K := unitSquareClosure) (a := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (b := 0) (c := 0) (f := unitSquareExt v.1) (lam := 1) (β := 0) (M := 0)
      (F := ‖unitSquareNegLaplacian v‖) isCompact_unitSquareClosure zero_lt_one
      (fun _ _ ξ ↦ by
        rw [one_mul, Matrix.toQuadraticForm'_apply, Matrix.one_mulVec,
          ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial])
      (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) le_rfl (norm_nonneg _) hcont
      (fun y hy ↦ by
        rw [interior_unitSquareClosure] at hy
        exact hF.contDiffAt.congr_of_eventuallyEq (unitSquareExt_eq_nhds v hF_eq hy))
      (fun y hy ↦ by
        rw [interior_unitSquareClosure] at hy
        have hdf : DifferentiableAt ℝ (fderiv ℝ (unitSquareExt v.1)) y :=
          ((hF.fderiv_right (m := 1) (by norm_num)).differentiable
            one_ne_zero y).congr_of_eventuallyEq ((unitSquareExt_eq_nhds v hF_eq hy).fderiv)
        have hsum : ∑ i : Fin 2, ∑ j : Fin 2,
            (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * fderiv ℝ (fderiv ℝ (unitSquareExt v.1)) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            Δ (unitSquareExt v.1) y := by
          rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdf]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
            (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
          simp [EuclideanSpace.basisFun_apply, fderiv_clm_apply hdf (differentiableAt_const _)]
        rw [hsum]; simp only [Pi.zero_apply, zero_mul, sub_zero]
        have hfd0 : fderiv ℝ (unitSquareExt v.1) y 0 = 0 := map_zero _
        rw [hfd0, add_zero, ← neg_neg (Δ (unitSquareExt v.1) y),
          ← unitSquareNegLaplacian_apply v ⟨y, hy⟩, abs_neg]
        exact (unitSquareNegLaplacian v).norm_coe_le_norm ⟨y, hy⟩)
      (fun y hy ↦ by
        rw [frontier_unitSquareClosure] at hy
        have hyc : y ∈ unitSquareClosure := frontier_subset_closure hy
        rw [unitSquareExt_apply_mem v.1 hyc, show v.1 ⟨y, hyc⟩ = 0 from congrFun hB ⟨y, hy⟩,
          abs_zero])
      x.2
  simpa [unitSquareExt_apply_mem v.1 x.2] using hmax

/-- Uniqueness for the homogeneous Dirichlet Poisson problem on `TauCeti.PDE.unitSquareDomain`. -/
theorem eq_zero_of_unitSquareNegLaplacian_eq_zero (v : unitSquareC2)
    (hA : unitSquareNegLaplacian v = 0) (hB : unitSquareBoundaryEval v = 0) : v = 0 := by
  have hnorm : ‖v.1‖ ≤ 0 := by
    have h := norm_le_mul_norm_unitSquareNegLaplacian v hB; rwa [hA, norm_zero, mul_zero] at h
  exact Subtype.ext (norm_eq_zero.1 (le_antisymm hnorm (norm_nonneg v.1)))

/-- Exact nonzero 2D sine solution $\sin(\pi x_0)\sin(\pi x_1)$ in `unitSquareC2`.
-/
def unitSquareExactMode : unitSquareC2 :=
  unitSquareC2OfContDiff (boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1))
    ((contDiff_boxSineMode _ _ _).of_le le_top)

private lemma levelResidual_two_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : unitSquareC2 →ₗ[ℝ] V) (u : unitSquareC2) (i : ℕ) :
    levelResidual A (A u) (fun _ ↦ 2) (fun _ ↦ u) i = A u := by
  induction i with
  | zero => rw [levelResidual_zero, two_smul, add_sub_cancel_right]
  | succ _ ih => rw [levelResidual_succ, ih, two_smul, add_sub_cancel_right]

/-- **Simultaneous intended-domain non-vacuity witness.** On `TauCeti.PDE.unitSquareDomain`, the
nonzero mode `unitSquareExactMode` with $-\Delta u = f$, $B u = 0$, $\mu_i = 2$,
$\tilde{u}_i = u$, and contraction factor $\rho_i = 1/2$ satisfies every algebraic, stability,
contraction, and $L^2(\Omega)$ PINN-loss hypothesis for all $L \in \mathbb{N}$. -/
theorem unitSquare_multiLevel_witness (L : ℕ) :
    let u := unitSquareExactMode
    let f := unitSquareNegLaplacian u
    let fFun := unitSquareNegLaplacianFun u
    let μ : ℕ → ℝ := fun _ ↦ 2
    let uTilde : ℕ → unitSquareC2 := fun _ ↦ u
    let ρ : ℕ → ℝ := fun _ ↦ 1 / 2
    let C := Real.exp (Metric.diam unitSquareClosure) - 1
    u ≠ 0 ∧ unitSquareNegLaplacian u = f ∧ unitSquareBoundaryEval u = 0 ∧
      (∀ i ≤ L, μ i ≠ 0) ∧ (∀ i ≤ L, unitSquareBoundaryEval (uTilde i) = 0) ∧
      (∀ v : unitSquareC2, unitSquareNegLaplacian v = 0 → unitSquareBoundaryEval v = 0 →
        v = 0) ∧
      (∀ v : unitSquareC2, unitSquareBoundaryEval v = 0 →
        ‖v‖ ≤ C * ‖unitSquareNegLaplacian v‖) ∧
      (∀ i ≤ L, 0 ≤ ρ i ∧ ‖levelResidual unitSquareNegLaplacian f μ uTilde i‖ ≤
        ρ i * ‖μ i • levelSource unitSquareNegLaplacian f μ uTilde i‖) ∧
      ‖pinnResidual unitSquareNegLaplacian f (multiLevelApprox μ uTilde L)‖ ≤
        (1 / 2 : ℝ) ^ (L + 1) * ‖f‖ ∧
      ‖u - multiLevelApprox μ uTilde L‖ ≤ C * (1 / 2 : ℝ) ^ (L + 1) * ‖f‖ ∧
      strongPinnLoss unitSquareDomain (levelResidual unitSquareNegLaplacianFun fFun μ uTilde L) =
        ((2 : ℝ) ^ (L + 1)) ^ 2 *
          strongPinnLoss unitSquareDomain
            (pinnResidual unitSquareNegLaplacianFun fFun (multiLevelApprox μ uTilde L)) ∧
      strongPinnLoss unitSquareDomain
          (pinnResidual unitSquareNegLaplacianFun fFun (multiLevelApprox μ uTilde L)) =
        π ^ 4 / (4 : ℝ) ^ (L + 1) ∧
      IsMinOn
        (fun v ↦ strongPinnLoss unitSquareDomain (pinnResidual unitSquareNegLaplacianFun fFun v))
        Set.univ u := by
  intro u f fFun μ uTilde ρ C
  have hu_ne : u ≠ 0 := by
    intro h0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    have hx₀ : x₀ ∈ unitSquareClosure :=
      subset_closure ((mem_unitSquareDomain_iff x₀).2 fun i ↦ by
        fin_cases i <;> change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 <;> norm_num)
    have heval : u.1 ⟨x₀, hx₀⟩ = 1 := by
      dsimp only [u, unitSquareExactMode]
      rw [unitSquareC2OfContDiff_apply, boxSineMode_apply, Fin.prod_univ_two]
      simp only [Nat.cast_one, one_mul, sub_zero, div_one]
      have hsin : Real.sin (π * (1 / 2 : ℝ)) = 1 := by
        rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
      change Real.sin (π * (1 / 2 : ℝ)) * Real.sin (π * (1 / 2 : ℝ)) = 1; rw [hsin, mul_one]
    have hzero : u.1 ⟨x₀, hx₀⟩ = 0 := by rw [congrArg Subtype.val h0]; rfl
    linarith
  have hBu : unitSquareBoundaryEval u = 0 := by
    ext x
    exact boxSineMode_eq_zero_on_frontier (fun _ ↦ zero_lt_one) (fun _ ↦ 1)
      (by rw [← unitSquareDomain_def]; exact x.2)
  have hμ : ∀ i ≤ L, μ i ≠ 0 := fun _ _ ↦ two_ne_zero
  have hR_bdd : ∀ i, levelResidual unitSquareNegLaplacian f μ uTilde i = f :=
    levelResidual_two_eq unitSquareNegLaplacian u
  have hR_fun : ∀ i, levelResidual unitSquareNegLaplacianFun fFun μ uTilde i = fFun :=
    levelResidual_two_eq unitSquareNegLaplacianFun u
  have hρ_bound : ∀ i ≤ L, 0 ≤ ρ i ∧ ‖levelResidual unitSquareNegLaplacian f μ uTilde i‖ ≤
      ρ i * ‖μ i • levelSource unitSquareNegLaplacian f μ uTilde i‖ := fun i _ ↦ by
    refine ⟨by norm_num, ?_⟩
    have hsrc : levelSource unitSquareNegLaplacian f μ uTilde i = f := by
      cases i with | zero => rfl | succ k => exact hR_bdd k
    rw [hR_bdd i, hsrc, norm_smul, Real.norm_eq_abs]
    change ‖f‖ ≤ (1 / 2 : ℝ) * (|(2 : ℝ)| * ‖f‖)
    rw [abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith
  have hprod_rho : ∏ i ∈ Finset.range (L + 1), ρ i = (1 / 2 : ℝ) ^ (L + 1) := by
    rw [Finset.prod_const, Finset.card_range]
  have hres_norm : ‖pinnResidual unitSquareNegLaplacian f (multiLevelApprox μ uTilde L)‖ ≤
      (1 / 2 : ℝ) ^ (L + 1) * ‖f‖ := by
    simpa [hprod_rho] using norm_pinnResidual_multiLevelApprox_le unitSquareNegLaplacian f μ uTilde
      ρ hμ (fun i hi ↦ (hρ_bound i hi).1) (fun i hi ↦ (hρ_bound i hi).2)
  have herr_norm : ‖u - multiLevelApprox μ uTilde L‖ ≤ C * (1 / 2 : ℝ) ^ (L + 1) * ‖f‖ := by
    simpa [hprod_rho] using norm_sub_multiLevelApprox_le_of_coercive unitSquareNegLaplacian
      unitSquareBoundaryEval f μ uTilde ρ rfl hBu (fun _ _ ↦ hBu) hμ
      (fun i hi ↦ (hρ_bound i hi).1) (fun i hi ↦ (hρ_bound i hi).2)
      (sub_nonneg.2 (Real.one_le_exp Metric.diam_nonneg)) norm_le_mul_norm_unitSquareNegLaplacian
  have hloss_rel := strongPinnLoss_levelResidual_eq unitSquareDomain unitSquareNegLaplacianFun
    fFun μ uTilde hμ
  rw [show scaleProd μ L = (2 : ℝ) ^ (L + 1) by simp [scaleProd_def, μ]] at hloss_rel
  have hloss_f : strongPinnLoss unitSquareDomain fFun = π ^ 4 := by
    rw [strongPinnLoss_def]
    have hcongr : ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), (fFun x) ^ 2 =
        ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
          (2 * π ^ 2) ^ 2 *
            (boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) x) ^ 2 := by
      refine setIntegral_congr_fun unitSquareDomain.isOpen.measurableSet fun x hx ↦ ?_
      dsimp only [fFun, u, unitSquareExactMode]
      rw [unitSquareNegLaplacianFun_apply_of_mem _ hx, unitSquareNegLaplacian_ofContDiff_apply,
        laplacian_boxSineMode]
      simp only [Fin.sum_univ_two, Nat.cast_one, one_mul, sub_zero, div_one]; ring
    rw [hcongr, integral_const_mul, unitSquareDomain_def,
      setIntegral_sq_boxSineMode (fun _ ↦ zero_lt_one) (fun _ ↦ one_pos), Fin.prod_univ_two]; ring
  have hloss_L : strongPinnLoss unitSquareDomain
      (pinnResidual unitSquareNegLaplacianFun fFun (multiLevelApprox μ uTilde L)) =
      π ^ 4 / (4 : ℝ) ^ (L + 1) := by
    rw [hR_fun L, hloss_f] at hloss_rel
    have h4 : ((2 : ℝ) ^ (L + 1)) ^ 2 = (4 : ℝ) ^ (L + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [← h4, eq_div_iff_mul_eq (by positivity), mul_comm]; exact hloss_rel.symm
  exact ⟨hu_ne, rfl, hBu, hμ, fun _ _ ↦ hBu, eq_zero_of_unitSquareNegLaplacian_eq_zero,
    norm_le_mul_norm_unitSquareNegLaplacian, hρ_bound, hres_norm, herr_norm, hloss_rel, hloss_L,
    isMinOn_strongPinnLoss_of_exact unitSquareDomain unitSquareNegLaplacianFun fFun Set.univ
      fun _ _ ↦ rfl⟩

end UnitSquareInstantiation

end Papers.arxiv_2308_11503

end
