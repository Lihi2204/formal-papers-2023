module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srivathsan Amruth, Xin Yee Lam, "A Foray
   into Parallel Optimisation Algorithms for High Dimension Low Sample Space Generalized
   Distance Weighted Discrimination problems", arXiv:2305.12019,
   https://arxiv.org/abs/2305.12019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12019.GeneralizedDwdModel
public import PaperLib.Optimization.ADMM.SgsAdmm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Inexact Symmetric Gauss–Seidel ADMM for Generalized DWD: Algorithm 1 Formulation

This module formalizes Section 3.0 and the matrix/KKT prerequisites of Section 3.1 of Amruth and
Lam (`arXiv:2305.12019`):

1. **Three-Block Reformulation `\eqref{eq-gen}` and Augmented Lagrangian `L_σ` (Section 3.0)**:
   infinity indicator functions `\delta_B`, `\delta_{\mathbb{R}^n_+}`, auxiliary variable `u = w`
   with scaling constraint `D(w - u) = 0`, equivalence with `\eqref{eq-primal}`, and the
   augmented Lagrangian `L_σ(r, w, β, ξ, u; α, ρ)`.
2. **Algorithm 1 Subproblems, Linear System `\eqref{eq-linsys}`, and Closed-Form Updates**:
   exact equivalence between Step 1a/1c stationarity, `L_σ` minimization, and the linear system
   `A [w; β] = h̄^k`, reuse criterion from Step 1a to Step 1c (`≤ 5 ε_k`), closed-form Step 2
   updates for `u^{k+1}` (unit-ball projection) and `ξ^{k+1}` (nonnegative orthant projection)
   bridged to `L_σ`, Step 3 dual multiplier updates with `τ ∈ (0, (1 + √5) / 2)`, the
   `IsAlgorithm1Sequence` predicate, and the summable tolerance sequence
   `ε_k = c / (1 + ‖Z‖_F) / (k + 1)^(3/2)`.
3. **CST Block Decomposition and Positive Definiteness (Section 3.1)**: block operators
   `A_1^*, A_2^*, B^*`, block matrix multiplication identities, and positive definiteness `M ≻ 0`
   and `B B^* ≻ 0`.
4. **Reformulated Dual, Weak/Strong Duality, and KKT Lifting (Section 3.1)**: reformulated dual
   feasibility `IsReformulatedDualFeasible`, dual objective `reformulatedDualObj`, weak and strong
   duality, and KKT equivalence `isReformulatedKKT_of_isDwdKKT` / `isDwdKKT_of_isReformulatedKKT`.

## Source correspondence

Read against `HDLSS_DWD.tex`
(`arXiv:2305.12019`, Sections 3.0–3.1):
* Section 3.0 (`\label{eq-gen}`, `L_σ`, Algorithm 1, lines 587–801): `infinityIndicator`,
  `unitBallSet`, `nonnegOrthant`, `IsReformulatedFeasible`, `reformulatedPrimalObjEReal`,
  `isReformulatedFeasible_iff_isPrimalFeasible`, `augLagrangianSigma`,
  `augLagrangianSigma_eq_coe_of_feasible`, `algoLinsysMatrix`, `linsysRhs`,
  `step1a_exact_iff_linsys`, `isMinOn_augLagrangianSigma_step1a_iff`,
  `step1c_reuse_of_residual_le`, `step2UpdateU`, `isMinOn_step2UpdateU_iff`,
  `isMinOn_augLagrangianSigma_step2U_iff`, `step2UpdateXi`, `isMinOn_step2UpdateXi_iff`,
  `isMinOn_augLagrangianSigma_step2Xi_iff`, `step3UpdateAlpha`, `step3UpdateRho`,
  `IsAlgorithm1Sequence`, `implToleranceSeq`, `frobeniusNorm_eq_norm`,
  `summable_implToleranceSeq`.
* Section 3.1 (lines 804–853): `cstBlockA1`, `cstBlockA2`, `cstBlockB`, `cstMatrixM`,
  `cstBlockA1_transpose_mul_self`, `cstBlockA1_transpose_mul_A2`,
  `cstBlockA2_transpose_mul_self_add_T`, `cstBlockA_joint_mul_add_T`, `cstMatrixM_posDef`,
  `cstBBt_posDef`, `IsReformulatedDualFeasible`, `reformulatedDualObj`,
  `reformulatedDualObj_eq_dualObj`, `reformulated_weak_duality`, `IsReformulatedKKT`,
  `isReformulatedKKT_of_isDwdKKT`, `isDwdKKT_of_isReformulatedKKT`.

## Formalization Notes

None in Sections 3.0–3.1 (`y ≠ 0` is made explicit for `M ≻ 0` so the scalar `(2,2)` block
`yᵀ y` is strictly positive).
-/

public section

namespace Papers.arxiv_2305_12019

open Filter Finset Matrix Real Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

noncomputable section

/-! ### 1. Three-block reformulation `\eqref{eq-gen}` and augmented Lagrangian `L_σ` -/

/-- Extended-real infinity indicator function `δ_C(x) = 0` if `x ∈ C` and `+∞` otherwise
(lines 590–595). -/
def infinityIndicator {α : Type*} (C : Set α) (x : α) : EReal := by
  classical exact if x ∈ C then 0 else ⊤

@[simp]
theorem infinityIndicator_of_mem {α : Type*} {C : Set α} {x : α} (hx : x ∈ C) :
    infinityIndicator C x = 0 := by
  classical simp [infinityIndicator, hx]

@[simp]
theorem infinityIndicator_of_notMem {α : Type*} {C : Set α} {x : α} (hx : x ∉ C) :
    infinityIndicator C x = ⊤ := by
  classical simp [infinityIndicator, hx]

theorem infinityIndicator_ne_bot {α : Type*} (C : Set α) (x : α) :
    infinityIndicator C x ≠ ⊥ := by
  classical by_cases hx : x ∈ C <;> simp [infinityIndicator, hx]

/-- Euclidean unit ball `B = {w ∈ ℝ^d | ‖w‖ ≤ 1}` (line 610). -/
def unitBallSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ‖w‖ ≤ 1}

@[simp]
theorem mem_unitBallSet_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ unitBallSet d ↔ ‖w‖ ≤ 1 :=
  Iff.rfl

/-- Nonnegative orthant `ℝ^n_+ = {ξ ∈ ℝ^n | ∀ i, 0 ≤ ξᵢ}` (line 611). -/
def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {ξ | ∀ i : Fin n, 0 ≤ ξ i}

@[simp]
theorem mem_nonnegOrthant_iff {n : ℕ} {ξ : Fin n → ℝ} :
    ξ ∈ nonnegOrthant n ↔ ∀ i : Fin n, 0 ≤ ξ i :=
  Iff.rfl

/-- Feasible set of the three-block reformulated Generalized DWD problem `\eqref{eq-gen}`:
`Zᵀ w + β y + ξ - r = 0`, `D(w - u) = 0`, `u ∈ B`, `ξ ∈ ℝ^n_+`, and `r > 0` (lines 620–640). -/
def IsReformulatedFeasible {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ)
    (r ξ : Fin n → ℝ) (w u : EuclideanSpace ℝ (Fin d)) (β : ℝ) : Prop :=
  (∀ i : Fin n, (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i = 0) ∧
    D *ᵥ (w.ofLp - u.ofLp) = 0 ∧
    u ∈ unitBallSet d ∧
    ξ ∈ nonnegOrthant n ∧
    (∀ i : Fin n, 0 < r i)

/-- Extended-real objective `∑ᵢ θ_q(rᵢ) + C ⟪e, ξ⟫ + δ_B(u) + δ_{ℝ^n_+}(ξ)` of `\eqref{eq-gen}`
(line 622). -/
def reformulatedPrimalObjEReal {d n : ℕ} (q C : ℝ) (e r ξ : Fin n → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EReal :=
  primalObjEReal q C e r ξ + infinityIndicator (unitBallSet d) u +
    infinityIndicator (nonnegOrthant n) ξ

/-- When `D = μ • 1` with `μ ≠ 0`, feasibility for `\eqref{eq-gen}` is equivalent to `w = u`
together with primal feasibility for `\eqref{eq-primal}`. -/
theorem isReformulatedFeasible_iff_isPrimalFeasible {d n : ℕ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {μ : ℝ} (hμ : μ ≠ 0) {y : Fin n → ℝ}
    {r ξ : Fin n → ℝ} {w u : EuclideanSpace ℝ (Fin d)} {β : ℝ} :
    IsReformulatedFeasible Z (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) y r ξ w u β ↔
      w = u ∧ IsPrimalFeasible Z y r ξ w β := by
  have hD : (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ (w.ofLp - u.ofLp) = 0 ↔ w = u := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_zero]
    simp only [hμ, false_or, sub_eq_zero]
    exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg WithLp.ofLp h⟩
  simp only [IsReformulatedFeasible, isPrimalFeasible_def, hD, mem_unitBallSet_iff,
    mem_nonnegOrthant_iff]
  constructor
  · rintro ⟨h1, rfl, h3, h4, h5⟩
    exact ⟨rfl, h1, h3, h4, h5⟩
  · rintro ⟨rfl, h1, h2, h3, h4⟩
    exact ⟨h1, rfl, h2, h3, h4⟩

/-- On `u ∈ B` and `ξ ∈ ℝ^n_+`, `reformulatedPrimalObjEReal` agrees with `primalObjEReal`. -/
theorem reformulatedPrimalObjEReal_eq_primalObjEReal {d n : ℕ} (q C : ℝ) (e r ξ : Fin n → ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ unitBallSet d) (hξ : ξ ∈ nonnegOrthant n) :
    reformulatedPrimalObjEReal q C e r ξ u = primalObjEReal q C e r ξ := by
  simp [reformulatedPrimalObjEReal, hu, hξ]

private lemma primalObjEReal_eq_coe_of_pos {n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    {r : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i) (ξ : Fin n → ℝ) :
    primalObjEReal q C e r ξ = ((primalObj q C e r ξ : ℝ) : EReal) := by
  rw [primalObjEReal_def, primalObj_def]
  have hsum : ∀ s : Finset (Fin n),
      (∑ i ∈ s, dwdBarrier q (r i)) = ((∑ i ∈ s, (r i) ^ (-q) : ℝ) : EReal) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp [Finset.sum_insert ha, dwdBarrier_of_pos (hr a), ih, EReal.coe_add]
  rw [hsum Finset.univ, ← EReal.coe_add]

/-- On `IsReformulatedFeasible`, `reformulatedPrimalObjEReal` equals the finite real objective
`primalObj q C e r ξ`. -/
theorem reformulatedPrimalObjEReal_eq_coe_primalObj {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    {Z : Matrix (Fin d) (Fin n) ℝ} {D : Matrix (Fin d) (Fin d) ℝ} {y : Fin n → ℝ}
    {r ξ : Fin n → ℝ} {w u : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (hf : IsReformulatedFeasible Z D y r ξ w u β) :
    reformulatedPrimalObjEReal q C e r ξ u = ((primalObj q C e r ξ : ℝ) : EReal) := by
  rcases hf with ⟨_, _, hu, hξ, hr⟩
  rw [reformulatedPrimalObjEReal_eq_primalObjEReal q C e r ξ hu hξ,
    primalObjEReal_eq_coe_of_pos q C e hr ξ]

/-- Augmented Lagrangian `L_σ(r, w, β, ξ, u; α, ρ)` associated with `\eqref{eq-gen}`
(lines 649–654). -/
def augLagrangianSigma {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ)
    (σ : ℝ) (r : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (ξ : Fin n → ℝ) (u : EuclideanSpace ℝ (Fin d))
    (α : Fin n → ℝ) (ρ : EuclideanSpace ℝ (Fin d)) : EReal :=
  reformulatedPrimalObjEReal q C e r ξ u +
    (((σ / 2) *
        ‖WithLp.toLp 2 (fun i : Fin n ↦
          (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i - σ⁻¹ * α i)‖ ^ 2 +
      (σ / 2) * ‖WithLp.toLp 2 (D *ᵥ (w.ofLp - u.ofLp)) - σ⁻¹ • ρ‖ ^ 2 -
      (1 / (2 * σ)) * ‖WithLp.toLp 2 α‖ ^ 2 -
      (1 / (2 * σ)) * ‖ρ‖ ^ 2 : ℝ) : EReal)

/-- On `r > 0`, `u ∈ B`, and `ξ ∈ ℝ^n_+`, `augLagrangianSigma` equals the finite real
augmented Lagrangian value coerced to `EReal` (lines 649–654). -/
theorem augLagrangianSigma_eq_coe_of_feasible {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ)
    (σ : ℝ) {r ξ : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i) (hξ : ξ ∈ nonnegOrthant n)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ unitBallSet d) (α : Fin n → ℝ) (ρ : EuclideanSpace ℝ (Fin d)) :
    augLagrangianSigma q C e Z D y σ r w β ξ u α ρ =
      ((primalObj q C e r ξ +
          (σ / 2) *
            ‖WithLp.toLp 2 (fun i : Fin n ↦
              (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i - σ⁻¹ * α i)‖ ^ 2 +
          (σ / 2) * ‖WithLp.toLp 2 (D *ᵥ (w.ofLp - u.ofLp)) - σ⁻¹ • ρ‖ ^ 2 -
          (1 / (2 * σ)) * ‖WithLp.toLp 2 α‖ ^ 2 -
          (1 / (2 * σ)) * ‖ρ‖ ^ 2 : ℝ) : EReal) := by
  rw [augLagrangianSigma, reformulatedPrimalObjEReal_eq_primalObjEReal q C e r ξ hu hξ,
    primalObjEReal_eq_coe_of_pos q C e hr ξ, ← EReal.coe_add]
  congr 1; ring

/-! ### 2. Algorithm 1 subproblems, linear system `\eqref{eq-linsys}`, and closed-form updates -/

/-- Stacked `(d + 1)`-dimensional vector `[w; β] : Fin d ⊕ Unit → ℝ`. -/
def linsysVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) : Fin d ⊕ Unit → ℝ :=
  Sum.elim w.ofLp (fun _ ↦ β)

@[simp]
theorem linsysVec_inl {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) (j : Fin d) :
    linsysVec w β (Sum.inl j) = w.ofLp j := by
  simp [linsysVec]

@[simp]
theorem linsysVec_inr {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    linsysVec w β (Sum.inr ()) = β := by
  simp [linsysVec]

/-- Coefficient matrix `A = [[Z Zᵀ + D² + T, Z y], [(Z y)ᵀ, yᵀ y]]` in `\eqref{eq-linsys}`
(lines 705–706). -/
def algoLinsysMatrix {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks
    (Z * Zᵀ + D ^ 2 + T)
    (Matrix.of fun (j : Fin d) (_ : Unit) ↦ (Z *ᵥ y) j)
    (Matrix.of fun (_ : Unit) (j : Fin d) ↦ (Z *ᵥ y) j)
    (Matrix.of fun (_ _ : Unit) ↦ y ⬝ᵥ y)

/-- Right-hand side vector `h̄^k` in `\eqref{eq-linsys}` (lines 709–713). -/
def linsysRhs {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ) (σ : ℝ)
    (r ξ α : Fin n → ℝ) (w u ρ : EuclideanSpace ℝ (Fin d)) :
    Fin d ⊕ Unit → ℝ :=
  Sum.elim
    (-(Z *ᵥ (fun i ↦ ξ i - r i - σ⁻¹ * α i)) +
      (D ^ 2) *ᵥ u.ofLp + D *ᵥ (σ⁻¹ • ρ).ofLp + T *ᵥ w.ofLp)
    (fun _ : Unit ↦ -(y ⬝ᵥ (fun i ↦ ξ i - r i - σ⁻¹ * α i)))

theorem isReformulatedFeasible_def {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ)
    (r ξ : Fin n → ℝ) (w u : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    IsReformulatedFeasible Z D y r ξ w u β ↔
      (∀ i : Fin n, (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i = 0) ∧
        D *ᵥ (w.ofLp - u.ofLp) = 0 ∧
        u ∈ unitBallSet d ∧
        ξ ∈ nonnegOrthant n ∧
        (∀ i : Fin n, 0 < r i) :=
  Iff.rfl

theorem linsysVec_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    linsysVec w β = Sum.elim w.ofLp (fun _ ↦ β) := by
  rfl

theorem algoLinsysMatrix_def {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ) :
    algoLinsysMatrix Z D T y =
      Matrix.fromBlocks
        (Z * Zᵀ + D ^ 2 + T)
        (Matrix.of fun (j : Fin d) (_ : Unit) ↦ (Z *ᵥ y) j)
        (Matrix.of fun (_ : Unit) (j : Fin d) ↦ (Z *ᵥ y) j)
        (Matrix.of fun (_ _ : Unit) ↦ y ⬝ᵥ y) := by
  rfl

theorem linsysRhs_def {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ) (σ : ℝ)
    (r ξ α : Fin n → ℝ) (w u ρ : EuclideanSpace ℝ (Fin d)) :
    linsysRhs Z D T y σ r ξ α w u ρ =
      Sum.elim
        (-(Z *ᵥ (fun i ↦ ξ i - r i - σ⁻¹ * α i)) +
          (D ^ 2) *ᵥ u.ofLp + D *ᵥ (σ⁻¹ • ρ).ofLp + T *ᵥ w.ofLp)
        (fun _ : Unit ↦ -(y ⬝ᵥ (fun i ↦ ξ i - r i - σ⁻¹ * α i))) := by
  rfl

private lemma dotProduct_mulVec_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma sq_mulVec {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (D ^ 2) *ᵥ v = D *ᵥ (D *ᵥ v) := by
  rw [sq, ← Matrix.mulVec_mulVec]

private lemma posSemidef_dotProduct_nonneg {d : ℕ} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : T.PosSemidef) (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ (T *ᵥ v) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hT
  simpa using hT.2 v

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hle := Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
  exact mul_self_eq_zero.mp (le_antisymm (h ▸ hle) (mul_self_nonneg _))

private lemma dotProduct_Z_add_y_sq {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (vw : Fin d → ℝ) (vβ : ℝ) :
    (fun i ↦ (Zᵀ *ᵥ vw) i + vβ * y i) ⬝ᵥ (fun i ↦ (Zᵀ *ᵥ vw) i + vβ * y i) =
      (vw ⬝ᵥ ((Z * Zᵀ) *ᵥ vw)) + 2 * vβ * ((Z *ᵥ y) ⬝ᵥ vw) + vβ ^ 2 * (y ⬝ᵥ y) := by
  have hf : (fun i ↦ (Zᵀ *ᵥ vw) i + vβ * y i) = Zᵀ *ᵥ vw + vβ • y := funext fun _ ↦ rfl
  rw [hf, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_mulVec_symm, Matrix.transpose_transpose,
    ← Matrix.mulVec_mulVec, dotProduct_comm (Z *ᵥ (Zᵀ *ᵥ vw)) vw, dotProduct_comm (Zᵀ *ᵥ vw) y,
    dotProduct_mulVec_symm Zᵀ y vw, Matrix.transpose_transpose,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private lemma algoLinsysMatrix_mulVec_inl {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    (fun j : Fin d ↦ (algoLinsysMatrix Z D T y *ᵥ linsysVec w β) (Sum.inl j)) =
      (Z * Zᵀ + D ^ 2 + T) *ᵥ w.ofLp + β • (Z *ᵥ y) := by
  ext j
  simp [algoLinsysMatrix, linsysVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm β]

private lemma algoLinsysMatrix_mulVec_inr {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    (algoLinsysMatrix Z D T y *ᵥ linsysVec w β) (Sum.inr ()) =
      ((Z *ᵥ y) ⬝ᵥ w.ofLp) + (y ⬝ᵥ y) * β := by
  simp [algoLinsysMatrix, linsysVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma algoLinsysMatrix_isSymm {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    {D T : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm) (hT : T.IsSymm) (y : Fin n → ℝ) :
    (algoLinsysMatrix Z D T y).IsSymm := by
  ext a b
  rcases a with j | _ <;> rcases b with k | _
  · have hDsym : ∀ a b, D a b = D b a := fun a b ↦ by
      simpa using congr_fun (congr_fun hD.eq b) a
    have hTsym : T k j = T j k := by simpa using congr_fun (congr_fun hT.eq j) k
    simp only [algoLinsysMatrix, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.add_apply, Matrix.mul_apply, sq, hTsym]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun l _ ↦ by rw [hDsym k l, hDsym l j, mul_comm]
  · simp [algoLinsysMatrix]
  · simp [algoLinsysMatrix]
  · simp [algoLinsysMatrix]

private lemma algoLinsysMatrix_quad {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm) (T : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → ℝ) (v : Fin d ⊕ Unit → ℝ) :
    let vw : Fin d → ℝ := fun j ↦ v (Sum.inl j)
    let vβ : ℝ := v (Sum.inr ())
    v ⬝ᵥ (algoLinsysMatrix Z D T y *ᵥ v) =
      ((fun i ↦ (Zᵀ *ᵥ vw) i + vβ * y i) ⬝ᵥ (fun i ↦ (Zᵀ *ᵥ vw) i + vβ * y i)) +
      ((D *ᵥ vw) ⬝ᵥ (D *ᵥ vw)) + (vw ⬝ᵥ (T *ᵥ vw)) := by
  dsimp only
  let vw : Fin d → ℝ := fun j ↦ v (Sum.inl j)
  let vβ : ℝ := v (Sum.inr ())
  have hvw : linsysVec (WithLp.toLp 2 vw) vβ = v := by ext (_ | _) <;> rfl
  rw [← hvw, dotProduct, Fintype.sum_sum_type]
  simp only [Fintype.univ_punit, Finset.sum_singleton, linsysVec_inl, linsysVec_inr]
  have hinl := congr_fun (algoLinsysMatrix_mulVec_inl Z D T y (WithLp.toLp 2 vw) vβ)
  have hinr := algoLinsysMatrix_mulVec_inr Z D T y (WithLp.toLp 2 vw) vβ
  have htop : (fun j ↦
        (algoLinsysMatrix Z D T y *ᵥ linsysVec (WithLp.toLp 2 vw) vβ) (Sum.inl j)) =
      (Z * Zᵀ) *ᵥ vw + (D ^ 2) *ᵥ vw + T *ᵥ vw + vβ • (Z *ᵥ y) := by
    ext j; rw [hinl j]; simp [Matrix.add_mulVec]
  change (vw ⬝ᵥ fun j ↦
      (algoLinsysMatrix Z D T y *ᵥ linsysVec (WithLp.toLp 2 vw) vβ) (Sum.inl j)) +
    vβ * (algoLinsysMatrix Z D T y *ᵥ linsysVec (WithLp.toLp 2 vw) vβ) (Sum.inr ()) = _
  rw [htop, hinr, dotProduct_Z_add_y_sq]
  have hD2 : (D *ᵥ vw) ⬝ᵥ (D *ᵥ vw) = vw ⬝ᵥ ((D ^ 2) *ᵥ vw) := by
    rw [dotProduct_mulVec_symm, hD.eq, sq, Matrix.mulVec_mulVec]; exact dotProduct_comm _ vw
  rw [hD2]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm vw (Z *ᵥ y)]
  ring

private lemma algoLinsysMatrix_psd {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    {D T : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm) (hT : T.PosSemidef) (y : Fin n → ℝ)
    (v : Fin d ⊕ Unit → ℝ) :
    0 ≤ v ⬝ᵥ (algoLinsysMatrix Z D T y *ᵥ v) := by
  rw [algoLinsysMatrix_quad Z hD T y v]
  exact add_nonneg (add_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _))
    (posSemidef_dotProduct_nonneg hT _)

private lemma sum_sq_toLp_fin {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin n, v i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma quad_step1a_eq {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm) (T : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → ℝ) (σ : ℝ) (r ξ α : Fin n → ℝ)
    (wk uk ρk w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    let quadObj : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun w' β' ↦
      (σ / 2) *
          ‖WithLp.toLp 2 (fun i : Fin n ↦
            (Zᵀ *ᵥ w'.ofLp) i + β' * y i + ξ i - r i - σ⁻¹ * α i)‖ ^ 2 +
        (σ / 2) * ‖WithLp.toLp 2 (D *ᵥ (w'.ofLp - uk.ofLp)) - σ⁻¹ • ρk‖ ^ 2 +
        (σ / 2) * ((w'.ofLp - wk.ofLp) ⬝ᵥ (T *ᵥ (w'.ofLp - wk.ofLp)))
    quadObj w β - quadObj wk 0 =
      σ * (((algoLinsysMatrix Z D T y *ᵥ linsysVec wk 0 -
            linsysRhs Z D T y σ r ξ α wk uk ρk) ⬝ᵥ linsysVec (w - wk) β) +
          (1 / 2 : ℝ) * (linsysVec (w - wk) β ⬝ᵥ
            (algoLinsysMatrix Z D T y *ᵥ linsysVec (w - wk) β))) := by
  dsimp only
  set dw : Fin d → ℝ := w.ofLp - wk.ofLp
  set c : Fin n → ℝ := fun i ↦ (Zᵀ *ᵥ wk.ofLp) i + ξ i - r i - σ⁻¹ * α i
  set a : Fin n → ℝ := fun i ↦ (Zᵀ *ᵥ dw) i + β * y i
  have hc_eq : c = Zᵀ *ᵥ wk.ofLp + (fun i ↦ ξ i - r i - σ⁻¹ * α i) := by
    ext i; simp only [c, Pi.add_apply]; ring
  have h1 : ‖WithLp.toLp 2 (fun i ↦ (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i - σ⁻¹ * α i)‖ ^ 2 -
      ‖WithLp.toLp 2 (fun i ↦ (Zᵀ *ᵥ wk.ofLp) i + 0 * y i + ξ i - r i - σ⁻¹ * α i)‖ ^ 2 =
      2 * (c ⬝ᵥ a) + (a ⬝ᵥ a) := by
    rw [sum_sq_toLp_fin, sum_sq_toLp_fin, ← Finset.sum_sub_distrib]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw : (Zᵀ *ᵥ w.ofLp) i = (Zᵀ *ᵥ wk.ofLp) i + (Zᵀ *ᵥ dw) i := by
      have h : w.ofLp = wk.ofLp + dw := by simp [dw]
      rw [h, Matrix.mulVec_add, Pi.add_apply]
    dsimp only [c, a]; rw [hw]; ring
  set gD : Fin d → ℝ := D *ᵥ (wk.ofLp - uk.ofLp) - (σ⁻¹ • ρk).ofLp
  set dD : Fin d → ℝ := D *ᵥ dw
  have h2 : ‖WithLp.toLp 2 (D *ᵥ (w.ofLp - uk.ofLp)) - σ⁻¹ • ρk‖ ^ 2 -
      ‖WithLp.toLp 2 (D *ᵥ (wk.ofLp - uk.ofLp)) - σ⁻¹ • ρk‖ ^ 2 =
      2 * (gD ⬝ᵥ dD) + (dD ⬝ᵥ dD) := by
    have hL : WithLp.toLp 2 (D *ᵥ (w.ofLp - uk.ofLp)) - σ⁻¹ • ρk =
        WithLp.toLp 2 (fun j ↦ gD j + dD j) := WithLp.ofLp_injective 2 (by
      ext j; have hw : w.ofLp - uk.ofLp = (wk.ofLp - uk.ofLp) + dw := by simp [dw]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, gD, dD, hw, Matrix.mulVec_add, Pi.add_apply]
      ring)
    change ‖WithLp.toLp 2 (D *ᵥ (w.ofLp - uk.ofLp)) - σ⁻¹ • ρk‖ ^ 2 -
      ‖WithLp.toLp 2 gD‖ ^ 2 = _
    rw [hL, sum_sq_toLp_fin, sum_sq_toLp_fin, ← Finset.sum_sub_distrib]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hca : c ⬝ᵥ a =
      (((Z * Zᵀ) *ᵥ wk.ofLp + Z *ᵥ (fun i ↦ ξ i - r i - σ⁻¹ * α i)) ⬝ᵥ dw) +
      β * (y ⬝ᵥ c) := by
    have ha_eq : a = Zᵀ *ᵥ dw + β • y := funext fun _ ↦ rfl
    rw [ha_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_symm,
      Matrix.transpose_transpose, hc_eq, Matrix.mulVec_add, ← Matrix.mulVec_mulVec,
      dotProduct_comm y _]
  have hgD : gD ⬝ᵥ dD =
      (((D ^ 2) *ᵥ wk.ofLp - (D ^ 2) *ᵥ uk.ofLp - D *ᵥ (σ⁻¹ • ρk).ofLp) ⬝ᵥ dw) := by
    dsimp only [dD, gD]
    rw [dotProduct_mulVec_symm, hD.eq, Matrix.mulVec_sub, Matrix.mulVec_sub,
      Matrix.mulVec_sub, sq_mulVec D wk.ofLp, sq_mulVec D uk.ofLp]
  have haa := dotProduct_Z_add_y_sq Z y dw β
  have hdD : dD ⬝ᵥ dD = dw ⬝ᵥ ((D ^ 2) *ᵥ dw) := by
    dsimp only [dD]; rw [dotProduct_mulVec_symm, hD.eq, sq_mulVec D dw, dotProduct_comm _ dw]
  have hlin_rhs :
      ((algoLinsysMatrix Z D T y *ᵥ linsysVec wk 0 -
        linsysRhs Z D T y σ r ξ α wk uk ρk) ⬝ᵥ linsysVec (w - wk) β) =
      (((Z * Zᵀ) *ᵥ wk.ofLp + Z *ᵥ (fun i ↦ ξ i - r i - σ⁻¹ * α i) +
        ((D ^ 2) *ᵥ wk.ofLp - (D ^ 2) *ᵥ uk.ofLp - D *ᵥ (σ⁻¹ • ρk).ofLp)) ⬝ᵥ dw) +
      β * (y ⬝ᵥ c) := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [Fintype.univ_punit, Finset.sum_singleton, Pi.sub_apply, linsysVec_inl,
      linsysVec_inr]
    have hinl := congr_fun (algoLinsysMatrix_mulVec_inl Z D T y wk 0)
    have hinr := algoLinsysMatrix_mulVec_inr Z D T y wk 0
    simp only [zero_smul, add_zero, mul_zero] at hinl hinr
    have htop : (fun j : Fin d ↦ (algoLinsysMatrix Z D T y *ᵥ linsysVec wk 0) (Sum.inl j) -
          linsysRhs Z D T y σ r ξ α wk uk ρk (Sum.inl j)) =
        (Z * Zᵀ) *ᵥ wk.ofLp + Z *ᵥ (fun i ↦ ξ i - r i - σ⁻¹ * α i) +
          ((D ^ 2) *ᵥ wk.ofLp - (D ^ 2) *ᵥ uk.ofLp - D *ᵥ (σ⁻¹ • ρk).ofLp) := by
      ext j; rw [hinl j]; dsimp only [linsysRhs, Sum.elim_inl]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Matrix.add_mulVec]; ring
    have hbot : (algoLinsysMatrix Z D T y *ᵥ linsysVec wk 0) (Sum.inr ()) -
          linsysRhs Z D T y σ r ξ α wk uk ρk (Sum.inr ()) = y ⬝ᵥ c := by
      rw [hinr, hc_eq]
      simp only [linsysRhs, Sum.elim_inr, dotProduct_add, dotProduct_mulVec_symm,
        Matrix.transpose_transpose]; ring
    change ((fun j ↦ (algoLinsysMatrix Z D T y *ᵥ linsysVec wk 0) (Sum.inl j) -
        linsysRhs Z D T y σ r ξ α wk uk ρk (Sum.inl j)) ⬝ᵥ dw) +
      ((algoLinsysMatrix Z D T y *ᵥ linsysVec wk 0) (Sum.inr ()) -
        linsysRhs Z D T y σ r ξ α wk uk ρk (Sum.inr ())) * β = _
    rw [htop, hbot]; ring
  have hquad_rhs :
      (linsysVec (w - wk) β ⬝ᵥ (algoLinsysMatrix Z D T y *ᵥ linsysVec (w - wk) β)) =
      (dw ⬝ᵥ ((Z * Zᵀ) *ᵥ dw)) + (dw ⬝ᵥ ((D ^ 2) *ᵥ dw)) + (dw ⬝ᵥ (T *ᵥ dw)) +
      2 * β * ((Z *ᵥ y) ⬝ᵥ dw) + β ^ 2 * (y ⬝ᵥ y) := by
    rw [algoLinsysMatrix_quad Z hD T y (linsysVec (w - wk) β)]
    simp only [linsysVec_inl, linsysVec_inr, WithLp.ofLp_sub]
    rw [dotProduct_Z_add_y_sq, hdD]; ring
  have h3 : (w.ofLp - wk.ofLp) ⬝ᵥ (T *ᵥ (w.ofLp - wk.ofLp)) -
      (wk.ofLp - wk.ofLp) ⬝ᵥ (T *ᵥ (wk.ofLp - wk.ofLp)) = dw ⬝ᵥ (T *ᵥ dw) := by simp [dw]
  have hlhs_split : ∀ a1 b1 c1 a0 b0 c0 : ℝ,
      ((σ / 2) * a1 + (σ / 2) * b1 + (σ / 2) * c1) -
        ((σ / 2) * a0 + (σ / 2) * b0 + (σ / 2) * c0) =
      σ * ((1 / 2 : ℝ) * ((a1 - a0) + (b1 - b0) + (c1 - c0))) := fun _ _ _ _ _ _ ↦ by ring
  rw [hlhs_split, h1, h2, h3, hlin_rhs, hquad_rhs, add_dotProduct, hca, hgD, haa, hdD]; ring

/-- **Exact Step 1a optimality (`\eqref{eq-linsys}`, lines 702–715)**: when `0 < σ`, `D` is
symmetric, and `T` is symmetric positive semidefinite, `(w, β)` minimizes the Step 1a quadratic
objective `L_σ(r^k, w, β, ξ^k, u^k; α^k, ρ^k) + (σ / 2) ‖w - w^k‖_T^2` if and only if
`A [w; β] = h̄^k`. -/
theorem step1a_exact_iff_linsys {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    {D T : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm) (hT : T.PosSemidef)
    (y : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) (r ξ α : Fin n → ℝ)
    (wk uk ρk w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (σ / 2) *
            ‖WithLp.toLp 2 (fun i : Fin n ↦
              (Zᵀ *ᵥ p.1.ofLp) i + p.2 * y i + ξ i - r i - σ⁻¹ * α i)‖ ^ 2 +
          (σ / 2) * ‖WithLp.toLp 2 (D *ᵥ (p.1.ofLp - uk.ofLp)) - σ⁻¹ • ρk‖ ^ 2 +
          (σ / 2) * ((p.1.ofLp - wk.ofLp) ⬝ᵥ (T *ᵥ (p.1.ofLp - wk.ofLp))))
      Set.univ (w, β) ↔
    algoLinsysMatrix Z D T y *ᵥ linsysVec w β = linsysRhs Z D T y σ r ξ α wk uk ρk := by
  have hF_eq := quad_step1a_eq Z hD T y σ r ξ α wk uk ρk
  have hA_sym : (algoLinsysMatrix Z D T y)ᵀ = algoLinsysMatrix Z D T y :=
    (algoLinsysMatrix_isSymm Z hD hT.isHermitian y).eq
  have hA_psd := algoLinsysMatrix_psd Z hD hT y
  set g0 : Fin d ⊕ Unit → ℝ :=
    algoLinsysMatrix Z D T y *ᵥ linsysVec wk 0 - linsysRhs Z D T y σ r ξ α wk uk ρk
  set x0 : Fin d ⊕ Unit → ℝ := linsysVec (w - wk) β
  have hgrad : algoLinsysMatrix Z D T y *ᵥ linsysVec w β -
      linsysRhs Z D T y σ r ξ α wk uk ρk = g0 + algoLinsysMatrix Z D T y *ᵥ x0 := by
    have hv : linsysVec w β = linsysVec wk 0 + x0 := by ext (_ | _) <;> simp [linsysVec, x0]
    rw [hv, Matrix.mulVec_add]; dsimp only [g0]; abel
  have hlin_id : ∀ (w' : EuclideanSpace ℝ (Fin d)) (β' : ℝ),
      (g0 ⬝ᵥ linsysVec (w' - wk) β') +
        (1 / 2 : ℝ) * (linsysVec (w' - wk) β' ⬝ᵥ
          (algoLinsysMatrix Z D T y *ᵥ linsysVec (w' - wk) β')) -
        ((g0 ⬝ᵥ x0) + (1 / 2 : ℝ) * (x0 ⬝ᵥ (algoLinsysMatrix Z D T y *ᵥ x0))) =
        ((g0 + algoLinsysMatrix Z D T y *ᵥ x0) ⬝ᵥ linsysVec (w' - w) (β' - β)) +
        (1 / 2 : ℝ) * (linsysVec (w' - w) (β' - β) ⬝ᵥ
          (algoLinsysMatrix Z D T y *ᵥ linsysVec (w' - w) (β' - β))) := by
    intro w' β'
    set u := linsysVec (w' - w) (β' - β)
    have hv_split : linsysVec (w' - wk) β' = x0 + u := by
      ext (_ | _) <;> simp [linsysVec, x0, u]
    have hsym :
        x0 ⬝ᵥ (algoLinsysMatrix Z D T y *ᵥ u) = u ⬝ᵥ (algoLinsysMatrix Z D T y *ᵥ x0) := by
      rw [dotProduct_mulVec_symm (algoLinsysMatrix Z D T y) x0 u, hA_sym, dotProduct_comm]
    rw [hv_split, dotProduct_add, add_dotProduct, Matrix.mulVec_add, dotProduct_add,
      dotProduct_add, add_dotProduct, hsym, dotProduct_comm u (algoLinsysMatrix Z D T y *ᵥ x0)]
    ring
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hdiff : ∀ (w' : EuclideanSpace ℝ (Fin d)) (β' : ℝ),
        0 ≤ ((g0 + algoLinsysMatrix Z D T y *ᵥ x0) ⬝ᵥ linsysVec (w' - w) (β' - β)) +
          (1 / 2 : ℝ) * (linsysVec (w' - w) (β' - β) ⬝ᵥ
            (algoLinsysMatrix Z D T y *ᵥ linsysVec (w' - w) (β' - β))) := fun w' β' ↦ by
      have hle := hmin (w', β'); dsimp only at hle
      have h1 := hF_eq w' β'; have h2 := hF_eq w β
      have hlin := congrArg (σ * ·) (hlin_id w' β')
      dsimp only at h1 h2
      simp only [zero_mul, add_zero, sub_self, mul_sub] at h1 h2 hlin
      exact nonneg_of_mul_nonneg_right (by linarith) hσ
    set r_vec := g0 + algoLinsysMatrix Z D T y *ᵥ x0
    rw [← sub_eq_zero, hgrad]; by_contra hr
    have hr_pos : 0 < r_vec ⬝ᵥ r_vec := lt_of_le_of_ne (dotProduct_self_nonneg r_vec)
      (fun h0 ↦ hr ((dotProduct_self_eq_zero_iff r_vec).mp h0.symm))
    let q : ℝ := r_vec ⬝ᵥ (algoLinsysMatrix Z D T y *ᵥ r_vec)
    have hq_nn : 0 ≤ q := hA_psd r_vec
    let t : ℝ := (r_vec ⬝ᵥ r_vec) / (q + 1)
    have ht_pos : 0 < t := div_pos hr_pos (by linarith)
    have hstep := hdiff (w - t • WithLp.toLp 2 fun j ↦ r_vec (Sum.inl j))
      (β - t * r_vec (Sum.inr ()))
    have hv_step : linsysVec ((w - t • WithLp.toLp 2 fun j ↦ r_vec (Sum.inl j)) - w)
        ((β - t * r_vec (Sum.inr ())) - β) = (-t) • r_vec := by
      ext (_ | _) <;> simp [linsysVec]
    rw [hv_step, dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at hstep
    have hq1 : q + 1 ≠ 0 := by linarith
    have hcancel : (q + 1) * (t * q) = (r_vec ⬝ᵥ r_vec) * q := by dsimp [t]; field_simp [hq1]
    have hcancel2 : (q + 1) * (t * (r_vec ⬝ᵥ r_vec)) = (r_vec ⬝ᵥ r_vec) ^ 2 := by
      dsimp [t]; field_simp [hq1]
    have hmul_step := mul_nonneg (by linarith : 0 ≤ q + 1) hstep
    nlinarith [sq_pos_of_pos hr_pos, mul_nonneg (sq_nonneg t) hq_nn]
  · intro heq ⟨w', β'⟩
    have hr0 : g0 + algoLinsysMatrix Z D T y *ᵥ x0 = 0 := by rw [← hgrad, sub_eq_zero]; exact heq
    have h1 := hF_eq w' β'; have h2 := hF_eq w β; have hlin := hlin_id w' β'
    dsimp only at h1 h2; rw [hr0, zero_dotProduct, zero_add] at hlin
    have hpsd := hA_psd (linsysVec (w' - w) (β' - β))
    nlinarith

/-- **Step 1a `L_σ` optimality bridge (`\eqref{eq-linsys}`, lines 696–715)**: when `0 < σ`,
`D` is symmetric, `T` is positive semidefinite, `r > 0`, `ξ ∈ ℝ^n_+`, and `u ∈ B`, `(w, β)`
minimizes `L_σ(r, w', β', ξ, u; α, ρ) + (σ / 2) ‖w' - wk‖_T^2` over all `(w', β')` if and only
if `A [w; β] = h̄^k`. -/
theorem isMinOn_augLagrangianSigma_step1a_iff {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) {D T : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.IsSymm) (hT : T.PosSemidef) (y : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {r ξ : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i) (hξ : ξ ∈ nonnegOrthant n)
    (α : Fin n → ℝ) (wk : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ unitBallSet d) (ρ w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        augLagrangianSigma q C e Z D y σ r p.1 p.2 ξ u α ρ +
          (((σ / 2) * ((p.1.ofLp - wk.ofLp) ⬝ᵥ (T *ᵥ (p.1.ofLp - wk.ofLp))) : ℝ) : EReal))
      Set.univ (w, β) ↔
    algoLinsysMatrix Z D T y *ᵥ linsysVec w β = linsysRhs Z D T y σ r ξ α wk u ρ := by
  let c : ℝ := primalObj q C e r ξ -
    (1 / (2 * σ)) * ‖WithLp.toLp 2 α‖ ^ 2 - (1 / (2 * σ)) * ‖ρ‖ ^ 2
  let f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦
    (σ / 2) *
        ‖WithLp.toLp 2 (fun i : Fin n ↦
          (Zᵀ *ᵥ p.1.ofLp) i + p.2 * y i + ξ i - r i - σ⁻¹ * α i)‖ ^ 2 +
      (σ / 2) * ‖WithLp.toLp 2 (D *ᵥ (p.1.ofLp - u.ofLp)) - σ⁻¹ • ρ‖ ^ 2 +
      (σ / 2) * ((p.1.ofLp - wk.ofLp) ⬝ᵥ (T *ᵥ (p.1.ofLp - wk.ofLp)))
  have hobj : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      augLagrangianSigma q C e Z D y σ r p.1 p.2 ξ u α ρ +
        (((σ / 2) * ((p.1.ofLp - wk.ofLp) ⬝ᵥ (T *ᵥ (p.1.ofLp - wk.ofLp))) : ℝ) : EReal) =
      ((c + f p : ℝ) : EReal) := fun p ↦ by
    rw [augLagrangianSigma_eq_coe_of_feasible q C e Z D y σ hr hξ p.1 p.2 hu α ρ,
      ← EReal.coe_add]
    congr 1; dsimp only [c, f]; ring
  rw [← step1a_exact_iff_linsys Z hD hT y hσ r ξ α wk u ρ w β]
  simp only [isMinOn_univ_iff, hobj, EReal.coe_le_coe_iff, add_le_add_iff_left, f]

/-- Change in `linsysRhs` when `r` is replaced by `rNext`: `[Z; yᵀ] *ᵥ (rNext - r)`. -/
theorem linsysRhs_sub_r_eq {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ) (σ : ℝ)
    (r rNext ξ α : Fin n → ℝ) (w u ρ : EuclideanSpace ℝ (Fin d)) :
    linsysRhs Z D T y σ rNext ξ α w u ρ - linsysRhs Z D T y σ r ξ α w u ρ =
      Sum.elim (Z *ᵥ (rNext - r)) (fun _ : Unit ↦ y ⬝ᵥ (rNext - r)) := by
  ext x
  have hvec : (fun i ↦ ξ i - rNext i - σ⁻¹ * α i) =
      (fun i ↦ ξ i - r i - σ⁻¹ * α i) - (rNext - r) := by ext i; simp; ring
  cases x with
  | inl j =>
    dsimp only [linsysRhs, Pi.sub_apply, Sum.elim_inl]
    rw [hvec, Matrix.mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  | inr _ =>
    simp only [linsysRhs, Pi.sub_apply, Sum.elim_inr]
    rw [hvec, dotProduct_sub]; ring

/-- **Step 1c reuse criterion (lines 755–762)**: if `(wBar, βBar)` from Step 1a has residual
`≤ ε` and `‖[Z; yᵀ] *ᵥ (rNext - r)‖ ≤ 4 * ε`, then `(wBar, βBar)` already satisfies the Step 1c
accuracy bound `≤ 5 * ε`. -/
theorem step1c_reuse_of_residual_le {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ) (σ : ℝ)
    (r rNext ξ α : Fin n → ℝ) (w u ρ wBar : EuclideanSpace ℝ (Fin d)) (βBar ε : ℝ)
    (h1a : ‖WithLp.toLp 2 (linsysRhs Z D T y σ r ξ α w u ρ -
      algoLinsysMatrix Z D T y *ᵥ linsysVec wBar βBar)‖ ≤ ε)
    (hdiff : ‖WithLp.toLp 2 (Sum.elim (Z *ᵥ (rNext - r)) (fun _ : Unit ↦ y ⬝ᵥ (rNext - r)))‖ ≤
      4 * ε) :
    ‖WithLp.toLp 2 (linsysRhs Z D T y σ rNext ξ α w u ρ -
      algoLinsysMatrix Z D T y *ᵥ linsysVec wBar βBar)‖ ≤ 5 * ε := by
  have hsplit : WithLp.toLp 2 (linsysRhs Z D T y σ rNext ξ α w u ρ -
      algoLinsysMatrix Z D T y *ᵥ linsysVec wBar βBar) =
      WithLp.toLp 2 (linsysRhs Z D T y σ r ξ α w u ρ -
        algoLinsysMatrix Z D T y *ᵥ linsysVec wBar βBar) +
      WithLp.toLp 2 (Sum.elim (Z *ᵥ (rNext - r)) (fun _ : Unit ↦ y ⬝ᵥ (rNext - r))) :=
    WithLp.ofLp_injective 2 (by
      rw [WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
        ← linsysRhs_sub_r_eq Z D T y σ r rNext ξ α w u ρ]; abel)
  rw [hsplit]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ ε + 4 * ε := add_le_add h1a hdiff
    _ = 5 * ε := by ring

/-- Euclidean unit-ball projection `g ↦ g` if `‖g‖ ≤ 1` else `‖g‖⁻¹ • g`. -/
private def unitBallProj {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ‖g‖ ≤ 1 then g else ‖g‖⁻¹ • g

private lemma unitBallProj_mem {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    unitBallProj g ∈ unitBallSet d := by
  rw [mem_unitBallSet_iff]; dsimp only [unitBallProj]
  split_ifs with hg
  · exact hg
  · have hg_pos : 0 < ‖g‖ := lt_trans zero_lt_one (not_le.mp hg)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']

private lemma unitBallProj_inner_le {d : ℕ} (g : EuclideanSpace ℝ (Fin d))
    {u' : EuclideanSpace ℝ (Fin d)} (hu' : u' ∈ unitBallSet d) :
    ⟪g - unitBallProj g, u' - unitBallProj g⟫ ≤ 0 := by
  rw [mem_unitBallSet_iff] at hu'; dsimp only [unitBallProj]
  split_ifs with hg
  · simp
  · have hg_gt : 1 < ‖g‖ := not_le.mp hg
    have hg_pos : 0 < ‖g‖ := lt_trans zero_lt_one hg_gt
    have hsub : g - ‖g‖⁻¹ • g = (1 - ‖g‖⁻¹) • g := by module
    rw [hsub, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show ‖g‖⁻¹ * ‖g‖ ^ 2 = ‖g‖ by field_simp [hg_pos.ne']]
    have h2 : ⟪g, u'⟫ ≤ ‖g‖ :=
      (real_inner_le_norm g u').trans (mul_le_of_le_one_right (norm_nonneg g) hu')
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hg_gt).le)
      (sub_nonpos.mpr h2)

/-- Exact Step 2 closed-form update for `u^{k+1}`: Euclidean projection of
`g^k = w^{k+1} - (σ μ)⁻¹ ρ^k` onto the unit ball `B = {u | ‖u‖ ≤ 1}` (lines 769–772). -/
def step2UpdateU {d : ℕ} (σ μ : ℝ)
    (wNext ρ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  unitBallProj (wNext - (σ * μ)⁻¹ • ρ)

theorem step2UpdateU_mem_unitBallSet {d : ℕ} (σ μ : ℝ)
    (wNext ρ : EuclideanSpace ℝ (Fin d)) :
    step2UpdateU σ μ wNext ρ ∈ unitBallSet d :=
  unitBallProj_mem _

theorem step2UpdateU_inner_le {d : ℕ} (σ μ : ℝ)
    (wNext ρ : EuclideanSpace ℝ (Fin d)) {u' : EuclideanSpace ℝ (Fin d)}
    (hu' : u' ∈ unitBallSet d) :
    ⟪(wNext - (σ * μ)⁻¹ • ρ) - step2UpdateU σ μ wNext ρ,
      u' - step2UpdateU σ μ wNext ρ⟫ ≤ 0 :=
  unitBallProj_inner_le _ hu'

/-- **Exact Step 2 optimality for `u^{k+1}` (lines 769–772)**: when `0 < σ` and `μ ≠ 0`,
`u ∈ unitBallSet d` minimizes `(σ / 2) ‖(μ • 1)(wNext - u) - σ⁻¹ ρ‖²` on `unitBallSet d`
if and only if `u = step2UpdateU σ μ wNext ρ`. -/
theorem isMinOn_step2UpdateU_iff {d : ℕ} {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ≠ 0)
    (wNext ρ u : EuclideanSpace ℝ (Fin d)) (hu : u ∈ unitBallSet d) :
    IsMinOn (fun u' : EuclideanSpace ℝ (Fin d) ↦
        (σ / 2) * ‖WithLp.toLp 2 ((μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
          (wNext.ofLp - u'.ofLp)) - σ⁻¹ • ρ‖ ^ 2)
      (unitBallSet d) u ↔
    u = step2UpdateU σ μ wNext ρ := by
  set g : EuclideanSpace ℝ (Fin d) := wNext - (σ * μ)⁻¹ • ρ
  set uStar : EuclideanSpace ℝ (Fin d) := step2UpdateU σ μ wNext ρ
  have huStar : uStar ∈ unitBallSet d := step2UpdateU_mem_unitBallSet σ μ wNext ρ
  have hobj : ∀ u' : EuclideanSpace ℝ (Fin d),
      (σ / 2) * ‖WithLp.toLp 2 ((μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        (wNext.ofLp - u'.ofLp)) - σ⁻¹ • ρ‖ ^ 2 =
      ((σ * μ ^ 2) / 2) * ‖u' - g‖ ^ 2 := by
    intro u'
    have hvec : WithLp.toLp 2 ((μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        (wNext.ofLp - u'.ofLp)) - σ⁻¹ • ρ = (-μ) • (u' - g) := by
      apply WithLp.ofLp_injective 2; ext j
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul, g]
      field_simp [hσ.ne', hμ]; ring
    rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hpyth : ∀ u' : EuclideanSpace ℝ (Fin d),
      ‖u' - g‖ ^ 2 = ‖u' - uStar‖ ^ 2 - 2 * ⟪g - uStar, u' - uStar⟫ + ‖uStar - g‖ ^ 2 := by
    intro u'
    have hsplit : u' - g = (u' - uStar) - (g - uStar) := by abel
    rw [hsplit, norm_sub_sq_real, norm_sub_rev uStar g, real_inner_comm (u' - uStar) (g - uStar)]
  have hpyth_self : ‖uStar - uStar‖ ^ 2 - 2 * ⟪g - uStar, uStar - uStar⟫ + ‖uStar - g‖ ^ 2 =
      ‖uStar - g‖ ^ 2 := by simp
  have hc_pos : 0 < (σ * μ ^ 2) / 2 := by positivity
  simp only [isMinOn_iff, hobj]
  constructor
  · intro hmin
    have hle := hmin uStar huStar
    rw [hpyth u, hpyth uStar, hpyth_self] at hle
    have h1 := le_of_mul_le_mul_left hle hc_pos
    have h2 : ⟪g - uStar, u - uStar⟫ ≤ 0 := unitBallProj_inner_le g hu
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (u - uStar)]) (norm_nonneg _)))
  · rintro rfl u' hu'
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    rw [hpyth u', hpyth uStar, hpyth_self]
    have h1 : ⟪g - uStar, u' - uStar⟫ ≤ 0 := unitBallProj_inner_le g hu'
    linarith [sq_nonneg ‖u' - uStar‖]

private lemma isMinOn_univ_ereal_iff {α : Type*} {S : Set α} (f : α → ℝ) {g : α → EReal}
    {x : α} (hx : x ∈ S) (c : ℝ) (hmem : ∀ y ∈ S, g y = ((c + f y : ℝ) : EReal))
    (htop : ∀ y, y ∉ S → g y = ⊤) :
    IsMinOn g Set.univ x ↔ IsMinOn f S x := by
  rw [isMinOn_univ_iff, isMinOn_iff]
  refine ⟨fun h y hy ↦ ?_, fun h y ↦ ?_⟩
  · have hle := h y; rw [hmem x hx, hmem y hy, EReal.coe_le_coe_iff] at hle; linarith
  · by_cases hy : y ∈ S
    · rw [hmem x hx, hmem y hy, EReal.coe_le_coe_iff]; linarith [h y hy]
    · rw [htop y hy]; exact le_top

/-- **Step 2 `L_σ` optimality bridge for `u^{k+1}` (lines 765–772)**: minimizing
`u' ↦ L_σ(r, wNext, βNext, ξ, u'; α, ρ)` over all `u' ∈ ℝ^d` holds if and only if
`u = step2UpdateU σ μ wNext ρ`. -/
theorem isMinOn_augLagrangianSigma_step2U_iff {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ≠ 0)
    {r ξ : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i) (hξ : ξ ∈ nonnegOrthant n)
    (wNext : EuclideanSpace ℝ (Fin d)) (βNext : ℝ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ unitBallSet d) (α : Fin n → ℝ) (ρ : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun u' : EuclideanSpace ℝ (Fin d) ↦
        augLagrangianSigma q C e Z (μ • 1) y σ r wNext βNext ξ u' α ρ)
      Set.univ u ↔
    u = step2UpdateU σ μ wNext ρ := by
  let c : ℝ := primalObj q C e r ξ +
    (σ / 2) * ‖WithLp.toLp 2 (fun i : Fin n ↦
      (Zᵀ *ᵥ wNext.ofLp) i + βNext * y i + ξ i - r i - σ⁻¹ * α i)‖ ^ 2 -
    (1 / (2 * σ)) * ‖WithLp.toLp 2 α‖ ^ 2 - (1 / (2 * σ)) * ‖ρ‖ ^ 2
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun u' ↦
    (σ / 2) * ‖WithLp.toLp 2 ((μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
      (wNext.ofLp - u'.ofLp)) - σ⁻¹ • ρ‖ ^ 2
  rw [isMinOn_univ_ereal_iff g hu c (fun u' hu' ↦ by
      rw [augLagrangianSigma_eq_coe_of_feasible q C e Z (μ • 1) y σ hr hξ wNext βNext hu' α ρ]
      congr 1; dsimp only [c, g]; ring)
    (fun u' hu' ↦ by
      simp only [augLagrangianSigma, reformulatedPrimalObjEReal,
        primalObjEReal_eq_coe_of_pos q C e hr ξ, infinityIndicator_of_notMem hu',
        infinityIndicator_of_mem hξ, EReal.coe_add_top, add_zero, EReal.top_add_coe])]
  exact isMinOn_step2UpdateU_iff hσ hμ wNext ρ u hu

/-- Exact Step 2 closed-form update for `ξ^{k+1}`: coordinatewise projection onto `ℝ^n_+`
(lines 774–775). -/
def step2UpdateXi {d n : ℕ} (C σ : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (rNext : Fin n → ℝ) (wNext : EuclideanSpace ℝ (Fin d)) (βNext : ℝ)
    (α : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ max 0 (rNext i - (Zᵀ *ᵥ wNext.ofLp) i - βNext * y i + σ⁻¹ * α i - σ⁻¹ * C * e i)

@[simp, grind =]
theorem step2UpdateXi_apply {d n : ℕ} (C σ : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (rNext : Fin n → ℝ) (wNext : EuclideanSpace ℝ (Fin d)) (βNext : ℝ)
    (α : Fin n → ℝ) (i : Fin n) :
    step2UpdateXi C σ e Z y rNext wNext βNext α i =
      max 0 (rNext i - (Zᵀ *ᵥ wNext.ofLp) i - βNext * y i + σ⁻¹ * α i - σ⁻¹ * C * e i) := by
  rfl

theorem step2UpdateXi_mem_nonnegOrthant {d n : ℕ} (C σ : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (rNext : Fin n → ℝ) (wNext : EuclideanSpace ℝ (Fin d)) (βNext : ℝ)
    (α : Fin n → ℝ) :
    step2UpdateXi C σ e Z y rNext wNext βNext α ∈ nonnegOrthant n :=
  fun _ ↦ le_max_left _ _

/-- **Exact Step 2 optimality for `ξ^{k+1}` (lines 774–775)**: when `0 < σ`, `ξ ∈ nonnegOrthant n`
minimizes `C ⟪e, ξ⟫ + (σ / 2) ‖Zᵀ wNext + βNext y + ξ - rNext - σ⁻¹ α‖²` on `nonnegOrthant n`
if and only if `ξ = step2UpdateXi C σ e Z y rNext wNext βNext α`. -/
theorem isMinOn_step2UpdateXi_iff {d n : ℕ} {C σ : ℝ} (hσ : 0 < σ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (rNext : Fin n → ℝ) (wNext : EuclideanSpace ℝ (Fin d)) (βNext : ℝ)
    (α ξ : Fin n → ℝ) (hξ : ξ ∈ nonnegOrthant n) :
    IsMinOn (fun ξ' : Fin n → ℝ ↦
        C * (∑ i : Fin n, e i * ξ' i) +
          (σ / 2) * ‖WithLp.toLp 2 (fun i : Fin n ↦
            (Zᵀ *ᵥ wNext.ofLp) i + βNext * y i + ξ' i - rNext i - σ⁻¹ * α i)‖ ^ 2)
      (nonnegOrthant n) ξ ↔
    ξ = step2UpdateXi C σ e Z y rNext wNext βNext α := by
  set a : Fin n → ℝ := fun i ↦
    rNext i - (Zᵀ *ᵥ wNext.ofLp) i - βNext * y i + σ⁻¹ * α i - σ⁻¹ * C * e i
  set ξStar : Fin n → ℝ := step2UpdateXi C σ e Z y rNext wNext βNext α
  have hξStar : ξStar ∈ nonnegOrthant n :=
    step2UpdateXi_mem_nonnegOrthant C σ e Z y rNext wNext βNext α
  have hcoord : ∀ (i : Fin n) (t : ℝ),
      C * (e i * t) +
          (σ / 2) * ((Zᵀ *ᵥ wNext.ofLp) i + βNext * y i + t - rNext i - σ⁻¹ * α i) ^ 2 =
        (σ / 2) * (t - a i) ^ 2 + (C * (e i * a i) + (C * e i) ^ 2 / (2 * σ)) := by
    intro i t
    have h1 : (Zᵀ *ᵥ wNext.ofLp) i + βNext * y i + t - rNext i - σ⁻¹ * α i =
        (t - a i) - σ⁻¹ * C * e i := by dsimp only [a]; ring
    rw [h1]; field_simp [hσ.ne']; ring
  have hobj : ∀ ξ' : Fin n → ℝ,
      C * (∑ i : Fin n, e i * ξ' i) +
        (σ / 2) * ‖WithLp.toLp 2 (fun i : Fin n ↦
          (Zᵀ *ᵥ wNext.ofLp) i + βNext * y i + ξ' i - rNext i - σ⁻¹ * α i)‖ ^ 2 =
      (σ / 2) * (∑ i : Fin n, (ξ' i - a i) ^ 2) +
        ∑ i : Fin n, (C * (e i * a i) + (C * e i) ^ 2 / (2 * σ)) := by
    intro ξ'
    rw [sum_sq_toLp_fin, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun i _ ↦ hcoord i (ξ' i), Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1d : ∀ (i : Fin n) (t : ℝ), 0 ≤ t → (ξStar i - a i) ^ 2 ≤ (t - a i) ^ 2 := by
    intro i t ht; dsimp only [ξStar, step2UpdateXi]
    rcases le_total (a i) 0 with hai | hai
    · rw [max_eq_left hai, zero_sub, neg_sq]; nlinarith
    · rw [max_eq_right hai, sub_self, sq, zero_mul]; exact sq_nonneg _
  have hhalf : 0 < σ / 2 := half_pos hσ
  simp only [isMinOn_iff, hobj]
  constructor
  · intro hmin
    have hsum_le : ∑ i : Fin n, (ξ i - a i) ^ 2 ≤ ∑ i : Fin n, (ξStar i - a i) ^ 2 :=
      le_of_mul_le_mul_left (by linarith [hmin ξStar hξStar]) hhalf
    have hdiff_sum : ∑ j : Fin n, ((ξ j - a j) ^ 2 - (ξStar j - a j) ^ 2) ≤ 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    ext i
    have hterm_le : (ξ i - a i) ^ 2 - (ξStar i - a i) ^ 2 ≤ 0 := by
      have hsingle := Finset.single_le_sum
        (fun j _ ↦ sub_nonneg.mpr (h1d j (ξ j) (hξ j))) (Finset.mem_univ i)
      linarith
    dsimp only [ξStar, step2UpdateXi] at hterm_le ⊢
    rcases le_total (a i) 0 with hai | hai
    · rw [max_eq_left hai, zero_sub, neg_sq] at hterm_le
      rw [max_eq_left hai]; nlinarith [hξ i]
    · rw [max_eq_right hai, sub_self, sq] at hterm_le
      rw [max_eq_right hai]; nlinarith [sq_nonneg (ξ i - a i)]
  · rintro rfl ξ' hξ'
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1d i (ξ' i) (hξ' i)
    linarith [mul_le_mul_of_nonneg_left hsum hhalf.le]

/-- **Step 2 `L_σ` optimality bridge for `ξ^{k+1}` (lines 765–775)**: minimizing
`ξ' ↦ L_σ(r, wNext, βNext, ξ', u; α, ρ)` over all `ξ' ∈ ℝ^n` holds if and only if
`ξ = step2UpdateXi C σ e Z y r wNext βNext α`. -/
theorem isMinOn_augLagrangianSigma_step2Xi_iff {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ)
    {σ : ℝ} (hσ : 0 < σ) {r ξ : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i)
    (hξ : ξ ∈ nonnegOrthant n) (wNext : EuclideanSpace ℝ (Fin d)) (βNext : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ unitBallSet d)
    (α : Fin n → ℝ) (ρ : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun ξ' : Fin n → ℝ ↦
        augLagrangianSigma q C e Z D y σ r wNext βNext ξ' u α ρ)
      Set.univ ξ ↔
    ξ = step2UpdateXi C σ e Z y r wNext βNext α := by
  let c : ℝ := (∑ i : Fin n, (r i) ^ (-q)) +
    (σ / 2) * ‖WithLp.toLp 2 (D *ᵥ (wNext.ofLp - u.ofLp)) - σ⁻¹ • ρ‖ ^ 2 -
    (1 / (2 * σ)) * ‖WithLp.toLp 2 α‖ ^ 2 - (1 / (2 * σ)) * ‖ρ‖ ^ 2
  let h : (Fin n → ℝ) → ℝ := fun ξ' ↦
    C * (∑ i : Fin n, e i * ξ' i) +
      (σ / 2) * ‖WithLp.toLp 2 (fun i : Fin n ↦
        (Zᵀ *ᵥ wNext.ofLp) i + βNext * y i + ξ' i - r i - σ⁻¹ * α i)‖ ^ 2
  rw [isMinOn_univ_ereal_iff h hξ c (fun ξ' hξ' ↦ by
      rw [augLagrangianSigma_eq_coe_of_feasible q C e Z D y σ hr hξ' wNext βNext hu α ρ,
        primalObj_def]
      congr 1; dsimp only [c, h]; ring)
    (fun ξ' hξ' ↦ by
      simp only [augLagrangianSigma, reformulatedPrimalObjEReal,
        primalObjEReal_eq_coe_of_pos q C e hr ξ', infinityIndicator_of_mem hu,
        infinityIndicator_of_notMem hξ', add_zero, EReal.coe_add_top, EReal.top_add_coe])]
  exact isMinOn_step2UpdateXi_iff hσ e Z y r wNext βNext α ξ hξ

/-- Step 3 dual multiplier update for `α^{k+1}` (line 781). -/
def step3UpdateAlpha {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (σ τ : ℝ) (rNext : Fin n → ℝ) (wNext : EuclideanSpace ℝ (Fin d)) (βNext : ℝ)
    (ξNext α : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ α i - τ * σ * ((Zᵀ *ᵥ wNext.ofLp) i + βNext * y i + ξNext i - rNext i)

@[simp, grind =]
theorem step3UpdateAlpha_apply {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (σ τ : ℝ) (rNext : Fin n → ℝ) (wNext : EuclideanSpace ℝ (Fin d)) (βNext : ℝ)
    (ξNext α : Fin n → ℝ) (i : Fin n) :
    step3UpdateAlpha Z y σ τ rNext wNext βNext ξNext α i =
      α i - τ * σ * ((Zᵀ *ᵥ wNext.ofLp) i + βNext * y i + ξNext i - rNext i) := by
  rfl

/-- Step 3 dual multiplier update for `ρ^{k+1}` (line 782). -/
def step3UpdateRho {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (σ τ : ℝ)
    (wNext uNext ρ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ρ - (τ * σ) • WithLp.toLp 2 (D *ᵥ (wNext.ofLp - uNext.ofLp))

theorem step3UpdateRho_def {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (σ τ : ℝ)
    (wNext uNext ρ : EuclideanSpace ℝ (Fin d)) :
    step3UpdateRho D σ τ wNext uNext ρ =
      ρ - (τ * σ) • WithLp.toLp 2 (D *ᵥ (wNext.ofLp - uNext.ofLp)) := by
  rfl

/-- Predicate recording a primal–dual iterate sequence generated by **Algorithm 1**
(`inexact sGS-ADMM for \eqref{eq-gen}`, lines 686–786) with `D = μ • 1` (`μ ≠ 0`),
symmetric positive semidefinite `T`, golden-ratio dual step size `τ ∈ (0, (1 + √5) / 2)`,
and summable nonnegative nonincreasing tolerance sequence `ε`. -/
def IsAlgorithm1Sequence {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ)
    (μ σ τ : ℝ) (ε : ℕ → ℝ)
    (r ξ α : ℕ → Fin n → ℝ) (w u ρ : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℕ → ℝ) : Prop :=
  0 < σ ∧ 0 < τ ∧ τ < (1 + Real.sqrt 5) / 2 ∧ μ ≠ 0 ∧ T.PosSemidef ∧
    (∀ k : ℕ, 0 ≤ ε k) ∧ Antitone ε ∧ Summable ε ∧
    ∀ k : ℕ,
      let D : Matrix (Fin d) (Fin d) ℝ := μ • 1
      ∃ (wBar : EuclideanSpace ℝ (Fin d)) (βBar : ℝ),
        ‖WithLp.toLp 2 (linsysRhs Z D T y σ (r k) (ξ k) (α k) (w k) (u k) (ρ k) -
          algoLinsysMatrix Z D T y *ᵥ linsysVec wBar βBar)‖ ≤ ε k ∧
        (∀ i : Fin n, 0 < r (k + 1) i ∧
          |-(q / (r (k + 1) i) ^ (q + 1)) +
            σ * (r (k + 1) i -
              ((Zᵀ *ᵥ wBar.ofLp) i + βBar * y i + ξ k i - σ⁻¹ * α k i))| ≤
            ε k / Real.sqrt n) ∧
        ‖WithLp.toLp 2 (linsysRhs Z D T y σ (r (k + 1)) (ξ k) (α k) (w k) (u k) (ρ k) -
          algoLinsysMatrix Z D T y *ᵥ linsysVec (w (k + 1)) (β (k + 1)))‖ ≤ 5 * ε k ∧
        u (k + 1) = step2UpdateU σ μ (w (k + 1)) (ρ k) ∧
        ξ (k + 1) = step2UpdateXi C σ e Z y (r (k + 1)) (w (k + 1)) (β (k + 1)) (α k) ∧
        α (k + 1) =
          step3UpdateAlpha Z y σ τ (r (k + 1)) (w (k + 1)) (β (k + 1)) (ξ (k + 1)) (α k) ∧
        ρ (k + 1) = step3UpdateRho D σ τ (w (k + 1)) (u (k + 1)) (ρ k)

theorem isAlgorithm1Sequence_def {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ)
    (μ σ τ : ℝ) (ε : ℕ → ℝ)
    (r ξ α : ℕ → Fin n → ℝ) (w u ρ : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℕ → ℝ) :
    IsAlgorithm1Sequence q C e Z T y μ σ τ ε r ξ α w u ρ β ↔
      0 < σ ∧ 0 < τ ∧ τ < (1 + Real.sqrt 5) / 2 ∧ μ ≠ 0 ∧ T.PosSemidef ∧
        (∀ k : ℕ, 0 ≤ ε k) ∧ Antitone ε ∧ Summable ε ∧
        ∀ k : ℕ,
          let D : Matrix (Fin d) (Fin d) ℝ := μ • 1
          ∃ (wBar : EuclideanSpace ℝ (Fin d)) (βBar : ℝ),
            ‖WithLp.toLp 2 (linsysRhs Z D T y σ (r k) (ξ k) (α k) (w k) (u k) (ρ k) -
              algoLinsysMatrix Z D T y *ᵥ linsysVec wBar βBar)‖ ≤ ε k ∧
            (∀ i : Fin n, 0 < r (k + 1) i ∧
              |-(q / (r (k + 1) i) ^ (q + 1)) +
                σ * (r (k + 1) i -
                  ((Zᵀ *ᵥ wBar.ofLp) i + βBar * y i + ξ k i - σ⁻¹ * α k i))| ≤
                ε k / Real.sqrt n) ∧
            ‖WithLp.toLp 2 (linsysRhs Z D T y σ (r (k + 1)) (ξ k) (α k) (w k) (u k) (ρ k) -
              algoLinsysMatrix Z D T y *ᵥ linsysVec (w (k + 1)) (β (k + 1)))‖ ≤ 5 * ε k ∧
            u (k + 1) = step2UpdateU σ μ (w (k + 1)) (ρ k) ∧
            ξ (k + 1) = step2UpdateXi C σ e Z y (r (k + 1)) (w (k + 1)) (β (k + 1)) (α k) ∧
            α (k + 1) =
              step3UpdateAlpha Z y σ τ (r (k + 1)) (w (k + 1)) (β (k + 1)) (ξ (k + 1)) (α k) ∧
            ρ (k + 1) = step3UpdateRho D σ τ (w (k + 1)) (u (k + 1)) (ρ k) :=
  Iff.rfl

/-- Frobenius norm `‖Z‖_F = √(∑_{j,i} Z_{j,i}²)` of a matrix `Z ∈ ℝ^{d × n}` (line 791). -/
def frobeniusNorm {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin d, ∑ i : Fin n, Z j i ^ 2)

theorem frobeniusNorm_nonneg {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) :
    0 ≤ frobeniusNorm Z :=
  Real.sqrt_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- `frobeniusNorm Z` agrees with Mathlib's Frobenius norm `‖Z‖` (`Matrix.Norms.Frobenius`). -/
theorem frobeniusNorm_eq_norm {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) :
    frobeniusNorm Z = ‖Z‖ := by
  rw [frobeniusNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]

/-- Implementation tolerance sequence `ε_k = c / (1 + ‖Z‖_F) / (k + 1)^(1.5)` (lines 789–791). -/
def implToleranceSeq {d n : ℕ} (c : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) : ℝ :=
  c / (1 + frobeniusNorm Z) / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)

theorem implToleranceSeq_nonneg {d n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (Z : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    0 ≤ implToleranceSeq c Z k := by
  have h1 : 0 < 1 + frobeniusNorm Z := by linarith [frobeniusNorm_nonneg Z]
  have h2 : 0 < ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  dsimp only [implToleranceSeq]; positivity

theorem antitone_implToleranceSeq {d n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (Z : Matrix (Fin d) (Fin n) ℝ) :
    Antitone (implToleranceSeq c Z) := by
  intro k m hkm
  have h1 : 0 < 1 + frobeniusNorm Z := by linarith [frobeniusNorm_nonneg Z]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbase : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkm 1
  exact div_le_div_of_nonneg_left (div_nonneg hc h1.le)
    (Real.rpow_pos_of_pos hk_pos _) (Real.rpow_le_rpow hk_pos.le hbase (by norm_num))

theorem summable_implToleranceSeq {d n : ℕ} (c : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) :
    Summable (implToleranceSeq c Z) := by
  have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    (summable_nat_add_iff 1).mpr hp
  have heq : implToleranceSeq c Z =
      fun k : ℕ ↦ (c / (1 + frobeniusNorm Z)) * (((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    ext k; simp only [implToleranceSeq, div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
  rw [heq]; exact Summable.mul_left _ hshift

/-! ### 3. Section 3.1 CST block decomposition and positive definiteness -/

/-- CST block matrix `A_1^* = [-I_n; 0] ∈ ℝ^{(n + d) × n}` (line 825). -/
def cstBlockA1 (d n : ℕ) : Matrix (Fin n ⊕ Fin d) (Fin n) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl i => if i = c then -1 else 0
    | Sum.inr _ => 0

/-- CST block matrix `A_2^* = [[Zᵀ, y], [D, 0]] ∈ ℝ^{(n + d) × (d + 1)}` (line 826). -/
def cstBlockA2 {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin d) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks Zᵀ (Matrix.of fun (i : Fin n) (_ : Unit) ↦ y i) D 0

/-- CST block matrix `B^* = [[I_n, 0], [0, -D]] ∈ ℝ^{(n + d) × (n + d)}` (line 827). -/
def cstBlockB {d n : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 0 0 (-D)

/-- CST Schur-complement matrix `M = [[Z Zᵀ + D² + T, Z y], [(Z y)ᵀ, yᵀ y]]` (lines 845–848). -/
def cstMatrixM {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  algoLinsysMatrix Z D T y

/-- CST block identity `A_1 A_1^* = I_n` (line 837). -/
theorem cstBlockA1_transpose_mul_self (d n : ℕ) :
    (cstBlockA1 d n)ᵀ * cstBlockA1 d n = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, cstBlockA1, Matrix.transpose_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hk; simp [hk]
  · simp

/-- CST block identity `A_1 A_2^* = [-Zᵀ, -y]` (line 837). -/
theorem cstBlockA1_transpose_mul_A2 {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ) :
    (cstBlockA1 d n)ᵀ * cstBlockA2 Z D y =
      Matrix.of fun (i : Fin n) (x : Fin d ⊕ Unit) ↦
        Sum.elim (fun j ↦ -Z j i) (fun _ ↦ -y i) x := by
  ext i x
  rcases x with j | _ <;>
    simp [cstBlockA1, cstBlockA2, Matrix.mul_apply, Fintype.sum_sum_type]

/-- CST block identity `A_2 A_2^* + diag(T, 0) = M` for symmetric `D` (lines 838, 845–848). -/
theorem cstBlockA2_transpose_mul_self_add_T {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm) (T : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → ℝ) :
    (cstBlockA2 Z D y)ᵀ * cstBlockA2 Z D y + Matrix.fromBlocks T 0 0 0 = cstMatrixM Z D T y := by
  rw [cstBlockA2, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    hD.eq, ← sq, cstMatrixM, algoLinsysMatrix]
  simp only [Matrix.mul_zero, add_zero]
  refine Matrix.ext_iff_blocks.mpr ⟨rfl, ?_, ?_, ?_⟩
  · ext _ _; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · ext _ _; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  · ext _ _; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Joint CST block decomposition `[A_1; A_2] [A_1^*, A_2^*] + diag(0, T, 0) =
[[I_n, [-Zᵀ, -y]], [[-Zᵀ, -y]ᵀ, M]]` (lines 830–848). -/
theorem cstBlockA_joint_mul_add_T {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm) (T : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → ℝ) :
    let J : Matrix (Fin n ⊕ (Fin d ⊕ Unit)) (Fin n ⊕ Fin d) ℝ :=
      Matrix.of (Sum.elim (cstBlockA1 d n)ᵀ (cstBlockA2 Z D y)ᵀ)
    let B₁₂ : Matrix (Fin n) (Fin d ⊕ Unit) ℝ :=
      Matrix.of fun i x ↦ Sum.elim (fun j ↦ -Z j i) (fun _ ↦ -y i) x
    J * Jᵀ + Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 0 (Matrix.fromBlocks T 0 0 0) =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) B₁₂ B₁₂ᵀ (cstMatrixM Z D T y) := by
  dsimp only
  set J : Matrix (Fin n ⊕ (Fin d ⊕ Unit)) (Fin n ⊕ Fin d) ℝ :=
    Matrix.of (Sum.elim (cstBlockA1 d n)ᵀ (cstBlockA2 Z D y)ᵀ)
  set B₁₂ : Matrix (Fin n) (Fin d ⊕ Unit) ℝ :=
    Matrix.of fun i x ↦ Sum.elim (fun j ↦ -Z j i) (fun _ ↦ -y i) x
  rw [← Matrix.fromBlocks_toBlocks (J * Jᵀ), Matrix.fromBlocks_add]
  have hb₁₁ : (J * Jᵀ).toBlocks₁₁ = 1 := by
    rw [← cstBlockA1_transpose_mul_self d n]
    ext _ _
    simp only [J, Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.transpose_apply, Matrix.of_apply]
    congr 1
  have hb₁₂ : (J * Jᵀ).toBlocks₁₂ = B₁₂ := by
    dsimp only [B₁₂]; rw [← cstBlockA1_transpose_mul_A2 Z D y]
    ext _ _
    simp only [J, Matrix.toBlocks₁₂, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.transpose_apply, Matrix.of_apply]
    congr 1
  have hb₂₁ : (J * Jᵀ).toBlocks₂₁ = B₁₂ᵀ := by
    dsimp only [B₁₂]; rw [← cstBlockA1_transpose_mul_A2 Z D y]
    ext _ _
    simp only [J, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.transpose_apply, Matrix.of_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hb₂₂ : (J * Jᵀ).toBlocks₂₂ = (cstBlockA2 Z D y)ᵀ * cstBlockA2 Z D y := by
    ext _ _
    simp only [J, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.transpose_apply, Matrix.of_apply]
    congr 1
  rw [hb₁₁, hb₁₂, hb₂₁, hb₂₂, add_zero, add_zero, add_zero,
    cstBlockA2_transpose_mul_self_add_T Z hD T y]

/-- **Positive definiteness `M ≻ 0` (line 848)**: for `D = μ • 1` (`μ ≠ 0`), `T.PosSemidef`,
and `y ≠ 0`, `cstMatrixM Z (μ • 1) T y` is symmetric positive definite. -/
theorem cstMatrixM_posDef {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.PosSemidef)
    {y : Fin n → ℝ} (hy : y ≠ 0) {μ : ℝ} (hμ : μ ≠ 0) :
    (cstMatrixM Z (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) T y).PosDef := by
  have hD : (μ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := by
    ext j k; simp [Matrix.one_apply, eq_comm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨algoLinsysMatrix_isSymm Z hD hT.isHermitian y, fun v hv ↦ ?_⟩
  simp only [star_trivial, cstMatrixM]; rw [algoLinsysMatrix_quad Z hD T y v]
  let vw : Fin d → ℝ := fun j ↦ v (Sum.inl j)
  let vβ : ℝ := v (Sum.inr ())
  have hD_eq : ((μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ vw) ⬝ᵥ
      ((μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ vw) = μ ^ 2 * (vw ⬝ᵥ vw) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]; ring
  rw [hD_eq]
  have h1 := dotProduct_self_nonneg (fun i ↦ (Zᵀ *ᵥ vw) i + vβ * y i)
  have h2 : 0 ≤ μ ^ 2 * (vw ⬝ᵥ vw) := mul_nonneg (sq_nonneg μ) (dotProduct_self_nonneg vw)
  have h3 := posSemidef_dotProduct_nonneg hT vw
  refine lt_of_le_of_ne (by linarith) (fun heq ↦ hv ?_)
  have hvw_zero : vw = 0 := (dotProduct_self_eq_zero_iff vw).mp
    ((mul_eq_zero.mp (by linarith)).resolve_left (pow_ne_zero 2 hμ))
  have h1_zero : (fun i ↦ (Zᵀ *ᵥ vw) i + vβ * y i) = 0 :=
    (dotProduct_self_eq_zero_iff _).mp (by linarith)
  have hvβ_zero : vβ = 0 := by
    by_contra hvβ
    refine hy (funext fun i ↦ ?_)
    have hi := congr_fun h1_zero i
    simp only [hvw_zero, Matrix.mulVec_zero, Pi.zero_apply, zero_add, mul_eq_zero] at hi
    exact hi.resolve_left hvβ
  ext (_ | _) <;> [exact congr_fun hvw_zero _; exact hvβ_zero]

/-- **Positive definiteness `B B^* ≻ 0` (line 841)**: for `D = μ • 1` with `μ ≠ 0`,
`cstBlockB D * (cstBlockB D)ᵀ = [[I_n, 0], [0, D²]]` is symmetric positive definite. -/
theorem cstBBt_posDef (d n : ℕ) {μ : ℝ} (hμ : μ ≠ 0) :
    (@cstBlockB d n (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      (@cstBlockB d n (μ • (1 : Matrix (Fin d) (Fin d) ℝ)))ᵀ).PosDef := by
  have hBBt : @cstBlockB d n (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      (@cstBlockB d n (μ • (1 : Matrix (Fin d) (Fin d) ℝ)))ᵀ =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0
        ((μ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    ext a b; rcases a with i | j <;> rcases b with i' | j' <;>
      simp [cstBlockB, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, sq]
  rw [hBBt, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext a b; rcases a with i | j <;> rcases b with i' | j' <;> simp [Matrix.one_apply, eq_comm]
  · simp only [star_trivial]
    let v1 : Fin n → ℝ := fun i ↦ v (Sum.inl i)
    let v2 : Fin d → ℝ := fun j ↦ v (Sum.inr j)
    have hquad : v ⬝ᵥ (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0
        ((μ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v) =
        (v1 ⬝ᵥ v1) + μ ^ 2 * (v2 ⬝ᵥ v2) := by
      have hv_eq : v = Sum.elim v1 v2 := by ext (_ | _) <;> rfl
      rw [hv_eq, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Matrix.one_mulVec, Sum.elim_comp_inr, Matrix.zero_mulVec,
        add_zero, zero_add, sumElim_dotProduct_sumElim, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    have h1 := dotProduct_self_nonneg v1
    have h2 : 0 ≤ μ ^ 2 * (v2 ⬝ᵥ v2) := mul_nonneg (sq_nonneg μ) (dotProduct_self_nonneg v2)
    refine lt_of_le_of_ne (by linarith) (fun heq ↦ hv ?_)
    have hv1_zero : v1 = 0 := (dotProduct_self_eq_zero_iff v1).mp (by linarith)
    have hv2_zero : v2 = 0 := (dotProduct_self_eq_zero_iff v2).mp
      ((mul_eq_zero.mp (by linarith)).resolve_left (pow_ne_zero 2 hμ))
    ext (_ | _) <;> [exact congr_fun hv1_zero _; exact congr_fun hv2_zero _]

/-! ### 4. Reformulated dual, KKT lifting, and duality (`Theorem 1`) -/

/-- Dual feasible region of `\eqref{eq-gen}`: `α ∈ F_D` and `Z α + Dᵀ ρ = 0` (lines 620–640). -/
@[expose] def IsReformulatedDualFeasible {d n : ℕ} (C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (y α : Fin n → ℝ) (ρ : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsDualFeasible C e y α ∧ Z *ᵥ α + Dᵀ *ᵥ ρ.ofLp = 0

theorem isReformulatedDualFeasible_def {d n : ℕ} (C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (y α : Fin n → ℝ) (ρ : EuclideanSpace ℝ (Fin d)) :
    IsReformulatedDualFeasible C e Z D y α ρ ↔
      IsDualFeasible C e y α ∧ Z *ᵥ α + Dᵀ *ᵥ ρ.ofLp = 0 :=
  Iff.rfl

/-- Dual maximization objective `κ ∑ᵢ αᵢ^(q / (q + 1)) - ‖Dᵀ ρ‖` of `\eqref{eq-gen}`. -/
@[expose] def reformulatedDualObj {d n : ℕ} (q : ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (α : Fin n → ℝ) (ρ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dualKappa q * (∑ i : Fin n, (α i) ^ (q / (q + 1))) - ‖WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)‖

theorem reformulatedDualObj_def {d n : ℕ} (q : ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (α : Fin n → ℝ) (ρ : EuclideanSpace ℝ (Fin d)) :
    reformulatedDualObj q D α ρ =
      dualKappa q * (∑ i : Fin n, (α i) ^ (q / (q + 1))) - ‖WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)‖ :=
  rfl

theorem reformulatedDualObj_eq_neg_dualPsi {d n : ℕ} (q : ℝ)
    {Z : Matrix (Fin d) (Fin n) ℝ} {D : Matrix (Fin d) (Fin d) ℝ}
    {α : Fin n → ℝ} {ρ : EuclideanSpace ℝ (Fin d)} (h : Z *ᵥ α + Dᵀ *ᵥ ρ.ofLp = 0) :
    reformulatedDualObj q D α ρ = -dualPsi q Z α := by
  have hv : WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp) = -WithLp.toLp 2 (Z *ᵥ α) :=
    WithLp.ofLp_injective 2 (eq_neg_of_add_eq_zero_right h)
  rw [reformulatedDualObj_def, dualPsi_def, hv, norm_neg]; ring

theorem reformulatedDualObj_eq_dualObj {d n : ℕ} (q : ℝ)
    {Z : Matrix (Fin d) (Fin n) ℝ} {D : Matrix (Fin d) (Fin d) ℝ}
    {α : Fin n → ℝ} {ρ : EuclideanSpace ℝ (Fin d)} (h : Z *ᵥ α + Dᵀ *ᵥ ρ.ofLp = 0) :
    reformulatedDualObj q D α ρ = dualObj q Z α := by
  rw [dualObj_def]; exact reformulatedDualObj_eq_neg_dualPsi q h

private lemma reformulated_primal_dual_identity {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    {Z : Matrix (Fin d) (Fin n) ℝ} {D : Matrix (Fin d) (Fin d) ℝ} {y r ξ : Fin n → ℝ}
    {w u : EuclideanSpace ℝ (Fin d)} {β : ℝ} {α : Fin n → ℝ} {ρ : EuclideanSpace ℝ (Fin d)}
    (hfeas : ∀ i : Fin n, (Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i = 0)
    (hDwu : D *ᵥ (w.ofLp - u.ofLp) = 0) (hyα : ∑ i : Fin n, y i * α i = 0)
    (hstat : Z *ᵥ α + Dᵀ *ᵥ ρ.ofLp = 0) :
    ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) =
      primalObj q C e r ξ - ⟪u, WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)⟫ -
        ∑ i : Fin n, (C * e i - α i) * ξ i := by
  have hDT : ⟪w, WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)⟫ = ⟪u, WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)⟫ := by
    have hsub : ⟪w - u, WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)⟫ = 0 := by
      rw [PiLp.inner_apply]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
      change (Dᵀ *ᵥ ρ.ofLp) ⬝ᵥ (w.ofLp - u.ofLp) = 0
      rw [← dotProduct_mulVec_symm, hDwu, dotProduct_zero]
    have hlin : ⟪w - u, WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)⟫ =
        ⟪w, WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)⟫ - ⟪u, WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)⟫ :=
      inner_sub_left _ _ _
    linarith
  have hw_eq : ∑ i : Fin n, α i * (Zᵀ *ᵥ w.ofLp) i = -⟪u, WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)⟫ := by
    have hZ_eq : WithLp.toLp 2 (Z *ᵥ α) = -WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp) :=
      WithLp.ofLp_injective 2 (eq_neg_of_add_eq_zero_left hstat)
    have hinner : ⟪w, WithLp.toLp 2 (Z *ᵥ α)⟫ = ∑ i : Fin n, α i * (Zᵀ *ᵥ w.ofLp) i := by
      rw [PiLp.inner_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RCLike.inner_apply,
        conj_trivial, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hinner, hZ_eq, inner_neg_right, hDT]
  have hident : ∑ i : Fin n, α i * r i =
      -⟪u, WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)⟫ + ∑ i : Fin n, α i * ξ i := by
    have h1 : ∑ i : Fin n, α i * r i = (∑ i : Fin n, α i * (Zᵀ *ᵥ w.ofLp) i) +
        β * (∑ i : Fin n, y i * α i) + ∑ i : Fin n, α i * ξ i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by linear_combination -α i * hfeas i
    rw [hyα, mul_zero, add_zero, hw_eq] at h1; exact h1
  have hce : ∑ i : Fin n, (C * e i - α i) * ξ i =
      C * (∑ i : Fin n, e i * ξ i) - ∑ i : Fin n, α i * ξ i := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) rfl
  rw [Finset.sum_add_distrib, primalObj_def, hident]; linarith

/-- **Reformulated Weak Duality (`\eqref{eq-gen}`)**: for any reformulated primal-feasible
`(r, ξ, w, u, β)` and reformulated dual-feasible `(α, ρ)`,
`reformulatedDualObj q D α ρ ≤ primalObj q C e r ξ`. -/
theorem reformulated_weak_duality {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {D : Matrix (Fin d) (Fin d) ℝ} {y r ξ : Fin n → ℝ}
    {w u : EuclideanSpace ℝ (Fin d)} {β : ℝ} {α : Fin n → ℝ} {ρ : EuclideanSpace ℝ (Fin d)}
    (hf : IsReformulatedFeasible Z D y r ξ w u β)
    (hd : IsReformulatedDualFeasible C e Z D y α ρ) :
    reformulatedDualObj q D α ρ ≤ primalObj q C e r ξ := by
  rcases hf with ⟨hfeas, hDwu, hu, hξ, hr⟩
  rcases hd with ⟨⟨hα_nn, hα_le, hyα⟩, hstat⟩
  have hyoung : dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) ≤
      ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ scalar_barrier_young_le hq (hr i) (hα_nn i)
  have hcomp_nn : 0 ≤ ∑ i : Fin n, (C * e i - α i) * ξ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hα_le i)) (hξ i)
  have hid := reformulated_primal_dual_identity q C e hfeas hDwu hyα hstat
  have hcs : -⟪u, WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)⟫ ≤ ‖WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)‖ :=
    ((inner_neg_left _ _).symm.trans_le (real_inner_le_norm _ _)).trans
      (by rw [norm_neg]; exact mul_le_of_le_one_left (norm_nonneg _) hu)
  rw [reformulatedDualObj_def]; linarith

/-- KKT optimality system for the three-block reformulated problem `\eqref{eq-gen}` with
multipliers `(α, ρ)`. -/
def IsReformulatedKKT {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ)
    (r ξ : Fin n → ℝ) (w u : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (α : Fin n → ℝ) (ρ : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsReformulatedFeasible Z D y r ξ w u β ∧
    (∑ i : Fin n, y i * α i = 0) ∧
    (∀ i : Fin n, 0 < α i) ∧
    (∀ i : Fin n, α i ≤ C * e i) ∧
    (∑ i : Fin n, (C * e i - α i) * ξ i = 0) ∧
    (∀ i : Fin n, α i = q / (r i) ^ (q + 1)) ∧
    Z *ᵥ α + Dᵀ *ᵥ ρ.ofLp = 0 ∧
    (∀ u' ∈ unitBallSet d, 0 ≤ ⟪WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp), u' - u⟫)

theorem isReformulatedKKT_def {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ)
    (r ξ : Fin n → ℝ) (w u : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (α : Fin n → ℝ) (ρ : EuclideanSpace ℝ (Fin d)) :
    IsReformulatedKKT q C e Z D y r ξ w u β α ρ ↔
      IsReformulatedFeasible Z D y r ξ w u β ∧
        (∑ i : Fin n, y i * α i = 0) ∧
        (∀ i : Fin n, 0 < α i) ∧
        (∀ i : Fin n, α i ≤ C * e i) ∧
        (∑ i : Fin n, (C * e i - α i) * ξ i = 0) ∧
        (∀ i : Fin n, α i = q / (r i) ^ (q + 1)) ∧
        Z *ᵥ α + Dᵀ *ᵥ ρ.ofLp = 0 ∧
        (∀ u' ∈ unitBallSet d, 0 ≤ ⟪WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp), u' - u⟫) :=
  Iff.rfl

theorem IsReformulatedKKT.dualFeasible {d n : ℕ} {q C : ℝ} {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {D : Matrix (Fin d) (Fin d) ℝ} {y r ξ : Fin n → ℝ}
    {w u : EuclideanSpace ℝ (Fin d)} {β : ℝ} {α : Fin n → ℝ} {ρ : EuclideanSpace ℝ (Fin d)}
    (hkkt : IsReformulatedKKT q C e Z D y r ξ w u β α ρ) :
    IsReformulatedDualFeasible C e Z D y α ρ :=
  ⟨⟨fun i ↦ (hkkt.2.2.1 i).le, hkkt.2.2.2.1, hkkt.2.1⟩, hkkt.2.2.2.2.2.2.1⟩

/-- **Reformulated Strong Duality from KKT**: any solution of `IsReformulatedKKT` achieves zero
duality gap `primalObj q C e r ξ = reformulatedDualObj q D α ρ`. -/
theorem IsReformulatedKKT.duality_gap_zero {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {D : Matrix (Fin d) (Fin d) ℝ} {y r ξ : Fin n → ℝ}
    {w u : EuclideanSpace ℝ (Fin d)} {β : ℝ} {α : Fin n → ℝ} {ρ : EuclideanSpace ℝ (Fin d)}
    (hkkt : IsReformulatedKKT q C e Z D y r ξ w u β α ρ) :
    primalObj q C e r ξ = reformulatedDualObj q D α ρ := by
  rcases hkkt with ⟨⟨hfeas, hDwu, hu, _, hr⟩, hyα, _, _, hcomp, hgrad, hstat, hnorm_u⟩
  have hyoung_eq : dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) =
      ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hgrad i]; exact scalar_barrier_young_eq hq (hr i)
  set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Dᵀ *ᵥ ρ.ofLp)
  have huv : ⟪u, v⟫ = -‖v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu' : -(‖v‖⁻¹ • v) ∈ unitBallSet d := by
        rw [mem_unitBallSet_iff, norm_neg, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have h1 := hnorm_u (-(‖v‖⁻¹ • v)) hu'
      rw [inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ by field_simp [hv_pos.ne']] at h1
      rw [real_inner_comm] at h1
      have h2 : -⟪u, v⟫ ≤ ‖v‖ :=
        ((inner_neg_left _ _).symm.trans_le (real_inner_le_norm _ _)).trans
          (by rw [norm_neg]; exact mul_le_of_le_one_left (norm_nonneg _) hu)
      linarith
  have hid := reformulated_primal_dual_identity q C e hfeas hDwu hyα hstat
  rw [reformulatedDualObj_def]; linarith

/-- Any reformulated KKT tuple yields a global minimizer of `\eqref{eq-gen}`. -/
theorem IsReformulatedKKT.primal_optimal {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {D : Matrix (Fin d) (Fin d) ℝ} {y r ξ : Fin n → ℝ}
    {w u : EuclideanSpace ℝ (Fin d)} {β : ℝ} {α : Fin n → ℝ} {ρ : EuclideanSpace ℝ (Fin d)}
    (hkkt : IsReformulatedKKT q C e Z D y r ξ w u β α ρ)
    {r' ξ' : Fin n → ℝ} {w' u' : EuclideanSpace ℝ (Fin d)} {β' : ℝ}
    (hf' : IsReformulatedFeasible Z D y r' ξ' w' u' β') :
    primalObj q C e r ξ ≤ primalObj q C e r' ξ' := by
  rw [hkkt.duality_gap_zero hq]
  exact reformulated_weak_duality hq hf' hkkt.dualFeasible

/-- Any reformulated KKT tuple yields a global maximizer of the reformulated dual problem. -/
theorem IsReformulatedKKT.dual_optimal {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {D : Matrix (Fin d) (Fin d) ℝ} {y r ξ : Fin n → ℝ}
    {w u : EuclideanSpace ℝ (Fin d)} {β : ℝ} {α : Fin n → ℝ} {ρ : EuclideanSpace ℝ (Fin d)}
    (hkkt : IsReformulatedKKT q C e Z D y r ξ w u β α ρ)
    {α' : Fin n → ℝ} {ρ' : EuclideanSpace ℝ (Fin d)}
    (hd' : IsReformulatedDualFeasible C e Z D y α' ρ') :
    reformulatedDualObj q D α' ρ' ≤ reformulatedDualObj q D α ρ := by
  rw [← hkkt.duality_gap_zero hq]
  exact reformulated_weak_duality hq hkkt.1 hd'

/-- Every KKT solution `(r, w, β, ξ, α)` of `\eqref{eq-optimality}` lifts via `u = w` and
`ρ = -(μ⁻¹ • Z α)` to a KKT point of the reformulated problem `\eqref{eq-gen}`. -/
theorem isReformulatedKKT_of_isDwdKKT {d n : ℕ} {q C μ : ℝ} (hμ : μ ≠ 0)
    {e : Fin n → ℝ} {Z : Matrix (Fin d) (Fin n) ℝ} {y r : Fin n → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} {β : ℝ} {ξ α : Fin n → ℝ}
    (hkkt : IsDwdKKT q C e Z y r w β ξ α) :
    IsReformulatedKKT q C e Z (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) y r ξ w w β α
      (-(μ⁻¹ • WithLp.toLp 2 (Z *ᵥ α))) := by
  have hfeas := (isReformulatedFeasible_iff_isPrimalFeasible hμ).mpr ⟨rfl, hkkt.primalFeasible⟩
  have hDρ : (μ • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ *ᵥ (-(μ⁻¹ • WithLp.toLp 2 (Z *ᵥ α))).ofLp =
      -(Z *ᵥ α) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_toLp, smul_neg, smul_smul,
      mul_inv_cancel₀ hμ, one_smul]
  refine ⟨hfeas, hkkt.2.1, hkkt.2.2.2.1, hkkt.2.2.2.2.1, hkkt.2.2.2.2.2.2.1,
    hkkt.2.2.2.2.2.2.2.1, by rw [hDρ, add_neg_cancel], fun u' hu' ↦ ?_⟩
  have hvec : WithLp.toLp 2
      ((μ • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ *ᵥ (-(μ⁻¹ • WithLp.toLp 2 (Z *ᵥ α))).ofLp) =
      -WithLp.toLp 2 (Z *ᵥ α) := WithLp.ofLp_injective 2 hDρ
  rw [hvec, inner_neg_left, neg_nonneg]
  rcases hkkt.2.2.2.2.2.2.2.2 with ⟨hZa, rfl⟩ | ⟨hZa, _⟩
  · set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Z *ᵥ α)
    have hv : v ≠ 0 := fun h0 ↦ hZa (congr_arg WithLp.ofLp h0)
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by field_simp [norm_ne_zero_iff.mpr hv]
    have h2 : ⟪v, u'⟫ ≤ ‖v‖ :=
      (real_inner_le_norm v u').trans (mul_le_of_le_one_right (norm_nonneg v) hu')
    linarith
  · rw [show (WithLp.toLp 2 (Z *ᵥ α) : EuclideanSpace ℝ (Fin d)) = 0 from
        WithLp.ofLp_injective 2 hZa, inner_zero_left]

theorem isDwdKKT_of_isReformulatedKKT {d n : ℕ} {q C μ : ℝ} (hμ : μ ≠ 0)
    {e : Fin n → ℝ} {Z : Matrix (Fin d) (Fin n) ℝ} {y r : Fin n → ℝ}
    {w u : EuclideanSpace ℝ (Fin d)} {β : ℝ} {ξ α : Fin n → ℝ}
    {ρ : EuclideanSpace ℝ (Fin d)}
    (hkkt : IsReformulatedKKT q C e Z (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) y r ξ w u β α ρ) :
    u = w ∧ Z *ᵥ α + μ • ρ.ofLp = 0 ∧ IsDwdKKT q C e Z y r w β ξ α := by
  rcases hkkt with ⟨hfeas, hyα, hα_pos, hα_le, hcomp, hgrad_r, hstat_w, hnorm_u⟩
  obtain ⟨hwu, hpf⟩ := (isReformulatedFeasible_iff_isPrimalFeasible hμ).mp hfeas
  have hDρ : (μ • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ *ᵥ ρ.ofLp = μ • ρ.ofLp := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hDρ] at hstat_w
  have hDρ_eq : WithLp.toLp 2 ((μ • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ *ᵥ ρ.ofLp) =
      -WithLp.toLp 2 (Z *ᵥ α) :=
    WithLp.ofLp_injective 2 (by rw [hDρ]; exact eq_neg_of_add_eq_zero_right hstat_w)
  refine ⟨hwu.symm, hstat_w, hpf.1, hyα, hpf.2.2.2, hα_pos, hα_le, hpf.2.2.1, hcomp, hgrad_r, ?_⟩
  by_cases hZa : Z *ᵥ α = 0
  · exact Or.inr ⟨hZa, by nlinarith [norm_nonneg w, hpf.2.1]⟩
  · refine Or.inl ⟨hZa, ?_⟩
    set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Z *ᵥ α)
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ hZa (congr_arg WithLp.ofLp h0)
    have hu' : (‖v‖⁻¹ • v) ∈ unitBallSet d := by
      rw [mem_unitBallSet_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm.le),
        inv_mul_cancel₀ hv_norm.ne']
    have hle := hnorm_u (‖v‖⁻¹ • v) hu'
    rw [hDρ_eq, ← hwu, inner_neg_left, neg_nonneg, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ by field_simp [hv_norm.ne']] at hle
    have hsq : ‖w - ‖v‖⁻¹ • v‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm.le),
        inv_mul_cancel₀ hv_norm.ne', real_inner_smul_right, real_inner_comm v w]
      have hvw : 1 ≤ ‖v‖⁻¹ * ⟪v, w⟫ := by rw [inv_mul_eq_div, one_le_div hv_norm]; linarith
      nlinarith [hpf.2.1, norm_nonneg w]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (w - ‖v‖⁻¹ • v)]) (norm_nonneg _)))


end

end Papers.arxiv_2305_12019
