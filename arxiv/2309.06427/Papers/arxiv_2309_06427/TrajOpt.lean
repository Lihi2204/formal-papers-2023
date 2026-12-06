module

/- Source paper attribution (adapted work):
   Adapted from: Xueyi Bu and Brian Plancher, "Symmetric Stair Preconditioning of Linear Systems
   for Parallel Trajectory Optimization", arXiv:2309.06427 (2023-09-12),
   https://arxiv.org/abs/2309.06427. Copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Papers.arxiv_2309_06427.Defs

import PaperLib.NumericalAnalysis.SaddlePoint.Spectral

/-!
# Direct Trajectory Optimization, Schur Complement Reduction, and Convergent Splittings

Formalization of the trajectory optimization, KKT Schur complement, integrator invertibility,
and parallel splitting background (`tex/3_bgrelated.tex`):

1. **Discrete-time trajectory optimization** (Eqs. (1)–(2)):
   additive cost `Papers.«arxiv-2309.06427».trajCost` and feasibility
   `Papers.«arxiv-2309.06427».IsDynamicsFeasible`.
2. **KKT saddle-point and Schur complement reduction** (Eq. (3), Footnote 1):
   `Papers.«arxiv-2309.06427».schurComplement`, `Papers.«arxiv-2309.06427».schurRHS`,
   `Papers.«arxiv-2309.06427».kkt_iff_schur`,
   `Papers.«arxiv-2309.06427».existsUnique_kkt_of_isUnit_schur`,
   `Papers.«arxiv-2309.06427».posDef_neg_schurComplement_of_posDef`, and
   `Papers.«arxiv-2309.06427».isUnit_schurComplement_of_posDef`.
3. **Block-tridiagonal trajectory optimization Schur complement**:
   cost Hessian `Papers.«arxiv-2309.06427».trajOptCostHessian`, gradient
   `Papers.«arxiv-2309.06427».trajOptCostGrad`,
   linearized dynamics constraint matrix `Papers.«arxiv-2309.06427».trajOptConstraintMatrix`,
   positive definiteness `Papers.«arxiv-2309.06427».posDef_trajOptCostHessian`, unconditional full
   row rank `Papers.«arxiv-2309.06427».hasFullRowRank_trajOptConstraintMatrix`, Schur blocks
   `Papers.«arxiv-2309.06427».trajOptTheta`, `Papers.«arxiv-2309.06427».trajOptPhi`,
   `Papers.«arxiv-2309.06427».trajOptZeta`, `Papers.«arxiv-2309.06427».trajOptSchurMatrix`, exact
   reduction theorems `Papers.«arxiv-2309.06427».schurComplement_trajOpt_eq` and
   `Papers.«arxiv-2309.06427».schurRHS_trajOpt_eq`, and structural properties
   `Papers.«arxiv-2309.06427».posDef_neg_trajOptTheta`,
   `Papers.«arxiv-2309.06427».isUnit_trajOptTheta`,
   `Papers.«arxiv-2309.06427».posDef_neg_trajOptSchurMatrix`,
   `Papers.«arxiv-2309.06427».isSymm_neg_trajOptSchurMatrix`, and
   `Papers.«arxiv-2309.06427».isBlockTridiagonal_neg_trajOptSchurMatrix`.
4. **Integrator small-timestep invertibility**:
   `Papers.«arxiv-2309.06427».isUnit_one_add_smul_of_l2_opNorm_lt_one`,
   `Papers.«arxiv-2309.06427».isUnit_one_add_smul_of_frobenius_lt_one`, and
   `Papers.«arxiv-2309.06427».isUnit_trajOptPhi_of_small_timestep`.
5. **Parallel preconditioners and convergent splittings**:
   block-Jacobi splitting `Papers.«arxiv-2309.06427».blockDiagPart_isMatrixSplitting` and
   Neumann-series convergence
   `Papers.«arxiv-2309.06427».tendsto_neumann_sum_of_spectralRadius_lt_one`.

## Main declarations

- `Papers.«arxiv-2309.06427».trajCost`, `Papers.«arxiv-2309.06427».IsDynamicsFeasible`,
  `Papers.«arxiv-2309.06427».schurComplement`, `Papers.«arxiv-2309.06427».schurRHS`,
  `Papers.«arxiv-2309.06427».kkt_iff_schur`,
  `Papers.«arxiv-2309.06427».existsUnique_kkt_of_isUnit_schur`,
  `Papers.«arxiv-2309.06427».posDef_neg_schurComplement_of_posDef`,
  `Papers.«arxiv-2309.06427».isUnit_schurComplement_of_posDef`,
  `Papers.«arxiv-2309.06427».trajOptCostHessian`,
  `Papers.«arxiv-2309.06427».trajOptCostGrad`,
  `Papers.«arxiv-2309.06427».trajOptConstraintMatrix`,
  `Papers.«arxiv-2309.06427».posDef_trajOptCostHessian`,
  `Papers.«arxiv-2309.06427».hasFullRowRank_trajOptConstraintMatrix`,
  `Papers.«arxiv-2309.06427».trajOptTheta`, `Papers.«arxiv-2309.06427».trajOptPhi`,
  `Papers.«arxiv-2309.06427».trajOptZeta`, `Papers.«arxiv-2309.06427».trajOptSchurMatrix`,
  `Papers.«arxiv-2309.06427».schurComplement_trajOpt_eq`,
  `Papers.«arxiv-2309.06427».schurRHS_trajOpt_eq`,
  `Papers.«arxiv-2309.06427».posDef_neg_trajOptTheta`,
  `Papers.«arxiv-2309.06427».isUnit_trajOptTheta`,
  `Papers.«arxiv-2309.06427».posDef_neg_trajOptSchurMatrix`,
  `Papers.«arxiv-2309.06427».isSymm_neg_trajOptSchurMatrix`,
  `Papers.«arxiv-2309.06427».isBlockTridiagonal_neg_trajOptSchurMatrix`,
  `Papers.«arxiv-2309.06427».isUnit_one_add_smul_of_l2_opNorm_lt_one`,
  `Papers.«arxiv-2309.06427».isUnit_one_add_smul_of_frobenius_lt_one`,
  `Papers.«arxiv-2309.06427».isUnit_trajOptPhi_of_small_timestep`,
  `Papers.«arxiv-2309.06427».blockDiagPart_isMatrixSplitting`,
  `Papers.«arxiv-2309.06427».tendsto_neumann_sum_of_spectralRadius_lt_one`.
-/

public section

namespace Papers.arxiv_2309_06427

open Filter
open scoped Matrix Topology


/-! ### 1. Discrete-time trajectory optimization problem -/

section TrajOptProblem
variable {N nx nu : ℕ}

/-- Additive discrete-time trajectory cost
`J(X, U) = \ell_f(x_N) + \sum_{k=0}^{N-1} \ell(x_k, u_k)`. -/
def trajCost (ℓf : (Fin nx → ℝ) → ℝ) (ℓ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ) : ℝ :=
  ℓf (X (Fin.last N)) + ∑ k : Fin N, ℓ (X k.castSucc) (U k)

/-- Definitional unfolding of `Papers.«arxiv-2309.06427».trajCost`. -/
theorem trajCost_def (ℓf : (Fin nx → ℝ) → ℝ) (ℓ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ) :
    trajCost ℓf ℓ X U = ℓf (X (Fin.last N)) + ∑ k : Fin N, ℓ (X k.castSucc) (U k) := by rfl

@[simp, grind =] theorem trajCost_zero (ℓf : (Fin nx → ℝ) → ℝ)
    (ℓ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ) (X : Fin 1 → Fin nx → ℝ) (U : Fin 0 → Fin nu → ℝ) :
    trajCost ℓf ℓ X U = ℓf (X 0) := by simp [trajCost_def]

/-- Discrete-time dynamics feasibility: `x_0 = x_s` and `x_{k+1} = f(x_k, u_k, h)` for all `k`. -/
def IsDynamicsFeasible (f : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → Fin nx → ℝ)
    (h : ℝ) (xs : Fin nx → ℝ) (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ) : Prop :=
  X 0 = xs ∧ ∀ k : Fin N, X k.succ = f (X k.castSucc) (U k) h

/-- Definitional unfolding of `Papers.«arxiv-2309.06427».IsDynamicsFeasible`. -/
theorem isDynamicsFeasible_def (f : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → Fin nx → ℝ)
    (h : ℝ) (xs : Fin nx → ℝ) (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ) :
    IsDynamicsFeasible f h xs X U ↔
      X 0 = xs ∧ ∀ k : Fin N, X k.succ = f (X k.castSucc) (U k) h := by exact Iff.rfl

@[simp, grind =] theorem isDynamicsFeasible_iff
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → Fin nx → ℝ} {h : ℝ} {xs : Fin nx → ℝ}
    {X : Fin (N + 1) → Fin nx → ℝ} {U : Fin N → Fin nu → ℝ} :
    IsDynamicsFeasible f h xs X U ↔
      X 0 = xs ∧ ∀ k : Fin N, X k.succ = f (X k.castSucc) (U k) h := by exact Iff.rfl

/-- Initial state condition `x_0 = x_s` extracted from `IsDynamicsFeasible`. -/
theorem IsDynamicsFeasible.init {f : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → Fin nx → ℝ}
    {h : ℝ} {xs : Fin nx → ℝ} {X : Fin (N + 1) → Fin nx → ℝ} {U : Fin N → Fin nu → ℝ}
    (hf : IsDynamicsFeasible f h xs X U) : X 0 = xs := hf.1

/-- Dynamics step `x_{k+1} = f(x_k, u_k, h)` extracted from `IsDynamicsFeasible`. -/
theorem IsDynamicsFeasible.step {f : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → Fin nx → ℝ}
    {h : ℝ} {xs : Fin nx → ℝ} {X : Fin (N + 1) → Fin nx → ℝ} {U : Fin N → Fin nu → ℝ}
    (hf : IsDynamicsFeasible f h xs X U) (k : Fin N) :
    X k.succ = f (X k.castSucc) (U k) h := hf.2 k

end TrajOptProblem

/-! ### 2. General KKT saddle-point and Schur complement reduction -/

section GeneralKKTSchur
variable {m p : Type*} [Fintype p] [DecidableEq p]

/-- Schur complement `S = -C G^{-1} C^T` of a KKT saddle-point block pair `(G, C)`. -/
noncomputable def schurComplement (G : Matrix p p ℝ) (C : Matrix m p ℝ) : Matrix m m ℝ :=
  -(C * G⁻¹ * Cᵀ)

/-- Definitional formula for `Papers.«arxiv-2309.06427».schurComplement`. -/
theorem schurComplement_def (G : Matrix p p ℝ) (C : Matrix m p ℝ) :
    schurComplement G C = -(C * G⁻¹ * Cᵀ) := by rfl

@[simp, grind =] theorem neg_schurComplement (G : Matrix p p ℝ) (C : Matrix m p ℝ) :
    -schurComplement G C = C * G⁻¹ * Cᵀ := by rw [schurComplement_def, neg_neg]

/-- Symmetry of `G` implies symmetry of `schurComplement G C`. -/
theorem isSymm_schurComplement {G : Matrix p p ℝ} (hG : G.IsSymm) (C : Matrix m p ℝ) :
    (schurComplement G C).IsSymm := by
  rw [Matrix.IsSymm, schurComplement_def, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hG.eq,
    Matrix.mul_assoc]

/-- Schur-complement right-hand side `\gamma = c - C G^{-1} g`. -/
noncomputable def schurRHS (G : Matrix p p ℝ) (C : Matrix m p ℝ) (g : p → ℝ) (c : m → ℝ) :
    m → ℝ :=
  c - C *ᵥ (G⁻¹ *ᵥ g)

/-- Definitional formula for `Papers.«arxiv-2309.06427».schurRHS`. -/
theorem schurRHS_def (G : Matrix p p ℝ) (C : Matrix m p ℝ) (g : p → ℝ) (c : m → ℝ) :
    schurRHS G C g c = c - C *ᵥ (G⁻¹ *ᵥ g) := by rfl

/-- **KKT saddle-point Schur reduction**: when `G` is a unit, solving the KKT system
`G \delta z + C^T \lambda = g`, `C \delta z = c` is equivalent to solving
`schurComplement G C *ᵥ \lambda = schurRHS G C g c` and recovering
`\delta z = G⁻¹ *ᵥ (g - Cᵀ *ᵥ \lambda)`. -/
theorem kkt_iff_schur [Fintype m] {G : Matrix p p ℝ} {C : Matrix m p ℝ}
    (hG : IsUnit G) (g : p → ℝ) (c : m → ℝ) (δz : p → ℝ) (lam : m → ℝ) :
    (G *ᵥ δz + Cᵀ *ᵥ lam = g ∧ C *ᵥ δz = c) ↔
      (schurComplement G C *ᵥ lam = schurRHS G C g c ∧ δz = G⁻¹ *ᵥ (g - Cᵀ *ᵥ lam)) := by
  have hdetG : IsUnit G.det := G.isUnit_iff_isUnit_det.mp hG
  constructor
  · rintro ⟨h1, h2⟩
    have hz : δz = G⁻¹ *ᵥ (g - Cᵀ *ᵥ lam) := by
      have hGz : G *ᵥ δz = g - Cᵀ *ᵥ lam := eq_sub_of_add_eq h1
      calc δz = G⁻¹ *ᵥ (G *ᵥ δz) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdetG, Matrix.one_mulVec]
        _ = G⁻¹ *ᵥ (g - Cᵀ *ᵥ lam) := by rw [hGz]
    refine ⟨?_, hz⟩
    rw [schurComplement_def, schurRHS_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have hC : C *ᵥ (G⁻¹ *ᵥ g) - C *ᵥ (G⁻¹ *ᵥ (Cᵀ *ᵥ lam)) = c := by
      rw [← Matrix.mulVec_sub C (G⁻¹ *ᵥ g) (G⁻¹ *ᵥ (Cᵀ *ᵥ lam)),
        ← Matrix.mulVec_sub G⁻¹ g (Cᵀ *ᵥ lam), ← hz, h2]
    have hi := congr_fun hC
    ext i; have hii := hi i; simp only [Pi.sub_apply] at hii
    simp only [Pi.neg_apply, Pi.sub_apply]; linarith
  · rintro ⟨hS_eq, hz⟩
    refine ⟨?_, ?_⟩
    · rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdetG, Matrix.one_mulVec,
        sub_add_cancel]
    · rw [hz, Matrix.mulVec_sub G⁻¹ g (Cᵀ *ᵥ lam),
        Matrix.mulVec_sub C (G⁻¹ *ᵥ g) (G⁻¹ *ᵥ (Cᵀ *ᵥ lam))]
      rw [schurComplement_def, schurRHS_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec] at hS_eq
      have hi := congr_fun hS_eq
      ext i; have hii := hi i; simp only [Pi.neg_apply, Pi.sub_apply] at hii
      simp only [Pi.sub_apply]; linarith

/-- **Unique solvability of the KKT system via the Schur complement**: when both `G` and
`schurComplement G C` are units, there exists a unique `(δz, lam)` solving the KKT system, given
by `lam = (schurComplement G C)⁻¹ *ᵥ schurRHS G C g c` and `δz = G⁻¹ *ᵥ (g - Cᵀ *ᵥ lam)`. -/
theorem existsUnique_kkt_of_isUnit_schur [Fintype m] [DecidableEq m] {G : Matrix p p ℝ}
    {C : Matrix m p ℝ} (hG : IsUnit G) (hS : IsUnit (schurComplement G C)) (g : p → ℝ)
    (c : m → ℝ) :
    ∃! sol : (p → ℝ) × (m → ℝ), G *ᵥ sol.1 + Cᵀ *ᵥ sol.2 = g ∧ C *ᵥ sol.1 = c := by
  have hdetS : IsUnit (schurComplement G C).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  let lamStar : m → ℝ := (schurComplement G C)⁻¹ *ᵥ schurRHS G C g c
  let dzStar : p → ℝ := G⁻¹ *ᵥ (g - Cᵀ *ᵥ lamStar)
  refine ⟨(dzStar, lamStar), (kkt_iff_schur hG g c dzStar lamStar).mpr ⟨?_, rfl⟩, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetS, Matrix.one_mulVec]
  · rintro ⟨dz, lam⟩ hsol
    have ⟨hS_eq, hdz⟩ := (kkt_iff_schur hG g c dz lam).mp hsol
    have hlam : lam = lamStar := by
      have hmul := congrArg ((schurComplement G C)⁻¹ *ᵥ ·) hS_eq
      simpa [lamStar, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetS, Matrix.one_mulVec]
        using hmul
    subst hlam; exact Prod.ext hdz rfl

/-- If `G` is positive definite and `C` has full row rank, then `-schurComplement G C` is
positive definite. -/
theorem posDef_neg_schurComplement_of_posDef [Finite m] {G : Matrix p p ℝ} {C : Matrix m p ℝ}
    (hG : G.PosDef) (hC : C.HasFullRowRank) : (-schurComplement G C).PosDef := by
  rw [neg_schurComplement]; exact hC.posDef_mul_inv_mul_transpose hG

/-- If `G` is positive definite and `C` has full row rank, then `schurComplement G C` is a unit.
-/
theorem isUnit_schurComplement_of_posDef [Fintype m] [DecidableEq m] {G : Matrix p p ℝ}
    {C : Matrix m p ℝ} (hG : G.PosDef) (hC : C.HasFullRowRank) : IsUnit (schurComplement G C) :=
  neg_neg (schurComplement G C) ▸ (posDef_neg_schurComplement_of_posDef hG hC).isUnit.neg

end GeneralKKTSchur

/-! ### 3. Block-tridiagonal trajectory optimization Schur complement -/

section TrajOptSchur
variable {N nx nu : ℕ}

/-- Block-diagonal trajectory optimization cost Hessian `G = \mathrm{block\text{-}diag}(Q, R)`. -/
def trajOptCostHessian (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ) :
    Matrix ((Fin (N + 1) × Fin nx) ⊕ (Fin N × Fin nu))
      ((Fin (N + 1) × Fin nx) ⊕ (Fin N × Fin nu)) ℝ :=
  Matrix.fromBlocks (blockMatrix fun i j ↦ if i = j then Q i else 0) 0 0
    (blockMatrix fun i j ↦ if i = j then R i else 0)

/-- Definitional formula for `Papers.«arxiv-2309.06427».trajOptCostHessian`. -/
theorem trajOptCostHessian_def (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ) :
    trajOptCostHessian Q R =
      Matrix.fromBlocks (blockMatrix fun i j ↦ if i = j then Q i else 0) 0 0
        (blockMatrix fun i j ↦ if i = j then R i else 0) := by rfl

@[simp, grind =] theorem trajOptCostHessian_apply_inl_inl
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ) (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ)
    (p q : Fin (N + 1) × Fin nx) :
    trajOptCostHessian Q R (Sum.inl p) (Sum.inl q) = if p.1 = q.1 then Q p.1 p.2 q.2 else 0 := by
  rw [trajOptCostHessian_def, Matrix.fromBlocks_apply₁₁, blockMatrix_apply]; split_ifs <;> simp

@[simp, grind =] theorem trajOptCostHessian_apply_inl_inr
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ) (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ)
    (p : Fin (N + 1) × Fin nx) (q : Fin N × Fin nu) :
    trajOptCostHessian Q R (Sum.inl p) (Sum.inr q) = 0 := by rfl

@[simp, grind =] theorem trajOptCostHessian_apply_inr_inl
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ) (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ)
    (p : Fin N × Fin nu) (q : Fin (N + 1) × Fin nx) :
    trajOptCostHessian Q R (Sum.inr p) (Sum.inl q) = 0 := by rfl

@[simp, grind =] theorem trajOptCostHessian_apply_inr_inr
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ) (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ)
    (p q : Fin N × Fin nu) :
    trajOptCostHessian Q R (Sum.inr p) (Sum.inr q) = if p.1 = q.1 then R p.1 p.2 q.2 else 0 := by
  rw [trajOptCostHessian_def, Matrix.fromBlocks_apply₂₂, blockMatrix_apply]; split_ifs <;> simp

/-- Concatenated trajectory optimization cost gradient `g = [q, r]`. -/
def trajOptCostGrad (q : Fin (N + 1) → Fin nx → ℝ) (r : Fin N → Fin nu → ℝ) :
    ((Fin (N + 1) × Fin nx) ⊕ (Fin N × Fin nu)) → ℝ :=
  Sum.elim (fromBlockVec q) (fromBlockVec r)

/-- Definitional formula for `Papers.«arxiv-2309.06427».trajOptCostGrad`. -/
theorem trajOptCostGrad_def (q : Fin (N + 1) → Fin nx → ℝ) (r : Fin N → Fin nu → ℝ) :
    trajOptCostGrad q r = Sum.elim (fromBlockVec q) (fromBlockVec r) := by rfl

@[simp, grind =] theorem trajOptCostGrad_inl (q : Fin (N + 1) → Fin nx → ℝ)
    (r : Fin N → Fin nu → ℝ) (p : Fin (N + 1) × Fin nx) :
    trajOptCostGrad q r (Sum.inl p) = q p.1 p.2 := by rfl

@[simp, grind =] theorem trajOptCostGrad_inr (q : Fin (N + 1) → Fin nx → ℝ)
    (r : Fin N → Fin nu → ℝ) (p : Fin N × Fin nu) :
    trajOptCostGrad q r (Sum.inr p) = r p.1 p.2 := by rfl

/-- Linearized dynamics constraint Jacobian `C` encoding `\delta x_0 = c_0` and
`\delta x_{k+1} - A_k \delta x_k - B_k \delta u_k = c_{k+1}`. -/
def trajOptConstraintMatrix (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (Fin (N + 1) × Fin nx) ((Fin (N + 1) × Fin nx) ⊕ (Fin N × Fin nu)) ℝ :=
  Matrix.of fun row col ↦ match col with
    | Sum.inl colx =>
        if row.1 = colx.1 then if row.2 = colx.2 then 1 else 0
        else if hj : colx.1.1 + 1 = row.1.1 then
          -A ⟨colx.1.1, by have := row.1.isLt; omega⟩ row.2 colx.2
        else 0
    | Sum.inr colu => if colu.1.1 + 1 = row.1.1 then -B colu.1 row.2 colu.2 else 0

/-- Definitional formula for `Papers.«arxiv-2309.06427».trajOptConstraintMatrix`. -/
theorem trajOptConstraintMatrix_def (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) :
    trajOptConstraintMatrix A B = Matrix.of fun row col ↦ match col with
      | Sum.inl colx =>
          if row.1 = colx.1 then if row.2 = colx.2 then 1 else 0
          else if hj : colx.1.1 + 1 = row.1.1 then
            -A ⟨colx.1.1, by have := row.1.isLt; omega⟩ row.2 colx.2
          else 0
      | Sum.inr colu => if colu.1.1 + 1 = row.1.1 then -B colu.1 row.2 colu.2 else 0 := by rfl

@[simp, grind =] theorem trajOptConstraintMatrix_apply_inl
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (row colx : Fin (N + 1) × Fin nx) :
    trajOptConstraintMatrix A B row (Sum.inl colx) =
      if row.1 = colx.1 then if row.2 = colx.2 then 1 else 0
      else if hj : colx.1.1 + 1 = row.1.1 then
        -A ⟨colx.1.1, by have := row.1.isLt; omega⟩ row.2 colx.2
      else 0 := by rfl

@[simp, grind =] theorem trajOptConstraintMatrix_apply_inr
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (row : Fin (N + 1) × Fin nx) (colu : Fin N × Fin nu) :
    trajOptConstraintMatrix A B row (Sum.inr colu) =
      if colu.1.1 + 1 = row.1.1 then -B colu.1 row.2 colu.2 else 0 := by rfl

private lemma posDef_blockDiag {n m : ℕ} {M : Fin n → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i, (M i).PosDef) : (blockMatrix fun i j ↦ if i = j then M i else 0).PosDef := by
  have hsymm : (blockMatrix fun i j : Fin n ↦ if i = j then M i else 0).IsSymm := by
    rw [isSymm_iff_block]; intro i j; rw [block_blockMatrix, block_blockMatrix]
    by_cases hij : i = j
    · subst hij; simpa using (hM i).isHermitian.isSymm.eq
    · simp [hij, Ne.symm hij]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ ((blockMatrix fun i j ↦ if i = j then M i else 0) *ᵥ x) =
      ∑ i : Fin n, blockVec x i ⬝ᵥ (M i *ᵥ blockVec x i) := by
    rw [star_trivial, dotProduct_eq_sum_blockVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [blockVec_mulVec, Finset.sum_eq_single i _ (by simp)]
    · simp
    · intro j _ hji; simp [hji.symm]
  rw [hquad]
  have hne : ∃ i : Fin n, blockVec x i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx (blockVec_ext_iff.mpr fun i ↦ by simpa using hall i)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ by simpa [star_trivial] using
      (hM i).posSemidef.dotProduct_mulVec_nonneg (blockVec x i))
    ⟨i₀, Finset.mem_univ i₀, by simpa [star_trivial] using (hM i₀).dotProduct_mulVec_pos hi₀⟩

private lemma fromBlocks_zero_mulVec_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α α ℝ) (S : Matrix β β ℝ) (v₁ : α → ℝ) (v₂ : β → ℝ) :
    Matrix.fromBlocks P 0 0 S *ᵥ Sum.elim v₁ v₂ = Sum.elim (P *ᵥ v₁) (S *ᵥ v₂) := by
  ext (i | j) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma posDef_fromBlocks_zero {α β : Type*} [Finite α] [Finite β]
    {P : Matrix α α ℝ} {S : Matrix β β ℝ} (hP : P.PosDef) (hS : S.PosDef) :
    (Matrix.fromBlocks P 0 0 S).PosDef := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hsymm : (Matrix.fromBlocks P 0 0 S).IsSymm := by
    simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, hP.isHermitian.isSymm.eq,
      hS.isHermitian.isSymm.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun z hz ↦ ?_
  let x : α → ℝ := z ∘ Sum.inl
  let y : β → ℝ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim x y := by ext (i | j) <;> rfl
  have hdot : star z ⬝ᵥ (Matrix.fromBlocks P 0 0 S *ᵥ z) =
      x ⬝ᵥ (P *ᵥ x) + y ⬝ᵥ (S *ᵥ y) := by
    rw [star_trivial, hz_eq, fromBlocks_zero_mulVec_sumElim, dotProduct, Fintype.sum_sum_type]; rfl
  rw [hdot]
  have hx_nn : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
    simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg x
  have hy_nn : 0 ≤ y ⬝ᵥ (S *ᵥ y) := by
    simpa [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg y
  by_cases hx0 : x = 0
  · have hy0 : y ≠ 0 := fun hy ↦ hz (by rw [hz_eq, hx0, hy]; ext (i | j) <;> rfl)
    exact add_pos_of_nonneg_of_pos hx_nn
      (by simpa [star_trivial] using hS.dotProduct_mulVec_pos hy0)
  · exact add_pos_of_pos_of_nonneg
      (by simpa [star_trivial] using hP.dotProduct_mulVec_pos hx0) hy_nn

/-- If every `Q k` and `R k` is positive definite, then `trajOptCostHessian Q R` is positive
definite. -/
theorem posDef_trajOptCostHessian {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {R : Fin N → Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef) : (trajOptCostHessian Q R).PosDef :=
  posDef_fromBlocks_zero (posDef_blockDiag hQ) (posDef_blockDiag hR)

private lemma trajOptCostHessian_isUnit_and_inv {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {R : Fin N → Matrix (Fin nu) (Fin nu) ℝ} (hQ : ∀ k, IsUnit (Q k)) (hR : ∀ k, IsUnit (R k)) :
    IsUnit (trajOptCostHessian Q R) ∧ (trajOptCostHessian Q R)⁻¹ =
      Matrix.fromBlocks (blockMatrix fun i j ↦ if i = j then (Q i)⁻¹ else 0) 0 0
        (blockMatrix fun i j ↦ if i = j then (R i)⁻¹ else 0) := by
  let GQinv : Matrix (Fin (N + 1) × Fin nx) (Fin (N + 1) × Fin nx) ℝ :=
    blockMatrix fun i j ↦ if i = j then (Q i)⁻¹ else 0
  let GRinv : Matrix (Fin N × Fin nu) (Fin N × Fin nu) ℝ :=
    blockMatrix fun i j ↦ if i = j then (R i)⁻¹ else 0
  have hdiag_mul : ∀ {n m : ℕ} {M : Fin n → Matrix (Fin m) (Fin m) ℝ}, (∀ i, IsUnit (M i)) →
      (blockMatrix fun i j ↦ if i = j then M i else 0) *
        (blockMatrix fun i j ↦ if i = j then (M i)⁻¹ else 0) = 1 := fun {n m M} hM ↦ by
    refine block_ext fun i j ↦ ?_
    rw [block_mul, Finset.sum_eq_single i _ (by simp), block_blockMatrix, block_blockMatrix,
      block_one]
    · by_cases hij : i = j
      · subst hij; simp [Matrix.mul_nonsing_inv _ ((M i).isUnit_iff_isUnit_det.mp (hM i))]
      · simp [hij]
    · intro k _ hki; simp [hki.symm]
  have hmul : trajOptCostHessian Q R * Matrix.fromBlocks GQinv 0 0 GRinv = 1 := by
    rw [trajOptCostHessian_def, Matrix.fromBlocks_multiply]
    simp [GQinv, GRinv, hdiag_mul hQ, hdiag_mul hR, Matrix.fromBlocks_one]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hmul),
    Matrix.inv_eq_right_inv hmul⟩

private lemma blockVec_trajOptConstraintMatrix_mulVec_zero
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (x : Fin (N + 1) → Fin nx → ℝ) (u : Fin N → Fin nu → ℝ) :
    blockVec (trajOptConstraintMatrix A B *ᵥ Sum.elim (fromBlockVec x) (fromBlockVec u)) 0 =
      x 0 := by
  ext a; rw [blockVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hu : (∑ k : Fin N, ∑ c : Fin nu, trajOptConstraintMatrix A B (0, a) (Sum.inr (k, c)) *
      Sum.elim (fromBlockVec x) (fromBlockVec u) (Sum.inr (k, c))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ by
      simp [trajOptConstraintMatrix_apply_inr]
  have hx : (∑ j : Fin (N + 1), ∑ b : Fin nx,
      trajOptConstraintMatrix A B (0, a) (Sum.inl (j, b)) *
        Sum.elim (fromBlockVec x) (fromBlockVec u) (Sum.inl (j, b))) = x 0 a := by
    rw [Finset.sum_eq_single (0 : Fin (N + 1)) _ (by simp)]
    · rw [Finset.sum_eq_single a _ (by simp)]
      · simp [trajOptConstraintMatrix_apply_inl]
      · intro b _ hba; simp [trajOptConstraintMatrix_apply_inl, hba.symm]
    · intro j _ hj0; exact Finset.sum_eq_zero fun b _ ↦ by
        simp [trajOptConstraintMatrix_apply_inl, hj0.symm]
  rw [hx, hu, add_zero]

private lemma blockVec_trajOptConstraintMatrix_mulVec_succ
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (x : Fin (N + 1) → Fin nx → ℝ) (u : Fin N → Fin nu → ℝ) (k : Fin N) :
    blockVec (trajOptConstraintMatrix A B *ᵥ Sum.elim (fromBlockVec x) (fromBlockVec u)) k.succ =
      x k.succ - A k *ᵥ x k.castSucc - B k *ᵥ u k := by
  ext a; rw [blockVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hu : (∑ k' : Fin N, ∑ c : Fin nu,
      trajOptConstraintMatrix A B (k.succ, a) (Sum.inr (k', c)) *
        Sum.elim (fromBlockVec x) (fromBlockVec u) (Sum.inr (k', c))) = -(B k *ᵥ u k) a := by
    rw [Finset.sum_eq_single k _ (by simp)]
    · simp only [trajOptConstraintMatrix_apply_inr, Fin.val_succ, ↓reduceIte, Sum.elim_inr,
        fromBlockVec_apply, neg_mul, Finset.sum_neg_distrib]; rfl
    · intro k' _ hk'k; exact Finset.sum_eq_zero fun c _ ↦ by
        have hne : k'.1 + 1 ≠ (k.succ : ℕ) := by
          simp only [Fin.val_succ]; intro h; exact hk'k (Fin.ext (by omega))
        simp only [trajOptConstraintMatrix_apply_inr, hne, ↓reduceIte, zero_mul]
  have hx : (∑ j : Fin (N + 1), ∑ b : Fin nx,
      trajOptConstraintMatrix A B (k.succ, a) (Sum.inl (j, b)) *
        Sum.elim (fromBlockVec x) (fromBlockVec u) (Sum.inl (j, b))) =
      x k.succ a - (A k *ᵥ x k.castSucc) a := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k.succ)]
    have h1 : (∑ b : Fin nx, trajOptConstraintMatrix A B (k.succ, a) (Sum.inl (k.succ, b)) *
        Sum.elim (fromBlockVec x) (fromBlockVec u) (Sum.inl (k.succ, b))) = x k.succ a := by
      rw [Finset.sum_eq_single a _ (by simp)]
      · simp [trajOptConstraintMatrix_apply_inl]
      · intro b _ hba; simp [trajOptConstraintMatrix_apply_inl, hba.symm]
    have hkcast_mem : k.castSucc ∈ Finset.univ.erase k.succ :=
      Finset.mem_erase.mpr ⟨Fin.ne_of_lt Fin.castSucc_lt_succ, Finset.mem_univ _⟩
    have h2 : (∑ j ∈ Finset.univ.erase k.succ, ∑ b : Fin nx,
        trajOptConstraintMatrix A B (k.succ, a) (Sum.inl (j, b)) *
          Sum.elim (fromBlockVec x) (fromBlockVec u) (Sum.inl (j, b))) =
        -(A k *ᵥ x k.castSucc) a := by
      rw [Finset.sum_eq_single k.castSucc _ (fun h ↦ False.elim (h hkcast_mem))]
      · have hne : k.succ ≠ k.castSucc := (Fin.ne_of_lt Fin.castSucc_lt_succ).symm
        have heq1 : (k.castSucc : ℕ) + 1 = (k.succ : ℕ) := by simp
        simp only [trajOptConstraintMatrix_apply_inl, hne, ↓reduceIte, heq1, ↓reduceDIte,
          Sum.elim_inl, fromBlockVec_apply, neg_mul, Finset.sum_neg_distrib]; congr 1
      · intro j hj hjk; exact Finset.sum_eq_zero fun b _ ↦ by
          have hne1 : k.succ ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hne2 : j.1 + 1 ≠ (k.succ : ℕ) := by
            intro h; exact hjk (Fin.ext (by simp only [Fin.val_succ] at h; simp [Nat.succ.inj h]))
          simp only [trajOptConstraintMatrix_apply_inl, hne1, ↓reduceIte, hne2, ↓reduceDIte,
            zero_mul]
    rw [h1, h2, sub_eq_add_neg]
  rw [hx, hu]; simp only [Pi.sub_apply]; ring

private def trajOptFwdState (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (c : Fin (N + 1) → Fin nx → ℝ) : ℕ → Fin nx → ℝ
  | 0 => c 0
  | k + 1 =>
      if hk : k < N then A ⟨k, hk⟩ *ᵥ trajOptFwdState A c k + c ⟨k + 1, Nat.succ_lt_succ hk⟩
      else 0

/-- `trajOptConstraintMatrix A B` unconditionally has full row rank for all `A, B`. -/
theorem hasFullRowRank_trajOptConstraintMatrix (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) : (trajOptConstraintMatrix A B).HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec]; intro y
  let x : Fin (N + 1) → Fin nx → ℝ := fun i ↦ trajOptFwdState A (blockVec y) i.1
  refine ⟨Sum.elim (fromBlockVec x) 0, blockVec_ext_iff.mpr fun i ↦ ?_⟩
  have h0 : (0 : Fin N × Fin nu → ℝ) = fromBlockVec (0 : Fin N → Fin nu → ℝ) := by ext p; rfl
  rw [h0]; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · rw [blockVec_trajOptConstraintMatrix_mulVec_zero]; rfl
  · rw [blockVec_trajOptConstraintMatrix_mulVec_succ]
    have hxsucc : x k.succ = A k *ᵥ x k.castSucc + blockVec y k.succ := by
      change trajOptFwdState A (blockVec y) (k.1 + 1) = _
      simp only [trajOptFwdState, k.isLt, ↓reduceDIte]
      have hcast : (⟨k.1, k.isLt⟩ : Fin N) = k := Fin.eta k k.isLt
      have hsucc : (⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (N + 1)) = k.succ :=
        Fin.ext (by simp)
      rw [hcast, hsucc]; rfl
    rw [hxsucc, Pi.zero_apply, Matrix.mulVec_zero, sub_zero, add_sub_cancel_left]

/-- Schur-complement off-diagonal block `\phi_k = A_k Q_k^{-1}`. -/
noncomputable def trajOptPhi (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ) (k : Fin N) : Matrix (Fin nx) (Fin nx) ℝ :=
  A k * (Q k.castSucc)⁻¹

/-- Definitional formula for `Papers.«arxiv-2309.06427».trajOptPhi`. -/
theorem trajOptPhi_def (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ) (k : Fin N) :
    trajOptPhi A Q k = A k * (Q k.castSucc)⁻¹ := by rfl

end TrajOptSchur

section TrajOptSchurNnu
variable {N nx nu : ℕ}

/-- Schur-complement diagonal block `\theta_k = -A_k Q_k^{-1} A_k^T - B_k R_k^{-1} B_k^T -
Q_{k+1}^{-1}`. -/
noncomputable def trajOptTheta (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ) (k : Fin N) : Matrix (Fin nx) (Fin nx) ℝ :=
  -(A k * (Q k.castSucc)⁻¹ * (A k)ᵀ) - B k * (R k)⁻¹ * (B k)ᵀ - (Q k.succ)⁻¹

/-- Definitional formula for `Papers.«arxiv-2309.06427».trajOptTheta`. -/
theorem trajOptTheta_def (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ) (k : Fin N) :
    trajOptTheta A B Q R k =
      -(A k * (Q k.castSucc)⁻¹ * (A k)ᵀ) - B k * (R k)⁻¹ * (B k)ᵀ - (Q k.succ)⁻¹ := by rfl

/-- Schur-complement right-hand-side block `\zeta_k = A_k Q_k^{-1} q_k + B_k R_k^{-1} r_k -
Q_{k+1}^{-1} q_{k+1}`. -/
noncomputable def trajOptZeta (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ) (q : Fin (N + 1) → Fin nx → ℝ)
    (r : Fin N → Fin nu → ℝ) (k : Fin N) : Fin nx → ℝ :=
  A k *ᵥ ((Q k.castSucc)⁻¹ *ᵥ q k.castSucc) + B k *ᵥ ((R k)⁻¹ *ᵥ r k) -
    (Q k.succ)⁻¹ *ᵥ q k.succ

/-- Definitional formula for `Papers.«arxiv-2309.06427».trajOptZeta`. -/
theorem trajOptZeta_def (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ) (q : Fin (N + 1) → Fin nx → ℝ)
    (r : Fin N → Fin nu → ℝ) (k : Fin N) :
    trajOptZeta A B Q R q r k =
      A k *ᵥ ((Q k.castSucc)⁻¹ *ᵥ q k.castSucc) + B k *ᵥ ((R k)⁻¹ *ᵥ r k) -
        (Q k.succ)⁻¹ *ᵥ q k.succ := by rfl

/-- Block-tridiagonal trajectory optimization Schur complement matrix `S`, constructed directly
as `-(symBlockTridiag D_neg O_neg)` so `-S` is explicitly symmetric block-tridiagonal. -/
noncomputable def trajOptSchurMatrix (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ) :
    Matrix (Fin (N + 1) × Fin nx) (Fin (N + 1) × Fin nx) ℝ :=
  -(symBlockTridiag (Fin.cases (Q 0)⁻¹ (fun k ↦ -trajOptTheta A B Q R k))
      (fun k ↦ -(trajOptPhi A Q k)ᵀ))

/-- Definitional formula for `Papers.«arxiv-2309.06427».trajOptSchurMatrix`. -/
theorem trajOptSchurMatrix_def (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ) :
    trajOptSchurMatrix A B Q R =
      -(symBlockTridiag (Fin.cases (Q 0)⁻¹ (fun k ↦ -trajOptTheta A B Q R k))
          (fun k ↦ -(trajOptPhi A Q k)ᵀ)) := by rfl

@[simp, grind =] theorem neg_trajOptSchurMatrix (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ) :
    -trajOptSchurMatrix A B Q R =
      symBlockTridiag (Fin.cases (Q 0)⁻¹ (fun k ↦ -trajOptTheta A B Q R k))
        (fun k ↦ -(trajOptPhi A Q k)ᵀ) := by rw [trajOptSchurMatrix_def, neg_neg]

private lemma trajOptConstraintMatrix_eq_fromCols
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) :
    trajOptConstraintMatrix A B =
      Matrix.fromCols
        (blockMatrix fun i j : Fin (N + 1) ↦
          if i = j then 1
          else if hj : j.1 + 1 = i.1 then -A ⟨j.1, by have := i.isLt; omega⟩ else 0)
        (Matrix.of fun (i, a) (k, c) ↦ if k.1 + 1 = i.1 then -B k a c else 0) := by
  ext ⟨i, a⟩ (⟨j, b⟩ | ⟨k, c⟩)
  · simp only [trajOptConstraintMatrix_apply_inl, Matrix.fromCols_apply_inl, blockMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply]
    · simp only [hij, ↓reduceIte]; split_ifs <;> rfl
  · simp [trajOptConstraintMatrix_apply_inr]

private lemma block_trajOptCx_mul_inv_mul_transpose
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    (hQsymm : ∀ k, (Q k).IsSymm) (i l : Fin (N + 1)) :
    let Cx : Matrix (Fin (N + 1) × Fin nx) (Fin (N + 1) × Fin nx) ℝ :=
      blockMatrix fun p q : Fin (N + 1) ↦
        if p = q then 1
        else if hpq : q.1 + 1 = p.1 then -A ⟨q.1, by have := p.isLt; omega⟩ else 0
    let GQinv : Matrix (Fin (N + 1) × Fin nx) (Fin (N + 1) × Fin nx) ℝ :=
      blockMatrix fun p q ↦ if p = q then (Q p)⁻¹ else 0
    block (Cx * GQinv * Cxᵀ) i l =
      if i = l then
        Fin.cases (Q 0)⁻¹ (fun k ↦ A k * (Q k.castSucc)⁻¹ * (A k)ᵀ + (Q k.succ)⁻¹) i
      else if hil : i.1 + 1 = l.1 then -(trajOptPhi A Q ⟨i.1, by have := l.isLt; omega⟩)ᵀ
      else if hli : l.1 + 1 = i.1 then -(trajOptPhi A Q ⟨l.1, by have := i.isLt; omega⟩)
      else 0 := by
  intro Cx GQinv
  have hmul : ∀ p q : Fin (N + 1), block (Cx * GQinv) p q = block Cx p q * (Q q)⁻¹ := fun p q ↦ by
    rw [block_mul, Finset.sum_eq_single q _ (by simp)]
    · simp [GQinv]
    · intro m _ hmq; simp [GQinv, hmq]
  have hCx0 : ∀ p q : Fin (N + 1), p ≠ q → q.1 + 1 ≠ p.1 → block Cx p q = 0 := fun p q h1 h2 ↦
    by simp [Cx, h1, h2]
  have hCxd : ∀ p : Fin (N + 1), block Cx p p = 1 := fun p ↦ by simp [Cx]
  have hCxs : ∀ k : Fin N, block Cx k.succ k.castSucc = -A k := fun k ↦ by
    have hne : k.succ ≠ k.castSucc := (Fin.ne_of_lt Fin.castSucc_lt_succ).symm
    have heq1 : (k.castSucc : ℕ) + 1 = (k.succ : ℕ) := by simp
    simp only [Cx, block_blockMatrix, hne, ↓reduceIte, heq1, ↓reduceDIte]; rfl
  rw [block_mul]; simp_rw [hmul, block_transpose]
  by_cases hil : i = l
  · subst hil; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · rw [Finset.sum_eq_single (0 : Fin (N + 1))]
      · simp [hCxd]
      · intro j _ hj0; simp [hCx0 0 j hj0.symm (by simp)]
      · simp
    · have hkmem : k.castSucc ∈ Finset.univ.erase k.succ :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_lt Fin.castSucc_lt_succ, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k.succ),
        Finset.sum_eq_single k.castSucc _ (fun h ↦ False.elim (h hkmem))]
      · simp only [↓reduceIte, hCxd, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
          hCxs, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg, Fin.cases_succ]
        rw [add_comm]
      · intro j hj hjk
        have hne1 : k.succ ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hne2 : j.1 + 1 ≠ (k.succ : ℕ) := fun h ↦
          hjk (Fin.ext (by simp only [Fin.val_succ] at h; simp [Nat.succ.inj h]))
        simp [hCx0 k.succ j hne1 hne2]
  · by_cases hi1 : i.1 + 1 = l.1
    · let k : Fin N := ⟨i.1, by have := l.isLt; omega⟩
      have hki : k.castSucc = i := Fin.ext rfl
      have hkl : k.succ = l := Fin.ext (by simp [k, hi1])
      rw [Finset.sum_eq_single i]
      · have hinvT : (Q k.castSucc)⁻¹ = ((Q k.castSucc)⁻¹)ᵀ := by
          rw [Matrix.transpose_nonsing_inv, (hQsymm k.castSucc).eq]
        simp only [hil, ↓reduceIte, hi1, ↓reduceDIte]
        conv_lhs =>
          rw [← hki, ← hkl, hCxd, hCxs, Matrix.one_mul, Matrix.transpose_neg, Matrix.mul_neg]
        simp only [trajOptPhi_def, Matrix.transpose_mul]; rw [← hinvT]
      · intro j _ hji; by_cases hj1 : j.1 + 1 = i.1
        · simp [hCx0 l j (fun h ↦ hji (Fin.ext (by omega))) (by omega)]
        · simp [hCx0 i j hji.symm hj1]
      · simp
    · by_cases hl1 : l.1 + 1 = i.1
      · let k : Fin N := ⟨l.1, by have := i.isLt; omega⟩
        have hkl : k.castSucc = l := Fin.ext rfl
        have hki : k.succ = i := Fin.ext (by simp [k, hl1])
        rw [Finset.sum_eq_single l]
        · simp only [hil, ↓reduceIte, hi1, hl1, ↓reduceDIte]
          conv_lhs => rw [← hkl, ← hki, hCxd, hCxs, Matrix.transpose_one, Matrix.mul_one]
          simp only [trajOptPhi_def, Matrix.neg_mul]; rfl
        · intro j _ hjl; by_cases hj1 : j.1 + 1 = l.1
          · simp [hCx0 i j (fun h ↦ hjl (Fin.ext (by omega))) (by omega)]
          · simp [hCx0 l j hjl.symm hj1]
        · simp
      · simp only [hil, ↓reduceIte, hi1, hl1, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [hCx0 l i (fun h ↦ hil h.symm) hi1]
        · by_cases hij1 : j.1 + 1 = i.1
          · simp [hCx0 l j (fun h ↦ hl1 (by subst h; exact hij1))
              (fun h ↦ hil (Fin.ext (by omega)))]
          · simp [hCx0 i j hij hij1]

private lemma trajOptCu_mul_inv_mul_transpose_apply (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ) (i l : Fin (N + 1)) (a d : Fin nx) :
    let Cu : Matrix (Fin (N + 1) × Fin nx) (Fin N × Fin nu) ℝ :=
      Matrix.of fun (p, r) (k, c) ↦ if k.1 + 1 = p.1 then -B k r c else 0
    let GRinv : Matrix (Fin N × Fin nu) (Fin N × Fin nu) ℝ :=
      blockMatrix fun p q ↦ if p = q then (R p)⁻¹ else 0
    (Cu * GRinv * Cuᵀ) (i, a) (l, d) =
      if i = l then
        Fin.cases (0 : Matrix (Fin nx) (Fin nx) ℝ) (fun k ↦ B k * (R k)⁻¹ * (B k)ᵀ) i a d
      else 0 := by
  intro Cu GRinv; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hmul : ∀ (k : Fin N) (c : Fin nu), (Cu * GRinv) (i, a) (k, c) =
      if k.1 + 1 = i.1 then (-B k * (R k)⁻¹) a c else 0 := fun k c ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k _ (by simp)]
    · by_cases hki : k.1 + 1 = i.1
      · simp only [hki, ↓reduceIte, Cu, GRinv, Matrix.of_apply, blockMatrix_apply, Matrix.mul_apply,
          Matrix.neg_apply, neg_mul]
      · simp only [hki, ↓reduceIte, Cu, Matrix.of_apply, zero_mul, Finset.sum_const_zero]
    · exact fun k' _ hk'k ↦ Finset.sum_eq_zero fun c' _ ↦ by
        simp [GRinv, blockMatrix_apply, hk'k]
  simp_rw [hmul, Matrix.transpose_apply]; by_cases hil : i = l
  · subst hil; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · simp only [↓reduceIte]; change _ = (0 : ℝ)
      exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ by simp
    · rw [Finset.sum_eq_single k _ (by simp)]
      · have hterm : (∑ c : Fin nu, (-B k * (R k)⁻¹) a c * Cu (k.succ, d) (k, c)) =
            (B k * (R k)⁻¹ * (B k)ᵀ) a d := by
          rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [Cu, Matrix.of_apply, Fin.val_succ, ↓reduceIte, Matrix.neg_mul,
            Matrix.neg_apply, Matrix.transpose_apply, neg_mul, mul_neg, neg_neg]
        simp only [Fin.val_succ, ↓reduceIte]; exact hterm
      · exact fun k' _ hk'k ↦ Finset.sum_eq_zero fun c _ ↦ by
          have hne : k'.1 + 1 ≠ (k.succ : ℕ) := by
            simp only [Fin.val_succ]; intro h; exact hk'k (Fin.ext (by omega))
          simp only [hne, ↓reduceIte, zero_mul]
  · rw [ite_eq_right (fun h ↦ absurd h hil)]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hki : k.1 + 1 = i.1
    · have hkl : k.1 + 1 ≠ l.1 := fun h ↦ hil (Fin.ext (by omega))
      simp only [Cu, Matrix.of_apply, hkl, ↓reduceIte, mul_zero]
    · simp only [hki, ↓reduceIte, zero_mul]

/-- **Block-tridiagonal trajectory optimization Schur complement**: when each `Q k` is symmetric
and every `Q k`, `R k` is a unit, the Schur complement of `(trajOptCostHessian Q R,
trajOptConstraintMatrix A B)` equals `trajOptSchurMatrix A B Q R`. -/
theorem schurComplement_trajOpt_eq (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {R : Fin N → Matrix (Fin nu) (Fin nu) ℝ}
    (hQsymm : ∀ k, (Q k).IsSymm) (hQ : ∀ k, IsUnit (Q k)) (hR : ∀ k, IsUnit (R k)) :
    schurComplement (trajOptCostHessian Q R) (trajOptConstraintMatrix A B) =
      trajOptSchurMatrix A B Q R := by
  let Cx : Matrix (Fin (N + 1) × Fin nx) (Fin (N + 1) × Fin nx) ℝ :=
    blockMatrix fun p q : Fin (N + 1) ↦
      if p = q then 1
      else if hpq : q.1 + 1 = p.1 then -A ⟨q.1, by have := p.isLt; omega⟩ else 0
  let Cu : Matrix (Fin (N + 1) × Fin nx) (Fin N × Fin nu) ℝ :=
    Matrix.of fun (p, r) (k, c) ↦ if k.1 + 1 = p.1 then -B k r c else 0
  let GQinv : Matrix (Fin (N + 1) × Fin nx) (Fin (N + 1) × Fin nx) ℝ :=
    blockMatrix fun p q ↦ if p = q then (Q p)⁻¹ else 0
  let GRinv : Matrix (Fin N × Fin nu) (Fin N × Fin nu) ℝ :=
    blockMatrix fun p q ↦ if p = q then (R p)⁻¹ else 0
  have hmul : trajOptConstraintMatrix A B * (trajOptCostHessian Q R)⁻¹ *
      (trajOptConstraintMatrix A B)ᵀ = Cx * GQinv * Cxᵀ + Cu * GRinv * Cuᵀ := by
    rw [trajOptConstraintMatrix_eq_fromCols A B, (trajOptCostHessian_isUnit_and_inv hQ hR).2,
      Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, zero_add]; rfl
  rw [schurComplement_def, hmul, trajOptSchurMatrix_def]
  congr 1; refine block_ext fun i l ↦ ?_
  rw [block_add, block_trajOptCx_mul_inv_mul_transpose A hQsymm i l]
  have hcu : block (Cu * GRinv * Cuᵀ) i l =
      if i = l then Fin.cases 0 (fun k ↦ B k * (R k)⁻¹ * (B k)ᵀ) i else 0 := by
    ext a d; rw [block_apply, trajOptCu_mul_inv_mul_transpose_apply]; split_ifs <;> rfl
  rw [hcu, block_symBlockTridiag]
  by_cases hil : i = l
  · subst hil; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · simp
    · simp only [↓reduceIte, Fin.cases_succ, trajOptTheta_def]; abel
  · simp only [hil, ↓reduceIte, add_zero]
    by_cases hi1 : i.1 + 1 = l.1
    · simp [hi1]
    · by_cases hl1 : l.1 + 1 = i.1 <;> simp [hi1, hl1]

/-- Positive-definite specialization of `Papers.«arxiv-2309.06427».schurComplement_trajOpt_eq`. -/
theorem schurComplement_trajOpt_eq_of_posDef (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {R : Fin N → Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef) :
    schurComplement (trajOptCostHessian Q R) (trajOptConstraintMatrix A B) =
      trajOptSchurMatrix A B Q R :=
  schurComplement_trajOpt_eq A B (fun k ↦ (hQ k).isHermitian.isSymm)
    (fun k ↦ (hQ k).isUnit) (fun k ↦ (hR k).isUnit)

/-- **Block-tridiagonal trajectory optimization Schur RHS**:
`schurRHS G C g c = c + (-Q_0^{-1} q_0, \zeta_0, \dots, \zeta_{N-1})^T`. -/
theorem schurRHS_trajOpt_eq (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {R : Fin N → Matrix (Fin nu) (Fin nu) ℝ} (hQ : ∀ k, IsUnit (Q k)) (hR : ∀ k, IsUnit (R k))
    (q : Fin (N + 1) → Fin nx → ℝ) (r : Fin N → Fin nu → ℝ) (c : Fin (N + 1) × Fin nx → ℝ) :
    schurRHS (trajOptCostHessian Q R) (trajOptConstraintMatrix A B) (trajOptCostGrad q r) c =
      c + fromBlockVec fun i : Fin (N + 1) ↦
        if hi : i.1 = 0 then -(Q 0)⁻¹ *ᵥ q 0
        else trajOptZeta A B Q R q r ⟨i.1 - 1, by have := i.isLt; omega⟩ := by
  let q' : Fin (N + 1) → Fin nx → ℝ := fun i ↦ (Q i)⁻¹ *ᵥ q i
  let r' : Fin N → Fin nu → ℝ := fun k ↦ (R k)⁻¹ *ᵥ r k
  have hdiag_mulVec : ∀ {n m : ℕ} (M : Fin n → Matrix (Fin m) (Fin m) ℝ) (v : Fin n → Fin m → ℝ),
      (blockMatrix fun i j ↦ if i = j then M i else 0) *ᵥ fromBlockVec v =
        fromBlockVec fun i ↦ M i *ᵥ v i := fun M v ↦ by
    refine blockVec_ext_iff.mpr fun i ↦ ?_
    rw [blockVec_mulVec, Finset.sum_eq_single i _ (by simp), blockVec_fromBlockVec]
    · simp
    · intro j _ hji; simp [hji.symm]
  have hGinv_mulVec : (trajOptCostHessian Q R)⁻¹ *ᵥ trajOptCostGrad q r =
      Sum.elim (fromBlockVec q') (fromBlockVec r') := by
    rw [(trajOptCostHessian_isUnit_and_inv hQ hR).2, trajOptCostGrad_def,
      fromBlocks_zero_mulVec_sumElim, hdiag_mulVec, hdiag_mulVec]
  rw [schurRHS_def, hGinv_mulVec, sub_eq_add_neg]
  congr 1; refine blockVec_ext_iff.mpr fun i ↦ ?_
  rw [blockVec_neg, blockVec_fromBlockVec]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · rw [blockVec_trajOptConstraintMatrix_mulVec_zero]; simp [q', Matrix.neg_mulVec]
  · rw [blockVec_trajOptConstraintMatrix_mulVec_succ]
    have hk_ne : (k.succ : ℕ) ≠ 0 := Nat.succ_ne_zero k.1
    have hfin : (⟨(k.succ : ℕ) - 1, by have := k.succ.isLt; omega⟩ : Fin N) = k :=
      Fin.ext (by simp)
    simp only [hk_ne, ↓reduceDIte, hfin, trajOptZeta_def, q', r']; abel

/-- When every `Q k` and `R k` is positive definite, `-\theta_k` is positive definite. -/
theorem posDef_neg_trajOptTheta (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {R : Fin N → Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef) (k : Fin N) :
    (-trajOptTheta A B Q R k).PosDef := by
  have h1 : (A k * (Q k.castSucc)⁻¹ * (A k)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hQ k.castSucc).inv.posSemidef.mul_mul_conjTranspose_same (A k)
  have h2 : (B k * (R k)⁻¹ * (B k)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hR k).inv.posSemidef.mul_mul_conjTranspose_same (B k)
  have heq : -trajOptTheta A B Q R k =
      A k * (Q k.castSucc)⁻¹ * (A k)ᵀ + B k * (R k)⁻¹ * (B k)ᵀ + (Q k.succ)⁻¹ := by
    rw [trajOptTheta_def]; abel
  exact heq ▸ Matrix.PosDef.posSemidef_add (h1.add h2) (hQ k.succ).inv

/-- When every `Q k` and `R k` is positive definite, `\theta_k` is invertible. -/
theorem isUnit_trajOptTheta (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {R : Fin N → Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef) (k : Fin N) :
    IsUnit (trajOptTheta A B Q R k) :=
  neg_neg (trajOptTheta A B Q R k) ▸ (posDef_neg_trajOptTheta A B hQ hR k).isUnit.neg

/-- When every `Q k` and `R k` is positive definite, `-trajOptSchurMatrix A B Q R` is positive
definite. -/
theorem posDef_neg_trajOptSchurMatrix (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {R : Fin N → Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef) :
    (-trajOptSchurMatrix A B Q R).PosDef := by
  rw [← schurComplement_trajOpt_eq_of_posDef A B hQ hR]
  exact posDef_neg_schurComplement_of_posDef
    (posDef_trajOptCostHessian hQ hR) (hasFullRowRank_trajOptConstraintMatrix A B)

/-- When every `Q k` and `R k` is symmetric, `-trajOptSchurMatrix A B Q R` is symmetric. -/
theorem isSymm_neg_trajOptSchurMatrix (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {R : Fin N → Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : ∀ k, (Q k).IsSymm) (hR : ∀ k, (R k).IsSymm) :
    (-trajOptSchurMatrix A B Q R).IsSymm := by
  rw [neg_trajOptSchurMatrix]
  refine isSymm_symBlockTridiag (fun i ↦ ?_) _
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · simpa only [Fin.cases_zero, Matrix.IsSymm, Matrix.transpose_nonsing_inv] using
      congrArg (·⁻¹) (hQ 0).eq
  · simp only [Fin.cases_succ, trajOptTheta_def]
    have heq : -(-(A k * (Q k.castSucc)⁻¹ * (A k)ᵀ) - B k * (R k)⁻¹ * (B k)ᵀ - (Q k.succ)⁻¹) =
        A k * (Q k.castSucc)⁻¹ * (A k)ᵀ + B k * (R k)⁻¹ * (B k)ᵀ + (Q k.succ)⁻¹ := by abel
    rw [heq, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_nonsing_inv,
      Matrix.transpose_nonsing_inv, (hQ k.castSucc).eq, (hR k).eq, (hQ k.succ).eq,
      Matrix.mul_assoc, Matrix.mul_assoc]

/-- `-trajOptSchurMatrix A B Q R` is block tridiagonal. -/
theorem isBlockTridiagonal_neg_trajOptSchurMatrix (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (R : Fin N → Matrix (Fin nu) (Fin nu) ℝ) :
    IsBlockTridiagonal (-trajOptSchurMatrix A B Q R) := by
  rw [neg_trajOptSchurMatrix]; exact isBlockTridiagonal_symBlockTridiag _ _

end TrajOptSchurNnu

/-! ### 4. Integrator small-timestep invertibility -/

section SmallTimestepInvertibility

section L2OperatorNorm
open scoped Matrix.Norms.L2Operator

/-- **Small-timestep invertibility (`L2Operator` norm)**: if `|h| * ‖M‖ < 1` under the `ℓ₂`
operator norm, then `1 + h • M` is invertible. -/
theorem isUnit_one_add_smul_of_l2_opNorm_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {h : ℝ} (hh : |h| * ‖M‖ < 1) : IsUnit (1 + h • M) := by
  have hone_le : ‖(1 : Matrix n n ℝ)⁻¹‖ ≤ 1 := by
    rw [inv_one]
    rcases isEmpty_or_nonempty n with hEmpty | ⟨⟨i₀⟩⟩
    · rw [Subsingleton.elim (1 : Matrix n n ℝ) 0, norm_zero]; exact zero_le_one
    · rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp)
        (by simpa using norm_le_pi_norm (fun _ : n ↦ (1 : ℝ)) i₀) |>.le
  have hnorm : ‖(1 : Matrix n n ℝ)⁻¹‖ * ‖h • M‖ < 1 := by
    calc ‖(1 : Matrix n n ℝ)⁻¹‖ * ‖h • M‖ ≤ 1 * ‖h • M‖ :=
          mul_le_mul_of_nonneg_right hone_le (norm_nonneg _)
      _ = |h| * ‖M‖ := by rw [one_mul, norm_smul, Real.norm_eq_abs]
      _ < 1 := hh
  exact (Matrix.isUnit_add_and_l2_opNorm_inv_le isUnit_one hnorm).1

private lemma isUnit_one_add_smul_of_toEuclideanLin_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {h : ℝ} (hh : |h| * ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := n)
      (n := n)).trans LinearMap.toContinuousLinearMap M‖ < 1) : IsUnit (1 + h • M) := by
  rw [← Matrix.l2_opNorm_def] at hh; exact isUnit_one_add_smul_of_l2_opNorm_lt_one hh

/-- **Small-timestep invertibility for `\phi_k = A_k Q_k^{-1}`**: if `A_k = I + h M_k`,
`|h| * ‖M_k‖ < 1` under the `ℓ₂` operator norm, and `Q_k` is positive definite, then
`trajOptPhi A Q k` is a unit. -/
theorem isUnit_trajOptPhi_of_small_timestep {N nx : ℕ}
    {A M : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {h : ℝ} (k : Fin N) (hA : A k = 1 + h • M k) (hh : |h| * ‖M k‖ < 1)
    (hQ : (Q k.castSucc).PosDef) : IsUnit (trajOptPhi A Q k) := by
  rw [trajOptPhi_def, hA]; exact (isUnit_one_add_smul_of_l2_opNorm_lt_one hh).mul hQ.inv.isUnit

end L2OperatorNorm

section FrobeniusNorm
open scoped Matrix.Norms.Frobenius

/-- **Small-timestep invertibility (`Frobenius` norm)**: if `|h| * ‖M‖ < 1` under the Frobenius
norm, then `1 + h • M` is invertible. -/
theorem isUnit_one_add_smul_of_frobenius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {h : ℝ} (hh : |h| * ‖M‖ < 1) : IsUnit (1 + h • M) :=
  isUnit_one_add_smul_of_toEuclideanLin_lt_one <| (mul_le_mul_of_nonneg_left
    (Matrix.opNorm_toEuclideanLin_le_frobenius_norm M) (abs_nonneg h)).trans_lt hh

end FrobeniusNorm

end SmallTimestepInvertibility

/-! ### 5. Parallel preconditioners and convergent splittings -/

section ParallelPreconditioners

/-- Block-Jacobi matrix splitting: when all diagonal blocks `block S i i` are units,
`(blockDiagPart S, blockDiagPart S - S)` is a matrix splitting of `S`. -/
theorem blockDiagPart_isMatrixSplitting {n m : ℕ} {R : Type*} [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    S.IsMatrixSplitting (blockDiagPart S) (blockDiagPart S - S) :=
  Matrix.isMatrixSplitting_iff.mpr
    ⟨(isUnit_blockDiagPart_iff S).mpr hD, (sub_sub_cancel (blockDiagPart S) S).symm⟩

private lemma one_sub_mul_geom_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (T : Matrix ι ι R) (k : ℕ) : (1 - T) * (∑ j ∈ Finset.range k, T ^ j) = 1 - T ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
    abel

/-- **Neumann-series convergence for convergent splittings**: if `(Ψ, P)` is a matrix splitting
of `S` over `ℝ` with `spectralRadius ℂ ((splittingIterMatrix Ψ P).map Complex.ofReal) < 1`, then
`S` is a unit and `(∑_{j=0}^{k-1} (\Psi^{-1} P)^j) \Psi^{-1} \to S^{-1}` as `k \to \infty`. -/
theorem tendsto_neumann_sum_of_spectralRadius_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Ψ P : Matrix ι ι ℝ} (hsplit : S.IsMatrixSplitting Ψ P)
    (hrho : spectralRadius ℂ ((Matrix.splittingIterMatrix Ψ P).map Complex.ofReal) < 1) :
    IsUnit S ∧
      Tendsto (fun k : ℕ ↦ (∑ j ∈ Finset.range k, (Matrix.splittingIterMatrix Ψ P) ^ j) * Ψ⁻¹)
        atTop (nhds S⁻¹) := by
  set T : Matrix ι ι ℝ := Matrix.splittingIterMatrix Ψ P
  have h1TC_unit : IsUnit (1 - T.map Complex.ofReal) := by
    simpa [resolventSet, spectrum, Algebra.algebraMap_eq_smul_one] using
      (spectrum.mem_resolventSet_of_spectralRadius_lt (by simpa using hrho) :
        (1 : ℂ) ∈ resolventSet ℂ (T.map Complex.ofReal))
  have h1T_unit : IsUnit (1 - T) := by
    rw [← Matrix.isUnit_map_ofReal_iff]
    have hmap : (1 - T).map Complex.ofReal = 1 - T.map Complex.ofReal := by
      change Complex.ofRealHom.mapMatrix (1 - T) = 1 - Complex.ofRealHom.mapMatrix T
      rw [map_sub, map_one]
    rwa [hmap]
  have hS_unit : IsUnit S := by
    rw [show S = Ψ * (1 - T) by
      rw [Matrix.one_sub_splittingIterMatrix hsplit, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv Ψ (Ψ.isUnit_iff_isUnit_det.mp hsplit.isUnit), Matrix.one_mul]]
    exact hsplit.isUnit.mul h1T_unit
  refine ⟨hS_unit, ?_⟩
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  have hdetΨ : IsUnit Ψ.det := Ψ.isUnit_iff_isUnit_det.mp hsplit.isUnit
  have hsum_eq : ∀ k : ℕ, (∑ j ∈ Finset.range k, T ^ j) * Ψ⁻¹ =
      S⁻¹ - S⁻¹ * Ψ * T ^ k * Ψ⁻¹ := fun k ↦ by
    have hleft : S⁻¹ * Ψ * (1 - T) = 1 := by
      rw [Matrix.one_sub_splittingIterMatrix hsplit, Matrix.mul_assoc S⁻¹ Ψ (Ψ⁻¹ * S),
        ← Matrix.mul_assoc Ψ Ψ⁻¹ S, Matrix.mul_nonsing_inv Ψ hdetΨ, Matrix.one_mul,
        Matrix.nonsing_inv_mul S hdetS]
    calc (∑ j ∈ Finset.range k, T ^ j) * Ψ⁻¹
        = (S⁻¹ * Ψ * (1 - T)) * (∑ j ∈ Finset.range k, T ^ j) * Ψ⁻¹ := by
            rw [hleft, Matrix.one_mul]
      _ = S⁻¹ * Ψ * (1 - T ^ k) * Ψ⁻¹ := by simp only [Matrix.mul_assoc, one_sub_mul_geom_sum]
      _ = S⁻¹ - S⁻¹ * Ψ * T ^ k * Ψ⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc,
              Matrix.mul_nonsing_inv Ψ hdetΨ]
  have hpow_zero : Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0) := by
    change Tendsto (fun k (i j : ι) ↦ (T ^ k) i j) atTop (nhds fun _ _ ↦ (0 : ℝ))
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    have hv := (Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one
      (T.map Complex.ofReal)).mpr hrho (Pi.single j (1 : ℂ))
    have hcoord := ((Complex.continuous_re.tendsto 0).comp
      (((continuous_apply i).tendsto (0 : ι → ℂ)).comp hv))
    have heq : ∀ k : ℕ, (((T.map Complex.ofReal) ^ k *ᵥ Pi.single j (1 : ℂ)) i).re =
        (T ^ k) i j := fun k ↦ by
      have hpow_map : (T.map Complex.ofReal) ^ k = (T ^ k).map Complex.ofReal :=
        (Matrix.map_pow T Complex.ofRealHom k).symm
      rw [hpow_map, Matrix.mulVec_single]; simp
    simpa only [Function.comp_def, heq, Complex.zero_re] using hcoord
  have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ S⁻¹ - S⁻¹ * Ψ * M * Ψ⁻¹) :=
    continuous_const.sub (((continuous_const.mul continuous_id).mul continuous_const))
  have hlim := (hcont.tendsto 0).comp hpow_zero
  simp only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hlim
  simpa [hsum_eq] using hlim

end ParallelPreconditioners

end Papers.arxiv_2309_06427
