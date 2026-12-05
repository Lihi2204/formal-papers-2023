module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2306_14235.SpacesAndSimplices

/-!
# Problem Setup and Algorithm Definitions for `arXiv:2306.14235`

This module defines the problem specification `ProblemData` (Assumptions `(U1)–(U2)` and
`(L1)–(L6)`, plus `C¹`/`C²` regularity and lower-level convexity), the entropically regularized
lower-level map `hStar`, the upper-level objective `FObj`, the Jacobian recurrence matrices
`BMat`, `diagInv`, `MMat`, `UMat`, Algorithm 1 (`pmdStep`, `jacStep`, `algoY`, `algoH`, `algoR`),
and the tracking errors `errH`, `errR`.
-/

public section

namespace Papers.arxiv_2306_14235

open scoped InnerProductSpace Matrix

section ProblemDefinition

/-- Complete specification and assumptions of the bilevel optimization problem (BOTEC)
from Section 2 of `arXiv:2306.14235`, combining Assumptions `(U1)–(U2)` and `(L1)–(L6)`
with standard regularity (`C¹` upper-level, `C²` and nonnegative-orthant-convex lower-level)
on an open neighborhood `Uh ×ˢ Uy` of `ℋ × 𝒞`. -/
structure ProblemData (ι : Type*) (β : ι → Type*) (α : Type*)
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
    [Fintype α] [Nonempty α] [DecidableEq α] where
  /-- Upper-level objective `f(h, y)`. -/
  f : JointSpace ι β α → ℝ
  /-- Lower-level objective `g(h, y)` before entropic regularization. -/
  g : JointSpace ι β α → ℝ
  /-- Closed convex upper-level constraint set `𝒞 ⊂ ℝ^{d_u}`. -/
  C : Set (UpperSpace α)
  /-- Open neighborhood `U_h ⊇ ℋ` on which `f` and `g` are regular. -/
  Uh : Set (LowerSpace ι β)
  /-- Open neighborhood `U_y ⊇ 𝒞` on which `f` and `g` are regular. -/
  Uy : Set (UpperSpace α)
  /-- Entropic regularization weight `η > 0`. -/
  η : ℝ
  /-- Lipschitz constant `L_f > 0` of `∇_z f` on `ℋ × 𝒞` (Assumption `(U1)`). -/
  Lf : ℝ
  /-- Upper bound `Ω_f ≥ 0` on `‖∇_z f‖` over `ℋ × 𝒞` (Assumption `(U2)`). -/
  Ωf : ℝ
  /-- Lipschitz/operator-norm bound `L_g ≥ 0` for `∇_h g` and `∇²_h g` (`(L1)`, `(L4)`). -/
  Lg : ℝ
  /-- Upper bound `Ω_g > 0` on `‖∇_h g‖` over `ℋ × 𝒞` (Assumption `(L2)`). -/
  Ωg : ℝ
  /-- Lipschitz constant `τ_g^h ≥ 0` of `∇_y ∇_h g` in `h` (Assumption `(L3)`). -/
  τgh : ℝ
  /-- Lipschitz constant `τ_g^y ≥ 0` of `∇_y ∇_h g` in `y` (Assumption `(L6)`). -/
  τgy : ℝ
  /-- Lipschitz constant `ρ_g^h ≥ 0` of `∇²_h g` in `h` (Assumption `(L3)`). -/
  ρgh : ℝ
  /-- Lipschitz constant `ρ_g^y ≥ 0` of `∇²_h g` in `y` (Assumption `(L6)`). -/
  ρgy : ℝ
  /-- Upper bound `Λ_g^{yh} > 0` on `‖∇_y ∇_h g‖` over `ℋ × 𝒞` (Assumption `(L5)`). -/
  Λgyh : ℝ
  hC_nonempty : C.Nonempty
  hC_closed : IsClosed C
  hC_convex : Convex ℝ C
  hUh_open : IsOpen Uh
  hUh_cov : simplexProd ι β ⊆ Uh
  hUy_open : IsOpen Uy
  hUy_cov : C ⊆ Uy
  hf_diff : DifferentiableOn ℝ f {z | fstLower z ∈ Uh ∧ sndUpper z ∈ Uy}
  hg_contDiff : ContDiffOn ℝ 2 g {z | fstLower z ∈ Uh ∧ sndUpper z ∈ Uy}
  hg_convex : ∀ y ∈ Uy, ConvexOn ℝ (nonnegOrthant ι β) (fun h ↦ g (joinZY h y))
  hη_pos : 0 < η
  hLf_pos : 0 < Lf
  hΩf_nonneg : 0 ≤ Ωf
  hLg_nonneg : 0 ≤ Lg
  hΩg_pos : 0 < Ωg
  hτgh_nonneg : 0 ≤ τgh
  hτgy_nonneg : 0 ≤ τgy
  hρgh_nonneg : 0 ≤ ρgh
  hρgy_nonneg : 0 ≤ ρgy
  hΛgyh_pos : 0 < Λgyh
  /-- Assumption `(U1)`: `∇_z f` is `L_f`-Lipschitz on `ℋ × 𝒞`. -/
  hU1 : ∀ h₁ ∈ simplexProd ι β, ∀ y₁ ∈ C, ∀ h₂ ∈ simplexProd ι β, ∀ y₂ ∈ C,
    ‖gradient f (joinZY h₁ y₁) - gradient f (joinZY h₂ y₂)‖ ≤
      Lf * ‖joinZY h₁ y₁ - joinZY h₂ y₂‖
  /-- Assumption `(U2)`: `‖∇_z f‖ ≤ Ω_f` on `ℋ × 𝒞`. -/
  hU2 : ∀ h ∈ simplexProd ι β, ∀ y ∈ C, ‖gradient f (joinZY h y)‖ ≤ Ωf
  /-- Assumption `(L1)`: `∇_h g(·, y)` is `L_g`-Lipschitz in `h` on `ℋ`. -/
  hL1 : ∀ h₁ ∈ simplexProd ι β, ∀ h₂ ∈ simplexProd ι β, ∀ y ∈ C,
    ‖gradH g h₁ y - gradH g h₂ y‖ ≤ Lg * ‖h₁ - h₂‖
  /-- Assumption `(L2)`: `‖∇_h g(h, y)‖ ≤ Ω_g` on `ℋ × 𝒞`. -/
  hL2 : ∀ h ∈ simplexProd ι β, ∀ y ∈ C, ‖gradH g h y‖ ≤ Ωg
  /-- Assumption `(L3)` part 1: `∇_y ∇_h g` is `τ_g^h`-Lipschitz in `h` on `ℋ`. -/
  hL3_cross : ∀ h₁ ∈ simplexProd ι β, ∀ h₂ ∈ simplexProd ι β, ∀ y ∈ C,
    Matrix.spectralNorm (crossHessianYH g h₁ y - crossHessianYH g h₂ y) ≤ τgh * ‖h₁ - h₂‖
  /-- Assumption `(L3)` part 2: `∇²_h g` is `ρ_g^h`-Lipschitz in `h` on `ℋ`. -/
  hL3_hess : ∀ h₁ ∈ simplexProd ι β, ∀ h₂ ∈ simplexProd ι β, ∀ y ∈ C,
    Matrix.spectralNorm (hessianH g h₁ y - hessianH g h₂ y) ≤ ρgh * ‖h₁ - h₂‖
  /-- Assumption `(L4)`: `‖∇²_h g(h, y)‖ ≤ L_g` on `ℋ × 𝒞`. -/
  hL4 : ∀ h ∈ simplexProd ι β, ∀ y ∈ C, Matrix.spectralNorm (hessianH g h y) ≤ Lg
  /-- Assumption `(L5)`: `‖∇_y ∇_h g(h, y)‖ ≤ Λ_g^{yh}` on `ℋ × 𝒞`. -/
  hL5 : ∀ h ∈ simplexProd ι β, ∀ y ∈ C, Matrix.spectralNorm (crossHessianYH g h y) ≤ Λgyh
  /-- Assumption `(L6)` part 1: `∇_y ∇_h g` is `τ_g^y`-Lipschitz in `y` on `𝒞`. -/
  hL6_cross : ∀ h ∈ simplexProd ι β, ∀ y₁ ∈ C, ∀ y₂ ∈ C,
    Matrix.spectralNorm (crossHessianYH g h y₁ - crossHessianYH g h y₂) ≤ τgy * ‖y₁ - y₂‖
  /-- Assumption `(L6)` part 2: `∇²_h g` is `ρ_g^y`-Lipschitz in `y` on `𝒞`. -/
  hL6_hess : ∀ h ∈ simplexProd ι β, ∀ y₁ ∈ C, ∀ y₂ ∈ C,
    Matrix.spectralNorm (hessianH g h y₁ - hessianH g h y₂) ≤ ρgy * ‖y₁ - y₂‖

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

theorem ProblemData.domain_isOpen (P : ProblemData ι β α) :
    IsOpen {z : JointSpace ι β α | fstLower z ∈ P.Uh ∧ sndUpper z ∈ P.Uy} := by
  convert (P.hUh_open.preimage fstLowerCLM.continuous).inter
    (P.hUy_open.preimage sndUpperCLM.continuous) using 1
  ext z; simp

theorem ProblemData.joinZY_mem_domain (P : ProblemData ι β α)
    {h : LowerSpace ι β} {y : UpperSpace α} (hh : h ∈ P.Uh) (hy : y ∈ P.Uy) :
    joinZY h y ∈ {z : JointSpace ι β α | fstLower z ∈ P.Uh ∧ sndUpper z ∈ P.Uy} := by
  simp only [Set.mem_ofPred_eq, fstLower_joinZY, sndUpper_joinZY]
  exact ⟨hh, hy⟩

/-- Entropically regularized lower-level objective `g^η(h, y) = g(h, y) + η ψ̄_H(h)`. -/
noncomputable def gEta (P : ProblemData ι β α) (h : LowerSpace ι β) (y : UpperSpace α) : ℝ :=
  P.g (joinZY h y) + P.η * prodNegEntropy h

theorem gEta_def (P : ProblemData ι β α) (h : LowerSpace ι β) (y : UpperSpace α) :
    gEta P h y = P.g (joinZY h y) + P.η * prodNegEntropy h := (rfl)

/-- Explicit lower-level gradient `∇_h g^η(h, y) = ∇_h g(h, y) + η ln(h)` for `h > 0`. -/
noncomputable def gradGEta (P : ProblemData ι β α)
    (h : LowerSpace ι β) (y : UpperSpace α) : LowerSpace ι β :=
  gradH P.g h y + P.η • WithLp.toLp 2 (fun p ↦ Real.log (h.ofLp p))

theorem gradGEta_def (P : ProblemData ι β α) (h : LowerSpace ι β) (y : UpperSpace α) :
    gradGEta P h y = gradH P.g h y + P.η • WithLp.toLp 2 (fun p ↦ Real.log (h.ofLp p)) := (rfl)

@[simp] theorem gradGEta_apply (P : ProblemData ι β α) (h : LowerSpace ι β) (y : UpperSpace α)
    (p : Σ i, β i) :
    (gradGEta P h y).ofLp p = (gradH P.g h y).ofLp p + P.η * Real.log (h.ofLp p) := (rfl)

/-- Predicate specifying that `h` minimizes `g^η(·, y)` over the product of simplices `ℋ`. -/
def IsLowerOpt (P : ProblemData ι β α) (y : UpperSpace α) (h : LowerSpace ι β) : Prop :=
  h ∈ simplexProd ι β ∧ ∀ h' ∈ simplexProd ι β, gEta P h y ≤ gEta P h' y

theorem isLowerOpt_def (P : ProblemData ι β α) (y : UpperSpace α) (h : LowerSpace ι β) :
    IsLowerOpt P y h ↔ h ∈ simplexProd ι β ∧ ∀ h' ∈ simplexProd ι β, gEta P h y ≤ gEta P h' y :=
  Iff.rfl

theorem exists_isLowerOpt (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.Uy) :
    ∃ h, IsLowerOpt P y h := by
  have hcont : ContinuousOn (fun h ↦ gEta P h y) (simplexProd ι β) := by
    have hg : ContinuousOn (fun h ↦ P.g (joinZY h y)) (simplexProd ι β) := by
      have hj : Continuous (fun h : LowerSpace ι β ↦ joinZY h y) := by
        have heq : (fun h : LowerSpace ι β ↦ joinZY h y) =
            fun h ↦ joinZYLeftCLM h + joinZYRightCLM y := funext fun h ↦ joinZY_eq_add_clm h y
        rw [heq]; exact joinZYLeftCLM.continuous.add continuous_const
      exact P.hg_contDiff.continuousOn.comp hj.continuousOn fun h hh ↦
        P.joinZY_mem_domain (P.hUh_cov hh) hy
    exact hg.add (continuous_const.mul continuous_prodNegEntropy).continuousOn
  obtain ⟨h, hh, hmin⟩ := isCompact_simplexProd.exists_isMinOn simplexProd_nonempty hcont
  exact ⟨h, hh, fun h' hh' ↦ hmin hh'⟩

/-- Lower-level equilibrium solution map `h*(y) = argmin_{h ∈ ℋ} g^η(h, y)`. -/
noncomputable def hStar (P : ProblemData ι β α) (y : UpperSpace α) : LowerSpace ι β :=
  @dite _ (y ∈ P.Uy) (Classical.propDecidable _)
    (fun hy ↦ Classical.choose (exists_isLowerOpt P hy)) (fun _ ↦ barycenterSimplexProd ι β)

theorem hStar_mem_simplexProd (P : ProblemData ι β α) (y : UpperSpace α) :
    hStar P y ∈ simplexProd ι β := by
  by_cases hy : y ∈ P.Uy
  · rw [hStar, dite_eq_left hy]
    exact (Classical.choose_spec (exists_isLowerOpt P hy)).1
  · rw [hStar, dite_eq_right hy]
    exact barycenterSimplexProd_mem_simplexProd

theorem hStar_isMin (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.Uy) :
    IsLowerOpt P y (hStar P y) := by
  rw [hStar, dite_eq_left hy]
  exact Classical.choose_spec (exists_isLowerOpt P hy)

/-- Upper-level bilevel objective `F(y) = f(h*(y), y)`. -/
noncomputable def FObj (P : ProblemData ι β α) (y : UpperSpace α) : ℝ :=
  P.f (joinZY (hStar P y) y)

theorem FObj_def (P : ProblemData ι β α) (y : UpperSpace α) :
    FObj P y = P.f (joinZY (hStar P y) y) := (rfl)

end ProblemDefinition

section Matrices

/-- Single-block matrix `B^i(p) = diag(p) - p pᵀ`. -/
def BBlock {ι : Type*} {β : ι → Type*} {i : ι} [DecidableEq (β i)] (p : BlockSpace β i) :
    Matrix (β i) (β i) ℝ :=
  Matrix.diagonal p.ofLp - Matrix.vecMulVec p.ofLp p.ofLp

theorem BBlock_def {ι : Type*} {β : ι → Type*} {i : ι} [DecidableEq (β i)]
    (p : BlockSpace β i) :
    BBlock p = Matrix.diagonal p.ofLp - Matrix.vecMulVec p.ofLp p.ofLp := (rfl)

@[simp] theorem BBlock_apply {ι : Type*} {β : ι → Type*} {i : ι} [DecidableEq (β i)]
    (p : BlockSpace β i) (j₁ j₂ : β i) :
    BBlock p j₁ j₂ = (if j₁ = j₂ then p.ofLp j₁ else 0) - p.ofLp j₁ * p.ofLp j₂ := by
  simp [BBlock_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- Block-diagonal covariance matrix `B(h) = blkdiag(B¹(h₁), …, B^N(h_N))`. -/
def BMat {ι : Type*} {β : ι → Type*} [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (h : LowerSpace ι β) : Matrix (Σ i, β i) (Σ i, β i) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ BBlock (blockVec h i))

theorem BMat_def {ι : Type*} {β : ι → Type*} [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (h : LowerSpace ι β) :
    BMat h = Matrix.blockDiagonal' (fun i ↦ BBlock (blockVec h i)) := (rfl)

@[simp] theorem BMat_apply {ι : Type*} {β : ι → Type*} [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (h : LowerSpace ι β) (i₁ : ι) (j₁ : β i₁) (i₂ : ι) (j₂ : β i₂) :
    BMat h ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ =
      if hi : i₁ = i₂ then BBlock (blockVec h i₁) j₁ (hi ▸ j₂) else 0 := by
  by_cases hi : i₁ = i₂
  · subst hi; simp [BMat_def, Matrix.blockDiagonal'_apply]
  · simp [BMat_def, Matrix.blockDiagonal'_apply, hi]

/-- Diagonal inverse matrix `diag(1 / h)`. -/
noncomputable def diagInv {ι : Type*} {β : ι → Type*} [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (h : LowerSpace ι β) : Matrix (Σ i, β i) (Σ i, β i) ℝ :=
  Matrix.diagonal (fun p ↦ (h.ofLp p)⁻¹)

theorem diagInv_def {ι : Type*} {β : ι → Type*} [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (h : LowerSpace ι β) :
    diagInv h = Matrix.diagonal (fun p ↦ (h.ofLp p)⁻¹) := (rfl)

@[simp] theorem diagInv_apply {ι : Type*} {β : ι → Type*} [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (h : LowerSpace ι β) (p q : Σ i, β i) :
    diagInv h p q = if p = q then (h.ofLp p)⁻¹ else 0 := by
  simp [diagInv_def, Matrix.diagonal_apply]

end Matrices

section DynamicsAndAlgorithm

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Jacobian recurrence transition matrix `M(α, h, h', y)` (Equation (15) in Appendix C.2). -/
noncomputable def MMat (P : ProblemData ι β α) (αk : ℝ)
    (h h' : LowerSpace ι β) (y : UpperSpace α) : Matrix (Σ i, β i) (Σ i, β i) ℝ :=
  BMat h' * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y)

theorem MMat_def (P : ProblemData ι β α) (αk : ℝ)
    (h h' : LowerSpace ι β) (y : UpperSpace α) :
    MMat P αk h h' y = BMat h' * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y) := (rfl)

/-- Jacobian recurrence input matrix `U(α, h, h', y) = -α B(h') ∇_y ∇_h g(h, y)`. -/
noncomputable def UMat (P : ProblemData ι β α) (αk : ℝ)
    (h h' : LowerSpace ι β) (y : UpperSpace α) : Matrix (Σ i, β i) α ℝ :=
  (-αk) • (BMat h' * crossHessianYH P.g h y)

theorem UMat_def (P : ProblemData ι β α) (αk : ℝ)
    (h h' : LowerSpace ι β) (y : UpperSpace α) :
    UMat P αk h h' y = (-αk) • (BMat h' * crossHessianYH P.g h y) := (rfl)

/-- Equilibrium transition matrix `M_*(y) = M(α, h*(y), h*(y), y)`. -/
noncomputable def MStar (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α) :
    Matrix (Σ i, β i) (Σ i, β i) ℝ :=
  MMat P αk (hStar P y) (hStar P y) y

theorem MStar_def (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α) :
    MStar P αk y = MMat P αk (hStar P y) (hStar P y) y := (rfl)

/-- Equilibrium input matrix `U_*(y) = U(α, h*(y), h*(y), y)`. -/
noncomputable def UStar (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α) :
    Matrix (Σ i, β i) α ℝ :=
  UMat P αk (hStar P y) (hStar P y) y

theorem UStar_def (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α) :
    UStar P αk y = UMat P αk (hStar P y) (hStar P y) y := (rfl)

/-- Closed-form KL projected mirror descent update `h ↦ h'` (Algorithm 1, Eq. (4)). -/
noncomputable def pmdStep (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (h : LowerSpace ι β) : LowerSpace ι β :=
  let gvec := gradGEta P h y
  WithLp.toLp 2 fun p ↦
    (h.ofLp p * Real.exp (-αk * gvec.ofLp p)) /
      (∑ j' : β p.1, h.ofLp ⟨p.1, j'⟩ * Real.exp (-αk * gvec.ofLp ⟨p.1, j'⟩))

theorem pmdStep_def (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α) (h : LowerSpace ι β) :
    pmdStep P αk y h =
      WithLp.toLp 2 fun p ↦
        (h.ofLp p * Real.exp (-αk * (gradGEta P h y).ofLp p)) /
          (∑ j' : β p.1, h.ofLp ⟨p.1, j'⟩ *
            Real.exp (-αk * (gradGEta P h y).ofLp ⟨p.1, j'⟩)) := (rfl)

@[simp] theorem pmdStep_apply (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (h : LowerSpace ι β) (i : ι) (j : β i) :
    (pmdStep P αk y h).ofLp ⟨i, j⟩ =
      (h.ofLp ⟨i, j⟩ * Real.exp (-αk * (gradGEta P h y).ofLp ⟨i, j⟩)) /
        (∑ j' : β i, h.ofLp ⟨i, j'⟩ * Real.exp (-αk * (gradGEta P h y).ofLp ⟨i, j'⟩)) := (rfl)

/-- Iterative differentiation map `Φ(R, h, h', y) = M(α, h, h', y) R + U(α, h, h', y)`. -/
noncomputable def jacStep (P : ProblemData ι β α) (αk : ℝ)
    (h h' : LowerSpace ι β) (y : UpperSpace α) (R : Matrix (Σ i, β i) α ℝ) :
    Matrix (Σ i, β i) α ℝ :=
  MMat P αk h h' y * R + UMat P αk h h' y

theorem jacStep_def (P : ProblemData ι β α) (αk : ℝ)
    (h h' : LowerSpace ι β) (y : UpperSpace α) (R : Matrix (Σ i, β i) α ℝ) :
    jacStep P αk h h' y R = MMat P αk h h' y * R + UMat P αk h h' y := (rfl)

/-- Hypergradient estimator `∇̂F(y) = ∇_y f(h, y) + Rᵀ ∇_h f(h, y)` (Equation (3)). -/
noncomputable def hyperGrad (P : ProblemData ι β α) (y : UpperSpace α)
    (h : LowerSpace ι β) (R : Matrix (Σ i, β i) α ℝ) : UpperSpace α :=
  gradY P.f h y + Rᵀ.toEuclideanLin (gradH P.f h y)

theorem hyperGrad_def (P : ProblemData ι β α) (y : UpperSpace α)
    (h : LowerSpace ι β) (R : Matrix (Σ i, β i) α ℝ) :
    hyperGrad P y h R = gradY P.f h y + Rᵀ.toEuclideanLin (gradH P.f h y) := (rfl)

/-- Inner PMD iterate sequence `t ↦ h^{k,t}` starting from `hk0` at fixed `(y, α_k)`. -/
noncomputable def innerH (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (hk0 : LowerSpace ι β) : ℕ → LowerSpace ι β
  | 0 => hk0
  | t + 1 => pmdStep P αk y (innerH P αk y hk0 t)

@[simp] theorem innerH_zero (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (hk0 : LowerSpace ι β) : innerH P αk y hk0 0 = hk0 := (rfl)

@[simp] theorem innerH_succ (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (hk0 : LowerSpace ι β) (t : ℕ) :
    innerH P αk y hk0 (t + 1) = pmdStep P αk y (innerH P αk y hk0 t) := (rfl)

/-- Inner Jacobian iterate sequence `t ↦ R_{k,t}` initialized at `R_{k,0} = 0`. -/
noncomputable def innerR (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (hk0 : LowerSpace ι β) : ℕ → Matrix (Σ i, β i) α ℝ
  | 0 => 0
  | t + 1 => jacStep P αk (innerH P αk y hk0 t) (innerH P αk y hk0 (t + 1)) y
      (innerR P αk y hk0 t)

@[simp] theorem innerR_zero (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (hk0 : LowerSpace ι β) : innerR P αk y hk0 0 = 0 := (rfl)

@[simp] theorem innerR_succ (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (hk0 : LowerSpace ι β) (t : ℕ) :
    innerR P αk y hk0 (t + 1) =
      jacStep P αk (innerH P αk y hk0 t) (innerH P αk y hk0 (t + 1)) y
        (innerR P αk y hk0 t) := (rfl)

/-- Coupled outer state `(y^k, h^{k,0})` of Algorithm 1 at outer iteration `k`. -/
noncomputable def algoOuterState (P : ProblemData ι β α) (D : ℕ)
    (αstep βstep : ℕ → ℝ) (h0 : LowerSpace ι β) (y0 : UpperSpace α) :
    ℕ → UpperSpace α × LowerSpace ι β
  | 0 => (y0, h0)
  | k + 1 =>
      let st := algoOuterState P D αstep βstep h0 y0 k
      let hkD := innerH P (αstep k) st.1 st.2 D
      let RkD := innerR P (αstep k) st.1 st.2 D
      let ghat := hyperGrad P st.1 hkD RkD
      (Optimization.metricProj P.C (st.1 - βstep k • ghat), hkD)

/-- Upper-level iterate `y^k` of Algorithm 1. -/
noncomputable def algoY (P : ProblemData ι β α) (D : ℕ)
    (αstep βstep : ℕ → ℝ) (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) :
    UpperSpace α :=
  (algoOuterState P D αstep βstep h0 y0 k).1

/-- Warm-started initial lower-level iterate `h^{k,0}` of Algorithm 1. -/
noncomputable def algoH0 (P : ProblemData ι β α) (D : ℕ)
    (αstep βstep : ℕ → ℝ) (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) :
    LowerSpace ι β :=
  (algoOuterState P D αstep βstep h0 y0 k).2

/-- Lower-level iterate `h^{k,t}` of Algorithm 1. -/
noncomputable def algoH (P : ProblemData ι β α) (D : ℕ)
    (αstep βstep : ℕ → ℝ) (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k t : ℕ) :
    LowerSpace ι β :=
  innerH P (αstep k) (algoY P D αstep βstep h0 y0 k) (algoH0 P D αstep βstep h0 y0 k) t

/-- Iterative-differentiation Jacobian `R_{k,t}` of Algorithm 1. -/
noncomputable def algoR (P : ProblemData ι β α) (D : ℕ)
    (αstep βstep : ℕ → ℝ) (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k t : ℕ) :
    Matrix (Σ i, β i) α ℝ :=
  innerR P (αstep k) (algoY P D αstep βstep h0 y0 k) (algoH0 P D αstep βstep h0 y0 k) t

/-- Hypergradient estimate `∇̂F(y^k)` at outer iteration `k`. -/
noncomputable def algoGradHat (P : ProblemData ι β α) (D : ℕ)
    (αstep βstep : ℕ → ℝ) (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) :
    UpperSpace α :=
  hyperGrad P (algoY P D αstep βstep h0 y0 k)
    (algoH P D αstep βstep h0 y0 k D) (algoR P D αstep βstep h0 y0 k D)

@[simp] theorem algoY_zero (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) :
    algoY P D αstep βstep h0 y0 0 = y0 := (rfl)

@[simp] theorem algoH0_zero (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) :
    algoH0 P D αstep βstep h0 y0 0 = h0 := (rfl)

theorem algoH0_succ (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) :
    algoH0 P D αstep βstep h0 y0 (k + 1) = algoH P D αstep βstep h0 y0 k D := (rfl)

theorem algoY_succ (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) :
    algoY P D αstep βstep h0 y0 (k + 1) =
      Optimization.metricProj P.C
        (algoY P D αstep βstep h0 y0 k -
          βstep k • algoGradHat P D αstep βstep h0 y0 k) := (rfl)

theorem algoH_def (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k t : ℕ) :
    algoH P D αstep βstep h0 y0 k t =
      innerH P (αstep k) (algoY P D αstep βstep h0 y0 k)
        (algoH0 P D αstep βstep h0 y0 k) t := (rfl)

theorem algoR_def (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k t : ℕ) :
    algoR P D αstep βstep h0 y0 k t =
      innerR P (αstep k) (algoY P D αstep βstep h0 y0 k)
        (algoH0 P D αstep βstep h0 y0 k) t := (rfl)

theorem algoH_zero (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) :
    algoH P D αstep βstep h0 y0 k 0 = algoH0 P D αstep βstep h0 y0 k := (rfl)

theorem algoH_succ (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k t : ℕ) :
    algoH P D αstep βstep h0 y0 k (t + 1) =
      pmdStep P (αstep k) (algoY P D αstep βstep h0 y0 k)
        (algoH P D αstep βstep h0 y0 k t) := (rfl)

theorem algoR_zero (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) :
    algoR P D αstep βstep h0 y0 k 0 = 0 := (rfl)

theorem algoR_succ (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k t : ℕ) :
    algoR P D αstep βstep h0 y0 k (t + 1) =
      jacStep P (αstep k) (algoH P D αstep βstep h0 y0 k t)
        (algoH P D αstep βstep h0 y0 k (t + 1)) (algoY P D αstep βstep h0 y0 k)
        (algoR P D αstep βstep h0 y0 k t) := (rfl)

theorem algoGradHat_def (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) :
    algoGradHat P D αstep βstep h0 y0 k =
      hyperGrad P (algoY P D αstep βstep h0 y0 k)
        (algoH P D αstep βstep h0 y0 k D) (algoR P D αstep βstep h0 y0 k D) := (rfl)

theorem algoY_mem_C (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) {y0 : UpperSpace α} (hy0 : y0 ∈ P.C) (k : ℕ) :
    algoY P D αstep βstep h0 y0 k ∈ P.C := by
  cases k with
  | zero => simpa using hy0
  | succ k' =>
      rw [algoY_succ]
      exact Optimization.metricProj_mem P.hC_nonempty P.hC_closed P.hC_convex _

/-- Lipschitz constant `L_g^η = L_g + η / ν^{min}` of `∇_h g^η` on `ℋ̃` (Lemma 2). -/
noncomputable def ProblemData.LgEta (P : ProblemData ι β α) : ℝ :=
  P.Lg + P.η / nuMin ι β P.Ωg P.η

theorem ProblemData.LgEta_def (P : ProblemData ι β α) :
    P.LgEta = P.Lg + P.η / nuMin ι β P.Ωg P.η := (rfl)

/-- Step-size bound `α̃ = 1 / L_g^η` from Lemma 3 (`lemma:ConvgRate-Soln`). -/
noncomputable def ProblemData.tildeAlpha (P : ProblemData ι β α) : ℝ :=
  1 / P.LgEta

theorem ProblemData.tildeAlpha_def (P : ProblemData ι β α) :
    P.tildeAlpha = 1 / P.LgEta := (rfl)

/-- Lower-level step-size bound `ᾱ = min(α̃, 1 / (2 L_g² / η + 2 η))`
(Section 5.1, Remarks 1 and 6). -/
noncomputable def ProblemData.barAlpha (P : ProblemData ι β α) : ℝ :=
  min P.tildeAlpha (1 / (2 * P.Lg ^ 2 / P.η + 2 * P.η))

theorem ProblemData.barAlpha_def (P : ProblemData ι β α) :
    P.barAlpha = min P.tildeAlpha (1 / (2 * P.Lg ^ 2 / P.η + 2 * P.η)) := (rfl)

theorem ProblemData.tildeAlpha_pos (P : ProblemData ι β α) : 0 < P.tildeAlpha := by
  rw [ProblemData.tildeAlpha_def, ProblemData.LgEta_def]
  have h1 : 0 < P.η / nuMin ι β P.Ωg P.η := div_pos P.hη_pos (nuMin_pos ι β)
  have h2 : 0 < P.Lg + P.η / nuMin ι β P.Ωg P.η := add_pos_of_nonneg_of_pos P.hLg_nonneg h1
  exact div_pos one_pos h2

theorem ProblemData.barAlpha_pos (P : ProblemData ι β α) : 0 < P.barAlpha := by
  rw [ProblemData.barAlpha_def]
  refine lt_min P.tildeAlpha_pos (div_pos one_pos ?_)
  have h1 : 0 ≤ 2 * P.Lg ^ 2 / P.η :=
    div_nonneg (mul_nonneg two_pos.le (sq_nonneg P.Lg)) P.hη_pos.le
  have h2 : 0 < 2 * P.η := mul_pos two_pos P.hη_pos
  linarith

theorem ProblemData.tildeAlpha_lt_inv_eta (P : ProblemData ι β α) :
    P.tildeAlpha < 1 / P.η := by
  rw [ProblemData.tildeAlpha_def, ProblemData.LgEta_def]
  refine div_lt_div_of_pos_left one_pos P.hη_pos ?_
  have hnu : nuMin ι β P.Ωg P.η < 1 := nuMin_lt_one ι β P.hΩg_pos P.hη_pos
  have hdiv : P.η < P.η / nuMin ι β P.Ωg P.η :=
    (lt_div_iff₀ (nuMin_pos ι β)).mpr (by simpa using mul_lt_mul_of_pos_left hnu P.hη_pos)
  linarith [P.hLg_nonneg]

theorem ProblemData.barAlpha_lt_inv_eta (P : ProblemData ι β α) :
    P.barAlpha < 1 / P.η :=
  lt_of_le_of_lt (min_le_left _ _) P.tildeAlpha_lt_inv_eta

theorem ProblemData.barAlpha_le_inv_Lg_add_eta (P : ProblemData ι β α) :
    P.barAlpha ≤ 1 / (P.Lg + P.η) := by
  refine le_trans (min_le_left _ _) ?_
  rw [ProblemData.tildeAlpha_def, ProblemData.LgEta_def]
  refine div_le_div_of_nonneg_left one_pos.le (add_pos_of_nonneg_of_pos P.hLg_nonneg P.hη_pos) ?_
  have hnu : nuMin ι β P.Ωg P.η < 1 := nuMin_lt_one ι β P.hΩg_pos P.hη_pos
  have hdiv : P.η < P.η / nuMin ι β P.Ωg P.η :=
    (lt_div_iff₀ (nuMin_pos ι β)).mpr (by simpa using mul_lt_mul_of_pos_left hnu P.hη_pos)
  linarith

/-- Uniform Jacobian norm bound `C₀ = 4 Λ_g^{yh} / (η √ν^{min})` from Lemma 5. -/
noncomputable def ProblemData.C0Const (P : ProblemData ι β α) : ℝ :=
  4 * P.Λgyh / (P.η * Real.sqrt (nuMin ι β P.Ωg P.η))

theorem ProblemData.C0Const_def (P : ProblemData ι β α) :
    P.C0Const = 4 * P.Λgyh / (P.η * Real.sqrt (nuMin ι β P.Ωg P.η)) := (rfl)

theorem ProblemData.C0Const_pos (P : ProblemData ι β α) : 0 < P.C0Const := by
  rw [ProblemData.C0Const_def]
  exact div_pos (mul_pos (by norm_num) P.hΛgyh_pos)
    (mul_pos P.hη_pos (Real.sqrt_pos.mpr (nuMin_pos ι β)))

/-- Lower-level solution error `ε_h^{k,t} = D̄_KL(h^{k,*}, h^{k,t})` (Section 5.1). -/
noncomputable def errH (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k t : ℕ) : ℝ :=
  klDivProd (hStar P (algoY P D αstep βstep h0 y0 k)) (algoH P D αstep βstep h0 y0 k t)

theorem errH_def (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k t : ℕ) :
    errH P D αstep βstep h0 y0 k t =
      klDivProd (hStar P (algoY P D αstep βstep h0 y0 k))
        (algoH P D αstep βstep h0 y0 k t) := (rfl)

/-- Jacobian error `ε_R^{k,t} = ‖R_{k,t} - R_{k,*}‖²` in spectral norm (Section 5.1). -/
noncomputable def errR (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k t : ℕ) : ℝ :=
  Matrix.spectralNorm
    (algoR P D αstep βstep h0 y0 k t -
      Matrix.of (fun (p : Σ i, β i) (a : α) ↦
        (fderiv ℝ (hStar P) (algoY P D αstep βstep h0 y0 k)
          (EuclideanSpace.single a 1)).ofLp p)) ^ 2

theorem errR_def (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k t : ℕ) :
    errR P D αstep βstep h0 y0 k t =
      Matrix.spectralNorm
        (algoR P D αstep βstep h0 y0 k t -
          Matrix.of (fun (p : Σ i, β i) (a : α) ↦
            (fderiv ℝ (hStar P) (algoY P D αstep βstep h0 y0 k)
              (EuclideanSpace.single a 1)).ofLp p)) ^ 2 := (rfl)

end DynamicsAndAlgorithm

end Papers.arxiv_2306_14235
