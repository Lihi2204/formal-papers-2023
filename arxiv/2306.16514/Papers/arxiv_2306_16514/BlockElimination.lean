module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Paulina Sepulveda-Salas, Maciej
   Paszyński, "Solver algorithm for stabilized space-time formulation of advection-dominated
   diffusion problem", arXiv:2306.16514, https://arxiv.org/abs/2306.16514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.FiniteElement.AdaptiveMarking
public import Papers.arxiv_2306_16514.Defs

/-!
# Block Gaussian Elimination, Uzawa Reduction, GMRES & Adaptive Marking

Formalizes Section 5 (5×5 block system permutation, 10-step block Gaussian elimination,
2×2 Uzawa saddle-point reduction, symmetric positive definiteness of `Zᵀ S⁻¹ Z`, and
Algorithm 1 GMRES solver) and Section 7 (adaptive finite element Dörfler marking with
`θ = 0.5` driven by the least-squares functional `J(σ̲_h, φ_h)`) of `arXiv:2306.16514`.
-/

@[expose] public section

namespace Papers.arxiv_2306_16514

open scoped InnerProductSpace Matrix
open MeasureTheory TopologicalSpace TauCeti

/-! ### 1. 5×5 Block Matrix Formulation & Permutation (Section 5, L487–535) -/

section FiveBlockSystem

variable {N n : ℕ}

/-- Unpermuted 5×5 discrete block matrix from `\eqref{eq:constraint-problem}` (Section 4 L487–493)
ordered by unknowns `(φ^h, σ_*^h, σ_x^h, σ_y^h, λ^h)` on
`(Fin n ⊕ Fin N) ⊕ ((Fin N ⊕ Fin N) ⊕ Fin N)`.
Uses `-M_{φσ}` in row 1 (size `n × N`) and `-M_{φσ}ᵀ` in row 2 (size `N × n`) so that the
matrix is symmetric in its `(1..4)` subblock and permutes to L522–528. -/
def unpermutedFiveBlockMatrix
    (M A_t A_x A_y : Matrix (Fin N) (Fin N) ℝ)
    (M_phi K : Matrix (Fin n) (Fin n) ℝ)
    (M_phi_sigma : Matrix (Fin n) (Fin N) ℝ)
    (L_x L_y : Matrix (Fin N) (Fin n) ℝ) :
    Matrix ((Fin n ⊕ Fin N) ⊕ ((Fin N ⊕ Fin N) ⊕ Fin N))
      ((Fin n ⊕ Fin N) ⊕ ((Fin N ⊕ Fin N) ⊕ Fin N)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (M_phi + K) (-M_phi_sigma) (-M_phi_sigmaᵀ) M)
    (Matrix.fromCols (Matrix.fromCols (Matrix.fromRows (-L_xᵀ) (0 : Matrix (Fin N) (Fin N) ℝ))
      (Matrix.fromRows (-L_yᵀ) (0 : Matrix (Fin N) (Fin N) ℝ)))
      (Matrix.fromRows (0 : Matrix (Fin n) (Fin N) ℝ) A_tᵀ))
    (Matrix.fromRows (Matrix.fromRows (Matrix.fromCols (-L_x) (0 : Matrix (Fin N) (Fin N) ℝ))
      (Matrix.fromCols (-L_y) (0 : Matrix (Fin N) (Fin N) ℝ)))
      (Matrix.fromCols (0 : Matrix (Fin N) (Fin n) ℝ) A_t))
    (Matrix.fromBlocks3 M 0 A_xᵀ 0 M A_yᵀ A_x A_y 0)

/-- Permuted 5×5 discrete block matrix from Section 5 (L522–528) ordered by
`(σ_*, σ_x, σ_y, λ, φ)` on `(((Fin N ⊕ Fin N) ⊕ Fin N) ⊕ Fin N) ⊕ Fin n`. -/
def permutedFiveBlockMatrix
    (M A_t A_x A_y : Matrix (Fin N) (Fin N) ℝ)
    (M_phi K : Matrix (Fin n) (Fin n) ℝ)
    (M_phi_sigma : Matrix (Fin n) (Fin N) ℝ)
    (L_x L_y : Matrix (Fin N) (Fin n) ℝ) :
    Matrix ((((Fin N ⊕ Fin N) ⊕ Fin N) ⊕ Fin N) ⊕ Fin n)
      ((((Fin N ⊕ Fin N) ⊕ Fin N) ⊕ Fin N) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks
      (Matrix.fromBlocks3 M 0 0 0 M 0 0 0 M)
      (Matrix.fromRows (Matrix.fromRows A_tᵀ A_xᵀ) A_yᵀ)
      (Matrix.fromCols (Matrix.fromCols A_t A_x) A_y)
      0)
    (Matrix.fromRows
      (Matrix.fromRows (Matrix.fromRows (-M_phi_sigmaᵀ) (-L_x)) (-L_y))
      0)
    (Matrix.fromCols
      (Matrix.fromCols (Matrix.fromCols (-M_phi_sigma) (-L_xᵀ)) (-L_yᵀ))
      0)
    (M_phi + K)

/-- Predicate stating that `(σ_*, σ_x, σ_y, λ, φ)` solves the permuted 5×5 block system
(Section 5, L522–535) with right-hand side `[0, 0, 0, f, 0]ᵀ`. -/
def SolvesPermutedFiveBlockSystem
    (M A_t A_x A_y : Matrix (Fin N) (Fin N) ℝ)
    (M_phi K : Matrix (Fin n) (Fin n) ℝ)
    (M_phi_sigma : Matrix (Fin n) (Fin N) ℝ)
    (L_x L_y : Matrix (Fin N) (Fin n) ℝ)
    (f : Fin N → ℝ)
    (σ_star σ_x σ_y lam : Fin N → ℝ) (φ : Fin n → ℝ) : Prop :=
  permutedFiveBlockMatrix M A_t A_x A_y M_phi K M_phi_sigma L_x L_y *ᵥ
      Sum.elim (Sum.elim (Matrix.vec3 σ_star σ_x σ_y) lam) φ =
    Sum.elim (Sum.elim (Matrix.vec3 (0 : Fin N → ℝ) 0 0) f) (0 : Fin n → ℝ)

private theorem sum_elim_eq_iff {α β γ : Type*} {x₁ x₂ : α → γ} {y₁ y₂ : β → γ} :
    Sum.elim x₁ y₁ = Sum.elim x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨funext fun a ↦ by simpa using congr_fun h (.inl a),
           funext fun b ↦ by simpa using congr_fun h (.inr b)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem vec3_comp_inl_inl {n m l α : Type*} (x : n → α) (y : m → α) (z : l → α) :
    (Matrix.vec3 x y z ∘ Sum.inl) ∘ Sum.inl = x :=
  funext fun i ↦ Matrix.vec3_inl_inl x y z i

private theorem vec3_comp_inl_inr {n m l α : Type*} (x : n → α) (y : m → α) (z : l → α) :
    (Matrix.vec3 x y z ∘ Sum.inl) ∘ Sum.inr = y :=
  funext fun i ↦ Matrix.vec3_inl_inr x y z i

private theorem vec3_comp_inr {n m l α : Type*} (x : n → α) (y : m → α) (z : l → α) :
    Matrix.vec3 x y z ∘ Sum.inr = z :=
  funext fun i ↦ Matrix.vec3_inr x y z i

/-- Componentwise expansion of `SolvesPermutedFiveBlockSystem` into the 5 block equations
of Section 5 (L522–535). -/
theorem solvesPermutedFiveBlockSystem_iff
    {M A_t A_x A_y : Matrix (Fin N) (Fin N) ℝ}
    {M_phi K : Matrix (Fin n) (Fin n) ℝ}
    {M_phi_sigma : Matrix (Fin n) (Fin N) ℝ}
    {L_x L_y : Matrix (Fin N) (Fin n) ℝ}
    {f : Fin N → ℝ}
    {σ_star σ_x σ_y lam : Fin N → ℝ} {φ : Fin n → ℝ} :
    SolvesPermutedFiveBlockSystem M A_t A_x A_y M_phi K M_phi_sigma L_x L_y f
        σ_star σ_x σ_y lam φ ↔
      (M *ᵥ σ_star + A_tᵀ *ᵥ lam - M_phi_sigmaᵀ *ᵥ φ = 0) ∧
      (M *ᵥ σ_x + A_xᵀ *ᵥ lam - L_x *ᵥ φ = 0) ∧
      (M *ᵥ σ_y + A_yᵀ *ᵥ lam - L_y *ᵥ φ = 0) ∧
      (A_t *ᵥ σ_star + A_x *ᵥ σ_x + A_y *ᵥ σ_y = f) ∧
      (-M_phi_sigma *ᵥ σ_star - L_xᵀ *ᵥ σ_x - L_yᵀ *ᵥ σ_y + (M_phi + K) *ᵥ φ = 0) := by
  unfold SolvesPermutedFiveBlockSystem permutedFiveBlockMatrix
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Matrix.fromBlocks3_mulVec_vec3]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, vec3_comp_inl_inl, vec3_comp_inl_inr,
    vec3_comp_inr, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec, Matrix.zero_mulVec,
    Matrix.neg_mulVec, zero_add, add_zero]
  rw [funext_iff]
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_,
            funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hi := h (.inl (.inl (.inl (.inl i))))
      simp only [Pi.add_apply, Sum.elim_inl, Matrix.vec3_inl_inl] at hi
      exact hi
    · have hi := h (.inl (.inl (.inl (.inr i))))
      simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Matrix.vec3_inl_inr] at hi
      exact hi
    · have hi := h (.inl (.inl (.inr i)))
      simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Matrix.vec3_inr] at hi
      exact hi
    · have hi := h (.inl (.inr i))
      simp only [Pi.add_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr, add_zero] at hi
      exact hi
    · have hi := h (.inr i)
      simp only [Pi.add_apply, Sum.elim_inr] at hi
      exact hi
  · rintro ⟨h1, h2, h3, h4, h5⟩ ((((i | i) | i) | i) | i)
    · simp only [Pi.add_apply, Sum.elim_inl, Matrix.vec3_inl_inl]
      exact congr_fun h1 i
    · simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Matrix.vec3_inl_inr]
      exact congr_fun h2 i
    · simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Matrix.vec3_inr]
      exact congr_fun h3 i
    · simp only [Pi.add_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr, add_zero]
      exact congr_fun h4 i
    · simp only [Pi.add_apply, Sum.elim_inr]
      exact congr_fun h5 i

/-- Equivalence between the unpermuted 5×5 block system (L487–500) and the permuted 5×5 block
system (L522–535). -/
theorem unpermutedFiveBlockSystem_iff_permuted
    {M A_t A_x A_y : Matrix (Fin N) (Fin N) ℝ}
    {M_phi K : Matrix (Fin n) (Fin n) ℝ}
    {M_phi_sigma : Matrix (Fin n) (Fin N) ℝ}
    {L_x L_y : Matrix (Fin N) (Fin n) ℝ}
    {f : Fin N → ℝ}
    {σ_star σ_x σ_y lam : Fin N → ℝ} {φ : Fin n → ℝ} :
    (unpermutedFiveBlockMatrix M A_t A_x A_y M_phi K M_phi_sigma L_x L_y *ᵥ
        Sum.elim (Sum.elim φ σ_star) (Matrix.vec3 σ_x σ_y lam) =
      Sum.elim (Sum.elim (0 : Fin n → ℝ) (0 : Fin N → ℝ))
        (Matrix.vec3 (0 : Fin N → ℝ) 0 f)) ↔
      SolvesPermutedFiveBlockSystem M A_t A_x A_y M_phi K M_phi_sigma L_x L_y f
        σ_star σ_x σ_y lam φ := by
  rw [solvesPermutedFiveBlockSystem_iff]
  unfold unpermutedFiveBlockMatrix
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Matrix.fromBlocks3_mulVec_vec3]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, vec3_comp_inl_inl, vec3_comp_inl_inr,
    vec3_comp_inr, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec, Matrix.zero_mulVec,
    Matrix.neg_mulVec, zero_add, add_zero]
  rw [funext_iff]
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_,
            funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hi := h (.inl (.inr i))
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
        Sum.elim_inl, Sum.elim_inr] at hi ⊢; linarith
    · have hi := h (.inr (.inl (.inl i)))
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
        Sum.elim_inl, Sum.elim_inr, Matrix.vec3_inl_inl] at hi ⊢; linarith
    · have hi := h (.inr (.inl (.inr i)))
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
        Sum.elim_inl, Sum.elim_inr, Matrix.vec3_inl_inr] at hi ⊢; linarith
    · have hi := h (.inr (.inr i))
      simp only [Pi.add_apply, Sum.elim_inr, Matrix.vec3_inr] at hi ⊢; linarith
    · have hi := h (.inl (.inl i))
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
        Sum.elim_inl] at hi ⊢; linarith
  · rintro ⟨h1, h2, h3, h4, h5⟩ ((i | i) | ((i | i) | i))
    · have hi := congr_fun h5 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
        Sum.elim_inl] at hi ⊢; linarith
    · have hi := congr_fun h1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
        Sum.elim_inl, Sum.elim_inr] at hi ⊢; linarith
    · have hi := congr_fun h2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
        Sum.elim_inl, Sum.elim_inr, Matrix.vec3_inl_inl] at hi ⊢; linarith
    · have hi := congr_fun h3 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
        Sum.elim_inl, Sum.elim_inr, Matrix.vec3_inl_inr] at hi ⊢; linarith
    · have hi := congr_fun h4 i
      simp only [Pi.add_apply, Sum.elim_inr, Matrix.vec3_inr] at hi ⊢; linarith

end FiveBlockSystem

/-! ### 2. 10-Step Block Gaussian Elimination & 2×2 Uzawa System (Section 5, L540–1024) -/

section BlockGaussianElimination

variable {N n : ℕ}

/-- The coupling matrix `Z = A_t M⁻¹ M_{φσ}ᵀ + A_x M⁻¹ L_x + A_y M⁻¹ L_y ∈ ℝ^{N × n}`
defined in Section 5 (L1005–1007). -/
noncomputable def uzawaCouplingZ
    (M A_t A_x A_y : Matrix (Fin N) (Fin N) ℝ)
    (M_phi_sigma : Matrix (Fin n) (Fin N) ℝ)
    (L_x L_y : Matrix (Fin N) (Fin n) ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  A_t * M⁻¹ * M_phi_sigmaᵀ + A_x * M⁻¹ * L_x + A_y * M⁻¹ * L_y

theorem uzawaCouplingZ_def
    (M A_t A_x A_y : Matrix (Fin N) (Fin N) ℝ)
    (M_phi_sigma : Matrix (Fin n) (Fin N) ℝ)
    (L_x L_y : Matrix (Fin N) (Fin n) ℝ) :
    uzawaCouplingZ M A_t A_x A_y M_phi_sigma L_x L_y =
      A_t * M⁻¹ * M_phi_sigmaᵀ + A_x * M⁻¹ * L_x + A_y * M⁻¹ * L_y := by
  rfl

/-- Transpose identity `Zᵀ = L_yᵀ M⁻¹ A_yᵀ + L_xᵀ M⁻¹ A_xᵀ + M_{φσ} M⁻¹ A_tᵀ` for symmetric `M`,
matching the `(5, 4)` block after Step 10 of Section 5 (L971–973, L991–993, L1012). -/
theorem uzawaCouplingZ_transpose
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (A_t A_x A_y : Matrix (Fin N) (Fin N) ℝ)
    (M_phi_sigma : Matrix (Fin n) (Fin N) ℝ)
    (L_x L_y : Matrix (Fin N) (Fin n) ℝ) :
    (uzawaCouplingZ M A_t A_x A_y M_phi_sigma L_x L_y)ᵀ =
      L_yᵀ * M⁻¹ * A_yᵀ + L_xᵀ * M⁻¹ * A_xᵀ + M_phi_sigma * M⁻¹ * A_tᵀ := by
  have hMinv : M⁻¹ᵀ = M⁻¹ := by
    have h1 := Matrix.transpose_nonsing_inv M
    rw [hM.eq] at h1
    exact h1
  rw [uzawaCouplingZ_def, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hMinv, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  abel

/-- The 2×2 Uzawa saddle-point matrix `[-S, Z; Zᵀ, 0]` from Section 5 (L1010–1013). -/
def uzawaSystemMatrix (S : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin n) ℝ) : Matrix (Fin N ⊕ Fin n) (Fin N ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (-S) Z Zᵀ 0

theorem uzawaSystemMatrix_def (S : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin n) ℝ) :
    uzawaSystemMatrix S Z = Matrix.fromBlocks (-S) Z Zᵀ 0 := by
  rfl

/-- Predicate stating that `(λ, φ)` solves the 2×2 Uzawa system `[-S, Z; Zᵀ, 0] [λ; φ] = [f; 0]`
(Section 5, L1009–1021). -/
def SolvesUzawaSystem (S : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin n) ℝ) (f : Fin N → ℝ)
    (lam : Fin N → ℝ) (φ : Fin n → ℝ) : Prop :=
  uzawaSystemMatrix S Z *ᵥ Sum.elim lam φ = Sum.elim f (0 : Fin n → ℝ)

/-- Componentwise equations `-S λ + Z φ = f` and `Zᵀ λ = 0` for `SolvesUzawaSystem`. -/
theorem solvesUzawaSystem_iff {S : Matrix (Fin N) (Fin N) ℝ}
    {Z : Matrix (Fin N) (Fin n) ℝ} {f : Fin N → ℝ}
    {lam : Fin N → ℝ} {φ : Fin n → ℝ} :
    SolvesUzawaSystem S Z f lam φ ↔
      (-S *ᵥ lam + Z *ᵥ φ = f) ∧ (Zᵀ *ᵥ lam = 0) := by
  unfold SolvesUzawaSystem uzawaSystemMatrix
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, sum_elim_eq_iff]

/-- **Section 5, Steps 1–10 (L540–982)**:
Given an invertible mass matrix `M` (`IsUnit M`) and the three discrete operator identities
1. `K = L_xᵀ M⁻¹ L_x + L_yᵀ M⁻¹ L_y` (L725 / L791),
2. `S = A_x M⁻¹ A_xᵀ + A_y M⁻¹ A_yᵀ + A_t M⁻¹ A_tᵀ` (L817–818),
3. `M_{φσ} M⁻¹ M_{φσ}ᵀ = M_φ` (L901 / L960),
the 10-step block Gaussian elimination reduces the 5×5 block system
(`SolvesPermutedFiveBlockSystem`) equivalently to the 2×2 Uzawa saddle-point system
(`SolvesUzawaSystem`) for `(λ, φ)` together with the explicit back-substitution formulas
for `(σ_*, σ_x, σ_y)`:
- `σ_* = -M⁻¹ A_tᵀ λ + M⁻¹ M_{φσ}ᵀ φ`
- `σ_x = -M⁻¹ A_xᵀ λ + M⁻¹ L_x φ`
- `σ_y = -M⁻¹ A_yᵀ λ + M⁻¹ L_y φ`. -/
theorem solvesPermutedFiveBlockSystem_iff_uzawa
    {M A_t A_x A_y S : Matrix (Fin N) (Fin N) ℝ}
    {M_phi K : Matrix (Fin n) (Fin n) ℝ}
    {M_phi_sigma : Matrix (Fin n) (Fin N) ℝ}
    {L_x L_y : Matrix (Fin N) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_unit : IsUnit M)
    (hK : K = L_xᵀ * M⁻¹ * L_x + L_yᵀ * M⁻¹ * L_y)
    (hS : S = A_x * M⁻¹ * A_xᵀ + A_y * M⁻¹ * A_yᵀ + A_t * M⁻¹ * A_tᵀ)
    (hMphi : M_phi_sigma * M⁻¹ * M_phi_sigmaᵀ = M_phi)
    (f : Fin N → ℝ)
    (σ_star σ_x σ_y lam : Fin N → ℝ) (φ : Fin n → ℝ) :
    SolvesPermutedFiveBlockSystem M A_t A_x A_y M_phi K M_phi_sigma L_x L_y f
        σ_star σ_x σ_y lam φ ↔
      (σ_star = -(M⁻¹ * A_tᵀ) *ᵥ lam + (M⁻¹ * M_phi_sigmaᵀ) *ᵥ φ) ∧
      (σ_x = -(M⁻¹ * A_xᵀ) *ᵥ lam + (M⁻¹ * L_x) *ᵥ φ) ∧
      (σ_y = -(M⁻¹ * A_yᵀ) *ᵥ lam + (M⁻¹ * L_y) *ᵥ φ) ∧
      SolvesUzawaSystem S (uzawaCouplingZ M A_t A_x A_y M_phi_sigma L_x L_y) f lam φ := by
  rw [solvesPermutedFiveBlockSystem_iff, solvesUzawaSystem_iff]
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMdet
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMdet
  have hMMinv_v : ∀ w : Fin N → ℝ, M *ᵥ (M⁻¹ *ᵥ w) = w := fun w ↦ by
    rw [Matrix.mulVec_mulVec, hMMinv, Matrix.one_mulVec]
  have row1_iff :
      (M *ᵥ σ_star + A_tᵀ *ᵥ lam - M_phi_sigmaᵀ *ᵥ φ = 0) ↔
        (σ_star = -(M⁻¹ * A_tᵀ) *ᵥ lam + (M⁻¹ * M_phi_sigmaᵀ) *ᵥ φ) := by
    constructor
    · intro h1
      have h1' : M *ᵥ σ_star = -(A_tᵀ *ᵥ lam) + M_phi_sigmaᵀ *ᵥ φ := by
        ext i; have hi := congr_fun h1 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
      calc
        σ_star = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ σ_star := (Matrix.one_mulVec σ_star).symm
        _ = (M⁻¹ * M) *ᵥ σ_star := by rw [hMinvM]
        _ = M⁻¹ *ᵥ (M *ᵥ σ_star) := by rw [← Matrix.mulVec_mulVec]
        _ = M⁻¹ *ᵥ (-(A_tᵀ *ᵥ lam) + M_phi_sigmaᵀ *ᵥ φ) := by rw [h1']
        _ = -(M⁻¹ * A_tᵀ) *ᵥ lam + (M⁻¹ * M_phi_sigmaᵀ) *ᵥ φ := by
          rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.neg_mulVec,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    · intro h1
      rw [h1, Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_neg,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMMinv_v, hMMinv_v]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]; ring
  have row2_iff :
      (M *ᵥ σ_x + A_xᵀ *ᵥ lam - L_x *ᵥ φ = 0) ↔
        (σ_x = -(M⁻¹ * A_xᵀ) *ᵥ lam + (M⁻¹ * L_x) *ᵥ φ) := by
    constructor
    · intro h2
      have h2' : M *ᵥ σ_x = -(A_xᵀ *ᵥ lam) + L_x *ᵥ φ := by
        ext i; have hi := congr_fun h2 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
      calc
        σ_x = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ σ_x := (Matrix.one_mulVec σ_x).symm
        _ = (M⁻¹ * M) *ᵥ σ_x := by rw [hMinvM]
        _ = M⁻¹ *ᵥ (M *ᵥ σ_x) := by rw [← Matrix.mulVec_mulVec]
        _ = M⁻¹ *ᵥ (-(A_xᵀ *ᵥ lam) + L_x *ᵥ φ) := by rw [h2']
        _ = -(M⁻¹ * A_xᵀ) *ᵥ lam + (M⁻¹ * L_x) *ᵥ φ := by
          rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.neg_mulVec,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    · intro h2
      rw [h2, Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_neg,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMMinv_v, hMMinv_v]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]; ring
  have row3_iff :
      (M *ᵥ σ_y + A_yᵀ *ᵥ lam - L_y *ᵥ φ = 0) ↔
        (σ_y = -(M⁻¹ * A_yᵀ) *ᵥ lam + (M⁻¹ * L_y) *ᵥ φ) := by
    constructor
    · intro h3
      have h3' : M *ᵥ σ_y = -(A_yᵀ *ᵥ lam) + L_y *ᵥ φ := by
        ext i; have hi := congr_fun h3 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
      calc
        σ_y = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ σ_y := (Matrix.one_mulVec σ_y).symm
        _ = (M⁻¹ * M) *ᵥ σ_y := by rw [hMinvM]
        _ = M⁻¹ *ᵥ (M *ᵥ σ_y) := by rw [← Matrix.mulVec_mulVec]
        _ = M⁻¹ *ᵥ (-(A_yᵀ *ᵥ lam) + L_y *ᵥ φ) := by rw [h3']
        _ = -(M⁻¹ * A_yᵀ) *ᵥ lam + (M⁻¹ * L_y) *ᵥ φ := by
          rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.neg_mulVec,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    · intro h3
      rw [h3, Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_neg,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMMinv_v, hMMinv_v]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]; ring
  have subst_eqs :
      σ_star = -(M⁻¹ * A_tᵀ) *ᵥ lam + (M⁻¹ * M_phi_sigmaᵀ) *ᵥ φ →
      σ_x = -(M⁻¹ * A_xᵀ) *ᵥ lam + (M⁻¹ * L_x) *ᵥ φ →
      σ_y = -(M⁻¹ * A_yᵀ) *ᵥ lam + (M⁻¹ * L_y) *ᵥ φ →
      ((A_t *ᵥ σ_star + A_x *ᵥ σ_x + A_y *ᵥ σ_y = f) ∧
        (-M_phi_sigma *ᵥ σ_star - L_xᵀ *ᵥ σ_x - L_yᵀ *ᵥ σ_y + (M_phi + K) *ᵥ φ = 0) ↔
       (-S *ᵥ lam + uzawaCouplingZ M A_t A_x A_y M_phi_sigma L_x L_y *ᵥ φ = f) ∧
        ((uzawaCouplingZ M A_t A_x A_y M_phi_sigma L_x L_y)ᵀ *ᵥ lam = 0)) := by
    intro hσs hσx hσy
    have h4_eq :
        A_t *ᵥ σ_star + A_x *ᵥ σ_x + A_y *ᵥ σ_y =
          -S *ᵥ lam + uzawaCouplingZ M A_t A_x A_y M_phi_sigma L_x L_y *ᵥ φ := by
      rw [hσs, hσx, hσy, hS, uzawaCouplingZ_def]
      simp only [Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_neg,
        ← Matrix.mulVec_mulVec, Matrix.add_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    have h5_eq :
        -M_phi_sigma *ᵥ σ_star - L_xᵀ *ᵥ σ_x - L_yᵀ *ᵥ σ_y + (M_phi + K) *ᵥ φ =
          (uzawaCouplingZ M A_t A_x A_y M_phi_sigma L_x L_y)ᵀ *ᵥ lam := by
      rw [hσs, hσx, hσy, hK, ← hMphi, uzawaCouplingZ_transpose hM_symm]
      simp only [Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_neg,
        ← Matrix.mulVec_mulVec, Matrix.add_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    rw [h4_eq, h5_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hσs := row1_iff.mp h1
    have hσx := row2_iff.mp h2
    have hσy := row3_iff.mp h3
    exact ⟨hσs, hσx, hσy, (subst_eqs hσs hσx hσy).mp ⟨h4, h5⟩⟩
  · rintro ⟨hσs, hσx, hσy, h45⟩
    obtain ⟨h4, h5⟩ := (subst_eqs hσs hσx hσy).mpr h45
    exact ⟨row1_iff.mpr hσs, row2_iff.mpr hσx, row3_iff.mpr hσy, h4, h5⟩

/-- Schur-complement equivalence for the 2×2 Uzawa system when `S` is invertible (`IsUnit S`,
Section 5 L1341): `(λ, φ)` solves `[-S, Z; Zᵀ, 0] [λ; φ] = [f; 0]` iff
`(Zᵀ S⁻¹ Z) φ = Zᵀ S⁻¹ f` and `λ = S⁻¹ (Z φ - f)`. -/
theorem solvesUzawaSystem_iff_schur
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : IsUnit S)
    (Z : Matrix (Fin N) (Fin n) ℝ) (f : Fin N → ℝ)
    (lam : Fin N → ℝ) (φ : Fin n → ℝ) :
    SolvesUzawaSystem S Z f lam φ ↔
      (lam = S⁻¹ *ᵥ (Z *ᵥ φ - f)) ∧
      ((Zᵀ * S⁻¹ * Z) *ᵥ φ = Zᵀ *ᵥ (S⁻¹ *ᵥ f)) := by
  rw [solvesUzawaSystem_iff]
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hSSinv_v : ∀ w : Fin N → ℝ, S *ᵥ (S⁻¹ *ᵥ w) = w := fun w ↦ by
    rw [Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec]
  have eq1_iff : (-S *ᵥ lam + Z *ᵥ φ = f) ↔ (lam = S⁻¹ *ᵥ (Z *ᵥ φ - f)) := by
    constructor
    · intro h1
      have h1' : S *ᵥ lam = Z *ᵥ φ - f := by
        ext i; have hi := congr_fun h1 i
        simp only [Pi.add_apply, Pi.sub_apply, Matrix.neg_mulVec, Pi.neg_apply] at hi ⊢
        linarith
      calc
        lam = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ lam := (Matrix.one_mulVec lam).symm
        _ = (S⁻¹ * S) *ᵥ lam := by rw [hSinvS]
        _ = S⁻¹ *ᵥ (S *ᵥ lam) := by rw [← Matrix.mulVec_mulVec]
        _ = S⁻¹ *ᵥ (Z *ᵥ φ - f) := by rw [h1']
    · intro hlam
      rw [hlam, Matrix.neg_mulVec, hSSinv_v]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  constructor
  · rintro ⟨h1, h2⟩
    have hlam := eq1_iff.mp h1
    refine ⟨hlam, ?_⟩
    rw [hlam, Matrix.mulVec_sub, Matrix.mulVec_sub] at h2
    have h2' : Zᵀ *ᵥ (S⁻¹ *ᵥ (Z *ᵥ φ)) = Zᵀ *ᵥ (S⁻¹ *ᵥ f) := sub_eq_zero.mp h2
    simpa only [← Matrix.mulVec_mulVec, Matrix.mul_assoc] using h2'
  · rintro ⟨hlam, hschur⟩
    refine ⟨eq1_iff.mpr hlam, ?_⟩
    rw [hlam, Matrix.mulVec_sub, Matrix.mulVec_sub]
    simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc] at hschur ⊢
    rw [hschur, sub_self]

end BlockGaussianElimination

/-! ### 3. SPD of `Zᵀ S⁻¹ Z` & Counterexample for `Z S⁻¹ Zᵀ` (Section 5 L1023 & Section 8 L1358) -/

section UzawaSPD

variable {N n : ℕ}

/-- **Symmetric positive definiteness of the Uzawa Schur complement `Zᵀ S⁻¹ Z`**
(correcting the transpose order in Section 5 L1023 and Section 8 L1358–1362):
whenever `S` is symmetric positive definite (`S.PosDef`, corresponding to fixing homogeneous
boundary conditions on `S` as noted in Section 8 L1341) and `Z` has full column rank
(`Zᵀ.HasFullRowRank`), `Zᵀ S⁻¹ Z` is symmetric positive definite. -/
theorem posDef_uzawaSchurComplement
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    {Z : Matrix (Fin N) (Fin n) ℝ} (hZ : Zᵀ.HasFullRowRank) :
    (Zᵀ * S⁻¹ * Z).PosDef := by
  simpa only [Matrix.transpose_transpose] using hZ.posDef_mul_inv_mul_transpose hS

/-- Invertibility of `Zᵀ S⁻¹ Z` under `S.PosDef` and `Zᵀ.HasFullRowRank`. -/
theorem isUnit_uzawaSchurComplement
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    {Z : Matrix (Fin N) (Fin n) ℝ} (hZ : Zᵀ.HasFullRowRank) :
    IsUnit (Zᵀ * S⁻¹ * Z) :=
  (posDef_uzawaSchurComplement hS hZ).isUnit

/-- Existence and uniqueness of the solution `(λ, φ)` to the 2×2 Uzawa system
`[-S, Z; Zᵀ, 0] [λ; φ] = [f; 0]` when `S.PosDef` and `Zᵀ.HasFullRowRank`. -/
theorem existsUnique_solvesUzawaSystem
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    {Z : Matrix (Fin N) (Fin n) ℝ} (hZ : Zᵀ.HasFullRowRank)
    (f : Fin N → ℝ) :
    ∃! p : (Fin N → ℝ) × (Fin n → ℝ), SolvesUzawaSystem S Z f p.1 p.2 := by
  have hSchurUnit := isUnit_uzawaSchurComplement hS hZ
  have hSchurDet : IsUnit (Zᵀ * S⁻¹ * Z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSchurUnit
  set A_schur : Matrix (Fin n) (Fin n) ℝ := Zᵀ * S⁻¹ * Z
  set rhs : Fin n → ℝ := Zᵀ *ᵥ (S⁻¹ *ᵥ f)
  set φ₀ : Fin n → ℝ := A_schur⁻¹ *ᵥ rhs
  set lam₀ : Fin N → ℝ := S⁻¹ *ᵥ (Z *ᵥ φ₀ - f)
  have hA_schur_v : ∀ w : Fin n → ℝ, A_schur *ᵥ (A_schur⁻¹ *ᵥ w) = w := fun w ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSchurDet, Matrix.one_mulVec]
  refine ⟨(lam₀, φ₀), ?_, ?_⟩
  · dsimp only
    rw [solvesUzawaSystem_iff_schur hS.isUnit]
    refine ⟨rfl, ?_⟩
    exact hA_schur_v rhs
  · rintro ⟨lam, φ⟩ hp
    dsimp only at hp
    rw [solvesUzawaSystem_iff_schur hS.isUnit] at hp
    rcases hp with ⟨hlam, hφ⟩
    have hφ_eq : φ = φ₀ := by
      calc
        φ = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ φ := (Matrix.one_mulVec φ).symm
        _ = (A_schur⁻¹ * A_schur) *ᵥ φ := by rw [Matrix.nonsing_inv_mul _ hSchurDet]
        _ = A_schur⁻¹ *ᵥ (A_schur *ᵥ φ) := by rw [← Matrix.mulVec_mulVec]
        _ = φ₀ := by rw [hφ]
    refine Prod.ext ?_ hφ_eq
    rw [hlam, hφ_eq]

/-- **Counterexample to the literal transpose order `Z S⁻¹ Zᵀ` printed at L1023 & L1358–1362**:
with `N = 2`, `n = 1`, `S = I₂` (SPD), `W = I₁` (SPD), and `Z = !![1; 0]` (full column rank:
`Zᵀ` has full row rank), the genuine Schur complement `Zᵀ S⁻¹ Z = !![1]` (`1 × 1`) is SPD,
whereas `Z W⁻¹ Zᵀ = !![1, 0; 0, 0]` (`2 × 2`) annihilates `[0, 1]ᵀ` and is NOT positive definite
(and `Z * S⁻¹ * Zᵀ` does not even conform in matrix dimensions when `N ≠ n`). -/
theorem exists_uzawaCoupling_not_posDef_mul_inv_mul_transpose :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (W : Matrix (Fin 1) (Fin 1) ℝ)
      (Z : Matrix (Fin 2) (Fin 1) ℝ),
      S.PosDef ∧ W.PosDef ∧ Zᵀ.HasFullRowRank ∧
      (Zᵀ * S⁻¹ * Z).PosDef ∧ ¬ (Z * W⁻¹ * Zᵀ).PosDef := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Z₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  refine ⟨S₀, W₀, Z₀, Matrix.PosDef.one, Matrix.PosDef.one, ?_, ?_, ?_⟩
  · rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective, Matrix.transpose_transpose]
    intro x y hxy
    have h0 : (Z₀ *ᵥ x) 0 = (Z₀ *ᵥ y) 0 := congr_fun hxy 0
    simp only [Z₀, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, one_mul] at h0
    ext i; fin_cases i; exact h0
  · have h1 : Z₀ᵀ * S₀⁻¹ * Z₀ = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [Z₀, S₀, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1]
    exact Matrix.PosDef.one
  · intro hbad
    have hdet : IsUnit (Z₀ * W₀⁻¹ * Z₀ᵀ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hbad.isUnit
    have hzero : (Z₀ * W₀⁻¹ * Z₀ᵀ) *ᵥ (![(0 : ℝ), 1]) = 0 := by
      ext i; fin_cases i <;>
        simp [Z₀, W₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv : (![(0 : ℝ), 1]) = 0 := by
      calc
        (![(0 : ℝ), 1]) = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (![(0 : ℝ), 1]) :=
          (Matrix.one_mulVec _).symm
        _ = ((Z₀ * W₀⁻¹ * Z₀ᵀ)⁻¹ * (Z₀ * W₀⁻¹ * Z₀ᵀ)) *ᵥ (![(0 : ℝ), 1]) := by
          rw [Matrix.nonsing_inv_mul _ hdet]
        _ = (Z₀ * W₀⁻¹ * Z₀ᵀ)⁻¹ *ᵥ ((Z₀ * W₀⁻¹ * Z₀ᵀ) *ᵥ (![(0 : ℝ), 1])) := by
          rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    have h1 := congr_fun hv 1
    simp at h1

end UzawaSPD

/-! ### 4. Algorithm 1 (`\label{Alg4}`): GMRES Solver for the Uzawa System (L1024–1053) -/

section UzawaGMRES

variable {N n : ℕ}

/-- The `k`-th GMRES iterate for the 2×2 Uzawa system `[-S, Z; Zᵀ, 0] x = [f; 0]` starting from
`x₀ : EuclideanSpace ℝ (Fin N ⊕ Fin n)`, realized via the canonical Arnoldi/GMRES operator
`Matrix.gmresIterate` (`PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES`). -/
noncomputable def uzawaGmresIterate
    (S : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin n) ℝ)
    (f : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N ⊕ Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin N ⊕ Fin n) :=
  (uzawaSystemMatrix S Z).gmresIterate (WithLp.toLp 2 (Sum.elim f 0)) x₀ k

theorem uzawaGmresIterate_zero
    (S : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin n) ℝ)
    (f : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N ⊕ Fin n)) :
    uzawaGmresIterate S Z f x₀ 0 = x₀ :=
  Matrix.gmresIterate_zero _ _ _

/-- **Algorithm 1 (`\label{Alg4}`), Line 9 subspace property**:
when the Uzawa matrix `A = [-S, Z; Zᵀ, 0]` is invertible, `x_k - x_0` lies in the `k`-th Krylov
subspace `K_k(A, r_0)` spanned by the Arnoldi basis `V_k = [v_1, ..., v_k]`. -/
theorem uzawaGmresIterate_sub_mem_krylov
    {S : Matrix (Fin N) (Fin N) ℝ} {Z : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsUnit (uzawaSystemMatrix S Z))
    (f : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N ⊕ Fin n)) (k : ℕ) :
    let A := uzawaSystemMatrix S Z
    let b : EuclideanSpace ℝ (Fin N ⊕ Fin n) := WithLp.toLp 2 (Sum.elim f 0)
    let r₀ := b - A.toEuclideanLin x₀
    uzawaGmresIterate S Z f x₀ k - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k :=
  Matrix.gmresIterate_sub_mem_krylovSubspace hA _ x₀ k

/-- **Algorithm 1 (`\label{Alg4}`), Line 9 least-squares residual optimality**:
`x_k` minimizes the Euclidean residual norm `‖b - A x‖₂` over all affine Krylov candidates
`x` with `x - x₀ ∈ K_k(A, r₀)` (equivalently `y_k` minimizes `‖β e_1 - Ĥ_k y‖₂`). -/
theorem uzawaGmresIterate_isLeast_residual
    {S : Matrix (Fin N) (Fin N) ℝ} {Z : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsUnit (uzawaSystemMatrix S Z))
    (f : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N ⊕ Fin n)) (k : ℕ) :
    let A := uzawaSystemMatrix S Z
    let b : EuclideanSpace ℝ (Fin N ⊕ Fin n) := WithLp.toLp 2 (Sum.elim f 0)
    let r₀ := b - A.toEuclideanLin x₀
    IsLeast
      {t : ℝ | ∃ x : EuclideanSpace ℝ (Fin N ⊕ Fin n),
        x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k ∧
        t = ‖b - A.toEuclideanLin x‖}
      ‖b - A.toEuclideanLin (uzawaGmresIterate S Z f x₀ k)‖ :=
  Matrix.isLeast_norm_sub_gmresIterate hA _ x₀ k

/-- **Finite termination of Algorithm 1 (`\label{Alg4}`)**:
for an invertible `2×2` Uzawa system of total dimension `N + n`, GMRES reaches exact zero
residual in at most `N + n` iterations. -/
theorem uzawaGmresIterate_exact_of_ge_dim
    {S : Matrix (Fin N) (Fin N) ℝ} {Z : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsUnit (uzawaSystemMatrix S Z))
    (f : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N ⊕ Fin n))
    {k : ℕ} (hk : N + n ≤ k) :
    let A := uzawaSystemMatrix S Z
    let b : EuclideanSpace ℝ (Fin N ⊕ Fin n) := WithLp.toLp 2 (Sum.elim f 0)
    b - A.toEuclideanLin (uzawaGmresIterate S Z f x₀ k) = 0 := by
  have hcard : Fintype.card (Fin N ⊕ Fin n) ≤ k := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    exact hk
  exact Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA _ x₀ hcard

end UzawaGMRES

/-! ### 5. Adaptive Finite Element Loop & Dörfler Marking (`θ = 0.5`, Section 7, L1125–1128) -/

section AdaptiveFEM

variable {α : Type*}

/-- Elementwise least-squares error indicator `η_K := √(2 * J_K)` induced by local element
contributions `J_K ≥ 0` to the global least-squares residual `J(σ̲_h, φ_h) = ∑_{K ∈ T} J_K`
(Section 7, L1127). -/
noncomputable def elementLeastSquaresIndicator (localJ : α → ℝ) (K : α) : ℝ :=
  Real.sqrt (2 * localJ K)

theorem elementLeastSquaresIndicator_def (localJ : α → ℝ) (K : α) :
    elementLeastSquaresIndicator localJ K = Real.sqrt (2 * localJ K) := by
  rfl

theorem elementLeastSquaresIndicator_nonneg (localJ : α → ℝ) (K : α) :
    0 ≤ elementLeastSquaresIndicator localJ K :=
  Real.sqrt_nonneg _

theorem elementLeastSquaresIndicator_sq {localJ : α → ℝ} {K : α} (hK : 0 ≤ localJ K) :
    (elementLeastSquaresIndicator localJ K) ^ 2 = 2 * localJ K :=
  Real.sq_sqrt (by linarith)

/-- Sum of squared element indicators equals `2 * J(σ̲_h, φ_h)` whenever `localJ` additively
decomposes `leastSquaresJ ε β σ_h φ_h` across the mesh `T`. -/
theorem sum_elementLeastSquaresIndicator_sq_eq
    {ΩT : Opens SpaceTimePoint} (ε : ℝ) (β : SpacePoint)
    (σ_h : HDivSpace ΩT) (φ_h : W1p volume ΩT 2)
    (T : Finset α) (localJ : α → ℝ)
    (hnonneg : ∀ K ∈ T, 0 ≤ localJ K)
    (hsum : ∑ K ∈ T, localJ K = leastSquaresJ ε β σ_h φ_h) :
    ∑ K ∈ T, (elementLeastSquaresIndicator localJ K) ^ 2 = 2 * leastSquaresJ ε β σ_h φ_h := by
  calc
    ∑ K ∈ T, (elementLeastSquaresIndicator localJ K) ^ 2
        = ∑ K ∈ T, (2 * localJ K) :=
          Finset.sum_congr rfl fun K hK ↦ elementLeastSquaresIndicator_sq (hnonneg K hK)
    _ = 2 * ∑ K ∈ T, localJ K := (Finset.mul_sum T localJ 2).symm
    _ = 2 * leastSquaresJ ε β σ_h φ_h := by rw [hsum]

/-- Section 7 Dörfler marking predicate (`\cite{st9}`, Dörfler 1996) with parameter `θ = 0.5`:
`M ⊆ T` and `(1 / 2) * ∑_{K ∈ T} η_K² ≤ ∑_{K ∈ M} η_K²`. -/
def IsPaperDorflerMarked (T M : Finset α) (η : α → ℝ) : Prop :=
  FiniteElement.IsDorflerMarked T M η (1 / 2 : ℝ)

theorem isPaperDorflerMarked_iff (T M : Finset α) (η : α → ℝ) :
    IsPaperDorflerMarked T M η ↔
      M ⊆ T ∧ (1 / 2 : ℝ) * (∑ K ∈ T, (η K) ^ 2) ≤ ∑ K ∈ M, (η K) ^ 2 :=
  FiniteElement.isDorflerMarked_iff

/-- **Existence of a minimal-cardinality Dörfler-marked subset (`θ = 0.5`)** on any finite
space-time mesh `T` (Section 7, L1127). -/
theorem exists_minimal_card_isPaperDorflerMarked (T : Finset α) (η : α → ℝ) :
    ∃ M, IsPaperDorflerMarked T M η ∧ ∀ M', IsPaperDorflerMarked T M' η → M.card ≤ M'.card :=
  FiniteElement.exists_minimal_card_isDorflerMarked (by norm_num)

/-- **Non-degeneracy of Section 7 Dörfler marking (`θ = 0.5`)**:
whenever the global least-squares residual `J(σ̲_h, φ_h)` is strictly positive, every Dörfler-marked
set `M` with `θ = 0.5` is nonempty, guaranteeing that the adaptive loop refines at least one
element. -/
theorem isPaperDorflerMarked_nonempty_of_pos_J
    {ΩT : Opens SpaceTimePoint} {ε : ℝ} {β : SpacePoint}
    {σ_h : HDivSpace ΩT} {φ_h : W1p volume ΩT 2}
    {T M : Finset α} {localJ : α → ℝ}
    (hnonneg : ∀ K ∈ T, 0 ≤ localJ K)
    (hsum : ∑ K ∈ T, localJ K = leastSquaresJ ε β σ_h φ_h)
    (hJ : 0 < leastSquaresJ ε β σ_h φ_h)
    (hmark : IsPaperDorflerMarked T M (elementLeastSquaresIndicator localJ)) :
    M.Nonempty := by
  have hsq_pos : 0 < ∑ K ∈ T, (elementLeastSquaresIndicator localJ K) ^ 2 := by
    rw [sum_elementLeastSquaresIndicator_sq_eq ε β σ_h φ_h T localJ hnonneg hsum]
    linarith
  exact hmark.nonempty_of_pos_sum (by norm_num) hsq_pos

/-- **Strict mesh growth across Section 7 adaptive refinement steps**:
if each adaptive step `k` has positive least-squares error `0 < J(σ̲_{h,k}, φ_{h,k})`, marks `M_k`
by Dörfler's criterion (`θ = 0.5`), and performs a conforming refinement step, the mesh element
count `(T_k).card` increases strictly monotonically with `k`. -/
theorem strictMono_mesh_card_of_adaptiveStep
    {ΩT : Opens SpaceTimePoint} {ε : ℝ} {β : SpacePoint}
    (T M : ℕ → Finset α)
    (σ_h : ℕ → HDivSpace ΩT) (φ_h : ℕ → W1p volume ΩT 2)
    (localJ : ℕ → α → ℝ)
    (hnonneg : ∀ k, ∀ K ∈ T k, 0 ≤ localJ k K)
    (hsum : ∀ k, ∑ K ∈ T k, localJ k K = leastSquaresJ ε β (σ_h k) (φ_h k))
    (hJ : ∀ k, 0 < leastSquaresJ ε β (σ_h k) (φ_h k))
    (hmark : ∀ k, IsPaperDorflerMarked (T k) (M k) (elementLeastSquaresIndicator (localJ k)))
    (href : ∀ k, FiniteElement.IsConformingRefinementStep (T k) (T (k + 1)) (M k)) :
    StrictMono (fun k ↦ (T k).card) :=
  FiniteElement.strictMono_card_of_isConformingRefinementStep href fun k ↦
    isPaperDorflerMarked_nonempty_of_pos_J
      (hnonneg k) (hsum k) (hJ k) (hmark k)

end AdaptiveFEM

end Papers.arxiv_2306_16514
