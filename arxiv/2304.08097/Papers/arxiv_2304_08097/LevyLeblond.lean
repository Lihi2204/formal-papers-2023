module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Bi-orthogonal spinors
   associated to T -pseudo-Hermitian Rashba Hamiltonian : Time reversal in Clifford Algebra
   Cl3(R) and Pseudo-Supersymmetry", arXiv:2304.08097 (v1), https://arxiv.org/abs/2304.08097.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08097.CliffordBasic
public import Papers.arxiv_2304_08097.GalileiGroup
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Block

/-!
# Lévy-Leblond Linearization and $\gamma$-Deformed Spinor Factorization

Formalization of the second half of Section 3 (`main.tex`, lines 219–275) of Arindam
Chakraborty, *Bi-orthogonal spinors associated to $\mathcal{T}$-pseudo-Hermitian Rashba
Hamiltonian : Time reversal in Clifford Algebra $Cl_3(\mathbb{R})$ and Pseudo-Supersymmetry*
(`arXiv:2304.08097v1`), under standard Lean axioms.

## Main declarations

- `blockMat4`, `joinSpinor`, `upperSpinor`, `lowerSpinor`: $4 \times 4$ block matrices and
  four-component spinor decomposition `Fin 4 → ℂ` via `Fin 2 ⊕ Fin 2 ≃ Fin 4`.
- `llGamma`, `llGamma4`, `llLambda`, `llM`, `llM'`, `llM4`, `llM4'`, `llM5`, `llM5'`, `llL`, `llL'`,
  `llN`, `llN'`, `llM5Family`, `llM5Family'`: the $4 \times 4$ Lévy-Leblond matrices of Theorem 3
  and their five-index anticommutation relations (`llM5Family'_mul_add`).
- `ll_symbol_factorization`, `llOp'_comp_llOp`: algebraic and differential-operator factorizations
  of $(2E - \mathbf{P}^2) \mathbf{1}_4$.
- `IsLevyLeblondCoupled`, `levyLeblond_coupled_implies_schrodinger`,
  `levyLeblond_lift_of_schrodinger`, `counterexample_levyLeblond_arbitrary_spinor`: Theorem 3,
  showing both that coupled spinors solve the 4-component Schrödinger equation and that any 2-spinor
  Schrödinger solution $\psi$ lifts uniquely to a coupled pair $(\psi, \eta)$, together with the
  smooth counterexample for uncoupled 4-component Schrödinger solutions.
- `levyLeblond_eGamma_anticomm`, `levyLeblond_eGamma_factorization`,
  `levyLeblond_eGamma_coupled_implies_schrodinger`, `levyLeblond_eGamma_lift_of_schrodinger`:
  Remark 3 extending Theorem 3 to the $\gamma$-deformed $Cl_3(\mathbb{R})$ generators
  ($|\gamma| < 1$).
-/

public section

open Matrix Complex
open scoped Matrix

namespace Papers.arxiv_2304_08097

section LevyLeblond

/-- Canonical index equivalence `Fin 2 ⊕ Fin 2 ≃ Fin 4`. -/
def fin4Equiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv (m := 2) (n := 2)

/-- Assemble four `2 × 2` complex blocks into a `4 × 4` complex matrix via `fin4Equiv`. -/
def blockMat4 (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex fin4Equiv fin4Equiv (Matrix.fromBlocks A B C D)

/-- Combine upper and lower two-component spinors into a four-component spinor `Fin 4 → ℂ`. -/
def joinSpinor (ψ η : Fin 2 → ℂ) : Fin 4 → ℂ := Sum.elim ψ η ∘ fin4Equiv.symm

/-- Upper two-component spinor extracted from a four-component spinor `Fin 4 → ℂ`. -/
def upperSpinor (Ψ : Fin 4 → ℂ) : Fin 2 → ℂ := fun i ↦ Ψ (fin4Equiv (Sum.inl i))

/-- Lower two-component spinor extracted from a four-component spinor `Fin 4 → ℂ`. -/
def lowerSpinor (Ψ : Fin 4 → ℂ) : Fin 2 → ℂ := fun i ↦ Ψ (fin4Equiv (Sum.inr i))

@[simp] lemma upperSpinor_joinSpinor (ψ η : Fin 2 → ℂ) : upperSpinor (joinSpinor ψ η) = ψ := by
  ext i; simp [upperSpinor, joinSpinor]

@[simp] lemma lowerSpinor_joinSpinor (ψ η : Fin 2 → ℂ) : lowerSpinor (joinSpinor ψ η) = η := by
  ext i; simp [lowerSpinor, joinSpinor]

@[simp] lemma upperSpinor_zero : upperSpinor 0 = 0 := by ext i; rw [upperSpinor]; rfl
@[simp] lemma lowerSpinor_zero : lowerSpinor 0 = 0 := by ext i; rw [lowerSpinor]; rfl

@[simp] lemma upperSpinor_add (Ψ₁ Ψ₂ : Fin 4 → ℂ) :
    upperSpinor (Ψ₁ + Ψ₂) = upperSpinor Ψ₁ + upperSpinor Ψ₂ := by ext i; rw [upperSpinor]; rfl

@[simp] lemma lowerSpinor_add (Ψ₁ Ψ₂ : Fin 4 → ℂ) :
    lowerSpinor (Ψ₁ + Ψ₂) = lowerSpinor Ψ₁ + lowerSpinor Ψ₂ := by ext i; rw [lowerSpinor]; rfl

@[simp] lemma upperSpinor_smul (c : ℂ) (Ψ : Fin 4 → ℂ) :
    upperSpinor (c • Ψ) = c • upperSpinor Ψ := by ext i; rw [upperSpinor]; rfl

@[simp] lemma lowerSpinor_smul (c : ℂ) (Ψ : Fin 4 → ℂ) :
    lowerSpinor (c • Ψ) = c • lowerSpinor Ψ := by ext i; rw [lowerSpinor]; rfl

@[simp] lemma upperSpinor_neg (Ψ : Fin 4 → ℂ) :
    upperSpinor (-Ψ) = -upperSpinor Ψ := by ext i; rw [upperSpinor]; rfl

@[simp] lemma lowerSpinor_neg (Ψ : Fin 4 → ℂ) :
    lowerSpinor (-Ψ) = -lowerSpinor Ψ := by ext i; rw [lowerSpinor]; rfl

@[simp] lemma joinSpinor_upper_lower (Ψ : Fin 4 → ℂ) :
    joinSpinor (upperSpinor Ψ) (lowerSpinor Ψ) = Ψ := by
  ext i
  dsimp only [joinSpinor, upperSpinor, lowerSpinor, Function.comp_apply]
  rcases h : fin4Equiv.symm i with j | j <;>
    exact congrArg Ψ (fin4Equiv.eq_symm_apply.mp h.symm)

lemma joinSpinor_eq_zero_iff (ψ η : Fin 2 → ℂ) : joinSpinor ψ η = 0 ↔ ψ = 0 ∧ η = 0 :=
  ⟨fun h ↦ ⟨by rw [← upperSpinor_joinSpinor ψ η, h, upperSpinor_zero],
    by rw [← lowerSpinor_joinSpinor ψ η, h, lowerSpinor_zero]⟩,
   by rintro ⟨rfl, rfl⟩; ext i; rcases fin4Equiv.symm i with j | j <;> simp [joinSpinor]⟩

lemma joinSpinor_add (ψ₁ ψ₂ η₁ η₂ : Fin 2 → ℂ) :
    joinSpinor ψ₁ η₁ + joinSpinor ψ₂ η₂ = joinSpinor (ψ₁ + ψ₂) (η₁ + η₂) := by
  ext i
  change joinSpinor ψ₁ η₁ i + joinSpinor ψ₂ η₂ i = joinSpinor (ψ₁ + ψ₂) (η₁ + η₂) i
  dsimp only [joinSpinor, Function.comp_apply]
  rcases fin4Equiv.symm i with j | j <;> rfl

lemma joinSpinor_smul (c : ℂ) (ψ η : Fin 2 → ℂ) :
    c • joinSpinor ψ η = joinSpinor (c • ψ) (c • η) := by
  ext i
  change c * joinSpinor ψ η i = joinSpinor (c • ψ) (c • η) i
  dsimp only [joinSpinor, Function.comp_apply]
  rcases fin4Equiv.symm i with j | j <;> rfl

lemma blockMat4_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blockMat4 A₁ B₁ C₁ D₁ * blockMat4 A₂ B₂ C₂ D₂ =
      blockMat4 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  dsimp only [blockMat4, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

lemma blockMat4_add (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blockMat4 A₁ B₁ C₁ D₁ + blockMat4 A₂ B₂ C₂ D₂ =
      blockMat4 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j
  dsimp only [blockMat4, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
  rcases fin4Equiv.symm i with a | a <;> rcases fin4Equiv.symm j with b | b <;> rfl

lemma blockMat4_sub (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blockMat4 A₁ B₁ C₁ D₁ - blockMat4 A₂ B₂ C₂ D₂ =
      blockMat4 (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j
  dsimp only [blockMat4, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply]
  rcases fin4Equiv.symm i with a | a <;> rcases fin4Equiv.symm j with b | b <;> rfl

lemma blockMat4_neg (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    -blockMat4 A B C D = blockMat4 (-A) (-B) (-C) (-D) := by
  ext i j
  dsimp only [blockMat4, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.neg_apply]
  rcases fin4Equiv.symm i with a | a <;> rcases fin4Equiv.symm j with b | b <;> rfl

lemma blockMat4_smul (c : ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    c • blockMat4 A B C D = blockMat4 (c • A) (c • B) (c • C) (c • D) := by
  ext i j
  dsimp only [blockMat4, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  rcases fin4Equiv.symm i with a | a <;> rcases fin4Equiv.symm j with b | b <;> rfl

lemma blockMat4_zero : blockMat4 0 0 0 0 = 0 := by simp [blockMat4, Matrix.fromBlocks_zero]
lemma blockMat4_one : blockMat4 1 0 0 1 = 1 := by simp [blockMat4, Matrix.fromBlocks_one]

lemma blockMat4_conjTranspose (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (blockMat4 A B C D)ᴴ = blockMat4 Aᴴ Cᴴ Bᴴ Dᴴ := by
  ext i j
  dsimp only [blockMat4, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases fin4Equiv.symm i with a | a <;> rcases fin4Equiv.symm j with b | b <;> rfl

lemma blockMat4_map (f : ℂ → ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (blockMat4 A B C D).map f = blockMat4 (A.map f) (B.map f) (C.map f) (D.map f) := by
  ext i j
  dsimp only [blockMat4, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases fin4Equiv.symm i with a | a <;> rcases fin4Equiv.symm j with b | b <;> rfl

lemma blockMat4_mulVec_joinSpinor (A B C D : Matrix (Fin 2) (Fin 2) ℂ) (ψ η : Fin 2 → ℂ) :
    blockMat4 A B C D *ᵥ joinSpinor ψ η = joinSpinor (A *ᵥ ψ + B *ᵥ η) (C *ᵥ ψ + D *ᵥ η) := by
  ext i
  have h1 : (blockMat4 A B C D *ᵥ joinSpinor ψ η) i =
      ∑ k : Fin 2 ⊕ Fin 2,
        Matrix.fromBlocks A B C D (fin4Equiv.symm i) k * Sum.elim ψ η k := by
    rw [blockMat4, joinSpinor, Matrix.mulVec, dotProduct]
    exact fin4Equiv.symm.sum_comp
      (fun k ↦ Matrix.fromBlocks A B C D (fin4Equiv.symm i) k * Sum.elim ψ η k)
  rw [h1]
  dsimp only [joinSpinor, Function.comp_apply]
  rcases fin4Equiv.symm i with a | a <;> simp [Fintype.sum_sum_type, Matrix.mulVec, dotProduct]

/-- Spatial `4 × 4` Dirac-type matrices `γ_j = [[0, e_j], [e_j, 0]]`. -/
def llGamma (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  blockMat4 0 (e j) (e j) 0

/-- Fourth `4 × 4` gamma matrix `γ₄ = diag(1, 1, -1, -1)`. -/
def llGamma4 : Matrix (Fin 4) (Fin 4) ℂ := blockMat4 1 0 0 (-1)

/-- Involutory intertwining matrix `Λ = [[0, I₂], [I₂, 0]]`. -/
def llLambda : Matrix (Fin 4) (Fin 4) ℂ := blockMat4 0 1 1 0

/-- Lévy-Leblond spatial matrices `M_j = Λ γ_j` for `j : Fin 3`. -/
def llM (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  llLambda * llGamma e j

/-- Conjugate Lévy-Leblond spatial matrices `M'_j = -γ_j Λ⁻¹` for `j : Fin 3`. -/
def llM' (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  -(llGamma e j * llLambda)

/-- Auxiliary fourth matrix `M₄ = Λ γ₄`. -/
def llM4 : Matrix (Fin 4) (Fin 4) ℂ := llLambda * llGamma4

/-- Conjugate fourth matrix `M'₄ = -γ₄ Λ⁻¹`. -/
def llM4' : Matrix (Fin 4) (Fin 4) ℂ := -(llGamma4 * llLambda)

/-- Auxiliary fifth matrix `M₅ = -i Λ`. -/
def llM5 : Matrix (Fin 4) (Fin 4) ℂ := (-I) • llLambda

/-- Conjugate fifth matrix `M'₅ = -i Λ⁻¹`. -/
def llM5' : Matrix (Fin 4) (Fin 4) ℂ := (-I) • llLambda

/-- Unified five-matrix family `(M₁, M₂, M₃, M₄, M₅)` indexed by `Fin 5`. -/
def llM5Family (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  match a with
  | ⟨0, _⟩ => llM e 0 | ⟨1, _⟩ => llM e 1 | ⟨2, _⟩ => llM e 2 | ⟨3, _⟩ => llM4 | ⟨4, _⟩ => llM5

/-- Unified conjugate five-matrix family `(M'₁, M'₂, M'₃, M'₄, M'₅)` indexed by `Fin 5`. -/
def llM5Family' (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  match a with
  | ⟨0, _⟩ => llM' e 0 | ⟨1, _⟩ => llM' e 1 | ⟨2, _⟩ => llM' e 2 | ⟨3, _⟩ => llM4' | ⟨4, _⟩ => llM5'

@[simp] lemma llM5Family_zero (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    llM5Family e 0 = llM e 0 := by simp [llM5Family]

@[simp] lemma llM5Family_one (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    llM5Family e 1 = llM e 1 := by simp [llM5Family]

@[simp] lemma llM5Family_two (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    llM5Family e 2 = llM e 2 := by simp [llM5Family]

@[simp] lemma llM5Family_three (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    llM5Family e 3 = llM4 := by simp [llM5Family]

@[simp] lemma llM5Family_four (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    llM5Family e 4 = llM5 := by simp [llM5Family]

@[simp] lemma llM5Family'_zero (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    llM5Family' e 0 = llM' e 0 := by simp [llM5Family']

@[simp] lemma llM5Family'_one (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    llM5Family' e 1 = llM' e 1 := by simp [llM5Family']

@[simp] lemma llM5Family'_two (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    llM5Family' e 2 = llM' e 2 := by simp [llM5Family']

@[simp] lemma llM5Family'_three (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    llM5Family' e 3 = llM4' := by simp [llM5Family']

@[simp] lemma llM5Family'_four (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    llM5Family' e 4 = llM5' := by simp [llM5Family']

/-- Lévy-Leblond energy coefficient matrix `L = (1/2)(M₅ - i M₄)`. -/
noncomputable def llL : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (llM5 - I • llM4)

/-- Conjugate Lévy-Leblond energy coefficient matrix `L' = (1/2)(M'₅ - i M'₄)`. -/
noncomputable def llL' : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (llM5' - I • llM4')

/-- Lévy-Leblond constant-term matrix `N = -M₅ - i M₄`. -/
def llN : Matrix (Fin 4) (Fin 4) ℂ := -llM5 - I • llM4

/-- Conjugate Lévy-Leblond constant-term matrix `N' = -M'₅ - i M'₄`. -/
def llN' : Matrix (Fin 4) (Fin 4) ℂ := -llM5' - I • llM4'

/-- `Λ` is involutory: `Λ² = I₄`, so `Λ⁻¹ = Λ`. -/
@[simp] theorem llLambda_mul_self : llLambda * llLambda = 1 := by
  simp [llLambda, blockMat4_mul, blockMat4_one]

lemma llM_eq_block (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) :
    llM e j = blockMat4 (e j) 0 0 (e j) := by simp [llM, llLambda, llGamma, blockMat4_mul]

lemma llM'_eq_block (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) :
    llM' e j = blockMat4 (-e j) 0 0 (-e j) := by
  simp [llM', llLambda, llGamma, blockMat4_mul, blockMat4_neg]

lemma llM4_eq_block : llM4 = blockMat4 0 (-1) 1 0 := by
  simp [llM4, llLambda, llGamma4, blockMat4_mul]

lemma llM4'_eq_block : llM4' = blockMat4 0 (-1) 1 0 := by
  simp [llM4', llLambda, llGamma4, blockMat4_mul, blockMat4_neg]

lemma llM5_eq_block : llM5 = blockMat4 0 ((-I) • 1) ((-I) • 1) 0 := by
  rw [llM5, llLambda, blockMat4_smul, smul_zero]

lemma llM5'_eq_block : llM5' = blockMat4 0 ((-I) • 1) ((-I) • 1) 0 := by
  rw [llM5', llLambda, blockMat4_smul, smul_zero]

lemma llL_eq_block : llL = blockMat4 0 0 ((-I) • 1) 0 := by
  rw [llL, llM5_eq_block, llM4_eq_block, blockMat4_smul, blockMat4_sub, blockMat4_smul]
  congr 1
  · simp
  · simp
  · ext a b; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  · simp

lemma llL'_eq_block : llL' = blockMat4 0 0 ((-I) • 1) 0 := by
  rw [llL', llM5'_eq_block, llM4'_eq_block, blockMat4_smul, blockMat4_sub, blockMat4_smul]
  congr 1
  · simp
  · simp
  · ext a b; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  · simp

lemma llN_eq_block : llN = blockMat4 0 ((2 * I) • 1) 0 0 := by
  rw [llN, llM5_eq_block, llM4_eq_block, blockMat4_neg, blockMat4_smul, blockMat4_sub]
  congr 1
  · simp
  · ext a b; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · simp
  · simp

lemma llN'_eq_block : llN' = blockMat4 0 ((2 * I) • 1) 0 0 := by
  rw [llN', llM5'_eq_block, llM4'_eq_block, blockMat4_neg, blockMat4_smul, blockMat4_sub]
  congr 1
  · simp
  · ext a b; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · simp
  · simp

/-- Consistency with `M₄ = i (L + (1/2) N)` and `M₅ = L - (1/2) N` (and primed counterparts). -/
theorem llM4_llM5_identifications :
    llM4 = I • (llL + (1 / 2 : ℂ) • llN) ∧ llM5 = llL - (1 / 2 : ℂ) • llN ∧
    llM4' = I • (llL' + (1 / 2 : ℂ) • llN') ∧ llM5' = llL' - (1 / 2 : ℂ) • llN' := by
  rw [llM4_eq_block, llM5_eq_block, llM4'_eq_block, llM5'_eq_block,
    llL_eq_block, llL'_eq_block, llN_eq_block, llN'_eq_block]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [blockMat4_smul, blockMat4_add, blockMat4_sub]; congr 1 <;>
      ext a b <;> fin_cases a <;> fin_cases b <;> simp)

/-- Nilpotency `L' L = 0`. -/
theorem llL'_mul_llL : llL' * llL = 0 := by
  simp [llL'_eq_block, llL_eq_block, blockMat4_mul, blockMat4_zero]

/-- Nilpotency `N' N = 0`. -/
theorem llN'_mul_llN : llN' * llN = 0 := by
  simp [llN'_eq_block, llN_eq_block, blockMat4_mul, blockMat4_zero]

/-- Normalization `L' N + N' L = 2 · I₄`. -/
theorem llL'_mul_llN_add : llL' * llN + llN' * llL = (2 : ℂ) • 1 := by
  rw [llL'_eq_block, llL_eq_block, llN'_eq_block, llN_eq_block,
    blockMat4_mul, blockMat4_mul, blockMat4_add, ← blockMat4_one, blockMat4_smul]
  have h1 : ((2 * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((-I) • 1) = (2 : ℂ) • 1 := by
    rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]; congr 1; ring_nf; rw [I_sq]; ring
  have h2 : ((-I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((2 * I) • 1) = (2 : ℂ) • 1 := by
    rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]; congr 1; ring_nf; rw [I_sq]; ring
  simp only [mul_zero, zero_mul, add_zero, zero_add, smul_zero, h1, h2]

/-- Mixed anticommutation `L' M_j + M'_j L = 0`. -/
theorem llL'_mul_llM_add (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) :
    llL' * llM e j + llM' e j * llL = 0 := by
  simp [llL'_eq_block, llL_eq_block, llM_eq_block, llM'_eq_block, blockMat4_mul,
    blockMat4_add, blockMat4_zero]

/-- Mixed anticommutation `N' M_j + M'_j N = 0`. -/
theorem llN'_mul_llM_add (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) :
    llN' * llM e j + llM' e j * llN = 0 := by
  simp [llN'_eq_block, llN_eq_block, llM_eq_block, llM'_eq_block, blockMat4_mul,
    blockMat4_add, blockMat4_zero]

/-- Spatial anticommutation `M'_i M_j + M'_j M_i = -2 δ_{ij} I₄` for any Clifford triple `e`. -/
theorem llM'_mul_llM_add {e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hsq : ∀ j, e j * e j = 1) (hanti : ∀ {i j}, i ≠ j → e i * e j = -(e j * e i))
    (i j : Fin 3) :
    llM' e i * llM e j + llM' e j * llM e i = (if i = j then (-2 : ℂ) else 0) • 1 := by
  rw [llM'_eq_block, llM'_eq_block, llM_eq_block, llM_eq_block, blockMat4_mul, blockMat4_mul,
    blockMat4_add]
  split_ifs with hij
  · subst hij; rw [← blockMat4_one, blockMat4_smul]; simp [hsq, two_smul]
  · rw [zero_smul, ← blockMat4_zero]; simp [hanti hij]

private lemma llM4_sq_aux : llM4' * llM4 + llM4' * llM4 = (-2 : ℂ) • 1 := by
  rw [llM4'_eq_block, llM4_eq_block, blockMat4_mul, blockMat4_add, ← blockMat4_one,
    blockMat4_smul]
  simp [two_smul]

private lemma llM5_sq_aux : llM5' * llM5 + llM5' * llM5 = (-2 : ℂ) • 1 := by
  rw [llM5'_eq_block, llM5_eq_block, blockMat4_mul, blockMat4_add, ← blockMat4_one,
    blockMat4_smul]
  have hI : ((-I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((-I) • 1) = (-1 : ℂ) • 1 := by
    rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]; congr 1; ring_nf; rw [I_sq]
  simp only [mul_zero, zero_mul, add_zero, zero_add, smul_zero, hI, ← add_smul]
  norm_num

private lemma llM45_aux : llM4' * llM5 + llM5' * llM4 = 0 := by
  simp [llM4'_eq_block, llM5_eq_block, llM5'_eq_block, llM4_eq_block,
    blockMat4_mul, blockMat4_add, blockMat4_zero]

private lemma llMj4_aux (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) :
    llM' e j * llM4 + llM4' * llM e j = 0 := by
  simp [llM'_eq_block, llM_eq_block, llM4_eq_block, llM4'_eq_block,
    blockMat4_mul, blockMat4_add, blockMat4_zero]

private lemma llMj5_aux (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) :
    llM' e j * llM5 + llM5' * llM e j = 0 := by
  simp [llM'_eq_block, llM_eq_block, llM5_eq_block, llM5'_eq_block,
    blockMat4_mul, blockMat4_add, blockMat4_zero]

private lemma fin5_cases : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide

/-- Condensed five-index anticommutation relation `M'_a M_b + M'_b M_a = -2 δ_{ab} I₄`
for all `a, b : Fin 5` and any Clifford triple `e`. -/
theorem llM5Family'_mul_add {e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hsq : ∀ j, e j * e j = 1) (hanti : ∀ {i j}, i ≠ j → e i * e j = -(e j * e i))
    (a b : Fin 5) :
    llM5Family' e a * llM5Family e b + llM5Family' e b * llM5Family e a =
      (if a = b then (-2 : ℂ) else 0) • 1 := by
  have hM54 : llM5' * llM4 + llM4' * llM5 = 0 := by rw [add_comm]; exact llM45_aux
  have hM4j : ∀ j : Fin 3, llM4' * llM e j + llM' e j * llM4 = 0 := fun j ↦ by
    rw [add_comm]; exact llMj4_aux e j
  have hM5j : ∀ j : Fin 3, llM5' * llM e j + llM' e j * llM5 = 0 := fun j ↦ by
    rw [add_comm]; exact llMj5_aux e j
  have hM_diag : ∀ j : Fin 3, llM' e j * llM e j + llM' e j * llM e j = (-2 : ℂ) • 1 := fun j ↦ by
    have h := llM'_mul_llM_add hsq hanti j j
    rwa [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
  have hM_off : ∀ {i j : Fin 3}, i ≠ j → llM' e i * llM e j + llM' e j * llM e i = 0 :=
    fun {i j} hij ↦ by
      have h := llM'_mul_llM_add hsq hanti i j
      rwa [ite_eq_right_of_eq_false _ _ (eq_false hij), zero_smul] at h
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [llM5Family, llM5Family']
    · exact hM_diag 0
    · exact hM_diag 1
    · exact hM_diag 2
    · exact llM4_sq_aux
    · exact llM5_sq_aux
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hab), zero_smul]
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl
    · rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;> dsimp only [llM5Family, llM5Family']
      · exact absurd rfl hab
      · exact hM_off (by decide)
      · exact hM_off (by decide)
      · exact llMj4_aux e 0
      · exact llMj5_aux e 0
    · rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;> dsimp only [llM5Family, llM5Family']
      · exact hM_off (by decide)
      · exact absurd rfl hab
      · exact hM_off (by decide)
      · exact llMj4_aux e 1
      · exact llMj5_aux e 1
    · rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;> dsimp only [llM5Family, llM5Family']
      · exact hM_off (by decide)
      · exact hM_off (by decide)
      · exact absurd rfl hab
      · exact llMj4_aux e 2
      · exact llMj5_aux e 2
    · rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;> dsimp only [llM5Family, llM5Family']
      · exact hM4j 0
      · exact hM4j 1
      · exact hM4j 2
      · exact absurd rfl hab
      · exact llM45_aux
    · rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;> dsimp only [llM5Family, llM5Family']
      · exact hM5j 0
      · exact hM5j 1
      · exact hM5j 2
      · exact hM54
      · exact absurd rfl hab

/-- Algebraic symbol factorization of the Lévy-Leblond matrices:
`(L' E + ∑ j, M'_j p_j + N') (L E + ∑ j, M_j p_j + N) = (2 E - ∑ j, p_j²) I₄`. -/
theorem ll_symbol_factorization {e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hsq : ∀ j, e j * e j = 1) (hanti : ∀ {i j}, i ≠ j → e i * e j = -(e j * e i))
    (E : ℂ) (p : Fin 3 → ℂ) :
    (E • llL' + (∑ j : Fin 3, p j • llM' e j) + llN') *
      (E • llL + (∑ j : Fin 3, p j • llM e j) + llN) =
      (2 * E - ∑ j : Fin 3, p j ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := ∑ j : Fin 3, p j • e j
  have hS_sq : S * S = (∑ j : Fin 3, p j ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h10 : e 1 * e 0 = -(e 0 * e 1) := hanti (by decide)
    have h20 : e 2 * e 0 = -(e 0 * e 2) := hanti (by decide)
    have h21 : e 2 * e 1 = -(e 1 * e 2) := hanti (by decide)
    dsimp only [S]
    simp only [Fin.sum_univ_three, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm,
      smul_smul, hsq, h10, h20, h21, smul_neg, mul_comm (p 1) (p 0), mul_comm (p 2) (p 0),
      mul_comm (p 2) (p 1), add_smul, sq]
    abel
  have hsumM : ∑ j : Fin 3, p j • llM e j = blockMat4 S 0 0 S := by
    simp only [S, Fin.sum_univ_three, llM_eq_block, blockMat4_smul, smul_zero, blockMat4_add,
      add_zero]
  have hsumM' : ∑ j : Fin 3, p j • llM' e j = blockMat4 (-S) 0 0 (-S) := by
    simp only [S, Fin.sum_univ_three, llM'_eq_block, blockMat4_smul, smul_zero, blockMat4_add,
      add_zero, smul_neg]
    congr 1 <;> abel
  rw [hsumM, hsumM', llL_eq_block, llL'_eq_block, llN_eq_block, llN'_eq_block, ← blockMat4_one]
  simp only [blockMat4_smul, smul_zero, blockMat4_add, zero_add, add_zero, blockMat4_mul]
  have h2E : ((2 * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (E • ((-I) • 1)) = (2 * E) • 1 := by
    rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_one, smul_smul, smul_smul]
    congr 1; ring_nf; rw [I_sq]; ring
  have h2E' : (E • ((-I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) * ((2 * I) • 1) = (2 * E) • 1 := by
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, smul_smul]
    congr 1; ring_nf; rw [I_sq]; ring
  simp only [h2E, h2E', neg_mul, hS_sq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_neg, sub_smul]
  congr 1 <;> abel

/-- First-order Lévy-Leblond differential operator `L E + ∑ j, M_j (-i ∂_{x_j}) + N`. -/
noncomputable def llOp (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (E : ℂ)
    (Ψ : (Fin 3 → ℝ) → (Fin 4 → ℂ)) (x : Fin 3 → ℝ) : Fin 4 → ℂ :=
  E • (llL *ᵥ Ψ x) + (∑ j : Fin 3, llM e j *ᵥ ((-I) • partialX j Ψ x)) + llN *ᵥ Ψ x

/-- Conjugate first-order Lévy-Leblond operator `L' E + ∑ j, M'_j (-i ∂_{x_j}) + N'`. -/
noncomputable def llOp' (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (E : ℂ)
    (Ψ : (Fin 3 → ℝ) → (Fin 4 → ℂ)) (x : Fin 3 → ℝ) : Fin 4 → ℂ :=
  E • (llL' *ᵥ Ψ x) + (∑ j : Fin 3, llM' e j *ᵥ ((-I) • partialX j Ψ x)) + llN' *ᵥ Ψ x

/-- Coupled Lévy-Leblond system for a pair of two-component spinors `(ψ, η)`:
`(a) ∑ j, e_j (-i ∂_{x_j} ψ) + 2i η = 0` and `(b) ∑ j, e_j (-i ∂_{x_j} η) - i E ψ = 0`. -/
def IsLevyLeblondCoupled (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (E : ℂ)
    (ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)) : Prop :=
  (∀ x, (∑ j : Fin 3, e j *ᵥ ((-I) • partialX j ψ x)) + (2 * I) • η x = 0) ∧
  (∀ x, (∑ j : Fin 3, e j *ᵥ ((-I) • partialX j η x)) - (I * E) • ψ x = 0)

/-- Stationary 3D Schrödinger equation `-(1/2) ∇² Ψ = E Ψ` for a four-component spinor `Ψ`. -/
def IsStationarySchrodinger4 (E : ℂ) (Ψ : (Fin 3 → ℝ) → (Fin 4 → ℂ)) : Prop :=
  ∀ x, -(1 / 2 : ℂ) • laplacian3 Ψ x = E • Ψ x

/-- Stationary 3D Schrödinger equation `-(1/2) ∇² ψ = E ψ` for a two-component spinor `ψ`. -/
def IsStationarySchrodinger2 (E : ℂ) (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) : Prop :=
  ∀ x, -(1 / 2 : ℂ) • laplacian3 ψ x = E • ψ x

private lemma partialX_joinSpinor {ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) (hη : DifferentiableAt ℝ η x) (j : Fin 3) :
    partialX j (fun y ↦ joinSpinor (ψ y) (η y)) x =
      joinSpinor (partialX j ψ x) (partialX j η x) := by
  have hpi : HasFDerivAt (fun y ↦ joinSpinor (ψ y) (η y))
      (ContinuousLinearMap.pi fun i ↦
        match fin4Equiv.symm i with
        | Sum.inl k => (ContinuousLinearMap.proj (R := ℝ) k).comp (fderiv ℝ ψ x)
        | Sum.inr k => (ContinuousLinearMap.proj (R := ℝ) k).comp (fderiv ℝ η x)) x := by
    rw [hasFDerivAt_pi]
    intro i
    dsimp only [joinSpinor, Function.comp_apply]
    rcases fin4Equiv.symm i with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact (ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp x hψ.hasFDerivAt
    · exact (ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp x hη.hasFDerivAt
  ext i
  rw [partialX_def, hpi.fderiv]
  dsimp only [ContinuousLinearMap.pi_apply, joinSpinor, Function.comp_apply]
  rcases fin4Equiv.symm i with k | k <;> simp [partialX_def]

private lemma contDiff_upperSpinor {Ψ : (Fin 3 → ℝ) → (Fin 4 → ℂ)} {n : ℕ}
    (hΨ : ContDiff ℝ (n : ℕ) Ψ) : ContDiff ℝ (n : ℕ) (fun x ↦ upperSpinor (Ψ x)) := by
  rw [contDiff_pi]; intro i; dsimp only [upperSpinor]
  exact (ContinuousLinearMap.proj (R := ℝ) (fin4Equiv (Sum.inl i))).contDiff.comp hΨ

private lemma contDiff_lowerSpinor {Ψ : (Fin 3 → ℝ) → (Fin 4 → ℂ)} {n : ℕ}
    (hΨ : ContDiff ℝ (n : ℕ) Ψ) : ContDiff ℝ (n : ℕ) (fun x ↦ lowerSpinor (Ψ x)) := by
  rw [contDiff_pi]; intro i; dsimp only [lowerSpinor]
  exact (ContinuousLinearMap.proj (R := ℝ) (fin4Equiv (Sum.inr i))).contDiff.comp hΨ

private lemma contDiff_joinSpinor {ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {n : ℕ}
    (hψ : ContDiff ℝ (n : ℕ) ψ) (hη : ContDiff ℝ (n : ℕ) η) :
    ContDiff ℝ (n : ℕ) (fun x ↦ joinSpinor (ψ x) (η x)) := by
  rw [contDiff_pi]; intro i
  dsimp only [joinSpinor, Function.comp_apply]
  rcases fin4Equiv.symm i with k | k
  · exact (ContinuousLinearMap.proj (R := ℝ) k).contDiff.comp hψ
  · exact (ContinuousLinearMap.proj (R := ℝ) k).contDiff.comp hη

private lemma laplacian3_joinSpinor {ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    (hψ : ContDiff ℝ 2 ψ) (hη : ContDiff ℝ 2 η) (x : Fin 3 → ℝ) :
    laplacian3 (fun y ↦ joinSpinor (ψ y) (η y)) x =
      joinSpinor (laplacian3 ψ x) (laplacian3 η x) := by
  have h1 : ∀ j, partialX j (fun y ↦ joinSpinor (ψ y) (η y)) =
      fun y ↦ joinSpinor (partialX j ψ y) (partialX j η y) := fun j ↦
    funext fun y ↦ partialX_joinSpinor (hψ.differentiable two_ne_zero y)
      (hη.differentiable two_ne_zero y) j
  simp only [laplacian3_def, h1, partialX_joinSpinor (differentiable_partialX hψ _ x)
    (differentiable_partialX hη _ x), Fin.sum_univ_three, joinSpinor_add]

private lemma clifford_dirac_sq {e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hsq : ∀ j, e j * e j = 1) (hanti : ∀ {i j}, i ≠ j → e i * e j = -(e j * e i))
    {φ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} (hφ : ContDiff ℝ 2 φ) (x : Fin 3 → ℝ) :
    ∑ j : Fin 3, e j *ᵥ ((-I) • partialX j
      (fun y ↦ ∑ k : Fin 3, e k *ᵥ ((-I) • partialX k φ y)) x) = -laplacian3 φ x := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      DifferentiableAt ℝ (fun y ↦ e k *ᵥ ((-I) • partialX k φ y)) x := fun k _ ↦
    differentiableAt_mulVec_complex (e k) ((differentiable_partialX hφ k x).const_smul (-I))
  have hdx : ∀ j : Fin 3, partialX j (fun y ↦ ∑ k : Fin 3, e k *ᵥ ((-I) • partialX k φ y)) x =
      ∑ k : Fin 3, e k *ᵥ ((-I) • partialX j (partialX k φ) x) := fun j ↦ by
    rw [partialX_sum Finset.univ hterm j]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [partialX_mulVec_complex (e k) (f := fun y ↦ (-I) • partialX k φ y)
        ((differentiable_partialX hφ k x).const_smul (-I)) j,
        partialX_smul (differentiable_partialX hφ k x) (-I) j]
  have hI2 : (-I : ℂ) * (-I) = -1 := by ring_nf; rw [I_sq]
  simp only [hdx]
  simp only [Finset.smul_sum, Matrix.mulVec_sum, Matrix.mulVec_smul, smul_smul, hI2, neg_one_smul,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  rw [laplacian3_def]
  simp only [Fin.sum_univ_three, hsq, Matrix.one_mulVec]
  have h10 : e 1 * e 0 = -(e 0 * e 1) := hanti (by decide)
  have h20 : e 2 * e 0 = -(e 0 * e 2) := hanti (by decide)
  have h21 : e 2 * e 1 = -(e 1 * e 2) := hanti (by decide)
  rw [partialX_comm hφ 1 0 x, partialX_comm hφ 2 0 x, partialX_comm hφ 2 1 x, h10, h20, h21]
  simp only [Matrix.neg_mulVec, neg_neg]
  abel

/-- Action of `llOp` on `joinSpinor ψ η` produces the coupled Lévy-Leblond system. -/
theorem llOp_joinSpinor {e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} (E : ℂ)
    {ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    (hψ : Differentiable ℝ ψ) (hη : Differentiable ℝ η) (x : Fin 3 → ℝ) :
    llOp e E (fun y ↦ joinSpinor (ψ y) (η y)) x =
      joinSpinor
        ((∑ j : Fin 3, e j *ᵥ ((-I) • partialX j ψ x)) + (2 * I) • η x)
        ((∑ j : Fin 3, e j *ᵥ ((-I) • partialX j η x)) - (I * E) • ψ x) := by
  simp only [llOp, llL_eq_block, llM_eq_block, llN_eq_block, partialX_joinSpinor (hψ x) (hη x),
    joinSpinor_smul, blockMat4_mulVec_joinSpinor, Matrix.zero_mulVec, smul_zero, zero_add, add_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec, Fin.sum_univ_three, joinSpinor_add]
  exact congrArg₂ joinSpinor (by abel)
    (by ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)

private lemma llOp'_joinSpinor {e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} (E : ℂ)
    {u v : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    llOp' e E (fun y ↦ joinSpinor (u y) (v y)) x =
      joinSpinor
        (-(∑ j : Fin 3, e j *ᵥ ((-I) • partialX j u x)) + (2 * I) • v x)
        (-(∑ j : Fin 3, e j *ᵥ ((-I) • partialX j v x)) - (I * E) • u x) := by
  simp only [llOp', llL'_eq_block, llM'_eq_block, llN'_eq_block, partialX_joinSpinor hu hv,
    joinSpinor_smul, blockMat4_mulVec_joinSpinor, Matrix.zero_mulVec, smul_zero, zero_add, add_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Fin.sum_univ_three, joinSpinor_add]
  exact congrArg₂ joinSpinor (by abel)
    (by ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring)

/-- Vanishing of `llOp` on `joinSpinor ψ η` is equivalent to `IsLevyLeblondCoupled`. -/
theorem llOp_joinSpinor_eq_zero_iff {e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} (E : ℂ)
    {ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    (hψ : Differentiable ℝ ψ) (hη : Differentiable ℝ η) :
    (∀ x, llOp e E (fun y ↦ joinSpinor (ψ y) (η y)) x = 0) ↔
      IsLevyLeblondCoupled e E ψ η := by
  simp only [llOp_joinSpinor E hψ hη, joinSpinor_eq_zero_iff, IsLevyLeblondCoupled, forall_and]

/-- Differential-operator factorization on `C²` four-component spinors:
`llOp' e E (llOp e E Ψ) = (2 E + ∇²) Ψ`. -/
theorem llOp'_comp_llOp {e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hsq : ∀ j, e j * e j = 1) (hanti : ∀ {i j}, i ≠ j → e i * e j = -(e j * e i))
    (E : ℂ) {Ψ : (Fin 3 → ℝ) → (Fin 4 → ℂ)} (hΨ : ContDiff ℝ 2 Ψ) (x : Fin 3 → ℝ) :
    llOp' e E (llOp e E Ψ) x = (2 * E) • Ψ x + laplacian3 Ψ x := by
  let ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ) := fun y ↦ upperSpinor (Ψ y)
  let η : (Fin 3 → ℝ) → (Fin 2 → ℂ) := fun y ↦ lowerSpinor (Ψ y)
  have hψ : ContDiff ℝ 2 ψ := contDiff_upperSpinor hΨ
  have hη : ContDiff ℝ 2 η := contDiff_lowerSpinor hΨ
  have hΨ_eq : Ψ = fun y ↦ joinSpinor (ψ y) (η y) := funext fun y ↦ (joinSpinor_upper_lower _).symm
  let u : (Fin 3 → ℝ) → (Fin 2 → ℂ) :=
    fun y ↦ (∑ j : Fin 3, e j *ᵥ ((-I) • partialX j ψ y)) + (2 * I) • η y
  let v : (Fin 3 → ℝ) → (Fin 2 → ℂ) :=
    fun y ↦ (∑ j : Fin 3, e j *ᵥ ((-I) • partialX j η y)) - (I * E) • ψ y
  have hOp : llOp e E Ψ = fun y ↦ joinSpinor (u y) (v y) := funext fun y ↦ by
    conv_lhs => rw [hΨ_eq]
    exact llOp_joinSpinor E (hψ.differentiable two_ne_zero) (hη.differentiable two_ne_zero) y
  have hDψ : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin 3, e j *ᵥ ((-I) • partialX j ψ y)) x :=
    DifferentiableAt.fun_sum fun j _ ↦
      differentiableAt_mulVec_complex (e j) ((differentiable_partialX hψ j x).const_smul (-I))
  have hDη : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin 3, e j *ᵥ ((-I) • partialX j η y)) x :=
    DifferentiableAt.fun_sum fun j _ ↦
      differentiableAt_mulVec_complex (e j) ((differentiable_partialX hη j x).const_smul (-I))
  have hu : DifferentiableAt ℝ u x :=
    hDψ.fun_add ((hη.differentiable two_ne_zero x).const_smul (2 * I))
  have hv : DifferentiableAt ℝ v x :=
    hDη.fun_sub ((hψ.differentiable two_ne_zero x).const_smul (I * E))
  have hdu : ∀ j, partialX j u x =
      partialX j (fun y ↦ ∑ k : Fin 3, e k *ᵥ ((-I) • partialX k ψ y)) x +
        (2 * I) • partialX j η x := fun j ↦ by
    rw [partialX_add (g := fun y ↦ (2 * I) • η y) hDψ
      ((hη.differentiable two_ne_zero x).const_smul (2 * I)) j,
      partialX_smul (hη.differentiable two_ne_zero x) (2 * I) j]
  have hdv : ∀ j, partialX j v x =
      partialX j (fun y ↦ ∑ k : Fin 3, e k *ᵥ ((-I) • partialX k η y)) x -
        (I * E) • partialX j ψ x := fun j ↦ by
    rw [partialX_sub (g := fun y ↦ (I * E) • ψ y) hDη
      ((hψ.differentiable two_ne_zero x).const_smul (I * E)) j,
      partialX_smul (hψ.differentiable two_ne_zero x) (I * E) j]
  rw [hOp, llOp'_joinSpinor E hu hv]
  conv_rhs => rw [hΨ_eq, laplacian3_joinSpinor hψ hη x, joinSpinor_smul, joinSpinor_add]
  congr 1
  · have h1 : ∑ j : Fin 3, e j *ᵥ ((-I) • partialX j u x) =
        -laplacian3 ψ x + ∑ j : Fin 3, e j *ᵥ ((-I) • ((2 * I) • partialX j η x)) := by
      simp only [hdu, smul_add, Matrix.mulVec_add, Finset.sum_add_distrib]
      rw [clifford_dirac_sq hsq hanti hψ x]
    rw [h1]
    ext a
    simp only [v, Fin.sum_univ_three, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf; rw [I_sq]; ring
  · have h2 : ∑ j : Fin 3, e j *ᵥ ((-I) • partialX j v x) =
        -laplacian3 η x - ∑ j : Fin 3, e j *ᵥ ((-I) • ((I * E) • partialX j ψ x)) := by
      simp only [hdv, smul_sub, Matrix.mulVec_sub, Finset.sum_sub_distrib]
      rw [clifford_dirac_sq hsq hanti hη x]
    rw [h2]
    ext a
    simp only [u, Fin.sum_univ_three, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf; rw [I_sq]; ring

/-- Any `C²` pair `(ψ, η)` solving the coupled Lévy-Leblond system solves the stationary
four-component (and componentwise two-component) Schrödinger equation. -/
theorem levyLeblond_coupled_implies_schrodinger {e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hsq : ∀ j, e j * e j = 1) (hanti : ∀ {i j}, i ≠ j → e i * e j = -(e j * e i))
    (E : ℂ) {ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    (hψ : ContDiff ℝ 2 ψ) (hη : ContDiff ℝ 2 η)
    (hc : IsLevyLeblondCoupled e E ψ η) :
    IsStationarySchrodinger4 E (fun x ↦ joinSpinor (ψ x) (η x)) ∧
      IsStationarySchrodinger2 E ψ ∧ IsStationarySchrodinger2 E η := by
  let Ψ : (Fin 3 → ℝ) → (Fin 4 → ℂ) := fun x ↦ joinSpinor (ψ x) (η x)
  have hOp0 : llOp e E Ψ = 0 := funext fun x ↦
    (llOp_joinSpinor_eq_zero_iff E (hψ.differentiable two_ne_zero)
      (hη.differentiable two_ne_zero)).mpr hc x
  have h4 : IsStationarySchrodinger4 E Ψ := fun x ↦ by
    have hfac := llOp'_comp_llOp hsq hanti E (contDiff_joinSpinor hψ hη) x
    have hzero : llOp' e E 0 x = 0 := by
      change E • (llL' *ᵥ 0) + (∑ j : Fin 3, llM' e j *ᵥ ((-I) • partialX j (fun _ ↦ 0) x)) +
        llN' *ᵥ 0 = 0
      simp
    rw [hOp0, hzero] at hfac
    have hlap : laplacian3 Ψ x = -((2 * E) • Ψ x) := eq_neg_of_add_eq_zero_right hfac.symm
    rw [hlap, smul_neg, ← neg_smul, smul_smul]
    congr 1; ring
  refine ⟨h4, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa [Ψ, laplacian3_joinSpinor hψ hη x, joinSpinor_smul] using congrArg upperSpinor (h4 x)
  · simpa [Ψ, laplacian3_joinSpinor hψ hη x, joinSpinor_smul] using congrArg lowerSpinor (h4 x)

/-- Given any `C²` two-component solution `ψ` of `-(1/2) ∇² ψ = E ψ`, there exists a unique
companion spinor `η = (i/2) ∑ j, e_j (-i ∂_{x_j} ψ)` such that `(ψ, η)` satisfies the coupled
Lévy-Leblond system. -/
theorem levyLeblond_lift_of_schrodinger {e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hsq : ∀ j, e j * e j = 1) (hanti : ∀ {i j}, i ≠ j → e i * e j = -(e j * e i))
    (E : ℂ) {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    (hψ : ContDiff ℝ 2 ψ) (hsol : IsStationarySchrodinger2 E ψ) :
    let η : (Fin 3 → ℝ) → (Fin 2 → ℂ) :=
      fun x ↦ (I / 2 : ℂ) • ∑ k : Fin 3, e k *ᵥ ((-I) • partialX k ψ x)
    IsLevyLeblondCoupled e E ψ η ∧
      ∀ η' : (Fin 3 → ℝ) → (Fin 2 → ℂ), IsLevyLeblondCoupled e E ψ η' → η' = η := by
  intro η
  have ha : ∀ x, (∑ j : Fin 3, e j *ᵥ ((-I) • partialX j ψ x)) + (2 * I) • η x = 0 := fun x ↦ by
    simp only [η, smul_smul]
    have h2I : (2 * I) * (I / 2 : ℂ) = -1 := by ring_nf; rw [I_sq]
    rw [h2I, neg_one_smul, add_neg_cancel]
  have hb : ∀ x, (∑ j : Fin 3, e j *ᵥ ((-I) • partialX j η x)) - (I * E) • ψ x = 0 := fun x ↦ by
    have hD : DifferentiableAt ℝ (fun y ↦ ∑ k : Fin 3, e k *ᵥ ((-I) • partialX k ψ y)) x :=
      DifferentiableAt.fun_sum fun k _ ↦
        differentiableAt_mulVec_complex (e k) ((differentiable_partialX hψ k x).const_smul (-I))
    have hdx : ∀ j, partialX j η x =
        (I / 2 : ℂ) • partialX j (fun y ↦ ∑ k : Fin 3, e k *ᵥ ((-I) • partialX k ψ y)) x :=
      fun j ↦ partialX_smul hD (I / 2 : ℂ) j
    have hLHS : ∑ j : Fin 3, e j *ᵥ ((-I) • partialX j η x) =
        (I / 2 : ℂ) • (-laplacian3 ψ x) := by
      rw [← clifford_dirac_sq hsq hanti hψ x, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [hdx j, smul_comm (-I) (I / 2 : ℂ), Matrix.mulVec_smul]
    rw [hLHS, smul_neg, ← neg_smul]
    have hE : -(I / 2 : ℂ) • laplacian3 ψ x = (I * E) • ψ x := by
      have h1 := congrArg (I • ·) (hsol x)
      simp only [smul_smul] at h1
      convert h1 using 2; ring
    rw [hE, sub_self]
  refine ⟨⟨ha, hb⟩, fun η' hη' ↦ ?_⟩
  ext x i
  have h1 := congrFun (hη'.1 x) i
  have h2 := congrFun (ha x) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
  have hdiff : (2 * I) * (η' x i - η x i) = 0 := by linear_combination h1 - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
    (mul_ne_zero (by norm_num) Complex.I_ne_zero))

/-- Standard Pauli specialization of the five-index Lévy-Leblond anticommutation relations. -/
theorem levyLeblond_pauli_anticomm (a b : Fin 5) :
    llM5Family' pauliMat a * llM5Family pauliMat b +
      llM5Family' pauliMat b * llM5Family pauliMat a =
      (if a = b then (-2 : ℂ) else 0) • 1 :=
  llM5Family'_mul_add pauliMat_mul_self pauliMat_anticomm a b

/-- Standard Pauli specialization of the Lévy-Leblond algebraic symbol factorization. -/
theorem levyLeblond_pauli_factorization (E : ℂ) (p : Fin 3 → ℂ) :
    (E • llL' + (∑ j : Fin 3, p j • llM' pauliMat j) + llN') *
      (E • llL + (∑ j : Fin 3, p j • llM pauliMat j) + llN) =
      (2 * E - ∑ j : Fin 3, p j ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  ll_symbol_factorization pauliMat_mul_self pauliMat_anticomm E p

/-- Standard Pauli specialization: coupled Lévy-Leblond spinors satisfy the four-component
stationary Schrödinger equation. -/
theorem levyLeblond_pauli_coupled_implies_schrodinger (E : ℂ)
    {ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    (hψ : ContDiff ℝ 2 ψ) (hη : ContDiff ℝ 2 η)
    (hc : IsLevyLeblondCoupled pauliMat E ψ η) :
    IsStationarySchrodinger4 E (fun x ↦ joinSpinor (ψ x) (η x)) ∧
      IsStationarySchrodinger2 E ψ ∧ IsStationarySchrodinger2 E η :=
  levyLeblond_coupled_implies_schrodinger pauliMat_mul_self pauliMat_anticomm E hψ hη hc

/-- Standard Pauli specialization: unique Lévy-Leblond lift of any `C²` two-component
Schrödinger solution `ψ`. -/
theorem levyLeblond_pauli_lift_of_schrodinger (E : ℂ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    (hψ : ContDiff ℝ 2 ψ) (hsol : IsStationarySchrodinger2 E ψ) :
    let η : (Fin 3 → ℝ) → (Fin 2 → ℂ) :=
      fun x ↦ (I / 2 : ℂ) • ∑ k : Fin 3, pauliMat k *ᵥ ((-I) • partialX k ψ x)
    IsLevyLeblondCoupled pauliMat E ψ η ∧
      ∀ η' : (Fin 3 → ℝ) → (Fin 2 → ℂ), IsLevyLeblondCoupled pauliMat E ψ η' → η' = η :=
  levyLeblond_lift_of_schrodinger pauliMat_mul_self pauliMat_anticomm E hψ hsol

/-- Counterexample showing that an arbitrary smooth nonzero four-component solution
`Ψ = (ψ, η)` of `-(1/2) ∇² Ψ = E Ψ` need not satisfy the coupled Lévy-Leblond system:
taking `E = 1/2`, `ψ = 0`, and `η(x) = (exp(i x₀), 0)` solves `-(1/2) ∇² Ψ = (1/2) Ψ`
while violating equation `(a)` for every matrix triple `e`. -/
theorem counterexample_levyLeblond_arbitrary_spinor (e : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (E : ℂ) (ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)),
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧
      (∃ x, joinSpinor (ψ x) (η x) ≠ 0) ∧
      IsStationarySchrodinger4 E (fun x ↦ joinSpinor (ψ x) (η x)) ∧
      ¬ IsLevyLeblondCoupled e E ψ η := by
  let E : ℂ := 1 / 2
  let ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ) := fun _ ↦ 0
  let η : (Fin 3 → ℝ) → (Fin 2 → ℂ) :=
    fun x i ↦ if i = 0 then Complex.exp (I * Complex.ofReal (x 0)) else 0
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_const
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).contDiff)).cexp
    · exact contDiff_const
  have hne : ∃ x, joinSpinor (ψ x) (η x) ≠ 0 := ⟨0, fun h ↦ by
    have h0 := congrFun ((joinSpinor_eq_zero_iff (ψ 0) (η 0)).mp h).2 0; simp [η] at h0⟩
  have hη_dx : ∀ (j : Fin 3) (x : Fin 3 → ℝ), partialX j η x = if j = 0 then I • η x else 0 := by
    intro j x
    let L0 : (Fin 3 → ℝ) →L[ℝ] ℂ :=
      I • (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)))
    have hexp0 : HasFDerivAt Complex.exp
        (Complex.exp (L0 x) • ContinuousLinearMap.id ℝ ℂ) (L0 x) := by
      convert (Complex.hasDerivAt_exp (L0 x)).hasFDerivAt.restrictScalars ℝ using 1
      ext z; simp [mul_comm]
    have hpi : HasFDerivAt η
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then
            (Complex.exp (L0 x) • ContinuousLinearMap.id ℝ ℂ).comp L0
          else 0) x := by
      rw [hasFDerivAt_pi]; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        exact hexp0.comp x L0.hasFDerivAt
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : (1 : Fin 2) ≠ 0))]
        exact hasFDerivAt_const (0 : ℂ) x
    ext i; rw [partialX_def, hpi.fderiv]
    fin_cases i <;> fin_cases j <;> simp [η, L0, mul_comm]
  have hη_lap : ∀ x, laplacian3 η x = -η x := fun x ↦ by
    have h0 : partialX 0 η = fun y ↦ I • η y := funext fun y ↦ by simpa using hη_dx 0 y
    have h1 : partialX 1 η = fun _ ↦ 0 := funext fun y ↦ by simpa using hη_dx 1 y
    have h2 : partialX 2 η = fun _ ↦ 0 := funext fun y ↦ by simpa using hη_dx 2 y
    simp only [laplacian3_def, Fin.sum_univ_three, h0, h1, h2, partialX_const, add_zero]
    rw [partialX_smul ((hη_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
      two_ne_zero x) I 0, hη_dx 0 x]
    simp [smul_smul]
  have hsol : IsStationarySchrodinger4 E (fun x ↦ joinSpinor (ψ x) (η x)) := fun x ↦ by
    have hψ0 : ∀ j, partialX j ψ = ψ := fun j ↦ funext (partialX_const j 0)
    rw [laplacian3_joinSpinor (hψ_cd.of_le (by simp)) (hη_cd.of_le (by simp)) x, hη_lap x,
      show laplacian3 ψ x = 0 by simp [laplacian3_def, hψ0, ψ],
      joinSpinor_smul, joinSpinor_smul]
    congr 1 <;> simp [E, ψ]
  have hnot : ¬ IsLevyLeblondCoupled e E ψ η := fun hc ↦ by
    have h0 := congrFun (hc.1 0) 0
    have hdx0 : ∀ j : Fin 3, partialX j ψ 0 = 0 := fun j ↦ partialX_const j 0 0
    simp only [hdx0, smul_zero, Matrix.mulVec_zero, Finset.sum_const_zero, zero_add,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, η, ↓reduceIte, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one] at h0
    exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero) h0
  exact ⟨E, ψ, η, hψ_cd, hη_cd, hne, hsol, hnot⟩

/-! ### `γ`-deformed Lévy-Leblond linearization (`|γ| < 1`) -/

/-- Five-index Lévy-Leblond anticommutation relations for the `γ`-deformed generators `eGamma γ`
(`|γ| < 1`). -/
theorem levyLeblond_eGamma_anticomm {γ : ℝ} (hγ : |γ| < 1) (a b : Fin 5) :
    llM5Family' (eGamma γ) a * llM5Family (eGamma γ) b +
      llM5Family' (eGamma γ) b * llM5Family (eGamma γ) a =
      (if a = b then (-2 : ℂ) else 0) • 1 :=
  llM5Family'_mul_add (eGamma_mul_self hγ) (eGamma_anticomm γ) a b

/-- Algebraic Lévy-Leblond symbol factorization for the `γ`-deformed generators `eGamma γ`
(`|γ| < 1`). -/
theorem levyLeblond_eGamma_factorization {γ : ℝ} (hγ : |γ| < 1) (E : ℂ) (p : Fin 3 → ℂ) :
    (E • llL' + (∑ j : Fin 3, p j • llM' (eGamma γ) j) + llN') *
      (E • llL + (∑ j : Fin 3, p j • llM (eGamma γ) j) + llN) =
      (2 * E - ∑ j : Fin 3, p j ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  ll_symbol_factorization (eGamma_mul_self hγ) (eGamma_anticomm γ) E p

/-- Coupled `γ`-deformed Lévy-Leblond equations (`|γ| < 1`) imply the stationary four-component
Schrödinger equation. -/
theorem levyLeblond_eGamma_coupled_implies_schrodinger {γ : ℝ} (hγ : |γ| < 1) (E : ℂ)
    {ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    (hψ : ContDiff ℝ 2 ψ) (hη : ContDiff ℝ 2 η)
    (hc : IsLevyLeblondCoupled (eGamma γ) E ψ η) :
    IsStationarySchrodinger4 E (fun x ↦ joinSpinor (ψ x) (η x)) ∧
      IsStationarySchrodinger2 E ψ ∧ IsStationarySchrodinger2 E η :=
  levyLeblond_coupled_implies_schrodinger (eGamma_mul_self hγ) (eGamma_anticomm γ) E hψ hη hc

/-- Unique `γ`-deformed Lévy-Leblond lift of any `C²` two-component Schrödinger solution `ψ`
for any `|γ| < 1`. -/
theorem levyLeblond_eGamma_lift_of_schrodinger {γ : ℝ} (hγ : |γ| < 1) (E : ℂ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    (hψ : ContDiff ℝ 2 ψ) (hsol : IsStationarySchrodinger2 E ψ) :
    let η : (Fin 3 → ℝ) → (Fin 2 → ℂ) :=
      fun x ↦ (I / 2 : ℂ) • ∑ k : Fin 3, eGamma γ k *ᵥ ((-I) • partialX k ψ x)
    IsLevyLeblondCoupled (eGamma γ) E ψ η ∧
      ∀ η' : (Fin 3 → ℝ) → (Fin 2 → ℂ),
        IsLevyLeblondCoupled (eGamma γ) E ψ η' → η' = η :=
  levyLeblond_lift_of_schrodinger (eGamma_mul_self hγ) (eGamma_anticomm γ) E hψ hsol

/-- Non-vacuity witness for `IsLevyLeblondCoupled (eGamma γ)`: for every `|γ| < 1`, the plane wave
`ψ(x) = (exp(i x₀), 0)ᵀ` lifts to a smooth nonzero solution `(ψ, η)` of both the `γ`-deformed
coupled Lévy-Leblond system at `E = 1/2` and the stationary 4-component Schrödinger equation. -/
theorem levyLeblond_coupled_nonvacuous {γ : ℝ} (hγ : |γ| < 1) :
    ∃ (ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)),
      ContDiff ℝ 2 ψ ∧ (∃ x, ψ x ≠ 0) ∧
      IsLevyLeblondCoupled (eGamma γ) (1 / 2 : ℂ) ψ η ∧
      IsStationarySchrodinger4 (1 / 2 : ℂ) (fun x ↦ joinSpinor (ψ x) (η x)) := by
  let ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ) :=
    fun x i ↦ if i = 0 then Complex.exp (I * Complex.ofReal (x 0)) else 0
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).contDiff)).cexp
    · exact contDiff_const
  have hψ_c2 : ContDiff ℝ 2 ψ := hψ_smooth.of_le (by simp)
  have hψ_dx : ∀ (j : Fin 3) (x : Fin 3 → ℝ), partialX j ψ x = if j = 0 then I • ψ x else 0 := by
    intro j x
    let L0 : (Fin 3 → ℝ) →L[ℝ] ℂ :=
      I • (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)))
    have hexp0 : HasFDerivAt Complex.exp
        (Complex.exp (L0 x) • ContinuousLinearMap.id ℝ ℂ) (L0 x) := by
      convert (Complex.hasDerivAt_exp (L0 x)).hasFDerivAt.restrictScalars ℝ using 1
      ext z; simp [mul_comm]
    have hpi : HasFDerivAt ψ
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then (Complex.exp (L0 x) • ContinuousLinearMap.id ℝ ℂ).comp L0 else 0) x := by
      rw [hasFDerivAt_pi]; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        exact hexp0.comp x L0.hasFDerivAt
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : (1 : Fin 2) ≠ 0))]
        exact hasFDerivAt_const (0 : ℂ) x
    ext i; rw [partialX_def, hpi.fderiv]
    fin_cases i <;> fin_cases j <;> simp [ψ, L0, mul_comm]
  have hsol : IsStationarySchrodinger2 (1 / 2 : ℂ) ψ := fun x ↦ by
    have h0 : partialX 0 ψ = fun y ↦ I • ψ y := funext fun y ↦ by simpa using hψ_dx 0 y
    have h1 : partialX 1 ψ = fun _ ↦ 0 := funext fun y ↦ by simpa using hψ_dx 1 y
    have h2 : partialX 2 ψ = fun _ ↦ 0 := funext fun y ↦ by simpa using hψ_dx 2 y
    have hlap : laplacian3 ψ x = -ψ x := by
      simp only [laplacian3_def, Fin.sum_univ_three, h0, h1, h2, partialX_const, add_zero]
      rw [partialX_smul (hψ_c2.differentiable two_ne_zero x) I 0, hψ_dx 0 x]
      simp [smul_smul]
    rw [hlap]; ext i; simp [smul_eq_mul]
  obtain ⟨hc, _⟩ := levyLeblond_eGamma_lift_of_schrodinger hγ (1 / 2 : ℂ) hψ_c2 hsol
  let η : (Fin 3 → ℝ) → (Fin 2 → ℂ) :=
    fun x ↦ (I / 2 : ℂ) • ∑ k : Fin 3, eGamma γ k *ᵥ ((-I) • partialX k ψ x)
  have hη_c2 : ContDiff ℝ 2 η := by
    have hdx0 : (fun x ↦ partialX 0 ψ x) = fun x ↦ I • ψ x :=
      funext fun x ↦ by simpa using hψ_dx 0 x
    have hdx1 : (fun x ↦ partialX 1 ψ x) = fun _ ↦ 0 :=
      funext fun x ↦ by simpa using hψ_dx 1 x
    have hdx2 : (fun x ↦ partialX 2 ψ x) = fun _ ↦ 0 :=
      funext fun x ↦ by simpa using hψ_dx 2 x
    have hη_eq : η = fun x ↦ (I / 2 : ℂ) • (eGamma γ 0 *ᵥ ψ x) := by
      ext x i
      simp only [η, Fin.sum_univ_three, hdx0, hdx1, hdx2, smul_zero, Matrix.mulVec_zero,
        add_zero, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      linear_combination -((eGamma γ 0 *ᵥ ψ x) i * I / 2) * I_sq
    rw [hη_eq]
    have hmul : ContDiff ℝ 2 (fun x ↦ eGamma γ 0 *ᵥ ψ x) := by
      rw [contDiff_pi]
      intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (contDiff_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).contDiff.comp hψ_c2)).add
        (contDiff_const.mul
          ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).contDiff.comp hψ_c2))
    exact (contDiff_const (c := (I / 2 : ℂ))).smul hmul
  have hne : ∃ x, ψ x ≠ 0 := ⟨0, fun h ↦ by
    have h0 := congrFun h 0
    simp [ψ] at h0⟩
  exact ⟨ψ, η, hψ_c2, hne, hc,
    (levyLeblond_eGamma_coupled_implies_schrodinger hγ (1 / 2 : ℂ) hψ_c2 hη_c2 hc).1⟩

end LevyLeblond

end Papers.arxiv_2304_08097
