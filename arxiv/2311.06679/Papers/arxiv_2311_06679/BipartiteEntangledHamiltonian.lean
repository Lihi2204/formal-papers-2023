module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, "Theory of Compression Channels
   for Postselected Quantum Metrology", arXiv:2311.06679 (v1), https://arxiv.org/abs/2311.06679,
   DOI: https://doi.org/10.1103/PhysRevLett.132.250802. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06679.BipartiteWeakEntanglement
import PaperLib.InformationTheory.QuantumEntropy.Multipartite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Entangled Initial States with Non-Interacting Hamiltonians

Formalizes bipartite non-interacting Hamiltonians `H_AB = x (H_A ⊗ I + I ⊗ H_B)` with entangled
initial states constructed from orthogonal energy-preserving subspaces (`LCC-main-v3.tex`,
`L453-L497`, `L861-L1050`), together with the three-qubit benchmark (`L487-L497`, `L1040-L1050`),
under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_06679

open Complex InnerProductSpace
open scoped ComplexOrder Kronecker Matrix

section NonInteractingHamiltonian
variable {m n : Type*}

/-- Non-interacting bipartite Hamiltonian `H_AB = H_A ⊗ I_B + I_A ⊗ H_B` (`L456`, `L866`). -/
def nonInteractingHam [DecidableEq m] [DecidableEq n]
    (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  H_A ⊗ₖ 1 + 1 ⊗ₖ H_B

/-- Definitional expansion of `nonInteractingHam`. -/
theorem nonInteractingHam_def [DecidableEq m] [DecidableEq n]
    (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ) :
    nonInteractingHam H_A H_B = H_A ⊗ₖ 1 + 1 ⊗ₖ H_B := by rfl

@[simp] theorem nonInteractingHam_apply [DecidableEq m] [DecidableEq n]
    (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ) (i j : m × n) :
    nonInteractingHam H_A H_B i j =
      (if i.2 = j.2 then H_A i.1 j.1 else 0) + (if i.1 = j.1 then H_B i.2 j.2 else 0) := by
  simp [nonInteractingHam_def, Matrix.one_apply]

theorem nonInteractingHam_isHermitian [DecidableEq m] [DecidableEq n]
    {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian) :
    (nonInteractingHam H_A H_B).IsHermitian :=
  (kronecker_isHermitian hHA (Matrix.isHermitian_one (n := n))).add
    (kronecker_isHermitian (Matrix.isHermitian_one (n := m)) hHB)

section FiniteNonInt
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Factorization `exp(-i x (H_A ⊗ I + I ⊗ H_B)) = exp(-i x H_A) ⊗ exp(-i x H_B)` (`L892`). -/
theorem exp_neg_I_smul_nonInteractingHam (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ) (x : ℝ) :
    NormedSpace.exp ((-Complex.I * (x : ℂ)) • nonInteractingHam H_A H_B) =
      NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_A) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_B) := by
  rw [nonInteractingHam_def, ← Matrix.kroneckerSum_def, ← Matrix.exp_kroneckerSum]
  congr 1; ext i j
  simp only [Matrix.smul_apply, Matrix.kroneckerSum_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Time-evolved state `|ψ_x^{AB}⟩ = exp(-i x (H_A ⊗ I + I ⊗ H_B)) |ψ_0^{AB}⟩` (`L868`). -/
def entangledNonIntState (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (ψ₀ : EuclideanSpace ℂ (m × n)) (x : ℝ) : EuclideanSpace ℂ (m × n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (NormedSpace.exp ((-Complex.I * (x : ℂ)) • nonInteractingHam H_A H_B)) ψ₀

/-- Definitional expansion of `entangledNonIntState`. -/
theorem entangledNonIntState_def (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (ψ₀ : EuclideanSpace ℂ (m × n)) (x : ℝ) :
    entangledNonIntState H_A H_B ψ₀ x = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (x : ℂ)) • nonInteractingHam H_A H_B)) ψ₀ := by rfl

@[simp] theorem entangledNonIntState_zero (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (ψ₀ : EuclideanSpace ℂ (m × n)) :
    entangledNonIntState H_A H_B ψ₀ 0 = ψ₀ := by simp [entangledNonIntState_def]

/-- Derivative `|∂_x ψ_x^{AB}⟩ = -i H_AB exp(-i x H_AB) |ψ_0^{AB}⟩` (`L883`). -/
def entangledNonIntDeriv (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (ψ₀ : EuclideanSpace ℂ (m × n)) (x : ℝ) : EuclideanSpace ℂ (m × n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    ((-Complex.I • nonInteractingHam H_A H_B) *
      NormedSpace.exp ((-Complex.I * (x : ℂ)) • nonInteractingHam H_A H_B)) ψ₀

/-- Definitional expansion of `entangledNonIntDeriv`. -/
theorem entangledNonIntDeriv_def (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (ψ₀ : EuclideanSpace ℂ (m × n)) (x : ℝ) :
    entangledNonIntDeriv H_A H_B ψ₀ x = Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((-Complex.I • nonInteractingHam H_A H_B) *
        NormedSpace.exp ((-Complex.I * (x : ℂ)) • nonInteractingHam H_A H_B)) ψ₀ := by rfl

@[simp] theorem entangledNonIntDeriv_zero (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (ψ₀ : EuclideanSpace ℂ (m × n)) :
    entangledNonIntDeriv H_A H_B ψ₀ 0 =
      -Complex.I • Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀ := by
  simp [entangledNonIntDeriv_def]

theorem hasDerivAt_entangledNonIntState (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (ψ₀ : EuclideanSpace ℂ (m × n)) (x : ℝ) :
    HasDerivAt (entangledNonIntState H_A H_B ψ₀)
      (entangledNonIntDeriv H_A H_B ψ₀ x) x :=
  hasDerivAt_toEuclideanCLM_exp_neg_I_smul_apply (nonInteractingHam H_A H_B) ψ₀ x

theorem norm_entangledNonIntState {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ (m × n)} (hψ₀ : ‖ψ₀‖ = 1) (x : ℝ) :
    ‖entangledNonIntState H_A H_B ψ₀ x‖ = 1 := by
  rw [entangledNonIntState_def,
    norm_toEuclideanCLM_exp_neg_I_smul (nonInteractingHam_isHermitian hHA hHB) x, hψ₀]

private theorem entangledNonIntDeriv_eq_exp_apply (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (ψ₀ : EuclideanSpace ℂ (m × n)) (x : ℝ) :
    entangledNonIntDeriv H_A H_B ψ₀ x =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (x : ℂ)) • nonInteractingHam H_A H_B))
        (entangledNonIntDeriv H_A H_B ψ₀ 0) := by
  rw [entangledNonIntDeriv_def, exp_neg_I_smul_comm_neg_I_smul, map_mul, mul_apply_eq_comp,
    entangledNonIntDeriv_zero]; simp

theorem inner_entangledNonIntState_deriv {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian) (ψ₀ : EuclideanSpace ℂ (m × n))
    (hexp : ⟪ψ₀, Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀⟫_ℂ = 0)
    (x : ℝ) :
    ⟪entangledNonIntState H_A H_B ψ₀ x, entangledNonIntDeriv H_A H_B ψ₀ x⟫_ℂ = 0 := by
  rw [entangledNonIntState_def, entangledNonIntDeriv_eq_exp_apply,
    inner_toEuclideanCLM_exp_neg_I_smul (nonInteractingHam_isHermitian hHA hHB) x,
    entangledNonIntDeriv_zero, inner_smul_right, hexp, mul_zero]

theorem orthDeriv_entangledNonIntState {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian) (ψ₀ : EuclideanSpace ℂ (m × n))
    (hexp : ⟪ψ₀, Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀⟫_ℂ = 0)
    (x : ℝ) :
    orthDeriv (entangledNonIntState H_A H_B ψ₀ x) (entangledNonIntDeriv H_A H_B ψ₀ x) =
      entangledNonIntDeriv H_A H_B ψ₀ x := by
  rw [orthDeriv_def, inner_entangledNonIntState_deriv hHA hHB ψ₀ hexp x, zero_smul, sub_zero]

theorem pureQFI_entangledNonIntState {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ (m × n)} (hψ₀ : ‖ψ₀‖ = 1)
    (hexp : ⟪ψ₀, Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀⟫_ℂ = 0)
    (x : ℝ) :
    pureQFI (entangledNonIntState H_A H_B ψ₀ x) (entangledNonIntDeriv H_A H_B ψ₀ x) =
      4 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀‖ ^ 2 := by
  have hHAB := nonInteractingHam_isHermitian hHA hHB
  rw [pureQFI_def, fubiniStudyMetric_def,
    norm_orthDeriv_sq (norm_entangledNonIntState hHA hHB hψ₀ x),
    inner_entangledNonIntState_deriv hHA hHB ψ₀ hexp x, norm_zero, zero_pow two_ne_zero, sub_zero,
    entangledNonIntDeriv_eq_exp_apply, norm_toEuclideanCLM_exp_neg_I_smul hHAB x,
    entangledNonIntDeriv_zero, norm_smul, norm_neg, Complex.norm_I, one_mul]

omit [DecidableEq m] in
/-- Partial trace invariance under local unitaries `U_A ⊗ U_B` (`L892-L903`). -/
theorem partialTraceRight_kronecker_conj (U_A : Matrix m m ℂ) {U_B : Matrix n n ℂ}
    (hUB : U_Bᴴ * U_B = 1) (M : Matrix (m × n) (m × n) ℂ) :
    ((U_A ⊗ₖ U_B) * M * (U_A ⊗ₖ U_B)ᴴ).partialTraceRight =
      U_A * M.partialTraceRight * U_Aᴴ := by
  classical
  have h1 : U_A ⊗ₖ U_B = (U_A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ U_B) := by
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have h2 : (U_A ⊗ₖ U_B)ᴴ = ((1 : Matrix m m ℂ) ⊗ₖ U_Bᴴ) * (U_Aᴴ ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, one_mul, mul_one]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
  have hassoc : (U_A ⊗ₖ U_B) * M * (U_A ⊗ₖ U_B)ᴴ =
      (U_A ⊗ₖ (1 : Matrix n n ℂ)) * (((1 : Matrix m m ℂ) ⊗ₖ U_B) * M *
        ((1 : Matrix m m ℂ) ⊗ₖ U_Bᴴ)) * (U_Aᴴ ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [h2, h1]; simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.partialTraceRight_mul_kronecker_one,
    Matrix.partialTraceRight_kronecker_one_mul]
  congr 1; congr 1; ext i j
  simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hinner : ∀ k : n,
      (∑ a : m, ∑ b : n,
        (∑ x : m, ∑ y : n, (if i = x then (1 : ℂ) else 0) * U_B k y * M (x, y) (a, b)) *
          ((if a = j then (1 : ℂ) else 0) * U_Bᴴ b k)) =
      ∑ y : n, U_B k y * ∑ b : n, M (i, y) (j, b) * U_Bᴴ b k := fun k ↦ by
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_mul]
      have hL : ∀ b : n,
          (∑ x : m, ∑ y : n, (if i = x then (1 : ℂ) else 0) * U_B k y * M (x, y) (j, b)) =
          ∑ y : n, U_B k y * M (i, y) (j, b) := fun b ↦ by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [Ne.symm hxi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hL, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    · intro a _ haj; simp [haj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hinner]
  calc
    ∑ k : n, ∑ y : n, U_B k y * ∑ b : n, M (i, y) (j, b) * U_Bᴴ b k
        = ∑ y : n, ∑ b : n, (∑ k : n, U_Bᴴ b k * U_B k y) * M (i, y) (j, b) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ y : n, ∑ b : n, (if b = y then (1 : ℂ) else 0) * M (i, y) (j, b) := by
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          exact congrArg (· * M (i, y) (j, b))
            (by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hUB b) y)
    _ = ∑ y : n, M (i, y) (j, y) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_eq_single y]; · simp
          · intro b _ hby; simp [hby]
          · intro hy; exact absurd (Finset.mem_univ y) hy

/-- Partial trace of `U_x^AB H_AB ρ₀ H_AB U_x^AB†` (`L906-L907`). -/
theorem partialTraceRight_nonInteractingHam_sq_conj
    (U_A : Matrix m m ℂ) {U_B : Matrix n n ℂ} (hUB : U_Bᴴ * U_B = 1)
    (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ) (ρ₀ : Matrix (m × n) (m × n) ℂ) :
    ((U_A ⊗ₖ U_B) * (nonInteractingHam H_A H_B * ρ₀ * nonInteractingHam H_A H_B) *
        (U_A ⊗ₖ U_B)ᴴ).partialTraceRight =
      U_A * (H_A * ρ₀.partialTraceRight * H_A +
        H_A * (ρ₀ * (1 ⊗ₖ H_B)).partialTraceRight +
        ((1 ⊗ₖ H_B) * ρ₀).partialTraceRight * H_A +
        ((1 ⊗ₖ H_B) * ρ₀ * (1 ⊗ₖ H_B)).partialTraceRight) * U_Aᴴ := by
  rw [partialTraceRight_kronecker_conj U_A hUB]; congr 1
  have hexp : nonInteractingHam H_A H_B * ρ₀ * nonInteractingHam H_A H_B =
      (H_A ⊗ₖ 1) * ρ₀ * (H_A ⊗ₖ 1) + (H_A ⊗ₖ 1) * (ρ₀ * (1 ⊗ₖ H_B)) +
        ((1 ⊗ₖ H_B) * ρ₀) * (H_A ⊗ₖ 1) + (1 ⊗ₖ H_B) * ρ₀ * (1 ⊗ₖ H_B) := by
    simp only [nonInteractingHam_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [hexp, Matrix.partialTraceRight_add, Matrix.partialTraceRight_add,
    Matrix.partialTraceRight_add, Matrix.partialTraceRight_mul_kronecker_one,
    Matrix.partialTraceRight_kronecker_one_mul, Matrix.partialTraceRight_kronecker_one_mul,
    Matrix.partialTraceRight_mul_kronecker_one]

/-- Partial trace of `U_x^AB H_AB ρ₀ U_x^AB†` (`L913-L914`). -/
theorem partialTraceRight_nonInteractingHam_conj
    (U_A : Matrix m m ℂ) {U_B : Matrix n n ℂ} (hUB : U_Bᴴ * U_B = 1)
    (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ) (ρ₀ : Matrix (m × n) (m × n) ℂ) :
    ((U_A ⊗ₖ U_B) * (nonInteractingHam H_A H_B * ρ₀) * (U_A ⊗ₖ U_B)ᴴ).partialTraceRight =
      U_A * (H_A * ρ₀.partialTraceRight + ((1 ⊗ₖ H_B) * ρ₀).partialTraceRight) * U_Aᴴ := by
  rw [partialTraceRight_kronecker_conj U_A hUB]; congr 1
  rw [nonInteractingHam_def, Matrix.add_mul, Matrix.partialTraceRight_add,
    Matrix.partialTraceRight_kronecker_one_mul]

end FiniteNonInt
end NonInteractingHamiltonian

section OrthogonalSubspaceConstruction
variable {κ m n Ω : Type*}

/-- Normalized orthogonal ket `|φ_k^{⊥A}⟩ = H_A |φ_k^A⟩ / ‖H_A |φ_k^A⟩‖` (`L477`, `L944`). -/
def subspaceOrthKet [Fintype m] [DecidableEq m]
    (H_A : Matrix m m ℂ) (φA : κ → EuclideanSpace ℂ m) (k : κ) : EuclideanSpace ℂ m :=
  (‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)‖ : ℂ)⁻¹ •
    Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)

/-- Rank-one projector `Ẽ_k^A = |φ_k^{⊥A}⟩⟨φ_k^{⊥A}|` (`L965`). -/
def subspaceEtildeK [Fintype m] [DecidableEq m]
    (H_A : Matrix m m ℂ) (φA : κ → EuclideanSpace ℂ m) (k : κ) : Matrix m m ℂ :=
  ketBra (subspaceOrthKet H_A φA k) (subspaceOrthKet H_A φA k)

/-- Sum of active orthogonal projectors `Ẽ_✓^A = ∑_{k ∈ K_pos} Ẽ_k^A` (`L968`). -/
def subspaceEtildeCheck [Fintype m] [DecidableEq m]
    (H_A : Matrix m m ℂ) (φA : κ → EuclideanSpace ℂ m) (K_pos : Finset κ) : Matrix m m ℂ :=
  ∑ k ∈ K_pos, subspaceEtildeK H_A φA k

theorem norm_subspaceOrthKet [Fintype m] [DecidableEq m]
    {H_A : Matrix m m ℂ} {φA : κ → EuclideanSpace ℂ m} {k : κ}
    (hk : Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k) ≠ 0) :
    ‖subspaceOrthKet H_A φA k‖ = 1 := by
  rw [subspaceOrthKet, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]

theorem inner_subspaceOrthKet_eq_zero [Fintype m] [DecidableEq m]
    {H_A : Matrix m m ℂ} {φA : κ → EuclideanSpace ℂ m}
    (hHA_perp : ∀ k l, k ≠ l →
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k),
        Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0)
    {k l : κ} (hkl : k ≠ l) :
    ⟪subspaceOrthKet H_A φA k, subspaceOrthKet H_A φA l⟫_ℂ = 0 := by
  rw [subspaceOrthKet, subspaceOrthKet, inner_smul_left, inner_smul_right, hHA_perp k l hkl,
    mul_zero, mul_zero]

theorem inner_subspaceOrthKet_phiA_eq_zero [Fintype m] [DecidableEq m]
    {H_A : Matrix m m ℂ} {φA : κ → EuclideanSpace ℂ m}
    (hHA_orth : ∀ k l, ⟪φA k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0)
    (k l : κ) :
    ⟪subspaceOrthKet H_A φA k, φA l⟫_ℂ = 0 := by
  have h : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k), φA l⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hHA_orth l k, map_zero]
  rw [subspaceOrthKet, inner_smul_left, h, mul_zero]

private theorem ketBra_sum_posSemidef {ι : Type*} (I : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) (u : ι → EuclideanSpace ℂ m) :
    (∑ i ∈ I, (w i : ℂ) • ketBra (u i) (u i)).PosSemidef := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((ketBra_self_posSemidef (u a)).smul
      (by exact_mod_cast hw a (Finset.mem_insert_self a s))).add
      (ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))

private theorem posSemidef_unitary_conj [Fintype m] {U M : Matrix m m ℂ} (hM : M.PosSemidef) :
    (U * M * Uᴴ).PosSemidef := by
  simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
    hM.conjTranspose_mul_mul_same Uᴴ

section FiniteSubspace
variable [Fintype κ] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Entangled initial state `|ψ_0^{AB}⟩ = ∑_k √p_k |φ_k^A⟩ ⊗ |φ_k^B⟩` (`L468`, `L943`). -/
def entangledSubspaceState (p : κ → ℝ) (φA : κ → EuclideanSpace ℂ m)
    (φB : κ → EuclideanSpace ℂ n) : EuclideanSpace ℂ (m × n) :=
  ∑ k, (Real.sqrt (p k) : ℂ) • ketProd (φA k) (φB k)

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- Definitional expansion of `entangledSubspaceState`. -/
theorem entangledSubspaceState_def (p : κ → ℝ) (φA : κ → EuclideanSpace ℂ m)
    (φB : κ → EuclideanSpace ℂ n) :
    entangledSubspaceState p φA φB =
      ∑ k, (Real.sqrt (p k) : ℂ) • ketProd (φA k) (φB k) := by rfl

omit [DecidableEq m] [DecidableEq n] in
theorem norm_entangledSubspaceState {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    {φA : κ → EuclideanSpace ℂ m} (hφA_norm : ∀ k, ‖φA k‖ = 1)
    {φB : κ → EuclideanSpace ℂ n} (hφB_norm : ∀ k, ‖φB k‖ = 1)
    (hφB_orth : ∀ k l, k ≠ l → ⟪φB k, φB l⟫_ℂ = 0) :
    ‖entangledSubspaceState p φA φB‖ = 1 := by
  classical
  have hdiag : ∀ k, (Real.sqrt (p k) : ℂ) *
      ∑ l, (Real.sqrt (p l) : ℂ) * (⟪φA l, φA k⟫_ℂ * ⟪φB l, φB k⟫_ℂ) = (p k : ℂ) := fun k ↦ by
    rw [Finset.sum_eq_single k]
    · simp only [inner_self_eq_norm_sq_to_K, hφA_norm k, hφB_norm k,
        RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, one_pow, mul_one,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
    · intro l _ hlk; simp [hφB_orth l k hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have h1 : ⟪entangledSubspaceState p φA φB, entangledSubspaceState p φA φB⟫_ℂ = 1 := by
    simp only [entangledSubspaceState_def, inner_sum, sum_inner, inner_smul_left,
      inner_smul_right, inner_ketProd, Complex.conj_ofReal]
    rw [Finset.sum_congr rfl fun k _ ↦ hdiag k, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h1
  have h1' : ‖entangledSubspaceState p φA φB‖ ^ 2 = 1 := by exact_mod_cast h1
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)

/-- Vanishing cross expectation `⟨ψ_0^{AB} | H_A ⊗ H_B | ψ_0^{AB}⟩ = 0` (`L950`). -/
theorem inner_entangledSubspaceState_kronecker_eq_zero (p : κ → ℝ)
    (φA : κ → EuclideanSpace ℂ m) (φB : κ → EuclideanSpace ℂ n)
    (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (hHA_orth : ∀ k l, ⟪φA k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0) :
    ⟪entangledSubspaceState p φA φB,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (H_A ⊗ₖ H_B) (entangledSubspaceState p φA φB)⟫_ℂ = 0 := by
  simp only [entangledSubspaceState_def, map_sum, map_smul, inner_sum, sum_inner,
    inner_smul_left, inner_smul_right, kronecker_toEuclideanCLM_ketProd, inner_ketProd, hHA_orth,
    zero_mul, mul_zero, Finset.sum_const_zero]

/-- Vanishing expectation `⟨ψ_0^{AB} | H_AB | ψ_0^{AB}⟩ = 0` (`L877-L880`). -/
theorem inner_entangledSubspaceState_nonInteractingHam_eq_zero {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {φA : κ → EuclideanSpace ℂ m} (hφA_norm : ∀ k, ‖φA k‖ = 1)
    (hφA_orth : ∀ k l, k ≠ l → ⟪φA k, φA l⟫_ℂ = 0)
    (φB : κ → EuclideanSpace ℂ n)
    (H_A : Matrix m m ℂ) {H_B : Matrix n n ℂ} (hHB : H_B.IsHermitian)
    (hHA_orth : ∀ k l, ⟪φA k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0)
    (hHB_avg : ∑ k, p k * (⟪φB k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)⟫_ℂ).re = 0) :
    ⟪entangledSubspaceState p φA φB,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B)
        (entangledSubspaceState p φA φB)⟫_ℂ = 0 := by
  classical
  have hA0 : ⟪entangledSubspaceState p φA φB,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (H_A ⊗ₖ (1 : Matrix n n ℂ))
        (entangledSubspaceState p φA φB)⟫_ℂ = 0 := by
    simp only [entangledSubspaceState_def, map_sum, map_smul, inner_sum, sum_inner,
      inner_smul_left, inner_smul_right, kronecker_toEuclideanCLM_ketProd, inner_ketProd, hHA_orth,
      zero_mul, mul_zero, Finset.sum_const_zero]
  have hdiagB : ∀ k, (Real.sqrt (p k) : ℂ) *
      ∑ l, (Real.sqrt (p l) : ℂ) * (⟪φA l, φA k⟫_ℂ *
        ⟪φB l, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)⟫_ℂ) =
      (p k : ℂ) * ⟪φB k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)⟫_ℂ := fun k ↦ by
    rw [Finset.sum_eq_single k]
    · simp only [inner_self_eq_norm_sq_to_K, hφA_norm k, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_one, one_pow, one_mul, ← mul_assoc, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hp k)]
    · intro l _ hlk; simp [hφA_orth l k hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hreal : ∀ k, ⟪φB k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)⟫_ℂ =
      ((⟪φB k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)⟫_ℂ).re : ℂ) := fun k ↦ by
    refine (Complex.conj_eq_iff_re.mp ?_).symm
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      Matrix.adjoint_toEuclideanCLM, hHB.eq]
  have hB0 : ⟪entangledSubspaceState p φA φB,
      Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix m m ℂ) ⊗ₖ H_B)
        (entangledSubspaceState p φA φB)⟫_ℂ = 0 := by
    simp only [entangledSubspaceState_def, map_sum, map_smul, inner_sum, sum_inner,
      inner_smul_left, inner_smul_right, kronecker_toEuclideanCLM_ketProd, inner_ketProd,
      map_one, one_apply_eq_self, Complex.conj_ofReal]
    rw [Finset.sum_congr rfl fun k _ ↦ hdiagB k,
      Finset.sum_congr rfl fun k _ ↦ congrArg ((p k : ℂ) * ·) (hreal k)]
    have hcast : (∑ k, ((p k : ℂ) *
        ((⟪φB k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)⟫_ℂ).re : ℂ))) =
        ((∑ k, p k * (⟪φB k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)⟫_ℂ).re : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, hHB_avg, Complex.ofReal_zero]
  rw [nonInteractingHam_def, map_add, add_apply, inner_add_right, hA0, hB0, add_zero]

private theorem nonInteractingHam_apply_entangledSubspaceState (p : κ → ℝ)
    (φA : κ → EuclideanSpace ℂ m) (φB : κ → EuclideanSpace ℂ n)
    (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B)
        (entangledSubspaceState p φA φB) =
      ∑ k, (Real.sqrt (p k) : ℂ) •
        (ketProd (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)) (φB k) +
          ketProd (φA k) (Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k))) := by
  simp only [entangledSubspaceState_def, nonInteractingHam_def, map_add, map_sum, map_smul,
    add_apply, kronecker_toEuclideanCLM_ketProd, map_one, one_apply_eq_self]

/-- Exact pre-selection QFI `I(ρ_x^{AB}) = 4 (δh_A^2 + δh_B^2)` (`L469`, `L955`). -/
theorem pureQFI_entangledSubspaceState {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    {φA : κ → EuclideanSpace ℂ m} (hφA_norm : ∀ k, ‖φA k‖ = 1)
    (hφA_orth : ∀ k l, k ≠ l → ⟪φA k, φA l⟫_ℂ = 0)
    {φB : κ → EuclideanSpace ℂ n} (hφB_norm : ∀ k, ‖φB k‖ = 1)
    (hφB_orth : ∀ k l, k ≠ l → ⟪φB k, φB l⟫_ℂ = 0)
    {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian)
    (hHA_orth : ∀ k l, ⟪φA k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0)
    (hHB_avg : ∑ k, p k * (⟪φB k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)⟫_ℂ).re = 0)
    (x : ℝ) :
    let ψ₀ := entangledSubspaceState p φA φB
    pureQFI (entangledNonIntState H_A H_B ψ₀ x) (entangledNonIntDeriv H_A H_B ψ₀ x) =
      4 * ((∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)‖ ^ 2) +
        (∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)‖ ^ 2)) := by
  classical
  intro ψ₀
  have hexp := inner_entangledSubspaceState_nonInteractingHam_eq_zero hp hφA_norm
    hφA_orth φB H_A hHB hHA_orth hHB_avg
  rw [pureQFI_entangledNonIntState hHA hHB
    (norm_entangledSubspaceState hp hsum hφA_norm hφB_norm hφB_orth) hexp x]
  congr 1
  have hnorm_sq : ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀‖ ^ 2 : ℝ) : ℂ) =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hdiag : ∀ k, (Real.sqrt (p k) : ℂ) * ∑ l, (Real.sqrt (p l) : ℂ) *
      ⟪ketProd (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)) (φB l) +
          ketProd (φA l) (Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB l)),
        ketProd (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)) (φB k) +
          ketProd (φA k) (Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k))⟫_ℂ =
      ((p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)‖ ^ 2 +
        p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
    rw [Finset.sum_eq_single k]
    · have horth1 : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k), φA k⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hHA_orth k k, map_zero]
      simp only [inner_add_left, inner_add_right, inner_ketProd, hHA_orth k k, horth1,
        zero_mul, add_zero, zero_add]
      simp only [inner_self_eq_norm_sq_to_K, hφA_norm k, hφB_norm k,
        RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, one_pow, mul_one, one_mul,
        ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
      push_cast; ring
    · intro l _ hlk
      have horthA : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l), φA k⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hHA_orth k l, map_zero]
      simp only [inner_add_left, inner_add_right, inner_ketProd, hHA_orth l k, horthA,
        hφA_orth l k hlk, hφB_orth l k hlk, zero_mul, mul_zero, add_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hcalc : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀⟫_ℂ =
      (((∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)‖ ^ 2) +
        (∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)‖ ^ 2) : ℝ) : ℂ) := by
    rw [nonInteractingHam_apply_entangledSubspaceState]
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [Finset.sum_congr rfl fun k _ ↦ hdiag k]
    push_cast; rw [← Finset.sum_add_distrib]
  exact_mod_cast hnorm_sq.trans hcalc

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- Reduced initial state `ϱ_0^A = Tr_B(|ψ_0^{AB}⟩⟨ψ_0^{AB}|) = ∑_k p_k |φ_k^A⟩⟨φ_k^A|` (`L942`). -/
theorem partialTraceRight_entangledSubspaceState {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (φA : κ → EuclideanSpace ℂ m) {φB : κ → EuclideanSpace ℂ n}
    (hφB_norm : ∀ k, ‖φB k‖ = 1) (hφB_orth : ∀ k l, k ≠ l → ⟪φB k, φB l⟫_ℂ = 0) :
    (ketBra (entangledSubspaceState p φA φB) (entangledSubspaceState p φA φB)).partialTraceRight =
      ∑ k, (p k : ℂ) • ketBra (φA k) (φA k) := by
  classical
  ext i j
  simp only [entangledSubspaceState_def, Matrix.partialTraceRight_apply, ketBra_apply,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ketProd_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Matrix.sum_apply,
    Matrix.smul_apply]
  calc
    ∑ b : n, (∑ k, (Real.sqrt (p k) : ℂ) * (φA k i * φB k b)) *
        ∑ l, (Real.sqrt (p l) : ℂ) * (starRingEnd ℂ (φA l j) * starRingEnd ℂ (φB l b))
        = ∑ k, ∑ l, ((Real.sqrt (p k) : ℂ) * (Real.sqrt (p l) : ℂ) *
            φA k i * starRingEnd ℂ (φA l j)) * ⟪φB l, φB k⟫_ℂ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ k, (p k : ℂ) * (φA k i * starRingEnd ℂ (φA k j)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · simp only [inner_self_eq_norm_sq_to_K, hφB_norm k, RCLike.ofReal_eq_complex_ofReal,
              Complex.ofReal_one, one_pow, mul_one]
            have hsq : (Real.sqrt (p k) : ℂ) * (Real.sqrt (p k) : ℂ) = (p k : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
            calc
              (Real.sqrt (p k) : ℂ) * (Real.sqrt (p k) : ℂ) * φA k i * starRingEnd ℂ (φA k j)
                  = ((Real.sqrt (p k) : ℂ) * (Real.sqrt (p k) : ℂ)) *
                      (φA k i * starRingEnd ℂ (φA k j)) := by ring
              _ = (p k : ℂ) * (φA k i * starRingEnd ℂ (φA k j)) := by rw [hsq]
          · intro l _ hlk; simp [hφB_orth l k hlk]
          · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem ketBra_exp_apply (U : Matrix (m × n) (m × n) ℂ)
    (u v : EuclideanSpace ℂ (m × n)) :
    ketBra (Matrix.toEuclideanCLM (𝕜 := ℂ) U u) (Matrix.toEuclideanCLM (𝕜 := ℂ) U v) =
      U * ketBra u v * Uᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [ketBra_apply, Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private theorem trace_unitary_conj_mul {U : Matrix m m ℂ} (hU : Uᴴ * U = 1)
    (A B : Matrix m m ℂ) :
    ((U * A * Uᴴ) * (U * B * Uᴴ)).trace = (A * B).trace := by
  calc
    ((U * A * Uᴴ) * (U * B * Uᴴ)).trace
        = (U * (A * (Uᴴ * U) * B) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (Uᴴ * U * (A * (Uᴴ * U) * B)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (A * B).trace := by rw [hU, one_mul, mul_one]

private theorem ketBra_entangledNonIntDeriv_state (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (ψ₀ : EuclideanSpace ℂ (m × n)) (x : ℝ) :
    let U_A := NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_A)
    let U_B := NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_B)
    ketBra (entangledNonIntDeriv H_A H_B ψ₀ x) (entangledNonIntState H_A H_B ψ₀ x) =
      (-Complex.I) • ((U_A ⊗ₖ U_B) *
        ketBra (Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀) ψ₀ *
        (U_A ⊗ₖ U_B)ᴴ) := by
  intro U_A U_B
  have hv : entangledNonIntDeriv H_A H_B ψ₀ x = (-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ)
      (U_A ⊗ₖ U_B) (Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀) := by
    rw [entangledNonIntDeriv_def, exp_neg_I_smul_comm_neg_I_smul,
      ← exp_neg_I_smul_nonInteractingHam, Matrix.mul_smul, map_smul, map_mul,
      smul_apply, mul_apply_eq_comp]
  rw [hv, ketBra_smul_left, entangledNonIntState_def, exp_neg_I_smul_nonInteractingHam,
    ketBra_exp_apply]

private theorem ketBra_orthDeriv_entangledNonIntState {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian) (ψ₀ : EuclideanSpace ℂ (m × n))
    (hexp : ⟪ψ₀, Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀⟫_ℂ = 0)
    (x : ℝ) :
    let U_A := NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_A)
    let U_B := NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_B)
    ketBra (orthDeriv (entangledNonIntState H_A H_B ψ₀ x) (entangledNonIntDeriv H_A H_B ψ₀ x))
        (orthDeriv (entangledNonIntState H_A H_B ψ₀ x) (entangledNonIntDeriv H_A H_B ψ₀ x)) =
      (U_A ⊗ₖ U_B) *
        ketBra (Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀) *
        (U_A ⊗ₖ U_B)ᴴ := by
  intro U_A U_B
  rw [orthDeriv_entangledNonIntState hHA hHB ψ₀ hexp x]
  have hv : entangledNonIntDeriv H_A H_B ψ₀ x = (-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ)
      (U_A ⊗ₖ U_B) (Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀) := by
    rw [entangledNonIntDeriv_def, exp_neg_I_smul_comm_neg_I_smul,
      ← exp_neg_I_smul_nonInteractingHam, Matrix.mul_smul, map_smul, map_mul,
      smul_apply, mul_apply_eq_comp]
  rw [hv, ketBra_smul_left, ketBra_smul_right, smul_smul, Complex.star_def, map_neg,
    Complex.conj_I, neg_neg, neg_mul, Complex.I_mul_I, neg_neg, one_smul, ketBra_exp_apply]

/-- Vanishing reduced state overlap `Tr_A(ϱ_x^A Ẽ_{k,x}^A) = 0` (`L997`, `L1006`). -/
theorem trace_state_subspaceEtildeK {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {φA : κ → EuclideanSpace ℂ m} {φB : κ → EuclideanSpace ℂ n}
    (hφB_norm : ∀ k, ‖φB k‖ = 1) (hφB_orth : ∀ k l, k ≠ l → ⟪φB k, φB l⟫_ℂ = 0)
    {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian)
    (hHA_orth : ∀ k l, ⟪φA k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0)
    (k : κ) (x : ℝ) :
    let U_A := NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_A)
    let E_kx := U_A * subspaceEtildeK H_A φA k * U_Aᴴ
    let ψ_x := entangledNonIntState H_A H_B (entangledSubspaceState p φA φB) x
    (E_kx * (ketBra ψ_x ψ_x).partialTraceRight).trace = 0 := by
  intro U_A E_kx ψ_x
  have hU_A : U_Aᴴ * U_A = 1 := exp_neg_I_smul_conjTranspose_mul_self hHA x
  have hU_B : (NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_B))ᴴ *
      NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_B) = 1 :=
    exp_neg_I_smul_conjTranspose_mul_self hHB x
  dsimp only [ψ_x]
  rw [entangledNonIntState_def, exp_neg_I_smul_nonInteractingHam, ketBra_exp_apply,
    partialTraceRight_kronecker_conj U_A hU_B,
    partialTraceRight_entangledSubspaceState hp φA hφB_norm hφB_orth,
    trace_unitary_conj_mul hU_A, subspaceEtildeK, Matrix.mul_sum]
  simp [ketBra_mul_ketBra, inner_subspaceOrthKet_phiA_eq_zero hHA_orth]

/-- Vanishing cross-term overlap `Tr_A(𝒞_x^A Ẽ_{k,x}^A) = 0` (`L991`, `L1006`). -/
theorem trace_cross_subspaceEtildeK {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {φA : κ → EuclideanSpace ℂ m} {φB : κ → EuclideanSpace ℂ n}
    (hφB_norm : ∀ k, ‖φB k‖ = 1) (hφB_orth : ∀ k l, k ≠ l → ⟪φB k, φB l⟫_ℂ = 0)
    {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian)
    (hHA_orth : ∀ k l, ⟪φA k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0)
    (k : κ) (x : ℝ) :
    let U_A := NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_A)
    let E_kx := U_A * subspaceEtildeK H_A φA k * U_Aᴴ
    let ψ_x := entangledNonIntState H_A H_B (entangledSubspaceState p φA φB) x
    let ψ'_x := entangledNonIntDeriv H_A H_B (entangledSubspaceState p φA φB) x
    (E_kx * (ketBra (orthDeriv ψ_x ψ'_x) ψ_x).partialTraceRight).trace = 0 := by
  intro U_A E_kx ψ_x ψ'_x
  set ψ₀ := entangledSubspaceState p φA φB
  have hU_A : U_Aᴴ * U_A = 1 := exp_neg_I_smul_conjTranspose_mul_self hHA x
  have hU_B : (NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_B))ᴴ *
      NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_B) = 1 :=
    exp_neg_I_smul_conjTranspose_mul_self hHB x
  have horth : ketBra (orthDeriv ψ_x ψ'_x) ψ_x =
      ketBra ψ'_x ψ_x + (-⟪ψ_x, ψ'_x⟫_ℂ) • ketBra ψ_x ψ_x := by
    rw [orthDeriv_def]; ext i j; simp [ketBra_apply]; ring
  rw [horth, Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul, Matrix.mul_add,
    mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
    trace_state_subspaceEtildeK hp hφB_norm hφB_orth hHA hHB hHA_orth k x, smul_zero, add_zero,
    ketBra_entangledNonIntDeriv_state, Matrix.partialTraceRight_smul,
    partialTraceRight_kronecker_conj U_A hU_B, mul_smul_comm, Matrix.trace_smul,
    trace_unitary_conj_mul hU_A, ← trace_kronecker_one_mul_eq_trace_mul_partialTraceRight,
    Matrix.trace_mul_comm, trace_ketBra_mul]
  have hsym : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (subspaceEtildeK H_A φA k ⊗ₖ (1 : Matrix n n ℂ))) :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mpr (by
      rw [Matrix.adjoint_toEuclideanCLM,
        (kronecker_isHermitian (show (subspaceEtildeK H_A φA k).IsHermitian from
          ketBra_self_isHermitian _) (Matrix.isHermitian_one (n := n))).eq])
  have hzero : Matrix.toEuclideanCLM (𝕜 := ℂ)
      (subspaceEtildeK H_A φA k ⊗ₖ (1 : Matrix n n ℂ)) ψ₀ = 0 := by
    simp only [ψ₀, entangledSubspaceState_def, map_sum, map_smul, kronecker_toEuclideanCLM_ketProd,
      subspaceEtildeK, toEuclideanCLM_ketBra, rankOne_apply,
      inner_subspaceOrthKet_phiA_eq_zero hHA_orth, zero_smul, ketProd_zero_left, smul_zero,
      Finset.sum_const_zero]
  rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.isSelfAdjoint_iff'.mp hsym,
    hzero, inner_zero_left, smul_zero]

/-- Orthogonal-derivative overlap `Tr_A(ϱ_x^{⊥A} Ẽ_{✓,x}^A) = δh_A^2 / (δh_A^2 + δh_B^2)`
(`L994`, `L1010`). -/
theorem trace_orthProj_subspaceEtildeCheck {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    {φA : κ → EuclideanSpace ℂ m} (hφA_norm : ∀ k, ‖φA k‖ = 1)
    (hφA_orth : ∀ k l, k ≠ l → ⟪φA k, φA l⟫_ℂ = 0)
    {φB : κ → EuclideanSpace ℂ n} (hφB_norm : ∀ k, ‖φB k‖ = 1)
    (hφB_orth : ∀ k l, k ≠ l → ⟪φB k, φB l⟫_ℂ = 0)
    {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian)
    (hHA_orth : ∀ k l, ⟪φA k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0)
    (hHA_perp : ∀ k l, k ≠ l →
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k),
        Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0)
    (hHB_avg : ∑ k, p k * (⟪φB k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)⟫_ℂ).re = 0)
    {K_pos : Finset κ} (hK_pos : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k) ≠ 0 → k ∈ K_pos)
    (hK_pos_ne : ∀ k ∈ K_pos, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k) ≠ 0)
    (hpos : 0 < (∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)‖ ^ 2) +
      (∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)‖ ^ 2))
    (x : ℝ) :
    let U_A := NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_A)
    let E_check_x := U_A * subspaceEtildeCheck H_A φA K_pos * U_Aᴴ
    let ψ_x := entangledNonIntState H_A H_B (entangledSubspaceState p φA φB) x
    let ψ'_x := entangledNonIntDeriv H_A H_B (entangledSubspaceState p φA φB) x
    (E_check_x * (ketBra (normOrthDeriv ψ_x ψ'_x)
      (normOrthDeriv ψ_x ψ'_x)).partialTraceRight).trace.re =
      (∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)‖ ^ 2) /
        ((∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)‖ ^ 2) +
          (∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)‖ ^ 2)) := by
  classical
  intro U_A E_check_x ψ_x ψ'_x
  set ψ₀ := entangledSubspaceState p φA φB
  set δhA_sq := ∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)‖ ^ 2
  set δhB_sq := ∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)‖ ^ 2
  have hU_A : U_Aᴴ * U_A = 1 := exp_neg_I_smul_conjTranspose_mul_self hHA x
  have hU_B : (NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_B))ᴴ *
      NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_B) = 1 :=
    exp_neg_I_smul_conjTranspose_mul_self hHB x
  have hexp := inner_entangledSubspaceState_nonInteractingHam_eq_zero hp hφA_norm
    hφA_orth φB H_A hHB hHA_orth hHB_avg
  have hqfi := pureQFI_entangledSubspaceState hp hsum hφA_norm hφA_orth hφB_norm hφB_orth
    hHA hHB hHA_orth hHB_avg x
  have hfsm : fubiniStudyMetric ψ_x ψ'_x = δhA_sq + δhB_sq := by
    have h1 := hqfi; dsimp only at h1; rw [pureQFI_def] at h1; linarith
  have hkb_orth : ketBra (orthDeriv ψ_x ψ'_x) (orthDeriv ψ_x ψ'_x) =
      ((δhA_sq + δhB_sq : ℝ) : ℂ) •
        ketBra (normOrthDeriv ψ_x ψ'_x) (normOrthDeriv ψ_x ψ'_x) := by
    rw [← hfsm]; conv_lhs => rw [orthDeriv_eq_smul_normOrthDeriv ψ_x ψ'_x]
    rw [ketBra_smul_left, ketBra_smul_right, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (fubiniStudyMetric_nonneg ψ_x ψ'_x)]
  have hnum : (E_check_x * (ketBra (orthDeriv ψ_x ψ'_x)
      (orthDeriv ψ_x ψ'_x)).partialTraceRight).trace.re = δhA_sq := by
    rw [ketBra_orthDeriv_entangledNonIntState hHA hHB ψ₀ hexp x,
      partialTraceRight_kronecker_conj U_A hU_B, trace_unitary_conj_mul hU_A,
      ← trace_kronecker_one_mul_eq_trace_mul_partialTraceRight, Matrix.trace_mul_comm,
      trace_ketBra_mul]
    have hproj : Matrix.toEuclideanCLM (𝕜 := ℂ) (subspaceEtildeCheck H_A φA K_pos ⊗ₖ 1)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀) =
        ∑ l ∈ K_pos, (Real.sqrt (p l) : ℂ) •
          ketProd (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)) (φB l) := by
      rw [nonInteractingHam_apply_entangledSubspaceState]
      simp only [map_sum, map_smul, map_add, kronecker_toEuclideanCLM_ketProd, map_one,
        one_apply_eq_self]
      rw [← Finset.sum_subset (Finset.subset_univ K_pos)]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_; congr 1
        have hzB : Matrix.toEuclideanCLM (𝕜 :=
          ℂ) (subspaceEtildeCheck H_A φA K_pos) (φA l) = 0 := by
          simp [subspaceEtildeCheck, subspaceEtildeK, map_sum, toEuclideanCLM_ketBra,
            inner_subspaceOrthKet_phiA_eq_zero hHA_orth]
        have heqA : Matrix.toEuclideanCLM (𝕜 := ℂ) (subspaceEtildeCheck H_A φA K_pos)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)) =
            Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l) := by
          simp only [subspaceEtildeCheck, subspaceEtildeK, map_sum, sum_apply,
            toEuclideanCLM_ketBra, rankOne_apply]
          rw [Finset.sum_eq_single l]
          · simp only [subspaceOrthKet, inner_smul_left, smul_smul, inner_self_eq_norm_sq_to_K,
              RCLike.ofReal_eq_complex_ofReal, map_inv₀, Complex.conj_ofReal]
            have hn : (‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)‖ : ℂ) ≠ 0 := by
              exact_mod_cast norm_ne_zero_iff.mpr (hK_pos_ne l hl)
            have heq : ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)‖ : ℂ)⁻¹ *
                (‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)‖ : ℂ) ^ 2) *
                (‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)‖ : ℂ)⁻¹ = 1 := by field_simp [hn]
            rw [heq, one_smul]
          · intro r _ hrl
            rw [subspaceOrthKet, inner_smul_left, hHA_perp r l hrl, mul_zero, zero_smul]
          · intro hnl; exact absurd hl hnl
        rw [hzB, ketProd_zero_left, add_zero, heqA]
      · intro l _ hnl
        have hzA : Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l) = 0 := by
          by_contra hne; exact hnl (hK_pos l hne)
        have hzB : Matrix.toEuclideanCLM (𝕜 :=
          ℂ) (subspaceEtildeCheck H_A φA K_pos) (φA l) = 0 := by
          simp [subspaceEtildeCheck, subspaceEtildeK, map_sum, toEuclideanCLM_ketBra,
            inner_subspaceOrthKet_phiA_eq_zero hHA_orth]
        simp [hzA, hzB]
    rw [hproj, nonInteractingHam_apply_entangledSubspaceState]
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Complex.re_sum]
    have hterm_K : ∀ l ∈ K_pos,
        ((Real.sqrt (p l) : ℂ) * ∑ r, (Real.sqrt (p r) : ℂ) *
          ⟪ketProd (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA r)) (φB r) +
              ketProd (φA r) (Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB r)),
            ketProd (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)) (φB l)⟫_ℂ).re =
        p l * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)‖ ^ 2 := fun l hl ↦ by
      rw [Finset.sum_eq_single l]
      · have horth1 : ⟪φA l, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0 := hHA_orth l l
        simp only [inner_add_left, inner_ketProd, horth1, zero_mul, add_zero,
          inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (hp l)]
        rw [norm_ketProd, hφB_norm l, mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      · intro r _ hrl
        have h1 : ⟪φB r, φB l⟫_ℂ = 0 := hφB_orth r l hrl
        simp only [inner_add_left, inner_ketProd, h1, hHA_perp r l hrl, hHA_orth r l, mul_zero,
          zero_mul, add_zero]
      · intro hnl; exact absurd (Finset.mem_univ l) hnl
    rw [Finset.sum_congr rfl hterm_K]
    exact Finset.sum_subset (Finset.subset_univ K_pos) fun l _ hnl ↦ by
      have hzA : Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l) = 0 := by
        by_contra hne; exact hnl (hK_pos l hne)
      simp [hzA]
  rw [hkb_orth, Matrix.partialTraceRight_smul, mul_smul_comm, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, mul_comm] at hnum
  exact (eq_div_iff hpos.ne').mpr hnum

private theorem bessel_finset_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (I : Finset ι) {e : ι → H} (he_norm : ∀ i ∈ I, ‖e i‖ = 1)
    (he_orth : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪e i, e j⟫_ℂ = 0) (x : H) :
    ∑ i ∈ I, ‖⟪e i, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let p : H := ∑ i ∈ I, ⟪e i, x⟫_ℂ • e i
  have hsub : ∀ i ∈ I, ⟪e i, x - p⟫_ℂ = 0 := fun i hi ↦ by
    simp only [p, inner_sub_right, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · simp [inner_self_eq_norm_sq_to_K, he_norm i hi]
    · intro j hj hji; simp [he_orth i hi j hj (Ne.symm hji)]
    · intro hni; exact absurd hi hni
  have hpr : ⟪p, x - p⟫_ℂ = 0 := by
    simp only [p, sum_inner, inner_smul_left]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hsub i hi, mul_zero]
  have hp_norm : ‖p‖ ^ 2 = ∑ i ∈ I, ‖⟪e i, x⟫_ℂ‖ ^ 2 := by
    have h1 : ((‖p‖ ^ 2 : ℝ) : ℂ) = ⟪p, p⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h2 : ⟪p, p⟫_ℂ = ∑ i ∈ I, ((‖⟪e i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [p, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [inner_self_eq_norm_sq_to_K, he_norm i hi, RCLike.ofReal_one, one_pow, mul_one]
        rw [Complex.mul_conj', Complex.ofReal_pow]
      · intro j hj hji; simp [he_orth j hj i hi hji]
      · intro hni; exact absurd hi hni
    exact_mod_cast h1.trans h2
  have hx := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (x - p) hpr
  rw [add_sub_cancel, ← sq, ← sq, ← sq, hp_norm] at hx; linarith [sq_nonneg ‖x - p‖]

/-- Positive semidefiniteness of `I - ∑_{i ∈ I} w_i |e_i⟩⟨e_i|` for orthonormal `e_i` and
`w_i ≤ 1`. -/
theorem one_sub_orthonormal_sum_posSemidef {ι : Type*} (I : Finset ι)
    {e : ι → EuclideanSpace ℂ m} (he_norm : ∀ i ∈ I, ‖e i‖ = 1)
    (he_orth : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪e i, e j⟫_ℂ = 0)
    {w : ι → ℝ} (hw : ∀ i ∈ I, w i ≤ 1) :
    (1 - ∑ i ∈ I, (w i : ℂ) • ketBra (e i) (e i)).PosSemidef := by
  rw [posSemidef_iff_nonneg_toEuclideanCLM, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_complex]; intro x
  have hcn (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsq : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hinner : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ)
      (1 - ∑ i ∈ I, (w i : ℂ) • ketBra (e i) (e i)) x, x⟫_ℂ =
      ((‖x‖ ^ 2 - ∑ i ∈ I, w i * ‖⟪e i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [map_sub, map_one, map_sum, map_smul, sub_apply, one_apply_eq_self,
      sum_apply, smul_apply, toEuclideanCLM_ketBra, rankOne_apply,
      inner_sub_left, sum_inner, inner_smul_left, Complex.conj_ofReal, hsq]
    simp_rw [hcn]; push_cast; rfl
  rw [hinner]; refine ⟨rfl, ?_⟩
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  have hle : ∑ i ∈ I, w i * ‖⟪e i, x⟫_ℂ‖ ^ 2 ≤ ∑ i ∈ I, ‖⟪e i, x⟫_ℂ‖ ^ 2 :=
    Finset.sum_le_sum fun i hi ↦ mul_le_of_le_one_left (sq_nonneg _) (hw i hi)
  linarith [bessel_finset_norm_sq I he_norm he_orth x]

/-- Approximate LCC POVM on subsystem `A` (`L475`, `L1021`), completed outside `S` via
`completeSubsystemPOVM`. -/
def entangledSubspacePOVM [Fintype Ω] (H_A : Matrix m m ℂ) (φA : κ → EuclideanSpace ℂ m)
    (K_pos K_supp : Finset κ) (S : Finset Ω) (r : Ω → κ → ℝ) (ε : ℝ) (x : ℝ) :
    Ω → Matrix m m ℂ :=
  let U_A := NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_A)
  completeSubsystemPOVM S fun ω ↦
    U_A * ((∑ k ∈ K_pos, (r ω k : ℂ) • subspaceEtildeK H_A φA k) +
      (ε : ℂ) • ∑ k ∈ K_supp, ketBra (φA k) (φA k)) * U_Aᴴ

omit [Fintype κ] in
theorem entangledSubspacePOVM_isPOVM [Fintype Ω] {H_A : Matrix m m ℂ} (hHA : H_A.IsHermitian)
    {φA : κ → EuclideanSpace ℂ m} {K_pos K_supp : Finset κ}
    (hφA_norm : ∀ k ∈ K_supp, ‖φA k‖ = 1)
    (hφA_orth : ∀ k ∈ K_supp, ∀ l ∈ K_supp, k ≠ l → ⟪φA k, φA l⟫_ℂ = 0)
    (hHA_pos : ∀ k ∈ K_pos, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k) ≠ 0)
    (hHA_orth : ∀ k l, ⟪φA k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0)
    (hHA_perp : ∀ k ∈ K_pos, ∀ l ∈ K_pos, k ≠ l →
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k),
        Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0)
    {S : Finset Ω} (hS : S ≠ Finset.univ) {r : Ω → κ → ℝ}
    (hr_nonneg : ∀ ω ∈ S, ∀ k ∈ K_pos, 0 ≤ r ω k)
    (hr_sum : ∀ k ∈ K_pos, ∑ ω ∈ S, r ω k = 1)
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε_le : (S.card : ℝ) * ε ≤ 1) (x : ℝ) :
    Matrix.IsPOVM (entangledSubspacePOVM H_A φA K_pos K_supp S r ε x) := by
  classical
  set U_A := NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_A)
  refine isPOVM_completeSubsystemPOVM hS ?_ ?_
  · intro ω hω
    refine posSemidef_unitary_conj ?_
    refine (ketBra_sum_posSemidef K_pos (hr_nonneg ω hω) (subspaceOrthKet H_A φA)).add ?_
    have hεC : (0 : ℂ) ≤ (ε : ℂ) := by exact_mod_cast hε_nonneg
    simpa [Complex.ofReal_one] using
      (ketBra_sum_posSemidef K_supp (fun _ _ ↦ zero_le_one) φA).smul hεC
  · have hsum_R : (∑ ω ∈ S, U_A * ((∑ k ∈ K_pos, (r ω k : ℂ) • subspaceEtildeK H_A φA k) +
        (ε : ℂ) • ∑ k ∈ K_supp, ketBra (φA k) (φA k)) * U_Aᴴ) =
        U_A * (subspaceEtildeCheck H_A φA K_pos +
          (((S.card : ℝ) * ε : ℝ) : ℂ) • ∑ k ∈ K_supp, ketBra (φA k) (φA k)) * U_Aᴴ := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; congr 2
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      have h1 : (∑ k ∈ K_pos, ∑ ω ∈ S, (r ω k : ℂ) • subspaceEtildeK H_A φA k) =
          subspaceEtildeCheck H_A φA K_pos := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, hr_sum k hk, Complex.ofReal_one, one_smul]
      have h2 : (∑ _ ∈ S, (ε : ℂ) • ∑ k ∈ K_supp, ketBra (φA k) (φA k)) =
          (((S.card : ℝ) * ε : ℝ) : ℂ) • ∑ k ∈ K_supp, ketBra (φA k) (φA k) := by
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Complex.ofReal_mul,
          Complex.ofReal_natCast]
      rw [h1, h2]
    have hU_mul : U_A * (1 : Matrix m m ℂ) * U_Aᴴ = 1 := by
      rw [mul_one]; exact exp_neg_I_smul_mul_conjTranspose hHA x
    rw [hsum_R, ← hU_mul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine posSemidef_unitary_conj ?_
    let I : Finset (↥K_pos ⊕ ↥K_supp) := Finset.univ
    let e : ↥K_pos ⊕ ↥K_supp → EuclideanSpace ℂ m :=
      Sum.elim (fun k ↦ subspaceOrthKet H_A φA k.1) (fun k ↦ φA k.1)
    let w : ↥K_pos ⊕ ↥K_supp → ℝ :=
      Sum.elim (fun _ ↦ 1) (fun _ ↦ (S.card : ℝ) * ε)
    have he_norm : ∀ i ∈ I, ‖e i‖ = 1 := fun i _ ↦ by
      rcases i with k | k
      · exact norm_subspaceOrthKet (hHA_pos k.1 k.2)
      · exact hφA_norm k.1 k.2
    have he_orth : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪e i, e j⟫_ℂ = 0 := fun i _ j _ hij ↦ by
      rcases i with k | k <;> rcases j with l | l
      · have hkl : k.1 ≠ l.1 := fun h ↦ hij (congrArg Sum.inl (Subtype.ext h))
        simp only [e, Sum.elim_inl, subspaceOrthKet, inner_smul_left, inner_smul_right,
          hHA_perp k.1 k.2 l.1 l.2 hkl, mul_zero]
      · exact inner_subspaceOrthKet_phiA_eq_zero hHA_orth k.1 l.1
      · rw [← inner_conj_symm]
        simp only [e, Sum.elim_inl, Sum.elim_inr,
          inner_subspaceOrthKet_phiA_eq_zero hHA_orth l.1 k.1, map_zero]
      · exact hφA_orth k.1 k.2 l.1 l.2 (fun h ↦ hij (congrArg Sum.inr (Subtype.ext h)))
    have hw : ∀ i ∈ I, w i ≤ 1 := fun i _ ↦ by
      rcases i with _ | _
      · exact le_rfl
      · exact hε_le
    have hsum_eq : ∑ i ∈ I, (w i : ℂ) • ketBra (e i) (e i) =
        subspaceEtildeCheck H_A φA K_pos +
          (((S.card : ℝ) * ε : ℝ) : ℂ) • ∑ k ∈ K_supp, ketBra (φA k) (φA k) := by
      simp only [I, Fintype.sum_sum_type, e, w, Sum.elim_inl, Sum.elim_inr,
        subspaceEtildeCheck, subspaceEtildeK, Complex.ofReal_one, one_smul, Finset.smul_sum]
      rw [Finset.sum_coe_sort K_pos (fun k ↦ ketBra (subspaceOrthKet H_A φA k)
        (subspaceOrthKet H_A φA k)),
        Finset.sum_coe_sort K_supp (fun k ↦ (((S.card : ℝ) * ε : ℝ) : ℂ) • ketBra (φA k) (φA k))]
    rw [← hsum_eq]
    exact one_sub_orthonormal_sum_posSemidef I he_norm he_orth hw

/-- Exact outcome probability, classical Fisher information, QFI loss, capacity, and gain for
`entangledSubspacePOVM` with `K_supp = Finset.univ` (`L484-L485`, `L1012`, `L1030-L1038`). -/
theorem entangledSubspace_metrics [Fintype Ω]
    {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    {φA : κ → EuclideanSpace ℂ m} (hφA_norm : ∀ k, ‖φA k‖ = 1)
    (hφA_orth : ∀ k l, k ≠ l → ⟪φA k, φA l⟫_ℂ = 0)
    {φB : κ → EuclideanSpace ℂ n} (hφB_norm : ∀ k, ‖φB k‖ = 1)
    (hφB_orth : ∀ k l, k ≠ l → ⟪φB k, φB l⟫_ℂ = 0)
    {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian)
    (hHA_orth : ∀ k l, ⟪φA k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0)
    (hHA_perp : ∀ k l, k ≠ l →
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k),
        Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)⟫_ℂ = 0)
    (hHB_avg : ∑ k, p k * (⟪φB k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)⟫_ℂ).re = 0)
    {K_pos : Finset κ} (hK_pos : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k) ≠ 0 → k ∈ K_pos)
    (hK_pos_ne : ∀ k ∈ K_pos, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k) ≠ 0)
    {S : Finset Ω} (hS : S ≠ Finset.univ)
    {r : Ω → κ → ℝ} (hr_nonneg : ∀ ω ∈ S, ∀ k ∈ K_pos, 0 ≤ r ω k)
    (hr_sum : ∀ k ∈ K_pos, ∑ ω ∈ S, r ω k = 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : (S.card : ℝ) * ε ≤ 1)
    (hpos : 0 < (∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)‖ ^ 2) +
      (∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)‖ ^ 2))
    (x : ℝ) :
    let ψ_x := entangledNonIntState H_A H_B (entangledSubspaceState p φA φB) x
    let ψ'_x := entangledNonIntDeriv H_A H_B (entangledSubspaceState p φA φB) x
    let E_A := entangledSubspacePOVM H_A φA K_pos Finset.univ S r ε x
    let E_AB := fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E_A ω ⊗ₖ (1 : Matrix n n ℂ))
    let δhA_sq := ∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)‖ ^ 2
    let δhB_sq := ∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)‖ ^ 2
    Matrix.IsPOVM E_A ∧
      (∀ ω ∈ S, outcomeProb ψ_x E_AB ω = ε) ∧
      (∀ ω ∈ S, clOutcomeQFI ψ_x ψ'_x E_AB ω = 0) ∧
      compressionLoss ψ_x ψ'_x E_AB S =
        (1 - (S.card : ℝ) * ε) * δhB_sq / (δhA_sq + δhB_sq) ∧
      compressionCapacity ψ_x E_AB S = ((S.card : ℝ) * ε)⁻¹ ∧
      compressionGain ψ_x ψ'_x E_AB S =
        (1 - compressionLoss ψ_x ψ'_x E_AB S) / ε := by
  classical
  intro ψ_x ψ'_x E_A E_AB δhA_sq δhB_sq
  set ψ₀ := entangledSubspaceState p φA φB
  set U_A := NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_A)
  have hU_A : U_Aᴴ * U_A = 1 := exp_neg_I_smul_conjTranspose_mul_self hHA x
  have hU_B : (NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_B))ᴴ *
      NormedSpace.exp ((-Complex.I * (x : ℂ)) • H_B) = 1 :=
    exp_neg_I_smul_conjTranspose_mul_self hHB x
  have hPOVM := entangledSubspacePOVM_isPOVM (K_supp := Finset.univ) hHA (fun k _ ↦ hφA_norm k)
    (fun k _ l _ hkl ↦ hφA_orth k l hkl) hK_pos_ne hHA_orth
    (fun k _ l _ hkl ↦ hHA_perp k l hkl) hS hr_nonneg hr_sum hε_pos.le hε_le x
  have hexp := inner_entangledSubspaceState_nonInteractingHam_eq_zero hp hφA_norm
    hφA_orth φB H_A hHB hHA_orth hHB_avg
  have hqfi := pureQFI_entangledSubspaceState hp hsum hφA_norm hφA_orth hφB_norm hφB_orth
    hHA hHB hHA_orth hHB_avg x
  have hρ_x : (ketBra ψ_x ψ_x).partialTraceRight =
      U_A * (∑ l, (p l : ℂ) • ketBra (φA l) (φA l)) * U_Aᴴ := by
    dsimp only [ψ_x]
    rw [entangledNonIntState_def, exp_neg_I_smul_nonInteractingHam, ketBra_exp_apply,
      partialTraceRight_kronecker_conj U_A hU_B,
      partialTraceRight_entangledSubspaceState hp φA hφB_norm hφB_orth]
  have hprob : ∀ ω ∈ S, outcomeProb ψ_x E_AB ω = ε := fun ω hω ↦ by
    rw [outcomeProb_kronecker_one, hρ_x, show E_A ω =
        U_A * ((∑ k ∈ K_pos, (r ω k : ℂ) • subspaceEtildeK H_A φA k) +
          (ε : ℂ) • ∑ k, ketBra (φA k) (φA k)) * U_Aᴴ from
        completeSubsystemPOVM_of_mem hω, trace_unitary_conj_mul hU_A, Matrix.add_mul,
      Matrix.trace_add]
    have h1 : ((∑ k ∈ K_pos, (r ω k : ℂ) • subspaceEtildeK H_A φA k) *
        ∑ l, (p l : ℂ) • ketBra (φA l) (φA l)).trace = 0 := by
      simp [Matrix.sum_mul, Matrix.mul_sum, subspaceEtildeK, ketBra_mul_ketBra,
        inner_subspaceOrthKet_phiA_eq_zero hHA_orth]
    have h2 : (((ε : ℂ) • ∑ k, ketBra (φA k) (φA k)) *
        ∑ l, (p l : ℂ) • ketBra (φA l) (φA l)).trace = (ε : ℂ) := by
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      have hsum_tr : ((∑ k, ketBra (φA k) (φA k)) *
          ∑ l, (p l : ℂ) • ketBra (φA l) (φA l)).trace = 1 := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, mul_smul_comm,
          Matrix.trace_smul, ketBra_mul_ketBra, trace_ketBra, smul_eq_mul]
        have hdiag : ∀ l, (∑ k, ⟪φA k, φA l⟫_ℂ * ⟪φA l, φA k⟫_ℂ) = 1 :=
          fun l ↦ by
            rw [Finset.sum_eq_single l]
            · simp [inner_self_eq_norm_sq_to_K, hφA_norm l]
            · intro k _ hkl; simp [hφA_orth k l hkl]
            · intro hl; exact absurd (Finset.mem_univ l) hl
        simp only [hdiag, mul_one, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]
      rw [hsum_tr, mul_one]
    rw [h1, h2, zero_add, Complex.ofReal_re]
  have hcross : ∀ ω ∈ S,
      (E_A ω * (ketBra (orthDeriv ψ_x ψ'_x) ψ_x).partialTraceRight).trace = 0 := fun ω hω ↦ by
    have horth : ketBra (orthDeriv ψ_x ψ'_x) ψ_x =
        ketBra ψ'_x ψ_x + (-⟪ψ_x, ψ'_x⟫_ℂ) • ketBra ψ_x ψ_x := by
      rw [orthDeriv_def]; ext i j; simp [ketBra_apply]; ring
    have h2 : ((U_A * (∑ k, ketBra (φA k) (φA k)) * U_Aᴴ) *
        (ketBra (orthDeriv ψ_x ψ'_x) ψ_x).partialTraceRight).trace = 0 := by
      rw [horth, inner_entangledNonIntState_deriv hHA hHB ψ₀ hexp x, neg_zero, zero_smul,
        add_zero, ketBra_entangledNonIntDeriv_state, Matrix.partialTraceRight_smul,
        partialTraceRight_kronecker_conj U_A hU_B, mul_smul_comm, Matrix.trace_smul,
        trace_unitary_conj_mul hU_A, ← trace_kronecker_one_mul_eq_trace_mul_partialTraceRight,
        Matrix.trace_mul_comm, trace_ketBra_mul]
      have hsym : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((∑ k, ketBra (φA k) (φA k)) ⊗ₖ (1 : Matrix n n ℂ))) :=
        ContinuousLinearMap.isSelfAdjoint_iff'.mpr (by
          rw [Matrix.adjoint_toEuclideanCLM,
            (kronecker_isHermitian (by
              ext i j; simp [Matrix.sum_apply, ketBra_apply, mul_comm])
              (Matrix.isHermitian_one (n := n))).eq])
      have hproj : Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((∑ k, ketBra (φA k) (φA k)) ⊗ₖ (1 : Matrix n n ℂ)) ψ₀ = ψ₀ := by
        simp only [ψ₀, entangledSubspaceState_def, map_sum, map_smul,
          kronecker_toEuclideanCLM_ketProd, map_one, one_apply_eq_self]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1
        simp only [sum_apply, toEuclideanCLM_ketBra, rankOne_apply]
        rw [Finset.sum_eq_single l]
        · simp [inner_self_eq_norm_sq_to_K, hφA_norm l]
        · intro k _ hkl; simp [hφA_orth k l hkl]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.isSelfAdjoint_iff'.mp hsym,
        hproj, hexp, smul_zero]
    rw [show E_A ω = U_A * ((∑ k ∈ K_pos, (r ω k : ℂ) • subspaceEtildeK H_A φA k) +
        (ε : ℂ) • ∑ k, ketBra (φA k) (φA k)) * U_Aᴴ from completeSubsystemPOVM_of_mem hω,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, h2, smul_zero, add_zero]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, mul_smul_comm,
      smul_mul_assoc, Matrix.trace_smul]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have h1k := trace_cross_subspaceEtildeK hp hφB_norm hφB_orth hHA hHB hHA_orth k x
      simp only [Matrix.mul_assoc] at h1k ⊢; rw [h1k, smul_zero]
  have hEAB_nonneg : ∀ ω, 0 ≤ E_AB ω := fun ω ↦ (isOperatorPOVM_kronecker_one hPOVM).nonneg ω
  have hcl : ∀ ω ∈ S, clOutcomeQFI ψ_x ψ'_x E_AB ω = 0 := fun ω hω ↦ by
    have hc0 := (inner_orthDeriv_kronecker_one_eq_zero_iff ψ_x ψ'_x
      (hPOVM.1 ω).isHermitian).mpr (hcross ω hω)
    have hre0 : (⟪ψ_x, ψ'_x⟫_ℂ).re = 0 := by
      rw [inner_entangledNonIntState_deriv hHA hHB ψ₀ hexp x, Complex.zero_re]
    rw [clOutcomeQFI_def, clOutcomeFI_def,
      outcomeProbDeriv_eq_orthDeriv (E := E_AB) hre0 ω (hEAB_nonneg ω),
      hc0, Complex.zero_re, mul_zero, zero_pow two_ne_zero, zero_div]
  have htr_check := trace_orthProj_subspaceEtildeCheck hp hsum hφA_norm hφA_orth hφB_norm
    hφB_orth hHA hHB hHA_orth hHA_perp hHB_avg hK_pos hK_pos_ne hpos x
  have hqfi_sum : ∑ ω ∈ S, outcomeProb ψ_x E_AB ω * postStateQFI ψ_x ψ'_x E_AB ω =
      4 * (δhA_sq + (S.card : ℝ) * ε * δhB_sq) := by
    have hterm : ∀ ω ∈ S, outcomeProb ψ_x E_AB ω * postStateQFI ψ_x ψ'_x E_AB ω =
        outcomeQFI ψ_x ψ'_x E_AB ω := fun ω hω ↦ by
      have hc0 := (inner_orthDeriv_kronecker_one_eq_zero_iff ψ_x ψ'_x
        (hPOVM.1 ω).isHermitian).mpr (hcross ω hω)
      rw [postStateQFI_def, hc0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero,
        mul_div_cancel₀ _ (by rw [hprob ω hω]; exact hε_pos.ne'), outcomeQFI_def]
    rw [Finset.sum_congr rfl hterm, sum_outcomeQFI_kronecker_one]
    have hsum_EA : ∑ ω ∈ S, E_A ω =
        U_A * subspaceEtildeCheck H_A φA K_pos * U_Aᴴ +
          (((S.card : ℝ) * ε : ℝ) : ℂ) • (U_A * (∑ k, ketBra (φA k) (φA k)) * U_Aᴴ) := by
      rw [Finset.sum_congr rfl fun ω hω ↦ show E_A ω =
          U_A * ((∑ k ∈ K_pos, (r ω k : ℂ) • subspaceEtildeK H_A φA k) +
            (ε : ℂ) • ∑ k, ketBra (φA k) (φA k)) * U_Aᴴ from completeSubsystemPOVM_of_mem hω]
      simp_rw [Matrix.mul_add, Matrix.add_mul]; rw [Finset.sum_add_distrib]; congr 1
      · simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; congr 2; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, hr_sum k hk, Complex.ofReal_one, one_smul]
      · rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, mul_smul_comm, smul_mul_assoc,
          smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hfsm : fubiniStudyMetric ψ_x ψ'_x = δhA_sq + δhB_sq := by
      have h1 := hqfi; dsimp only at h1; rw [pureQFI_def] at h1; linarith
    have hkb_orth : ketBra (orthDeriv ψ_x ψ'_x) (orthDeriv ψ_x ψ'_x) =
        ((δhA_sq + δhB_sq : ℝ) : ℂ) •
          ketBra (normOrthDeriv ψ_x ψ'_x) (normOrthDeriv ψ_x ψ'_x) := by
      rw [← hfsm]; conv_lhs => rw [orthDeriv_eq_smul_normOrthDeriv ψ_x ψ'_x]
      rw [ketBra_smul_left, ketBra_smul_right, smul_smul, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (fubiniStudyMetric_nonneg ψ_x ψ'_x)]
    have hpart1 : ((U_A * subspaceEtildeCheck H_A φA K_pos * U_Aᴴ) *
        (ketBra (orthDeriv ψ_x ψ'_x) (orthDeriv ψ_x ψ'_x)).partialTraceRight).trace.re =
        δhA_sq := by
      rw [hkb_orth, Matrix.partialTraceRight_smul, mul_smul_comm, Matrix.trace_smul,
        smul_eq_mul, Complex.re_ofReal_mul, htr_check, mul_div_cancel₀ _ hpos.ne']
    have hpart2 : ((U_A * (∑ k, ketBra (φA k) (φA k)) * U_Aᴴ) *
        (ketBra (orthDeriv ψ_x ψ'_x) (orthDeriv ψ_x ψ'_x)).partialTraceRight).trace.re =
        δhB_sq := by
      rw [ketBra_orthDeriv_entangledNonIntState hHA hHB ψ₀ hexp x,
        partialTraceRight_kronecker_conj U_A hU_B, trace_unitary_conj_mul hU_A,
        ← trace_kronecker_one_mul_eq_trace_mul_partialTraceRight, Matrix.trace_mul_comm,
        trace_ketBra_mul, nonInteractingHam_apply_entangledSubspaceState]
      have hproj : Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((∑ k, ketBra (φA k) (φA k)) ⊗ₖ (1 : Matrix n n ℂ))
          (∑ k, (Real.sqrt (p k) : ℂ) •
            (ketProd (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)) (φB k) +
              ketProd (φA k) (Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)))) =
          ∑ k, (Real.sqrt (p k) : ℂ) •
            ketProd (φA k) (Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k)) := by
        simp only [map_sum, map_smul, map_add, kronecker_toEuclideanCLM_ketProd, map_one,
          one_apply_eq_self]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1
        have hzA : (∑ k, Matrix.toEuclideanCLM (𝕜 := ℂ) (ketBra (φA k) (φA k)))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l)) = 0 := by
          simp only [sum_apply, toEuclideanCLM_ketBra, rankOne_apply, hHA_orth,
            zero_smul, Finset.sum_const_zero]
        have heqB : (∑ k, Matrix.toEuclideanCLM (𝕜 := ℂ) (ketBra (φA k) (φA k))) (φA l) =
            φA l := by
          simp only [sum_apply, toEuclideanCLM_ketBra, rankOne_apply]
          rw [Finset.sum_eq_single l]
          · simp [inner_self_eq_norm_sq_to_K, hφA_norm l]
          · intro k _ hkl; simp [hφA_orth k l hkl]
          · intro hl; exact absurd (Finset.mem_univ l) hl
        rw [hzA, ketProd_zero_left, zero_add, heqB]
      rw [hproj]; simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single l]
      · have horth1 : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA l), φA l⟫_ℂ = 0 := by
          rw [← inner_conj_symm, hHA_orth l l, map_zero]
        simp only [inner_add_left, inner_ketProd, horth1, zero_mul, zero_add,
          inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (hp l)]
        rw [norm_ketProd, hφA_norm l, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      · intro k _ hkl
        have horth2 : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k), φA l⟫_ℂ = 0 := by
          rw [← inner_conj_symm, hHA_orth l k, map_zero]
        simp only [inner_add_left, inner_ketProd, horth2, hφA_orth k l hkl, zero_mul, add_zero,
          mul_zero]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [hsum_EA, Matrix.add_mul, Matrix.trace_add, Complex.add_re, hpart1, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hpart2]
  have hloss : compressionLoss ψ_x ψ'_x E_AB S =
      (1 - (S.card : ℝ) * ε) * δhB_sq / (δhA_sq + δhB_sq) := by
    have hqfi' : pureQFI ψ_x ψ'_x = 4 * (δhA_sq + δhB_sq) := hqfi
    have hsum_ne : δhA_sq + δhB_sq ≠ 0 := hpos.ne'
    rw [compressionLoss_def, hqfi_sum, hqfi']
    field_simp [hsum_ne]; ring
  have hcap : compressionCapacity ψ_x E_AB S = ((S.card : ℝ) * ε)⁻¹ := by
    rw [compressionCapacity_def, Finset.sum_congr rfl hprob, Finset.sum_const, nsmul_eq_mul]
  have hgain : compressionGain ψ_x ψ'_x E_AB S =
      (1 - compressionLoss ψ_x ψ'_x E_AB S) / ε := by
    have hterm : ∀ ω ∈ S, postStateQFI ψ_x ψ'_x E_AB ω =
        outcomeQFI ψ_x ψ'_x E_AB ω / ε := fun ω hω ↦ by
      have hc0 := (inner_orthDeriv_kronecker_one_eq_zero_iff ψ_x ψ'_x
        (hPOVM.1 ω).isHermitian).mpr (hcross ω hω)
      rw [postStateQFI_def, hc0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero,
        hprob ω hω, outcomeQFI_def]
    have hsum_eq : ∑ ω ∈ S, outcomeProb ψ_x E_AB ω * postStateQFI ψ_x ψ'_x E_AB ω =
        ∑ ω ∈ S, outcomeQFI ψ_x ψ'_x E_AB ω :=
      Finset.sum_congr rfl fun ω hω ↦ by
        rw [hprob ω hω, hterm ω hω, mul_div_cancel₀ _ hε_pos.ne']
    rw [compressionGain_def, Finset.sum_congr rfl hterm, ← Finset.sum_div,
      compressionLoss_def, sub_sub_cancel, hsum_eq, div_div, div_div, mul_comm]
  exact ⟨hPOVM, hprob, hcl, hloss, hcap, hgain⟩

end FiniteSubspace
end OrthogonalSubspaceConstruction

end Papers.arxiv_2311_06679
