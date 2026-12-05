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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2311_06679.Defs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Papers.arxiv_2311_06679.FisherBounds
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Restricted Post-Selection and the Weak-Entanglement Limit

Matrix ket-bra and tensor-product formalism, partial-trace reformulation of restricted
post-selection on bipartite systems `A ⊗ B` (including `lcc_general_kronecker_one` and
`isMinRetainedEfficientLCC_kronecker_one`), unitary matrix-exponential differentiation
(`hasDerivAt_exp_neg_I_smul`, `hasDerivAt_exp_neg_I_smul_zero`), and the weak-entanglement
limit (`LCC-main-v3.tex`, `L347-L392`, `L1027-L1038`, including `hasDerivAt_weakEntanglementState`
and `pureQFI_weakEntanglement_all_x`) under standard Lean axioms.
`partialTraceRight_weakEntanglement_cross` includes the exact `-I * ⟪φ₀B, H_B φ₀B⟫` scalar
factor omitted in `L373`; `weakEntanglementCase2_lcc` records `‖⟪φ₀A, H_A φ₀A⟫‖ < ‖H_A φ₀A‖`
for `1 < c` and verifies `η = L * c` (`L391`) as well as `η = ε⁻¹` (`L381`) in Case 1.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_06679

open Complex InnerProductSpace
open scoped ComplexOrder Kronecker Matrix

section KetBraAndProd
variable {m n : Type*}

/-- Matrix outer product `|u⟩⟨v|` on `EuclideanSpace ℂ m`, with `(i, j)` entry
`u i * star (v j)`. -/
def ketBra (u v : EuclideanSpace ℂ m) : Matrix m m ℂ := Matrix.of fun i j ↦ u i * star (v j)

/-- Definitional expansion of `ketBra`. -/
theorem ketBra_def (u v : EuclideanSpace ℂ m) :
    ketBra u v = Matrix.of fun i j ↦ u i * star (v j) := by rfl

@[simp] theorem ketBra_apply (u v : EuclideanSpace ℂ m) (i j : m) :
    ketBra u v i j = u i * star (v j) := by rfl

/-- Tensor-product ket `|u⟩ ⊗ |v⟩` in `EuclideanSpace ℂ (m × n)`. -/
def ketProd (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) : EuclideanSpace ℂ (m × n) :=
  WithLp.toLp 2 fun p ↦ u p.1 * v p.2

/-- Definitional expansion of `ketProd`. -/
theorem ketProd_def (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    ketProd u v = WithLp.toLp 2 fun p ↦ u p.1 * v p.2 := by rfl

@[simp] theorem ketProd_apply (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) (p : m × n) :
    ketProd u v p = u p.1 * v p.2 := by rfl

@[simp] theorem ketProd_zero_left (v : EuclideanSpace ℂ n) :
    ketProd (0 : EuclideanSpace ℂ m) v = 0 := by ext p; simp
@[simp] theorem ketProd_zero_right (u : EuclideanSpace ℂ m) :
    ketProd u (0 : EuclideanSpace ℂ n) = 0 := by ext p; simp
theorem ketProd_smul_left (c : ℂ) (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    ketProd (c • u) v = c • ketProd u v := by ext p; simp [mul_assoc]
theorem ketProd_smul_right (c : ℂ) (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    ketProd u (c • v) = c • ketProd u v := by ext p; simp [mul_left_comm]

@[simp] theorem ketBra_zero_left (v : EuclideanSpace ℂ m) : ketBra 0 v = 0 := by ext i j; simp
@[simp] theorem ketBra_zero_right (u : EuclideanSpace ℂ m) : ketBra u 0 = 0 := by ext i j; simp
theorem ketBra_smul_left (c : ℂ) (u v : EuclideanSpace ℂ m) :
    ketBra (c • u) v = c • ketBra u v := by ext i j; simp [mul_assoc]
theorem ketBra_smul_right (c : ℂ) (u v : EuclideanSpace ℂ m) :
    ketBra u (c • v) = star c • ketBra u v := by ext i j; simp [mul_left_comm]
@[simp] theorem ketBra_conjTranspose (u v : EuclideanSpace ℂ m) :
    (ketBra u v)ᴴ = ketBra v u := by ext i j; simp [mul_comm]
theorem ketBra_self_isHermitian (u : EuclideanSpace ℂ m) : (ketBra u u).IsHermitian :=
  ketBra_conjTranspose u u

theorem ketBra_self_posSemidef (u : EuclideanSpace ℂ m) : (ketBra u u).PosSemidef := by
  refine ⟨ketBra_self_isHermitian u, fun x ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * ketBra u u i j * xj) =
      (∑ i ∈ x.support, star (x i) * u i) * star (∑ i ∈ x.support, star (x i) * u i) := by
    simp only [Finsupp.sum, ketBra_apply, star_sum, star_mul', star_star, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, mul_comm]; exact star_mul_self_nonneg _

theorem ketBra_ketProd (u₁ v₁ : EuclideanSpace ℂ m) (u₂ v₂ : EuclideanSpace ℂ n) :
    ketBra (ketProd u₁ u₂) (ketProd v₁ v₂) = ketBra u₁ v₁ ⊗ₖ ketBra u₂ v₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [ketBra_apply, ketProd_apply, Matrix.kronecker_apply, star_mul']; ring

theorem kronecker_isHermitian {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.conjTranspose_apply, Matrix.kronecker_apply, star_mul']
  rw [show star (A j₁ i₁) = A i₁ j₁ by simpa using congrArg (fun M ↦ M i₁ j₁) hA,
    show star (B j₂ i₂) = B i₂ j₂ by simpa using congrArg (fun M ↦ M i₂ j₂) hB]

theorem inner_ketProd [Fintype m] [Fintype n]
    (u₁ v₁ : EuclideanSpace ℂ m) (u₂ v₂ : EuclideanSpace ℂ n) :
    ⟪ketProd u₁ u₂, ketProd v₁ v₂⟫_ℂ = ⟪u₁, v₁⟫_ℂ * ⟪u₂, v₂⟫_ℂ := by
  simp only [PiLp.inner_apply, ketProd_apply, RCLike.inner_apply, Fintype.sum_prod_type, map_mul]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem norm_ketProd [Fintype m] [Fintype n]
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) : ‖ketProd u v‖ = ‖u‖ * ‖v‖ := by
  have h := inner_ketProd u u v v; simp only [inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    (by rw [show ‖ketProd u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 by exact_mod_cast h, mul_pow])

private theorem ketBra_normalized_posSemidef [Fintype m] (u : EuclideanSpace ℂ m) :
    ((‖u‖ ^ 2 : ℂ)⁻¹ • ketBra u u).PosSemidef := by
  have hc : (0 : ℂ) ≤ ((‖u‖ ^ 2 : ℝ)⁻¹ : ℂ) := by exact_mod_cast inv_nonneg.mpr (sq_nonneg ‖u‖)
  simpa using (ketBra_self_posSemidef u).smul hc

@[simp] theorem trace_ketBra [Fintype m] (u v : EuclideanSpace ℂ m) :
    (ketBra u v).trace = ⟪v, u⟫_ℂ := by simp [Matrix.trace, PiLp.inner_apply, RCLike.inner_apply]

theorem ketBra_mul_ketBra [Fintype m] (u₁ v₁ u₂ v₂ : EuclideanSpace ℂ m) :
    ketBra u₁ v₁ * ketBra u₂ v₂ = ⟪v₁, u₂⟫_ℂ • ketBra u₁ v₂ := by
  ext i j; simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul, Complex.star_def]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

section EuclideanCLM
variable [Fintype m] [DecidableEq m]

theorem toEuclideanCLM_ketBra (u v : EuclideanSpace ℂ m) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (ketBra u v) = rankOne ℂ u v := by
  ext x i; simp only [Matrix.toEuclideanCLM_apply_apply, ketBra_apply, rankOne_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul,
    Complex.star_def]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem matrix_mul_ketBra (A : Matrix m m ℂ) (u v : EuclideanSpace ℂ m) :
    A * ketBra u v = ketBra (Matrix.toEuclideanCLM (𝕜 := ℂ) A u) v := by
  ext i j; simp only [Matrix.mul_apply, ketBra_apply, Matrix.toEuclideanCLM_apply_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem trace_ketBra_mul (u v : EuclideanSpace ℂ m) (A : Matrix m m ℂ) :
    (ketBra u v * A).trace = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A u⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketBra_apply, PiLp.inner_apply,
    RCLike.inner_apply, Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul, Complex.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

theorem trace_mul_ketBra (A : Matrix m m ℂ) (u v : EuclideanSpace ℂ m) :
    (A * ketBra u v).trace = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A u⟫_ℂ := by
  rw [Matrix.trace_mul_comm, trace_ketBra_mul]

theorem ketBra_self_nonneg (u : EuclideanSpace ℂ m) :
    0 ≤ Matrix.toEuclideanCLM (𝕜 := ℂ) (ketBra u u) := by
  rw [toEuclideanCLM_ketBra, ← pureDensity_def]; exact pureDensity_nonneg u

theorem ketBra_self_isPositive (u : EuclideanSpace ℂ m) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (ketBra u u)).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (ketBra_self_nonneg u)

theorem posSemidef_iff_nonneg_toEuclideanCLM (A : Matrix m m ℂ) :
    A.PosSemidef ↔ 0 ≤ Matrix.toEuclideanCLM (𝕜 := ℂ) A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ← ContinuousLinearMap.isPositive_toLinearMap_iff,
    show ((Matrix.toEuclideanCLM (𝕜 := ℂ) A : EuclideanSpace ℂ m →L[ℂ] _) :
      EuclideanSpace ℂ m →ₗ[ℂ] _) = Matrix.toEuclideanLin A from
      LinearMap.ext fun x ↦ Matrix.toEuclideanCLM_apply (𝕜 := ℂ) A x,
    Matrix.isPositive_toEuclideanLin_iff (𝕜 := ℂ)]

theorem kronecker_toEuclideanCLM_ketProd [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ B) (ketProd u v) =
      ketProd (Matrix.toEuclideanCLM (𝕜 := ℂ) A u) (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) := by
  ext ⟨i, j⟩; simp only [Matrix.toEuclideanCLM_apply_apply, ketProd_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
end EuclideanCLM
end KetBraAndProd

section PartialTraceLCC
variable {m n Ω : Type*}

theorem trace_kronecker_one_mul_eq_trace_mul_partialTraceRight [Fintype m] [Fintype n]
    [DecidableEq n] (E : Matrix m m ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    ((E ⊗ₖ (1 : Matrix n n ℂ)) * M).trace = (E * M.partialTraceRight).trace := by
  rw [← Matrix.trace_partialTraceRight ((E ⊗ₖ (1 : Matrix n n ℂ)) * M),
    Matrix.partialTraceRight_kronecker_one_mul]

theorem sum_kronecker_one [DecidableEq n] (S : Finset Ω) (E : Ω → Matrix m m ℂ) :
    (∑ ω ∈ S, E ω ⊗ₖ (1 : Matrix n n ℂ)) = (∑ ω ∈ S, E ω) ⊗ₖ (1 : Matrix n n ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]

theorem isPOVM_kronecker_one [Finite m] [Finite n] [DecidableEq m] [DecidableEq n] [Fintype Ω]
    {E : Ω → Matrix m m ℂ} (hE : Matrix.IsPOVM E) :
    Matrix.IsPOVM (fun ω ↦ E ω ⊗ₖ (1 : Matrix n n ℂ)) := by
  rw [Matrix.isPOVM_iff] at hE ⊢
  exact ⟨fun ω ↦ (hE.1 ω).kronecker Matrix.PosSemidef.one,
    by rw [sum_kronecker_one, hE.2, Matrix.one_kronecker_one]⟩

section FiniteAB
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem isOperatorPOVM_kronecker_one [Fintype Ω] {E : Ω → Matrix m m ℂ} (hE : Matrix.IsPOVM E) :
    IsOperatorPOVM (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E ω ⊗ₖ (1 : Matrix n n ℂ))) :=
  matrixPOVM_isOperatorPOVM.mp (isPOVM_kronecker_one hE)

theorem outcomeProb_kronecker_one (ψ : EuclideanSpace ℂ (m × n)) (E : Ω → Matrix m m ℂ) (ω : Ω) :
    outcomeProb ψ (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E ω ⊗ₖ (1 : Matrix n n ℂ))) ω =
      (E ω * (ketBra ψ ψ).partialTraceRight).trace.re := by
  rw [outcomeProb_def, ← trace_ketBra_mul, Matrix.trace_mul_comm,
    trace_kronecker_one_mul_eq_trace_mul_partialTraceRight]

theorem inner_orthDeriv_kronecker_one_of_isHermitian (ψ ψ' : EuclideanSpace ℂ (m × n))
    {E : Matrix m m ℂ} (hE : E.IsHermitian) :
    ⟪orthDeriv ψ ψ', Matrix.toEuclideanCLM (𝕜 := ℂ) (E ⊗ₖ (1 : Matrix n n ℂ)) ψ⟫_ℂ =
      star ((E * (ketBra (orthDeriv ψ ψ') ψ).partialTraceRight).trace) := by
  have hherm := kronecker_isHermitian hE (Matrix.isHermitian_one (n := n))
  rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
    hherm.eq, Complex.star_def, ← trace_ketBra_mul, Matrix.trace_mul_comm,
    trace_kronecker_one_mul_eq_trace_mul_partialTraceRight]

theorem inner_orthDeriv_kronecker_one_eq_zero_iff (ψ ψ' : EuclideanSpace ℂ (m × n))
    {E : Matrix m m ℂ} (hE : E.IsHermitian) :
    ⟪orthDeriv ψ ψ', Matrix.toEuclideanCLM (𝕜 := ℂ) (E ⊗ₖ (1 : Matrix n n ℂ)) ψ⟫_ℂ = 0 ↔
      (E * (ketBra (orthDeriv ψ ψ') ψ).partialTraceRight).trace = 0 := by
  rw [inner_orthDeriv_kronecker_one_of_isHermitian ψ ψ' hE, star_eq_zero]

theorem outcomeQFI_kronecker_one (ψ ψ' : EuclideanSpace ℂ (m × n))
    (E : Ω → Matrix m m ℂ) (ω : Ω) :
    outcomeQFI ψ ψ' (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E ω ⊗ₖ (1 : Matrix n n ℂ))) ω =
      4 * (E ω * (ketBra (orthDeriv ψ ψ') (orthDeriv ψ ψ')).partialTraceRight).trace.re := by
  rw [outcomeQFI_def, ← outcomeProb_def (orthDeriv ψ ψ')
    (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E ω ⊗ₖ (1 : Matrix n n ℂ))) ω,
    outcomeProb_kronecker_one]

theorem sum_outcomeQFI_kronecker_one (ψ ψ' : EuclideanSpace ℂ (m × n))
    (E : Ω → Matrix m m ℂ) (S : Finset Ω) :
    ∑ ω ∈ S, outcomeQFI ψ ψ'
        (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E ω ⊗ₖ (1 : Matrix n n ℂ))) ω =
      4 * ((∑ ω ∈ S, E ω) *
        (ketBra (orthDeriv ψ ψ') (orthDeriv ψ ψ')).partialTraceRight).trace.re := by
  simp_rw [outcomeQFI_kronecker_one, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Finset.sum_mul]

private theorem ketBra_orthDeriv_eq_smul_normOrthDeriv {p : Type*} [Fintype p]
    (ψ ψ' : EuclideanSpace ℂ p) :
    ketBra (orthDeriv ψ ψ') (orthDeriv ψ ψ') =
      (fubiniStudyMetric ψ ψ' : ℂ) • ketBra (normOrthDeriv ψ ψ') (normOrthDeriv ψ ψ') := by
  conv_lhs => rw [orthDeriv_eq_smul_normOrthDeriv ψ ψ']
  rw [ketBra_smul_left, ketBra_smul_right, smul_smul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (fubiniStudyMetric_nonneg ψ ψ')]

/-- Necessary conditions for a restricted post-selection LCC acting only on subsystem `A` via
`E_ω ⊗ I_B` (`LCC-main-v3.tex`, `L356-358`, `L1029-1035`). -/
theorem lcc_general_kronecker_one [Fintype Ω]
    {ψ ψ' : EuclideanSpace ℂ (m × n)} {E : Ω → Matrix m m ℂ} {S : Finset Ω}
    (hE : Matrix.IsPOVM E)
    (hlcc : IsEfficientLCC ψ ψ'
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E ω ⊗ₖ (1 : Matrix n n ℂ))) S) :
    ((∑ ω ∈ S, E ω) *
        (ketBra (normOrthDeriv ψ ψ') (normOrthDeriv ψ ψ')).partialTraceRight).trace.re = 1 ∧
      (∀ ω ∈ S, (E ω * (ketBra (orthDeriv ψ ψ') ψ).partialTraceRight).trace = 0) ∧
      ((∑ ω ∈ S, E ω) * (ketBra ψ ψ).partialTraceRight).trace.re < 1 := by
  let E_AB : Ω → EuclideanSpace ℂ (m × n) →L[ℂ] EuclideanSpace ℂ (m × n) :=
    fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E ω ⊗ₖ (1 : Matrix n n ℂ))
  have hlt_prob : ∑ ω ∈ S, outcomeProb ψ E_AB ω < 1 := hlcc.sum_prob_lt_one
  rw [isEfficientLCC_iff] at hlcc
  rcases hlcc with ⟨hPOVM, hI, hp, hγ, _⟩
  have hsum_ave : ∑ ω ∈ S, outcomeProb ψ E_AB ω * postStateQFI ψ ψ' E_AB ω = pureQFI ψ ψ' := by
    rw [compressionLoss_def, sub_eq_zero] at hγ
    exact (div_eq_one_iff_eq hI.ne').mp hγ.symm
  have hle_per : ∀ ω ∈ S,
      outcomeProb ψ E_AB ω * postStateQFI ψ ψ' E_AB ω ≤ outcomeQFI ψ ψ' E_AB ω :=
    fun ω _ ↦ outcomeProb_mul_postStateQFI_le_outcomeQFI ψ ψ' ω (hPOVM.nonneg ω)
  have hsum_le1 : ∑ ω ∈ S, outcomeProb ψ E_AB ω * postStateQFI ψ ψ' E_AB ω ≤
      ∑ ω ∈ S, outcomeQFI ψ ψ' E_AB ω := Finset.sum_le_sum hle_per
  have hsum_le2 : ∑ ω ∈ S, outcomeQFI ψ ψ' E_AB ω ≤ ∑ ω : Ω, outcomeQFI ψ ψ' E_AB ω :=
    Finset.sum_le_univ_sum_of_nonneg fun ω ↦ outcomeQFI_nonneg ψ ψ' ω (hPOVM.nonneg ω)
  have htot := sum_outcomeQFI ψ ψ' hPOVM
  have hsum_qfi : ∑ ω ∈ S, outcomeQFI ψ ψ' E_AB ω = pureQFI ψ ψ' := by linarith
  have hperp : ((∑ ω ∈ S, E ω) *
      (ketBra (normOrthDeriv ψ ψ') (normOrthDeriv ψ ψ')).partialTraceRight).trace.re = 1 := by
    have hmul : ∑ ω ∈ S, outcomeQFI ψ ψ' E_AB ω = pureQFI ψ ψ' * ((∑ ω ∈ S, E ω) *
        (ketBra (normOrthDeriv ψ ψ') (normOrthDeriv ψ ψ')).partialTraceRight).trace.re := by
      rw [sum_outcomeQFI_kronecker_one, ketBra_orthDeriv_eq_smul_normOrthDeriv,
        Matrix.partialTraceRight_smul, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, ← mul_assoc, ← pureQFI_def]
    exact (mul_eq_left₀ hI.ne').mp (hmul.symm.trans hsum_qfi)
  have hcross : ∀ ω ∈ S, (E ω * (ketBra (orthDeriv ψ ψ') ψ).partialTraceRight).trace = 0 := by
    have hdiff : ∑ ω ∈ S,
        (outcomeQFI ψ ψ' E_AB ω - outcomeProb ψ E_AB ω * postStateQFI ψ ψ' E_AB ω) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_qfi, hsum_ave, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun ω hω ↦ sub_nonneg.mpr (hle_per ω hω))] at hdiff
    intro ω hω
    have hsat : outcomeProb ψ E_AB ω * postStateQFI ψ ψ' E_AB ω = outcomeQFI ψ ψ' E_AB ω :=
      (sub_eq_zero.mp (hdiff ω hω)).symm
    have hinn := (sat_avePostStateQFI_iff_inner (E := E_AB) (ω := ω) ψ ψ'
      (hPOVM.nonneg ω) (hp ω hω)).mp hsat
    exact (inner_orthDeriv_kronecker_one_eq_zero_iff ψ ψ' (hE.1 ω).isHermitian).mp hinn
  have hlt : ((∑ ω ∈ S, E ω) * (ketBra ψ ψ).partialTraceRight).trace.re < 1 := by
    simpa [E_AB, outcomeProb_kronecker_one, ← Complex.re_sum, ← Matrix.trace_sum,
      ← Finset.sum_mul] using hlt_prob
  exact ⟨hperp, hcross, hlt⟩

theorem isMinRetainedEfficientLCC_kronecker_one [Fintype Ω]
    {ψ ψ' : EuclideanSpace ℂ (m × n)} {E : Ω → Matrix m m ℂ} {S : Finset Ω}
    (hE : Matrix.IsPOVM E) (hqfi : 0 < pureQFI ψ ψ')
    (hprob : ∀ ω ∈ S, 0 < (E ω * (ketBra ψ ψ).partialTraceRight).trace.re)
    (hperp : ((∑ ω ∈ S, E ω) *
      (ketBra (normOrthDeriv ψ ψ') (normOrthDeriv ψ ψ')).partialTraceRight).trace.re = 1)
    (hcross : ∀ ω ∈ S, (E ω * (ketBra (orthDeriv ψ ψ') ψ).partialTraceRight).trace = 0)
    (hlt : ((∑ ω ∈ S, E ω) * (ketBra ψ ψ).partialTraceRight).trace.re < 1)
    (hret : ∀ ω ∈ S,
      0 < (E ω * (ketBra (orthDeriv ψ ψ') (orthDeriv ψ ψ')).partialTraceRight).trace.re) :
    IsMinRetainedEfficientLCC ψ ψ'
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E ω ⊗ₖ (1 : Matrix n n ℂ))) S := by
  let E_AB := fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E ω ⊗ₖ (1 : Matrix n n ℂ))
  have hPOVM : IsOperatorPOVM E_AB := isOperatorPOVM_kronecker_one hE
  have hprob' : ∀ ω ∈ S, 0 < outcomeProb ψ E_AB ω := fun ω hω ↦ by
    simpa [E_AB, outcomeProb_kronecker_one] using hprob ω hω
  have hloss : compressionLoss ψ ψ' E_AB S = 0 := by
    rw [compressionLoss_def, sub_eq_zero, Finset.sum_congr rfl (fun ω hω ↦ show
        outcomeProb ψ E_AB ω * postStateQFI ψ ψ' E_AB ω = outcomeQFI ψ ψ' E_AB ω by
      have hc0 := (inner_orthDeriv_kronecker_one_eq_zero_iff ψ ψ'
        (hE.1 ω).isHermitian).mpr (hcross ω hω)
      rw [postStateQFI_def, hc0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero,
        mul_div_cancel₀ _ (hprob' ω hω).ne', outcomeQFI_def]), sum_outcomeQFI_kronecker_one,
      ketBra_orthDeriv_eq_smul_normOrthDeriv, Matrix.partialTraceRight_smul, mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hperp, mul_one, ← pureQFI_def,
      div_self hqfi.ne']
  have hcap : 1 < compressionCapacity ψ E_AB S := by
    have hsum_pos : 0 < ∑ ω ∈ S, outcomeProb ψ E_AB ω := by
      rcases Finset.eq_empty_or_nonempty S with rfl | ⟨ω₀, hω₀⟩
      · simp at hperp
      · exact Finset.sum_pos' (fun ω hω ↦ (hprob' ω hω).le) ⟨ω₀, hω₀, hprob' ω₀ hω₀⟩
    rw [compressionCapacity_def, one_lt_inv₀ hsum_pos]; simpa [E_AB, outcomeProb_kronecker_one,
      ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul] using hlt
  rw [isMinRetainedEfficientLCC_iff, isEfficientLCC_iff]
  refine ⟨⟨hPOVM, hqfi, hprob', hloss, hcap⟩, fun ω hω ↦ ?_⟩
  rw [← outcomeQFI_pos_iff ψ ψ' ω (hPOVM.nonneg ω), outcomeQFI_kronecker_one]
  exact mul_pos (by norm_num) (hret ω hω)
end FiniteAB
end PartialTraceLCC

section UnitaryExponential
variable {m : Type*} [Fintype m] [DecidableEq m]

open scoped Matrix.Norms.Operator in
theorem hasDerivAt_exp_neg_I_smul (H : Matrix m m ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))
      ((-Complex.I • H) * NormedSpace.exp ((-Complex.I * (x : ℂ)) • H)) x := by
  have hfun : (fun t : ℝ ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) =
      fun t : ℝ ↦ NormedSpace.exp (t • ((-Complex.I) • H)) := by
    funext t; congr 1; rw [← Complex.coe_smul, smul_smul, mul_comm]
  rw [hfun, show (-Complex.I * (x : ℂ)) • H = x • ((-Complex.I) • H) by
    rw [← Complex.coe_smul, smul_smul, mul_comm]]
  exact hasDerivAt_exp_smul_const' ((-Complex.I) • H) x

open scoped Matrix.Norms.Operator in
theorem hasDerivAt_exp_neg_I_smul_zero (H : Matrix m m ℂ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) (-Complex.I • H) 0 := by
  simpa using hasDerivAt_exp_neg_I_smul H 0

open scoped Matrix.Norms.Operator in
theorem exp_neg_I_smul_comm_neg_I_smul (H : Matrix m m ℂ) (x : ℝ) :
    (-Complex.I • H) * NormedSpace.exp ((-Complex.I * (x : ℂ)) • H) =
      NormedSpace.exp ((-Complex.I * (x : ℂ)) • H) * (-Complex.I • H) := by
  have h1 := hasDerivAt_exp_smul_const' ((-Complex.I) • H) x
  have h2 := hasDerivAt_exp_smul_const ((-Complex.I) • H) x
  have huniq := h1.unique h2
  rwa [show x • ((-Complex.I) • H) = (-Complex.I * (x : ℂ)) • H by
    rw [← Complex.coe_smul, smul_smul, mul_comm]] at huniq

theorem hasDerivAt_toEuclideanCLM_exp_neg_I_smul (H : Matrix m m ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)))
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((-Complex.I • H) * NormedSpace.exp ((-Complex.I * (x : ℂ)) • H))) x := by
  open scoped Matrix.Norms.Operator in
  let L : Matrix m m ℂ →L[ℝ] (EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) :=
    { toLinearMap := (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv
        |>.toLinearMap.restrictScalars ℝ
      cont := Matrix.continuous_toEuclideanCLM }
  exact L.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_exp_neg_I_smul H x)

theorem hasDerivAt_toEuclideanCLM_exp_neg_I_smul_apply (H : Matrix m m ℂ)
    (v : EuclideanSpace ℂ m) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) v)
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((-Complex.I • H) * NormedSpace.exp ((-Complex.I * (x : ℂ)) • H)) v) x :=
  ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ m) v).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_toEuclideanCLM_exp_neg_I_smul H x)

theorem exp_neg_I_smul_conjTranspose {H : Matrix m m ℂ} (hH : H.IsHermitian) (x : ℝ) :
    (NormedSpace.exp ((-Complex.I * (x : ℂ)) • H))ᴴ =
      NormedSpace.exp ((Complex.I * (x : ℂ)) • H) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; simp

theorem exp_neg_I_smul_conjTranspose_mul_self {H : Matrix m m ℂ} (hH : H.IsHermitian) (x : ℝ) :
    (NormedSpace.exp ((-Complex.I * (x : ℂ)) • H))ᴴ *
      NormedSpace.exp ((-Complex.I * (x : ℂ)) • H) = 1 := by
  rw [exp_neg_I_smul_conjTranspose hH x, neg_mul, neg_smul]
  exact Matrix.exp_mul_exp_neg ((Complex.I * (x : ℂ)) • H)

theorem exp_neg_I_smul_mul_conjTranspose {H : Matrix m m ℂ} (hH : H.IsHermitian) (x : ℝ) :
    NormedSpace.exp ((-Complex.I * (x : ℂ)) • H) *
      (NormedSpace.exp ((-Complex.I * (x : ℂ)) • H))ᴴ = 1 := by
  rw [exp_neg_I_smul_conjTranspose hH x, neg_mul, neg_smul]
  exact Matrix.exp_neg_mul_exp ((Complex.I * (x : ℂ)) • H)

theorem exp_neg_I_smul_mem_unitaryGroup {H : Matrix m m ℂ} (hH : H.IsHermitian) (x : ℝ) :
    NormedSpace.exp ((-Complex.I * (x : ℂ)) • H) ∈ Matrix.unitaryGroup m ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (exp_neg_I_smul_conjTranspose_mul_self hH x)

theorem inner_toEuclideanCLM_exp_neg_I_smul {H : Matrix m m ℂ} (hH : H.IsHermitian) (x : ℝ)
    (u v : EuclideanSpace ℂ m) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-Complex.I * (x : ℂ)) • H)) u,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-Complex.I * (x : ℂ)) • H)) v⟫_ℂ =
      ⟪u, v⟫_ℂ :=
  (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mp
    (exp_neg_I_smul_mem_unitaryGroup hH x)) u v

theorem norm_toEuclideanCLM_exp_neg_I_smul {H : Matrix m m ℂ} (hH : H.IsHermitian) (x : ℝ)
    (v : EuclideanSpace ℂ m) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-Complex.I * (x : ℂ)) • H)) v‖ =
      ‖v‖ := by
  have hin := inner_toEuclideanCLM_exp_neg_I_smul hH x v v
  simp only [inner_self_eq_norm_sq_to_K] at hin
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast hin)
end UnitaryExponential

section SubsystemPOVM
variable {m Ω : Type*} [DecidableEq m] [Fintype Ω]

/-- Extends a family of retained subsystem POVM operators on `S` to all outcomes `Ω` by dividing
`1 - ∑ ω ∈ S, R ω` uniformly over `Finset.univ \ S`. -/
def completeSubsystemPOVM (S : Finset Ω) (R : Ω → Matrix m m ℂ) (ω : Ω) : Matrix m m ℂ := by
  classical exact if ω ∈ S then R ω else (((Finset.univ \ S).card : ℂ)⁻¹) • (1 - ∑ ω' ∈ S, R ω')

/-- Definitional expansion of `completeSubsystemPOVM`. -/
theorem completeSubsystemPOVM_def (S : Finset Ω) (R : Ω → Matrix m m ℂ) (ω : Ω) :
    completeSubsystemPOVM S R ω = by
      classical
      exact if ω ∈ S then R ω else (((Finset.univ \ S).card : ℂ)⁻¹) • (1 - ∑ ω' ∈ S, R ω') := by
  rfl

@[simp] theorem completeSubsystemPOVM_of_mem {S : Finset Ω} {R : Ω → Matrix m m ℂ} {ω : Ω}
    (hω : ω ∈ S) : completeSubsystemPOVM S R ω = R ω := by
  classical simp [completeSubsystemPOVM_def, hω]

theorem completeSubsystemPOVM_of_notMem {S : Finset Ω} {R : Ω → Matrix m m ℂ} {ω : Ω}
    (hω : ω ∉ S) : completeSubsystemPOVM S R ω = by
      classical exact (((Finset.univ \ S).card : ℂ)⁻¹) • (1 - ∑ ω' ∈ S, R ω') := by
  classical simp [completeSubsystemPOVM_def, hω]

theorem isPOVM_completeSubsystemPOVM {S : Finset Ω} (hS : S ≠ Finset.univ)
    {R : Ω → Matrix m m ℂ} (hR : ∀ ω ∈ S, (R ω).PosSemidef)
    (hrem : (1 - ∑ ω ∈ S, R ω).PosSemidef) : Matrix.IsPOVM (completeSubsystemPOVM S R) := by
  classical
  have hcomp_ne : (Finset.univ \ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr
    fun h ↦ hS ((Finset.subset_univ S).antisymm (Finset.sdiff_eq_empty_iff_subset.mp h))
  have hcard_pos : (0 : ℝ) < (Finset.univ \ S).card := Nat.cast_pos.mpr hcomp_ne.card_pos
  have hcard_ne : ((Finset.univ \ S).card : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  rw [Matrix.isPOVM_iff]; refine ⟨fun ω ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ S
    · simpa [hω] using hR ω hω
    · rw [completeSubsystemPOVM_of_notMem hω]
      have hc : (0 : ℂ) ≤ (((Finset.univ \ S).card : ℝ)⁻¹ : ℂ) := by
        exact_mod_cast inv_nonneg.mpr hcard_pos.le
      simpa using hrem.smul hc
  · rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm,
      Finset.sum_congr rfl fun ω hω ↦ completeSubsystemPOVM_of_mem hω,
      Finset.sum_congr rfl (fun ω hω ↦ show completeSubsystemPOVM S R ω =
        (((Finset.univ \ S).card : ℂ)⁻¹) • (1 - ∑ ω' ∈ S, R ω') by
        simpa using completeSubsystemPOVM_of_notMem (Finset.mem_sdiff.mp hω).2),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hcard_ne,
      one_smul, add_sub_cancel]
end SubsystemPOVM

section WeakEntanglement
variable {m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Time-evolved bipartite state `|ψ_x⟩ = exp(-i x H_A ⊗ H_B) (|φ_0^A⟩ ⊗ |φ_0^B⟩)` in the
weak-entanglement model (`L361-363`). -/
def weakEntanglementState (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n) (x : ℝ) :
    EuclideanSpace ℂ (m × n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (NormedSpace.exp ((-Complex.I * (x : ℂ)) • (H_A ⊗ₖ H_B))) (ketProd φ₀A φ₀B)

/-- Definitional expansion of `weakEntanglementState`. -/
theorem weakEntanglementState_def (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n) (x : ℝ) :
    weakEntanglementState H_A H_B φ₀A φ₀B x = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (x : ℂ)) • (H_A ⊗ₖ H_B))) (ketProd φ₀A φ₀B) := by rfl

@[simp] theorem weakEntanglementState_zero (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n) :
    weakEntanglementState H_A H_B φ₀A φ₀B 0 = ketProd φ₀A φ₀B := by simp [weakEntanglementState_def]

theorem norm_weakEntanglementState {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian) {φ₀A : EuclideanSpace ℂ m}
    {φ₀B : EuclideanSpace ℂ n} (hφA : ‖φ₀A‖ = 1) (hφB : ‖φ₀B‖ = 1) (x : ℝ) :
    ‖weakEntanglementState H_A H_B φ₀A φ₀B x‖ = 1 := by
  rw [weakEntanglementState_def,
    norm_toEuclideanCLM_exp_neg_I_smul (kronecker_isHermitian hHA hHB) x,
    norm_ketProd, hφA, hφB, mul_one]

/-- Derivative `|∂_x ψ_0⟩ = -i (H_A |φ_0^A⟩) ⊗ (H_B |φ_0^B⟩)` at `x = 0` (`L370`). -/
def weakEntanglementDeriv (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n) : EuclideanSpace ℂ (m × n) :=
  -Complex.I • ketProd (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)
    (Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B)

/-- Definitional expansion of `weakEntanglementDeriv`. -/
theorem weakEntanglementDeriv_def (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n) :
    weakEntanglementDeriv H_A H_B φ₀A φ₀B = -Complex.I •
      ketProd (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B) := by rfl

theorem hasDerivAt_weakEntanglementState_zero (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n) :
    HasDerivAt (weakEntanglementState H_A H_B φ₀A φ₀B)
      (weakEntanglementDeriv H_A H_B φ₀A φ₀B) 0 := by
  have h := hasDerivAt_toEuclideanCLM_exp_neg_I_smul_apply (H_A ⊗ₖ H_B) (ketProd φ₀A φ₀B) 0
  rwa [show Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I • (H_A ⊗ₖ H_B)) *
      NormedSpace.exp ((-Complex.I * ((0 : ℝ) : ℂ)) • (H_A ⊗ₖ H_B))) (ketProd φ₀A φ₀B) =
      weakEntanglementDeriv H_A H_B φ₀A φ₀B by
    simp only [Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero, mul_one, map_neg,
      map_smul, neg_apply, smul_apply, kronecker_toEuclideanCLM_ketProd, neg_smul,
      weakEntanglementDeriv_def]] at h

theorem inner_weakEntanglementState_zero_deriv (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n)
    (h0 : ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0 ∨
      ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ = 0) :
    ⟪weakEntanglementState H_A H_B φ₀A φ₀B 0, weakEntanglementDeriv H_A H_B φ₀A φ₀B⟫_ℂ = 0 := by
  rw [weakEntanglementState_zero, weakEntanglementDeriv_def, inner_smul_right, inner_ketProd]
  rcases h0 with h | h <;> rw [h] <;> simp

theorem orthDeriv_weakEntanglement (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n)
    (h0 : ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0 ∨
      ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ = 0) :
    orthDeriv (weakEntanglementState H_A H_B φ₀A φ₀B 0) (weakEntanglementDeriv H_A H_B φ₀A φ₀B) =
      weakEntanglementDeriv H_A H_B φ₀A φ₀B := by
  rw [orthDeriv_def, inner_weakEntanglementState_zero_deriv H_A H_B φ₀A φ₀B h0, zero_smul,
    sub_zero]

theorem pureQFI_weakEntanglement (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n)
    (h0 : ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0 ∨
      ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ = 0) :
    pureQFI (weakEntanglementState H_A H_B φ₀A φ₀B 0) (weakEntanglementDeriv H_A H_B φ₀A φ₀B) =
      4 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖ ^ 2 *
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B‖ ^ 2 := by
  rw [pureQFI_def, fubiniStudyMetric_def, orthDeriv_weakEntanglement H_A H_B φ₀A φ₀B h0,
    weakEntanglementDeriv_def, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_ketProd,
    mul_pow, mul_assoc]

private theorem norm_sq_toEuclideanCLM_eq_re_inner {p : Type*} [Fintype p] [DecidableEq p]
    {H : Matrix p p ℂ} (hH : H.IsHermitian) (φ : EuclideanSpace ℂ p) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H φ‖ ^ 2 =
      (⟪φ, Matrix.toEuclideanCLM (𝕜 := ℂ) (H * H) φ⟫_ℂ).re := by
  have h1 := congrArg Complex.re (show ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H φ,
      Matrix.toEuclideanCLM (𝕜 := ℂ) H φ⟫_ℂ =
      ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) H φ‖ ^ 2 : ℝ) : ℂ) by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl)
  rw [Complex.ofReal_re] at h1
  rw [← h1, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM, hH.eq]

theorem pureQFI_weakEntanglement_eq_inner_sq {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n)
    (h0 : ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0 ∨
      ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ = 0) :
    pureQFI (weakEntanglementState H_A H_B φ₀A φ₀B 0) (weakEntanglementDeriv H_A H_B φ₀A φ₀B) =
      4 * (⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) (H_A * H_A) φ₀A⟫_ℂ).re *
        (⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) (H_B * H_B) φ₀B⟫_ℂ).re := by
  rw [pureQFI_weakEntanglement H_A H_B φ₀A φ₀B h0,
    norm_sq_toEuclideanCLM_eq_re_inner hHA φ₀A, norm_sq_toEuclideanCLM_eq_re_inner hHB φ₀B]

/-- Derivative `|∂_x ψ_x⟩ = -i (H_A ⊗ H_B) exp(-i x H_A ⊗ H_B) (|φ_0^A⟩ ⊗ |φ_0^B⟩)` at
arbitrary `x : ℝ`. -/
def weakEntanglementDerivAt (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n) (x : ℝ) :
    EuclideanSpace ℂ (m × n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    ((-Complex.I • (H_A ⊗ₖ H_B)) *
      NormedSpace.exp ((-Complex.I * (x : ℂ)) • (H_A ⊗ₖ H_B))) (ketProd φ₀A φ₀B)

/-- Definitional expansion of `weakEntanglementDerivAt`. -/
theorem weakEntanglementDerivAt_def (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n) (x : ℝ) :
    weakEntanglementDerivAt H_A H_B φ₀A φ₀B x = Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((-Complex.I • (H_A ⊗ₖ H_B)) *
        NormedSpace.exp ((-Complex.I * (x : ℂ)) • (H_A ⊗ₖ H_B))) (ketProd φ₀A φ₀B) := by rfl

@[simp] theorem weakEntanglementDerivAt_zero (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n) :
    weakEntanglementDerivAt H_A H_B φ₀A φ₀B 0 = weakEntanglementDeriv H_A H_B φ₀A φ₀B := by
  simp only [weakEntanglementDerivAt_def, Complex.ofReal_zero, mul_zero, zero_smul,
    NormedSpace.exp_zero, mul_one, map_neg, map_smul, neg_apply, smul_apply,
    kronecker_toEuclideanCLM_ketProd, neg_smul, weakEntanglementDeriv_def]

theorem hasDerivAt_weakEntanglementState (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n) (x : ℝ) :
    HasDerivAt (weakEntanglementState H_A H_B φ₀A φ₀B)
      (weakEntanglementDerivAt H_A H_B φ₀A φ₀B x) x :=
  hasDerivAt_toEuclideanCLM_exp_neg_I_smul_apply (H_A ⊗ₖ H_B) (ketProd φ₀A φ₀B) x

private theorem weakEntanglementDerivAt_eq_toEuclideanCLM_exp
    (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n) (x : ℝ) :
    weakEntanglementDerivAt H_A H_B φ₀A φ₀B x =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (x : ℂ)) • (H_A ⊗ₖ H_B)))
        (weakEntanglementDeriv H_A H_B φ₀A φ₀B) := by
  rw [weakEntanglementDerivAt_def, exp_neg_I_smul_comm_neg_I_smul, map_mul, mul_apply_eq_comp]
  congr 1
  simp only [map_neg, map_smul, neg_apply, smul_apply, kronecker_toEuclideanCLM_ketProd,
    neg_smul, weakEntanglementDeriv_def]

/-- Exact pre-postselection QFI
`I(ρ_x) = 4 ⟨φ_0^A | H_A^2 | φ_0^A⟩ ⟨φ_0^B | H_B^2 | φ_0^B⟩` for all `x : ℝ` (`L367`). -/
theorem pureQFI_weakEntanglement_all_x {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian)
    {φ₀A : EuclideanSpace ℂ m} {φ₀B : EuclideanSpace ℂ n}
    (hφA : ‖φ₀A‖ = 1) (hφB : ‖φ₀B‖ = 1)
    (h0 : ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0 ∨
      ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ = 0) (x : ℝ) :
    pureQFI (weakEntanglementState H_A H_B φ₀A φ₀B x)
        (weakEntanglementDerivAt H_A H_B φ₀A φ₀B x) =
      4 * (⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) (H_A * H_A) φ₀A⟫_ℂ).re *
        (⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) (H_B * H_B) φ₀B⟫_ℂ).re := by
  have hHAB : (H_A ⊗ₖ H_B).IsHermitian := kronecker_isHermitian hHA hHB
  have hnorm_x : ‖weakEntanglementState H_A H_B φ₀A φ₀B x‖ = 1 :=
    norm_weakEntanglementState hHA hHB hφA hφB x
  have hinner_x :
      ⟪weakEntanglementState H_A H_B φ₀A φ₀B x,
        weakEntanglementDerivAt H_A H_B φ₀A φ₀B x⟫_ℂ = 0 := by
    rw [weakEntanglementState_def, weakEntanglementDerivAt_eq_toEuclideanCLM_exp,
      inner_toEuclideanCLM_exp_neg_I_smul hHAB x, ← weakEntanglementState_zero H_A H_B φ₀A φ₀B]
    exact inner_weakEntanglementState_zero_deriv H_A H_B φ₀A φ₀B h0
  have hnorm_deriv :
      ‖weakEntanglementDerivAt H_A H_B φ₀A φ₀B x‖ =
        ‖weakEntanglementDeriv H_A H_B φ₀A φ₀B‖ := by
    rw [weakEntanglementDerivAt_eq_toEuclideanCLM_exp,
      norm_toEuclideanCLM_exp_neg_I_smul hHAB x]
  rw [pureQFI_def, fubiniStudyMetric_def, norm_orthDeriv_sq hnorm_x, hinner_x, norm_zero,
    zero_pow two_ne_zero, sub_zero, hnorm_deriv, weakEntanglementDeriv_def, norm_smul, norm_neg,
    Complex.norm_I, one_mul, norm_ketProd, mul_pow, mul_assoc,
    norm_sq_toEuclideanCLM_eq_re_inner hHA φ₀A, norm_sq_toEuclideanCLM_eq_re_inner hHB φ₀B]

theorem partialTraceRight_weakEntanglement_orthProj (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n)
    (h0 : ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0 ∨
      ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ = 0)
    (hHB : Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B ≠ 0) :
    (ketBra (normOrthDeriv (weakEntanglementState H_A H_B φ₀A φ₀B 0)
          (weakEntanglementDeriv H_A H_B φ₀A φ₀B))
        (normOrthDeriv (weakEntanglementState H_A H_B φ₀A φ₀B 0)
          (weakEntanglementDeriv H_A H_B φ₀A φ₀B))).partialTraceRight =
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖ ^ 2 : ℂ)⁻¹ •
        ketBra (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A) := by
  set u := Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A
  set v := Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B
  rw [normOrthDeriv_def, orthDeriv_weakEntanglement H_A H_B φ₀A φ₀B h0, weakEntanglementDeriv_def,
    norm_smul, norm_neg, Complex.norm_I, one_mul, norm_ketProd, smul_smul, ketBra_smul_left,
    ketBra_smul_right, smul_smul, ketBra_ketProd, Matrix.partialTraceRight_smul,
    Matrix.partialTraceRight_kronecker, trace_ketBra, inner_self_eq_norm_sq_to_K, smul_smul]
  have hv_ne : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hHB
  congr 1; simp only [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_neg,
    Complex.conj_I, neg_neg]; push_cast
  calc (((‖u‖ : ℂ) * ‖v‖)⁻¹ * -Complex.I) * (((‖u‖ : ℂ) * ‖v‖)⁻¹ * Complex.I) * (‖v‖ : ℂ) ^ 2
      = ((‖u‖ : ℂ) * ‖v‖)⁻¹ ^ 2 * (-Complex.I * Complex.I) * (‖v‖ : ℂ) ^ 2 := by ring
    _ = ((‖u‖ : ℂ) ^ 2)⁻¹ := by
      rw [neg_mul, Complex.I_mul_I, neg_neg, mul_one]; field_simp [hv_ne]

theorem partialTraceRight_weakEntanglement_state (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) {φ₀B : EuclideanSpace ℂ n} (hφB : ‖φ₀B‖ = 1) :
    (ketBra (weakEntanglementState H_A H_B φ₀A φ₀B 0)
        (weakEntanglementState H_A H_B φ₀A φ₀B 0)).partialTraceRight = ketBra φ₀A φ₀A := by
  rw [weakEntanglementState_zero, ketBra_ketProd, Matrix.partialTraceRight_kronecker,
    trace_ketBra, inner_self_eq_norm_sq_to_K, hφB]; simp

theorem partialTraceRight_weakEntanglement_cross (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ)
    (φ₀A : EuclideanSpace ℂ m) (φ₀B : EuclideanSpace ℂ n)
    (h0 : ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0 ∨
      ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ = 0) :
    (ketBra (orthDeriv (weakEntanglementState H_A H_B φ₀A φ₀B 0)
          (weakEntanglementDeriv H_A H_B φ₀A φ₀B))
        (weakEntanglementState H_A H_B φ₀A φ₀B 0)).partialTraceRight =
      (-Complex.I * ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ) •
        (H_A * ketBra φ₀A φ₀A) := by
  rw [orthDeriv_weakEntanglement H_A H_B φ₀A φ₀B h0, weakEntanglementState_zero,
    weakEntanglementDeriv_def, ketBra_smul_left, ketBra_ketProd, Matrix.partialTraceRight_smul,
    Matrix.partialTraceRight_kronecker, trace_ketBra, smul_smul, matrix_mul_ketBra]

private theorem bessel_two_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0) (x : H) :
    ‖⟪e₁, x⟫_ℂ‖ ^ 2 + ‖⟪e₂, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let p : H := ⟪e₁, x⟫_ℂ • e₁ + ⟪e₂, x⟫_ℂ • e₂
  have h1 : ⟪e₁, x - p⟫_ℂ = 0 := by
    simp [p, inner_sub_right, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      he₁, horth]
  have h2 : ⟪e₂, x - p⟫_ℂ = 0 := by
    simp [p, inner_sub_right, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      he₂, show ⟪e₂, e₁⟫_ℂ = 0 by rw [← inner_conj_symm, horth, map_zero]]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (⟪e₁, x⟫_ℂ • e₁)
    (⟪e₂, x⟫_ℂ • e₂) (by rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero])
  rw [← sq, ← sq, ← sq, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one] at hp
  have hpr : ⟪p, x - p⟫_ℂ = 0 := by simp [p, inner_add_left, inner_smul_left, h1, h2]
  have hx := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (x - p) hpr
  rw [add_sub_cancel, ← sq, ← sq, ← sq, hp] at hx; linarith [sq_nonneg ‖x - p‖]

private theorem one_sub_rankOne_add_posSemidef
    {u φ : EuclideanSpace ℂ m} (hu : u ≠ 0) (c : ℝ) (hc1 : c ≤ 1)
    (hφ : c = 0 ∨ (‖φ‖ = 1 ∧ ⟪φ, u⟫_ℂ = 0)) :
    (1 - ((‖u‖ ^ 2 : ℂ)⁻¹ • ketBra u u + (c : ℂ) • ketBra φ φ)).PosSemidef := by
  rw [posSemidef_iff_nonneg_toEuclideanCLM, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_complex]; intro x
  set e₁ : EuclideanSpace ℂ m := (‖u‖ : ℂ)⁻¹ • u
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have he₁_kb : ketBra e₁ e₁ = (‖u‖ ^ 2 : ℂ)⁻¹ • ketBra u u := by
    rw [ketBra_smul_left, ketBra_smul_right, smul_smul, Complex.star_def, map_inv₀,
      Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, ← sq, Complex.ofReal_pow]
  have hineq : 0 ≤ ‖x‖ ^ 2 - ‖⟪e₁, x⟫_ℂ‖ ^ 2 - c * ‖⟪φ, x⟫_ℂ‖ ^ 2 := by
    rcases hφ with rfl | ⟨hφ1, hφu⟩
    · have hb := norm_inner_le_norm (𝕜 := ℂ) e₁ x; rw [he₁, one_mul] at hb
      linarith [pow_le_pow_left₀ (norm_nonneg _) hb 2]
    · have horth : ⟪e₁, φ⟫_ℂ = 0 := by
        simp [e₁, inner_smul_left, show ⟪u, φ⟫_ℂ = 0 by rw [← inner_conj_symm, hφu, map_zero]]
      linarith [bessel_two_norm_sq he₁ hφ1 horth x,
        mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖⟪φ, x⟫_ℂ‖)]
  have hcn (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsq : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hinner : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ)
      (1 - ((‖u‖ ^ 2 : ℂ)⁻¹ • ketBra u u + (c : ℂ) • ketBra φ φ)) x, x⟫_ℂ =
      ((‖x‖ ^ 2 - ‖⟪e₁, x⟫_ℂ‖ ^ 2 - c * ‖⟪φ, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [← he₁_kb, map_sub, map_add, map_one, map_smul, sub_apply, one_apply_eq_self,
      add_apply, smul_apply, toEuclideanCLM_ketBra, rankOne_apply, inner_sub_left, inner_add_left,
      inner_smul_left, Complex.conj_ofReal, hsq]
    rw [hcn ⟪e₁, x⟫_ℂ, hcn ⟪φ, x⟫_ℂ]; push_cast; ring
  rw [hinner]; exact ⟨rfl, hineq⟩

private theorem weakEntanglement_lcc_of_data [Fintype Ω]
    {φ₀A : EuclideanSpace ℂ m} {φ₀B : EuclideanSpace ℂ n}
    {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hHA : Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A ≠ 0)
    (hHB : Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B ≠ 0)
    {S : Finset Ω} {q p : Ω → ℝ} {c : ℝ} (hq_pos : ∀ ω ∈ S, 0 < q ω)
    (hq_sum : ∑ ω ∈ S, q ω = 1) (hp_pos : ∀ ω ∈ S, 0 < p ω) (hp_lt : ∑ ω ∈ S, p ω < 1)
    {E_A : Ω → Matrix m m ℂ} (hPOVM : Matrix.IsPOVM E_A)
    (hc_orth : (c = 0 ∧ ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ = 0) ∨
      ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0)
    (hES : ∀ ω ∈ S, E_A ω = (q ω : ℂ) • ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖ ^ 2 :
      ℂ)⁻¹ • ketBra (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)) + (c : ℂ) • ketBra φ₀A φ₀A)
    (hprob : ∀ ω ∈ S, outcomeProb (weakEntanglementState H_A H_B φ₀A φ₀B 0)
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E_A ω ⊗ₖ (1 : Matrix n n ℂ))) ω = p ω) :
    let ψ₀ := weakEntanglementState H_A H_B φ₀A φ₀B 0
    let ψ' := weakEntanglementDeriv H_A H_B φ₀A φ₀B
    let E_AB := fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E_A ω ⊗ₖ (1 : Matrix n n ℂ))
    IsMinRetainedEfficientLCC ψ₀ ψ' E_AB S ∧ compressionLoss ψ₀ ψ' E_AB S = 0 ∧
      compressionCapacity ψ₀ E_AB S = (∑ ω ∈ S, p ω)⁻¹ ∧
      compressionGain ψ₀ ψ' E_AB S = ∑ ω ∈ S, q ω / p ω := by
  intro ψ₀ ψ' E_AB
  have h0 : ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0 ∨
      ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ = 0 :=
    hc_orth.elim (fun ⟨_, hb⟩ ↦ Or.inr hb) Or.inl
  have hu_ne : (‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hHA)
  have hu_sq : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A,
      Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ =
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖ : ℂ) ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; rfl
  have hqfi : 0 < pureQFI ψ₀ ψ' := by rw [pureQFI_weakEntanglement H_A H_B φ₀A φ₀B h0]; positivity
  have hret_perp : ∀ ω ∈ S, (E_A ω *
      (ketBra (normOrthDeriv ψ₀ ψ') (normOrthDeriv ψ₀ ψ')).partialTraceRight).trace =
      (q ω : ℂ) := fun ω hω ↦ by
    rw [partialTraceRight_weakEntanglement_orthProj H_A H_B φ₀A φ₀B h0 hHB, hES ω hω]
    simp only [Matrix.add_mul, smul_mul_assoc, mul_smul_comm, ketBra_mul_ketBra,
      Matrix.trace_add, Matrix.trace_smul, trace_ketBra, smul_eq_mul, hu_sq]
    rcases hc_orth with ⟨rfl, _⟩ | hA0
    · simp only [Complex.ofReal_zero, zero_mul, add_zero]; field_simp [hu_ne]
    · simp only [hA0, mul_zero, zero_mul, add_zero]; field_simp [hu_ne]
  have hcross : ∀ ω ∈ S,
      (E_A ω * (ketBra (orthDeriv ψ₀ ψ') ψ₀).partialTraceRight).trace = 0 := fun ω hω ↦ by
    rw [partialTraceRight_weakEntanglement_cross H_A H_B φ₀A φ₀B h0]
    rcases hc_orth with ⟨_, hb0⟩ | ha0
    · rw [hb0]; simp
    · rw [mul_smul_comm, hES ω hω, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, matrix_mul_ketBra, ketBra_mul_ketBra, ketBra_mul_ketBra, ha0, zero_smul,
        smul_zero, add_zero]; simp only [Matrix.trace_smul, trace_ketBra, ha0, smul_zero]
  have hsum_perp : ((∑ ω ∈ S, E_A ω) *
      (ketBra (normOrthDeriv ψ₀ ψ') (normOrthDeriv ψ₀ ψ')).partialTraceRight).trace.re = 1 := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum,
      Finset.sum_congr rfl fun ω hω ↦ by rw [hret_perp ω hω, Complex.ofReal_re], hq_sum]
  have hlt_one : ((∑ ω ∈ S, E_A ω) * (ketBra ψ₀ ψ₀).partialTraceRight).trace.re < 1 := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_congr rfl fun ω hω ↦ by
      rw [← outcomeProb_kronecker_one ψ₀ E_A ω, hprob ω hω]]; exact hp_lt
  have hret_orth : ∀ ω ∈ S,
      0 < (E_A ω * (ketBra (orthDeriv ψ₀ ψ') (orthDeriv ψ₀ ψ')).partialTraceRight).trace.re :=
    fun ω hω ↦ by
      rw [ketBra_orthDeriv_eq_smul_normOrthDeriv, Matrix.partialTraceRight_smul, mul_smul_comm,
        Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hret_perp ω hω, Complex.ofReal_re]
      exact mul_pos ((fubiniStudyMetric_pos_iff ψ₀ ψ').mpr ((pureQFI_pos_iff ψ₀ ψ').mp hqfi))
        (hq_pos ω hω)
  have hlcc := isMinRetainedEfficientLCC_kronecker_one hPOVM hqfi
    (fun ω hω ↦ by rw [← outcomeProb_kronecker_one, hprob ω hω]; exact hp_pos ω hω)
    hsum_perp hcross hlt_one hret_orth
  refine ⟨hlcc, (isEfficientLCC_iff.mp (isMinRetainedEfficientLCC_iff.mp hlcc).1).2.2.2.1,
    by rw [compressionCapacity_def, Finset.sum_congr rfl hprob], ?_⟩
  have hterm : ∀ ω ∈ S, postStateQFI ψ₀ ψ' E_AB ω = (q ω / p ω) * pureQFI ψ₀ ψ' := fun ω hω ↦ by
    have hc0 := (inner_orthDeriv_kronecker_one_eq_zero_iff ψ₀ ψ'
      (hPOVM.1 ω).isHermitian).mpr (hcross ω hω)
    have hqfi_ω : 4 * (⟪orthDeriv ψ₀ ψ', E_AB ω (orthDeriv ψ₀ ψ')⟫_ℂ).re =
        q ω * pureQFI ψ₀ ψ' := by
      rw [← outcomeQFI_def, outcomeQFI_kronecker_one, ketBra_orthDeriv_eq_smul_normOrthDeriv,
        Matrix.partialTraceRight_smul, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, hret_perp ω hω, Complex.ofReal_re, pureQFI_def]; ring
    rw [postStateQFI_def, hc0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero,
      hprob ω hω, hqfi_ω]; ring
  rw [compressionGain_def, Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    mul_div_cancel_right₀ _ hqfi.ne']

/-- Case 1 subsystem POVM (`L378`): `E_ω^A = q_ω ϱ_0^{⊥A} + ε |φ_0^A⟩⟨φ_0^A|` for `ω ∈ S`,
completed outside `S` by `completeSubsystemPOVM`. -/
def weakEntanglementCase1POVM [Fintype Ω] (φ₀A : EuclideanSpace ℂ m) (H_A : Matrix m m ℂ)
    (S : Finset Ω) (q : Ω → ℝ) (ε : ℝ) : Ω → Matrix m m ℂ :=
  completeSubsystemPOVM S fun ω ↦ (q ω : ℂ) • ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖ ^ 2 :
    ℂ)⁻¹ • ketBra (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)) + (ε : ℂ) • ketBra φ₀A φ₀A

/-- Definitional expansion of `weakEntanglementCase1POVM`. -/
theorem weakEntanglementCase1POVM_def [Fintype Ω] (φ₀A : EuclideanSpace ℂ m) (H_A : Matrix m m ℂ)
    (S : Finset Ω) (q : Ω → ℝ) (ε : ℝ) :
    weakEntanglementCase1POVM φ₀A H_A S q ε = completeSubsystemPOVM S fun ω ↦
      (q ω : ℂ) • ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖ ^ 2 : ℂ)⁻¹ •
        ketBra (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)) + (ε : ℂ) • ketBra φ₀A φ₀A := by rfl

theorem weakEntanglementCase1POVM_of_mem [Fintype Ω] (φ₀A : EuclideanSpace ℂ m)
    (H_A : Matrix m m ℂ) {S : Finset Ω} (q : Ω → ℝ) (ε : ℝ) {ω : Ω} (hω : ω ∈ S) :
    weakEntanglementCase1POVM φ₀A H_A S q ε ω =
      (q ω : ℂ) • ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖ ^ 2 : ℂ)⁻¹ •
        ketBra (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)) + (ε : ℂ) • ketBra φ₀A φ₀A :=
  completeSubsystemPOVM_of_mem hω

theorem weakEntanglementCase1POVM_isPOVM [Fintype Ω] {φ₀A : EuclideanSpace ℂ m} (hφA : ‖φ₀A‖ = 1)
    {H_A : Matrix m m ℂ} (hexpA : ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0)
    (hHA : Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A ≠ 0) {S : Finset Ω} (hS : S ≠ Finset.univ)
    {q : Ω → ℝ} (hq_pos : ∀ ω ∈ S, 0 < q ω) (hq_sum : ∑ ω ∈ S, q ω = 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : (S.card : ℝ) * ε < 1) :
    Matrix.IsPOVM (weakEntanglementCase1POVM φ₀A H_A S q ε) := by
  set u := Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A
  set rhoPerp : Matrix m m ℂ := (‖u‖ ^ 2 : ℂ)⁻¹ • ketBra u u
  refine isPOVM_completeSubsystemPOVM hS
    (fun ω hω ↦ ((ketBra_normalized_posSemidef u).smul (by exact_mod_cast (hq_pos ω hω).le)).add
      ((ketBra_self_posSemidef φ₀A).smul (by exact_mod_cast hε_pos.le))) ?_
  rw [show ∑ ω ∈ S, ((q ω : ℂ) • rhoPerp + (ε : ℂ) • ketBra φ₀A φ₀A) =
      rhoPerp + (((S.card : ℝ) * ε : ℝ) : ℂ) • ketBra φ₀A φ₀A by
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, hq_sum,
      Complex.ofReal_one, one_smul, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      Complex.ofReal_mul, Complex.ofReal_natCast]]
  exact one_sub_rankOne_add_posSemidef hHA ((S.card : ℝ) * ε) hε_lt.le (Or.inr ⟨hφA, hexpA⟩)

theorem weakEntanglementCase1_lcc [Fintype Ω]
    {φ₀A : EuclideanSpace ℂ m} (hφA : ‖φ₀A‖ = 1) {φ₀B : EuclideanSpace ℂ n} (hφB : ‖φ₀B‖ = 1)
    {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hexpA : ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0)
    (hHA : Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A ≠ 0)
    (hHB : Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B ≠ 0)
    {S : Finset Ω} (hS : S ≠ Finset.univ)
    {q : Ω → ℝ} (hq_pos : ∀ ω ∈ S, 0 < q ω) (hq_sum : ∑ ω ∈ S, q ω = 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : (S.card : ℝ) * ε < 1) :
    let ψ₀ := weakEntanglementState H_A H_B φ₀A φ₀B 0
    let ψ' := weakEntanglementDeriv H_A H_B φ₀A φ₀B
    let E_A := weakEntanglementCase1POVM φ₀A H_A S q ε
    let E_AB := fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E_A ω ⊗ₖ (1 : Matrix n n ℂ))
    IsMinRetainedEfficientLCC ψ₀ ψ' E_AB S ∧ compressionLoss ψ₀ ψ' E_AB S = 0 ∧
      compressionCapacity ψ₀ E_AB S = ((S.card : ℝ) * ε)⁻¹ ∧
      compressionGain ψ₀ ψ' E_AB S = ε⁻¹ := by
  intro ψ₀ ψ' E_A E_AB; set u := Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A
  have hPOVM := weakEntanglementCase1POVM_isPOVM hφA hexpA hHA hS hq_pos hq_sum hε_pos hε_lt
  have hES : ∀ ω ∈ S, E_A ω = (q ω : ℂ) • ((‖u‖ ^ 2 : ℂ)⁻¹ • ketBra u u) +
      (ε : ℂ) • ketBra φ₀A φ₀A := fun _ hω ↦ weakEntanglementCase1POVM_of_mem φ₀A H_A q ε hω
  have hφ_sq : ⟪φ₀A, φ₀A⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hφA]; simp
  have hu_orth : ⟪u, φ₀A⟫_ℂ = 0 := by rw [← inner_conj_symm, hexpA, map_zero]
  have hprob : ∀ ω ∈ S, outcomeProb ψ₀ E_AB ω = ε := fun ω hω ↦ by
    rw [outcomeProb_kronecker_one, partialTraceRight_weakEntanglement_state H_A H_B φ₀A hφB,
      hES ω hω, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ketBra_mul_ketBra,
      ketBra_mul_ketBra, hu_orth, zero_smul, smul_zero, smul_zero, zero_add, hφ_sq, one_smul,
      Matrix.trace_smul, trace_ketBra, hφ_sq, smul_eq_mul, mul_one, Complex.ofReal_re]
  rcases weakEntanglement_lcc_of_data hHA hHB hq_pos hq_sum (fun _ _ ↦ hε_pos)
    (by simpa using hε_lt) hPOVM (Or.inr hexpA) hES hprob with ⟨hlcc, hloss, hcap, hgain⟩
  exact ⟨hlcc, hloss, by rw [hcap]; simp, by rw [hgain, ← Finset.sum_div, hq_sum, one_div]⟩

/-- Case 2 subsystem POVM (`L387`): `E_ω^A = q_ω ϱ_0^{⊥A}` for `ω ∈ S`, completed outside `S` by
`completeSubsystemPOVM`. -/
def weakEntanglementCase2POVM [Fintype Ω] (φ₀A : EuclideanSpace ℂ m) (H_A : Matrix m m ℂ)
    (S : Finset Ω) (q : Ω → ℝ) : Ω → Matrix m m ℂ :=
  completeSubsystemPOVM S fun ω ↦ (q ω : ℂ) • ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖ ^ 2 :
    ℂ)⁻¹ • ketBra (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A))

/-- Definitional expansion of `weakEntanglementCase2POVM`. -/
theorem weakEntanglementCase2POVM_def [Fintype Ω] (φ₀A : EuclideanSpace ℂ m) (H_A : Matrix m m ℂ)
    (S : Finset Ω) (q : Ω → ℝ) :
    weakEntanglementCase2POVM φ₀A H_A S q = completeSubsystemPOVM S fun ω ↦
      (q ω : ℂ) • ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖ ^ 2 : ℂ)⁻¹ •
        ketBra (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)) := by rfl

theorem weakEntanglementCase2POVM_of_mem [Fintype Ω] (φ₀A : EuclideanSpace ℂ m)
    (H_A : Matrix m m ℂ) {S : Finset Ω} (q : Ω → ℝ) {ω : Ω} (hω : ω ∈ S) :
    weakEntanglementCase2POVM φ₀A H_A S q ω =
      (q ω : ℂ) • ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖ ^ 2 : ℂ)⁻¹ •
        ketBra (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A)) := completeSubsystemPOVM_of_mem hω

theorem weakEntanglementCase2POVM_isPOVM [Fintype Ω]
    {φ₀A : EuclideanSpace ℂ m} {H_A : Matrix m m ℂ}
    (hHA : Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A ≠ 0) {S : Finset Ω} (hS : S ≠ Finset.univ)
    {q : Ω → ℝ} (hq_pos : ∀ ω ∈ S, 0 < q ω) (hq_sum : ∑ ω ∈ S, q ω = 1) :
    Matrix.IsPOVM (weakEntanglementCase2POVM φ₀A H_A S q) := by
  set u := Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A
  set rhoPerp : Matrix m m ℂ := (‖u‖ ^ 2 : ℂ)⁻¹ • ketBra u u
  refine isPOVM_completeSubsystemPOVM hS
    (fun ω hω ↦ (ketBra_normalized_posSemidef u).smul (by exact_mod_cast (hq_pos ω hω).le)) ?_
  rw [show ∑ ω ∈ S, (q ω : ℂ) • rhoPerp = rhoPerp by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hq_sum, Complex.ofReal_one, one_smul]]
  simpa [rhoPerp] using one_sub_rankOne_add_posSemidef (φ := φ₀A) hHA 0 zero_le_one (Or.inl rfl)

theorem weakEntanglementCase2_lcc [Fintype Ω]
    {φ₀A : EuclideanSpace ℂ m} {φ₀B : EuclideanSpace ℂ n} (hφB : ‖φ₀B‖ = 1)
    {H_A : Matrix m m ℂ} {H_B : Matrix n n ℂ}
    (hexpB : ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ = 0)
    (hHB : Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B ≠ 0)
    (hexpA : ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ ≠ 0)
    (hvar : ‖⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ‖ <
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖)
    {S : Finset Ω} (hS : S ≠ Finset.univ)
    {q : Ω → ℝ} (hq_pos : ∀ ω ∈ S, 0 < q ω) (hq_sum : ∑ ω ∈ S, q ω = 1) :
    let ψ₀ := weakEntanglementState H_A H_B φ₀A φ₀B 0
    let ψ' := weakEntanglementDeriv H_A H_B φ₀A φ₀B
    let E_A := weakEntanglementCase2POVM φ₀A H_A S q
    let E_AB := fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (E_A ω ⊗ₖ (1 : Matrix n n ℂ))
    IsMinRetainedEfficientLCC ψ₀ ψ' E_AB S ∧ compressionLoss ψ₀ ψ' E_AB S = 0 ∧
      compressionCapacity ψ₀ E_AB S = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A‖ ^ 2 /
        ‖⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ‖ ^ 2 ∧
      compressionGain ψ₀ ψ' E_AB S = (S.card : ℝ) * compressionCapacity ψ₀ E_AB S := by
  intro ψ₀ ψ' E_A E_AB; set u := Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A
  have hHA : u ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg _) hvar).ne'
  have hPOVM := weakEntanglementCase2POVM_isPOVM hHA hS hq_pos hq_sum
  have hES : ∀ ω ∈ S, E_A ω = (q ω : ℂ) • ((‖u‖ ^ 2 : ℂ)⁻¹ • ketBra u u) +
      ((0 : ℝ) : ℂ) • ketBra φ₀A φ₀A := fun _ hω ↦ by
    rw [show E_A _ = (q _ : ℂ) • ((‖u‖ ^ 2 : ℂ)⁻¹ • ketBra u u) from
      weakEntanglementCase2POVM_of_mem φ₀A H_A q hω, Complex.ofReal_zero, zero_smul, add_zero]
  have hu_re_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hHA)
  have hexpA_pos : 0 < ‖⟪φ₀A, u⟫_ℂ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hexpA)
  have hvar_sq : ‖⟪φ₀A, u⟫_ℂ‖ ^ 2 < ‖u‖ ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg ⟪φ₀A, u⟫_ℂ, norm_nonneg u]) hvar
  have hprob : ∀ ω ∈ S, outcomeProb ψ₀ E_AB ω = q ω * (‖⟪φ₀A, u⟫_ℂ‖ ^ 2 / ‖u‖ ^ 2) :=
    fun ω hω ↦ by
      rw [outcomeProb_kronecker_one, partialTraceRight_weakEntanglement_state H_A H_B φ₀A hφB,
        show E_A ω = (q ω : ℂ) • ((‖u‖ ^ 2 : ℂ)⁻¹ • ketBra u u) from
          weakEntanglementCase2POVM_of_mem φ₀A H_A q hω,
        smul_mul_assoc, smul_mul_assoc, ketBra_mul_ketBra, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, trace_ketBra, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        show ⟪u, φ₀A⟫_ℂ * ⟪φ₀A, u⟫_ℂ = ((‖⟪φ₀A, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) by
          rw [← inner_conj_symm, Complex.conj_mul']; push_cast; rfl]
      norm_cast; ring
  rcases weakEntanglement_lcc_of_data hHA hHB hq_pos hq_sum
    (fun ω hω ↦ mul_pos (hq_pos ω hω) (div_pos hexpA_pos hu_re_pos))
    (by rw [← Finset.sum_mul, hq_sum, one_mul, div_lt_one hu_re_pos]; exact hvar_sq)
    hPOVM (Or.inl ⟨rfl, hexpB⟩) hES hprob with ⟨hlcc, hloss, hcap, hgain⟩
  have hcap' : compressionCapacity ψ₀ E_AB S = ‖u‖ ^ 2 / ‖⟪φ₀A, u⟫_ℂ‖ ^ 2 := by
    rw [hcap, ← Finset.sum_mul, hq_sum, one_mul, inv_div]
  refine ⟨hlcc, hloss, hcap', ?_⟩
  rw [hgain, Finset.sum_congr rfl fun ω hω ↦ show q ω / (q ω * (‖⟪φ₀A, u⟫_ℂ‖ ^ 2 / ‖u‖ ^ 2)) =
      ‖u‖ ^ 2 / ‖⟪φ₀A, u⟫_ℂ‖ ^ 2 by
    have hq_ne := (hq_pos ω hω).ne'; field_simp [hq_ne, hexpA_pos.ne', hu_re_pos.ne'],
    Finset.sum_const, nsmul_eq_mul, hcap']

end WeakEntanglement
end Papers.arxiv_2311_06679
