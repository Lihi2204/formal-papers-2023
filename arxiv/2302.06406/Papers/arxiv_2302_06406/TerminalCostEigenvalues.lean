module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arne Bouillon, Giovanni Samaey, and Karl Meerbergen, "On Generalized Preconditioners for
Time-Parallel Parabolic Optimal Control", arXiv:2302.06406, https://arxiv.org/abs/2302.06406
(published in SIAM J. Sci. Comput., 2024, https://doi.org/10.1137/23m1553194). Original paper
copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_06406/README.md. -/

public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Terminal-Cost ParaDiag Preconditioner Eigenvalues and Small-`α` Limit

Eigenvalue theory and explicit `α → 0` spectral asymptotics for the scalar block-triangular
ParaDiag preconditioner of implicit-Euler terminal-cost parabolic optimal control systems
(Section 3.2 and Appendix B of Bouillon, Samaey, and Meerbergen, `arXiv:2302.06406`).

## Main declarations

- **Scalar terminal-cost matrices**:
  `tcC`, `tcBottomRightE`, `tcScalarP`, `tcScalarAAO`, `tcScalarR`, `tcScalarP_add_tcScalarR`,
  `tcMred`.
- **Direct algebraic inversion and singularity counterexample**:
  `tcCInv`, `tcC_mul_tcCInv`, `tcCInv_mul_tcC`, `det_tcC`, `isUnit_tcC`, `inv_tcC`,
  `det_tcScalarP`, `isUnit_tcScalarP`, `inv_tcScalarP`, `tcScalarP_singular_counterexample`.
- **Exact characteristic polynomial, spectrum, and `α → 0` eigenvalue limits**:
  `tcMiddleEmb`, `tcScalar_perturbation_apply_eq_zero_of_ne`,
  `submatrix_tcScalar_perturbation_tcMiddleEmb`, `charpoly_tcScalar_perturbation`,
  `spectrum_tcScalar_perturbation`, `spectrum_tcScalar_preconditioned`, `tendsto_tcMred_zero`,
  `tcEig₁`, `tcEig₂`, `exists_tcEigs_tendsto_zero`, `tcScalarP_intended_domain_witness`.

## Source correspondence

Corresponds to `src/pd-tc/anal.tex` and `src/apdx-pdtce.tex`
(`\label{sec:apdx-pdtce}`, `arXiv:2302.06406`), proved under standard Lean axioms:
- `\label{eq:pd-tc:anal:resc}`, `\label{thm:pd-tc:eigs:M}`:
  `tcC`, `tcBottomRightE`, `tcScalarP`, `tcScalarAAO`, `tcScalarR`, `tcScalarP_add_tcScalarR`.
- `\label{eq:lmm:pd-tc:anal:eigs:Mred}`, `\label{eq:pd-tc:anal:Mred}`:
  `tcMred`, `tcCInv`, `tcC_mul_tcCInv`, `inv_tcC`, `submatrix_tcScalar_perturbation_tcMiddleEmb`.
- `\label{thm:pd-tc:eigs}`, `\label{eq:lmm:pd-tc:anal:eigs:lim}`:
  `charpoly_tcScalar_perturbation`, `spectrum_tcScalar_perturbation`,
  `spectrum_tcScalar_preconditioned`, `tendsto_tcMred_zero`, `exists_tcEigs_tendsto_zero`.

## Formalization Notes

In `\label{thm:pd-tc:eigs}` (`src/pd-tc/anal.tex`, lines 61–96, `arXiv:2302.06406`), the
invertibility of the scalar preconditioner `P_σ(α)` requires the non-resonance condition
`1 - α * φ ^ L ≠ 0`, since `det(tcC L α φ) = 1 - α * φ ^ L` and
`det(tcScalarP L α φ ψ) = (1 - α * φ ^ L) ^ 2`. This is witnessed at `L = 4`, `α = 16`,
`φ = 1 / 2`, `ψ = 1` by `tcScalarP_singular_counterexample`.
-/

public section

open scoped Matrix Topology Polynomial

namespace Papers.arxiv_2302_06406

/-! ### 1. Scalar terminal-cost matrices -/

/-- Top-left twisted-circulant time-stepping block `1 - φ • Matrix.twistedShift n α` of the scalar
terminal-cost ParaDiag preconditioner. -/
def tcC (n : ℕ) (α φ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - φ • Matrix.twistedShift n α

/-- Definitional equation for `tcC`. -/
theorem tcC_def (n : ℕ) (α φ : ℝ) :
    tcC n α φ = 1 - φ • Matrix.twistedShift n α := by rfl

@[simp, grind =]
theorem tcC_apply (n : ℕ) (α φ : ℝ) (i j : Fin n) :
    tcC n α φ i j = (if i = j then 1 else 0) -
      φ * (if (i : ℕ) = j + 1 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n then α else 0) := by
  simp [tcC_def, Matrix.one_apply]

@[simp, grind =]
theorem tcC_zero (n : ℕ) (φ : ℝ) :
    tcC n 0 φ = 1 - φ • Matrix.subdiagShift n := by
  simp [tcC_def]

/-- The `n × n` matrix `E` whose only nonzero entry is `1` in the bottom-right corner
`(n - 1, n - 1)`. -/
def tcBottomRightE (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then 1 else 0

/-- Definitional equation for `tcBottomRightE`. -/
theorem tcBottomRightE_def (n : ℕ) :
    tcBottomRightE n =
      Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then 1 else 0 := by rfl

@[simp, grind =]
theorem tcBottomRightE_apply (n : ℕ) (i j : Fin n) :
    tcBottomRightE n i j = if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then 1 else 0 := by rfl

@[simp]
theorem transpose_tcBottomRightE (n : ℕ) :
    (tcBottomRightE n)ᵀ = tcBottomRightE n := by
  ext i j
  simp [and_comm]

/-- The `2n × 2n` block-upper-triangular scalar terminal-cost preconditioner
`fromBlocks (tcC n α φ) (ψ • 1) 0 (tcC n α φ)ᵀ`. -/
def tcScalarP (n : ℕ) (α φ ψ : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (tcC n α φ) (ψ • 1) 0 (tcC n α φ)ᵀ

/-- Definitional equation for `tcScalarP`. -/
theorem tcScalarP_def (n : ℕ) (α φ ψ : ℝ) :
    tcScalarP n α φ ψ = Matrix.fromBlocks (tcC n α φ) (ψ • 1) 0 (tcC n α φ)ᵀ := by rfl

@[simp, grind =]
theorem tcScalarP_inl_inl (n : ℕ) (α φ ψ : ℝ) (i j : Fin n) :
    tcScalarP n α φ ψ (Sum.inl i) (Sum.inl j) = tcC n α φ i j := by rfl

@[simp, grind =]
theorem tcScalarP_inl_inr (n : ℕ) (α φ ψ : ℝ) (i j : Fin n) :
    tcScalarP n α φ ψ (Sum.inl i) (Sum.inr j) = if i = j then ψ else 0 := by
  simp [tcScalarP_def, Matrix.one_apply]

@[simp, grind =]
theorem tcScalarP_inr_inl (n : ℕ) (α φ ψ : ℝ) (i j : Fin n) :
    tcScalarP n α φ ψ (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem tcScalarP_inr_inr (n : ℕ) (α φ ψ : ℝ) (i j : Fin n) :
    tcScalarP n α φ ψ (Sum.inr i) (Sum.inr j) = tcC n α φ j i := by rfl

/-- The `2n × 2n` rescaled scalar terminal-cost all-at-once matrix. -/
def tcScalarAAO (n : ℕ) (φ ψ : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (1 - φ • Matrix.subdiagShift n) (ψ • 1)
    (-tcBottomRightE n) (1 - φ • Matrix.subdiagShift n)ᵀ

/-- Definitional equation for `tcScalarAAO`. -/
theorem tcScalarAAO_def (n : ℕ) (φ ψ : ℝ) :
    tcScalarAAO n φ ψ = Matrix.fromBlocks (1 - φ • Matrix.subdiagShift n) (ψ • 1)
      (-tcBottomRightE n) (1 - φ • Matrix.subdiagShift n)ᵀ := by rfl

@[simp, grind =]
theorem tcScalarAAO_inl_inl (n : ℕ) (φ ψ : ℝ) (i j : Fin n) :
    tcScalarAAO n φ ψ (Sum.inl i) (Sum.inl j) =
      (if i = j then 1 else 0) - φ * (if (i : ℕ) = j + 1 then 1 else 0) := by
  simp [tcScalarAAO_def, Matrix.one_apply]

@[simp, grind =]
theorem tcScalarAAO_inl_inr (n : ℕ) (φ ψ : ℝ) (i j : Fin n) :
    tcScalarAAO n φ ψ (Sum.inl i) (Sum.inr j) = if i = j then ψ else 0 := by
  simp [tcScalarAAO_def, Matrix.one_apply]

@[simp, grind =]
theorem tcScalarAAO_inr_inl (n : ℕ) (φ ψ : ℝ) (i j : Fin n) :
    tcScalarAAO n φ ψ (Sum.inr i) (Sum.inl j) = -tcBottomRightE n i j := by rfl

@[simp, grind =]
theorem tcScalarAAO_inr_inr (n : ℕ) (φ ψ : ℝ) (i j : Fin n) :
    tcScalarAAO n φ ψ (Sum.inr i) (Sum.inr j) =
      (if j = i then 1 else 0) - φ * (if (j : ℕ) = i + 1 then 1 else 0) := by
  simp only [tcScalarAAO_def, Matrix.fromBlocks_apply₂₂, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_subdiagShift, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, TauCeti.superdiagonalShift_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- The `2n × 2n` low-rank perturbation matrix `R_σ(α) = A_σ - P_σ(α)` of the scalar terminal-cost
all-at-once system. -/
def tcScalarR (n : ℕ) (α φ : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (φ • (Matrix.twistedShift n α - Matrix.subdiagShift n)) 0
    (-tcBottomRightE n) (φ • (Matrix.twistedShift n α - Matrix.subdiagShift n))ᵀ

/-- Definitional equation for `tcScalarR`. -/
theorem tcScalarR_def (n : ℕ) (α φ : ℝ) :
    tcScalarR n α φ =
      Matrix.fromBlocks (φ • (Matrix.twistedShift n α - Matrix.subdiagShift n)) 0
        (-tcBottomRightE n) (φ • (Matrix.twistedShift n α - Matrix.subdiagShift n))ᵀ := by rfl

private lemma twistedShift_sub_subdiagShift_apply (n : ℕ) (α : ℝ) (i j : Fin n) :
    (Matrix.twistedShift n α - (Matrix.subdiagShift n : Matrix (Fin n) (Fin n) ℝ)) i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n then α else 0 := by
  simp only [Matrix.sub_apply, Matrix.twistedShift_apply, Matrix.subdiagShift_apply]
  split_ifs <;> first | omega | simp

@[simp, grind =]
theorem tcScalarR_inl_inl (n : ℕ) (α φ : ℝ) (i j : Fin n) :
    tcScalarR n α φ (Sum.inl i) (Sum.inl j) =
      if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n then φ * α else 0 := by
  rw [tcScalarR_def, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul,
    twistedShift_sub_subdiagShift_apply]
  split_ifs <;> ring

@[simp, grind =]
theorem tcScalarR_inl_inr (n : ℕ) (α φ : ℝ) (i j : Fin n) :
    tcScalarR n α φ (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =]
theorem tcScalarR_inr_inl (n : ℕ) (α φ : ℝ) (i j : Fin n) :
    tcScalarR n α φ (Sum.inr i) (Sum.inl j) = -tcBottomRightE n i j := by rfl

@[simp, grind =]
theorem tcScalarR_inr_inr (n : ℕ) (α φ : ℝ) (i j : Fin n) :
    tcScalarR n α φ (Sum.inr i) (Sum.inr j) =
      if (j : ℕ) = 0 ∧ (i : ℕ) + 1 = n then φ * α else 0 := by
  rw [tcScalarR_def, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, twistedShift_sub_subdiagShift_apply]
  split_ifs <;> ring

/-- Additive decomposition `P_σ(α) + R_σ(α) = A_σ` of the scalar terminal-cost all-at-once matrix
into the block-triangular ParaDiag preconditioner plus its low-rank perturbation. -/
@[simp]
theorem tcScalarP_add_tcScalarR (n : ℕ) (α φ ψ : ℝ) :
    tcScalarP n α φ ψ + tcScalarR n α φ = tcScalarAAO n φ ψ := by
  rw [tcScalarP_def, tcScalarR_def, tcScalarAAO_def, Matrix.fromBlocks_add]
  congr 1
  · rw [tcC_def, smul_sub, sub_add_sub_cancel]
  · exact add_zero _
  · exact zero_add _
  · rw [← Matrix.transpose_add, tcC_def, smul_sub, sub_add_sub_cancel]

/-- Equivalent subtraction identity `A_σ - P_σ(α) = R_σ(α)`. -/
@[simp]
theorem tcScalarAAO_sub_tcScalarP (n : ℕ) (α φ ψ : ℝ) :
    tcScalarAAO n φ ψ - tcScalarP n α φ ψ = tcScalarR n α φ :=
  sub_eq_of_eq_add' (tcScalarP_add_tcScalarR n α φ ψ).symm

/-- The `2 × 2` reduced matrix `M_red` whose eigenvalues coincide with the two potentially nonzero
eigenvalues of `(tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ`. -/
noncomputable def tcMred (n : ℕ) (α φ ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := 1 - α * φ ^ n
  let g := (1 - φ ^ (2 * n)) / (1 - φ ^ 2)
  Matrix.of fun (i j : Fin 2) ↦
    if i = 0 then
      if j = 0 then α * φ ^ n / d + ψ / d ^ 2 * g
      else -(α * φ * ψ / d ^ 2 * g)
    else
      if j = 0 then -(φ ^ (n - 1) / d)
      else α * φ ^ n / d

/-- Definitional equation for `tcMred`. -/
theorem tcMred_def (n : ℕ) (α φ ψ : ℝ) :
    tcMred n α φ ψ =
      let d := 1 - α * φ ^ n
      let g := (1 - φ ^ (2 * n)) / (1 - φ ^ 2)
      Matrix.of fun (i j : Fin 2) ↦
        if i = 0 then
          if j = 0 then α * φ ^ n / d + ψ / d ^ 2 * g
          else -(α * φ * ψ / d ^ 2 * g)
        else
          if j = 0 then -(φ ^ (n - 1) / d)
          else α * φ ^ n / d := by rfl

@[simp, grind =]
theorem tcMred_zero_zero (n : ℕ) (α φ ψ : ℝ) :
    tcMred n α φ ψ 0 0 =
      α * φ ^ n / (1 - α * φ ^ n) +
        ψ / (1 - α * φ ^ n) ^ 2 * ((1 - φ ^ (2 * n)) / (1 - φ ^ 2)) := by rfl

@[simp, grind =]
theorem tcMred_zero_one (n : ℕ) (α φ ψ : ℝ) :
    tcMred n α φ ψ 0 1 =
      -(α * φ * ψ / (1 - α * φ ^ n) ^ 2 * ((1 - φ ^ (2 * n)) / (1 - φ ^ 2))) := by rfl

@[simp, grind =]
theorem tcMred_one_zero (n : ℕ) (α φ ψ : ℝ) :
    tcMred n α φ ψ 1 0 = -(φ ^ (n - 1) / (1 - α * φ ^ n)) := by rfl

@[simp, grind =]
theorem tcMred_one_one (n : ℕ) (α φ ψ : ℝ) :
    tcMred n α φ ψ 1 1 = α * φ ^ n / (1 - α * φ ^ n) := by rfl

/-! ### 2. Direct algebraic inversion of `tcC` and singularity counterexample -/

/-- Explicit closed-form inverse of `tcC n α φ` whenever `1 - α * φ ^ n ≠ 0`. -/
noncomputable def tcCInv (n : ℕ) (α φ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ (1 - α * φ ^ n)⁻¹ *
    if (j : ℕ) ≤ (i : ℕ) then φ ^ ((i : ℕ) - (j : ℕ))
    else α * φ ^ (n + (i : ℕ) - (j : ℕ))

/-- Definitional equation for `tcCInv`. -/
theorem tcCInv_def (n : ℕ) (α φ : ℝ) :
    tcCInv n α φ = Matrix.of fun (i j : Fin n) ↦ (1 - α * φ ^ n)⁻¹ *
      if (j : ℕ) ≤ (i : ℕ) then φ ^ ((i : ℕ) - (j : ℕ))
      else α * φ ^ (n + (i : ℕ) - (j : ℕ)) := by rfl

@[simp, grind =]
theorem tcCInv_apply (n : ℕ) (α φ : ℝ) (i j : Fin n) :
    tcCInv n α φ i j = (1 - α * φ ^ n)⁻¹ *
      if (j : ℕ) ≤ (i : ℕ) then φ ^ ((i : ℕ) - (j : ℕ))
      else α * φ ^ (n + (i : ℕ) - (j : ℕ)) := by rfl

private lemma one_sub_mul_geom_sum {R : Type*} [Ring R] (x : R) (m : ℕ) :
    (1 - x) * (∑ k ∈ Finset.range m, x ^ k) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private lemma tcCInv_eq_inv_smul_sum (n : ℕ) (α φ : ℝ) :
    tcCInv n α φ =
      (1 - α * φ ^ n)⁻¹ • ∑ k ∈ Finset.range n, (φ • Matrix.twistedShift n α) ^ k := by
  ext i j
  rw [tcCInv_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      ((φ • Matrix.twistedShift n α) ^ k) i j =
        if (i : ℕ) = j + k then φ ^ k
        else if (i : ℕ) + n = j + k then α * φ ^ k else 0 := by
    rw [Finset.mem_range] at hk
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul, Matrix.twistedShift_pow_apply_of_lt hk]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with hij
  · rw [Finset.sum_eq_single ((i : ℕ) - (j : ℕ))]
    · split_ifs <;> first | omega | rfl
    · intro k hk hne
      rw [Finset.mem_range] at hk
      split_ifs <;> first | omega | rfl
    · exact fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm
  · rw [Finset.sum_eq_single (n + (i : ℕ) - (j : ℕ))]
    · split_ifs <;> first | omega | rfl
    · intro k hk hne
      rw [Finset.mem_range] at hk
      split_ifs <;> first | omega | rfl
    · exact fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm

/-- Right-inverse identity `tcC n α φ * tcCInv n α φ = 1` whenever `1 - α * φ ^ n ≠ 0`. -/
theorem tcC_mul_tcCInv {n : ℕ} {α φ : ℝ} (hdet : 1 - α * φ ^ n ≠ 0) :
    tcC n α φ * tcCInv n α φ = 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · ext i
    exact i.elim0
  · have : NeZero n := ⟨hn0⟩
    rw [tcC_def, tcCInv_eq_inv_smul_sum, Matrix.mul_smul, one_sub_mul_geom_sum, smul_pow,
      Matrix.twistedShift_pow_self, smul_smul, mul_comm (φ ^ n) α,
      show (1 : Matrix (Fin n) (Fin n) ℝ) - (α * φ ^ n) • 1 = (1 - α * φ ^ n) • 1 by
        rw [sub_smul, one_smul],
      smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Left-inverse identity `tcCInv n α φ * tcC n α φ = 1` whenever `1 - α * φ ^ n ≠ 0`. -/
theorem tcCInv_mul_tcC {n : ℕ} {α φ : ℝ} (hdet : 1 - α * φ ^ n ≠ 0) :
    tcCInv n α φ * tcC n α φ = 1 :=
  mul_eq_one_comm.mp (tcC_mul_tcCInv hdet)

/-- Whenever `1 - α * φ ^ n ≠ 0`, `tcC n α φ` is an invertible matrix. -/
theorem isUnit_tcC {n : ℕ} {α φ : ℝ} (hdet : 1 - α * φ ^ n ≠ 0) :
    IsUnit (tcC n α φ) :=
  IsUnit.of_mul_eq_one (tcCInv n α φ) (tcC_mul_tcCInv hdet)

/-- Explicit matrix inverse formula `(tcC n α φ)⁻¹ = tcCInv n α φ` whenever `1 - α * φ ^ n ≠ 0`. -/
theorem inv_tcC {n : ℕ} {α φ : ℝ} (hdet : 1 - α * φ ^ n ≠ 0) :
    (tcC n α φ)⁻¹ = tcCInv n α φ :=
  Matrix.inv_eq_right_inv (tcC_mul_tcCInv hdet)

/-- Exact determinant formula `(tcC n α φ).det = 1 - α * φ ^ n` for all `1 ≤ n`. -/
theorem det_tcC {n : ℕ} (hn : 1 ≤ n) (α φ : ℝ) :
    (tcC n α φ).det = 1 - α * φ ^ n := by
  have : NeZero n := ⟨by omega⟩
  have hL_tri : (tcC n 0 φ).IsLowerTriangular := by
    intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    rw [tcC_zero, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.subdiagShift_apply,
      smul_eq_mul]
    split_ifs <;> first | omega | ring
  have hL_det : (tcC n 0 φ).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hL_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp
  have hH0_mul : tcCInv n 0 φ * tcC n 0 φ = 1 := tcCInv_mul_tcC (by norm_num)
  have hH0_det : (tcCInv n 0 φ).det = 1 := by
    have h := congrArg Matrix.det hH0_mul
    rw [Matrix.det_mul, hL_det, mul_one, Matrix.det_one] at h
    exact h
  let u : Fin n → ℝ := fun i ↦ if (i : ℕ) = 0 then -(φ * α) else 0
  let v : Fin n → ℝ := fun j ↦ if (j : ℕ) + 1 = n then 1 else 0
  have hdecomp : tcC n α φ =
      tcC n 0 φ + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, tcC_apply, tcC_apply]
    dsimp [u, v]
    split_ifs <;> first | omega | ring
  have hprod : tcCInv n 0 φ * tcC n α φ =
      1 + Matrix.replicateCol Unit (tcCInv n 0 φ *ᵥ u) * Matrix.replicateRow Unit v := by
    rw [hdecomp, Matrix.mul_add, hH0_mul, ← Matrix.mul_assoc]
    rfl
  have hdet_prod : (tcCInv n 0 φ * tcC n α φ).det = 1 - α * φ ^ n := by
    rw [hprod, Matrix.det_one_add_replicateCol_mul_replicateRow]
    have hdot : v ⬝ᵥ (tcCInv n 0 φ *ᵥ u) =
        tcCInv n 0 φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ * (-(φ * α)) := by
      simp only [dotProduct, Matrix.mulVec, v, u]
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · simp only [show (n - 1 : ℕ) + 1 = n by omega, ↓reduceIte, one_mul]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro k _ hk
          have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
          simp [hk0]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · intro i _ hi
        have hin : (i : ℕ) + 1 ≠ n := fun h ↦ hi (Fin.ext (by dsimp; omega))
        simp [hin]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [hdot, tcCInv_apply]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have hpow : φ ^ (n - 1) * φ = φ ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    linear_combination -α * hpow
  rw [Matrix.det_mul, hH0_det, one_mul] at hdet_prod
  exact hdet_prod

/-- Sharp invertibility characterization for `tcC n α φ` when `1 ≤ n`. -/
theorem isUnit_tcC_iff {n : ℕ} (hn : 1 ≤ n) {α φ : ℝ} :
    IsUnit (tcC n α φ) ↔ 1 - α * φ ^ n ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_tcC hn, isUnit_iff_ne_zero]

/-- Exact determinant formula `(tcScalarP n α φ ψ).det = (1 - α * φ ^ n) ^ 2` for all `1 ≤ n`. -/
theorem det_tcScalarP {n : ℕ} (hn : 1 ≤ n) (α φ ψ : ℝ) :
    (tcScalarP n α φ ψ).det = (1 - α * φ ^ n) ^ 2 := by
  rw [tcScalarP_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, det_tcC hn, sq]

private lemma tcScalarP_mul_blockInv {n : ℕ} {α φ ψ : ℝ} (hdet : 1 - α * φ ^ n ≠ 0) :
    tcScalarP n α φ ψ *
      Matrix.fromBlocks (tcCInv n α φ) (-(ψ • (tcCInv n α φ * (tcCInv n α φ)ᵀ)))
        0 (tcCInv n α φ)ᵀ = 1 := by
  have h1 : tcC n α φ * tcCInv n α φ = 1 := tcC_mul_tcCInv hdet
  have h2 : (tcC n α φ)ᵀ * (tcCInv n α φ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, tcCInv_mul_tcC hdet, Matrix.transpose_one]
  rw [tcScalarP_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.mul_zero, add_zero, h1]
  · rw [Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.smul_mul,
      Matrix.one_mul, neg_add_cancel]
  · rw [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  · rw [Matrix.zero_mul, zero_add, h2]

/-- Whenever `1 - α * φ ^ n ≠ 0`, the `2n × 2n` scalar preconditioner `tcScalarP n α φ ψ` is
invertible. -/
theorem isUnit_tcScalarP {n : ℕ} {α φ ψ : ℝ} (hdet : 1 - α * φ ^ n ≠ 0) :
    IsUnit (tcScalarP n α φ ψ) :=
  IsUnit.of_mul_eq_one _ (tcScalarP_mul_blockInv hdet)

/-- Sharp invertibility characterization for `tcScalarP n α φ ψ` when `1 ≤ n`. -/
theorem isUnit_tcScalarP_iff {n : ℕ} (hn : 1 ≤ n) {α φ ψ : ℝ} :
    IsUnit (tcScalarP n α φ ψ) ↔ 1 - α * φ ^ n ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_tcScalarP hn, isUnit_iff_ne_zero,
    pow_ne_zero_iff two_ne_zero]

/-- Explicit block-upper-triangular inverse formula for `tcScalarP n α φ ψ` whenever
`1 - α * φ ^ n ≠ 0`. -/
theorem inv_tcScalarP {n : ℕ} {α φ ψ : ℝ} (hdet : 1 - α * φ ^ n ≠ 0) :
    (tcScalarP n α φ ψ)⁻¹ =
      Matrix.fromBlocks (tcCInv n α φ) (-(ψ • (tcCInv n α φ * (tcCInv n α φ)ᵀ)))
        0 (tcCInv n α φ)ᵀ :=
  Matrix.inv_eq_right_inv (tcScalarP_mul_blockInv hdet)

/-- Concrete singularity counterexample (`n = 4`, `α = 16`, `φ = 1 / 2`, `ψ = 1`): all stated
assumptions `3 < n`, `α ≠ 0`, `φ ≠ 1`, `φ ≠ -1` hold, yet `1 - α * φ ^ n = 0`, so
`(tcC n α φ).det = 0`, `(tcScalarP n α φ ψ).det = 0`, and `tcScalarP n α φ ψ` is not invertible. -/
theorem tcScalarP_singular_counterexample :
    let n : ℕ := 4
    let α : ℝ := 16
    let φ : ℝ := 1 / 2
    let ψ : ℝ := 1
    3 < n ∧ α ≠ 0 ∧ φ ≠ 1 ∧ φ ≠ -1 ∧
      (tcC n α φ).det = 0 ∧ (tcScalarP n α φ ψ).det = 0 ∧ ¬ IsUnit (tcScalarP n α φ ψ) := by
  dsimp only
  have hc : (tcC 4 16 (1 / 2)).det = 0 := by
    rw [det_tcC (by omega)]
    norm_num
  have hp : (tcScalarP 4 16 (1 / 2) 1).det = 0 := by
    rw [det_tcScalarP (by omega)]
    norm_num
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, hc, hp, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hp]
  exact not_isUnit_zero

/-! ### 3. Perturbation structure, exact eigenvalues, and the `α → 0` limit -/

/-- Embedding of the two active middle indices `(inl (n - 1), inr 0)` into `Fin n ⊕ Fin n` for
`1 ≤ n`. -/
def tcMiddleEmb {n : ℕ} (hn : 1 ≤ n) : Fin 2 ↪ Fin n ⊕ Fin n where
  toFun i := if i = 0 then Sum.inl ⟨n - 1, by omega⟩ else Sum.inr ⟨0, by omega⟩
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Definitional equation for `tcMiddleEmb`. -/
theorem tcMiddleEmb_def {n : ℕ} (hn : 1 ≤ n) (i : Fin 2) :
    tcMiddleEmb hn i =
      if i = 0 then Sum.inl ⟨n - 1, by omega⟩ else Sum.inr ⟨0, by omega⟩ := by rfl

@[simp, grind =]
theorem tcMiddleEmb_zero {n : ℕ} (hn : 1 ≤ n) :
    tcMiddleEmb hn 0 = Sum.inl ⟨n - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem tcMiddleEmb_one {n : ℕ} (hn : 1 ≤ n) :
    tcMiddleEmb hn 1 = Sum.inr ⟨0, by omega⟩ := by rfl

/-- Every column of `tcScalarR n α φ` other than `Sum.inl ⟨n - 1, _⟩` and `Sum.inr ⟨0, _⟩` is
identically zero. -/
theorem tcScalarR_apply_eq_zero_of_ne {n : ℕ} (hn : 1 ≤ n) (α φ : ℝ) (i j : Fin n ⊕ Fin n)
    (hj₀ : j ≠ Sum.inl ⟨n - 1, by omega⟩) (hj₁ : j ≠ Sum.inr ⟨0, by omega⟩) :
    tcScalarR n α φ i j = 0 := by
  rcases i with i | i <;> rcases j with j | j
  · rw [tcScalarR_inl_inl]
    have hjn : (j : ℕ) + 1 ≠ n := fun h ↦ hj₀ (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
    simp [hjn]
  · rfl
  · rw [tcScalarR_inr_inl, tcBottomRightE_apply]
    have hjn : (j : ℕ) + 1 ≠ n := fun h ↦ hj₀ (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
    simp [hjn]
  · rw [tcScalarR_inr_inr]
    have hjz : (j : ℕ) ≠ 0 := fun h ↦ hj₁ (congrArg Sum.inr (Fin.ext h))
    simp [hjz]

/-- Every column of `M = (tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ` other than
`Sum.inl ⟨n - 1, _⟩` and `Sum.inr ⟨0, _⟩` is identically zero. -/
theorem tcScalar_perturbation_apply_eq_zero_of_ne {n : ℕ} (hn : 1 ≤ n) (α φ ψ : ℝ)
    (i j : Fin n ⊕ Fin n) (hj₀ : j ≠ Sum.inl ⟨n - 1, by omega⟩)
    (hj₁ : j ≠ Sum.inr ⟨0, by omega⟩) :
    ((tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ) i j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [tcScalarR_apply_eq_zero_of_ne hn α φ k j hj₀ hj₁, mul_zero]

private lemma sum_tcCInv_last_row_sq {n : ℕ} (hn : 1 ≤ n) {α φ : ℝ} (hφ : φ ≠ 1 ∧ φ ≠ -1) :
    (∑ k : Fin n, (tcCInv n α φ ⟨n - 1, by omega⟩ k) ^ 2) =
      1 / (1 - α * φ ^ n) ^ 2 * ((1 - φ ^ (2 * n)) / (1 - φ ^ 2)) := by
  have hφ2 : 1 - φ ^ 2 ≠ 0 := by
    intro h
    have hsq : φ ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact hφ.1 rfl
    · exact hφ.2 rfl
  have hrow (k : Fin n) :
      (tcCInv n α φ ⟨n - 1, by omega⟩ k) ^ 2 =
        (1 - α * φ ^ n)⁻¹ ^ 2 * (φ ^ 2) ^ (n - 1 - (k : ℕ)) := by
    rw [tcCInv_apply]
    have hk : (k : ℕ) ≤ n - 1 := by have := k.isLt; omega
    simp only [hk, ↓reduceIte, mul_pow, ← pow_mul, mul_comm 2 (n - 1 - (k : ℕ))]
  simp_rw [hrow, ← Finset.mul_sum]
  have hrev : (∑ k : Fin n, (φ ^ 2) ^ (n - 1 - (k : ℕ))) = ∑ k ∈ Finset.range n, (φ ^ 2) ^ k := by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.val_rev,
      show ∀ k : Fin n, n - 1 - (n - ((k : ℕ) + 1)) = (k : ℕ) from
        fun k ↦ by have := k.isLt; omega]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ (φ ^ 2) ^ k) n
  have hgeom : ∑ k ∈ Finset.range n, (φ ^ 2) ^ k = (1 - φ ^ (2 * n)) / (1 - φ ^ 2) := by
    rw [eq_div_iff hφ2, mul_comm, one_sub_mul_geom_sum, ← pow_mul]
  rw [hrev, hgeom, inv_pow, one_div]

/-- The `2 × 2` principal submatrix of `M = (tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ` on the middle
indices `(inl (n - 1), inr 0)` equals `tcMred n α φ ψ`. -/
theorem submatrix_tcScalar_perturbation_tcMiddleEmb {n : ℕ} (hn : 1 ≤ n) {α φ ψ : ℝ}
    (hφ : φ ≠ 1 ∧ φ ≠ -1) (hdet : 1 - α * φ ^ n ≠ 0) :
    (((tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ).submatrix (tcMiddleEmb hn) (tcMiddleEmb hn)) =
      tcMred n α φ ψ := by
  let H := tcCInv n α φ
  let G := H * Hᵀ
  let Δ : Matrix (Fin n) (Fin n) ℝ := φ • (Matrix.twistedShift n α - Matrix.subdiagShift n)
  let E := tcBottomRightE n
  have hM : (tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ =
      Matrix.fromBlocks (H * Δ + ψ • (G * E)) (-(ψ • (G * Δᵀ))) (-Hᵀ * E) (Hᵀ * Δᵀ) := by
    rw [inv_tcScalarP hdet, tcScalarR_def, Matrix.fromBlocks_multiply]
    simp only [H, G, Δ, E, Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, Matrix.smul_mul]
  have hH0 : H ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = φ ^ (n - 1) / (1 - α * φ ^ n) := by
    simp [H, tcCInv_apply, div_eq_inv_mul]
  have hGlast : G ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
      1 / (1 - α * φ ^ n) ^ 2 * ((1 - φ ^ (2 * n)) / (1 - φ ^ 2)) := by
    rw [show G ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = ∑ k : Fin n, (H ⟨n - 1, by omega⟩ k) ^ 2 by
      simp [G, Matrix.mul_apply, sq]]
    exact sum_tcCInv_last_row_sq hn hφ
  have hΔ (k j : Fin n) : Δ k j = if (k : ℕ) = 0 ∧ (j : ℕ) + 1 = n then φ * α else 0 := by
    change (φ • (Matrix.twistedShift n α - (Matrix.subdiagShift n : Matrix (Fin n) (Fin n) ℝ)))
      k j = _
    rw [Matrix.smul_apply, smul_eq_mul, twistedShift_sub_subdiagShift_apply]
    split_ifs <;> ring
  have hHΔ : (H * Δ) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = α * φ ^ n / (1 - α * φ ^ n) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [hΔ, hH0, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, by dsimp; omega⟩ h]
      have hpow : φ ^ (n - 1) * φ = φ ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
      calc φ ^ (n - 1) / (1 - α * φ ^ n) * (φ * α)
          = α * (φ ^ (n - 1) * φ) / (1 - α * φ ^ n) := by ring
        _ = α * φ ^ n / (1 - α * φ ^ n) := by rw [hpow]
    · intro k _ hk
      have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hΔ, hk0]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have hmulE (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
      (A * E) i ⟨n - 1, by omega⟩ = A i ⟨n - 1, by omega⟩ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · simp [E, show (n - 1 : ℕ) + 1 = n by omega]
    · intro k _ hk
      have hkn : (k : ℕ) + 1 ≠ n := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [E, hkn]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have hmulΔT (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
      (A * Δᵀ) i ⟨0, by omega⟩ = A i ⟨n - 1, by omega⟩ * (φ * α) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · simp [Matrix.transpose_apply, hΔ, show (n - 1 : ℕ) + 1 = n by omega]
    · intro k _ hk
      have hkn : (k : ℕ) + 1 ≠ n := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [Matrix.transpose_apply, hΔ, hkn]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.submatrix_apply, tcMiddleEmb_zero, hM,
      Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hHΔ, hmulE,
      hGlast, tcMred_zero_zero]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.submatrix_apply, tcMiddleEmb_zero,
      tcMiddleEmb_one, hM, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, hmulΔT, hGlast, tcMred_zero_one]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.submatrix_apply, tcMiddleEmb_one,
      tcMiddleEmb_zero, hM, Matrix.fromBlocks_apply₂₁, Matrix.neg_mul, Matrix.neg_apply, hmulE,
      Matrix.transpose_apply, hH0, tcMred_one_zero]
  · simp only [Fin.mk_one, Matrix.submatrix_apply, tcMiddleEmb_one, hM,
      Matrix.fromBlocks_apply₂₂, hmulΔT, Matrix.transpose_apply, hH0, tcMred_one_one]
    have hpow : φ ^ (n - 1) * φ = φ ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    calc φ ^ (n - 1) / (1 - α * φ ^ n) * (φ * α)
        = α * (φ ^ (n - 1) * φ) / (1 - α * φ ^ n) := by ring
      _ = α * φ ^ n / (1 - α * φ ^ n) := by rw [hpow]

/-- Real characteristic polynomial factorization for `M = (tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ`
via its `2 × 2` active block `tcMred n α φ ψ`. -/
theorem charpoly_tcScalar_perturbation_real {n : ℕ} (hn : 3 < n) {α φ : ℝ} (ψ : ℝ)
    (hφ : φ ≠ 1 ∧ φ ≠ -1) (hdet : 1 - α * φ ^ n ≠ 0) :
    ((tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ).charpoly =
      Polynomial.X ^ (2 * n - 2) * (tcMred n α φ ψ).charpoly := by
  have hn1 : 1 ≤ n := by omega
  let U : Matrix (Fin n ⊕ Fin n) (Fin 2) ℝ :=
    Matrix.of fun i k ↦ ((tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ) i (tcMiddleEmb hn1 k)
  let V : Matrix (Fin 2) (Fin n ⊕ Fin n) ℝ :=
    Matrix.of fun k j ↦ if j = tcMiddleEmb hn1 k then 1 else 0
  have hUV : (tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ = U * V := by
    ext i j
    symm
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [U, V, Matrix.of_apply, tcMiddleEmb_zero, tcMiddleEmb_one]
    by_cases hj0 : j = Sum.inl ⟨n - 1, by omega⟩
    · subst hj0
      simp
    · by_cases hj1 : j = Sum.inr ⟨0, by omega⟩
      · subst hj1
        simp [hj0]
      · simp only [hj0, hj1, ↓reduceIte, mul_zero, add_zero]
        exact (tcScalar_perturbation_apply_eq_zero_of_ne hn1 α φ ψ i j hj0 hj1).symm
  have hVU : V * U = tcMred n α φ ψ := by
    rw [← submatrix_tcScalar_perturbation_tcMiddleEmb hn1 hφ hdet]
    ext k l
    rw [Matrix.mul_apply, Finset.sum_eq_single (tcMiddleEmb hn1 k)]
    · simp [U, V]
    · intro j _ hj
      simp [V, hj]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    simp [two_mul]
  have hle : Fintype.card (Fin 2) ≤ Fintype.card (Fin n ⊕ Fin n) := by
    rw [Fintype.card_fin, hcard]
    omega
  rw [hUV, Matrix.charpoly_mul_comm_of_le U V hle, Fintype.card_fin, hcard, hVU]

/-- Complexified characteristic polynomial factorization `χ_M(X) = X ^ (2n - 2) * χ_{M_red}(X)` for
the terminal-cost ParaDiag perturbation matrix. -/
theorem charpoly_tcScalar_perturbation {n : ℕ} (hn : 3 < n) {α φ : ℝ} (ψ : ℝ)
    (hφ : φ ≠ 1 ∧ φ ≠ -1) (hdet : 1 - α * φ ^ n ≠ 0) :
    (((tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ).map Complex.ofReal).charpoly =
      Polynomial.X ^ (2 * n - 2) * ((tcMred n α φ ψ).map Complex.ofReal).charpoly := by
  change (((tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ).map Complex.ofRealHom).charpoly =
    Polynomial.X ^ (2 * n - 2) * ((tcMred n α φ ψ).map Complex.ofRealHom).charpoly
  rw [Matrix.charpoly_map, charpoly_tcScalar_perturbation_real hn ψ hφ hdet, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, ← Matrix.charpoly_map]

/-- Exact complex spectrum of the perturbation matrix `M = (tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ`:
it consists of `0` together with the eigenvalues of the `2 × 2` matrix `tcMred n α φ ψ`. -/
theorem spectrum_tcScalar_perturbation {n : ℕ} (hn : 3 < n) {α φ : ℝ} (ψ : ℝ)
    (hφ : φ ≠ 1 ∧ φ ≠ -1) (hdet : 1 - α * φ ^ n ≠ 0) :
    spectrum ℂ (((tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ).map Complex.ofReal) =
      {0} ∪ spectrum ℂ ((tcMred n α φ ψ).map Complex.ofReal) := by
  have hexp : 2 * n - 2 ≠ 0 := by omega
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_tcScalar_perturbation hn ψ hφ hdet,
    Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    mul_eq_zero, pow_eq_zero_iff hexp, Set.mem_union, Set.mem_singleton_iff]

/-- Preconditioned matrix identity `P_σ(α)⁻¹ * A_σ = 1 + P_σ(α)⁻¹ * R_σ(α)` whenever
`1 - α * φ ^ n ≠ 0`. -/
theorem tcScalarP_inv_mul_tcScalarAAO {n : ℕ} {α φ : ℝ} (ψ : ℝ) (hdet : 1 - α * φ ^ n ≠ 0) :
    (tcScalarP n α φ ψ)⁻¹ * tcScalarAAO n φ ψ =
      1 + (tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ := by
  rw [← tcScalarP_add_tcScalarR n α φ ψ, Matrix.mul_add,
    Matrix.nonsing_inv_mul _ ((tcScalarP n α φ ψ).isUnit_iff_isUnit_det.mp
      (isUnit_tcScalarP hdet))]

/-- Exact complex spectrum of the preconditioned scalar terminal-cost matrix
`P_σ(α)⁻¹ * A_σ = I + M`: every eigenvalue is either `1` or `1 + ω` for an eigenvalue `ω` of
`tcMred n α φ ψ`. -/
theorem spectrum_tcScalar_preconditioned {n : ℕ} (hn : 3 < n) {α φ : ℝ} (ψ : ℝ)
    (hφ : φ ≠ 1 ∧ φ ≠ -1) (hdet : 1 - α * φ ^ n ≠ 0) :
    spectrum ℂ (((tcScalarP n α φ ψ)⁻¹ * tcScalarAAO n φ ψ).map Complex.ofReal) =
      {1} ∪ ((1 + ·) '' spectrum ℂ ((tcMred n α φ ψ).map Complex.ofReal)) := by
  let Mℂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    (((tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ).map Complex.ofReal)
  have hmap : (((tcScalarP n α φ ψ)⁻¹ * tcScalarAAO n φ ψ).map Complex.ofReal) = 1 + Mℂ := by
    rw [tcScalarP_inv_mul_tcScalarAAO ψ hdet]
    ext i j
    by_cases hij : i = j <;> simp [Mℂ, hij]
  rw [hmap]
  ext θ
  have hshift : θ ∈ spectrum ℂ (1 + Mℂ) ↔ θ - 1 ∈ spectrum ℂ Mℂ := by
    simp only [spectrum.mem_iff, map_sub, map_one]
    exact not_congr <| Iff.of_eq <| congrArg IsUnit (by abel)
  rw [hshift, show Mℂ = (((tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ).map Complex.ofReal) from rfl,
    spectrum_tcScalar_perturbation hn ψ hφ hdet]
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, sub_eq_zero]
  refine ⟨?_, ?_⟩
  · rintro (h1 | hmem)
    · exact Or.inl h1
    · exact Or.inr ⟨θ - 1, hmem, by ring⟩
  · rintro (rfl | ⟨ω, hω, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (by simpa using hω)

/-- Entrywise limit `tcMred n α φ ψ → tcMred n 0 φ ψ` as `α → 0`. -/
theorem tendsto_tcMred_zero (n : ℕ) (φ ψ : ℝ) :
    Filter.Tendsto (fun α ↦ tcMred n α φ ψ) (𝓝 0) (𝓝 (tcMred n 0 φ ψ)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hd : ContinuousAt (fun α : ℝ ↦ 1 - α * φ ^ n) 0 := by fun_prop
  have hd0 : (1 - (0 : ℝ) * φ ^ n) ≠ 0 := by norm_num
  have hd20 : (1 - (0 : ℝ) * φ ^ n) ^ 2 ≠ 0 := by norm_num
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, tcMred_zero_zero]
    exact (((continuousAt_id.mul continuousAt_const).div hd hd0).add
      ((continuousAt_const.div (hd.pow 2) hd20).mul continuousAt_const)).tendsto
  · simp only [Fin.zero_eta, Fin.mk_one, tcMred_zero_one]
    exact ((((continuousAt_id.mul continuousAt_const).mul continuousAt_const).div (hd.pow 2)
      hd20).mul continuousAt_const).neg.tendsto
  · simp only [Fin.mk_one, Fin.zero_eta, tcMred_one_zero]
    exact (continuousAt_const.div hd hd0).neg.tendsto
  · simp only [Fin.mk_one, tcMred_one_one]
    exact ((continuousAt_id.mul continuousAt_const).div hd hd0).tendsto

private noncomputable def csqrtReal (x : ℝ) : ℂ :=
  (Real.sqrt x : ℂ) + Complex.I * (Real.sqrt (-x) : ℂ)

private lemma csqrtReal_sq (x : ℝ) : (csqrtReal x) ^ 2 = (x : ℂ) := by
  rcases le_or_gt 0 x with hx | hx
  · have hneg : Real.sqrt (-x) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [csqrtReal, hneg, Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_pow,
      Real.sq_sqrt hx]
  · have hpos : Real.sqrt x = 0 := Real.sqrt_eq_zero_of_nonpos hx.le
    rw [csqrtReal, hpos, Complex.ofReal_zero, zero_add, mul_pow, Complex.I_sq,
      ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring

private lemma continuous_csqrtReal : Continuous csqrtReal :=
  (Complex.continuous_ofReal.comp Real.continuous_sqrt).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      continuous_neg)))

private lemma csqrtReal_sq_self (y : ℝ) : csqrtReal (y ^ 2) = Complex.ofReal |y| := by
  have hneg : Real.sqrt (-(y ^ 2)) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg y))
  rw [csqrtReal, hneg, Complex.ofReal_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs]

/-- First closed-form eigenvalue branch `ω₁(α)` of `tcMred n α φ ψ`, ordered so that
`ω₁(α) → ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2)` as `α → 0`. -/
noncomputable def tcEig₁ (n : ℕ) (α φ ψ : ℝ) : ℂ :=
  let t := (tcMred n α φ ψ).trace
  let δ := (tcMred n α φ ψ).det
  let Δ := t ^ 2 - 4 * δ
  let s : ℝ := if 0 ≤ ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2) then 1 else -1
  ((t : ℂ) + (s : ℂ) * ((Real.sqrt Δ : ℂ) + Complex.I * (Real.sqrt (-Δ) : ℂ))) / 2

/-- Definitional equation for `tcEig₁`. -/
theorem tcEig₁_def (n : ℕ) (α φ ψ : ℝ) :
    tcEig₁ n α φ ψ =
      let t := (tcMred n α φ ψ).trace
      let δ := (tcMred n α φ ψ).det
      let Δ := t ^ 2 - 4 * δ
      let s : ℝ := if 0 ≤ ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2) then 1 else -1
      ((t : ℂ) + (s : ℂ) * ((Real.sqrt Δ : ℂ) + Complex.I * (Real.sqrt (-Δ) : ℂ))) / 2 := by rfl

/-- Second closed-form eigenvalue branch `ω₂(α)` of `tcMred n α φ ψ`, ordered so that
`ω₂(α) → 0` as `α → 0`. -/
noncomputable def tcEig₂ (n : ℕ) (α φ ψ : ℝ) : ℂ :=
  let t := (tcMred n α φ ψ).trace
  let δ := (tcMred n α φ ψ).det
  let Δ := t ^ 2 - 4 * δ
  let s : ℝ := if 0 ≤ ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2) then 1 else -1
  ((t : ℂ) - (s : ℂ) * ((Real.sqrt Δ : ℂ) + Complex.I * (Real.sqrt (-Δ) : ℂ))) / 2

/-- Definitional equation for `tcEig₂`. -/
theorem tcEig₂_def (n : ℕ) (α φ ψ : ℝ) :
    tcEig₂ n α φ ψ =
      let t := (tcMred n α φ ψ).trace
      let δ := (tcMred n α φ ψ).det
      let Δ := t ^ 2 - 4 * δ
      let s : ℝ := if 0 ≤ ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2) then 1 else -1
      ((t : ℂ) - (s : ℂ) * ((Real.sqrt Δ : ℂ) + Complex.I * (Real.sqrt (-Δ) : ℂ))) / 2 := by rfl

private lemma tcEig₁_eq_csqrtReal (n : ℕ) (α φ ψ : ℝ) :
    tcEig₁ n α φ ψ =
      let t := (tcMred n α φ ψ).trace
      let δ := (tcMred n α φ ψ).det
      let s : ℝ := if 0 ≤ ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2) then 1 else -1
      ((t : ℂ) + (s : ℂ) * csqrtReal (t ^ 2 - 4 * δ)) / 2 := by rfl

private lemma tcEig₂_eq_csqrtReal (n : ℕ) (α φ ψ : ℝ) :
    tcEig₂ n α φ ψ =
      let t := (tcMred n α φ ψ).trace
      let δ := (tcMred n α φ ψ).det
      let s : ℝ := if 0 ≤ ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2) then 1 else -1
      ((t : ℂ) - (s : ℂ) * csqrtReal (t ^ 2 - 4 * δ)) / 2 := by rfl

/-- Quadratic factorization of the characteristic polynomial of
`(tcMred n α φ ψ).map Complex.ofReal` into `(X - C (tcEig₁ n α φ ψ)) * (X - C (tcEig₂ n α φ ψ))`. -/
theorem charpoly_tcMred_map_ofReal (n : ℕ) (α φ ψ : ℝ) :
    ((tcMred n α φ ψ).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (tcEig₁ n α φ ψ)) *
        (Polynomial.X - Polynomial.C (tcEig₂ n α φ ψ)) := by
  let t := (tcMred n α φ ψ).trace
  let δ := (tcMred n α φ ψ).det
  let s : ℝ := if 0 ≤ ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2) then 1 else -1
  have hs2 : (s : ℂ) ^ 2 = 1 := by
    dsimp only [s]
    split_ifs <;> norm_num
  have hsum : tcEig₁ n α φ ψ + tcEig₂ n α φ ψ = (t : ℂ) := by
    rw [tcEig₁_eq_csqrtReal, tcEig₂_eq_csqrtReal]
    dsimp only [t, δ, s]
    ring
  have hprod : tcEig₁ n α φ ψ * tcEig₂ n α φ ψ = (δ : ℂ) := by
    rw [tcEig₁_eq_csqrtReal, tcEig₂_eq_csqrtReal]
    dsimp only [t, δ, s]
    calc (((t : ℂ) + (s : ℂ) * csqrtReal (t ^ 2 - 4 * δ)) / 2) *
          (((t : ℂ) - (s : ℂ) * csqrtReal (t ^ 2 - 4 * δ)) / 2)
        = ((t : ℂ) ^ 2 - (s : ℂ) ^ 2 * (csqrtReal (t ^ 2 - 4 * δ)) ^ 2) / 4 := by ring
      _ = ((t : ℂ) ^ 2 - 1 * ((t ^ 2 - 4 * δ : ℝ) : ℂ)) / 4 := by rw [hs2, csqrtReal_sq]
      _ = (δ : ℂ) := by push_cast; ring
  have htr : ((tcMred n α φ ψ).map Complex.ofReal).trace = (t : ℂ) := by
    simp [t, Matrix.trace_fin_two]
  have hdet : ((tcMred n α φ ψ).map Complex.ofReal).det = (δ : ℂ) := by
    simp [δ, Matrix.det_fin_two]
  rw [Matrix.charpoly_fin_two, htr, hdet, ← hsum, ← hprod, map_add, map_mul]
  ring

/-- Exact complex spectrum `{tcEig₁ n α φ ψ, tcEig₂ n α φ ψ}` of
`(tcMred n α φ ψ).map Complex.ofReal`. -/
theorem spectrum_tcMred_map_ofReal (n : ℕ) (α φ ψ : ℝ) :
    spectrum ℂ ((tcMred n α φ ψ).map Complex.ofReal) =
      {tcEig₁ n α φ ψ, tcEig₂ n α φ ψ} := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_tcMred_map_ofReal,
    Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma tendsto_trace_csqrtReal_tcMred_zero (n : ℕ) (φ ψ : ℝ) :
    let L₀ : ℝ := ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2)
    Filter.Tendsto (fun α ↦ ((tcMred n α φ ψ).trace : ℂ)) (𝓝 0) (𝓝 (L₀ : ℂ)) ∧
      Filter.Tendsto
        (fun α ↦ csqrtReal ((tcMred n α φ ψ).trace ^ 2 - 4 * (tcMred n α φ ψ).det))
        (𝓝 0) (𝓝 (Complex.ofReal |L₀|)) := by
  intro L₀
  have hm := tendsto_tcMred_zero n φ ψ
  have h00 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hm 0) 0
  have h01 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hm 0) 1
  have h10 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hm 1) 0
  have h11 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hm 1) 1
  have hv00 : tcMred n 0 φ ψ 0 0 = L₀ := by
    simp only [tcMred_zero_zero, L₀]
    ring
  have hv01 : tcMred n 0 φ ψ 0 1 = 0 := by simp [tcMred_zero_one]
  have hv11 : tcMred n 0 φ ψ 1 1 = 0 := by simp [tcMred_one_one]
  have htr : Filter.Tendsto (fun α ↦ (tcMred n α φ ψ).trace) (𝓝 0) (𝓝 L₀) := by
    simpa only [Matrix.trace_fin_two, hv00, hv11, add_zero] using h00.add h11
  have hdet : Filter.Tendsto (fun α ↦ (tcMred n α φ ψ).det) (𝓝 0) (𝓝 0) := by
    simpa only [Matrix.det_fin_two, hv00, hv01, hv11, mul_zero, zero_mul, sub_zero] using
      (h00.mul h11).sub (h01.mul h10)
  have hdiscr : Filter.Tendsto
      (fun α ↦ (tcMred n α φ ψ).trace ^ 2 - 4 * (tcMred n α φ ψ).det) (𝓝 0) (𝓝 (L₀ ^ 2)) := by
    simpa only [mul_zero, sub_zero] using (htr.pow 2).sub (tendsto_const_nhds.mul hdet)
  refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp htr, ?_⟩
  rw [← csqrtReal_sq_self L₀]
  exact continuous_csqrtReal.continuousAt.tendsto.comp hdiscr

private lemma sign_mul_abs_real (y : ℝ) :
    (if 0 ≤ y then (1 : ℝ) else -1) * |y| = y := by
  split_ifs with hy
  · simp [abs_of_nonneg hy]
  · simp [abs_of_neg (not_le.mp hy)]

/-- As `α → 0`, `tcEig₁ n α φ ψ` converges to `ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2)`. -/
theorem tendsto_tcEig₁_zero (n : ℕ) (φ ψ : ℝ) :
    Filter.Tendsto (fun α ↦ tcEig₁ n α φ ψ) (𝓝 0)
      (𝓝 (((ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2) : ℝ) : ℂ))) := by
  let L₀ : ℝ := ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2)
  let s : ℝ := if 0 ≤ L₀ then 1 else -1
  obtain ⟨htr, hcsqrt⟩ := tendsto_trace_csqrtReal_tcMred_zero n φ ψ
  have hlim : (((L₀ : ℂ) + Complex.ofReal s * Complex.ofReal |L₀|) / 2) = (L₀ : ℂ) := by
    rw [← Complex.ofReal_mul, show s * |L₀| = L₀ from sign_mul_abs_real L₀]
    ring
  rw [show (fun α ↦ tcEig₁ n α φ ψ) = fun α ↦
      (((tcMred n α φ ψ).trace : ℂ) + Complex.ofReal s *
        csqrtReal ((tcMred n α φ ψ).trace ^ 2 - 4 * (tcMred n α φ ψ).det)) / 2 from
    funext fun α ↦ tcEig₁_eq_csqrtReal n α φ ψ, ← hlim]
  exact ((htr.add (tendsto_const_nhds.mul hcsqrt)).div_const 2)

/-- As `α → 0`, `tcEig₂ n α φ ψ` converges to `0`. -/
theorem tendsto_tcEig₂_zero (n : ℕ) (φ ψ : ℝ) :
    Filter.Tendsto (fun α ↦ tcEig₂ n α φ ψ) (𝓝 0) (𝓝 0) := by
  let L₀ : ℝ := ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2)
  let s : ℝ := if 0 ≤ L₀ then 1 else -1
  obtain ⟨htr, hcsqrt⟩ := tendsto_trace_csqrtReal_tcMred_zero n φ ψ
  have hlim : (((L₀ : ℂ) - Complex.ofReal s * Complex.ofReal |L₀|) / 2) = 0 := by
    rw [← Complex.ofReal_mul, show s * |L₀| = L₀ from sign_mul_abs_real L₀]
    ring
  rw [show (fun α ↦ tcEig₂ n α φ ψ) = fun α ↦
      (((tcMred n α φ ψ).trace : ℂ) - Complex.ofReal s *
        csqrtReal ((tcMred n α φ ψ).trace ^ 2 - 4 * (tcMred n α φ ψ).det)) / 2 from
    funext fun α ↦ tcEig₂_eq_csqrtReal n α φ ψ, ← hlim]
  exact ((htr.sub (tendsto_const_nhds.mul hcsqrt)).div_const 2)

/-- For `3 < n` and `φ ≠ ±1`, there exist two eigenvalue branches `ω₁, ω₂ : ℝ → ℂ` parameterizing
the spectrum and characteristic polynomial of `tcMred n α φ ψ` (and the full perturbation spectrum
`{0, ω₁ α, ω₂ α}` whenever `1 - α * φ ^ n ≠ 0`) such that
`ω₁(α) → ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2)` and `ω₂(α) → 0` as `α → 0` (`α ≠ 0`). -/
theorem exists_tcEigs_tendsto_zero {n : ℕ} (hn : 3 < n) {φ : ℝ} (hφ₁ : φ ≠ 1) (hφ₂ : φ ≠ -1)
    (ψ : ℝ) :
    ∃ ω₁ ω₂ : ℝ → ℂ,
      (∀ α : ℝ, 1 - α * φ ^ n ≠ 0 →
        spectrum ℂ (((tcScalarP n α φ ψ)⁻¹ * tcScalarR n α φ).map Complex.ofReal) =
          {0, ω₁ α, ω₂ α} ∧
        spectrum ℂ ((tcMred n α φ ψ).map Complex.ofReal) = {ω₁ α, ω₂ α} ∧
        ((tcMred n α φ ψ).map Complex.ofReal).charpoly =
          (Polynomial.X - Polynomial.C (ω₁ α)) * (Polynomial.X - Polynomial.C (ω₂ α))) ∧
      Filter.Tendsto ω₁ (𝓝[≠] 0)
        (𝓝 (((ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2) : ℝ) : ℂ))) ∧
      Filter.Tendsto ω₂ (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨fun α ↦ tcEig₁ n α φ ψ, fun α ↦ tcEig₂ n α φ ψ, ?_,
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_tcEig₁_zero n φ ψ),
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_tcEig₂_zero n φ ψ)⟩
  intro α hdet
  have hspecM := spectrum_tcScalar_perturbation hn ψ ⟨hφ₁, hφ₂⟩ hdet
  rw [spectrum_tcMred_map_ofReal] at hspecM
  refine ⟨?_, spectrum_tcMred_map_ofReal n α φ ψ, charpoly_tcMred_map_ofReal n α φ ψ⟩
  rw [hspecM]
  ext z
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]

/-- Concrete intended-domain non-vacuity witness (`n = 4`, `α = 1 / 2`, `φ = 1 / 2`, `ψ = 1`,
corresponding to implicit-Euler discretization with `τ σ = 1` and `τ / γ = 2`) satisfying all
hypotheses of the terminal-cost spectral theorems with invertible preconditioner and strictly
positive limiting eigenvalue `85 / 64`. -/
theorem tcScalarP_intended_domain_witness :
    let n : ℕ := 4
    let α : ℝ := 1 / 2
    let φ : ℝ := 1 / 2
    let ψ : ℝ := 1
    3 < n ∧ φ ≠ 1 ∧ φ ≠ -1 ∧ 1 - α * φ ^ n ≠ 0 ∧
      IsUnit (tcScalarP n α φ ψ) ∧
      ψ * (1 - φ ^ (2 * n)) / (1 - φ ^ 2) = 85 / 64 := by
  dsimp only
  have hdet : (1 : ℝ) - (1 / 2) * (1 / 2) ^ 4 ≠ 0 := by norm_num
  exact ⟨by omega, by norm_num, by norm_num, hdet, isUnit_tcScalarP hdet, by norm_num⟩

end Papers.arxiv_2302_06406
