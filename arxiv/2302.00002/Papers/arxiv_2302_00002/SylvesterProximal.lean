module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Rayas, Rajasekhar Anguluri, Jiajun
   Cheng, and Gautam Dasarathy, "Differential Analysis for Networks Obeying Conservation Laws",
   arXiv:2302.00002 (v1), https://arxiv.org/abs/2302.00002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2302_00002.Uniqueness

/-!
# D-Trace Consensus Splitting, Soft-Thresholding Proximal Operator, and Spectral Sylvester Solver

This module formalizes the smooth-plus-nonsmooth consensus splitting, entrywise and off-diagonal
soft-thresholding proximal operators (reusing `Real.softThreshold`), and Hadamard-product spectral
matrix linear solver `G(P, Q, R, γ)` (reusing `Matrix.hadamard`) from Section 4 (`\label{sec: opt}`)
of Anirudh Rayas, Rajasekhar Anguluri, Jiajun Cheng, and Gautam Dasarathy, *"Differential Analysis
for Networks Obeying Conservation Laws"* (`arXiv:2302.00002v1`).

## Main declarations

- **Quadratic splitting and 3-block consensus formulation**:
  `Papers.«arxiv-2302.00002».dtraceSplitLoss₁`, `Papers.«arxiv-2302.00002».dtraceSplitLoss₂`,
  `Papers.«arxiv-2302.00002».dtraceLoss_eq_quarter_split`,
  `Papers.«arxiv-2302.00002».consensusDtraceObj`,
  `Papers.«arxiv-2302.00002».isMinOn_regDtraceObj_iff_consensus`.
- **Soft-thresholding proximal operator**:
  `Papers.«arxiv-2302.00002».softThreshold_eq_ite_sign`,
  `Papers.«arxiv-2302.00002».softThreshold_subgrad_iff`,
  `Papers.«arxiv-2302.00002».matrixShrink`, `Papers.«arxiv-2302.00002».proxOffDiagL1`,
  `Papers.«arxiv-2302.00002».proxOffDiagL1_prox_ineq`,
  `Papers.«arxiv-2302.00002».proxOffDiagL1_subgrad_iff`.
- **Hadamard spectral solver for `P * X * Q + γ • X = R`**:
  `Papers.«arxiv-2302.00002».sylvesterMultiplier`, `Papers.«arxiv-2302.00002».sylvesterProdSolve`,
  `Papers.«arxiv-2302.00002».sylvesterProdSolve_spec`,
  `Papers.«arxiv-2302.00002».sylvesterProdSolve_unique`,
  `Papers.«arxiv-2302.00002».sylvesterProdSolve_eq_iff`.

## Source correspondence

- `Template.tex` (`arXiv:2302.00002v1`), Section 4 (`\label{sec:
  opt}`):
  - Lines 372–380 (loss splitting `L₁, L₂` and 3-block consensus objective `\eqref{eq: auxilary}`):
    `dtraceSplitLoss₁`, `dtraceSplitLoss₂`, `dtraceLoss_eq_quarter_split`, `consensusDtraceObj`,
    `isMinOn_regDtraceObj_iff_consensus`.
  - Line 391 (shrinkage operator `S(A, λ)`): `softThreshold_eq_ite_sign`, `matrixShrink`,
    `proxOffDiagL1`, `proxOffDiagL1_prox_ineq`, `proxOffDiagL1_subgrad_iff`.
  - Line 399 (spectral solver `G(P, Q, R, γ) = U_P (O ⊙ (U_Pᵀ R U_Q)) U_Qᵀ`):
    `sylvesterMultiplier`, `sylvesterProdSolve`, `sylvesterProdSolve_spec`,
    `sylvesterProdSolve_unique`, `sylvesterProdSolve_eq_iff`.
-/

public section

namespace Papers.arxiv_2302_00002

open scoped BigOperators Kronecker Matrix MatrixOrder

/-! ### 1. Quadratic Splitting and Three-Block Consensus Formulation -/

section LossSplitting

private lemma isSymm_of_posSemidef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : A.IsSymm :=
  (Matrix.conjTranspose_eq_transpose_of_trivial A).symm.trans hA.isHermitian.eq

private lemma frobInner_mul_mul_comm {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (X E : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.frobInner (P * E * Q) X = Matrix.frobInner (P * X * Q) E := by
  rw [frobInner_mul_right, hQ.eq, frobInner_mul_left, hP.eq, ← Matrix.mul_assoc,
    Matrix.frobInner_comm]

/-- Nonnegativity of the quadratic form `Matrix.frobInner (P * E * Q) E` when `P, Q ≻= 0`. -/
theorem frobInner_mul_mul_self_nonneg {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (E : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ Matrix.frobInner (P * E * Q) E := by
  have hsymQ : Qᵀ = Q := (isSymm_of_posSemidef hQ).eq
  have hvec : (P * E * Q).vec = (Q ⊗ₖ P) *ᵥ E.vec := by
    rw [Matrix.kronecker_mulVec_vec, hsymQ]
  rw [Matrix.frobInner_comm, frobInner_eq_dotProduct_vec, hvec]
  simpa using (hQ.kronecker hP).dotProduct_mulVec_nonneg E.vec

/-- First split quadratic D-trace component
`L₁(Δ, Ψ₁, Ψ₂) = ⟨Ψ₁ Δ, Δ Ψ₂⟩ - 2 ⟨Δ, Ψ₁ - Ψ₂⟩`. -/
noncomputable def dtraceSplitLoss₁ {p : ℕ} (Psi₁ Psi₂ Δ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Matrix.frobInner (Psi₁ * Δ) (Δ * Psi₂) - 2 * Matrix.frobInner Δ (Psi₁ - Psi₂)

/-- Definitional formula for `dtraceSplitLoss₁`. -/
theorem dtraceSplitLoss₁_def {p : ℕ} (Psi₁ Psi₂ Δ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceSplitLoss₁ Psi₁ Psi₂ Δ =
      Matrix.frobInner (Psi₁ * Δ) (Δ * Psi₂) - 2 * Matrix.frobInner Δ (Psi₁ - Psi₂) := by
  rfl

/-- Second split quadratic D-trace component
`L₂(Δ, Ψ₁, Ψ₂) = ⟨Ψ₂ Δ, Δ Ψ₁⟩ - 2 ⟨Δ, Ψ₁ - Ψ₂⟩`. -/
noncomputable def dtraceSplitLoss₂ {p : ℕ} (Psi₁ Psi₂ Δ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Matrix.frobInner (Psi₂ * Δ) (Δ * Psi₁) - 2 * Matrix.frobInner Δ (Psi₁ - Psi₂)

/-- Definitional formula for `dtraceSplitLoss₂`. -/
theorem dtraceSplitLoss₂_def {p : ℕ} (Psi₁ Psi₂ Δ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceSplitLoss₂ Psi₁ Psi₂ Δ =
      Matrix.frobInner (Psi₂ * Δ) (Δ * Psi₁) - 2 * Matrix.frobInner Δ (Psi₁ - Psi₂) := by
  rfl

/-- Exact quarter-sum decomposition of `dtraceLoss`:
`dtraceLoss Psi₁ Psi₂ Δ = (1 / 4) * (dtraceSplitLoss₁ Psi₁ Psi₂ Δ + dtraceSplitLoss₂ Psi₁ Psi₂ Δ)`.
-/
theorem dtraceLoss_eq_quarter_split {p : ℕ} (Psi₁ Psi₂ Δ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceLoss Psi₁ Psi₂ Δ =
      (1 / 4 : ℝ) * (dtraceSplitLoss₁ Psi₁ Psi₂ Δ + dtraceSplitLoss₂ Psi₁ Psi₂ Δ) := by
  simp only [dtraceLoss_def, dtraceSplitLoss₁_def, dtraceSplitLoss₂_def]
  ring

/-- Second-order Taylor expansion of `dtraceSplitLoss₁` for symmetric `Ψ₁, Ψ₂`. -/
theorem dtraceSplitLoss₁_add {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsSymm) (hPsi₂ : Psi₂.IsSymm) (Δ E : Matrix (Fin p) (Fin p) ℝ) :
    dtraceSplitLoss₁ Psi₁ Psi₂ (Δ + E) =
      dtraceSplitLoss₁ Psi₁ Psi₂ Δ +
        2 * Matrix.frobInner (Psi₁ * Δ * Psi₂ - (Psi₁ - Psi₂)) E +
        Matrix.frobInner (Psi₁ * E * Psi₂) E := by
  have h0 : ∀ X, Matrix.frobInner (Psi₁ * X) (X * Psi₂) =
      Matrix.frobInner (Psi₁ * X * Psi₂) X := fun X ↦ by
    conv_lhs => rw [← hPsi₂.eq, ← frobInner_mul_right]
  have hc1 : Matrix.frobInner (Psi₁ * E) (Δ * Psi₂) =
      Matrix.frobInner (Psi₁ * Δ * Psi₂) E := by
    conv_lhs => rw [← hPsi₂.eq, ← frobInner_mul_right]
    exact frobInner_mul_mul_comm hPsi₁ hPsi₂ Δ E
  have hc2 : Matrix.frobInner (Psi₁ * Δ) (E * Psi₂) =
      Matrix.frobInner (Psi₁ * Δ * Psi₂) E := by
    conv_lhs => rw [← hPsi₂.eq, ← frobInner_mul_right]
  simp only [dtraceSplitLoss₁_def, h0, Matrix.mul_add, Matrix.add_mul, Matrix.frobInner_add_left,
    Matrix.frobInner_add_right, Matrix.frobInner_sub_left, hc1, hc2,
    Matrix.frobInner_comm (Psi₁ - Psi₂) E]
  ring

/-- Second-order Taylor expansion of `dtraceSplitLoss₂` for symmetric `Ψ₁, Ψ₂`. -/
theorem dtraceSplitLoss₂_add {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsSymm) (hPsi₂ : Psi₂.IsSymm) (Δ E : Matrix (Fin p) (Fin p) ℝ) :
    dtraceSplitLoss₂ Psi₁ Psi₂ (Δ + E) =
      dtraceSplitLoss₂ Psi₁ Psi₂ Δ +
        2 * Matrix.frobInner (Psi₂ * Δ * Psi₁ - (Psi₁ - Psi₂)) E +
        Matrix.frobInner (Psi₂ * E * Psi₁) E := by
  have h0 : ∀ X, Matrix.frobInner (Psi₂ * X) (X * Psi₁) =
      Matrix.frobInner (Psi₂ * X * Psi₁) X := fun X ↦ by
    conv_lhs => rw [← hPsi₁.eq, ← frobInner_mul_right]
  have hc1 : Matrix.frobInner (Psi₂ * E) (Δ * Psi₁) =
      Matrix.frobInner (Psi₂ * Δ * Psi₁) E := by
    conv_lhs => rw [← hPsi₁.eq, ← frobInner_mul_right]
    exact frobInner_mul_mul_comm hPsi₂ hPsi₁ Δ E
  have hc2 : Matrix.frobInner (Psi₂ * Δ) (E * Psi₁) =
      Matrix.frobInner (Psi₂ * Δ * Psi₁) E := by
    conv_lhs => rw [← hPsi₁.eq, ← frobInner_mul_right]
  simp only [dtraceSplitLoss₂_def, h0, Matrix.mul_add, Matrix.add_mul, Matrix.frobInner_add_left,
    Matrix.frobInner_add_right, Matrix.frobInner_sub_left, hc1, hc2,
    Matrix.frobInner_comm (Psi₁ - Psi₂) E]
  ring

/-- Three-block consensus objective
`F(Δ₁, Δ₂, Δ₃) = (1 / 4) * L₁(Δ₁) + (1 / 4) * L₂(Δ₂) + lam * offDiagL1Norm Δ₃`. -/
noncomputable def consensusDtraceObj {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (Δ₁ Δ₂ Δ₃ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (1 / 4 : ℝ) * dtraceSplitLoss₁ Psi₁ Psi₂ Δ₁ +
    (1 / 4 : ℝ) * dtraceSplitLoss₂ Psi₁ Psi₂ Δ₂ +
    lam * offDiagL1Norm Δ₃

/-- Definitional formula for `consensusDtraceObj`. -/
theorem consensusDtraceObj_def {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (Δ₁ Δ₂ Δ₃ : Matrix (Fin p) (Fin p) ℝ) :
    consensusDtraceObj Psi₁ Psi₂ lam Δ₁ Δ₂ Δ₃ =
      (1 / 4 : ℝ) * dtraceSplitLoss₁ Psi₁ Psi₂ Δ₁ +
        (1 / 4 : ℝ) * dtraceSplitLoss₂ Psi₁ Psi₂ Δ₂ +
        lam * offDiagL1Norm Δ₃ := by
  rfl

/-- Along the consensus subspace `Δ₁ = Δ₂ = Δ₃ = Δ`, `consensusDtraceObj` reduces to
`regDtraceObj Psi₁ Psi₂ lam Δ`. -/
@[simp, grind =]
theorem consensusDtraceObj_diag {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (Δ : Matrix (Fin p) (Fin p) ℝ) :
    consensusDtraceObj Psi₁ Psi₂ lam Δ Δ Δ = regDtraceObj Psi₁ Psi₂ lam Δ := by
  rw [consensusDtraceObj_def, regDtraceObj_def, dtraceLoss_eq_quarter_split]
  ring

/-- Equivalence between unconstrained minimization of `regDtraceObj` and consensus-constrained
minimization of `consensusDtraceObj` over `Δ₁ = Δ₂ = Δ₃`. -/
theorem isMinOn_regDtraceObj_iff_consensus {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (Δ : Matrix (Fin p) (Fin p) ℝ) :
    IsMinOn (regDtraceObj Psi₁ Psi₂ lam) Set.univ Δ ↔
      ∀ Δ₁ Δ₂ Δ₃, Δ₁ = Δ₂ → Δ₂ = Δ₃ →
        consensusDtraceObj Psi₁ Psi₂ lam Δ Δ Δ ≤ consensusDtraceObj Psi₁ Psi₂ lam Δ₁ Δ₂ Δ₃ := by
  constructor
  · intro hmin Δ₁ Δ₂ Δ₃ h12 h23
    subst h12; subst h23
    rw [consensusDtraceObj_diag, consensusDtraceObj_diag]
    exact hmin (Set.mem_univ _)
  · intro hcon X _
    rw [Set.mem_ofPred_eq, ← consensusDtraceObj_diag Psi₁ Psi₂ lam Δ,
      ← consensusDtraceObj_diag Psi₁ Psi₂ lam X]
    exact hcon X X X rfl rfl

end LossSplitting

/-! ### 2. Soft-Thresholding Proximal Operator (`S(A, λ)`) -/

section SoftThresholding

/-- Sign-formula characterization of `Real.softThreshold lam x` for `0 ≤ lam`:
`Real.softThreshold lam x = 0` when `|x| ≤ lam` and `x - Real.sign x * lam` otherwise. -/
theorem softThreshold_eq_ite_sign {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    Real.softThreshold lam x = if |x| ≤ lam then 0 else x - Real.sign x * lam := by
  split_ifs with hle
  · exact Real.softThreshold_of_abs_le hle
  · push Not at hle
    by_cases hx : 0 ≤ x
    · have hgt : lam < x := by rwa [abs_of_nonneg hx] at hle
      have hpos : 0 < x := lt_of_le_of_lt hlam hgt
      rw [Real.softThreshold_of_ge hlam hgt.le, Real.sign_of_pos hpos, one_mul]
    · have hneg : x < 0 := lt_of_not_ge hx
      have hlt : x < -lam := by
        rw [abs_of_neg hneg] at hle
        linarith
      rw [Real.softThreshold_of_le_neg hlam hlt.le, Real.sign_of_neg hneg]
      ring

/-- First-order subgradient characterization of `s = Real.softThreshold lam a` for `0 ≤ lam`. -/
theorem softThreshold_subgrad_iff {a s lam : ℝ} (hlam : 0 ≤ lam) :
    s = Real.softThreshold lam a ↔ ∀ x : ℝ, (a - s) * (x - s) ≤ lam * (|x| - |s|) := by
  constructor
  · rintro rfl x
    have hineq := Real.proximal_gap_softThreshold hlam a x
    nlinarith
  · intro hsub
    set s₀ := Real.softThreshold lam a
    have h1 := Real.proximal_gap_softThreshold hlam a s
    have hs := hsub s₀
    have hsq : (s - s₀) ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- Entrywise matrix shrinkage operator `S(A, λ)` defined via `Real.softThreshold`. -/
noncomputable def matrixShrink {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ Real.softThreshold lam (A i j)

/-- Definitional formula for `matrixShrink`. -/
theorem matrixShrink_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    matrixShrink A lam = Matrix.of fun i j ↦ Real.softThreshold lam (A i j) := by
  rfl

@[simp, grind =]
theorem matrixShrink_apply {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (i j : Fin p) :
    matrixShrink A lam i j = Real.softThreshold lam (A i j) := by
  rfl

@[simp, grind =]
theorem matrixShrink_zero_right {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    matrixShrink A 0 = A := by
  ext i j
  simp [Real.softThreshold_zero_left]

/-- Matrix off-diagonal soft-thresholding proximal operator `proxOffDiagL1 A lam`, applying
`Real.softThreshold lam` to off-diagonal entries `i ≠ j` while preserving diagonal entries. -/
noncomputable def proxOffDiagL1 {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if i = j then A i j else Real.softThreshold lam (A i j)

/-- Definitional formula for `proxOffDiagL1`. -/
theorem proxOffDiagL1_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    proxOffDiagL1 A lam =
      Matrix.of fun i j ↦ if i = j then A i j else Real.softThreshold lam (A i j) := by
  rfl

@[simp, grind =]
theorem proxOffDiagL1_apply_same {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (i : Fin p) :
    proxOffDiagL1 A lam i i = A i i := by
  simp [proxOffDiagL1]

@[simp, grind =]
theorem proxOffDiagL1_apply_of_ne {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    {i j : Fin p} (hij : i ≠ j) :
    proxOffDiagL1 A lam i j = Real.softThreshold lam (A i j) := by
  simp [proxOffDiagL1, hij]

/-- On off-diagonal entries `i ≠ j`, `proxOffDiagL1 A lam` agrees with `matrixShrink A lam`. -/
theorem proxOffDiagL1_apply_of_ne_eq_matrixShrink {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) {i j : Fin p} (hij : i ≠ j) :
    proxOffDiagL1 A lam i j = matrixShrink A lam i j := by
  simp [hij]

@[simp, grind =]
theorem proxOffDiagL1_zero_right {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    proxOffDiagL1 A 0 = A := by
  ext i j
  by_cases hij : i = j <;> simp [hij, Real.softThreshold_zero_left]

/-- Exact Frobenius-plus-`offDiagL1Norm` proximal inequality for `proxOffDiagL1 A lam` when
`0 ≤ lam`. -/
theorem proxOffDiagL1_prox_ineq {p : ℕ} (A X : Matrix (Fin p) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 / 2 : ℝ) * Matrix.frobInner (proxOffDiagL1 A lam - A) (proxOffDiagL1 A lam - A) +
        lam * offDiagL1Norm (proxOffDiagL1 A lam) +
        (1 / 2 : ℝ) * Matrix.frobInner (X - proxOffDiagL1 A lam) (X - proxOffDiagL1 A lam) ≤
      (1 / 2 : ℝ) * Matrix.frobInner (X - A) (X - A) + lam * offDiagL1Norm X := by
  set S := proxOffDiagL1 A lam
  simp only [Matrix.frobInner_eq_sum, offDiagL1Norm_def, Matrix.sub_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hSii : S i i = A i i := proxOffDiagL1_apply_same A lam i
    simp only [hSii, ↓reduceIte, sub_self, mul_zero, add_zero, zero_add]
    nlinarith [sq_nonneg (X i i - A i i)]
  · have hSij : S i j = Real.softThreshold lam (A i j) := proxOffDiagL1_apply_of_ne A lam hij
    simp only [hij, ↓reduceIte, hSij]
    have hsc := Real.proximal_gap_softThreshold hlam (A i j) (X i j)
    nlinarith

/-- Subdifferential characterization of `S = proxOffDiagL1 A lam` for `0 ≤ lam`. -/
theorem proxOffDiagL1_subgrad_iff {p : ℕ} (A S : Matrix (Fin p) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    S = proxOffDiagL1 A lam ↔
      ∀ X : Matrix (Fin p) (Fin p) ℝ,
        Matrix.frobInner (A - S) (X - S) ≤ lam * (offDiagL1Norm X - offDiagL1Norm S) := by
  constructor
  · rintro rfl X
    have hineq := proxOffDiagL1_prox_ineq A X hlam
    have hpol : Matrix.frobInner (X - A) (X - A) =
        Matrix.frobInner (X - proxOffDiagL1 A lam) (X - proxOffDiagL1 A lam) -
          2 * Matrix.frobInner (A - proxOffDiagL1 A lam) (X - proxOffDiagL1 A lam) +
          Matrix.frobInner (proxOffDiagL1 A lam - A) (proxOffDiagL1 A lam - A) := by
      have hdecomp : X - A = (X - proxOffDiagL1 A lam) - (A - proxOffDiagL1 A lam) := by abel
      have hnsq : Matrix.frobInner (A - proxOffDiagL1 A lam) (A - proxOffDiagL1 A lam) =
          Matrix.frobInner (proxOffDiagL1 A lam - A) (proxOffDiagL1 A lam - A) := by
        rw [frobInner_sub_self, frobInner_sub_self, Matrix.frobInner_comm (proxOffDiagL1 A lam) A]
        ring
      rw [hdecomp, frobInner_sub_self, hnsq,
        Matrix.frobInner_comm (X - proxOffDiagL1 A lam) (A - proxOffDiagL1 A lam)]
    linarith
  · intro hsub
    set S₀ := proxOffDiagL1 A lam
    have h1 := proxOffDiagL1_prox_ineq A S hlam
    have hpol : Matrix.frobInner (S₀ - A) (S₀ - A) =
        Matrix.frobInner (S₀ - S) (S₀ - S) - 2 * Matrix.frobInner (A - S) (S₀ - S) +
          Matrix.frobInner (S - A) (S - A) := by
      have hdecomp : S₀ - A = (S₀ - S) - (A - S) := by abel
      have hnsq : Matrix.frobInner (A - S) (A - S) = Matrix.frobInner (S - A) (S - A) := by
        rw [frobInner_sub_self, frobInner_sub_self, Matrix.frobInner_comm S A]
        ring
      rw [hdecomp, frobInner_sub_self, hnsq, Matrix.frobInner_comm (S₀ - S) (A - S)]
    have hnsq0 : Matrix.frobInner (S - S₀) (S - S₀) = Matrix.frobInner (S₀ - S) (S₀ - S) := by
      rw [frobInner_sub_self, frobInner_sub_self, Matrix.frobInner_comm S₀ S]
      ring
    rw [hnsq0] at h1
    have hs := hsub S₀
    have hfn : Matrix.frobInner (S₀ - S) (S₀ - S) ≤ 0 := by linarith
    exact (sub_eq_zero.mp (Matrix.frobInner_self_eq_zero_iff.mp
      (le_antisymm hfn (Matrix.frobInner_self_nonneg _)))).symm

end SoftThresholding

/-! ### 3. Spectral Matrix Linear Solver (`G(P, Q, R, γ)`) -/

section SpectralSylvester

private lemma eigenvectorUnitary_mul_transpose {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary

private lemma eigenvectorUnitary_transpose_mul {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ *
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma spectral_theorem_real {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem

/-- Spectral Hadamard multiplier matrix `O` with entries
`O_{ij} = (hP.eigenvalues i * hQ.eigenvalues j + γ)⁻¹`. -/
noncomputable def sylvesterMultiplier {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (γ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (hP.eigenvalues i * hQ.eigenvalues j + γ)⁻¹

/-- Definitional formula for `sylvesterMultiplier`. -/
theorem sylvesterMultiplier_def {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (γ : ℝ) :
    sylvesterMultiplier hP hQ γ =
      Matrix.of fun i j ↦ (hP.eigenvalues i * hQ.eigenvalues j + γ)⁻¹ := by
  rfl

@[simp, grind =]
theorem sylvesterMultiplier_apply {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (γ : ℝ) (i j : Fin p) :
    sylvesterMultiplier hP hQ γ i j = (hP.eigenvalues i * hQ.eigenvalues j + γ)⁻¹ := by
  rfl

/-- Strict positivity of every denominator `hP.eigenvalues i * hQ.eigenvalues j + γ` and multiplier
entry when `P, Q ≻= 0` and `0 < γ`. -/
theorem sylvesterMultiplier_pos {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) {γ : ℝ} (hγ : 0 < γ) (i j : Fin p) :
    0 < hP.isHermitian.eigenvalues i * hQ.isHermitian.eigenvalues j + γ ∧
      0 < sylvesterMultiplier hP.isHermitian hQ.isHermitian γ i j := by
  have hden : 0 < hP.isHermitian.eigenvalues i * hQ.isHermitian.eigenvalues j + γ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (hP.eigenvalues_nonneg i) (hQ.eigenvalues_nonneg j)) hγ
  exact ⟨hden, inv_pos.mpr hden⟩

/-- Spectral linear solver `G(P, Q, R, γ) = U_P * (O ⊙ (U_Pᵀ * R * U_Q)) * U_Qᵀ` defined using
Mathlib's Hadamard product `Matrix.hadamard` (`⊙`). -/
noncomputable def sylvesterProdSolve {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (R : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let UP : Matrix (Fin p) (Fin p) ℝ := ↑hP.eigenvectorUnitary
  let UQ : Matrix (Fin p) (Fin p) ℝ := ↑hQ.eigenvectorUnitary
  UP * (sylvesterMultiplier hP hQ γ ⊙ (UPᵀ * R * UQ)) * UQᵀ

/-- Definitional formula for `sylvesterProdSolve`. -/
theorem sylvesterProdSolve_def {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (R : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) :
    sylvesterProdSolve hP hQ R γ =
      (hP.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
        (sylvesterMultiplier hP hQ γ ⊙
          ((hP.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ * R *
            (hQ.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ))) *
        (hQ.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ := by
  rfl

/-- For `P, Q ≻= 0` and `0 < γ`, `X = sylvesterProdSolve hP.isHermitian hQ.isHermitian R γ`
solves `P * X * Q + γ • X = R`. -/
theorem sylvesterProdSolve_spec {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (R : Matrix (Fin p) (Fin p) ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    let X := sylvesterProdSolve hP.isHermitian hQ.isHermitian R γ
    P * X * Q + γ • X = R := by
  intro X
  set UP : Matrix (Fin p) (Fin p) ℝ := ↑hP.isHermitian.eigenvectorUnitary
  set UQ : Matrix (Fin p) (Fin p) ℝ := ↑hQ.isHermitian.eigenvectorUnitary
  set DP : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal hP.isHermitian.eigenvalues
  set DQ : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal hQ.isHermitian.eigenvalues
  set M : Matrix (Fin p) (Fin p) ℝ :=
    sylvesterMultiplier hP.isHermitian hQ.isHermitian γ ⊙ (UPᵀ * R * UQ)
  have hX : X = UP * M * UQᵀ := rfl
  have hUP1 : UP * UPᵀ = 1 := eigenvectorUnitary_mul_transpose hP.isHermitian
  have hUP2 : UPᵀ * UP = 1 := eigenvectorUnitary_transpose_mul hP.isHermitian
  have hUQ1 : UQ * UQᵀ = 1 := eigenvectorUnitary_mul_transpose hQ.isHermitian
  have hUQ2 : UQᵀ * UQ = 1 := eigenvectorUnitary_transpose_mul hQ.isHermitian
  have hPspec : P = UP * DP * UPᵀ := spectral_theorem_real hP.isHermitian
  have hQspec : Q = UQ * DQ * UQᵀ := spectral_theorem_real hQ.isHermitian
  have hPXQ : P * X * Q = UP * (DP * M * DQ) * UQᵀ := by
    calc P * X * Q
      _ = (UP * DP * UPᵀ) * (UP * M * UQᵀ) * (UQ * DQ * UQᵀ) := by rw [hPspec, hQspec, hX]
      _ = UP * DP * (UPᵀ * UP) * M * (UQᵀ * UQ) * DQ * UQᵀ := by simp only [Matrix.mul_assoc]
      _ = UP * (DP * M * DQ) * UQᵀ := by
        rw [hUP2, hUQ2]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hγX : γ • X = UP * (γ • M) * UQᵀ := by
    rw [hX, ← Matrix.smul_mul, Matrix.mul_smul]
  have hDMD : ∀ i j, (DP * M * DQ) i j =
      hP.isHermitian.eigenvalues i * M i j * hQ.isHermitian.eigenvalues j := fun i j ↦ by
    simp [DP, DQ, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hmid : DP * M * DQ + γ • M = UPᵀ * R * UQ := by
    ext i j
    have hpos : 0 < hP.isHermitian.eigenvalues i * hQ.isHermitian.eigenvalues j + γ :=
      (sylvesterMultiplier_pos hP hQ hγ i j).1
    rw [Matrix.add_apply, hDMD, Matrix.smul_apply, smul_eq_mul]
    simp only [M, Matrix.hadamard_apply, sylvesterMultiplier_apply]
    have hcalc : hP.isHermitian.eigenvalues i *
        ((hP.isHermitian.eigenvalues i * hQ.isHermitian.eigenvalues j + γ)⁻¹ *
          (UPᵀ * R * UQ) i j) *
        hQ.isHermitian.eigenvalues j +
        γ * ((hP.isHermitian.eigenvalues i * hQ.isHermitian.eigenvalues j + γ)⁻¹ *
          (UPᵀ * R * UQ) i j) =
        ((hP.isHermitian.eigenvalues i * hQ.isHermitian.eigenvalues j + γ) *
          (hP.isHermitian.eigenvalues i * hQ.isHermitian.eigenvalues j + γ)⁻¹) *
          (UPᵀ * R * UQ) i j := by
      ring
    rw [hcalc, mul_inv_cancel₀ hpos.ne', one_mul]
  calc P * X * Q + γ • X
    _ = UP * (DP * M * DQ) * UQᵀ + UP * (γ • M) * UQᵀ := by rw [hPXQ, hγX]
    _ = UP * (DP * M * DQ + γ • M) * UQᵀ := by rw [← Matrix.add_mul, ← Matrix.mul_add]
    _ = UP * (UPᵀ * R * UQ) * UQᵀ := by rw [hmid]
    _ = (UP * UPᵀ) * R * (UQ * UQᵀ) := by simp only [Matrix.mul_assoc]
    _ = R := by rw [hUP1, hUQ1, Matrix.one_mul, Matrix.mul_one]

/-- Uniqueness of the solution to `P * X * Q + γ • X = R` when `P, Q ≻= 0` and `0 < γ`. -/
theorem sylvesterProdSolve_unique {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (R X : Matrix (Fin p) (Fin p) ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hEq : P * X * Q + γ • X = R) :
    X = sylvesterProdSolve hP.isHermitian hQ.isHermitian R γ := by
  set X₀ := sylvesterProdSolve hP.isHermitian hQ.isHermitian R γ
  have hX₀ : P * X₀ * Q + γ • X₀ = R := sylvesterProdSolve_spec hP hQ R hγ
  set E := X - X₀
  have hlin : P * E * Q + γ • E = 0 := by
    calc P * (X - X₀) * Q + γ • (X - X₀)
      _ = (P * X * Q + γ • X) - (P * X₀ * Q + γ • X₀) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]
        abel
      _ = R - R := by rw [hEq, hX₀]
      _ = 0 := sub_self R
  have hinner : Matrix.frobInner (P * E * Q + γ • E) E = 0 := by
    rw [hlin, Matrix.frobInner_zero_left]
  rw [Matrix.frobInner_add_left, Matrix.frobInner_smul_left] at hinner
  have hq : 0 ≤ Matrix.frobInner (P * E * Q) E := frobInner_mul_mul_self_nonneg hP hQ E
  have hn : 0 ≤ Matrix.frobInner E E := Matrix.frobInner_self_nonneg E
  have hγn : γ * Matrix.frobInner E E ≤ 0 := by linarith
  have hn0 : Matrix.frobInner E E = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hγn hγ) hn
  exact sub_eq_zero.mp (Matrix.frobInner_self_eq_zero_iff.mp hn0)

/-- Biconditional characterization of `P * X * Q + γ • X = R` for `P, Q ≻= 0` and `0 < γ`. -/
theorem sylvesterProdSolve_eq_iff {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (R X : Matrix (Fin p) (Fin p) ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    P * X * Q + γ • X = R ↔ X = sylvesterProdSolve hP.isHermitian hQ.isHermitian R γ := by
  constructor
  · exact sylvesterProdSolve_unique hP hQ R X hγ
  · rintro rfl
    exact sylvesterProdSolve_spec hP hQ R hγ

end SpectralSylvester

end Papers.arxiv_2302_00002
