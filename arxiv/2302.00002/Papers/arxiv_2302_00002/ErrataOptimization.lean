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

public import Papers.arxiv_2302_00002.ADMM

/-!
# Optimization Discrepancy Counterexamples and Intended-Domain Joint Witness (`arXiv:2302.00002v1`)

This module provides compiling Lean 4 counterexamples on positive definite matrix carriers for the
Section 4 consensus-splitting and spectral-Sylvester formula discrepancies in Anirudh Rayas,
Rajasekhar Anguluri, Jiajun Cheng, and Gautam Dasarathy, *"Differential Analysis for Networks
Obeying Conservation Laws"* (`arXiv:2302.00002v1`, Items 3 and 4 of
`README.md#formalization-notes`), together with an explicit joint witness on connected
non-diagonal, non-commuting networks simultaneously inhabiting all headline results of Sections 2–4.

## Main declarations

- **Section 4 quadratic D-trace splitting and consensus objective (lines 373–378)**:
  `Papers.«arxiv-2302.00002».buggySplitLoss₁`, `Papers.«arxiv-2302.00002».buggySplitLoss₂`,
  `Papers.«arxiv-2302.00002».buggyAuxilaryObj`,
  `Papers.«arxiv-2302.00002».buggySplitLoss_counterexample`,
  `Papers.«arxiv-2302.00002».buggyAuxilaryObj_counterexample`.
- **Section 4 transposed Sylvester multiplier (line 399)**:
  `Papers.«arxiv-2302.00002».buggySylvesterProdSolve`,
  `Papers.«arxiv-2302.00002».buggySylvesterProdSolve_counterexample`.
- **Intended-domain joint witness**:
  `Papers.«arxiv-2302.00002».intendedDomain_joint_witness`.

## Source correspondence

- `Template.tex` (`arXiv:2302.00002v1`):
  - Section 4 (lines 373–378, `\eqref{eq: auxilary}`): `buggySplitLoss_counterexample`,
    `buggyAuxilaryObj_counterexample`.
  - Section 4 (line 399): `buggySylvesterProdSolve_counterexample`.
  - Joint verification across Sections 2–4: `intendedDomain_joint_witness`.
-/

public section

namespace Papers.arxiv_2302_00002

open scoped BigOperators Matrix MatrixOrder

/-! ### 1. Quadratic Splitting and Consensus Objective Discrepancies (Section 4, Lines 373–378) -/

section ConsensusSplittingErrata

/-- Raw split quadratic loss `L₁` written in `Template.tex` line 373 with ground-truth `ΔStar`
inside the quadratic inner product instead of the optimization variable `Δ`. -/
noncomputable def buggySplitLoss₁ {p : ℕ}
    (Psi₁ Psi₂ ΔStar Δ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Matrix.frobInner (Psi₁ * ΔStar) (ΔStar * Psi₂) - 2 * Matrix.frobInner Δ (Psi₁ - Psi₂)

/-- Definitional formula for `buggySplitLoss₁`. -/
theorem buggySplitLoss₁_def {p : ℕ}
    (Psi₁ Psi₂ ΔStar Δ : Matrix (Fin p) (Fin p) ℝ) :
    buggySplitLoss₁ Psi₁ Psi₂ ΔStar Δ =
      Matrix.frobInner (Psi₁ * ΔStar) (ΔStar * Psi₂) - 2 * Matrix.frobInner Δ (Psi₁ - Psi₂) := by
  rfl

/-- Raw split quadratic loss `L₂` written in `Template.tex` line 374 with ground-truth `ΔStar`
inside the quadratic inner product instead of the optimization variable `Δ`. -/
noncomputable def buggySplitLoss₂ {p : ℕ}
    (Psi₁ Psi₂ ΔStar Δ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Matrix.frobInner (Psi₂ * ΔStar) (ΔStar * Psi₁) - 2 * Matrix.frobInner Δ (Psi₁ - Psi₂)

/-- Definitional formula for `buggySplitLoss₂`. -/
theorem buggySplitLoss₂_def {p : ℕ}
    (Psi₁ Psi₂ ΔStar Δ : Matrix (Fin p) (Fin p) ℝ) :
    buggySplitLoss₂ Psi₁ Psi₂ ΔStar Δ =
      Matrix.frobInner (Psi₂ * ΔStar) (ΔStar * Psi₁) - 2 * Matrix.frobInner Δ (Psi₁ - Psi₂) := by
  rfl

/-- Consensus objective written in `\eqref{eq: auxilary}` (`Template.tex` line 378), omitting the
`1 / 4` weight on `L₁(Δ₁) + L₂(Δ₂)` and penalizing all matrix entries `∑ i, ∑ j, |Δ₃ i j|`
instead of `offDiagL1Norm Δ₃`. -/
noncomputable def buggyAuxilaryObj {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (Δ₁ Δ₂ Δ₃ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  dtraceSplitLoss₁ Psi₁ Psi₂ Δ₁ + dtraceSplitLoss₂ Psi₁ Psi₂ Δ₂ +
    lam * ∑ i : Fin p, ∑ j : Fin p, |Δ₃ i j|

/-- Definitional formula for `buggyAuxilaryObj`. -/
theorem buggyAuxilaryObj_def {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (Δ₁ Δ₂ Δ₃ : Matrix (Fin p) (Fin p) ℝ) :
    buggyAuxilaryObj Psi₁ Psi₂ lam Δ₁ Δ₂ Δ₃ =
      dtraceSplitLoss₁ Psi₁ Psi₂ Δ₁ + dtraceSplitLoss₂ Psi₁ Psi₂ Δ₂ +
        lam * ∑ i : Fin p, ∑ j : Fin p, |Δ₃ i j| := by
  rfl

/-- Counterexample for `Template.tex` lines 373–374: substituting fixed `ΔStar` into the quadratic
term of `L₁, L₂` violates `L(Δ) = (L₁(Δ) + L₂(Δ)) / 4` on positive definite `Ψ₁ = I₂, Ψ₂ = 2 I₂`.
-/
theorem buggySplitLoss_counterexample :
    let Psi₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Psi₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let ΔStar : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Δ : Matrix (Fin 2) (Fin 2) ℝ := 1
    Psi₁.PosDef ∧ Psi₂.PosDef ∧
      (1 / 4 : ℝ) * (buggySplitLoss₁ Psi₁ Psi₂ ΔStar Δ + buggySplitLoss₂ Psi₁ Psi₂ ΔStar Δ) ≠
        dtraceLoss Psi₁ Psi₂ Δ := by
  intro Psi₁ Psi₂ ΔStar Δ
  have h1 : Psi₁.PosDef := Matrix.PosDef.one
  have h2 : Psi₂.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  refine ⟨h1, h2, ?_⟩
  rw [buggySplitLoss₁_def, buggySplitLoss₂_def, dtraceLoss_def]
  simp only [Matrix.frobInner_eq_sum, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Psi₁, Psi₂, ΔStar, Δ]
  norm_num

/-- Counterexample for `Template.tex` line 378 (`\eqref{eq: auxilary}`): for positive definite
`Ψ₁ = (5 / 4) I₂`, `Ψ₂ = I₂`, and `λ = 1`, `Δ* = (1 / 5) I₂` is the unique global minimizer of
`\eqref{eq: convex estimator}`, whereas `buggyAuxilaryObj` achieves a strictly smaller consensus
value at `0`. -/
theorem buggyAuxilaryObj_counterexample :
    let Psi₁ : Matrix (Fin 2) (Fin 2) ℝ := (5 / 4 : ℝ) • 1
    let Psi₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ΔStar : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • 1
    Psi₁.PosDef ∧ Psi₂.PosDef ∧
      IsMinOn (regDtraceObj Psi₁ Psi₂ 1) Set.univ ΔStar ∧
      (∀ Δ, regDtraceObj Psi₁ Psi₂ 1 Δ ≤ regDtraceObj Psi₁ Psi₂ 1 ΔStar → Δ = ΔStar) ∧
      buggyAuxilaryObj Psi₁ Psi₂ 1 0 0 0 < buggyAuxilaryObj Psi₁ Psi₂ 1 ΔStar ΔStar ΔStar := by
  intro Psi₁ Psi₂ ΔStar
  have h1 : Psi₁.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 5 / 4)
  have h2 : Psi₂.PosDef := Matrix.PosDef.one
  have hloss : ∀ Δ : Matrix (Fin 2) (Fin 2) ℝ,
      dtraceLoss Psi₁ Psi₂ Δ =
        (5 / 8 : ℝ) * ((Δ 0 0) ^ 2 + (Δ 0 1) ^ 2 + (Δ 1 0) ^ 2 + (Δ 1 1) ^ 2) -
          (1 / 4 : ℝ) * (Δ 0 0 + Δ 1 1) := fun Δ ↦ by
    rw [dtraceLoss_def]
    simp only [Matrix.frobInner_eq_sum, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Psi₁, Psi₂]
    norm_num
    ring
  have offdiag_two : ∀ Δ : Matrix (Fin 2) (Fin 2) ℝ,
      offDiagL1Norm Δ = |Δ 0 1| + |Δ 1 0| := fun Δ ↦ by
    rw [offDiagL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  have hval_star : regDtraceObj Psi₁ Psi₂ 1 ΔStar = -1 / 20 := by
    rw [regDtraceObj_def, hloss, offdiag_two]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ΔStar]
    norm_num
  have hbug0 : buggyAuxilaryObj Psi₁ Psi₂ 1 0 0 0 = 0 := by
    rw [buggyAuxilaryObj_def, dtraceSplitLoss₁_def, dtraceSplitLoss₂_def]
    simp [Matrix.frobInner_eq_sum]
  have hbug_star : buggyAuxilaryObj Psi₁ Psi₂ 1 ΔStar ΔStar ΔStar = 1 / 5 := by
    rw [buggyAuxilaryObj_def, dtraceSplitLoss₁_def, dtraceSplitLoss₂_def]
    simp only [Matrix.frobInner_eq_sum, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Psi₁, Psi₂, ΔStar]
    norm_num
  refine ⟨h1, h2, fun Δ _ ↦ ?_, fun Δ hle ↦ ?_, by linarith⟩
  · rw [Set.mem_ofPred_eq, hval_star, regDtraceObj_def, hloss, offdiag_two]
    have hs1 : 0 ≤ (Δ 0 0 - 1 / 5) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (Δ 1 1 - 1 / 5) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ (Δ 0 1) ^ 2 := sq_nonneg _
    have hs4 : 0 ≤ (Δ 1 0) ^ 2 := sq_nonneg _
    have ha1 : 0 ≤ |Δ 0 1| := abs_nonneg _
    have ha2 : 0 ≤ |Δ 1 0| := abs_nonneg _
    linarith
  · rw [hval_star, regDtraceObj_def, hloss, offdiag_two] at hle
    have hs1 : 0 ≤ (Δ 0 0 - 1 / 5) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (Δ 1 1 - 1 / 5) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ (Δ 0 1) ^ 2 := sq_nonneg _
    have hs4 : 0 ≤ (Δ 1 0) ^ 2 := sq_nonneg _
    have ha1 : 0 ≤ |Δ 0 1| := abs_nonneg _
    have ha2 : 0 ≤ |Δ 1 0| := abs_nonneg _
    have h00 : Δ 0 0 = 1 / 5 := by
      have hsq : (Δ 0 0 - 1 / 5) ^ 2 ≤ 0 := by linarith
      linarith [sq_eq_zero_iff.mp (le_antisymm hsq hs1)]
    have h11 : Δ 1 1 = 1 / 5 := by
      have hsq : (Δ 1 1 - 1 / 5) ^ 2 ≤ 0 := by linarith
      linarith [sq_eq_zero_iff.mp (le_antisymm hsq hs2)]
    have h01 : Δ 0 1 = 0 := by
      have hsq : (Δ 0 1) ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq hs3)
    have h10 : Δ 1 0 = 0 := by
      have hsq : (Δ 1 0) ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq hs4)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ΔStar, h00, h01, h10, h11]

end ConsensusSplittingErrata

/-! ### 2. Spectral Sylvester Multiplier Index Discrepancy (Section 4, Line 399) -/

section SpectralSylvesterErrata

/-- Spectral Sylvester formula with transposed eigenvalue indices
`O_{ij} = (hP.eigenvalues j * hQ.eigenvalues i + γ)⁻¹` as written in `Template.tex` line 399. -/
noncomputable def buggySylvesterProdSolve {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (R : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let UP : Matrix (Fin p) (Fin p) ℝ := ↑hP.eigenvectorUnitary
  let UQ : Matrix (Fin p) (Fin p) ℝ := ↑hQ.eigenvectorUnitary
  let O : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦
    (hP.eigenvalues j * hQ.eigenvalues i + γ)⁻¹
  UP * (O ⊙ (UPᵀ * R * UQ)) * UQᵀ

/-- Definitional formula for `buggySylvesterProdSolve`. -/
theorem buggySylvesterProdSolve_def {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (R : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) :
    buggySylvesterProdSolve hP hQ R γ =
      let UP : Matrix (Fin p) (Fin p) ℝ := ↑hP.eigenvectorUnitary
      let UQ : Matrix (Fin p) (Fin p) ℝ := ↑hQ.eigenvectorUnitary
      let O : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦
        (hP.eigenvalues j * hQ.eigenvalues i + γ)⁻¹
      UP * (O ⊙ (UPᵀ * R * UQ)) * UQᵀ := by
  rfl

private lemma diag_mul_mat_mul_diag_apply {p : ℕ} (d₁ d₂ : Fin p → ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) i j = d₁ i * M i j * d₂ j := by
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma orthogonal_diag2_eq (U : Matrix (Fin 2) (Fin 2) ℝ)
    {d₀ d₁ : ℝ} (hd : d₀ ≠ d₁) (e : Fin 2 → ℝ)
    (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1)
    (hspec : Uᵀ * Matrix.diagonal ![d₀, d₁] * U = Matrix.diagonal e) :
    ((U 0 0 + U 1 0) ^ 2 = 1 ∧ (U 0 1 + U 1 1) ^ 2 = 1) ∧
      ((e 0 = d₀ ∧ e 1 = d₁) ∨ (e 0 = d₁ ∧ e 1 = d₀)) := by
  have u1_00 : U 0 0 ^ 2 + U 0 1 ^ 2 = 1 := by
    have h := congrFun (congrFun h1 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
      Fin.isValue, ↓reduceIte] at h
    linarith
  have u1_11 : U 1 0 ^ 2 + U 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun h1 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
      Fin.isValue, ↓reduceIte] at h
    linarith
  have u2_00 : U 0 0 ^ 2 + U 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun h2 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
      Fin.isValue, ↓reduceIte] at h
    linarith
  have u2_11 : U 0 1 ^ 2 + U 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun h2 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
      Fin.isValue, ↓reduceIte] at h
    linarith
  have u2_01 : U 0 0 * U 0 1 + U 1 0 * U 1 1 = 0 := by
    have h := congrFun (congrFun h2 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
    exact h
  have hs_01 : d₀ * (U 0 0 * U 0 1) + d₁ * (U 1 0 * U 1 1) = 0 := by
    have h := congrFun (congrFun hspec 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
    linarith
  have hs_00 : e 0 = d₀ * U 0 0 ^ 2 + d₁ * U 1 0 ^ 2 := by
    have h := congrFun (congrFun hspec 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
    linarith
  have hs_11 : e 1 = d₀ * U 0 1 ^ 2 + d₁ * U 1 1 ^ 2 := by
    have h := congrFun (congrFun hspec 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
    linarith
  have hprod1 : (d₁ - d₀) * (U 1 0 * U 1 1) = 0 := by
    calc (d₁ - d₀) * (U 1 0 * U 1 1)
      _ = (d₀ * (U 0 0 * U 0 1) + d₁ * (U 1 0 * U 1 1)) -
            d₀ * (U 0 0 * U 0 1 + U 1 0 * U 1 1) := by ring
      _ = 0 := by rw [hs_01, u2_01]; ring
  have h1011 : U 1 0 * U 1 1 = 0 := (mul_eq_zero.mp hprod1).resolve_left (sub_ne_zero.mpr hd.symm)
  have h0001 : U 0 0 * U 0 1 = 0 := by linarith
  have hcross0 : U 0 0 * U 1 0 = 0 := by
    calc U 0 0 * U 1 0
      _ = (U 0 0 * U 1 0) * (U 0 1 ^ 2 + U 1 1 ^ 2) := by rw [u2_11, mul_one]
      _ = (U 0 0 * U 0 1) * (U 1 0 * U 0 1) + (U 1 0 * U 1 1) * (U 0 0 * U 1 1) := by ring
      _ = 0 := by rw [h0001, h1011]; ring
  have hsum0 : (U 0 0 + U 1 0) ^ 2 = 1 := by
    calc (U 0 0 + U 1 0) ^ 2
      _ = (U 0 0 ^ 2 + U 1 0 ^ 2) + 2 * (U 0 0 * U 1 0) := by ring
      _ = 1 := by rw [u2_00, hcross0]; ring
  have hcross1 : U 0 1 * U 1 1 = 0 := by
    calc U 0 1 * U 1 1
      _ = (U 0 1 * U 1 1) * (U 0 0 ^ 2 + U 1 0 ^ 2) := by rw [u2_00, mul_one]
      _ = (U 0 0 * U 0 1) * (U 0 0 * U 1 1) + (U 1 0 * U 1 1) * (U 1 0 * U 0 1) := by ring
      _ = 0 := by rw [h0001, h1011]; ring
  have hsum1 : (U 0 1 + U 1 1) ^ 2 = 1 := by
    calc (U 0 1 + U 1 1) ^ 2
      _ = (U 0 1 ^ 2 + U 1 1 ^ 2) + 2 * (U 0 1 * U 1 1) := by ring
      _ = 1 := by rw [u2_11, hcross1]; ring
  refine ⟨⟨hsum0, hsum1⟩, ?_⟩
  rcases mul_eq_zero.mp hcross0 with h00 | h10
  · have h10_sq : U 1 0 ^ 2 = 1 := by nlinarith
    have h01_sq : U 0 1 ^ 2 = 1 := by nlinarith
    have h11_sq : U 1 1 ^ 2 = 0 := by nlinarith
    rw [h00, h10_sq] at hs_00
    rw [h01_sq, h11_sq] at hs_11
    exact Or.inr ⟨by linarith, by linarith⟩
  · have h00_sq : U 0 0 ^ 2 = 1 := by nlinarith
    have h11_sq : U 1 1 ^ 2 = 1 := by nlinarith
    have h01_sq : U 0 1 ^ 2 = 0 := by nlinarith
    rw [h00_sq, h10] at hs_00
    rw [h01_sq, h11_sq] at hs_11
    exact Or.inl ⟨by linarith, by linarith⟩

private lemma buggySylvesterProdSolve_diag2_ne
    (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPeq : P = Matrix.diagonal ![1, 4]) (hQeq : Q = Matrix.diagonal ![2, 5]) :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    P * buggySylvesterProdSolve hP hQ R 1 * Q +
      (1 : ℝ) • buggySylvesterProdSolve hP hQ R 1 ≠ R := by
  intro R hEq
  set UP : Matrix (Fin 2) (Fin 2) ℝ := ↑hP.eigenvectorUnitary
  set UQ : Matrix (Fin 2) (Fin 2) ℝ := ↑hQ.eigenvectorUnitary
  set e : Fin 2 → ℝ := hP.eigenvalues
  set f : Fin 2 → ℝ := hQ.eigenvalues
  set X : Matrix (Fin 2) (Fin 2) ℝ := buggySylvesterProdSolve hP hQ R 1
  set O : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (e j * f i + 1)⁻¹
  set M : Matrix (Fin 2) (Fin 2) ℝ := O ⊙ (UPᵀ * R * UQ)
  have hX : X = UP * M * UQᵀ := rfl
  have hUP1 : UP * UPᵀ = 1 := by
    simpa [UP, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hP.eigenvectorUnitary
  have hUP2 : UPᵀ * UP = 1 := by
    simpa [UP, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hUQ1 : UQ * UQᵀ = 1 := by
    simpa [UQ, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hUQ2 : UQᵀ * UQ = 1 := by
    simpa [UQ, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hPspec : P = UP * Matrix.diagonal e * UPᵀ := by
    simpa [UP, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hP.spectral_theorem
  have hQspec : Q = UQ * Matrix.diagonal f * UQᵀ := by
    simpa [UQ, f, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hQ.spectral_theorem
  have hPdiag : UPᵀ * P * UP = Matrix.diagonal e := by
    calc UPᵀ * P * UP
      _ = (UPᵀ * UP) * Matrix.diagonal e * (UPᵀ * UP) := by
        rw [hPspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal e := by rw [hUP2, Matrix.one_mul, Matrix.mul_one]
  have hQdiag : UQᵀ * Q * UQ = Matrix.diagonal f := by
    calc UQᵀ * Q * UQ
      _ = (UQᵀ * UQ) * Matrix.diagonal f * (UQᵀ * UQ) := by
        rw [hQspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal f := by rw [hUQ2, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨⟨hUPsum0, _⟩, he⟩ :=
    orthogonal_diag2_eq UP (by norm_num : (1 : ℝ) ≠ 4) e hUP1 hUP2 (hPeq ▸ hPdiag)
  obtain ⟨⟨_, hUQsum1⟩, hf⟩ :=
    orthogonal_diag2_eq UQ (by norm_num : (2 : ℝ) ≠ 5) f hUQ1 hUQ2 (hQeq ▸ hQdiag)
  have hUXU : UPᵀ * X * UQ = M := by
    calc UPᵀ * X * UQ
      _ = (UPᵀ * UP) * M * (UQᵀ * UQ) := by rw [hX]; simp only [Matrix.mul_assoc]
      _ = M := by rw [hUP2, hUQ2, Matrix.one_mul, Matrix.mul_one]
  have hUXU' : UPᵀ * (P * X * Q + (1 : ℝ) • X) * UQ =
      Matrix.diagonal e * M * Matrix.diagonal f + M := by
    calc UPᵀ * (P * X * Q + (1 : ℝ) • X) * UQ
      _ = (UPᵀ * P * UP) * (UPᵀ * X * UQ) * (UQᵀ * Q * UQ) + UPᵀ * X * UQ := by
        rw [Matrix.mul_add, Matrix.add_mul, one_smul]
        congr 1
        calc UPᵀ * (P * X * Q) * UQ
          _ = UPᵀ * (P * (UP * UPᵀ) * X * (UQ * UQᵀ) * Q) * UQ := by
            rw [hUP1, hUQ1, Matrix.mul_one, Matrix.mul_one]
          _ = (UPᵀ * P * UP) * (UPᵀ * X * UQ) * (UQᵀ * Q * UQ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal e * M * Matrix.diagonal f + M := by rw [hPdiag, hQdiag, hUXU]
  have hconj : Matrix.diagonal e * M * Matrix.diagonal f + M = UPᵀ * R * UQ := by
    rw [← hUXU', hEq]
  have hentry := congrFun (congrFun hconj 0) 1
  have hM01 : M 0 1 = (e 1 * f 0 + 1)⁻¹ * (UPᵀ * R * UQ) 0 1 := rfl
  rw [Matrix.add_apply, diag_mul_mat_mul_diag_apply, hM01] at hentry
  have hR01_sq : ((UPᵀ * R * UQ) 0 1) ^ 2 = 1 := by
    have hval : (UPᵀ * R * UQ) 0 1 = (UP 0 0 + UP 1 0) * (UQ 0 1 + UQ 1 1) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, R, Matrix.of_apply]
      ring
    rw [hval, mul_pow, hUPsum0, hUQsum1, one_mul]
  have hR01_ne : (UPᵀ * R * UQ) 0 1 ≠ 0 := fun h ↦ by
    rw [h] at hR01_sq; norm_num at hR01_sq
  have hden_pos : 0 < e 1 * f 0 + 1 := by
    rcases he with ⟨he0, he1⟩ | ⟨he0, he1⟩ <;> rcases hf with ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩ <;>
      · rw [he1, hf0]; norm_num
  have hscale : (e 0 * f 1 + 1) * (e 1 * f 0 + 1)⁻¹ = 1 := by
    have hmul : ((e 0 * f 1 + 1) * (e 1 * f 0 + 1)⁻¹) * (UPᵀ * R * UQ) 0 1 =
        1 * (UPᵀ * R * UQ) 0 1 := by linarith
    exact mul_right_cancel₀ hR01_ne hmul
  have heq_prod : e 0 * f 1 = e 1 * f 0 := by
    have h1 : e 0 * f 1 + 1 = e 1 * f 0 + 1 := (mul_inv_eq_one₀ hden_pos.ne').mp hscale
    linarith
  rcases he with ⟨he0, he1⟩ | ⟨he0, he1⟩ <;> rcases hf with ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩ <;>
    · rw [he0, he1, hf0, hf1] at heq_prod; norm_num at heq_prod

/-- Counterexample for `Template.tex` line 399: for `P = diag(1, 4) ≻ 0`, `Q = diag(2, 5) ≻ 0`,
`R = [[1, 1], [1, 1]]`, and `γ = 1 > 0`, `sylvesterProdSolve` solves `P X Q + γ X = R`, whereas
`buggySylvesterProdSolve` fails `P X Q + γ X = R`. -/
theorem buggySylvesterProdSolve_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 5]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    ∃ (hP : P.PosDef) (hQ : Q.PosDef),
      P * sylvesterProdSolve hP.isHermitian hQ.isHermitian R 1 * Q +
          (1 : ℝ) • sylvesterProdSolve hP.isHermitian hQ.isHermitian R 1 = R ∧
        P * buggySylvesterProdSolve hP.isHermitian hQ.isHermitian R 1 * Q +
          (1 : ℝ) • buggySylvesterProdSolve hP.isHermitian hQ.isHermitian R 1 ≠ R := by
  intro P Q R
  have hP : P.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ : Q.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  exact ⟨hP, hQ, sylvesterProdSolve_spec hP.posSemidef hQ.posSemidef R one_pos,
    buggySylvesterProdSolve_diag2_ne P Q hP.isHermitian hQ.isHermitian rfl rfl⟩

end SpectralSylvesterErrata

/-! ### 3. Intended-Domain Joint Non-Vacuity Witness -/

section IntendedDomainWitness

private lemma posDef_twoByTwo_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.PosDef ↔
      A 0 1 = A 1 0 ∧ 0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hsym, hpos⟩
    have h01 : A 0 1 = A 1 0 := by simpa using hsym.apply 1 0
    have h00 : 0 < A 0 0 := by
      have hx := hpos (x := ![1, 0]) fun h ↦ by
        have h0 := congrFun h 0; simp at h0
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hx
    have hdet : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
      let v : Fin 2 → ℝ := ![-A 0 1, A 0 0]
      have hv : v ≠ 0 := fun h ↦ by
        have h1 := congrFun h 1
        simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
        linarith
      have hqv : star v ⬝ᵥ (A *ᵥ v) = A 0 0 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
        simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h01]; ring
      have hposv := hpos hv
      rw [hqv] at hposv
      exact pos_of_mul_pos_right hposv h00.le
    exact ⟨h01, h00, hdet⟩
  · rintro ⟨h01, h00, hdet⟩
    refine ⟨?_, fun {x} hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h01]
    · have hquad : star x ⬝ᵥ (A *ᵥ x) =
          (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 / A 0 0 +
            (A 0 0 * A 1 1 - A 0 1 * A 1 0) / A 0 0 * (x 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial]
        rw [h01]; field_simp [h00.ne']; ring
      rw [hquad]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> simp [h, hx1])
        have hsq : 0 < (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 / A 0 0 :=
          div_pos (sq_pos_of_ne_zero (by simp [hx1, h00.ne', hx0])) h00
        have ht2 : 0 ≤ (A 0 0 * A 1 1 - A 0 1 * A 1 0) / A 0 0 * (x 1) ^ 2 := by simp [hx1]
        linarith
      · have ht1 : 0 ≤ (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 / A 0 0 :=
          div_nonneg (sq_nonneg _) h00.le
        have ht2 : 0 < (A 0 0 * A 1 1 - A 0 1 * A 1 0) / A 0 0 * (x 1) ^ 2 :=
          mul_pos (div_pos hdet h00) (sq_pos_of_ne_zero hx1)
        linarith

/-- Intended-domain joint witness: constructs two connected 3-node graphs (`p = 2`) with distinct
non-diagonal symmetric positive edge weights (`a₁, a₂`), non-diagonal reduced Laplacians
`B₁, B₂ ≻ 0` with `(B₂ - B₁) 0 1 ≠ 0`, non-diagonal non-commuting positive definite injection
covariances `SigmaX₁, SigmaX₂ ≻ 0` (`B₁ * SigmaX₁ ≠ SigmaX₁ * B₁`), and a high-dimensional sample
(`n₁ = 1 < 2 = p`), jointly verifying the exact square-root identity, population D-trace
uniqueness, high-dimensional sample-covariance and Hessian singularity, spectral Sylvester
solvability, and three-block ADMM fixed-point global optimality. -/
theorem intendedDomain_joint_witness :
    let a₁ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else if i.val + j.val = 3 then 5 / 4 else 5 / 2
    let a₂ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else if i.val + j.val = 3 then 4 else 2
    let SigmaX₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i.val = 0 then 2 else 3) else 1 / 2
    let SigmaX₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 3 else -1 / 2
    let B₁ := reducedLaplacian a₁
    let B₂ := reducedLaplacian a₂
    let Y₁ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, -2]
    B₁.PosDef ∧ B₂.PosDef ∧ SigmaX₁.PosDef ∧ SigmaX₂.PosDef ∧
      B₁ 0 1 ≠ 0 ∧ (B₂ - B₁) 0 1 ≠ 0 ∧ B₁ * SigmaX₁ ≠ SigmaX₁ * B₁ ∧
      ¬ IsUnit (sampleCov Y₁) ∧
      ¬ (dtraceHessMatrix (whitenedInvSqrtEst (Matrix.covSqrt SigmaX₁) (sampleCov Y₁))
          (Matrix.diagonal ![1, 2])).PosDef ∧
      B₂ - B₁ =
        Matrix.covSqrt SigmaX₂ * Matrix.covSqrt (whitenedPrecision B₂ SigmaX₂) *
            Matrix.covSqrt SigmaX₂ -
          Matrix.covSqrt SigmaX₁ * Matrix.covSqrt (whitenedPrecision B₁ SigmaX₁) *
            Matrix.covSqrt SigmaX₁ ∧
      (let Psi₁ : Matrix (Fin 2) (Fin 2) ℝ :=
          whitenedInvSqrtEst (Matrix.covSqrt SigmaX₁)
            (TauCeti.covMatrix (whitenedPotentialLaw B₁ SigmaX₁))
       let Psi₂ : Matrix (Fin 2) (Fin 2) ℝ :=
          whitenedInvSqrtEst (Matrix.covSqrt SigmaX₂)
            (TauCeti.covMatrix (whitenedPotentialLaw B₂ SigmaX₂))
       IsMinOn (dtraceLoss Psi₁ Psi₂) Set.univ (B₂ - B₁) ∧
         (∀ Δ, dtraceLoss Psi₁ Psi₂ Δ ≤ dtraceLoss Psi₁ Psi₂ (B₂ - B₁) → Δ = B₂ - B₁) ∧
         ∃ (hPsi₁ : Matrix.IsHermitian Psi₁) (hPsi₂ : Matrix.IsHermitian Psi₂),
           Psi₁ * sylvesterProdSolve hPsi₁ hPsi₂ 1 1 * Psi₂ +
             (1 : ℝ) • sylvesterProdSolve hPsi₁ hPsi₂ 1 1 = 1 ∧
           ∃ st : ADMMIterates 2,
             st.Δ₁ = 0 ∧
               admmStep hPsi₁ hPsi₂ (1 / 4) 1 st = st ∧
               IsMinOn (regDtraceObj Psi₁ Psi₂ (1 / 4)) Set.univ 0) := by
  intro a₁ a₂ SigmaX₁ SigmaX₂ B₁ B₂ Y₁
  have ha₁_sym : a₁.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a₁, add_comm]
  have ha₁_nonneg : ∀ i j, 0 ≤ a₁ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [a₁] <;> norm_num
  have ha₁_pos : ∀ i j, (⊤ : SimpleGraph (Fin 3)).Adj i j → 0 < a₁ i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a₁]
  have ha₂_sym : a₂.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a₂, add_comm]
  have ha₂_nonneg : ∀ i j, 0 ≤ a₂ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [a₂]
  have ha₂_pos : ∀ i j, (⊤ : SimpleGraph (Fin 3)).Adj i j → 0 < a₂ i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a₂]
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hB₁ : B₁.PosDef :=
    posDef_reducedLaplacian_of_connected ⊤ hconn ha₁_sym ha₁_nonneg ha₁_pos
  have hB₂ : B₂.PosDef :=
    posDef_reducedLaplacian_of_connected ⊤ hconn ha₂_sym ha₂_nonneg ha₂_pos
  have hSigma₁ : SigmaX₁.PosDef := (posDef_twoByTwo_iff SigmaX₁).mpr (by
    refine ⟨?_, ?_, ?_⟩ <;> simp [SigmaX₁]; norm_num)
  have hSigma₂ : SigmaX₂.PosDef := (posDef_twoByTwo_iff SigmaX₂).mpr (by
    refine ⟨?_, ?_, ?_⟩ <;> simp [SigmaX₂]; norm_num)
  have hred2 : ∀ (a : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 2),
      reducedLaplacian a i j =
        if i = j then a i.succ 0 + a i.succ 1 + a i.succ 2 - a i.succ i.succ
        else -a i.succ j.succ := fun a i j ↦ by
    split_ifs with hij
    · subst hij
      rw [reducedLaplacian_apply_same, Finset.sum_erase_eq_sub (Finset.mem_univ _),
        Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring
    · rw [reducedLaplacian_apply_of_ne a hij]
  have hB₁_eq : B₁ = Matrix.of fun i j : Fin 2 ↦ if i = j then 15 / 4 else -5 / 4 := by
    ext i j; dsimp only [B₁]; rw [hred2]; dsimp only [a₁]
    fin_cases i <;> fin_cases j <;> norm_num
  have hB₂_eq : B₂ = Matrix.of fun i j : Fin 2 ↦ if i = j then 6 else -4 := by
    ext i j; dsimp only [B₂]; rw [hred2]; dsimp only [a₂]
    fin_cases i <;> fin_cases j <;> norm_num
  have hB₁_01 : B₁ 0 1 ≠ 0 := by rw [hB₁_eq]; norm_num
  have hdiff_01 : (B₂ - B₁) 0 1 ≠ 0 := by rw [hB₁_eq, hB₂_eq]; norm_num
  have hnoncomm : B₁ * SigmaX₁ ≠ SigmaX₁ * B₁ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    rw [hB₁_eq] at h01
    simp only [Matrix.mul_apply, Fin.sum_univ_two, SigmaX₁, Matrix.of_apply] at h01
    norm_num at h01
  dsimp only
  set Psi₁ : Matrix (Fin 2) (Fin 2) ℝ := whitenedInvSqrtEst (Matrix.covSqrt SigmaX₁)
    (TauCeti.covMatrix (whitenedPotentialLaw B₁ SigmaX₁))
  set Psi₂ : Matrix (Fin 2) (Fin 2) ℝ := whitenedInvSqrtEst (Matrix.covSqrt SigmaX₂)
    (TauCeti.covMatrix (whitenedPotentialLaw B₂ SigmaX₂))
  have hPsi₁_inv : Psi₁ = B₁⁻¹ := population_whitenedInvSqrtEst_eq_inv hB₁ hSigma₁
  have hPsi₂_inv : Psi₂ = B₂⁻¹ := population_whitenedInvSqrtEst_eq_inv hB₂ hSigma₂
  have hPsi₁_pd : Psi₁.PosDef := hPsi₁_inv ▸ hB₁.inv
  have hPsi₂_pd : Psi₂.PosDef := hPsi₂_inv ▸ hB₂.inv
  have hB₁_inv_eq : B₁⁻¹ = Matrix.of fun i j : Fin 2 ↦ if i = j then 3 / 10 else 1 / 10 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hB₁_eq]; ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply]
        norm_num
  have hB₂_inv_eq : B₂⁻¹ = Matrix.of fun i j : Fin 2 ↦ if i = j then 3 / 10 else 1 / 5 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hB₂_eq]; ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply]
        norm_num
  have hmin0 : IsMinOn (regDtraceObj Psi₁ Psi₂ (1 / 4)) Set.univ 0 := by
    rw [isMinOn_regDtraceObj_iff_subgrad hPsi₁_pd.posSemidef hPsi₂_pd.posSemidef
      (by norm_num : (0 : ℝ) ≤ 1 / 4) 0]
    intro X
    rw [dtraceHessOp_zero, zero_sub, sub_zero, offDiagL1Norm_zero, sub_zero,
      Matrix.frobInner_neg_left, Matrix.frobInner_eq_sum, offDiagL1Norm_def, hPsi₁_inv,
      hPsi₂_inv, hB₁_inv_eq, hB₂_inv_eq]
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]
    have ha01 : 0 ≤ |X 0 1| := abs_nonneg _
    have ha10 : 0 ≤ |X 1 0| := abs_nonneg _
    have hb01 : -|X 0 1| ≤ X 0 1 := neg_abs_le _
    have hb10 : -|X 1 0| ≤ X 1 0 := neg_abs_le _
    linarith
  have hpop := unique_min_dtraceLoss_population hB₁ hB₂ hSigma₁ hSigma₂
  obtain ⟨st, hst_eq, hst_fix⟩ :=
    (admmStep_fixedPoint_iff_globalMin hPsi₁_pd.posSemidef hPsi₂_pd.posSemidef
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) < 1) 0).mp hmin0
  refine ⟨hB₁, hB₂, hSigma₁, hSigma₂, hB₁_01, hdiff_01, hnoncomm,
    not_isUnit_sampleCov_of_lt (by decide : 1 < 2) Y₁,
    not_posDef_dtraceHessMatrix_of_lt (by decide : 1 < 2) hSigma₁ (Matrix.isSymm_diagonal _) Y₁,
    diffLaplacian_eq_exact_delta hB₁ hB₂ hSigma₁ hSigma₂,
    hpop.1, hpop.2,
    ⟨hPsi₁_pd.isHermitian, hPsi₂_pd.isHermitian,
      sylvesterProdSolve_spec hPsi₁_pd.posSemidef hPsi₂_pd.posSemidef 1 one_pos,
      ⟨st, hst_eq, hst_fix, hmin0⟩⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2302_00002
