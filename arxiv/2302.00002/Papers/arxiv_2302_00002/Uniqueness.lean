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

public import Papers.arxiv_2302_00002.DTraceLoss

/-!
# Regularized Square-Root D-Trace Estimator and Nullspace Uniqueness Characterizations

This module formalizes the off-diagonal `ℓ₁`-regularized convex D-trace estimator objective, its
uniqueness under positive-definite Hessians, and the sharp necessary and sufficient nullspace
uniqueness characterizations (in both matrix and column-vectorized `Matrix.vecLinearEquiv` forms)
for both the penalized and constrained formulations from Section 3 of Anirudh Rayas, Rajasekhar
Anguluri, Jiajun Cheng, and Gautam Dasarathy, *"Differential Analysis for Networks Obeying
Conservation Laws"* (`arXiv:2302.00002v1`).

## Main declarations

- `Papers.«arxiv-2302.00002».regDtraceObj` and
  `Papers.«arxiv-2302.00002».convexOn_regDtraceObj`: the off-diagonal `ℓ₁`-regularized D-trace
  objective and its convexity for positive semidefinite `Ψ₁, Ψ₂ ≻= 0` and `λ ≥ 0`.
- `Papers.«arxiv-2302.00002».unique_min_regDtraceObj_of_posDef`: global minimizer uniqueness when
  `Ψ₁, Ψ₂ ≻ 0` (so the Kronecker Hessian `H` is positive definite).
- `Papers.«arxiv-2302.00002».dtraceHessOp_eq_zero_iff_mem_ker`: equivalence between
  `dtraceHessOp Psi₁ Psi₂ D = 0` and `D.vec ∈ LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin`.
- `Papers.«arxiv-2302.00002».unique_min_regDtraceObj_iff_ker` and
  `Papers.«arxiv-2302.00002».unique_min_regDtraceObj_iff_vec_ker`: sharp necessary and sufficient
  nullspace uniqueness criteria for the penalized estimator.
- `Papers.«arxiv-2302.00002».not_unique_min_regDtraceObj_of_exists_diag_mem_ker`: diagonal
  nullspace obstruction to uniqueness of the off-diagonally penalized estimator.
- `Papers.«arxiv-2302.00002».unique_min_constrained_dtraceLoss_iff_ker` and
  `Papers.«arxiv-2302.00002».unique_min_constrained_dtraceLoss_iff_vec_ker`: sharp necessary and
  sufficient nullspace uniqueness criteria for the `offDiagL1Norm`-constrained D-trace problem.

## Source correspondence

- `Template.tex` (`arXiv:2302.00002v1`), Section 3:
  - Eq. `\eqref{eq: convex estimator}` (lines 329–333): `regDtraceObj`, `convexOn_regDtraceObj`.
  - Strong-convexity uniqueness under positive-definite Hessian (line 335):
    `unique_min_regDtraceObj_of_posDef`.
  - Vectorization `vec` / `vec⁻¹` and kernel `Ker(H)` (lines 337–341, `\label{lma: uniq soln}`):
    `dtraceHessOp_eq_zero_iff_mem_ker`, `unique_min_regDtraceObj_iff_ker`,
    `unique_min_regDtraceObj_iff_vec_ker`,
    `not_unique_min_regDtraceObj_of_exists_diag_mem_ker`,
    `unique_min_constrained_dtraceLoss_iff_ker`,
    `unique_min_constrained_dtraceLoss_iff_vec_ker`.
-/

public section

namespace Papers.arxiv_2302_00002

open scoped BigOperators Kronecker Matrix MatrixOrder

private lemma isSymm_of_posSemidef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : A.IsSymm :=
  (Matrix.conjTranspose_eq_transpose_of_trivial A).symm.trans hA.isHermitian.eq

/-- Off-diagonal `ℓ₁`-regularized square-root D-trace objective
`regDtraceObj Psi₁ Psi₂ lam Δ = dtraceLoss Psi₁ Psi₂ Δ + lam * offDiagL1Norm Δ`. -/
noncomputable def regDtraceObj {p : ℕ} (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (Δ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  dtraceLoss Psi₁ Psi₂ Δ + lam * offDiagL1Norm Δ

/-- Definitional formula for `regDtraceObj`. -/
theorem regDtraceObj_def {p : ℕ} (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (Δ : Matrix (Fin p) (Fin p) ℝ) :
    regDtraceObj Psi₁ Psi₂ lam Δ = dtraceLoss Psi₁ Psi₂ Δ + lam * offDiagL1Norm Δ := by
  rfl

/-- Convexity of `regDtraceObj Psi₁ Psi₂ lam` on `Set.univ` for `Ψ₁, Ψ₂ ≻= 0` and `0 ≤ lam`. -/
theorem convexOn_regDtraceObj {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (regDtraceObj Psi₁ Psi₂ lam) :=
  (convexOn_dtraceLoss hPsi₁ hPsi₂).add (convexOn_offDiagL1Norm.smul hlam)

/-- Equivalence between the matrix-operator nullspace `dtraceHessOp Psi₁ Psi₂ D = 0` and vector
membership `D.vec ∈ LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin` for symmetric `Ψ₁, Ψ₂`.
-/
theorem dtraceHessOp_eq_zero_iff_mem_ker {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsSymm) (hPsi₂ : Psi₂.IsSymm) (D : Matrix (Fin p) (Fin p) ℝ) :
    dtraceHessOp Psi₁ Psi₂ D = 0 ↔
      D.vec ∈ LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, dtraceHessMatrix_mulVec_vec hPsi₁ hPsi₂]
  constructor
  · intro h
    rw [h, Matrix.vec_zero]
  · intro h
    exact Matrix.vec_inj.mp (by simpa using h)

private lemma subgrad_ker_of_isMinOn_regDtraceObj {p : ℕ}
    {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ} (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef)
    {lam : ℝ} {ΔStar D : Matrix (Fin p) (Fin p) ℝ}
    (hmin : IsMinOn (regDtraceObj Psi₁ Psi₂ lam) Set.univ ΔStar)
    (hker : dtraceHessOp Psi₁ Psi₂ D = 0) :
    Matrix.frobInner D (Psi₁ - Psi₂) ≤
      lam * (offDiagL1Norm (ΔStar + D) - offDiagL1Norm ΔStar) := by
  have hsym₁ := isSymm_of_posSemidef hPsi₁
  have hsym₂ := isSymm_of_posSemidef hPsi₂
  have hle : regDtraceObj Psi₁ Psi₂ lam ΔStar ≤ regDtraceObj Psi₁ Psi₂ lam (ΔStar + D) :=
    hmin (Set.mem_univ _)
  have hadj : Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ ΔStar) D = 0 := by
    rw [frobInner_dtraceHessOp_comm hsym₁ hsym₂ ΔStar D, hker, Matrix.frobInner_zero_left]
  rw [regDtraceObj_def, regDtraceObj_def, dtraceLoss_add hsym₁ hsym₂ ΔStar D, hker,
    Matrix.frobInner_zero_left, mul_zero, add_zero, Matrix.frobInner_sub_left, hadj, zero_sub,
    Matrix.frobInner_comm (Psi₁ - Psi₂) D] at hle
  linarith

/-- Necessary and sufficient nullspace characterization of minimizer uniqueness for the penalized
square-root D-trace estimator: for `Ψ₁, Ψ₂ ≻= 0`, `0 ≤ lam`, and a global minimizer `ΔStar`,
`ΔStar` is the unique global minimizer of `regDtraceObj Psi₁ Psi₂ lam` on `Set.univ` if and only if
no nonzero `D` in the Hessian nullspace (`dtraceHessOp Psi₁ Psi₂ D = 0`) satisfies
`lam * (offDiagL1Norm (ΔStar + D) - offDiagL1Norm ΔStar) ≤ Matrix.frobInner D (Psi₁ - Psi₂)`. -/
theorem unique_min_regDtraceObj_iff_ker {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    {ΔStar : Matrix (Fin p) (Fin p) ℝ}
    (hmin : IsMinOn (regDtraceObj Psi₁ Psi₂ lam) Set.univ ΔStar) :
    (∀ Δ, regDtraceObj Psi₁ Psi₂ lam Δ ≤ regDtraceObj Psi₁ Psi₂ lam ΔStar → Δ = ΔStar) ↔
      ¬ ∃ D : Matrix (Fin p) (Fin p) ℝ,
        D ≠ 0 ∧ dtraceHessOp Psi₁ Psi₂ D = 0 ∧
          lam * (offDiagL1Norm (ΔStar + D) - offDiagL1Norm ΔStar) ≤
            Matrix.frobInner D (Psi₁ - Psi₂) := by
  have hsym₁ := isSymm_of_posSemidef hPsi₁
  have hsym₂ := isSymm_of_posSemidef hPsi₂
  constructor
  · intro huniq ⟨D, hD_ne, hker, hineq⟩
    have hadj : Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ ΔStar) D = 0 := by
      rw [frobInner_dtraceHessOp_comm hsym₁ hsym₂ ΔStar D, hker, Matrix.frobInner_zero_left]
    have hle : regDtraceObj Psi₁ Psi₂ lam (ΔStar + D) ≤ regDtraceObj Psi₁ Psi₂ lam ΔStar := by
      rw [regDtraceObj_def, regDtraceObj_def, dtraceLoss_add hsym₁ hsym₂ ΔStar D, hker,
        Matrix.frobInner_zero_left, mul_zero, add_zero, Matrix.frobInner_sub_left, hadj, zero_sub,
        Matrix.frobInner_comm (Psi₁ - Psi₂) D]
      linarith
    exact hD_ne (add_eq_left.mp (huniq (ΔStar + D) hle))
  · intro hno Δ hle
    by_contra hne
    set D : Matrix (Fin p) (Fin p) ℝ := Δ - ΔStar
    have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
    have hΔ_eq : ΔStar + D = Δ := add_sub_cancel ΔStar Δ
    have hmid_min : regDtraceObj Psi₁ Psi₂ lam ΔStar ≤
        regDtraceObj Psi₁ Psi₂ lam ((1 / 2 : ℝ) • ΔStar + (1 / 2 : ℝ) • Δ) :=
      hmin (Set.mem_univ _)
    have hmid_loss : dtraceLoss Psi₁ Psi₂ ((1 / 2 : ℝ) • ΔStar + (1 / 2 : ℝ) • Δ) =
        (1 / 2 : ℝ) * dtraceLoss Psi₁ Psi₂ ΔStar + (1 / 2 : ℝ) * dtraceLoss Psi₁ Psi₂ Δ -
          (1 / 8 : ℝ) *
            Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ (ΔStar - Δ)) (ΔStar - Δ) := by
      rw [dtraceLoss_convex_comb hsym₁ hsym₂ ΔStar Δ (by norm_num)]
      ring
    have hmid_pen : offDiagL1Norm ((1 / 2 : ℝ) • ΔStar + (1 / 2 : ℝ) • Δ) ≤
        (1 / 2 : ℝ) * offDiagL1Norm ΔStar + (1 / 2 : ℝ) * offDiagL1Norm Δ := by
      simpa [smul_eq_mul] using
        convexOn_offDiagL1Norm.2 (Set.mem_univ ΔStar) (Set.mem_univ Δ)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hquad_nonpos :
        Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ (ΔStar - Δ)) (ΔStar - Δ) ≤ 0 := by
      have hpen_mul : lam * offDiagL1Norm ((1 / 2 : ℝ) • ΔStar + (1 / 2 : ℝ) • Δ) ≤
          lam * ((1 / 2 : ℝ) * offDiagL1Norm ΔStar + (1 / 2 : ℝ) * offDiagL1Norm Δ) :=
        mul_le_mul_of_nonneg_left hmid_pen hlam
      have h1 : regDtraceObj Psi₁ Psi₂ lam ((1 / 2 : ℝ) • ΔStar + (1 / 2 : ℝ) • Δ) ≤
          (1 / 2 : ℝ) * regDtraceObj Psi₁ Psi₂ lam ΔStar +
            (1 / 2 : ℝ) * regDtraceObj Psi₁ Psi₂ lam Δ -
            (1 / 8 : ℝ) *
              Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ (ΔStar - Δ)) (ΔStar - Δ) := by
        simp only [regDtraceObj_def] at hle ⊢
        linarith
      linarith
    have hquad_zero :
        Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ (ΔStar - Δ)) (ΔStar - Δ) = 0 :=
      le_antisymm hquad_nonpos (frobInner_dtraceHessOp_self_nonneg hPsi₁ hPsi₂ _)
    have hker_neg : dtraceHessOp Psi₁ Psi₂ (ΔStar - Δ) = 0 :=
      (dtraceHessOp_eq_zero_iff_frobInner_eq_zero hPsi₁ hPsi₂ _).mpr hquad_zero
    have hker : dtraceHessOp Psi₁ Psi₂ D = 0 := by
      have hnegD : D = (-1 : ℝ) • (ΔStar - Δ) := by ext i j; simp [D]
      rw [hnegD, dtraceHessOp_smul, hker_neg, smul_zero]
    have hadj : Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ ΔStar) D = 0 := by
      rw [frobInner_dtraceHessOp_comm hsym₁ hsym₂ ΔStar D, hker, Matrix.frobInner_zero_left]
    have hineq : lam * (offDiagL1Norm (ΔStar + D) - offDiagL1Norm ΔStar) ≤
        Matrix.frobInner D (Psi₁ - Psi₂) := by
      rw [← hΔ_eq, regDtraceObj_def, regDtraceObj_def, dtraceLoss_add hsym₁ hsym₂ ΔStar D, hker,
        Matrix.frobInner_zero_left, mul_zero, add_zero, Matrix.frobInner_sub_left, hadj, zero_sub,
        Matrix.frobInner_comm (Psi₁ - Psi₂) D] at hle
      linarith
    exact hno ⟨D, hD_ne, hker, hineq⟩

/-- Column-vectorized form of `unique_min_regDtraceObj_iff_ker` expressed over
`d ∈ LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin` via
`(Matrix.vecLinearEquiv ℝ (Fin p) (Fin p)).symm d`. -/
theorem unique_min_regDtraceObj_iff_vec_ker {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    {ΔStar : Matrix (Fin p) (Fin p) ℝ}
    (hmin : IsMinOn (regDtraceObj Psi₁ Psi₂ lam) Set.univ ΔStar) :
    (∀ Δ, regDtraceObj Psi₁ Psi₂ lam Δ ≤ regDtraceObj Psi₁ Psi₂ lam ΔStar → Δ = ΔStar) ↔
      ¬ ∃ d : Fin p × Fin p → ℝ,
        d ∈ LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin ∧ d ≠ 0 ∧
          lam *
              (offDiagL1Norm (ΔStar + (Matrix.vecLinearEquiv ℝ (Fin p) (Fin p)).symm d) -
                offDiagL1Norm ΔStar) ≤
            d ⬝ᵥ (Psi₁ - Psi₂).vec := by
  have hsym₁ := isSymm_of_posSemidef hPsi₁
  have hsym₂ := isSymm_of_posSemidef hPsi₂
  rw [unique_min_regDtraceObj_iff_ker hPsi₁ hPsi₂ hlam hmin]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨D, hD_ne, hker, hineq⟩
    refine ⟨D.vec, (dtraceHessOp_eq_zero_iff_mem_ker hsym₁ hsym₂ D).mp hker,
      fun h ↦ hD_ne (Matrix.vec_inj.mp (by simpa using h)), ?_⟩
    simpa [Matrix.vecLinearEquiv_symm_vec, ← frobInner_eq_dotProduct_vec] using hineq
  · rintro ⟨d, hmem, hd_ne, hineq⟩
    set D := (Matrix.vecLinearEquiv ℝ (Fin p) (Fin p)).symm d
    have hD_vec : D.vec = d := by ext ⟨j, i⟩; simp [D]
    refine ⟨D, fun h ↦ hd_ne (by rw [← hD_vec, h, Matrix.vec_zero]),
      (dtraceHessOp_eq_zero_iff_mem_ker hsym₁ hsym₂ D).mpr (hD_vec.symm ▸ hmem), ?_⟩
    rwa [frobInner_eq_dotProduct_vec, hD_vec]

/-- When `Ψ₁, Ψ₂ ≻ 0` and `0 ≤ lam`, the Kronecker Hessian `dtraceHessMatrix Psi₁ Psi₂` has
trivial kernel, so any global minimizer `ΔStar` of `regDtraceObj Psi₁ Psi₂ lam` is unique. -/
theorem unique_min_regDtraceObj_of_posDef {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosDef) (hPsi₂ : Psi₂.PosDef) {lam : ℝ} (hlam : 0 ≤ lam)
    {ΔStar : Matrix (Fin p) (Fin p) ℝ}
    (hmin : IsMinOn (regDtraceObj Psi₁ Psi₂ lam) Set.univ ΔStar) :
    ∀ Δ, regDtraceObj Psi₁ Psi₂ lam Δ ≤ regDtraceObj Psi₁ Psi₂ lam ΔStar → Δ = ΔStar := by
  rw [unique_min_regDtraceObj_iff_ker hPsi₁.posSemidef hPsi₂.posSemidef hlam hmin]
  rintro ⟨D, hD_ne, hker, _⟩
  have hpos := frobInner_dtraceHessOp_self_pos hPsi₁ hPsi₂ hD_ne
  rw [hker, Matrix.frobInner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Diagonal nullspace obstruction: if the Hessian nullspace contains any nonzero diagonal matrix
`Matrix.diagonal d ≠ 0` (`dtraceHessOp Psi₁ Psi₂ (Matrix.diagonal d) = 0`), then no minimizer of
`regDtraceObj Psi₁ Psi₂ lam` is unique. -/
theorem not_unique_min_regDtraceObj_of_exists_diag_mem_ker {p : ℕ}
    {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ} (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef)
    (lam : ℝ) {d : Fin p → ℝ} (hd_ne : Matrix.diagonal d ≠ 0)
    (hd_ker : dtraceHessOp Psi₁ Psi₂ (Matrix.diagonal d) = 0)
    {ΔStar : Matrix (Fin p) (Fin p) ℝ}
    (hmin : IsMinOn (regDtraceObj Psi₁ Psi₂ lam) Set.univ ΔStar) :
    ∃ Δ : Matrix (Fin p) (Fin p) ℝ,
      Δ ≠ ΔStar ∧ regDtraceObj Psi₁ Psi₂ lam Δ ≤ regDtraceObj Psi₁ Psi₂ lam ΔStar := by
  have hsym₁ := isSymm_of_posSemidef hPsi₁
  have hsym₂ := isSymm_of_posSemidef hPsi₂
  set D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal d
  have hneg_ker : dtraceHessOp Psi₁ Psi₂ (-D) = 0 := by
    rw [← neg_one_smul ℝ D, dtraceHessOp_smul, hd_ker, smul_zero]
  have h1 := subgrad_ker_of_isMinOn_regDtraceObj hPsi₁ hPsi₂ hmin hd_ker
  have h2 := subgrad_ker_of_isMinOn_regDtraceObj hPsi₁ hPsi₂ hmin hneg_ker
  have hpen1 : offDiagL1Norm (ΔStar + D) = offDiagL1Norm ΔStar :=
    offDiagL1Norm_add_diagonal ΔStar d
  have hpen2 : offDiagL1Norm (ΔStar + -D) = offDiagL1Norm ΔStar := by
    have hnegD : -D = Matrix.diagonal (fun i ↦ -d i) := by
      ext i j; by_cases hij : i = j <;> simp [D, hij]
    rw [hnegD, offDiagL1Norm_add_diagonal]
  rw [hpen1, sub_self, mul_zero] at h1
  rw [hpen2, sub_self, mul_zero, Matrix.frobInner_neg_left] at h2
  have hlin : Matrix.frobInner D (Psi₁ - Psi₂) = 0 := le_antisymm h1 (by linarith)
  have hadj : Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ ΔStar) D = 0 := by
    rw [frobInner_dtraceHessOp_comm hsym₁ hsym₂ ΔStar D, hd_ker, Matrix.frobInner_zero_left]
  refine ⟨ΔStar + D, fun h ↦ hd_ne (add_eq_left.mp h), ?_⟩
  rw [regDtraceObj_def, regDtraceObj_def, dtraceLoss_add hsym₁ hsym₂ ΔStar D, hd_ker,
    Matrix.frobInner_zero_left, mul_zero, add_zero, Matrix.frobInner_sub_left, hadj, zero_sub,
    Matrix.frobInner_comm (Psi₁ - Psi₂) D, hlin, hpen1]
  simp

/-- Necessary and sufficient nullspace characterization of minimizer uniqueness for the
`offDiagL1Norm`-constrained D-trace problem: for `Ψ₁, Ψ₂ ≻= 0` and a feasible minimizer `ΔStar`
(`offDiagL1Norm ΔStar ≤ tau`) on `{Δ | offDiagL1Norm Δ ≤ tau}`, `ΔStar` is the unique constrained
minimizer if and only if no nonzero `D` with `dtraceHessOp Psi₁ Psi₂ D = 0` satisfies
`offDiagL1Norm (ΔStar + D) ≤ tau` and `0 ≤ Matrix.frobInner D (Psi₁ - Psi₂)`. -/
theorem unique_min_constrained_dtraceLoss_iff_ker {p : ℕ}
    {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ} (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef)
    (tau : ℝ) {ΔStar : Matrix (Fin p) (Fin p) ℝ} (hΔStar_tau : offDiagL1Norm ΔStar ≤ tau)
    (hmin : IsMinOn (dtraceLoss Psi₁ Psi₂) {Δ | offDiagL1Norm Δ ≤ tau} ΔStar) :
    (∀ Δ, offDiagL1Norm Δ ≤ tau →
        dtraceLoss Psi₁ Psi₂ Δ ≤ dtraceLoss Psi₁ Psi₂ ΔStar → Δ = ΔStar) ↔
      ¬ ∃ D : Matrix (Fin p) (Fin p) ℝ,
        D ≠ 0 ∧ dtraceHessOp Psi₁ Psi₂ D = 0 ∧
          offDiagL1Norm (ΔStar + D) ≤ tau ∧ 0 ≤ Matrix.frobInner D (Psi₁ - Psi₂) := by
  have hsym₁ := isSymm_of_posSemidef hPsi₁
  have hsym₂ := isSymm_of_posSemidef hPsi₂
  constructor
  · intro huniq ⟨D, hD_ne, hker, hfeas, hineq⟩
    have hadj : Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ ΔStar) D = 0 := by
      rw [frobInner_dtraceHessOp_comm hsym₁ hsym₂ ΔStar D, hker, Matrix.frobInner_zero_left]
    have hle : dtraceLoss Psi₁ Psi₂ (ΔStar + D) ≤ dtraceLoss Psi₁ Psi₂ ΔStar := by
      rw [dtraceLoss_add hsym₁ hsym₂ ΔStar D, hker, Matrix.frobInner_zero_left, mul_zero, add_zero,
        Matrix.frobInner_sub_left, hadj, zero_sub, Matrix.frobInner_comm (Psi₁ - Psi₂) D]
      linarith
    exact hD_ne (add_eq_left.mp (huniq (ΔStar + D) hfeas hle))
  · intro hno Δ hΔ_tau hle
    by_contra hne
    set D : Matrix (Fin p) (Fin p) ℝ := Δ - ΔStar
    have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
    have hΔ_eq : ΔStar + D = Δ := add_sub_cancel ΔStar Δ
    have hmid_tau : offDiagL1Norm ((1 / 2 : ℝ) • ΔStar + (1 / 2 : ℝ) • Δ) ≤ tau := by
      have hmid_pen : offDiagL1Norm ((1 / 2 : ℝ) • ΔStar + (1 / 2 : ℝ) • Δ) ≤
          (1 / 2 : ℝ) * offDiagL1Norm ΔStar + (1 / 2 : ℝ) * offDiagL1Norm Δ := by
        simpa [smul_eq_mul] using
          convexOn_offDiagL1Norm.2 (Set.mem_univ ΔStar) (Set.mem_univ Δ)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      linarith
    have hmid_min : dtraceLoss Psi₁ Psi₂ ΔStar ≤
        dtraceLoss Psi₁ Psi₂ ((1 / 2 : ℝ) • ΔStar + (1 / 2 : ℝ) • Δ) :=
      hmin hmid_tau
    have hmid_loss : dtraceLoss Psi₁ Psi₂ ((1 / 2 : ℝ) • ΔStar + (1 / 2 : ℝ) • Δ) =
        (1 / 2 : ℝ) * dtraceLoss Psi₁ Psi₂ ΔStar + (1 / 2 : ℝ) * dtraceLoss Psi₁ Psi₂ Δ -
          (1 / 8 : ℝ) *
            Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ (ΔStar - Δ)) (ΔStar - Δ) := by
      rw [dtraceLoss_convex_comb hsym₁ hsym₂ ΔStar Δ (by norm_num)]
      ring
    have hquad_nonpos :
        Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ (ΔStar - Δ)) (ΔStar - Δ) ≤ 0 := by
      linarith
    have hquad_zero :
        Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ (ΔStar - Δ)) (ΔStar - Δ) = 0 :=
      le_antisymm hquad_nonpos (frobInner_dtraceHessOp_self_nonneg hPsi₁ hPsi₂ _)
    have hker_neg : dtraceHessOp Psi₁ Psi₂ (ΔStar - Δ) = 0 :=
      (dtraceHessOp_eq_zero_iff_frobInner_eq_zero hPsi₁ hPsi₂ _).mpr hquad_zero
    have hker : dtraceHessOp Psi₁ Psi₂ D = 0 := by
      have hnegD : D = (-1 : ℝ) • (ΔStar - Δ) := by ext i j; simp [D]
      rw [hnegD, dtraceHessOp_smul, hker_neg, smul_zero]
    have hadj : Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ ΔStar) D = 0 := by
      rw [frobInner_dtraceHessOp_comm hsym₁ hsym₂ ΔStar D, hker, Matrix.frobInner_zero_left]
    have hineq : 0 ≤ Matrix.frobInner D (Psi₁ - Psi₂) := by
      rw [← hΔ_eq, dtraceLoss_add hsym₁ hsym₂ ΔStar D, hker, Matrix.frobInner_zero_left, mul_zero,
        add_zero, Matrix.frobInner_sub_left, hadj, zero_sub,
        Matrix.frobInner_comm (Psi₁ - Psi₂) D] at hle
      linarith
    exact hno ⟨D, hD_ne, hker, hΔ_eq.symm ▸ hΔ_tau, hineq⟩

/-- Column-vectorized form of `unique_min_constrained_dtraceLoss_iff_ker` expressed over
`d ∈ LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin` via
`(Matrix.vecLinearEquiv ℝ (Fin p) (Fin p)).symm d`. -/
theorem unique_min_constrained_dtraceLoss_iff_vec_ker {p : ℕ}
    {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ} (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef)
    (tau : ℝ) {ΔStar : Matrix (Fin p) (Fin p) ℝ} (hΔStar_tau : offDiagL1Norm ΔStar ≤ tau)
    (hmin : IsMinOn (dtraceLoss Psi₁ Psi₂) {Δ | offDiagL1Norm Δ ≤ tau} ΔStar) :
    (∀ Δ, offDiagL1Norm Δ ≤ tau →
        dtraceLoss Psi₁ Psi₂ Δ ≤ dtraceLoss Psi₁ Psi₂ ΔStar → Δ = ΔStar) ↔
      ¬ ∃ d : Fin p × Fin p → ℝ,
        d ∈ LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin ∧ d ≠ 0 ∧
          offDiagL1Norm (ΔStar + (Matrix.vecLinearEquiv ℝ (Fin p) (Fin p)).symm d) ≤ tau ∧
          0 ≤ d ⬝ᵥ (Psi₁ - Psi₂).vec := by
  have hsym₁ := isSymm_of_posSemidef hPsi₁
  have hsym₂ := isSymm_of_posSemidef hPsi₂
  rw [unique_min_constrained_dtraceLoss_iff_ker hPsi₁ hPsi₂ tau hΔStar_tau hmin]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨D, hD_ne, hker, hfeas, hineq⟩
    refine ⟨D.vec, (dtraceHessOp_eq_zero_iff_mem_ker hsym₁ hsym₂ D).mp hker,
      fun h ↦ hD_ne (Matrix.vec_inj.mp (by simpa using h)), ?_, ?_⟩
    · simpa [Matrix.vecLinearEquiv_symm_vec] using hfeas
    · simpa [← frobInner_eq_dotProduct_vec] using hineq
  · rintro ⟨d, hmem, hd_ne, hfeas, hineq⟩
    set D := (Matrix.vecLinearEquiv ℝ (Fin p) (Fin p)).symm d
    have hD_vec : D.vec = d := by ext ⟨j, i⟩; simp [D]
    refine ⟨D, fun h ↦ hd_ne (by rw [← hD_vec, h, Matrix.vec_zero]),
      (dtraceHessOp_eq_zero_iff_mem_ker hsym₁ hsym₂ D).mpr (hD_vec.symm ▸ hmem), hfeas, ?_⟩
    rwa [frobInner_eq_dotProduct_vec, hD_vec]

end Papers.arxiv_2302_00002
