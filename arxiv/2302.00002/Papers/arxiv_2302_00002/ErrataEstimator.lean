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

public import Papers.arxiv_2302_00002.Uniqueness

/-!
# Counterexamples for Laplacian and Nullspace Uniqueness Discrepancies (`arXiv:2302.00002v1`)

This module provides compiling Lean 4 counterexamples on genuine graph and positive semidefinite
matrix carriers satisfying all standing assumptions of Sections 2 and 3 of Anirudh Rayas,
Rajasekhar Anguluri, Jiajun Cheng, and Gautam Dasarathy, *"Differential Analysis for Networks
Obeying Conservation Laws"* (`arXiv:2302.00002v1`), corresponding to Items 1 and 2 of
`README.md#formalization-notes`.

## Main declarations

- **Section 2 unreduced Laplacian diagonal sign and lower summation index (line 248)**:
  `Papers.«arxiv-2302.00002».buggyUnreducedLaplacian`,
  `Papers.«arxiv-2302.00002».buggyUnreducedLaplacianSkipZero`,
  `Papers.«arxiv-2302.00002».unitTwoNodeWeights`,
  `Papers.«arxiv-2302.00002».buggyUnreducedLaplacian_not_posSemidef`,
  `Papers.«arxiv-2302.00002».buggyUnreducedLaplacianSkipZero_not_posSemidef`.
- **Section 3 nullspace uniqueness biconditional (`\label{lma: uniq soln}`, line 339)**:
  `Papers.«arxiv-2302.00002».buggyLemma1Exists`,
  `Papers.«arxiv-2302.00002».buggyLemma1Forall`,
  `Papers.«arxiv-2302.00002».lemma1_necessity_counterexample`,
  `Papers.«arxiv-2302.00002».lemma1_sufficiency_counterexample`,
  `Papers.«arxiv-2302.00002».lemma1_forall_vacuous_on_spd`.

## Source correspondence

- `Template.tex` (`arXiv:2302.00002v1`):
  - Section 2 (line 248): `buggyUnreducedLaplacian_not_posSemidef`,
    `buggyUnreducedLaplacianSkipZero_not_posSemidef`.
  - Section 3 (`\label{lma: uniq soln}`, line 339): `lemma1_necessity_counterexample`,
    `lemma1_sufficiency_counterexample`, `lemma1_forall_vacuous_on_spd`.
-/

public section

namespace Papers.arxiv_2302_00002

open scoped BigOperators Matrix MatrixOrder

private lemma sum_fin_one_add_one (f : Fin (1 + 1) → ℝ) :
    (∑ i : Fin (1 + 1), f i) = f 0 + f 1 :=
  Fin.sum_univ_two f

/-! ### 1. Unreduced Laplacian Diagonal Sign and Summation Index (Section 2, Line 248) -/

section UnreducedLaplacianErrata

/-- Unreduced Laplacian with negated diagonal `-∑ k ∈ Finset.univ.erase i, a i k` as written in
`Template.tex` line 248. -/
def buggyUnreducedLaplacian {p : ℕ} (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase i, a i k else -a i j

/-- Definitional formula for `buggyUnreducedLaplacian`. -/
theorem buggyUnreducedLaplacian_def {p : ℕ} (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    buggyUnreducedLaplacian a =
      Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase i, a i k else -a i j := by
  rfl

/-- Unreduced Laplacian omitting reference node `0` from the diagonal sum (`j = 1, i ≠ j`) as
written in `Template.tex` line 248. -/
def buggyUnreducedLaplacianSkipZero {p : ℕ} (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ k ∈ Finset.univ.erase i, (if k.val = 0 then 0 else a i k) else -a i j

/-- Definitional formula for `buggyUnreducedLaplacianSkipZero`. -/
theorem buggyUnreducedLaplacianSkipZero_def {p : ℕ}
    (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    buggyUnreducedLaplacianSkipZero a =
      Matrix.of fun i j ↦
        if i = j then ∑ k ∈ Finset.univ.erase i, (if k.val = 0 then 0 else a i k) else -a i j := by
  rfl

/-- Symmetric nonnegative unit weight matrix on the connected two-node graph `K₂` (`p = 1`). -/
def unitTwoNodeWeights : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional formula for `unitTwoNodeWeights`. -/
theorem unitTwoNodeWeights_def :
    unitTwoNodeWeights = Matrix.of fun i j ↦ if i = j then 0 else 1 := by
  rfl

/-- Symmetry of `unitTwoNodeWeights`. -/
theorem isSymm_unitTwoNodeWeights : unitTwoNodeWeights.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitTwoNodeWeights]

/-- Entrywise nonnegativity of `unitTwoNodeWeights`. -/
theorem nonneg_unitTwoNodeWeights : ∀ i j, 0 ≤ unitTwoNodeWeights i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [unitTwoNodeWeights]

/-- Exact edge-support match between `⊤ : SimpleGraph (Fin 2)` and `unitTwoNodeWeights`. -/
theorem adj_iff_unitTwoNodeWeights_ne_zero {u v : Fin 2} (huv : u ≠ v) :
    (⊤ : SimpleGraph (Fin 2)).Adj u v ↔ unitTwoNodeWeights u v ≠ 0 := by
  simp [unitTwoNodeWeights, huv]

/-- Counterexample for the negative diagonal sign in `Template.tex` line 248: on the connected
two-node unit-weight graph `K₂` satisfying all Section 2 standing assumptions,
`buggyUnreducedLaplacian unitTwoNodeWeights` fails positive semidefiniteness (`xᵀ L x = -4 < 0` at
`x = (1, 1)`), whereas `unreducedLaplacian unitTwoNodeWeights` is positive semidefinite. -/
theorem buggyUnreducedLaplacian_not_posSemidef :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      unitTwoNodeWeights.IsSymm ∧
      (∀ i j, 0 ≤ unitTwoNodeWeights i j) ∧
      (∀ u v, u ≠ v → ((⊤ : SimpleGraph (Fin 2)).Adj u v ↔ unitTwoNodeWeights u v ≠ 0)) ∧
      ¬ (buggyUnreducedLaplacian (p := 1) unitTwoNodeWeights).PosSemidef ∧
      (unreducedLaplacian (p := 1) unitTwoNodeWeights).PosSemidef := by
  refine ⟨SimpleGraph.connected_top, isSymm_unitTwoNodeWeights, nonneg_unitTwoNodeWeights,
    fun u v huv ↦ adj_iff_unitTwoNodeWeights_ne_zero huv, fun hpsd ↦ ?_,
    posSemidef_unreducedLaplacian isSymm_unitTwoNodeWeights nonneg_unitTwoNodeWeights⟩
  let x : Fin (1 + 1) → ℝ := fun _ ↦ 1
  have hnonneg := hpsd.dotProduct_mulVec_nonneg x
  have hval : star x ⬝ᵥ (buggyUnreducedLaplacian (p := 1) unitTwoNodeWeights *ᵥ x) = -4 := by
    rw [dotProduct]
    simp_rw [Matrix.mulVec, dotProduct, buggyUnreducedLaplacian, unitTwoNodeWeights,
      Matrix.of_apply, Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_fin_one_add_one,
      star_trivial, x]
    norm_num
  linarith

/-- Counterexample for starting the diagonal sum at `j = 1` in `Template.tex` line 248: on the
connected two-node unit-weight graph `K₂`, `buggyUnreducedLaplacianSkipZero unitTwoNodeWeights`
fails both positive semidefiniteness (`xᵀ L x = -3 < 0` at `x = (1, 2)`) and the conservation-law
kernel relation `L *ᵥ 1 = 0`. -/
theorem buggyUnreducedLaplacianSkipZero_not_posSemidef :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      unitTwoNodeWeights.IsSymm ∧
      (∀ i j, 0 ≤ unitTwoNodeWeights i j) ∧
      ¬ (buggyUnreducedLaplacianSkipZero (p := 1) unitTwoNodeWeights).PosSemidef ∧
      buggyUnreducedLaplacianSkipZero (p := 1) unitTwoNodeWeights *ᵥ (fun _ ↦ 1) ≠ 0 := by
  refine ⟨SimpleGraph.connected_top, isSymm_unitTwoNodeWeights, nonneg_unitTwoNodeWeights,
    fun hpsd ↦ ?_, fun hzero ↦ ?_⟩
  · let x : Fin (1 + 1) → ℝ := fun i ↦ if i.val = 0 then 1 else 2
    have hnonneg := hpsd.dotProduct_mulVec_nonneg x
    have hval :
        star x ⬝ᵥ (buggyUnreducedLaplacianSkipZero (p := 1) unitTwoNodeWeights *ᵥ x) = -3 := by
      rw [dotProduct]
      simp_rw [Matrix.mulVec, dotProduct, buggyUnreducedLaplacianSkipZero, unitTwoNodeWeights,
        Matrix.of_apply, Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_fin_one_add_one,
        star_trivial, x]
      norm_num
    linarith
  · have hrow1 :
        (buggyUnreducedLaplacianSkipZero (p := 1) unitTwoNodeWeights *ᵥ (fun _ ↦ 1)) 1 = 0 :=
      congrFun hzero 1
    have hval :
        (buggyUnreducedLaplacianSkipZero (p := 1) unitTwoNodeWeights *ᵥ (fun _ ↦ 1)) 1 = -1 := by
      simp_rw [Matrix.mulVec, dotProduct, buggyUnreducedLaplacianSkipZero, unitTwoNodeWeights,
        Matrix.of_apply, Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_fin_one_add_one]
      norm_num
    linarith

end UnreducedLaplacianErrata

/-! ### 2. Nullspace Uniqueness Biconditional (`\label{lma: uniq soln}`, Section 3, Line 339) -/

section Lemma1Errata

/-- Existential reading of the nullspace condition in `Template.tex` line 339: there exists
`d ∈ Ker(H) \ {0}` with `dᵀ vec(Ψ₁ - Ψ₂) ≤ 0` and `‖vec⁻¹(d)‖_{1,off} ≤ τ`. -/
noncomputable def buggyLemma1Exists {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (tau : ℝ) : Prop :=
  ∃ d : Fin p × Fin p → ℝ,
    d ∈ LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin ∧
      d ≠ 0 ∧ d ⬝ᵥ (Psi₁ - Psi₂).vec ≤ 0 ∧
      offDiagL1Norm ((Matrix.vecLinearEquiv ℝ (Fin p) (Fin p)).symm d) ≤ tau

/-- Definitional characterization of `buggyLemma1Exists`. -/
theorem buggyLemma1Exists_def {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (tau : ℝ) :
    buggyLemma1Exists Psi₁ Psi₂ tau ↔
      ∃ d : Fin p × Fin p → ℝ,
        d ∈ LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin ∧
          d ≠ 0 ∧ d ⬝ᵥ (Psi₁ - Psi₂).vec ≤ 0 ∧
          offDiagL1Norm ((Matrix.vecLinearEquiv ℝ (Fin p) (Fin p)).symm d) ≤ tau := by
  rfl

/-- Universal reading of the nullspace condition in `Template.tex` line 339: every
`d ∈ Ker(H) \ {0}` satisfies `dᵀ vec(Ψ₁ - Ψ₂) ≤ 0` and `‖vec⁻¹(d)‖_{1,off} ≤ τ`. -/
noncomputable def buggyLemma1Forall {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (tau : ℝ) : Prop :=
  ∀ d : Fin p × Fin p → ℝ,
    d ∈ LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin →
      d ≠ 0 →
      d ⬝ᵥ (Psi₁ - Psi₂).vec ≤ 0 ∧
        offDiagL1Norm ((Matrix.vecLinearEquiv ℝ (Fin p) (Fin p)).symm d) ≤ tau

/-- Definitional characterization of `buggyLemma1Forall`. -/
theorem buggyLemma1Forall_def {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (tau : ℝ) :
    buggyLemma1Forall Psi₁ Psi₂ tau ↔
      ∀ d : Fin p × Fin p → ℝ,
        d ∈ LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin →
          d ≠ 0 →
          d ⬝ᵥ (Psi₁ - Psi₂).vec ≤ 0 ∧
            offDiagL1Norm ((Matrix.vecLinearEquiv ℝ (Fin p) (Fin p)).symm d) ≤ tau := by
  rfl

private lemma dtraceLoss_rank1_id_eq (Δ : Matrix (Fin 2) (Fin 2) ℝ) :
    let Psi₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
    let Psi₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    dtraceLoss Psi₁ Psi₂ Δ =
      (1 / 4 : ℝ) * ((Δ 0 0 - Δ 1 0) ^ 2 + (Δ 0 1 - Δ 1 1) ^ 2 +
        (Δ 0 0 - Δ 0 1) ^ 2 + (Δ 1 0 - Δ 1 1) ^ 2) + (Δ 0 1 + Δ 1 0) := by
  intro Psi₁ Psi₂
  rw [dtraceLoss_def, Matrix.frobInner_eq_sum, Matrix.frobInner_eq_sum, Matrix.frobInner_eq_sum]
  simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    Psi₁, Psi₂, Matrix.of_apply]
  norm_num
  ring

private lemma frobInner_dtraceHessOp_rank1_id_eq (D : Matrix (Fin 2) (Fin 2) ℝ) :
    let Psi₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
    let Psi₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ D) D =
      (1 / 2 : ℝ) * ((D 0 0 - D 1 0) ^ 2 + (D 0 1 - D 1 1) ^ 2 +
        (D 0 0 - D 0 1) ^ 2 + (D 1 0 - D 1 1) ^ 2) := by
  intro Psi₁ Psi₂
  rw [dtraceHessOp_def, Matrix.frobInner_smul_left, Matrix.frobInner_add_left,
    Matrix.frobInner_eq_sum, Matrix.frobInner_eq_sum]
  simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply, Psi₁, Psi₂, Matrix.of_apply]
  norm_num
  ring

/-- Failure of necessity in `Template.tex` line 339 (`\label{lma: uniq soln}`): for positive
semidefinite `Ψ₁ = [[1, -1], [-1, 1]]` and positive definite `Ψ₂ = I₂`, `Δ* = 0` is the unique
global minimizer for both the penalized problem (`λ = 2`) and the constrained problem (`τ = 0`),
and `Ker(H)` is nontrivial (`dim Ker(H) = 1`), yet both `buggyLemma1Exists Ψ₁ Ψ₂ 0` and
`buggyLemma1Forall Ψ₁ Ψ₂ 0` fail. -/
theorem lemma1_necessity_counterexample :
    let Psi₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
    let Psi₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    Psi₁.PosSemidef ∧ Psi₂.PosDef ∧
      (∃ d ∈ LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin, d ≠ 0) ∧
      (IsMinOn (regDtraceObj Psi₁ Psi₂ 2) Set.univ 0 ∧
        ∀ Δ, regDtraceObj Psi₁ Psi₂ 2 Δ ≤ regDtraceObj Psi₁ Psi₂ 2 0 → Δ = 0) ∧
      (IsMinOn (dtraceLoss Psi₁ Psi₂) {Δ | offDiagL1Norm Δ ≤ 0} 0 ∧
        ∀ Δ, offDiagL1Norm Δ ≤ 0 →
          dtraceLoss Psi₁ Psi₂ Δ ≤ dtraceLoss Psi₁ Psi₂ 0 → Δ = 0) ∧
      ¬ buggyLemma1Exists Psi₁ Psi₂ 0 ∧
      ¬ buggyLemma1Forall Psi₁ Psi₂ 0 := by
  intro Psi₁ Psi₂
  have hPsi₁ : Psi₁.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Psi₁], fun x ↦ ?_⟩
    have hq : star x ⬝ᵥ (Psi₁ *ᵥ x) = (x 0 - x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Psi₁, Matrix.of_apply]
      norm_num
      ring
    rw [hq]
    exact sq_nonneg _
  have hPsi₂ : Psi₂.PosDef := Matrix.PosDef.one
  have hsym₁ : Psi₁.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Psi₁]
  have hsym₂ : Psi₂.IsSymm := Matrix.isSymm_one
  have offdiag_two : ∀ Δ : Matrix (Fin 2) (Fin 2) ℝ,
      offDiagL1Norm Δ = |Δ 0 1| + |Δ 1 0| := fun Δ ↦ by
    rw [offDiagL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  have hzero_reg : regDtraceObj Psi₁ Psi₂ 2 0 = 0 := by
    rw [regDtraceObj_def, dtraceLoss_rank1_id_eq, offDiagL1Norm_zero]
    norm_num
  have hzero_loss : dtraceLoss Psi₁ Psi₂ 0 = 0 := by
    rw [dtraceLoss_rank1_id_eq]
    norm_num
  have hD₀_ker : (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)).vec ∈
      LinearMap.ker (dtraceHessMatrix Psi₁ Psi₂).mulVecLin := by
    rw [← dtraceHessOp_eq_zero_iff_mem_ker hsym₁ hsym₂,
      dtraceHessOp_eq_zero_iff_frobInner_eq_zero hPsi₁ hPsi₂.posSemidef,
      frobInner_dtraceHessOp_rank1_id_eq]
    norm_num
  have hD₀_ne : (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)).vec ≠ 0 := by
    intro h
    have h0 := congrFun h (0, 0)
    simp at h0
  have hno_exists : ¬ buggyLemma1Exists Psi₁ Psi₂ 0 := by
    rintro ⟨d, hker, hd_ne, _, htau⟩
    set D : Matrix (Fin 2) (Fin 2) ℝ := (Matrix.vecLinearEquiv ℝ (Fin 2) (Fin 2)).symm d
    have hD_vec : D.vec = d := by ext ⟨j, i⟩; simp [D]
    rw [← hD_vec, ← dtraceHessOp_eq_zero_iff_mem_ker hsym₁ hsym₂,
      dtraceHessOp_eq_zero_iff_frobInner_eq_zero hPsi₁ hPsi₂.posSemidef,
      frobInner_dtraceHessOp_rank1_id_eq] at hker
    have h01 : D 0 0 = D 1 0 := by nlinarith
    have h02 : D 0 1 = D 1 1 := by nlinarith
    have h03 : D 0 0 = D 0 1 := by nlinarith
    have htau' : offDiagL1Norm D ≤ 0 := htau
    rw [offdiag_two, ← h03, ← h01] at htau'
    have hD00 : D 0 0 = 0 := by
      have habs : |D 0 0| ≤ 0 := by linarith
      exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
    have hD0 : D = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← h03, ← h01, ← h02, hD00]
    exact hd_ne (by rw [← hD_vec, hD0, Matrix.vec_zero])
  have hno_forall : ¬ buggyLemma1Forall Psi₁ Psi₂ 0 := by
    intro hfa
    exact hno_exists ⟨_, hD₀_ker, hD₀_ne, hfa _ hD₀_ker hD₀_ne⟩
  refine ⟨hPsi₁, hPsi₂, ⟨_, hD₀_ker, hD₀_ne⟩, ⟨fun Δ _ ↦ ?_, fun Δ hle ↦ ?_⟩,
    ⟨fun Δ htau ↦ ?_, fun Δ htau hle ↦ ?_⟩, hno_exists, hno_forall⟩
  · rw [Set.mem_ofPred_eq, hzero_reg, regDtraceObj_def, dtraceLoss_rank1_id_eq, offdiag_two]
    have hs1 : 0 ≤ (Δ 0 0 - Δ 1 0) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (Δ 0 1 - Δ 1 1) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ (Δ 0 0 - Δ 0 1) ^ 2 := sq_nonneg _
    have hs4 : 0 ≤ (Δ 1 0 - Δ 1 1) ^ 2 := sq_nonneg _
    have ha01 : 0 ≤ |Δ 0 1| := abs_nonneg _
    have ha10 : 0 ≤ |Δ 1 0| := abs_nonneg _
    have hb01 : -|Δ 0 1| ≤ Δ 0 1 := neg_abs_le _
    have hb10 : -|Δ 1 0| ≤ Δ 1 0 := neg_abs_le _
    linarith
  · rw [hzero_reg, regDtraceObj_def, dtraceLoss_rank1_id_eq, offdiag_two] at hle
    have hs1 : 0 ≤ (Δ 0 0 - Δ 1 0) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (Δ 0 1 - Δ 1 1) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ (Δ 0 0 - Δ 0 1) ^ 2 := sq_nonneg _
    have hs4 : 0 ≤ (Δ 1 0 - Δ 1 1) ^ 2 := sq_nonneg _
    have ha01 : 0 ≤ |Δ 0 1| := abs_nonneg _
    have ha10 : 0 ≤ |Δ 1 0| := abs_nonneg _
    have hb01 : -|Δ 0 1| ≤ Δ 0 1 := neg_abs_le _
    have hb10 : -|Δ 1 0| ≤ Δ 1 0 := neg_abs_le _
    have habs01 : |Δ 0 1| ≤ 0 := by linarith
    have hΔ01 : Δ 0 1 = 0 := abs_eq_zero.mp (le_antisymm habs01 ha01)
    have habs10 : |Δ 1 0| ≤ 0 := by linarith
    have hΔ10 : Δ 1 0 = 0 := abs_eq_zero.mp (le_antisymm habs10 ha10)
    have hsq3 : (Δ 0 0 - Δ 0 1) ^ 2 ≤ 0 := by linarith
    have hsq4 : (Δ 1 0 - Δ 1 1) ^ 2 ≤ 0 := by linarith
    have hΔ00 : Δ 0 0 = 0 := by
      have hsub : Δ 0 0 - Δ 0 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq3 hs3)
      linarith
    have hΔ11 : Δ 1 1 = 0 := by
      have hsub : Δ 1 0 - Δ 1 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq4 hs4)
      linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hΔ00, hΔ01, hΔ10, hΔ11]
  · rw [Set.mem_ofPred_eq] at htau ⊢
    rw [offdiag_two] at htau
    have hΔ01 : Δ 0 1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (Δ 1 0)])
      (abs_nonneg _))
    have hΔ10 : Δ 1 0 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (Δ 0 1)])
      (abs_nonneg _))
    rw [hzero_loss, dtraceLoss_rank1_id_eq, hΔ01, hΔ10]
    have hs1 : 0 ≤ (Δ 0 0 - 0) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (0 - Δ 1 1) ^ 2 := sq_nonneg _
    linarith
  · rw [offdiag_two] at htau
    have hΔ01 : Δ 0 1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (Δ 1 0)])
      (abs_nonneg _))
    have hΔ10 : Δ 1 0 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (Δ 0 1)])
      (abs_nonneg _))
    rw [hzero_loss, dtraceLoss_rank1_id_eq, hΔ01, hΔ10] at hle
    have hs1 : 0 ≤ (Δ 0 0 - 0) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (0 - Δ 1 1) ^ 2 := sq_nonneg _
    have hsq1 : (Δ 0 0 - 0) ^ 2 ≤ 0 := by linarith
    have hsq2 : (0 - Δ 1 1) ^ 2 ≤ 0 := by linarith
    have hΔ00 : Δ 0 0 = 0 := by
      have hsub : Δ 0 0 - 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq1 hs1)
      linarith
    have hΔ11 : Δ 1 1 = 0 := by
      have hsub : 0 - Δ 1 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq2 hs2)
      linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hΔ00, hΔ01, hΔ10, hΔ11]

/-- Failure of sufficiency in `Template.tex` line 339 (`\label{lma: uniq soln}`): for the nonzero
positive semidefinite matrix `Ψ₁ = Ψ₂ = diag(1, 0)`, `buggyLemma1Exists Ψ₁ Ψ₂ τ` holds for every
`τ ≥ 0`, yet both `0` and `D₀ = diag(0, 1) ≠ 0` are global minimizers of `\eqref{eq: convex
estimator}` and of the constrained D-trace problem. -/
theorem lemma1_sufficiency_counterexample {tau : ℝ} (htau : 0 ≤ tau) :
    let Psi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let D₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    Psi.PosSemidef ∧ Psi ≠ 0 ∧ buggyLemma1Exists Psi Psi tau ∧
      D₀ ≠ 0 ∧
      IsMinOn (regDtraceObj Psi Psi 1) Set.univ 0 ∧
      IsMinOn (regDtraceObj Psi Psi 1) Set.univ D₀ ∧
      IsMinOn (dtraceLoss Psi Psi) {Δ | offDiagL1Norm Δ ≤ tau} 0 ∧
      IsMinOn (dtraceLoss Psi Psi) {Δ | offDiagL1Norm Δ ≤ tau} D₀ := by
  intro Psi D₀
  have hPsi : Psi.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hPsi_ne : Psi ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [Psi] at h0
  have hsym : Psi.IsSymm := Matrix.isSymm_diagonal _
  have hD₀_ne : D₀ ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrFun h 1) 1
    simp [D₀] at h1
  have hD₀_ker : dtraceHessOp Psi Psi D₀ = 0 := by
    rw [dtraceHessOp_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Psi, D₀]
  have hD₀_mem : D₀.vec ∈ LinearMap.ker (dtraceHessMatrix Psi Psi).mulVecLin :=
    (dtraceHessOp_eq_zero_iff_mem_ker hsym hsym D₀).mp hD₀_ker
  have hD₀_vec_ne : D₀.vec ≠ 0 := fun h ↦ hD₀_ne (Matrix.vec_inj.mp (by simpa using h))
  have hbug : buggyLemma1Exists Psi Psi tau := by
    refine ⟨D₀.vec, hD₀_mem, hD₀_vec_ne, ?_, ?_⟩
    · simp [sub_self]
    · simpa [D₀, Matrix.vecLinearEquiv_symm_vec] using htau
  have hloss_eq : ∀ Δ : Matrix (Fin 2) (Fin 2) ℝ,
      dtraceLoss Psi Psi Δ = (1 / 2 : ℝ) * (Δ 0 0) ^ 2 := fun Δ ↦ by
    rw [dtraceLoss_def, Matrix.frobInner_eq_sum, Matrix.frobInner_eq_sum]
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, Psi, Matrix.diagonal_apply]
    norm_num
    ring
  have hloss_zero : dtraceLoss Psi Psi 0 = 0 := by rw [hloss_eq]; norm_num
  have hloss_D₀ : dtraceLoss Psi Psi D₀ = 0 := by rw [hloss_eq]; simp [D₀]
  refine ⟨hPsi, hPsi_ne, hbug, hD₀_ne, fun Δ _ ↦ ?_, fun Δ _ ↦ ?_,
    fun Δ _ ↦ ?_, fun Δ _ ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, regDtraceObj_def, regDtraceObj_def, hloss_zero, offDiagL1Norm_zero,
      hloss_eq]
    have hs : 0 ≤ (Δ 0 0) ^ 2 := sq_nonneg _
    have ho : 0 ≤ offDiagL1Norm Δ := offDiagL1Norm_nonneg Δ
    linarith
  · rw [Set.mem_ofPred_eq, regDtraceObj_def, regDtraceObj_def, hloss_D₀, offDiagL1Norm_diagonal,
      hloss_eq]
    have hs : 0 ≤ (Δ 0 0) ^ 2 := sq_nonneg _
    have ho : 0 ≤ offDiagL1Norm Δ := offDiagL1Norm_nonneg Δ
    linarith
  · rw [Set.mem_ofPred_eq, hloss_zero, hloss_eq]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  · rw [Set.mem_ofPred_eq, hloss_D₀, hloss_eq]
    exact mul_nonneg (by norm_num) (sq_nonneg _)

/-- Vacuity of the universal reading `buggyLemma1Forall` on positive definite inputs: for
`Ψ₁ = Ψ₂ = I₂ ≻ 0`, `Ker(H) = {0}`, so `buggyLemma1Forall Ψ₁ Ψ₂ (-1)` holds vacuously even for
infeasible `τ = -1 < 0`. -/
theorem lemma1_forall_vacuous_on_spd :
    let Psi : Matrix (Fin 2) (Fin 2) ℝ := 1
    Psi.PosDef ∧ buggyLemma1Forall Psi Psi (-1) ∧ ¬ buggyLemma1Exists Psi Psi (-1) := by
  intro Psi
  have hPsi : Psi.PosDef := Matrix.PosDef.one
  have hH : (dtraceHessMatrix Psi Psi).PosDef := posDef_dtraceHessMatrix hPsi hPsi
  have hker0 : ∀ d : Fin 2 × Fin 2 → ℝ,
      d ∈ LinearMap.ker (dtraceHessMatrix Psi Psi).mulVecLin → d = 0 := fun d hd ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hd
    by_contra hne
    have hpos := hH.dotProduct_mulVec_pos hne
    rw [hd, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hPsi, ?_, ?_⟩
  · intro d hd hne
    exact absurd (hker0 d hd) hne
  · rintro ⟨d, hd, hne, _⟩
    exact hne (hker0 d hd)

end Lemma1Errata

end Papers.arxiv_2302_00002
