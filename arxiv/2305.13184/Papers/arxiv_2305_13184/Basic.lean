module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Mezzadri and Henry Taylor, "A matrix model of a non-Hermitian beta-ensemble",
arXiv:2305.13184 (v2, published in Random Matrices: Th. Appl. 14(1), 2450027, 2025;
DOI: 10.1142/S2010326324500278), https://arxiv.org/abs/2305.13184. Original paper copyright (c)
2023-2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Complex Tridiagonal Matrices for a Non-Hermitian $\beta$-Ensemble

Foundational formalization of the complex tridiagonal matrix models, diagonal similarity
reduction, Frobenius norm identity, leading principal characteristic polynomials, Krylov
minimal-norm monic polynomials (Proposition 3.2), and Appendix A (multiplicity bounds and the
$2 \times 2$ defective counterexample) from Francesco Mezzadri and Henry Taylor,
*A matrix model of a non-Hermitian $\beta$-ensemble* (`arXiv:2305.13184v2`,
`betaEnsembles_revised.tex`).

## Main declarations

- **Tridiagonal matrices and Frobenius norm** (`Section 1–2, 4`):
  - `Papers.«arxiv-2305.13184».genTridiagMat`, `Papers.«arxiv-2305.13184».genTridiagMat_def`,
    `Papers.«arxiv-2305.13184».tridiagMat`, `Papers.«arxiv-2305.13184».tridiagMat_def`,
    `Papers.«arxiv-2305.13184».frobeniusNormSq_tridiagMat`.
- **Diagonal similarity reduction** (`Section 2`, `\label{eq:gen_trid}`):
  - `Papers.«arxiv-2305.13184».similarityDiag`, `Papers.«arxiv-2305.13184».similarityDiag_def`,
    `Papers.«arxiv-2305.13184».isUnit_det_similarityDiag`,
    `Papers.«arxiv-2305.13184».similarityDiag_mul_genTridiagMat`,
    `Papers.«arxiv-2305.13184».similarityDiag_conj_genTridiagMat`,
    `Papers.«arxiv-2305.13184».charpoly_genTridiagMat_eq_tridiagMat`.
- **Leading principal submatrices and characteristic polynomials** (`Section 3`, `\label{cp_sm}`):
  - `Papers.«arxiv-2305.13184».leadingPrincipalSubmat`,
    `Papers.«arxiv-2305.13184».leadingPrincipalSubmat_def`,
    `Papers.«arxiv-2305.13184».leadingCharpoly`, `Papers.«arxiv-2305.13184».leadingCharpoly_def`,
    `Papers.«arxiv-2305.13184».leadingCharpoly_zero`,
    `Papers.«arxiv-2305.13184».leadingCharpoly_full`,
    `Papers.«arxiv-2305.13184».leadingCharpoly_monic`,
    `Papers.«arxiv-2305.13184».leadingCharpoly_natDegree`,
    `Papers.«arxiv-2305.13184».leadingCharpoly_transpose`.
- **Krylov triangularity and minimal-norm monic polynomials** (`Section 3`, `\label{prop}`):
  - `Papers.«arxiv-2305.13184».pow_mulVec_single_zero_eq_zero`,
    `Papers.«arxiv-2305.13184».pow_mulVec_single_zero_diag`,
    `Papers.«arxiv-2305.13184».vecMul_single_zero_pow_eq_zero`,
    `Papers.«arxiv-2305.13184».vecMul_single_zero_pow_diag`,
    `Papers.«arxiv-2305.13184».leading_eval_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».aeval_leadingCharpoly_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».norm_aeval_leadingCharpoly_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».norm_subdiagProd_le_norm_aeval_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».isLeast_norm_aeval_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».sInf_norm_aeval_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».vecMul_single_zero_aeval_leadingCharpoly`,
    `Papers.«arxiv-2305.13184».norm_vecMul_single_zero_aeval_leadingCharpoly`,
    `Papers.«arxiv-2305.13184».norm_superdiagProd_le_norm_vecMul_single_zero_aeval`,
    `Papers.«arxiv-2305.13184».isLeast_norm_vecMul_single_zero_aeval`,
    `Papers.«arxiv-2305.13184».sInf_norm_vecMul_single_zero_aeval`.
- **Appendix A: eigenvalue multiplicity and defective $2 \times 2$ example**
  (`\label{multiplicity}`):
  - `Papers.«arxiv-2305.13184».counterexample_entries`,
    `Papers.«arxiv-2305.13184».counterexample_subdiag_ne_zero`,
    `Papers.«arxiv-2305.13184».charpoly_counterexample`,
    `Papers.«arxiv-2305.13184».linearIndependent_pow_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».minpoly_tridiagMat_eq_charpoly`,
    `Papers.«arxiv-2305.13184».geometric_multiplicity_genTridiagMat_le_one`,
    `Papers.«arxiv-2305.13184».geometric_multiplicity_tridiagMat_le_one`.

## Source correspondence

- `betaEnsembles_revised.tex`:
  - Eq. (1.2) -> `Papers.«arxiv-2305.13184».tridiagMat`.
  - Eq. (2.1) -> `Papers.«arxiv-2305.13184».genTridiagMat`,
    `Papers.«arxiv-2305.13184».similarityDiag`,
    `Papers.«arxiv-2305.13184».similarityDiag_conj_genTridiagMat`,
    `Papers.«arxiv-2305.13184».charpoly_genTridiagMat_eq_tridiagMat`.
  - Sec. 4 Frobenius norm identity ->
    `Papers.«arxiv-2305.13184».frobeniusNormSq_tridiagMat`.
  - Eq. (3.1) ->
    `Papers.«arxiv-2305.13184».leadingPrincipalSubmat`, `Papers.«arxiv-2305.13184».leadingCharpoly`,
    `Papers.«arxiv-2305.13184».leadingCharpoly_zero`,
    `Papers.«arxiv-2305.13184».leadingCharpoly_full`.
  - Proposition 3.2 ->
    `Papers.«arxiv-2305.13184».pow_mulVec_single_zero_eq_zero`,
    `Papers.«arxiv-2305.13184».pow_mulVec_single_zero_diag`,
    `Papers.«arxiv-2305.13184».vecMul_single_zero_pow_eq_zero`,
    `Papers.«arxiv-2305.13184».vecMul_single_zero_pow_diag`,
    `Papers.«arxiv-2305.13184».leading_eval_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».aeval_leadingCharpoly_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».norm_aeval_leadingCharpoly_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».norm_subdiagProd_le_norm_aeval_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».isLeast_norm_aeval_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».sInf_norm_aeval_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».vecMul_single_zero_aeval_leadingCharpoly`,
    `Papers.«arxiv-2305.13184».norm_vecMul_single_zero_aeval_leadingCharpoly`,
    `Papers.«arxiv-2305.13184».norm_superdiagProd_le_norm_vecMul_single_zero_aeval`,
    `Papers.«arxiv-2305.13184».isLeast_norm_vecMul_single_zero_aeval`,
    `Papers.«arxiv-2305.13184».sInf_norm_vecMul_single_zero_aeval`.
  - Appendix A ->
    `Papers.«arxiv-2305.13184».counterexample_entries`,
    `Papers.«arxiv-2305.13184».counterexample_subdiag_ne_zero`,
    `Papers.«arxiv-2305.13184».charpoly_counterexample`,
    `Papers.«arxiv-2305.13184».linearIndependent_pow_mulVec_single_zero`,
    `Papers.«arxiv-2305.13184».minpoly_tridiagMat_eq_charpoly`,
    `Papers.«arxiv-2305.13184».geometric_multiplicity_genTridiagMat_le_one`,
    `Papers.«arxiv-2305.13184».geometric_multiplicity_tridiagMat_le_one`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13184

open Matrix

open scoped Matrix Matrix.Norms.Frobenius

/-! ### General and normalized complex tridiagonal matrices -/

/-- The general `(m + 1) × (m + 1)` complex tridiagonal matrix with diagonal `(a_n, ..., a_1)`
(where `a : Fin (m + 1) → ℂ` stores `(a_1, ..., a_n)`), subdiagonal `(b_{n-1}, ..., b_1)`, and
superdiagonal `(c_{n-1}, ..., c_1)`. -/
def genTridiagMat {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j ↦
    if i = j then a i.rev
    else if _ : i.1 + 1 = j.1 then c ⟨m - 1 - i.1, by omega⟩
    else if _ : j.1 + 1 = i.1 then b ⟨m - 1 - j.1, by omega⟩
    else 0

/-- Definitional entry formula for `genTridiagMat`. -/
theorem genTridiagMat_def {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (i j : Fin (m + 1)) :
    genTridiagMat a b c i j =
      if i = j then a i.rev
      else if _ : i.1 + 1 = j.1 then c ⟨m - 1 - i.1, by omega⟩
      else if _ : j.1 + 1 = i.1 then b ⟨m - 1 - j.1, by omega⟩
      else 0 := rfl

@[simp]
theorem genTridiagMat_diag {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ) (i : Fin (m + 1)) :
    genTridiagMat a b c i i = a i.rev := by
  simp [genTridiagMat_def]

@[simp]
theorem genTridiagMat_superdiag {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    {i j : Fin (m + 1)} (h : i.1 + 1 = j.1) :
    genTridiagMat a b c i j = c ⟨m - 1 - i.1, by omega⟩ := by
  have hne : i ≠ j := by intro heq; subst heq; omega
  simp [genTridiagMat_def, hne, h]

@[simp]
theorem genTridiagMat_subdiag {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    {i j : Fin (m + 1)} (h : j.1 + 1 = i.1) :
    genTridiagMat a b c i j = b ⟨m - 1 - j.1, by omega⟩ := by
  have hne : i ≠ j := by intro heq; subst heq; omega
  have hnsup : i.1 + 1 ≠ j.1 := by omega
  simp [genTridiagMat_def, hne, hnsup, h]

@[simp]
theorem genTridiagMat_apply_eq_zero {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    {i j : Fin (m + 1)} (h1 : i ≠ j) (h2 : i.1 + 1 ≠ j.1) (h3 : j.1 + 1 ≠ i.1) :
    genTridiagMat a b c i j = 0 := by
  simp [genTridiagMat_def, h1, h2, h3]

@[simp]
theorem genTridiagMat_transpose {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ) :
    (genTridiagMat a b c)ᵀ = genTridiagMat a c b := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i.1 + 1 = j.1
    · have h2' : i.1 + 1 = j.1 := h2
      rw [genTridiagMat_subdiag a b c h2', genTridiagMat_superdiag a c b h2']
    · by_cases h3 : j.1 + 1 = i.1
      · rw [genTridiagMat_superdiag a b c h3, genTridiagMat_subdiag a c b h3]
      · have hne : j ≠ i := fun h ↦ h1 h.symm
        rw [genTridiagMat_apply_eq_zero a b c hne h3 h2,
          genTridiagMat_apply_eq_zero a c b h1 h2 h3]

/-- The normalized complex tridiagonal matrix with superdiagonal entries equal to `1`. -/
def tridiagMat {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  genTridiagMat a b (fun _ ↦ 1)

/-- Definitional relation between `tridiagMat` and `genTridiagMat`. -/
theorem tridiagMat_def {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ) :
    tridiagMat a b = genTridiagMat a b (fun _ ↦ 1) := rfl

@[simp]
theorem tridiagMat_diag {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ) (i : Fin (m + 1)) :
    tridiagMat a b i i = a i.rev := by
  rw [tridiagMat_def, genTridiagMat_diag]

@[simp]
theorem tridiagMat_superdiag {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {i j : Fin (m + 1)} (h : i.1 + 1 = j.1) :
    tridiagMat a b i j = 1 := by
  rw [tridiagMat_def, genTridiagMat_superdiag _ _ _ h]

@[simp]
theorem tridiagMat_subdiag {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {i j : Fin (m + 1)} (h : j.1 + 1 = i.1) :
    tridiagMat a b i j = b ⟨m - 1 - j.1, by omega⟩ := by
  rw [tridiagMat_def, genTridiagMat_subdiag _ _ _ h]

@[simp]
theorem tridiagMat_apply_eq_zero {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {i j : Fin (m + 1)} (h1 : i ≠ j) (h2 : i.1 + 1 ≠ j.1) (h3 : j.1 + 1 ≠ i.1) :
    tridiagMat a b i j = 0 := by
  rw [tridiagMat_def, genTridiagMat_apply_eq_zero _ _ _ h1 h2 h3]

/-- Squared Frobenius norm of `tridiagMat a b`: equals `∑ |a_j|^2 + ∑ |b_j|^2 + m`. -/
theorem frobeniusNormSq_tridiagMat {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ) :
    ‖tridiagMat a b‖ ^ 2 =
      (∑ j : Fin (m + 1), ‖a j‖ ^ 2) + (∑ j : Fin m, ‖b j‖ ^ 2) + m := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
  simp only [Real.rpow_two]
  have hsplit : ∀ i j : Fin (m + 1),
      ‖tridiagMat a b i j‖ ^ 2 =
        (if i = j then ‖a i.rev‖ ^ 2 else 0) +
        (if i.1 + 1 = j.1 then (1 : ℝ) else 0) +
        (if h : j.1 + 1 = i.1 then ‖b ⟨m - 1 - j.1, by omega⟩‖ ^ 2 else 0) := by
    intro i j
    by_cases h1 : i = j
    · subst h1; simp
    · by_cases h2 : i.1 + 1 = j.1
      · have h3 : j.1 + 1 ≠ i.1 := by omega
        simp [h1, h2, h3]
      · by_cases h3 : j.1 + 1 = i.1
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i = j then ‖a i.rev‖ ^ 2 else (0 : ℝ)) =
        ∑ j : Fin (m + 1), ‖a j‖ ^ 2 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Equiv.sum_comp Fin.revPerm (fun j : Fin (m + 1) ↦ ‖a j‖ ^ 2)
  have hsup :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i.1 + 1 = j.1 then (1 : ℝ) else 0) = m := by
    have hrow : ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 1), if i.1 + 1 = j.1 then (1 : ℝ) else 0) =
          if i.1 < m then 1 else 0 := by
      intro i
      by_cases hi : i.1 < m
      · have hex : ∃ j : Fin (m + 1), i.1 + 1 = j.1 := ⟨⟨i.1 + 1, by omega⟩, rfl⟩
        rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
        · simp [hi]
        · intro j _ hne
          have hne_val : i.1 + 1 ≠ j.1 := fun heq ↦ hne (Fin.ext heq.symm)
          simp [hne_val]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · have hno : ∀ j : Fin (m + 1), i.1 + 1 ≠ j.1 := fun j ↦ by omega
        simp [hi, hno]
    simp_rw [hrow, Fin.sum_univ_castSucc]
    simp
  have hsub :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if h : j.1 + 1 = i.1 then ‖b ⟨m - 1 - j.1, by omega⟩‖ ^ 2 else (0 : ℝ)) =
        ∑ j : Fin m, ‖b j‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin (m + 1),
        (∑ i : Fin (m + 1),
            if h : j.1 + 1 = i.1 then ‖b ⟨m - 1 - j.1, by omega⟩‖ ^ 2 else (0 : ℝ)) =
          if hj : j.1 < m then ‖b ⟨m - 1 - j.1, by omega⟩‖ ^ 2 else 0 := by
      intro j
      by_cases hj : j.1 < m
      · rw [Finset.sum_eq_single ⟨j.1 + 1, by omega⟩]
        · simp [hj]
        · intro i _ hne
          have hne_val : j.1 + 1 ≠ i.1 := fun heq ↦ hne (Fin.ext heq.symm)
          simp [hne_val]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · have hno : ∀ i : Fin (m + 1), j.1 + 1 ≠ i.1 := fun i ↦ by omega
        simp [hj, hno]
    simp_rw [hcol, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_self_iff_false,
      dite_false, add_zero]
    have hrev : (fun j : Fin m ↦ ‖b ⟨m - 1 - j.1, by omega⟩‖ ^ 2) =
        fun j : Fin m ↦ ‖b j.rev‖ ^ 2 := funext fun j ↦ by
      have hj : (⟨m - 1 - j.1, by omega⟩ : Fin m) = j.rev :=
        Fin.ext (by simp [Fin.val_rev]; omega)
      rw [hj]
    rw [hrev]
    exact Equiv.sum_comp Fin.revPerm (fun j : Fin m ↦ ‖b j‖ ^ 2)
  rw [hdiag, hsup, hsub, add_right_comm]

/-! ### Diagonal similarity reduction -/

/-- The diagonal similarity matrix `C = diag(1, c_{n-1}, c_{n-1} c_{n-2}, ..., c_{n-1} ... c_1)`
used to normalize the superdiagonal of `genTridiagMat a b c` to `1`. -/
def similarityDiag {m : ℕ} (c : Fin m → ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.diagonal fun i ↦ ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - i.1 ≤ k.1), c k

/-- Definitional expression for `similarityDiag`. -/
theorem similarityDiag_def {m : ℕ} (c : Fin m → ℂ) :
    similarityDiag c =
      Matrix.diagonal fun i ↦
        ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - i.1 ≤ k.1), c k := rfl

@[simp]
theorem similarityDiag_diag {m : ℕ} (c : Fin m → ℂ) (i : Fin (m + 1)) :
    similarityDiag c i i =
      ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - i.1 ≤ k.1), c k := by
  simp [similarityDiag_def]

@[simp]
theorem similarityDiag_apply_ne {m : ℕ} (c : Fin m → ℂ) {i j : Fin (m + 1)} (h : i ≠ j) :
    similarityDiag c i j = 0 := by
  simp [similarityDiag_def, h]

private lemma similarityDiag_step {m : ℕ} (c : Fin m → ℂ) {i j : Fin (m + 1)}
    (h : i.1 + 1 = j.1) :
    similarityDiag c j j = c ⟨m - 1 - i.1, by omega⟩ * similarityDiag c i i := by
  let k₀ : Fin m := ⟨m - 1 - i.1, by omega⟩
  let si := Finset.univ.filter (fun k : Fin m ↦ m - i.1 ≤ k.1)
  let sj := Finset.univ.filter (fun k : Fin m ↦ m - j.1 ≤ k.1)
  have hk₀_not_mem : k₀ ∉ si := by
    simp only [si, Finset.mem_filter, Finset.mem_univ, true_and, k₀]
    omega
  have hsj_eq : sj = insert k₀ si := by
    ext k
    simp only [sj, si, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, k₀]
    rw [Fin.ext_iff]
    dsimp only
    omega
  simp only [similarityDiag_diag]
  change ∏ k ∈ sj, c k = c k₀ * ∏ k ∈ si, c k
  rw [hsj_eq, Finset.prod_insert hk₀_not_mem]

/-- When all superdiagonal entries `c j` are nonzero, `similarityDiag c` has unit determinant. -/
theorem isUnit_det_similarityDiag {m : ℕ} {c : Fin m → ℂ} (hc : ∀ j, c j ≠ 0) :
    IsUnit (similarityDiag c).det := by
  rw [similarityDiag_def, Matrix.det_diagonal]
  rw [isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro k _
  exact hc k

/-- Intertwining identity `C * T̃ = T * C` (holding without nonvanishing hypotheses on `c`). -/
theorem similarityDiag_mul_genTridiagMat {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ) :
    similarityDiag c * genTridiagMat a b c =
      tridiagMat a (fun j ↦ c j * b j) * similarityDiag c := by
  ext i j
  rw [similarityDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h1 : i = j
  · subst h1; simp [mul_comm]
  · by_cases h2 : i.1 + 1 = j.1
    · rw [genTridiagMat_superdiag a b c h2, tridiagMat_superdiag a _ h2, one_mul]
      simpa [similarityDiag_diag, mul_comm] using (similarityDiag_step c h2).symm
    · by_cases h3 : j.1 + 1 = i.1
      · rw [genTridiagMat_subdiag a b c h3, tridiagMat_subdiag a _ h3]
        have hstep := similarityDiag_step c h3
        simp only [similarityDiag_diag] at hstep
        rw [hstep]
        ring
      · simp [h1, h2, h3]

/-- Similarity reduction `C * T̃ * C⁻¹ = T` normalizing superdiagonal entries to `1`. -/
theorem similarityDiag_conj_genTridiagMat {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {c : Fin m → ℂ} (hc : ∀ j, c j ≠ 0) :
    similarityDiag c * genTridiagMat a b c * (similarityDiag c)⁻¹ =
      tridiagMat a (fun j ↦ c j * b j) := by
  rw [similarityDiag_mul_genTridiagMat, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_similarityDiag hc), Matrix.mul_one]

/-- Similarity invariance of the characteristic polynomial between `genTridiagMat a b c` and
`tridiagMat a (fun j ↦ c j * b j)`. -/
theorem charpoly_genTridiagMat_eq_tridiagMat {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {c : Fin m → ℂ} (hc : ∀ j, c j ≠ 0) :
    (genTridiagMat a b c).charpoly = (tridiagMat a (fun j ↦ c j * b j)).charpoly := by
  have hdet : (similarityDiag c).det ≠ 0 := (isUnit_det_similarityDiag hc).ne_zero
  exact (Matrix.charpoly_eq_of_mul_eq_mul hdet (similarityDiag_mul_genTridiagMat a b c).symm).symm

/-! ### Leading principal submatrices and characteristic polynomials -/

/-- The `j × j` leading principal submatrix obtained by keeping the first `j` rows and columns. -/
def leadingPrincipalSubmat {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (j : ℕ) (hj : j ≤ m + 1) : Matrix (Fin j) (Fin j) ℂ :=
  M.submatrix (Fin.castLE hj) (Fin.castLE hj)

/-- Definitional expression for `leadingPrincipalSubmat`. -/
theorem leadingPrincipalSubmat_def {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (j : ℕ) (hj : j ≤ m + 1) :
    leadingPrincipalSubmat M j hj = M.submatrix (Fin.castLE hj) (Fin.castLE hj) := rfl

@[simp]
theorem leadingPrincipalSubmat_apply {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (j : ℕ) (hj : j ≤ m + 1) (r s : Fin j) :
    leadingPrincipalSubmat M j hj r s = M (Fin.castLE hj r) (Fin.castLE hj s) := rfl

/-- Characteristic polynomial $\chi_j(z) = \det(z I - \widetilde{T}_j)$ of the `j × j` leading
principal submatrix of `genTridiagMat a b c`. -/
noncomputable def leadingCharpoly {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (j : ℕ) (hj : j ≤ m + 1) : Polynomial ℂ :=
  (leadingPrincipalSubmat (genTridiagMat a b c) j hj).charpoly

/-- Definitional expression for `leadingCharpoly`. -/
theorem leadingCharpoly_def {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (j : ℕ) (hj : j ≤ m + 1) :
    leadingCharpoly a b c j hj = (leadingPrincipalSubmat (genTridiagMat a b c) j hj).charpoly :=
  rfl

/-- The `0 × 0` leading characteristic polynomial is `1`. -/
@[simp]
theorem leadingCharpoly_zero {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ) (hj : 0 ≤ m + 1) :
    leadingCharpoly a b c 0 hj = 1 := by
  rw [leadingCharpoly_def, Matrix.charpoly_isEmpty]

/-- The full `(m + 1) × (m + 1)` leading characteristic polynomial is the characteristic
polynomial of `genTridiagMat a b c`. -/
@[simp]
theorem leadingCharpoly_full {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (hj : m + 1 ≤ m + 1) :
    leadingCharpoly a b c (m + 1) hj = (genTridiagMat a b c).charpoly := by
  rw [leadingCharpoly_def]
  have hsub : leadingPrincipalSubmat (genTridiagMat a b c) (m + 1) hj = genTridiagMat a b c := by
    ext i k; rfl
  rw [hsub]

/-- Every leading characteristic polynomial is monic. -/
theorem leadingCharpoly_monic {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (j : ℕ) (hj : j ≤ m + 1) :
    (leadingCharpoly a b c j hj).Monic :=
  Matrix.charpoly_monic _

@[simp]
theorem leadingCharpoly_natDegree {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (j : ℕ) (hj : j ≤ m + 1) :
    (leadingCharpoly a b c j hj).natDegree = j := by
  rw [leadingCharpoly_def, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Swapping subdiagonal and superdiagonal preserves `leadingCharpoly` via transposition. -/
theorem leadingCharpoly_transpose {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (j : ℕ) (hj : j ≤ m + 1) :
    leadingCharpoly a c b j hj = leadingCharpoly a b c j hj := by
  rw [leadingCharpoly_def, leadingCharpoly_def]
  have htr : leadingPrincipalSubmat (genTridiagMat a c b) j hj =
      (leadingPrincipalSubmat (genTridiagMat a b c) j hj)ᵀ := by
    ext r s
    rw [leadingPrincipalSubmat_apply, Matrix.transpose_apply, leadingPrincipalSubmat_apply,
      ← genTridiagMat_transpose, Matrix.transpose_apply]
  rw [htr, Matrix.charpoly_transpose]

/-! ### Krylov triangularity and minimal-norm monic polynomials (`\label{prop}`) -/

private lemma transpose_pow {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (k : ℕ) : (M ^ k)ᵀ = (Mᵀ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ, Matrix.transpose_mul, ih]

private lemma aeval_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (ψ : Polynomial ℂ) :
    Polynomial.aeval Mᵀ ψ = (Polynomial.aeval M ψ)ᵀ := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
    Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Algebra.smul_def, ← Algebra.smul_def, Matrix.transpose_smul, transpose_pow]

/-- Lower-band vanishing for `T̃ ^ j *ᵥ e₀`: entries below row `j` vanish. -/
theorem pow_mulVec_single_zero_eq_zero {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    {j : ℕ} {k : Fin (m + 1)} (hjk : j < k.1) :
    (genTridiagMat a b c ^ j *ᵥ Pi.single 0 1) k = 0 := by
  induction j generalizing k with
  | zero =>
    have hk0 : k ≠ 0 := fun h ↦ by rw [h, Fin.val_zero] at hjk; exact Nat.not_lt_zero _ hjk
    rw [pow_zero, Matrix.one_mulVec, Pi.single_eq_of_ne hk0]
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hjr : j < r.1
    · rw [ih hjr, mul_zero]
    · have hne : k ≠ r := fun h ↦ by subst h; omega
      have hnsup : k.1 + 1 ≠ r.1 := by omega
      have hnsub : r.1 + 1 ≠ k.1 := by omega
      rw [genTridiagMat_apply_eq_zero a b c hne hnsup hnsub, zero_mul]

/-- Subdiagonal entry formula for `T̃ ^ j *ᵥ e₀` at coordinate `j ≤ m`. -/
theorem pow_mulVec_single_zero_diag {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    {j : ℕ} (hjm : j ≤ m) :
    (genTridiagMat a b c ^ j *ᵥ Pi.single 0 1) ⟨j, by omega⟩ =
      ∏ t : Fin j, b ⟨m - 1 - t.1, by omega⟩ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
    rw [Finset.sum_eq_single ⟨j, by omega⟩]
    · have hsub : (⟨j, by omega⟩ : Fin (m + 1)).1 + 1 =
          (⟨j + 1, by omega⟩ : Fin (m + 1)).1 := rfl
      rw [genTridiagMat_subdiag a b c hsub, ih (by omega)]
      have hprod : (∏ t : Fin (j + 1), b ⟨m - 1 - t.1, by omega⟩) =
          (∏ t : Fin j, b ⟨m - 1 - t.1, by omega⟩) * b ⟨m - 1 - j, by omega⟩ := by
        simpa using Fin.prod_univ_castSucc
          (fun t : Fin (j + 1) ↦ b ⟨m - 1 - t.1, by omega⟩)
      rw [hprod, mul_comm]
    · intro r _ hne
      by_cases hjr : j < r.1
      · rw [pow_mulVec_single_zero_eq_zero a b c hjr, mul_zero]
      · have hr_lt : r.1 < j := by
          have : r.1 ≠ j := fun h ↦ hne (Fin.ext h)
          omega
        have hk1 : (⟨j + 1, by omega⟩ : Fin (m + 1)) ≠ r := by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          omega
        have hk2 : (⟨j + 1, by omega⟩ : Fin (m + 1)).1 + 1 ≠ r.1 := by dsimp; omega
        have hk3 : r.1 + 1 ≠ (⟨j + 1, by omega⟩ : Fin (m + 1)).1 := by dsimp; omega
        rw [genTridiagMat_apply_eq_zero a b c hk1 hk2 hk3, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Vanishing of `e₀ᵀ * T̃ ^ j` past index `j`. -/
theorem vecMul_single_zero_pow_eq_zero {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    {j : ℕ} {k : Fin (m + 1)} (hjk : j < k.1) :
    (Pi.single 0 1 ᵥ* genTridiagMat a b c ^ j) k = 0 := by
  rw [← Matrix.mulVec_transpose, transpose_pow, genTridiagMat_transpose]
  exact pow_mulVec_single_zero_eq_zero a c b hjk

/-- Superdiagonal product formula for `e₀ᵀ * T̃ ^ j` at coordinate `j ≤ m`. -/
theorem vecMul_single_zero_pow_diag {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    {j : ℕ} (hjm : j ≤ m) :
    (Pi.single 0 1 ᵥ* genTridiagMat a b c ^ j) ⟨j, by omega⟩ =
      ∏ t : Fin j, c ⟨m - 1 - t.1, by omega⟩ := by
  rw [← Matrix.mulVec_transpose, transpose_pow, genTridiagMat_transpose]
  exact pow_mulVec_single_zero_diag a c b hjm

private lemma leadingPrincipalSubmat_pow_mulVec {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b c : Fin m → ℂ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    ∀ k ≤ j, ∀ r : Fin j,
      (genTridiagMat a b c ^ k *ᵥ Pi.single 0 1) (Fin.castLE hjm r) =
        (leadingPrincipalSubmat (genTridiagMat a b c) j hjm ^ k *ᵥ
          Pi.single ⟨0, hj1⟩ 1) r := by
  intro k hk r
  induction k generalizing r with
  | zero =>
    by_cases hr : r.1 = 0
    · have h1 : Fin.castLE hjm r = 0 := Fin.ext hr
      have h2 : r = ⟨0, hj1⟩ := Fin.ext hr
      rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec, h1, h2, Pi.single_eq_same,
        Pi.single_eq_same]
    · have h1 : Fin.castLE hjm r ≠ 0 := fun h ↦ hr (congrArg Fin.val h)
      have h2 : r ≠ ⟨0, hj1⟩ := fun h ↦ hr (congrArg Fin.val h)
      rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec, Pi.single_eq_of_ne h1,
        Pi.single_eq_of_ne h2]
  | succ k ih =>
    have hk_le : k ≤ j := Nat.le_of_succ_le hk
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum,
      pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin (m + 1) ↦ s.1 < j)]
    have htail :
        (∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) ↦ ¬ s.1 < j),
          genTridiagMat a b c (Fin.castLE hjm r) s *
            (genTridiagMat a b c ^ k *ᵥ Pi.single 0 1) s) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs
      have hks : k < s.1 := lt_of_lt_of_le hk hs
      rw [pow_mulVec_single_zero_eq_zero a b c hks, mul_zero]
    rw [htail, add_zero]
    refine (Finset.sum_nbij (Fin.castLE hjm) ?_ ?_ ?_ ?_).symm
    · intro s' _
      simp
    · intro x _ y _ hxy
      exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) hxy)
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact ⟨⟨s.1, hs⟩, Finset.mem_univ _, rfl⟩
    · intro s' _
      simp only [leadingPrincipalSubmat_apply]
      rw [ih hk_le s']

/-- For any polynomial `ψ` of degree at most `j`, the first `j` coordinates of `ψ(T̃) e₀` agree
with `ψ(T̃_j) e₀`. -/
theorem leading_eval_mulVec_single_zero {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) {ψ : Polynomial ℂ} (hdeg : ψ.natDegree ≤ j)
    (r : Fin j) :
    (Polynomial.aeval (genTridiagMat a b c) ψ *ᵥ Pi.single 0 1) (Fin.castLE hjm r) =
      (Polynomial.aeval (leadingPrincipalSubmat (genTridiagMat a b c) j hjm) ψ *ᵥ
        Pi.single ⟨0, hj1⟩ 1) r := by
  have hsum : ψ = ∑ k ∈ Finset.range (j + 1), Polynomial.monomial k (ψ.coeff k) := by
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      ψ.as_sum_range' (j + 1) (Nat.lt_succ_of_le hdeg)
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.sum_mulVec,
    Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  rw [leadingPrincipalSubmat_pow_mulVec a b c hj1 hjm k hk r]

private lemma aeval_mulVec_single_zero_ge {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    {j : ℕ} {ψ : Polynomial ℂ} (hdeg : ψ.natDegree ≤ j) {k : Fin (m + 1)} (hjk : j ≤ k.1) :
    (Polynomial.aeval (genTridiagMat a b c) ψ *ᵥ Pi.single 0 1) k =
      ψ.coeff j * (genTridiagMat a b c ^ j *ᵥ Pi.single 0 1) k := by
  have hsum : ψ = ∑ i ∈ Finset.range (j + 1), Polynomial.monomial i (ψ.coeff i) := by
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      ψ.as_sum_range' (j + 1) (Nat.lt_succ_of_le hdeg)
  conv_lhs => rw [hsum]
  simp only [map_sum, Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.sum_mulVec,
    Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    have hik : i < k.1 := lt_of_lt_of_le (by omega) hjk
    rw [pow_mulVec_single_zero_eq_zero a b c hik, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self j)))

/-- Evaluating the `j`-th leading characteristic polynomial on `T̃` and applying to `e₀` gives
`(∏ t : Fin j, b_{n - 1 - t}) • e_j`. -/
theorem aeval_leadingCharpoly_mulVec_single_zero {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b c : Fin m → ℂ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    Polynomial.aeval (genTridiagMat a b c) (leadingCharpoly a b c j (Nat.le_succ_of_le hjm)) *ᵥ
        Pi.single 0 1 =
      (∏ t : Fin j, b ⟨m - 1 - t.1, by omega⟩) • Pi.single ⟨j, by omega⟩ 1 := by
  ext k
  have hj_le : j ≤ m + 1 := Nat.le_succ_of_le hjm
  have hdeg : (leadingCharpoly a b c j hj_le).natDegree ≤ j :=
    (leadingCharpoly_natDegree a b c j hj_le).le
  by_cases hkj : k.1 < j
  · have hch : Polynomial.aeval (leadingPrincipalSubmat (genTridiagMat a b c) j hj_le)
        (leadingCharpoly a b c j hj_le) = 0 :=
      Matrix.aeval_self_charpoly _
    have hk_eq : k = Fin.castLE hj_le ⟨k.1, hkj⟩ := by ext; rfl
    rw [hk_eq, leading_eval_mulVec_single_zero a b c hj1 hj_le hdeg ⟨k.1, hkj⟩, hch,
      Matrix.zero_mulVec, Pi.zero_apply]
    have hne : Fin.castLE hj_le ⟨k.1, hkj⟩ ≠ (⟨j, by omega⟩ : Fin (m + 1)) := by
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
  · have hjk : j ≤ k.1 := Nat.le_of_not_lt hkj
    rw [aeval_mulVec_single_zero_ge a b c hdeg hjk]
    have hcoeff : (leadingCharpoly a b c j hj_le).coeff j = 1 := by
      have hlc := (leadingCharpoly_monic a b c j hj_le).leadingCoeff
      rwa [Polynomial.leadingCoeff, leadingCharpoly_natDegree] at hlc
    rw [hcoeff, one_mul]
    by_cases heq : k.1 = j
    · have hk_eq : k = ⟨j, by omega⟩ := Fin.ext heq
      rw [hk_eq, pow_mulVec_single_zero_diag a b c hjm, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one]
    · have hlt : j < k.1 := lt_of_le_of_ne hjk (Ne.symm heq)
      have hne : k ≠ ⟨j, by omega⟩ := fun h ↦ heq (congrArg Fin.val h)
      rw [pow_mulVec_single_zero_eq_zero a b c hlt, Pi.smul_apply, Pi.single_eq_of_ne hne,
        smul_zero]

private lemma norm_toLp_smul_single {n : ℕ} (z : ℂ) (k : Fin n) :
    ‖WithLp.toLp 2 (z • Pi.single k (1 : ℂ))‖ = ‖z‖ := by
  have hsq : ‖WithLp.toLp 2 (z • Pi.single k (1 : ℂ))‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne; simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  nlinarith [norm_nonneg (WithLp.toLp 2 (z • Pi.single k (1 : ℂ))), norm_nonneg z]

private lemma norm_coord_le_norm_toLp {n : ℕ} (v : Fin n → ℂ) (k : Fin n) :
    ‖v k‖ ≤ ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖v k‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ k)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Euclidean `L²` norm attainment: `‖χ_j(T̃) e₀‖₂ = |b̃_{n-1} ... b̃_{n-j}|`. -/
theorem norm_aeval_leadingCharpoly_mulVec_single_zero {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b c : Fin m → ℂ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ‖WithLp.toLp 2 (Polynomial.aeval (genTridiagMat a b c)
        (leadingCharpoly a b c j (Nat.le_succ_of_le hjm)) *ᵥ Pi.single 0 1)‖ =
      ‖∏ t : Fin j, b ⟨m - 1 - t.1, by omega⟩‖ := by
  rw [aeval_leadingCharpoly_mulVec_single_zero a b c hj1 hjm]
  exact norm_toLp_smul_single _ _

/-- Euclidean `L²` norm lower bound: for any monic `ψ` of degree `j`,
`|b̃_{n-1} ... b̃_{n-j}| ≤ ‖ψ(T̃) e₀‖₂`. -/
theorem norm_subdiagProd_le_norm_aeval_mulVec_single_zero {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b c : Fin m → ℂ) {j : ℕ} (hjm : j ≤ m) {ψ : Polynomial ℂ}
    (hmonic : ψ.Monic) (hdeg : ψ.natDegree = j) :
    ‖∏ t : Fin j, b ⟨m - 1 - t.1, by omega⟩‖ ≤
      ‖WithLp.toLp 2 (Polynomial.aeval (genTridiagMat a b c) ψ *ᵥ Pi.single 0 1)‖ := by
  have hcoord : (Polynomial.aeval (genTridiagMat a b c) ψ *ᵥ Pi.single 0 1) ⟨j, by omega⟩ =
      ∏ t : Fin j, b ⟨m - 1 - t.1, by omega⟩ := by
    rw [aeval_mulVec_single_zero_ge a b c hdeg.le le_rfl]
    have hcoeff : ψ.coeff j = 1 := by rw [← hdeg]; exact hmonic.leadingCoeff
    rw [hcoeff, one_mul, pow_mulVec_single_zero_diag a b c hjm]
  rw [← hcoord]
  exact norm_coord_le_norm_toLp _ _

/-- `IsLeast` minimization of `‖ψ(T̃) e₀‖₂` over monic polynomials `ψ` of degree `j`. -/
theorem isLeast_norm_aeval_mulVec_single_zero {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b c : Fin m → ℂ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    IsLeast
      {r : ℝ | ∃ ψ : Polynomial ℂ, ψ.Monic ∧ ψ.natDegree = j ∧
        r = ‖WithLp.toLp 2 (Polynomial.aeval (genTridiagMat a b c) ψ *ᵥ Pi.single 0 1)‖}
      ‖∏ t : Fin j, b ⟨m - 1 - t.1, by omega⟩‖ := by
  refine ⟨⟨leadingCharpoly a b c j (Nat.le_succ_of_le hjm), ?_, ?_, ?_⟩, ?_⟩
  · exact leadingCharpoly_monic a b c j _
  · exact leadingCharpoly_natDegree a b c j _
  · exact (norm_aeval_leadingCharpoly_mulVec_single_zero a b c hj1 hjm).symm
  · rintro r ⟨ψ, hmonic, hdeg, rfl⟩
    exact norm_subdiagProd_le_norm_aeval_mulVec_single_zero a b c hjm hmonic hdeg

/-- `sInf` minimization of `‖ψ(T̃) e₀‖₂` over monic polynomials `ψ` of degree `j`. -/
theorem sInf_norm_aeval_mulVec_single_zero {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b c : Fin m → ℂ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    sInf
      {r : ℝ | ∃ ψ : Polynomial ℂ, ψ.Monic ∧ ψ.natDegree = j ∧
        r = ‖WithLp.toLp 2 (Polynomial.aeval (genTridiagMat a b c) ψ *ᵥ Pi.single 0 1)‖} =
      ‖∏ t : Fin j, b ⟨m - 1 - t.1, by omega⟩‖ :=
  (isLeast_norm_aeval_mulVec_single_zero a b c hj1 hjm).csInf_eq

private lemma vecMul_single_zero_aeval_eq {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (ψ : Polynomial ℂ) :
    Pi.single 0 1 ᵥ* Polynomial.aeval (genTridiagMat a b c) ψ =
      Polynomial.aeval (genTridiagMat a c b) ψ *ᵥ Pi.single 0 1 := by
  rw [← Matrix.mulVec_transpose, ← aeval_transpose, genTridiagMat_transpose]

/-- Applying `χ_j(T̃)` on the right to row vector `e₀ᵀ` yields
`(∏ t : Fin j, c_{n - 1 - t}) • e_jᵀ`. -/
theorem vecMul_single_zero_aeval_leadingCharpoly {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b c : Fin m → ℂ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    Pi.single 0 1 ᵥ*
        Polynomial.aeval (genTridiagMat a b c) (leadingCharpoly a b c j (Nat.le_succ_of_le hjm)) =
      (∏ t : Fin j, c ⟨m - 1 - t.1, by omega⟩) • Pi.single ⟨j, by omega⟩ 1 := by
  rw [vecMul_single_zero_aeval_eq, ← leadingCharpoly_transpose a b c j (Nat.le_succ_of_le hjm)]
  exact aeval_leadingCharpoly_mulVec_single_zero a c b hj1 hjm

/-- Euclidean `L²` norm attainment for row action: `‖e₀ᵀ χ_j(T̃)‖₂ = |c_{n-1} ... c_{n-j}|`. -/
theorem norm_vecMul_single_zero_aeval_leadingCharpoly {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b c : Fin m → ℂ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ‖WithLp.toLp 2 (Pi.single 0 1 ᵥ* Polynomial.aeval (genTridiagMat a b c)
        (leadingCharpoly a b c j (Nat.le_succ_of_le hjm)))‖ =
      ‖∏ t : Fin j, c ⟨m - 1 - t.1, by omega⟩‖ := by
  rw [vecMul_single_zero_aeval_leadingCharpoly a b c hj1 hjm]
  exact norm_toLp_smul_single _ _

/-- Euclidean `L²` norm lower bound for row action: for any monic `ψ` of degree `j`,
`|c_{n-1} ... c_{n-j}| ≤ ‖e₀ᵀ ψ(T̃)‖₂`. -/
theorem norm_superdiagProd_le_norm_vecMul_single_zero_aeval {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b c : Fin m → ℂ) {j : ℕ} (hjm : j ≤ m) {ψ : Polynomial ℂ}
    (hmonic : ψ.Monic) (hdeg : ψ.natDegree = j) :
    ‖∏ t : Fin j, c ⟨m - 1 - t.1, by omega⟩‖ ≤
      ‖WithLp.toLp 2 (Pi.single 0 1 ᵥ* Polynomial.aeval (genTridiagMat a b c) ψ)‖ := by
  rw [vecMul_single_zero_aeval_eq]
  exact norm_subdiagProd_le_norm_aeval_mulVec_single_zero a c b hjm hmonic hdeg

/-- `IsLeast` minimization of `‖e₀ᵀ ψ(T̃)‖₂` over monic polynomials `ψ` of degree `j`. -/
theorem isLeast_norm_vecMul_single_zero_aeval {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b c : Fin m → ℂ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    IsLeast
      {r : ℝ | ∃ ψ : Polynomial ℂ, ψ.Monic ∧ ψ.natDegree = j ∧
        r = ‖WithLp.toLp 2 (Pi.single 0 1 ᵥ* Polynomial.aeval (genTridiagMat a b c) ψ)‖}
      ‖∏ t : Fin j, c ⟨m - 1 - t.1, by omega⟩‖ := by
  simp_rw [vecMul_single_zero_aeval_eq]
  exact isLeast_norm_aeval_mulVec_single_zero a c b hj1 hjm

/-- `sInf` minimization of `‖e₀ᵀ ψ(T̃)‖₂` over monic polynomials `ψ` of degree `j`. -/
theorem sInf_norm_vecMul_single_zero_aeval {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b c : Fin m → ℂ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    sInf
      {r : ℝ | ∃ ψ : Polynomial ℂ, ψ.Monic ∧ ψ.natDegree = j ∧
        r = ‖WithLp.toLp 2 (Pi.single 0 1 ᵥ* Polynomial.aeval (genTridiagMat a b c) ψ)‖} =
      ‖∏ t : Fin j, c ⟨m - 1 - t.1, by omega⟩‖ :=
  (isLeast_norm_vecMul_single_zero_aeval a b c hj1 hjm).csInf_eq

/-! ### Appendix A: defective $2 \times 2$ counterexample and multiplicity bounds -/

/-- Explicit entry evaluation showing `tridiagMat ![(-2 : ℂ), 6] ![-16]` equals
`Matrix.of ![![6, 1], ![-16, -2]]`. -/
theorem counterexample_entries :
    tridiagMat ![(-2 : ℂ), 6] ![-16] = Matrix.of ![![6, 1], ![-16, -2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.rev]

/-- The subdiagonal entry `-16` of the defective `2 × 2` counterexample matrix is nonzero. -/
theorem counterexample_subdiag_ne_zero : ∀ j : Fin 1, (![-16] : Fin 1 → ℂ) j ≠ 0 := by
  intro j
  fin_cases j
  norm_num

/-- The `2 × 2` tridiagonal matrix `[[6, 1], [-16, -2]]` has characteristic polynomial
`(X - C 2) ^ 2` and hence repeated eigenvalue `2`. -/
theorem charpoly_counterexample :
    (tridiagMat ![(-2 : ℂ), 6] ![-16]).charpoly = (Polynomial.X - Polynomial.C 2) ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  have h00 : (Matrix.charmatrix (tridiagMat ![(-2 : ℂ), 6] ![-16])) 0 0 =
      Polynomial.X - Polynomial.C 6 := by
    rw [Matrix.charmatrix_apply_eq]
    simp [Fin.rev]
  have h11 : (Matrix.charmatrix (tridiagMat ![(-2 : ℂ), 6] ![-16])) 1 1 =
      Polynomial.X - Polynomial.C (-2) := by
    rw [Matrix.charmatrix_apply_eq]
    simp [Fin.rev]
  have h01 : (Matrix.charmatrix (tridiagMat ![(-2 : ℂ), 6] ![-16])) 0 1 = -Polynomial.C 1 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]
    rw [tridiagMat_superdiag _ _ (by decide)]
  have h10 : (Matrix.charmatrix (tridiagMat ![(-2 : ℂ), 6] ![-16])) 1 0 = -Polynomial.C (-16) := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]
    rw [tridiagMat_subdiag _ _ (by decide)]
    rfl
  rw [h00, h11, h01, h10]
  simp only [map_neg, map_one, map_ofNat]
  ring

/-- When all subdiagonal entries `b j` are nonzero, the Krylov vectors
`e₀, T e₀, ..., T^m e₀` for `T = tridiagMat a b` are linearly independent over `ℂ`. -/
theorem linearIndependent_pow_mulVec_single_zero {m : ℕ} (a : Fin (m + 1) → ℂ)
    {b : Fin m → ℂ} (hb : ∀ j, b j ≠ 0) :
    LinearIndependent ℂ (fun j : Fin (m + 1) ↦ tridiagMat a b ^ j.1 *ᵥ Pi.single 0 1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  let s : Finset (Fin (m + 1)) := Finset.univ.filter (fun j ↦ g j ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j₀ := s.max' hs
  have hj₀_mem : j₀ ∈ s := Finset.max'_mem s hs
  have hg_zero : ∀ i : Fin (m + 1), j₀ < i → g i = 0 := by
    intro i hi
    by_contra hgi
    have himem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩
    exact absurd (Finset.le_max' s i himem) (not_le_of_gt hi)
  have hcoord := congrFun hg j₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
  have hterm :
      (∑ i : Fin (m + 1), g i * (tridiagMat a b ^ i.1 *ᵥ Pi.single 0 1) j₀) =
        g j₀ * (tridiagMat a b ^ j₀.1 *ᵥ Pi.single 0 1) j₀ := by
    refine Finset.sum_eq_single j₀ ?_ (fun h ↦ False.elim (h (Finset.mem_univ _)))
    intro i _ hine
    rcases lt_trichotomy i j₀ with hlt | rfl | hgt
    · have hij : i.1 < j₀.1 := hlt
      rw [tridiagMat_def, pow_mulVec_single_zero_eq_zero a b (fun _ ↦ 1) hij, mul_zero]
    · exact absurd rfl hine
    · rw [hg_zero i hgt, zero_mul]
  rw [hterm] at hcoord
  have hdiag : (tridiagMat a b ^ j₀.1 *ᵥ Pi.single 0 1) j₀ ≠ 0 := by
    have hjm : j₀.1 ≤ m := by omega
    have hj_eq : j₀ = ⟨j₀.1, j₀.2⟩ := rfl
    conv_lhs => rw [hj_eq, tridiagMat_def, pow_mulVec_single_zero_diag a b (fun _ ↦ 1) hjm]
    rw [Finset.prod_ne_zero_iff]
    intro t _
    exact hb _
  rcases mul_eq_zero.mp hcoord with hgj | hbad
  · exact (Finset.mem_filter.mp hj₀_mem).2 hgj
  · exact hdiag hbad

/-- When all subdiagonal entries `b j` are nonzero, the minimal polynomial of `tridiagMat a b`
equals its characteristic polynomial. -/
theorem minpoly_tridiagMat_eq_charpoly {m : ℕ} (a : Fin (m + 1) → ℂ) {b : Fin m → ℂ}
    (hb : ∀ j, b j ≠ 0) :
    minpoly ℂ (tridiagMat a b) = (tridiagMat a b).charpoly := by
  let T := tridiagMat a b
  let μ := minpoly ℂ T
  have hdvd : μ ∣ T.charpoly := Matrix.minpoly_dvd_charpoly T
  have hmon_μ : μ.Monic := minpoly.monic (Matrix.isIntegral T)
  have hmon_χ : T.charpoly.Monic := Matrix.charpoly_monic T
  have hdeg_le : μ.natDegree ≤ T.charpoly.natDegree :=
    hmon_μ.natDegree_le_of_dvd hmon_χ.ne_zero hdvd
  have hdeg_χ : T.charpoly.natDegree = m + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdeg_eq : μ.natDegree = m + 1 := by
    by_contra hne
    have hlt : μ.natDegree < m + 1 := lt_of_le_of_ne (hdeg_χ ▸ hdeg_le) hne
    have haeval : Polynomial.aeval T μ *ᵥ Pi.single 0 1 = 0 := by
      rw [minpoly.aeval, Matrix.zero_mulVec]
    have hsum : μ = ∑ j : Fin (m + 1), Polynomial.monomial j.1 (μ.coeff j.1) := by
      have h1 := μ.as_sum_range' (m + 1) hlt
      rwa [← Fin.sum_univ_eq_sum_range] at h1
    have hlin : ∑ j : Fin (m + 1), μ.coeff j.1 • (T ^ j.1 *ᵥ Pi.single 0 1) = 0 := by
      rw [← haeval]
      conv_rhs => rw [hsum]
      simp only [map_sum, Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.sum_mulVec,
        Matrix.smul_mulVec]
    have hzero := (Fintype.linearIndependent_iff.mp
      (linearIndependent_pow_mulVec_single_zero a hb)) _ hlin ⟨μ.natDegree, hlt⟩
    have hlc : μ.coeff μ.natDegree = 1 := hmon_μ.leadingCoeff
    rw [hzero] at hlc
    exact zero_ne_one hlc
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := fun h ↦ hmon_χ.ne_zero (by simp [hq, h])
  have hq_deg : q.natDegree = 0 := by
    have hm := hmon_μ.natDegree_mul' hq_ne
    rw [← hq, hdeg_χ, hdeg_eq] at hm
    omega
  have hq_monic : q.Monic := hmon_μ.of_mul_monic_left (hq ▸ hmon_χ)
  have hq_one : q = 1 := hq_monic.natDegree_eq_zero.mp hq_deg
  rw [hq, hq_one, mul_one]

/-- Every eigenspace of `genTridiagMat a b c` has dimension at most `1` whenever all superdiagonal
entries `c j` are nonzero. -/
theorem geometric_multiplicity_genTridiagMat_le_one {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b : Fin m → ℂ) {c : Fin m → ℂ} (hc : ∀ j, c j ≠ 0) (μ : ℂ) :
    Module.finrank ℂ
        (LinearMap.ker (Matrix.toLin' (genTridiagMat a b c - μ • 1))) ≤ 1 := by
  let K := LinearMap.ker (Matrix.toLin' (genTridiagMat a b c - μ • 1))
  let ev0 : K →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ev0 := by
    rw [injective_iff_map_eq_zero]
    intro v hv0
    ext i
    have hker : genTridiagMat a b c *ᵥ v.1 = μ • v.1 := by
      have hv := v.2
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_eq_zero] at hv
      exact hv
    have hstrong : ∀ k : ℕ, ∀ hk : k < m + 1, v.1 ⟨k, hk⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        cases k with
        | zero => exact hv0
        | succ k =>
          have hk0 : k < m + 1 := by omega
          have hrow := congrFun hker ⟨k, hk0⟩
          rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at hrow
          have hsum_single :
              (∑ r : Fin (m + 1), genTridiagMat a b c ⟨k, hk0⟩ r * v.1 r) =
                genTridiagMat a b c ⟨k, hk0⟩ ⟨k + 1, hk⟩ * v.1 ⟨k + 1, hk⟩ := by
            rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
            · intro r _ hne
              by_cases hr_lt : r.1 < k + 1
              · rw [ih r.1 hr_lt r.2, mul_zero]
              · have hne1 : (⟨k, hk0⟩ : Fin (m + 1)) ≠ r := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hne2 : (⟨k, hk0⟩ : Fin (m + 1)).1 + 1 ≠ r.1 :=
                  fun heq ↦ hne (Fin.ext heq.symm)
                have hne3 : r.1 + 1 ≠ (⟨k, hk0⟩ : Fin (m + 1)).1 := by dsimp; omega
                rw [genTridiagMat_apply_eq_zero a b c hne1 hne2 hne3, zero_mul]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          rw [hsum_single, ih k (Nat.lt_succ_self k) hk0, mul_zero] at hrow
          have hsup : (⟨k, hk0⟩ : Fin (m + 1)).1 + 1 = (⟨k + 1, hk⟩ : Fin (m + 1)).1 := rfl
          rw [genTridiagMat_superdiag a b c hsup] at hrow
          exact (mul_eq_zero.mp hrow).resolve_left (hc _)
    simpa using hstrong i.1 i.2
  calc
    Module.finrank ℂ K ≤ Module.finrank ℂ ℂ := LinearMap.finrank_le_finrank_of_injective hinj
    _ = 1 := Module.finrank_self ℂ

/-- Every eigenspace of `tridiagMat a b` has dimension at most `1`, even without requiring the
subdiagonal entries `b j` to be nonzero. -/
theorem geometric_multiplicity_tridiagMat_le_one {m : ℕ} (a : Fin (m + 1) → ℂ)
    (b : Fin m → ℂ) (μ : ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (tridiagMat a b - μ • 1))) ≤ 1 := by
  rw [tridiagMat_def]
  exact geometric_multiplicity_genTridiagMat_le_one a b (fun _ ↦ one_ne_zero) μ

end Papers.arxiv_2305_13184
