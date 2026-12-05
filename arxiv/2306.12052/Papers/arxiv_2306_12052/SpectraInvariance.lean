module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, Xiaoqi Feng,
   "Some invariants of $U(1,1;\mathbb{H})$ and diagonalization", arXiv:2306.12052 (v1),
   https://arxiv.org/abs/2306.12052. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.JordanForm
public import Papers.arxiv_2306_12052.Invariants

/-!
# Similarity Invariance, Spectral Mapping, and Diagonal Right Spectra

This module formalizes the first part of Section 2.2 of Cailing Yao, Bingzhe Hou, and Xiaoqi Feng,
*Some invariants of $U(1,1;\mathbb{H})$ and diagonalization* (`arXiv:2306.12052v1`), in Lean with
standard axioms:

1. **Wiegmann's Jordan normal form and axial invariance**:
   Re-exports Wiegmann's quaternionic Jordan decomposition and proves quaternion-conjugation
   invariance and equality $\sigma_S(T) = \sigma_R(T)$ on $M_n(\mathbb{H})$.
2. **Similarity invariance of $\sigma_S, \sigma_R$ and non-invariance of $\sigma_L$**:
   Proves $\mathrm{GL}_n(\mathbb{H})$-similarity invariance of $\sigma_S$ and $\sigma_R$,
   together with the explicit $U(1,1;\mathbb{H})$ counterexample (`T = diag(i, j)`,
   `X = diag(1, -i)`) showing $\sigma_L$ is not similarity invariant.
3. **Power spectral mapping and $\sigma_L(T^2)$ counterexample**:
   Proves $\sigma_R(T^n) = \sigma_S(T^n) = \{s^n \mid s \in \sigma_S(T)\}$ for natural powers
   on $M_m(\mathbb{H})$ and integer powers on $\mathrm{GL}_m(\mathbb{H})$, plus the explicit
   $U(1,1;\mathbb{H})$ counterexample where $\sigma_L(T^2) \neq \{s^2 \mid s \in \sigma_L(T)\}$.
4. **Diagonal Cao–Parker–Wang right spectrum**:
   Proves the diagonal right-spectrum formula `rightEigenvalues_u11h_branch_I` on
   $U(1,1;\mathbb{H})$.

## Main declarations

* `Papers.arxiv_2306_12052.wiegmann_jordan_decomposition`
* `Papers.arxiv_2306_12052.sSpectrum_conj_mem_quat`,
  `Papers.arxiv_2306_12052.rightEigenvalues_conj_mem_quat`,
  `Papers.arxiv_2306_12052.sSpectrum_eq_rightEigenvalues_matrix`
* `Papers.arxiv_2306_12052.sSpectrum_similar_eq`,
  `Papers.arxiv_2306_12052.rightEigenvalues_similar_eq`,
  `Papers.arxiv_2306_12052.leftSpectrum_not_similar_invariant_witness`
* `Papers.arxiv_2306_12052.sSpectrum_pow_nat`,
  `Papers.arxiv_2306_12052.rightEigenvalues_pow_nat`,
  `Papers.arxiv_2306_12052.sSpectrum_zpow_units`,
  `Papers.arxiv_2306_12052.rightEigenvalues_zpow_units`,
  `Papers.arxiv_2306_12052.leftSpectrum_sq_not_image_witness`
* `Papers.arxiv_2306_12052.rightEigenvalues_u11h_branch_I`

## Source correspondence

* `main.tex`, Section 2.2 (lines 479–584):
  - Theorem 2.8 (`\label{RS1}`, lines 483–489): `wiegmann_jordan_decomposition`.
  - Proposition 2.9 (`\label{prop5}`, lines 491–512): `sSpectrum_conj_mem_quat`,
    `rightEigenvalues_conj_mem_quat`, `sSpectrum_eq_rightEigenvalues_matrix`.
  - Proposition 2.10 (lines 514–546): `sSpectrum_similar_eq`,
    `rightEigenvalues_similar_eq`, `leftSpectrum_not_similar_invariant_witness`.
  - Corollary 2.11 (`\label{cor1}`, lines 551–571): `sSpectrum_zpow_units`,
    `rightEigenvalues_zpow_units`, `sSpectrum_pow_nat`, `rightEigenvalues_pow_nat`,
    `leftSpectrum_sq_not_image_witness`.
  - Lines 574–584 (Cao–Parker–Wang Case I): `rightEigenvalues_u11h_branch_I`.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2306_12052

section Section22Invariance

private theorem quat_norm_sq_eq' (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

private theorem quat_norm_eq_one_iff (q : ℍ[ℝ]) : ‖q‖ = 1 ↔ ‖q‖ ^ 2 = 1 :=
  ⟨fun h ↦ by rw [h, one_pow],
   fun h ↦ (sq_eq_sq₀ (norm_nonneg q) zero_le_one).mp (by simpa using h)⟩

/-- Wiegmann's quaternionic Jordan normal form theorem: every $n \times n$ quaternionic matrix is
$\mathrm{GL}_n(\mathbb{H})$-similar to a complex Jordan normal form matrix with diagonal entries
$a + \mathbf{i}b$ ($a, b \in \mathbb{R}, b \ge 0$). -/
theorem wiegmann_jordan_decomposition (n : ℕ) (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ∃ (P : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ) (r : ℕ) (μ : Fin r → ℂ) (s : Fin r → ℕ)
      (e : (Σ b : Fin r, Fin (s b)) ≃ Fin n),
      (∀ b : Fin r, 0 ≤ (μ b).im) ∧ (∀ b : Fin r, 0 < s b) ∧
      (P : Matrix (Fin n) (Fin n) ℍ[ℝ]) * A * (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) =
        (Matrix.ringJordanMatrix μ s e).map Quaternion.coeComplex :=
  Matrix.exists_isUnit_quat_conj_jordanForm n A

/-- If $s \in \sigma_S(T)$ and $q \in \mathbb{H}$ is nonzero, then $q s q^{-1} \in \sigma_S(T)$. -/
theorem sSpectrum_conj_mem_quat {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℍ[ℝ]) {s q : ℍ[ℝ]} (hs : s ∈ Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) T)
    (hq : q ≠ 0) :
    q * s * q⁻¹ ∈ Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) T := by
  have hsim : Quaternion.IsQuatSimilar s (q * s * q⁻¹) := by
    rw [Quaternion.isQuatSimilar_def]
    refine ⟨q⁻¹, inv_ne_zero hq, ?_⟩
    simp [mul_assoc]
  have hax : q * s * q⁻¹ ∈ Quaternion.sAxialSphere s :=
    (Quaternion.mem_sAxialSphere_iff_isQuatSimilar s (q * s * q⁻¹)).mpr hsim
  rw [Quaternion.mem_sSpectrum_iff, Quaternion.sQuadraticPencil_eq_of_mem_sAxialSphere hax T]
  exact hs

/-- If $s \in \sigma_R(T)$ and $q \in \mathbb{H}$ is nonzero, then $q s q^{-1} \in \sigma_R(T)$. -/
theorem rightEigenvalues_conj_mem_quat {n : Type*} [Fintype n]
    (T : Matrix n n ℍ[ℝ]) {s q : ℍ[ℝ]} (hs : s ∈ T.rightEigenvalues) (hq : q ≠ 0) :
    q * s * q⁻¹ ∈ T.rightEigenvalues := by
  have hsim : Quaternion.IsQuatSimilar s (q * s * q⁻¹) := by
    rw [Quaternion.isQuatSimilar_def]
    refine ⟨q⁻¹, inv_ne_zero hq, ?_⟩
    simp [mul_assoc]
  exact (Matrix.mem_rightEigenvalues_iff_of_isQuatSimilar T hsim).mp hs

/-- For every $T \in M_n(\mathbb{H})$, the $S$-spectrum and right eigenvalue set coincide:
$\sigma_S(T) = \sigma_R(T)$. -/
theorem sSpectrum_eq_rightEigenvalues_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℍ[ℝ]) :
    Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) T = T.rightEigenvalues :=
  Matrix.sSpectrum_eq_rightEigenvalues T

/-- The quaternionic $S$-spectrum $\sigma_S$ is invariant under $\mathrm{GL}_n(\mathbb{H})$
similarity. -/
theorem sSpectrum_similar_eq {n : Type*} [Fintype n] [DecidableEq n]
    {T T' : Matrix n n ℍ[ℝ]} {X : (Matrix n n ℍ[ℝ])ˣ}
    (hsim : T' = (X : Matrix n n ℍ[ℝ]) * T * (↑X⁻¹ : Matrix n n ℍ[ℝ])) :
    Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) T' =
      Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) T := by
  rw [hsim]
  exact Matrix.sSpectrum_conj_of_mul_eq_one T X.mul_inv X.inv_mul

/-- The right eigenvalue set $\sigma_R$ is invariant under $\mathrm{GL}_n(\mathbb{H})$
similarity. -/
theorem rightEigenvalues_similar_eq {n : Type*} [Fintype n] [DecidableEq n]
    {T T' : Matrix n n ℍ[ℝ]} {X : (Matrix n n ℍ[ℝ])ˣ}
    (hsim : T' = (X : Matrix n n ℍ[ℝ]) * T * (↑X⁻¹ : Matrix n n ℍ[ℝ])) :
    T'.rightEigenvalues = T.rightEigenvalues := by
  rw [← sSpectrum_eq_rightEigenvalues_matrix, ← sSpectrum_eq_rightEigenvalues_matrix]
  exact sSpectrum_similar_eq hsim

/-- The left eigenvalue set $\sigma_L$ is not a similarity invariant in $U(1,1;\mathbb{H})$: for
$T = \mathrm{diag}(\mathbf{i}, \mathbf{j})$ and $X = \mathrm{diag}(1, -\mathbf{i})$, both in
$U(1,1;\mathbb{H})$, $\widetilde{T} = X T X^{-1} = \mathrm{diag}(\mathbf{i}, -\mathbf{j})$
satisfies $\sigma_L(T) = \{\mathbf{i}, \mathbf{j}\} \neq \{\mathbf{i}, -\mathbf{j}\} =
\sigma_L(\widetilde{T})$. -/
theorem leftSpectrum_not_similar_invariant_witness :
    let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![qi, qj]
    let X : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![1, -qi]
    let Xinv : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![1, qi]
    let Ttilde : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := X * T * Xinv
    IsJUnitaryQuat T ∧ IsJUnitaryQuat X ∧
      X * Xinv = 1 ∧ Xinv * X = 1 ∧
      Ttilde = Matrix.diagonal ![qi, -qj] ∧
      T.leftEigenvalues = ({qi, qj} : Set ℍ[ℝ]) ∧
      Ttilde.leftEigenvalues = ({qi, -qj} : Set ℍ[ℝ]) ∧
      T.leftEigenvalues ≠ Ttilde.leftEigenvalues := by
  intro qi qj T X Xinv Ttilde
  have hqi_norm : ‖qi‖ = 1 :=
    (quat_norm_eq_one_iff qi).mpr (by rw [quat_norm_sq_eq']; simp [qi])
  have hqj_norm : ‖qj‖ = 1 :=
    (quat_norm_eq_one_iff qj).mpr (by rw [quat_norm_sq_eq']; simp [qj])
  have hT_unit : IsJUnitaryQuat T := by
    rw [isJUnitaryQuat_iff_entry_conditions]
    refine ⟨?_, by simp [T], ?_, by simp [T], by simp [T]⟩
    · simp [T, hqi_norm, hqj_norm]
    · simp [T, hqi_norm]
  have hX_unit : IsJUnitaryQuat X := by
    rw [isJUnitaryQuat_iff_entry_conditions]
    refine ⟨?_, by simp [X], ?_, by simp [X], by simp [X]⟩
    · simp [X, norm_neg, hqi_norm]
    · simp [X]
  have hXX : X * Xinv = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> apply Quaternion.ext <;>
      simp [X, Xinv, Matrix.mul_apply, Fin.sum_univ_two, qi]
  have hXX' : Xinv * X = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> apply Quaternion.ext <;>
      simp [X, Xinv, Matrix.mul_apply, Fin.sum_univ_two, qi]
  have hTt : Ttilde = Matrix.diagonal ![qi, -qj] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> apply Quaternion.ext <;>
      simp [Ttilde, X, T, Xinv, qi, qj]
  have hdiag_left : ∀ d0 d1 : ℍ[ℝ],
      (Matrix.diagonal ![d0, d1]).leftEigenvalues = ({d0, d1} : Set ℍ[ℝ]) := fun d0 d1 ↦ by
    ext s
    rw [Matrix.mem_leftEigenvalues_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv⟩
      rw [Matrix.isLeftEigenpair_iff] at hv
      have h0 := congr_fun hv.2 0
      have h1 := congr_fun hv.2 1
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      by_cases hv_0 : v 0 = 0
      · have hv_1 : v 1 ≠ 0 := fun h ↦ hv.1 (funext fun k ↦ by fin_cases k <;> simp [hv_0, h])
        exact Or.inr (mul_right_cancel₀ hv_1 h1.symm)
      · exact Or.inl (mul_right_cancel₀ hv_0 h0.symm)
    · rintro (rfl | rfl)
      · refine ⟨![(1 : ℍ[ℝ]), 0], ?_⟩
        rw [Matrix.isLeftEigenpair_iff]
        refine ⟨fun h ↦ one_ne_zero (α := ℍ[ℝ]) (by simpa using congr_fun h (0 : Fin 2)), ?_⟩
        funext k; fin_cases k <;> simp [Matrix.mulVec_diagonal]
      · refine ⟨![(0 : ℍ[ℝ]), 1], ?_⟩
        rw [Matrix.isLeftEigenpair_iff]
        refine ⟨fun h ↦ one_ne_zero (α := ℍ[ℝ]) (by simpa using congr_fun h (1 : Fin 2)), ?_⟩
        funext k; fin_cases k <;> simp [Matrix.mulVec_diagonal]
  have hL1 : T.leftEigenvalues = ({qi, qj} : Set ℍ[ℝ]) := hdiag_left qi qj
  have hL2 : Ttilde.leftEigenvalues = ({qi, -qj} : Set ℍ[ℝ]) := by
    rw [hTt]; exact hdiag_left qi (-qj)
  have hne : T.leftEigenvalues ≠ Ttilde.leftEigenvalues := by
    intro heq
    have hmem : qj ∈ Ttilde.leftEigenvalues := by rw [← heq, hL1]; simp
    rw [hL2, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h
    · have := congrArg QuaternionAlgebra.imI h; simp [qi, qj] at this
    · have hbad : (1 : ℝ) = -1 := by simpa [qj] using congrArg QuaternionAlgebra.imJ h
      linarith
  exact ⟨hT_unit, hX_unit, hXX, hXX', hTt, hL1, hL2, hne⟩

/-- Natural-power spectral mapping for the $S$-spectrum and right eigenvalues: for every
$T \in M_m(\mathbb{H})$ and $n \in \mathbb{N}$,
$\sigma_R(T^n) = \sigma_S(T^n) = \{s^n \mid s \in \sigma_S(T)\}$. -/
theorem sSpectrum_pow_nat {m : Type*} [Fintype m] [DecidableEq m]
    (T : Matrix m m ℍ[ℝ]) (n : ℕ) :
    (T ^ n).rightEigenvalues = Quaternion.sSpectrum (Matrix m m ℍ[ℝ]) (T ^ n) ∧
      Quaternion.sSpectrum (Matrix m m ℍ[ℝ]) (T ^ n) =
        (fun s : ℍ[ℝ] ↦ s ^ n) '' Quaternion.sSpectrum (Matrix m m ℍ[ℝ]) T :=
  ⟨(Matrix.sSpectrum_eq_rightEigenvalues (T ^ n)).symm, Matrix.sSpectrum_pow T n⟩

/-- Natural-power spectral mapping for the right eigenvalue set: for every
$T \in M_m(\mathbb{H})$ and $n \in \mathbb{N}$,
$\sigma_R(T^n) = \{s^n \mid s \in \sigma_R(T)\}$. -/
theorem rightEigenvalues_pow_nat {m : Type*} [Fintype m] [DecidableEq m]
    (T : Matrix m m ℍ[ℝ]) (n : ℕ) :
    (T ^ n).rightEigenvalues = (fun s : ℍ[ℝ] ↦ s ^ n) '' T.rightEigenvalues :=
  Matrix.rightEigenvalues_pow T n

/-- Integer-power spectral mapping for invertible quaternionic matrices: for every
$U \in \mathrm{GL}_m(\mathbb{H})$ and $n \in \mathbb{Z}$,
$\sigma_R(U^n) = \sigma_S(U^n) = \{s^n \mid s \in \sigma_S(U)\}$. -/
theorem sSpectrum_zpow_units {m : Type*} [Fintype m] [DecidableEq m]
    (U : (Matrix m m ℍ[ℝ])ˣ) (n : ℤ) :
    ((U ^ n : (Matrix m m ℍ[ℝ])ˣ) : Matrix m m ℍ[ℝ]).rightEigenvalues =
        Quaternion.sSpectrum (Matrix m m ℍ[ℝ])
          ((U ^ n : (Matrix m m ℍ[ℝ])ˣ) : Matrix m m ℍ[ℝ]) ∧
      Quaternion.sSpectrum (Matrix m m ℍ[ℝ])
          ((U ^ n : (Matrix m m ℍ[ℝ])ˣ) : Matrix m m ℍ[ℝ]) =
        (fun s : ℍ[ℝ] ↦ s ^ n) ''
          Quaternion.sSpectrum (Matrix m m ℍ[ℝ]) (U : Matrix m m ℍ[ℝ]) :=
  ⟨(Matrix.sSpectrum_eq_rightEigenvalues _).symm, Matrix.sSpectrum_units_zpow U n⟩

/-- Integer-power spectral mapping for right eigenvalues of invertible quaternionic matrices:
for every $U \in \mathrm{GL}_m(\mathbb{H})$ and $n \in \mathbb{Z}$,
$\sigma_R(U^n) = \{s^n \mid s \in \sigma_R(U)\}$. -/
theorem rightEigenvalues_zpow_units {m : Type*} [Fintype m] [DecidableEq m]
    (U : (Matrix m m ℍ[ℝ])ˣ) (n : ℤ) :
    ((U ^ n : (Matrix m m ℍ[ℝ])ˣ) : Matrix m m ℍ[ℝ]).rightEigenvalues =
      (fun s : ℍ[ℝ] ↦ s ^ n) '' (U : Matrix m m ℍ[ℝ]).rightEigenvalues :=
  Matrix.rightEigenvalues_units_zpow U n

/-- Failure of power spectral mapping for the left eigenvalue set $\sigma_L$ in
$U(1,1;\mathbb{H})$: for
$T = \begin{bmatrix} \sqrt{2} & \mathbf{i} \\ -\mathbf{i} & \sqrt{2} \end{bmatrix}
\in U(1,1;\mathbb{H})$, $T^2 = \begin{bmatrix} 3 & 2\sqrt{2}\,\mathbf{i} \\
-2\sqrt{2}\,\mathbf{i} & 3 \end{bmatrix}$,
$\sigma_L(T) = \{s \in \mathbb{H} \mid s_1 = 0,\; (s_0 - \sqrt{2})^2 + s_2^2 + s_3^2 = 1\}$,
$\sigma_L(T^2) = \{t \in \mathbb{H} \mid t_1 = 0,\; (t_0 - 3)^2 + t_2^2 + t_3^2 = 8\}$, and
$\sigma_L(T^2) \neq \{s^2 \mid s \in \sigma_L(T)\}$. -/
theorem leftSpectrum_sq_not_image_witness :
    let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let r2 : ℝ := Real.sqrt 2
    let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![(r2 : ℍ[ℝ]), qi; -qi, (r2 : ℍ[ℝ])]
    IsJUnitaryQuat T ∧
      T ^ 2 = !![(3 : ℍ[ℝ]), (2 * r2) • qi; -(2 * r2) • qi, (3 : ℍ[ℝ])] ∧
      T.leftEigenvalues =
        { s : ℍ[ℝ] | s.imI = 0 ∧ (s.re - r2) ^ 2 + s.imJ ^ 2 + s.imK ^ 2 = 1 } ∧
      (T ^ 2).leftEigenvalues =
        { t : ℍ[ℝ] | t.imI = 0 ∧ (t.re - 3) ^ 2 + t.imJ ^ 2 + t.imK ^ 2 = 8 } ∧
      (T ^ 2).leftEigenvalues ≠ (fun s : ℍ[ℝ] ↦ s ^ 2) '' T.leftEigenvalues := by
  intro qi r2 T
  have hsq2 : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hqi_norm : ‖qi‖ = 1 :=
    (quat_norm_eq_one_iff qi).mpr (by rw [quat_norm_sq_eq']; simp [qi])
  have hT_unit : IsJUnitaryQuat T := by
    rw [isJUnitaryQuat_iff_entry_conditions]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp [T, norm_neg, hqi_norm]
    · have hr2_norm : ‖(r2 : ℍ[ℝ])‖ ^ 2 = 2 := by
        rw [quat_norm_sq_eq']; simp [hsq2]
      simp only [T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, norm_neg, hqi_norm, one_pow, hr2_norm]
      norm_num
    · ext <;> simp [T, qi]
    · ext <;> simp [T, qi]
  have hT2 : T ^ 2 = !![(3 : ℍ[ℝ]), (2 * r2) • qi; -(2 * r2) • qi, (3 : ℍ[ℝ])] := by
    have h3 : (3 : ℍ[ℝ]) = ⟨3, 0, 0, 0⟩ := rfl
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> apply Quaternion.ext <;>
      simp [sq, T, qi, Matrix.mul_apply, Fin.sum_univ_two, h3]
    · nlinarith [hsq2]
    · ring
    · ring
    · nlinarith [hsq2]
  have h_left_skew : ∀ (a c : ℝ) (hc : c ≠ 0),
      (!![(a : ℍ[ℝ]), c • qi; -c • qi, (a : ℍ[ℝ])]).leftEigenvalues =
        { s : ℍ[ℝ] | s.imI = 0 ∧ (s.re - a) ^ 2 + s.imJ ^ 2 + s.imK ^ 2 = c ^ 2 } := by
    intro a c hc
    let M : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![(a : ℍ[ℝ]), c • qi; -c • qi, (a : ℍ[ℝ])]
    ext s
    rw [Matrix.mem_leftEigenvalues_iff, Set.mem_ofPred_eq]
    have hcqi : c • qi ≠ 0 := by
      intro h0
      exact hc (by simpa [qi] using congrArg QuaternionAlgebra.imI h0)
    have hqi_sq : qi * qi = -1 := by ext <;> simp [qi]
    have hinv_cqi : (c • qi)⁻¹ = -(c⁻¹ • qi) := by
      have hmul : -(c⁻¹ • qi) * (c • qi) = 1 := by
        rw [neg_mul, smul_mul_assoc, mul_smul_comm, hqi_sq, smul_smul, inv_mul_cancel₀ hc,
          one_smul, neg_neg]
      exact inv_eq_of_mul_eq_one_left hmul
    have hquad_cond : ∀ w : ℍ[ℝ],
        (((-c • qi) + w * (c⁻¹ • qi) * w = 0) ↔
          (w.imI = 0 ∧ w.re ^ 2 + w.imJ ^ 2 + w.imK ^ 2 = c ^ 2)) := fun w ↦ by
      have hmul : w * (c⁻¹ • qi) * w = c⁻¹ • (w * qi * w) := by
        rw [mul_smul_comm, smul_mul_assoc]
      have hsub_eq : (-c • qi) + w * (c⁻¹ • qi) * w =
          (c⁻¹ : ℝ) • (-((c ^ 2 : ℝ) • qi) + w * qi * w) := by
        have hc_eq : (c⁻¹ : ℝ) • ((c ^ 2 : ℝ) • qi) = c • qi := by
          rw [smul_smul, sq]; field_simp [hc]
        rw [hmul, smul_add, smul_neg, hc_eq, neg_smul]
      have hzero_iff : (-c • qi) + w * (c⁻¹ • qi) * w = 0 ↔
          -((c ^ 2 : ℝ) • qi) + w * qi * w = 0 := by
        rw [hsub_eq, smul_eq_zero]
        simp [inv_eq_zero, hc]
      rw [hzero_iff]
      have hcomp : -((c ^ 2 : ℝ) • qi) + w * qi * w =
          ⟨-2 * w.re * w.imI, -c ^ 2 + w.re ^ 2 - w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2,
            -2 * w.imI * w.imJ, -2 * w.imI * w.imK⟩ := by
        ext <;> simp [qi] <;> ring
      rw [hcomp]
      constructor
      · intro h0
        have hre := congrArg QuaternionAlgebra.re h0
        have hi := congrArg QuaternionAlgebra.imI h0
        have hj := congrArg QuaternionAlgebra.imJ h0
        have hk := congrArg QuaternionAlgebra.imK h0
        simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
          QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero] at hre hi hj hk
        have hsum_sq : (w.re ^ 2 + w.imJ ^ 2 + w.imK ^ 2) - w.imI ^ 2 = c ^ 2 := by linarith
        have hcross : w.re * w.imI = 0 ∧ w.imI * w.imJ = 0 ∧ w.imI * w.imK = 0 :=
          ⟨by linarith, by linarith, by linarith⟩
        by_cases hi0 : w.imI = 0
        · rw [hi0, zero_pow two_ne_zero, sub_zero] at hsum_sq
          exact ⟨hi0, hsum_sq⟩
        · have hre0 : w.re = 0 := (mul_eq_zero.mp hcross.1).resolve_right hi0
          have hj0 : w.imJ = 0 := (mul_eq_zero.mp hcross.2.1).resolve_left hi0
          have hk0 : w.imK = 0 := (mul_eq_zero.mp hcross.2.2).resolve_left hi0
          rw [hre0, hj0, hk0] at hsum_sq
          exfalso
          nlinarith [sq_nonneg w.imI, sq_pos_iff.mpr hc]
      · rintro ⟨hi0, hnorm⟩
        ext <;> simp [hi0]
        linarith
    constructor
    · rintro ⟨v, hv⟩
      rw [Matrix.isLeftEigenpair_iff] at hv
      have hr0 := congr_fun hv.2 0
      have hr1 := congr_fun hv.2 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul] at hr0 hr1
      let w : ℍ[ℝ] := (a : ℍ[ℝ]) - s
      have he0 : w * v 0 + (c • qi) * v 1 = 0 := by
        dsimp [w]
        rw [sub_mul]
        calc
          (a : ℍ[ℝ]) * v 0 - s * v 0 + (c • qi) * v 1
            = ((a : ℍ[ℝ]) * v 0 + (c • qi) * v 1) - s * v 0 := by abel
          _ = s * v 0 - s * v 0 := by rw [hr0]
          _ = 0 := sub_self _
      have he1 : (-c • qi) * v 0 + w * v 1 = 0 := by
        dsimp [w]
        rw [sub_mul]
        calc
          (-c • qi) * v 0 + ((a : ℍ[ℝ]) * v 1 - s * v 1)
            = ((-c • qi) * v 0 + (a : ℍ[ℝ]) * v 1) - s * v 1 := by abel
          _ = s * v 1 - s * v 1 := by rw [hr1]
          _ = 0 := sub_self _
      have hv0_ne : v 0 ≠ 0 := by
        intro h0
        rw [h0, mul_zero, zero_add] at he0
        have hv1_0 : v 1 = 0 := (mul_eq_zero.mp he0).resolve_left hcqi
        exact hv.1 (funext fun k ↦ by fin_cases k <;> simp [h0, hv1_0])
      have hv1_eq : v 1 = (c⁻¹ • qi) * w * v 0 := by
        have h1 := congrArg (fun q ↦ (c • qi)⁻¹ * q) he0
        have h2 : (c • qi)⁻¹ * ((c • qi) * v 1) + (c • qi)⁻¹ * (w * v 0) = 0 := by
          simpa [mul_add, add_comm] using h1
        rw [← mul_assoc, inv_mul_cancel₀ hcqi, one_mul, hinv_cqi, neg_mul, add_eq_zero_iff_eq_neg,
          neg_neg] at h2
        simpa [mul_assoc] using h2
      have hquad : ((-c • qi) + w * (c⁻¹ • qi) * w) * v 0 = 0 := by
        calc
          ((-c • qi) + w * (c⁻¹ • qi) * w) * v 0
            = (-c • qi) * v 0 + w * ((c⁻¹ • qi) * w * v 0) := by
                rw [add_mul]; simp only [mul_assoc]
          _ = (-c • qi) * v 0 + w * v 1 := by rw [← hv1_eq]
          _ = 0 := he1
      have hquad0 : (-c • qi) + w * (c⁻¹ • qi) * w = 0 :=
        (mul_eq_zero.mp hquad).resolve_right hv0_ne
      obtain ⟨hwi, hwn⟩ := (hquad_cond w).mp hquad0
      have hw_comp : w.imI = -s.imI ∧ w.re = a - s.re ∧ w.imJ = -s.imJ ∧ w.imK = -s.imK := by
        simp [w]
      refine ⟨by linarith, ?_⟩
      rw [hw_comp.2.1, hw_comp.2.2.1, hw_comp.2.2.2] at hwn
      linarith
    · rintro ⟨hi0, hnorm⟩
      let w : ℍ[ℝ] := (a : ℍ[ℝ]) - s
      have hw_cond : w.imI = 0 ∧ w.re ^ 2 + w.imJ ^ 2 + w.imK ^ 2 = c ^ 2 := by
        simp only [w, QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
          QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub, Quaternion.re_coe,
          Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, zero_sub]
        exact ⟨by linarith, by linarith⟩
      have hquad0 : (-c • qi) + w * (c⁻¹ • qi) * w = 0 := (hquad_cond w).mpr hw_cond
      let v : Fin 2 → ℍ[ℝ] := ![1, (c⁻¹ • qi) * w]
      refine ⟨v, ?_⟩
      rw [Matrix.isLeftEigenpair_iff]
      refine ⟨fun h0 ↦ one_ne_zero (α := ℍ[ℝ]) (by simpa [v] using congr_fun h0 (0 : Fin 2)), ?_⟩
      funext k
      fin_cases k
      · dsimp [M, v]
        simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
        have hc_inv : (c • qi) * ((c⁻¹ • qi) * w) = -w := by
          rw [← mul_assoc, smul_mul_assoc, mul_smul_comm, hqi_sq, smul_smul, mul_inv_cancel₀ hc,
            one_smul, neg_one_mul]
        rw [hc_inv]
        dsimp [w]
        abel
      · dsimp [M, v]
        simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_one]
        have h2 : (a : ℍ[ℝ]) * ((c⁻¹ • qi) * w) = s * ((c⁻¹ • qi) * w) + w * ((c⁻¹ • qi) * w) := by
          have : (a : ℍ[ℝ]) = s + w := by dsimp [w]; abel
          rw [this, add_mul]
        have h3 : (-c • qi) + w * ((c⁻¹ • qi) * w) = 0 := by simpa [mul_assoc] using hquad0
        calc
          (-c • qi) + (a : ℍ[ℝ]) * ((c⁻¹ • qi) * w)
            = (-c • qi) + (s * ((c⁻¹ • qi) * w) + w * ((c⁻¹ • qi) * w)) := by rw [h2]
          _ = s * ((c⁻¹ • qi) * w) + ((-c • qi) + w * ((c⁻¹ • qi) * w)) := by abel
          _ = s * ((c⁻¹ • qi) * w) := by rw [h3, add_zero]
  have hL1 : T.leftEigenvalues =
      { s : ℍ[ℝ] | s.imI = 0 ∧ (s.re - r2) ^ 2 + s.imJ ^ 2 + s.imK ^ 2 = 1 } := by
    have hM : T = !![(r2 : ℍ[ℝ]), (1 : ℝ) • qi; -(1 : ℝ) • qi, (r2 : ℍ[ℝ])] := by
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [T, qi]
    rw [hM, h_left_skew r2 1 one_ne_zero]
    simp
  have hL2 : (T ^ 2).leftEigenvalues =
      { t : ℍ[ℝ] | t.imI = 0 ∧ (t.re - 3) ^ 2 + t.imJ ^ 2 + t.imK ^ 2 = 8 } := by
    rw [hT2]
    have h8 : (2 * r2) ^ 2 = 8 := by nlinarith [hsq2]
    have hne : 2 * r2 ≠ 0 := by positivity
    have h3 : (3 : ℍ[ℝ]) = ((3 : ℝ) : ℍ[ℝ]) := rfl
    simpa [h3, h8] using h_left_skew 3 (2 * r2) hne
  have hne : (T ^ 2).leftEigenvalues ≠ (fun s : ℍ[ℝ] ↦ s ^ 2) '' T.leftEigenvalues := by
    intro heq
    let t0 : ℍ[ℝ] := ⟨3, 0, 2 * r2, 0⟩
    have ht0 : t0 ∈ (T ^ 2).leftEigenvalues := by
      rw [hL2]
      refine ⟨rfl, ?_⟩
      dsimp [t0]
      nlinarith [hsq2]
    rw [heq] at ht0
    obtain ⟨s, hs, hs_sq⟩ := ht0
    rw [hL1] at hs
    rcases hs with ⟨hsi, hsn⟩
    have hre_sq : (s ^ 2).re = 3 := by
      have := congrArg QuaternionAlgebra.re hs_sq; simpa [t0] using this
    have hj_sq : (s ^ 2).imJ = 2 * r2 := by
      have := congrArg QuaternionAlgebra.imJ hs_sq; simpa [t0] using this
    have hk_sq : (s ^ 2).imK = 0 := by
      have := congrArg QuaternionAlgebra.imK hs_sq; simpa [t0] using this
    have hcomp_sq : (s ^ 2).re = s.re ^ 2 - s.imJ ^ 2 - s.imK ^ 2 ∧
        (s ^ 2).imJ = 2 * s.re * s.imJ ∧ (s ^ 2).imK = 2 * s.re * s.imK := by
      simp only [sq, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hsi]
      refine ⟨by ring, by ring, by ring⟩
    have hs_re_ne : s.re ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at hcomp_sq
      have : 0 = 2 * r2 := by linarith [hcomp_sq.2.1, hj_sq]
      have : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hsk0 : s.imK = 0 := by
      have : 2 * s.re * s.imK = 0 := by linarith [hcomp_sq.2.2, hk_sq]
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hs_re_ne)
    rw [hsk0] at hsn hcomp_sq
    have h1 : s.re ^ 2 - s.imJ ^ 2 = 3 := by linarith [hcomp_sq.1, hre_sq]
    have h2 : (s.re - r2) ^ 2 + s.imJ ^ 2 = 1 := by linarith
    have hquad_s : s.re ^ 2 - r2 * s.re - 1 = 0 := by linarith
    have h_sum_j : s.imJ ^ 2 = s.re ^ 2 - 3 := by linarith
    have h_sj_val : s.re * s.imJ = r2 := by linarith [hcomp_sq.2.1, hj_sq]
    have hprod_sq : s.re ^ 2 * (s.re ^ 2 - 3) = 2 := by
      calc s.re ^ 2 * (s.re ^ 2 - 3) = (s.re * s.imJ) ^ 2 := by rw [← h_sum_j]; ring
      _ = r2 ^ 2 := by rw [h_sj_val]
      _ = 2 := hsq2
    have h_sq_eq : s.re ^ 2 = r2 * s.re + 1 := by linarith
    have h_pow4 : s.re ^ 4 = 4 * s.re ^ 2 - 1 := by
      calc s.re ^ 4 = (s.re ^ 2) ^ 2 := by ring
      _ = (r2 * s.re + 1) ^ 2 := by rw [h_sq_eq]
      _ = r2 ^ 2 * s.re ^ 2 + 2 * (r2 * s.re) + 1 := by ring
      _ = 2 * s.re ^ 2 + 2 * (s.re ^ 2 - 1) + 1 := by
            rw [hsq2, show r2 * s.re = s.re ^ 2 - 1 by linarith]
      _ = 4 * s.re ^ 2 - 1 := by ring
    have hs_re_sq3 : s.re ^ 2 = 3 := by
      have hsub4 : s.re ^ 4 - 3 * s.re ^ 2 = 2 := by linear_combination hprod_sq
      have hsub4' : (4 * s.re ^ 2 - 1) - 3 * s.re ^ 2 = 2 := by linarith [h_pow4, hsub4]
      linarith
    have hs_re_sq_bad : s.re ^ 2 = 2 * r2 * s.re + 1 := by
      have h1_sq : (r2 * s.re) ^ 2 = (s.re ^ 2 - 1) ^ 2 := by
        rw [show r2 * s.re = s.re ^ 2 - 1 by linarith]
      rw [hs_re_sq3] at h1_sq
      nlinarith [hsq2]
    nlinarith [hs_re_sq3, hsq2, hquad_s]
  exact ⟨hT_unit, hT2, hL1, hL2, hne⟩

private theorem quat_sq_minimal_eq_zero (q : ℍ[ℝ]) :
    q ^ 2 - (2 * q.re) • q + (‖q‖ ^ 2) • (1 : ℍ[ℝ]) = 0 := by
  have hns : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := quat_norm_sq_eq' q
  ext <;> simp [sq, hns] <;> ring

private theorem rightEigenvalues_mem_iff_quadratic_fin_two (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (s : ℍ[ℝ]) :
    s ∈ T.rightEigenvalues ↔
      ∃ v : Fin 2 → ℍ[ℝ], v ≠ 0 ∧
        (T ^ 2 - (2 * s.re) • T + (‖s‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ])) *ᵥ v = 0 := by
  rw [← Matrix.sPointSpectrum_eq_rightEigenvalues, Matrix.mem_sPointSpectrum_iff,
    Quaternion.sQuadraticPencil_def]

private theorem u11h_quat_quadratic_zero_iff {q s : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    q ^ 2 - (2 * s.re) • q + (‖s‖ ^ 2) • (1 : ℍ[ℝ]) = 0 ↔
      ‖s‖ = 1 ∧ s.re = q.re := by
  have hmin := quat_sq_minimal_eq_zero q
  rw [hq, one_pow, one_smul] at hmin
  have hdiff : q ^ 2 - (2 * s.re) • q + (‖s‖ ^ 2) • (1 : ℍ[ℝ]) =
      (2 * (q.re - s.re)) • q + ((‖s‖ ^ 2 - 1 : ℝ)) • (1 : ℍ[ℝ]) := by
    have hq2 : q ^ 2 = (2 * q.re) • q - (1 : ℍ[ℝ]) := by
      have h0 : q ^ 2 - (2 * q.re) • q + (1 : ℍ[ℝ]) = 0 := hmin
      calc q ^ 2 = (q ^ 2 - (2 * q.re) • q + (1 : ℍ[ℝ])) + ((2 * q.re) • q - (1 : ℍ[ℝ])) := by
            abel
        _ = (2 * q.re) • q - (1 : ℍ[ℝ]) := by rw [h0, zero_add]
    rw [hq2]
    ext <;> simp <;> ring
  constructor
  · intro h0
    rw [hdiff] at h0
    have hi := congrArg QuaternionAlgebra.imI h0
    have hj := congrArg QuaternionAlgebra.imJ h0
    have hk := congrArg QuaternionAlgebra.imK h0
    have hr := congrArg QuaternionAlgebra.re h0
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_smul,
      QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_smul, smul_eq_mul,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one,
      QuaternionAlgebra.imK_one, mul_zero, add_zero, mul_one,
      QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero,
      QuaternionAlgebra.imK_zero] at hr hi hj hk
    by_cases him : q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0
    · have hqre2 : q.re ^ 2 = 1 := by
        have := quat_norm_sq_eq' q
        rw [hq, one_pow, him.1, him.2.1, him.2.2] at this
        linarith
      have hre_eq : s.re = q.re := by
        have hs_re2 : ‖s‖ ^ 2 = s.re ^ 2 + (s.imI ^ 2 + s.imJ ^ 2 + s.imK ^ 2) := by
          rw [quat_norm_sq_eq']; ring
        have hpos : (q.re - s.re) ^ 2 + (s.imI ^ 2 + s.imJ ^ 2 + s.imK ^ 2) = 0 := by
          nlinarith [hr, hqre2, hs_re2]
        have h1 : (q.re - s.re) ^ 2 = 0 := by
          nlinarith [sq_nonneg (q.re - s.re), sq_nonneg s.imI, sq_nonneg s.imJ, sq_nonneg s.imK]
        linarith [sq_eq_zero_iff.mp h1]
      have hs_norm : ‖s‖ ^ 2 = 1 := by
        have h1 : 2 * (q.re - s.re) * q.re + (‖s‖ ^ 2 - 1) = 0 := hr
        rw [hre_eq, sub_self, mul_zero, zero_mul, zero_add, sub_eq_zero] at h1
        exact h1
      exact ⟨(quat_norm_eq_one_iff s).mpr hs_norm, hre_eq⟩
    · have him_ne : q.imI ≠ 0 ∨ q.imJ ≠ 0 ∨ q.imK ≠ 0 := by
        by_contra h
        push Not at h
        exact him h
      have hcoeff : 2 * (q.re - s.re) = 0 := by
        rcases him_ne with h1 | h1 | h1
        · exact (mul_eq_zero.mp hi).resolve_right h1
        · exact (mul_eq_zero.mp hj).resolve_right h1
        · exact (mul_eq_zero.mp hk).resolve_right h1
      have hre_eq : s.re = q.re := by linarith
      rw [hcoeff, zero_mul, zero_add] at hr
      have hs_norm : ‖s‖ ^ 2 = 1 := by linarith
      exact ⟨(quat_norm_eq_one_iff s).mpr hs_norm, hre_eq⟩
  · rintro ⟨hs1, hsre⟩
    rw [hdiff, hsre, hs1]
    simp

/-- Right eigenvalue set in the diagonal Cao–Parker–Wang branch ($b = c = 0$): for
$T = \mathrm{diag}(a, d) \in U(1,1;\mathbb{H})$,
$\sigma_R(T) = \{s \in \mathbb{H} \mid \|s\| = 1 \wedge (s_0 = a_0 \vee s_0 = d_0)\}$. -/
theorem rightEigenvalues_u11h_branch_I {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hb : T 0 1 = 0) (hc : T 1 0 = 0) :
    T.rightEigenvalues =
      { s : ℍ[ℝ] | ‖s‖ = 1 ∧ (s.re = (T 0 0).re ∨ s.re = (T 1 1).re) } := by
  obtain ⟨had, _, hac, _, _⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  have ha : ‖T 0 0‖ = 1 := by
    have h1 : ‖T 0 0‖ ^ 2 = 1 := by
      have : ‖T 1 0‖ = 0 := by simp [hc]
      rw [this, zero_pow two_ne_zero, sub_zero] at hac; exact hac
    exact (quat_norm_eq_one_iff (T 0 0)).mpr h1
  have hd : ‖T 1 1‖ = 1 := by rw [← had, ha]
  have hT_diag : T = Matrix.diagonal ![T 0 0, T 1 1] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [hb, hc]
  ext s
  rw [rightEigenvalues_mem_iff_quadratic_fin_two, Set.mem_ofPred_eq]
  have hQ : ∀ v : Fin 2 → ℍ[ℝ],
      (T ^ 2 - (2 * s.re) • T + (‖s‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ])) *ᵥ v =
        ![(T 0 0 ^ 2 - (2 * s.re) • T 0 0 + (‖s‖ ^ 2) • (1 : ℍ[ℝ])) * v 0,
          (T 1 1 ^ 2 - (2 * s.re) • T 1 1 + (‖s‖ ^ 2) • (1 : ℍ[ℝ])) * v 1] := by
    intro v
    conv_lhs => rw [hT_diag]
    funext i; fin_cases i <;>
    · simp [sq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_mul, add_mul]
  constructor
  · rintro ⟨v, hv0, hv⟩
    rw [hQ] at hv
    have hv0' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext fun k ↦ by fin_cases k <;> simp [h.1, h.2])
    rcases hv0' with h0 | h1
    · have hrow0 : (T 0 0 ^ 2 - (2 * s.re) • T 0 0 + (‖s‖ ^ 2) • (1 : ℍ[ℝ])) * v 0 = 0 :=
        congr_fun hv 0
      have hq0 := (mul_eq_zero.mp hrow0).resolve_right h0
      obtain ⟨hs1, hsre⟩ := (u11h_quat_quadratic_zero_iff ha).mp hq0
      exact ⟨hs1, Or.inl hsre⟩
    · have hrow1 : (T 1 1 ^ 2 - (2 * s.re) • T 1 1 + (‖s‖ ^ 2) • (1 : ℍ[ℝ])) * v 1 = 0 :=
        congr_fun hv 1
      have hq1 := (mul_eq_zero.mp hrow1).resolve_right h1
      obtain ⟨hs1, hsre⟩ := (u11h_quat_quadratic_zero_iff hd).mp hq1
      exact ⟨hs1, Or.inr hsre⟩
  · rintro ⟨hs1, hre | hre⟩
    · refine ⟨![1, 0],
        fun h ↦ one_ne_zero (α := ℍ[ℝ]) (by simpa using congr_fun h (0 : Fin 2)), ?_⟩
      rw [hQ]
      have hq0 := (u11h_quat_quadratic_zero_iff ha).mpr ⟨hs1, hre⟩
      funext i; fin_cases i <;> simp [hq0]
    · refine ⟨![0, 1],
        fun h ↦ one_ne_zero (α := ℍ[ℝ]) (by simpa using congr_fun h (1 : Fin 2)), ?_⟩
      rw [hQ]
      have hq1 := (u11h_quat_quadratic_zero_iff hd).mpr ⟨hs1, hre⟩
      funext i; fin_cases i <;> simp [hq1]

end Section22Invariance

end Papers.arxiv_2306_12052
