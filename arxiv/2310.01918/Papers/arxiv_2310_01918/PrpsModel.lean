module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_01918.Theorem1

import all Papers.arxiv_2310_01918.Model
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# PRPS Model Reduction, Noise Bounds, and Two-Tier `k ≤ k₀` Perturbation Bridge

Formalizes Section 4 (`(eq:LMM0)–(eq:Mr)` and averaging assumptions `(a)–(b)`) and the PRPS
reduction, noise-order, and `1 ≤ k ≤ k₀` two-tier perturbation lemmas of Section 6
(`Proof of Theorem 5`, `(eq:prps_ed)–(eq:ub_Aa)`, `aism.tex`,
`arXiv:2310.01918v2`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

section ModelAPI
private lemma onesCol_apply (m : ℕ) (i : Fin m) (j : Fin 1) : onesCol m i j = 1 := rfl
private lemma negControlSubmatrix_eq {m n n_c : ℕ} (hnc : n_c ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ := rfl
private lemma nonControlSubmatrix_eq {m n n_c : ℕ} (hnc : n_c ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    nonControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨n_c + j.1, by omega⟩ := rfl
private lemma lambdaMinWithin_eq {m s k : ℕ} (hk : 0 < k) {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) : lambdaMinWithin hk hM W =
      let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W).isHermitian.minEigenvalue := rfl
private lemma splitFinEquiv_inl {k₀ k : ℕ} (hk₀ : k₀ ≤ k) (j : Fin k₀) :
    splitFinEquiv hk₀ (Sum.inl j) = ⟨j.1, lt_of_lt_of_le j.2 hk₀⟩ := by
  ext; simp [splitFinEquiv_def]
private lemma splitFinEquiv_inr {k₀ k : ℕ} (hk₀ : k₀ ≤ k) (j : Fin (k - k₀)) :
    splitFinEquiv hk₀ (Sum.inr j) = ⟨k₀ + j.1, by omega⟩ := by ext; simp [splitFinEquiv_def]
end ModelAPI

/-! ### 1. PRPS Matrix Builders and Algebraic Identities -/

section PRPSBuilders
variable {m_pa m_rr s_pr s_rr s_nr p n b₁ b₂ : ℕ}

/-- Re-index rows from `Fin (m_pa + (m_rr + s_nr))` to `Fin ((m_pa + m_rr) + s_nr)` so the
pseudo-assays (`m_pa`) and real replicated assays (`m_rr`) form a single leading block. -/
def prpsAssocRow (Z : Matrix (Fin (m_pa + (m_rr + s_nr))) (Fin n) ℝ) :
    Matrix (Fin ((m_pa + m_rr) + s_nr)) (Fin n) ℝ :=
  Z.submatrix (finCongr (Nat.add_assoc m_pa m_rr s_nr)) id
theorem prpsAssocRow_def (Z : Matrix (Fin (m_pa + (m_rr + s_nr))) (Fin n) ℝ) :
    prpsAssocRow Z = Z.submatrix (finCongr (Nat.add_assoc m_pa m_rr s_nr)) id := by rfl
@[simp] theorem prpsAssocRow_apply (Z : Matrix (Fin (m_pa + (m_rr + s_nr))) (Fin n) ℝ)
    (i : Fin ((m_pa + m_rr) + s_nr)) (j : Fin n) :
    prpsAssocRow Z i j = Z (Fin.cast (Nat.add_assoc m_pa m_rr s_nr) i) j := by rfl

/-- Stack `[A_a * Z₀; Z₀]` vertically and re-associate rows into `(m_pa + m_rr) + s_nr`. -/
def prpsStack (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₀ : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) :
    Matrix (Fin ((m_pa + m_rr) + s_nr)) (Fin n) ℝ := prpsAssocRow (stackRows (A_a * Z₀) Z₀)
theorem prpsStack_def (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₀ : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) :
    prpsStack A_a Z₀ = prpsAssocRow (stackRows (A_a * Z₀) Z₀) := by rfl

/-- Replicated PRPS block mapping matrix `M_r = diag(M_pr, M_rr)` (`(eq:Mr)`). -/
def prpsMr (M_pr : Matrix (Fin m_pa) (Fin s_pr) ℝ) (M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ) :
    Matrix (Fin (m_pa + m_rr)) (Fin (s_pr + s_rr)) ℝ := blockDiag M_pr M_rr
theorem prpsMr_def (M_pr : Matrix (Fin m_pa) (Fin s_pr) ℝ)
    (M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ) : prpsMr M_pr M_rr = blockDiag M_pr M_rr := by rfl

/-- Initial assay mapping matrix `M₀ = diag(M_rr, I_{s_nr})` (`(eq:LMM0)`). -/
def prpsM0 (M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ) (s_nr : ℕ) :
    Matrix (Fin (m_rr + s_nr)) (Fin (s_rr + s_nr)) ℝ :=
  blockDiag M_rr (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)
theorem prpsM0_def (M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ) (s_nr : ℕ) :
    prpsM0 M_rr s_nr = blockDiag M_rr (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ) := by rfl

/-- Combined PRPS mapping matrix `M = diag(M_r, I_{s_nr})` (`(eq:newMXW)`–`(eq:Mr)`). -/
def prpsM (M_pr : Matrix (Fin m_pa) (Fin s_pr) ℝ) (M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ)
    (s_nr : ℕ) : Matrix (Fin ((m_pa + m_rr) + s_nr)) (Fin ((s_pr + s_rr) + s_nr)) ℝ :=
  blockDiag (prpsMr M_pr M_rr) (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)
theorem prpsM_def (M_pr : Matrix (Fin m_pa) (Fin s_pr) ℝ)
    (M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ) (s_nr : ℕ) : prpsM M_pr M_rr s_nr =
      blockDiag (prpsMr M_pr M_rr) (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ) := by rfl

/-- Combined PRPS biology design matrix `X = [X_pr; X₀]` re-associated to `(s_pr + s_rr) + s_nr`. -/
def prpsX (X_pr : Matrix (Fin s_pr) (Fin p) ℝ) (X_0 : Matrix (Fin (s_rr + s_nr)) (Fin p) ℝ) :
    Matrix (Fin ((s_pr + s_rr) + s_nr)) (Fin p) ℝ := prpsAssocRow (stackRows X_pr X_0)
theorem prpsX_def (X_pr : Matrix (Fin s_pr) (Fin p) ℝ)
    (X_0 : Matrix (Fin (s_rr + s_nr)) (Fin p) ℝ) : prpsX X_pr X_0 =
      (stackRows X_pr X_0).submatrix (finCongr (Nat.add_assoc s_pr s_rr s_nr)) id := by rfl

private lemma stackRows_mul {m₁ m₂ q : ℕ} (A : Matrix (Fin m₁) (Fin q) ℝ)
    (B : Matrix (Fin m₂) (Fin q) ℝ) (C : Matrix (Fin q) (Fin n) ℝ) :
    stackRows (A * C) (B * C) = stackRows A B * C := by
  ext i j; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp [stackRows_def, Matrix.mul_apply]
private lemma prpsStack_add (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₁ Z₂ : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) :
    prpsStack A_a (Z₁ + Z₂) = prpsStack A_a Z₁ + prpsStack A_a Z₂ := by
  have h1 : stackRows (A_a * Z₁ + A_a * Z₂) (Z₁ + Z₂) =
      stackRows (A_a * Z₁) Z₁ + stackRows (A_a * Z₂) Z₂ := by
    ext i j; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;> simp [stackRows_def]
  rw [prpsStack_def, prpsStack_def, prpsStack_def, Matrix.mul_add, h1]; ext i j; simp
private lemma prpsStack_mul {q : ℕ} (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₀ : Matrix (Fin (m_rr + s_nr)) (Fin q) ℝ) (B : Matrix (Fin q) (Fin n) ℝ) :
    prpsStack A_a (Z₀ * B) = prpsStack A_a Z₀ * B := by
  rw [prpsStack_def, prpsStack_def, ← Matrix.mul_assoc, stackRows_mul]; ext i j
  simp [Matrix.mul_apply]
private lemma firstRows_add {m₁ m₂ : ℕ} (A B : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ) :
    firstRows (A + B) = firstRows A + firstRows B := by ext i j; simp [firstRows_def]
private lemma firstRows_mul {m₁ m₂ q : ℕ} (A : Matrix (Fin (m₁ + m₂)) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin n) ℝ) : firstRows (A * B) = firstRows A * B := by
  ext i j; simp [firstRows_def, Matrix.mul_apply]
private lemma firstRows_onesCol {m₁ m₂ : ℕ} :
    firstRows (onesCol (m₁ + m₂)) = onesCol m₁ := by ext i j; simp [firstRows_def, onesCol_apply]
private lemma firstRows_stackRows {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) : firstRows (stackRows A B) = A := by
  ext i j; simp [firstRows_def, stackRows_def, ← finSumFinEquiv_apply_left]
private lemma firstRows_blockDiag_mul {m₁ m₂ n₁ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (Z : Matrix (Fin (n₁ + n₂)) (Fin n) ℝ) :
    firstRows (blockDiag A B * Z) = A * firstRows Z := by
  ext i j; simp only [firstRows_def, blockDiag_def, Matrix.submatrix_apply, id_eq,
    Matrix.mul_apply, Fin.sum_univ_add]
  have h0 : ∑ x : Fin n₂, Matrix.fromBlocks A 0 0 B (finSumFinEquiv.symm (Fin.castAdd m₂ i))
      (finSumFinEquiv.symm (Fin.natAdd n₁ x)) * Z (Fin.natAdd n₁ x) j = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp
  rw [h0, add_zero]; simp
private lemma stackRows_eq_split {m₁ m₂ : ℕ} (Z : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ) :
    stackRows (firstRows Z) (Z.submatrix (Fin.natAdd m₁) id) = Z := by
  ext i j; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp [stackRows_def, firstRows_def]
private lemma blockDiag_mul_stackRows {m₁ m₂ n₁ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (X : Matrix (Fin n₁) (Fin n) ℝ)
    (Y : Matrix (Fin n₂) (Fin n) ℝ) :
    blockDiag A B * stackRows X Y = stackRows (A * X) (B * Y) := by
  ext i j; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp [blockDiag_def, stackRows_def, Matrix.mul_apply, Fin.sum_univ_add,
      ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
private lemma prpsAssocRow_stackRows {m₁ m₂ m₃ : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) (C : Matrix (Fin m₃) (Fin n) ℝ) :
    prpsAssocRow (stackRows A (stackRows B C)) = stackRows (stackRows A B) C := by
  ext i j; simp only [prpsAssocRow_apply, stackRows_def, Matrix.submatrix_apply, id_eq]
  rcases finSumFinEquiv.surjective i with ⟨r₁ | r₃, rfl⟩
  · rcases finSumFinEquiv.surjective r₁ with ⟨r₁₁ | r₁₂, rfl⟩
    · rw [show Fin.cast (Nat.add_assoc m₁ m₂ m₃) (finSumFinEquiv (Sum.inl (finSumFinEquiv
        (Sum.inl r₁₁)))) = finSumFinEquiv (Sum.inl r₁₁) from Fin.ext (by simp)]; simp
    · rw [show Fin.cast (Nat.add_assoc m₁ m₂ m₃) (finSumFinEquiv (Sum.inl (finSumFinEquiv
        (Sum.inr r₁₂)))) = finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl r₁₂))) from
        Fin.ext (by simp)]; simp
  · rw [show Fin.cast (Nat.add_assoc m₁ m₂ m₃) (finSumFinEquiv (Sum.inr r₃)) =
      finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr r₃))) from Fin.ext (by simp; omega)]
    simp
private lemma stackRows_zero_transpose_mul {m₁ m₂ k q : ℕ} (A : Matrix (Fin m₁) (Fin k) ℝ)
    (Z : Matrix (Fin (m₁ + m₂)) (Fin q) ℝ) :
    (stackRows A (0 : Matrix (Fin m₂) (Fin k) ℝ))ᵀ * Z = Aᵀ * firstRows Z := by
  ext i j; simp [Matrix.mul_apply, stackRows_def, firstRows_def, Fin.sum_univ_add,
    ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

/-- `prpsMr M_pr M_rr` is a valid mapping matrix when `M_pr` and `M_rr` are. -/
theorem isMappingMatrix_prpsMr {M_pr : Matrix (Fin m_pa) (Fin s_pr) ℝ}
    {M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ} (hM_pr : IsMappingMatrix M_pr)
    (hM_rr : IsMappingMatrix M_rr) : IsMappingMatrix (prpsMr M_pr M_rr) := hM_pr.blockDiag hM_rr

/-- `prpsM0 M_rr s_nr` is a valid mapping matrix when `M_rr` is. -/
theorem isMappingMatrix_prpsM0 {M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ}
    (hM_rr : IsMappingMatrix M_rr) : IsMappingMatrix (prpsM0 M_rr s_nr) :=
  hM_rr.blockDiag (IsMappingMatrix.one s_nr)

/-- `prpsM M_pr M_rr s_nr` is a valid mapping matrix when `M_pr` and `M_rr` are. -/
theorem isMappingMatrix_prpsM {M_pr : Matrix (Fin m_pa) (Fin s_pr) ℝ}
    {M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ} (hM_pr : IsMappingMatrix M_pr)
    (hM_rr : IsMappingMatrix M_rr) : IsMappingMatrix (prpsM M_pr M_rr s_nr) :=
  (isMappingMatrix_prpsMr hM_pr hM_rr).blockDiag (IsMappingMatrix.one s_nr)

/-- Stacking a row-normalized matrix `A_a` (`A_a 1_{m₀} = 1_{m_pa}`) preserves `onesCol`. -/
theorem prpsStack_onesCol {A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ}
    (hA : A_a * onesCol (m_rr + s_nr) = onesCol m_pa) :
    prpsStack A_a (onesCol (m_rr + s_nr)) = onesCol ((m_pa + m_rr) + s_nr) := by
  ext i j; rw [prpsStack_def, prpsAssocRow_apply, stackRows_def, Matrix.submatrix_apply, id_eq, hA]
  obtain ⟨r | r, hr⟩ := finSumFinEquiv.surjective (Fin.cast (Nat.add_assoc m_pa m_rr s_nr) i) <;>
    simp [finSumFinEquiv.symm_apply_eq.mpr hr.symm, onesCol_apply]

/-- Combined design identity `M X = [A_a; I_{m₀}] M₀ X₀` under `(eq:Aa_equ)`. -/
theorem prpsM_mul_prpsX_eq {A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ}
    {M_pr : Matrix (Fin m_pa) (Fin s_pr) ℝ} {M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ}
    {X_pr : Matrix (Fin s_pr) (Fin p) ℝ} {X_0 : Matrix (Fin (s_rr + s_nr)) (Fin p) ℝ}
    (hAa : A_a * (prpsM0 M_rr s_nr * X_0) = M_pr * X_pr) :
    prpsM M_pr M_rr s_nr * prpsX X_pr X_0 = prpsStack A_a (prpsM0 M_rr s_nr * X_0) := by
  let X_rr := firstRows X_0; let X_nr := X_0.submatrix (Fin.natAdd s_rr) id
  have hX0 := stackRows_eq_split X_0
  have hX : prpsX X_pr X_0 = stackRows (stackRows X_pr X_rr) X_nr := by
    change prpsAssocRow (stackRows X_pr X_0) = _; rw [← hX0, prpsAssocRow_stackRows]
  have hM0X0 : prpsM0 M_rr s_nr * X_0 = stackRows (M_rr * X_rr) X_nr := by
    rw [prpsM0_def, ← hX0, blockDiag_mul_stackRows, Matrix.one_mul]
  rw [prpsM_def, prpsMr_def, hX, blockDiag_mul_stackRows, blockDiag_mul_stackRows, Matrix.one_mul,
    prpsStack_def, hAa, hM0X0, prpsAssocRow_stackRows]

section LMM1
variable {k₀ : ℕ} {A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ}
  {M_pr : Matrix (Fin m_pa) (Fin s_pr) ℝ} {M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ}
  {mu : Matrix (Fin 1) (Fin n) ℝ} {X_pr : Matrix (Fin s_pr) (Fin p) ℝ}
  {X_0 : Matrix (Fin (s_rr + s_nr)) (Fin p) ℝ} {beta : Matrix (Fin p) (Fin n) ℝ}
  {W_0 : Matrix (Fin (m_rr + s_nr)) (Fin k₀) ℝ} {α : Matrix (Fin k₀) (Fin n) ℝ}
  {Y_0 ε_0 : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ}
  (hY₀ : Y_0 = onesCol (m_rr + s_nr) * mu + prpsM0 M_rr s_nr * X_0 * beta + W_0 * α + ε_0)
  (hA : IsAveragingMatrix b₁ b₂ A_a) (hAa : A_a * (prpsM0 M_rr s_nr * X_0) = M_pr * X_pr)
include hY₀ hA hAa

/-- Combined PRPS mixed-effects model `(eq:LMM1)` deduced from `(eq:LMM0)` and `(eq:Aa_equ)`. -/
theorem prpsStack_Y0_eq_LMM1 :
    prpsStack A_a Y_0 = onesCol ((m_pa + m_rr) + s_nr) * mu +
      prpsM M_pr M_rr s_nr * prpsX X_pr X_0 * beta + prpsStack A_a W_0 * α +
      prpsStack A_a ε_0 := by
  rw [hY₀, prpsStack_add, prpsStack_add, prpsStack_add, prpsStack_mul,
    prpsStack_onesCol hA.mul_onesCol, prpsStack_mul A_a (prpsM0 M_rr s_nr * X_0) beta,
    ← prpsM_mul_prpsX_eq hAa, prpsStack_mul]

/-- Leading replicated-block equation `Y_r = 1_{m_r} μ + M_r X_r β + W_r α + ε_r`. -/
theorem firstRows_prpsStack_Y0_eq :
    firstRows (prpsStack A_a Y_0) = onesCol (m_pa + m_rr) * mu +
      prpsMr M_pr M_rr * firstRows (prpsX X_pr X_0) * beta +
      firstRows (prpsStack A_a W_0) * α + firstRows (prpsStack A_a ε_0) := by
  rw [prpsStack_Y0_eq_LMM1 hY₀ hA hAa, firstRows_add, firstRows_add, firstRows_add,
    firstRows_mul (onesCol _), firstRows_onesCol, firstRows_mul (_ * _), prpsM_def,
    firstRows_blockDiag_mul, firstRows_mul]

end LMM1
end PRPSBuilders

/-! ### 2. PRPS Spectral-Norm, Cardinality, and Eigenvalue Bridges -/

section PRPSBounds
variable {m_pa m_rr s_r s_nr k₀ n b₁ b₂ : ℕ}

private lemma l2_opNorm_submatrix_rows_le {a b : ℕ} {f : Fin a → Fin b}
    (hf : Function.Injective f) (A : Matrix (Fin b) (Fin n) ℝ) : ‖A.submatrix f id‖ ≤ ‖A‖ := by
  rw [← Matrix.spectralNorm_eq_l2OpNorm]
  refine (Matrix.spectralNorm_le_iff (norm_nonneg A)).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
  have h1 : ‖(A.submatrix f id).toEuclideanLin x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin a, ‖((A.submatrix f id).toEuclideanLin x) i‖ ^ 2
        = ∑ i : Fin a, ‖(A.toEuclideanLin x) (f i)‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          change ‖((A.submatrix f id) *ᵥ x.ofLp) i‖ ^ 2 = ‖(A *ᵥ x.ofLp) (f i)‖ ^ 2
          simp [Matrix.mulVec, dotProduct]
      _ = ∑ j ∈ Finset.univ.image f, ‖(A.toEuclideanLin x) j‖ ^ 2 :=
          (Finset.sum_image (f := fun j : Fin b ↦ ‖(A.toEuclideanLin x) j‖ ^ 2)
            fun _ _ _ _ h ↦ hf h).symm
      _ ≤ ∑ j : Fin b, ‖(A.toEuclideanLin x) j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (by
    simpa [Matrix.spectralNorm_eq_l2OpNorm] using A.norm_toEuclideanLin_le_spectralNorm x) 2)

/-- Row associativity re-indexing preserves the `L2Operator` spectral norm. -/
theorem l2_opNorm_prpsAssocRow (Z : Matrix (Fin (m_pa + (m_rr + s_nr))) (Fin n) ℝ) :
    ‖prpsAssocRow Z‖ = ‖Z‖ := by
  refine le_antisymm (l2_opNorm_submatrix_rows_le (finCongr _).injective Z) ?_
  conv_lhs => rw [show Z = (prpsAssocRow Z).submatrix
    (finCongr (Nat.add_assoc m_pa m_rr s_nr)).symm id by ext; simp [prpsAssocRow_def]]
  exact l2_opNorm_submatrix_rows_le (finCongr _).symm.injective _

/-- Spectral-norm bound `‖prpsStack A_a Z₀‖ ≤ (‖A_a‖ + 1) * ‖Z₀‖` (`(eq:ub_eps)`). -/
theorem l2_opNorm_prpsStack_le (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₀ : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) :
    ‖prpsStack A_a Z₀‖ ≤ (‖A_a‖ + 1) * ‖Z₀‖ := by
  rw [prpsStack_def, l2_opNorm_prpsAssocRow, show stackRows (A_a * Z₀) Z₀ =
      stackRows A_a (1 : Matrix (Fin (m_rr + s_nr)) (Fin (m_rr + s_nr)) ℝ) * Z₀ by
    simpa [Matrix.one_mul] using
      stackRows_mul A_a (1 : Matrix (Fin (m_rr + s_nr)) (Fin (m_rr + s_nr)) ℝ) Z₀]
  exact (l2_opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_vertStack_le A_a)
    (norm_nonneg Z₀))

/-- Averaging-matrix specialization: `‖prpsStack A_a Z₀‖ ≤ (√(b₁ b₂) / 2 + 1) * ‖Z₀‖`. -/
theorem l2_opNorm_prpsStack_le_of_isAveragingMatrix
    {A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ} (hA : IsAveragingMatrix b₁ b₂ A_a)
    (Z₀ : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) :
    ‖prpsStack A_a Z₀‖ ≤ (Real.sqrt ((b₁ : ℝ) * (b₂ : ℝ)) / 2 + 1) * ‖Z₀‖ :=
  (l2_opNorm_prpsStack_le A_a Z₀).trans (mul_le_mul_of_nonneg_right
    (add_le_add hA.l2_opNorm_le le_rfl) (norm_nonneg Z₀))

/-- Submatrix spectral-norm bound `‖firstRows Z‖ ≤ ‖Z‖`. -/
theorem l2_opNorm_firstRows_le {m₁ m₂ : ℕ} (Z : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ) :
    ‖firstRows Z‖ ≤ ‖Z‖ := by
  rw [firstRows_def]
  exact l2_opNorm_submatrix_rows_le (f := Fin.castAdd m₂)
    (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) Z

/-- Double-counting bound `2 * m_pa ≤ b₂ * m₀` for any averaging matrix `A_a : m_pa × m₀`. -/
theorem two_mul_m_pa_le_of_isAveragingMatrix {m₀ : ℕ} {A_a : Matrix (Fin m_pa) (Fin m₀) ℝ}
    (hA : IsAveragingMatrix b₁ b₂ A_a) : 2 * m_pa ≤ b₂ * m₀ := by
  rcases (isAveragingMatrix_def b₁ b₂ A_a).mp hA with ⟨S, hcard, hcol, _⟩
  calc 2 * m_pa = ∑ _g : Fin m_pa, 2 := by simp [mul_comm]
    _ ≤ ∑ g : Fin m_pa, (S g).card := Finset.sum_le_sum fun g _ ↦ (hcard g).1
    _ = ∑ g : Fin m_pa, ∑ i : Fin m₀, (if i ∈ S g then 1 else 0) :=
        Finset.sum_congr rfl fun g _ ↦ by rw [Finset.sum_boole]; simp
    _ = ∑ i : Fin m₀, (Finset.univ.filter fun g : Fin m_pa ↦ i ∈ S g).card := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_boole]; simp
    _ ≤ ∑ _i : Fin m₀, b₂ := Finset.sum_le_sum fun i _ ↦ hcol i
    _ = b₂ * m₀ := by simp [mul_comm]

/-- For `M = blockDiag M_r 1`, within-sample minimum eigenvalue reduces to the replicated block:
`lambdaMinWithin hk₀ hM W = lambdaMinWithin hk₀ hM_r (firstRows W)`. -/
theorem lambdaMinWithin_prpsM_eq (hk₀ : 0 < k₀) {m_r : ℕ}
    {M_r : Matrix (Fin m_r) (Fin s_r) ℝ} (hM_r : IsMappingMatrix M_r)
    (hM : IsMappingMatrix (blockDiag M_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)))
    (W : Matrix (Fin (m_r + s_nr)) (Fin k₀) ℝ) :
    lambdaMinWithin hk₀ hM W = lambdaMinWithin hk₀ hM_r (firstRows W) := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩; rw [lambdaMinWithin_eq, lambdaMinWithin_eq]
  have hPW : repPerp (blockDiag M_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)) * W =
      stackRows (repPerp M_r * firstRows W) (0 : Matrix (Fin s_nr) (Fin k₀) ℝ) := by
    conv_lhs => rw [(prps_repPerp_and_gram_eq_blockDiag hM_r W).1, ← stackRows_eq_split W]
    rw [blockDiag_mul_stackRows, Matrix.zero_mul]
  have hWtPW : Wᵀ * repPerp (blockDiag M_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)) * W =
      (firstRows W)ᵀ * repPerp M_r * firstRows W := by
    calc Wᵀ * repPerp (blockDiag M_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)) * W
        = Wᵀ * (repPerp (blockDiag M_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)) *
            repPerp (blockDiag M_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ))) * W := by
          rw [repPerp_idempotent hM]
      _ = (repPerp (blockDiag M_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)) * W)ᵀ *
            (repPerp (blockDiag M_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)) * W) := by
          rw [Matrix.transpose_mul, repPerp_transpose]; simp only [Matrix.mul_assoc]
      _ = (repPerp M_r * firstRows W)ᵀ * (repPerp M_r * firstRows W) := by
          rw [hPW, stackRows_zero_transpose_mul, firstRows_stackRows]
      _ = (firstRows W)ᵀ * repPerp M_r * firstRows W := by
          rw [Matrix.transpose_mul, repPerp_transpose]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (repPerp M_r), repPerp_idempotent hM_r]
  exact Matrix.IsHermitian.minEigenvalue_congr hWtPW _ _

/-- Leading-row total eigenvalue satisfies
`lambdaMaxTotal hk₀ (firstRows W) ≤ lambdaMaxTotal hk₀ W`. -/
theorem lambdaMaxTotal_firstRows_le {m₁ m₂ : ℕ} (hk₀ : 0 < k₀)
    (W : Matrix (Fin (m₁ + m₂)) (Fin k₀) ℝ) :
    lambdaMaxTotal hk₀ (firstRows W) ≤ lambdaMaxTotal hk₀ W := by
  rw [lambdaMaxTotal_eq_sq_l2_opNorm, lambdaMaxTotal_eq_sq_l2_opNorm]
  exact pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_firstRows_le W) 2

/-- Replicated-block within-sample minimum eigenvalue is bounded above by the full total
maximum eigenvalue: `lambdaMinWithin hk₀ hM_r (firstRows W) ≤ lambdaMaxTotal hk₀ W`. -/
theorem lambdaMinWithin_firstRows_le_lambdaMaxTotal {m_r m₂ : ℕ} (hk₀ : 0 < k₀)
    {M_r : Matrix (Fin m_r) (Fin s_r) ℝ} (hM_r : IsMappingMatrix M_r)
    (W : Matrix (Fin (m_r + m₂)) (Fin k₀) ℝ) :
    lambdaMinWithin hk₀ hM_r (firstRows W) ≤ lambdaMaxTotal hk₀ W :=
  (lambdaMinWithin_le_lambdaMaxTotal hk₀ hM_r (firstRows W)).trans
    (lambdaMaxTotal_firstRows_le hk₀ W)

end PRPSBounds

/-! ### 3. PRPS Noise Order and `1 ≤ k ≤ k₀` Two-Tier Perturbation Bridge -/

section PRPSNoiseAndBridge

section PrivateBridgeHelpers
private lemma l2_opNorm_safeFirstCols_le_one {m k : ℕ} {S U : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hU : IsRuvEigendecomp S U d) : ‖safeFirstCols U k‖ ≤ 1 := by
  by_cases hk : k ≤ m
  · rw [safeFirstCols_eq_of_le hk, ← Matrix.spectralNorm_eq_l2OpNorm]
    exact (hU.isOrthonormalCols_firstCols hk).spectralNorm_le_one
  · simp [safeFirstCols_def, hk]
private lemma frobNormSq_mul_le_card_inner {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) : frobNormSq (A * C) ≤ (k : ℝ) * (‖A‖ * ‖C‖) ^ 2 := by
  have hC := frobNormSq_le_card_rows_mul_sq_l2_opNorm C; rw [Fintype.card_fin] at hC
  exact (frobNormSq_mul_le_sq_l2_opNorm_mul A C).trans
    ((mul_le_mul_of_nonneg_left hC (sq_nonneg _)).trans_eq (by ring))
private lemma negControlSubmatrix_Y_eq {m s p n n_c k₀ : ℕ} (hnc : n_c ≤ n)
    {Y ε : Matrix (Fin m) (Fin n) ℝ} {mu : Matrix (Fin 1) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin s) ℝ} {X : Matrix (Fin s) (Fin p) ℝ} {beta : Matrix (Fin p) (Fin n) ℝ}
    {W : Matrix (Fin m) (Fin k₀) ℝ} {α : Matrix (Fin k₀) (Fin n) ℝ}
    (hY : Y = onesCol m * mu + M * X * beta + W * α + ε)
    (hβ : negControlSubmatrix hnc beta = 0) : negControlSubmatrix hnc Y =
      onesCol m * negControlSubmatrix hnc mu + W * negControlSubmatrix hnc α +
        negControlSubmatrix hnc ε := by
  ext i j
  have hβj : ∀ r : Fin p, beta r ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ = 0 := fun r ↦ by
    simpa [negControlSubmatrix_eq] using congrFun (congrFun hβ r) j
  simp [negControlSubmatrix_eq, hY, Matrix.mul_apply, hβj]
private lemma isRuvEigendecomp_diag_nonneg_of_posSemidef {m : ℕ} {S U : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hS : S.PosSemidef) (hU : IsRuvEigendecomp S U d) : ∀ i : Fin m, 0 ≤ d i :=
  fun i ↦ (hU.diag_eq_eigenvalues₀ hS.isHermitian i).symm ▸ hS.eigenvalues₀_nonneg ⟨i.1, by simp⟩
private lemma firstRows_negControlSubmatrix {m₁ m₂ n n_c : ℕ} (hnc : n_c ≤ n)
    (Z : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ) :
    firstRows (negControlSubmatrix hnc Z) = negControlSubmatrix hnc (firstRows Z) := by
  ext i j; simp [firstRows_def, negControlSubmatrix_eq]
private lemma extendZero_cast_lt {m_r s_nr k : ℕ} (hk_r : k ≤ m_r) (d_r : Fin m_r → ℝ)
    (j : Fin k) : extendZero (s_nr := s_nr) d_r ⟨j.1, lt_of_lt_of_le j.2 (hk_r.trans
      (Nat.le_add_right m_r s_nr))⟩ = d_r ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩ := by
  have hcast : (⟨j.1, lt_of_lt_of_le j.2 (hk_r.trans (Nat.le_add_right m_r s_nr))⟩ :
      Fin (m_r + s_nr)) = finSumFinEquiv (Sum.inl ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩) :=
    Fin.ext (by simp)
  rw [extendZero_def, Function.comp_apply, hcast, Equiv.symm_apply_apply, Sum.elim_inl]
private lemma prps_k0_P0_Q0_norm_le {m_r s_r s_nr n n_c k₀ : ℕ} (hnc : n_c ≤ n) (hk_r : k₀ ≤ m_r)
    {M_r : Matrix (Fin m_r) (Fin s_r) ℝ} {Y : Matrix (Fin (m_r + s_nr)) (Fin n) ℝ}
    {W : Matrix (Fin (m_r + s_nr)) (Fin k₀) ℝ} {α : Matrix (Fin k₀) (Fin n) ℝ}
    {U_r : Matrix (Fin m_r) (Fin m_r) ℝ} {d_r : Fin m_r → ℝ}
    (hU_r : IsRuvEigendecomp
      (repPerp M_r * firstRows Y * (firstRows Y)ᵀ * repPerp M_r) U_r d_r) :
    let U := blockDiag U_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)
    let Y_c := negControlSubmatrix hnc Y; let Y_r := firstRows Y
    let Y_rc := negControlSubmatrix hnc Y_r; let Y_rd := nonControlSubmatrix hnc Y_r
    let U_r0 := safeFirstCols U_r k₀
    ‖centeringPerp (m_r + s_nr) * Y_c * projMat (Y_rcᵀ * U_r0) -
        W * negControlSubmatrix hnc α‖ ≤ ‖ruvEstimate hnc U k₀ Y - W * α‖ ∧
      ‖centeringPerp (m_r + s_nr) * Y_c * crossProjMat Y_rc Y_rd U_r0 -
        W * nonControlSubmatrix hnc α‖ ≤ ‖ruvEstimate hnc U k₀ Y - W * α‖ := by
  dsimp only; have hk : k₀ ≤ m_r + s_nr := hk_r.trans (Nat.le_add_right _ _)
  have hS_psd : (repPerp M_r * firstRows Y * (firstRows Y)ᵀ * repPerp M_r).PosSemidef := by
    simpa only [Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc] using
      posSemidef_mul_transpose (repPerp M_r * firstRows Y)
  have hred := (prps_eigendecomp_and_estimator_reduction hnc hk_r hU_r
    (isRuvEigendecomp_diag_nonneg_of_posSemidef hS_psd hU_r) Y).2.2.2.2
  rw [← ruvEstimate_eq_of_le hk] at hred; rw [safeFirstCols_eq_of_le hk_r]
  have hL := congrArg (fun Z ↦ Z.submatrix id Sum.inl) hred
  have hR := congrArg (fun Z ↦ Z.submatrix id Sum.inr) hred; rw [Matrix.mul_fromCols] at hL hR
  have hL_eq : centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
      projMat ((negControlSubmatrix hnc (firstRows Y))ᵀ * firstCols U_r hk_r) =
      negControlSubmatrix hnc (ruvEstimate hnc (blockDiag U_r 1) k₀ Y) := by
    rw [show centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
        projMat ((negControlSubmatrix hnc (firstRows Y))ᵀ * firstCols U_r hk_r) =
        (Matrix.fromCols
          (centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
            projMat ((negControlSubmatrix hnc (firstRows Y))ᵀ * firstCols U_r hk_r))
          (centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
            crossProjMat (negControlSubmatrix hnc (firstRows Y))
              (nonControlSubmatrix hnc (firstRows Y)) (firstCols U_r hk_r))).submatrix
          id Sum.inl by ext; simp, ← hL]
    ext i j; simp [splitFinEquiv_inl, negControlSubmatrix_eq]
  have hR_eq : centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
      crossProjMat (negControlSubmatrix hnc (firstRows Y))
        (nonControlSubmatrix hnc (firstRows Y)) (firstCols U_r hk_r) =
      nonControlSubmatrix hnc (ruvEstimate hnc (blockDiag U_r 1) k₀ Y) := by
    rw [show centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
        crossProjMat (negControlSubmatrix hnc (firstRows Y))
          (nonControlSubmatrix hnc (firstRows Y)) (firstCols U_r hk_r) =
        (Matrix.fromCols
          (centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
            projMat ((negControlSubmatrix hnc (firstRows Y))ᵀ * firstCols U_r hk_r))
          (centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
            crossProjMat (negControlSubmatrix hnc (firstRows Y))
              (nonControlSubmatrix hnc (firstRows Y)) (firstCols U_r hk_r))).submatrix
          id Sum.inr by ext; simp, ← hR]
    ext i j; simp [splitFinEquiv_inr, nonControlSubmatrix_eq]
  rw [hL_eq, hR_eq,
    show negControlSubmatrix hnc (ruvEstimate hnc (blockDiag U_r 1) k₀ Y) -
      W * negControlSubmatrix hnc α = negControlSubmatrix hnc (ruvEstimate hnc (blockDiag U_r 1)
      k₀ Y - W * α) by ext; simp [negControlSubmatrix_eq, Matrix.mul_apply],
    show nonControlSubmatrix hnc (ruvEstimate hnc (blockDiag U_r 1) k₀ Y) -
      W * nonControlSubmatrix hnc α = nonControlSubmatrix hnc (ruvEstimate hnc (blockDiag U_r 1)
      k₀ Y - W * α) by ext; simp [nonControlSubmatrix_eq, Matrix.mul_apply]]
  exact ⟨l2_opNorm_negControlSubmatrix_le hnc _, l2_opNorm_nonControlSubmatrix_le hnc _⟩

section ProbOps
variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)}
  [∀ q, IsFiniteMeasure (μ q)] {l : Filter ι} {a b c : ι → ℕ}
private lemma isLittleO_of_le_wp {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ}
    (hXY : WithProbTendstoOne μ l fun q ω ↦ |Y q ω| ≤ |X q ω|)
    (hX : IsLittleOInProb μ l X r) : IsLittleOInProb μ l Y r := by
  rw [isLittleOInProb_def] at hX ⊢; rw [withProbTendstoOne_def] at hXY; intro δ hδ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun q ↦ (measureReal_mono (μ := μ q) (fun ω hω ↦
      (em (|Y q ω| ≤ |X q ω|)).elim (fun hle ↦ Or.inl (lt_of_lt_of_le hω hle)) Or.inr)
      (measure_ne_top _ _)).trans (measureReal_union_le _ _))
    (by simpa only [zero_add] using (hX δ hδ).add hXY)
private lemma isBigO_nn {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ} (hX : IsBigOInProb μ l X r)
    (hYn : ∀ᶠ q in l, ∀ ω, 0 ≤ Y q ω) (hYX : ∀ᶠ q in l, ∀ ω, Y q ω ≤ X q ω) :
    IsBigOInProb μ l Y r :=
  hX.mono_le (C := 1) ((hYn.and hYX).mono fun _ ⟨h1, h2⟩ ω ↦ by
    rw [one_mul, abs_of_nonneg (h1 ω), abs_of_nonneg ((h1 ω).trans (h2 ω))]; exact h2 ω)
private lemma isLittleO_nn {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ} (hX : IsLittleOInProb μ l X r)
    (hYn : ∀ᶠ q in l, ∀ ω, 0 ≤ Y q ω) (hYX : ∀ᶠ q in l, ∀ ω, Y q ω ≤ X q ω) :
    IsLittleOInProb μ l Y r :=
  hX.mono_le (C := 1) ((hYn.and hYX).mono fun _ ⟨h1, h2⟩ ω ↦ by
    rw [one_mul, abs_of_nonneg (h1 ω), abs_of_nonneg ((h1 ω).trans (h2 ω))]; exact h2 ω)
private lemma isBigO_norm_mul {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {r s : ι → ℝ}
    (hA : IsBigOInProb μ l (fun q ω ↦ ‖A q ω‖) r) (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) s) :
    IsBigOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun q ↦ r q * s q) :=
  isBigO_nn (hA.mul hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _)
private lemma isBigO_norm_mul_littleO {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {r s : ι → ℝ}
    (hA : IsBigOInProb μ l (fun q ω ↦ ‖A q ω‖) r)
    (hB : IsLittleOInProb μ l (fun q ω ↦ ‖B q ω‖) s) :
    IsLittleOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun q ↦ r q * s q) :=
  isLittleO_nn (hA.mul_isLittleOInProb hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _)
private lemma isLittleO_norm_mul_bigO {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {r s : ι → ℝ}
    (hA : IsLittleOInProb μ l (fun q ω ↦ ‖A q ω‖) r)
    (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) s) :
    IsLittleOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun q ↦ r q * s q) :=
  isLittleO_nn (hA.mul_isBigOInProb hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _)
private lemma isBigO_norm_mul_sqrt {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {u v : ι → ℝ} (hu : ∀ᶠ q in l, 0 ≤ u q)
    (hA : IsBigOInProb μ l (fun q ω ↦ ‖A q ω‖) (fun q ↦ Real.sqrt (u q)))
    (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) (fun q ↦ Real.sqrt (v q))) :
    IsBigOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun q ↦ Real.sqrt (u q * v q)) :=
  (isBigO_norm_mul hA hB).mono (C := 1) (hu.mono fun _ hq ↦ by
    rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), Real.sqrt_mul hq])
private lemma isLittleO_norm_mul_inv {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {r : ι → ℝ} (hr : ∀ᶠ q in l, r q ≠ 0)
    (hA : IsLittleOInProb μ l (fun q ω ↦ ‖A q ω‖) r)
    (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) (fun q ↦ (r q)⁻¹)) :
    IsLittleOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun _ ↦ 1) :=
  (isLittleO_norm_mul_bigO hA hB).mono (C := 1) (hr.mono fun _ hq ↦ by
    rw [one_mul, abs_mul, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hq), abs_one])
private lemma isLittleO_norm_add {A B : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ} {r : ι → ℝ}
    (hA : IsLittleOInProb μ l (fun q ω ↦ ‖A q ω‖) r)
    (hB : IsLittleOInProb μ l (fun q ω ↦ ‖B q ω‖) r) :
    IsLittleOInProb μ l (fun q ω ↦ ‖A q ω + B q ω‖) r :=
  isLittleO_nn (hA.add hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ norm_add_le _ _)
private lemma isLittleO_sqrt_sq {X : ∀ q, Ω q → ℝ} {r : ι → ℝ} (hr : ∀ᶠ q in l, 0 ≤ r q)
    (hX : IsLittleOInProb μ l X (fun q ↦ Real.sqrt (r q) * Real.sqrt (r q))) :
    IsLittleOInProb μ l X r := hX.mono (C := 1) (hr.mono fun _ hq ↦ by
  rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt hq,
    abs_of_nonneg hq])
end ProbOps
end PrivateBridgeHelpers

section PRPSNoise
variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)}
  [∀ q, IsProbabilityMeasure (μ q)] {l : Filter ι} {m_pa m_rr s_nr n : ι → ℕ} {b₁ b₂ : ℕ}
  {A_a : ∀ q, Matrix (Fin (m_pa q)) (Fin (m_rr q + s_nr q)) ℝ}
  (hA_a : ∀ᶠ q in l, IsAveragingMatrix b₁ b₂ (A_a q))
  {ε_0 : ∀ q, Ω q → Matrix (Fin (m_rr q + s_nr q)) (Fin (n q)) ℝ}
  {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {X₀ : Ω₀ → ℝ}
  (hX₀_meas : AEStronglyMeasurable X₀ μ₀) (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0)
  (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
  (hε : ∀ᶠ q in l, IsIIDZeroMeanFourthMomentEntries (μ q) (ε_0 q))
  (hε_id : ∀ᶠ q in l, ∀ i j, IdentDistrib (fun ω ↦ ε_0 q ω i j) X₀ (μ q) μ₀)
  {lam_r : ι → ℝ} (hlam_r : Tendsto lam_r l atTop) (hn : Tendsto n l atTop)
  (hm0_rate : Tendsto (fun q ↦ ((m_rr q + s_nr q : ℕ) : ℝ) / (lam_r q * (n q : ℝ))) l (𝓝 0))
include hA_a hX₀_meas hX₀_mean hX₀_int4 hε hε_id hlam_r hn hm0_rate

/-- PRPS noise order (`aism.tex` Section 6, `(eq:ub_eps)`–`(eq:ub_Aa)`): under Condition (III) on
`ε_0` (mean-0 `L⁴` entry law `X₀`), averaging bounds `(a)–(b)` on `A_a`, `lam_r → ∞`, `n → ∞`,
and `m₀ / (lam_r * n) → 0`, `‖prpsStack (A_a q) (ε_0 q ω)‖ = o_P(√(lam_r q * n q))`. -/
theorem prps_eps_isLittleOInProb :
    IsLittleOInProb μ l (fun q ω ↦ ‖prpsStack (A_a q) (ε_0 q ω)‖)
      (fun q ↦ Real.sqrt (lam_r q * (n q : ℝ))) := by
  have h0 := hm0_rate.add (tendsto_inv_atTop_zero.comp hlam_r); rw [add_zero] at h0
  have hε₀_o : IsLittleOInProb μ l (fun q ω ↦ ‖ε_0 q ω‖)
      (fun q ↦ Real.sqrt (lam_r q * (n q : ℝ))) := by
    refine IsBigOInProb.mul_tendsto_zero
      ((l2_opNorm_iid_isBigOInProb_sqrt_add hX₀_meas hX₀_mean hX₀_int4 hε hε_id).mono (C := 1) ?_)
      (by simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h0)
    filter_upwards [hlam_r.eventually (eventually_gt_atTop 0),
      hn.eventually (eventually_gt_atTop 0)] with q hlam hnq
    have hn_pos : (0 : ℝ) < n q := Nat.cast_pos.mpr hnq
    rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (le_of_eq (by field_simp [hlam.ne', hn_pos.ne']))
  refine hε₀_o.mono_le (C := Real.sqrt ((b₁ : ℝ) * (b₂ : ℝ)) / 2 + 1) ?_
  filter_upwards [hA_a] with q hAq ω
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  exact l2_opNorm_prpsStack_le_of_isAveragingMatrix hAq (ε_0 q ω)

/-- Leading replicated-block PRPS noise order:
`‖firstRows (prpsStack (A_a q) (ε_0 q ω))‖ = o_P(√(lam_r q * n q))`. -/
theorem firstRows_prps_eps_isLittleOInProb :
    IsLittleOInProb μ l (fun q ω ↦ ‖firstRows (prpsStack (A_a q) (ε_0 q ω))‖)
      (fun q ↦ Real.sqrt (lam_r q * (n q : ℝ))) :=
  (prps_eps_isLittleOInProb hA_a hX₀_meas hX₀_mean hX₀_int4 hε hε_id hlam_r hn hm0_rate).mono_le
    (C := 1) (Eventually.of_forall fun _ _ ↦ by
      rw [one_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact l2_opNorm_firstRows_le _)

end PRPSNoise

section PRPSBridge
variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)}
  [∀ q, IsProbabilityMeasure (μ q)] {l : Filter ι} {k₀ : ℕ} {m_r s_r s_nr p n n_c : ι → ℕ}
  {M_r : ∀ q, Matrix (Fin (m_r q)) (Fin (s_r q)) ℝ} {mu : ∀ q, Matrix (Fin 1) (Fin (n q)) ℝ}
  {X : ∀ q, Matrix (Fin (s_r q + s_nr q)) (Fin (p q)) ℝ}
  {beta : ∀ q, Matrix (Fin (p q)) (Fin (n q)) ℝ}
  {W : ∀ q, Matrix (Fin (m_r q + s_nr q)) (Fin k₀) ℝ}
  {α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ}
  {ε Y : ∀ q, Ω q → Matrix (Fin (m_r q + s_nr q)) (Fin (n q)) ℝ}
  {U_r : ∀ q, Ω q → Matrix (Fin (m_r q)) (Fin (m_r q)) ℝ} {d_r : ∀ q, Ω q → Fin (m_r q) → ℝ}
  {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ} {M₄ : ℝ}

/-- PRPS `1 ≤ k ≤ k₀` two-tier perturbation bridge (`aism.tex` Section 6, Proof of Theorem 5)
assuming Condition `(6)` only on the replicated block `W_r = firstRows W`: applies
`subspace_gram_bounds_of_le_k0` on `(M_r, W_r, ε_r, Y_r, U_r, d_r)` and bounds the full-`W`
estimator remainder at scale `o_P(‖W‖ √n)` (and squared Frobenius remainder `o_P(‖W‖² n)`). -/
theorem prps_k_le_k0_bounds_of_wr {k : ℕ} (hk_pos : 1 ≤ k) (hk_k₀ : k ≤ k₀)
    (hnc_le : ∀ q, n_c q ≤ n q)
    (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
    (hM_r : ∀ q, IsMappingMatrix (M_r q)) (hn : Tendsto n l atTop)
    (hms_r : Tendsto (fun q ↦ m_r q - s_r q) l atTop)
    (hW_orth : ∀ᶠ q in l, (onesCol (m_r q + s_nr q))ᵀ * W q = 0)
    (hWr_cond1 : ∃ C_W > 0, ∀ᶠ q in l,
      lambdaMaxTotal (lt_of_lt_of_le hk_pos hk_k₀) (firstRows (W q)) ≤
        C_W * lambdaMinWithin (lt_of_lt_of_le hk_pos hk_k₀) (hM_r q) (firstRows (W q)))
    (hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin (lt_of_lt_of_le hk_pos hk_k₀) (hM_r q)
      (firstRows (W q))) l atTop)
    (hSigma : Sigma.PosDef) (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
    (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖) (fun q ↦ Real.sqrt (lambdaMinWithin
      (lt_of_lt_of_le hk_pos hk_k₀) (hM_r q) (firstRows (W q)) * (n q : ℝ))))
    (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m_r q + s_nr q) * mu q +
      blockDiag (M_r q) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ) * X q * beta q +
      W q * α q ω + ε q ω)
    (hβ_nc : ∀ᶠ q in l, negControlSubmatrix (hnc_le q) (beta q) = 0)
    (hU_r : ∀ᶠ q in l, ∀ ω, IsRuvEigendecomp
      (repPerp (M_r q) * firstRows (Y q ω) * (firstRows (Y q ω))ᵀ * repPerp (M_r q))
      (U_r q ω) (d_r q ω)) :
    let hk₀ := lt_of_lt_of_le hk_pos hk_k₀; let W_r := fun q ↦ firstRows (W q)
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let U_rk := fun q ω ↦ safeFirstCols (U_r q ω) k; let B_r := fun q ω ↦ (U_rk q ω)ᵀ * W_r q
    let Y_rc := fun q ω ↦ negControlSubmatrix (hnc_le q) (firstRows (Y q ω))
    let α_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (α q ω)
    let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ; let G_r := fun q ω ↦ B_r q ω * A_c q ω * (B_r q ω)ᵀ
    let H_full := fun q ω ↦ W q * A_c q ω * (B_r q ω)ᵀ
    (WithProbTendstoOne μ l fun q ω ↦ ∃ hk_r : k ≤ m_r q,
      (∀ j : Fin k, 0 < d_r q ω ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩) ∧
      (B_r q ω * Sigma * (B_r q ω)ᵀ).PosDef ∧ (G_r q ω).PosDef ∧
      ((U_rk q ω)ᵀ * Y_rc q ω * (Y_rc q ω)ᵀ * U_rk q ω).PosDef) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖(B_r q ω * Sigma * (B_r q ω)ᵀ)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM_r q) (W_r q))⁻¹) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖(G_r q ω)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM_r q) (W_r q) * (n q : ℝ))⁻¹) ∧
    IsLittleOInProb μ l (fun q ω ↦ ‖(G_r q ω)⁻¹ - (B_r q ω * ((n_c q : ℝ) • Sigma) *
        (B_r q ω)ᵀ)⁻¹‖) (fun q ↦ (lambdaMinWithin hk₀ (hM_r q) (W_r q) * (n q : ℝ))⁻¹) ∧
    IsLittleOInProb μ l (fun q ω ↦ ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) -
        H_full q ω * (G_r q ω)⁻¹ * B_r q ω * α q ω‖)
      (fun q ↦ ‖W q‖ * Real.sqrt (n q : ℝ)) ∧
    IsLittleOInProb μ l (fun q ω ↦ |frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) -
        frobNormSq (H_full q ω * (G_r q ω)⁻¹ * B_r q ω * α q ω)|)
      (fun q ↦ ‖W q‖ ^ 2 * (n q : ℝ)) := by
  dsimp only; let hk₀ := lt_of_lt_of_le hk_pos hk_k₀; let W_r := fun q ↦ firstRows (W q)
  let Y_r := fun q ω ↦ firstRows (Y q ω); let ε_r := fun q ω ↦ firstRows (ε q ω)
  let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
  let U_rk := fun q ω ↦ safeFirstCols (U_r q ω) k; let B_r := fun q ω ↦ (U_rk q ω)ᵀ * W_r q
  let α_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (α q ω)
  let ε_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (ε q ω)
  let ε_rc := fun q ω ↦ negControlSubmatrix (hnc_le q) (ε_r q ω)
  let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ; let G_r := fun q ω ↦ B_r q ω * A_c q ω * (B_r q ω)ᵀ
  let H_full := fun q ω ↦ W q * A_c q ω * (B_r q ω)ᵀ; let ξ_r := fun q ω ↦ (U_rk q ω)ᵀ * ε_r q ω
  let ξ_rc := fun q ω ↦ (U_rk q ω)ᵀ * ε_rc q ω
  let η_c := fun q ω ↦ centeringPerp (m_r q + s_nr q) * ε_c q ω
  let Δ₁ := fun q ω ↦ B_r q ω * α_c q ω * (ξ_rc q ω)ᵀ
  let Δ := fun q ω ↦ Δ₁ q ω + (Δ₁ q ω)ᵀ + ξ_rc q ω * (ξ_rc q ω)ᵀ
  let Q_r := fun q ω ↦ (1 + Δ q ω * (G_r q ω)⁻¹)⁻¹
  let M₁ := fun q ω ↦ A_c q ω * (B_r q ω)ᵀ * (G_r q ω)⁻¹
  let v₁ := fun q ω ↦ (Q_r q ω - 1) * (B_r q ω * α q ω) + Q_r q ω * ξ_r q ω
  let M₂ := fun q ω ↦ α_c q ω * (ξ_rc q ω)ᵀ * (G_r q ω)⁻¹
  let v₂ := fun q ω ↦ Q_r q ω * (B_r q ω * α q ω + ξ_r q ω)
  let Mη := fun q ω ↦
    (η_c q ω * (α_c q ω)ᵀ * (B_r q ω)ᵀ + η_c q ω * (ξ_rc q ω)ᵀ) * (G_r q ω)⁻¹
  let EW := fun q ω ↦ M₁ q ω * v₁ q ω + M₂ q ω * v₂ q ω
  let Eη := fun q ω ↦ Mη q ω * v₂ q ω
  let E := fun q ω ↦
    ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - H_full q ω * (G_r q ω)⁻¹ * B_r q ω * α q ω
  let lam_r : ι → ℝ := fun q ↦ lambdaMinWithin hk₀ (hM_r q) (W_r q)
  let N : ι → ℝ := fun q ↦ (n q : ℝ)
  let r : ι → ℝ := fun q ↦ lam_r q * N q; let sr : ι → ℝ := fun q ↦ Real.sqrt (r q)
  let srW : ι → ℝ := fun q ↦ ‖W q‖ * Real.sqrt (N q); let rW : ι → ℝ := fun q ↦ ‖W q‖ ^ 2 * N q
  have hε_r_op := isLittleO_nn hε_op (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun q ω ↦ l2_opNorm_firstRows_le (ε q ω))
  have hY_r : ∀ᶠ q in l, ∀ ω, Y_r q ω = onesCol (m_r q) * mu q +
      M_r q * firstRows (X q) * beta q + W_r q * α q ω + ε_r q ω := hY.mono fun q hYq ω ↦ by
    dsimp only [Y_r, W_r, ε_r]; rw [hYq ω, firstRows_add, firstRows_add, firstRows_add,
      firstRows_mul (onesCol _), firstRows_onesCol, Matrix.mul_assoc (blockDiag (M_r q) 1),
      firstRows_blockDiag_mul, firstRows_mul (X q), ← Matrix.mul_assoc, firstRows_mul (W q)]
  obtain ⟨hwp_r, hBSB_inv, hG_inv, hG_diff, hBα_bigO, hξ_o, hQ_bigO, hQsub_o⟩ :=
    subspace_gram_bounds_of_le_k0 hk_pos hk_k₀ hnc_le hnc_pos hM_r hn hms_r hWr_cond1 hW_cond2
      hSigma hα hε_r_op hY_r hβ_nc hU_r
  obtain ⟨C_W, hCW_pos, hCW_ev⟩ := hWr_cond1
  have hlam_pos : ∀ᶠ q in l, 0 < lam_r q := hW_cond2.eventually (eventually_gt_atTop 0)
  have hN_pos : ∀ᶠ q in l, 0 < N q :=
    (hn.eventually (eventually_gt_atTop 0)).mono fun _ h ↦ Nat.cast_pos.mpr h
  have hr_nn : ∀ᶠ q in l, 0 ≤ r q :=
    hlam_pos.mono fun _ h ↦ mul_nonneg h.le (Nat.cast_nonneg _)
  have hr_pos : ∀ᶠ q in l, r q ≠ 0 :=
    (hlam_pos.and hN_pos).mono fun _ ⟨h1, h2⟩ ↦ (mul_pos h1 h2).ne'
  have hWr_bigO : IsBigOInProb μ l (fun q _ ↦ ‖W_r q‖) (fun q ↦ Real.sqrt (lam_r q)) :=
    isBigOInProb_of_le_const (C := Real.sqrt C_W) (hCW_ev.mono fun q hq _ ↦ by
      rw [lambdaMaxTotal_eq_sq_l2_opNorm] at hq
      have hsq : ‖W_r q‖ ≤ Real.sqrt C_W * Real.sqrt (lam_r q) :=
        (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
          ((Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_mul hCW_pos.le _))
      simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] using hsq)
  have hUkT_bigO : IsBigOInProb μ l (fun q ω ↦ ‖(U_rk q ω)ᵀ‖) (fun _ ↦ 1) := by
    simpa only [l2_opNorm_transpose] using isBigOInProb_of_le_const (C := 1)
      (hU_r.mono fun q hUq ω ↦ by
        simpa [abs_of_nonneg (norm_nonneg _)] using l2_opNorm_safeFirstCols_le_one (hUq ω))
  have hB_bigO : IsBigOInProb μ l (fun q ω ↦ ‖B_r q ω‖) (fun q ↦ Real.sqrt (lam_r q)) := by
    simpa only [one_mul] using isBigO_norm_mul hUkT_bigO hWr_bigO
  have hBt_bigO : IsBigOInProb μ l (fun q ω ↦ ‖(B_r q ω)ᵀ‖) (fun q ↦ Real.sqrt (lam_r q)) := by
    simpa only [l2_opNorm_transpose] using hB_bigO
  have hαc_bigO := isBigO_nn (norm_cols_isBigOInProb hα)
    (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun q ω ↦ l2_opNorm_negControlSubmatrix_le (hnc_le q) (α q ω))
  have hAc_bigO : IsBigOInProb μ l (fun q ω ↦ ‖A_c q ω‖) N :=
    ((hαc_bigO.pow 2).mono (C := 1) (Eventually.of_forall fun _ ↦ by
      rw [one_mul, abs_of_nonneg (sq_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        abs_of_nonneg (Nat.cast_nonneg _)])) |>.congr_withProb
      (WithProbTendstoOne.eventually_forall (Eventually.of_forall fun _ _ ↦
        l2_opNorm_mul_transpose_self _))
  have hM1_scale : ∀ᶠ q in l, |N q * Real.sqrt (lam_r q) * (r q)⁻¹| ≤
      1 * |(Real.sqrt (lam_r q))⁻¹| := (hlam_pos.and hN_pos).mono fun q ⟨h1, h2⟩ ↦ by
    rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hsq : Real.sqrt (lam_r q) * Real.sqrt (lam_r q) = lam_r q := Real.mul_self_sqrt h1.le
    have hrs : Real.sqrt (lam_r q) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    dsimp only [r]; exact le_of_eq (by field_simp [h1.ne', h2.ne', hrs]; nlinarith [hsq])
  have hM1_bigO : IsBigOInProb μ l (fun q ω ↦ ‖M₁ q ω‖) (fun q ↦ (Real.sqrt (lam_r q))⁻¹) :=
    (isBigO_norm_mul (isBigO_norm_mul hAc_bigO hBt_bigO) hG_inv).mono (C := 1) hM1_scale
  have hεc_o := isLittleO_nn hε_op (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun q ω ↦ l2_opNorm_negControlSubmatrix_le (hnc_le q) (ε q ω))
  have hεrc_o := isLittleO_nn hε_r_op (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun q ω ↦ l2_opNorm_negControlSubmatrix_le (hnc_le q) (ε_r q ω))
  have hξrct_o : IsLittleOInProb μ l (fun q ω ↦ ‖(ξ_rc q ω)ᵀ‖) sr := by
    simpa only [one_mul, l2_opNorm_transpose] using isBigO_norm_mul_littleO hUkT_bigO hεrc_o
  have hηc_o : IsLittleOInProb μ l (fun q ω ↦ ‖η_c q ω‖) sr :=
    isLittleO_nn hεc_o (Eventually.of_forall fun _ _ ↦ norm_nonneg _) (by
      filter_upwards [hms_r.eventually (eventually_gt_atTop 0)] with q hm_pos ω
      exact (l2_opNorm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (l2_opNorm_centeringPerp_le_one (m := m_r q + s_nr q) (by omega))))
  have hv1_o : IsLittleOInProb μ l (fun q ω ↦ ‖v₁ q ω‖) sr :=
    isLittleO_norm_add
      ((isLittleO_norm_mul_bigO hQsub_o hBα_bigO).mono (C := 1)
        (Eventually.of_forall fun _ ↦ by rw [one_mul, one_mul]))
      ((isBigO_norm_mul_littleO hQ_bigO hξ_o).mono (C := 1)
        (Eventually.of_forall fun _ ↦ by rw [one_mul, one_mul]))
  have hM2_scale : ∀ᶠ q in l, |Real.sqrt (N q) * sr q * (r q)⁻¹| ≤
      1 * |(Real.sqrt (lam_r q))⁻¹| := (hlam_pos.and hN_pos).mono fun q ⟨h1, h2⟩ ↦ by
    rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h1n : Real.sqrt (N q) * Real.sqrt (N q) = N q := Real.mul_self_sqrt h2.le
    have h1l : Real.sqrt (lam_r q) * Real.sqrt (lam_r q) = lam_r q := Real.mul_self_sqrt h1.le
    have hs1 : Real.sqrt (lam_r q) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    dsimp only [sr, r]; rw [Real.sqrt_mul h1.le]
    exact le_of_eq (by field_simp [h1.ne', h2.ne', hs1]; nlinarith [h1n, h1l])
  have hM2_o : IsLittleOInProb μ l (fun q ω ↦ ‖M₂ q ω‖) (fun q ↦ (Real.sqrt (lam_r q))⁻¹) :=
    (isLittleO_norm_mul_bigO (isBigO_norm_mul_littleO hαc_bigO hξrct_o) hG_inv).mono
      (C := 1) hM2_scale
  have hv2_bigO : IsBigOInProb μ l (fun q ω ↦ ‖v₂ q ω‖) sr :=
    (isBigO_norm_mul hQ_bigO (isBigO_nn (hBα_bigO.add hξ_o.to_isBigOInProb)
      (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ _ ↦ norm_add_le _ _))).mono (C := 1)
      (Eventually.of_forall fun _ ↦ by rw [one_mul, one_mul])
  have hsN_scale : ∀ᶠ q in l, |(Real.sqrt (lam_r q))⁻¹ * sr q| ≤ 1 * |Real.sqrt (N q)| :=
    (hlam_pos.and hN_pos).mono fun q ⟨h1, _⟩ ↦ by
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)]
      dsimp only [sr]; rw [Real.sqrt_mul h1.le]
      exact le_of_eq (by field_simp [(Real.sqrt_pos.mpr h1).ne'])
  have hEW_o : IsLittleOInProb μ l (fun q ω ↦ ‖EW q ω‖) (fun q ↦ Real.sqrt (N q)) :=
    isLittleO_norm_add
      (isLittleO_nn ((hM1_bigO.mul_isLittleOInProb hv1_o).mono (C := 1) hsN_scale)
        (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _))
      (isLittleO_nn ((hM2_o.mul_isBigOInProb hv2_bigO).mono (C := 1) hsN_scale)
        (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _))
  have hW_id : IsBigOInProb μ l (fun q _ ↦ ‖W q‖) (fun q ↦ ‖W q‖) :=
    isBigOInProb_of_le_const (C := 1) (Eventually.of_forall fun _ _ ↦ by rw [one_mul])
  have hWEW_o : IsLittleOInProb μ l (fun q ω ↦ ‖W q * EW q ω‖) srW :=
    isBigO_norm_mul_littleO hW_id hEW_o
  have hMη_num_o : IsLittleOInProb μ l
      (fun q ω ↦ ‖η_c q ω * (α_c q ω)ᵀ * (B_r q ω)ᵀ + η_c q ω * (ξ_rc q ω)ᵀ‖) r := by
    have hαct_bigO : IsBigOInProb μ l (fun q ω ↦ ‖(α_c q ω)ᵀ‖) (fun q ↦ Real.sqrt (N q)) := by
      simpa only [l2_opNorm_transpose] using hαc_bigO
    have hsr_prod : ∀ᶠ q in l, |sr q * Real.sqrt (N q) * Real.sqrt (lam_r q)| ≤ 1 * |r q| :=
      (hlam_pos.and hN_pos).mono fun q ⟨h1, h2⟩ ↦ by
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have hsqn : Real.sqrt (N q) * Real.sqrt (N q) = N q := Real.mul_self_sqrt h2.le
        have hsql : Real.sqrt (lam_r q) * Real.sqrt (lam_r q) = lam_r q := Real.mul_self_sqrt h1.le
        dsimp only [sr, r]; rw [Real.sqrt_mul h1.le]
        exact le_of_eq (by nlinarith [hsqn, hsql])
    have h1 := (isLittleO_norm_mul_bigO (isLittleO_norm_mul_bigO hηc_o hαct_bigO)
      hBt_bigO).mono (C := 1) hsr_prod
    have h2 := isLittleO_sqrt_sq hr_nn (isLittleO_norm_mul_bigO hηc_o hξrct_o.to_isBigOInProb)
    exact isLittleO_norm_add h1 h2
  have hMη_o : IsLittleOInProb μ l (fun q ω ↦ ‖Mη q ω‖) (fun _ ↦ 1) :=
    isLittleO_norm_mul_inv hr_pos hMη_num_o hG_inv
  have hsr_le_srW : ∀ᶠ q in l, |sr q| ≤ 1 * |srW q| :=
    (hlam_pos.and hN_pos).mono fun q ⟨h1, h2⟩ ↦ by
      rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
      dsimp only [sr, srW, r, lam_r, W_r]
      rw [Real.sqrt_mul h1.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have hlam_le := (lambdaMinWithin_firstRows_le_lambdaMaxTotal hk₀ (hM_r q) (W q)).trans_eq
        (lambdaMaxTotal_eq_sq_l2_opNorm hk₀ (W q))
      exact (Real.sqrt_le_sqrt hlam_le).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hEη_prod_o : IsLittleOInProb μ l (fun q ω ↦ ‖Mη q ω‖ * ‖v₂ q ω‖) srW :=
    ((hMη_o.mul_isBigOInProb hv2_bigO).mono (C := 1) (Eventually.of_forall fun _ ↦ by
      rw [one_mul, one_mul])).mono (C := 1) hsr_le_srW
  have hEη_o : IsLittleOInProb μ l (fun q ω ↦ ‖Eη q ω‖) srW :=
    isLittleO_nn hEη_prod_o (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _)
  have hdecomp_wp : WithProbTendstoOne μ l fun q ω ↦ E q ω = W q * EW q ω + Eη q ω := by
    refine hwp_r.mono ?_
    filter_upwards [hW_orth, hY, hβ_nc, hU_r] with q hWq hYq hβq hUq ω
      ⟨hk_r, hd_r, _, hG_pd, hQdet, _⟩
    have hS_psd : (repPerp (M_r q) * Y_r q ω * (Y_r q ω)ᵀ * repPerp (M_r q)).PosSemidef := by
      simpa only [Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc] using
        posSemidef_mul_transpose (repPerp (M_r q) * Y_r q ω)
    have hred := prps_eigendecomp_and_estimator_reduction (hnc_le q) hk_r (hUq ω)
      (isRuvEigendecomp_diag_nonneg_of_posSemidef hS_psd (hUq ω)) (Y q ω)
    have hU_full : IsRuvEigendecomp (repPerp (blockDiag (M_r q) (1 : Matrix (Fin (s_nr q))
        (Fin (s_nr q)) ℝ)) * Y q ω * (Y q ω)ᵀ * repPerp (blockDiag (M_r q)
        (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ))) (U q ω)
        (extendZero (s_nr := s_nr q) (d_r q ω)) := by
      rw [(prps_repPerp_and_gram_eq_blockDiag (hM_r q) (Y q ω)).2]; exact hred.1
    have hk : k ≤ m_r q + s_nr q := hk_r.trans (Nat.le_add_right _ _)
    have hd_full : ∀ j : Fin k, 0 < extendZero (s_nr := s_nr q) (d_r q ω)
        ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := fun j ↦ by rw [extendZero_cast_lt hk_r]; exact hd_r j
    have hmul_Z : ∀ {p' : ℕ} (Z : Matrix (Fin (m_r q + s_nr q)) (Fin p') ℝ),
        (firstCols (U q ω) hk)ᵀ * Z = (U_rk q ω)ᵀ * firstRows Z := fun Z ↦ by
      dsimp only [U_rk]; rw [hred.2.1, safeFirstCols_eq_of_le hk_r]
      exact stackRows_zero_transpose_mul _ Z
    have hdec := ruvWHat_mul_ruvAlphaHat_decomp (hnc_le q)
      ((hM_r q).blockDiag (IsMappingMatrix.one (s_nr q))) hWq (hYq ω)
      (negControlSubmatrix_Y_eq (hnc_le q) (hYq ω) hβq) hU_full hk hd_full
    rw [show (firstCols (U q ω) hk)ᵀ * W q = B_r q ω from hmul_Z (W q),
      show (firstCols (U q ω) hk)ᵀ * ε q ω = ξ_r q ω from hmul_Z (ε q ω),
      show (firstCols (U q ω) hk)ᵀ * ε_c q ω = ξ_rc q ω from (hmul_Z (ε_c q ω)).trans (by
        dsimp only [ξ_rc, ε_c, ε_rc]; rw [firstRows_negControlSubmatrix])] at hdec
    dsimp only [E, EW, Eη, M₁, v₁, M₂, v₂, Mη, Q_r, H_full, G_r, Δ, Δ₁, A_c, η_c]
      at hG_pd hQdet ⊢
    rw [ruvEstimate_eq_of_le hk, hdec ((Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit) hQdet]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  have herr_op : IsLittleOInProb μ l (fun q ω ↦ ‖E q ω‖) srW :=
    isLittleO_of_le_wp (hdecomp_wp.mono (Eventually.of_forall fun q ω heq ↦ by
      rw [heq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_add_le _ _ |>.trans'
        (norm_nonneg _) |>.trans' (by positivity))]
      exact norm_add_le _ _)) (hWEW_o.add hEη_o)
  have hrW_eq : ∀ q, srW q * srW q = rW q := fun q ↦ by
    dsimp only [srW, rW]; rw [show ‖W q‖ * Real.sqrt (N q) * (‖W q‖ * Real.sqrt (N q)) =
      ‖W q‖ ^ 2 * (Real.sqrt (N q) * Real.sqrt (N q)) by ring,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have herr_frob_rem : IsLittleOInProb μ l (fun q ω ↦ frobNormSq (E q ω)) rW := by
    have hWEW_frob : IsLittleOInProb μ l (fun q ω ↦ (k₀ : ℝ) * (‖W q‖ * ‖EW q ω‖) ^ 2) rW := by
      have h1 := ((hW_id.mul_isLittleOInProb hEW_o).pow 2 (by norm_num)).smul (k₀ : ℝ)
      exact h1.mono (C := 1) (Eventually.of_forall fun q ↦ by
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), sq, hrW_eq q])
    have hEη_frob : IsLittleOInProb μ l (fun q ω ↦ (k : ℝ) * (‖Mη q ω‖ * ‖v₂ q ω‖) ^ 2) rW := by
      have h1 := (hEη_prod_o.pow 2 (by norm_num)).smul (k : ℝ)
      exact h1.mono (C := 1) (Eventually.of_forall fun q ↦ by
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), sq, hrW_eq q])
    refine isLittleO_of_le_wp (hdecomp_wp.mono (Eventually.of_forall fun q ω heq ↦ by
      rw [heq, abs_of_nonneg (frobNormSq_nonneg _), abs_of_nonneg (by positivity)]
      calc frobNormSq (W q * EW q ω + Eη q ω)
          ≤ 2 * frobNormSq (W q * EW q ω) + 2 * frobNormSq (Eη q ω) := frobNormSq_add_le _ _
        _ ≤ 2 * ((k₀ : ℝ) * (‖W q‖ * ‖EW q ω‖) ^ 2) +
              2 * ((k : ℝ) * (‖Mη q ω‖ * ‖v₂ q ω‖) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (frobNormSq_mul_le_card_inner _ _) (by norm_num))
              (mul_le_mul_of_nonneg_left (frobNormSq_mul_le_card_inner _ _) (by norm_num))))
      ((hWEW_frob.smul 2).add (hEη_frob.smul 2))
  have hlead_sqrt : IsBigOInProb μ l (fun q ω ↦ Real.sqrt (frobNormSq
      (H_full q ω * (G_r q ω)⁻¹ * B_r q ω * α q ω))) srW := by
    have hWM1_bigO : IsBigOInProb μ l (fun q ω ↦ ‖W q * M₁ q ω‖)
        (fun q ↦ ‖W q‖ * (Real.sqrt (lam_r q))⁻¹) :=
      isBigO_norm_mul hW_id hM1_bigO
    have hlead_prod : IsBigOInProb μ l (fun q ω ↦ ‖W q * M₁ q ω‖ * ‖B_r q ω * α q ω‖) srW :=
      (hWM1_bigO.mul hBα_bigO).mono (C := 1) (hlam_pos.mono fun q h1 ↦ by
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        dsimp only [sr, r, srW, N]; rw [Real.sqrt_mul h1.le]
        exact le_of_eq (by field_simp [(Real.sqrt_pos.mpr h1).ne']))
    refine (hlead_prod.smul (Real.sqrt (k : ℝ))).mono_le (C := 1)
      (Eventually.of_forall fun q ω ↦ ?_)
    rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity),
      show H_full q ω * (G_r q ω)⁻¹ * B_r q ω * α q ω = (W q * M₁ q ω) * (B_r q ω * α q ω) by
        dsimp only [H_full, M₁]; simp only [Matrix.mul_assoc]]
    exact (Real.sqrt_le_sqrt (frobNormSq_mul_le_card_inner _ _)).trans_eq (by
      rw [Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
  have herr_sqrt : IsLittleOInProb μ l (fun q ω ↦ Real.sqrt (frobNormSq (E q ω))) srW := by
    rw [isLittleOInProb_def] at herr_frob_rem ⊢; intro δ hδ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (herr_frob_rem (δ ^ 2) (sq_pos_of_pos hδ))
    filter_upwards with q; refine measureReal_mono fun ω hω ↦ ?_
    have h2 := pow_lt_pow_left₀ (by
        simpa [srW, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg
          (mul_nonneg (norm_nonneg (W q)) (Real.sqrt_nonneg (N q)))] using hω :
        δ * srW q < Real.sqrt (frobNormSq (E q ω)))
      (mul_nonneg hδ.le (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg _),
      show srW q ^ 2 = rW q from (sq _).trans (hrW_eq q)] at h2
    simpa [abs_of_nonneg (frobNormSq_nonneg _),
      abs_of_nonneg (show 0 ≤ rW q from mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))] using h2
  have herr_frob : IsLittleOInProb μ l (fun q ω ↦ |frobNormSq (ruvEstimate (hnc_le q) (U q ω) k
      (Y q ω)) - frobNormSq (H_full q ω * (G_r q ω)⁻¹ * B_r q ω * α q ω)|) rW := by
    have hcross : IsLittleOInProb μ l (fun q ω ↦
        2 * (Real.sqrt (frobNormSq (H_full q ω * (G_r q ω)⁻¹ * B_r q ω * α q ω)) *
          Real.sqrt (frobNormSq (E q ω)))) rW :=
      ((hlead_sqrt.mul_isLittleOInProb herr_sqrt).smul 2).mono (C := 1)
        (Eventually.of_forall fun q ↦ by
          rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), hrW_eq q])
    refine (hcross.add herr_frob_rem).mono_le (C := 1) (Eventually.of_forall fun q ω ↦ ?_)
    rw [one_mul, abs_abs, abs_of_nonneg (add_nonneg (by positivity) (frobNormSq_nonneg _))]
    conv_lhs => rw [show ruvEstimate (hnc_le q) (U q ω) k (Y q ω) =
      H_full q ω * (G_r q ω)⁻¹ * B_r q ω * α q ω + E q ω by dsimp only [E]; abel]
    exact (abs_frobNormSq_add_sub_le _ _).trans_eq (by ring)
  exact ⟨hwp_r.mono (Eventually.of_forall fun _ _ ⟨hk_r, hd_r, hBSB, hG, _, hgp⟩ ↦
      ⟨hk_r, hd_r, hBSB, hG, hgp⟩), hBSB_inv, hG_inv, hG_diff, herr_op, herr_frob⟩

/-- PRPS `1 ≤ k ≤ k₀` two-tier perturbation bridge (`aism.tex` Section 6, Proof of Theorem 5)
assuming full-matrix Condition `(6)` `λ_M(W) ≤ C_W λ_{m,r}`: lifts `prps_k_le_k0_bounds_of_wr`
to scales `o_P(√(λ_{m,r} n))` and `o_P(λ_{m,r} n)` for Theorem 2 / Corollary 1. -/
theorem prps_k_le_k0_bounds {k : ℕ} (hk_pos : 1 ≤ k) (hk_k₀ : k ≤ k₀) (hnc_le : ∀ q, n_c q ≤ n q)
    (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
    (hM_r : ∀ q, IsMappingMatrix (M_r q)) (hn : Tendsto n l atTop)
    (hms_r : Tendsto (fun q ↦ m_r q - s_r q) l atTop)
    (hW_orth : ∀ᶠ q in l, (onesCol (m_r q + s_nr q))ᵀ * W q = 0)
    (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l, lambdaMaxTotal (lt_of_lt_of_le hk_pos hk_k₀) (W q) ≤
      C_W * lambdaMinWithin (lt_of_lt_of_le hk_pos hk_k₀) (hM_r q) (firstRows (W q)))
    (hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin (lt_of_lt_of_le hk_pos hk_k₀) (hM_r q)
      (firstRows (W q))) l atTop)
    (hSigma : Sigma.PosDef) (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
    (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖) (fun q ↦ Real.sqrt (lambdaMinWithin
      (lt_of_lt_of_le hk_pos hk_k₀) (hM_r q) (firstRows (W q)) * (n q : ℝ))))
    (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m_r q + s_nr q) * mu q +
      blockDiag (M_r q) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ) * X q * beta q +
      W q * α q ω + ε q ω)
    (hβ_nc : ∀ᶠ q in l, negControlSubmatrix (hnc_le q) (beta q) = 0)
    (hU_r : ∀ᶠ q in l, ∀ ω, IsRuvEigendecomp
      (repPerp (M_r q) * firstRows (Y q ω) * (firstRows (Y q ω))ᵀ * repPerp (M_r q))
      (U_r q ω) (d_r q ω)) :
    let hk₀ := lt_of_lt_of_le hk_pos hk_k₀; let W_r := fun q ↦ firstRows (W q)
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let U_rk := fun q ω ↦ safeFirstCols (U_r q ω) k; let B_r := fun q ω ↦ (U_rk q ω)ᵀ * W_r q
    let Y_rc := fun q ω ↦ negControlSubmatrix (hnc_le q) (firstRows (Y q ω))
    let α_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (α q ω)
    let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ; let G_r := fun q ω ↦ B_r q ω * A_c q ω * (B_r q ω)ᵀ
    let H_full := fun q ω ↦ W q * A_c q ω * (B_r q ω)ᵀ
    (WithProbTendstoOne μ l fun q ω ↦ ∃ hk_r : k ≤ m_r q,
      (∀ j : Fin k, 0 < d_r q ω ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩) ∧
      (B_r q ω * Sigma * (B_r q ω)ᵀ).PosDef ∧ (G_r q ω).PosDef ∧
      ((U_rk q ω)ᵀ * Y_rc q ω * (Y_rc q ω)ᵀ * U_rk q ω).PosDef) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖(B_r q ω * Sigma * (B_r q ω)ᵀ)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM_r q) (W_r q))⁻¹) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖(G_r q ω)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM_r q) (W_r q) * (n q : ℝ))⁻¹) ∧
    IsLittleOInProb μ l (fun q ω ↦ ‖(G_r q ω)⁻¹ - (B_r q ω * ((n_c q : ℝ) • Sigma) *
        (B_r q ω)ᵀ)⁻¹‖) (fun q ↦ (lambdaMinWithin hk₀ (hM_r q) (W_r q) * (n q : ℝ))⁻¹) ∧
    IsLittleOInProb μ l (fun q ω ↦ ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) -
        H_full q ω * (G_r q ω)⁻¹ * B_r q ω * α q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM_r q) (W_r q) * (n q : ℝ))) ∧
    IsLittleOInProb μ l (fun q ω ↦ |frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) -
        frobNormSq (H_full q ω * (G_r q ω)⁻¹ * B_r q ω * α q ω)|)
      (fun q ↦ lambdaMinWithin hk₀ (hM_r q) (W_r q) * (n q : ℝ)) := by
  let hk₀ := lt_of_lt_of_le hk_pos hk_k₀
  obtain ⟨C_W, hCW_pos, hCW_ev⟩ := hW_cond1
  have hWr_cond1 : ∃ C_W > 0, ∀ᶠ q in l, lambdaMaxTotal hk₀ (firstRows (W q)) ≤
      C_W * lambdaMinWithin hk₀ (hM_r q) (firstRows (W q)) :=
    ⟨C_W, hCW_pos, hCW_ev.mono fun q hq ↦ (lambdaMaxTotal_firstRows_le hk₀ (W q)).trans hq⟩
  obtain ⟨hwp, hBSB, hG, hGd, herr_op, herr_frob⟩ := prps_k_le_k0_bounds_of_wr hk_pos hk_k₀ hnc_le
    hnc_pos hM_r hn hms_r hW_orth hWr_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU_r
  refine ⟨hwp, hBSB, hG, hGd, herr_op.mono (C := Real.sqrt C_W) ?_, herr_frob.mono (C := C_W) ?_⟩
  · filter_upwards [hCW_ev] with q hq
    rw [lambdaMaxTotal_eq_sq_l2_opNorm] at hq
    have hlam_nn := lambdaMinWithin_nonneg hk₀ (hM_r q) (firstRows (W q))
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hlam_nn, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans
      ((Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_mul hCW_pos.le _))) (Real.sqrt_nonneg _)
  · filter_upwards [hCW_ev] with q hq
    rw [lambdaMaxTotal_eq_sq_l2_opNorm] at hq
    have hlam_nn := lambdaMinWithin_nonneg hk₀ (hM_r q) (firstRows (W q))
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)),
      abs_of_nonneg (mul_nonneg hlam_nn (Nat.cast_nonneg _)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)

section PRPSK0
variable (hk₀ : 0 < k₀) (hnc_le : ∀ q, n_c q ≤ n q)
  (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
  (hM_r : ∀ q, IsMappingMatrix (M_r q)) (hn : Tendsto n l atTop)
  (hms_r : Tendsto (fun q ↦ m_r q - s_r q) l atTop)
  (hW_orth : ∀ᶠ q in l, (onesCol (m_r q + s_nr q))ᵀ * W q = 0)
  (hWr_cond1 : ∃ C_W > 0, ∀ᶠ q in l, lambdaMaxTotal hk₀ (firstRows (W q)) ≤
    C_W * lambdaMinWithin hk₀ (hM_r q) (firstRows (W q)))
  (hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin hk₀ (hM_r q) (firstRows (W q))) l atTop)
  (hSigma : Sigma.PosDef) (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
  (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖) (fun q ↦ Real.sqrt (lambdaMinWithin hk₀
    (hM_r q) (firstRows (W q)) * (n q : ℝ))))
  (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m_r q + s_nr q) * mu q +
    blockDiag (M_r q) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ) * X q * beta q +
    W q * α q ω + ε q ω)
  (hβ_nc : ∀ᶠ q in l, negControlSubmatrix (hnc_le q) (beta q) = 0)
  (hU_r : ∀ᶠ q in l, ∀ ω, IsRuvEigendecomp
    (repPerp (M_r q) * firstRows (Y q ω) * (firstRows (Y q ω))ᵀ * repPerp (M_r q))
    (U_r q ω) (d_r q ω))
include hk₀ hnc_le hnc_pos hM_r hn hms_r hW_orth hWr_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU_r

/-- At `k = k₀`, `ruvEstimate` under PRPS approximates `W α` to order `o_P(‖W‖ √n)` using only
the replicated-block regularity condition `hWr_cond1`. -/
theorem prps_k0_ruvEstimate_sub_isLittleOInProb :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    IsLittleOInProb μ l (fun q ω ↦ ‖ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω) - W q * α q ω‖)
      (fun q ↦ ‖W q‖ * Real.sqrt (n q : ℝ)) := by
  obtain ⟨hwp, _, _, _, herr_op, _⟩ := prps_k_le_k0_bounds_of_wr hk₀ le_rfl hnc_le hnc_pos hM_r
    hn hms_r hW_orth hWr_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU_r
  refine isLittleO_of_le_wp (hwp.mono (Eventually.of_forall fun q ω ⟨_, _, _, hG, _⟩ ↦ ?_)) herr_op
  have hdet := hG.det_pos; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  rw [leadingTerm_eq_W_mul_alpha (W q) (α q ω)
    (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)
    (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)]

/-- PRPS negative-control submatrix specialization (`P_{1⊥} Y_c P_{r0} = W α_c + o_P(‖W‖ √n)`,
`aism.tex` `(eq:prps_Wahat)`) for `Theorem 5`. -/
theorem prps_k0_centeringPerp_Yc_P0_sub_isLittleOInProb :
    let Y_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (Y q ω)
    let Y_rc := fun q ω ↦ negControlSubmatrix (hnc_le q) (firstRows (Y q ω))
    let α_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (α q ω)
    let U_r0 := fun q ω ↦ safeFirstCols (U_r q ω) k₀
    IsLittleOInProb μ l (fun q ω ↦ ‖centeringPerp (m_r q + s_nr q) * Y_c q ω *
        projMat ((Y_rc q ω)ᵀ * U_r0 q ω) - W q * α_c q ω‖)
      (fun q ↦ ‖W q‖ * Real.sqrt (n q : ℝ)) := by
  refine (prps_k0_ruvEstimate_sub_isLittleOInProb hk₀ hnc_le hnc_pos hM_r hn hms_r hW_orth
    hWr_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU_r).mono_le (C := 1) ?_
  filter_upwards [hms_r.eventually (eventually_ge_atTop k₀), hU_r] with q hqm hUq ω
  rw [one_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  exact (prps_k0_P0_Q0_norm_le (hnc_le q) (by omega) (hUq ω)).1

/-- PRPS non-control submatrix specialization (`P_{1⊥} Y_c Q_{r0} = W α_d + o_P(‖W‖ √n)`,
`aism.tex` `(eq:prps_Wahat)`) for `Theorem 5`. -/
theorem prps_k0_centeringPerp_Yc_Q0_sub_isLittleOInProb :
    let Y_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (Y q ω)
    let Y_rc := fun q ω ↦ negControlSubmatrix (hnc_le q) (firstRows (Y q ω))
    let Y_rd := fun q ω ↦ nonControlSubmatrix (hnc_le q) (firstRows (Y q ω))
    let α_d := fun q ω ↦ nonControlSubmatrix (hnc_le q) (α q ω)
    let U_r0 := fun q ω ↦ safeFirstCols (U_r q ω) k₀
    IsLittleOInProb μ l (fun q ω ↦ ‖centeringPerp (m_r q + s_nr q) * Y_c q ω *
        crossProjMat (Y_rc q ω) (Y_rd q ω) (U_r0 q ω) - W q * α_d q ω‖)
      (fun q ↦ ‖W q‖ * Real.sqrt (n q : ℝ)) := by
  refine (prps_k0_ruvEstimate_sub_isLittleOInProb hk₀ hnc_le hnc_pos hM_r hn hms_r hW_orth
    hWr_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU_r).mono_le (C := 1) ?_
  filter_upwards [hms_r.eventually (eventually_ge_atTop k₀), hU_r] with q hqm hUq ω
  rw [one_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  exact (prps_k0_P0_Q0_norm_le (hnc_le q) (by omega) (hUq ω)).2

end PRPSK0
end PRPSBridge
end PRPSNoiseAndBridge
end Papers.arxiv_2310_01918
