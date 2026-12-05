module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Wang, "Locally Optimal Eigenvectors of
   Regular Simplex Tensors", arXiv:2303.00274, https://arxiv.org/abs/2303.00274v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00274.Appendix
public import Papers.arxiv_2303_00274.StationaryPoints

/-!
# Section 5.1–5.2: Two-Valued Stationary Point Optimality and Frame Vector Maximality

Formalizes Sections 5.1–5.2 (`HOS_tri.tex:1676-2334`) of Lei Wang, *"Locally Optimal Eigenvectors
of Regular Simplex Tensors"* (`arXiv:2303.00274v1`):
- Centering matrix `centeringMatrix`, two-block decompositions of `orthProjComplA`,
  `reformulatedHessian`, and `reformulatedProjHessian`
  (`HOS_tri.tex:2122-2132`), characteristic polynomial, and tangent
  quadratic-form identities.
- Odd-order and even-order two-valued optimality, sign witnesses, and local
  maximality of regular simplex frame columns.
- Technical note: `arXiv:2303.00274v1` writes `2 ≤ k ≤ ⌈n / 2⌉` in
  `\label{Theorem_structureoflocal}` and `\label{Theorem_structureoflocaleven1}` for `k ≤ ⌊n / 2⌋`
  (`HOS_tri.tex:1059, 1095`), and uses `(n, m) ≠ (3, 4)` from `\label{RemarkScope}`
  (`HOS_tri.tex:2304-2306`) in `\label{Theorem_structureoflocaleven1}`(i).
-/

public section

namespace Papers.arxiv_2303_00274

open Filter Topology Polynomial
open scoped Matrix

/-! ### Centering matrix and two-block spectral decomposition -/

/-- The `k × k` centering matrix `I_k - (1 / k) • J_k` projecting onto the zero-sum subspace. -/
noncomputable def centeringMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  1 - (1 / (k : ℝ)) • Matrix.allOnesMatrix (Fin k) (Fin k)

theorem centeringMatrix_def (k : ℕ) :
    centeringMatrix k = 1 - (1 / (k : ℝ)) • Matrix.allOnesMatrix (Fin k) (Fin k) := by rfl

@[simp] theorem centeringMatrix_apply (k : ℕ) (i j : Fin k) :
    centeringMatrix k i j = (1 : Matrix (Fin k) (Fin k) ℝ) i j - 1 / (k : ℝ) := by
  simp [centeringMatrix_def]

/-- The centering matrix `centeringMatrix k` is symmetric for every `k : ℕ`. -/
theorem isSymm_centeringMatrix (k : ℕ) : (centeringMatrix k).IsSymm := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.transpose_apply, hij, eq_comm]

/-- For `1 ≤ k`, the centering matrix `centeringMatrix k` is idempotent. -/
theorem centeringMatrix_mul_self {k : ℕ} (hk : 1 ≤ k) :
    centeringMatrix k * centeringMatrix k = centeringMatrix k := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hall : Matrix.allOnesMatrix (Fin k) (Fin k) *
      (Matrix.allOnesMatrix (Fin k) (Fin k) : Matrix (Fin k) (Fin k) ℝ) =
      (k : ℝ) • Matrix.allOnesMatrix (Fin k) (Fin k) := by ext i j; simp [Matrix.mul_apply]
  rw [centeringMatrix_def]; simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, hall, smul_smul]; ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.allOnesMatrix_apply, smul_eq_mul,
    mul_one]; field_simp [hk_ne]; ring

private lemma charpoly_smul_centeringMatrix {k : ℕ} (hk : 1 ≤ k) (μ : ℝ) :
    (μ • centeringMatrix k).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C μ) ^ (k - 1) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let A : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -μ / (k : ℝ)
  have hdecomp : μ • centeringMatrix k = B * A - Matrix.scalar (Fin k) (-μ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.mul_apply, B, A, Matrix.scalar_apply]; ring
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, Matrix.mul_apply, B, A,
        Matrix.scalar_apply]; ring
  have hAB : A * B = Matrix.diagonal (fun _ : Fin 1 ↦ -μ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.diagonal_apply_eq]
    field_simp [hk_ne]
  have hcharAB : (A * B).charpoly = Polynomial.X + Polynomial.C μ := by
    rw [hAB, Matrix.charpoly_diagonal]; simp [sub_neg_eq_add]
  rw [hdecomp, Matrix.charpoly_sub_scalar, charpoly_mul_comm_pad_zero A B hk, hcharAB]
  simp only [mul_comp, pow_comp, add_comp, X_comp, C_comp, map_neg]; ring

/-- For `1 ≤ k`, `(centeringMatrix k).charpoly = X * (X - 1) ^ (k - 1)`. -/
theorem charpoly_centeringMatrix {k : ℕ} (hk : 1 ≤ k) :
    (centeringMatrix k).charpoly = Polynomial.X * (Polynomial.X - 1) ^ (k - 1) := by
  simpa using charpoly_smul_centeringMatrix hk 1

private lemma reindex_finCongr_matrixDirectSum_apply {n k : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) (i j : Fin n) :
    Matrix.reindex (finCongr (Nat.add_sub_of_le hkn)) (finCongr (Nat.add_sub_of_le hkn))
        (matrixDirectSum A B) i j =
      if hi : i.1 < k then if hj : j.1 < k then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if _ : j.1 < k then 0 else B ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ := by
  let e := finCongr (Nat.add_sub_of_le hkn)
  have he_lt : ∀ (x : Fin n) (hx : x.1 < k), e.symm x = Fin.castAdd (n - k) ⟨x.1, hx⟩ :=
    fun _ _ ↦ Fin.ext rfl
  have he_ge : ∀ (x : Fin n) (_ : ¬ x.1 < k), e.symm x = Fin.natAdd k ⟨x.1 - k, by omega⟩ :=
    fun x _ ↦ by ext; simp [e]; omega
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]; split_ifs with hi hj hj
  · rw [he_lt i hi, he_lt j hj, matrixDirectSum_castAdd_castAdd]
  · rw [he_lt i hi, he_ge j hj, matrixDirectSum_castAdd_natAdd]
  · rw [he_ge i hi, he_lt j hj, matrixDirectSum_natAdd_castAdd]
  · rw [he_ge i hi, he_ge j hj, matrixDirectSum_natAdd_natAdd]

/-- Two-block `finCongr` decomposition of `orthProjComplA` at the canonical two-block vector. -/
theorem orthProjComplA_twoBlockVec {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    orthProjComplA (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) =
      Matrix.reindex (finCongr (Nat.add_sub_of_le hkn.le)) (finCongr (Nat.add_sub_of_le hkn.le))
        (matrixDirectSum (centeringMatrix k) (centeringMatrix (n - k))) := by
  ext i j; rw [reindex_finCongr_matrixDirectSum_apply hkn.le, orthProjComplA_def]
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, twoBlockVec_apply, Matrix.smul_apply,
    Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one]; split_ifs with hi hj hj
  · simp only [centeringMatrix_apply]
    have hij : (⟨i.1, hi⟩ : Fin k) = ⟨j.1, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
    by_cases h : i = j
    · subst h; simp only [Matrix.one_apply_eq]
      linarith [twoValPos_sq_add_inv hk hkn, sq (twoValPos n k)]
    · simp only [Matrix.one_apply_ne h, Matrix.one_apply_ne (mt hij.mp h)]
      linarith [twoValPos_sq_add_inv hk hkn, sq (twoValPos n k)]
  · rw [Matrix.one_apply_ne (fun h : i = j ↦ hj (h ▸ hi)), twoValPos_mul_twoValNeg hk hkn]; ring
  · rw [Matrix.one_apply_ne (fun h : i = j ↦ hi (h ▸ hj)), mul_comm (twoValNeg n k),
      twoValPos_mul_twoValNeg hk hkn]; ring
  · simp only [centeringMatrix_apply, Nat.cast_sub hkn.le]
    have hij : (⟨i.1 - k, by omega⟩ : Fin (n - k)) = ⟨j.1 - k, by omega⟩ ↔ i = j := by
      simp only [Fin.ext_iff]; omega
    by_cases h : i = j
    · subst h; simp only [Matrix.one_apply_eq]
      linarith [twoValNeg_sq_add_inv hkn, sq (twoValNeg n k)]
    · simp only [Matrix.one_apply_ne h, Matrix.one_apply_ne (mt hij.mp h)]
      linarith [twoValNeg_sq_add_inv hkn, sq (twoValNeg n k)]

/-- Two-block `finCongr` decomposition of `reformulatedHessian m α (twoBlockVec n k a b)`. -/
theorem reformulatedHessian_twoBlockVec (m : ℕ) {n k : ℕ} (hkn : k ≤ n) (α a b : ℝ) :
    reformulatedHessian m α (twoBlockVec n k a b) =
      Matrix.reindex (finCongr (Nat.add_sub_of_le hkn)) (finCongr (Nat.add_sub_of_le hkn))
        (matrixDirectSum ((((m : ℝ) - 1) * a ^ (m - 2) - α) • (1 : Matrix (Fin k) (Fin k) ℝ))
          ((((m : ℝ) - 1) * b ^ (m - 2) - α) • (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℝ))) := by
  ext i j; rw [reindex_finCongr_matrixDirectSum_apply hkn, reformulatedHessian_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, twoBlockVec_apply, smul_eq_mul]
  split_ifs with hi hj hj
  · by_cases h : i = j
    · subst h; simp [hi]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h,
        Matrix.one_apply_ne (fun heq : (⟨i.1, hi⟩ : Fin k) = ⟨j.1, hj⟩ ↦
          h (Fin.ext (congrArg (Fin.val (n := k)) heq)))]
  · have h : i ≠ j := fun heq ↦ hj (heq ▸ hi)
    simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  · have h : i ≠ j := fun heq ↦ hi (heq ▸ hj)
    simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  · by_cases h : i = j
    · subst h; simp [hi]
    · have h' : (⟨i.1 - k, by omega⟩ : Fin (n - k)) ≠ ⟨j.1 - k, by omega⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; apply h; ext; omega
      simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, Matrix.one_apply_ne h']

private lemma reindex_self_mul {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [Semiring R]
    (e : ι₁ ≃ ι₂) (M N : Matrix ι₁ ι₁ R) :
    Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp fun x ↦ M (e.symm i) x * N x (e.symm j)

private lemma matrixDirectSum_mul {R : Type*} [Semiring R] {n₁ n₂ : ℕ}
    (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) R) (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) R) :
    matrixDirectSum A₁ B₁ * matrixDirectSum A₂ B₂ = matrixDirectSum (A₁ * A₂) (B₁ * B₂) := by
  rw [matrixDirectSum_def, matrixDirectSum_def, matrixDirectSum_def, reindex_self_mul]
  congr 1; simp [Matrix.fromBlocks_multiply]

/-- Two-block `finCongr` decomposition of `reformulatedProjHessian` at the canonical two-block
vector into `(σ_a • centeringMatrix k) ⊕ (σ_b • centeringMatrix (n - k))`. -/
theorem reformulatedProjHessian_twoBlockVec (m : ℕ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (α : ℝ) :
    reformulatedProjHessian m α (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) =
      Matrix.reindex (finCongr (Nat.add_sub_of_le hkn.le)) (finCongr (Nat.add_sub_of_le hkn.le))
        (matrixDirectSum ((((m : ℝ) - 1) * (twoValPos n k) ^ (m - 2) - α) • centeringMatrix k)
          ((((m : ℝ) - 1) * (twoValNeg n k) ^ (m - 2) - α) • centeringMatrix (n - k))) := by
  rw [reformulatedProjHessian_def, orthProjComplA_twoBlockVec hk hkn,
    reformulatedHessian_twoBlockVec m hkn.le α (twoValPos n k) (twoValNeg n k),
    reindex_self_mul, reindex_self_mul, matrixDirectSum_mul, matrixDirectSum_mul]
  congr 2 <;> simp [centeringMatrix_mul_self hk, centeringMatrix_mul_self (by omega : 1 ≤ n - k)]

private lemma reformulatedProjHessian_permMatrix_mulVec (m : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (α : ℝ) (u : Fin n → ℝ) : reformulatedProjHessian m α (π.permMatrix ℝ *ᵥ u) =
      Matrix.reindex π.symm π.symm (reformulatedProjHessian m α u) := by
  have horth : orthProjComplA (π.permMatrix ℝ *ᵥ u) =
      Matrix.reindex π.symm π.symm (orthProjComplA u) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [orthProjComplA_def, Matrix.permMatrix_mulVec, Matrix.vecMulVec_apply]
    · simp [orthProjComplA_def, Matrix.permMatrix_mulVec, Matrix.vecMulVec_apply,
        Matrix.one_apply_ne hij, Matrix.one_apply_ne (fun h ↦ hij (π.injective h))]
  have hhess : reformulatedHessian m α (π.permMatrix ℝ *ᵥ u) =
      Matrix.reindex π.symm π.symm (reformulatedHessian m α u) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [reformulatedHessian_def, Matrix.permMatrix_mulVec]
    · have hπ : π i ≠ π j := fun h ↦ hij (π.injective h)
      simp [reformulatedHessian_def, Matrix.permMatrix_mulVec, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ hπ, Matrix.one_apply_ne hij, Matrix.one_apply_ne hπ]
  rw [reformulatedProjHessian_def, horth, hhess, reindex_self_mul, reindex_self_mul,
    ← reformulatedProjHessian_def]

/-- Characteristic polynomial `X ^ 2 * (X - C σ_a) ^ (k - 1) * (X - C σ_b) ^ (n - k - 1)` of
`reformulatedProjHessian` at `π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)`. -/
theorem charpoly_reformulatedProjHessian_twoBlockVec (m : ℕ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (α : ℝ) (π : Equiv.Perm (Fin n)) : (reformulatedProjHessian m α
      (π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k))).charpoly =
      Polynomial.X ^ 2 *
        (Polynomial.X - Polynomial.C (((m : ℝ) - 1) * (twoValPos n k) ^ (m - 2) - α)) ^ (k - 1) *
        (Polynomial.X -
          Polynomial.C (((m : ℝ) - 1) * (twoValNeg n k) ^ (m - 2) - α)) ^ (n - k - 1) := by
  rw [reformulatedProjHessian_permMatrix_mulVec, Matrix.charpoly_reindex,
    reformulatedProjHessian_twoBlockVec m hk hkn α, Matrix.charpoly_reindex,
    charpoly_matrixDirectSum, charpoly_smul_centeringMatrix hk,
    charpoly_smul_centeringMatrix (by omega : 1 ≤ n - k)]; ring

/-! ### Tangent block-sum vanishing and quadratic-form decomposition -/

/-- Any `w : Fin n → ℝ` orthogonal to `twoBlockVec n k (twoValPos n k) (twoValNeg n k)`
(`1 ≤ k < n`) and `onesVec n` has zero sum on `{i | i < k}` and on `{i | ¬ i < k}`. -/
theorem sum_filter_eq_zero_of_tangent_twoBlockVec {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {w : Fin n → ℝ} (huw : twoBlockVec n k (twoValPos n k) (twoValNeg n k) ⬝ᵥ w = 0)
    (how : onesVec n ⬝ᵥ w = 0) :
    (∑ i : Fin n with i.1 < k, w i = 0) ∧ (∑ i : Fin n with ¬ i.1 < k, w i = 0) := by
  let S₁ : ℝ := ∑ i : Fin n with i.1 < k, w i; let S₂ : ℝ := ∑ i : Fin n with ¬ i.1 < k, w i
  have hsum_all : S₁ + S₂ = 0 := by
    have := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun i : Fin n ↦ i.1 < k) w
    have : ∑ i : Fin n, w i = 0 := by simpa [dotProduct] using how
    linarith
  have hsum_ab : twoValPos n k * S₁ + twoValNeg n k * S₂ = 0 := by
    have := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun i : Fin n ↦ i.1 < k)
      (fun i ↦ twoBlockVec n k (twoValPos n k) (twoValNeg n k) i * w i)
    have h1 : (∑ i : Fin n with i.1 < k,
        twoBlockVec n k (twoValPos n k) (twoValNeg n k) i * w i) = twoValPos n k * S₁ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [twoBlockVec_apply, ite_eq_left (Finset.mem_filter.mp hi).2]
    have h2 : (∑ i : Fin n with ¬ i.1 < k,
        twoBlockVec n k (twoValPos n k) (twoValNeg n k) i * w i) = twoValNeg n k * S₂ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [twoBlockVec_apply, ite_eq_right (Finset.mem_filter.mp hi).2]
    have : ∑ i : Fin n, twoBlockVec n k (twoValPos n k) (twoValNeg n k) i * w i = 0 := by
      simpa [dotProduct] using huw
    linarith
  have hfac : (twoValPos n k - twoValNeg n k) * S₁ = 0 := by
    linear_combination hsum_ab - twoValNeg n k * hsum_all
  have hS1 := (mul_eq_zero.mp hfac).resolve_left
    (sub_ne_zero.mpr (twoValNeg_lt_twoValPos hk hkn).ne')
  exact ⟨hS1, by linarith⟩

/-- Block sum-of-squares formula for the quadratic form of `reformulatedHessian`. -/
theorem dotProduct_reformulatedHessian_twoBlockVec (m : ℕ) {n k : ℕ} (α a b : ℝ) (w : Fin n → ℝ) :
    w ⬝ᵥ (reformulatedHessian m α (twoBlockVec n k a b) *ᵥ w) =
      (((m : ℝ) - 1) * a ^ (m - 2) - α) * (∑ i : Fin n with i.1 < k, w i ^ 2) +
        (((m : ℝ) - 1) * b ^ (m - 2) - α) * (∑ i : Fin n with ¬ i.1 < k, w i ^ 2) := by
  rw [reformulatedHessian_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  have hdiag : ∑ i : Fin n, w i *
        ((((m : ℝ) - 1) * (twoBlockVec n k a b i ^ (m - 2) * w i)) - α * w i) =
      ∑ i : Fin n, (((m : ℝ) - 1) * twoBlockVec n k a b i ^ (m - 2) - α) * w i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
  rw [hdiag, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun i : Fin n ↦ i.1 < k)]
  congr 1
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [twoBlockVec_apply, ite_eq_left (Finset.mem_filter.mp hi).2]
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [twoBlockVec_apply, ite_eq_right (Finset.mem_filter.mp hi).2]

/-! ### Private homeomorphism-invariance and second-order criteria helpers -/

private lemma isLocalMaxOn_comp_homeomorph {E : Type*} [TopologicalSpace E] (f : E → ℝ)
    {S : Set E} (e : E ≃ₜ E) (hS : ∀ x, e x ∈ S ↔ x ∈ S) (x : E) :
    IsLocalMaxOn f S (e x) ↔ IsLocalMaxOn (fun y ↦ f (e y)) S x := by
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff,
    IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [e.continuous.continuousAt.preimage_mem_nhds h] with y hy hyS
    exact hy ((hS y).mpr hyS)
  · have h' : ∀ᶠ y in 𝓝 (e.symm (e x)), y ∈ S → f (e y) ≤ f (e x) := by rwa [e.symm_apply_apply]
    filter_upwards [e.symm.continuous.continuousAt.preimage_mem_nhds h'] with y hy hyS
    have hle := hy ((hS (e.symm y)).mp (by rwa [e.apply_symm_apply]))
    rwa [e.apply_symm_apply] at hle
private lemma isStrictLocalMaxOn_comp_homeomorph {E : Type*} [TopologicalSpace E] (f : E → ℝ)
    {S : Set E} (e : E ≃ₜ E) (hS : ∀ x, e x ∈ S ↔ x ∈ S) (x : E) :
    IsStrictLocalMaxOn f S (e x) ↔ IsStrictLocalMaxOn (fun y ↦ f (e y)) S x := by
  rw [isStrictLocalMaxOn_iff, isStrictLocalMaxOn_iff, hS x]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [e.continuous.continuousAt.preimage_mem_nhds h] with y hy hyS hyne
    exact hy ((hS y).mpr hyS) fun heq ↦ hyne (e.injective heq)
  · have h' : ∀ᶠ y in 𝓝 (e.symm (e x)), y ∈ S → y ≠ x → f (e y) < f (e x) := by
      rwa [e.symm_apply_apply]
    filter_upwards [e.symm.continuous.continuousAt.preimage_mem_nhds h'] with y hy hyS hyne
    have hlt := hy ((hS (e.symm y)).mp (by rwa [e.apply_symm_apply]))
      fun heq ↦ hyne (by rw [← heq, e.apply_symm_apply]); rwa [e.apply_symm_apply] at hlt
private lemma isStrictLocalMinOn_iff_isStrictLocalMaxOn_neg {E : Type*} [TopologicalSpace E]
    (f : E → ℝ) (S : Set E) (x : E) :
    Optimization.IsStrictLocalMinOn f S x ↔ IsStrictLocalMaxOn (fun y ↦ -f y) S x := by
  simpa only [neg_neg] using
    (isStrictLocalMaxOn_iff_isStrictLocalMinOn_neg (fun y ↦ -f y) S x).symm
private def permHomeomorph {n : ℕ} (π : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun w := π.permMatrix ℝ *ᵥ w
  invFun w := (π⁻¹).permMatrix ℝ *ᵥ w
  left_inv w := by ext i; simp [Matrix.permMatrix_mulVec]
  right_inv w := by ext i; simp [Matrix.permMatrix_mulVec]
  continuous_toFun := continuous_pi fun i ↦ by
    simp only [Matrix.permMatrix_mulVec, Function.comp_apply]; exact continuous_apply (π i)
  continuous_invFun := continuous_pi fun i ↦ by
    simp only [Matrix.permMatrix_mulVec, Function.comp_apply]; exact continuous_apply (π⁻¹ i)
@[simp] private lemma permHomeomorph_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (w : Fin n → ℝ) :
    permHomeomorph π w = π.permMatrix ℝ *ᵥ w := rfl
@[simp] private lemma homeomorph_neg_apply {n : ℕ} (w : Fin n → ℝ) :
    Homeomorph.neg (Fin n → ℝ) w = -w := rfl
private lemma isStrictLocalMaxOn_permMatrix_iff (m : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (u : Fin n → ℝ) :
    IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) (π.permMatrix ℝ *ᵥ u) ↔
      IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u := by
  simpa only [permHomeomorph_apply, reformulatedObj_permMatrix_mulVec] using
    isStrictLocalMaxOn_comp_homeomorph (reformulatedObj m) (permHomeomorph π)
      (permMatrix_mulVec_mem_reformulatedFeasibleSet_iff π) u
private lemma isLocalMaxOn_permMatrix_iff (m : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (u : Fin n → ℝ) :
    IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) (π.permMatrix ℝ *ᵥ u) ↔
      IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u := by
  simpa only [permHomeomorph_apply, reformulatedObj_permMatrix_mulVec] using
    isLocalMaxOn_comp_homeomorph (reformulatedObj m) (permHomeomorph π)
      (permMatrix_mulVec_mem_reformulatedFeasibleSet_iff π) u
private lemma isStrictLocalMinOn_permMatrix_iff (m : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (u : Fin n → ℝ) : Optimization.IsStrictLocalMinOn (reformulatedObj m)
      (reformulatedFeasibleSet n) (π.permMatrix ℝ *ᵥ u) ↔
      Optimization.IsStrictLocalMinOn (reformulatedObj m) (reformulatedFeasibleSet n) u := by
  rw [isStrictLocalMinOn_iff_isStrictLocalMaxOn_neg,
    isStrictLocalMinOn_iff_isStrictLocalMaxOn_neg]
  simpa only [permHomeomorph_apply, reformulatedObj_permMatrix_mulVec] using
    isStrictLocalMaxOn_comp_homeomorph (fun y ↦ -reformulatedObj m y) (permHomeomorph π)
      (permMatrix_mulVec_mem_reformulatedFeasibleSet_iff π) u
private lemma isSaddlePointOn_permMatrix_iff (m : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (u : Fin n → ℝ) :
    IsSaddlePointOn (reformulatedObj m) (reformulatedFeasibleSet n) (π.permMatrix ℝ *ᵥ u) ↔
      IsSaddlePointOn (reformulatedObj m) (reformulatedFeasibleSet n) u := by
  have hmin : IsLocalMinOn (reformulatedObj m) (reformulatedFeasibleSet n) (π.permMatrix ℝ *ᵥ u) ↔
      IsLocalMinOn (reformulatedObj m) (reformulatedFeasibleSet n) u := by
    have hneg : ∀ z, IsLocalMinOn (reformulatedObj m) (reformulatedFeasibleSet n) z ↔
        IsLocalMaxOn (fun y ↦ -reformulatedObj m y) (reformulatedFeasibleSet n) z := fun _ ↦
      ⟨fun h ↦ h.neg, fun h ↦ by simpa only [neg_neg] using h.neg⟩
    rw [hneg, hneg]; simpa only [permHomeomorph_apply, reformulatedObj_permMatrix_mulVec] using
      isLocalMaxOn_comp_homeomorph (fun y ↦ -reformulatedObj m y) (permHomeomorph π)
        (permMatrix_mulVec_mem_reformulatedFeasibleSet_iff π) u
  rw [isSaddlePointOn_iff, isSaddlePointOn_iff,
    permMatrix_mulVec_mem_reformulatedFeasibleSet_iff, isLocalMaxOn_permMatrix_iff, hmin]
private lemma neg_mem_reformulatedFeasibleSet_iff {n : ℕ} (x : Fin n → ℝ) :
    -x ∈ reformulatedFeasibleSet n ↔ x ∈ reformulatedFeasibleSet n :=
  ⟨fun h ↦ by simpa using neg_mem_reformulatedFeasibleSet h, neg_mem_reformulatedFeasibleSet⟩
private lemma exists_kkt_twoBlockVec (m n k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ β : ℝ, IsReformulatedKKT m (twoBlockVec n k (twoValPos n k) (twoValNeg n k))
      (reformulatedObj m (twoBlockVec n k (twoValPos n k) (twoValNeg n k))) β := by
  have hstat := isReformulatedStationary_permMatrix_twoBlockVec m hk hkn (Equiv.refl _)
  rw [isReformulatedStationary_permMatrix_mulVec_iff, isReformulatedStationary_iff] at hstat
  obtain ⟨_, β, hkkt⟩ := hstat; exact ⟨β, hkkt.alpha_eq hm ▸ hkkt⟩
private lemma exists_same_entry_tangent_witness (m : ℕ) {n : ℕ} (u : Fin n → ℝ) (α : ℝ)
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (v : ℝ) (hu₀ : u i₀ = v) (hu₁ : u i₁ = v) :
    ∃ w : Fin n → ℝ, u ⬝ᵥ w = 0 ∧ onesVec n ⬝ᵥ w = 0 ∧ w ≠ 0 ∧
      w ⬝ᵥ (reformulatedHessian m α u *ᵥ w) = 2 * (((m : ℝ) - 1) * v ^ (m - 2) - α) := by
  let w : Fin n → ℝ := Pi.single i₀ 1 - Pi.single i₁ 1
  refine ⟨w, by simp [w, dotProduct_sub, hu₀, hu₁], by simp [w, dotProduct_sub], fun hw ↦ ?_, ?_⟩
  · have h0 := congrFun hw i₀; simp [w, hne] at h0
  · simp [w, reformulatedHessian_def, sub_dotProduct, Matrix.mulVec_sub, hne, hne.symm, hu₀,
      hu₁]; ring
private lemma isStrictLocalMaxOn_twoBlockVec_one_of_sigma_b_neg {m n : ℕ} (hm : 2 ≤ m)
    (hn : 3 ≤ n) (hσb : ((m : ℝ) - 1) * (twoValNeg n 1) ^ (m - 2) -
      reformulatedObj m (twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1)) < 0) :
    IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1)) := by
  obtain ⟨β, hkkt⟩ := exists_kkt_twoBlockVec m n 1 (by omega) (le_refl 1) (by omega)
  refine isStrictLocalMaxOn_of_reformulatedHessian_neg hm (by omega) hkkt fun w huw how hwne ↦ ?_
  obtain ⟨hS1, _⟩ := sum_filter_eq_zero_of_tangent_twoBlockVec (le_refl 1) (by omega) huw how
  have hfilt1 : ({i : Fin n | i.1 < 1} : Finset (Fin n)) = {⟨0, by omega⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  rw [hfilt1, Finset.sum_singleton] at hS1
  have hsq1 : (∑ i : Fin n with i.1 < 1, w i ^ 2) = 0 := by
    rw [hfilt1, Finset.sum_singleton, hS1, sq, mul_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, w i ≠ 0 := by by_contra! hall; exact hwne (funext hall)
  have hi₀_ge : ¬ i₀.1 < 1 :=
    fun hlt ↦ hi₀ (by rwa [show i₀ = ⟨0, by omega⟩ by ext; dsimp; omega])
  rw [dotProduct_reformulatedHessian_twoBlockVec, hsq1, mul_zero, zero_add]
  exact mul_neg_of_neg_of_pos hσb (Finset.sum_pos' (fun i _ ↦ sq_nonneg (w i))
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_ge⟩, sq_pos_of_ne_zero hi₀⟩)
private lemma isSaddlePointOn_twoBlockVec_of_sigma_signs {m n k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hkn : k ≤ n - 2) (hσa : 0 < ((m : ℝ) - 1) * (twoValPos n k) ^ (m - 2) -
      reformulatedObj m (twoBlockVec n k (twoValPos n k) (twoValNeg n k)))
    (hσb : ((m : ℝ) - 1) * (twoValNeg n k) ^ (m - 2) -
      reformulatedObj m (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) < 0) :
    IsSaddlePointOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) := by
  let u := twoBlockVec n k (twoValPos n k) (twoValNeg n k)
  obtain ⟨β, hkkt⟩ := exists_kkt_twoBlockVec m n k (by omega) (by omega) (by omega)
  obtain ⟨wPos, hwP1, hwP2, _, hwP_eq⟩ := exists_same_entry_tangent_witness m u
    (reformulatedObj m u) (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
    (twoValPos n k) (by simp [u, twoBlockVec_apply, show 0 < k by omega])
    (by simp [u, twoBlockVec_apply, show 1 < k by omega])
  obtain ⟨wNeg, hwN1, hwN2, _, hwN_eq⟩ := exists_same_entry_tangent_witness m u
    (reformulatedObj m u) (i₀ := ⟨k, by omega⟩) (i₁ := ⟨k + 1, by omega⟩) (by simp [Fin.ext_iff])
    (twoValNeg n k) (by simp [u, twoBlockVec_apply])
    (by simp [u, twoBlockVec_apply, show ¬ k + 1 < k by omega])
  exact isSaddlePointOn_of_reformulatedHessian_indefinite hm (by omega) hkkt
    hwP1 hwP2 (by linarith) hwN1 hwN2 (by linarith)
private lemma not_isLocalMaxOn_twoBlockVec_of_sigma_a_pos {m n k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hkn : k < n) (hσa : 0 < ((m : ℝ) - 1) * (twoValPos n k) ^ (m - 2) -
      reformulatedObj m (twoBlockVec n k (twoValPos n k) (twoValNeg n k))) :
    ¬ IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) := by
  let u := twoBlockVec n k (twoValPos n k) (twoValNeg n k)
  obtain ⟨β, hkkt⟩ := exists_kkt_twoBlockVec m n k (by omega) (by omega) hkn
  obtain ⟨wPos, hwP1, hwP2, _, hwP_eq⟩ := exists_same_entry_tangent_witness m u
    (reformulatedObj m u) (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
    (twoValPos n k) (by simp [u, twoBlockVec_apply, show 0 < k by omega])
    (by simp [u, twoBlockVec_apply, show 1 < k by omega])
  exact not_isLocalMaxOn_of_exists_pos_reformulatedHessian hm (by omega) hkkt
    hwP1 hwP2 (by linarith)
private lemma neg_twoBlockVec_eq_perm {n k : ℕ} (hkn : k ≤ n) :
    -(twoBlockVec n k (twoValPos n k) (twoValNeg n k)) = Fin.revPerm.permMatrix ℝ *ᵥ
      twoBlockVec n (n - k) (twoValPos n (n - k)) (twoValNeg n (n - k)) := by
  ext i; rw [Pi.neg_apply, Matrix.permMatrix_mulVec, Function.comp_apply, Fin.revPerm_apply,
    twoBlockVec_apply, twoBlockVec_apply, twoValPos_sub_eq_neg_twoValNeg hkn,
    twoValNeg_sub_eq_neg_twoValPos hkn]
  have := Fin.val_rev i; have := i.2; split_ifs <;> first | rfl | omega

/-! ### Odd-order optimality classification of two-valued stationary points -/

private lemma sigma_signs_twoBlockVec_of_odd (m n k : ℕ) (hm : 3 ≤ m) (hodd : Odd m)
    (hk : 1 ≤ k) (hkn : k < n) : ((m : ℝ) - 1) * (twoValNeg n k) ^ (m - 2) -
      reformulatedObj m (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) < 0 ∧
      0 < ((m : ℝ) - 1) * (twoValPos n k) ^ (m - 2) -
        reformulatedObj m (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) := by
  obtain ⟨β, hkkt⟩ := exists_kkt_twoBlockVec m n k (by omega) hk hkn
  have hroot := ((isReformulatedKKT_iff m _ _ β).mp hkkt).2
  have ha := hroot ⟨0, by omega⟩; have hb := hroot ⟨k, hkn⟩
  simp only [twoBlockVec_apply, show (0 : ℕ) < k by omega, ↓reduceIte, lt_self_iff_false] at ha hb
  exact deriv_sign_roots_of_odd hm hodd (twoValNeg_lt_twoValPos hk hkn) ha hb

/-- Strict local maximality of `k = 1` permuted two-block vectors for odd `m ≥ 3`, `n ≥ 3`. -/
theorem isStrictLocalMaxOn_twoBlockVec_one_of_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1)) := by
  rw [isStrictLocalMaxOn_permMatrix_iff]; exact isStrictLocalMaxOn_twoBlockVec_one_of_sigma_b_neg
    (by omega) hn (sigma_signs_twoBlockVec_of_odd m n 1 hm hodd (le_refl 1) (by omega)).1

/-- Local maximality of `k = 1` permuted two-block vectors for odd `m ≥ 3`, `n ≥ 3`. -/
theorem isLocalMaxOn_twoBlockVec_one_of_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hn : 3 ≤ n)
    (π : Equiv.Perm (Fin n)) : IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1)) :=
  (isStrictLocalMaxOn_twoBlockVec_one_of_odd hm hodd hn π).isLocalMaxOn

/-- Saddle-point property of permuted two-block vectors for odd `m ≥ 3` and `2 ≤ k ≤ n - 2`. -/
theorem isSaddlePointOn_twoBlockVec_of_odd {m n k : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hk : 2 ≤ k)
    (hkn : k ≤ n - 2) (π : Equiv.Perm (Fin n)) :
    IsSaddlePointOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)) := by
  rw [isSaddlePointOn_permMatrix_iff]
  obtain ⟨hσb, hσa⟩ := sigma_signs_twoBlockVec_of_odd m n k hm hodd (by omega) (by omega)
  exact isSaddlePointOn_twoBlockVec_of_sigma_signs (by omega) hk hkn hσa hσb

/-- Saddle-point property of permuted two-block vectors for odd `m ≥ 3` and `2 ≤ k ≤ n / 2`. -/
theorem isSaddlePointOn_twoBlockVec_le_half_of_odd {m n k : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (hk : 2 ≤ k) (hhalf : k ≤ n / 2) (π : Equiv.Perm (Fin n)) :
    IsSaddlePointOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)) :=
  isSaddlePointOn_twoBlockVec_of_odd hm hodd hk (by omega) π

/-- Strict local minimality of `k = n - 1` permuted two-block vectors for odd `m ≥ 3`, `n ≥ 3`. -/
theorem isStrictLocalMinOn_twoBlockVec_pred_of_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    Optimization.IsStrictLocalMinOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n (n - 1) (twoValPos n (n - 1)) (twoValNeg n (n - 1))) := by
  rw [isStrictLocalMinOn_permMatrix_iff, ← isStrictLocalMinOn_permMatrix_iff m Fin.revPerm,
    ← neg_twoBlockVec_eq_perm (by omega : 1 ≤ n), isStrictLocalMinOn_iff_isStrictLocalMaxOn_neg]
  have hcomp := isStrictLocalMaxOn_comp_homeomorph (fun y ↦ -reformulatedObj m y)
    (Homeomorph.neg (Fin n → ℝ)) neg_mem_reformulatedFeasibleSet_iff
    (twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1))
  have hfn : (fun y : Fin n → ℝ ↦ -reformulatedObj m (-y)) = reformulatedObj m := by
    ext y; rw [reformulatedObj_neg, hodd.neg_one_pow]; ring
  simp only [homeomorph_neg_apply, hfn] at hcomp; rw [hcomp]
  simpa [isStrictLocalMaxOn_permMatrix_iff] using
    isStrictLocalMaxOn_twoBlockVec_one_of_odd hm hodd hn (Equiv.refl _)

/-- Non-maximality of permuted two-block vectors for odd `m ≥ 3` and `2 ≤ k ≤ n - 1`. -/
theorem not_isLocalMaxOn_twoBlockVec_of_two_le_of_odd {m n k : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (hk : 2 ≤ k) (hkn : k ≤ n - 1) (π : Equiv.Perm (Fin n)) :
    ¬ IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)) := by
  rw [isLocalMaxOn_permMatrix_iff]; exact not_isLocalMaxOn_twoBlockVec_of_sigma_a_pos (by omega)
    hk (by omega) (sigma_signs_twoBlockVec_of_odd m n k hm hodd (by omega) (by omega)).2

/-! ### Even-order two-valued optimality classification and concrete sign witnesses -/

private lemma exists_two_mul_of_even {m : ℕ} (heven : Even m) : ∃ r : ℕ, m = 2 * r := by
  obtain ⟨r, rfl⟩ := heven; exact ⟨r, by ring⟩
private lemma twoValPos_sq_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    twoValPos n k ^ 2 = ((n : ℝ) - k) / ((k : ℝ) * n) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := twoValPos_sq_add_inv hk hkn; field_simp [hk_ne, hn_ne] at h ⊢; linarith
private lemma twoValNeg_sq_eq {n k : ℕ} (hkn : k < n) :
    twoValNeg n k ^ 2 = (k : ℝ) / (((n : ℝ) - k) * n) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk_ne : (n : ℝ) - k ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hkn)).ne'
  have h := twoValNeg_sq_add_inv hkn; field_simp [hn_ne, hnk_ne] at h ⊢; linarith

/-- Exact quotient formula for `σ_b` via `evenSignPoly m n k` when `m = 2 * r` (`2 ≤ r`). -/
theorem sigma_b_twoBlockVec_even_eq {m r n k : ℕ} (hm : m = 2 * r) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hkn : k < n) : ((m : ℝ) - 1) * (twoValNeg n k) ^ (m - 2) -
      reformulatedObj m (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) =
      evenSignPoly m n k / (((n : ℝ) - k) ^ (r - 1) * (k : ℝ) ^ (r - 1) * (n : ℝ) ^ r) := by
  subst hm; obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk_ne : (n : ℝ) - k ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hkn)).ne'
  rw [reformulatedObj_twoBlockVec (2 * (s + 1)) hkn.le, evenSignPoly_apply,
    show 2 * (s + 1) - 2 = 2 * s by omega, show 2 * (s + 1) - 1 = s + s + 1 by omega,
    Nat.add_sub_cancel, pow_mul, pow_mul, pow_mul, twoValPos_sq_eq hk hkn, twoValNeg_sq_eq hkn,
    show 2 * s = s + s by omega]
  simp only [div_pow, mul_pow, pow_add, pow_one]; field_simp [hk_ne, hn_ne, hnk_ne]; ring

private lemma exists_pos_denom_sigma_b_even (m n k : ℕ) (hm : 4 ≤ m) (heven : Even m)
    (hk : 1 ≤ k) (hkn : k < n) : ∃ D : ℝ, 0 < D ∧ ((m : ℝ) - 1) * (twoValNeg n k) ^ (m - 2) -
      reformulatedObj m (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) =
      evenSignPoly m n k / D := by
  obtain ⟨r, rfl⟩ := exists_two_mul_of_even heven
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  exact ⟨_, by positivity, sigma_b_twoBlockVec_even_eq rfl (by omega) hk hkn⟩

/-- Strict positivity of `σ_a` for even `m ≥ 4` and `1 ≤ k ≤ n / 2`. -/
theorem sigma_a_twoBlockVec_even_pos {m n k : ℕ} (hm : 4 ≤ m) (heven : Even m) (hk : 1 ≤ k)
    (hhalf : k ≤ n / 2) : 0 < ((m : ℝ) - 1) * (twoValPos n k) ^ (m - 2) -
      reformulatedObj m (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) := by
  have hkn : k < n := (by omega); obtain ⟨r, rfl⟩ := exists_two_mul_of_even heven
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have hk_le_nk : (k : ℝ) ≤ (n : ℝ) - k := by
    linarith [show 2 * (k : ℝ) ≤ n by exact_mod_cast (by omega : 2 * k ≤ n)]
  have hbsq_le : twoValNeg n k ^ 2 ≤ twoValPos n k ^ 2 := by
    rw [twoValNeg_sq_eq hkn, twoValPos_sq_eq hk hkn,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc (k : ℝ) * ((k : ℝ) * n) = (k : ℝ) ^ 2 * n := by ring
      _ ≤ ((n : ℝ) - k) ^ 2 * n := by gcongr
      _ = ((n : ℝ) - k) * (((n : ℝ) - k) * n) := by ring
  have hbpow_le : twoValNeg n k ^ (2 * r - 2) ≤ twoValPos n k ^ (2 * r - 2) := by
    rw [show 2 * r - 2 = 2 * (r - 1) by omega, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hbsq_le (r - 1)
  have hobj_eq : reformulatedObj (2 * r) (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) =
      (((n : ℝ) - k) / n) * twoValPos n k ^ (2 * r - 2) +
        ((k : ℝ) / n) * twoValNeg n k ^ (2 * r - 2) := by
    conv_lhs =>
      rw [reformulatedObj_twoBlockVec (2 * r) hkn.le, show 2 * r = 2 + (2 * r - 2) by omega]
    rw [pow_add, pow_add, twoValPos_sq_eq hk hkn, twoValNeg_sq_eq hkn]
    field_simp [hk_pos.ne', hn_pos.ne', hnk_pos.ne']
  have hobj_le : reformulatedObj (2 * r) (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) ≤
      twoValPos n k ^ (2 * r - 2) := by
    rw [hobj_eq]; calc (((n : ℝ) - k) / n) * twoValPos n k ^ (2 * r - 2) +
          ((k : ℝ) / n) * twoValNeg n k ^ (2 * r - 2)
      _ ≤ (((n : ℝ) - k) / n) * twoValPos n k ^ (2 * r - 2) +
            ((k : ℝ) / n) * twoValPos n k ^ (2 * r - 2) := by gcongr
      _ = twoValPos n k ^ (2 * r - 2) := by field_simp [hn_pos.ne']; ring
  have ha_pow_pos : 0 < twoValPos n k ^ (2 * r - 2) := pow_pos (twoValPos_pos hk hkn) (2 * r - 2)
  have hm_ge : (4 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := (by exact_mod_cast hm); nlinarith

/-- At `(n, m) = (3, 4)` and `k = 1`, `evenSignPoly 4 3 1 = 0`. -/
theorem evenSignPoly_three_four_one : evenSignPoly 4 3 1 = 0 := by
  rw [evenSignPoly_apply]; norm_num

private lemma nat_linear_lt_pow_of_five_le :
    ∀ {d a : ℕ}, 2 ≤ a → (d + 5) * (a + 1) + 1 < a ^ (d + 5)
  | 0, a, ha => by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha; dsimp
      have : (2 + b) ^ 5 = 32 + 80 * b + 80 * b ^ 2 + 40 * b ^ 3 + 10 * b ^ 4 + b ^ 5 := by ring
      omega
  | d + 1, a, ha => by
      have ih := nat_linear_lt_pow_of_five_le (d := d) ha
      have : (d + 1 + 5) * (a + 1) = (d + 5) * (a + 1) + (a + 1) := by ring
      have : a + 1 ≤ (d + 5) * (a + 1) := Nat.le_mul_of_pos_left (a + 1) (by omega)
      calc (d + 1 + 5) * (a + 1) + 1 < 2 * ((d + 5) * (a + 1) + 2) := by omega
        _ ≤ 2 * a ^ (d + 5) := Nat.mul_le_mul_left 2 ih
        _ ≤ a * a ^ (d + 5) := Nat.mul_le_mul_right _ ha
        _ = a ^ (d + 1 + 5) := by rw [← pow_succ']

/-- For even `m ≥ 4` and `n ≥ 3` with `(n, m) ≠ (3, 4)`, `evenSignPoly m n 1 < 0`. -/
theorem evenSignPoly_one_neg {m n : ℕ} (hm : 4 ≤ m) (heven : Even m) (hn : 3 ≤ n)
    (hnm : (n, m) ≠ (3, 4)) : evenSignPoly m n 1 < 0 := by
  by_cases hm4 : m = 4
  · subst hm4; have hn4 : 4 ≤ n := by by_contra! hlt; exact hnm (Prod.ext (by omega) rfl)
    have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have heval : evenSignPoly 4 n 1 = -(((n : ℝ) - 3) * (n : ℝ) ^ 2) := by
      rw [evenSignPoly_apply]; norm_num; ring
    rw [heval]; nlinarith
  · obtain ⟨r, rfl⟩ := exists_two_mul_of_even heven; have hm6 : 6 ≤ 2 * r := by omega
    let d : ℕ := 2 * r - 6; let a : ℕ := n - 1
    have hcast : ((d + 5 : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) + 1 < ((a : ℝ) ^ (d + 5)) := by
      exact_mod_cast nat_linear_lt_pow_of_five_le (d := d) (a := a) (by omega)
    rw [show d + 5 = 2 * r - 1 by omega, show (a + 1 : ℕ) = n by omega,
      show (a : ℝ) = (n : ℝ) - 1 by simp [a, Nat.cast_sub (by omega : 1 ≤ n)],
      show ((2 * r - 1 : ℕ) : ℝ) = ((2 * r : ℕ) : ℝ) - 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_one]] at hcast
    rw [evenSignPoly_apply, Nat.cast_one, one_pow, one_pow, mul_one]; linarith

/-- Strict local maximality of `k = 1` permuted two-block vectors for even `m ≥ 4`, `n ≥ 3`,
`(n, m) ≠ (3, 4)`. -/
theorem isStrictLocalMaxOn_twoBlockVec_one_of_even {m n : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hn : 3 ≤ n) (hnm : (n, m) ≠ (3, 4)) (π : Equiv.Perm (Fin n)) :
    IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1)) := by
  rw [isStrictLocalMaxOn_permMatrix_iff]
  obtain ⟨D, hD, hσb_eq⟩ := exists_pos_denom_sigma_b_even m n 1 hm heven (le_refl 1) (by omega)
  refine isStrictLocalMaxOn_twoBlockVec_one_of_sigma_b_neg (by omega) hn ?_
  rw [hσb_eq]; exact div_neg_of_neg_of_pos (evenSignPoly_one_neg hm heven hn hnm) hD

/-- Local maximality of `k = 1` permuted two-block vectors for even `m ≥ 4`, `n ≥ 3`,
`(n, m) ≠ (3, 4)`. -/
theorem isLocalMaxOn_twoBlockVec_one_of_even {m n : ℕ} (hm : 4 ≤ m) (heven : Even m) (hn : 3 ≤ n)
    (hnm : (n, m) ≠ (3, 4)) (π : Equiv.Perm (Fin n)) :
    IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1)) :=
  (isStrictLocalMaxOn_twoBlockVec_one_of_even hm heven hn hnm π).isLocalMaxOn

/-- Strict local minimality of permuted two-block vectors for even `m ≥ 4`, `2 ≤ k ≤ n / 2` when
`0 < evenSignPoly m n k`. -/
theorem isStrictLocalMinOn_twoBlockVec_of_even_pos {m n k : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hk : 2 ≤ k) (hhalf : k ≤ n / 2) (hsign : 0 < evenSignPoly m n k) (π : Equiv.Perm (Fin n)) :
    Optimization.IsStrictLocalMinOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)) := by
  rw [isStrictLocalMinOn_permMatrix_iff]; have hkn : k < n := (by omega)
  obtain ⟨β, hkkt⟩ := exists_kkt_twoBlockVec m n k (by omega) (by omega) hkn
  have hσa := sigma_a_twoBlockVec_even_pos hm heven (by omega) hhalf
  obtain ⟨D, hD, hσb_eq⟩ := exists_pos_denom_sigma_b_even m n k hm heven (by omega) hkn
  have hσb : 0 < ((m : ℝ) - 1) * (twoValNeg n k) ^ (m - 2) -
      reformulatedObj m (twoBlockVec n k (twoValPos n k) (twoValNeg n k)) :=
    hσb_eq ▸ div_pos hsign hD
  refine isStrictLocalMinOn_of_reformulatedHessian_pos (by omega) (by omega) hkkt
    fun w _ _ hwne ↦ ?_
  rw [dotProduct_reformulatedHessian_twoBlockVec]
  have hS1_nn : 0 ≤ ∑ i : Fin n with i.1 < k, w i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hS2_nn : 0 ≤ ∑ i : Fin n with ¬ i.1 < k, w i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, w i ≠ 0 := by by_contra! hall; exact hwne (funext hall)
  have hsum_pos : 0 < (∑ i : Fin n with i.1 < k, w i ^ 2) +
      (∑ i : Fin n with ¬ i.1 < k, w i ^ 2) := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  by_cases h1 : 0 < ∑ i : Fin n with i.1 < k, w i ^ 2
  · exact add_pos_of_pos_of_nonneg (mul_pos hσa h1) (mul_nonneg hσb.le hS2_nn)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hσa.le hS1_nn) (mul_pos hσb (by linarith))

/-- Local minimality of permuted two-block vectors for even `m ≥ 4`, `2 ≤ k ≤ n / 2` when
`0 < evenSignPoly m n k`. -/
theorem isLocalMinOn_twoBlockVec_of_even_pos {m n k : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hk : 2 ≤ k) (hhalf : k ≤ n / 2) (hsign : 0 < evenSignPoly m n k) (π : Equiv.Perm (Fin n)) :
    IsLocalMinOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)) := by
  have h := (isStrictLocalMinOn_iff_isStrictLocalMaxOn_neg (reformulatedObj m)
    (reformulatedFeasibleSet n) _).mp
      (isStrictLocalMinOn_twoBlockVec_of_even_pos hm heven hk hhalf hsign π)
  simpa only [neg_neg] using h.isLocalMaxOn.neg

/-- Saddle-point property of permuted two-block vectors for even `m ≥ 4`, `2 ≤ k ≤ n / 2` when
`evenSignPoly m n k < 0`. -/
theorem isSaddlePointOn_twoBlockVec_of_even_neg {m n k : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hk : 2 ≤ k) (hhalf : k ≤ n / 2) (hsign : evenSignPoly m n k < 0) (π : Equiv.Perm (Fin n)) :
    IsSaddlePointOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)) := by
  rw [isSaddlePointOn_permMatrix_iff]
  obtain ⟨D, hD, hσb_eq⟩ := exists_pos_denom_sigma_b_even m n k hm heven (by omega) (by omega)
  exact isSaddlePointOn_twoBlockVec_of_sigma_signs (by omega) hk (by omega)
    (sigma_a_twoBlockVec_even_pos hm heven (by omega) hhalf)
    (hσb_eq ▸ div_neg_of_neg_of_pos hsign hD)

/-- Non-maximality of permuted two-block vectors for even `m ≥ 4` and `2 ≤ k ≤ n / 2`. -/
theorem not_isLocalMaxOn_twoBlockVec_of_two_le_le_half_of_even {m n k : ℕ} (hm : 4 ≤ m)
    (heven : Even m) (hk : 2 ≤ k) (hhalf : k ≤ n / 2) (π : Equiv.Perm (Fin n)) :
    ¬ IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)) := by
  rw [isLocalMaxOn_permMatrix_iff]; exact not_isLocalMaxOn_twoBlockVec_of_sigma_a_pos (by omega)
    hk (by omega) (sigma_a_twoBlockVec_even_pos hm heven (by omega) hhalf)

private lemma isStrictLocalMaxOn_neg_iff_of_even {m n : ℕ} (heven : Even m) (u : Fin n → ℝ) :
    IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) (-u) ↔
      IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u := by
  have hfn : (fun y : Fin n → ℝ ↦ reformulatedObj m (-y)) = reformulatedObj m := by
    ext y; rw [reformulatedObj_neg, heven.neg_one_pow, one_mul]
  simpa only [homeomorph_neg_apply, hfn] using isStrictLocalMaxOn_comp_homeomorph
    (reformulatedObj m) (Homeomorph.neg (Fin n → ℝ)) neg_mem_reformulatedFeasibleSet_iff u
private lemma isLocalMaxOn_neg_iff_of_even {m n : ℕ} (heven : Even m) (u : Fin n → ℝ) :
    IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) (-u) ↔
      IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u := by
  have hfn : (fun y : Fin n → ℝ ↦ reformulatedObj m (-y)) = reformulatedObj m := by
    ext y; rw [reformulatedObj_neg, heven.neg_one_pow, one_mul]
  simpa only [homeomorph_neg_apply, hfn] using isLocalMaxOn_comp_homeomorph
    (reformulatedObj m) (Homeomorph.neg (Fin n → ℝ)) neg_mem_reformulatedFeasibleSet_iff u

/-- Strict local maximality of `k = n - 1` permuted two-block vectors for even `m ≥ 4`, `n ≥ 3`,
`(n, m) ≠ (3, 4)`. -/
theorem isStrictLocalMaxOn_twoBlockVec_pred_of_even {m n : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hn : 3 ≤ n) (hnm : (n, m) ≠ (3, 4)) (π : Equiv.Perm (Fin n)) :
    IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n (n - 1) (twoValPos n (n - 1)) (twoValNeg n (n - 1))) := by
  rw [isStrictLocalMaxOn_permMatrix_iff, ← isStrictLocalMaxOn_neg_iff_of_even heven,
    neg_twoBlockVec_eq_perm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega]
  exact isStrictLocalMaxOn_twoBlockVec_one_of_even hm heven hn hnm Fin.revPerm

/-- Non-maximality of permuted two-block vectors for even `m ≥ 4` and `2 ≤ k ≤ n - 2`. -/
theorem not_isLocalMaxOn_twoBlockVec_of_two_le_le_sub_two_of_even {m n k : ℕ} (hm : 4 ≤ m)
    (heven : Even m) (hk : 2 ≤ k) (hkn : k ≤ n - 2) (π : Equiv.Perm (Fin n)) :
    ¬ IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k)) := by
  by_cases hhalf : k ≤ n / 2
  · exact not_isLocalMaxOn_twoBlockVec_of_two_le_le_half_of_even hm heven hk hhalf π
  · rw [isLocalMaxOn_permMatrix_iff, ← isLocalMaxOn_neg_iff_of_even heven,
      neg_twoBlockVec_eq_perm (by omega : k ≤ n)]
    exact not_isLocalMaxOn_twoBlockVec_of_two_le_le_half_of_even hm heven
      (by omega : 2 ≤ n - k) (by omega : n - k ≤ n / 2) Fin.revPerm

/-- Concrete positive sign witness `0 < evenSignPoly 4 4 2`. -/
theorem evenSignPoly_four_four_two_pos : 0 < evenSignPoly 4 4 2 := by
  rw [evenSignPoly_apply]; norm_num

/-- Concrete negative sign witness `evenSignPoly 6 6 2 < 0`. -/
theorem evenSignPoly_six_six_two_neg : evenSignPoly 6 6 2 < 0 := by
  rw [evenSignPoly_apply]; norm_num

/-- Concrete negative sign witness `evenSignPoly 4 7 2 < 0`. -/
theorem evenSignPoly_four_seven_two_neg : evenSignPoly 4 7 2 < 0 := by
  rw [evenSignPoly_apply]; norm_num

/-! ### Local optimality of all regular simplex frame columns -/

/-- Strict local maximality of every regular simplex frame column `(W.frameCol j).ofLp` for
`n ≥ 3`, `m ≥ 3`, `(n, m) ≠ (3, 4)`. -/
theorem isStrictLocalMaxOn_regularSimplexTensor_frameCol {m n : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hnm : (n, m) ≠ (3, 4)) {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    (j : Fin n) : IsStrictLocalMaxOn (regularSimplexTensor m W).homogForm
      (CubicTensor.l2UnitSphere (n - 1)) (W.frameCol j).ofLp := by
  have hv : (W.frameCol j).ofLp ∈ CubicTensor.l2UnitSphere (n - 1) :=
    CubicTensor.mem_l2UnitSphere_iff.mpr ((CubicTensor.isZEigenpair_iff _ _ _).mp
      (isZEigenpair_regularSimplexTensor_frameCol (m := m) (by omega) hn hW j)).1
  rw [isStrictLocalMaxOn_regularSimplexTensor_iff m (by omega) hW hv,
    simplexCoordMap_frameCol_eq hn hW j]; rcases Nat.even_or_odd m with heven | hodd
  · have hm4 : 4 ≤ m := by obtain ⟨r, rfl⟩ := heven; omega
    exact isStrictLocalMaxOn_twoBlockVec_one_of_even hm4 heven hn hnm _
  · exact isStrictLocalMaxOn_twoBlockVec_one_of_odd hm hodd hn _

/-- Local maximality of every regular simplex frame column `(W.frameCol j).ofLp` for all `n ≥ 3`,
`m ≥ 3`. -/
theorem isLocalMaxOn_regularSimplexTensor_frameCol {m n : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W) (j : Fin n) :
    IsLocalMaxOn (regularSimplexTensor m W).homogForm (CubicTensor.l2UnitSphere (n - 1))
      (W.frameCol j).ofLp := by
  by_cases hnm : (n, m) = (3, 4)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnm
    have hv1 : (W.frameCol j).ofLp ⬝ᵥ (W.frameCol j).ofLp = 1 :=
      ((CubicTensor.isZEigenpair_iff _ _ _).mp
        (isZEigenpair_regularSimplexTensor_frameCol (m := 4) (by decide) (by decide) hW j)).1
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have hx1 : x ⬝ᵥ x = 1 := CubicTensor.mem_l2UnitSphere_iff.mp hx
    rw [homogForm_regularSimplexTensor_three_four hW x,
      homogForm_regularSimplexTensor_three_four hW (W.frameCol j).ofLp, hx1, hv1]
  · exact (isStrictLocalMaxOn_regularSimplexTensor_frameCol hn hm hnm hW j).isLocalMaxOn

end Papers.arxiv_2303_00274
