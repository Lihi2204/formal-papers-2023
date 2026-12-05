module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Bisain, Alan Edelman, and John Urschel,
   "A New Upper Bound For the Growth Factor in Gaussian Elimination with Complete Pivoting",
   arXiv:2312.00994, https://arxiv.org/abs/2312.00994 (DOI: https://doi.org/10.1112/blms.70034).
   Original paper copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Complete Pivoting, Schur-Complement Iterates, and Growth Factors

Foundational objects and identities for Gaussian elimination with complete pivoting over `RCLike`
fields (`ℝ`, `ℂ`), following Sections 1 and 3.2 of Bisain–Edelman–Urschel (arXiv:2312.00994):
entrywise max norm, leading/trailing blocks and Schur-complement iterates (`eqn:block_def`), block
determinant and Schur-complement semigroup identities, complete pivoting, pivot-product
determinants, complete-pivoting permutation existence, Day–Peterson reduction to `p_1 / p_n`,
growth factors `g(A)` and `g_n(𝕜)`, and a concrete `2 × 2` witness attaining growth factor `2`.

## Main declarations

* `maxEntryNorm`, `frobenius_norm_le_mul_maxEntryNorm`
* `leadingBlock`, `geIterate`, `det_eq_det_leadingBlock_mul_det_geIterate`,
  `geIterate_eq_schurComplement_geIterate`, `geIterate_geIterate`,
  `geIterate_leadingBlock`
* `pivotEntry`, `pivotMag`, `IsCompletelyPivoted`,
  `IsCompletelyPivoted.det_geIterate_eq_prod_pivotEntry`,
  `IsCompletelyPivoted.norm_det_geIterate_eq_prod_pivotMag`,
  `exists_perm_isCompletelyPivoted`
* `geGrowthFactor`, `maxCompletePivotingGrowthFactor`,
  `IsCompletelyPivoted.exists_leadingBlock_max_first_pivot`,
  `maxCompletePivotingGrowthFactor_le_of_firstPivot_max_le`
* `growthTwoWitness`, `two_le_maxCompletePivotingGrowthFactor_complex_two`

## Source correspondence

* `eqn:block_def`: `geIterate`, `geIterate_def`.
* Section 1 (`g(A)`, `g_n(ℝ)`, `g_n(ℂ)`): `maxEntryNorm`, `IsCompletelyPivoted`,
  `geGrowthFactor`, `maxCompletePivotingGrowthFactor`,
  `exists_perm_isCompletelyPivoted`, `maxCompletePivotingGrowthFactor_real_le_complex`.
* Section 1.3 (Day–Peterson): `IsCompletelyPivoted.leadingBlock`,
  `IsCompletelyPivoted.exists_leadingBlock_max_first_pivot`,
  `maxCompletePivotingGrowthFactor_le_of_firstPivot_max_le`.
* Section 2 (pivot product = det): `IsCompletelyPivoted.det_geIterate_eq_prod_pivotEntry`,
  `IsCompletelyPivoted.norm_det_geIterate_eq_prod_pivotMag`.
* Section 3.2 (block elimination): `geIterate_eq_schurComplement_geIterate`,
  `geIterate_geIterate`.
-/

public section

namespace Papers.arxiv_2312_00994

open Matrix

/-! ### Entrywise max norm -/

section MaxEntryNorm

variable {m n m' n' : ℕ} {𝕜 : Type*}

/-- Entrywise maximum modulus `‖A‖_max = max_{i,j} ‖A i j‖` of a finite matrix over a
seminormed additive commutative group. -/
noncomputable def maxEntryNorm [SeminormedAddCommGroup 𝕜] (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  ((Finset.univ.sup fun p : Fin m × Fin n ↦ ‖A p.1 p.2‖₊ : NNReal) : ℝ)

theorem maxEntryNorm_def [SeminormedAddCommGroup 𝕜] (A : Matrix (Fin m) (Fin n) 𝕜) :
    maxEntryNorm A = ((Finset.univ.sup fun p : Fin m × Fin n ↦ ‖A p.1 p.2‖₊ : NNReal) : ℝ) := by
  rfl

/-- The entrywise max norm is nonnegative. -/
theorem maxEntryNorm_nonneg [SeminormedAddCommGroup 𝕜] (A : Matrix (Fin m) (Fin n) 𝕜) :
    0 ≤ maxEntryNorm A := NNReal.coe_nonneg _

/-- Every entry has norm at most the entrywise max norm. -/
theorem norm_apply_le_maxEntryNorm [SeminormedAddCommGroup 𝕜] (A : Matrix (Fin m) (Fin n) 𝕜)
    (i : Fin m) (j : Fin n) : ‖A i j‖ ≤ maxEntryNorm A := by
  rw [maxEntryNorm_def, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun p : Fin m × Fin n ↦ ‖A p.1 p.2‖₊) (Finset.mem_univ (i, j))

/-- Characterization of upper bounds on `maxEntryNorm` for nonnegative `r`. -/
theorem maxEntryNorm_le_iff [SeminormedAddCommGroup 𝕜] (A : Matrix (Fin m) (Fin n) 𝕜) {r : ℝ}
    (hr : 0 ≤ r) : maxEntryNorm A ≤ r ↔ ∀ i j, ‖A i j‖ ≤ r := by
  refine ⟨fun h i j ↦ (norm_apply_le_maxEntryNorm A i j).trans h, fun h ↦ ?_⟩
  rw [maxEntryNorm_def, ← Real.coe_toNNReal r hr, NNReal.coe_le_coe]
  exact Finset.sup_le fun p _ ↦ by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr, coe_nnNorm]; exact h p.1 p.2

/-- A nonempty finite matrix attains its entrywise max norm at some entry `(i, j)`. -/
theorem exists_norm_apply_eq_maxEntryNorm [SeminormedAddCommGroup 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (hm : 0 < m) (hn : 0 < n) :
    ∃ i j, ‖A i j‖ = maxEntryNorm A := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_univ _⟩ (fun p : Fin m × Fin n ↦ ‖A p.1 p.2‖₊)
  exact ⟨p.1, p.2, by rw [maxEntryNorm_def, hp, coe_nnNorm]⟩

/-- Passing to any submatrix cannot increase the entrywise max norm. -/
theorem maxEntryNorm_submatrix_le [SeminormedAddCommGroup 𝕜] (A : Matrix (Fin m) (Fin n) 𝕜)
    (f : Fin m' → Fin m) (g : Fin n' → Fin n) :
    maxEntryNorm (A.submatrix f g) ≤ maxEntryNorm A :=
  (maxEntryNorm_le_iff _ (maxEntryNorm_nonneg A)).mpr fun i j ↦
    norm_apply_le_maxEntryNorm A (f i) (g j)

@[simp, grind =] theorem maxEntryNorm_submatrix_equiv [SeminormedAddCommGroup 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (P : Fin m' ≃ Fin m) (Q : Fin n' ≃ Fin n) :
    maxEntryNorm (A.submatrix P Q) = maxEntryNorm A := by
  refine le_antisymm (maxEntryNorm_submatrix_le A P Q) ?_
  conv_lhs => rw [show A = (A.submatrix P Q).submatrix P.symm Q.symm by ext i j; simp]
  exact maxEntryNorm_submatrix_le (A.submatrix P Q) P.symm Q.symm

@[simp, grind =] theorem maxEntryNorm_map_ofReal (A : Matrix (Fin m) (Fin n) ℝ) :
    maxEntryNorm (A.map Complex.ofReal) = maxEntryNorm A := by
  simp only [maxEntryNorm_def, Matrix.map_apply, Complex.nnNorm_real]

@[simp, grind =] theorem maxEntryNorm_zero [SeminormedAddCommGroup 𝕜] :
    maxEntryNorm (0 : Matrix (Fin m) (Fin n) 𝕜) = 0 :=
  le_antisymm ((maxEntryNorm_le_iff _ le_rfl).mpr fun _ _ ↦ by simp) (maxEntryNorm_nonneg _)

@[simp] theorem maxEntryNorm_one [NormedDivisionRing 𝕜] (hn : 1 ≤ n) :
    maxEntryNorm (1 : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
  le_antisymm ((maxEntryNorm_le_iff _ zero_le_one).mpr fun i j ↦ by
    by_cases h : i = j <;> simp [Matrix.one_apply, h])
    (by simpa using norm_apply_le_maxEntryNorm (1 : Matrix (Fin n) (Fin n) 𝕜) ⟨0, hn⟩ ⟨0, hn⟩)

theorem maxEntryNorm_eq_zero_iff [NormedAddCommGroup 𝕜] (A : Matrix (Fin m) (Fin n) 𝕜) :
    maxEntryNorm A = 0 ↔ A = 0 :=
  ⟨fun h ↦ by ext i j; exact norm_le_zero_iff.mp (h ▸ norm_apply_le_maxEntryNorm A i j),
    fun h ↦ h ▸ maxEntryNorm_zero⟩

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm of an `n × n` matrix is at most `n` times its entrywise max norm. -/
theorem frobenius_norm_le_mul_maxEntryNorm [SeminormedAddCommGroup 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) : ‖A‖ ≤ (n : ℝ) * maxEntryNorm A := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ (n : ℝ) * maxEntryNorm A := mul_nonneg (Nat.cast_nonneg n) (maxEntryNorm_nonneg A)
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) ≤
      ((n : ℝ) * maxEntryNorm A) ^ (2 : ℝ) := by
    have hle : ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) ≤
        ∑ _i : Fin n, ∑ _j : Fin n, maxEntryNorm A ^ (2 : ℕ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [Real.rpow_two]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_maxEntryNorm A i j) 2
    refine hle.trans_eq ?_; rw [Real.rpow_two]; simp; ring
  have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  exact (Real.rpow_le_rpow hsum_nn hsum (by positivity)).trans_eq
    (by rw [← Real.rpow_mul hnn]; norm_num)

end MaxEntryNorm

/-! ### Leading/trailing blocks and Gaussian-elimination Schur complements -/

section BlockElimination

/-- Inclusion of the first `r` indices into `Fin n`. -/
def leadingIdx {n r : ℕ} (hr : r ≤ n) : Fin r → Fin n := Fin.castLE hr

/-- Inclusion of the last `k` indices into `Fin n`, shifting by `n - k`. -/
def trailingIdx {n k : ℕ} (hk : k ≤ n) : Fin k → Fin n := fun i ↦ ⟨(n - k) + i.val, by omega⟩

@[simp, grind =] theorem val_leadingIdx {n r : ℕ} (hr : r ≤ n) (i : Fin r) :
    (leadingIdx hr i).val = i.val := by rfl

@[simp, grind =] theorem val_trailingIdx {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    (trailingIdx hk i).val = (n - k) + i.val := by rfl

/-- Leading `r × r` principal submatrix of an `n × n` matrix. -/
def leadingBlock {n : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α) (r : ℕ) (hr : r ≤ n) :
    Matrix (Fin r) (Fin r) α := A.submatrix (leadingIdx hr) (leadingIdx hr)

theorem leadingBlock_def {n : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α) (r : ℕ) (hr : r ≤ n) :
    leadingBlock A r hr = A.submatrix (leadingIdx hr) (leadingIdx hr) := by rfl

@[simp, grind =] theorem leadingBlock_apply {n : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (r : ℕ) (hr : r ≤ n) (i j : Fin r) :
    leadingBlock A r hr i j = A (leadingIdx hr i) (leadingIdx hr j) := by rfl

@[simp] theorem leadingBlock_self {n : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α) :
    leadingBlock A n le_rfl = A := by ext i j; rfl

@[simp] theorem leadingBlock_leadingBlock {n r s : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (hr : r ≤ n) (hs : s ≤ r) :
    leadingBlock (leadingBlock A r hr) s hs = leadingBlock A s (hs.trans hr) := by ext i j; rfl

@[simp] theorem leadingBlock_map {n r : ℕ} {α β : Type*} (A : Matrix (Fin n) (Fin n) α)
    (hr : r ≤ n) (f : α → β) :
    leadingBlock (A.map f) r hr = (leadingBlock A r hr).map f := by ext i j; rfl

@[simp] theorem leadingBlock_one {n r : ℕ} {α : Type*} [Zero α] [One α] (hr : r ≤ n) :
    leadingBlock (1 : Matrix (Fin n) (Fin n) α) r hr = 1 := by
  ext i j; simp [leadingBlock_apply, leadingIdx, Matrix.one_apply, Fin.ext_iff]

private lemma det_leadingBlock_congr {n r₁ r₂ : ℕ} {α : Type*} [CommRing α]
    (A : Matrix (Fin n) (Fin n) α) (h : r₁ = r₂) (h₁ : r₁ ≤ n) (h₂ : r₂ ≤ n) :
    (leadingBlock A r₁ h₁).det = (leadingBlock A r₂ h₂).det := by subst h; rfl

private def splitEquiv {n k : ℕ} (hk : k ≤ n) : Fin (n - k) ⊕ Fin k ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hk))

private lemma submatrix_splitEquiv {n k : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (hk : k ≤ n) :
    A.submatrix (splitEquiv hk) (splitEquiv hk) =
      fromBlocks (leadingBlock A (n - k) (Nat.sub_le n k))
        (A.submatrix (leadingIdx (Nat.sub_le n k)) (trailingIdx hk))
        (A.submatrix (trailingIdx hk) (leadingIdx (Nat.sub_le n k)))
        (A.submatrix (trailingIdx hk) (trailingIdx hk)) := by
  have hl : ∀ x, splitEquiv hk (Sum.inl x) = leadingIdx (Nat.sub_le n k) x :=
    fun x ↦ Fin.ext (by simp [splitEquiv])
  have hr : ∀ x, splitEquiv hk (Sum.inr x) = trailingIdx hk x :=
    fun x ↦ Fin.ext (by simp [splitEquiv])
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [leadingBlock_apply, hl, hr]

private lemma mul_fromBlocks_mul {α β γ δ 𝕜 : Type*} [Fintype β] [Fintype γ] [CommRing 𝕜]
    (P : Matrix α (β ⊕ γ) 𝕜) (X₁₁ : Matrix β β 𝕜) (X₁₂ : Matrix β γ 𝕜) (X₂₁ : Matrix γ β 𝕜)
    (X₂₂ : Matrix γ γ 𝕜) (R : Matrix (β ⊕ γ) δ 𝕜) :
    P * fromBlocks X₁₁ X₁₂ X₂₁ X₂₂ * R =
      P.submatrix id Sum.inl * X₁₁ * R.submatrix Sum.inl id +
      P.submatrix id Sum.inl * X₁₂ * R.submatrix Sum.inr id +
      P.submatrix id Sum.inr * X₂₁ * R.submatrix Sum.inl id +
      P.submatrix id Sum.inr * X₂₂ * R.submatrix Sum.inr id := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, Matrix.submatrix_apply,
    id_eq, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Finset.sum_add_distrib, add_mul]; abel

variable {n : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- The `k × k` Gaussian-elimination iterate `A^{(k)}` after `n - k` elimination steps,
defined as the Schur complement `M^{(2,2)} - M^{(2,1)} [M^{(1,1)}]^{-1} M^{(1,2)}`. -/
noncomputable def geIterate (A : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) 𝕜 :=
  let hnk : n - k ≤ n := Nat.sub_le n k
  A.submatrix (trailingIdx hk) (trailingIdx hk) -
    A.submatrix (trailingIdx hk) (leadingIdx hnk) *
      (A.submatrix (leadingIdx hnk) (leadingIdx hnk))⁻¹ *
      A.submatrix (leadingIdx hnk) (trailingIdx hk)

/-- Definitional unfolding lemma for `geIterate`. -/
theorem geIterate_def (A : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) (hk : k ≤ n) :
    geIterate A k hk =
      A.submatrix (trailingIdx hk) (trailingIdx hk) -
        A.submatrix (trailingIdx hk) (leadingIdx (Nat.sub_le n k)) *
          (leadingBlock A (n - k) (Nat.sub_le n k))⁻¹ *
          A.submatrix (leadingIdx (Nat.sub_le n k)) (trailingIdx hk) := by rfl

@[simp, grind =] theorem geIterate_self (A : Matrix (Fin n) (Fin n) 𝕜) :
    geIterate A n le_rfl = A := by
  rw [geIterate_def]; ext i j
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_zero fun x _ ↦ Fin.elim0 (finCongr (Nat.sub_self n) x), sub_zero]
  congr 1 <;> exact Fin.ext (by simp)

@[simp] theorem geIterate_one {k : ℕ} (hk : k ≤ n) :
    geIterate (1 : Matrix (Fin n) (Fin n) 𝕜) k hk = 1 := by
  rw [geIterate_def]
  have h12 : (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix (leadingIdx (Nat.sub_le n k))
      (trailingIdx hk) = 0 := by
    ext i j; simp [show leadingIdx (Nat.sub_le n k) i ≠ trailingIdx hk j from
      fun h ↦ by have hv := congr_arg Fin.val h; simp at hv; omega]
  have h22 : (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix (trailingIdx hk) (trailingIdx hk) = 1 := by
    ext i j; simp [trailingIdx, Matrix.one_apply, Fin.ext_iff]
  rw [h12, h22, Matrix.mul_zero, sub_zero]

private lemma det_leadingBlock_geIterate_congr {k₁ k₂ r : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (h : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n) (hr₁ : r ≤ k₁) (hr₂ : r ≤ k₂) :
    (leadingBlock (geIterate A k₁ h₁) r hr₁).det =
      (leadingBlock (geIterate A k₂ h₂) r hr₂).det := by subst h; rfl

private lemma geIterate_geIterate_congr {k₁ k₂ k : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (h : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n) (hk₁ : k ≤ k₁) (hk₂ : k ≤ k₂) :
    geIterate (geIterate A k₁ h₁) k hk₁ = geIterate (geIterate A k₂ h₂) k hk₂ := by subst h; rfl

/-- Coercing a real matrix to `ℂ` commutes with `geIterate` whenever the leading
`(n - k) × (n - k)` block has invertible determinant. -/
theorem geIterate_map_ofReal {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hk : k ≤ n)
    (hunit : IsUnit (leadingBlock A (n - k) (Nat.sub_le n k)).det) :
    geIterate (A.map Complex.ofReal) k hk = (geIterate A k hk).map Complex.ofReal := by
  rw [geIterate_def, geIterate_def, leadingBlock_map]
  have hinv : ((leadingBlock A (n - k) (Nat.sub_le n k)).map Complex.ofReal)⁻¹ =
      (leadingBlock A (n - k) (Nat.sub_le n k))⁻¹.map Complex.ofReal :=
    Matrix.inv_eq_right_inv <| by
      have hm : ∀ (M : Matrix (Fin (n - k)) (Fin (n - k)) ℝ),
          M.map Complex.ofReal = Complex.ofRealHom.mapMatrix M := fun _ ↦ by ext i j; rfl
      rw [hm, hm, ← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]
  rw [hinv]; ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Complex.ofReal_sub, Matrix.mul_apply,
    Matrix.submatrix_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Block determinant factorization: `det A = det (leadingBlock A (n - k)) * det (geIterate A k)`
whenever the leading `(n - k) × (n - k)` block has invertible determinant. -/
theorem det_eq_det_leadingBlock_mul_det_geIterate {k : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (hk : k ≤ n) (hunit : IsUnit (leadingBlock A (n - k) (Nat.sub_le n k)).det) :
    A.det = (leadingBlock A (n - k) (Nat.sub_le n k)).det * (geIterate A k hk).det := by
  rw [← det_submatrix_equiv_self (splitEquiv hk) A, submatrix_splitEquiv A hk]
  let := invertibleOfIsUnitDet (leadingBlock A (n - k) (Nat.sub_le n k)) hunit
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, geIterate_def]

/-- Leading-submatrix compatibility of Gaussian elimination: eliminating `r - j` steps in the
leading `r × r` submatrix yields the leading `j × j` submatrix of `A^{(n - r + j)}`. -/
theorem geIterate_leadingBlock {r j : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (hr : r ≤ n) (hj : j ≤ r) :
    geIterate (leadingBlock A r hr) j hj =
      leadingBlock (geIterate A (n - r + j) (by omega)) j (by omega) := by
  let e : Fin (r - j) ≃ Fin (n - (n - r + j)) := finCongr (by omega)
  have hinv : (leadingBlock (leadingBlock A r hr) (r - j) (Nat.sub_le r j))⁻¹ =
      (leadingBlock A (n - (n - r + j)) (Nat.sub_le n (n - r + j)))⁻¹.submatrix e e := by
    rw [← inv_submatrix_equiv]; congr 1
  rw [geIterate_def, hinv, leadingBlock_def, geIterate_def]; ext a b
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, leadingBlock_apply]
  congr 1
  · congr 1 <;> exact Fin.ext (by simp; omega)
  · refine Fintype.sum_equiv e _ _ fun p ↦ congrArg₂ (· * ·)
      (Fintype.sum_equiv e _ _ fun q ↦ congrArg₂ (· * ·)
        (congrArg₂ A (Fin.ext (by simp; omega)) (Fin.ext (by simp [e]))) rfl)
      (congrArg₂ A (Fin.ext (by simp [e])) (Fin.ext (by simp; omega)))

/-- Leading-block determinant factorization across two elimination levels:
`det (leadingBlock A (n - k)) = det (leadingBlock A (n - (k + ℓ))) * det (leadingBlock N ℓ)`
where `N = geIterate A (k + ℓ)`. -/
theorem det_leadingBlock_eq_mul_det_leadingBlock_geIterate {k ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (hkl : k + ℓ ≤ n)
    (h₁ : IsUnit (leadingBlock A (n - (k + ℓ)) (Nat.sub_le n (k + ℓ))).det) :
    (leadingBlock A (n - k) (Nat.sub_le n k)).det =
      (leadingBlock A (n - (k + ℓ)) (Nat.sub_le n (k + ℓ))).det *
        (leadingBlock (geIterate A (k + ℓ) hkl) ℓ (Nat.le_add_left ℓ k)).det := by
  have hℓ : ℓ ≤ n - k := by omega
  have hdet_eq : (leadingBlock (leadingBlock A (n - k) (Nat.sub_le n k)) (n - k - ℓ)
      (Nat.sub_le (n - k) ℓ)).det =
      (leadingBlock A (n - (k + ℓ)) (Nat.sub_le n (k + ℓ))).det := by
    rw [leadingBlock_leadingBlock]; exact det_leadingBlock_congr A (by omega) _ _
  have hfac := det_eq_det_leadingBlock_mul_det_geIterate
    (leadingBlock A (n - k) (Nat.sub_le n k)) hℓ (hdet_eq.symm ▸ h₁)
  rwa [hdet_eq, geIterate_leadingBlock A (Nat.sub_le n k) hℓ,
    det_leadingBlock_geIterate_congr A (by omega) _ hkl _ (Nat.le_add_left ℓ k)] at hfac

/-- The leading `ℓ × ℓ` block of `A^{(k + ℓ)}` has invertible determinant whenever both
`leadingBlock A (n - (k + ℓ))` and `leadingBlock A (n - k)` do. -/
theorem isUnit_det_leadingBlock_geIterate {k ℓ : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (hkl : k + ℓ ≤ n) (h₁ : IsUnit (leadingBlock A (n - (k + ℓ)) (Nat.sub_le n (k + ℓ))).det)
    (h₂ : IsUnit (leadingBlock A (n - k) (Nat.sub_le n k)).det) :
    IsUnit (leadingBlock (geIterate A (k + ℓ) hkl) ℓ (Nat.le_add_left ℓ k)).det := by
  rw [det_leadingBlock_eq_mul_det_leadingBlock_geIterate A hkl h₁] at h₂
  exact isUnit_of_mul_isUnit_right h₂

/-- Block-elimination / Schur-complement quotient identity:
for `N = A^{(k + ℓ)}` partitioned into `N^{(1,1)}` (`ℓ × ℓ`), `N^{(1,2)}` (`ℓ × k`),
`N^{(2,1)}` (`k × ℓ`), `N^{(2,2)}` (`k × k`), we have
`A^{(k)} = N^{(2,2)} - N^{(2,1)} [N^{(1,1)}]^{-1} N^{(1,2)}`. -/
theorem geIterate_eq_schurComplement_geIterate {k ℓ : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (hkl : k + ℓ ≤ n) (h₁ : IsUnit (leadingBlock A (n - (k + ℓ)) (Nat.sub_le n (k + ℓ))).det)
    (h₂ : IsUnit (leadingBlock A (n - k) (Nat.sub_le n k)).det) :
    let N := geIterate A (k + ℓ) hkl
    let N₁₁ := leadingBlock N ℓ (Nat.le_add_left ℓ k)
    let N₁₂ := N.submatrix (leadingIdx (Nat.le_add_left ℓ k)) (trailingIdx (Nat.le_add_right k ℓ))
    let N₂₁ := N.submatrix (trailingIdx (Nat.le_add_right k ℓ)) (leadingIdx (Nat.le_add_left ℓ k))
    let N₂₂ := N.submatrix (trailingIdx (Nat.le_add_right k ℓ)) (trailingIdx (Nat.le_add_right k ℓ))
    geIterate A k (by omega) = N₂₂ - N₂₁ * N₁₁⁻¹ * N₁₂ := by
  intro N N₁₁ N₁₂ N₂₁ N₂₂
  have hk : k ≤ n := by omega
  let e : Fin (n - (k + ℓ)) ⊕ Fin ℓ ≃ Fin (n - k) := finSumFinEquiv.trans (finCongr (by omega))
  let f₁ := leadingIdx (Nat.sub_le n (k + ℓ))
  let f₂ := trailingIdx hkl ∘ leadingIdx (Nat.le_add_left ℓ k); let f₃ := trailingIdx hk
  have he_inl : ∀ i, leadingIdx (Nat.sub_le n k) (e (Sum.inl i)) = f₁ i :=
    fun i ↦ Fin.ext (by simp [e, f₁])
  have he_inr : ∀ i, leadingIdx (Nat.sub_le n k) (e (Sum.inr i)) = f₂ i :=
    fun i ↦ Fin.ext (by simp [e, f₂])
  have htrail : ∀ i, f₃ i = trailingIdx hkl (trailingIdx (Nat.le_add_right k ℓ) i) :=
    fun i ↦ Fin.ext (by simp [f₃]; omega)
  let B₁₁ := leadingBlock A (n - (k + ℓ)) (Nat.sub_le n (k + ℓ))
  let B₁₂ := A.submatrix f₁ f₂; let B₂₁ := A.submatrix f₂ f₁; let B₂₂ := A.submatrix f₂ f₂
  let C₁ := A.submatrix f₃ f₁; let C₂ := A.submatrix f₃ f₂
  let D₁ := A.submatrix f₁ f₃; let D₂ := A.submatrix f₂ f₃
  have hN11 : N₁₁ = B₂₂ - B₂₁ * B₁₁⁻¹ * B₁₂ := by
    ext i j; simp [N₁₁, N, geIterate_def, B₁₁, B₁₂, B₂₁, B₂₂, f₁, f₂, Matrix.mul_apply]
  have hM11 : (leadingBlock A (n - k) (Nat.sub_le n k)).submatrix e e =
      fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [leadingBlock_apply, he_inl, he_inr, B₁₁, B₁₂, B₂₁, B₂₂, f₁]
  let := invertibleOfIsUnitDet B₁₁ h₁
  let := invertibleOfIsUnitDet (B₂₂ - B₂₁ * ⅟B₁₁ * B₁₂)
    (by rw [invOf_eq_nonsing_inv, ← hN11]; exact isUnit_det_leadingBlock_geIterate A hkl h₁ h₂)
  let := invertibleOfIsUnitDet (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)
    (by rw [← hM11, det_submatrix_equiv_self]; exact h₂)
  have hinv_blk : ((leadingBlock A (n - k) (Nat.sub_le n k))⁻¹).submatrix e e =
      fromBlocks (B₁₁⁻¹ + B₁₁⁻¹ * B₁₂ * N₁₁⁻¹ * B₂₁ * B₁₁⁻¹)
        (-(B₁₁⁻¹ * B₁₂ * N₁₁⁻¹)) (-(N₁₁⁻¹ * B₂₁ * B₁₁⁻¹)) N₁₁⁻¹ := by
    rw [← inv_submatrix_equiv, hM11, ← invOf_eq_nonsing_inv, invOf_fromBlocks₁₁_eq]
    simp only [invOf_eq_nonsing_inv, ← hN11]
  let L := leadingIdx (Nat.sub_le n k); let ML := A.submatrix f₃ L; let MR := A.submatrix L f₃
  rw [geIterate_def, show ML * (leadingBlock A (n - k) (Nat.sub_le n k))⁻¹ * MR =
        (ML.submatrix id e) * (((leadingBlock A (n - k) (Nat.sub_le n k))⁻¹).submatrix e e) *
        (MR.submatrix e id) by rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id],
    hinv_blk, mul_fromBlocks_mul,
    show (ML.submatrix id e).submatrix id Sum.inl = C₁ by ext i j; simp [ML, C₁, L, he_inl],
    show (ML.submatrix id e).submatrix id Sum.inr = C₂ by ext i j; simp [ML, C₂, L, he_inr],
    show (MR.submatrix e id).submatrix Sum.inl id = D₁ by ext i j; simp [MR, D₁, L, he_inl],
    show (MR.submatrix e id).submatrix Sum.inr id = D₂ by ext i j; simp [MR, D₂, L, he_inr],
    show N₂₂ = A.submatrix f₃ f₃ - C₁ * B₁₁⁻¹ * D₁ by
      ext i j; simp [N₂₂, N, geIterate_def, B₁₁, C₁, D₁, f₁, htrail, Matrix.mul_apply],
    show N₂₁ = C₂ - C₁ * B₁₁⁻¹ * B₁₂ by
      ext i j; simp [N₂₁, N, geIterate_def, B₁₁, B₁₂, C₁, C₂, f₁, f₂, htrail, Matrix.mul_apply],
    show N₁₂ = D₂ - B₂₁ * B₁₁⁻¹ * D₁ by
      ext i j; simp [N₁₂, N, geIterate_def, B₁₁, B₂₁, D₁, D₂, f₁, f₂, htrail, Matrix.mul_apply]]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel

/-- Semigroup property of Gaussian elimination: performing `ℓ` steps after `n - (k + ℓ)` steps
produces `A^{(k)} = (A^{(k + ℓ)})^{(k)}`. -/
theorem geIterate_geIterate {k ℓ : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (hkl : k + ℓ ≤ n)
    (h₁ : IsUnit (leadingBlock A (n - (k + ℓ)) (Nat.sub_le n (k + ℓ))).det)
    (h₂ : IsUnit (leadingBlock A (n - k) (Nat.sub_le n k)).det) :
    geIterate A k (by omega) = geIterate (geIterate A (k + ℓ) hkl) k (Nat.le_add_right k ℓ) := by
  rw [geIterate_eq_schurComplement_geIterate A hkl h₁ h₂]
  set N := geIterate A (k + ℓ) hkl
  let e : Fin (k + ℓ - k) ≃ Fin ℓ := finCongr (Nat.add_sub_cancel_left k ℓ)
  have hinv : (leadingBlock N (k + ℓ - k) (Nat.sub_le (k + ℓ) k))⁻¹ =
      (leadingBlock N ℓ (Nat.le_add_left ℓ k))⁻¹.submatrix e e := by
    rw [← inv_submatrix_equiv]; congr 1
  rw [geIterate_def N, hinv]; ext i j
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply]; congr 1
  refine (Fintype.sum_equiv e _ _ fun p ↦ congrArg₂ (· * ·)
    (Fintype.sum_equiv e _ _ fun q ↦ congrArg₂ (· * ·)
      (congrArg₂ N rfl (Fin.ext (by simp [e]))) rfl)
    (congrArg₂ N (Fin.ext (by simp [e])) rfl)).symm

end BlockElimination

/-! ### Pivots and complete pivoting -/

section CompletePivoting

/-- The pivot entry `(A^{(k)})_{0,0}` at elimination size `k` (`1 ≤ k ≤ n`). -/
noncomputable def pivotEntry {n : ℕ} {𝕜 : Type*} [Field 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : 𝕜 := geIterate A k hkn ⟨0, hk1⟩ ⟨0, hk1⟩

theorem pivotEntry_def {n : ℕ} {𝕜 : Type*} [Field 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    pivotEntry A k hk1 hkn = geIterate A k hkn ⟨0, hk1⟩ ⟨0, hk1⟩ := by rfl

@[simp, grind =] theorem pivotEntry_self {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (hn : 1 ≤ n) :
    pivotEntry A n hn le_rfl = A ⟨0, hn⟩ ⟨0, hn⟩ := by rw [pivotEntry_def, geIterate_self]

@[simp, grind =] theorem pivotEntry_leadingBlock {n r j : ℕ} {𝕜 : Type*} [Field 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (hr : r ≤ n) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    pivotEntry (leadingBlock A r hr) j hj1 hjr =
      pivotEntry A (n - r + j) (by omega) (by omega) := by
  rw [pivotEntry_def, pivotEntry_def, geIterate_leadingBlock A hr hjr, leadingBlock_apply]; rfl

variable {n : ℕ} {𝕜 : Type*} [NormedField 𝕜]

/-- The pivot magnitude `p_k = ‖(A^{(k)})_{0,0}‖` at elimination size `k` (`1 ≤ k ≤ n`). -/
noncomputable def pivotMag (A : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ℝ := ‖pivotEntry A k hk1 hkn‖

theorem pivotMag_def (A : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    pivotMag A k hk1 hkn = ‖pivotEntry A k hk1 hkn‖ := by rfl

/-- Pivot magnitudes are nonnegative. -/
theorem pivotMag_nonneg (A : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 ≤ pivotMag A k hk1 hkn := norm_nonneg _

/-- Every pivot magnitude is at most the max entry norm of the corresponding iterate. -/
theorem pivotMag_le_maxEntryNorm (A : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) : pivotMag A k hk1 hkn ≤ maxEntryNorm (geIterate A k hkn) :=
  norm_apply_le_maxEntryNorm (geIterate A k hkn) ⟨0, hk1⟩ ⟨0, hk1⟩

@[simp, grind =] theorem pivotMag_self (A : Matrix (Fin n) (Fin n) 𝕜) (hn : 1 ≤ n) :
    pivotMag A n hn le_rfl = ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ := by rw [pivotMag_def, pivotEntry_self]

@[simp, grind =] theorem pivotMag_leadingBlock {r j : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (hr : r ≤ n) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    pivotMag (leadingBlock A r hr) j hj1 hjr =
      pivotMag A (n - r + j) (by omega) (by omega) := by
  rw [pivotMag_def, pivotMag_def, pivotEntry_leadingBlock]

private lemma pivotMag_congr {k₁ k₂ : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (h : k₁ = k₂)
    (h₁ : 1 ≤ k₁) (hn₁ : k₁ ≤ n) (h₂ : 1 ≤ k₂) (hn₂ : k₂ ≤ n) :
    pivotMag A k₁ h₁ hn₁ = pivotMag A k₂ h₂ hn₂ := by subst h; rfl

private lemma maxEntryNorm_geIterate_congr {k₁ k₂ : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (h : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n) :
    maxEntryNorm (geIterate A k₁ h₁) = maxEntryNorm (geIterate A k₂ h₂) := by subst h; rfl

/-- A matrix `A` is completely pivoted if every leading `(n - k) × (n - k)` block (`1 ≤ k ≤ n`)
has invertible determinant and every pivot `p_k` achieves the entrywise max norm of `A^{(k)}`. -/
def IsCompletelyPivoted (A : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  (∀ k : ℕ, 1 ≤ k → k ≤ n → IsUnit (leadingBlock A (n - k) (Nat.sub_le n k)).det) ∧
  (∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n),
    pivotMag A k hk1 hkn = maxEntryNorm (geIterate A k hkn))

theorem isCompletelyPivoted_def (A : Matrix (Fin n) (Fin n) 𝕜) :
    IsCompletelyPivoted A ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ n → IsUnit (leadingBlock A (n - k) (Nat.sub_le n k)).det) ∧
      (∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n),
        pivotMag A k hk1 hkn = maxEntryNorm (geIterate A k hkn)) := Iff.rfl

/-- Leading principal block invertibility extracted from `IsCompletelyPivoted`. -/
theorem IsCompletelyPivoted.leadingBlock_det_isUnit {A : Matrix (Fin n) (Fin n) 𝕜}
    (hcp : IsCompletelyPivoted A) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IsUnit (leadingBlock A (n - k) (Nat.sub_le n k)).det := hcp.1 k hk1 hkn

/-- Pivot maximality extracted from `IsCompletelyPivoted`. -/
theorem IsCompletelyPivoted.pivotMag_eq_maxEntryNorm {A : Matrix (Fin n) (Fin n) 𝕜}
    (hcp : IsCompletelyPivoted A) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    pivotMag A k hk1 hkn = maxEntryNorm (geIterate A k hkn) := hcp.2 k hk1 hkn

/-- The identity matrix is completely pivoted. -/
theorem isCompletelyPivoted_one : IsCompletelyPivoted (1 : Matrix (Fin n) (Fin n) 𝕜) :=
  ⟨fun _ _ _ ↦ by rw [leadingBlock_one, det_one]; exact isUnit_one, fun _ hk1 _ ↦ by
    rw [pivotMag_def, pivotEntry_def, geIterate_one, maxEntryNorm_one hk1]; simp⟩

/-- A real matrix is completely pivoted if and only if its complexification is. -/
theorem isCompletelyPivoted_map_ofReal (A : Matrix (Fin n) (Fin n) ℝ) :
    IsCompletelyPivoted (A.map Complex.ofReal) ↔ IsCompletelyPivoted A := by
  have hu : ∀ (r : ℕ) (hr : r ≤ n),
      IsUnit (leadingBlock (A.map Complex.ofReal) r hr).det ↔ IsUnit (leadingBlock A r hr).det :=
    fun r hr ↦ by
      rw [show leadingBlock (A.map Complex.ofReal) r hr =
          Complex.ofRealHom.mapMatrix (leadingBlock A r hr) by ext i j; rfl,
        ← RingHom.map_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
        map_ne_zero_iff Complex.ofRealHom Complex.ofReal_injective]
  refine ⟨fun h ↦ ⟨fun k hk1 hkn ↦ (hu _ _).mp (h.1 k hk1 hkn), fun k hk1 hkn ↦ by
      have h2 := h.2 k hk1 hkn
      rwa [pivotMag_def, pivotEntry_def, geIterate_map_ofReal A hkn ((hu _ _).mp (h.1 k hk1 hkn)),
        Matrix.map_apply, Complex.norm_real, maxEntryNorm_map_ofReal] at h2⟩,
    fun h ↦ ⟨fun k hk1 hkn ↦ (hu _ _).mpr (h.1 k hk1 hkn), fun k hk1 hkn ↦ by
      rw [pivotMag_def, pivotEntry_def, geIterate_map_ofReal A hkn (h.1 k hk1 hkn),
        Matrix.map_apply, Complex.norm_real, maxEntryNorm_map_ofReal]; exact h.2 k hk1 hkn⟩⟩

/-- For a completely pivoted matrix, `det(A^{(k)}) = ∏_{i=1}^k (A^{(i)})_{0,0}`. -/
theorem IsCompletelyPivoted.det_geIterate_eq_prod_pivotEntry {A : Matrix (Fin n) (Fin n) 𝕜}
    (hcp : IsCompletelyPivoted A) (k : ℕ) (hk : k ≤ n) :
    (geIterate A k hk).det =
      ∏ i : Fin k, pivotEntry A (i.val + 1) (Nat.succ_pos _) (by omega) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    cases k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.val_last, zero_add]
      rw [Matrix.det_fin_one, pivotEntry_def]; rfl
    | succ k' =>
      set m := k' + 1
      have h1 := hcp.leadingBlock_det_isUnit (m + 1) (Nat.succ_pos _) hk
      have h2 := hcp.leadingBlock_det_isUnit m (Nat.succ_pos _) (by omega)
      have hdet1_eq := det_leadingBlock_congr (geIterate A (m + 1) hk)
        (Nat.add_sub_cancel_left m 1) (Nat.sub_le (m + 1) m) (Nat.le_add_left 1 m)
      have hfac := det_eq_det_leadingBlock_mul_det_geIterate (geIterate A (m + 1) hk)
        (Nat.le_succ m) (hdet1_eq.symm ▸ isUnit_det_leadingBlock_geIterate A hk h1 h2)
      rw [hfac, hdet1_eq, Matrix.det_fin_one, leadingBlock_apply,
        ← geIterate_geIterate A (k := m) (ℓ := 1) hk h1 h2, ih (by omega), mul_comm]; rfl

/-- For a completely pivoted matrix, `‖det(A^{(k)})‖ = ∏_{i=1}^k p_i`. -/
theorem IsCompletelyPivoted.norm_det_geIterate_eq_prod_pivotMag {A : Matrix (Fin n) (Fin n) 𝕜}
    (hcp : IsCompletelyPivoted A) (k : ℕ) (hk : k ≤ n) :
    ‖(geIterate A k hk).det‖ =
      ∏ i : Fin k, pivotMag A (i.val + 1) (Nat.succ_pos _) (by omega) := by
  rw [hcp.det_geIterate_eq_prod_pivotEntry k hk, norm_prod]; rfl

/-- Every Gaussian-elimination iterate of a nonsingular completely pivoted matrix is nonsingular. -/
theorem IsCompletelyPivoted.det_geIterate_ne_zero {A : Matrix (Fin n) (Fin n) 𝕜} (hdet : A.det ≠ 0)
    (hcp : IsCompletelyPivoted A) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (geIterate A k hkn).det ≠ 0 := fun hzero ↦ hdet <| by
  simpa [hzero] using det_eq_det_leadingBlock_mul_det_geIterate A hkn
    (hcp.leadingBlock_det_isUnit k hk1 hkn)

/-- Every pivot magnitude of a nonsingular completely pivoted matrix is strictly positive. -/
theorem IsCompletelyPivoted.pivotMag_pos {A : Matrix (Fin n) (Fin n) 𝕜} (hdet : A.det ≠ 0)
    (hcp : IsCompletelyPivoted A) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < pivotMag A k hk1 hkn := by
  have hprod := hcp.norm_det_geIterate_eq_prod_pivotMag n le_rfl
  rw [geIterate_self] at hprod
  refine lt_of_le_of_ne (pivotMag_nonneg A k hk1 hkn) (Ne.symm fun h0 ↦ ?_)
  exact (hprod ▸ norm_ne_zero_iff.mpr hdet) <| Finset.prod_eq_zero (i := ⟨k - 1, by omega⟩)
    (Finset.mem_univ _) ((pivotMag_congr A (by dsimp; omega) _ _ hk1 hkn).trans h0)

/-- Every step of complete pivoting at most doubles the entrywise max norm. -/
theorem IsCompletelyPivoted.maxEntryNorm_geIterate_le_two_mul {A : Matrix (Fin n) (Fin n) 𝕜}
    (hdet : A.det ≠ 0) (hcp : IsCompletelyPivoted A) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    maxEntryNorm (geIterate A k (by omega)) ≤ 2 * maxEntryNorm (geIterate A (k + 1) hkn) := by
  have hschur := geIterate_eq_schurComplement_geIterate A (k := k) (ℓ := 1) hkn
    (hcp.leadingBlock_det_isUnit (k + 1) (Nat.succ_pos _) hkn)
    (hcp.leadingBlock_det_isUnit k hk1 (by omega))
  set N := geIterate A (k + 1) hkn; set p := pivotEntry A (k + 1) (Nat.succ_pos _) hkn
  have hp_pos : 0 < ‖p‖ := hcp.pivotMag_pos hdet (k + 1) (Nat.succ_pos _) hkn
  have hN_max : maxEntryNorm N = ‖p‖ :=
    (hcp.pivotMag_eq_maxEntryNorm (k + 1) (Nat.succ_pos _) hkn).symm
  have hinv1 : (leadingBlock N 1 (Nat.le_add_left 1 k))⁻¹ = Matrix.of (fun _ _ ↦ p⁻¹) :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i; fin_cases j
      have h00 : N (leadingIdx (Nat.le_add_left 1 k) 0) (leadingIdx (Nat.le_add_left 1 k) 0) = p :=
        rfl
      simp [Matrix.mul_apply, leadingBlock_apply, h00, norm_ne_zero_iff.mp hp_pos.ne']
  refine (maxEntryNorm_le_iff _ (mul_nonneg (by norm_num) (maxEntryNorm_nonneg _))).mpr fun i j ↦ ?_
  rw [hschur, hinv1, hN_max]
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.of_apply]
  have hle : ∀ x y, ‖N x y‖ ≤ ‖p‖ := fun x y ↦ hN_max ▸ norm_apply_le_maxEntryNorm N x y
  refine (norm_sub_le _ _).trans ?_; simp only [norm_mul, norm_inv]
  let t := trailingIdx (Nat.le_add_right k 1); let l := leadingIdx (Nat.le_add_left 1 k)
  have h4 : ‖N (t i) (l 0)‖ * ‖p‖⁻¹ * ‖N (l 0) (t j)‖ ≤ ‖p‖ * ‖p‖⁻¹ * ‖p‖ := by
    gcongr <;> exact hle _ _
  rw [mul_inv_cancel₀ hp_pos.ne', one_mul] at h4; linarith [hle (t i) (t j)]

/-- Iterated doubling bound for complete pivoting: `‖A^{(k)}‖_max ≤ 2^(n - k) ‖A‖_max`. -/
theorem IsCompletelyPivoted.maxEntryNorm_geIterate_le_two_pow_mul {A : Matrix (Fin n) (Fin n) 𝕜}
    (hdet : A.det ≠ 0) (hcp : IsCompletelyPivoted A) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    maxEntryNorm (geIterate A k hkn) ≤ (2 : ℝ) ^ (n - k) * maxEntryNorm A := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
  induction d generalizing k with
  | zero =>
    obtain rfl : k = n := by omega
    simp [geIterate_self]
  | succ d ih =>
    have hstep := hcp.maxEntryNorm_geIterate_le_two_mul hdet k hk1 (by omega)
    have hrec := ih (k + 1) (Nat.succ_pos _) (by omega) (by omega)
    rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
    linarith [mul_le_mul_of_nonneg_left hrec (by norm_num : (0 : ℝ) ≤ 2)]

private lemma det_submatrix_perm_ne_zero {m : ℕ} {α : Type*} [Field α]
    (A : Matrix (Fin m) (Fin m) α) (P Q : Equiv.Perm (Fin m)) (hdet : A.det ≠ 0) :
    (A.submatrix P Q).det ≠ 0 := by
  rw [show A.submatrix P Q = (A.submatrix (P * Q⁻¹) id).submatrix Q Q by ext i j; simp,
    det_submatrix_equiv_self, det_permute]
  refine mul_ne_zero ?_ hdet
  rcases Int.units_eq_one_or (Equiv.Perm.sign (P * Q⁻¹)) with hs | hs <;> simp [hs]

private def finOneSumEquiv {m : ℕ} : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))

private def liftPermSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  finOneSumEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 1)) σ).trans finOneSumEquiv)

private lemma liftPermSucc_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) : liftPermSucc σ 0 = 0 := by
  have h0 : finOneSumEquiv (Sum.inl (0 : Fin 1)) = (0 : Fin (m + 1)) :=
    Fin.ext (by simp [finOneSumEquiv])
  simpa [liftPermSucc, finOneSumEquiv.symm_apply_eq.mpr h0.symm] using h0

private lemma liftPermSucc_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    liftPermSucc σ i.succ = (σ i).succ := by
  have hinr : ∀ j : Fin m, finOneSumEquiv (Sum.inr j) = j.succ :=
    fun j ↦ Fin.ext (by simp [finOneSumEquiv])
  simpa [liftPermSucc, finOneSumEquiv.symm_apply_eq.mpr (hinr i).symm] using hinr (σ i)

/-- Every nonsingular `n × n` matrix over a normed field admits row and column permutations
making it completely pivoted. -/
theorem exists_perm_isCompletelyPivoted (A : Matrix (Fin n) (Fin n) 𝕜) (hdet : A.det ≠ 0) :
    ∃ P Q : Equiv.Perm (Fin n), IsCompletelyPivoted (A.submatrix P Q) := by
  induction n with
  | zero => exact ⟨1, 1, ⟨fun _ hk1 hkn ↦ by omega, fun _ hk1 hkn ↦ by omega⟩⟩
  | succ n ih =>
    obtain ⟨i₀, j₀, hij⟩ := exists_norm_apply_eq_maxEntryNorm A (Nat.succ_pos n) (Nat.succ_pos n)
    let σ₁ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
    let τ₁ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    let A₁ := A.submatrix σ₁ τ₁
    have hdet₁ : A₁.det ≠ 0 := det_submatrix_perm_ne_zero A σ₁ τ₁ hdet
    have hmax₁ : ‖A₁ 0 0‖ = maxEntryNorm A₁ := by
      rw [show A₁ 0 0 = A i₀ j₀ by simp [A₁, σ₁, τ₁], hij, maxEntryNorm_submatrix_equiv]
    have hunit1 : IsUnit (leadingBlock A₁ (n + 1 - n) (Nat.sub_le (n + 1) n)).det := by
      rw [det_leadingBlock_congr A₁ (Nat.add_sub_cancel_left n 1) _ (Nat.succ_le_succ n.zero_le),
        Matrix.det_fin_one, leadingBlock_apply, isUnit_iff_ne_zero]
      intro h0; have h0' : A₁ 0 0 = 0 := h0; rw [h0', norm_zero] at hmax₁
      rw [(maxEntryNorm_eq_zero_iff A₁).mp hmax₁.symm, Matrix.det_zero] at hdet₁; exact hdet₁ rfl
    let S := geIterate A₁ n (Nat.le_succ n)
    have hdetS : S.det ≠ 0 := fun h0 ↦ hdet₁ <| by
      simpa [S, h0] using det_eq_det_leadingBlock_mul_det_geIterate A₁ (Nat.le_succ n) hunit1
    obtain ⟨P', Q', hS⟩ := ih S hdetS
    let P₂ := liftPermSucc P'; let Q₂ := liftPermSucc Q'; let A₂ := A₁.submatrix P₂ Q₂
    refine ⟨P₂.trans σ₁, Q₂.trans τ₁, ?_⟩; change IsCompletelyPivoted A₂
    have hA2_00 : A₂ 0 0 = A₁ 0 0 := by simp [A₂, P₂, Q₂, liftPermSucc_zero]
    have hlead_zero : ∀ i : Fin (n + 1 - n), leadingIdx (Nat.sub_le (n + 1) n) i = 0 :=
      fun i ↦ Fin.ext (by simp; omega)
    have hL2 : leadingBlock A₂ (n + 1 - n) (Nat.sub_le (n + 1) n) =
        leadingBlock A₁ (n + 1 - n) (Nat.sub_le (n + 1) n) := by
      ext i j; simp [leadingBlock_apply, hlead_zero, hA2_00]
    have hA2_ge_n : geIterate A₂ n (Nat.le_succ n) = S.submatrix P' Q' := by
      have hts : ∀ i : Fin n, trailingIdx (Nat.le_succ n) i = i.succ :=
        fun i ↦ Fin.ext (by simp [Nat.add_comm])
      rw [geIterate_def, hL2]; ext i j
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, S, geIterate_def,
        hts, hlead_zero, A₂, P₂, Q₂, liftPermSucc_zero, liftPermSucc_succ]
    have h1_aux : ∀ k ≤ n, IsUnit (leadingBlock A₂ (n + 1 - (k + (n - k)))
        (Nat.sub_le (n + 1) (k + (n - k)))).det := fun k hk ↦ by
      rw [det_leadingBlock_congr A₂ (by omega) _ (Nat.sub_le (n + 1) n), hL2]; exact hunit1
    have hunit_all : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 →
        IsUnit (leadingBlock A₂ (n + 1 - k) (Nat.sub_le (n + 1) k)).det := fun k hk1 hkn ↦ by
      by_cases htop : k = n + 1
      · subst htop; simp
      · rw [det_leadingBlock_eq_mul_det_leadingBlock_geIterate A₂ (k := k) (ℓ := n - k) (by omega)
          (h1_aux k (by omega)), det_leadingBlock_geIterate_congr A₂ (by omega) _ (Nat.le_succ n)
          _ (Nat.sub_le n k), hA2_ge_n]
        exact (h1_aux k (by omega)).mul (hS.leadingBlock_det_isUnit k hk1 (by omega))
    refine ⟨hunit_all, fun k hk1 hkn ↦ ?_⟩
    by_cases htop : k = n + 1
    · subst htop; rw [pivotMag_self, geIterate_self]
      change ‖A₂ 0 0‖ = _; rw [hA2_00, hmax₁]; exact (maxEntryNorm_submatrix_equiv A₁ P₂ Q₂).symm
    · have hge_eq : geIterate A₂ k hkn = geIterate (S.submatrix P' Q') k (by omega) := by
        rw [geIterate_geIterate A₂ (k := k) (ℓ := n - k) (by omega) (h1_aux k (by omega))
          (hunit_all k hk1 hkn), geIterate_geIterate_congr A₂ (by omega) _ (Nat.le_succ n) _
          (by omega), hA2_ge_n]
      rw [pivotMag_def, pivotEntry_def, hge_eq]; exact hS.pivotMag_eq_maxEntryNorm k hk1 (by omega)

/-- Every leading principal submatrix of a nonsingular completely pivoted matrix is nonsingular. -/
theorem IsCompletelyPivoted.det_leadingBlock_ne_zero {r : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hdet : A.det ≠ 0) (hcp : IsCompletelyPivoted A) (hr : r ≤ n) :
    (leadingBlock A r hr).det ≠ 0 := by
  by_cases hrn : r = n
  · subst hrn; simpa using hdet
  · have hu := hcp.leadingBlock_det_isUnit (n - r) (by omega) (Nat.sub_le n r)
    rw [det_leadingBlock_congr A (by omega) _ hr] at hu; exact hu.ne_zero

/-- Day–Peterson leading-submatrix preservation: every leading principal submatrix of a
completely pivoted matrix is again completely pivoted. -/
theorem IsCompletelyPivoted.leadingBlock {r : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hcp : IsCompletelyPivoted A) (hr : r ≤ n) : IsCompletelyPivoted (leadingBlock A r hr) := by
  refine ⟨fun j hj1 hjr ↦ ?_, fun j hj1 hjr ↦ ?_⟩
  · rw [leadingBlock_leadingBlock]
    have hu := hcp.leadingBlock_det_isUnit (n - r + j) (by omega) (by omega)
    rwa [det_leadingBlock_congr A (by omega) _ ((Nat.sub_le r j).trans hr)] at hu
  · refine le_antisymm (pivotMag_le_maxEntryNorm _ j hj1 hjr) ?_
    rw [geIterate_leadingBlock A hr hjr, pivotMag_leadingBlock A hr hj1 hjr,
      hcp.pivotMag_eq_maxEntryNorm (n - r + j) (by omega) (by omega)]
    exact maxEntryNorm_submatrix_le _ _ _

end CompletePivoting

/-! ### Growth factor `g(A)` and maximum growth factor `g_n(𝕜)` -/

section GrowthFactor

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Growth factor `g(A) = (max_{1 ≤ k ≤ n} ‖A^{(k)}‖_max) / ‖A‖_max` of Gaussian elimination. -/
noncomputable def geGrowthFactor (A : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  ((Finset.univ.sup fun k : Fin n ↦
    (maxEntryNorm (geIterate A (k.val + 1) k.isLt)).toNNReal : NNReal) : ℝ) / maxEntryNorm A

theorem geGrowthFactor_def (A : Matrix (Fin n) (Fin n) 𝕜) :
    geGrowthFactor A =
      ((Finset.univ.sup fun k : Fin n ↦
        (maxEntryNorm (geIterate A (k.val + 1) k.isLt)).toNNReal : NNReal) : ℝ) /
        maxEntryNorm A := by rfl

/-- The growth factor is always nonnegative. -/
theorem geGrowthFactor_nonneg (A : Matrix (Fin n) (Fin n) 𝕜) : 0 ≤ geGrowthFactor A :=
  div_nonneg (NNReal.coe_nonneg _) (maxEntryNorm_nonneg A)

/-- Characterization of upper bounds on `geGrowthFactor` when `0 < maxEntryNorm A`. -/
theorem geGrowthFactor_le_iff (A : Matrix (Fin n) (Fin n) 𝕜) (hA : 0 < maxEntryNorm A) {c : ℝ} :
    geGrowthFactor A ≤ c ↔
      ∀ k : Fin n, maxEntryNorm (geIterate A (k.val + 1) k.isLt) ≤ c * maxEntryNorm A := by
  rw [geGrowthFactor_def, div_le_iff₀ hA]
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · have hle := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin n ↦
      (maxEntryNorm (geIterate A (j.val + 1) j.isLt)).toNNReal) (Finset.mem_univ k))
    rw [Real.coe_toNNReal _ (maxEntryNorm_nonneg _)] at hle; exact hle.trans h
  · have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
      subst hn0; exact hA.ne' (le_antisymm ((maxEntryNorm_le_iff A le_rfl).mpr fun i ↦ i.elim0)
        (maxEntryNorm_nonneg A))
    have hcA : 0 ≤ c * maxEntryNorm A := (maxEntryNorm_nonneg _).trans (h ⟨0, hn⟩)
    rw [← Real.coe_toNNReal _ hcA, NNReal.coe_le_coe]
    refine Finset.sup_le fun k _ ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (maxEntryNorm_nonneg _), Real.coe_toNNReal _ hcA]
    exact h k

@[simp] theorem geGrowthFactor_one (hn : 1 ≤ n) :
    geGrowthFactor (1 : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
  refine le_antisymm ((geGrowthFactor_le_iff _ (by rw [maxEntryNorm_one hn]; norm_num)).mpr
    fun k ↦ by rw [geIterate_one, maxEntryNorm_one (Nat.succ_pos _), maxEntryNorm_one hn, one_mul])
    ?_
  rw [geGrowthFactor_def, maxEntryNorm_one hn, div_one]
  have hmem := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k : Fin n ↦
    (maxEntryNorm (geIterate (1 : Matrix (Fin n) (Fin n) 𝕜) (k.val + 1) k.isLt)).toNNReal)
    (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  simpa [geIterate_one, maxEntryNorm_one (Nat.succ_pos _)] using hmem

/-- Coercing a real matrix to `ℂ` preserves `geGrowthFactor` whenever all leading
principal blocks of sizes `0, …, n - 1` have invertible determinant. -/
theorem geGrowthFactor_map_ofReal (A : Matrix (Fin n) (Fin n) ℝ)
    (hunit : ∀ k : Fin n, IsUnit (leadingBlock A (n - (k.val + 1)) (Nat.sub_le n _)).det) :
    geGrowthFactor (A.map Complex.ofReal) = geGrowthFactor A := by
  rw [geGrowthFactor_def, geGrowthFactor_def, maxEntryNorm_map_ofReal]; congr 2
  exact Finset.sup_congr rfl fun k _ ↦ by
    rw [geIterate_map_ofReal A k.isLt (hunit k), maxEntryNorm_map_ofReal]

/-- For a nonsingular completely pivoted matrix, `g(A) ≤ 2 ^ n`. -/
theorem IsCompletelyPivoted.geGrowthFactor_le_two_pow {A : Matrix (Fin n) (Fin n) 𝕜}
    (hdet : A.det ≠ 0) (hcp : IsCompletelyPivoted A) : geGrowthFactor A ≤ (2 : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [geGrowthFactor_def, le_antisymm ((maxEntryNorm_le_iff A le_rfl).mpr fun i ↦ i.elim0)
      (maxEntryNorm_nonneg A), div_zero]; positivity
  · have hApos : 0 < maxEntryNorm A := by
      have hp := hcp.pivotMag_pos hdet n hn le_rfl
      rwa [hcp.pivotMag_eq_maxEntryNorm n hn le_rfl, geIterate_self] at hp
    exact (geGrowthFactor_le_iff A hApos).mpr fun k ↦
      (hcp.maxEntryNorm_geIterate_le_two_pow_mul hdet (k.val + 1) (Nat.succ_pos _) k.isLt).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n _))
          (maxEntryNorm_nonneg A))

/-- Day–Peterson reduction for a single nonsingular completely pivoted matrix `A`:
there is a leading `r × r` submatrix `B = leadingBlock A r` (`1 ≤ r ≤ n`) that is nonsingular
and completely pivoted, whose last pivot `pivotMag B 1` dominates all pivots of `B`, and whose
ratio `pivotMag B 1 / pivotMag B r` equals `geGrowthFactor A`. -/
theorem IsCompletelyPivoted.exists_leadingBlock_max_first_pivot {A : Matrix (Fin n) (Fin n) 𝕜}
    (hn : 1 ≤ n) (hdet : A.det ≠ 0) (hcp : IsCompletelyPivoted A) :
    ∃ (r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n),
      (_root_.Papers.arxiv_2312_00994.leadingBlock A r hrn).det ≠ 0 ∧
      IsCompletelyPivoted (_root_.Papers.arxiv_2312_00994.leadingBlock A r hrn) ∧
      (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ r),
        pivotMag (_root_.Papers.arxiv_2312_00994.leadingBlock A r hrn) j hj1 hjr ≤
          pivotMag (_root_.Papers.arxiv_2312_00994.leadingBlock A r hrn) 1 le_rfl hr1) ∧
      pivotMag (_root_.Papers.arxiv_2312_00994.leadingBlock A r hrn) 1 le_rfl hr1 /
        pivotMag (_root_.Papers.arxiv_2312_00994.leadingBlock A r hrn) r hr1 le_rfl =
          geGrowthFactor A := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun k : Fin n ↦ (maxEntryNorm (geIterate A (k.val + 1) k.isLt)).toNNReal)
  have hk₀_lt : k₀.val < n := k₀.isLt
  set r := n - (k₀.val + 1) + 1 with hr_def
  have hnr1 : n - r + 1 = k₀.val + 1 := by omega
  have hnrr : n - r + r = n := by omega
  refine ⟨r, by omega, by omega, hcp.det_leadingBlock_ne_zero hdet (by omega),
    hcp.leadingBlock (by omega), fun j hj1 hjr ↦ ?_, ?_⟩
  · rw [pivotMag_leadingBlock A _ hj1 hjr, pivotMag_leadingBlock A _ le_rfl (by omega),
      hcp.pivotMag_eq_maxEntryNorm (n - r + j) (by omega) (by omega),
      hcp.pivotMag_eq_maxEntryNorm (n - r + 1) (by omega) (by omega),
      maxEntryNorm_geIterate_congr A hnr1 (by omega) k₀.isLt]
    let idx : Fin n := ⟨n - r + j - 1, by omega⟩
    have hcoe := NNReal.coe_le_coe.mpr (hk₀ ▸ Finset.le_sup (f := fun k : Fin n ↦
      (maxEntryNorm (geIterate A (k.val + 1) k.isLt)).toNNReal) (Finset.mem_univ idx))
    rw [Real.coe_toNNReal _ (maxEntryNorm_nonneg _),
      Real.coe_toNNReal _ (maxEntryNorm_nonneg _)] at hcoe
    exact (maxEntryNorm_geIterate_congr A (by dsimp [idx]; omega) (by omega) idx.isLt).trans_le hcoe
  · rw [pivotMag_leadingBlock A _ le_rfl (by omega), pivotMag_leadingBlock A _ (by omega) le_rfl,
      hcp.pivotMag_eq_maxEntryNorm (n - r + 1) (by omega) (by omega),
      hcp.pivotMag_eq_maxEntryNorm (n - r + r) (by omega) (by omega), geGrowthFactor_def, hk₀,
      Real.coe_toNNReal _ (maxEntryNorm_nonneg _),
      maxEntryNorm_geIterate_congr A hnr1 (by omega) k₀.isLt,
      maxEntryNorm_geIterate_congr A hnrr (by omega) le_rfl, geIterate_self]

end GrowthFactor

section MaxGrowthFactor

/-- Maximum complete-pivoting growth factor `g_n(𝕜)` over all nonsingular `n × n` matrices over
`𝕜` (`ℝ` or `ℂ`). -/
noncomputable def maxCompletePivotingGrowthFactor (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (A : Matrix (Fin n) (Fin n) 𝕜),
    A.det ≠ 0 ∧ IsCompletelyPivoted A ∧ r = geGrowthFactor A}

theorem maxCompletePivotingGrowthFactor_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    maxCompletePivotingGrowthFactor 𝕜 n =
      sSup {r : ℝ | ∃ (A : Matrix (Fin n) (Fin n) 𝕜),
        A.det ≠ 0 ∧ IsCompletelyPivoted A ∧ r = geGrowthFactor A} := by rfl

/-- The set of complete-pivoting growth factors of nonsingular `n × n` matrices is bounded above
(by `2 ^ n`). -/
theorem bddAbove_completePivotingGrowthFactorSet (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    BddAbove {r : ℝ | ∃ (A : Matrix (Fin n) (Fin n) 𝕜),
      A.det ≠ 0 ∧ IsCompletelyPivoted A ∧ r = geGrowthFactor A} :=
  ⟨(2 : ℝ) ^ n, by rintro r ⟨A, hdet, hcp, rfl⟩; exact hcp.geGrowthFactor_le_two_pow hdet⟩

/-- Equivalence with the formulation quantifying over all nonsingular matrices and all
complete-pivoting permutations `P, Q`. -/
theorem maxCompletePivotingGrowthFactor_eq_sSup_perm (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    maxCompletePivotingGrowthFactor 𝕜 n =
      sSup {r : ℝ | ∃ (A : Matrix (Fin n) (Fin n) 𝕜) (P Q : Equiv.Perm (Fin n)),
        A.det ≠ 0 ∧ IsCompletelyPivoted (A.submatrix P Q) ∧
          r = geGrowthFactor (A.submatrix P Q)} := by
  rw [maxCompletePivotingGrowthFactor_def]; congr 1; ext r
  exact ⟨fun ⟨A, hdet, hcp, hr⟩ ↦ ⟨A, 1, 1, hdet, by simpa using hcp, by simpa using hr⟩,
    fun ⟨A, P, Q, hdet, hcp, hr⟩ ↦
      ⟨A.submatrix P Q, det_submatrix_perm_ne_zero A P Q hdet, hcp, hr⟩⟩

/-- Real complete-pivoting growth factors are bounded above by complex ones: `g_n(ℝ) ≤ g_n(ℂ)`. -/
theorem maxCompletePivotingGrowthFactor_real_le_complex (n : ℕ) :
    maxCompletePivotingGrowthFactor ℝ n ≤ maxCompletePivotingGrowthFactor ℂ n := by
  rw [maxCompletePivotingGrowthFactor_def, maxCompletePivotingGrowthFactor_def]
  refine csSup_le_csSup (bddAbove_completePivotingGrowthFactorSet ℂ n)
    ⟨geGrowthFactor (1 : Matrix (Fin n) (Fin n) ℝ), 1, by simp, isCompletelyPivoted_one, rfl⟩ ?_
  rintro r ⟨A, hdet, hcp, rfl⟩
  refine ⟨A.map Complex.ofReal, ?_, (isCompletelyPivoted_map_ofReal A).mpr hcp,
    (geGrowthFactor_map_ofReal A fun k ↦
      hcp.leadingBlock_det_isUnit (k.val + 1) (Nat.succ_pos _) k.isLt).symm⟩
  rw [show A.map Complex.ofReal = Complex.ofRealHom.mapMatrix A by ext i j; rfl, ← RingHom.map_det]
  exact (map_ne_zero_iff Complex.ofRealHom Complex.ofReal_injective).mpr hdet

/-- For every `n ≥ 1`, `1 ≤ g_n(𝕜)` (witnessed by the identity matrix). -/
theorem one_le_maxCompletePivotingGrowthFactor (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ maxCompletePivotingGrowthFactor 𝕜 n :=
  le_csSup (bddAbove_completePivotingGrowthFactorSet 𝕜 n)
    ⟨1, by simp, isCompletelyPivoted_one, (geGrowthFactor_one hn).symm⟩

/-- Day–Peterson reduction theorem: to prove `g_n(𝕜) ≤ M` (`1 ≤ n`), it suffices to bound
`p_1 / p_r ≤ M` for all `1 ≤ r ≤ n` and all nonsingular completely pivoted `r × r` matrices
whose last pivot `p_1` is maximal among all pivots `p_1, …, p_r`. -/
theorem maxCompletePivotingGrowthFactor_le_of_firstPivot_max_le (𝕜 : Type*) [RCLike 𝕜] {n : ℕ}
    (hn : 1 ≤ n) {M : ℝ}
    (hM : ∀ (r : ℕ) (hr1 : 1 ≤ r), r ≤ n →
      ∀ B : Matrix (Fin r) (Fin r) 𝕜, B.det ≠ 0 → IsCompletelyPivoted B →
        (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ r),
          pivotMag B j hj1 hjr ≤ pivotMag B 1 le_rfl hr1) →
        pivotMag B 1 le_rfl hr1 / pivotMag B r hr1 le_rfl ≤ M) :
    maxCompletePivotingGrowthFactor 𝕜 n ≤ M := by
  refine csSup_le
    ⟨geGrowthFactor (1 : Matrix (Fin n) (Fin n) 𝕜), 1, by simp, isCompletelyPivoted_one, rfl⟩ ?_
  rintro y ⟨A, hdet, hcp, rfl⟩
  obtain ⟨r, hr1, hrn, hBdet, hBcp, hBmax, hBeq⟩ := hcp.exists_leadingBlock_max_first_pivot hn hdet
  rw [← hBeq]; exact hM r hr1 hrn (leadingBlock A r hrn) hBdet hBcp hBmax

/-- Simplified Day–Peterson reduction without the maximality assumption on `p_1`. -/
theorem maxCompletePivotingGrowthFactor_le_of_firstPivot_le (𝕜 : Type*) [RCLike 𝕜] {n : ℕ}
    (hn : 1 ≤ n) {M : ℝ}
    (hM : ∀ (r : ℕ) (hr1 : 1 ≤ r), r ≤ n →
      ∀ B : Matrix (Fin r) (Fin r) 𝕜, B.det ≠ 0 → IsCompletelyPivoted B →
        pivotMag B 1 le_rfl hr1 / pivotMag B r hr1 le_rfl ≤ M) :
    maxCompletePivotingGrowthFactor 𝕜 n ≤ M :=
  maxCompletePivotingGrowthFactor_le_of_firstPivot_max_le 𝕜 hn fun r hr1 hrn B hBdet hBcp _ ↦
    hM r hr1 hrn B hBdet hBcp

end MaxGrowthFactor

/-! ### Concrete `Fin 2` witness achieving growth factor `2` -/

section Witness

/-- Concrete `2 × 2` complex matrix `[[1, 1], [-1, 1]]` that is nonsingular, completely pivoted,
and attains growth factor `2`. -/
def growthTwoWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (-1 : ℂ) else 1

@[simp, grind =] theorem growthTwoWitness_apply (i j : Fin 2) :
    growthTwoWitness i j = if i = 1 ∧ j = 0 then (-1 : ℂ) else 1 := by rfl

/-- `growthTwoWitness` has determinant `2`, hence is nonsingular. -/
theorem growthTwoWitness_det : growthTwoWitness.det = 2 := by
  rw [Matrix.det_fin_two]; norm_num [growthTwoWitness_apply]

/-- `growthTwoWitness` has entrywise max norm `1`. -/
theorem growthTwoWitness_maxEntryNorm : maxEntryNorm growthTwoWitness = 1 :=
  le_antisymm ((maxEntryNorm_le_iff _ zero_le_one).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [growthTwoWitness_apply])
    (by simpa [growthTwoWitness_apply] using norm_apply_le_maxEntryNorm growthTwoWitness 0 0)

private lemma growthTwoWitness_leadingBlock_one :
    leadingBlock growthTwoWitness (2 - 1) (Nat.sub_le 2 1) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [leadingBlock_apply, growthTwoWitness_apply, leadingIdx]

/-- After one elimination step, the `1 × 1` iterate of `growthTwoWitness` has entry `2`. -/
theorem growthTwoWitness_geIterate_one :
    geIterate growthTwoWitness 1 (by decide) = Matrix.of (fun _ _ ↦ (2 : ℂ)) := by
  have h1 : (1 : Matrix (Fin (2 - 1)) (Fin (2 - 1)) ℂ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one _)
  rw [geIterate_def, growthTwoWitness_leadingBlock_one, h1, Matrix.mul_one]
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.mul_apply, growthTwoWitness_apply, trailingIdx, leadingIdx]; norm_num

private lemma maxEntryNorm_fin1_two : maxEntryNorm (Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℂ))) = 2 :=
  le_antisymm ((maxEntryNorm_le_iff _ (by norm_num)).mpr fun _ _ ↦ by simp)
    (by simpa using norm_apply_le_maxEntryNorm (Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℂ))) 0 0)

/-- `growthTwoWitness` is completely pivoted. -/
theorem growthTwoWitness_isCompletelyPivoted : IsCompletelyPivoted growthTwoWitness :=
  ⟨fun k hk1 hkn ↦ by
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [growthTwoWitness_leadingBlock_one, det_one]; exact isUnit_one
    · simp,
   fun k hk1 hkn ↦ by
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [pivotMag_def, pivotEntry_def, growthTwoWitness_geIterate_one, maxEntryNorm_fin1_two]; simp
    · rw [pivotMag_self, geIterate_self, growthTwoWitness_maxEntryNorm]
      simp [growthTwoWitness_apply]⟩

/-- `growthTwoWitness` has growth factor `2`. -/
theorem growthTwoWitness_geGrowthFactor : geGrowthFactor growthTwoWitness = 2 := by
  have h1 : maxEntryNorm (geIterate growthTwoWitness 1 (by decide)) = 2 := by
    rw [growthTwoWitness_geIterate_one, maxEntryNorm_fin1_two]
  have hpos : 0 < maxEntryNorm growthTwoWitness := by rw [growthTwoWitness_maxEntryNorm]; norm_num
  refine le_antisymm ((geGrowthFactor_le_iff _ hpos).mpr fun k ↦ by
    fin_cases k <;> simp [h1, geIterate_self, growthTwoWitness_maxEntryNorm]) ?_
  · rw [geGrowthFactor_def, growthTwoWitness_maxEntryNorm, div_one]
    have hmem := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k : Fin 2 ↦
      (maxEntryNorm (geIterate growthTwoWitness (k.val + 1) k.isLt)).toNNReal)
      (Finset.mem_univ (0 : Fin 2)))
    simpa [Real.coe_toNNReal _ (maxEntryNorm_nonneg _), h1] using hmem

/-- Concrete lower bound `2 ≤ g_2(ℂ)` witnessed by `growthTwoWitness`. -/
theorem two_le_maxCompletePivotingGrowthFactor_complex_two :
    2 ≤ maxCompletePivotingGrowthFactor ℂ 2 :=
  le_csSup (bddAbove_completePivotingGrowthFactorSet ℂ 2)
    ⟨growthTwoWitness, by rw [growthTwoWitness_det]; norm_num,
      growthTwoWitness_isCompletelyPivoted, growthTwoWitness_geGrowthFactor.symm⟩

end Witness

end Papers.arxiv_2312_00994
