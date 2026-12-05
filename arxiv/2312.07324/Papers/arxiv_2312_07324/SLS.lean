module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Sébastien Brouillon, Andrea Martin,
   John Lygeros, Florian Dörfler, Giancarlo Ferrari Trecate, "Distributionally robust
   infinite-horizon control: from a pool of samples to the design of dependable controllers",
   arXiv:2312.07324, https://arxiv.org/abs/2312.07324. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07324.Defs

/-!
# System-Level Synthesis and Achievability (`arXiv:2312.07324`)

This module formalizes the system-level synthesis (SLS) parameterization, FIR achievability
equivalences, and transfer-function identities of Brouillon et al. (`arXiv:2312.07324`) inside
`namespace Papers.arxiv_2312_07324`:

* **FIR system responses** (Eqs. (10)-(11)): `FIRSystemResponse`, `toBlockMatrix`, `toMatrix`,
  `toXMatrix`, `toUMatrix`, `noiseWindowEquiv`, `stateInputEquiv`, `noiseWindowVec`.
* **Proposition 9 (`app:details_achievability_constraints_matrix`)**: equivalence of
  `IsLaurentAchievable`, `IsCoeffAchievable`, and `IsMatrixAchievable` for all `T : ℕ`, plus
  `T = 0` infeasibility and vanishing of the `w_t` column block.
* **Transfer-function repair (`main.tex:505`)**: `closedLoop_uv_transfer_eq` and
  `exists_counterexample_L505_transfer`.

## Formalization Notes

* `main.tex:505`: The `(2,2)` block `Φ_uw(z) + z K(z)` is erroneous; the exact identity is
  `K(z) (C Φ_xv(z) + I)` (`closedLoop_uv_transfer_eq`, `exists_counterexample_L505_transfer`).
-/

open scoped Matrix Kronecker

public section

namespace Papers.arxiv_2312_07324

section FIRResponse

/-- Horizontal block concatenation `[A, B]` of two matrices with common row indices. -/
@[expose] def blockRow {r c₁ c₂ α : Type*} (A : Matrix r c₁ α) (B : Matrix r c₂ α) :
    Matrix r (c₁ ⊕ c₂) α :=
  Matrix.of fun i ↦ Sum.elim (A i) (B i)

lemma blockRow_def {r c₁ c₂ α : Type*} (A : Matrix r c₁ α) (B : Matrix r c₂ α) :
    blockRow A B = Matrix.of fun i ↦ Sum.elim (A i) (B i) := rfl

@[simp] lemma blockRow_apply_inl {r c₁ c₂ α : Type*} (A : Matrix r c₁ α) (B : Matrix r c₂ α)
    (i : r) (j : c₁) : blockRow A B i (Sum.inl j) = A i j := rfl

@[simp] lemma blockRow_apply_inr {r c₁ c₂ α : Type*} (A : Matrix r c₁ α) (B : Matrix r c₂ α)
    (i : r) (j : c₂) : blockRow A B i (Sum.inr j) = B i j := rfl

/-- Vertical block concatenation `[A; B]` of two matrices with common column indices. -/
@[expose] def blockCol {r₁ r₂ c α : Type*} (A : Matrix r₁ c α) (B : Matrix r₂ c α) :
    Matrix (r₁ ⊕ r₂) c α :=
  Matrix.of (Sum.elim A B)

lemma blockCol_def {r₁ r₂ c α : Type*} (A : Matrix r₁ c α) (B : Matrix r₂ c α) :
    blockCol A B = Matrix.of (Sum.elim A B) := rfl

@[simp] lemma blockCol_apply_inl {r₁ r₂ c α : Type*} (A : Matrix r₁ c α) (B : Matrix r₂ c α)
    (i : r₁) (j : c) : blockCol A B (Sum.inl i) j = A i j := rfl

@[simp] lemma blockCol_apply_inr {r₁ r₂ c α : Type*} (A : Matrix r₁ c α) (B : Matrix r₂ c α)
    (i : r₂) (j : c) : blockCol A B (Sum.inr i) j = B i j := rfl

private lemma blockRow_mul_fromBlocks {r c₁ c₂ d₁ d₂ α : Type*} [Fintype c₁] [Fintype c₂]
    [NonUnitalNonAssocSemiring α] (A : Matrix r c₁ α) (B : Matrix r c₂ α)
    (P : Matrix c₁ d₁ α) (Q : Matrix c₁ d₂ α) (R : Matrix c₂ d₁ α) (S : Matrix c₂ d₂ α) :
    blockRow A B * Matrix.fromBlocks P Q R S = blockRow (A * P + B * R) (A * Q + B * S) := by
  ext i (j | j) <;>
    simp [blockRow_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks]

private lemma fromBlocks_mul_blockCol {r₁ r₂ c₁ c₂ d α : Type*} [Fintype c₁] [Fintype c₂]
    [NonUnitalNonAssocSemiring α] (A : Matrix r₁ c₁ α) (B : Matrix r₁ c₂ α)
    (C : Matrix r₂ c₁ α) (D : Matrix r₂ c₂ α) (P : Matrix c₁ d α) (Q : Matrix c₂ d α) :
    Matrix.fromBlocks A B C D * blockCol P Q = blockCol (A * P + B * Q) (C * P + D * Q) := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks]

/-- Equivalence flattening `(Fin n ⊕ Fin m)` into `Fin (n + m)`. -/
@[expose] def stateInputEquiv (n m : ℕ) : (Fin n ⊕ Fin m) ≃ Fin (n + m) := finSumFinEquiv

lemma stateInputEquiv_def (n m : ℕ) : stateInputEquiv n m = finSumFinEquiv := rfl

@[simp] lemma stateInputEquiv_apply_inl (n m : ℕ) (i : Fin n) :
    stateInputEquiv n m (Sum.inl i) = Fin.castAdd m i := rfl

@[simp] lemma stateInputEquiv_apply_inr (n m : ℕ) (j : Fin m) :
    stateInputEquiv n m (Sum.inr j) = Fin.natAdd n j := rfl

/-- Equivalence flattening `((Fin (T + 1) × Fin n) ⊕ (Fin (T + 1) × Fin p))` into
`Fin ((n + p) * (T + 1))` in chronological window order (`w_{t-T}, ..., w_t, v_{t-T}, ..., v_t`).
-/
@[expose] def noiseWindowEquiv (n p T : ℕ) :
    ((Fin (T + 1) × Fin n) ⊕ (Fin (T + 1) × Fin p)) ≃ Fin ((n + p) * (T + 1)) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by ring)))

lemma noiseWindowEquiv_def (n p T : ℕ) :
    noiseWindowEquiv n p T =
      (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
        (finSumFinEquiv.trans (finCongr (by ring))) := rfl

/-- Stacked disturbance window vector `ξ_{t-T:t} = [w_{t-T}; ...; w_t; v_{t-T}; ...; v_t]`. -/
@[expose] def noiseWindowVec {n p : ℕ} (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ) (T t : ℕ) :
    Fin ((n + p) * (T + 1)) → ℝ :=
  fun q ↦ match (noiseWindowEquiv n p T).symm q with
    | Sum.inl (k, i) => w (t + k.val - T) i
    | Sum.inr (k, j) => v (t + k.val - T) j

lemma noiseWindowVec_def {n p : ℕ} (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ) (T t : ℕ) :
    noiseWindowVec w v T t = fun q ↦ match (noiseWindowEquiv n p T).symm q with
      | Sum.inl (k, i) => w (t + k.val - T) i
      | Sum.inr (k, j) => v (t + k.val - T) j := rfl

@[simp] lemma noiseWindowVec_apply_inl {n p : ℕ} (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ)
    (T t : ℕ) (k : Fin (T + 1)) (i : Fin n) :
    noiseWindowVec w v T t (noiseWindowEquiv n p T (Sum.inl (k, i))) = w (t + k.val - T) i := by
  simp [noiseWindowVec_def]

@[simp] lemma noiseWindowVec_apply_inr {n p : ℕ} (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ)
    (T t : ℕ) (k : Fin (T + 1)) (j : Fin p) :
    noiseWindowVec w v T t (noiseWindowEquiv n p T (Sum.inr (k, j))) = v (t + k.val - T) j := by
  simp [noiseWindowVec_def]

/-- FIR closed-loop system response `Φ(z) = ∑_{k=0}^T Φ(k) z^{-k}` (Eqs. (9)-(11)). -/
@[ext] structure FIRSystemResponse (n m p T : ℕ) where
  /-- State response to process noise `Φ_{xw}(k)`. -/
  phiXW : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ
  /-- State response to measurement noise `Φ_{xv}(k)`. -/
  phiXV : Fin (T + 1) → Matrix (Fin n) (Fin p) ℝ
  /-- Input response to process noise `Φ_{uw}(k)`. -/
  phiUW : Fin (T + 1) → Matrix (Fin m) (Fin n) ℝ
  /-- Input response to measurement noise `Φ_{uv}(k)`. -/
  phiUV : Fin (T + 1) → Matrix (Fin m) (Fin p) ℝ

namespace FIRSystemResponse

/-- Block-matrix realization `Φ` with lag `T - k` (`k.rev`) at block index `k : Fin (T + 1)`. -/
@[expose] def toBlockMatrix {n m p T : ℕ} (Φ : FIRSystemResponse n m p T) :
    Matrix (Fin n ⊕ Fin m) ((Fin (T + 1) × Fin n) ⊕ (Fin (T + 1) × Fin p)) ℝ :=
  Matrix.fromBlocks (Matrix.of fun i (k, j) ↦ Φ.phiXW k.rev i j)
    (Matrix.of fun i (k, j) ↦ Φ.phiXV k.rev i j)
    (Matrix.of fun i (k, j) ↦ Φ.phiUW k.rev i j)
    (Matrix.of fun i (k, j) ↦ Φ.phiUV k.rev i j)

lemma toBlockMatrix_def {n m p T : ℕ} (Φ : FIRSystemResponse n m p T) :
    Φ.toBlockMatrix = Matrix.fromBlocks (Matrix.of fun i (k, j) ↦ Φ.phiXW k.rev i j)
      (Matrix.of fun i (k, j) ↦ Φ.phiXV k.rev i j)
      (Matrix.of fun i (k, j) ↦ Φ.phiUW k.rev i j)
      (Matrix.of fun i (k, j) ↦ Φ.phiUV k.rev i j) := rfl

@[simp] lemma toBlockMatrix_apply₁₁ {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (i : Fin n) (k : Fin (T + 1)) (j : Fin n) :
    Φ.toBlockMatrix (Sum.inl i) (Sum.inl (k, j)) = Φ.phiXW k.rev i j := rfl

@[simp] lemma toBlockMatrix_apply₁₂ {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (i : Fin n) (k : Fin (T + 1)) (j : Fin p) :
    Φ.toBlockMatrix (Sum.inl i) (Sum.inr (k, j)) = Φ.phiXV k.rev i j := rfl

@[simp] lemma toBlockMatrix_apply₂₁ {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (i : Fin m) (k : Fin (T + 1)) (j : Fin n) :
    Φ.toBlockMatrix (Sum.inr i) (Sum.inl (k, j)) = Φ.phiUW k.rev i j := rfl

@[simp] lemma toBlockMatrix_apply₂₂ {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (i : Fin m) (k : Fin (T + 1)) (j : Fin p) :
    Φ.toBlockMatrix (Sum.inr i) (Sum.inr (k, j)) = Φ.phiUV k.rev i j := rfl

/-- Flattened `(n + m) × ((n + p)(T + 1))` FIR system response matrix `Φ`. -/
@[expose] def toMatrix {n m p T : ℕ} (Φ : FIRSystemResponse n m p T) :
    Matrix (Fin (n + m)) (Fin ((n + p) * (T + 1))) ℝ :=
  Φ.toBlockMatrix.reindex (stateInputEquiv n m) (noiseWindowEquiv n p T)

lemma toMatrix_def {n m p T : ℕ} (Φ : FIRSystemResponse n m p T) :
    Φ.toMatrix = Φ.toBlockMatrix.reindex (stateInputEquiv n m) (noiseWindowEquiv n p T) := rfl

@[simp] lemma toMatrix_apply {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (r : Fin (n + m)) (c : Fin ((n + p) * (T + 1))) :
    Φ.toMatrix r c =
      Φ.toBlockMatrix ((stateInputEquiv n m).symm r) ((noiseWindowEquiv n p T).symm c) := rfl

/-- Flattened `n × ((n + p)(T + 1))` state response matrix `Φ_x`. -/
@[expose] def toXMatrix {n m p T : ℕ} (Φ : FIRSystemResponse n m p T) :
    Matrix (Fin n) (Fin ((n + p) * (T + 1))) ℝ :=
  (blockRow (Matrix.of fun i (k, j) ↦ Φ.phiXW k.rev i j)
    (Matrix.of fun i (k, j) ↦ Φ.phiXV k.rev i j)).reindex
      (Equiv.refl (Fin n)) (noiseWindowEquiv n p T)

lemma toXMatrix_def {n m p T : ℕ} (Φ : FIRSystemResponse n m p T) :
    Φ.toXMatrix = (blockRow (Matrix.of fun i (k, j) ↦ Φ.phiXW k.rev i j)
      (Matrix.of fun i (k, j) ↦ Φ.phiXV k.rev i j)).reindex
        (Equiv.refl (Fin n)) (noiseWindowEquiv n p T) := rfl

@[simp] lemma toXMatrix_apply_inl {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (i : Fin n) (k : Fin (T + 1)) (j : Fin n) :
    Φ.toXMatrix i (noiseWindowEquiv n p T (Sum.inl (k, j))) = Φ.phiXW k.rev i j := by
  simp [toXMatrix_def]

@[simp] lemma toXMatrix_apply_inr {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (i : Fin n) (k : Fin (T + 1)) (j : Fin p) :
    Φ.toXMatrix i (noiseWindowEquiv n p T (Sum.inr (k, j))) = Φ.phiXV k.rev i j := by
  simp [toXMatrix_def]

/-- Flattened `m × ((n + p)(T + 1))` input response matrix `Φ_u`. -/
@[expose] def toUMatrix {n m p T : ℕ} (Φ : FIRSystemResponse n m p T) :
    Matrix (Fin m) (Fin ((n + p) * (T + 1))) ℝ :=
  (blockRow (Matrix.of fun i (k, j) ↦ Φ.phiUW k.rev i j)
    (Matrix.of fun i (k, j) ↦ Φ.phiUV k.rev i j)).reindex
      (Equiv.refl (Fin m)) (noiseWindowEquiv n p T)

lemma toUMatrix_def {n m p T : ℕ} (Φ : FIRSystemResponse n m p T) :
    Φ.toUMatrix = (blockRow (Matrix.of fun i (k, j) ↦ Φ.phiUW k.rev i j)
      (Matrix.of fun i (k, j) ↦ Φ.phiUV k.rev i j)).reindex
        (Equiv.refl (Fin m)) (noiseWindowEquiv n p T) := rfl

@[simp] lemma toUMatrix_apply_inl {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (i : Fin m) (k : Fin (T + 1)) (j : Fin n) :
    Φ.toUMatrix i (noiseWindowEquiv n p T (Sum.inl (k, j))) = Φ.phiUW k.rev i j := by
  simp [toUMatrix_def]

@[simp] lemma toUMatrix_apply_inr {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (i : Fin m) (k : Fin (T + 1)) (j : Fin p) :
    Φ.toUMatrix i (noiseWindowEquiv n p T (Sum.inr (k, j))) = Φ.phiUV k.rev i j := by
  simp [toUMatrix_def]

lemma toMatrix_stateInputEquiv_inl {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (i : Fin n) (c : Fin ((n + p) * (T + 1))) :
    Φ.toMatrix (stateInputEquiv n m (Sum.inl i)) c = Φ.toXMatrix i c := by
  rw [toMatrix_apply, Equiv.symm_apply_apply]
  rcases (noiseWindowEquiv n p T).surjective c with ⟨(⟨k, j⟩ | ⟨k, j⟩), rfl⟩ <;> simp

lemma toMatrix_stateInputEquiv_inr {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (i : Fin m) (c : Fin ((n + p) * (T + 1))) :
    Φ.toMatrix (stateInputEquiv n m (Sum.inr i)) c = Φ.toUMatrix i c := by
  rw [toMatrix_apply, Equiv.symm_apply_apply]
  rcases (noiseWindowEquiv n p T).surjective c with ⟨(⟨k, j⟩ | ⟨k, j⟩), rfl⟩ <;> simp

lemma toMatrix_mulVec_inl {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (ξ : Fin ((n + p) * (T + 1)) → ℝ) (i : Fin n) :
    (Φ.toMatrix *ᵥ ξ) (stateInputEquiv n m (Sum.inl i)) = (Φ.toXMatrix *ᵥ ξ) i := by
  simp only [Matrix.mulVec, dotProduct, toMatrix_stateInputEquiv_inl]

lemma toMatrix_mulVec_inr {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (ξ : Fin ((n + p) * (T + 1)) → ℝ) (i : Fin m) :
    (Φ.toMatrix *ᵥ ξ) (stateInputEquiv n m (Sum.inr i)) = (Φ.toUMatrix *ᵥ ξ) i := by
  simp only [Matrix.mulVec, dotProduct, toMatrix_stateInputEquiv_inr]

private lemma sum_blockRow_mulVec_noiseWindowVec {r n p T t : ℕ} (ht : T ≤ t)
    (Mw : Fin (T + 1) → Matrix (Fin r) (Fin n) ℝ)
    (Mv : Fin (T + 1) → Matrix (Fin r) (Fin p) ℝ)
    (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ) :
    ((blockRow (Matrix.of fun i (k, j) ↦ Mw k.rev i j)
        (Matrix.of fun i (k, j) ↦ Mv k.rev i j)).reindex
          (Equiv.refl (Fin r)) (noiseWindowEquiv n p T)) *ᵥ noiseWindowVec w v T t =
      ∑ k : Fin (T + 1), (Mw k *ᵥ w (t - k.val) + Mv k *ᵥ v (t - k.val)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.add_apply]
  rw [← (noiseWindowEquiv n p T).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hrev : ∀ {q : ℕ} (M : Fin (T + 1) → Matrix (Fin r) (Fin q) ℝ) (f : ℕ → Fin q → ℝ),
      ∑ k : Fin (T + 1), ∑ j : Fin q, M k.rev i j * f (t + k.val - T) j =
        ∑ k : Fin (T + 1), ∑ j : Fin q, M k i j * f (t - k.val) j := fun M f ↦
    Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by
      have hk : t + k.val - T = t - k.rev.val := by
        have hkval : k.rev.val = T - k.val := by simp [Fin.val_rev]
        omega
      simp [Fin.revPerm, hk]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_apply_apply, blockRow_apply_inl, blockRow_apply_inr, Matrix.of_apply,
    noiseWindowVec_apply_inl, noiseWindowVec_apply_inr]
  rw [hrev Mw w, hrev Mv v, Finset.sum_add_distrib]

lemma toXMatrix_mulVec_noiseWindowVec {n m p T t : ℕ} (ht : T ≤ t)
    (Φ : FIRSystemResponse n m p T) (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ) :
    Φ.toXMatrix *ᵥ noiseWindowVec w v T t =
      ∑ k : Fin (T + 1), (Φ.phiXW k *ᵥ w (t - k.val) + Φ.phiXV k *ᵥ v (t - k.val)) := by
  simpa [toXMatrix_def] using sum_blockRow_mulVec_noiseWindowVec ht Φ.phiXW Φ.phiXV w v

lemma toUMatrix_mulVec_noiseWindowVec {n m p T t : ℕ} (ht : T ≤ t)
    (Φ : FIRSystemResponse n m p T) (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ) :
    Φ.toUMatrix *ᵥ noiseWindowVec w v T t =
      ∑ k : Fin (T + 1), (Φ.phiUW k *ᵥ w (t - k.val) + Φ.phiUV k *ᵥ v (t - k.val)) := by
  simpa [toUMatrix_def] using sum_blockRow_mulVec_noiseWindowVec ht Φ.phiUW Φ.phiUV w v

end FIRSystemResponse

end FIRResponse

section Achievability

/-- Zero-extended matrix sequence `k ↦ M(k)` (`0` for `k > T`). -/
@[expose] def coeffAt {r c T : ℕ} (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ) (k : ℕ) :
    Matrix (Fin r) (Fin c) ℝ :=
  if h : k ≤ T then M ⟨k, Nat.lt_succ_of_le h⟩ else 0

lemma coeffAt_def {r c T : ℕ} (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ) (k : ℕ) :
    coeffAt M k = if h : k ≤ T then M ⟨k, Nat.lt_succ_of_le h⟩ else 0 := rfl

@[simp] lemma coeffAt_of_le {r c T : ℕ} (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ)
    {k : ℕ} (hk : k ≤ T) : coeffAt M k = M ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp only [coeffAt, hk, ↓reduceDIte]

@[simp] lemma coeffAt_of_gt {r c T : ℕ} (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ)
    {k : ℕ} (hk : T < k) : coeffAt M k = 0 :=
  dite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk)

/-- Laurent polynomial matrix `∑_{k=0}^T M(k) z^{-k}` over `LaurentPolynomial ℝ`. -/
@[expose] noncomputable def laurentPolyMatrix {r c T : ℕ}
    (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ) :
    Matrix (Fin r) (Fin c) (LaurentPolynomial ℝ) :=
  ∑ k : Fin (T + 1),
    (LaurentPolynomial.T (-(k.val : ℤ)) : LaurentPolynomial ℝ) •
      (M k).map (algebraMap ℝ (LaurentPolynomial ℝ))

lemma laurentPolyMatrix_def {r c T : ℕ} (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ) :
    laurentPolyMatrix M = ∑ k : Fin (T + 1),
      (LaurentPolynomial.T (-(k.val : ℤ)) : LaurentPolynomial ℝ) •
        (M k).map (algebraMap ℝ (LaurentPolynomial ℝ)) := rfl

private lemma coeff_laurentPolyMatrix_apply {r c T : ℕ}
    (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) (a : ℤ) :
    (laurentPolyMatrix M i j).coeff a = if a ≤ 0 then coeffAt M a.natAbs i j else 0 := by
  have hsum : laurentPolyMatrix M i j =
      ∑ k : Fin (T + 1), LaurentPolynomial.C (M k i j) * LaurentPolynomial.T (-(k.val : ℤ)) := by
    simp only [laurentPolyMatrix_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, mul_comm, LaurentPolynomial.C_eq_algebraMap]
  rw [hsum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  have hterm : ∀ k : Fin (T + 1),
      (LaurentPolynomial.C (M k i j) * LaurentPolynomial.T (-(k.val : ℤ))).coeff a =
        if -(k.val : ℤ) = a then M k i j else 0 := fun k ↦ by
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp_rw [hterm]
  by_cases ha : a ≤ 0
  · by_cases haT : a.natAbs ≤ T
    · rw [Finset.sum_eq_single ⟨a.natAbs, Nat.lt_succ_of_le haT⟩]
      · have hneg : -(a.natAbs : ℤ) = a := by omega
        simp only [hneg, ↓reduceIte, ha, coeffAt_of_le _ haT]
      · intro k _ hk
        have hne : -(k.val : ℤ) ≠ a := fun h ↦ hk (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · simp only [ha, ↓reduceIte, coeffAt_of_gt _ (not_le.mp haT), Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hne : -(k.val : ℤ) ≠ a := by omega
        simp [hne]
  · simp only [ha, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hne : -(k.val : ℤ) ≠ a := by omega
      simp [hne]

private lemma coeff_T_one_mul (p : LaurentPolynomial ℝ) (a : ℤ) :
    (LaurentPolynomial.T (1 : ℤ) * p).coeff a = p.coeff (a - 1) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | C_mul_T n r =>
    rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    simp [show n + 1 = a ↔ n = a - 1 by omega]

private lemma blockRow_eq_iff {r c₁ c₂ α : Type*} (P₁ Q₁ : Matrix r c₁ α)
    (P₂ Q₂ : Matrix r c₂ α) : blockRow P₁ P₂ = blockRow Q₁ Q₂ ↔ P₁ = Q₁ ∧ P₂ = Q₂ :=
  ⟨fun h ↦ ⟨by ext i j; exact congrFun (congrFun h i) (Sum.inl j),
            by ext i j; exact congrFun (congrFun h i) (Sum.inr j)⟩,
   fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

private lemma blockCol_eq_iff {r₁ r₂ c α : Type*} (P₁ Q₁ : Matrix r₁ c α)
    (P₂ Q₂ : Matrix r₂ c α) : blockCol P₁ P₂ = blockCol Q₁ Q₂ ↔ P₁ = Q₁ ∧ P₂ = Q₂ :=
  ⟨fun h ↦ ⟨by ext i j; exact congrFun (congrFun h (Sum.inl i)) j,
            by ext i j; exact congrFun (congrFun h (Sum.inr i)) j⟩,
   fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

namespace FIRSystemResponse

/-- Block Laurent transfer matrix `Φ_ξ(z)` over `LaurentPolynomial ℝ`. -/
@[expose] noncomputable def toLaurentBlockMatrix {n m p T : ℕ} (Φ : FIRSystemResponse n m p T) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin p) (LaurentPolynomial ℝ) :=
  Matrix.fromBlocks (laurentPolyMatrix Φ.phiXW) (laurentPolyMatrix Φ.phiXV)
    (laurentPolyMatrix Φ.phiUW) (laurentPolyMatrix Φ.phiUV)

lemma toLaurentBlockMatrix_def {n m p T : ℕ} (Φ : FIRSystemResponse n m p T) :
    Φ.toLaurentBlockMatrix =
      Matrix.fromBlocks (laurentPolyMatrix Φ.phiXW) (laurentPolyMatrix Φ.phiXV)
        (laurentPolyMatrix Φ.phiUW) (laurentPolyMatrix Φ.phiUV) := rfl

/-- Laurent-polynomial achievability constraints (Eqs. (9a)-(9b)). -/
@[expose] def IsLaurentAchievable {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  let zI : Matrix (Fin n) (Fin n) (LaurentPolynomial ℝ) :=
    (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) • 1
  let A' := A.map (algebraMap ℝ (LaurentPolynomial ℝ))
  let B' := B.map (algebraMap ℝ (LaurentPolynomial ℝ))
  let C' := C.map (algebraMap ℝ (LaurentPolynomial ℝ))
  blockRow (zI - A') (-B') * Φ.toLaurentBlockMatrix =
      blockRow (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial ℝ)) 0 ∧
    Φ.toLaurentBlockMatrix * blockCol (zI - A') (-C') =
      blockCol (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial ℝ)) 0

lemma isLaurentAchievable_def {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    Φ.IsLaurentAchievable A B C =
      (let zI : Matrix (Fin n) (Fin n) (LaurentPolynomial ℝ) :=
         (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) • 1
       let A' := A.map (algebraMap ℝ (LaurentPolynomial ℝ))
       let B' := B.map (algebraMap ℝ (LaurentPolynomial ℝ))
       let C' := C.map (algebraMap ℝ (LaurentPolynomial ℝ))
       blockRow (zI - A') (-B') * Φ.toLaurentBlockMatrix =
           blockRow (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial ℝ)) 0 ∧
         Φ.toLaurentBlockMatrix * blockCol (zI - A') (-C') =
           blockCol (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial ℝ)) 0) := rfl

lemma isLaurentAchievable_iff_blocks {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    Φ.IsLaurentAchievable A B C ↔
      let zI : Matrix (Fin n) (Fin n) (LaurentPolynomial ℝ) :=
        (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) • 1
      let A' := A.map (algebraMap ℝ (LaurentPolynomial ℝ))
      let B' := B.map (algebraMap ℝ (LaurentPolynomial ℝ))
      let C' := C.map (algebraMap ℝ (LaurentPolynomial ℝ))
      (zI - A') * laurentPolyMatrix Φ.phiXW - B' * laurentPolyMatrix Φ.phiUW = 1 ∧
        (zI - A') * laurentPolyMatrix Φ.phiXV - B' * laurentPolyMatrix Φ.phiUV = 0 ∧
        laurentPolyMatrix Φ.phiXW * (zI - A') - laurentPolyMatrix Φ.phiXV * C' = 1 ∧
        laurentPolyMatrix Φ.phiUW * (zI - A') - laurentPolyMatrix Φ.phiUV * C' = 0 := by
  rw [isLaurentAchievable_def, toLaurentBlockMatrix_def]
  dsimp only
  rw [blockRow_mul_fromBlocks, fromBlocks_mul_blockCol]
  simp only [Matrix.neg_mul, Matrix.mul_neg, ← sub_eq_add_neg, blockRow_eq_iff, blockCol_eq_iff,
    and_assoc]

/-- Coefficient-wise FIR achievability constraints (Eqs. (26a)-(26g)). -/
@[expose] def IsCoeffAchievable {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  (Φ.phiXW 0 = 0 ∧ Φ.phiXV 0 = 0 ∧ Φ.phiUW 0 = 0) ∧
    (coeffAt Φ.phiXW 1 = 1 ∧ coeffAt Φ.phiXV 1 = B * Φ.phiUV 0 ∧
      coeffAt Φ.phiUW 1 = Φ.phiUV 0 * C) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ T,
      coeffAt Φ.phiXW (k + 1) =
          A * Φ.phiXW ⟨k, Nat.lt_succ_of_le hk⟩ + B * Φ.phiUW ⟨k, Nat.lt_succ_of_le hk⟩ ∧
        coeffAt Φ.phiXV (k + 1) =
          A * Φ.phiXV ⟨k, Nat.lt_succ_of_le hk⟩ + B * Φ.phiUV ⟨k, Nat.lt_succ_of_le hk⟩ ∧
        coeffAt Φ.phiXW (k + 1) =
          Φ.phiXW ⟨k, Nat.lt_succ_of_le hk⟩ * A + Φ.phiXV ⟨k, Nat.lt_succ_of_le hk⟩ * C ∧
        coeffAt Φ.phiUW (k + 1) =
          Φ.phiUW ⟨k, Nat.lt_succ_of_le hk⟩ * A + Φ.phiUV ⟨k, Nat.lt_succ_of_le hk⟩ * C

lemma isCoeffAchievable_def {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    Φ.IsCoeffAchievable A B C =
      ((Φ.phiXW 0 = 0 ∧ Φ.phiXV 0 = 0 ∧ Φ.phiUW 0 = 0) ∧
        (coeffAt Φ.phiXW 1 = 1 ∧ coeffAt Φ.phiXV 1 = B * Φ.phiUV 0 ∧
          coeffAt Φ.phiUW 1 = Φ.phiUV 0 * C) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ T,
          coeffAt Φ.phiXW (k + 1) =
              A * Φ.phiXW ⟨k, Nat.lt_succ_of_le hk⟩ + B * Φ.phiUW ⟨k, Nat.lt_succ_of_le hk⟩ ∧
            coeffAt Φ.phiXV (k + 1) =
              A * Φ.phiXV ⟨k, Nat.lt_succ_of_le hk⟩ + B * Φ.phiUV ⟨k, Nat.lt_succ_of_le hk⟩ ∧
            coeffAt Φ.phiXW (k + 1) =
              Φ.phiXW ⟨k, Nat.lt_succ_of_le hk⟩ * A + Φ.phiXV ⟨k, Nat.lt_succ_of_le hk⟩ * C ∧
            coeffAt Φ.phiUW (k + 1) =
              Φ.phiUW ⟨k, Nat.lt_succ_of_le hk⟩ * A +
                Φ.phiUV ⟨k, Nat.lt_succ_of_le hk⟩ * C) := rfl

end FIRSystemResponse

/-- Shift matrix `Z^+ = [I_{T+1}, 0]` of size `(T + 1) × (T + 2)`. -/
@[expose] def slsZPlus (T : ℕ) : Matrix (Fin (T + 1)) (Fin (T + 2)) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

lemma slsZPlus_def (T : ℕ) : slsZPlus T = Matrix.of fun i j ↦ if i.val = j.val then 1 else 0 :=
  rfl

@[simp] lemma slsZPlus_apply (T : ℕ) (i : Fin (T + 1)) (j : Fin (T + 2)) :
    slsZPlus T i j = if i.val = j.val then 1 else 0 := rfl

/-- Shift matrix `Z^- = [0, I_{T+1}]` of size `(T + 1) × (T + 2)`. -/
@[expose] def slsZMinus (T : ℕ) : Matrix (Fin (T + 1)) (Fin (T + 2)) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0

lemma slsZMinus_def (T : ℕ) :
    slsZMinus T = Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0 := rfl

@[simp] lemma slsZMinus_apply (T : ℕ) (i : Fin (T + 1)) (j : Fin (T + 2)) :
    slsZMinus T i j = if i.val + 1 = j.val then 1 else 0 := rfl

/-- Last row `Z^+_{T+1}` of `Z^+` of size `1 × (T + 2)`. -/
@[expose] def slsZPlusLast (T : ℕ) : Matrix (Fin 1) (Fin (T + 2)) ℝ :=
  Matrix.of fun _ j ↦ if j.val = T then 1 else 0

lemma slsZPlusLast_def (T : ℕ) :
    slsZPlusLast T = Matrix.of fun _ j ↦ if j.val = T then 1 else 0 := rfl

@[simp] lemma slsZPlusLast_apply (T : ℕ) (i : Fin 1) (j : Fin (T + 2)) :
    slsZPlusLast T i j = if j.val = T then 1 else 0 := rfl

namespace FIRSystemResponse

/-- Kronecker-block matrix achievability constraints (Eqs. (27a)-(27b)). -/
@[expose] def IsMatrixAchievable {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  blockRow (1 : Matrix (Fin n) (Fin n) ℝ) 0 * Φ.toBlockMatrix *
      Matrix.fromBlocks (slsZMinus T ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        (slsZMinus T ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
    blockRow A B * Φ.toBlockMatrix *
      Matrix.fromBlocks (slsZPlus T ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        (slsZPlus T ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
    blockRow
      ((slsZPlusLast T ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (fun i ↦ (0, i)) id)
      ((slsZPlusLast T ⊗ₖ (0 : Matrix (Fin n) (Fin p) ℝ)).submatrix (fun i ↦ (0, i)) id) ∧
  Φ.toBlockMatrix *
      blockCol (slsZMinus T ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        (slsZMinus T ⊗ₖ (0 : Matrix (Fin p) (Fin n) ℝ)) =
    Φ.toBlockMatrix * blockCol (slsZPlus T ⊗ₖ A) (slsZPlus T ⊗ₖ C) +
    blockCol
      ((slsZPlusLast T ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (fun i ↦ (0, i)) id)
      ((slsZPlusLast T ⊗ₖ (0 : Matrix (Fin m) (Fin n) ℝ)).submatrix (fun i ↦ (0, i)) id)

lemma isMatrixAchievable_def {n m p T : ℕ} (Φ : FIRSystemResponse n m p T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    Φ.IsMatrixAchievable A B C =
      (blockRow (1 : Matrix (Fin n) (Fin n) ℝ) 0 * Φ.toBlockMatrix *
          Matrix.fromBlocks (slsZMinus T ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
            (slsZMinus T ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) =
        blockRow A B * Φ.toBlockMatrix *
          Matrix.fromBlocks (slsZPlus T ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
            (slsZPlus T ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
        blockRow
          ((slsZPlusLast T ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (fun i ↦ (0, i)) id)
          ((slsZPlusLast T ⊗ₖ (0 : Matrix (Fin n) (Fin p) ℝ)).submatrix (fun i ↦ (0, i)) id) ∧
      Φ.toBlockMatrix *
          blockCol (slsZMinus T ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
            (slsZMinus T ⊗ₖ (0 : Matrix (Fin p) (Fin n) ℝ)) =
        Φ.toBlockMatrix * blockCol (slsZPlus T ⊗ₖ A) (slsZPlus T ⊗ₖ C) +
        blockCol
          ((slsZPlusLast T ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (fun i ↦ (0, i)) id)
          ((slsZPlusLast T ⊗ₖ (0 : Matrix (Fin m) (Fin n) ℝ)).submatrix (fun i ↦ (0, i)) id)) :=
  rfl

end FIRSystemResponse

private lemma coeffAt_laurent_rec_iff {r c T : ℕ}
    (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ) (F : ℕ → Matrix (Fin r) (Fin c) ℝ)
    (hF : ∀ k, T < k → F k = 0) (Rhs : Matrix (Fin r) (Fin c) ℝ) :
    (∀ (i : Fin r) (j : Fin c) (a : ℤ),
      (if a - 1 ≤ 0 then coeffAt M (a - 1).natAbs i j else 0) -
          (if a ≤ 0 then F a.natAbs i j else 0) =
        if a = 0 then Rhs i j else 0) ↔
      M 0 = 0 ∧ coeffAt M 1 = F 0 + Rhs ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ T → coeffAt M (k + 1) = F k := by
  constructor
  · intro h; refine ⟨?_, ?_, fun k hk1 hkT ↦ ?_⟩
    · ext i j; simpa using h i j 1
    · ext i j; have hc := h i j 0
      simp only [zero_sub, ↓reduceIte, Int.reduceLE, Int.natAbs_neg, Int.natAbs_one, le_refl,
        Int.natAbs_zero, Matrix.add_apply] at hc ⊢; linarith
    · ext i j; have hc := h i j (-(k : ℤ))
      have h1 : -(k : ℤ) - 1 ≤ 0 := by omega
      have h2 : -(k : ℤ) ≤ 0 := by omega
      have h0 : -(k : ℤ) ≠ 0 := by omega
      have hn1 : (-(k : ℤ) - 1).natAbs = k + 1 := by omega
      have hn2 : (-(k : ℤ)).natAbs = k := by omega
      simp only [h1, h2, h0, hn1, hn2, ↓reduceIte] at hc; linarith
  · rintro ⟨h0, h1, hrec⟩ i j a
    rcases lt_trichotomy a 0 with han | rfl | hap
    · have hle1 : a - 1 ≤ 0 := by omega
      have hle2 : a ≤ 0 := by omega
      have ha0 : a ≠ 0 := by omega
      have hnat1 : (a - 1).natAbs = a.natAbs + 1 := by omega
      simp only [hle1, hle2, ha0, hnat1, ↓reduceIte]
      by_cases hkT : a.natAbs ≤ T
      · rw [congrFun (congrFun (hrec a.natAbs (by omega) hkT) i) j, sub_self]
      · have hgt : T < a.natAbs := not_le.mp hkT
        rw [coeffAt_of_gt M (by omega), hF a.natAbs hgt, Matrix.zero_apply, sub_self]
    · have hm1 := congrFun (congrFun h1 i) j
      simp only [zero_sub, Int.reduceLE, ↓reduceIte, Int.natAbs_neg, Int.natAbs_one, le_refl,
        Int.natAbs_zero, Matrix.add_apply] at hm1 ⊢; linarith
    · by_cases ha1 : a = 1
      · subst ha1; simp [congrFun (congrFun h0 i) j]
      · have h1' : ¬(a - 1 ≤ 0) := by omega
        have h2' : ¬(a ≤ 0) := by omega
        simp [h1', h2', hap.ne']

private lemma laurent_shift_eq_iff {r c T : ℕ}
    (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ)
    (F : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ)
    (P : Matrix (Fin r) (Fin c) (LaurentPolynomial ℝ))
    (hP : ∀ i j a, (P i j).coeff a = if a ≤ 0 then coeffAt F a.natAbs i j else 0)
    (Rhs : Matrix (Fin r) (Fin c) ℝ) :
    ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) • laurentPolyMatrix M - P =
        Rhs.map (algebraMap ℝ (LaurentPolynomial ℝ))) ↔
      M 0 = 0 ∧ coeffAt M 1 = F 0 + Rhs ∧
        ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ T,
          coeffAt M (k + 1) = F ⟨k, Nat.lt_succ_of_le hk⟩ := by
  have heqv : ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) • laurentPolyMatrix M - P =
        Rhs.map (algebraMap ℝ (LaurentPolynomial ℝ))) ↔
      ∀ (i : Fin r) (j : Fin c) (a : ℤ),
        (if a - 1 ≤ 0 then coeffAt M (a - 1).natAbs i j else 0) -
            (if a ≤ 0 then coeffAt F a.natAbs i j else 0) =
          if a = 0 then Rhs i j else 0 := by
    rw [← Matrix.ext_iff]; simp_rw [LaurentPolynomial.ext_iff]
    refine forall₃_congr fun i j a ↦ ?_
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, coeff_T_one_mul, coeff_laurentPolyMatrix_apply, hP, Matrix.map_apply,
      ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
  rw [heqv, coeffAt_laurent_rec_iff M (coeffAt F) (fun _ hk ↦ coeffAt_of_gt _ hk) Rhs]
  simp only [coeffAt_of_le _ (Nat.zero_le T)]
  exact ⟨fun ⟨h0, h1, hr⟩ ↦ ⟨h0, h1, fun k hk1 hkT ↦ by simpa [hkT] using hr k hk1 hkT⟩,
    fun ⟨h0, h1, hr⟩ ↦ ⟨h0, h1, fun k hk1 hkT ↦ by simpa [hkT] using hr k hk1 hkT⟩⟩

private lemma coeff_laurent_left_mul_sum {r c₁ c₂ d T : ℕ}
    (L₁ : Matrix (Fin r) (Fin c₁) ℝ) (M₁ : Fin (T + 1) → Matrix (Fin c₁) (Fin d) ℝ)
    (L₂ : Matrix (Fin r) (Fin c₂) ℝ) (M₂ : Fin (T + 1) → Matrix (Fin c₂) (Fin d) ℝ)
    (i : Fin r) (j : Fin d) (a : ℤ) :
    ((L₁.map (algebraMap ℝ (LaurentPolynomial ℝ)) * laurentPolyMatrix M₁ +
        L₂.map (algebraMap ℝ (LaurentPolynomial ℝ)) * laurentPolyMatrix M₂) i j).coeff a =
      if a ≤ 0 then coeffAt (fun k ↦ L₁ * M₁ k + L₂ * M₂ k) a.natAbs i j else 0 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    ← LaurentPolynomial.C_eq_algebraMap, ← LaurentPolynomial.smul_eq_C_mul,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_laurentPolyMatrix_apply]
  by_cases ha : a ≤ 0
  · by_cases haT : a.natAbs ≤ T
    · simp [ha, haT, Matrix.mul_apply]
    · simp [ha, coeffAt_of_gt _ (not_le.mp haT)]
  · simp [ha]

private lemma coeff_laurent_right_mul_sum {r c₁ c₂ d T : ℕ}
    (M₁ : Fin (T + 1) → Matrix (Fin r) (Fin c₁) ℝ) (R₁ : Matrix (Fin c₁) (Fin d) ℝ)
    (M₂ : Fin (T + 1) → Matrix (Fin r) (Fin c₂) ℝ) (R₂ : Matrix (Fin c₂) (Fin d) ℝ)
    (i : Fin r) (j : Fin d) (a : ℤ) :
    ((laurentPolyMatrix M₁ * R₁.map (algebraMap ℝ (LaurentPolynomial ℝ)) +
        laurentPolyMatrix M₂ * R₂.map (algebraMap ℝ (LaurentPolynomial ℝ))) i j).coeff a =
      if a ≤ 0 then coeffAt (fun k ↦ M₁ k * R₁ + M₂ k * R₂) a.natAbs i j else 0 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    ← LaurentPolynomial.C_eq_algebraMap, mul_comm _ (LaurentPolynomial.C _),
    ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    coeff_laurentPolyMatrix_apply]
  by_cases ha : a ≤ 0
  · by_cases haT : a.natAbs ≤ T
    · simp [ha, haT, Matrix.mul_apply, mul_comm]
    · simp [ha, coeffAt_of_gt _ (not_le.mp haT)]
  · simp [ha]

/-- **Proposition 9 (Part 1)**: Laurent achievability equals coefficient achievability. -/
theorem prop9_laurentAchievable_iff_coeffAchievable {n m p T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Φ : FIRSystemResponse n m p T) :
    Φ.IsLaurentAchievable A B C ↔ Φ.IsCoeffAchievable A B C := by
  rw [FIRSystemResponse.isLaurentAchievable_iff_blocks, FIRSystemResponse.isCoeffAchievable_def]
  dsimp only
  have hL : ∀ {r d : ℕ} (M₁ : Fin (T + 1) → Matrix (Fin r) (Fin d) ℝ)
      (M₂ : Fin (T + 1) → Matrix (Fin m) (Fin d) ℝ) (hr : r = n)
      (Rhs : Matrix (Fin n) (Fin d) ℝ),
      ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) • (1 : Matrix (Fin n) (Fin n) _) -
          A.map (algebraMap ℝ (LaurentPolynomial ℝ))) * (hr ▸ laurentPolyMatrix M₁) -
          B.map (algebraMap ℝ (LaurentPolynomial ℝ)) * laurentPolyMatrix M₂ =
        Rhs.map (algebraMap ℝ (LaurentPolynomial ℝ)) ↔
      (hr ▸ M₁ 0) = 0 ∧ coeffAt (hr ▸ M₁) 1 = A * (hr ▸ M₁ 0) + B * M₂ 0 + Rhs ∧
        ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ T,
          coeffAt (hr ▸ M₁) (k + 1) =
            A * (hr ▸ M₁ ⟨k, Nat.lt_succ_of_le hk⟩) + B * M₂ ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro r d M₁ M₂ hr Rhs; subst hr
    have hre : ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) •
          (1 : Matrix (Fin r) (Fin r) _) -
          A.map (algebraMap ℝ (LaurentPolynomial ℝ))) * laurentPolyMatrix M₁ -
          B.map (algebraMap ℝ (LaurentPolynomial ℝ)) * laurentPolyMatrix M₂ =
        (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) • laurentPolyMatrix M₁ -
          (A.map (algebraMap ℝ (LaurentPolynomial ℝ)) * laurentPolyMatrix M₁ +
            B.map (algebraMap ℝ (LaurentPolynomial ℝ)) * laurentPolyMatrix M₂) := by
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_sub]
    rw [hre, laurent_shift_eq_iff M₁ (fun k ↦ A * M₁ k + B * M₂ k) _
      (coeff_laurent_left_mul_sum A M₁ B M₂) Rhs]
  have hR : ∀ {r : ℕ} (M₁ : Fin (T + 1) → Matrix (Fin r) (Fin n) ℝ)
      (M₂ : Fin (T + 1) → Matrix (Fin r) (Fin p) ℝ) (Rhs : Matrix (Fin r) (Fin n) ℝ),
      laurentPolyMatrix M₁ * ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) •
          (1 : Matrix (Fin n) (Fin n) _) -
          A.map (algebraMap ℝ (LaurentPolynomial ℝ))) -
          laurentPolyMatrix M₂ * C.map (algebraMap ℝ (LaurentPolynomial ℝ)) =
        Rhs.map (algebraMap ℝ (LaurentPolynomial ℝ)) ↔
      M₁ 0 = 0 ∧ coeffAt M₁ 1 = M₁ 0 * A + M₂ 0 * C + Rhs ∧
        ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ T,
          coeffAt M₁ (k + 1) =
            M₁ ⟨k, Nat.lt_succ_of_le hk⟩ * A + M₂ ⟨k, Nat.lt_succ_of_le hk⟩ * C := by
    intro r M₁ M₂ Rhs
    have hre : laurentPolyMatrix M₁ * ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) •
          (1 : Matrix (Fin n) (Fin n) _) -
          A.map (algebraMap ℝ (LaurentPolynomial ℝ))) -
          laurentPolyMatrix M₂ * C.map (algebraMap ℝ (LaurentPolynomial ℝ)) =
        (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) • laurentPolyMatrix M₁ -
          (laurentPolyMatrix M₁ * A.map (algebraMap ℝ (LaurentPolynomial ℝ)) +
            laurentPolyMatrix M₂ * C.map (algebraMap ℝ (LaurentPolynomial ℝ))) := by
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_sub]
    rw [hre, laurent_shift_eq_iff M₁ (fun k ↦ M₁ k * A + M₂ k * C) _
      (coeff_laurent_right_mul_sum M₁ A M₂ C) Rhs]
  have h1m : (1 : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ (LaurentPolynomial ℝ)) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have h0mp : (0 : Matrix (Fin n) (Fin p) ℝ).map (algebraMap ℝ (LaurentPolynomial ℝ)) = 0 :=
    Matrix.map_zero _ (map_zero _)
  have h0mn : (0 : Matrix (Fin m) (Fin n) ℝ).map (algebraMap ℝ (LaurentPolynomial ℝ)) = 0 :=
    Matrix.map_zero _ (map_zero _)
  have hL1 := hL Φ.phiXW Φ.phiUW rfl 1
  have hL2 := hL Φ.phiXV Φ.phiUV rfl 0
  have hR1 := hR Φ.phiXW Φ.phiXV 1
  have hR2 := hR Φ.phiUW Φ.phiUV 0
  rw [h1m] at hL1 hR1
  rw [h0mp] at hL2
  rw [h0mn] at hR2
  rw [hL1, hL2, hR1, hR2]
  constructor
  · rintro ⟨⟨hxw0, hxw1, hxwR⟩, ⟨hxv0, hxv1, hxvR⟩, ⟨_, _, hxwR'⟩, ⟨huw0, huw1, huwR⟩⟩
    exact ⟨⟨hxw0, hxv0, huw0⟩, ⟨by simpa [hxw0, huw0] using hxw1, by simpa [hxv0] using hxv1,
      by simpa [huw0] using huw1⟩, fun k hk1 hkT ↦ ⟨hxwR k hk1 hkT, hxvR k hk1 hkT,
      hxwR' k hk1 hkT, huwR k hk1 hkT⟩⟩
  · rintro ⟨⟨hxw0, hxv0, huw0⟩, ⟨hxw1, hxv1, huw1⟩, hrec⟩
    exact ⟨⟨hxw0, by simp [hxw0, huw0, hxw1], fun k hk1 hkT ↦ (hrec k hk1 hkT).1⟩,
      ⟨hxv0, by simp [hxv0, hxv1], fun k hk1 hkT ↦ (hrec k hk1 hkT).2.1⟩,
      ⟨hxw0, by simp [hxw0, hxv0, hxw1], fun k hk1 hkT ↦ (hrec k hk1 hkT).2.2.1⟩,
      ⟨huw0, by simp [huw0, huw1], fun k hk1 hkT ↦ (hrec k hk1 hkT).2.2.2⟩⟩

private lemma mul_zMinus_kron {r c d T : ℕ}
    (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ) (N : Matrix (Fin c) (Fin d) ℝ)
    (i : Fin r) (j : Fin (T + 2)) (l : Fin d) :
    ((Matrix.of fun r' (k, c') ↦ M (Fin.rev k) r' c') * (slsZMinus T ⊗ₖ N)) i (j, l) =
      (coeffAt M (T + 1 - j.val) * N) i l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hj : 1 ≤ j.val
  · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
    · have hrev : (⟨j.val - 1, by omega⟩ : Fin (T + 1)).rev = ⟨T + 1 - j.val, by omega⟩ :=
        Fin.ext (by simp [Fin.val_rev]; omega)
      have hj1 : j.val - 1 + 1 = j.val := by omega
      simp [Matrix.mul_apply, coeffAt_of_le _ (show T + 1 - j.val ≤ T by omega), hj1, hrev]
    · intro k _ hk; refine Finset.sum_eq_zero fun c' _ ↦ ?_
      have hne : k.val + 1 ≠ j.val := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · have hj0 : j.val = 0 := by omega
    rw [hj0, coeffAt_of_gt _ (by omega), Matrix.zero_mul, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c' _ ↦ by
      have hne : k.val + 1 ≠ j.val := by omega
      simp [hne]

private lemma mul_zPlus_kron {r c d T : ℕ}
    (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ) (N : Matrix (Fin c) (Fin d) ℝ)
    (i : Fin r) (j : Fin (T + 2)) (l : Fin d) :
    ((Matrix.of fun r' (k, c') ↦ M (Fin.rev k) r' c') * (slsZPlus T ⊗ₖ N)) i (j, l) =
      if h : j.val ≤ T then (M ⟨T - j.val, by omega⟩ * N) i l else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
    · have hrev : (⟨j.val, by omega⟩ : Fin (T + 1)).rev = ⟨T - j.val, by omega⟩ :=
        Fin.ext (by simp [Fin.val_rev])
      simp [Matrix.mul_apply, hrev]
    · intro k _ hk; refine Finset.sum_eq_zero fun c' _ ↦ ?_
      have hne : k.val ≠ j.val := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c' _ ↦ by
      have hne : k.val ≠ j.val := by omega
      simp [hne]

private lemma kron_zShift_eq_iff {r c T : ℕ}
    (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ)
    (F : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ) (Rhs : Matrix (Fin r) (Fin c) ℝ)
    (LHS RHS : Matrix (Fin r) (Fin (T + 2) × Fin c) ℝ)
    (hL : ∀ i j l, LHS i (j, l) = coeffAt M (T + 1 - j.val) i l)
    (hR : ∀ i j l, RHS i (j, l) =
      (if j.val ≤ T then F ⟨T - j.val, Nat.lt_succ_of_le (Nat.sub_le T j.val)⟩ i l else 0) +
        if j.val = T then Rhs i l else 0) :
    LHS = RHS ↔
      M 0 = 0 ∧ coeffAt M 1 = F 0 + Rhs ∧
        ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ T,
          coeffAt M (k + 1) = F ⟨k, Nat.lt_succ_of_le hk⟩ := by
  have heqv : LHS = RHS ↔ ∀ i (j : Fin (T + 2)) l,
      coeffAt M (T + 1 - j.val) i l =
        (if j.val ≤ T then F ⟨T - j.val, Nat.lt_succ_of_le (Nat.sub_le T j.val)⟩ i l
          else 0) +
          if j.val = T then Rhs i l else 0 := by
    rw [← Matrix.ext_iff]
    exact ⟨fun h i j l ↦ by rw [← hL, ← hR]; exact h i (j, l),
      fun h i ⟨j, l⟩ ↦ by rw [hL, hR]; exact h i j l⟩
  rw [heqv]; constructor
  · intro h; refine ⟨?_, ?_, fun k hk1 hkT ↦ ?_⟩
    · ext i l; simpa using h i (Fin.last (T + 1)) l
    · ext i l; have hj := h i ⟨T, by omega⟩ l
      by_cases hT : 1 ≤ T
      · simpa [show T + 1 - T = 1 by omega, show T - T = 0 by omega] using hj
      · have hT0 : T = 0 := by omega
        subst hT0; simpa using hj
    · ext i l; have hj := h i ⟨T - k, by omega⟩ l
      have hne : T - k ≠ T := by omega
      have hle : T - k ≤ T := by omega
      have hsub1 : T + 1 - (T - k) = k + 1 := by omega
      have hsub2 : T - (T - k) = k := by omega
      simpa [hle, hne, hsub1, hsub2] using hj
  · rintro ⟨h0, h1, hrec⟩ i j l
    by_cases hjT : j.val = T + 1
    · simp [hjT, h0]
    · by_cases hjeq : j.val = T
      · have hm1 := congrFun (congrFun h1 i) l
        by_cases hT : 1 ≤ T
        · simpa [hjeq, show T + 1 - T = 1 by omega, show T - T = 0 by omega] using hm1
        · have hT0 : T = 0 := by omega
          subst hT0; simpa [hjeq] using hm1
      · have hr := congrFun (congrFun (hrec (T - j.val) (by omega) (by omega)) i) l
        simpa [show j.val ≤ T by omega, hjeq, show T + 1 - j.val = T - j.val + 1 by omega] using hr

/-- **Proposition 9 (Part 2)**: Kronecker-block matrix achievability equals coefficient
achievability for all `T : ℕ`. -/
theorem prop9_matrixAchievable_iff_coeffAchievable {n m p T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Φ : FIRSystemResponse n m p T) :
    Φ.IsMatrixAchievable A B C ↔ Φ.IsCoeffAchievable A B C := by
  rw [FIRSystemResponse.isMatrixAchievable_def, FIRSystemResponse.toBlockMatrix_def,
    FIRSystemResponse.isCoeffAchievable_def]
  have hrow1 : blockRow (1 : Matrix (Fin n) (Fin n) ℝ) 0 *
      Matrix.fromBlocks (Matrix.of fun i (k, j) ↦ Φ.phiXW (Fin.rev k) i j)
        (Matrix.of fun i (k, j) ↦ Φ.phiXV (Fin.rev k) i j)
        (Matrix.of fun i (k, j) ↦ Φ.phiUW (Fin.rev k) i j)
        (Matrix.of fun i (k, j) ↦ Φ.phiUV (Fin.rev k) i j) =
      blockRow (Matrix.of fun i (k, j) ↦ Φ.phiXW (Fin.rev k) i j)
        (Matrix.of fun i (k, j) ↦ Φ.phiXV (Fin.rev k) i j) := by
    rw [blockRow_mul_fromBlocks]; simp
  have hrow2 : blockRow A B *
      Matrix.fromBlocks (Matrix.of fun i (k, j) ↦ Φ.phiXW (Fin.rev k) i j)
        (Matrix.of fun i (k, j) ↦ Φ.phiXV (Fin.rev k) i j)
        (Matrix.of fun i (k, j) ↦ Φ.phiUW (Fin.rev k) i j)
        (Matrix.of fun i (k, j) ↦ Φ.phiUV (Fin.rev k) i j) =
      blockRow (Matrix.of fun i (k, j) ↦ (A * Φ.phiXW (Fin.rev k) + B * Φ.phiUW (Fin.rev k)) i j)
        (Matrix.of fun i (k, j) ↦ (A * Φ.phiXV (Fin.rev k) + B * Φ.phiUV (Fin.rev k)) i j) := by
    rw [blockRow_mul_fromBlocks]; congr 1
  have hbrAdd : ∀ {r c₁ c₂ : Type} (P Q : Matrix r c₁ ℝ) (R S : Matrix r c₂ ℝ),
      blockRow P R + blockRow Q S = blockRow (P + Q) (R + S) := fun P Q R S ↦ by
    ext i (j | j) <;> simp
  have hbcAdd : ∀ {r₁ r₂ c : Type} (P Q : Matrix r₁ c ℝ) (R S : Matrix r₂ c ℝ),
      blockCol P R + blockCol Q S = blockCol (P + Q) (R + S) := fun P Q R S ↦ by
    ext (i | i) j <;> simp
  rw [hrow1, hrow2, blockRow_mul_fromBlocks, blockRow_mul_fromBlocks,
    fromBlocks_mul_blockCol, fromBlocks_mul_blockCol, hbrAdd, hbcAdd]
  simp only [Matrix.mul_zero, add_zero, zero_add, blockRow_eq_iff, blockCol_eq_iff, and_assoc]
  have hz0 : ∀ {r' : ℕ} (M : Matrix (Fin r') (Fin (T + 1) × Fin p) ℝ),
      M * (slsZMinus T ⊗ₖ (0 : Matrix (Fin p) (Fin n) ℝ)) = 0 := fun M ↦ by
    ext a b; simp [Matrix.mul_apply]
  rw [hz0, add_zero, hz0, add_zero]
  rw [kron_zShift_eq_iff Φ.phiXW (fun k ↦ A * Φ.phiXW k + B * Φ.phiUW k) 1 _ _
      (fun i j l ↦ by simpa using mul_zMinus_kron Φ.phiXW 1 i j l)
      (fun i j l ↦ by
        rw [Matrix.add_apply, mul_zPlus_kron (fun k ↦ A * Φ.phiXW k + B * Φ.phiUW k) 1]
        simp only [Matrix.mul_one, Matrix.submatrix_apply, id_eq, Matrix.kronecker_apply,
          slsZPlusLast_apply]
        by_cases hj : j.val ≤ T <;> simp [hj, ite_mul, one_mul, zero_mul]),
    kron_zShift_eq_iff Φ.phiXV (fun k ↦ A * Φ.phiXV k + B * Φ.phiUV k) 0 _ _
      (fun i j l ↦ by simpa using mul_zMinus_kron Φ.phiXV 1 i j l)
      (fun i j l ↦ by
        rw [Matrix.add_apply, mul_zPlus_kron (fun k ↦ A * Φ.phiXV k + B * Φ.phiUV k) 1]
        simp only [Matrix.mul_one, Matrix.submatrix_apply, id_eq, Matrix.kronecker_apply,
          slsZPlusLast_apply, Matrix.zero_apply, mul_zero, add_zero]
        by_cases hj : j.val ≤ T <;> simp [hj]),
    kron_zShift_eq_iff Φ.phiXW (fun k ↦ Φ.phiXW k * A + Φ.phiXV k * C) 1 _ _
      (fun i j l ↦ by simpa using mul_zMinus_kron Φ.phiXW 1 i j l)
      (fun i j l ↦ by
        simp only [Matrix.add_apply, mul_zPlus_kron, Matrix.submatrix_apply, id_eq,
          Matrix.kronecker_apply, slsZPlusLast_apply]
        by_cases hj : j.val ≤ T <;> simp [hj, ite_mul, one_mul, zero_mul]),
    kron_zShift_eq_iff Φ.phiUW (fun k ↦ Φ.phiUW k * A + Φ.phiUV k * C) 0 _ _
      (fun i j l ↦ by simpa using mul_zMinus_kron Φ.phiUW 1 i j l)
      (fun i j l ↦ by
        simp only [Matrix.add_apply, mul_zPlus_kron, Matrix.submatrix_apply, id_eq,
          Matrix.kronecker_apply, slsZPlusLast_apply, Matrix.zero_apply, mul_zero, add_zero]
        by_cases hj : j.val ≤ T <;> simp [hj])]
  constructor
  · rintro ⟨⟨hxw0, hxw1, hxwR⟩, ⟨hxv0, hxv1, hxvR⟩, ⟨_, _, hxwR'⟩, ⟨huw0, huw1, huwR⟩⟩
    exact ⟨hxw0, hxv0, huw0, by simpa [hxw0, huw0] using hxw1, by simpa [hxv0] using hxv1,
      by simpa [huw0] using huw1, fun k hk1 hkT ↦ ⟨hxwR k hk1 hkT, hxvR k hk1 hkT,
      hxwR' k hk1 hkT, huwR k hk1 hkT⟩⟩
  · rintro ⟨hxw0, hxv0, huw0, hxw1, hxv1, huw1, hrec⟩
    exact ⟨⟨hxw0, by simp [hxw0, huw0, hxw1], fun k hk1 hkT ↦ (hrec k hk1 hkT).1⟩,
      ⟨hxv0, by simp [hxv0, hxv1], fun k hk1 hkT ↦ (hrec k hk1 hkT).2.1⟩,
      ⟨hxw0, by simp [hxw0, hxv0, hxw1], fun k hk1 hkT ↦ (hrec k hk1 hkT).2.2.1⟩,
      ⟨huw0, by simp [huw0, huw1], fun k hk1 hkT ↦ (hrec k hk1 hkT).2.2.2⟩⟩

/-- **Proposition 9 (Main Equivalence)**: Laurent achievability equals matrix achievability. -/
theorem prop9_laurentAchievable_iff_matrixAchievable {n m p T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Φ : FIRSystemResponse n m p T) :
    Φ.IsLaurentAchievable A B C ↔ Φ.IsMatrixAchievable A B C :=
  (prop9_laurentAchievable_iff_coeffAchievable A B C Φ).trans
    (prop9_matrixAchievable_iff_coeffAchievable A B C Φ).symm

/-- For horizon `T = 0` and positive state dimension `0 < n`, no FIR response is achievable. -/
theorem not_isMatrixAchievable_zero_of_pos {n m p : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Φ : FIRSystemResponse n m p 0) : ¬ Φ.IsMatrixAchievable A B C := by
  intro hΦ
  have h1 := ((prop9_matrixAchievable_iff_coeffAchievable A B C Φ).mp hΦ).2.1.1
  rw [coeffAt_of_gt Φ.phiXW (by omega)] at h1
  simpa using congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩

/-- Any achievable FIR response satisfies `Φ_{xw}(0) = 0`, `Φ_{xv}(0) = 0`, `Φ_{uw}(0) = 0`,
and vanishes on the `w_t` (`k = T`) columns of `Φ.toMatrix`. -/
theorem isMatrixAchievable_toMatrix_zero_last_w {n m p T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {Φ : FIRSystemResponse n m p T} (hΦ : Φ.IsMatrixAchievable A B C) :
    Φ.phiXW 0 = 0 ∧ Φ.phiXV 0 = 0 ∧ Φ.phiUW 0 = 0 ∧
      ∀ (i : Fin (n + m)) (j : Fin n),
        Φ.toMatrix i (noiseWindowEquiv n p T (Sum.inl (Fin.last T, j))) = 0 := by
  have hc := (prop9_matrixAchievable_iff_coeffAchievable A B C Φ).mp hΦ
  refine ⟨hc.1.1, hc.1.2.1, hc.1.2.2, fun i j ↦ ?_⟩
  have hrev : (Fin.last T : Fin (T + 1)).rev = 0 := Fin.ext (by simp)
  rcases (stateInputEquiv n m).surjective i with ⟨(r | r), rfl⟩
  · rw [FIRSystemResponse.toMatrix_stateInputEquiv_inl]
    simp [hrev, hc.1.1]
  · rw [FIRSystemResponse.toMatrix_stateInputEquiv_inr]
    simp [hrev, hc.1.2.2]

end Achievability

section TransferRepair

/-- Corrected `(2, 2)` closed-loop transfer identity (`main.tex:505`): `Φ_uv = K * (C * Φ_xv + 1)`
yields `u = K * (C * (Φ_xw * w + Φ_xv * v) + v) = Φ_uw * w + Φ_uv * v` and
`(zI - A) * Φ_xv - B * Φ_uv = 0`. -/
theorem closedLoop_uv_transfer_eq {n m p : ℕ} {R : Type*} [CommRing R]
    (z : R) (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (C : Matrix (Fin p) (Fin n) R) (K : Matrix (Fin m) (Fin p) R)
    (Φ_xw : Matrix (Fin n) (Fin n) R) (Φ_xv : Matrix (Fin n) (Fin p) R)
    (Φ_uw : Matrix (Fin m) (Fin n) R) (Φ_uv : Matrix (Fin m) (Fin p) R)
    (hres : (z • (1 : Matrix (Fin n) (Fin n) R) - (A + B * K * C)) * Φ_xw = 1)
    (hxv : Φ_xv = Φ_xw * B * K) (huw : Φ_uw = K * C * Φ_xw)
    (huv : Φ_uv = K * (C * Φ_xv + 1)) (w : Fin n → R) (v : Fin p → R) :
    K *ᵥ (C *ᵥ (Φ_xw *ᵥ w + Φ_xv *ᵥ v) + v) = Φ_uw *ᵥ w + Φ_uv *ᵥ v ∧
      (z • (1 : Matrix (Fin n) (Fin n) R) - A) * Φ_xv - B * Φ_uv = 0 := by
  refine ⟨?_, ?_⟩
  · calc
      K *ᵥ (C *ᵥ (Φ_xw *ᵥ w + Φ_xv *ᵥ v) + v)
        = K *ᵥ ((C * Φ_xw) *ᵥ w + (C * Φ_xv + 1) *ᵥ v) := by
          simp [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec, add_assoc]
      _ = Φ_uw *ᵥ w + Φ_uv *ᵥ v := by
          simp [huw, huv, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · have hleft : (z • (1 : Matrix (Fin n) (Fin n) R) - A) * Φ_xw = 1 + B * K * C * Φ_xw :=
      eq_add_of_sub_eq (by simpa [Matrix.sub_mul, Matrix.add_mul, sub_sub] using hres)
    calc
      (z • (1 : Matrix (Fin n) (Fin n) R) - A) * Φ_xv - B * Φ_uv
        = ((z • (1 : Matrix (Fin n) (Fin n) R) - A) * Φ_xw) * (B * K) -
            B * K * (C * (Φ_xw * B * K) + 1) := by simp [hxv, huv, Matrix.mul_assoc]
      _ = (1 + B * K * C * Φ_xw) * (B * K) - B * K * (C * (Φ_xw * B * K) + 1) := by rw [hleft]
      _ = 0 := by simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel

/-- Explicit 1D rational counterexample over `FractionRing (Polynomial ℝ)` refuting the printed
`(2, 2)` block `Φ_uw(z) + z K(z)` at `main.tex:505`. -/
theorem exists_counterexample_L505_transfer :
    ∃ (z : FractionRing (Polynomial ℝ))
      (A B C K Φ_xw Φ_xv Φ_uw Φ_uv : Matrix (Fin 1) (Fin 1) (FractionRing (Polynomial ℝ))),
      (z • 1 - (A + B * K * C)) * Φ_xw = 1 ∧
      Φ_xv = Φ_xw * B * K ∧ Φ_uw = K * C * Φ_xw ∧ Φ_uv = K * (C * Φ_xv + 1) ∧
      Φ_uw + z • K ≠ Φ_uv := by
  let F := FractionRing (Polynomial ℝ)
  let z : F := algebraMap (Polynomial ℝ) F Polynomial.X
  have hz1 : z - 1 ≠ 0 := fun h ↦
    (Polynomial.X_sub_C_ne_zero (1 : ℝ))
      ((IsFractionRing.injective (Polynomial ℝ) F) (by simpa [z] using h))
  let Φ_xw : Matrix (Fin 1) (Fin 1) F := (z - 1)⁻¹ • 1
  refine ⟨z, 0, 1, 1, 1, Φ_xw, Φ_xw, Φ_xw, 1 * (1 * Φ_xw + 1), ?_, by simp, by simp, rfl, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp [Φ_xw, inv_mul_cancel₀ hz1]
  · intro heq; have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one, Matrix.one_mul] at h00
    exact hz1 (sub_eq_zero.mpr (add_left_cancel h00))

end TransferRepair

end Papers.arxiv_2312_07324
