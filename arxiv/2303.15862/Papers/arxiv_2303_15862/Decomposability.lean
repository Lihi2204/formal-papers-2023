module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiuzhao Hua, "Canonical forms for pairs of
commuting nilpotent 4x4 matrices under simultaneous similarity", arXiv:2303.15862 (v1),
https://arxiv.org/abs/2303.15862v1. Original paper copyright (c) 2023 Jiuzhao Hua, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_15862/README.md.
-/

public import Papers.arxiv_2303_15862.Defs

import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Subspace Decomposition and Indecomposability Criteria for Matrix Pairs

This module formalizes subspace-splitting characterizations and indecomposability criteria for
pairs of square matrices over a field, supporting the case analysis of commuting nilpotent
$4 \times 4$ matrix pairs in Jiuzhao Hua, *Canonical forms for pairs of commuting nilpotent
$4 \times 4$ matrices under simultaneous similarity* (`arXiv:2303.15862v1`).

## Main declarations

- **Subspace characterization of decomposability**:
  - `Papers.arxiv_2303_15862.isDecomposablePair_iff_exists_isCompl_invariant`,
    `Papers.arxiv_2303_15862.isDecomposablePair_of_finset_partition`.
- **Indecomposability criteria for nilpotent $4 \times 4$ pairs**:
  - `Papers.arxiv_2303_15862.isIndecomposablePair_of_pow_three_ne_zero_left`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_of_pow_three_ne_zero_right`.
- **Invariant subspace splitting and common kernel vectors for decomposable $4 \times 4$ pairs**:
  - `Papers.arxiv_2303_15862.exists_compl_three_one_of_isDecomposablePair_of_sq_ne_zero`,
    `Papers.arxiv_2303_15862.exists_common_ker_of_isDecomposablePair`.

## Source correspondence

- **Section 1** (`arXiv:2303.15862v1`, lines 33–76): equivalence between block-diagonal
  decomposability of $(A, B)$ and complementary nonzero $(A, B)$-invariant subspaces, index-set
  block partitions, indecomposability when $A^3 \ne 0$ or $B^3 \ne 0$ for nilpotent $4 \times 4$
  matrices, $3 + 1$ invariant subspace splitting when $C^3 = 0$ and $C^2 \ne 0$ for
  $C \in \{A, B\}$, and existence of nonzero common kernel vectors in both invariant summands.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_15862

open Matrix

/-! ### Conjugation helpers for `GL` -/

section ConjHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

private lemma gl_conj_eq_iff_mul_eq (X : GL ι R) (M N : Matrix ι ι R) :
    (X⁻¹ : GL ι R) * M * (X : Matrix ι ι R) = N ↔
      M * (X : Matrix ι ι R) = (X : Matrix ι ι R) * N := by
  constructor
  · intro h
    calc
      M * (X : Matrix ι ι R) = (X : Matrix ι ι R) * ((X⁻¹ : GL ι R) * M * (X : Matrix ι ι R)) := by
        simp [← Matrix.mul_assoc]
      _ = (X : Matrix ι ι R) * N := by rw [h]
  · intro h
    calc
      (X⁻¹ : GL ι R) * M * (X : Matrix ι ι R) =
          (X⁻¹ : GL ι R) * (M * (X : Matrix ι ι R)) := by rw [Matrix.mul_assoc]
      _ = (X⁻¹ : GL ι R) * ((X : Matrix ι ι R) * N) := by rw [h]
      _ = N := by simp [← Matrix.mul_assoc]

private lemma gl_conj_mul (X : GL ι R) (M N : Matrix ι ι R) :
    ((X⁻¹ : GL ι R) * M * (X : Matrix ι ι R)) * ((X⁻¹ : GL ι R) * N * (X : Matrix ι ι R)) =
      (X⁻¹ : GL ι R) * (M * N) * (X : Matrix ι ι R) := by
  calc
    ((X⁻¹ : GL ι R) * M * (X : Matrix ι ι R)) * ((X⁻¹ : GL ι R) * N * (X : Matrix ι ι R)) =
        (X⁻¹ : GL ι R) * M * ((X : Matrix ι ι R) * (X⁻¹ : GL ι R)) * N *
          (X : Matrix ι ι R) := by simp only [Matrix.mul_assoc]
    _ = (X⁻¹ : GL ι R) * (M * N) * (X : Matrix ι ι R) := by simp [Matrix.mul_assoc]

private lemma gl_conj_pow (X : GL ι R) (M : Matrix ι ι R) :
    ∀ k : ℕ, ((X⁻¹ : GL ι R) * M * (X : Matrix ι ι R)) ^ k =
      (X⁻¹ : GL ι R) * (M ^ k) * (X : Matrix ι ι R)
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_succ, gl_conj_pow X M k, gl_conj_mul]

end ConjHelpers

/-! ### Subspace decomposition and indecomposability criteria over a field -/

section DecomposabilityField

private lemma pow_card_eq_zero_of_isNilpotent {n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hA : IsNilpotent A) : A ^ n = 0 := by
  have hch : A.charpoly = Polynomial.X ^ n := by
    simpa [sub_eq_zero] using
      IsNilpotent.eq_zero (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA)
  simpa [hch] using Matrix.aeval_self_charpoly A

private lemma end_pow_finrank_eq_zero_of_isNilpotent {F : Type*} [Field F]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {φ : Module.End F W} (hφ : IsNilpotent φ) : φ ^ Module.finrank F W = 0 := by
  have hch := hφ.charpoly_eq_X_pow_finrank
  simpa only [hch, map_pow, Polynomial.aeval_X] using φ.aeval_self_charpoly

private lemma blockDiag_invariant_left {n k m : ℕ} {F : Type*} [Field F]
    (e : Fin k ⊕ Fin m ≃ Fin n) (M₁ : Matrix (Fin k) (Fin k) F) (M₂ : Matrix (Fin m) (Fin m) F)
    {v : Fin n → F} (hv : ∀ j : Fin m, v (e (Sum.inr j)) = 0) (j : Fin m) :
    (Matrix.reindex e e (Matrix.fromBlocks M₁ 0 0 M₂) *ᵥ v) (e (Sum.inr j)) = 0 := by
  rw [mulVec, dotProduct, ← e.sum_comp]
  simp [Fintype.sum_sum_type, hv]

private lemma blockDiag_invariant_right {n k m : ℕ} {F : Type*} [Field F]
    (e : Fin k ⊕ Fin m ≃ Fin n) (M₁ : Matrix (Fin k) (Fin k) F) (M₂ : Matrix (Fin m) (Fin m) F)
    {v : Fin n → F} (hv : ∀ i : Fin k, v (e (Sum.inl i)) = 0) (i : Fin k) :
    (Matrix.reindex e e (Matrix.fromBlocks M₁ 0 0 M₂) *ᵥ v) (e (Sum.inl i)) = 0 := by
  rw [mulVec, dotProduct, ← e.sum_comp]
  simp [Fintype.sum_sum_type, hv]

private lemma exists_isCompl_of_blockDiag {n k m : ℕ} {F : Type*} [Field F]
    (hk : 0 < k) (hm : 0 < m) (e : Fin k ⊕ Fin m ≃ Fin n)
    (A₁ B₁ : Matrix (Fin k) (Fin k) F) (A₂ B₂ : Matrix (Fin m) (Fin m) F) :
    ∃ W₁ W₂ : Submodule F (Fin n → F),
      W₁ ≠ ⊥ ∧ W₂ ≠ ⊥ ∧ IsCompl W₁ W₂ ∧
      (∀ v ∈ W₁,
        Matrix.reindex e e (Matrix.fromBlocks A₁ 0 0 A₂) *ᵥ v ∈ W₁ ∧
        Matrix.reindex e e (Matrix.fromBlocks B₁ 0 0 B₂) *ᵥ v ∈ W₁) ∧
      (∀ v ∈ W₂,
        Matrix.reindex e e (Matrix.fromBlocks A₁ 0 0 A₂) *ᵥ v ∈ W₂ ∧
        Matrix.reindex e e (Matrix.fromBlocks B₁ 0 0 B₂) *ᵥ v ∈ W₂) := by
  let W₁ : Submodule F (Fin n → F) :=
    { carrier := {v | ∀ j : Fin m, v (e (Sum.inr j)) = 0}
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun ha hb j ↦ by simp [ha j, hb j]
      smul_mem' := fun c _ ha j ↦ by simp [ha j] }
  let W₂ : Submodule F (Fin n → F) :=
    { carrier := {v | ∀ i : Fin k, v (e (Sum.inl i)) = 0}
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun ha hb i ↦ by simp [ha i, hb i]
      smul_mem' := fun c _ ha i ↦ by simp [ha i] }
  refine ⟨W₁, W₂, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro hbot
    let v : Fin n → F := Pi.single (e (Sum.inl ⟨0, hk⟩)) 1
    have hv : v ∈ W₁ := fun j ↦ Pi.single_eq_of_ne (by simp) 1
    rw [hbot, Submodule.mem_bot] at hv
    exact (one_ne_zero (α := F)) (by simpa [v] using congr_fun hv (e (Sum.inl ⟨0, hk⟩)))
  · intro hbot
    let v : Fin n → F := Pi.single (e (Sum.inr ⟨0, hm⟩)) 1
    have hv : v ∈ W₂ := fun i ↦ Pi.single_eq_of_ne (by simp) 1
    rw [hbot, Submodule.mem_bot] at hv
    exact (one_ne_zero (α := F)) (by simpa [v] using congr_fun hv (e (Sum.inr ⟨0, hm⟩)))
  · rw [disjoint_iff_inf_le]
    intro v ⟨hv1, hv2⟩
    rw [Submodule.mem_bot]
    ext x
    rw [← e.apply_symm_apply x]
    rcases e.symm x with i | j
    · exact hv2 i
    · exact hv1 j
  · rw [codisjoint_iff_le_sup]
    intro v _
    let v₁ : Fin n → F := fun x ↦ match e.symm x with | Sum.inl _ => v x | Sum.inr _ => 0
    let v₂ : Fin n → F := fun x ↦ match e.symm x with | Sum.inl _ => 0 | Sum.inr _ => v x
    have hv₁ : v₁ ∈ W₁ := fun j ↦ by simp [v₁]
    have hv₂ : v₂ ∈ W₂ := fun i ↦ by simp [v₂]
    have hsum : v₁ + v₂ = v := by
      ext x
      simp only [Pi.add_apply, v₁, v₂]
      cases e.symm x <;> simp
    exact hsum ▸ Submodule.add_mem_sup hv₁ hv₂
  · exact fun v hv ↦ ⟨blockDiag_invariant_left e A₁ A₂ hv, blockDiag_invariant_left e B₁ B₂ hv⟩
  · exact fun v hv ↦ ⟨blockDiag_invariant_right e A₁ A₂ hv, blockDiag_invariant_right e B₁ B₂ hv⟩

private lemma mul_basis_eq_reindex_fromBlocks {n k m : ℕ} {F : Type*} [Field F]
    {V₁ V₂ : Submodule F (Fin n → F)} (hCompl : IsCompl V₁ V₂)
    (b₁ : Module.Basis (Fin k) F V₁) (b₂ : Module.Basis (Fin m) F V₂)
    (e : Fin k ⊕ Fin m ≃ Fin n)
    (M : Matrix (Fin n) (Fin n) F)
    (hM₁ : ∀ v ∈ V₁, M *ᵥ v ∈ V₁) (hM₂ : ∀ v ∈ V₂, M *ᵥ v ∈ V₂) :
    let b : Module.Basis (Fin n) F (Fin n → F) :=
      ((b₁.prod b₂).map (V₁.prodEquivOfIsCompl V₂ hCompl)).reindex e
    let X : Matrix (Fin n) (Fin n) F := (Pi.basisFun F (Fin n)).toMatrix b
    let M₁ : Matrix (Fin k) (Fin k) F :=
      of fun i' i ↦ b₁.repr ⟨M *ᵥ (b₁ i).1, hM₁ (b₁ i).1 (b₁ i).2⟩ i'
    let M₂ : Matrix (Fin m) (Fin m) F :=
      of fun j' j ↦ b₂.repr ⟨M *ᵥ (b₂ j).1, hM₂ (b₂ j).1 (b₂ j).2⟩ j'
    M * X = X * Matrix.reindex e e (Matrix.fromBlocks M₁ 0 0 M₂) := by
  intro b X M₁ M₂
  have hb_inl : ∀ i : Fin k, b (e (Sum.inl i)) = (b₁ i).1 := fun i ↦ by
    simp [b, Submodule.coe_prodEquivOfIsCompl']
  have hb_inr : ∀ j : Fin m, b (e (Sum.inr j)) = (b₂ j).1 := fun j ↦ by
    simp [b, Submodule.coe_prodEquivOfIsCompl']
  have hX_apply : ∀ r c : Fin n, X r c = b c r := fun r c ↦ by
    simp [X, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  ext r c
  rw [← e.apply_symm_apply c]
  rcases e.symm c with i | j
  · have hcol : (M * X) r (e (Sum.inl i)) = (M *ᵥ (b₁ i).1) r := by
      simp [Matrix.mul_apply, mulVec, dotProduct, hX_apply, hb_inl]
    have hrepr : M *ᵥ (b₁ i).1 = ∑ i' : Fin k, M₁ i' i • (b₁ i').1 := by
      have h := congr_arg Subtype.val (b₁.sum_repr ⟨M *ᵥ (b₁ i).1, hM₁ (b₁ i).1 (b₁ i).2⟩)
      rw [Submodule.coe_sum] at h; exact h.symm
    rw [hcol, hrepr, Matrix.mul_apply, ← e.sum_comp]
    simp [Fintype.sum_sum_type, hX_apply, hb_inl, mul_comm]
  · have hcol : (M * X) r (e (Sum.inr j)) = (M *ᵥ (b₂ j).1) r := by
      simp [Matrix.mul_apply, mulVec, dotProduct, hX_apply, hb_inr]
    have hrepr : M *ᵥ (b₂ j).1 = ∑ j' : Fin m, M₂ j' j • (b₂ j').1 := by
      have h := congr_arg Subtype.val (b₂.sum_repr ⟨M *ᵥ (b₂ j).1, hM₂ (b₂ j).1 (b₂ j).2⟩)
      rw [Submodule.coe_sum] at h; exact h.symm
    rw [hcol, hrepr, Matrix.mul_apply, ← e.sum_comp]
    simp [Fintype.sum_sum_type, hX_apply, hb_inr, mul_comm]

/-- Over a field, a pair `(A, B)` of `n × n` matrices is decomposable if and only if `Fⁿ` splits as
an internal direct sum of two nonzero subspaces `V₁` and `V₂` that are both invariant under `A`
and `B`. -/
theorem isDecomposablePair_iff_exists_isCompl_invariant {n : ℕ} {F : Type*} [Field F]
    {A B : Matrix (Fin n) (Fin n) F} :
    IsDecomposablePair (A, B) ↔
      ∃ V₁ V₂ : Submodule F (Fin n → F),
        V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧ IsCompl V₁ V₂ ∧
        (∀ v ∈ V₁, A *ᵥ v ∈ V₁ ∧ B *ᵥ v ∈ V₁) ∧
        (∀ v ∈ V₂, A *ᵥ v ∈ V₂ ∧ B *ᵥ v ∈ V₂) := by
  constructor
  · rw [isDecomposablePair_def]
    rintro ⟨k, m, hk, hm, hkm, A₁, B₁, A₂, B₂, hsim⟩
    let e : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hkm)
    let C := Matrix.reindex e e (Matrix.fromBlocks A₁ 0 0 A₂)
    let D := Matrix.reindex e e (Matrix.fromBlocks B₁ 0 0 B₂)
    rcases isSimSimilarPair_iff_exists_mul_eq.mp hsim with ⟨X, hAX, hBX⟩
    rcases exists_isCompl_of_blockDiag hk hm e A₁ B₁ A₂ B₂ with
      ⟨W₁, W₂, hW₁, hW₂, hComplW, hInvW₁, hInvW₂⟩
    let L : (Fin n → F) ≃ₗ[F] (Fin n → F) := (GeneralLinearGroup.toLin X).toLinearEquiv
    let iso := Submodule.orderIsoMapComap L
    refine ⟨iso W₁, iso W₂, ?_, ?_, hComplW.map iso, ?_, ?_⟩
    · exact fun h ↦ hW₁ (iso.injective (h.trans iso.map_bot.symm))
    · exact fun h ↦ hW₂ (iso.injective (h.trans iso.map_bot.symm))
    · rintro _ ⟨w, hw, rfl⟩
      rcases hInvW₁ w hw with ⟨hCw, hDw⟩
      refine ⟨⟨C *ᵥ w, hCw, ?_⟩, ⟨D *ᵥ w, hDw, ?_⟩⟩
      · change (X : Matrix (Fin n) (Fin n) F) *ᵥ (C *ᵥ w) =
          A *ᵥ ((X : Matrix (Fin n) (Fin n) F) *ᵥ w)
        rw [mulVec_mulVec, ← hAX, ← mulVec_mulVec]
      · change (X : Matrix (Fin n) (Fin n) F) *ᵥ (D *ᵥ w) =
          B *ᵥ ((X : Matrix (Fin n) (Fin n) F) *ᵥ w)
        rw [mulVec_mulVec, ← hBX, ← mulVec_mulVec]
    · rintro _ ⟨w, hw, rfl⟩
      rcases hInvW₂ w hw with ⟨hCw, hDw⟩
      refine ⟨⟨C *ᵥ w, hCw, ?_⟩, ⟨D *ᵥ w, hDw, ?_⟩⟩
      · change (X : Matrix (Fin n) (Fin n) F) *ᵥ (C *ᵥ w) =
          A *ᵥ ((X : Matrix (Fin n) (Fin n) F) *ᵥ w)
        rw [mulVec_mulVec, ← hAX, ← mulVec_mulVec]
      · change (X : Matrix (Fin n) (Fin n) F) *ᵥ (D *ᵥ w) =
          B *ᵥ ((X : Matrix (Fin n) (Fin n) F) *ᵥ w)
        rw [mulVec_mulVec, ← hBX, ← mulVec_mulVec]
  · rintro ⟨V₁, V₂, hV₁, hV₂, hCompl, hInv₁, hInv₂⟩
    let k := Module.finrank F V₁
    let m := Module.finrank F V₂
    have hk : 0 < k := Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr hV₁)
    have hm : 0 < m := Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr hV₂)
    have hkm : k + m = n := by
      rw [Submodule.finrank_add_eq_of_isCompl hCompl, Module.finrank_fin_fun]
    let b₁ : Module.Basis (Fin k) F V₁ := Module.finBasis F V₁
    let b₂ : Module.Basis (Fin m) F V₂ := Module.finBasis F V₂
    let e : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hkm)
    let b : Module.Basis (Fin n) F (Fin n → F) :=
      ((b₁.prod b₂).map (V₁.prodEquivOfIsCompl V₂ hCompl)).reindex e
    let X : GL (Fin n) F :=
      ⟨(Pi.basisFun F (Fin n)).toMatrix b, b.toMatrix (Pi.basisFun F (Fin n)),
        Module.Basis.toMatrix_mul_toMatrix_flip _ _,
        Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
    let A₁ : Matrix (Fin k) (Fin k) F :=
      of fun i' i ↦ b₁.repr ⟨A *ᵥ (b₁ i).1, (hInv₁ (b₁ i).1 (b₁ i).2).1⟩ i'
    let B₁ : Matrix (Fin k) (Fin k) F :=
      of fun i' i ↦ b₁.repr ⟨B *ᵥ (b₁ i).1, (hInv₁ (b₁ i).1 (b₁ i).2).2⟩ i'
    let A₂ : Matrix (Fin m) (Fin m) F :=
      of fun j' j ↦ b₂.repr ⟨A *ᵥ (b₂ j).1, (hInv₂ (b₂ j).1 (b₂ j).2).1⟩ j'
    let B₂ : Matrix (Fin m) (Fin m) F :=
      of fun j' j ↦ b₂.repr ⟨B *ᵥ (b₂ j).1, (hInv₂ (b₂ j).1 (b₂ j).2).2⟩ j'
    rw [isDecomposablePair_def]
    refine ⟨k, m, hk, hm, hkm, A₁, B₁, A₂, B₂, isSimSimilarPair_iff_exists_mul_eq.mpr ⟨X, ?_, ?_⟩⟩
    · exact mul_basis_eq_reindex_fromBlocks hCompl b₁ b₂ e A
        (fun v hv ↦ (hInv₁ v hv).1) (fun v hv ↦ (hInv₂ v hv).1)
    · exact mul_basis_eq_reindex_fromBlocks hCompl b₁ b₂ e B
        (fun v hv ↦ (hInv₁ v hv).2) (fun v hv ↦ (hInv₂ v hv).2)

/-- If the index set `Fin n` admits a nontrivial partition into `S` and `Sᶜ` with all cross-block
entries of `A` and `B` equal to zero, then `(A, B)` is decomposable. -/
theorem isDecomposablePair_of_finset_partition {n : ℕ} {F : Type*} [Field F]
    {A B : Matrix (Fin n) (Fin n) F} (S : Finset (Fin n))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hzero : ∀ i j : Fin n, (i ∈ S ↔ j ∉ S) → A i j = 0 ∧ B i j = 0) :
    IsDecomposablePair (A, B) := by
  let V₁ : Submodule F (Fin n → F) :=
    { carrier := {v | ∀ i ∉ S, v i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      smul_mem' := fun c _ ha i hi ↦ by simp [ha i hi] }
  let V₂ : Submodule F (Fin n → F) :=
    { carrier := {v | ∀ i ∈ S, v i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      smul_mem' := fun c _ ha i hi ↦ by simp [ha i hi] }
  refine isDecomposablePair_iff_exists_isCompl_invariant.mpr ⟨V₁, V₂, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rcases hS with ⟨i₀, hi₀⟩
    intro hbot
    let v : Fin n → F := Pi.single i₀ 1
    have hv : v ∈ V₁ := fun i hi ↦ Pi.single_eq_of_ne (by rintro rfl; exact hi hi₀) 1
    rw [hbot, Submodule.mem_bot] at hv
    exact (one_ne_zero (α := F)) (by simpa [v] using congr_fun hv i₀)
  · rcases hSc with ⟨j₀, hj₀⟩
    rw [Finset.mem_compl] at hj₀
    intro hbot
    let v : Fin n → F := Pi.single j₀ 1
    have hv : v ∈ V₂ := fun i hi ↦ Pi.single_eq_of_ne (by rintro rfl; exact hj₀ hi) 1
    rw [hbot, Submodule.mem_bot] at hv
    exact (one_ne_zero (α := F)) (by simpa [v] using congr_fun hv j₀)
  · rw [disjoint_iff_inf_le]
    intro v ⟨hv1, hv2⟩
    rw [Submodule.mem_bot]
    ext i
    by_cases hi : i ∈ S
    · exact hv2 i hi
    · exact hv1 i hi
  · rw [codisjoint_iff_le_sup]
    intro v _
    let v₁ : Fin n → F := fun i ↦ if i ∈ S then v i else 0
    let v₂ : Fin n → F := fun i ↦ if i ∈ S then 0 else v i
    have hv₁ : v₁ ∈ V₁ := fun i hi ↦ by simp [v₁, hi]
    have hv₂ : v₂ ∈ V₂ := fun i hi ↦ by simp [v₂, hi]
    have hsum : v₁ + v₂ = v := by ext i; by_cases hi : i ∈ S <;> simp [v₁, v₂, hi]
    exact hsum ▸ Submodule.add_mem_sup hv₁ hv₂
  · intro v hv
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> rw [mulVec, dotProduct] <;>
      refine Finset.sum_eq_zero fun j _ ↦ ?_
    · by_cases hj : j ∈ S
      · simp [(hzero i j (by simp [hi, hj])).1]
      · simp [hv j hj]
    · by_cases hj : j ∈ S
      · simp [(hzero i j (by simp [hi, hj])).2]
      · simp [hv j hj]
  · intro v hv
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> rw [mulVec, dotProduct] <;>
      refine Finset.sum_eq_zero fun j _ ↦ ?_
    · by_cases hj : j ∈ S
      · simp [hv j hj]
      · simp [(hzero i j (by simp [hi, hj])).1]
    · by_cases hj : j ∈ S
      · simp [hv j hj]
      · simp [(hzero i j (by simp [hi, hj])).2]

private lemma fromBlocks_diag_pow {k m : ℕ} {R : Type*} [Semiring R]
    (A₁ : Matrix (Fin k) (Fin k) R) (A₂ : Matrix (Fin m) (Fin m) R) :
    ∀ r : ℕ, (Matrix.fromBlocks A₁ 0 0 A₂) ^ r = Matrix.fromBlocks (A₁ ^ r) 0 0 (A₂ ^ r)
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ, pow_succ, pow_succ, fromBlocks_diag_pow A₁ A₂ r, fromBlocks_multiply]
    simp

/-- If `A ^ 4 = 0` and `A ^ 3 ≠ 0` for `4 × 4` matrices over a field, then `(A, B)` is
indecomposable. -/
theorem isIndecomposablePair_of_pow_three_ne_zero_left {F : Type*} [Field F]
    {A B : Matrix (Fin 4) (Fin 4) F} (hA4 : A ^ 4 = 0) (hA3 : A ^ 3 ≠ 0) :
    IsIndecomposablePair (A, B) := by
  rw [isIndecomposablePair_iff, isDecomposablePair_def]
  rintro ⟨k, m, hk, hm, hkm, A₁, B₁, A₂, B₂, hsim⟩
  rcases (isSimSimilarPair_def _ _).mp hsim with ⟨X, hAX, -⟩
  let e : Fin k ⊕ Fin m ≃ Fin 4 := finSumFinEquiv.trans (finCongr hkm)
  have hpow : ∀ r : ℕ, (X⁻¹ : GL (Fin 4) F) * (A ^ r) * (X : Matrix (Fin 4) (Fin 4) F) =
      Matrix.reindexRingEquiv F e (Matrix.fromBlocks (A₁ ^ r) 0 0 (A₂ ^ r)) := fun r ↦ by
    rw [← gl_conj_pow, hAX]
    change (Matrix.reindexRingEquiv F e (Matrix.fromBlocks A₁ 0 0 A₂)) ^ r = _
    rw [← map_pow, fromBlocks_diag_pow]
  have hfb4 : Matrix.fromBlocks (A₁ ^ 4) 0 0 (A₂ ^ 4) = 0 := by
    apply (Matrix.reindexRingEquiv F e).injective
    rw [map_zero, ← hpow 4, hA4]
    simp
  have hA₁_nil : IsNilpotent A₁ := ⟨4, by
    ext i j
    exact congr_fun (congr_fun hfb4 (Sum.inl i)) (Sum.inl j)⟩
  have hA₂_nil : IsNilpotent A₂ := ⟨4, by
    ext i j
    exact congr_fun (congr_fun hfb4 (Sum.inr i)) (Sum.inr j)⟩
  have hA₁3 : A₁ ^ 3 = 0 :=
    pow_eq_zero_of_le (by omega : k ≤ 3) (pow_card_eq_zero_of_isNilpotent hA₁_nil)
  have hA₂3 : A₂ ^ 3 = 0 :=
    pow_eq_zero_of_le (by omega : m ≤ 3) (pow_card_eq_zero_of_isNilpotent hA₂_nil)
  have hconj3 : (X⁻¹ : GL (Fin 4) F) * (A ^ 3) * (X : Matrix (Fin 4) (Fin 4) F) = 0 := by
    rw [hpow 3, hA₁3, hA₂3]
    simp
  apply hA3
  rw [gl_conj_eq_iff_mul_eq] at hconj3
  calc
    A ^ 3 = (A ^ 3 * (X : Matrix (Fin 4) (Fin 4) F)) * (X⁻¹ : GL (Fin 4) F) := by
      simp [Matrix.mul_assoc]
    _ = 0 := by simp [hconj3]

/-- If `B ^ 4 = 0` and `B ^ 3 ≠ 0` for `4 × 4` matrices over a field, then `(A, B)` is
indecomposable. -/
theorem isIndecomposablePair_of_pow_three_ne_zero_right {F : Type*} [Field F]
    {A B : Matrix (Fin 4) (Fin 4) F} (hB4 : B ^ 4 = 0) (hB3 : B ^ 3 ≠ 0) :
    IsIndecomposablePair (A, B) :=
  isIndecomposablePair_swap_iff.mp (isIndecomposablePair_of_pow_three_ne_zero_left hB4 hB3)

private lemma restrict_pow_apply {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) {W : Submodule F (Fin n → F)}
    (hW : ∀ v ∈ W, (toLin' M) v ∈ W) :
    ∀ (r : ℕ) (v : W), (((toLin' M).restrict hW ^ r) v).1 = (M ^ r) *ᵥ v.1
  | 0, _ => by simp
  | r + 1, v => by
    have hstep : ((toLin' M).restrict hW ^ (r + 1)) v =
        (toLin' M).restrict hW (((toLin' M).restrict hW ^ r) v) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hstep]
    dsimp only [LinearMap.restrict_apply]
    rw [toLin'_apply, restrict_pow_apply M hW r v, mulVec_mulVec, ← pow_succ']

private lemma pow_finrank_mulVec_eq_zero {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} {k : ℕ} (hMk : M ^ k = 0)
    {W : Submodule F (Fin n → F)} (hW : ∀ v ∈ W, M *ᵥ v ∈ W)
    {d : ℕ} (hdim : Module.finrank F W = d) {v : Fin n → F} (hv : v ∈ W) :
    (M ^ d) *ᵥ v = 0 := by
  have hW' : ∀ x ∈ W, (toLin' M) x ∈ W := hW
  let φ : Module.End F W := (toLin' M).restrict hW'
  have hφ_nil : IsNilpotent φ := ⟨k, by ext x; simp [φ, restrict_pow_apply M hW' k x, hMk]⟩
  have hφd : φ ^ d = 0 := hdim ▸ end_pow_finrank_eq_zero_of_isNilpotent hφ_nil
  have hx := congr_arg Subtype.val (LinearMap.congr_fun hφd ⟨v, hv⟩)
  simpa [φ, restrict_pow_apply M hW' d ⟨v, hv⟩] using hx

private lemma mulVec_eq_zero_of_finrank_eq_one {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} {k : ℕ} (hMk : M ^ k = 0)
    {W : Submodule F (Fin n → F)} (hW : ∀ v ∈ W, M *ᵥ v ∈ W)
    (hdim : Module.finrank F W = 1) {v : Fin n → F} (hv : v ∈ W) :
    M *ᵥ v = 0 := by
  simpa using pow_finrank_mulVec_eq_zero hMk hW hdim hv

private lemma sq_mulVec_eq_zero_of_finrank_eq_two {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} {k : ℕ} (hMk : M ^ k = 0)
    {W : Submodule F (Fin n → F)} (hW : ∀ v ∈ W, M *ᵥ v ∈ W)
    (hdim : Module.finrank F W = 2) {v : Fin n → F} (hv : v ∈ W) :
    (M ^ 2) *ᵥ v = 0 :=
  pow_finrank_mulVec_eq_zero hMk hW hdim hv

/-- If `(A, B)` is a decomposable pair of nilpotent `4 × 4` matrices over a field (`A ^ 4 = 0`,
`B ^ 4 = 0`) such that `C ∈ {A, B}` satisfies `C ^ 3 = 0` and `C ^ 2 ≠ 0`, then any decomposition
splits `F⁴` into a `3`-dimensional `(A, B)`-invariant subspace `V₁` containing the ranges of both
`A` and `B`, together with a nonzero vector `w ∉ V₁` annihilated by both `A` and `B`. -/
theorem exists_compl_three_one_of_isDecomposablePair_of_sq_ne_zero {F : Type*} [Field F]
    {A B C : Matrix (Fin 4) (Fin 4) F} (hA : A ^ 4 = 0) (hB : B ^ 4 = 0)
    (hC_in : C = A ∨ C = B) (hC3 : C ^ 3 = 0) (hC2 : C ^ 2 ≠ 0)
    (hdec : IsDecomposablePair (A, B)) :
    ∃ (V₁ : Submodule F (Fin 4 → F)) (w : Fin 4 → F),
      Module.finrank F V₁ = 3 ∧
      (∀ v ∈ V₁, A *ᵥ v ∈ V₁ ∧ B *ᵥ v ∈ V₁) ∧
      LinearMap.range (toLin' A) ≤ V₁ ∧
      LinearMap.range (toLin' B) ≤ V₁ ∧
      w ≠ 0 ∧ A *ᵥ w = 0 ∧ B *ᵥ w = 0 ∧ w ∉ V₁ := by
  rcases isDecomposablePair_iff_exists_isCompl_invariant.mp hdec with
    ⟨U₁, U₂, hU₁, hU₂, hCompl, hInv₁, hInv₂⟩
  have hd₁ : 0 < Module.finrank F U₁ := Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr hU₁)
  have hd₂ : 0 < Module.finrank F U₂ := Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr hU₂)
  have hsum : Module.finrank F U₁ + Module.finrank F U₂ = 4 := by
    rw [Submodule.finrank_add_eq_of_isCompl hCompl, Module.finrank_fin_fun]
  have hC_inv₁ : ∀ v ∈ U₁, C *ᵥ v ∈ U₁ := by
    rcases hC_in with rfl | rfl
    · exact fun v hv ↦ (hInv₁ v hv).1
    · exact fun v hv ↦ (hInv₁ v hv).2
  have hC_inv₂ : ∀ v ∈ U₂, C *ᵥ v ∈ U₂ := by
    rcases hC_in with rfl | rfl
    · exact fun v hv ↦ (hInv₂ v hv).1
    · exact fun v hv ↦ (hInv₂ v hv).2
  have hnot22 : ¬(Module.finrank F U₁ = 2 ∧ Module.finrank F U₂ = 2) := by
    rintro ⟨h1, h2⟩
    apply hC2
    have hall : ∀ x : Fin 4 → F, (C ^ 2) *ᵥ x = 0 := by
      intro x
      have hx : x ∈ U₁ ⊔ U₂ := by rw [hCompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rw [mulVec_add, sq_mulVec_eq_zero_of_finrank_eq_two hC3 hC_inv₁ h1 hu₁,
        sq_mulVec_eq_zero_of_finrank_eq_two hC3 hC_inv₂ h2 hu₂, add_zero]
    ext i j
    simpa using congr_fun (hall (Pi.single j 1)) i
  suffices ∀ (W₁ W₂ : Submodule F (Fin 4 → F)),
      IsCompl W₁ W₂ → Module.finrank F W₁ = 3 → Module.finrank F W₂ = 1 →
      (∀ v ∈ W₁, A *ᵥ v ∈ W₁ ∧ B *ᵥ v ∈ W₁) →
      (∀ v ∈ W₂, A *ᵥ v ∈ W₂ ∧ B *ᵥ v ∈ W₂) →
      ∃ (V₁ : Submodule F (Fin 4 → F)) (w : Fin 4 → F),
        Module.finrank F V₁ = 3 ∧
        (∀ v ∈ V₁, A *ᵥ v ∈ V₁ ∧ B *ᵥ v ∈ V₁) ∧
        LinearMap.range (toLin' A) ≤ V₁ ∧
        LinearMap.range (toLin' B) ≤ V₁ ∧
        w ≠ 0 ∧ A *ᵥ w = 0 ∧ B *ᵥ w = 0 ∧ w ∉ V₁ by
    have hcases : (Module.finrank F U₁ = 3 ∧ Module.finrank F U₂ = 1) ∨
        (Module.finrank F U₂ = 3 ∧ Module.finrank F U₁ = 1) := by omega
    rcases hcases with ⟨h3, h1⟩ | ⟨h3, h1⟩
    · exact this U₁ U₂ hCompl h3 h1 hInv₁ hInv₂
    · exact this U₂ U₁ hCompl.symm h3 h1 hInv₂ hInv₁
  intro W₁ W₂ hWCompl hW3 hW1 hWInv₁ hWInv₂
  have hW₂_ne : W₂ ≠ ⊥ := Submodule.finrank_eq_zero.not.mp (by omega)
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hW₂_ne with ⟨w, hwW₂, hw0⟩
  have hA_W₂ : ∀ u ∈ W₂, A *ᵥ u = 0 := fun u hu ↦
    mulVec_eq_zero_of_finrank_eq_one hA (fun v hv ↦ (hWInv₂ v hv).1) hW1 hu
  have hB_W₂ : ∀ u ∈ W₂, B *ᵥ u = 0 := fun u hu ↦
    mulVec_eq_zero_of_finrank_eq_one hB (fun v hv ↦ (hWInv₂ v hv).2) hW1 hu
  refine ⟨W₁, w, hW3, hWInv₁, ?_, ?_, hw0, hA_W₂ w hwW₂, hB_W₂ w hwW₂, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ W₁ ⊔ W₂ := by rw [hWCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    simp only [toLin'_apply, mulVec_add, hA_W₂ x₂ hx₂, add_zero]
    exact (hWInv₁ x₁ hx₁).1
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ W₁ ⊔ W₂ := by rw [hWCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    simp only [toLin'_apply, mulVec_add, hB_W₂ x₂ hx₂, add_zero]
    exact (hWInv₁ x₁ hx₁).2
  · intro hwW₁
    have hbot : w ∈ W₁ ⊓ W₂ := ⟨hwW₁, hwW₂⟩
    rw [hWCompl.inf_eq_bot, Submodule.mem_bot] at hbot
    exact hw0 hbot

private lemma exists_ne_zero_mulVec_eq_zero_of_pow_mulVec_eq_zero {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} {U : Submodule F (Fin n → F)}
    (hU : ∀ u ∈ U, M *ᵥ u ∈ U) :
    ∀ (k : ℕ) {u : Fin n → F}, u ∈ U → u ≠ 0 → (M ^ k) *ᵥ u = 0 →
      ∃ v ∈ U, v ≠ 0 ∧ M *ᵥ v = 0
  | 0, u, _, hu0, hpow => by
    rw [pow_zero, one_mulVec] at hpow
    exact absurd hpow hu0
  | k + 1, u, hu, hu0, hpow => by
    by_cases hMu : M *ᵥ u = 0
    · exact ⟨u, hu, hu0, hMu⟩
    · refine exists_ne_zero_mulVec_eq_zero_of_pow_mulVec_eq_zero hU k (hU u hu) hMu ?_
      rwa [mulVec_mulVec, ← pow_succ]

private lemma exists_common_ker_mem_of_invariant {n : ℕ} {F : Type*} [Field F]
    {A B : Matrix (Fin n) (Fin n) F} {k : ℕ} (hA : A ^ k = 0) (hB : B ^ k = 0)
    (hAB : A * B = B * A) {V : Submodule F (Fin n → F)} (hV_ne : V ≠ ⊥)
    (hInv : ∀ v ∈ V, A *ᵥ v ∈ V ∧ B *ᵥ v ∈ V) :
    ∃ w ∈ V, w ≠ 0 ∧ A *ᵥ w = 0 ∧ B *ᵥ w = 0 := by
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hV_ne with ⟨u₀, hu₀, hu₀_ne⟩
  have hAu₀ : (A ^ k) *ᵥ u₀ = 0 := by rw [hA, zero_mulVec]
  rcases exists_ne_zero_mulVec_eq_zero_of_pow_mulVec_eq_zero
      (fun u hu ↦ (hInv u hu).1) k hu₀ hu₀_ne hAu₀ with
    ⟨v₁, hv₁V, hv₁_ne, hv₁A⟩
  let KA : Submodule F (Fin n → F) :=
    { carrier := {u | u ∈ V ∧ A *ᵥ u = 0}
      zero_mem' := ⟨V.zero_mem, mulVec_zero A⟩
      add_mem' := fun ⟨h1, hA1⟩ ⟨h2, hA2⟩ ↦
        ⟨V.add_mem h1 h2, by rw [mulVec_add, hA1, hA2, add_zero]⟩
      smul_mem' := fun c _ ⟨h1, hA1⟩ ↦
        ⟨V.smul_mem c h1, by rw [mulVec_smul, hA1, smul_zero]⟩ }
  have hKA_B : ∀ u ∈ KA, B *ᵥ u ∈ KA := fun u ⟨huV, huA⟩ ↦
    ⟨(hInv u huV).2, by rw [mulVec_mulVec, hAB, ← mulVec_mulVec, huA, mulVec_zero]⟩
  have hBv₁ : (B ^ k) *ᵥ v₁ = 0 := by rw [hB, zero_mulVec]
  rcases exists_ne_zero_mulVec_eq_zero_of_pow_mulVec_eq_zero
      hKA_B k ⟨hv₁V, hv₁A⟩ hv₁_ne hBv₁ with
    ⟨w, ⟨hwV, hwA⟩, hw_ne, hwB⟩
  exact ⟨w, hwV, hw_ne, hwA, hwB⟩

/-- If `(A, B)` is a decomposable pair of commuting nilpotent `4 × 4` matrices over a field, then
there exist complementary nonzero `(A, B)`-invariant subspaces `V₁` and `V₂` each containing a
nonzero common kernel vector of `A` and `B`. -/
theorem exists_common_ker_of_isDecomposablePair {F : Type*} [Field F]
    {A B : Matrix (Fin 4) (Fin 4) F} (hA : A ^ 4 = 0) (hB : B ^ 4 = 0)
    (hAB : A * B = B * A) (hdec : IsDecomposablePair (A, B)) :
    ∃ V₁ V₂ : Submodule F (Fin 4 → F),
      V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧ IsCompl V₁ V₂ ∧
      (∀ v ∈ V₁, A *ᵥ v ∈ V₁ ∧ B *ᵥ v ∈ V₁) ∧
      (∀ v ∈ V₂, A *ᵥ v ∈ V₂ ∧ B *ᵥ v ∈ V₂) ∧
      (∃ w₁ ∈ V₁, w₁ ≠ 0 ∧ A *ᵥ w₁ = 0 ∧ B *ᵥ w₁ = 0) ∧
      (∃ w₂ ∈ V₂, w₂ ≠ 0 ∧ A *ᵥ w₂ = 0 ∧ B *ᵥ w₂ = 0) := by
  rcases isDecomposablePair_iff_exists_isCompl_invariant.mp hdec with
    ⟨V₁, V₂, hV₁, hV₂, hCompl, hInv₁, hInv₂⟩
  exact ⟨V₁, V₂, hV₁, hV₂, hCompl, hInv₁, hInv₂,
    exists_common_ker_mem_of_invariant hA hB hAB hV₁ hInv₁,
    exists_common_ker_mem_of_invariant hA hB hAB hV₂ hInv₂⟩

end DecomposabilityField

end Papers.arxiv_2303_15862
