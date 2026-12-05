module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jingyang Li,
   Guojian Yin, "Restoration Guarantee of Image Inpainting via Low Rank Patch Matrix
   Completion", arXiv:2309.01328 (v1), https://arxiv.org/abs/2309.01328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01328.BasisAndIncoherence

/-!
# Deterministic Exact Recovery for Patch-Based Matrix Completion

Formalization of the lifted nuclear norm equivalence and the dual-certificate exact recovery
lemma (Lemma 3.4) from Section 3.1 of `arXiv:2309.01328v1`. The noisy deterministic stability
bound (`noisy_recovery_deterministic`, Section 3.2) lives in `NoisyStability`.

## Main declarations

- `nuclearNorm_liftBlockDiag_eq_patchNuclearNormSum`: equality between the nuclear norm of the
  block-diagonal lifted matrix `liftBlockDiag φ z` and `patchNuclearNormSum φ z`.
- `isUniqueNoisefreeSolution_of_isUniqueLiftedSolution`: reduction of uniqueness for the
  patch nuclear norm minimization problem to uniqueness for the lifted nuclear norm problem.
- `unique_lifted_solution_of_dual_certificate`: dual-certificate uniqueness guarantee for the
  lifted nuclear norm problem (Lemma 3.4).

## Source correspondence

Corresponds to `template.tex`:
- Section 3 (`template.tex:439-444`): equivalence between `\label{prob:noisefree}` and
  `\label{prob:nuclear_norm_lifted}`.
- Section 3.1 (`template.tex:522-595`): Lemma 3.4 (`\label{lemma:uniqueness:general}`).
-/

namespace Papers.arxiv_2309_01328

open Finset Matrix
open scoped BigOperators

public section

noncomputable section

/-! ### 1. Block-Diagonal SVD Assembly and Lifted Nuclear Norm Equivalence -/

private def blockDiagMatrix {K : ℕ} {α : Type*} {r_k : Fin K → ℕ}
    (A_k : (k : Fin K) → Matrix α (Fin (r_k k)) ℝ) :
    Matrix (Fin K × α) (Σ k : Fin K, Fin (r_k k)) ℝ :=
  fun p q ↦ if h : p.1 = q.1 then A_k p.1 p.2 (h ▸ q.2) else 0

private lemma blockDiagMatrix_transpose_mul_self {K : ℕ} {α : Type*} [Fintype α]
    {r_k : Fin K → ℕ} (A_k : (k : Fin K) → Matrix α (Fin (r_k k)) ℝ)
    (hA : ∀ k : Fin K, (A_k k)ᵀ * A_k k = 1) :
    (blockDiagMatrix A_k)ᵀ * blockDiagMatrix A_k = 1 := by
  classical
  ext ⟨k₁, s₁⟩ ⟨k₂, s₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockDiagMatrix, Fintype.sum_prod_type]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Finset.sum_eq_single k₁]
    · simp only [↓reduceDIte]
      have hentry := congrFun (congrFun (hA k₁) s₁) s₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry ⊢
      by_cases hs : s₁ = s₂
      · subst hs; simp only [↓reduceIte] at hentry ⊢; exact hentry
      · have hne : (⟨k₁, s₁⟩ : Σ k, Fin (r_k k)) ≠ ⟨k₁, s₂⟩ :=
          fun h ↦ hs (eq_of_heq (Sigma.mk.inj h).2)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs h))] at hentry
        exact hentry
    · intro k _ hne; simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k₁))
  · have hzero : (∑ k : Fin K, ∑ i : α,
        (if h : k = k₁ then A_k k i (h ▸ s₁) else 0) *
          (if h : k = k₂ then A_k k i (h ▸ s₂) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hk1 : k = k₁
      · subst hk1; simp [hk]
      · simp [hk1]
    have hne : (⟨k₁, s₁⟩ : Σ k, Fin (r_k k)) ≠ ⟨k₂, s₂⟩ := fun h ↦ hk (Sigma.mk.inj h).1
    rw [hzero, Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]

private lemma blockDiagMatrix_mul_diagonal_mul_transpose {K : ℕ} {α β : Type*}
    {r_k : Fin K → ℕ} (U_k : (k : Fin K) → Matrix α (Fin (r_k k)) ℝ)
    (V_k : (k : Fin K) → Matrix β (Fin (r_k k)) ℝ)
    (σ_k : (k : Fin K) → Fin (r_k k) → ℝ) :
    blockDiagMatrix U_k * Matrix.diagonal (fun q : Σ k : Fin K, Fin (r_k k) ↦ σ_k q.1 q.2) *
      (blockDiagMatrix V_k)ᵀ =
    fun p q ↦ if p.1 = q.1 then
      (U_k p.1 * Matrix.diagonal (σ_k p.1) * (V_k p.1)ᵀ) p.2 q.2 else 0 := by
  classical
  have hleft (k₁ : Fin K) (i : α) (k : Fin K) (s : Fin (r_k k)) :
      (blockDiagMatrix U_k * Matrix.diagonal (fun q : Σ k : Fin K, Fin (r_k k) ↦ σ_k q.1 q.2))
        (k₁, i) ⟨k, s⟩ = if h : k₁ = k then U_k k₁ i (h ▸ s) * σ_k k s else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single s]
      · simp only [Matrix.diagonal_apply, ↓reduceIte]
        by_cases h : k₁ = k <;> simp [blockDiagMatrix, h]
      · intro s' _ hne
        have hne' : (⟨k, s'⟩ : Σ k, Fin (r_k k)) ≠ ⟨k, s⟩ :=
          fun heq ↦ hne (eq_of_heq (Sigma.mk.inj heq).2)
        simp [hne']
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro k' _ hne
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      have hne' : (⟨k', s'⟩ : Σ k, Fin (r_k k)) ≠ ⟨k, s⟩ := fun heq ↦ hne (Sigma.mk.inj heq).1
      simp [hne']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp_rw [hleft, Matrix.transpose_apply, blockDiagMatrix]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single k₁]
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq']
    · intro k _ hne
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [Ne.symm hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hk1 : k₁ = k
    · subst hk1
      rw [dite_eq_right_iff.mpr (fun h : k₂ = k₁ ↦ False.elim (hk h.symm)), mul_zero]
    · simp [hk1]

/-- The nuclear norm of the lifted block-diagonal matrix `liftBlockDiag φ z` equals the sum of
nuclear norms `patchNuclearNormSum φ z` across all `K` patch groups (`template.tex:439-444`). -/
theorem nuclearNorm_liftBlockDiag_eq_patchNuclearNormSum
    {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (z : Image N) :
    Matrix.nuclearNorm (liftBlockDiag φ z) = patchNuclearNormSum φ z := by
  classical
  let r_k : Fin K → ℕ := fun k ↦ (patchGroupMatrix φ z k).rank
  choose U_k V_k σ_k hU_k hV_k hσ_k hsvd_k using
    fun k : Fin K ↦ Matrix.exists_compactSVD_pos (patchGroupMatrix φ z k)
  have hlift : liftBlockDiag φ z =
      blockDiagMatrix U_k *
        Matrix.diagonal (fun q : Σ k : Fin K, Fin (r_k k) ↦ σ_k q.1 q.2) *
        (blockDiagMatrix V_k)ᵀ := by
    rw [blockDiagMatrix_mul_diagonal_mul_transpose U_k V_k σ_k]
    ext ⟨k₁, i⟩ ⟨k₂, j⟩
    rw [liftBlockDiag_apply]
    by_cases hk : k₁ = k₂
    · subst hk; simp [← hsvd_k k₁, patchGroupMatrix_apply]
    · simp [hk]
  rw [hlift, Matrix.nuclearNorm_of_svd (blockDiagMatrix_transpose_mul_self U_k hU_k)
    (blockDiagMatrix_transpose_mul_self V_k hV_k) (fun q ↦ (hσ_k q.1 q.2).le),
    patchNuclearNormSum_def, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc ∑ s : Fin (r_k k), σ_k k s
      = Matrix.nuclearNorm (U_k k * Matrix.diagonal (σ_k k) * (V_k k)ᵀ) :=
          (Matrix.nuclearNorm_of_svd (hU_k k) (hV_k k) (fun s ↦ (hσ_k k s).le)).symm
    _ = Matrix.nuclearNorm (patchGroupMatrix φ z k) :=
          congrArg Matrix.nuclearNorm (hsvd_k k).symm

/-- Uniqueness for the lifted nuclear norm problem (3.11) implies uniqueness for the noise-free
patch nuclear norm minimization problem (2.8) (`template.tex:439-444`). -/
theorem isUniqueNoisefreeSolution_of_isUniqueLiftedSolution
    {N K n N_p m : ℕ} {φ : PatchMap N K n N_p} {Λ : Fin m → Pixel N}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hLift : IsUniqueLiftedSolution φ Λ (liftBlockDiag φ z_star)) :
    IsUniqueNoisefreeSolution φ Λ z_star := by
  rw [isUniqueNoisefreeSolution_iff]
  intro z hobs hne
  rw [← nuclearNorm_liftBlockDiag_eq_patchNuclearNormSum φ z_star,
    ← nuclearNorm_liftBlockDiag_eq_patchNuclearNormSum φ z]
  refine (isUniqueLiftedSolution_iff φ Λ (liftBlockDiag φ z_star)).mp hLift
    (liftBlockDiag φ z) (projBCompl_liftBlockDiag hA.occurrence_pos z) ?_ ?_
  · rw [sampleOpB_def, sampleOpB_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [singleSampleOpB_def, singleSampleOpB_def,
      frobInner_liftBlockDiag_samplingBasis hA.occurrence_pos,
      frobInner_liftBlockDiag_samplingBasis hA.occurrence_pos]
    have hi : z (Λ i) = z_star (Λ i) := by simpa [obsVec_apply] using congrFun hobs i
    rw [hi]
  · intro heq
    exact hne (liftBlockDiag_injective hA.occurrence_pos heq)

/-! ### 2. Helper Identities for Frobenius Norms, Projections, and Orthogonal Subspaces -/

lemma abs_frobInner_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) : |frobInner A B| ≤ frobNorm A * frobNorm B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))
  rw [sq_abs, mul_pow, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, frobInner_eq_sum,
    ← Fintype.sum_prod_type (f := fun p : ι × κ ↦ A p.1 p.2 * B p.1 p.2),
    ← Fintype.sum_prod_type (f := fun p : ι × κ ↦ A p.1 p.2 ^ 2),
    ← Fintype.sum_prod_type (f := fun p : ι × κ ↦ B p.1 p.2 ^ 2)]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : ι × κ ↦ A p.1 p.2)
    (fun p : ι × κ ↦ B p.1 p.2)

lemma frobNorm_neg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : frobNorm (-A) = frobNorm A := by
  simp [frobNorm_def, frobInner_eq_sum]

lemma frobNorm_add_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm]
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := κ) (α := ℝ)
  exact norm_add_le A B

lemma frobNorm_le_nuclearNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) : frobNorm A ≤ Matrix.nuclearNorm A := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_eq_frobenius_norm]
  exact Matrix.frobenius_norm_le_nuclearNorm A

lemma frobNorm_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_eq_frobenius_norm]
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := κ) (α := ℝ)
  exact norm_eq_zero

lemma frobNorm_sq_add_of_frobInner_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : Matrix ι κ ℝ} (h : frobInner A B = 0) :
    frobNorm (A + B) ^ 2 = frobNorm A ^ 2 + frobNorm B ^ 2 := by
  rw [frobNorm_sq, frobNorm_sq, frobNorm_sq, frobInner_add_left, frobInner_add_right,
    frobInner_add_right, frobInner_symm B A, h]
  ring

lemma frobInner_sampleOpB_projBCompl {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (A B : LiftedMatrix K n N_p) :
    frobInner (sampleOpB φ Λ A) (projBCompl φ B) = 0 := by
  rw [sampleOpB_def, frobInner_sum_left]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← projB_singleSampleOpB, frobInner_projB_projBCompl]

lemma frobInner_distinctSampleOpB_projBCompl {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (A B : LiftedMatrix K n N_p) :
    frobInner (distinctSampleOpB φ Λ A) (projBCompl φ B) = 0 := by
  rw [← projB_distinctSampleOpB, frobInner_projB_projBCompl]

private lemma frobInner_samplingBasis_eq_zero_of_sampleOpB_eq_zero {N K n N_p m : ℕ}
    (φ : PatchMap N K n N_p) (Λ : Fin m → Pixel N) {Z : LiftedMatrix K n N_p}
    (hZ : sampleOpB φ Λ Z = 0) (i : Fin m) :
    frobInner Z (samplingBasis φ (Λ i)) = 0 := by
  have h0 : frobInner Z (sampleOpB φ Λ Z) = 0 := by rw [hZ, frobInner_zero_right]
  rw [sampleOpB_def, frobInner_sum_right] at h0
  simp only [singleSampleOpB_def, frobInner_smul_right, frobInner_symm Z (samplingBasis φ _),
    ← sq] at h0
  have hsq : frobInner (samplingBasis φ (Λ i)) Z ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)
  rw [frobInner_symm]
  exact sq_eq_zero_iff.mp hsq

lemma projBCompl_sub_eq_zero {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    {A B : LiftedMatrix K n N_p} (hA : projBCompl φ A = 0) (hB : projBCompl φ B = 0) :
    projBCompl φ (A - B) = 0 := by
  rw [projBCompl_def, projB_def] at hA hB ⊢
  simp_rw [singleSampleOpB_def, frobInner_sub_left, sub_smul, Finset.sum_sub_distrib] at hA hB ⊢
  ext p q
  have e1 := congrFun (congrFun hA p) q
  have e2 := congrFun (congrFun hB p) q
  simp only [Matrix.sub_apply, Matrix.zero_apply] at e1 e2 ⊢
  linarith only [e1, e2]

private lemma tangentProj_of_orth {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) {W : LiftedMatrix K n N_p}
    (hUW : S.Uᵀ * W = 0) (hWV : W * S.V = 0) : tangentProj S W = 0 := by
  rw [tangentProj_def]
  have h1 : S.U * S.Uᵀ * W = 0 := by rw [Matrix.mul_assoc, hUW, Matrix.mul_zero]
  have h2 : W * S.V * S.Vᵀ = 0 := by rw [hWV, Matrix.zero_mul]
  rw [h1, h2, Matrix.zero_mul, Matrix.zero_mul]; abel

private lemma U_transpose_mul_tangentProjCompl {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (Z : LiftedMatrix K n N_p) : S.Uᵀ * tangentProjCompl S Z = 0 := by
  have hU := S.U_transpose_mul_U
  rw [tangentProjCompl_def, tangentProj_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add]
  have h1 : S.Uᵀ * (S.U * S.Uᵀ * Z) = S.Uᵀ * Z := by
    calc S.Uᵀ * (S.U * S.Uᵀ * Z) = (S.Uᵀ * S.U) * S.Uᵀ * Z := by simp only [Matrix.mul_assoc]
      _ = S.Uᵀ * Z := by rw [hU, Matrix.one_mul]
  have h2 : S.Uᵀ * (S.U * S.Uᵀ * Z * S.V * S.Vᵀ) = S.Uᵀ * (Z * S.V * S.Vᵀ) := by
    calc S.Uᵀ * (S.U * S.Uᵀ * Z * S.V * S.Vᵀ)
        = (S.Uᵀ * S.U) * S.Uᵀ * Z * S.V * S.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = S.Uᵀ * (Z * S.V * S.Vᵀ) := by rw [hU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [h1, h2]; abel

private lemma tangentProjCompl_mul_V {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (Z : LiftedMatrix K n N_p) : tangentProjCompl S Z * S.V = 0 := by
  have hV := S.V_transpose_mul_V
  rw [tangentProjCompl_def, tangentProj_def, Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul]
  have h1 : Z * S.V * S.Vᵀ * S.V = Z * S.V := by
    calc Z * S.V * S.Vᵀ * S.V = Z * S.V * (S.Vᵀ * S.V) := by simp only [Matrix.mul_assoc]
      _ = Z * S.V := by rw [hV, Matrix.mul_one]
  have h2 : S.U * S.Uᵀ * Z * S.V * S.Vᵀ * S.V = S.U * S.Uᵀ * Z * S.V := by
    calc S.U * S.Uᵀ * Z * S.V * S.Vᵀ * S.V
        = S.U * S.Uᵀ * Z * S.V * (S.Vᵀ * S.V) := by simp only [Matrix.mul_assoc]
      _ = S.U * S.Uᵀ * Z * S.V := by rw [hV, Matrix.mul_one]
  rw [h1, h2]; abel

/-! ### 3. Dual-Certificate Uniqueness (Lemma 3.4) -/

lemma nuclearNorm_add_ge_of_dual_certificate {N K n N_p m : ℕ}
    {φ : PatchMap N K n N_p} {Λ : Fin m → Pixel N}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k}
    {Y Z : LiftedMatrix K n N_p}
    (hBperpZ : projBCompl φ Z = 0) (hSampZ : distinctSampleOpB φ Λ Z = 0)
    (hY1 : projB φ Y - distinctSampleOpB φ Λ Y = 0)
    (hY2 : specNorm (tangentProjCompl S Y) ≤ 1 / 2)
    (hY3 : frobNorm (S.U * S.Vᵀ - tangentProj S Y) < 1 / (2 * (N : ℝ) ^ 4)) :
    Matrix.nuclearNorm (liftBlockDiag φ z_star) +
        ((1 / 2) * Matrix.nuclearNorm (tangentProjCompl S Z) -
          (1 / (2 * (N : ℝ) ^ 4)) * frobNorm (tangentProj S Z)) ≤
      Matrix.nuclearNorm (liftBlockDiag φ z_star + Z) := by
  classical
  set H_star := liftBlockDiag φ z_star
  set Z_perp := tangentProjCompl S Z
  obtain ⟨L, R, σ_Z, hL, hR, hσ_Z, hZ_perp_svd⟩ := Matrix.exists_compactSVD_pos Z_perp
  have hUL : S.Uᵀ * L = 0 := by
    have h0 : S.Uᵀ * L * Matrix.diagonal σ_Z * Rᵀ = 0 := by
      calc S.Uᵀ * L * Matrix.diagonal σ_Z * Rᵀ
          = S.Uᵀ * (L * Matrix.diagonal σ_Z * Rᵀ) := by simp only [Matrix.mul_assoc]
        _ = S.Uᵀ * Z_perp := by rw [← hZ_perp_svd]
        _ = 0 := U_transpose_mul_tangentProjCompl S Z
    have hdiag : Matrix.diagonal σ_Z * (Rᵀ * R) * Matrix.diagonal (fun s ↦ (σ_Z s)⁻¹) = 1 := by
      rw [hR, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      ext s₁ s₂; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hs : s₁ = s₂
      · subst hs; simp [mul_inv_cancel₀ (hσ_Z s₁).ne']
      · simp [hs]
    calc S.Uᵀ * L = S.Uᵀ * L *
            (Matrix.diagonal σ_Z * (Rᵀ * R) * Matrix.diagonal (fun s ↦ (σ_Z s)⁻¹)) := by
              rw [hdiag, Matrix.mul_one]
      _ = (S.Uᵀ * L * Matrix.diagonal σ_Z * Rᵀ) * R * Matrix.diagonal (fun s ↦ (σ_Z s)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul, Matrix.zero_mul]
  have hRV : Rᵀ * S.V = 0 := by
    have h0 : L * Matrix.diagonal σ_Z * Rᵀ * S.V = 0 := by
      calc L * Matrix.diagonal σ_Z * Rᵀ * S.V
          = (L * Matrix.diagonal σ_Z * Rᵀ) * S.V := by simp only [Matrix.mul_assoc]
        _ = Z_perp * S.V := by rw [← hZ_perp_svd]
        _ = 0 := tangentProjCompl_mul_V S Z
    have hdiag : Matrix.diagonal (fun s ↦ (σ_Z s)⁻¹) * (Lᵀ * L) * Matrix.diagonal σ_Z = 1 := by
      rw [hL, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      ext s₁ s₂; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hs : s₁ = s₂
      · subst hs; simp [inv_mul_cancel₀ (hσ_Z s₁).ne']
      · simp [hs]
    calc Rᵀ * S.V = (Matrix.diagonal (fun s ↦ (σ_Z s)⁻¹) * (Lᵀ * L) * Matrix.diagonal σ_Z) *
            (Rᵀ * S.V) := by rw [hdiag, Matrix.one_mul]
      _ = Matrix.diagonal (fun s ↦ (σ_Z s)⁻¹) * Lᵀ * (L * Matrix.diagonal σ_Z * Rᵀ * S.V) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero]
  have hLRtV : (L * Rᵀ) * S.V = 0 := by rw [Matrix.mul_assoc, hRV, Matrix.mul_zero]
  have hULRt : S.Uᵀ * (L * Rᵀ) = 0 := by rw [← Matrix.mul_assoc, hUL, Matrix.zero_mul]
  let W : LiftedMatrix K n N_p := S.U * S.Vᵀ + L * Rᵀ
  have hW_mem : W ∈ Matrix.nuclearNormSubdiff H_star := by
    rw [Matrix.mem_nuclearNormSubdiff_iff_exists_witness S.U_transpose_mul_U S.V_transpose_mul_V
      (fun q ↦ S.σ_pos q.1 q.2) (liftBlockDiag_eq_U_mul_diagonal_mul_V_transpose S)]
    refine ⟨L * Rᵀ, rfl, (Matrix.isNuclearSubgradWitness_iff (U := S.U) (V := S.V)
      (W := L * Rᵀ)).mpr
      ⟨hULRt, hLRtV, Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hL hR⟩⟩
  have hsub := Matrix.mem_nuclearNormSubdiff_iff.mp hW_mem (H_star + Z)
  rw [add_sub_cancel_left, ← frobInner_eq_trace_transpose_mul] at hsub
  have hZY : frobInner Z Y = 0 := by
    have hBZ : projB φ Z = Z := by
      rw [projBCompl_def] at hBperpZ
      exact (sub_eq_zero.mp hBperpZ).symm
    have hdist : frobInner Z (distinctSampleOpB φ Λ Y) = 0 := by
      rw [← frobInner_distinctSampleOpB_symm, hSampZ, frobInner_zero_left]
    have h0 : frobInner Z (projB φ Y - distinctSampleOpB φ Λ Y) = 0 := by
      rw [hY1, frobInner_zero_right]
    rw [frobInner_sub_right, ← frobInner_projB_symm, hBZ, hdist, sub_zero] at h0
    exact h0
  have hptWY : tangentProj S (W - Y) = S.U * S.Vᵀ - tangentProj S Y := by
    rw [tangentProj_sub]
    simp only [W, tangentProj_add, tangentProj_U_mul_V_transpose,
      tangentProj_of_orth S hULRt hLRtV, add_zero]
  have hptcWY : tangentProjCompl S (W - Y) = L * Rᵀ - tangentProjCompl S Y := by
    simp only [W, tangentProjCompl_def, tangentProj_sub, tangentProj_add,
      tangentProj_U_mul_V_transpose, tangentProj_of_orth S hULRt hLRtV, add_zero]
    abel
  have hZW : frobInner W Z =
      frobInner (tangentProj S Z) (S.U * S.Vᵀ - tangentProj S Y) +
        (Matrix.nuclearNorm Z_perp - frobInner (tangentProjCompl S Y) Z_perp) := by
    have hZ_split : Z = tangentProj S Z + tangentProjCompl S Z := by
      rw [tangentProjCompl_def, add_sub_cancel]
    have hWY_split : W - Y = tangentProj S (W - Y) + tangentProjCompl S (W - Y) := by
      rw [tangentProjCompl_def, add_sub_cancel]
    calc frobInner W Z = frobInner Z W := frobInner_symm W Z
      _ = frobInner Z (W - Y) := by rw [frobInner_sub_right, hZY, sub_zero]
      _ = frobInner (tangentProj S Z + tangentProjCompl S Z)
            (tangentProj S (W - Y) + tangentProjCompl S (W - Y)) := by
            conv_lhs => rw [hZ_split, hWY_split]
      _ = frobInner (tangentProj S Z) (tangentProj S (W - Y)) +
            frobInner Z_perp (tangentProjCompl S (W - Y)) := by
            rw [frobInner_add_left, frobInner_add_right, frobInner_add_right,
              frobInner_tangentProj_tangentProjCompl S Z (W - Y),
              frobInner_symm (tangentProjCompl S Z) (tangentProj S (W - Y)),
              frobInner_tangentProj_tangentProjCompl S (W - Y) Z]
            change frobInner (tangentProj S Z) (tangentProj S (W - Y)) + 0 +
                (0 + frobInner Z_perp (tangentProjCompl S (W - Y))) = _
            ring
      _ = frobInner (tangentProj S Z) (S.U * S.Vᵀ - tangentProj S Y) +
            (Matrix.nuclearNorm Z_perp - frobInner (tangentProjCompl S Y) Z_perp) := by
            rw [hptWY, hptcWY]
            congr 1
            rw [frobInner_sub_right, frobInner_symm Z_perp (L * Rᵀ),
              frobInner_eq_trace_transpose_mul,
              Matrix.trace_transpose_mul_of_svd hL hR (fun s ↦ (hσ_Z s).le) hZ_perp_svd,
              frobInner_symm Z_perp (tangentProjCompl S Y)]
  have hb1 : -((1 / (2 * (N : ℝ) ^ 4)) * frobNorm (tangentProj S Z)) ≤
      frobInner (tangentProj S Z) (S.U * S.Vᵀ - tangentProj S Y) := by
    have habs := abs_frobInner_le (tangentProj S Z) (S.U * S.Vᵀ - tangentProj S Y)
    have hmul : frobNorm (tangentProj S Z) * frobNorm (S.U * S.Vᵀ - tangentProj S Y) ≤
        frobNorm (tangentProj S Z) * (1 / (2 * (N : ℝ) ^ 4)) :=
      mul_le_mul_of_nonneg_left hY3.le (frobNorm_nonneg _)
    linarith only [(abs_le.mp (habs.trans hmul)).1]
  have hb2 : (1 / 2) * Matrix.nuclearNorm Z_perp ≤
      Matrix.nuclearNorm Z_perp - frobInner (tangentProjCompl S Y) Z_perp := by
    rw [frobInner_eq_trace_transpose_mul]
    have habs : |((tangentProjCompl S Y)ᵀ * Z_perp).trace| ≤
        specNorm (tangentProjCompl S Y) * Matrix.nuclearNorm Z_perp := by
      rw [specNorm_def]; exact Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _
    have hmul : specNorm (tangentProjCompl S Y) * Matrix.nuclearNorm Z_perp ≤
        (1 / 2) * Matrix.nuclearNorm Z_perp :=
      mul_le_mul_of_nonneg_right hY2 (Matrix.nuclearNorm_nonneg _)
    linarith only [(abs_le.mp (habs.trans hmul)).2]
  linarith only [hsub, hZW, hb1, hb2]

private lemma frobInner_sampleOpB_self_ge {N K n N_p m : ℕ}
    (φ : PatchMap N K n N_p) (hpos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω)
    (Λ : Fin m → Pixel N) (A : LiftedMatrix K n N_p) :
    frobInner A (sampleOpB φ Λ A) ≤ frobInner (sampleOpB φ Λ A) (sampleOpB φ Λ A) := by
  classical
  let k_ω : Pixel N → ℕ := fun ω ↦ (Finset.univ.filter fun i : Fin m ↦ Λ i = ω).card
  have hL : frobInner A (sampleOpB φ Λ A) =
      ∑ ω ∈ Finset.univ.image Λ, (k_ω ω : ℝ) * frobInner A (samplingBasis φ ω) ^ 2 := by
    rw [sampleOpB_def, frobInner_sum_right]
    simp_rw [singleSampleOpB_def, frobInner_smul_right, frobInner_symm A (samplingBasis φ _), ← sq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Λ) (t := Finset.univ.image Λ)
      (fun i _ ↦ Finset.mem_image_of_mem Λ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hcongr : (∑ i ∈ Finset.univ with Λ i = ω, frobInner (samplingBasis φ (Λ i)) A ^ 2) =
        ∑ _i ∈ Finset.univ with Λ _i = ω, frobInner A (samplingBasis φ ω) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, frobInner_symm]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, frobInner_symm A]
  have hR : frobInner (sampleOpB φ Λ A) (sampleOpB φ Λ A) =
      ∑ ω ∈ Finset.univ.image Λ, (k_ω ω : ℝ) ^ 2 * frobInner A (samplingBasis φ ω) ^ 2 := by
    have hpt : ∀ i : Fin m, frobInner (samplingBasis φ (Λ i)) (sampleOpB φ Λ A) =
        (k_ω (Λ i) : ℝ) * frobInner A (samplingBasis φ (Λ i)) := by
      intro i
      rw [sampleOpB_def, frobInner_sum_right]
      have hterm : ∀ j : Fin m,
          frobInner (samplingBasis φ (Λ i)) (singleSampleOpB φ (Λ j) A) =
            if Λ j = Λ i then frobInner A (samplingBasis φ (Λ i)) else 0 := by
        intro j
        rw [singleSampleOpB_def, frobInner_smul_right]
        by_cases hj : Λ j = Λ i
        · simp [hj, frobInner_samplingBasis_self (hpos (Λ i))]
        · simp [hj, frobInner_samplingBasis_eq_zero φ (Ne.symm hj)]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    have hstep : frobInner (sampleOpB φ Λ A) (sampleOpB φ Λ A) =
        ∑ i : Fin m, (k_ω (Λ i) : ℝ) * frobInner A (samplingBasis φ (Λ i)) ^ 2 := by
      conv_lhs => rw [sampleOpB_def]
      rw [frobInner_sum_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [singleSampleOpB_def, frobInner_smul_left, ← sampleOpB_def, hpt i, frobInner_symm]
      ring
    rw [hstep, ← Finset.sum_fiberwise_of_maps_to (g := Λ) (t := Finset.univ.image Λ)
      (fun i _ ↦ Finset.mem_image_of_mem Λ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hcongr : (∑ i ∈ Finset.univ with Λ i = ω,
        (k_ω (Λ i) : ℝ) * frobInner A (samplingBasis φ (Λ i)) ^ 2) =
        ∑ _i ∈ Finset.univ with Λ _i = ω,
          (k_ω ω : ℝ) * frobInner A (samplingBasis φ ω) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hL, hR]
  refine Finset.sum_le_sum fun ω hω ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hω
  have hk_pos : 0 < k_ω (Λ i) :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hk1 : (1 : ℝ) ≤ (k_ω (Λ i) : ℝ) := by exact_mod_cast hk_pos
  have hk_sq : (k_ω (Λ i) : ℝ) ≤ (k_ω (Λ i) : ℝ) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hk_sq (sq_nonneg _)

private lemma distinctSampleOpB_eq_zero_of_sampleOpB_eq_zero {N K n N_p m : ℕ}
    (φ : PatchMap N K n N_p) (Λ : Fin m → Pixel N) {Z : LiftedMatrix K n N_p}
    (hZ : sampleOpB φ Λ Z = 0) : distinctSampleOpB φ Λ Z = 0 := by
  rw [distinctSampleOpB_def]
  refine Finset.sum_eq_zero fun ω hω ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hω
  rw [singleSampleOpB_def, frobInner_samplingBasis_eq_zero_of_sampleOpB_eq_zero φ Λ hZ i,
    zero_smul]

private lemma eq_zero_of_tangentProjCompl_le {N K n N_p m : ℕ}
    {φ : PatchMap N K n N_p} {Λ : Fin m → Pixel N}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k}
    (hpos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω)
    (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    (hCond1 : ∀ H : LiftedMatrix K n N_p,
      |frobInner H (tangentProj S (((N : ℝ) ^ 2 / (m : ℝ)) •
        sampleOpB φ Λ (tangentProj S H) - projB φ (tangentProj S H)))| ≤
        (1 / 2) * frobNorm H ^ 2)
    {Z : LiftedMatrix K n N_p}
    (hBperpZ : projBCompl φ Z = 0) (hSampZ : sampleOpB φ Λ Z = 0)
    (hRatio : frobNorm (tangentProjCompl S Z) ≤ (2 / (N : ℝ) ^ 4) * frobNorm (tangentProj S Z)) :
    Z = 0 := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_le_N2 : (m : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hm2
  set α : ℝ := (N : ℝ) ^ 2 / (m : ℝ)
  have hα_ge_one : 1 ≤ α := (one_le_div hm_pos).mpr hm_le_N2
  let T : LiftedMatrix K n N_p → LiftedMatrix K n N_p :=
    fun A ↦ α • sampleOpB φ Λ A + projBCompl φ A
  have hTZ : T Z = 0 := by simp [T, hSampZ, hBperpZ]
  set ZT := tangentProj S Z
  set ZTp := tangentProjCompl S Z
  have hZ_split : Z = ZT + ZTp := by
    change Z = tangentProj S Z + tangentProjCompl S Z
    rw [tangentProjCompl_def, add_sub_cancel]
  have hT_norm_eq : frobNorm (T ZT) = frobNorm (T ZTp) := by
    have hT_add : T ZT + T ZTp = 0 := by
      have hlin : T (ZT + ZTp) = T ZT + T ZTp := by
        simp only [T, sampleOpB_def, projBCompl_def, projB_def, singleSampleOpB_def,
          frobInner_add_left, add_smul, Finset.sum_add_distrib, smul_add]
        abel
      rw [← hlin, ← hZ_split, hTZ]
    rw [eq_neg_of_add_eq_zero_left hT_add, frobNorm_neg]
  have hLow : (1 / 2) * frobNorm ZT ^ 2 ≤ frobNorm (T ZT) ^ 2 := by
    have horth : frobInner (α • sampleOpB φ Λ ZT) (projBCompl φ ZT) = 0 := by
      rw [frobInner_smul_left, frobInner_sampleOpB_projBCompl, mul_zero]
    have hsq : frobNorm (T ZT) ^ 2 =
        α ^ 2 * frobInner (sampleOpB φ Λ ZT) (sampleOpB φ Λ ZT) +
          frobInner (projBCompl φ ZT) (projBCompl φ ZT) := by
      rw [frobNorm_sq_add_of_frobInner_eq_zero horth, frobNorm_sq, frobNorm_sq,
        frobInner_smul_left, frobInner_smul_right]; ring
    have h1 : α * frobInner ZT (sampleOpB φ Λ ZT) ≤
        α ^ 2 * frobInner (sampleOpB φ Λ ZT) (sampleOpB φ Λ ZT) := by
      have hge := frobInner_sampleOpB_self_ge φ hpos Λ ZT
      have hnonneg : 0 ≤ frobInner ZT (sampleOpB φ Λ ZT) := by
        rw [sampleOpB_def, frobInner_sum_right]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        rw [singleSampleOpB_def, frobInner_smul_right, frobInner_symm ZT (samplingBasis φ _)]
        exact mul_self_nonneg _
      have hα_sq : α ≤ α ^ 2 := by nlinarith
      exact mul_le_mul hα_sq hge hnonneg (by positivity)
    have h2' : frobNorm ZT ^ 2 - frobInner ZT (projB φ ZT) =
        frobInner (projBCompl φ ZT) (projBCompl φ ZT) := by
      have h2 : frobInner ZT (projBCompl φ ZT) = frobInner (projBCompl φ ZT) (projBCompl φ ZT) := by
        calc frobInner ZT (projBCompl φ ZT)
            = frobInner (projB φ ZT + projBCompl φ ZT) (projBCompl φ ZT) := by
              rw [projBCompl_def, add_sub_cancel]
          _ = frobInner (projB φ ZT) (projBCompl φ ZT) +
                frobInner (projBCompl φ ZT) (projBCompl φ ZT) := frobInner_add_left _ _ _
          _ = frobInner (projBCompl φ ZT) (projBCompl φ ZT) := by
              rw [frobInner_projB_projBCompl, zero_add]
      rw [← h2, projBCompl_def, frobInner_sub_right, frobNorm_sq]
    have hc1 := hCond1 ZT
    have hUU : tangentProj S ZT = ZT := tangentProj_tangentProj S Z
    change |frobInner ZT (tangentProj S (α • sampleOpB φ Λ (tangentProj S ZT) -
        projB φ (tangentProj S ZT)))| ≤ (1 / 2) * frobNorm ZT ^ 2 at hc1
    rw [hUU, ← frobInner_tangentProj_symm, hUU] at hc1
    have h4 : -((1 / 2) * frobNorm ZT ^ 2) ≤
        α * frobInner ZT (sampleOpB φ Λ ZT) - frobInner ZT (projB φ ZT) := by
      have := (abs_le.mp hc1).1
      rwa [frobInner_sub_right, frobInner_smul_right] at this
    linarith only [hsq, h1, h2', h4]
  have hHigh : frobNorm (T ZTp) ≤ (N : ℝ) ^ 2 * frobNorm ZTp := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (frobNorm_nonneg ZTp))
    have horth : frobInner (α • sampleOpB φ Λ ZTp) (projBCompl φ ZTp) = 0 := by
      rw [frobInner_smul_left, frobInner_sampleOpB_projBCompl, mul_zero]
    have hsq : frobNorm (T ZTp) ^ 2 =
        α ^ 2 * frobNorm (sampleOpB φ Λ ZTp) ^ 2 + frobNorm (projBCompl φ ZTp) ^ 2 := by
      rw [frobNorm_sq_add_of_frobInner_eq_zero horth, frobNorm_smul,
        abs_of_nonneg (by positivity : 0 ≤ α)]
      ring
    have hsamp_le : frobNorm (sampleOpB φ Λ ZTp) ≤ (m : ℝ) * frobNorm (projB φ ZTp) := by
      rw [sampleOpB_def]
      calc frobNorm (∑ i : Fin m, singleSampleOpB φ (Λ i) ZTp)
          ≤ ∑ i : Fin m, frobNorm (singleSampleOpB φ (Λ i) ZTp) := by
              rw [frobNorm_eq_frobenius_norm]; simp_rw [frobNorm_eq_frobenius_norm]
              let _ := Matrix.frobeniusNormedAddCommGroup
                (m := LiftedRow K n) (n := LiftedCol K N_p) (α := ℝ)
              exact norm_sum_le _ _
        _ ≤ ∑ _i : Fin m, frobNorm (projB φ ZTp) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [singleSampleOpB_def, frobNorm_smul, frobNorm_samplingBasis (hpos (Λ i)), mul_one]
              have hinner : frobInner ZTp (samplingBasis φ (Λ i)) =
                  frobInner (projB φ ZTp) (samplingBasis φ (Λ i)) := by
                rw [frobInner_projB_symm, projB_def, frobInner_sum_right,
                  Finset.sum_eq_single (Λ i)]
                · rw [singleSampleOpB_def, frobInner_smul_right,
                    frobInner_samplingBasis_self (hpos (Λ i)), one_mul]
                · intro β _ hne
                  rw [singleSampleOpB_def, frobInner_smul_right,
                    frobInner_samplingBasis_eq_zero φ hne.symm, zero_mul]
                · intro hm; exact False.elim (hm (Finset.mem_univ _))
              rw [hinner]
              exact (abs_frobInner_le _ _).trans
                (by rw [frobNorm_samplingBasis (hpos (Λ i)), mul_one])
        _ = (m : ℝ) * frobNorm (projB φ ZTp) := by simp
    have hsamp_sq : α ^ 2 * frobNorm (sampleOpB φ Λ ZTp) ^ 2 ≤
        (N : ℝ) ^ 4 * frobNorm (projB φ ZTp) ^ 2 := by
      have hsq' : frobNorm (sampleOpB φ Λ ZTp) ^ 2 ≤
          (m : ℝ) ^ 2 * frobNorm (projB φ ZTp) ^ 2 := by
        nlinarith [frobNorm_nonneg (sampleOpB φ Λ ZTp), frobNorm_nonneg (projB φ ZTp)]
      have hαm : α ^ 2 * (m : ℝ) ^ 2 = (N : ℝ) ^ 4 := by dsimp [α]; field_simp [hm_pos.ne']
      calc α ^ 2 * frobNorm (sampleOpB φ Λ ZTp) ^ 2
          ≤ α ^ 2 * ((m : ℝ) ^ 2 * frobNorm (projB φ ZTp) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq' (sq_nonneg α)
        _ = (N : ℝ) ^ 4 * frobNorm (projB φ ZTp) ^ 2 := by rw [← mul_assoc, hαm]
    have hN4_ge : (1 : ℝ) ≤ (N : ℝ) ^ 4 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      exact one_le_pow₀ hN1
    have hpyth := frobNorm_sq_eq_projB_add_projBCompl φ ZTp
    calc frobNorm (T ZTp) ^ 2
        = α ^ 2 * frobNorm (sampleOpB φ Λ ZTp) ^ 2 + frobNorm (projBCompl φ ZTp) ^ 2 := hsq
      _ ≤ (N : ℝ) ^ 4 * frobNorm (projB φ ZTp) ^ 2 +
            (N : ℝ) ^ 4 * frobNorm (projBCompl φ ZTp) ^ 2 := by
            nlinarith [sq_nonneg (frobNorm (projBCompl φ ZTp))]
      _ = (N : ℝ) ^ 4 * (frobNorm (projB φ ZTp) ^ 2 + frobNorm (projBCompl φ ZTp) ^ 2) := by ring
      _ = ((N : ℝ) ^ 2 * frobNorm ZTp) ^ 2 := by rw [← hpyth]; ring
  have hN2_ge_four : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hTV_chain : frobNorm (T ZT) ≤ (2 / (N : ℝ) ^ 2) * frobNorm ZT := by
    rw [hT_norm_eq]
    calc frobNorm (T ZTp) ≤ (N : ℝ) ^ 2 * frobNorm ZTp := hHigh
      _ ≤ (N : ℝ) ^ 2 * ((2 / (N : ℝ) ^ 4) * frobNorm ZT) :=
            mul_le_mul_of_nonneg_left hRatio (sq_nonneg _)
      _ = (2 / (N : ℝ) ^ 2) * frobNorm ZT := by field_simp [hN_pos.ne']
  have hTU_sq : frobNorm (T ZT) ^ 2 ≤ ((2 / (N : ℝ) ^ 2) * frobNorm ZT) ^ 2 :=
    pow_le_pow_left₀ (frobNorm_nonneg _) hTV_chain 2
  have hU_zero : frobNorm ZT = 0 := by
    have hcoeff : (2 / (N : ℝ) ^ 2) ^ 2 ≤ 1 / 4 := by
      have hle : 2 / (N : ℝ) ^ 2 ≤ 1 / 2 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hN2_ge_four])
      have h0 : 0 ≤ 2 / (N : ℝ) ^ 2 := by positivity
      nlinarith
    have hnonneg := frobNorm_nonneg ZT
    nlinarith
  have hV_zero : frobNorm ZTp = 0 := by
    have hle : frobNorm ZTp ≤ 0 := by
      calc frobNorm ZTp ≤ (2 / (N : ℝ) ^ 4) * frobNorm ZT := hRatio
        _ = 0 := by rw [hU_zero, mul_zero]
    linarith only [hle, frobNorm_nonneg ZTp]
  have hZ_zero : frobNorm Z = 0 := by
    have hpyth := frobNorm_sq_eq_tangentProj_add_tangentProjCompl S Z
    change frobNorm Z ^ 2 = frobNorm ZT ^ 2 + frobNorm ZTp ^ 2 at hpyth
    rw [hU_zero, hV_zero] at hpyth
    exact sq_eq_zero_iff.mp (by linarith only [hpyth])
  exact (frobNorm_eq_zero_iff Z).mp hZ_zero

/-- Dual-certificate uniqueness guarantee for the lifted nuclear norm minimization problem
(3.11) (Lemma 3.4, `template.tex:522-595`). -/
theorem unique_lifted_solution_of_dual_certificate
    {N K n N_p m : ℕ} {φ : PatchMap N K n N_p} {Λ : Fin m → Pixel N}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    (hCond1 : ∀ H : LiftedMatrix K n N_p,
      |frobInner H (tangentProj S (((N : ℝ) ^ 2 / (m : ℝ)) •
        sampleOpB φ Λ (tangentProj S H) - projB φ (tangentProj S H)))| ≤
        (1 / 2) * frobNorm H ^ 2)
    (hCond2 : ∃ Y : LiftedMatrix K n N_p,
      projB φ Y - distinctSampleOpB φ Λ Y = 0 ∧
      specNorm (tangentProjCompl S Y) ≤ 1 / 2 ∧
      frobNorm (S.U * S.Vᵀ - tangentProj S Y) < 1 / (2 * (N : ℝ) ^ 4)) :
    IsUniqueLiftedSolution φ Λ (liftBlockDiag φ z_star) := by
  rw [isUniqueLiftedSolution_iff]
  intro H hBperpH hSampH hHne
  set H_star := liftBlockDiag φ z_star
  set Z := H - H_star
  have hZne : Z ≠ 0 := sub_ne_zero.mpr hHne
  have hBperpZ : projBCompl φ Z = 0 :=
    projBCompl_sub_eq_zero φ hBperpH (projBCompl_liftBlockDiag hA.occurrence_pos z_star)
  have hSampZ : sampleOpB φ Λ Z = 0 := by
    have hsub : ∀ A B : LiftedMatrix K n N_p,
        sampleOpB φ Λ (A - B) = sampleOpB φ Λ A - sampleOpB φ Λ B := by
      intro A B
      simp only [sampleOpB_def, singleSampleOpB_def, frobInner_sub_left, sub_smul,
        Finset.sum_sub_distrib]
    change sampleOpB φ Λ (H - H_star) = 0
    rw [hsub, hSampH, sub_self]
  have hDistZ : distinctSampleOpB φ Λ Z = 0 :=
    distinctSampleOpB_eq_zero_of_sampleOpB_eq_zero φ Λ hSampZ
  obtain ⟨Y, hY1, hY2, hY3⟩ := hCond2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  by_cases hCase : (N : ℝ)⁻¹ ^ 4 * frobNorm (tangentProj S Z) < frobNorm (tangentProjCompl S Z)
  · have hbound := nuclearNorm_add_ge_of_dual_certificate hBperpZ hDistZ hY1 hY2 hY3
    have hfn_le := frobNorm_le_nuclearNorm (tangentProjCompl S Z)
    have hinv : (1 / 2) * ((N : ℝ)⁻¹ ^ 4 * frobNorm (tangentProj S Z)) =
        (1 / (2 * (N : ℝ) ^ 4)) * frobNorm (tangentProj S Z) := by field_simp [hN_pos.ne']
    rw [show H = H_star + Z by simp [Z]]
    linarith only [hbound, hCase, hfn_le, hinv]
  · push Not at hCase
    have hinv : (N : ℝ)⁻¹ ^ 4 ≤ 2 / (N : ℝ) ^ 4 := by
      rw [inv_pow, ← one_div]
      exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hN_pos.le 4)
    have hRatio : frobNorm (tangentProjCompl S Z) ≤
        (2 / (N : ℝ) ^ 4) * frobNorm (tangentProj S Z) :=
      hCase.trans (mul_le_mul_of_nonneg_right hinv (frobNorm_nonneg _))
    exact False.elim (hZne (eq_zero_of_tangentProjCompl_le hA.occurrence_pos hN hm1 hm2
      hCond1 hBperpZ hSampZ hRatio))

end

end

end Papers.arxiv_2309_01328
