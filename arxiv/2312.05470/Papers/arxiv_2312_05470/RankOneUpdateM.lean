/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.LinearAlgebra.Matrix.MMatrixSchur
public import Papers.arxiv_2312_05470.Algorithms
public import Papers.arxiv_2312_05470.ContractionMatrix
public import Papers.arxiv_2312_05470.OriginalRCMC
public import Papers.arxiv_2312_05470.RateConstantMatrix
public import Papers.arxiv_2312_05470.WeightedSpace
public import Papers.arxiv_2312_05470.WeightedSpectrum

/-!
# Incremental Rank-One Cholesky Update for `M^{(k)}`

Formalizes Section F (, lines 613–682) of
`supplement.tex` (`arXiv:2312.05470`):

1. **Schur-level elimination update for `Ω` and `M` (`eq:original-omega-lem-3`, `eq:M-update`)**:
   - `origElimMatrix_mul_rcmcOmega`: `E^{(k)} Ω^{(k-1)} = Ω^{(k)}` directly at the Schur level.
   - `rcmcM_insert_eq`: `M^{(k)} = E^{(k)} M^{(k-1)} (E^{(k)})^*`.
   - `rcmcM_empty_eq_one`: `M^{(0)} = I_n`.
2. **Pre-ordered `π`-Cholesky factor chain and rank-1 update (`eq:EG`, `eq:M-chol-update`)**:
   - Base `k = 0` factor `G^{(0)} = Π^{1/2}` along the pre-ordered pivot bijection `σ`
     (`rcmcMInitCholFactor_isPiCholeskyFactor`).
   - Block product `rankOneUpdateM_EG` proving `E^{(k)} G^{(k-1)} = [v | G^{(k-1)}_{TJ}]` for any
     lower-triangular `G^{(k-1)}` ordered by `j^{(k)}, j^{(k+1)}, ...`.
   - Rank-1 update formula `rankOneUpdateM_chol_eq`:
     `M^{(k)} = G^{(k-1)}_{TJ} (G^{(k-1)}_{TJ})^* + v v^*`.
   - Existence of the updated `π`-Cholesky factor `G^{(k)}`
     (`exists_piCholeskyFactor_rankOneUpdateM`, `exists_rcmcM_piCholesky_chain`) and concrete
     `Fin 3` positive witness.
-/

public section
noncomputable section
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2312_05470

private lemma diag_mul_diag_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : ι → ℝ}
    (h : ∀ i, u i * v i = 1) : Matrix.diagonal u * Matrix.diagonal v = 1 := by
  rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ u i * v i) = fun _ ↦ 1 from funext h,
    Matrix.diagonal_one]

private lemma inv_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℝ}
    (hu : ∀ i, u i ≠ 0) : (Matrix.diagonal u)⁻¹ = Matrix.diagonal (fun i ↦ (u i)⁻¹) :=
  Matrix.inv_eq_right_inv (diag_mul_diag_eq_one fun i ↦ mul_inv_cancel₀ (hu i))

/-! ### 1. Schur-Level Elimination Update for `Ω` and `M` (`eq:M-update`) -/

section SchurMUpdate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Contraction operator identity `Ω^{(k)} K = [0 | D^{(k)}]` directly at the Schur-complement
level. -/
theorem rcmcOmega_mul_K_apply (K : Matrix ι ι ℝ) (S : Finset ι) (hS : IsUnit K⟦S, S⟧)
    (r : (Sᶜ : Finset ι)) (c : ι) :
    (rcmcOmega K S * K) r c =
      if hc : c ∈ S then 0 else schurComplement K S r ⟨c, Finset.mem_compl.mpr hc⟩ := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (Matrix.finsetComplEquiv S), Fintype.sum_sum_type]
  have hS_sum : (∑ x : S, rcmcOmega K S r (Matrix.finsetComplEquiv S (Sum.inl x)) *
      K (Matrix.finsetComplEquiv S (Sum.inl x)) c) =
      -((K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ * K.submatrix (Subtype.val : S → ι) (fun _ : Fin 1 ↦ c)) r 0) := by
    have h_in (x : S) : rcmcOmega K S r x.1 = -(K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) r x := by
      simp [rcmcOmega_apply, x.2]
    change (∑ x : S, rcmcOmega K S r x.1 * K x.1 c) = _
    simp only [h_in, neg_mul, Finset.sum_neg_distrib]
    congr 1
  have hT_sum : (∑ x : (Sᶜ : Finset ι), rcmcOmega K S r (Matrix.finsetComplEquiv S (Sum.inr x)) *
      K (Matrix.finsetComplEquiv S (Sum.inr x)) c) = K r.1 c := by
    change (∑ x : (Sᶜ : Finset ι), rcmcOmega K S r x.1 * K x.1 c) = _
    rw [Finset.sum_eq_single r]
    · simp [rcmcOmega_apply, Finset.mem_compl.mp r.2]
    · intro x _ hxr
      have hne : r.1 ≠ x.1 := fun h ↦ hxr (Subtype.ext h.symm)
      simp [rcmcOmega_apply, Finset.mem_compl.mp x.2, hne]
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  rw [hS_sum, hT_sum]
  by_cases hc : c ∈ S
  · rw [dite_eq_left hc]
    have hmul : (K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ * K.submatrix (Subtype.val : S → ι) (fun _ : Fin 1 ↦ c)) r
        0 = K r.1 c := by
      have hK_col : K.submatrix (Subtype.val : S → ι) (fun _ : Fin 1 ↦ c) =
          K⟦S, S⟧.submatrix id (fun _ : Fin 1 ↦ ⟨c, hc⟩) := rfl
      rw [Matrix.mul_assoc, hK_col]
      change (K⟦Sᶜ, S⟧ * ((K⟦S, S⟧⁻¹ * K⟦S, S⟧).submatrix id (fun _ : Fin 1 ↦ ⟨c, hc⟩))) r 0 =
        K r.1 c
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS), Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨c, hc⟩
        (fun x _ hx ↦ by simp [Matrix.submatrix_apply, hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Matrix.submatrix_apply]
      change K r.1 c * (1 : Matrix S S ℝ) ⟨c, hc⟩ ⟨c, hc⟩ = K r.1 c
      simp
    rw [hmul, neg_add_cancel]
  · rw [dite_eq_right hc, schurComplement_def, Matrix.finsetSchurComplement_apply,
      neg_add_eq_sub]
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]

/-- **Schur-level elimination identity (`eq:original-omega-lem-3`)**:
`origElimMatrix S (schurComplement K S) j * rcmcOmega K S = rcmcOmega K (insert j.1 S)`. -/
theorem origElimMatrix_mul_rcmcOmega (K : Matrix ι ι ℝ) {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    (j : (Sᶜ : Finset ι)) (hpiv : schurComplement K S j j ≠ 0) :
    origElimMatrix S (schurComplement K S) j * rcmcOmega K S = rcmcOmega K (insert j.1 S) := by
  let E := origElimMatrix S (schurComplement K S) j
  let Ω := rcmcOmega K S
  let S' := insert j.1 S
  have hS' : IsUnit K⟦S', S'⟧ := isUnit_subblock_insert_of_pivot_ne_zero hS j.2 hpiv
  have hET : (E * Ω).submatrix id (Subtype.val : (S'ᶜ : Finset ι) → ι) = 1 := by
    ext r c
    rw [Matrix.submatrix_apply, id_eq, origElimMatrix_mul_apply]
    have hcS : c.1 ∉ S := fun h ↦ Finset.mem_compl.mp c.2 (Finset.mem_insert_of_mem h)
    have hcj : c.1 ≠ j.1 := fun h ↦ Finset.mem_compl.mp c.2 (h ▸ Finset.mem_insert_self j.1 S)
    simp only [Ω, rcmcOmega_apply, hcS, ↓reduceDIte, complInsertIncl_val, hcj.symm, ↓reduceIte,
      mul_zero, sub_zero]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, show r.1 ≠ c.1 from fun h ↦ hrc (Subtype.ext h)]
  have hEK : ∀ (r : (S'ᶜ : Finset ι)) (c : S'), ((E * Ω) * K) r c.1 = 0 := fun r c ↦ by
    rw [Matrix.mul_assoc, origElimMatrix_mul_apply, rcmcOmega_mul_K_apply K S hS _ c.1,
      rcmcOmega_mul_K_apply K S hS j c.1]
    rcases Finset.mem_insert.mp c.2 with hcj | hcS
    · have hjS : c.1 ∉ S := fun h ↦ Finset.mem_compl.mp j.2 (hcj ▸ h)
      simp only [hjS, ↓reduceDIte]
      have hce : (⟨c.1, Finset.mem_compl.mpr hjS⟩ : (Sᶜ : Finset ι)) = j := Subtype.ext hcj
      rw [hce, div_mul_cancel₀ _ hpiv, sub_self]
    · simp only [hcS, ↓reduceDIte, mul_zero, sub_self]
  have hES : (E * Ω).submatrix id (Subtype.val : S' → ι) = -(K⟦S'ᶜ, S'⟧ * K⟦S', S'⟧⁻¹) := by
    have hzero : (E * Ω).submatrix id (Subtype.val : S' → ι) * K⟦S', S'⟧ + K⟦S'ᶜ, S'⟧ = 0 := by
      ext r c; rw [Matrix.zero_apply, ← hEK r c, Matrix.add_apply]
      conv_rhs => rw [Matrix.mul_apply, ← Equiv.sum_comp (Matrix.finsetComplEquiv S'),
        Fintype.sum_sum_type]
      have hS_blk : ((E * Ω).submatrix id (Subtype.val : S' → ι) * K⟦S', S'⟧) r c =
          ∑ a₁ : S', (E * Ω) r (Matrix.finsetComplEquiv S' (Sum.inl a₁)) *
            K (Matrix.finsetComplEquiv S' (Sum.inl a₁)) c.1 := rfl
      have hT_blk : ∑ a₂ : (S'ᶜ : Finset ι), (E * Ω) r (Matrix.finsetComplEquiv S' (Sum.inr a₂)) *
          K (Matrix.finsetComplEquiv S' (Sum.inr a₂)) c.1 = K⟦S'ᶜ, S'⟧ r c := by
        have heq : ∑ a₂ : (S'ᶜ : Finset ι), (E * Ω) r (Matrix.finsetComplEquiv S' (Sum.inr a₂)) *
            K (Matrix.finsetComplEquiv S' (Sum.inr a₂)) c.1 =
            ((E * Ω).submatrix id (Subtype.val : (S'ᶜ : Finset ι) → ι) * K⟦S'ᶜ, S'⟧) r c := rfl
        rw [heq, hET, Matrix.one_mul]
      rw [hS_blk, hT_blk]
    have hmul := congrArg (· * K⟦S', S'⟧⁻¹) hzero
    rw [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS'), Matrix.mul_one] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  ext r c; rw [rcmcOmega_apply]; by_cases hc : c ∈ S'
  · rw [dite_eq_left hc]; exact congrFun (congrFun hES r) ⟨c, hc⟩
  · rw [dite_eq_right hc]
    have hT := congrFun (congrFun hET r) ⟨c, Finset.mem_compl.mpr hc⟩
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hT; rw [hT]
    by_cases hrc : r.1 = c
    · simp [show r = ⟨c, Finset.mem_compl.mpr hc⟩ from Subtype.ext hrc]
    · simp [show r ≠ ⟨c, Finset.mem_compl.mpr hc⟩ from fun h ↦ hrc (congrArg Subtype.val h), hrc]

/-- **Slow-block update identity (`eq:M-update`, `supplement.tex:642-648`)**:
`M^{(k)} = E^{(k)} M^{(k-1)} (E^{(k)})^*`. -/
theorem rcmcM_insert_eq {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) (j : (Sᶜ : Finset ι))
    (hpiv : schurComplement K S j j ≠ 0) :
    rcmcM K (insert j.1 S) =
      origElimMatrix S (schurComplement K S) j * rcmcM K S *
        piAdjoint (π ∘ Subtype.val) (π ∘ Subtype.val)
          (origElimMatrix S (schurComplement K S) j) := by
  have hπT : ∀ x : (Sᶜ : Finset ι), (π ∘ Subtype.val) x ≠ 0 := fun x ↦ hK.pi_ne_zero x.1
  rw [rcmcM_eq_rcmcOmega_mul_piAdjoint hK.pi_ne_zero hK.isPiSelfAdjoint (insert j.1 S),
    ← origElimMatrix_mul_rcmcOmega K hS j hpiv,
    piAdjoint_mul (π ∘ Subtype.val) hπT π (origElimMatrix S (schurComplement K S) j)
      (rcmcOmega K S),
    ← Matrix.mul_assoc,
    Matrix.mul_assoc (origElimMatrix S (schurComplement K S) j) (rcmcOmega K S),
    ← rcmcM_eq_rcmcOmega_mul_piAdjoint hK.pi_ne_zero hK.isPiSelfAdjoint S]

/-- At `S = ∅`, `rcmcM K ∅ = 1` (`supplement.tex:637`). -/
@[simp] theorem rcmcM_empty_eq_one (K : Matrix ι ι ℝ) : rcmcM K ∅ = 1 := by
  rw [rcmcM_def]; ext r c; simp [Matrix.mul_apply]

end SchurMUpdate

/-! ### 2. Pivot Prefix Sets, Ordered Tail Equivalences, and Base Factor `G^{(0)}` -/

section OrderedTailAndBase
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Prefix pivot set `S^{(k)} = {σ 0, …, σ (k - 1)}` along a full pivot bijection
`σ : Fin (Fintype.card ι) ≃ ι`. -/
def prefixSet (σ : Fin (Fintype.card ι) ≃ ι) (k : ℕ) : Finset ι :=
  (Finset.univ.filter fun m : Fin (Fintype.card ι) ↦ m.1 < k).image σ

theorem prefixSet_def (σ : Fin (Fintype.card ι) ≃ ι) (k : ℕ) :
    prefixSet σ k = (Finset.univ.filter fun m : Fin (Fintype.card ι) ↦ m.1 < k).image σ := by
  rfl

@[simp] theorem prefixSet_zero (σ : Fin (Fintype.card ι) ≃ ι) : prefixSet σ 0 = ∅ := by
  ext x; simp [prefixSet_def]

theorem mem_prefixSet_iff (σ : Fin (Fintype.card ι) ≃ ι) (k : ℕ) (x : ι) :
    x ∈ prefixSet σ k ↔ (σ.symm x).1 < k := by
  simp only [prefixSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨m, hm, hmx⟩ ↦ by subst hmx; simpa using hm,
    fun hx ↦ ⟨σ.symm x, hx, σ.apply_symm_apply x⟩⟩

theorem prefixSet_succ (σ : Fin (Fintype.card ι) ≃ ι) {k : ℕ} (hk : k + 1 ≤ Fintype.card ι) :
    prefixSet σ (k + 1) = insert (σ ⟨k, hk⟩) (prefixSet σ k) := by
  ext x; simp only [mem_prefixSet_iff, Finset.mem_insert]
  constructor
  · intro hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact Or.inr h
    · left; exact (σ.symm.injective (Fin.ext (by simp [h]))).symm
  · rintro (rfl | h); · simp
    · exact Nat.lt_succ_of_lt h

theorem prefixSet_eq_prefixPivotSet (σ : Fin (Fintype.card ι) ≃ ι) {k r : ℕ} (hkr : k ≤ r)
    (hr : r ≤ Fintype.card ι) :
    prefixSet σ k = prefixPivotSet (fun t : Fin r ↦ σ ⟨t.1, t.2.trans_le hr⟩) k := by
  ext x; simp only [mem_prefixSet_iff, prefixPivotSet_def, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun hx ↦ ⟨⟨(σ.symm x).1, hx.trans_le hkr⟩, hx, by simp⟩, fun ⟨t, ht, htx⟩ ↦ ?_⟩
  subst htx; simpa using ht

/-- Ordered tail bijection `Fin (n - k) ≃ ↥((prefixSet σ k)ᶜ)` enumerating
`j^{(k+1)}, j^{(k+2)}, …` (`supplement.tex:635`). -/
def tailEquiv (σ : Fin (Fintype.card ι) ≃ ι) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Fin (Fintype.card ι - k) ≃ ↥((prefixSet σ k)ᶜ : Finset ι) where
  toFun t := ⟨σ ⟨k + t.1, by omega⟩, Finset.mem_compl.mpr ((mem_prefixSet_iff σ k _).not.mpr
    (by simp))⟩
  invFun y := ⟨(σ.symm y.1).1 - k, by
    have hk_le : k ≤ (σ.symm y.1).1 :=
      not_lt.mp ((mem_prefixSet_iff σ k y.1).not.mp (Finset.mem_compl.mp y.2))
    have hlt := (σ.symm y.1).2; omega⟩
  left_inv t := Fin.ext (by simp)
  right_inv y := by
    have hk_le : k ≤ (σ.symm y.1).1 :=
      not_lt.mp ((mem_prefixSet_iff σ k y.1).not.mp (Finset.mem_compl.mp y.2))
    apply Subtype.ext; change σ ⟨k + ((σ.symm y.1).1 - k), _⟩ = y.1
    have hfin : (⟨k + ((σ.symm y.1).1 - k), by omega⟩ : Fin (Fintype.card ι)) = σ.symm y.1 :=
      Fin.ext (by dsimp; omega)
    rw [hfin, σ.apply_symm_apply]

@[simp] theorem tailEquiv_val (σ : Fin (Fintype.card ι) ≃ ι) {k : ℕ} (hk : k ≤ Fintype.card ι)
    (t : Fin (Fintype.card ι - k)) : (tailEquiv σ hk t : ι) = σ ⟨k + t.1, by omega⟩ := by
  rfl

/-- Initial `π`-Cholesky factor `G^{(0)} = Π^{1/2}` (reindexed along `tailEquiv σ 0`)
for `M^{(0)} = I_n` (`supplement.tex:637`). -/
def rcmcMInitCholFactor (π : ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι) :
    Matrix (Fin (Fintype.card ι - 0)) (Fin (Fintype.card ι - 0)) ℝ :=
  Matrix.diagonal fun a ↦ Real.sqrt (π ((tailEquiv σ (Nat.zero_le _) a).1))

theorem rcmcMInitCholFactor_isLowerTriangular (π : ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι) :
    (rcmcMInitCholFactor π σ).IsLowerTriangular := fun _ _ hab ↦
  Matrix.diagonal_apply_ne _ (ne_of_lt hab)

/-- Base `k = 0` correctness (`supplement.tex:637`): `G^{(0)} = Π^{1/2}` is a `π`-Cholesky
factor of `M^{(0)} = I_n` with strictly positive diagonal entries when `0 < π`. -/
theorem rcmcMInitCholFactor_isPiCholeskyFactor (K : Matrix ι ι ℝ) {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (σ : Fin (Fintype.card ι) ≃ ι) :
    IsPiCholeskyFactor (π ∘ Subtype.val) (rcmcM K (prefixSet σ 0))
        (tailEquiv σ (Nat.zero_le _)) (rcmcMInitCholFactor π σ) ∧
      ∀ a : Fin (Fintype.card ι - 0), 0 < rcmcMInitCholFactor π σ a a := by
  rw [isPiCholeskyFactor_def]
  have hM0 : (rcmcM K (prefixSet σ 0)).submatrix (tailEquiv σ (Nat.zero_le _))
      (tailEquiv σ (Nat.zero_le _)) = 1 := by
    have heq (S : Finset ι) (hS : S = ∅) (x y : (Sᶜ : Finset ι)) :
        rcmcM K S x y = (1 : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) x y := by
      subst hS; rw [rcmcM_empty_eq_one]
    ext r c; rw [Matrix.submatrix_apply, heq (prefixSet σ 0) (prefixSet_zero σ)]
    by_cases hrc : r = c <;> simp [hrc, Matrix.one_apply]
  refine ⟨⟨rcmcMInitCholFactor_isLowerTriangular π σ, fun a ↦ by
      dsimp only [rcmcMInitCholFactor]; simp only [Matrix.diagonal_apply_eq]
      exact Real.sqrt_nonneg _, ?_⟩,
    fun a ↦ by
      dsimp only [rcmcMInitCholFactor]; simp only [Matrix.diagonal_apply_eq]
      exact Real.sqrt_pos.mpr (hπ _)⟩
  rw [hM0]
  ext r c
  simp only [rcmcMInitCholFactor, Matrix.mul_apply, Matrix.diagonal_apply, piAdjoint_apply,
    Function.comp_apply, one_mul, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases hrc : r = c
  · subst hrc
    rw [Finset.sum_eq_single r (fun x _ hx ↦ by simp [hx.symm])
      (fun h ↦ absurd (Finset.mem_univ r) h)]
    simp only [↓reduceIte, Matrix.one_apply_eq]
    have hp := (hπ (tailEquiv σ (Nat.zero_le _) r).1)
    rw [← mul_assoc, Real.mul_self_sqrt hp.le, mul_inv_cancel₀ hp.ne']
  · rw [Matrix.one_apply_ne hrc]; apply Finset.sum_eq_zero; intro x _
    by_cases hrx : r = x
    · subst hrx; simp [Ne.symm hrc]
    · simp [hrx]

end OrderedTailAndBase

/-! ### 3. Block Factorization `eq:EG` and Rank-One Cholesky Update `eq:M-chol-update` -/

section RankOneUpdate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reindexed elimination matrix `E^{(k)} ∈ ℝ^{(n - k) × (n - (k - 1))}` along the ordered
tail bases `tailEquiv σ (k + 1)` and `tailEquiv σ k`. -/
def elimMatOrd (K : Matrix ι ι ℝ) (σ : Fin (Fintype.card ι) ≃ ι) {k : ℕ}
    (hk1 : k + 1 ≤ Fintype.card ι) :
    Matrix (Fin (Fintype.card ι - (k + 1))) (Fin (Fintype.card ι - k)) ℝ :=
  let hk : k ≤ Fintype.card ι := Nat.le_of_succ_le hk1
  let S := prefixSet σ k
  let j : (Sᶜ : Finset ι) := tailEquiv σ hk ⟨0, Nat.sub_pos_of_lt hk1⟩
  let hS_eq : prefixSet σ (k + 1) = insert j.1 S := prefixSet_succ σ hk1
  (origElimMatrix S (schurComplement K S) j).submatrix
    (complCast hS_eq ∘ tailEquiv σ hk1) (tailEquiv σ hk)

/-- Rank-one update column vector `v ∈ ℝ^{n - (k + 1)}` defined by
`v_r = G_{r+1, 0} - (D_{r+1, j} / D_{j, j}) * G_{0, 0}` (`supplement.tex:669`). -/
def rankOneUpdateVec (K : Matrix ι ι ℝ) (σ : Fin (Fintype.card ι) ≃ ι) {k : ℕ}
    (hk1 : k + 1 ≤ Fintype.card ι)
    (G_prev : Matrix (Fin (Fintype.card ι - k)) (Fin (Fintype.card ι - k)) ℝ) :
    Fin (Fintype.card ι - (k + 1)) → ℝ :=
  let hk : k ≤ Fintype.card ι := Nat.le_of_succ_le hk1
  let S := prefixSet σ k
  let D := schurComplement K S
  let j : (Sᶜ : Finset ι) := tailEquiv σ hk ⟨0, Nat.sub_pos_of_lt hk1⟩
  fun r ↦
    G_prev ⟨r.1 + 1, by omega⟩ ⟨0, Nat.sub_pos_of_lt hk1⟩ -
      (D (tailEquiv σ hk ⟨r.1 + 1, by omega⟩) j / D j j) *
        G_prev ⟨0, Nat.sub_pos_of_lt hk1⟩ ⟨0, Nat.sub_pos_of_lt hk1⟩

/-- Trailing square submatrix `G^{(k-1)}_{TJ}` of `G^{(k-1)}` (`supplement.tex:659`). -/
def tailSubblockG {n k : ℕ} (hk1 : k + 1 ≤ n)
    (G_prev : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    Matrix (Fin (n - (k + 1))) (Fin (n - (k + 1))) ℝ :=
  Matrix.of fun r c ↦ G_prev ⟨r.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩

theorem tailSubblockG_isLowerTriangular {n k : ℕ} {hk1 : k + 1 ≤ n}
    {G_prev : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hLT : G_prev.IsLowerTriangular) :
    (tailSubblockG hk1 G_prev).IsLowerTriangular := fun r c hrc ↦ by
  change G_prev ⟨r.1 + 1, _⟩ ⟨c.1 + 1, _⟩ = 0
  exact hLT (show (⟨r.1 + 1, by omega⟩ : Fin (n - k)) < ⟨c.1 + 1, by omega⟩ from
    Nat.succ_lt_succ hrc)

/-- **Block product formula (`eq:EG`, `supplement.tex:652-670`)**:
when `G^{(k-1)}` is lower triangular along `j^{(k)}, j^{(k+1)}, …`, its first row vanishes on
columns `c ≥ 1` (`G_{0, c} = 0`), so `E^{(k)} G^{(k-1)} = [v | G^{(k-1)}_{TJ}]`. -/
theorem rankOneUpdateM_EG (K : Matrix ι ι ℝ) (σ : Fin (Fintype.card ι) ≃ ι) {k : ℕ}
    (hk1 : k + 1 ≤ Fintype.card ι)
    {G_prev : Matrix (Fin (Fintype.card ι - k)) (Fin (Fintype.card ι - k)) ℝ}
    (hLT : G_prev.IsLowerTriangular) :
    (∀ r : Fin (Fintype.card ι - (k + 1)),
      (elimMatOrd K σ hk1 * G_prev) r ⟨0, Nat.sub_pos_of_lt hk1⟩ =
        rankOneUpdateVec K σ hk1 G_prev r) ∧
      ∀ (r c : Fin (Fintype.card ι - (k + 1))),
        (elimMatOrd K σ hk1 * G_prev) r ⟨c.1 + 1, by omega⟩ =
          tailSubblockG hk1 G_prev r c := by
  let hk : k ≤ Fintype.card ι := Nat.le_of_succ_le hk1
  let S := prefixSet σ k
  let D := schurComplement K S
  let j : (Sᶜ : Finset ι) := tailEquiv σ hk ⟨0, Nat.sub_pos_of_lt hk1⟩
  let hS_eq : prefixSet σ (k + 1) = insert j.1 S := prefixSet_succ σ hk1
  have hincl (r : Fin (Fintype.card ι - (k + 1))) :
      complInsertIncl S j (complCast hS_eq (tailEquiv σ hk1 r)) =
        tailEquiv σ hk ⟨r.1 + 1, by omega⟩ := Subtype.ext <| by
    simp only [complInsertIncl_val, complCast_val, tailEquiv_val]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hE_apply (r : Fin (Fintype.card ι - (k + 1))) (m : Fin (Fintype.card ι - k)) :
      elimMatOrd K σ hk1 r m =
        if m = ⟨0, Nat.sub_pos_of_lt hk1⟩ then
          -(D (tailEquiv σ hk ⟨r.1 + 1, by omega⟩) j / D j j)
        else if m = ⟨r.1 + 1, by omega⟩ then 1 else 0 := by
    change origElimMatrix S D j (complCast hS_eq (tailEquiv σ hk1 r)) (tailEquiv σ hk m) = _
    rw [origElimMatrix_apply, hincl r]
    by_cases hm0 : m = ⟨0, Nat.sub_pos_of_lt hk1⟩
    · subst hm0; simp [j]
    · have hmj : tailEquiv σ hk m ≠ j := fun h ↦ hm0 ((tailEquiv σ hk).injective h)
      have hm_eq : (tailEquiv σ hk ⟨r.1 + 1, by omega⟩ = tailEquiv σ hk m) ↔
          m = ⟨r.1 + 1, by omega⟩ :=
        ⟨fun h ↦ ((tailEquiv σ hk).injective h).symm, fun h ↦ h ▸ rfl⟩
      simp [hm0, hmj, hm_eq]
  have hmul_row (r : Fin (Fintype.card ι - (k + 1))) (col : Fin (Fintype.card ι - k)) :
      (elimMatOrd K σ hk1 * G_prev) r col =
        G_prev ⟨r.1 + 1, by omega⟩ col -
          (D (tailEquiv σ hk ⟨r.1 + 1, by omega⟩) j / D j j) *
            G_prev ⟨0, Nat.sub_pos_of_lt hk1⟩ col := by
    let idx0 : Fin (Fintype.card ι - k) := ⟨0, Nat.sub_pos_of_lt hk1⟩
    let idxR : Fin (Fintype.card ι - k) := ⟨r.1 + 1, by omega⟩
    have hne : idxR ≠ idx0 := by simp [idx0, idxR, Fin.ext_iff]
    rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0),
      ← Finset.add_sum_erase (Finset.univ.erase idx0) _
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ idxR⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase idx0).erase idxR,
        elimMatOrd K σ hk1 r x * G_prev x col = 0 := Finset.sum_eq_zero fun x hx ↦ by
      have hxR : x ≠ ⟨r.1 + 1, by omega⟩ := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ ⟨0, Nat.sub_pos_of_lt hk1⟩ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hE_apply, hx0, hxR]
    rw [hrest, add_zero, hE_apply r idx0, hE_apply r idxR]
    simp [idx0, idxR, hne]
    ring
  refine ⟨fun r ↦ hmul_row r ⟨0, Nat.sub_pos_of_lt hk1⟩, fun r c ↦ ?_⟩
  rw [hmul_row r ⟨c.1 + 1, by omega⟩,
    hLT (show (⟨0, Nat.sub_pos_of_lt hk1⟩ : Fin (Fintype.card ι - k)) < ⟨c.1 + 1, by omega⟩ from
      Nat.zero_lt_succ c.1),
    mul_zero, sub_zero]; rfl

/-- **Rank-one Cholesky outer-product update identity (`eq:M-chol-update`,
`supplement.tex:674-680`)**:
`M^{(k)}_{ord} = G^{(k-1)}_{TJ} (G^{(k-1)}_{TJ})^* + v v^*`. -/
theorem rankOneUpdateM_chol_eq {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (σ : Fin (Fintype.card ι) ≃ ι) {k : ℕ} (hk1 : k + 1 ≤ Fintype.card ι)
    (hS : IsUnit K⟦prefixSet σ k, prefixSet σ k⟧)
    (hpiv : schurComplement K (prefixSet σ k)
      (tailEquiv σ (Nat.le_of_succ_le hk1) ⟨0, Nat.sub_pos_of_lt hk1⟩)
      (tailEquiv σ (Nat.le_of_succ_le hk1) ⟨0, Nat.sub_pos_of_lt hk1⟩) ≠ 0)
    {G_prev : Matrix (Fin (Fintype.card ι - k)) (Fin (Fintype.card ι - k)) ℝ}
    (hG : IsPiCholeskyFactor (π ∘ Subtype.val) (rcmcM K (prefixSet σ k))
      (tailEquiv σ (Nat.le_of_succ_le hk1)) G_prev) :
    let e_next := tailEquiv σ hk1
    let π_next : Fin (Fintype.card ι - (k + 1)) → ℝ := (π ∘ Subtype.val) ∘ e_next
    let G_TJ := tailSubblockG hk1 G_prev
    let vMat : Matrix (Fin (Fintype.card ι - (k + 1))) (Fin 1) ℝ :=
      Matrix.of fun r _ ↦ rankOneUpdateVec K σ hk1 G_prev r
    (rcmcM K (prefixSet σ (k + 1))).submatrix e_next e_next =
      G_TJ * piAdjoint π_next (fun _ ↦ 1) G_TJ +
        vMat * piAdjoint π_next (fun _ : Fin 1 ↦ 1) vMat := by
  intro e_next π_next G_TJ vMat
  let hk : k ≤ Fintype.card ι := Nat.le_of_succ_le hk1
  let e_prev := tailEquiv σ hk
  let S := prefixSet σ k
  let j : (Sᶜ : Finset ι) := e_prev ⟨0, Nat.sub_pos_of_lt hk1⟩
  let hS_eq : prefixSet σ (k + 1) = insert j.1 S := prefixSet_succ σ hk1
  let π_prev : Fin (Fintype.card ι - k) → ℝ := (π ∘ Subtype.val) ∘ e_prev
  have hπ_prev : ∀ x, π_prev x ≠ 0 := fun x ↦ hK.pi_ne_zero _
  have hπ_next : ∀ x, π_next x ≠ 0 := fun x ↦ hK.pi_ne_zero _
  obtain ⟨hG_lt, _, hG_prod⟩ := (isPiCholeskyFactor_def _ _ _ _).mp hG
  have hM_up := rcmcM_insert_eq hK hS j hpiv
  have hM_sub : (rcmcM K (prefixSet σ (k + 1))).submatrix e_next e_next =
      (rcmcM K (insert j.1 S)).submatrix (complCast hS_eq ∘ e_next) (complCast hS_eq ∘ e_next) := by
    have hcongr (S₁ S₂ : Finset ι) (h : S₁ = S₂)
        (e : Fin (Fintype.card ι - (k + 1)) → (S₁ᶜ : Finset ι)) :
        (rcmcM K S₁).submatrix e e =
          (rcmcM K S₂).submatrix (complCast h ∘ e) (complCast h ∘ e) := by
      subst h; ext r c; simp only [Matrix.submatrix_apply, Function.comp_apply]
      congr 1 <;> exact Subtype.ext (complCast_val rfl _).symm
    exact hcongr _ _ hS_eq e_next
  rw [hM_sub, hM_up]
  have hE_ord : (origElimMatrix S (schurComplement K S) j * rcmcM K S *
      piAdjoint (π ∘ Subtype.val) (π ∘ Subtype.val)
        (origElimMatrix S (schurComplement K S) j)).submatrix
        (complCast hS_eq ∘ e_next) (complCast hS_eq ∘ e_next) =
      elimMatOrd K σ hk1 * (G_prev * piAdjoint π_prev (fun _ ↦ 1) G_prev) *
        piAdjoint π_next π_prev (elimMatOrd K σ hk1) := by
    rw [hG_prod]
    have hπ_eq : (π ∘ Subtype.val) ∘ (complCast hS_eq ∘ e_next) = π_next :=
      funext fun x ↦ by simp [π_next, complCast_val]
    have hπ_prev_eq : (π ∘ Subtype.val) ∘ ⇑e_prev = π_prev := rfl
    change (origElimMatrix S (schurComplement K S) j * rcmcM K S *
        piAdjoint (π ∘ Subtype.val) (π ∘ Subtype.val)
          (origElimMatrix S (schurComplement K S) j)).submatrix
          (complCast hS_eq ∘ e_next) (complCast hS_eq ∘ e_next) =
      ((origElimMatrix S (schurComplement K S) j).submatrix (complCast hS_eq ∘ e_next) e_prev *
        (rcmcM K S).submatrix e_prev e_prev) *
        piAdjoint π_next π_prev
          ((origElimMatrix S (schurComplement K S) j).submatrix (complCast hS_eq ∘ e_next) e_prev)
    rw [← hπ_eq, ← hπ_prev_eq, ← piAdjoint_submatrix, ← Matrix.submatrix_mul_equiv _ _ _ e_prev _,
      ← Matrix.submatrix_mul_equiv _ _ _ e_prev _]
  rw [hE_ord]
  have hEG_prod : elimMatOrd K σ hk1 * (G_prev * piAdjoint π_prev (fun _ ↦ 1) G_prev) *
      piAdjoint π_next π_prev (elimMatOrd K σ hk1) =
      (elimMatOrd K σ hk1 * G_prev) *
        piAdjoint π_next (fun _ ↦ 1) (elimMatOrd K σ hk1 * G_prev) := by
    rw [piAdjoint_mul π_next hπ_prev (fun _ ↦ 1) (elimMatOrd K σ hk1) G_prev]
    simp only [Matrix.mul_assoc]
  rw [hEG_prod]
  obtain ⟨hv_col, hGTJ_cols⟩ := rankOneUpdateM_EG K σ hk1 hG_lt
  let eqv : (Fin 1 ⊕ Fin (Fintype.card ι - (k + 1))) ≃ Fin (Fintype.card ι - k) :=
    { toFun := fun | .inl _ => ⟨0, Nat.sub_pos_of_lt hk1⟩ | .inr c => ⟨c.1 + 1, by omega⟩
      invFun := fun c => if hc : c.1 = 0 then .inl 0 else .inr ⟨c.1 - 1, by omega⟩
      left_inv := fun | .inl x => by simp [Fin.eq_zero x] | .inr c => by simp
      right_inv := fun c => by by_cases hc : c.1 = 0 <;> simp [Fin.ext_iff, hc]; omega }
  ext r s
  simp only [Matrix.mul_apply, piAdjoint_apply, one_mul, Matrix.add_apply]
  rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
  have hc0 : eqv (Sum.inl 0) = ⟨0, Nat.sub_pos_of_lt hk1⟩ := rfl
  have hcs (c : Fin (Fintype.card ι - (k + 1))) : eqv (Sum.inr c) = ⟨c.1 + 1, by omega⟩ := rfl
  have hv_rw (x : Fin (Fintype.card ι - (k + 1))) :
      ∑ j, elimMatOrd K σ hk1 x j * G_prev j ⟨0, Nat.sub_pos_of_lt hk1⟩ =
        rankOneUpdateVec K σ hk1 G_prev x := hv_col x
  have hGTJ_rw (x c : Fin (Fintype.card ι - (k + 1))) :
      ∑ j, elimMatOrd K σ hk1 x j * G_prev j ⟨c.1 + 1, by omega⟩ =
        G_TJ x c := hGTJ_cols x c
  simp_rw [hc0, hcs, hv_rw, hGTJ_rw, vMat, Matrix.of_apply]
  rw [add_comm]

/-- **Incremental Cholesky existence step (`supplement.tex:629-681`)**:
for any `G^{(k-1)}` satisfying `IsPiCholeskyFactor`, there exists a lower-triangular `G^{(k)}`
with strictly positive diagonal satisfying `IsPiCholeskyFactor` for `M^{(k)}` and realizing the
rank-one outer-product update `G^{(k)} (G^{(k)})^* = G^{(k-1)}_{TJ} (G^{(k-1)}_{TJ})^* + v v^*`.
-/
theorem exists_piCholeskyFactor_rankOneUpdateM {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (σ : Fin (Fintype.card ι) ≃ ι) {k : ℕ}
    (hk1 : k + 1 ≤ Fintype.card ι) (hS : IsUnit K⟦prefixSet σ k, prefixSet σ k⟧)
    (hpiv : schurComplement K (prefixSet σ k)
      (tailEquiv σ (Nat.le_of_succ_le hk1) ⟨0, Nat.sub_pos_of_lt hk1⟩)
      (tailEquiv σ (Nat.le_of_succ_le hk1) ⟨0, Nat.sub_pos_of_lt hk1⟩) ≠ 0)
    {G_prev : Matrix (Fin (Fintype.card ι - k)) (Fin (Fintype.card ι - k)) ℝ}
    (hG : IsPiCholeskyFactor (π ∘ Subtype.val) (rcmcM K (prefixSet σ k))
      (tailEquiv σ (Nat.le_of_succ_le hk1)) G_prev) :
    let e_next := tailEquiv σ hk1
    let π_next : Fin (Fintype.card ι - (k + 1)) → ℝ := (π ∘ Subtype.val) ∘ e_next
    let G_TJ := tailSubblockG hk1 G_prev
    let vMat : Matrix (Fin (Fintype.card ι - (k + 1))) (Fin 1) ℝ :=
      Matrix.of fun r _ ↦ rankOneUpdateVec K σ hk1 G_prev r
    ∃ G_next : Matrix (Fin (Fintype.card ι - (k + 1))) (Fin (Fintype.card ι - (k + 1))) ℝ,
      IsPiCholeskyFactor (π ∘ Subtype.val) (rcmcM K (prefixSet σ (k + 1))) e_next G_next ∧
      (∀ i : Fin (Fintype.card ι - (k + 1)), 0 < G_next i i) ∧
      G_next * piAdjoint π_next (fun _ ↦ 1) G_next =
        G_TJ * piAdjoint π_next (fun _ ↦ 1) G_TJ +
          vMat * piAdjoint π_next (fun _ : Fin 1 ↦ 1) vMat := by
  intro e_next π_next G_TJ vMat
  have hπ_next : ∀ x, 0 < π_next x := fun x ↦ hK.pi_pos _
  have hπ_next_ne : ∀ x, π_next x ≠ 0 := fun x ↦ (hπ_next x).ne'
  have hPD : IsPiPosDef π_next ((rcmcM K (prefixSet σ (k + 1))).submatrix e_next e_next) :=
    (rcmcM_isPiPosDef hK.pi_pos hK.isPiSelfAdjoint (prefixSet σ (k + 1))).submatrix
      e_next.injective
  have hEucPD : (((rcmcM K (prefixSet σ (k + 1))).submatrix e_next e_next) *
      Matrix.diagonal π_next).PosDef :=
    (isPiPosDef_iff_posDef_mul_diagonal hπ_next _).mp hPD
  obtain ⟨G_next, hG_lt, hG_diag, hGGT_sym⟩ :=
    hEucPD.posSemidef.exists_isLowerTriangular_mul_transpose_self
  have hGGT : G_next * G_nextᵀ =
      ((rcmcM K (prefixSet σ (k + 1))).submatrix e_next e_next) * Matrix.diagonal π_next :=
    hGGT_sym.symm
  have hG_adj : G_next * piAdjoint π_next (fun _ ↦ 1) G_next =
      (rcmcM K (prefixSet σ (k + 1))).submatrix e_next e_next := by
    rw [piAdjoint_eq_diagonal_mul_inv hπ_next_ne, Matrix.diagonal_one, Matrix.one_mul,
      ← Matrix.mul_assoc, hGGT, Matrix.mul_assoc, inv_diagonal_eq hπ_next_ne,
      diag_mul_diag_eq_one fun x ↦ mul_inv_cancel₀ (hπ_next_ne x), Matrix.mul_one]
  have hdet_pos : 0 < (G_next * G_nextᵀ).det := hGGT ▸ hEucPD.det_pos
  have hdet_sq : (G_next * G_nextᵀ).det = (∏ i, G_next i i) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular G_next hG_lt, sq]
  have hprod_ne : (∏ i, G_next i i) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hdet_sq; linarith
  have hdiag_pos : ∀ i : Fin (Fintype.card ι - (k + 1)), 0 < G_next i i := fun i ↦
    lt_of_le_of_ne (hG_diag i) (Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)).symm
  have hchol : IsPiCholeskyFactor (π ∘ Subtype.val) (rcmcM K (prefixSet σ (k + 1))) e_next
      G_next := by
    rw [isPiCholeskyFactor_def]; exact ⟨hG_lt, hG_diag, hG_adj⟩
  have hupd := rankOneUpdateM_chol_eq hK σ hk1 hS hpiv hG
  exact ⟨G_next, hchol, hdiag_pos, hG_adj.trans hupd⟩

/-- **Full inductive Cholesky chain (`supplement.tex:629-681`)**:
along any pivot sequence `σ` whose first `r ≤ Fintype.card ι` pivots satisfy
`D^{(m)}_{j_m j_m} ≠ 0`, every step `k ≤ r` admits a `π`-Cholesky factor `G^{(k)}` of `M^{(k)}`
ordered along `j^{(k+1)}, …` with strictly positive diagonal and linked by the rank-1 update. -/
theorem exists_rcmcM_piCholesky_chain {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (σ : Fin (Fintype.card ι) ≃ ι) {r : ℕ}
    (hr : r ≤ Fintype.card ι)
    (hpiv : ∀ m : Fin r,
      schurComplement K (prefixSet σ m.1)
        (tailEquiv σ (Nat.le_of_lt (m.2.trans_le hr)) ⟨0, Nat.sub_pos_of_lt (m.2.trans_le hr)⟩)
        (tailEquiv σ (Nat.le_of_lt (m.2.trans_le hr)) ⟨0, Nat.sub_pos_of_lt (m.2.trans_le hr)⟩) ≠
        0)
    (k : ℕ) (hk : k ≤ r) :
    IsUnit K⟦prefixSet σ k, prefixSet σ k⟧ ∧
      ∃ G : Matrix (Fin (Fintype.card ι - k)) (Fin (Fintype.card ι - k)) ℝ,
        IsPiCholeskyFactor (π ∘ Subtype.val) (rcmcM K (prefixSet σ k))
          (tailEquiv σ (hk.trans hr)) G ∧
        ∀ i : Fin (Fintype.card ι - k), 0 < G i i := by
  induction k with
  | zero =>
    have h0_unit : IsUnit K⟦prefixSet σ 0, prefixSet σ 0⟧ := by
      rw [prefixSet_zero]; exact isUnit_of_subsingleton _
    obtain ⟨hG0, hpos0⟩ := rcmcMInitCholFactor_isPiCholeskyFactor K hK.pi_pos σ
    exact ⟨h0_unit, rcmcMInitCholFactor π σ, hG0, hpos0⟩
  | succ k ih =>
    have hk_le : k ≤ r := Nat.le_of_succ_le hk
    have hk1_n : k + 1 ≤ Fintype.card ι := hk.trans hr
    obtain ⟨hSk, G_prev, hG_prev, _⟩ := ih hk_le
    let m : Fin r := ⟨k, hk⟩
    have hm_piv := hpiv m
    let j : ((prefixSet σ k)ᶜ : Finset ι) :=
      tailEquiv σ (Nat.le_of_succ_le hk1_n) ⟨0, Nat.sub_pos_of_lt hk1_n⟩
    have hS_succ : prefixSet σ (k + 1) = insert j.1 (prefixSet σ k) := prefixSet_succ σ hk1_n
    have hS_next : IsUnit K⟦prefixSet σ (k + 1), prefixSet σ (k + 1)⟧ := by
      rw [hS_succ]; exact isUnit_subblock_insert_of_pivot_ne_zero hSk j.2 hm_piv
    obtain ⟨G_next, hG_next, hpos_next, _⟩ :=
      exists_piCholeskyFactor_rankOneUpdateM hK σ hk1_n hSk hm_piv hG_prev
    exact ⟨hS_next, G_next, hG_next, hpos_next⟩

end RankOneUpdate

/-! ### 4. Concrete `Fin 3` Positive Witness -/

section Witness

/-- Concrete `Fin 3` positive witness verifying `k = 0` initialization `G^{(0)} = Π^{1/2}`,
exact `k = 1` block product `E^{(1)} G^{(0)} = [v | G^{(0)}_{TJ}]` (`eq:EG`), and rank-1 outer
product identity `M^{(1)} = G^{(0)}_{TJ} (G^{(0)}_{TJ})^* + v v^*` (`eq:M-chol-update`) with
explicit witness factor `G^{(1)}` for `K = !![-9, 3, 1; 6, -6, 2; 3, 3, -3]`,
`π = ![1 / 6, 1 / 3, 1 / 2]`, `σ = id`. -/
theorem rankOneUpdateM_pos_witness_fin_three :
    let π : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-9 : ℝ), 3, 1], ![6, -6, 2], ![3, 3, -3]]
    let σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := Equiv.refl (Fin 3)
    let G0 := rcmcMInitCholFactor π σ
    let e1 := tailEquiv σ (show 1 ≤ Fintype.card (Fin 3) by decide)
    let π1 := (π ∘ Subtype.val) ∘ e1
    let GTJ := tailSubblockG (show 0 + 1 ≤ Fintype.card (Fin 3) by decide) G0
    let vMat : Matrix (Fin (Fintype.card (Fin 3) - (0 + 1))) (Fin 1) ℝ :=
      Matrix.of fun r _ ↦ rankOneUpdateVec K σ (show 0 + 1 ≤ Fintype.card (Fin 3) by decide) G0 r
    IsRateConstantMatrix K π ∧
      IsPiCholeskyFactor (π ∘ Subtype.val) (rcmcM K (prefixSet σ 0))
        (tailEquiv σ (Nat.zero_le _)) G0 ∧
      rankOneUpdateVec K σ (show 0 + 1 ≤ Fintype.card (Fin 3) by decide) G0 =
        ![(2 / 3 : ℝ) * Real.sqrt (1 / 6), (1 / 3 : ℝ) * Real.sqrt (1 / 6)] ∧
      (elimMatOrd K σ (show 0 + 1 ≤ Fintype.card (Fin 3) by decide) * G0)
          ⟨0, by decide⟩ ⟨1, by decide⟩ = GTJ ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
      (elimMatOrd K σ (show 0 + 1 ≤ Fintype.card (Fin 3) by decide) * G0)
          ⟨1, by decide⟩ ⟨2, by decide⟩ = GTJ ⟨1, by decide⟩ ⟨1, by decide⟩ ∧
      (rcmcM K (prefixSet σ 1)).submatrix e1 e1 =
        GTJ * piAdjoint π1 (fun _ ↦ 1) GTJ +
          vMat * piAdjoint π1 (fun _ : Fin 1 ↦ 1) vMat ∧
      ∃ G1 : Matrix (Fin 2) (Fin 2) ℝ,
        IsPiCholeskyFactor (π ∘ Subtype.val) (rcmcM K (prefixSet σ 1)) e1 G1 ∧
        (∀ i : Fin 2, 0 < G1 i i) := by
  dsimp only
  let π : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-9 : ℝ), 3, 1], ![6, -6, 2], ![3, 3, -3]]
  let σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := Equiv.refl (Fin 3)
  let G0 := rcmcMInitCholFactor π σ
  let e1 := tailEquiv σ (show 1 ≤ Fintype.card (Fin 3) by decide)
  let π1 := (π ∘ Subtype.val) ∘ e1
  let GTJ := tailSubblockG (show 0 + 1 ≤ Fintype.card (Fin 3) by decide) G0
  let vMat : Matrix (Fin (Fintype.card (Fin 3) - (0 + 1))) (Fin 1) ℝ :=
    Matrix.of fun r _ ↦ rankOneUpdateVec K σ (show 0 + 1 ≤ Fintype.card (Fin 3) by decide) G0 r
  have hK : IsRateConstantMatrix K π := by
    refine isRateConstantMatrix_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun a b hab ↦ ?_,
      fun b ↦ by fin_cases b <;> simp [K, Fin.sum_univ_three] <;> norm_num,
      fun a ↦ by fin_cases a <;> norm_num [π], by simp [π, Fin.sum_univ_three]; norm_num,
      (isPiSelfAdjoint_def _ _).mpr fun a b ↦ by
        fin_cases a <;> fin_cases b <;> simp [K, π] <;> norm_num⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [K]
  have ⟨hG0, _⟩ := rcmcMInitCholFactor_isPiCholeskyFactor K hK.pi_pos σ
  have hS0 : IsUnit K⟦prefixSet σ 0, prefixSet σ 0⟧ := by
    rw [prefixSet_zero]; exact isUnit_of_subsingleton _
  have hD_empty (S : Finset (Fin 3)) (hS : S = ∅) (a b : (Sᶜ : Finset (Fin 3))) :
      schurComplement K S a b = K a.1 b.1 := by
    subst hS; rw [schurComplement_def, Matrix.finsetSchurComplement_empty]; rfl
  have hpiv0 : schurComplement K (prefixSet σ 0)
      (tailEquiv σ (Nat.zero_le _) ⟨0, by decide⟩)
      (tailEquiv σ (Nat.zero_le _) ⟨0, by decide⟩) ≠ 0 := by
    rw [hD_empty _ (prefixSet_zero σ)]
    change K 0 0 ≠ 0
    norm_num [K]
  have hv_eq : rankOneUpdateVec K σ (show 0 + 1 ≤ Fintype.card (Fin 3) by decide) G0 =
      ![(2 / 3 : ℝ) * Real.sqrt (1 / 6), (1 / 3 : ℝ) * Real.sqrt (1 / 6)] := by
    ext r; dsimp only [rankOneUpdateVec]
    have hD_eq := hD_empty (prefixSet σ 0) (prefixSet_zero σ)
    have hte0 : (tailEquiv σ (Nat.zero_le _) ⟨0, by decide⟩).1 = 0 := rfl
    have hte1' : (tailEquiv σ (Nat.le_of_succ_le (show 0 + 1 ≤ Fintype.card (Fin 3) by decide))
        ⟨1, by decide⟩).1 = 1 := rfl
    have hte2' : (tailEquiv σ (Nat.le_of_succ_le (show 0 + 1 ≤ Fintype.card (Fin 3) by decide))
        ⟨2, by decide⟩).1 = 2 := rfl
    rw [hD_eq, hD_eq]
    fin_cases r
    · simp only [G0, rcmcMInitCholFactor, Matrix.diagonal_apply, hte0, hte1']
      norm_num [K, π]; rfl
    · simp only [G0, rcmcMInitCholFactor, Matrix.diagonal_apply, hte0, hte2']
      norm_num [K, π]; rfl
  have hG0_lt : G0.IsLowerTriangular := ((isPiCholeskyFactor_def _ _ _ _).mp hG0).1
  obtain ⟨_, hGTJ⟩ := rankOneUpdateM_EG K σ (show 0 + 1 ≤ Fintype.card (Fin 3) by decide) hG0_lt
  have hchol_eq := rankOneUpdateM_chol_eq hK σ (show 0 + 1 ≤ Fintype.card (Fin 3) by decide)
    hS0 hpiv0 hG0
  obtain ⟨G1, hG1, hG1_pos, _⟩ := exists_piCholeskyFactor_rankOneUpdateM hK σ
    (show 0 + 1 ≤ Fintype.card (Fin 3) by decide) hS0 hpiv0 hG0
  exact ⟨hK, hG0, hv_eq, hGTJ ⟨0, by decide⟩ ⟨0, by decide⟩,
    hGTJ ⟨1, by decide⟩ ⟨1, by decide⟩, hchol_eq, G1, hG1, hG1_pos⟩

end Witness

end Papers.arxiv_2312_05470
