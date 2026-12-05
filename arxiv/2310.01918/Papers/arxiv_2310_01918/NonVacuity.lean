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

public import Papers.arxiv_2310_01918.PrpsCounterexampleHelpers
public import Papers.arxiv_2310_01918.Theorem4
public import Papers.arxiv_2310_01918.Theorem5

import all Papers.arxiv_2310_01918.Model

/-!
# Exact Condition (III) Strengthening and Joint Non-Vacuity Witnesses (`arXiv:2310.01918v2`)

1. **`thm1Counterexample_satisfies_exact_conditionIII`**: strengthens
   `thm1Counterexample_satisfies_stated_hypotheses` by proving `IsIIDZeroMeanFourthMomentEntries`
   and identical entry distributions for `thm1CeEps`.
2. **`standard_ruv_joint_nonvacuity`**: constructs a non-degenerate Rademacher asymptotic sequence
   (`k₀ = 2`) jointly satisfying every assumption of Theorems 1–4 and Corollaries 1–2 and
   deduces `ApproxUnwantedVariation` at `k = 2`, `k = m - s`, and `ruvDimHat ... (m - s)`.
3. **`prps_joint_nonvacuity`**: constructs a non-degenerate Rademacher PRPS asymptotic sequence
   (`k₀ = 2`) jointly satisfying every assumption of Theorem 5 (PRPS Theorems 1–4 and Corollaries
   1–2) and deduces PRPS `ApproxUnwantedVariation` at `k = 2`, `k = m_r - s_r`, and
   `ruvDimHat ... (m_r - s_r)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

/-! ### 1. Orthogonal Two-Factor Block Matrices and Conditioning Helpers -/

section Helpers

private lemma onesCol_eq (m : ℕ) : onesCol m = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl
private lemma repProj_eq {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    repProj M = M * (Mᵀ * M)⁻¹ * Mᵀ := rfl
private lemma repPerp_eq {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) : repPerp M = 1 - repProj M := rfl
private lemma negCtrl_eq {m n nc : ℕ} (hnc : nc ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ := rfl
private lemma nonCtrl_eq {m n nc : ℕ} (hnc : nc ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    nonControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨nc + j.1, by omega⟩ := rfl
private lemma lambdaMinWithin_eq {m s k : ℕ} (hk : 0 < k) {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) : lambdaMinWithin hk hM W =
      let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W).isHermitian.minEigenvalue := rfl

private lemma stackRows_castAdd {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) (i : Fin m₁) (j : Fin n) :
    stackRows A B (Fin.castAdd m₂ i) j = A i j := by
  rw [stackRows_def, Matrix.submatrix_apply, id_eq, ← finSumFinEquiv_apply_left,
    Equiv.symm_apply_apply, Matrix.fromRows_apply_inl]

private lemma stackRows_natAdd {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) (i : Fin m₂) (j : Fin n) :
    stackRows A B (Fin.natAdd m₁ i) j = B i j := by
  rw [stackRows_def, Matrix.submatrix_apply, id_eq, ← finSumFinEquiv_apply_right,
    Equiv.symm_apply_apply, Matrix.fromRows_apply_inr]

private lemma sum_fin_two_mul {m : ℕ} (f : Fin (2 * m) → ℝ) :
    ∑ i : Fin (2 * m), f i = ∑ r : Fin m, (f ⟨2 * r.1, by omega⟩ + f ⟨2 * r.1 + 1, by omega⟩) := by
  induction m with
  | zero => simp
  | succ m ih =>
    change ∑ i : Fin ((2 * m + 1) + 1), f i = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      show (∑ i : Fin (2 * m), f i.castSucc.castSucc) =
        ∑ r : Fin m, (f ⟨2 * r.1, by omega⟩ + f ⟨2 * r.1 + 1, by omega⟩) from
        ih (fun i ↦ f i.castSucc.castSucc),
      show (Fin.last (2 * m)).castSucc = ⟨2 * m, by omega⟩ from Fin.ext (by simp),
      show Fin.last (2 * m + 1) = (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1))) from Fin.ext rfl]
    simp only [Fin.val_castSucc, Fin.val_last, add_assoc]

/-- Orthogonal `4s × 2` (`2 * (2 * s) × 2`) factor matrix with `±c` on pairs `r < s` in col `0`
and `s ≤ r` in col `1`, and `0` elsewhere. -/
private def twoBlockAlt (s : ℕ) (c : ℝ) : Matrix (Fin (2 * (2 * s))) (Fin 2) ℝ :=
  Matrix.of fun i a ↦
    if a.1 = 0 then (if i.1 / 2 < s then (if i.1 % 2 = 0 then c else -c) else 0)
    else (if s ≤ i.1 / 2 then (if i.1 % 2 = 0 then c else -c) else 0)

private lemma twoBlockAlt_pair_sum (s : ℕ) (c : ℝ) (r : Fin (2 * s)) (a : Fin 2) :
    twoBlockAlt s c ⟨2 * r.1, by omega⟩ a + twoBlockAlt s c ⟨2 * r.1 + 1, by omega⟩ a = 0 := by
  have hd0 : (2 * r.1) / 2 = r.1 := by omega
  have hd1 : (2 * r.1 + 1) / 2 = r.1 := by omega
  have hm0 : (2 * r.1) % 2 = 0 := by omega
  have hm1 : (2 * r.1 + 1) % 2 = 1 := by omega
  fin_cases a
  · by_cases hr : r.1 < s <;> simp [twoBlockAlt, hd0, hd1, hm0, hm1, hr]
  · by_cases hr : s ≤ r.1 <;> simp [twoBlockAlt, hd0, hd1, hm0, hm1, hr]

private lemma twoBlockAlt_props (s : ℕ) (c : ℝ) :
    (onesCol (2 * (2 * s)))ᵀ * twoBlockAlt s c = 0 ∧
    (pairMap (2 * s))ᵀ * twoBlockAlt s c = 0 ∧
    (twoBlockAlt s c)ᵀ * twoBlockAlt s c =
      (2 * (s : ℝ) * c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext z a; fin_cases z; rw [Matrix.mul_apply, Matrix.zero_apply]
    simp_rw [Matrix.transpose_apply, onesCol_eq, Matrix.of_apply, one_mul]
    rw [sum_fin_two_mul]; exact Finset.sum_eq_zero fun r _ ↦ twoBlockAlt_pair_sum s c r a
  · ext h a; rw [Matrix.mul_apply, Matrix.zero_apply, sum_fin_two_mul]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [Matrix.transpose_apply, pairMap_apply,
      show (⟨(2 * r.1) / 2, by omega⟩ : Fin (2 * s)) = r from Fin.ext (by dsimp; omega),
      show (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin (2 * s)) = r from Fin.ext (by dsimp; omega)]
    by_cases hrh : r = h
    · subst hrh; simp only [↓reduceIte, one_mul]; exact twoBlockAlt_pair_sum s c r a
    · simp [hrh]
  · ext a b; fin_cases a <;> fin_cases b
    · rw [Matrix.mul_apply, sum_fin_two_mul]
      have ht : ∀ r : Fin (2 * s),
          twoBlockAlt s c ⟨2 * r.1, by omega⟩ 0 * twoBlockAlt s c ⟨2 * r.1, by omega⟩ 0 +
          twoBlockAlt s c ⟨2 * r.1 + 1, by omega⟩ 0 *
            twoBlockAlt s c ⟨2 * r.1 + 1, by omega⟩ 0 =
          if r.1 < s then 2 * c ^ 2 else 0 := fun r ↦ by
        have hd0 : (2 * r.1) / 2 = r.1 := by omega
        have hd1 : (2 * r.1 + 1) / 2 = r.1 := by omega
        have hm0 : (2 * r.1) % 2 = 0 := by omega
        have hm1 : (2 * r.1 + 1) % 2 = 1 := by omega
        by_cases hr : r.1 < s
        · simp only [twoBlockAlt, Matrix.of_apply, Fin.val_zero, Nat.one_ne_zero, ↓reduceIte,
            hd0, hd1, hm0, hm1, hr]; ring
        · simp only [twoBlockAlt, Matrix.of_apply, Fin.val_zero, ↓reduceIte, hd0, hd1, hr]; ring
      simp_rw [Matrix.transpose_apply]
      change ∑ r : Fin (2 * s),
          (twoBlockAlt s c ⟨2 * r.1, by omega⟩ 0 * twoBlockAlt s c ⟨2 * r.1, by omega⟩ 0 +
            twoBlockAlt s c ⟨2 * r.1 + 1, by omega⟩ 0 *
              twoBlockAlt s c ⟨2 * r.1 + 1, by omega⟩ 0) = _
      simp_rw [ht]
      rw [Fintype.sum_equiv (finCongr (two_mul s))
        (fun r : Fin (2 * s) ↦ if r.1 < s then 2 * c ^ 2 else 0)
        (fun r : Fin (s + s) ↦ if r.1 < s then 2 * c ^ 2 else 0) (fun _ ↦ rfl), Fin.sum_univ_add]
      have hL : ∑ x : Fin s, (if (Fin.castAdd s x).1 < s then 2 * c ^ 2 else 0) =
          (s : ℝ) * (2 * c ^ 2) := by
        simp only [Fin.val_castAdd, Fin.is_lt, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hR : ∑ x : Fin s, (if (Fin.natAdd s x).1 < s then 2 * c ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp
      rw [hL, hR, add_zero]
      change _ = (2 * (s : ℝ) * c ^ 2) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      simp; ring
    · rw [Matrix.mul_apply]
      have h0 : ∑ i : Fin (2 * (2 * s)),
          twoBlockAlt s c i 0 * twoBlockAlt s c i 1 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : i.1 / 2 < s
          · simp [twoBlockAlt, hi, show ¬ s ≤ i.1 / 2 from not_le.mpr hi]
          · simp [twoBlockAlt, hi]
      simp_rw [Matrix.transpose_apply]
      change ∑ i : Fin (2 * (2 * s)), twoBlockAlt s c i 0 * twoBlockAlt s c i 1 =
        (2 * (s : ℝ) * c ^ 2) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      rw [h0]; simp
    · rw [Matrix.mul_apply]
      have h0 : ∑ i : Fin (2 * (2 * s)),
          twoBlockAlt s c i 1 * twoBlockAlt s c i 0 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : i.1 / 2 < s
          · simp [twoBlockAlt, hi, show ¬ s ≤ i.1 / 2 from not_le.mpr hi]
          · simp [twoBlockAlt, hi]
      simp_rw [Matrix.transpose_apply]
      change ∑ i : Fin (2 * (2 * s)), twoBlockAlt s c i 1 * twoBlockAlt s c i 0 =
        (2 * (s : ℝ) * c ^ 2) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [h0]; simp
    · rw [Matrix.mul_apply, sum_fin_two_mul]
      have ht : ∀ r : Fin (2 * s),
          twoBlockAlt s c ⟨2 * r.1, by omega⟩ 1 * twoBlockAlt s c ⟨2 * r.1, by omega⟩ 1 +
          twoBlockAlt s c ⟨2 * r.1 + 1, by omega⟩ 1 *
            twoBlockAlt s c ⟨2 * r.1 + 1, by omega⟩ 1 =
          if s ≤ r.1 then 2 * c ^ 2 else 0 := fun r ↦ by
        have hd0 : (2 * r.1) / 2 = r.1 := by omega
        have hd1 : (2 * r.1 + 1) / 2 = r.1 := by omega
        have hm0 : (2 * r.1) % 2 = 0 := by omega
        have hm1 : (2 * r.1 + 1) % 2 = 1 := by omega
        by_cases hr : s ≤ r.1
        · simp only [twoBlockAlt, Matrix.of_apply, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
            hd0, hd1, hm0, hm1, hr]; ring
        · simp only [twoBlockAlt, Matrix.of_apply, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
            hd0, hd1, hr]; ring
      simp_rw [Matrix.transpose_apply]
      change ∑ r : Fin (2 * s),
          (twoBlockAlt s c ⟨2 * r.1, by omega⟩ 1 * twoBlockAlt s c ⟨2 * r.1, by omega⟩ 1 +
            twoBlockAlt s c ⟨2 * r.1 + 1, by omega⟩ 1 *
              twoBlockAlt s c ⟨2 * r.1 + 1, by omega⟩ 1) = _
      simp_rw [ht]
      rw [Fintype.sum_equiv (finCongr (two_mul s))
        (fun r : Fin (2 * s) ↦ if s ≤ r.1 then 2 * c ^ 2 else 0)
        (fun r : Fin (s + s) ↦ if s ≤ r.1 then 2 * c ^ 2 else 0) (fun _ ↦ rfl), Fin.sum_univ_add]
      have hL : ∑ x : Fin s, (if s ≤ (Fin.castAdd s x).1 then 2 * c ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp
      have hR : ∑ x : Fin s, (if s ≤ (Fin.natAdd s x).1 then 2 * c ^ 2 else 0) =
          (s : ℝ) * (2 * c ^ 2) := by
        simp only [Fin.val_natAdd, Nat.le_add_right, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hL, hR, zero_add]
      change _ = (2 * (s : ℝ) * c ^ 2) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      simp; ring

private lemma eigs_eq_of_gram_eq_smul_one {m s k : ℕ} (hk : 0 < k) {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hMtW : Mᵀ * W = 0) (hWtW : Wᵀ * W = c • (1 : Matrix (Fin k) (Fin k) ℝ)) :
    lambdaMinWithin hk hM W = c ∧ lambdaMaxTotal hk W = c := by
  have hWtPW : Wᵀ * repPerp M * W = c • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    calc Wᵀ * repPerp M * W = Wᵀ * (1 - M * (Mᵀ * M)⁻¹ * Mᵀ) * W := by rw [repPerp_eq, repProj_eq]
      _ = Wᵀ * W - Wᵀ * M * (Mᵀ * M)⁻¹ * (Mᵀ * W) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = c • (1 : Matrix (Fin k) (Fin k) ℝ) := by
          rw [hMtW, Matrix.mul_zero, sub_zero, hWtW]
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hmin_ge : c ≤ lambdaMinWithin hk hM W := by
    rw [lambdaMinWithin_eq]
    refine le_minEigenvalue_of_forall_dotProduct
      (posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W).isHermitian fun x ↦ ?_
    rw [hWtPW, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hmax_le : lambdaMaxTotal hk W ≤ c := by
    rw [lambdaMaxTotal_eq_sq_l2_opNorm, ← l2_opNorm_transpose_mul_self, hWtW, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc Matrix.l2_opNorm_one_le
  have hmid := lambdaMinWithin_le_lambdaMaxTotal hk hM W
  exact ⟨le_antisymm (hmid.trans hmax_le) hmin_ge, le_antisymm hmax_le (hmin_ge.trans hmid)⟩

private lemma opNorm_inv_cfc_sqrt_conj_submatrix_equiv {m m' : ℕ} (e : Fin m' ≃ Fin m)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG' : (G.submatrix e e).PosDef)
    (H : Matrix (Fin m) (Fin m) ℝ) :
    ‖(CFC.sqrt G)⁻¹ * H * (CFC.sqrt G)⁻¹‖ ≤
      ‖(CFC.sqrt (G.submatrix e e))⁻¹ * (H.submatrix e e) * (CFC.sqrt (G.submatrix e e))⁻¹‖ := by
  set G' := G.submatrix e e; set H' := H.submatrix e e
  have hG : G.PosDef :=
    (show G'.submatrix e.symm e.symm = G by ext i j; simp [G']) ▸ hG'.submatrix e.symm.injective
  set S := CFC.sqrt G; set S' := CFC.sqrt G'
  let U : Matrix (Fin m) (Fin m') ℝ := S⁻¹ * S'.submatrix e.symm id
  have hUU : U * Uᵀ = 1 := by
    have hSS : S'.submatrix e.symm id * (S'.submatrix e.symm id)ᵀ = G := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      have hmul : (S' * S') (e.symm i) (e.symm j) = G i j := by
        rw [show S' * S' = G' from CFC.sqrt_mul_sqrt_self G' hG'.posSemidef.nonneg]; simp [G']
      rw [← hmul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsym := hG'.posDef_cfc_sqrt.isHermitian.eq
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hsym
      change S' (e.symm i) r * S' (e.symm j) r = S' (e.symm i) r * S' r (e.symm j)
      rw [← Matrix.transpose_apply S' (e.symm j) r, hsym]
    calc U * Uᵀ = S⁻¹ * (S'.submatrix e.symm id * (S'.submatrix e.symm id)ᵀ) * (S⁻¹)ᵀ := by
          simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S⁻¹ * G * S⁻¹ := by rw [hSS, hG.inv_cfc_sqrt_transpose]
      _ = 1 := hG.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt
  have hU_le : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ ^ 2 ≤ 1 := by
      rw [← l2_opNorm_mul_transpose_self U, hUU]; exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hconj : U * (S'⁻¹ * H' * S'⁻¹) * Uᵀ = S⁻¹ * H * S⁻¹ := by
    have hL : (S'.submatrix e.symm id) * S'⁻¹ =
        (1 : Matrix (Fin m') (Fin m') ℝ).submatrix e.symm id := by
      ext i b; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      have h1 : (S' * S'⁻¹) (e.symm i) b = (1 : Matrix (Fin m') (Fin m') ℝ) (e.symm i) b := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG'.posDef_cfc_sqrt.det_pos.ne')]
      change ∑ j, S' (e.symm i) j * S'⁻¹ j b = (1 : Matrix (Fin m') (Fin m') ℝ) (e.symm i) b
      rw [← Matrix.mul_apply]; exact h1
    have hR : S'⁻¹ * (S'.submatrix e.symm id)ᵀ =
        ((1 : Matrix (Fin m') (Fin m') ℝ).submatrix e.symm id)ᵀ := by
      have htr := congrArg Matrix.transpose hL
      rw [Matrix.transpose_mul, hG'.inv_cfc_sqrt_transpose] at htr
      exact htr
    have hmid : (1 : Matrix (Fin m') (Fin m') ℝ).submatrix e.symm id * H' *
        ((1 : Matrix (Fin m') (Fin m') ℝ).submatrix e.symm id)ᵀ = H := by
      ext i j; simp [Matrix.mul_apply, Matrix.one_apply, H']
    calc U * (S'⁻¹ * H' * S'⁻¹) * Uᵀ
        = S⁻¹ * ((S'.submatrix e.symm id) * S'⁻¹ * H' *
            (S'⁻¹ * (S'.submatrix e.symm id)ᵀ)) * (S⁻¹)ᵀ := by
          simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S⁻¹ * H * S⁻¹ := by rw [hL, hR, hmid, hG.inv_cfc_sqrt_transpose]
  rw [← hconj]
  calc ‖U * (S'⁻¹ * H' * S'⁻¹) * Uᵀ‖ ≤ ‖U * (S'⁻¹ * H' * S'⁻¹)‖ * ‖Uᵀ‖ := l2_opNorm_mul_le _ _
    _ ≤ (‖U‖ * ‖S'⁻¹ * H' * S'⁻¹‖) * ‖Uᵀ‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖S'⁻¹ * H' * S'⁻¹‖) * 1 := by rw [l2_opNorm_transpose]; gcongr
    _ = ‖S'⁻¹ * H' * S'⁻¹‖ := by ring

private lemma rademacher_coord0_props :
    AEStronglyMeasurable (fun ω : RademacherArraySpace ↦ ω (0, 0, 0)) rademacherArrayMeasure ∧
    (∫ ω : RademacherArraySpace, ω (0, 0, 0) ∂rademacherArrayMeasure = 0) ∧
    Integrable (fun ω : RademacherArraySpace ↦ (ω (0, 0, 0)) ^ 4) rademacherArrayMeasure := by
  refine ⟨(measurable_pi_apply (0, 0, 0)).aestronglyMeasurable, ?_, ?_⟩
  · have h := (identDistrib_rademacher_eval (0, 0, 0)).integral_eq
    simp only [id_eq] at h; exact h.trans TauCeti.Probability.integral_id_rademacherMeasure
  · have hmap : rademacherArrayMeasure.map (fun ω : RademacherArraySpace ↦ ω (0, 0, 0)) =
        TauCeti.Probability.rademacherMeasure := by
      simpa using (identDistrib_rademacher_eval (0, 0, 0)).map_eq
    exact (integrable_map_measure (continuous_pow 4).aestronglyMeasurable
      (measurable_pi_apply (0, 0, 0)).aemeasurable).mp
      (hmap ▸ TauCeti.Probability.integrable_pow_rademacherMeasure 4)

private lemma tendsto_inv_add_two_pow (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun q : ℕ ↦ ((q : ℝ) + 2)⁻¹ ^ k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun q : ℕ ↦ ((q : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  simpa [zero_pow hk] using h1.pow k

end Helpers

/-! ### 2. Exact Condition (III) Strengthening of `thm1Counterexample` -/

section ExactConditionIII

/-- Strengthening of `thm1Counterexample_satisfies_stated_hypotheses`: `thm1CeEps` also satisfies
the exact i.i.d. zero-mean finite-fourth-moment entry condition `IsIIDZeroMeanFourthMomentEntries`
with entries identically distributed to `ω (0, 0, 0)`. -/
theorem thm1Counterexample_satisfies_exact_conditionIII :
    Tendsto thm1CeGenes atTop atTop ∧
    Tendsto (fun q ↦ thm1CeAssays q - thm1CeSamples q) atTop atTop ∧
    (∀ q, (onesCol (thm1CeAssays q))ᵀ * thm1CeW q = 0) ∧
    (∀ q, lambdaMinWithin Nat.one_pos (isMappingMatrix_thm1CeM q) (thm1CeW q) = (q + 2 : ℝ) ^ 2) ∧
    (∀ q, lambdaMaxTotal Nat.one_pos (thm1CeW q) = (q + 2 : ℝ) ^ 2) ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    (∀ q, IsZeroMeanCovFourthMomentCols (thm1CeAlpha q) rademacherArrayMeasure
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) ∧
    (∀ q, IsStandardizedFourthMomentMatrix (thm1CeEps q) rademacherArrayMeasure 1) ∧
    (∀ q, IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure (thm1CeEps q)) ∧
    (∀ q i j, IdentDistrib (fun ω ↦ thm1CeEps q ω i j) (fun ω ↦ ω (0, 0, 0))
      rademacherArrayMeasure rademacherArrayMeasure) ∧
    (∀ q, IndepFun (thm1CeAlpha q) (thm1CeEps q) rademacherArrayMeasure) ∧
    Tendsto (fun q ↦ (thm1CeAssays q : ℝ) /
      (lambdaMinWithin Nat.one_pos (isMappingMatrix_thm1CeM q) (thm1CeW q) *
        (thm1CeGenes q : ℝ))) atTop atTop := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := thm1Counterexample_satisfies_stated_hypotheses
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    fun q ↦ by
      have heq : thm1CeEps q = rademacherMatrixSlice 1 (thm1CeAssays q) (thm1CeGenes q) :=
        funext (thm1CeEps_def q)
      exact heq ▸ rademacherMatrixSlice_isIIDZeroMeanFourthMomentEntries 1 _ _,
    fun q i j ↦ by
      have heq : (fun ω ↦ thm1CeEps q ω i j) =
          fun ω ↦ rademacherMatrixSlice 1 (thm1CeAssays q) (thm1CeGenes q) ω i j := by
        ext ω; rw [thm1CeEps_def]
      exact heq ▸ (identDistrib_rademacherMatrixSlice_entry 1 _ _ i j).trans
        (identDistrib_rademacher_eval (0, 0, 0)).symm,
    h9, h10⟩

end ExactConditionIII

/-! ### 3. Joint Non-Vacuity Witness for Standard RUV-III (`Theorems 1–4`, `Corollaries 1–2`) -/

section StandardRuvNonVacuity

/-- Sample count `s(q) = 2(q + 2)` in the standard RUV-III non-vacuity sequence. -/
abbrev stdNvSamples (q : ℕ) : ℕ := 2 * (q + 2)
/-- Assay count `m(q) = 2 * s(q) = 4(q + 2)`. -/
abbrev stdNvAssays (q : ℕ) : ℕ := 2 * stdNvSamples q
/-- Negative-control genes `n_c(q) = (q + 2)^4`. -/
abbrev stdNvNc (q : ℕ) : ℕ := (q + 2) ^ 4
/-- Total genes `n(q) = 2(q + 2)^4`. -/
abbrev stdNvN (q : ℕ) : ℕ := 2 * (q + 2) ^ 4

theorem stdNvNc_le_N (q : ℕ) : stdNvNc q ≤ stdNvN q := by dsimp [stdNvNc, stdNvN]; omega

/-- Paired-replicate mapping matrix `M(q) : 4(q+2) × 2(q+2)`. -/
def stdNvM (q : ℕ) : Matrix (Fin (stdNvAssays q)) (Fin (stdNvSamples q)) ℝ :=
  pairMap (stdNvSamples q)
/-- Nonzero all-ones intercept row `μ(q) : 1 × n(q)`. -/
def stdNvMu (q : ℕ) : Matrix (Fin 1) (Fin (stdNvN q)) ℝ := Matrix.of fun _ _ ↦ 1
/-- Nonzero all-ones biological covariate `X(q) : s(q) × 1`. -/
def stdNvX (q : ℕ) : Matrix (Fin (stdNvSamples q)) (Fin 1) ℝ := onesCol (stdNvSamples q)
/-- Nonzero biological effect `β(q) : 1 × n(q)` (`0` on negative controls, `1` elsewhere). -/
def stdNvBeta (q : ℕ) : Matrix (Fin 1) (Fin (stdNvN q)) ℝ :=
  Matrix.of fun _ j ↦ if j.1 < stdNvNc q then 0 else 1
/-- Centered orthogonal unwanted-variation loading matrix `W(q) : 4(q+2) × 2`. -/
noncomputable def stdNvW (q : ℕ) : Matrix (Fin (stdNvAssays q)) (Fin 2) ℝ :=
  twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 2)
/-- Standardized Rademacher factor loadings `α(q) : 2 × n(q)` on slice `0`. -/
def stdNvAlpha (q : ℕ) (ω : RademacherArraySpace) : Matrix (Fin 2) (Fin (stdNvN q)) ℝ :=
  rademacherMatrixSlice 0 2 (stdNvN q) ω
/-- Standardized i.i.d. Rademacher error matrix `ε(q) : m(q) × n(q)` on slice `1`. -/
def stdNvEps (q : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (stdNvAssays q)) (Fin (stdNvN q)) ℝ :=
  rademacherMatrixSlice 1 (stdNvAssays q) (stdNvN q) ω
/-- Observed data `Y(q) = 1_m μ(q) + M(q) X(q) β(q) + W(q) α(q) + ε(q)`. -/
noncomputable def stdNvY (q : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (stdNvAssays q)) (Fin (stdNvN q)) ℝ :=
  onesCol (stdNvAssays q) * stdNvMu q + stdNvM q * stdNvX q * stdNvBeta q +
    stdNvW q * stdNvAlpha q ω + stdNvEps q ω

private lemma stdNvS_isHermitian (q : ℕ) (ω : RademacherArraySpace) :
    (repPerp (stdNvM q) * stdNvY q ω * (stdNvY q ω)ᵀ * repPerp (stdNvM q)).IsHermitian := by
  have heq : repPerp (stdNvM q) * stdNvY q ω * (stdNvY q ω)ᵀ * repPerp (stdNvM q) =
      (repPerp (stdNvM q) * stdNvY q ω) * (repPerp (stdNvM q) * stdNvY q ω)ᵀ := by
    simp only [Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc]
  exact heq ▸ (posSemidef_mul_transpose (repPerp (stdNvM q) * stdNvY q ω)).isHermitian

/-- Eigenvector matrix `U(q, ω)` chosen via `exists_isRuvEigendecomp`. -/
noncomputable def stdNvU (q : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (stdNvAssays q)) (Fin (stdNvAssays q)) ℝ :=
  (exists_isRuvEigendecomp (stdNvS_isHermitian q ω)).choose
/-- Ordered eigenvalues `d(q, ω)` paired with `stdNvU`. -/
noncomputable def stdNvD (q : ℕ) (ω : RademacherArraySpace) (i : Fin (stdNvAssays q)) : ℝ :=
  (stdNvS_isHermitian q ω).eigenvalues₀ ⟨i.1, by simp⟩

private lemma stdNv_eigs (q : ℕ) :
    lambdaMinWithin Nat.two_pos (isMap_pairMap (stdNvSamples q)) (stdNvW q) =
      2 * (q + 2 : ℝ) ^ 5 ∧
    lambdaMaxTotal Nat.two_pos (stdNvW q) = 2 * (q + 2 : ℝ) ^ 5 := by
  obtain ⟨_, hMW, hWW⟩ := twoBlockAlt_props (q + 2) ((q + 2 : ℝ) ^ 2)
  rw [show 2 * ((q + 2 : ℕ) : ℝ) * ((q + 2 : ℝ) ^ 2) ^ 2 = 2 * (q + 2 : ℝ) ^ 5 by
    push_cast; ring] at hWW
  exact eigs_eq_of_gram_eq_smul_one Nat.two_pos (isMap_pairMap (stdNvSamples q)) (stdNvW q)
    (by positivity) hMW hWW

private lemma stdNv_xi_c_and_add_cond :
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      ((stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
          negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω)) *
        (stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
          negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω))ᵀ).PosDef) ∧
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      let ξ_c := stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
        negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω)
      let ξ_d := stdNvW q * nonControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
        nonControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω)
      ‖(CFC.sqrt (ξ_c * ξ_cᵀ))⁻¹ * (ξ_d * ξ_dᵀ) * (CFC.sqrt (ξ_c * ξ_cᵀ))⁻¹‖) (fun _ ↦ 1) := by
  let e : ∀ q, Fin (0 + stdNvAssays q) ≃ Fin (stdNvAssays q) := fun q ↦ finCongr (zero_add _)
  let W_r : ∀ q, Matrix (Fin (0 + stdNvAssays q)) (Fin 2) ℝ := fun q ↦ (stdNvW q).submatrix (e q) id
  have hnc_top : Tendsto stdNvNc atTop atTop := tendsto_atTop_mono (fun q ↦ show q ≤ stdNvNc q by
    have h1 := le_self_pow₀ (by omega : 1 ≤ q + 2) (by omega : 4 ≠ 0); dsimp [stdNvNc]; omega)
    tendsto_id
  have hmr_rate : Tendsto (fun q ↦ ((0 : ℕ) + stdNvAssays q : ℝ) ^ 2 / (stdNvNc q : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun q ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (fun q ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_inv_add_two_pow 2 (by omega)).const_mul (16 : ℝ))
    have hq : (0 : ℝ) < q + 2 := by positivity
    dsimp [stdNvAssays, stdNvSamples, stdNvNc]; push_cast; rw [div_le_iff₀ (by positivity)]
    exact le_of_eq (calc (0 + 2 * (2 * (q + 2 : ℝ))) ^ 2 = 16 * (q + 2 : ℝ) ^ 2 := by ring
      _ = 16 * (q + 2 : ℝ)⁻¹ ^ 2 * (q + 2 : ℝ) ^ 4 := by field_simp [hq.ne'])
  have hpd_r := (posDef_xi_rc_and_conj_bound_rademacher 0 1 2 Nat.two_pos (by omega)
    (fun _ ↦ 0) stdNvAssays (fun _ ↦ 0) stdNvN stdNvNc stdNvNc_le_N (fun _ ↦ le_rfl)
    (Eventually.of_forall fun q ↦ by dsimp [stdNvAssays, stdNvSamples]; omega)
    (Eventually.of_forall fun q ↦ by dsimp [stdNvNc]; positivity) hnc_top hmr_rate W_r).1
  have hadd_r := hadd_cond_rademacher 0 1 2 Nat.two_pos (by omega)
    (fun _ ↦ 0) stdNvAssays (fun _ ↦ 0) stdNvN stdNvNc stdNvNc_le_N (fun _ ↦ le_rfl)
    (Eventually.of_forall fun q ↦ by dsimp [stdNvAssays, stdNvSamples]; omega)
    (Eventually.of_forall fun q ↦ by dsimp [stdNvNc]; positivity) hnc_top hmr_rate 2 (by norm_num)
    (Eventually.of_forall fun q ↦ by dsimp [stdNvN, stdNvNc]; push_cast; linarith) W_r
  have hξc_eq : ∀ q ω,
      W_r q * negControlSubmatrix (stdNvNc_le_N q) (rademacherMatrixSlice 0 2 (stdNvN q) ω) +
        negControlSubmatrix (stdNvNc_le_N q) (firstRows (prpsStack
          (disjointPairAa 0 (stdNvAssays q) 0)
          (rademacherMatrixSlice 1 (stdNvAssays q + 0) (stdNvN q) ω))) =
      (stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
        negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω)).submatrix (e q) id := fun q ω ↦ by
    ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, negCtrl_eq, Matrix.of_apply,
      Matrix.submatrix_apply, id_eq, W_r, stdNvAlpha, stdNvEps]
    rw [firstRows_prpsStack_disjointPairAa_apply (m_pa := 0) le_rfl]
    simp [rademacherMatrixSlice_apply, e]
  have hξd_eq : ∀ q ω,
      W_r q * nonControlSubmatrix (stdNvNc_le_N q) (rademacherMatrixSlice 0 2 (stdNvN q) ω) +
        nonControlSubmatrix (stdNvNc_le_N q) (firstRows (prpsStack
          (disjointPairAa 0 (stdNvAssays q) 0)
          (rademacherMatrixSlice 1 (stdNvAssays q + 0) (stdNvN q) ω))) =
      (stdNvW q * nonControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
        nonControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω)).submatrix (e q) id := fun q ω ↦ by
    ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, nonCtrl_eq, Matrix.of_apply,
      Matrix.submatrix_apply, id_eq, W_r, stdNvAlpha, stdNvEps]
    rw [firstRows_prpsStack_disjointPairAa_apply (m_pa := 0) le_rfl]
    simp [rademacherMatrixSlice_apply, e]
  have hgram_sub : ∀ {m m' k : ℕ} (eqv : Fin m' ≃ Fin m) (A : Matrix (Fin m) (Fin k) ℝ),
      (A.submatrix eqv id) * (A.submatrix eqv id)ᵀ = (A * Aᵀ).submatrix eqv eqv := fun _ _ ↦ by
    ext i j; simp [Matrix.mul_apply]
  have hpd : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      ((stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
          negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω)) *
        (stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
          negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω))ᵀ).PosDef := by
    refine hpd_r.mono (Eventually.of_forall fun q ω hq ↦ ?_)
    change ((W_r q * negControlSubmatrix (stdNvNc_le_N q) (rademacherMatrixSlice 0 2 (stdNvN q) ω) +
      negControlSubmatrix (stdNvNc_le_N q) (firstRows (prpsStack
        (disjointPairAa 0 (stdNvAssays q) 0)
        (rademacherMatrixSlice 1 (stdNvAssays q + 0) (stdNvN q) ω)))) *
      (W_r q * negControlSubmatrix (stdNvNc_le_N q) (rademacherMatrixSlice 0 2 (stdNvN q) ω) +
      negControlSubmatrix (stdNvNc_le_N q) (firstRows (prpsStack
        (disjointPairAa 0 (stdNvAssays q) 0)
        (rademacherMatrixSlice 1 (stdNvAssays q + 0) (stdNvN q) ω))))ᵀ).PosDef at hq
    rw [hξc_eq, hgram_sub] at hq
    have heq : (((stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
        negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω)) *
        (stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
        negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω))ᵀ).submatrix (e q) (e q)).submatrix
        (e q).symm (e q).symm =
        (stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
        negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω)) *
        (stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
        negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω))ᵀ := by ext i j; simp
    exact heq ▸ hq.submatrix (e q).symm.injective
  refine ⟨hpd, isBigO_of_le_wp (hpd_r.mono (Eventually.of_forall fun q ω hq ↦ ?_)) hadd_r⟩
  change ((W_r q * negControlSubmatrix (stdNvNc_le_N q) (rademacherMatrixSlice 0 2 (stdNvN q) ω) +
    negControlSubmatrix (stdNvNc_le_N q) (firstRows (prpsStack
      (disjointPairAa 0 (stdNvAssays q) 0)
      (rademacherMatrixSlice 1 (stdNvAssays q + 0) (stdNvN q) ω)))) *
    (W_r q * negControlSubmatrix (stdNvNc_le_N q) (rademacherMatrixSlice 0 2 (stdNvN q) ω) +
    negControlSubmatrix (stdNvNc_le_N q) (firstRows (prpsStack
      (disjointPairAa 0 (stdNvAssays q) 0)
      (rademacherMatrixSlice 1 (stdNvAssays q + 0) (stdNvN q) ω))))ᵀ).PosDef at hq
  rw [hξc_eq, hgram_sub] at hq
  dsimp only
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  have hle := opNorm_inv_cfc_sqrt_conj_submatrix_equiv (e q) hq
    ((stdNvW q * nonControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
      nonControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω)) *
    (stdNvW q * nonControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
      nonControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω))ᵀ)
  rw [← hgram_sub, ← hgram_sub, ← hξc_eq, ← hξd_eq] at hle
  exact hle

/-- **Joint Non-Vacuity Witness for Standard RUV-III (`Theorems 1–4`, `Corollaries 1–2`)**:
proves all standing, regularity, rank, and noise-conditioning hypotheses simultaneously on a
non-degenerate Rademacher asymptotic sequence (`k₀ = 2`) and applies `theorem1_known_k`,
`theorem2_underestimation`, `theorem2_underestimation_inf`, `corollary1_ruvDimHat_ge_k0`,
`theorem3_uniform_ge_k0`, `corollary2_k_max`, and `theorem4_ruvDimHat_k_max`. -/
theorem standard_ruv_joint_nonvacuity :
    (∀ q, stdNvMu q ≠ 0 ∧ stdNvX q ≠ 0 ∧ stdNvBeta q ≠ 0 ∧ stdNvW q ≠ 0) ∧
    (∃ c_nc > 0, ∀ᶠ q in atTop, c_nc * (stdNvN q : ℝ) ≤ (stdNvNc q : ℝ)) ∧
    (∀ q, IsMappingMatrix (stdNvM q)) ∧
    Tendsto stdNvN atTop atTop ∧
    Tendsto (fun q ↦ stdNvAssays q - stdNvSamples q) atTop atTop ∧
    (∀ᶠ q in atTop, (onesCol (stdNvAssays q))ᵀ * stdNvW q = 0) ∧
    (∀ q, lambdaMinWithin Nat.two_pos (isMap_pairMap (stdNvSamples q)) (stdNvW q) =
      2 * (q + 2 : ℝ) ^ 5 ∧
      lambdaMaxTotal Nat.two_pos (stdNvW q) = 2 * (q + 2 : ℝ) ^ 5) ∧
    (∃ C_W > 0, ∀ᶠ q in atTop, lambdaMaxTotal Nat.two_pos (stdNvW q) ≤
      C_W * lambdaMinWithin Nat.two_pos (isMap_pairMap (stdNvSamples q)) (stdNvW q)) ∧
    Tendsto (fun q ↦ lambdaMinWithin Nat.two_pos (isMap_pairMap (stdNvSamples q)) (stdNvW q))
      atTop atTop ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
    (∀ᶠ q in atTop, IsZeroMeanCovFourthMomentCols (stdNvAlpha q) rademacherArrayMeasure 1 1) ∧
    (∀ᶠ q in atTop, negControlSubmatrix (stdNvNc_le_N q) (stdNvBeta q) = 0) ∧
    (∀ᶠ q in atTop, ∀ ω, IsRuvEigendecomp
      (repPerp (stdNvM q) * stdNvY q ω * (stdNvY q ω)ᵀ * repPerp (stdNvM q))
      (stdNvU q ω) (stdNvD q ω)) ∧
    Tendsto (fun q ↦ (stdNvAssays q : ℝ) /
      (lambdaMinWithin Nat.two_pos (isMap_pairMap (stdNvSamples q)) (stdNvW q) *
        (stdNvN q : ℝ))) atTop (𝓝 0) ∧
    AEStronglyMeasurable (fun ω : RademacherArraySpace ↦ ω (0, 0, 0)) rademacherArrayMeasure ∧
    (∫ ω : RademacherArraySpace, ω (0, 0, 0) ∂rademacherArrayMeasure = 0) ∧
    Integrable (fun ω : RademacherArraySpace ↦ (ω (0, 0, 0)) ^ 4) rademacherArrayMeasure ∧
    (∀ᶠ q in atTop, IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure (stdNvEps q)) ∧
    (∀ᶠ q in atTop, ∀ i j, IdentDistrib (fun ω ↦ stdNvEps q ω i j) (fun ω ↦ ω (0, 0, 0))
      rademacherArrayMeasure rademacherArrayMeasure) ∧
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      ((stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
          negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω)) *
        (stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
          negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω))ᵀ).PosDef) ∧
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      let ξ_c := stdNvW q * negControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
        negControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω)
      let ξ_d := stdNvW q * nonControlSubmatrix (stdNvNc_le_N q) (stdNvAlpha q ω) +
        nonControlSubmatrix (stdNvNc_le_N q) (stdNvEps q ω)
      ‖(CFC.sqrt (ξ_c * ξ_cᵀ))⁻¹ * (ξ_d * ξ_dᵀ) * (CFC.sqrt (ξ_c * ξ_cᵀ))⁻¹‖) (fun _ ↦ 1) ∧
    ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ruvEstimate (stdNvNc_le_N q) (stdNvU q ω) 2 (stdNvY q ω))
      (fun q ω ↦ stdNvW q * stdNvAlpha q ω) ∧
    (WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      ∀ k, 1 ≤ k → k < 2 →
        (1 / 2) * (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.minEigenvalue *
          lambdaMinWithin Nat.two_pos (isMap_pairMap (stdNvSamples q)) (stdNvW q) *
          (stdNvN q : ℝ) ≤
          frobNormSq (ruvEstimate (stdNvNc_le_N q) (stdNvU q ω) 2 (stdNvY q ω)) -
            frobNormSq (ruvEstimate (stdNvNc_le_N q) (stdNvU q ω) k (stdNvY q ω))) ∧
    (∃ δ₁ > 0, WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      δ₁ * (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.minEigenvalue *
        lambdaMinWithin Nat.two_pos (isMap_pairMap (stdNvSamples q)) (stdNvW q) *
        (stdNvN q : ℝ) ≤
        (Finset.Ico 1 2).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, Nat.one_lt_two⟩⟩ fun k ↦
          frobNormSq (ruvEstimate (stdNvNc_le_N q) (stdNvU q ω) 2 (stdNvY q ω)) -
            frobNormSq (ruvEstimate (stdNvNc_le_N q) (stdNvU q ω) k (stdNvY q ω))) ∧
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      2 ≤ ruvDimHat (stdNvNc_le_N q) (stdNvU q ω) (stdNvY q ω)
        (stdNvAssays q - stdNvSamples q)) ∧
    (∀ δ : ℝ, 0 < δ → WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      ∀ k, 2 ≤ k → k ≤ stdNvAssays q - stdNvSamples q →
        ‖ruvEstimate (stdNvNc_le_N q) (stdNvU q ω) k (stdNvY q ω) - stdNvW q * stdNvAlpha q ω‖ ≤
          δ * ‖stdNvW q * stdNvAlpha q ω‖) ∧
    ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ruvEstimate (stdNvNc_le_N q) (stdNvU q ω)
        (stdNvAssays q - stdNvSamples q) (stdNvY q ω))
      (fun q ω ↦ stdNvW q * stdNvAlpha q ω) ∧
    ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ruvEstimate (stdNvNc_le_N q) (stdNvU q ω)
        (ruvDimHat (stdNvNc_le_N q) (stdNvU q ω) (stdNvY q ω) (stdNvAssays q - stdNvSamples q))
        (stdNvY q ω))
      (fun q ω ↦ stdNvW q * stdNvAlpha q ω) := by
  let hk₀ : 0 < 2 := Nat.two_pos
  have hnc_pos : ∃ c_nc > 0, ∀ᶠ q in atTop, c_nc * (stdNvN q : ℝ) ≤ (stdNvNc q : ℝ) :=
    ⟨1 / 2, by norm_num, Eventually.of_forall fun q ↦ by
      dsimp [stdNvN, stdNvNc]; push_cast; linarith⟩
  have hM : ∀ q, IsMappingMatrix (stdNvM q) := fun q ↦ isMap_pairMap (stdNvSamples q)
  have hn : Tendsto stdNvN atTop atTop := tendsto_atTop_mono (fun q ↦ show q ≤ stdNvN q by
    have h1 := le_self_pow₀ (by omega : 1 ≤ q + 2) (by omega : 4 ≠ 0); dsimp [stdNvN]; omega)
    tendsto_id
  have hms : Tendsto (fun q ↦ stdNvAssays q - stdNvSamples q) atTop atTop :=
    tendsto_atTop_mono (fun q ↦ show q ≤ stdNvAssays q - stdNvSamples q by
      dsimp [stdNvAssays, stdNvSamples]; omega) tendsto_id
  have hW_orth : ∀ᶠ q in atTop, (onesCol (stdNvAssays q))ᵀ * stdNvW q = 0 :=
    Eventually.of_forall fun q ↦ (twoBlockAlt_props (q + 2) ((q + 2 : ℝ) ^ 2)).1
  have hmin : ∀ q, lambdaMinWithin hk₀ (hM q) (stdNvW q) = 2 * (q + 2 : ℝ) ^ 5 :=
    fun q ↦ (stdNv_eigs q).1
  have hmax : ∀ q, lambdaMaxTotal hk₀ (stdNvW q) = 2 * (q + 2 : ℝ) ^ 5 :=
    fun q ↦ (stdNv_eigs q).2
  have hW_cond1 : ∃ C_W > 0, ∀ᶠ q in atTop, lambdaMaxTotal hk₀ (stdNvW q) ≤
      C_W * lambdaMinWithin hk₀ (hM q) (stdNvW q) :=
    ⟨1, one_pos, Eventually.of_forall fun q ↦ by rw [hmin q, hmax q, one_mul]⟩
  have hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin hk₀ (hM q) (stdNvW q)) atTop atTop := by
    simp_rw [hmin]
    exact tendsto_atTop_mono (fun q : ℕ ↦ show (q : ℝ) ≤ 2 * (q + 2 : ℝ) ^ 5 by
      have h1 : (q : ℝ) ≤ q + 2 := by linarith
      have h2 : (q + 2 : ℝ) ≤ (q + 2 : ℝ) ^ 5 := le_self_pow₀ (by linarith) (by omega)
      nlinarith) tendsto_natCast_atTop_atTop
  have hSigma : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hα : ∀ᶠ q in atTop,
      IsZeroMeanCovFourthMomentCols (stdNvAlpha q) rademacherArrayMeasure 1 1 :=
    Eventually.of_forall fun q ↦ isZeroMeanCovFourthMomentCols_rademacher 0 2 (stdNvN q)
  have hβ_nc : ∀ᶠ q in atTop, negControlSubmatrix (stdNvNc_le_N q) (stdNvBeta q) = 0 :=
    Eventually.of_forall fun q ↦ by ext i j; simp [negCtrl_eq, stdNvBeta]
  have hU : ∀ᶠ q in atTop, ∀ ω, IsRuvEigendecomp
      (repPerp (stdNvM q) * stdNvY q ω * (stdNvY q ω)ᵀ * repPerp (stdNvM q))
      (stdNvU q ω) (stdNvD q ω) :=
    Eventually.of_forall fun q ω ↦ (exists_isRuvEigendecomp (stdNvS_isHermitian q ω)).choose_spec
  have hm_rate : Tendsto (fun q ↦ (stdNvAssays q : ℝ) /
      (lambdaMinWithin hk₀ (hM q) (stdNvW q) * (stdNvN q : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero (fun q ↦ div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (lambdaMinWithin_nonneg hk₀ (hM q) (stdNvW q)) (Nat.cast_nonneg _)))
      (fun q ↦ ?_) (tendsto_inv_add_two_pow 8 (by omega))
    rw [hmin q]
    have hq : (0 : ℝ) < q + 2 := by positivity
    dsimp [stdNvAssays, stdNvSamples, stdNvN]; push_cast; rw [div_le_iff₀ (by positivity)]
    have hpow : ((q : ℝ) + 2)⁻¹ ^ 8 * (2 * (q + 2 : ℝ) ^ 5 * (2 * (q + 2 : ℝ) ^ 4)) =
        4 * (q + 2 : ℝ) := by field_simp [hq.ne']; ring
    linarith
  obtain ⟨hX₀_meas, hX₀_mean, hX₀_int4⟩ := rademacher_coord0_props
  have hε : ∀ᶠ q in atTop, IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure (stdNvEps q) :=
    Eventually.of_forall fun q ↦ rademacherMatrixSlice_isIIDZeroMeanFourthMomentEntries 1 _ _
  have hε_id : ∀ᶠ q in atTop, ∀ i j,
      IdentDistrib (fun ω ↦ stdNvEps q ω i j) (fun ω ↦ ω (0, 0, 0))
        rademacherArrayMeasure rademacherArrayMeasure :=
    Eventually.of_forall fun q i j ↦
      (identDistrib_rademacherMatrixSlice_entry 1 _ _ i j).trans
        (identDistrib_rademacher_eval (0, 0, 0)).symm
  have hY : ∀ᶠ q in atTop, ∀ ω, stdNvY q ω = onesCol (stdNvAssays q) * stdNvMu q +
      stdNvM q * stdNvX q * stdNvBeta q + stdNvW q * stdNvAlpha q ω + stdNvEps q ω :=
    Eventually.of_forall fun _ _ ↦ rfl
  have hnondeg : ∀ q, stdNvMu q ≠ 0 ∧ stdNvX q ≠ 0 ∧ stdNvBeta q ≠ 0 ∧ stdNvW q ≠ 0 := fun q ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := congrFun (congrFun h 0) ⟨0, by dsimp [stdNvN]; positivity⟩
      simp [stdNvMu] at this
    · intro h; have := congrFun (congrFun h ⟨0, by dsimp [stdNvSamples]; omega⟩) 0
      simp [stdNvX, onesCol_eq] at this
    · intro h
      have hpos : 0 < (q + 2) ^ 4 := by positivity
      have := congrFun (congrFun h 0) ⟨stdNvNc q, by dsimp [stdNvNc, stdNvN]; omega⟩
      simp [stdNvBeta] at this
    · intro h; have := congrFun (congrFun h ⟨0, by dsimp [stdNvAssays, stdNvSamples]; omega⟩) 0
      simp [stdNvW, twoBlockAlt] at this
      linarith [Nat.cast_nonneg (α := ℝ) q]
  exact ⟨hnondeg, hnc_pos, hM, hn, hms, hW_orth, stdNv_eigs, hW_cond1, hW_cond2, hSigma, hα, hβ_nc,
    hU, hm_rate, hX₀_meas, hX₀_mean, hX₀_int4, hε, hε_id,
    stdNv_xi_c_and_add_cond.1, stdNv_xi_c_and_add_cond.2,
    theorem1_known_k hk₀ stdNvNc_le_N hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc
      hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY,
    theorem2_underestimation hk₀ stdNvNc_le_N hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα
      hβ_nc hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY,
    theorem2_underestimation_inf hk₀ stdNvNc_le_N hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2
      hSigma hα hβ_nc hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY le_rfl,
    corollary1_ruvDimHat_ge_k0 hk₀ stdNvNc_le_N hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma
      hα hβ_nc hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY
      ((hms.eventually (eventually_ge_atTop 2)).mono fun _ h ↦ h),
    theorem3_uniform_ge_k0 hk₀ stdNvNc_le_N hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα
      hβ_nc hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY
      stdNv_xi_c_and_add_cond.1 stdNv_xi_c_and_add_cond.2,
    corollary2_k_max hk₀ stdNvNc_le_N hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc
      hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY
      stdNv_xi_c_and_add_cond.1 stdNv_xi_c_and_add_cond.2,
    theorem4_ruvDimHat_k_max hk₀ stdNvNc_le_N hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα
      hβ_nc hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY
      stdNv_xi_c_and_add_cond.1 stdNv_xi_c_and_add_cond.2⟩

end StandardRuvNonVacuity

/-! ### 4. Joint Non-Vacuity Witness for PRPS (`Theorem 5`: PRPS Theorems 1–4 & Corollaries 1–2) -/

section PrpsNonVacuity

/-- Pseudo-sample count `s_pr(q) = q + 2`. -/
abbrev prpsNvSpr (q : ℕ) : ℕ := q + 2
/-- Pseudo-assay count `m_pa(q) = 2(q + 2)`. -/
abbrev prpsNvMpa (q : ℕ) : ℕ := 2 * (q + 2)
/-- Real replicated sample count `s_rr(q) = 2(q + 2)`. -/
abbrev prpsNvSrr (q : ℕ) : ℕ := 2 * (q + 2)
/-- Real replicated assay count `m_rr(q) = 2 * s_rr(q) = 4(q + 2)`. -/
abbrev prpsNvMrr (q : ℕ) : ℕ := 2 * prpsNvSrr q
/-- Non-replicated assay count `s_nr(q) = 4(q + 2)`. -/
abbrev prpsNvSnr (q : ℕ) : ℕ := 4 * (q + 2)
/-- Negative-control genes `n_c(q) = 16(q + 2)^4`. -/
abbrev prpsNvNc (q : ℕ) : ℕ := 16 * (q + 2) ^ 4
/-- Total genes `n(q) = 32(q + 2)^4`. -/
abbrev prpsNvN (q : ℕ) : ℕ := 32 * (q + 2) ^ 4

theorem prpsNvNc_le_N (q : ℕ) : prpsNvNc q ≤ prpsNvN q := by dsimp [prpsNvNc, prpsNvN]; omega

/-- Pseudo-assay mapping matrix `M_pr(q) : 2(q+2) × (q+2)`. -/
def prpsNvMpr (q : ℕ) : Matrix (Fin (prpsNvMpa q)) (Fin (prpsNvSpr q)) ℝ :=
  pairMap (prpsNvSpr q)
/-- Real replicated mapping matrix `M_rr(q) : 4(q+2) × 2(q+2)`. -/
def prpsNvMrrMat (q : ℕ) : Matrix (Fin (prpsNvMrr q)) (Fin (prpsNvSrr q)) ℝ :=
  pairMap (prpsNvSrr q)
/-- Disjoint-pair PRPS averaging matrix `A_a(q)`. -/
noncomputable def prpsNvAa (q : ℕ) :
    Matrix (Fin (prpsNvMpa q)) (Fin (prpsNvMrr q + prpsNvSnr q)) ℝ :=
  disjointPairAa (prpsNvMpa q) (prpsNvMrr q) (prpsNvSnr q)
/-- Nonzero all-ones intercept row `μ(q) : 1 × n(q)`. -/
def prpsNvMu (q : ℕ) : Matrix (Fin 1) (Fin (prpsNvN q)) ℝ := Matrix.of fun _ _ ↦ 1
/-- Pseudo-sample biological covariate `X_pr(q) = 1_{s_pr}`. -/
def prpsNvXpr (q : ℕ) : Matrix (Fin (prpsNvSpr q)) (Fin 1) ℝ := onesCol (prpsNvSpr q)
/-- Initial biological covariate `X_0(q) = 1_{s_rr + s_nr}`. -/
def prpsNvX0 (q : ℕ) : Matrix (Fin (prpsNvSrr q + prpsNvSnr q)) (Fin 1) ℝ :=
  onesCol (prpsNvSrr q + prpsNvSnr q)
/-- Nonzero biological effect `β(q) : 1 × n(q)` (`0` on negative controls, `1` elsewhere). -/
def prpsNvBeta (q : ℕ) : Matrix (Fin 1) (Fin (prpsNvN q)) ℝ :=
  Matrix.of fun _ j ↦ if j.1 < prpsNvNc q then 0 else 1
/-- Initial factor matrix `W_0(q)` with orthogonal `±(q+2)^3` blocks on `m_rr` rows and `0` on
`s_nr` non-replicated rows. -/
noncomputable def prpsNvW0 (q : ℕ) : Matrix (Fin (prpsNvMrr q + prpsNvSnr q)) (Fin 2) ℝ :=
  stackRows (twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3)) 0
/-- Combined PRPS factor matrix `W(q) = prpsStack (A_a q) (W_0 q)`. -/
noncomputable def prpsNvW (q : ℕ) :
    Matrix (Fin ((prpsNvMpa q + prpsNvMrr q) + prpsNvSnr q)) (Fin 2) ℝ :=
  prpsStack (prpsNvAa q) (prpsNvW0 q)
/-- Standardized Rademacher factor loadings `α(q) : 2 × n(q)` on slice `0`. -/
def prpsNvAlpha (q : ℕ) (ω : RademacherArraySpace) : Matrix (Fin 2) (Fin (prpsNvN q)) ℝ :=
  rademacherMatrixSlice 0 2 (prpsNvN q) ω
/-- Standardized i.i.d. Rademacher error matrix `ε_0(q) : m_0(q) × n(q)` on slice `1`. -/
def prpsNvEps0 (q : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (prpsNvMrr q + prpsNvSnr q)) (Fin (prpsNvN q)) ℝ :=
  rademacherMatrixSlice 1 (prpsNvMrr q + prpsNvSnr q) (prpsNvN q) ω
/-- Initial PRPS data `Y_0(q) = 1_{m_0} μ(q) + M_0(q) X_0(q) β(q) + W_0(q) α(q) + ε_0(q)`. -/
noncomputable def prpsNvY0 (q : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (prpsNvMrr q + prpsNvSnr q)) (Fin (prpsNvN q)) ℝ :=
  onesCol (prpsNvMrr q + prpsNvSnr q) * prpsNvMu q +
    prpsM0 (prpsNvMrrMat q) (prpsNvSnr q) * prpsNvX0 q * prpsNvBeta q +
    prpsNvW0 q * prpsNvAlpha q ω + prpsNvEps0 q ω

private lemma prpsNvSr_isHermitian (q : ℕ) (ω : RademacherArraySpace) :
    (repPerp (prpsMr (prpsNvMpr q) (prpsNvMrrMat q)) *
      firstRows (prpsStack (prpsNvAa q) (prpsNvY0 q ω)) *
      (firstRows (prpsStack (prpsNvAa q) (prpsNvY0 q ω)))ᵀ *
      repPerp (prpsMr (prpsNvMpr q) (prpsNvMrrMat q))).IsHermitian := by
  let A := repPerp (prpsMr (prpsNvMpr q) (prpsNvMrrMat q)) *
    firstRows (prpsStack (prpsNvAa q) (prpsNvY0 q ω))
  have heq : repPerp (prpsMr (prpsNvMpr q) (prpsNvMrrMat q)) *
      firstRows (prpsStack (prpsNvAa q) (prpsNvY0 q ω)) *
      (firstRows (prpsStack (prpsNvAa q) (prpsNvY0 q ω)))ᵀ *
      repPerp (prpsMr (prpsNvMpr q) (prpsNvMrrMat q)) = A * Aᵀ := by
    simp only [A, Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc]
  exact heq ▸ (posSemidef_mul_transpose A).isHermitian

/-- Replicated-block eigenvector matrix `U_r(q, ω)` chosen via `exists_isRuvEigendecomp`. -/
noncomputable def prpsNvUr (q : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (prpsNvMpa q + prpsNvMrr q)) (Fin (prpsNvMpa q + prpsNvMrr q)) ℝ :=
  (exists_isRuvEigendecomp (prpsNvSr_isHermitian q ω)).choose
/-- Replicated-block ordered eigenvalues `d_r(q, ω)` paired with `prpsNvUr`. -/
noncomputable def prpsNvDr (q : ℕ) (ω : RademacherArraySpace)
    (i : Fin (prpsNvMpa q + prpsNvMrr q)) : ℝ :=
  (prpsNvSr_isHermitian q ω).eigenvalues₀ ⟨i.1, by simp⟩

private lemma prpsNvW_eq (q : ℕ) :
    prpsNvW q = stackRows (stackRows (0 : Matrix (Fin (prpsNvMpa q)) (Fin 2) ℝ)
      (twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3))) (0 : Matrix (Fin (prpsNvSnr q)) (Fin 2) ℝ) := by
  have hAaW0 : prpsNvAa q * prpsNvW0 q = 0 := by
    ext g a; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [prpsNvAa, disjointPairAa_apply, prpsNvW0]
    obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i
    · rw [finSumFinEquiv_apply_left]
      have hnot : ¬ (r.1 = prpsNvMrr q + 2 * g.1 ∨ r.1 = prpsNvMrr q + (2 * g.1 + 1)) := by omega
      simp only [Fin.val_castAdd, hnot, ↓reduceIte, zero_mul]
    · rw [finSumFinEquiv_apply_right, stackRows_natAdd]; simp
  rw [prpsNvW, prpsStack_def, hAaW0, prpsNvW0]
  ext i j; rw [prpsAssocRow_apply]
  rcases finSumFinEquiv.surjective i with ⟨r₁ | r₃, rfl⟩
  · rcases finSumFinEquiv.surjective r₁ with ⟨r₁₁ | r₁₂, rfl⟩
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, stackRows_castAdd,
        stackRows_castAdd, show Fin.cast (Nat.add_assoc (prpsNvMpa q) (prpsNvMrr q) (prpsNvSnr q))
          (Fin.castAdd (prpsNvSnr q) (Fin.castAdd (prpsNvMrr q) r₁₁)) =
          Fin.castAdd (prpsNvMrr q + prpsNvSnr q) r₁₁ from Fin.ext rfl, stackRows_castAdd]
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, stackRows_castAdd,
        stackRows_natAdd, show Fin.cast (Nat.add_assoc (prpsNvMpa q) (prpsNvMrr q) (prpsNvSnr q))
          (Fin.castAdd (prpsNvSnr q) (Fin.natAdd (prpsNvMpa q) r₁₂)) =
          Fin.natAdd (prpsNvMpa q) (Fin.castAdd (prpsNvSnr q) r₁₂) from Fin.ext rfl,
        stackRows_natAdd, stackRows_castAdd]
  · rw [finSumFinEquiv_apply_right, stackRows_natAdd, show Fin.cast (Nat.add_assoc (prpsNvMpa q)
        (prpsNvMrr q) (prpsNvSnr q)) (Fin.natAdd (prpsNvMpa q + prpsNvMrr q) r₃) =
        Fin.natAdd (prpsNvMpa q) (Fin.natAdd (prpsNvMrr q) r₃) from
          Fin.ext (by dsimp [prpsNvMpa, prpsNvMrr, prpsNvSrr, prpsNvSnr]; omega),
      stackRows_natAdd, stackRows_natAdd]

private lemma firstRows_prpsNvW_eq (q : ℕ) :
    firstRows (prpsNvW q) =
      stackRows (0 : Matrix (Fin (prpsNvMpa q)) (Fin 2) ℝ)
        (twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3)) := by
  rw [firstRows_def, prpsNvW_eq]; ext i j; rw [Matrix.submatrix_apply, id_eq, stackRows_castAdd]

private lemma prpsNv_eigs (q : ℕ) :
    let hMr := isMappingMatrix_prpsMr (isMap_pairMap (prpsNvSpr q)) (isMap_pairMap (prpsNvSrr q))
    (onesCol ((prpsNvMpa q + prpsNvMrr q) + prpsNvSnr q))ᵀ * prpsNvW q = 0 ∧
    lambdaMinWithin Nat.two_pos hMr (firstRows (prpsNvW q)) = 2 * (q + 2 : ℝ) ^ 7 ∧
    lambdaMaxTotal Nat.two_pos (firstRows (prpsNvW q)) = 2 * (q + 2 : ℝ) ^ 7 ∧
    lambdaMaxTotal Nat.two_pos (prpsNvW q) = 2 * (q + 2 : ℝ) ^ 7 := by
  intro hMr
  obtain ⟨h1A, hMA, hAA⟩ := twoBlockAlt_props (q + 2) ((q + 2 : ℝ) ^ 3)
  rw [show 2 * ((q + 2 : ℕ) : ℝ) * ((q + 2 : ℝ) ^ 3) ^ 2 = 2 * (q + 2 : ℝ) ^ 7 by
    push_cast; ring] at hAA
  have h1W : (onesCol ((prpsNvMpa q + prpsNvMrr q) + prpsNvSnr q))ᵀ * prpsNvW q = 0 := by
    ext z a; fin_cases z; rw [Matrix.mul_apply, Matrix.zero_apply]
    simp_rw [Matrix.transpose_apply, onesCol_eq, Matrix.of_apply, one_mul, prpsNvW_eq]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [stackRows_castAdd, stackRows_natAdd, Matrix.zero_apply, Finset.sum_const_zero,
      zero_add, add_zero]
    have hmid : ∑ x : Fin (prpsNvMrr q), twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3) x a =
        ((onesCol (2 * (2 * (q + 2))))ᵀ * twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3)) 0 a := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Matrix.transpose_apply, onesCol_eq, Matrix.of_apply, one_mul]
    rw [hmid, h1A, Matrix.zero_apply]
  have hMrWr : (prpsMr (prpsNvMpr q) (prpsNvMrrMat q))ᵀ * firstRows (prpsNvW q) = 0 := by
    rw [prpsMr_def, firstRows_prpsNvW_eq]; ext i a
    rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.zero_apply]
    have hL : ∑ x : Fin (prpsNvMpa q), (blockDiag (prpsNvMpr q) (prpsNvMrrMat q))ᵀ i
        (Fin.castAdd (prpsNvMrr q) x) *
        stackRows (0 : Matrix (Fin (prpsNvMpa q)) (Fin 2) ℝ)
          (twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3)) (Fin.castAdd (prpsNvMrr q) x) a = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [stackRows_castAdd]; simp
    rw [hL, zero_add]
    obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i
    · refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Matrix.transpose_apply, blockDiag_def, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, zero_mul]
    · have hR : ∑ x : Fin (prpsNvMrr q), (blockDiag (prpsNvMpr q) (prpsNvMrrMat q))ᵀ
          (finSumFinEquiv (Sum.inr r)) (Fin.natAdd (prpsNvMpa q) x) *
          stackRows (0 : Matrix (Fin (prpsNvMpa q)) (Fin 2) ℝ)
            (twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3)) (Fin.natAdd (prpsNvMpa q) x) a =
          ((prpsNvMrrMat q)ᵀ * twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3)) r a := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun x _ ↦ by
          rw [stackRows_natAdd, Matrix.transpose_apply, Matrix.transpose_apply, blockDiag_def,
            Matrix.submatrix_apply, Equiv.symm_apply_apply, ← finSumFinEquiv_apply_right,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]
      rw [hR, prpsNvMrrMat, hMA, Matrix.zero_apply]
  have hWr_gram : (firstRows (prpsNvW q))ᵀ * firstRows (prpsNvW q) =
      (2 * (q + 2 : ℝ) ^ 7) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [firstRows_prpsNvW_eq]
    have hgram : (stackRows (0 : Matrix (Fin (prpsNvMpa q)) (Fin 2) ℝ)
        (twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3)))ᵀ *
        stackRows (0 : Matrix (Fin (prpsNvMpa q)) (Fin 2) ℝ)
          (twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3)) =
        (twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3))ᵀ *
          twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3) := by
      ext a b; rw [Matrix.mul_apply, Fin.sum_univ_add]
      have h0 : ∑ x : Fin (prpsNvMpa q), (stackRows (0 : Matrix (Fin (prpsNvMpa q)) (Fin 2) ℝ)
          (twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3)))ᵀ a (Fin.castAdd (prpsNvMrr q) x) *
          stackRows (0 : Matrix (Fin (prpsNvMpa q)) (Fin 2) ℝ)
            (twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3)) (Fin.castAdd (prpsNvMrr q) x) b = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [Matrix.transpose_apply, stackRows_castAdd]; simp
      rw [h0, zero_add, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Matrix.transpose_apply,
          Matrix.transpose_apply]; congr 1 <;> exact stackRows_natAdd _ _ x _
    rw [hgram, hAA]
  have hW_gram : (prpsNvW q)ᵀ * prpsNvW q =
      (2 * (q + 2 : ℝ) ^ 7) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hsplit : (prpsNvW q)ᵀ * prpsNvW q = (firstRows (prpsNvW q))ᵀ * firstRows (prpsNvW q) := by
      conv_lhs => rw [prpsNvW_eq]
      conv_rhs => rw [firstRows_prpsNvW_eq]
      ext a b; rw [Matrix.mul_apply, Fin.sum_univ_add]
      have hbot : ∑ x : Fin (prpsNvSnr q), (stackRows (stackRows
          (0 : Matrix (Fin (prpsNvMpa q)) (Fin 2) ℝ) (twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3)))
          (0 : Matrix (Fin (prpsNvSnr q)) (Fin 2) ℝ))ᵀ a
          (Fin.natAdd (prpsNvMpa q + prpsNvMrr q) x) *
          stackRows (stackRows (0 : Matrix (Fin (prpsNvMpa q)) (Fin 2) ℝ)
            (twoBlockAlt (q + 2) ((q + 2 : ℝ) ^ 3)))
            (0 : Matrix (Fin (prpsNvSnr q)) (Fin 2) ℝ)
            (Fin.natAdd (prpsNvMpa q + prpsNvMrr q) x) b = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [Matrix.transpose_apply, stackRows_natAdd]; simp
      rw [hbot, add_zero, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Matrix.transpose_apply,
          Matrix.transpose_apply]; congr 1 <;> exact stackRows_castAdd _ _ x _
    rw [hsplit, hWr_gram]
  obtain ⟨hmin, hmax_wr⟩ := eigs_eq_of_gram_eq_smul_one Nat.two_pos hMr (firstRows (prpsNvW q))
    (by positivity) hMrWr hWr_gram
  have hmax_w : lambdaMaxTotal Nat.two_pos (prpsNvW q) = 2 * (q + 2 : ℝ) ^ 7 := by
    refine le_antisymm ?_ (hmin.symm.trans_le
      (lambdaMinWithin_firstRows_le_lambdaMaxTotal Nat.two_pos hMr (prpsNvW q)))
    rw [lambdaMaxTotal_eq_sq_l2_opNorm, ← l2_opNorm_transpose_mul_self, hW_gram, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) Matrix.l2_opNorm_one_le
  exact ⟨h1W, hmin, hmax_wr, hmax_w⟩

private lemma prpsNv_xi_rc_and_add_cond :
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      let W_r := firstRows (prpsNvW q)
      let ε_rc := negControlSubmatrix (prpsNvNc_le_N q)
        (firstRows (prpsStack (prpsNvAa q) (prpsNvEps0 q ω)))
      let ξ_rc := W_r * negControlSubmatrix (prpsNvNc_le_N q) (prpsNvAlpha q ω) + ε_rc
      (ξ_rc * ξ_rcᵀ).PosDef) ∧
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      let W_r := firstRows (prpsNvW q)
      let ε_r := firstRows (prpsStack (prpsNvAa q) (prpsNvEps0 q ω))
      let ξ_rc := W_r * negControlSubmatrix (prpsNvNc_le_N q) (prpsNvAlpha q ω) +
        negControlSubmatrix (prpsNvNc_le_N q) ε_r
      let ξ_rd := W_r * nonControlSubmatrix (prpsNvNc_le_N q) (prpsNvAlpha q ω) +
        nonControlSubmatrix (prpsNvNc_le_N q) ε_r
      ‖(CFC.sqrt (ξ_rc * ξ_rcᵀ))⁻¹ * (ξ_rd * ξ_rdᵀ) * (CFC.sqrt (ξ_rc * ξ_rcᵀ))⁻¹‖)
      (fun _ ↦ 1) := by
  have hnc_top : Tendsto prpsNvNc atTop atTop := tendsto_atTop_mono (fun q ↦ show q ≤ prpsNvNc q by
    have h1 := le_self_pow₀ (by omega : 1 ≤ q + 2) (by omega : 4 ≠ 0); dsimp [prpsNvNc]; omega)
    tendsto_id
  have hmr_rate : Tendsto (fun q ↦ (prpsNvMpa q + prpsNvMrr q : ℝ) ^ 2 / (prpsNvNc q : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun q ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (fun q ↦ ?_)
      (by simpa only [mul_zero] using
        (tendsto_inv_add_two_pow 2 (by omega)).const_mul (36 / 16 : ℝ))
    have hq : (0 : ℝ) < q + 2 := by positivity
    dsimp [prpsNvMpa, prpsNvMrr, prpsNvSrr, prpsNvNc]; push_cast; rw [div_le_iff₀ (by positivity)]
    exact le_of_eq (calc (2 * (q + 2 : ℝ) + 2 * (2 * (q + 2))) ^ 2 = 36 * (q + 2 : ℝ) ^ 2 := by ring
      _ = 36 / 16 * (q + 2 : ℝ)⁻¹ ^ 2 * (16 * (q + 2 : ℝ) ^ 4) := by field_simp [hq.ne'])
  have hmr_pos : ∀ᶠ q in atTop, 0 < prpsNvMpa q + prpsNvMrr q :=
    Eventually.of_forall fun q ↦ by dsimp [prpsNvMpa, prpsNvMrr, prpsNvSrr]; omega
  have hnc_pos : ∀ᶠ q in atTop, 0 < prpsNvNc q :=
    Eventually.of_forall fun q ↦ by dsimp [prpsNvNc]; positivity
  refine ⟨(posDef_xi_rc_and_conj_bound_rademacher 0 1 2 Nat.two_pos (by omega)
      prpsNvMpa prpsNvMrr prpsNvSnr prpsNvN prpsNvNc prpsNvNc_le_N
      (fun q ↦ by dsimp [prpsNvMpa, prpsNvSnr]; omega) hmr_pos hnc_pos hnc_top hmr_rate
      (fun q ↦ firstRows (prpsNvW q))).1,
    hadd_cond_rademacher 0 1 2 Nat.two_pos (by omega)
      prpsNvMpa prpsNvMrr prpsNvSnr prpsNvN prpsNvNc prpsNvNc_le_N
      (fun q ↦ by dsimp [prpsNvMpa, prpsNvSnr]; omega) hmr_pos hnc_pos hnc_top hmr_rate 2
      (by norm_num) (Eventually.of_forall fun q ↦ by dsimp [prpsNvN, prpsNvNc]; push_cast; linarith)
      (fun q ↦ firstRows (prpsNvW q))⟩

/-- **Joint Non-Vacuity Witness for PRPS (`Theorem 5`)**: constructs a non-degenerate Rademacher
PRPS asymptotic sequence (`k₀ = 2`) jointly satisfying every assumption of Theorem 5 (PRPS
Theorems 1–4 and Corollaries 1–2, including both `hWr_cond1` and `hW_cond1` with `C_W = 1`,
`hm0_rate`, `hξrc_pd`, and `hadd_cond`) and applies them to deduce PRPS `ApproxUnwantedVariation`
at `k = 2`, `k = m_r - s_r`, and `ruvDimHat ... (m_r - s_r)`. -/
theorem prps_joint_nonvacuity :
    let U := fun q ω ↦ blockDiag (prpsNvUr q ω)
      (1 : Matrix (Fin (prpsNvSnr q)) (Fin (prpsNvSnr q)) ℝ)
    let W := prpsNvW
    let Y := fun q ω ↦ prpsStack (prpsNvAa q) (prpsNvY0 q ω)
    let m_r := fun q ↦ prpsNvMpa q + prpsNvMrr q
    let s_r := fun q ↦ prpsNvSpr q + prpsNvSrr q
    (∀ q, prpsNvMu q ≠ 0 ∧ prpsNvXpr q ≠ 0 ∧ prpsNvX0 q ≠ 0 ∧ prpsNvBeta q ≠ 0 ∧
      prpsNvW0 q ≠ 0) ∧
    (∃ c_nc > 0, ∀ᶠ q in atTop, c_nc * (prpsNvN q : ℝ) ≤ (prpsNvNc q : ℝ)) ∧
    (∀ q, IsMappingMatrix (prpsNvMpr q)) ∧
    (∀ q, IsMappingMatrix (prpsNvMrrMat q)) ∧
    (∀ᶠ q in atTop, IsAveragingMatrix 2 1 (prpsNvAa q)) ∧
    (∀ᶠ q in atTop, prpsNvAa q * (prpsM0 (prpsNvMrrMat q) (prpsNvSnr q) * prpsNvX0 q) =
      prpsNvMpr q * prpsNvXpr q) ∧
    Tendsto prpsNvN atTop atTop ∧
    Tendsto (fun q ↦ m_r q - s_r q) atTop atTop ∧
    Tendsto (fun q ↦ ((prpsNvMrr q + prpsNvSnr q : ℕ) : ℝ) /
      (lambdaMinWithin Nat.two_pos
        (isMappingMatrix_prpsMr (isMap_pairMap (prpsNvSpr q)) (isMap_pairMap (prpsNvSrr q)))
        (firstRows (W q)) * (prpsNvN q : ℝ))) atTop (𝓝 0) ∧
    (∀ᶠ q in atTop, (onesCol ((prpsNvMpa q + prpsNvMrr q) + prpsNvSnr q))ᵀ * W q = 0) ∧
    (∃ C_W > 0, ∀ᶠ q in atTop, lambdaMaxTotal Nat.two_pos (firstRows (W q)) ≤
      C_W * lambdaMinWithin Nat.two_pos
        (isMappingMatrix_prpsMr (isMap_pairMap (prpsNvSpr q)) (isMap_pairMap (prpsNvSrr q)))
        (firstRows (W q))) ∧
    (∃ C_W > 0, ∀ᶠ q in atTop, lambdaMaxTotal Nat.two_pos (W q) ≤
      C_W * lambdaMinWithin Nat.two_pos
        (isMappingMatrix_prpsMr (isMap_pairMap (prpsNvSpr q)) (isMap_pairMap (prpsNvSrr q)))
        (firstRows (W q))) ∧
    Tendsto (fun q ↦ lambdaMinWithin Nat.two_pos
      (isMappingMatrix_prpsMr (isMap_pairMap (prpsNvSpr q)) (isMap_pairMap (prpsNvSrr q)))
      (firstRows (W q))) atTop atTop ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
    (∀ᶠ q in atTop, IsZeroMeanCovFourthMomentCols (prpsNvAlpha q) rademacherArrayMeasure 1 1) ∧
    (∀ᶠ q in atTop, IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure (prpsNvEps0 q)) ∧
    (∀ᶠ q in atTop, ∀ i j, IdentDistrib (fun ω ↦ prpsNvEps0 q ω i j) (fun ω ↦ ω (0, 0, 0))
      rademacherArrayMeasure rademacherArrayMeasure) ∧
    (∀ᶠ q in atTop, negControlSubmatrix (prpsNvNc_le_N q) (prpsNvBeta q) = 0) ∧
    (∀ᶠ q in atTop, ∀ ω, IsRuvEigendecomp
      (repPerp (prpsMr (prpsNvMpr q) (prpsNvMrrMat q)) *
        firstRows (prpsStack (prpsNvAa q) (prpsNvY0 q ω)) *
        (firstRows (prpsStack (prpsNvAa q) (prpsNvY0 q ω)))ᵀ *
        repPerp (prpsMr (prpsNvMpr q) (prpsNvMrrMat q)))
      (prpsNvUr q ω) (prpsNvDr q ω)) ∧
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      let W_r := firstRows (W q)
      let ε_rc := negControlSubmatrix (prpsNvNc_le_N q)
        (firstRows (prpsStack (prpsNvAa q) (prpsNvEps0 q ω)))
      let ξ_rc := W_r * negControlSubmatrix (prpsNvNc_le_N q) (prpsNvAlpha q ω) + ε_rc
      (ξ_rc * ξ_rcᵀ).PosDef) ∧
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      let W_r := firstRows (W q)
      let ε_r := firstRows (prpsStack (prpsNvAa q) (prpsNvEps0 q ω))
      let ξ_rc := W_r * negControlSubmatrix (prpsNvNc_le_N q) (prpsNvAlpha q ω) +
        negControlSubmatrix (prpsNvNc_le_N q) ε_r
      let ξ_rd := W_r * nonControlSubmatrix (prpsNvNc_le_N q) (prpsNvAlpha q ω) +
        nonControlSubmatrix (prpsNvNc_le_N q) ε_r
      ‖(CFC.sqrt (ξ_rc * ξ_rcᵀ))⁻¹ * (ξ_rd * ξ_rdᵀ) * (CFC.sqrt (ξ_rc * ξ_rcᵀ))⁻¹‖)
      (fun _ ↦ 1) ∧
    ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ruvEstimate (prpsNvNc_le_N q) (U q ω) 2 (Y q ω))
      (fun q ω ↦ W q * prpsNvAlpha q ω) ∧
    (∃ δ₁ > 0, WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      δ₁ * (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.minEigenvalue *
        lambdaMinWithin Nat.two_pos
          (isMappingMatrix_prpsMr (isMap_pairMap (prpsNvSpr q)) (isMap_pairMap (prpsNvSrr q)))
          (firstRows (W q)) * (prpsNvN q : ℝ) ≤
        (Finset.Ico 1 2).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, Nat.one_lt_two⟩⟩ fun k ↦
          frobNormSq (ruvEstimate (prpsNvNc_le_N q) (U q ω) 2 (Y q ω)) -
            frobNormSq (ruvEstimate (prpsNvNc_le_N q) (U q ω) k (Y q ω))) ∧
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      2 ≤ ruvDimHat (prpsNvNc_le_N q) (U q ω) (Y q ω) (m_r q - s_r q)) ∧
    (∀ δ : ℝ, 0 < δ → WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      ∀ k, 2 ≤ k → k ≤ m_r q - s_r q →
        ‖ruvEstimate (prpsNvNc_le_N q) (U q ω) k (Y q ω) - W q * prpsNvAlpha q ω‖ ≤
          δ * ‖W q * prpsNvAlpha q ω‖) ∧
    ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ruvEstimate (prpsNvNc_le_N q) (U q ω) (m_r q - s_r q) (Y q ω))
      (fun q ω ↦ W q * prpsNvAlpha q ω) ∧
    ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ruvEstimate (prpsNvNc_le_N q) (U q ω)
        (ruvDimHat (prpsNvNc_le_N q) (U q ω) (Y q ω) (m_r q - s_r q)) (Y q ω))
      (fun q ω ↦ W q * prpsNvAlpha q ω) := by
  dsimp only
  let hk₀ : 0 < 2 := Nat.two_pos
  have hnc_pos : ∃ c_nc > 0, ∀ᶠ q in atTop, c_nc * (prpsNvN q : ℝ) ≤ (prpsNvNc q : ℝ) :=
    ⟨1 / 2, by norm_num, Eventually.of_forall fun q ↦ by
      dsimp [prpsNvN, prpsNvNc]; push_cast; linarith⟩
  have hM_pr : ∀ q, IsMappingMatrix (prpsNvMpr q) := fun q ↦ isMap_pairMap (prpsNvSpr q)
  have hM_rr : ∀ q, IsMappingMatrix (prpsNvMrrMat q) := fun q ↦ isMap_pairMap (prpsNvSrr q)
  have hA_a : ∀ᶠ q in atTop, IsAveragingMatrix 2 1 (prpsNvAa q) :=
    Eventually.of_forall fun q ↦ isAveragingMatrix_disjointPairAa (by
      dsimp [prpsNvMpa, prpsNvSnr]; omega)
  have hAa : ∀ᶠ q in atTop, prpsNvAa q * (prpsM0 (prpsNvMrrMat q) (prpsNvSnr q) * prpsNvX0 q) =
      prpsNvMpr q * prpsNvXpr q :=
    Eventually.of_forall fun q ↦ disjointPairAa_mul_prpsM0_onesCol
      (by dsimp [prpsNvMpa, prpsNvSnr]; omega) (hM_pr q) (hM_rr q)
  have hn : Tendsto prpsNvN atTop atTop := tendsto_atTop_mono (fun q ↦ show q ≤ prpsNvN q by
    have h1 := le_self_pow₀ (by omega : 1 ≤ q + 2) (by omega : 4 ≠ 0); dsimp [prpsNvN]; omega)
    tendsto_id
  have hms_r : Tendsto (fun q ↦ (prpsNvMpa q + prpsNvMrr q) - (prpsNvSpr q + prpsNvSrr q))
      atTop atTop :=
    tendsto_atTop_mono (fun q ↦ show q ≤
      (prpsNvMpa q + prpsNvMrr q) - (prpsNvSpr q + prpsNvSrr q) by
      dsimp [prpsNvMpa, prpsNvMrr, prpsNvSpr, prpsNvSrr]; omega) tendsto_id
  have hmin : ∀ q, lambdaMinWithin hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
      (firstRows (prpsNvW q)) = 2 * (q + 2 : ℝ) ^ 7 := fun q ↦ (prpsNv_eigs q).2.1
  have hmax_r : ∀ q, lambdaMaxTotal hk₀ (firstRows (prpsNvW q)) = 2 * (q + 2 : ℝ) ^ 7 :=
    fun q ↦ (prpsNv_eigs q).2.2.1
  have hmax_w : ∀ q, lambdaMaxTotal hk₀ (prpsNvW q) = 2 * (q + 2 : ℝ) ^ 7 :=
    fun q ↦ (prpsNv_eigs q).2.2.2
  have hm0_rate : Tendsto (fun q ↦ ((prpsNvMrr q + prpsNvSnr q : ℕ) : ℝ) /
      (lambdaMinWithin hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
        (firstRows (prpsNvW q)) * (prpsNvN q : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero (fun q ↦ div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (lambdaMinWithin_nonneg hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
          (firstRows (prpsNvW q))) (Nat.cast_nonneg _)))
      (fun q ↦ ?_) (tendsto_inv_add_two_pow 10 (by omega))
    rw [hmin q]
    have hq : (0 : ℝ) < q + 2 := by positivity
    dsimp [prpsNvMrr, prpsNvSrr, prpsNvSnr, prpsNvN]; push_cast; rw [div_le_iff₀ (by positivity)]
    have hpow : ((q : ℝ) + 2)⁻¹ ^ 10 * (2 * (q + 2 : ℝ) ^ 7 * (32 * (q + 2 : ℝ) ^ 4)) =
        64 * (q + 2 : ℝ) := by field_simp [hq.ne']; ring
    linarith
  have hW_orth : ∀ᶠ q in atTop,
      (onesCol ((prpsNvMpa q + prpsNvMrr q) + prpsNvSnr q))ᵀ * prpsNvW q = 0 :=
    Eventually.of_forall fun q ↦ (prpsNv_eigs q).1
  have hWr_cond1 : ∃ C_W > 0, ∀ᶠ q in atTop,
      lambdaMaxTotal hk₀ (firstRows (prpsNvW q)) ≤
        C_W * lambdaMinWithin hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
          (firstRows (prpsNvW q)) :=
    ⟨1, one_pos, Eventually.of_forall fun q ↦ by rw [hmin q, hmax_r q, one_mul]⟩
  have hW_cond1 : ∃ C_W > 0, ∀ᶠ q in atTop,
      lambdaMaxTotal hk₀ (prpsNvW q) ≤
        C_W * lambdaMinWithin hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
          (firstRows (prpsNvW q)) :=
    ⟨1, one_pos, Eventually.of_forall fun q ↦ by rw [hmin q, hmax_w q, one_mul]⟩
  have hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin hk₀
      (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q)) (firstRows (prpsNvW q))) atTop atTop := by
    simp_rw [hmin]
    exact tendsto_atTop_mono (fun q : ℕ ↦ show (q : ℝ) ≤ 2 * (q + 2 : ℝ) ^ 7 by
      have h1 : (q : ℝ) ≤ q + 2 := by linarith
      have h2 : (q + 2 : ℝ) ≤ (q + 2 : ℝ) ^ 7 := le_self_pow₀ (by linarith) (by omega)
      nlinarith) tendsto_natCast_atTop_atTop
  have hSigma : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hα : ∀ᶠ q in atTop,
      IsZeroMeanCovFourthMomentCols (prpsNvAlpha q) rademacherArrayMeasure 1 1 :=
    Eventually.of_forall fun q ↦ isZeroMeanCovFourthMomentCols_rademacher 0 2 (prpsNvN q)
  obtain ⟨hX₀_meas, hX₀_mean, hX₀_int4⟩ := rademacher_coord0_props
  have hε₀ : ∀ᶠ q in atTop,
      IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure (prpsNvEps0 q) :=
    Eventually.of_forall fun q ↦ rademacherMatrixSlice_isIIDZeroMeanFourthMomentEntries 1 _ _
  have hε₀_id : ∀ᶠ q in atTop, ∀ i j,
      IdentDistrib (fun ω ↦ prpsNvEps0 q ω i j) (fun ω ↦ ω (0, 0, 0))
        rademacherArrayMeasure rademacherArrayMeasure :=
    Eventually.of_forall fun q i j ↦
      (identDistrib_rademacherMatrixSlice_entry 1 _ _ i j).trans
        (identDistrib_rademacher_eval (0, 0, 0)).symm
  have hY₀ : ∀ᶠ q in atTop, ∀ ω, prpsNvY0 q ω = onesCol (prpsNvMrr q + prpsNvSnr q) * prpsNvMu q +
      prpsM0 (prpsNvMrrMat q) (prpsNvSnr q) * prpsNvX0 q * prpsNvBeta q +
      prpsNvW0 q * prpsNvAlpha q ω + prpsNvEps0 q ω :=
    Eventually.of_forall fun _ _ ↦ rfl
  have hβ_nc : ∀ᶠ q in atTop, negControlSubmatrix (prpsNvNc_le_N q) (prpsNvBeta q) = 0 :=
    Eventually.of_forall fun q ↦ by ext i j; simp [negCtrl_eq, prpsNvBeta]
  have hU_r : ∀ᶠ q in atTop, ∀ ω, IsRuvEigendecomp
      (repPerp (prpsMr (prpsNvMpr q) (prpsNvMrrMat q)) *
        firstRows (prpsStack (prpsNvAa q) (prpsNvY0 q ω)) *
        (firstRows (prpsStack (prpsNvAa q) (prpsNvY0 q ω)))ᵀ *
        repPerp (prpsMr (prpsNvMpr q) (prpsNvMrrMat q)))
      (prpsNvUr q ω) (prpsNvDr q ω) :=
    Eventually.of_forall fun q ω ↦ (exists_isRuvEigendecomp (prpsNvSr_isHermitian q ω)).choose_spec
  have hnondeg : ∀ q, prpsNvMu q ≠ 0 ∧ prpsNvXpr q ≠ 0 ∧ prpsNvX0 q ≠ 0 ∧ prpsNvBeta q ≠ 0 ∧
      prpsNvW0 q ≠ 0 := fun q ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrFun (congrFun h 0) ⟨0, by dsimp [prpsNvN]; positivity⟩
      simp [prpsNvMu] at this
    · intro h; have := congrFun (congrFun h ⟨0, by dsimp [prpsNvSpr]; omega⟩) 0
      simp [prpsNvXpr, onesCol_eq] at this
    · intro h; have := congrFun (congrFun h ⟨0, by dsimp [prpsNvSrr, prpsNvSnr]; omega⟩) 0
      simp [prpsNvX0, onesCol_eq] at this
    · intro h
      have hpos : 0 < (q + 2) ^ 4 := by positivity
      have := congrFun (congrFun h 0) ⟨prpsNvNc q, by dsimp [prpsNvNc, prpsNvN]; omega⟩
      simp [prpsNvBeta] at this
    · intro h; have := congrFun (congrFun h
        (Fin.castAdd (prpsNvSnr q) ⟨0, by dsimp [prpsNvMrr, prpsNvSrr]; omega⟩)) 0
      rw [prpsNvW0, stackRows_castAdd] at this; simp [twoBlockAlt] at this
      linarith [Nat.cast_nonneg (α := ℝ) q]
  exact ⟨hnondeg, hnc_pos, hM_pr, hM_rr, hA_a, hAa, hn, hms_r, hm0_rate, hW_orth, hWr_cond1,
    hW_cond1, hW_cond2, hSigma, hα, hε₀, hε₀_id, hβ_nc, hU_r,
    prpsNv_xi_rc_and_add_cond.1, prpsNv_xi_rc_and_add_cond.2,
    theorem5_prps_theorem1 hk₀ prpsNvNc_le_N hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate
      hW_orth hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r,
    theorem5_prps_theorem2_inf hk₀ prpsNvNc_le_N hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate
      hW_orth hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r hW_cond1
      le_rfl,
    theorem5_prps_corollary1_ruvDimHat hk₀ prpsNvNc_le_N hnc_pos hM_pr hM_rr hA_a hAa hn hms_r
      hm0_rate hW_orth hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r
      hW_cond1 ((hms_r.eventually (eventually_ge_atTop 2)).mono fun _ h ↦ h),
    theorem5_prps_theorem3_uniform hk₀ prpsNvNc_le_N hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate
      hW_orth hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r
      prpsNv_xi_rc_and_add_cond.1 prpsNv_xi_rc_and_add_cond.2,
    theorem5_prps_corollary2_k_max hk₀ prpsNvNc_le_N hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate
      hW_orth hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r
      prpsNv_xi_rc_and_add_cond.1 prpsNv_xi_rc_and_add_cond.2,
    theorem5_prps_theorem4_ruvDimHat hk₀ prpsNvNc_le_N hnc_pos hM_pr hM_rr hA_a hAa hn
      hms_r hm0_rate hW_orth hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id
      hY₀ hβ_nc hU_r prpsNv_xi_rc_and_add_cond.1 prpsNv_xi_rc_and_add_cond.2
      ((hms_r.eventually (eventually_ge_atTop 2)).mono fun _ h ↦ ⟨h, le_rfl⟩)⟩

end PrpsNonVacuity

end Papers.arxiv_2310_01918
