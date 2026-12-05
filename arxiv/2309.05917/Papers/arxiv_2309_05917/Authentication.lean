module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Peyriere, Fengxia Liu, Zhiyong
   Zheng, Zixian Gong, "Public key cryptosystems based on Iterated Functions Systems",
   arXiv:2309.05917, https://arxiv.org/abs/2309.05917. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05917.ProjectiveCrypto

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Message Authentication and Integrity Protocol

Formalization of Section 4 (`main.tex:334-352`) of Peyriere, Liu, Zheng, and Gong, *Public key
cryptosystems based on Iterated Functions Systems* (`arXiv:2309.05917`).

## Main definitions

* `Papers.arxiv_2309_05917.authChallenge`: Alice's challenge matrix
  $\Phi_{B', w'} \Phi_{B', w''} = \Phi_{B', w' w''}$ (`main.tex:349`).
* `Papers.arxiv_2309_05917.authMask`: Bob's authenticated ciphertext
  $C' = \Phi_{B', w'} C \Phi_{B', w''}$ (`main.tex:350`).
* `Papers.arxiv_2309_05917.authUnmask`: Alice's recovery
  $C = \Phi_{B', w'}^{-1} C' \Phi_{B', w''}^{-1}$ (`main.tex:350`).

## Main results

* `Papers.arxiv_2309_05917.abs_det_le_matNormV_pow` and
  `Papers.arxiv_2309_05917.not_dvd_det_of_norm_bound`: determinant bound showing
  $p \nmid \det(A'_j)$ holds automatically whenever $n' \ge d + 1$ and $p$ satisfies the
  Section 3.2 operator-norm bound.
* `Papers.arxiv_2309_05917.auth_bob_extracts_challenge`: Bob decrypts Alice's challenge
  $\Phi_{B', w' w''}$ and recovers $(w', w'')$ identically.
* `Papers.arxiv_2309_05917.auth_unmask_mask`: Alice unmasks $C' = \Phi_{B', w'} C \Phi_{B', w''}$
  to recover $C$ identically whenever $p \nmid \det(A'_j)$.
* `Papers.arxiv_2309_05917.auth_full_roundtrip`: end-to-end correctness of the two-party
  challenge, masking, unmasking, and decryption protocol.
* `Papers.arxiv_2309_05917.section4_nonvacuity_witness`: concrete joint non-vacuity witness
  instantiating the complete Section 4 protocol.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2309_05917

section DeterminantBound

variable {d : ℕ}

/-- Elementary column-sum determinant bound $|\det(M)| \le \|M\|_v^{d + 1}$ for real
$(d + 1) \times (d + 1)$ matrices. -/
theorem abs_det_le_matNormV_pow (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    |M.det| ≤ matNormV M ^ (d + 1) := by
  have h1 : |M.det| ≤ ∑ σ : Equiv.Perm (Fin (d + 1)), ∏ i : Fin (d + 1), |M (σ i) i| := by
    rw [Matrix.det_apply]
    calc
      |∑ σ : Equiv.Perm (Fin (d + 1)), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (d + 1), M (σ i) i|
          ≤ ∑ σ : Equiv.Perm (Fin (d + 1)),
              |(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (d + 1), M (σ i) i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : Equiv.Perm (Fin (d + 1)), ∏ i : Fin (d + 1), |M (σ i) i| := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [zsmul_eq_mul, abs_mul]
            have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [hsign, one_mul, Finset.abs_prod]
  let emb : Equiv.Perm (Fin (d + 1)) ↪ (Fin (d + 1) → Fin (d + 1)) :=
    ⟨fun σ ↦ (σ : Fin (d + 1) → Fin (d + 1)), fun _ _ h ↦ Equiv.coe_fn_injective h⟩
  have h2 : (∑ σ : Equiv.Perm (Fin (d + 1)), ∏ i : Fin (d + 1), |M (σ i) i|) ≤
      ∑ f : Fin (d + 1) → Fin (d + 1), ∏ i : Fin (d + 1), |M (f i) i| := by
    have hmap : (∑ σ : Equiv.Perm (Fin (d + 1)), ∏ i : Fin (d + 1), |M (σ i) i|) =
        ∑ f ∈ Finset.univ.map emb, ∏ i : Fin (d + 1), |M (f i) i| :=
      (Finset.sum_map Finset.univ emb (fun f ↦ ∏ i : Fin (d + 1), |M (f i) i|)).symm
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun f _ _ ↦ Finset.prod_nonneg fun i _ ↦ abs_nonneg _)
  have h3 : (∑ f : Fin (d + 1) → Fin (d + 1), ∏ i : Fin (d + 1), |M (f i) i|) =
      ∏ i : Fin (d + 1), ∑ j : Fin (d + 1), |M j i| := by
    rw [Fintype.prod_sum]
  have h4 : (∏ i : Fin (d + 1), ∑ j : Fin (d + 1), |M j i|) ≤ matNormV M ^ (d + 1) := by
    calc
      (∏ i : Fin (d + 1), ∑ j : Fin (d + 1), |M j i|)
          ≤ ∏ _ : Fin (d + 1), matNormV M := by
            have hle : ∀ s : Finset (Fin (d + 1)),
                (∏ i ∈ s, ∑ j : Fin (d + 1), |M j i|) ≤ ∏ _ ∈ s, matNormV M := by
              intro s
              classical
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul (sum_abs_col_le_matNormV M a) ih
                  (Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
                  (matNormV_nonneg M)
            exact hle Finset.univ
      _ = matNormV M ^ (d + 1) := by simp
  exact h1.trans (h2.trans (h3.le.trans h4))

/-- Row-sum determinant bound $|\det(M)| \le \|M\|_h^{d + 1}$ via transposition. -/
theorem abs_det_le_matNormH_pow (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    |M.det| ≤ matNormH M ^ (d + 1) := by
  rw [← Matrix.det_transpose]
  simpa [matNormV_eq_matNormH_transpose, Matrix.transpose_transpose] using
    abs_det_le_matNormV_pow Mᵀ

private theorem le_univ_sup'_auth {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (i : α) :
    f i ≤ Finset.univ.sup' Finset.univ_nonempty f :=
  Finset.le_sup' f (Finset.mem_univ i)

/-- Automatic mod-$p$ invertibility under the Section 3.2 norm bound: whenever $n' \ge d + 1$ and
$p > 2 \max_i \max(\|A'_i\|_h^{n'}, \|A'_i\|_v^{n'})$ for invertible integer matrices $A'_i$, we
automatically have $p \nmid \det(A'_j)$ for every $j$. -/
theorem not_dvd_det_of_norm_bound {ν' n' p : ℕ} (hν' : 0 < ν') (hn' : d + 1 ≤ n')
    {A' : Fin ν' → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hA' : ∀ j, (A' j).det ≠ 0)
    (hp : 2 * max
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν'⟩⟩)
          (fun i : Fin ν' ↦ matNormH ((A' i).map (Int.castRingHom ℝ)) ^ n'))
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν'⟩⟩)
          (fun i : Fin ν' ↦ matNormV ((A' i).map (Int.castRingHom ℝ)) ^ n')) < (p : ℝ))
    (j : Fin ν') : ¬ ((p : ℤ) ∣ (A' j).det) := by
  have h1 : 1 ≤ matNormH ((A' j).map (Int.castRingHom ℝ)) :=
    one_le_matNormH_of_int_det_ne_zero (hA' j)
  have hdet_real : |((A' j).det : ℝ)| < (p : ℝ) := by
    have hmap_det : ((A' j).map (Int.castRingHom ℝ)).det = ((A' j).det : ℝ) := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    have hpow_le : matNormH ((A' j).map (Int.castRingHom ℝ)) ^ (d + 1) ≤
        matNormH ((A' j).map (Int.castRingHom ℝ)) ^ n' := pow_le_pow_right₀ h1 hn'
    have : Nonempty (Fin ν') := ⟨⟨0, hν'⟩⟩
    have hsup_le : matNormH ((A' j).map (Int.castRingHom ℝ)) ^ n' ≤
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν'⟩⟩)
          (fun i : Fin ν' ↦ matNormH ((A' i).map (Int.castRingHom ℝ)) ^ n') :=
      le_univ_sup'_auth (fun i : Fin ν' ↦ matNormH ((A' i).map (Int.castRingHom ℝ)) ^ n') j
    have hnn : 0 ≤ matNormH ((A' j).map (Int.castRingHom ℝ)) ^ n' :=
      pow_nonneg (matNormH_nonneg _) n'
    calc
      |((A' j).det : ℝ)| = |((A' j).map (Int.castRingHom ℝ)).det| := by rw [hmap_det]
      _ ≤ matNormH ((A' j).map (Int.castRingHom ℝ)) ^ (d + 1) := abs_det_le_matNormH_pow _
      _ ≤ matNormH ((A' j).map (Int.castRingHom ℝ)) ^ n' := hpow_le
      _ ≤ 2 * matNormH ((A' j).map (Int.castRingHom ℝ)) ^ n' := by linarith
      _ ≤ 2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν'⟩⟩)
            (fun i : Fin ν' ↦ matNormH ((A' i).map (Int.castRingHom ℝ)) ^ n') := by linarith
      _ ≤ 2 * max
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν'⟩⟩)
              (fun i : Fin ν' ↦ matNormH ((A' i).map (Int.castRingHom ℝ)) ^ n'))
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν'⟩⟩)
              (fun i : Fin ν' ↦ matNormV ((A' i).map (Int.castRingHom ℝ)) ^ n')) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      _ < (p : ℝ) := hp
  have hdet_int : |(A' j).det| < (p : ℤ) := by exact_mod_cast hdet_real
  intro hdvd
  have hle : (p : ℤ) ≤ |(A' j).det| := by
    have hdvd_abs : (p : ℤ) ∣ |(A' j).det| := by
      rcases le_total 0 (A' j).det with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_nonpos h]
        exact dvd_neg.mpr hdvd
    exact Int.le_of_dvd (abs_pos.mpr (hA' j)) hdvd_abs
  omega

end DeterminantBound

section AuthenticationProtocol

variable {d ν ν' : ℕ}

/-- Alice's challenge matrix $\Phi_{B', w'} \Phi_{B', w''} = \Phi_{B', w' w''}$
(`main.tex:349`). -/
noncomputable def authChallenge (p : ℕ)
    (A' : Fin ν' → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (U' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (w' w'' : List (Fin ν')) : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) :=
  projEncrypt p A' U' w' * projEncrypt p A' U' w''

/-- The challenge matrix equals the single encryption of the concatenated word $w' w''$
(`main.tex:349`). -/
theorem authChallenge_eq_concat (p : ℕ)
    (A' : Fin ν' → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (U' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (w' w'' : List (Fin ν')) :
    authChallenge p A' U' w' w'' = projEncrypt p A' U' (w' ++ w'') := by
  rw [authChallenge, projEncrypt_append]

/-- Bob's masked authenticated cryptogram $C' = \Phi_{B', w'} C \Phi_{B', w''}$ (`main.tex:350`). -/
noncomputable def authMask (p : ℕ)
    (A' : Fin ν' → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (U' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (w' w'' : List (Fin ν'))
    (C : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) :=
  projEncrypt p A' U' w' * C * projEncrypt p A' U' w''

/-- Alice's unmasking operation $\Phi_{B', w'}^{-1} C' \Phi_{B', w''}^{-1}$ (`main.tex:350`). -/
noncomputable def authUnmask (p : ℕ)
    (A' : Fin ν' → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (U' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (w' w'' : List (Fin ν'))
    (C' : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) :=
  (projEncrypt p A' U' w')⁻¹ * C' * (projEncrypt p A' U' w'')⁻¹

/-- Invertibility of $\Phi_{B', u}$ in $M_{d + 1}(\mathbb{F}_p)$ whenever $p \nmid \det(U')$ and
$p \nmid \det(A'_j)$ for all $j$. -/
theorem isUnit_det_projEncrypt {p : ℕ} [Fact p.Prime]
    {A' : Fin ν' → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hA'_mod : ∀ j, ¬ ((p : ℤ) ∣ (A' j).det))
    {U' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hU' : ¬ ((p : ℤ) ∣ U'.det))
    (u : List (Fin ν')) : IsUnit (projEncrypt p A' U' u).det := by
  have hconj := projEncrypt_eq_conj A' hU' u
  rw [hconj, Matrix.det_mul, Matrix.det_mul]
  have hunitU : IsUnit (U'.map (Int.castRingHom (ZMod p))).det := isUnit_det_map_zmod hU'
  have hunitInv : IsUnit ((U'.map (Int.castRingHom (ZMod p)))⁻¹).det := by
    rw [Matrix.det_nonsing_inv]
    exact hunitU.ringInverse
  have hunitA : IsUnit ((matIfsEval A' u).map (Int.castRingHom (ZMod p))).det := by
    rw [map_matIfsEval (Int.castRingHom (ZMod p)), isUnit_iff_ne_zero]
    refine matIfsEval_det_ne_zero (fun j ↦ ?_) u
    exact (isUnit_det_map_zmod (hA'_mod j)).ne_zero
  exact (hunitInv.mul hunitA).mul hunitU

/-- Step 1 of Section 4 (`main.tex:349`): Bob decrypts Alice's challenge
$\Phi_{B', w'} \Phi_{B', w''}$ using his private key $(n', p, A', U', \mathcal{S}')$ and splits
at length $m$ to recover $(w', w'')$ identically. -/
theorem auth_bob_extracts_challenge {p n' m : ℕ} [Fact p.Prime]
    {A' : Fin ν' → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hA' : ∀ j, ((A' j).map (Int.castRingHom ℚ)).det ≠ 0)
    {S' : Set (ℙ ℚ (Fin (d + 1) → ℚ))} {S'_sub : Fin ν' → Set (ℙ ℚ (Fin (d + 1) → ℚ))}
    (hsep' : HasSeparation (fun j ↦ homography ((A' j).map (Int.castRingHom ℚ)) (hA' j))
      S' S'_sub)
    (hν' : 2 ≤ ν') {P' : ℙ ℚ (Fin (d + 1) → ℚ)} (hP' : P' ∈ S')
    {U' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hU' : ¬ ((p : ℤ) ∣ U'.det))
    (hbound' : ∀ u : List (Fin ν'), u.length ≤ n' →
      ∀ r s, 2 * |matIfsEval A' u r s| < (p : ℤ))
    {w' w'' : List (Fin ν')} (hw' : w'.length = m) (hw'' : w''.length = m) (hm : 2 * m ≤ n') :
    (algo3Fuel (fun j ↦ (A' j).map (Int.castRingHom ℚ)) S'_sub n' P'
      ((projRecoverMatrix p U' (authChallenge p A' U' w' w'')).map
        (Int.castRingHom ℚ))).map (fun u ↦ (u.take m, u.drop m)) = some (w', w'') := by
  have hlen : (w' ++ w'').length ≤ n' := by simp [hw', hw'']; omega
  rw [authChallenge_eq_concat,
    projDecrypt_correct hA' hsep' hν' hP' hU' hbound' hlen, Option.map_some]
  congr 1
  exact Prod.ext (by rw [← hw', List.take_left]) (by rw [← hw', List.drop_left])

/-- Step 2 of Section 4 (`main.tex:350`): Alice unmasks $C' = \Phi_{B', w'} C \Phi_{B', w''}$ via
$\Phi_{B', w'}^{-1} C' \Phi_{B', w''}^{-1}$ and recovers $C$ identically. -/
theorem auth_unmask_mask {p : ℕ} [Fact p.Prime]
    {A' : Fin ν' → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hA'_mod : ∀ j, ¬ ((p : ℤ) ∣ (A' j).det))
    {U' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hU' : ¬ ((p : ℤ) ∣ U'.det))
    (w' w'' : List (Fin ν')) (C : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p)) :
    authUnmask p A' U' w' w'' (authMask p A' U' w' w'' C) = C := by
  have hu1 : IsUnit (projEncrypt p A' U' w').det := isUnit_det_projEncrypt hA'_mod hU' w'
  have hu2 : IsUnit (projEncrypt p A' U' w'').det := isUnit_det_projEncrypt hA'_mod hU' w''
  simp only [authUnmask, authMask]
  calc
    (projEncrypt p A' U' w')⁻¹ * (projEncrypt p A' U' w' * C * projEncrypt p A' U' w'') *
        (projEncrypt p A' U' w'')⁻¹
        = ((projEncrypt p A' U' w')⁻¹ * projEncrypt p A' U' w') * C *
            (projEncrypt p A' U' w'' * (projEncrypt p A' U' w'')⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = C := by
          rw [Matrix.nonsing_inv_mul _ hu1, Matrix.mul_nonsing_inv _ hu2,
            Matrix.one_mul, Matrix.mul_one]

/-- Complete end-to-end Section 4 protocol correctness (`main.tex:336-352`):
1. Alice challenges Bob with $T = \Phi_{B', w'} \Phi_{B', w''}$.
2. Bob decrypts $T$ to recover $(w', w'')$ and sends
   $C' = \Phi_{B', w'} \Phi_{B, w} \Phi_{B', w''}$.
3. Alice unmasks $C'$ to $C = \Phi_{B', w'}^{-1} C' \Phi_{B', w''}^{-1}$ and decrypts $C$ using
   her private key $(n, p, A, U, \mathcal{S})$ to recover Bob's plaintext $w$. -/
theorem auth_full_roundtrip {p n n' m : ℕ} [Fact p.Prime]
    {A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hA : ∀ j, ((A j).map (Int.castRingHom ℚ)).det ≠ 0)
    {S : Set (ℙ ℚ (Fin (d + 1) → ℚ))} {S_sub : Fin ν → Set (ℙ ℚ (Fin (d + 1) → ℚ))}
    (hsep : HasSeparation (fun j ↦ homography ((A j).map (Int.castRingHom ℚ)) (hA j)) S S_sub)
    (hν : 2 ≤ ν) {P : ℙ ℚ (Fin (d + 1) → ℚ)} (hP : P ∈ S)
    {U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hU : ¬ ((p : ℤ) ∣ U.det))
    (hbound : ∀ u : List (Fin ν), u.length ≤ n → ∀ r s, 2 * |matIfsEval A u r s| < (p : ℤ))
    {A' : Fin ν' → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hA' : ∀ j, ((A' j).map (Int.castRingHom ℚ)).det ≠ 0)
    (hA'_mod : ∀ j, ¬ ((p : ℤ) ∣ (A' j).det))
    {S' : Set (ℙ ℚ (Fin (d + 1) → ℚ))} {S'_sub : Fin ν' → Set (ℙ ℚ (Fin (d + 1) → ℚ))}
    (hsep' : HasSeparation (fun j ↦ homography ((A' j).map (Int.castRingHom ℚ)) (hA' j))
      S' S'_sub)
    (hν' : 2 ≤ ν') {P' : ℙ ℚ (Fin (d + 1) → ℚ)} (hP' : P' ∈ S')
    {U' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hU' : ¬ ((p : ℤ) ∣ U'.det))
    (hbound' : ∀ u : List (Fin ν'), u.length ≤ n' →
      ∀ r s, 2 * |matIfsEval A' u r s| < (p : ℤ))
    {w : List (Fin ν)} (hw : w.length ≤ n)
    {w' w'' : List (Fin ν')} (hw' : w'.length = m) (hw'' : w''.length = m) (hm : 2 * m ≤ n') :
    let T := authChallenge p A' U' w' w''
    let bobPair := (algo3Fuel (fun j ↦ (A' j).map (Int.castRingHom ℚ)) S'_sub n' P'
      ((projRecoverMatrix p U' T).map (Int.castRingHom ℚ))).map (fun u ↦ (u.take m, u.drop m))
    let C := projEncrypt p A U w
    bobPair = some (w', w'') ∧
    (bobPair.bind fun pair ↦
      let C' := authMask p A' U' pair.1 pair.2 C
      let C_rec := authUnmask p A' U' w' w'' C'
      algo3Fuel (fun j ↦ (A j).map (Int.castRingHom ℚ)) S_sub n P
        ((projRecoverMatrix p U C_rec).map (Int.castRingHom ℚ))) = some w := by
  intro T bobPair C
  have hbob : bobPair = some (w', w'') :=
    auth_bob_extracts_challenge hA' hsep' hν' hP' hU' hbound' hw' hw'' hm
  refine ⟨hbob, ?_⟩
  rw [hbob, Option.bind_some]
  dsimp only
  rw [auth_unmask_mask hA'_mod hU' w' w'' C]
  exact projDecrypt_correct hA hsep hν hP hU hbound hw

/-- Joint non-vacuity witness for Section 4: instantiates the complete two-party authentication
and decryption protocol at $d = 1, p = 19, n = n' = 2, m = 1$ with two distinct unimodular
scrambling matrices $U, U'$, challenge words `w' = [0]`, `w'' = [1]`, and plaintext `w = [1, 0]`.
-/
theorem section4_nonvacuity_witness :
    let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 2
      | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 3
    let U' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => 3 | ⟨1, _⟩, ⟨1, _⟩ => 2
    let S_sub : Fin 2 → Set (ℙ ℚ (Fin 2 → ℚ)) := fun j ↦
      if j = 0 then affineEmbed ℚ 1 '' {x : Fin 1 → ℚ | 0 ≤ x 0 ∧ x 0 < 1 / 2}
      else affineEmbed ℚ 1 '' {x : Fin 1 → ℚ | 1 / 2 ≤ x 0 ∧ x 0 < 1}
    let P : ℙ ℚ (Fin 2 → ℚ) := affineEmbed ℚ 1 (fun _ ↦ 0)
    let C := projEncrypt 19 projEx1DInt U [1, 0]
    let C' := authMask 19 projEx1DInt U' [0] [1] C
    let C_rec := authUnmask 19 projEx1DInt U' [0] [1] C'
    algo3Fuel (fun j ↦ (projEx1DInt j).map (Int.castRingHom ℚ)) S_sub 2 P
      ((projRecoverMatrix 19 U C_rec).map (Int.castRingHom ℚ)) = some [1, 0] := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 2
    | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 3
  let U' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 3 | ⟨1, _⟩, ⟨1, _⟩ => 2
  have hU : ¬ ((19 : ℤ) ∣ U.det) := by
    have hdet : U.det = 1 := by simp [U, Matrix.det_fin_two]
    rw [hdet]; decide
  have hU' : ¬ ((19 : ℤ) ∣ U'.det) := by
    have hdet : U'.det = 1 := by simp [U', Matrix.det_fin_two]
    rw [hdet]; decide
  have hAint : ∀ i : Fin 2, (projEx1DInt i).det ≠ 0 := by
    intro i; fin_cases i
    · change (projEx1DInt 0).det ≠ 0; rw [projEx1DInt_det.1]; norm_num
    · change (projEx1DInt 1).det ≠ 0; rw [projEx1DInt_det.2]; norm_num
  have hA'_mod : ∀ j : Fin 2, ¬ ((19 : ℤ) ∣ (projEx1DInt j).det) :=
    not_dvd_det_of_norm_bound (by omega) (le_refl 2) hAint projEx1DInt_norm_bound_19
  have hbound : ∀ u : List (Fin 2), u.length ≤ 2 →
      ∀ r s, 2 * |matIfsEval projEx1DInt u r s| < (19 : ℤ) :=
    fun u hu r s ↦
      projective_entry_bound_of_norm_bound (by omega) hAint projEx1DInt_norm_bound_19 hu r s
  have hround := auth_full_roundtrip projEx1D_rat_det_ne_zero hasSeparation_projEx1D (le_refl 2)
    ⟨fun _ ↦ 0, ⟨le_refl 0, by norm_num⟩, rfl⟩ hU hbound
    projEx1D_rat_det_ne_zero hA'_mod hasSeparation_projEx1D (le_refl 2)
    ⟨fun _ ↦ 0, ⟨le_refl 0, by norm_num⟩, rfl⟩ hU' hbound
    (w := [1, 0]) (by simp) (w' := [0]) (w'' := [1]) (m := 1) rfl rfl (by omega)
  rcases hround with ⟨hbob, hmain⟩
  rw [hbob, Option.bind_some] at hmain
  exact hmain

end AuthenticationProtocol

end Papers.arxiv_2309_05917
