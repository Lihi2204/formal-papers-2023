module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Yackushenoks, Fedor Ivanov,
   "Cryptoanalysis McEliece-type cryptosystem based on correction of errors and erasures",
   arXiv:2312.15912, https://arxiv.org/abs/2312.15912. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15912.Defs

import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Decryption correctness and syndrome reduction (Section 2)

This module formalizes Section 2 (`main.tex:88-133`) of Yackushenoks and Ivanov
(`arXiv:2312.15912`):

1. **Decryption of errors and erasures** (`main.tex:88-107`): unmasking `y M⁻¹`, nullifying the
   known `r(D)` erasure coordinates `erasureSupport`, decoding the codeword `(m + e W D U) G`
   uniquely in the punctured code when `r(D) + 2 t < d(C)`, recovering `e` via `(W D P₁ + P₂)⁻¹`,
   and recovering `m` from `c = y - e E_pub = m G_pub`.
2. **Parity-check and syndrome reduction** (`main.tex:109-127`): verifying that
   `H_pubᵀ = M⁻¹ Hᵀ` defines a parity-check matrix for `C_pub` (`G_pub H_pubᵀ = 0`) and that
   `y H_pubᵀ = e E_pub H_pubᵀ = e H_*ᵀ` where `H_*ᵀ = (W D P₁ + P₂) Hᵀ`.

## Main results

* `Papers.arxiv_2312_15912.KTKSystem.unmask_encrypt`:
  `y M⁻¹ = (m + e W D U) G + e W D P₁ + e P₂` (`main.tex:94-97`, restoring the omitted factor `e`
  in `m + e W D U`).
* `Papers.arxiv_2312_15912.KTKSystem.hammingMinDist_puncture_ge`:
  puncturing `C` at the `r(D)` erasure coordinates preserves minimum distance at least `d - r(D)`.
* `Papers.arxiv_2312_15912.KTKSystem.decrypt_of_punctured_decoder`:
  legitimate decryption recovers `(m, e)` exactly for every `e` of weight at most `t` when
  `r(D) + 2 t < d` (`main.tex:88-107`).
* `Papers.arxiv_2312_15912.KTKSystem.encrypt_injective_of_weight_le`:
  distinct `(m, e)` pairs with `wt(e) ≤ t` produce distinct ciphertexts.
* `Papers.arxiv_2312_15912.KTKSystem.isParityCheckMatrix_pubParityCheck`:
  `H_pub` is a parity-check matrix for `C_pub` (`main.tex:112-117`).
* `Papers.arxiv_2312_15912.KTKSystem.syndrome_encrypt_eq`:
  `y H_pubᵀ = e H_*ᵀ` with `E_pub H_pubᵀ = H_*ᵀ = (W D P₁ + P₂) Hᵀ` (`main.tex:118-126`).
-/

public section

noncomputable section

open Matrix TauCeti

namespace Papers.arxiv_2312_15912

namespace KTKSystem

variable {F ι κ : Type*} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (sys : KTKSystem F ι κ)

/-- Unmasking a ciphertext `y = m G_pub + e E_pub` by `M⁻¹` gives
`y M⁻¹ = (m + e W D U) G + e W D P₁ + e P₂` (`main.tex:94-97`). -/
theorem unmask_encrypt (m : κ → F) (e : ι → F) :
    sys.encrypt m e ᵥ* sys.M⁻¹ =
      (m + e ᵥ* (sys.W * sys.diagMat * sys.U)) ᵥ* sys.G +
        e ᵥ* (sys.W * sys.diagMat * sys.permMat₁) +
        e ᵥ* sys.permMat₂ := by
  rw [sys.encrypt_eq, Matrix.add_vecMul, sys.pubGen_eq, sys.pubErr_eq,
    Matrix.vecMul_vecMul, Matrix.mul_assoc, sys.mul_inv_M, Matrix.mul_one,
    Matrix.vecMul_vecMul, Matrix.mul_assoc, sys.mul_inv_M, Matrix.mul_one,
    sys.errorErasureMat_eq, Matrix.vecMul_add, Matrix.vecMul_add, Matrix.add_vecMul,
    Matrix.vecMul_vecMul]
  abel

/-- Subtracting the sum codeword `(m + e W D U) G` from `y M⁻¹` isolates `e (W D P₁ + P₂)`
(`main.tex:99-101`). -/
theorem unmask_encrypt_sub_codeword (m : κ → F) (e : ι → F) :
    sys.encrypt m e ᵥ* sys.M⁻¹ -
        (m + e ᵥ* (sys.W * sys.diagMat * sys.U)) ᵥ* sys.G =
      e ᵥ* sys.errorErasureMat := by
  rw [sys.unmask_encrypt, sys.errorErasureMat_eq, Matrix.vecMul_add]
  abel

/-- Inverting the nonsingular matrix `W D P₁ + P₂` recovers `e` from `y M⁻¹ - (m + e W D U) G`
(`main.tex:102`). -/
theorem recover_error_of_unmask_sub (m : κ → F) (e : ι → F) :
    (sys.encrypt m e ᵥ* sys.M⁻¹ -
        (m + e ᵥ* (sys.W * sys.diagMat * sys.U)) ᵥ* sys.G) ᵥ* sys.errorErasureMat⁻¹ = e := by
  rw [sys.unmask_encrypt_sub_codeword, Matrix.vecMul_vecMul, sys.mul_inv_errorErasureMat,
    Matrix.vecMul_one]

/-- Subtracting `e E_pub` from `y` leaves the public codeword `m G_pub` (`main.tex:103-105`). -/
theorem encrypt_sub_error (m : κ → F) (e : ι → F) :
    sys.encrypt m e - e ᵥ* sys.pubErr = m ᵥ* sys.pubGen := by
  rw [sys.encrypt_eq, add_sub_cancel_right]

/-- Puncturing `C` onto the non-erased coordinates `sys.retainedCoords` leaves minimum distance
at least `d(C) - r(D)` (`main.tex:107`). -/
theorem hammingMinDist_puncture_ge :
    sys.minDist - sys.erasureRank ≤
      (TauCeti.puncture sys.code sys.retainedCoords :
        Set (sys.retainedCoords → F)).hammingMinDist := by
  have h :=
    TauCeti.hammingMinDist_le_hammingMinDist_puncture_add_card_compl sys.code sys.retainedCoords
  rw [sys.card_retainedCoords_compl, ← sys.minDist_eq_hammingMinDist] at h
  omega

/-- Because `r(D) < d(C)`, restricting codewords to non-erased coordinates is injective on `C`. -/
theorem restrict_retainedCoords_injective_on_code {c₁ c₂ : ι → F}
    (hc₁ : c₁ ∈ sys.code) (hc₂ : c₂ ∈ sys.code)
    (heq : ∀ j : sys.retainedCoords, c₁ j = c₂ j) :
    c₁ = c₂ := by
  have hsub : c₁ - c₂ ∈ sys.code := sys.code.sub_mem hc₁ hc₂
  have hwt : hammingNorm (c₁ - c₂) ≤ sys.erasureRank := by
    rw [← sys.erasureSupport_card]
    unfold hammingNorm
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, sub_ne_zero] at hi
    by_contra hnot
    exact hi (heq ⟨i, sys.mem_retainedCoords_iff.mpr hnot⟩)
  by_contra hne
  have hsub_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hd : sys.minDist ≤ hammingNorm (c₁ - c₂) := by
    rw [sys.minDist_eq_hammingMinDist]
    exact Set.hammingMinDist_le_hammingNorm sys.code.zero_mem hsub hsub_ne
  have hlt := sys.erasureRank_lt_minDist
  omega

/-- Outside the `r(D)` erasure coordinates, `y M⁻¹` differs from `(m + e W D U) G` in at most
`wt(e)` positions (`main.tex:107`). -/
theorem hammingDist_unmask_retainedCoords_le (m : κ → F) (e : ι → F) :
    hammingDist
        (fun j : sys.retainedCoords ↦ (sys.encrypt m e ᵥ* sys.M⁻¹) j)
        (fun j : sys.retainedCoords ↦
          ((m + e ᵥ* (sys.W * sys.diagMat * sys.U)) ᵥ* sys.G) j) ≤
      hammingNorm e := by
  have hcoord : ∀ j : sys.retainedCoords,
      (sys.encrypt m e ᵥ* sys.M⁻¹) j -
        ((m + e ᵥ* (sys.W * sys.diagMat * sys.U)) ᵥ* sys.G) j =
        (e ᵥ* sys.permMat₂) j := by
    intro j
    have h1 := congrFun (sys.unmask_encrypt m e) j.1
    have h2 : (e ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) j.1 = 0 :=
      sys.erasureTerm_eq_zero_of_notMem_erasureSupport e (sys.mem_retainedCoords_iff.mp j.2)
    simp only [Pi.add_apply, h2, add_zero] at h1
    rw [h1, add_sub_cancel_left]
  rw [← hammingNorm_vecMul_permMatrix (F := F) e sys.π₂, ← sys.permMat₂_eq]
  unfold hammingDist hammingNorm
  refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [← sub_ne_zero, hcoord j] at hj
    exact hj
  · intro j₁ _ j₂ _ h
    exact Subtype.ext h

/-- On the non-erased coordinates, the Hamming weight of any vector `v` splits into its weight on
`retainedCoords` plus at most `r(D)` erased coordinates. -/
private theorem hammingNorm_le_retained_add_erasureRank (v : ι → F) :
    hammingNorm v ≤
      hammingNorm (fun j : sys.retainedCoords ↦ v j) + sys.erasureRank := by
  rw [← sys.erasureSupport_card]
  unfold hammingNorm
  have hunion :
      Finset.univ.filter (fun i : ι ↦ v i ≠ 0) ⊆
        (Finset.univ.filter (fun j : sys.retainedCoords ↦ v j ≠ 0)).map
          ⟨Subtype.val, Subtype.val_injective⟩ ∪ sys.erasureSupport := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_union]
    by_cases hmem : i ∈ sys.erasureSupport
    · exact Or.inr hmem
    · left
      rw [Finset.mem_map]
      exact ⟨⟨i, sys.mem_retainedCoords_iff.mpr hmem⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi, rfl⟩
  calc (Finset.univ.filter fun i : ι ↦ v i ≠ 0).card
      ≤ ((Finset.univ.filter fun j : sys.retainedCoords ↦ v j ≠ 0).map
          ⟨Subtype.val, Subtype.val_injective⟩ ∪ sys.erasureSupport).card :=
        Finset.card_le_card hunion
    _ ≤ ((Finset.univ.filter fun j : sys.retainedCoords ↦ v j ≠ 0).map
          ⟨Subtype.val, Subtype.val_injective⟩).card + sys.erasureSupport.card :=
        Finset.card_union_le _ _
    _ = (Finset.univ.filter fun j : sys.retainedCoords ↦ v j ≠ 0).card +
          sys.erasureSupport.card := by
        rw [Finset.card_map]

/-- When `r(D) + 2 t < d(C)` and `wt(e) ≤ t`, the codeword `(m + e W D U) G` is uniquely
determined as the only codeword of `C` within Hamming distance `t` of `y M⁻¹` on the non-erased
coordinates (`main.tex:98-107`). -/
theorem unique_codeword_of_retainedCoords_dist_le {t : ℕ}
    (ht : sys.erasureRank + 2 * t < sys.minDist)
    {m : κ → F} {e : ι → F} (he : hammingNorm e ≤ t)
    {c : ι → F} (hc : c ∈ sys.code)
    (hdist : hammingDist
      (fun j : sys.retainedCoords ↦ (sys.encrypt m e ᵥ* sys.M⁻¹) j)
      (fun j : sys.retainedCoords ↦ c j) ≤ t) :
    c = (m + e ᵥ* (sys.W * sys.diagMat * sys.U)) ᵥ* sys.G := by
  let c' := (m + e ᵥ* (sys.W * sys.diagMat * sys.U)) ᵥ* sys.G
  have hc' : c' ∈ sys.code := sys.vecMul_G_mem_code _
  have hdist' :
      hammingDist
        (fun j : sys.retainedCoords ↦ (sys.encrypt m e ᵥ* sys.M⁻¹) j)
        (fun j : sys.retainedCoords ↦ c' j) ≤ t :=
    (sys.hammingDist_unmask_retainedCoords_le m e).trans he
  have htri :
      hammingDist
        (fun j : sys.retainedCoords ↦ c j)
        (fun j : sys.retainedCoords ↦ c' j) ≤ 2 * t := by
    calc hammingDist
          (fun j : sys.retainedCoords ↦ c j)
          (fun j : sys.retainedCoords ↦ c' j)
        ≤ hammingDist
            (fun j : sys.retainedCoords ↦ c j)
            (fun j : sys.retainedCoords ↦ (sys.encrypt m e ᵥ* sys.M⁻¹) j) +
          hammingDist
            (fun j : sys.retainedCoords ↦ (sys.encrypt m e ᵥ* sys.M⁻¹) j)
            (fun j : sys.retainedCoords ↦ c' j) := hammingDist_triangle _ _ _
      _ = hammingDist
            (fun j : sys.retainedCoords ↦ (sys.encrypt m e ᵥ* sys.M⁻¹) j)
            (fun j : sys.retainedCoords ↦ c j) +
          hammingDist
            (fun j : sys.retainedCoords ↦ (sys.encrypt m e ᵥ* sys.M⁻¹) j)
            (fun j : sys.retainedCoords ↦ c' j) := by rw [hammingDist_comm]
      _ ≤ t + t := Nat.add_le_add hdist hdist'
      _ = 2 * t := by omega
  have hnorm_ret :
      hammingNorm (fun j : sys.retainedCoords ↦ (c - c') j) =
        hammingDist
          (fun j : sys.retainedCoords ↦ c j)
          (fun j : sys.retainedCoords ↦ c' j) := by
    rw [hammingDist_comm, hammingDist_eq_hammingNorm]
    congr 1
    ext j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    ring
  have hwt : hammingNorm (c - c') < sys.minDist := by
    have hsplit := sys.hammingNorm_le_retained_add_erasureRank (c - c')
    rw [hnorm_ret] at hsplit
    omega
  by_contra hne
  have hsub_ne : c - c' ≠ 0 := sub_ne_zero.mpr hne
  have hd : sys.minDist ≤ hammingNorm (c - c') := by
    rw [sys.minDist_eq_hammingMinDist]
    exact Set.hammingMinDist_le_hammingNorm sys.code.zero_mem (sys.code.sub_mem hc hc') hsub_ne
  omega

/-- Whenever `r(D) + 2 t < d(C)`, there exists a bounded-distance decoder on the non-erased
coordinates uniquely recovering every codeword `c ∈ C` from any word within Hamming distance `t`
on `retainedCoords` (`main.tex:107`). -/
theorem exists_punctured_decoder {t : ℕ} (ht : sys.erasureRank + 2 * t < sys.minDist) :
    ∃ decodePunctured : (sys.retainedCoords → F) → (ι → F),
      ∀ (r : sys.retainedCoords → F) (c : ι → F), c ∈ sys.code →
        hammingDist r (fun j : sys.retainedCoords ↦ c j) ≤ t → decodePunctured r = c := by
  classical
  refine ⟨fun r ↦ if h : ∃ c ∈ sys.code, hammingDist r (fun j : sys.retainedCoords ↦ c j) ≤ t
      then h.choose else 0, ?_⟩
  intro r c hc hdist
  have hex : ∃ c₀ ∈ sys.code, hammingDist r (fun j : sys.retainedCoords ↦ c₀ j) ≤ t :=
    ⟨c, hc, hdist⟩
  dsimp only
  simp only [hex, ↓reduceDIte]
  have hc₀ : hex.choose ∈ sys.code := hex.choose_spec.1
  have hdist₀ : hammingDist r (fun j : sys.retainedCoords ↦ hex.choose j) ≤ t := hex.choose_spec.2
  have htri :
      hammingDist
        (fun j : sys.retainedCoords ↦ hex.choose j)
        (fun j : sys.retainedCoords ↦ c j) ≤ 2 * t := by
    calc hammingDist
          (fun j : sys.retainedCoords ↦ hex.choose j)
          (fun j : sys.retainedCoords ↦ c j)
        ≤ hammingDist (fun j : sys.retainedCoords ↦ hex.choose j) r +
            hammingDist r (fun j : sys.retainedCoords ↦ c j) := hammingDist_triangle _ _ _
      _ = hammingDist r (fun j : sys.retainedCoords ↦ hex.choose j) +
            hammingDist r (fun j : sys.retainedCoords ↦ c j) := by rw [hammingDist_comm]
      _ ≤ t + t := Nat.add_le_add hdist₀ hdist
      _ = 2 * t := by omega
  have hnorm_ret :
      hammingNorm (fun j : sys.retainedCoords ↦ (hex.choose - c) j) =
        hammingDist
          (fun j : sys.retainedCoords ↦ hex.choose j)
          (fun j : sys.retainedCoords ↦ c j) := by
    rw [hammingDist_comm, hammingDist_eq_hammingNorm]
    congr 1
    ext j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    ring
  have hwt : hammingNorm (hex.choose - c) < sys.minDist := by
    have hsplit := sys.hammingNorm_le_retained_add_erasureRank (hex.choose - c)
    rw [hnorm_ret] at hsplit
    omega
  by_contra hne
  have hd : sys.minDist ≤ hammingNorm (hex.choose - c) := by
    rw [sys.minDist_eq_hammingMinDist]
    exact Set.hammingMinDist_le_hammingNorm sys.code.zero_mem
      (sys.code.sub_mem hc₀ hc) (sub_ne_zero.mpr hne)
  omega

/-- Full legitimate decryption procedure (`main.tex:88-107`): given any bounded-distance decoder
`decodePunctured` for `C` on the non-erased coordinates (correcting up to `t` errors) and any
left-inverse `unencode` of `m ↦ m ᵥ* G_pub`, executing the paper's four decryption steps recovers
both the error vector `e` and the plaintext message `m` exactly. -/
theorem decrypt_of_punctured_decoder {t : ℕ}
    (decodePunctured : (sys.retainedCoords → F) → (ι → F))
    (hdec : ∀ (r : sys.retainedCoords → F) (c : ι → F), c ∈ sys.code →
      hammingDist r (fun j : sys.retainedCoords ↦ c j) ≤ t → decodePunctured r = c)
    (unencode : (ι → F) → (κ → F))
    (hunenc : ∀ m : κ → F, unencode (m ᵥ* sys.pubGen) = m)
    (m : κ → F) {e : ι → F} (he : hammingNorm e ≤ t) :
    let y := sys.encrypt m e
    let y' := y ᵥ* sys.M⁻¹
    let cSum := decodePunctured (fun j : sys.retainedCoords ↦ y' j)
    let eRec := (y' - cSum) ᵥ* sys.errorErasureMat⁻¹
    let cPub := y - eRec ᵥ* sys.pubErr
    eRec = e ∧ unencode cPub = m := by
  have hdist :
      hammingDist
        (fun j : sys.retainedCoords ↦ (sys.encrypt m e ᵥ* sys.M⁻¹) j)
        (fun j : sys.retainedCoords ↦
          ((m + e ᵥ* (sys.W * sys.diagMat * sys.U)) ᵥ* sys.G) j) ≤ t :=
    (sys.hammingDist_unmask_retainedCoords_le m e).trans he
  have hcSum :
      decodePunctured (fun j : sys.retainedCoords ↦ (sys.encrypt m e ᵥ* sys.M⁻¹) j) =
        (m + e ᵥ* (sys.W * sys.diagMat * sys.U)) ᵥ* sys.G :=
    hdec _ _ (sys.vecMul_G_mem_code _) hdist
  have heRec :
      (sys.encrypt m e ᵥ* sys.M⁻¹ -
        decodePunctured (fun j : sys.retainedCoords ↦ (sys.encrypt m e ᵥ* sys.M⁻¹) j)) ᵥ*
        sys.errorErasureMat⁻¹ = e := by
    rw [hcSum]
    exact sys.recover_error_of_unmask_sub m e
  refine ⟨heRec, ?_⟩
  rw [heRec, sys.encrypt_sub_error, hunenc]

/-- Encryption is injective on message-error pairs with `wt(e) ≤ t` whenever `r(D) + 2 t < d(C)`. -/
theorem encrypt_injective_of_weight_le {t : ℕ}
    (ht : sys.erasureRank + 2 * t < sys.minDist)
    {m₁ m₂ : κ → F} {e₁ e₂ : ι → F}
    (he₁ : hammingNorm e₁ ≤ t) (he₂ : hammingNorm e₂ ≤ t)
    (hy : sys.encrypt m₁ e₁ = sys.encrypt m₂ e₂) :
    m₁ = m₂ ∧ e₁ = e₂ := by
  let c₂ := (m₂ + e₂ ᵥ* (sys.W * sys.diagMat * sys.U)) ᵥ* sys.G
  have hdist₂ :
      hammingDist
        (fun j : sys.retainedCoords ↦ (sys.encrypt m₁ e₁ ᵥ* sys.M⁻¹) j)
        (fun j : sys.retainedCoords ↦ c₂ j) ≤ t := by
    rw [hy]
    exact (sys.hammingDist_unmask_retainedCoords_le m₂ e₂).trans he₂
  have hcEq : c₂ = (m₁ + e₁ ᵥ* (sys.W * sys.diagMat * sys.U)) ᵥ* sys.G :=
    sys.unique_codeword_of_retainedCoords_dist_le ht he₁ (sys.vecMul_G_mem_code _) hdist₂
  have heEq : e₁ = e₂ := by
    calc e₁ = (sys.encrypt m₁ e₁ ᵥ* sys.M⁻¹ -
                (m₁ + e₁ ᵥ* (sys.W * sys.diagMat * sys.U)) ᵥ* sys.G) ᵥ*
                sys.errorErasureMat⁻¹ := (sys.recover_error_of_unmask_sub m₁ e₁).symm
      _ = (sys.encrypt m₂ e₂ ᵥ* sys.M⁻¹ - c₂) ᵥ* sys.errorErasureMat⁻¹ := by rw [hy, hcEq]
      _ = e₂ := sys.recover_error_of_unmask_sub m₂ e₂
  have hmEq : m₁ = m₂ := by
    apply sys.vecMul_pubGen_injective
    calc m₁ ᵥ* sys.pubGen = sys.encrypt m₁ e₁ - e₁ ᵥ* sys.pubErr :=
          (sys.encrypt_sub_error m₁ e₁).symm
      _ = sys.encrypt m₂ e₂ - e₂ ᵥ* sys.pubErr := by rw [hy, heEq]
      _ = m₂ ᵥ* sys.pubGen := sys.encrypt_sub_error m₂ e₂
  exact ⟨hmEq, heEq⟩

section SyndromeReduction

variable {ρ : Type*}

/-- If `H` is a parity-check matrix for `C`, then `G * Hᵀ = 0`. -/
theorem gen_mul_parityCheck_transpose {H : Matrix ρ ι F}
    (hH : sys.code.IsParityCheckMatrix H) :
    sys.G * Hᵀ = 0 := by
  have hle : sys.G.generatedBy ≤ H.checkedBy := by
    rw [(TauCeti.LinearCode.isParityCheckMatrix_def sys.code H).mp hH, ← sys.code_eq_generatedBy]
  have hHG : H * sys.Gᵀ = 0 := Matrix.generatedBy_le_checkedBy_iff.mp hle
  calc sys.G * Hᵀ = (H * sys.Gᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = 0ᵀ := by rw [hHG]
    _ = 0 := Matrix.transpose_zero

/-- The public generator and public parity-check matrices satisfy `G_pub H_pubᵀ = 0`
(`main.tex:112`). -/
theorem pubGen_mul_pubParityCheck_transpose {H : Matrix ρ ι F}
    (hH : sys.code.IsParityCheckMatrix H) :
    sys.pubGen * (sys.pubParityCheck H)ᵀ = 0 := by
  rw [sys.pubGen_eq, sys.pubParityCheck_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc sys.M, sys.mul_inv_M, Matrix.one_mul,
    sys.gen_mul_parityCheck_transpose hH]

/-- `H_pub = H (M⁻¹)ᵀ` (satisfying `H_pubᵀ = M⁻¹ Hᵀ`) is a parity-check matrix for the public
code `C_pub = G_pub.generatedBy` (`main.tex:114-117`). -/
theorem isParityCheckMatrix_pubParityCheck {H : Matrix ρ ι F}
    (hH : sys.code.IsParityCheckMatrix H) :
    sys.pubCode.IsParityCheckMatrix (sys.pubParityCheck H) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem]
  intro x
  rw [sys.mem_pubCode_iff]
  have hmul : sys.pubParityCheck H *ᵥ x = H *ᵥ (x ᵥ* sys.M⁻¹) := by
    rw [← Matrix.vecMul_transpose, sys.pubParityCheck_transpose,
      ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]
  rw [hmul, ← TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH, sys.mem_code_iff]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [sys.pubGen_eq, Matrix.vecMul_vecMul, Matrix.mul_assoc, sys.mul_inv_M, Matrix.mul_one]
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    calc m ᵥ* sys.pubGen = (m ᵥ* sys.G) ᵥ* sys.M := by rw [sys.pubGen_eq, Matrix.vecMul_vecMul]
      _ = (x ᵥ* sys.M⁻¹) ᵥ* sys.M := by rw [hm]
      _ = x ᵥ* (sys.M⁻¹ * sys.M) := Matrix.vecMul_vecMul _ _ _
      _ = x := by rw [sys.inv_mul_M, Matrix.vecMul_one]

/-- The matrix identity `E_pub H_pubᵀ = (W D P₁ + P₂) Hᵀ = H_*ᵀ` (`main.tex:123-126`). -/
theorem pubErr_mul_pubParityCheck_transpose {H : Matrix ρ ι F}
    (hH : sys.code.IsParityCheckMatrix H) :
    sys.pubErr * (sys.pubParityCheck H)ᵀ = (sys.attackParityCheck H)ᵀ := by
  rw [sys.pubErr_eq, sys.pubParityCheck_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc sys.M, sys.mul_inv_M, Matrix.one_mul,
    Matrix.add_mul, Matrix.mul_assoc (sys.W * sys.diagMat * sys.U),
    sys.gen_mul_parityCheck_transpose hH, Matrix.mul_zero, zero_add,
    sys.attackParityCheck_transpose]

/-- The public syndrome of a ciphertext `y = m G_pub + e E_pub` reduces to `e H_*ᵀ`
(`main.tex:118-121`). -/
theorem syndrome_encrypt_eq {H : Matrix ρ ι F}
    (hH : sys.code.IsParityCheckMatrix H) (m : κ → F) (e : ι → F) :
    sys.syndrome H (sys.encrypt m e) = e ᵥ* (sys.attackParityCheck H)ᵀ := by
  rw [sys.syndrome_eq, sys.encrypt_eq, Matrix.add_vecMul,
    Matrix.vecMul_vecMul, sys.pubGen_mul_pubParityCheck_transpose hH, Matrix.vecMul_zero,
    zero_add, Matrix.vecMul_vecMul, sys.pubErr_mul_pubParityCheck_transpose hH]

end SyndromeReduction

end KTKSystem

end Papers.arxiv_2312_15912
