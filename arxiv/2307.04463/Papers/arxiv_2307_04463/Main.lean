module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, "On the distance from a
   matrix to nilpotents", arXiv:2307.04463, https://arxiv.org/abs/2307.04463, DOI:
   https://doi.org/10.1016/j.laa.2023.09.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04463.MacDonald

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Mori's Nilpotent-Distance Lower Bounds and Rank Sharpening

This module proves the main lower-bound theorems of Michiya Mori's paper *On the distance from a
matrix to nilpotents* (arXiv:2307.04463) inside `namespace Papers.arxiv_2307_04463`:

- **Hilbert-space positive-subchain reduction**: for `0 < n`, `0 ≤ A : H →L[ℂ] H`, and
  `X : H →L[ℂ] H`, $\nu_n(A^{1/2} X A^{1/2}) \ge \inf_{(A_k) \in \Phi_n(A)} \max_{1 \le k \le n}
  \|(A - A_{k-1})^{1/2} (X A_k X^*)^{1/2}\|$.
- **Theorem 2 and Herrero's conjecture**: every `M ∈ projSupportedSet H` satisfies
  $\nu_n(M) \ge \nu(Q) = \frac{1}{2} \sec\frac{\pi}{n + 2}$ for `Q ∈ rankProjSet n 1`; in
  particular every nonzero orthogonal projection `P : H →L[ℂ] H` satisfies
  $\nu_n(P) \ge \frac{1}{2} \sec\frac{\pi}{n + 2}$.
- **Theorem 1 and MacDonald's conjecture**: every `M : Matrix (Fin n) (Fin n) ℂ` admitting a
  nonzero orthogonal projection `P` with `P * M * P = M` and `P ≤ Mᴴ * M` satisfies
  $\nu(M) \ge \nu(Q) = \frac{1}{2} \sec\frac{\pi}{n + 2}$; in particular MacDonald's conjecture
  holds for every nonzero orthogonal projection matrix.
- **Rank-$m$ sharpening**: under the hypotheses of Theorem 1 with `P.rank = m`, also
  `P.rank = M.rank`, $\nu(M) \ge \nu(R) = \frac{1}{2}\sec\frac{\pi}{n - m + 3}$ for
  `R ∈ rankProjSet (n - m + 1) 1`.

## Main declarations

* `sInf_isOpPosSubChain_le_powNilpotentDist`: Hilbert-space positive-subchain lower bound (Section 2
  unnumbered lemma).
* `isStarProjection_mem_projSupportedSet`: every nonzero projection lies in `projSupportedSet H`.
* `inv_two_mul_cos_le_powNilpotentDist_of_mem_projSupportedSet`,
  `nilpotentDist_le_powNilpotentDist_of_mem_projSupportedSet`: Theorem 2 on `H →L[ℂ] H`.
* `inv_two_mul_cos_le_powNilpotentDist_of_isStarProjection`: Herrero's conjecture on `H →L[ℂ] H`.
* `inv_two_mul_cos_le_nilpotentDist_of_exists_proj`,
  `nilpotentDist_le_nilpotentDist_of_exists_proj`, `inv_two_mul_cos_le_nilpotentDist`:
  Theorem 1 on `Matrix (Fin n) (Fin n) ℂ`.
* `inv_two_mul_cos_le_nilpotentDist_of_isStarProjection`: MacDonald's conjecture.
* `rank_eq_of_isStarProjection_mul_eq_of_le`, `inv_two_mul_cos_le_nilpotentDist_of_rank_eq`,
  `nilpotentDist_le_nilpotentDist_of_rank_eq`: sharpened rank-$m$ lower bound.

## Source correspondence

Corresponds to `main.tex` (with `FiniteChain` providing
`\label{l0}` via `Matrix.l2_opNorm_cfcSqrt_conjTranspose_mul_self_mul_cfcSqrt` and lines
190--193 via `ContinuousLinearMap.powNilpotentDist_eq_sInf_isFiniteProjChain`):
* Lines 43, 70, 74, 146--148: `inv_two_mul_cos_le_nilpotentDist_of_exists_proj`,
  `nilpotentDist_le_nilpotentDist_of_exists_proj`, `inv_two_mul_cos_le_nilpotentDist`,
  `inv_two_mul_cos_le_nilpotentDist_of_isStarProjection`.
* Lines 181--182 (rank-$m$ remark): `rank_eq_of_isStarProjection_mul_eq_of_le`,
  `inv_two_mul_cos_le_nilpotentDist_of_rank_eq`, `nilpotentDist_le_nilpotentDist_of_rank_eq`.
* Lines 195--201 (unnumbered Hilbert-space lemma): `sInf_isOpPosSubChain_le_powNilpotentDist`.
* Lines 44, 79--80, 206--208:
  `inv_two_mul_cos_le_powNilpotentDist_of_mem_projSupportedSet`,
  `nilpotentDist_le_powNilpotentDist_of_mem_projSupportedSet`,
  `inv_two_mul_cos_le_powNilpotentDist_of_isStarProjection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04463

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProduct InnerProductSpace

/-! ### 1. Hilbert-Space Positive-Subchain Lemma and Theorem 2 -/

section HilbertSubchainAndTheorem2

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma clm_isStarProjection_norm_eq_one_of_ne_zero {P : H →L[ℂ] H}
    (hP : IsStarProjection P) (hP0 : P ≠ 0) : ‖P‖ = 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    calc ‖P‖ * ‖P‖
        = ‖star P * P‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖P * P‖ := by rw [hP.isSelfAdjoint.star_eq]
      _ = ‖P‖ := by rw [hP.isIdempotentElem.eq]
  have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  nlinarith

private lemma isStarProjection_cfcSqrt_eq {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    CFC.sqrt P = P :=
  CFC.sqrt_unique hP.isIdempotentElem.eq (StarProjection.nonneg_of_isStarProjection hP)

private lemma star_right_conjugate_nonneg {a : H →L[ℂ] H} (ha : 0 ≤ a) (c : H →L[ℂ] H) :
    0 ≤ c * a * star c := by
  simpa only [star_star] using star_left_conjugate_nonneg ha (star c)

private lemma isOpPosSubChain_cfcSqrt_mul_finiteProjChain {n : ℕ} {A : H →L[ℂ] H} (hA : 0 ≤ A)
    {P : Fin (n + 1) → (H →L[ℂ] H)} (hP : StarProjection.IsFiniteProjChain P) :
    IsOpPosSubChain A (fun k ↦ CFC.sqrt A * P k * CFC.sqrt A) := by
  have hS_sa : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  refine isOpPosSubChain_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [hP.apply_zero, mul_zero, zero_mul]
  · intro i j hij
    exact hS_sa.conjugate_le_conjugate (hP.monotone hij)
  · rw [hP.apply_last, mul_one, CFC.sqrt_mul_sqrt_self A hA]

private lemma norm_sqrt_sub_mul_sqrt_conj_eq_corner_clm {n : ℕ} {S X : H →L[ℂ] H}
    (hS : 0 ≤ S) {P : Fin (n + 1) → (H →L[ℂ] H)}
    (hP : StarProjection.IsFiniteProjChain P) (k : Fin n) :
    ‖CFC.sqrt (S * S - S * P k.castSucc * S) *
        CFC.sqrt (X * (S * P k.succ * S) * star X)‖ =
      ‖(1 - P k.castSucc) * (S * X * S) * P k.succ‖ := by
  have hS_sa : IsSelfAdjoint S := hS.isSelfAdjoint
  have hcomp : IsStarProjection (1 - P k.castSucc) :=
    StarProjection.isStarProjection_sub_of_loewner_le (hP.isStarProjection k.castSucc)
      (IsStarProjection.one (R := H →L[ℂ] H))
      (StarProjection.loewner_le_one (hP.isStarProjection k.castSucc))
  have hPsucc := hP.isStarProjection k.succ
  let X₀ : H →L[ℂ] H := (1 - P k.castSucc) * S
  let Y₀ : H →L[ℂ] H := X * S * P k.succ
  have hX₀ : X₀† ∘L X₀ = S * S - S * P k.castSucc * S := by
    change star X₀ * X₀ = S * S - S * P k.castSucc * S
    calc star ((1 - P k.castSucc) * S) * ((1 - P k.castSucc) * S)
        = star S * (star (1 - P k.castSucc) * (1 - P k.castSucc)) * S := by
            rw [star_mul]; simp only [mul_assoc]
      _ = S * ((1 - P k.castSucc) * (1 - P k.castSucc)) * S := by
            rw [hS_sa.star_eq, hcomp.isSelfAdjoint.star_eq]
      _ = S * (1 - P k.castSucc) * S := by rw [hcomp.isIdempotentElem.eq]
      _ = S * S - S * P k.castSucc * S := by rw [mul_sub, mul_one, sub_mul]
  have hY₀ : (Y₀†)† ∘L Y₀† = X * (S * P k.succ * S) * star X := by
    rw [adjoint_adjoint]
    change Y₀ * star Y₀ = X * (S * P k.succ * S) * star X
    calc (X * S * P k.succ) * star (X * S * P k.succ)
        = X * S * (P k.succ * star (P k.succ)) * star S * star X := by
            simp only [star_mul, mul_assoc]
      _ = X * S * (P k.succ * P k.succ) * S * star X := by
            rw [hPsucc.isSelfAdjoint.star_eq, hS_sa.star_eq]
      _ = X * (S * P k.succ * S) * star X := by
            rw [hPsucc.isIdempotentElem.eq]; simp only [mul_assoc]
  have hmodX₀ : X₀.modulus = CFC.sqrt (S * S - S * P k.castSucc * S) := by
    rw [modulus_eq_sqrt, hX₀]
  have hmodY₀ : (Y₀†).modulus = CFC.sqrt (X * (S * P k.succ * S) * star X) := by
    rw [modulus_eq_sqrt, hY₀]
  have hXY : X₀ * Y₀ = (1 - P k.castSucc) * (S * X * S) * P k.succ := by
    dsimp only [X₀, Y₀]; simp only [mul_assoc]
  rw [← hmodX₀, ← hmodY₀, norm_modulus_mul_adjoint_modulus, hXY]

/-- **Hilbert-space positive-subchain lower bound**: for `0 < n`, `0 ≤ A : H →L[ℂ] H`, and
`X : H →L[ℂ] H`, `powNilpotentDist n (CFC.sqrt A * X * CFC.sqrt A)` is at least the infimum of
`max_{k < n} ‖CFC.sqrt (A - C k.castSucc) * CFC.sqrt (X * C k.succ * star X)‖` over all
positive operator subchains `C ∈ IsOpPosSubChain A`. -/
theorem sInf_isOpPosSubChain_le_powNilpotentDist {n : ℕ} (hn : 0 < n)
    {A : H →L[ℂ] H} (hA : 0 ≤ A) (X : H →L[ℂ] H) :
    sInf ((fun C : Fin (n + 1) → (H →L[ℂ] H) ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun k : Fin n ↦
        ‖CFC.sqrt (A - C k.castSucc) * CFC.sqrt (X * C k.succ * star X)‖) ''
      {C : Fin (n + 1) → (H →L[ℂ] H) | IsOpPosSubChain A C}) ≤
    powNilpotentDist n (CFC.sqrt A * X * CFC.sqrt A) := by
  let hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let g : (Fin (n + 1) → (H →L[ℂ] H)) → ℝ := fun C ↦
    Finset.univ.sup' hne_fin fun k : Fin n ↦
      ‖CFC.sqrt (A - C k.castSucc) * CFC.sqrt (X * C k.succ * star X)‖
  have hg_bdd : BddBelow (g '' {C | IsOpPosSubChain A C}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨C, _, rfl⟩
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun k : Fin n ↦
        ‖CFC.sqrt (A - C k.castSucc) * CFC.sqrt (X * C k.succ * star X)‖)
        (Finset.mem_univ ⟨0, hn⟩))
  have hP_ne : ((fun P : Fin (n + 1) → (H →L[ℂ] H) ↦
      Finset.univ.sup' hne_fin fun k : Fin n ↦
        ‖(1 - P k.castSucc) * (CFC.sqrt A * X * CFC.sqrt A) * P k.succ‖) ''
      {P : Fin (n + 1) → (H →L[ℂ] H) | StarProjection.IsFiniteProjChain P}).Nonempty := by
    let P₀ : Fin (n + 1) → (H →L[ℂ] H) := fun k ↦ if k = 0 then 0 else 1
    have hlast : (Fin.last n : Fin (n + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hP₀ : StarProjection.IsFiniteProjChain P₀ := by
      refine StarProjection.isFiniteProjChain_iff.mpr ⟨fun k ↦ ?_, by simp [P₀], ?_, ?_⟩
      · by_cases hk : k = 0 <;> simp [P₀, hk]
      · intro i j hij
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · simp [P₀, hi, hj]
        · simp [P₀, hi, hj]
        · exact absurd (le_antisymm (hij.trans (hj ▸ le_rfl)) (Fin.zero_le _)) hi
        · simp [P₀, hi, hj]
      · simp [P₀, hlast]
    exact ⟨_, P₀, hP₀, rfl⟩
  rw [powNilpotentDist_eq_sInf_isFiniteProjChain hn (CFC.sqrt A * X * CFC.sqrt A)]
  refine le_csInf hP_ne ?_
  rintro _ ⟨P, hP, rfl⟩
  let C : Fin (n + 1) → (H →L[ℂ] H) := fun k ↦ CFC.sqrt A * P k * CFC.sqrt A
  have hC : IsOpPosSubChain A C := isOpPosSubChain_cfcSqrt_mul_finiteProjChain hA hP
  refine (csInf_le hg_bdd ⟨C, hC, rfl⟩).trans_eq ?_
  refine congrArg (Finset.univ.sup' hne_fin) (funext fun k ↦ ?_)
  have hnorm := norm_sqrt_sub_mul_sqrt_conj_eq_corner_clm (S := CFC.sqrt A) (X := X)
    (CFC.sqrt_nonneg A) hP k
  rw [CFC.sqrt_mul_sqrt_self A hA] at hnorm
  exact hnorm

private lemma sqrt_norm_mul_one_sub_le_norm_sqrt_sub_mul_sqrt_conj
    {P M : H →L[ℂ] H} (hP : IsStarProjection P) (hP0 : P ≠ 0)
    (hPMP : P * M * P = M) (hPM : P ≤ star M * M)
    {n : ℕ} {C : Fin (n + 1) → (H →L[ℂ] H)} (hC : IsOpPosSubChain P C) (k : Fin n) :
    Real.sqrt (‖C k.succ‖ * (1 - ‖C k.castSucc‖)) ≤
      ‖CFC.sqrt (P - C k.castSucc) * CFC.sqrt (M * C k.succ * star M)‖ := by
  have hP_nonneg : 0 ≤ P := StarProjection.nonneg_of_isStarProjection hP
  have hP_norm : ‖P‖ = 1 := clm_isStarProjection_norm_eq_one_of_ne_zero hP hP0
  have hPM_left : P * M = M := by
    calc P * M = P * (P * M * P) := by rw [hPMP]
      _ = (P * P) * M * P := by simp only [mul_assoc]
      _ = P * M * P := by rw [hP.isIdempotentElem.eq]
      _ = M := hPMP
  have hM_right : star M * P = star M := by
    have h := congrArg star hPM_left
    simpa only [star_mul, hP.isSelfAdjoint.star_eq] using h
  have hCk_le_1 : ‖C k.castSucc‖ ≤ 1 := by
    rw [← hP_norm]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (hC.le_last k.castSucc)
      (hC.nonneg k.castSucc)
  have h1c_nonneg : 0 ≤ 1 - ‖C k.castSucc‖ := sub_nonneg.mpr hCk_le_1
  have hCk_nonneg : 0 ≤ C k.castSucc := hC.nonneg k.castSucc
  have hCk1_nonneg : 0 ≤ C k.succ := hC.nonneg k.succ
  have hP_sub_nonneg : 0 ≤ P - C k.castSucc := hC.sub_nonneg k.castSucc
  have hMC_nonneg : 0 ≤ M * C k.succ * star M := star_right_conjugate_nonneg hCk1_nonneg M
  let S : H →L[ℂ] H := CFC.sqrt (M * C k.succ * star M)
  have hS_nonneg : 0 ≤ S := CFC.sqrt_nonneg _
  have hS_sa : IsSelfAdjoint S := hS_nonneg.isSelfAdjoint
  have hS_sq : S * S = M * C k.succ * star M := CFC.sqrt_mul_sqrt_self _ hMC_nonneg
  have hsqrtP_sq : ‖CFC.sqrt (P - C k.castSucc) * S‖ ^ 2 = ‖S * (P - C k.castSucc) * S‖ := by
    calc ‖CFC.sqrt (P - C k.castSucc) * S‖ ^ 2
        = ‖CFC.sqrt (P - C k.castSucc) * S‖ * ‖CFC.sqrt (P - C k.castSucc) * S‖ := sq _
      _ = ‖star (CFC.sqrt (P - C k.castSucc) * S) * (CFC.sqrt (P - C k.castSucc) * S)‖ :=
          CStarRing.norm_star_mul_self.symm
      _ = ‖S * (CFC.sqrt (P - C k.castSucc) * CFC.sqrt (P - C k.castSucc)) * S‖ := by
          rw [star_mul, hS_sa.star_eq, (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq]
          simp only [mul_assoc]
      _ = ‖S * (P - C k.castSucc) * S‖ := by
          rw [CFC.sqrt_mul_sqrt_self (P - C k.castSucc) hP_sub_nonneg]
  have hCk_le_smul : C k.castSucc ≤ (‖C k.castSucc‖ : ℝ) • P := by
    have hnorm : C k.castSucc ≤ algebraMap ℝ (H →L[ℂ] H) ‖C k.castSucc‖ :=
      IsSelfAdjoint.le_algebraMap_norm_self (C k.castSucc) hCk_nonneg.isSelfAdjoint
    have hconj := hP.isSelfAdjoint.conjugate_le_conjugate hnorm
    rw [hP.conjugate_of_nonneg_of_le hCk_nonneg (hC.le_last k.castSucc),
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      hP.isIdempotentElem.eq] at hconj
    exact hconj
  have hsmul_le_sub : (1 - ‖C k.castSucc‖) • P ≤ P - C k.castSucc := by
    rw [sub_smul, one_smul]
    exact sub_le_sub_left hCk_le_smul P
  have hSPS_eq : ‖S * P * S‖ = ‖M * C k.succ * star M‖ := by
    have h1 : (S * P) * star (S * P) = S * P * S := by
      calc (S * P) * star (S * P)
          = S * (P * P) * S := by
              rw [star_mul, hP.isSelfAdjoint.star_eq, hS_sa.star_eq]
              simp only [mul_assoc]
        _ = S * P * S := by rw [hP.isIdempotentElem.eq]
    have h2 : star (S * P) * (S * P) = P * (S * S) * P := by
      rw [star_mul, hP.isSelfAdjoint.star_eq, hS_sa.star_eq]; simp only [mul_assoc]
    calc ‖S * P * S‖
        = ‖(S * P) * star (S * P)‖ := by rw [h1]
      _ = ‖S * P‖ * ‖S * P‖ := CStarRing.norm_self_mul_star
      _ = ‖star (S * P) * (S * P)‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖P * (M * C k.succ * star M) * P‖ := by rw [h2, hS_sq]
      _ = ‖M * C k.succ * star M‖ := by
          have hPM_eq : P * (M * C k.succ * star M) * P = M * C k.succ * star M := by
            calc P * (M * C k.succ * star M) * P
                = (P * M) * C k.succ * (star M * P) := by simp only [mul_assoc]
              _ = M * C k.succ * star M := by rw [hPM_left, hM_right]
          rw [hPM_eq]
  have hfirst : (1 - ‖C k.castSucc‖) * ‖M * C k.succ * star M‖ ≤
      ‖CFC.sqrt (P - C k.castSucc) * S‖ ^ 2 := by
    have h0_le : 0 ≤ S * ((1 - ‖C k.castSucc‖) • P) * S :=
      hS_sa.conjugate_nonneg (smul_nonneg h1c_nonneg hP_nonneg)
    have hle_S : S * ((1 - ‖C k.castSucc‖) • P) * S ≤ S * (P - C k.castSucc) * S :=
      hS_sa.conjugate_le_conjugate hsmul_le_sub
    have hnorm_le := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle_S h0_le
    rw [mul_smul_comm, smul_mul_assoc, norm_smul, Real.norm_of_nonneg h1c_nonneg, hSPS_eq,
      ← hsqrtP_sq] at hnorm_le
    exact hnorm_le
  let R : H →L[ℂ] H := CFC.sqrt (C k.succ)
  have hR_nonneg : 0 ≤ R := CFC.sqrt_nonneg _
  have hR_sa : IsSelfAdjoint R := hR_nonneg.isSelfAdjoint
  have hR_sq : R * R = C k.succ := CFC.sqrt_mul_sqrt_self _ hCk1_nonneg
  have hCP : C k.succ * P = C k.succ :=
    (hP.mul_right_and_mul_left_of_nonneg_of_le hCk1_nonneg (hC.le_last k.succ)).1
  have hR_one_sub : R * (1 - P) = 0 := by
    have hC_one_sub : C k.succ * (1 - P) = 0 := by rw [mul_sub, mul_one, hCP, sub_self]
    have hcomp_sa : IsSelfAdjoint (1 - P) :=
      (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub hP.isSelfAdjoint
    have hsq0 : ‖R * (1 - P)‖ * ‖R * (1 - P)‖ = 0 := by
      calc ‖R * (1 - P)‖ * ‖R * (1 - P)‖
          = ‖star (R * (1 - P)) * (R * (1 - P))‖ := CStarRing.norm_star_mul_self.symm
        _ = ‖(1 - P) * (R * R * (1 - P))‖ := by
            rw [star_mul, hcomp_sa.star_eq, hR_sa.star_eq]; simp only [mul_assoc]
        _ = 0 := by rw [hR_sq, hC_one_sub, mul_zero, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq0)
  have hRP : R * P = R := by
    have h := hR_one_sub
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  have hRPR : R * P * R = C k.succ := by rw [hRP, hR_sq]
  have hRM_eq : ‖R * (star M * M) * R‖ = ‖M * C k.succ * star M‖ := by
    have h1 : R * (star M * M) * R = star (M * R) * (M * R) := by
      rw [star_mul, hR_sa.star_eq]; simp only [mul_assoc]
    have h2 : (M * R) * star (M * R) = M * C k.succ * star M := by
      rw [star_mul, hR_sa.star_eq, mul_assoc, ← mul_assoc R R, hR_sq, mul_assoc]
    calc ‖R * (star M * M) * R‖
        = ‖star (M * R) * (M * R)‖ := by rw [h1]
      _ = ‖M * R‖ * ‖M * R‖ := CStarRing.norm_star_mul_self
      _ = ‖(M * R) * star (M * R)‖ := CStarRing.norm_self_mul_star.symm
      _ = ‖M * C k.succ * star M‖ := by rw [h2]
  have hsecond : ‖C k.succ‖ ≤ ‖M * C k.succ * star M‖ := by
    have h0_le : 0 ≤ R * P * R := hR_sa.conjugate_nonneg hP_nonneg
    have hle_R : R * P * R ≤ R * (star M * M) * R := hR_sa.conjugate_le_conjugate hPM
    have hnorm_le := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle_R h0_le
    rwa [hRPR, hRM_eq] at hnorm_le
  have hmul : ‖C k.succ‖ * (1 - ‖C k.castSucc‖) ≤
      ‖CFC.sqrt (P - C k.castSucc) * S‖ ^ 2 := by
    calc ‖C k.succ‖ * (1 - ‖C k.castSucc‖)
        ≤ ‖M * C k.succ * star M‖ * (1 - ‖C k.castSucc‖) :=
          mul_le_mul_of_nonneg_right hsecond h1c_nonneg
      _ = (1 - ‖C k.castSucc‖) * ‖M * C k.succ * star M‖ := mul_comm _ _
      _ ≤ ‖CFC.sqrt (P - C k.castSucc) * S‖ ^ 2 := hfirst
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hmul⟩

/-- Every nonzero orthogonal projection on `H` belongs to `projSupportedSet H`. -/
theorem isStarProjection_mem_projSupportedSet {P : H →L[ℂ] H}
    (hP0 : P ≠ 0) (hP : IsStarProjection P) : P ∈ projSupportedSet H :=
  ⟨P, hP0, hP, by rw [hP.isIdempotentElem.eq, hP.isIdempotentElem.eq],
    by rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]⟩

/-- Trigonometric lower bound for projection-supported operators: for `0 < n` and every
`M ∈ projSupportedSet H`, `(2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ powNilpotentDist n M`. -/
theorem inv_two_mul_cos_le_powNilpotentDist_of_mem_projSupportedSet {n : ℕ} (hn : 0 < n)
    {M : H →L[ℂ] H} (hM : M ∈ projSupportedSet H) :
    (2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ powNilpotentDist n M := by
  obtain ⟨P, hP0, hP, hPMP, hPM⟩ := mem_projSupportedSet_iff.mp hM
  have hP_nonneg : 0 ≤ P := StarProjection.nonneg_of_isStarProjection hP
  have hP_norm : ‖P‖ = 1 := clm_isStarProjection_norm_eq_one_of_ne_zero hP hP0
  have hM_eq : CFC.sqrt P * M * CFC.sqrt P = M := by
    rw [isStarProjection_cfcSqrt_eq hP, hPMP]
  have hlem := sInf_isOpPosSubChain_le_powNilpotentDist hn hP_nonneg M
  rw [hM_eq] at hlem
  refine le_trans ?_ hlem
  rw [← sInf_sqrt_mul_one_sub_eq_inv_two_mul_cos hn]
  let hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hC_ne : ((fun C : Fin (n + 1) → (H →L[ℂ] H) ↦
      Finset.univ.sup' hne_fin fun k : Fin n ↦
        ‖CFC.sqrt (P - C k.castSucc) * CFC.sqrt (M * C k.succ * star M)‖) ''
      {C : Fin (n + 1) → (H →L[ℂ] H) | IsOpPosSubChain P C}).Nonempty := by
    let C₀ : Fin (n + 1) → (H →L[ℂ] H) := fun k ↦ if k = 0 then 0 else P
    have hlast : (Fin.last n : Fin (n + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hC₀ : IsOpPosSubChain P C₀ := by
      refine isOpPosSubChain_iff.mpr ⟨by simp [C₀], ?_, by simp [C₀, hlast]⟩
      intro i j hij
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · simp [C₀, hi, hj]
      · simp [C₀, hi, hj, hP_nonneg]
      · exact absurd (le_antisymm (hij.trans (hj ▸ le_rfl)) (Fin.zero_le _)) hi
      · simp [C₀, hi, hj]
    exact ⟨_, C₀, hC₀, rfl⟩
  have hbdd_scalar : BddBelow ((fun c : Fin (n + 1) → ℝ ↦
      Finset.univ.sup' hne_fin fun k : Fin n ↦
        Real.sqrt (c k.succ * (1 - c k.castSucc))) ''
      {c : Fin (n + 1) → ℝ | c 0 = 0 ∧ Monotone c ∧ c (Fin.last n) = 1}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c, _, rfl⟩
    exact le_trans (Real.sqrt_nonneg _)
      (Finset.le_sup' (fun k : Fin n ↦ Real.sqrt (c k.succ * (1 - c k.castSucc)))
        (Finset.mem_univ ⟨0, hn⟩))
  refine le_csInf hC_ne ?_
  rintro _ ⟨C, hC, rfl⟩
  let c : Fin (n + 1) → ℝ := fun k ↦ ‖C k‖
  have hc0 : c 0 = 0 := by simp [c, hC.apply_zero]
  have hc_mono : Monotone c := fun i j hij ↦
    CStarAlgebra.norm_le_norm_of_le_of_nonneg (hC.monotone hij) (hC.nonneg i)
  have hcn : c (Fin.last n) = 1 := by simp [c, hC.apply_last, hP_norm]
  refine (csInf_le hbdd_scalar ⟨c, ⟨hc0, hc_mono, hcn⟩, rfl⟩).trans ?_
  refine Finset.sup'_le hne_fin _ fun k _ ↦ ?_
  exact (sqrt_norm_mul_one_sub_le_norm_sqrt_sub_mul_sqrt_conj hP hP0 hPMP hPM hC k).trans
    (Finset.le_sup'
      (fun j : Fin n ↦ ‖CFC.sqrt (P - C j.castSucc) * CFC.sqrt (M * C j.succ * star M)‖)
      (Finset.mem_univ k))

/-- Rank-one comparison lower bound on Hilbert space: for `0 < n`,
`Q ∈ rankProjSet n 1`, and any `M ∈ projSupportedSet H`,
`nilpotentDist Q ≤ powNilpotentDist n M`. -/
theorem nilpotentDist_le_powNilpotentDist_of_mem_projSupportedSet {n : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ rankProjSet n 1)
    {M : H →L[ℂ] H} (hM : M ∈ projSupportedSet H) :
    nilpotentDist Q ≤ powNilpotentDist n M := by
  rw [nilpotentDist_of_mem_rankProjSet_one hn hQ]
  exact inv_two_mul_cos_le_powNilpotentDist_of_mem_projSupportedSet hn hM

/-- **Herrero's conjecture**: for `0 < n` and every nonzero orthogonal projection `P : H →L[ℂ] H`,
`(2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ powNilpotentDist n P`. -/
theorem inv_two_mul_cos_le_powNilpotentDist_of_isStarProjection {n : ℕ} (hn : 0 < n)
    {P : H →L[ℂ] H} (hP0 : P ≠ 0) (hP : IsStarProjection P) :
    (2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ powNilpotentDist n P :=
  inv_two_mul_cos_le_powNilpotentDist_of_mem_projSupportedSet hn
    (isStarProjection_mem_projSupportedSet hP0 hP)

end HilbertSubchainAndTheorem2

/-! ### 2. Theorem 1, MacDonald's Conjecture, and Rank-$m$ Sharpening -/

section Theorem1AndMacDonald

open Matrix

/-- Trigonometric lower bound for projection-supported matrices (existential form): if `0 < n`
and `M : Matrix (Fin n) (Fin n) ℂ` admits a nonzero orthogonal projection `P` with
`P * M * P = M` and `P ≤ Mᴴ * M`, then `(2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ nilpotentDist M`.
-/
theorem inv_two_mul_cos_le_nilpotentDist_of_exists_proj {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : ∃ P : Matrix (Fin n) (Fin n) ℂ,
      P ≠ 0 ∧ IsStarProjection P ∧ P * M * P = M ∧ P ≤ Mᴴ * M) :
    (2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ nilpotentDist M := by
  obtain ⟨P, hP0, hP, hPMP, hPM⟩ := hM
  rw [nilpotentDist_eq_powNilpotentDist]
  refine inv_two_mul_cos_le_powNilpotentDist_of_mem_projSupportedSet hn ?_
  refine ⟨toEuclideanCLM (𝕜 := ℂ) P, ?_, toEuclideanCLM_isStarProjection_iff.mpr hP, ?_, ?_⟩
  · intro h0
    apply hP0
    exact (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective (by rwa [map_zero])
  · rw [← map_mul, ← map_mul, hPMP]
  · rw [← toEuclideanCLM_le_iff (𝕜 := ℂ), map_mul, ← Matrix.star_eq_conjTranspose, map_star] at hPM
    exact hPM

/-- Rank-one comparison lower bound for projection-supported matrices: if `0 < n`,
`Q ∈ rankProjSet n 1`, and `M : Matrix (Fin n) (Fin n) ℂ` admits a nonzero orthogonal projection
`P` with `P * M * P = M` and `P ≤ Mᴴ * M`, then `nilpotentDist Q ≤ nilpotentDist M`. -/
theorem nilpotentDist_le_nilpotentDist_of_exists_proj {n : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ rankProjSet n 1)
    {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : ∃ P : Matrix (Fin n) (Fin n) ℂ,
      P ≠ 0 ∧ IsStarProjection P ∧ P * M * P = M ∧ P ≤ Mᴴ * M) :
    nilpotentDist Q ≤ nilpotentDist M := by
  rw [nilpotentDist_of_mem_rankProjSet_one hn hQ]
  exact inv_two_mul_cos_le_nilpotentDist_of_exists_proj hn hM

/-- Explicit-projection trigonometric lower bound: if `0 < n`, `P ≠ 0`, `IsStarProjection P`,
`P * M * P = M`, and `P ≤ Mᴴ * M`, then `(2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ nilpotentDist M`.
-/
theorem inv_two_mul_cos_le_nilpotentDist {n : ℕ} (hn : 0 < n)
    {M P : Matrix (Fin n) (Fin n) ℂ} (hP0 : P ≠ 0) (hP : IsStarProjection P)
    (hPMP : P * M * P = M) (hPM : P ≤ Mᴴ * M) :
    (2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ nilpotentDist M :=
  inv_two_mul_cos_le_nilpotentDist_of_exists_proj hn ⟨P, hP0, hP, hPMP, hPM⟩

/-- **MacDonald's conjecture** (1995): for every `0 < n` and every nonzero orthogonal projection
`P : Matrix (Fin n) (Fin n) ℂ`, `(2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ nilpotentDist P`. -/
theorem inv_two_mul_cos_le_nilpotentDist_of_isStarProjection {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP0 : P ≠ 0) (hP : IsStarProjection P) :
    (2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ nilpotentDist P :=
  inv_two_mul_cos_le_nilpotentDist hn hP0 hP
    (by rw [hP.isIdempotentElem.eq, hP.isIdempotentElem.eq])
    (by rw [← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq])

end Theorem1AndMacDonald

section RankSharpening

open Matrix

private lemma rank_le_of_posSemidef_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hAB : A ≤ B) : A.rank ≤ B.rank := by
  have hsub_psd : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have hBx0 : star x ⬝ᵥ B *ᵥ x = 0 := by rw [hx, dotProduct_zero]
    have h0_le : 0 ≤ star x ⬝ᵥ A *ᵥ x := hA.dotProduct_mulVec_nonneg x
    have hsub_nonneg : 0 ≤ star x ⬝ᵥ (B - A) *ᵥ x := hsub_psd.dotProduct_mulVec_nonneg x
    have hsub_eq : star x ⬝ᵥ (B - A) *ᵥ x = -(star x ⬝ᵥ A *ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hBx0, zero_sub]
    have hAx0 : star x ⬝ᵥ A *ᵥ x = 0 := le_antisymm (neg_nonneg.mp (hsub_eq ▸ hsub_nonneg)) h0_le
    exact hA.dotProduct_mulVec_zero_iff.mp hAx0
  have hB_rn := B.mulVecLin.finrank_range_add_finrank_ker
  have hA_rn := A.mulVecLin.finrank_range_add_finrank_ker
  have hker_le := Submodule.finrank_mono hker
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℂ (Fin n → ℂ) at hA_rn
  change B.rank + Module.finrank ℂ (LinearMap.ker B.mulVecLin) =
    Module.finrank ℂ (Fin n → ℂ) at hB_rn
  omega

private lemma rank_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  change Module.finrank ℂ (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank ℂ (LinearMap.range A.mulVecLin) +
      Module.finrank ℂ (LinearMap.range B.mulVecLin)
  have hrange : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hrange
  omega

private lemma rank_fin_sum_le {d n : ℕ} (f : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    (∑ i : Fin d, f i).rank ≤ ∑ i : Fin d, (f i).rank := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact (rank_add_le _ _).trans (Nat.add_le_add_right (ih _) _)

/-- Equality of ranks `P.rank = M.rank` under `IsStarProjection P`, `P * M * P = M`, and
`P ≤ Mᴴ * M`. -/
theorem rank_eq_of_isStarProjection_mul_eq_of_le {n : ℕ}
    {M P : Matrix (Fin n) (Fin n) ℂ} (hP : IsStarProjection P)
    (hPMP : P * M * P = M) (hPM : P ≤ Mᴴ * M) : P.rank = M.rank := by
  have hM_le_P : M.rank ≤ P.rank := by
    rw [← hPMP]
    exact (rank_mul_le_left (P * M) P).trans (rank_mul_le_left P M)
  have hP_psd : P.PosSemidef := by
    have hPP : P * Pᴴ = P := by
      rw [← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
    exact hPP ▸ posSemidef_self_mul_conjTranspose P
  have hP_le_MM : P.rank ≤ (Mᴴ * M).rank := rank_le_of_posSemidef_le hP_psd hPM
  have hMM_le_M : (Mᴴ * M).rank ≤ M.rank := rank_mul_le_right Mᴴ M
  exact le_antisymm (hP_le_MM.trans hMM_le_M) hM_le_P

private lemma isStarProjection_rank_pos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP0 : P ≠ 0) (hP : IsStarProjection P) : 0 < P.rank := by
  by_contra! h0
  have hrk0 : P.rank = 0 := Nat.eq_zero_of_le_zero h0
  exact hP0 (isStarProjection_eq_zero_of_rank_eq_zero hP hrk0)

private lemma sum_fin_sub_telescope {n d r : ℕ} (hrd : r + d ≤ n)
    (C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ) :
    ∑ j : Fin d, (C ⟨r + j.val + 1, by omega⟩ - C ⟨r + j.val, by omega⟩) =
      C ⟨r + d, by omega⟩ - C ⟨r, by omega⟩ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin d,
        (C ⟨r + i.castSucc.val + 1, by omega⟩ - C ⟨r + i.castSucc.val, by omega⟩) =
        C ⟨r + d, by omega⟩ - C ⟨r, by omega⟩ := by
      simpa only [Fin.val_castSucc] using ih (by omega)
    rw [hprev]
    simp only [Fin.val_last]
    abel_nf

private lemma norm_subChain_threshold_eq_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP0 : P ≠ 0) (hP : IsStarProjection P)
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hC : IsPosSubChain P C) :
    ‖C ⟨n - P.rank + 1, by
      have hpos := isStarProjection_rank_pos hP0 hP
      have hle := P.rank_le_width
      omega⟩‖ = 1 := by
  have hpos : 0 < P.rank := isStarProjection_rank_pos hP0 hP
  have hle : P.rank ≤ n := P.rank_le_width
  let r : ℕ := n - P.rank + 1
  have hr_le : r ≤ n := by omega
  let k₀ : Fin (n + 1) := ⟨r, Nat.lt_succ_of_le hr_le⟩
  have hP_norm : ‖P‖ = 1 := isStarProjection_norm_eq_one_of_ne_zero hP hP0
  have hCk_le : ‖C k₀‖ ≤ 1 := by
    rw [← hP_norm, ← l2_opNorm_toEuclideanCLM (𝕜 := ℂ), ← l2_opNorm_toEuclideanCLM (𝕜 := ℂ)]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
      ((toEuclideanCLM_le_iff (C k₀) P).mpr (hC.le_last k₀))
      (hC.posSemidef k₀).nonneg_toEuclideanCLM
  refine le_antisymm hCk_le ?_
  by_contra! hlt
  let t : ℝ := 1 - ‖C k₀‖
  have ht_pos : 0 < t := sub_pos.mpr hlt
  have hP_proj_clm : IsStarProjection (toEuclideanCLM (𝕜 := ℂ) P) :=
    toEuclideanCLM_isStarProjection_iff.mpr hP
  have hCk_sa : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℂ) (C k₀)) :=
    (hC.posSemidef k₀).nonneg_toEuclideanCLM.isSelfAdjoint
  have hle_norm : toEuclideanCLM (𝕜 := ℂ) (C k₀) ≤
      algebraMap ℝ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ‖C k₀‖ := by
    rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℂ)]
    exact IsSelfAdjoint.le_algebraMap_norm_self (toEuclideanCLM (𝕜 := ℂ) (C k₀)) hCk_sa
  have hconj := hP_proj_clm.isSelfAdjoint.conjugate_le_conjugate hle_norm
  rw [hP_proj_clm.conjugate_of_nonneg_of_le (hC.posSemidef k₀).nonneg_toEuclideanCLM
      ((toEuclideanCLM_le_iff (C k₀) P).mpr (hC.le_last k₀)), Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one, smul_mul_assoc, hP_proj_clm.isIdempotentElem.eq] at hconj
  have hconj' : toEuclideanCLM (𝕜 := ℂ) (C k₀) ≤
      (‖C k₀‖ : ℂ) • toEuclideanCLM (𝕜 := ℂ) P := by
    rwa [show ‖C k₀‖ • toEuclideanCLM (𝕜 := ℂ) P =
      (‖C k₀‖ : ℂ) • toEuclideanCLM (𝕜 := ℂ) P by ext x i; simp [Complex.real_smul]] at hconj
  have hle_smul : t • P ≤ P - C k₀ := by
    rw [show t • P = (1 - (‖C k₀‖ : ℂ)) • P by ext i j; simp [t, Complex.real_smul],
      ← toEuclideanCLM_le_iff (𝕜 := ℂ), map_sub, map_smul,
      show (1 - (‖C k₀‖ : ℂ)) • toEuclideanCLM (𝕜 := ℂ) P =
        toEuclideanCLM (𝕜 := ℂ) P - (‖C k₀‖ : ℂ) • toEuclideanCLM (𝕜 := ℂ) P by
        ext x i; simp [sub_mul]]
    exact sub_le_sub_left hconj' (toEuclideanCLM (𝕜 := ℂ) P)
  have htP_psd : (t • P).PosSemidef := by
    have hP_psd : P.PosSemidef := by
      have hPP : P * Pᴴ = P := by
        rw [← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
      exact hPP ▸ posSemidef_self_mul_conjTranspose P
    exact hP_psd.smul ht_pos.le
  have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
  have hrk_smul : (t • P).rank = P.rank := by
    rw [show t • P = (t : ℂ) • P by ext i j; simp [Complex.real_smul]]
    exact rank_smul_of_mem_nonZeroDivisors P (mem_nonZeroDivisors_iff_ne_zero.mpr ht_ne)
  have hrk_le : P.rank ≤ (P - C k₀).rank :=
    hrk_smul ▸ rank_le_of_posSemidef_le htP_psd hle_smul
  have htele : P - C k₀ = ∑ j : Fin (n - r),
      (C ⟨r + j.val + 1, by omega⟩ - C ⟨r + j.val, by omega⟩) := by
    have h := sum_fin_sub_telescope (n := n) (d := n - r) (r := r) (by omega) C
    have hlast : (⟨r + (n - r), by omega⟩ : Fin (n + 1)) = Fin.last n := by
      ext; simp; omega
    rw [h, hlast, hC.apply_last]
  have hrk_sub : (P - C k₀).rank ≤ n - r := by
    rw [htele]
    refine (rank_fin_sum_le _).trans ?_
    calc ∑ j : Fin (n - r), (C ⟨r + j.val + 1, by omega⟩ - C ⟨r + j.val, by omega⟩).rank
        ≤ ∑ _j : Fin (n - r), 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          let idx : Fin n := ⟨r + j.val, by omega⟩
          simpa only [idx, Fin.succ_mk, Fin.castSucc_mk] using hC.rank_sub_le idx
      _ = n - r := by simp
  omega

/-- **Sharpened rank-$m$ bound** (trigonometric form): if `0 < n`, `P ≠ 0`, `IsStarProjection P`,
`P * M * P = M`, `P ≤ Mᴴ * M`, and `P.rank = m`, then
`(2 * Real.cos (Real.pi / ((n : ℝ) - m + 3)))⁻¹ ≤ nilpotentDist M`. -/
theorem inv_two_mul_cos_le_nilpotentDist_of_rank_eq {n m : ℕ} (hn : 0 < n)
    {M P : Matrix (Fin n) (Fin n) ℂ} (hP0 : P ≠ 0) (hP : IsStarProjection P)
    (hPMP : P * M * P = M) (hPM : P ≤ Mᴴ * M) (hm : P.rank = m) :
    (2 * Real.cos (Real.pi / ((n : ℝ) - m + 3)))⁻¹ ≤ nilpotentDist M := by
  have hpos : 0 < m := hm ▸ isStarProjection_rank_pos hP0 hP
  have hle : m ≤ n := hm ▸ P.rank_le_width
  let r : ℕ := n - m + 1
  have hr_pos : 0 < r := by omega
  have hr_le : r ≤ n := by omega
  have hcast : ((r : ℝ) + 2) = (n : ℝ) - m + 3 := by
    dsimp only [r]
    rw [Nat.cast_add, Nat.cast_sub hle]
    push_cast
    ring
  rw [← hcast]
  have hP_nonneg : 0 ≤ P := by
    have hPP : P * Pᴴ = P := by
      rw [← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
    exact nonneg_iff_posSemidef.mpr (hPP ▸ posSemidef_self_mul_conjTranspose P)
  have hM_eq : CFC.sqrt P * M * CFC.sqrt P = M := by
    have hsqrt : CFC.sqrt P = P := CFC.sqrt_unique hP.isIdempotentElem.eq hP_nonneg
    rw [hsqrt, hPMP]
  rw [← hM_eq, nilpotentDist_sqrt_mul_mul_sqrt hn hP_nonneg M,
    ← sInf_sqrt_mul_one_sub_eq_inv_two_mul_cos hr_pos]
  let hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let hne_r : (Finset.univ : Finset (Fin r)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hr_pos⟩⟩
  have hC_ne : ((fun C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ ↦
      Finset.univ.sup' hne_fin fun k : Fin n ↦
        ‖CFC.sqrt (P - C k.castSucc) * CFC.sqrt (M * C k.succ * Mᴴ)‖) ''
      {C | IsPosSubChain P C}).Nonempty := by
    obtain ⟨C₀, hC₀⟩ := IsPosSubChain.nonempty hP_nonneg
    exact ⟨_, C₀, hC₀, rfl⟩
  have hbdd_scalar : BddBelow ((fun c : Fin (r + 1) → ℝ ↦
      Finset.univ.sup' hne_r fun k : Fin r ↦ Real.sqrt (c k.succ * (1 - c k.castSucc))) ''
      {c : Fin (r + 1) → ℝ | c 0 = 0 ∧ Monotone c ∧ c (Fin.last r) = 1}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c, _, rfl⟩
    exact le_trans (Real.sqrt_nonneg _)
      (Finset.le_sup' (fun k : Fin r ↦ Real.sqrt (c k.succ * (1 - c k.castSucc)))
        (Finset.mem_univ ⟨0, hr_pos⟩))
  refine le_csInf hC_ne ?_
  rintro _ ⟨C, hC, rfl⟩
  let C_clm : Fin (n + 1) → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    fun k ↦ toEuclideanCLM (𝕜 := ℂ) (C k)
  let P_clm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    toEuclideanCLM (𝕜 := ℂ) P
  let M_clm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    toEuclideanCLM (𝕜 := ℂ) M
  have hC_clm : IsOpPosSubChain P_clm C_clm :=
    ⟨by simp [C_clm, hC.apply_zero],
      fun i j hij ↦ (toEuclideanCLM_le_iff (C i) (C j)).mpr (hC.monotone hij),
      by simp [C_clm, P_clm, hC.apply_last]⟩
  have hP0_clm : P_clm ≠ 0 := fun h0 ↦
    hP0 ((toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective (by simpa [P_clm] using h0))
  have hP_clm : IsStarProjection P_clm := toEuclideanCLM_isStarProjection_iff.mpr hP
  have hPMP_clm : P_clm * M_clm * P_clm = M_clm := by
    simp only [P_clm, M_clm, ← map_mul, hPMP]
  have hPM_clm : P_clm ≤ star M_clm * M_clm := by
    simpa only [P_clm, M_clm, ← map_star, ← map_mul, toEuclideanCLM_le_iff,
      star_eq_conjTranspose] using hPM
  let c : Fin (r + 1) → ℝ := fun j ↦ ‖C ⟨j.val, by omega⟩‖
  have hc0 : c 0 = 0 := by simp [c, hC.apply_zero]
  have hc_mono : Monotone c := fun i j hij ↦ by
    dsimp only [c]
    rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℂ), ← l2_opNorm_toEuclideanCLM (𝕜 := ℂ)]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
      ((toEuclideanCLM_le_iff _ _).mpr (hC.monotone (Fin.le_iff_val_le_val.mpr hij)))
      (hC.posSemidef _).nonneg_toEuclideanCLM
  have hcr : c (Fin.last r) = 1 := by
    have h1 := norm_subChain_threshold_eq_one hP0 hP hC
    dsimp only [c]
    convert h1 using 2
    ext; simp [r, hm]
  refine (csInf_le hbdd_scalar ⟨c, ⟨hc0, hc_mono, hcr⟩, rfl⟩).trans ?_
  refine Finset.sup'_le hne_r _ fun k _ ↦ ?_
  let k' : Fin n := ⟨k.val, by omega⟩
  have hbound := sqrt_norm_mul_one_sub_le_norm_sqrt_sub_mul_sqrt_conj
    hP_clm hP0_clm hPMP_clm hPM_clm hC_clm k'
  have hsqrt_c : Real.sqrt (c k.succ * (1 - c k.castSucc)) =
      Real.sqrt (‖C_clm k'.succ‖ * (1 - ‖C_clm k'.castSucc‖)) := by
    simp only [c, C_clm, l2_opNorm_toEuclideanCLM]
    rfl
  have hnorm_eq : ‖CFC.sqrt (P_clm - C_clm k'.castSucc) *
        CFC.sqrt (M_clm * C_clm k'.succ * star M_clm)‖ =
      ‖CFC.sqrt (P - C k'.castSucc) * CFC.sqrt (M * C k'.succ * Mᴴ)‖ := by
    have hsub_psd : (P - C k'.castSucc).PosSemidef := hC.last_sub_posSemidef k'.castSucc
    have hX_psd : (M * C k'.succ * Mᴴ).PosSemidef :=
      (hC.posSemidef k'.succ).mul_mul_conjTranspose_same M
    rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℂ), map_mul, hsub_psd.toEuclideanCLM_cfcSqrt_eq,
      hX_psd.toEuclideanCLM_cfcSqrt_eq, map_sub, map_mul, map_mul, ← Matrix.star_eq_conjTranspose,
      map_star]
  rw [hsqrt_c]
  refine (hbound.trans_eq hnorm_eq).trans ?_
  exact Finset.le_sup' (fun j : Fin n ↦
    ‖CFC.sqrt (P - C j.castSucc) * CFC.sqrt (M * C j.succ * Mᴴ)‖) (Finset.mem_univ k')

/-- **Sharpened rank-$m$ bound**: if `0 < n`, `P ≠ 0`, `IsStarProjection P`, `P * M * P = M`,
`P ≤ Mᴴ * M`, `P.rank = m`, and `R ∈ rankProjSet (n - m + 1) 1`, then
`nilpotentDist R ≤ nilpotentDist M`. -/
theorem nilpotentDist_le_nilpotentDist_of_rank_eq {n m : ℕ} (hn : 0 < n)
    {M P : Matrix (Fin n) (Fin n) ℂ} (hP0 : P ≠ 0) (hP : IsStarProjection P)
    (hPMP : P * M * P = M) (hPM : P ≤ Mᴴ * M) (hm : P.rank = m)
    {R : Matrix (Fin (n - m + 1)) (Fin (n - m + 1)) ℂ} (hR : R ∈ rankProjSet (n - m + 1) 1) :
    nilpotentDist R ≤ nilpotentDist M := by
  have hle : m ≤ n := hm ▸ P.rank_le_width
  have hR_val := nilpotentDist_of_mem_rankProjSet_one (Nat.succ_pos (n - m)) hR
  have hcast : ((n - m + 1 : ℕ) : ℝ) + 2 = (n : ℝ) - m + 3 := by
    rw [Nat.cast_add, Nat.cast_sub hle]
    push_cast
    ring
  rw [hR_val, hcast]
  exact inv_two_mul_cos_le_nilpotentDist_of_rank_eq hn hP0 hP hPMP hPM hm

end RankSharpening

end Papers.arxiv_2307_04463
