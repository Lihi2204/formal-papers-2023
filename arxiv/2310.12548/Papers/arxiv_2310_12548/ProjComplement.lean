module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
public import Papers.arxiv_2310_12548.CuntzCalculus
public import Papers.arxiv_2310_12548.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Projection
import TauCeti.Analysis.CStarAlgebra.Compression

/-!
# Orthogonal Complements of Subequivalent Projections in $\mathrm{M}_\infty(A)_+$

Formalizes **Theorem 2.1 (2)** (`\label{thm:2.1}` (2)) from Section 2 of George A. Elliott,
Qingzhai Fan, and Xiaochun Fang, *Non unital generalized tracially approximated $C^*$-algebras*
(`arXiv:2310.12548`):

- `exists_orthogonal_complement_of_proj_cuntzSubequiv`: if $a, p \in \mathrm{M}_N(A)_+$ with $p$ a
  $*$-projection and $p \precsim a$, then there exists $b \in \mathrm{M}_{2N}(A)_+$ such that
  $b \cdot \iota_{N,2N}(p) = 0$ and $b + \iota_{N,2N}(p) \sim \iota_{N,2N}(a)$.
- `exists_orthogonal_complement_of_proj_stabCuntzSubequiv`: stabilized `StabilizedPos A` form
  of **Theorem 2.1 (2)** in $\mathrm{M}_\infty(A)_+$.

## Main declarations

- `Papers.arxiv_2310_12548.exists_orthogonal_complement_of_proj_cuntzSubequiv`
- `Papers.arxiv_2310_12548.exists_orthogonal_complement_of_proj_stabCuntzSubequiv`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - `\label{thm:2.1}` (2): `exists_orthogonal_complement_of_proj_cuntzSubequiv`,
    `exists_orthogonal_complement_of_proj_stabCuntzSubequiv`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open CStarModule Filter Topology WithCStarModule
open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

/-! ### Unital Corner-Domination Helpers (Opaque Carrier) -/

section UnitalCornerHelpers

variable {U : Type*} [CStarAlgebra U] [PartialOrder U] [StarOrderedRing U]

private lemma proj_le_cfc_plateau_of_comm {q_U a_U : U} (hq : IsStarProjection q_U)
    (ha : 0 ≤ a_U) {η : ℝ} (hη : 0 < η)
    (hqf : q_U * cfc (CStarAlgebra.plateauFun η) a_U = q_U)
    (hfq : cfc (CStarAlgebra.plateauFun η) a_U * q_U = q_U) :
    η • q_U ≤ a_U := by
  let f_U : U := cfc (CStarAlgebra.plateauFun η) a_U
  have hf_c : Continuous (CStarAlgebra.plateauFun η) := CStarAlgebra.continuous_plateauFun η
  have hcf_le_a : η • f_U ≤ a_U := by
    have ha_cfc : a_U = cfc (fun t : ℝ ↦ t) a_U := (cfc_id' ℝ a_U ha.isSelfAdjoint).symm
    dsimp [f_U]
    conv_lhs => rw [← cfc_const_mul η (CStarAlgebra.plateauFun η) a_U hf_c.continuousOn]
    conv_rhs => rw [ha_cfc]
    refine cfc_mono (fun t ht ↦ ?_) (continuous_const.mul hf_c).continuousOn continuousOn_id
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg ha ht
    rw [CStarAlgebra.plateauFun_apply]
    have h1 : η * min (max (t / η) 0) 1 ≤ η * (t / η) :=
      mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans (max_le le_rfl (div_nonneg ht0 hη.le))) hη.le
    exact h1.trans_eq (mul_div_cancel₀ t hη.ne')
  have hq_le_f : q_U ≤ f_U := by
    have hf_nn : 0 ≤ f_U := cfc_nonneg fun t _ ↦ CStarAlgebra.plateauFun_nonneg η t
    have h1q_sa : IsSelfAdjoint ((1 : U) - q_U) := (IsSelfAdjoint.one U).sub hq.isSelfAdjoint
    have hconj : 0 ≤ ((1 : U) - q_U) * f_U * ((1 : U) - q_U) := h1q_sa.conjugate_nonneg hf_nn
    have heq : ((1 : U) - q_U) * f_U * ((1 : U) - q_U) = f_U - q_U := by
      calc ((1 : U) - q_U) * f_U * ((1 : U) - q_U)
          = f_U - q_U * f_U - f_U * q_U + (q_U * f_U) * q_U := by
              simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
        _ = f_U - q_U := by rw [hqf, hfq, hq.isIdempotentElem.eq]; abel
    exact sub_nonneg.mp (heq ▸ hconj)
  exact (smul_le_smul_of_nonneg_left hq_le_f hη.le).trans hcf_le_a

private lemma corner_domination_of_sub_smul_nonneg {q_U a_U : U} (hq : IsStarProjection q_U)
    {c : ℝ} (hc : 0 < c) (hsub : c • q_U ≤ a_U) :
    ∃ K : ℝ, 0 < K ∧
      q_U + (1 - q_U) * a_U * (1 - q_U) ≤ K • a_U := by
  let r_U : U := 1 - q_U
  let d_U : U := a_U - c • q_U
  have hd : 0 ≤ d_U := sub_nonneg.mpr hsub
  have hq_sa : IsSelfAdjoint q_U := hq.isSelfAdjoint
  have hr_sa : IsSelfAdjoint r_U := (IsSelfAdjoint.one U).sub hq_sa
  have hrq : r_U * q_U = 0 := by
    dsimp [r_U]; rw [sub_mul, one_mul, hq.isIdempotentElem.eq, sub_self]
  have hqr : q_U * r_U = 0 := by
    dsimp [r_U]; rw [mul_sub, mul_one, hq.isIdempotentElem.eq, sub_self]
  have hqr_one : q_U + r_U = 1 := add_sub_cancel q_U 1
  have hrar : r_U * a_U * r_U = r_U * d_U * r_U := by
    have h1 : (1 - q_U) * (a_U - c • q_U) * (1 - q_U) =
        (1 - q_U) * a_U * (1 - q_U) - c • ((1 - q_U) * q_U * (1 - q_U)) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
    calc r_U * a_U * r_U
        = r_U * a_U * r_U - c • (r_U * q_U * r_U) := by rw [hrq, zero_mul, smul_zero, sub_zero]
      _ = r_U * d_U * r_U := h1.symm
  let z : U := Real.sqrt 2 • q_U + (1 / Real.sqrt 2) • r_U
  have hz_sa : IsSelfAdjoint z :=
    IsSelfAdjoint.add (IsSelfAdjoint.smul (rfl : IsSelfAdjoint (Real.sqrt 2)) hq_sa)
      (IsSelfAdjoint.smul (rfl : IsSelfAdjoint (1 / Real.sqrt 2)) hr_sa)
  have hconj : 0 ≤ z * d_U * z := hz_sa.conjugate_nonneg hd
  have hcs : z * d_U * z =
      (2 : ℝ) • (q_U * d_U * q_U) + q_U * d_U * r_U + r_U * d_U * q_U +
        (1 / 2 : ℝ) • (r_U * d_U * r_U) := by
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hs_inv : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by
      rw [mul_one_div, div_self (Real.sqrt_ne_zero'.mpr zero_lt_two)]
    have hs_inv2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, hs2]
    dsimp [z]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      hs2, hs_inv, mul_comm (1 / Real.sqrt 2) (Real.sqrt 2), hs_inv2, one_smul]
    abel
  have hd_decomp : d_U =
      q_U * d_U * q_U + q_U * d_U * r_U + r_U * d_U * q_U + r_U * d_U * r_U := by
    calc d_U = (q_U + r_U) * d_U * (q_U + r_U) := by rw [hqr_one, one_mul, mul_one]
      _ = q_U * d_U * q_U + q_U * d_U * r_U + r_U * d_U * q_U + r_U * d_U * r_U := by
          simp only [add_mul, mul_add]; abel
  have hqdq_le : q_U * d_U * q_U ≤ ‖d_U‖ • q_U := by
    have h1 : d_U ≤ ‖d_U‖ • (1 : U) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using hd.isSelfAdjoint.le_algebraMap_norm_self
    simpa only [mul_smul_comm, smul_mul_assoc, mul_one, hq.isIdempotentElem.eq] using
      hq_sa.conjugate_le_conjugate h1
  have hrdr_half : (1 / 2 : ℝ) • (r_U * d_U * r_U) ≤ d_U + ‖d_U‖ • q_U := by
    have hdiff : (d_U + q_U * d_U * q_U) - (1 / 2 : ℝ) • (r_U * d_U * r_U) = z * d_U * z := by
      rw [hcs]
      nth_rw 1 [hd_decomp]
      have hhalf : r_U * d_U * r_U - (1 / 2 : ℝ) • (r_U * d_U * r_U) =
          (1 / 2 : ℝ) • (r_U * d_U * r_U) := by
        nth_rw 1 [← one_smul ℝ (r_U * d_U * r_U)]
        rw [← sub_smul]; norm_num
      calc (q_U * d_U * q_U + q_U * d_U * r_U + r_U * d_U * q_U + r_U * d_U * r_U +
              q_U * d_U * q_U) - (1 / 2 : ℝ) • (r_U * d_U * r_U)
          = (2 : ℝ) • (q_U * d_U * q_U) + q_U * d_U * r_U + r_U * d_U * q_U +
              (r_U * d_U * r_U - (1 / 2 : ℝ) • (r_U * d_U * r_U)) := by
              rw [two_smul]; abel
        _ = (2 : ℝ) • (q_U * d_U * q_U) + q_U * d_U * r_U + r_U * d_U * q_U +
              (1 / 2 : ℝ) • (r_U * d_U * r_U) := by rw [hhalf]
    have hle1 : (1 / 2 : ℝ) • (r_U * d_U * r_U) ≤ d_U + q_U * d_U * q_U :=
      sub_nonneg.mp (hdiff ▸ hconj)
    exact hle1.trans (by gcongr)
  have hrdr_le : r_U * d_U * r_U ≤ (2 : ℝ) • d_U + (2 * ‖d_U‖) • q_U := by
    have h2 := smul_le_smul_of_nonneg_left hrdr_half (zero_le_two : (0 : ℝ) ≤ 2)
    rw [smul_smul, smul_add, smul_smul] at h2
    norm_num at h2
    exact h2
  let K : ℝ := max ((1 + 2 * ‖d_U‖) / c) 2
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_two (le_max_right _ _)
  have hK1 : 1 + 2 * ‖d_U‖ ≤ K * c :=
    (div_le_iff₀ hc).mp (le_max_left _ _)
  have hK2 : (2 : ℝ) ≤ K := le_max_right _ _
  refine ⟨K, hK_pos, ?_⟩
  have ha_eq : c • q_U + d_U = a_U := add_sub_cancel _ _
  calc q_U + r_U * a_U * r_U
      = q_U + r_U * d_U * r_U := by rw [hrar]
    _ ≤ q_U + ((2 : ℝ) • d_U + (2 * ‖d_U‖) • q_U) := add_le_add_right hrdr_le q_U
    _ = (1 + 2 * ‖d_U‖) • q_U + (2 : ℝ) • d_U := by
        rw [add_smul, one_smul]; abel
    _ ≤ (K * c) • q_U + K • d_U :=
        add_le_add (smul_le_smul_of_nonneg_right hK1 hq.nonneg)
          (smul_le_smul_of_nonneg_right hK2 hd)
    _ = K • (c • q_U + d_U) := by rw [smul_add, smul_smul]
    _ = K • a_U := by rw [ha_eq]

private lemma self_le_smul_add_corner {q_U a_U : U} (hq : IsStarProjection q_U) (ha : 0 ≤ a_U) :
    a_U ≤ (2 * (‖a_U‖ + 1)) • (q_U + (1 - q_U) * a_U * (1 - q_U)) := by
  let r_U : U := 1 - q_U
  have hq_sa : IsSelfAdjoint q_U := hq.isSelfAdjoint
  have hr_sa : IsSelfAdjoint r_U := (IsSelfAdjoint.one U).sub hq_sa
  have hqr_one : q_U + r_U = 1 := add_sub_cancel q_U 1
  have hconj : 0 ≤ (q_U - r_U) * a_U * (q_U - r_U) := (hq_sa.sub hr_sa).conjugate_nonneg ha
  have hdiff : (2 : ℝ) • (q_U * a_U * q_U + r_U * a_U * r_U) - a_U =
      (q_U - r_U) * a_U * (q_U - r_U) := by
    have ha_decomp : a_U =
        q_U * a_U * q_U + q_U * a_U * r_U + r_U * a_U * q_U + r_U * a_U * r_U := by
      calc a_U = (q_U + r_U) * a_U * (q_U + r_U) := by rw [hqr_one, one_mul, mul_one]
        _ = q_U * a_U * q_U + q_U * a_U * r_U + r_U * a_U * q_U + r_U * a_U * r_U := by
            simp only [add_mul, mul_add]; abel
    have hsub_exp : (q_U - r_U) * a_U * (q_U - r_U) =
        q_U * a_U * q_U - q_U * a_U * r_U - r_U * a_U * q_U + r_U * a_U * r_U := by
      simp only [sub_mul, mul_sub]; abel
    rw [hsub_exp, two_smul]
    nth_rw 5 [ha_decomp]
    abel
  have hqaq_le : q_U * a_U * q_U ≤ (‖a_U‖ + 1) • q_U := by
    have h1 : a_U ≤ (‖a_U‖ + 1) • (1 : U) := by
      have h0 : a_U ≤ ‖a_U‖ • (1 : U) := by
        simpa only [Algebra.algebraMap_eq_smul_one] using ha.isSelfAdjoint.le_algebraMap_norm_self
      exact h0.trans (smul_le_smul_of_nonneg_right (by linarith) zero_le_one)
    simpa only [mul_smul_comm, smul_mul_assoc, mul_one, hq.isIdempotentElem.eq] using
      hq_sa.conjugate_le_conjugate h1
  have hrar_le : r_U * a_U * r_U ≤ (‖a_U‖ + 1) • (r_U * a_U * r_U) := by
    have hrar_nn : 0 ≤ r_U * a_U * r_U := hr_sa.conjugate_nonneg ha
    nth_rw 1 [← one_smul ℝ (r_U * a_U * r_U)]
    exact smul_le_smul_of_nonneg_right (by linarith [norm_nonneg a_U]) hrar_nn
  calc a_U ≤ (2 : ℝ) • (q_U * a_U * q_U + r_U * a_U * r_U) := sub_nonneg.mp (hdiff ▸ hconj)
    _ ≤ (2 : ℝ) • ((‖a_U‖ + 1) • q_U + (‖a_U‖ + 1) • (r_U * a_U * r_U)) :=
        smul_le_smul_of_nonneg_left (add_le_add hqaq_le hrar_le) zero_le_two
    _ = (2 * (‖a_U‖ + 1)) • (q_U + r_U * a_U * r_U) := by rw [← smul_add, smul_smul]

end UnitalCornerHelpers

/-! ### Finite-Index Summation and $2 \times 2$ Block-Matrix Calculus -/

section BlockZero

variable {A : Type*} [Zero A]

private lemma sum_fin_prefix {M : Type*} [AddCommMonoid M] {n N : ℕ} (hnN : n ≤ N)
    (f : Fin N → M) (hf : ∀ i : Fin N, ¬ i.1 < n → f i = 0) :
    ∑ i : Fin N, f i = ∑ i : Fin n, f ⟨i.1, Nat.lt_of_lt_of_le i.2 hnN⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
  rw [Fin.sum_univ_add]
  have hzero : ∑ j : Fin k, f (Fin.natAdd n j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hf _ (by simp [Fin.natAdd])
  rw [hzero, add_zero]
  rfl

private lemma sum_fin_add_split {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (n + n) → M) :
    ∑ i : Fin (n + n), f i =
      (∑ i : Fin n, f ⟨i.1, Nat.lt_add_right n i.2⟩) +
        (∑ i : Fin n, f ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩) := by
  rw [Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ext; dsimp [Fin.natAdd]; omega

private def blockMatrix2x2 {n : ℕ}
    (X₁₁ X₁₂ X₂₁ X₂₂ : CStarMatrix (Fin n) (Fin n) A) :
    CStarMatrix (Fin (n + n)) (Fin (n + n)) A :=
  CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    if hi : i.1 < n then
      if hj : j.1 < n then X₁₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else X₁₂ ⟨i.1, hi⟩ ⟨j.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
    else
      if hj : j.1 < n then
        X₂₁ ⟨i.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩ ⟨j.1, hj⟩
      else
        X₂₂ ⟨i.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
          ⟨j.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩

omit [Zero A] in
private lemma blockMatrix2x2_apply_ll {n : ℕ}
    (X₁₁ X₁₂ X₂₁ X₂₂ : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    blockMatrix2x2 X₁₁ X₁₂ X₂₁ X₂₂ ⟨i.1, Nat.lt_add_right n i.2⟩
      ⟨j.1, Nat.lt_add_right n j.2⟩ = X₁₁ i j := by
  simp [blockMatrix2x2, CStarMatrix.ofMatrix_apply, Matrix.of_apply, i.2, j.2]

omit [Zero A] in
private lemma blockMatrix2x2_apply_lr {n : ℕ}
    (X₁₁ X₁₂ X₂₁ X₂₂ : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    blockMatrix2x2 X₁₁ X₁₂ X₂₁ X₂₂ ⟨i.1, Nat.lt_add_right n i.2⟩
      ⟨j.1 + n, Nat.add_lt_add_right j.2 n⟩ = X₁₂ i j := by
  have hj : ¬ j.1 + n < n := by omega
  simp [blockMatrix2x2, CStarMatrix.ofMatrix_apply, Matrix.of_apply, i.2, hj]

omit [Zero A] in
private lemma blockMatrix2x2_apply_rl {n : ℕ}
    (X₁₁ X₁₂ X₂₁ X₂₂ : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    blockMatrix2x2 X₁₁ X₁₂ X₂₁ X₂₂ ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩
      ⟨j.1, Nat.lt_add_right n j.2⟩ = X₂₁ i j := by
  have hi : ¬ i.1 + n < n := by omega
  simp [blockMatrix2x2, CStarMatrix.ofMatrix_apply, Matrix.of_apply, hi, j.2]

omit [Zero A] in
private lemma blockMatrix2x2_apply_rr {n : ℕ}
    (X₁₁ X₁₂ X₂₁ X₂₂ : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    blockMatrix2x2 X₁₁ X₁₂ X₂₁ X₂₂ ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩
      ⟨j.1 + n, Nat.add_lt_add_right j.2 n⟩ = X₂₂ i j := by
  have hi : ¬ i.1 + n < n := by omega
  have hj : ¬ j.1 + n < n := by omega
  simp [blockMatrix2x2, CStarMatrix.ofMatrix_apply, Matrix.of_apply, hi, hj]

omit [Zero A] in
private lemma blockMatrix2x2_ext {n : ℕ}
    {X Y : CStarMatrix (Fin (n + n)) (Fin (n + n)) A}
    (hll : ∀ i j : Fin n,
      X ⟨i.1, Nat.lt_add_right n i.2⟩ ⟨j.1, Nat.lt_add_right n j.2⟩ =
        Y ⟨i.1, Nat.lt_add_right n i.2⟩ ⟨j.1, Nat.lt_add_right n j.2⟩)
    (hlr : ∀ i j : Fin n,
      X ⟨i.1, Nat.lt_add_right n i.2⟩ ⟨j.1 + n, Nat.add_lt_add_right j.2 n⟩ =
        Y ⟨i.1, Nat.lt_add_right n i.2⟩ ⟨j.1 + n, Nat.add_lt_add_right j.2 n⟩)
    (hrl : ∀ i j : Fin n,
      X ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩ ⟨j.1, Nat.lt_add_right n j.2⟩ =
        Y ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩ ⟨j.1, Nat.lt_add_right n j.2⟩)
    (hrr : ∀ i j : Fin n,
      X ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩ ⟨j.1 + n, Nat.add_lt_add_right j.2 n⟩ =
        Y ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩ ⟨j.1 + n, Nat.add_lt_add_right j.2 n⟩) :
    X = Y := by
  ext i j
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
  · exact hll ⟨i.1, hi⟩ ⟨j.1, hj⟩
  · have h := hlr ⟨i.1, hi⟩ ⟨j.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
    have hj_eq : (⟨j.1 - n + n, Nat.add_lt_add_right
        (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2) n⟩ : Fin (n + n)) = j := by
      ext; dsimp; omega
    rwa [hj_eq] at h
  · have h := hrl ⟨i.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩ ⟨j.1, hj⟩
    have hi_eq : (⟨i.1 - n + n, Nat.add_lt_add_right
        (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2) n⟩ : Fin (n + n)) = i := by
      ext; dsimp; omega
    rwa [hi_eq] at h
  · have h := hrr ⟨i.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
      ⟨j.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
    have hi_eq : (⟨i.1 - n + n, Nat.add_lt_add_right
        (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2) n⟩ : Fin (n + n)) = i := by
      ext; dsimp; omega
    have hj_eq : (⟨j.1 - n + n, Nat.add_lt_add_right
        (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2) n⟩ : Fin (n + n)) = j := by
      ext; dsimp; omega
    rwa [hi_eq, hj_eq] at h

end BlockZero

section BlockAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A]

private lemma blockMatrix2x2_zero {n : ℕ} :
    blockMatrix2x2 (0 : CStarMatrix (Fin n) (Fin n) A) 0 0 0 = 0 := by
  refine blockMatrix2x2_ext (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) <;>
    simp [blockMatrix2x2_apply_ll, blockMatrix2x2_apply_lr, blockMatrix2x2_apply_rl,
      blockMatrix2x2_apply_rr]

private lemma blockMatrix2x2_star {n : ℕ}
    (X₁₁ X₁₂ X₂₁ X₂₂ : CStarMatrix (Fin n) (Fin n) A) :
    star (blockMatrix2x2 X₁₁ X₁₂ X₂₁ X₂₂) =
      blockMatrix2x2 (star X₁₁) (star X₂₁) (star X₁₂) (star X₂₂) := by
  refine blockMatrix2x2_ext (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · simp [CStarMatrix.star_apply, blockMatrix2x2_apply_ll]
  · simp [CStarMatrix.star_apply, blockMatrix2x2_apply_lr, blockMatrix2x2_apply_rl]
  · simp [CStarMatrix.star_apply, blockMatrix2x2_apply_rl, blockMatrix2x2_apply_lr]
  · simp [CStarMatrix.star_apply, blockMatrix2x2_apply_rr]

private lemma blockMatrix2x2_add {n : ℕ}
    (X₁₁ X₁₂ X₂₁ X₂₂ Y₁₁ Y₁₂ Y₂₁ Y₂₂ : CStarMatrix (Fin n) (Fin n) A) :
    blockMatrix2x2 X₁₁ X₁₂ X₂₁ X₂₂ + blockMatrix2x2 Y₁₁ Y₁₂ Y₂₁ Y₂₂ =
      blockMatrix2x2 (X₁₁ + Y₁₁) (X₁₂ + Y₁₂) (X₂₁ + Y₂₁) (X₂₂ + Y₂₂) := by
  refine blockMatrix2x2_ext (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) <;>
    simp [CStarMatrix.add_apply, blockMatrix2x2_apply_ll, blockMatrix2x2_apply_lr,
      blockMatrix2x2_apply_rl, blockMatrix2x2_apply_rr]

private lemma blockMatrix2x2_sub {n : ℕ}
    (X₁₁ X₁₂ X₂₁ X₂₂ Y₁₁ Y₁₂ Y₂₁ Y₂₂ : CStarMatrix (Fin n) (Fin n) A) :
    blockMatrix2x2 X₁₁ X₁₂ X₂₁ X₂₂ - blockMatrix2x2 Y₁₁ Y₁₂ Y₂₁ Y₂₂ =
      blockMatrix2x2 (X₁₁ - Y₁₁) (X₁₂ - Y₁₂) (X₂₁ - Y₂₁) (X₂₂ - Y₂₂) := by
  refine blockMatrix2x2_ext (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) <;>
    simp [CStarMatrix.sub_apply, blockMatrix2x2_apply_ll, blockMatrix2x2_apply_lr,
      blockMatrix2x2_apply_rl, blockMatrix2x2_apply_rr]

private lemma blockMatrix2x2_mul {n : ℕ}
    (X₁₁ X₁₂ X₂₁ X₂₂ Y₁₁ Y₁₂ Y₂₁ Y₂₂ : CStarMatrix (Fin n) (Fin n) A) :
    blockMatrix2x2 X₁₁ X₁₂ X₂₁ X₂₂ * blockMatrix2x2 Y₁₁ Y₁₂ Y₂₁ Y₂₂ =
      blockMatrix2x2
        (X₁₁ * Y₁₁ + X₁₂ * Y₂₁) (X₁₁ * Y₁₂ + X₁₂ * Y₂₂)
        (X₂₁ * Y₁₁ + X₂₂ * Y₂₁) (X₂₁ * Y₁₂ + X₂₂ * Y₂₂) := by
  refine blockMatrix2x2_ext (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · simp only [CStarMatrix.mul_apply, CStarMatrix.add_apply, blockMatrix2x2_apply_ll]
    rw [sum_fin_add_split]
    simp [blockMatrix2x2_apply_ll, blockMatrix2x2_apply_lr, blockMatrix2x2_apply_rl]
  · simp only [CStarMatrix.mul_apply, CStarMatrix.add_apply, blockMatrix2x2_apply_lr]
    rw [sum_fin_add_split]
    simp [blockMatrix2x2_apply_ll, blockMatrix2x2_apply_lr, blockMatrix2x2_apply_rr]
  · simp only [CStarMatrix.mul_apply, CStarMatrix.add_apply, blockMatrix2x2_apply_rl]
    rw [sum_fin_add_split]
    simp [blockMatrix2x2_apply_rl, blockMatrix2x2_apply_rr, blockMatrix2x2_apply_ll]
  · simp only [CStarMatrix.mul_apply, CStarMatrix.add_apply, blockMatrix2x2_apply_rr]
    rw [sum_fin_add_split]
    simp [blockMatrix2x2_apply_rl, blockMatrix2x2_apply_rr, blockMatrix2x2_apply_lr]

private lemma blockDiagMatrix_eq_blockMatrix2x2 {n : ℕ}
    (X Y : CStarMatrix (Fin n) (Fin n) A) :
    blockDiagMatrix X Y = blockMatrix2x2 X 0 0 Y := by
  refine blockMatrix2x2_ext (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · simp [blockDiagMatrix_apply, i.2, j.2, blockMatrix2x2_apply_ll]
  · have hj : ¬ j.1 + n < n := by omega
    simp [blockDiagMatrix_apply, i.2, hj, blockMatrix2x2_apply_lr]
  · have hi : ¬ i.1 + n < n := by omega
    simp [blockDiagMatrix_apply, hi, j.2, blockMatrix2x2_apply_rl]
  · have hi : ¬ i.1 + n < n := by omega
    have hj : ¬ j.1 + n < n := by omega
    simp [blockDiagMatrix_apply, hi, hj, blockMatrix2x2_apply_rr]

private lemma padToMatrix_add_self_eq_blockMatrix2x2 {n : ℕ}
    (X : CStarMatrix (Fin n) (Fin n) A) :
    padToMatrix (n + n) X = blockMatrix2x2 X 0 0 0 := by
  refine blockMatrix2x2_ext (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · simp [padToMatrix_apply, i.2, j.2, blockMatrix2x2_apply_ll]
  · have hj : ¬ j.1 + n < n := by omega
    simp [padToMatrix_apply, i.2, hj, blockMatrix2x2_apply_lr]
  · have hi : ¬ i.1 + n < n := by omega
    simp [padToMatrix_apply, hi, blockMatrix2x2_apply_rl]
  · have hi : ¬ i.1 + n < n := by omega
    have hj : ¬ j.1 + n < n := by omega
    simp [padToMatrix_apply, hi, blockMatrix2x2_apply_rr]

private lemma isStarProjection_padToMatrix {n M : ℕ} (hnM : n ≤ M)
    {p : CStarMatrix (Fin n) (Fin n) A} (hp : IsStarProjection p) :
    IsStarProjection (padToMatrix M p) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    ext i j
    simp only [CStarMatrix.mul_apply, padToMatrix_apply]
    split_ifs with hi hj
    · rw [sum_fin_prefix hnM _ fun k hk ↦ by simp [hk]]
      have hmul := congrFun (congrFun hp.isIdempotentElem.eq ⟨i.1, hi⟩) ⟨j.1, hj⟩
      simpa [CStarMatrix.mul_apply] using hmul
    · simp
    · simp
    · simp
  · ext i j
    simp only [CStarMatrix.star_apply, padToMatrix_apply]
    split_ifs with hj hi
    · have hstar := congrFun (congrFun hp.isSelfAdjoint.star_eq ⟨i.1, hi⟩) ⟨j.1, hj⟩
      simpa [CStarMatrix.star_apply] using hstar
    · simp
    · simp
    · simp

private lemma padToMatrix_padToMatrix {n M N : ℕ} (hnM : n ≤ M) (_hMN : M ≤ N)
    (a : CStarMatrix (Fin n) (Fin n) A) :
    padToMatrix N (padToMatrix M a) = padToMatrix N a := by
  ext i j
  simp only [padToMatrix_apply]
  split_ifs with hiN hjN hiM hjM hin hjn hin2 hjn2
  all_goals first | rfl | omega

end BlockAlgebra

section ProjComplement

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma padToMatrix_nonneg {n M : ℕ} (hnM : n ≤ M)
    {a : CStarMatrix (Fin n) (Fin n) A} (ha : 0 ≤ a) :
    0 ≤ padToMatrix M a := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at ha ⊢
  intro v
  let v' : Fin n → A := fun i ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.2 hnM⟩
  have hsum : ∑ i : Fin M, ∑ j : Fin M, star (v i) * padToMatrix M a i j * v j =
      ∑ i : Fin n, ∑ j : Fin n, star (v' i) * a i j * v' j := by
    rw [sum_fin_prefix hnM _ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [padToMatrix_apply, hi]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_fin_prefix hnM _ fun j hj ↦ by simp [padToMatrix_apply, i.2, hj]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [padToMatrix_apply, i.2, j.2, v']
  rw [hsum]
  exact ha v'

private lemma blockDiagMatrix_nonneg {n : ℕ}
    {a b : CStarMatrix (Fin n) (Fin n) A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ blockDiagMatrix a b := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at ha hb ⊢
  intro v
  let v₁ : Fin n → A := fun i ↦ v ⟨i.1, Nat.lt_add_right n i.2⟩
  let v₂ : Fin n → A := fun i ↦ v ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩
  have h1 : ∀ i : Fin n,
      ∑ j : Fin (n + n), star (v ⟨i.1, Nat.lt_add_right n i.2⟩) *
        blockDiagMatrix a b ⟨i.1, Nat.lt_add_right n i.2⟩ j * v j =
      ∑ j : Fin n, star (v₁ i) * a i j * v₁ j := by
    intro i
    rw [sum_fin_add_split]
    have hr : ∑ j : Fin n, star (v ⟨i.1, Nat.lt_add_right n i.2⟩) *
        blockDiagMatrix a b ⟨i.1, Nat.lt_add_right n i.2⟩
          ⟨j.1 + n, Nat.add_lt_add_right j.2 n⟩ *
        v ⟨j.1 + n, Nat.add_lt_add_right j.2 n⟩ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [blockDiagMatrix_eq_blockMatrix2x2, blockMatrix2x2_apply_lr]; simp
    rw [hr, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockDiagMatrix_eq_blockMatrix2x2, blockMatrix2x2_apply_ll]
  have h2 : ∀ i : Fin n,
      ∑ j : Fin (n + n), star (v ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩) *
        blockDiagMatrix a b ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩ j * v j =
      ∑ j : Fin n, star (v₂ i) * b i j * v₂ j := by
    intro i
    rw [sum_fin_add_split]
    have hl : ∑ j : Fin n, star (v ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩) *
        blockDiagMatrix a b ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩
          ⟨j.1, Nat.lt_add_right n j.2⟩ *
        v ⟨j.1, Nat.lt_add_right n j.2⟩ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [blockDiagMatrix_eq_blockMatrix2x2, blockMatrix2x2_apply_rl]; simp
    rw [hl, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockDiagMatrix_eq_blockMatrix2x2, blockMatrix2x2_apply_rr]
  rw [sum_fin_add_split]
  simp_rw [h1, h2]
  exact add_nonneg (ha v₁) (hb v₂)

private lemma padToMatrix_norm_le {n M : ℕ} (hnM : n ≤ M)
    (Y : CStarMatrix (Fin n) (Fin n) A) :
    ‖padToMatrix M Y‖ ≤ ‖Y‖ := by
  let P : CStarMatrix (Fin M) (Fin M) A := padToMatrix M Y
  have hP_apply : ∀ i j : Fin M, P i j =
      if hi : i.1 < n then if hj : j.1 < n then Y ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0 :=
    padToMatrix_apply M Y
  change ‖P‖ ≤ ‖Y‖
  rw [CStarMatrix.norm_def, CStarMatrix.norm_def]
  refine (CStarMatrix.toCLM P).opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
  let v' : WithCStarModule A (Fin n → A) :=
    (WithCStarModule.equiv A (Fin n → A)).symm fun j : Fin n ↦ v ⟨j.1, Nat.lt_of_lt_of_le j.2 hnM⟩
  have hv'_apply : ∀ j : Fin n,
      v' j = v ⟨j.1, Nat.lt_of_lt_of_le j.2 hnM⟩ := fun _ ↦ rfl
  have hv' : ‖v'‖ ≤ ‖v‖ := by
    have hv'_sq := CStarModule.norm_sq_eq A (x := v')
    have hv_sq := CStarModule.norm_sq_eq A (x := v)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hv'_sq, hv_sq,
      WithCStarModule.pi_inner, WithCStarModule.pi_inner]
    simp_rw [hv'_apply]
    refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
      (Finset.sum_nonneg fun j _ ↦ CStarModule.inner_self_nonneg (x := v _))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnM
    rw [Fin.sum_univ_add]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ ↦ CStarModule.inner_self_nonneg (x := v _))
  have happly : ‖CStarMatrix.toCLM P v‖ ≤ ‖CStarMatrix.toCLM Y v'‖ := by
    have hl_sq := CStarModule.norm_sq_eq A (x := CStarMatrix.toCLM P v)
    have hr_sq := CStarModule.norm_sq_eq A (x := CStarMatrix.toCLM Y v')
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hl_sq, hr_sq,
      WithCStarModule.pi_inner, WithCStarModule.pi_inner]
    refine le_of_eq (congrArg norm ?_)
    rw [sum_fin_prefix (M := A) hnM (f := fun i : Fin M ↦
        inner A (CStarMatrix.toCLM P v i) (CStarMatrix.toCLM P v i))
      (hf := fun i hi ↦ ?_)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord :
          CStarMatrix.toCLM P v ⟨i.1, Nat.lt_of_lt_of_le i.2 hnM⟩ = CStarMatrix.toCLM Y v' i := by
        simp only [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply,
          hP_apply, i.2, ↓reduceDIte]
        rw [sum_fin_prefix (M := A) hnM (f := fun j : Fin M ↦
            v j * if hj : j.1 < n then Y ⟨j.1, hj⟩ i else 0)
          (hf := fun j hj ↦ by simp [hj])]
        simp_rw [hv'_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [j.2, ↓reduceDIte]
      rw [hcoord]
    · have hcoord : CStarMatrix.toCLM P v i = 0 := by
        simp [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply, hP_apply, hi]
      simp [hcoord]
  calc ‖CStarMatrix.toCLM P v‖
      ≤ ‖CStarMatrix.toCLM Y v'‖ := happly
    _ ≤ ‖CStarMatrix.toCLM Y‖ * ‖v'‖ := (CStarMatrix.toCLM Y).le_opNorm v'
    _ ≤ ‖CStarMatrix.toCLM Y‖ * ‖v‖ := by gcongr

private lemma padToMatrix_cuntzEquiv {n M : ℕ} (hnM : n ≤ M)
    {a b : CStarMatrix (Fin n) (Fin n) A} (h : CStarAlgebra.CuntzEquiv a b) :
    CStarAlgebra.CuntzEquiv (padToMatrix M a) (padToMatrix M b) := by
  have hsub {x y : CStarMatrix (Fin n) (Fin n) A} (hxy : CStarAlgebra.CuntzSubequiv x y) :
      CStarAlgebra.CuntzSubequiv (padToMatrix M x) (padToMatrix M y) := by
    intro ε hε
    obtain ⟨d, hd⟩ := hxy ε hε
    refine ⟨padToMatrix M d, ?_⟩
    have hmul : star (padToMatrix M d) * padToMatrix M y * padToMatrix M d - padToMatrix M x =
        padToMatrix M (star d * y * d - x) := by
      ext i j
      simp only [CStarMatrix.sub_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        padToMatrix_apply]
      by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
      · simp only [hi, hj, ↓reduceDIte]
        have hsum_u : (∑ u : Fin M,
            (∑ k : Fin M,
              star (if hk : k.1 < n then d ⟨k.1, hk⟩ ⟨i.1, hi⟩ else (0 : A)) *
                if hk : k.1 < n then if hu : u.1 < n then y ⟨k.1, hk⟩ ⟨u.1, hu⟩ else 0 else 0) *
              if hu : u.1 < n then d ⟨u.1, hu⟩ ⟨j.1, hj⟩ else 0) =
            ∑ u : Fin n,
              (∑ k : Fin M,
                star (if hk : k.1 < n then d ⟨k.1, hk⟩ ⟨i.1, hi⟩ else (0 : A)) *
                  if hk : k.1 < n then y ⟨k.1, hk⟩ u else 0) *
                d u ⟨j.1, hj⟩ := by
          rw [sum_fin_prefix (M := A) hnM (f := fun u : Fin M ↦
              (∑ k : Fin M,
                star (if hk : k.1 < n then d ⟨k.1, hk⟩ ⟨i.1, hi⟩ else (0 : A)) *
                  if hk : k.1 < n then if hu : u.1 < n then y ⟨k.1, hk⟩ ⟨u.1, hu⟩ else 0 else 0) *
                if hu : u.1 < n then d ⟨u.1, hu⟩ ⟨j.1, hj⟩ else 0)
            (hf := fun u hu ↦ by simp [hu])]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [u.2, ↓reduceDIte]
        rw [hsum_u]
        congr 1
        refine Finset.sum_congr (M := A) rfl fun u _ ↦ ?_
        have hsum_k : (∑ k : Fin M,
            star (if hk : k.1 < n then d ⟨k.1, hk⟩ ⟨i.1, hi⟩ else (0 : A)) *
              if hk : k.1 < n then y ⟨k.1, hk⟩ u else (0 : A)) =
            ∑ k : Fin n, star (d k ⟨i.1, hi⟩) * y k u := by
          rw [sum_fin_prefix (M := A) hnM (f := fun k : Fin M ↦
              star (if hk : k.1 < n then d ⟨k.1, hk⟩ ⟨i.1, hi⟩ else (0 : A)) *
                if hk : k.1 < n then y ⟨k.1, hk⟩ u else (0 : A))
            (hf := fun k hk ↦ by simp [hk])]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [k.2, ↓reduceDIte]
        rw [hsum_k]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    rw [hmul]
    exact (padToMatrix_norm_le hnM _).trans_lt hd
  exact ⟨hsub h.1, hsub h.2⟩

private lemma blockDiagMatrix_norm_le {n : ℕ} (X Y : CStarMatrix (Fin n) (Fin n) A) :
    ‖blockDiagMatrix X Y‖ ≤ ‖X‖ + ‖Y‖ := by
  let Z : CStarMatrix (Fin (n + n)) (Fin (n + n)) A :=
    blockMatrix2x2 (0 : CStarMatrix (Fin n) (Fin n) A) 0 0 Y
  have hsplit : blockDiagMatrix X Y =
      blockMatrix2x2 X 0 0 (0 : CStarMatrix (Fin n) (Fin n) A) + Z := by
    dsimp [Z]
    rw [blockDiagMatrix_eq_blockMatrix2x2, blockMatrix2x2_add]
    simp
  have hnorm1 : ‖blockMatrix2x2 X 0 0 (0 : CStarMatrix (Fin n) (Fin n) A)‖ ≤ ‖X‖ := by
    rw [← padToMatrix_add_self_eq_blockMatrix2x2]
    exact padToMatrix_norm_le (Nat.le_add_right n n) X
  have hnorm2 : ‖Z‖ ≤ ‖Y‖ := by
    rw [CStarMatrix.norm_def, CStarMatrix.norm_def]
    refine (CStarMatrix.toCLM Z).opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    let v' : WithCStarModule A (Fin n → A) :=
      (WithCStarModule.equiv A (Fin n → A)).symm fun j : Fin n ↦
        v ⟨j.1 + n, Nat.add_lt_add_right j.2 n⟩
    have hv'_apply : ∀ j : Fin n,
        v' j = v ⟨j.1 + n, Nat.add_lt_add_right j.2 n⟩ := fun _ ↦ rfl
    have hv' : ‖v'‖ ≤ ‖v‖ := by
      have hv'_sq := CStarModule.norm_sq_eq A (x := v')
      have hv_sq := CStarModule.norm_sq_eq A (x := v)
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hv'_sq, hv_sq,
        WithCStarModule.pi_inner, WithCStarModule.pi_inner]
      simp_rw [hv'_apply]
      refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
        (Finset.sum_nonneg fun j _ ↦ CStarModule.inner_self_nonneg (x := v _))
      rw [sum_fin_add_split]
      exact le_add_of_nonneg_left
        (Finset.sum_nonneg fun j _ ↦ CStarModule.inner_self_nonneg (x := v _))
    have happly : ‖CStarMatrix.toCLM Z v‖ ≤ ‖CStarMatrix.toCLM Y v'‖ := by
      have hl_sq := CStarModule.norm_sq_eq A (x := CStarMatrix.toCLM Z v)
      have hr_sq := CStarModule.norm_sq_eq A (x := CStarMatrix.toCLM Y v')
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hl_sq, hr_sq,
        WithCStarModule.pi_inner, WithCStarModule.pi_inner]
      refine le_of_eq (congrArg norm ?_)
      rw [sum_fin_add_split]
      have hl : ∑ i : Fin n,
          inner A
            (CStarMatrix.toCLM Z v ⟨i.1, Nat.lt_add_right n i.2⟩)
            (CStarMatrix.toCLM Z v ⟨i.1, Nat.lt_add_right n i.2⟩) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hcoord : CStarMatrix.toCLM Z v ⟨i.1, Nat.lt_add_right n i.2⟩ = 0 := by
          simp only [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply]
          rw [sum_fin_add_split]
          simp [Z, blockMatrix2x2_apply_ll, blockMatrix2x2_apply_rl]
        simp [hcoord]
      rw [hl, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : CStarMatrix.toCLM Z v ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩ =
          CStarMatrix.toCLM Y v' i := by
        simp only [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply]
        rw [sum_fin_add_split]
        simp only [Z, blockMatrix2x2_apply_lr, blockMatrix2x2_apply_rr, CStarMatrix.zero_apply,
          mul_zero, Finset.sum_const_zero, zero_add]
        simp_rw [hv'_apply]
      rw [hcoord]
    calc ‖CStarMatrix.toCLM Z v‖
        ≤ ‖CStarMatrix.toCLM Y v'‖ := happly
      _ ≤ ‖CStarMatrix.toCLM Y‖ * ‖v'‖ := (CStarMatrix.toCLM Y).le_opNorm v'
      _ ≤ ‖CStarMatrix.toCLM Y‖ * ‖v‖ := by gcongr
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)

private lemma ratSatFun_conj_approx {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {X : B} (hX : 0 ≤ X) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ‖cfcₙ (CStarAlgebra.ratSatFun δ) X * X * cfcₙ (CStarAlgebra.ratSatFun δ) X - X‖ < η := by
  let δ := min 1 (η / 4)
  have hδ_pos : 0 < δ := by positivity
  let f := CStarAlgebra.ratSatFun δ
  have hf_c : Continuous f := CStarAlgebra.continuous_ratSatFun hδ_pos
  refine ⟨δ, hδ_pos, ?_⟩
  have hc : cfcₙ f X * X * cfcₙ f X - X = cfcₙ (fun t : ℝ ↦ f t * t * f t - t) X := by
    have h1 := cfcₙ_mul f id X hf_c.continuousOn (CStarAlgebra.ratSatFun_zero δ)
      continuousOn_id rfl
    have h2 := cfcₙ_mul (fun t ↦ f t * id t) f X
      (hf_c.mul continuous_id).continuousOn (by simp) hf_c.continuousOn
      (CStarAlgebra.ratSatFun_zero δ)
    have hid : cfcₙ id X = X := cfcₙ_id' ℝ X hX.isSelfAdjoint
    calc cfcₙ f X * X * cfcₙ f X - X
        = cfcₙ f X * cfcₙ id X * cfcₙ f X - cfcₙ id X := by rw [hid]
      _ = cfcₙ (fun t ↦ f t * id t * f t) X - cfcₙ id X := by rw [← h1, ← h2]
      _ = cfcₙ (fun t : ℝ ↦ f t * t * f t - t) X :=
          (cfcₙ_sub (fun t ↦ f t * id t * f t) id X
            ((hf_c.mul continuous_id).mul hf_c).continuousOn (by simp)
            continuousOn_id rfl).symm
  rw [hc]
  refine (norm_cfcₙ_le (c := 2 * δ) fun t ht ↦ ?_).trans_lt ?_
  · have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg X hX t ht
    have hden : 0 < t + δ := add_pos_of_nonneg_of_pos ht0 hδ_pos
    have hval : f t * t * f t - t = -(δ * t * (2 * t + δ) / (t + δ) ^ 2) := by
      dsimp [f]; rw [CStarAlgebra.ratSatFun_apply, max_eq_left ht0]; field_simp; ring
    rw [hval, norm_neg, Real.norm_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos hden)]
    nlinarith [sq_nonneg t, sq_nonneg δ, mul_nonneg hδ_pos.le ht0]
  · calc 2 * δ ≤ 2 * (η / 4) := mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
      _ < η := by linarith

private lemma blockDiagMatrix_cuntzEquiv_of_cuntzEquiv_left {n : ℕ}
    {P Q B₀ : CStarMatrix (Fin n) (Fin n) A}
    (hPQ : CStarAlgebra.CuntzEquiv P Q) (hB₀ : 0 ≤ B₀) :
    CStarAlgebra.CuntzEquiv (blockDiagMatrix P B₀) (blockDiagMatrix Q B₀) := by
  have hsub {X Y : CStarMatrix (Fin n) (Fin n) A} (hXY : CStarAlgebra.CuntzSubequiv X Y) :
      CStarAlgebra.CuntzSubequiv (blockDiagMatrix X B₀) (blockDiagMatrix Y B₀) := by
    intro ε hε
    obtain ⟨d, hd⟩ := hXY (ε / 2) (half_pos hε)
    obtain ⟨δ, _, he_bound⟩ := ratSatFun_conj_approx hB₀ (half_pos hε)
    let e := cfcₙ (CStarAlgebra.ratSatFun δ) B₀
    have he_sa : IsSelfAdjoint e := IsSelfAdjoint.cfcₙ
    refine ⟨blockDiagMatrix d e, ?_⟩
    have hmul : star (blockDiagMatrix d e) * blockDiagMatrix Y B₀ * blockDiagMatrix d e -
        blockDiagMatrix X B₀ = blockDiagMatrix (star d * Y * d - X) (e * B₀ * e - B₀) := by
      simp only [blockDiagMatrix_eq_blockMatrix2x2, blockMatrix2x2_star, blockMatrix2x2_mul,
        blockMatrix2x2_sub, he_sa.star_eq]
      simp only [star_zero, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
    rw [hmul]
    calc ‖blockDiagMatrix (star d * Y * d - X) (e * B₀ * e - B₀)‖
        ≤ ‖star d * Y * d - X‖ + ‖e * B₀ * e - B₀‖ := blockDiagMatrix_norm_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hd he_bound
      _ = ε := add_halves ε
  exact ⟨hsub hPQ.1, hsub hPQ.2⟩

private lemma cfcₙ_ratSatFun_mul_eq_zero {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {X Y : B} (hX : 0 ≤ X) (hXY : X * Y = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    cfcₙ (CStarAlgebra.ratSatFun δ) X * Y = 0 := by
  have hinj : Function.Injective (Unitization.inr : B → Unitization ℂ B) :=
    Unitization.inr_injective
  rw [← hinj.eq_iff, Unitization.inr_mul, Unitization.inr_zero,
    Unitization.real_cfcₙ_eq_cfc_inr X _ (CStarAlgebra.ratSatFun_zero δ)]
  let h : ℝ → ℝ := fun t ↦ 1 / (max t 0 + δ)
  have hh_c : Continuous h :=
    Continuous.div continuous_const ((continuous_id.max continuous_const).add continuous_const)
      fun t ↦ ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right t 0) hδ)
  have hfact : cfc (CStarAlgebra.ratSatFun δ) (X : Unitization ℂ B) =
      cfc h (X : Unitization ℂ B) * (X : Unitization ℂ B) := by
    calc cfc (CStarAlgebra.ratSatFun δ) (X : Unitization ℂ B)
        = cfc (fun t : ℝ ↦ h t * t) (X : Unitization ℂ B) :=
            cfc_congr fun t ht ↦ by
              have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg X hX) ht
              dsimp [h]
              rw [CStarAlgebra.ratSatFun_apply, max_eq_left ht0]
              ring
      _ = cfc h (X : Unitization ℂ B) * cfc (fun t : ℝ ↦ t) (X : Unitization ℂ B) :=
            cfc_mul h (fun t : ℝ ↦ t) (X : Unitization ℂ B) hh_c.continuousOn continuousOn_id
      _ = cfc h (X : Unitization ℂ B) * (X : Unitization ℂ B) := by
            rw [cfc_id' ℝ (X : Unitization ℂ B) (hX.isSelfAdjoint.inr ℂ)]
  rw [hfact, mul_assoc, ← Unitization.inr_mul, hXY, Unitization.inr_zero, mul_zero]

private lemma blockDiagMatrix_cuntzEquiv_padToMatrix_add_of_mul_eq_zero {n : ℕ}
    {Q B₀ : CStarMatrix (Fin n) (Fin n) A} (hQ : 0 ≤ Q) (hB₀ : 0 ≤ B₀) (hQB₀ : Q * B₀ = 0) :
    CStarAlgebra.CuntzEquiv (blockDiagMatrix Q B₀) (padToMatrix (n + n) (Q + B₀)) := by
  have hB₀Q : B₀ * Q = 0 := by
    simpa [star_mul, hQ.isSelfAdjoint.star_eq, hB₀.isSelfAdjoint.star_eq] using congrArg star hQB₀
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨δ₁, hδ₁, heQ_bound⟩ := ratSatFun_conj_approx hQ (half_pos hε)
    obtain ⟨δ₂, hδ₂, heB_bound⟩ := ratSatFun_conj_approx hB₀ (half_pos hε)
    let eQ := cfcₙ (CStarAlgebra.ratSatFun δ₁) Q
    let eB := cfcₙ (CStarAlgebra.ratSatFun δ₂) B₀
    have heQ_sa : IsSelfAdjoint eQ := IsSelfAdjoint.cfcₙ
    have heB_sa : IsSelfAdjoint eB := IsSelfAdjoint.cfcₙ
    have heQ_B : eQ * B₀ = 0 := cfcₙ_ratSatFun_mul_eq_zero hQ hQB₀ hδ₁
    have heB_Q : eB * Q = 0 := cfcₙ_ratSatFun_mul_eq_zero hB₀ hB₀Q hδ₂
    have hQ_eB : Q * eB = 0 := by
      simpa [star_mul, hQ.isSelfAdjoint.star_eq, heB_sa.star_eq] using congrArg star heB_Q
    have hB_eQ : B₀ * eQ = 0 := by
      simpa [star_mul, hB₀.isSelfAdjoint.star_eq, heQ_sa.star_eq] using congrArg star heQ_B
    refine ⟨blockMatrix2x2 eQ eB 0 0, ?_⟩
    have hmul : star (blockMatrix2x2 eQ eB 0 0) * padToMatrix (n + n) (Q + B₀) *
        blockMatrix2x2 eQ eB 0 0 - blockDiagMatrix Q B₀ =
        blockDiagMatrix (eQ * Q * eQ - Q) (eB * B₀ * eB - B₀) := by
      rw [padToMatrix_add_self_eq_blockMatrix2x2, blockDiagMatrix_eq_blockMatrix2x2,
        blockMatrix2x2_star, blockMatrix2x2_mul, blockMatrix2x2_mul, blockMatrix2x2_sub]
      have hll : star eQ * (Q + B₀) * eQ - Q = eQ * Q * eQ - Q := by
        rw [heQ_sa.star_eq, mul_add, add_mul, heQ_B, zero_mul, add_zero]
      have hlr : star eQ * (Q + B₀) * eB = 0 := by
        rw [heQ_sa.star_eq, mul_add, add_mul, mul_assoc, hQ_eB, mul_zero, zero_add, heQ_B,
          zero_mul]
      have hrl : star eB * (Q + B₀) * eQ = 0 := by
        rw [heB_sa.star_eq, mul_add, add_mul, heB_Q, zero_mul, zero_add, mul_assoc, hB_eQ,
          mul_zero]
      have hrr : star eB * (Q + B₀) * eB - B₀ = eB * B₀ * eB - B₀ := by
        rw [heB_sa.star_eq, mul_add, add_mul, heB_Q, zero_mul, zero_add]
      rw [blockDiagMatrix_eq_blockMatrix2x2]
      simp [hll, hlr, hrl, hrr]
    rw [hmul]
    calc ‖blockDiagMatrix (eQ * Q * eQ - Q) (eB * B₀ * eB - B₀)‖
        ≤ ‖eQ * Q * eQ - Q‖ + ‖eB * B₀ * eB - B₀‖ := blockDiagMatrix_norm_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add heQ_bound heB_bound
      _ = ε := add_halves ε
  · intro ε hε
    obtain ⟨δ₁, hδ₁, heQ_bound⟩ := ratSatFun_conj_approx hQ (half_pos hε)
    obtain ⟨δ₂, hδ₂, heB_bound⟩ := ratSatFun_conj_approx hB₀ (half_pos hε)
    let eQ := cfcₙ (CStarAlgebra.ratSatFun δ₁) Q
    let eB := cfcₙ (CStarAlgebra.ratSatFun δ₂) B₀
    have heQ_sa : IsSelfAdjoint eQ := IsSelfAdjoint.cfcₙ
    have heB_sa : IsSelfAdjoint eB := IsSelfAdjoint.cfcₙ
    refine ⟨blockMatrix2x2 eQ 0 eB 0, ?_⟩
    have hmul : star (blockMatrix2x2 eQ 0 eB 0) * blockDiagMatrix Q B₀ *
        blockMatrix2x2 eQ 0 eB 0 - padToMatrix (n + n) (Q + B₀) =
        blockDiagMatrix ((eQ * Q * eQ - Q) + (eB * B₀ * eB - B₀)) 0 := by
      rw [padToMatrix_add_self_eq_blockMatrix2x2, blockDiagMatrix_eq_blockMatrix2x2,
        blockDiagMatrix_eq_blockMatrix2x2, blockMatrix2x2_star, blockMatrix2x2_mul,
        blockMatrix2x2_mul, blockMatrix2x2_sub]
      have hll : (star eQ * Q * eQ + star eB * B₀ * eB) - (Q + B₀) =
          (eQ * Q * eQ - Q) + (eB * B₀ * eB - B₀) := by
        rw [heQ_sa.star_eq, heB_sa.star_eq]; abel
      simp [hll]
    rw [hmul]
    calc ‖blockDiagMatrix ((eQ * Q * eQ - Q) + (eB * B₀ * eB - B₀)) 0‖
        ≤ ‖(eQ * Q * eQ - Q) + (eB * B₀ * eB - B₀)‖ + ‖(0 : CStarMatrix (Fin n) (Fin n) A)‖ :=
          blockDiagMatrix_norm_le _ _
      _ ≤ ‖eQ * Q * eQ - Q‖ + ‖eB * B₀ * eB - B₀‖ := by
          simp only [norm_zero, add_zero]; exact norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add heQ_bound heB_bound
      _ = ε := add_halves ε

/-! ### Partial Isometry Recovery and Corner Decomposition -/

private lemma exists_partialIsometry_of_proj_norm_lt_one {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {p a : B} (hp : IsStarProjection p) (ha : 0 ≤ a)
    {w : B} (hw : ‖star w * a * w - p‖ < 1) :
    ∃ v : B, star v * v = p ∧ IsStarProjection (v * star v) ∧
      v * star v ∈ CStarAlgebra.hereditaryGen ha := by
  let x : B := CFC.sqrt a * w * p
  let z : B := star x * x
  have hz_nn : 0 ≤ z := star_mul_self_nonneg x
  have hz_sa : IsSelfAdjoint z := hz_nn.isSelfAdjoint
  have hz_eq : z = p * (star w * a * w) * p := by
    simp only [z, x, star_mul, hp.isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq]
    calc p * (star w * CFC.sqrt a) * (CFC.sqrt a * w * p)
        = p * (star w * (CFC.sqrt a * CFC.sqrt a) * w) * p := by simp only [mul_assoc]
      _ = p * (star w * a * w) * p := by rw [CFC.sqrt_mul_sqrt_self a ha]
  have hpz : p * z = z := by
    rw [hz_eq, ← mul_assoc p (p * _), ← mul_assoc p p, hp.isIdempotentElem.eq]
  have hzp : z * p = z := by
    rw [hz_eq, mul_assoc _ p p, hp.isIdempotentElem.eq]
  have hcomm_zp : Commute z p := hzp.trans hpz.symm
  have hzp_norm : ‖z - p‖ < 1 := by
    have hdiff : z - p = p * (star w * a * w - p) * p := by
      rw [hz_eq, mul_sub, sub_mul, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq]
    calc ‖z - p‖ ≤ ‖p‖ * ‖star w * a * w - p‖ * ‖p‖ := hdiff ▸ norm_mul₃_le
      _ ≤ 1 * ‖star w * a * w - p‖ * 1 := by
          gcongr
          · exact hp.norm_le
          · exact hp.norm_le
      _ < 1 := by linarith
  let α : ℝ := 1 - ‖z - p‖
  have hα_pos : 0 < α := sub_pos.mpr hzp_norm
  have hpz_le : p - z ≤ ‖z - p‖ • p := by
    rw [← Unitization.inr_le_inr_iff, Unitization.inr_sub, Unitization.inr_smul]
    have h2 := ((hp.isSelfAdjoint.sub hz_sa).inr ℂ).le_algebraMap_norm_self
    rw [Unitization.norm_inr, norm_sub_rev] at h2
    rw [show (p - z : Unitization ℂ B) =
        (p : Unitization ℂ B) * ((p - z : B) : Unitization ℂ B) * (p : Unitization ℂ B) by
      rw [← Unitization.inr_mul, ← Unitization.inr_mul, mul_sub, sub_mul,
        hp.isIdempotentElem.eq, hp.isIdempotentElem.eq, hpz, hzp, Unitization.inr_sub]]
    simpa [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
      ← Unitization.inr_mul, hp.isIdempotentElem.eq] using
      (hp.isSelfAdjoint.inr ℂ).conjugate_le_conjugate h2
  have hαp_le_z : α • p ≤ z := by
    dsimp [α]; rw [sub_smul, one_smul, sub_le_iff_le_add]
    exact (sub_le_iff_le_add.mp hpz_le).trans_eq (add_comm _ _)
  have hαz_le : α • z ≤ z * z := by
    have hcomm_sqrt : Commute (CFC.sqrt z) p := hcomm_zp.cfcₙ_nnreal NNReal.sqrt
    have hconj := (CFC.sqrt_nonneg z).isSelfAdjoint.conjugate_nonneg (sub_nonneg.mpr hαp_le_z)
    have hsz := CFC.sqrt_mul_sqrt_self z hz_nn
    have h1 : CFC.sqrt z * z * CFC.sqrt z = z * z := by
      nth_rw 2 [← hsz]
      calc CFC.sqrt z * (CFC.sqrt z * CFC.sqrt z) * CFC.sqrt z
          = (CFC.sqrt z * CFC.sqrt z) * (CFC.sqrt z * CFC.sqrt z) := by noncomm_ring
        _ = z * z := by rw [hsz]
    have h2 : CFC.sqrt z * (α • p) * CFC.sqrt z = α • z := by
      rw [mul_smul_comm, smul_mul_assoc, hcomm_sqrt.eq, mul_assoc p, hsz, hpz]
    rw [mul_sub, sub_mul, h1, h2] at hconj
    exact sub_nonneg.mp hconj
  have hgap : ∀ t ∈ quasispectrum ℝ z, t = 0 ∨ α ≤ t := by
    have h1 : cfcₙ (fun t : ℝ ↦ α * t) z ≤ cfcₙ (fun t : ℝ ↦ t * t) z := by
      rw [cfcₙ_const_mul_id α z hz_sa, cfcₙ_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) z,
        cfcₙ_id' ℝ z hz_sa]
      exact hαz_le
    have hspec := (cfcₙ_le_iff (fun t : ℝ ↦ α * t) (fun t : ℝ ↦ t * t) z
      (continuous_const.mul continuous_id).continuousOn
      (continuous_id.mul continuous_id).continuousOn (by simp) (by simp) hz_sa).mp h1
    intro t ht
    rcases (quasispectrum_nonneg_of_nonneg z hz_nn t ht).eq_or_lt with rfl | ht_pos
    · exact Or.inl rfl
    · exact Or.inr (le_of_mul_le_mul_right (hspec t ht) ht_pos)
  let ψ : ℝ → ℝ := fun t ↦ Real.sqrt (max t 0) / max t α
  have hψ_c : Continuous ψ :=
    Continuous.div (Real.continuous_sqrt.comp (continuous_id.max continuous_const))
      (continuous_id.max continuous_const)
      fun t ↦ ne_of_gt (lt_of_lt_of_le hα_pos (le_max_right t α))
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  let u : B := cfcₙ ψ z
  have hu_sa : IsSelfAdjoint u := (cfcₙ_nonneg fun t _ ↦
    div_nonneg (Real.sqrt_nonneg _) (le_trans hα_pos.le (le_max_right t α))).isSelfAdjoint
  have hcomm_up : Commute u p := hcomm_zp.cfcₙ_real ψ
  let eFun : ℝ → ℝ := fun t ↦ t * (ψ t * ψ t)
  have heFun_c : Continuous eFun := continuous_id.mul (hψ_c.mul hψ_c)
  have heFun0 : eFun 0 = 0 := by simp [eFun]
  let e : B := z * (u * u)
  have he_cfc : e = cfcₙ eFun z := by
    calc z * (u * u) = cfcₙ (fun t : ℝ ↦ t) z * cfcₙ (fun t : ℝ ↦ ψ t * ψ t) z := by
            rw [cfcₙ_mul ψ ψ z hψ_c.continuousOn hψ0 hψ_c.continuousOn hψ0, cfcₙ_id' ℝ z hz_sa]
      _ = cfcₙ eFun z := (cfcₙ_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ ψ t * ψ t) z continuousOn_id rfl
            (hψ_c.mul hψ_c).continuousOn (by simp [hψ0])).symm
  have heFun_val (t : ℝ) (ht : t ∈ quasispectrum ℝ z) : t = 0 ∨ eFun t = 1 := by
    rcases hgap t ht with rfl | htα
    · exact Or.inl rfl
    · right
      change α ≤ t at htα
      have ht0 : 0 ≤ t := le_trans hα_pos.le htα
      have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hα_pos htα)
      simp only [eFun, ψ, max_eq_left ht0, max_eq_left htα]
      calc t * ((Real.sqrt t / t) * (Real.sqrt t / t))
          = (t * (Real.sqrt t * Real.sqrt t)) / (t * t) := by ring
        _ = 1 := by rw [Real.mul_self_sqrt ht0]; exact div_self (mul_ne_zero ht_ne ht_ne)
  have he_proj : IsStarProjection e := by
    rw [isStarProjection_iff, he_cfc]
    refine ⟨?_, IsSelfAdjoint.cfcₙ⟩
    rw [IsIdempotentElem,
      ← cfcₙ_mul eFun eFun z heFun_c.continuousOn heFun0 heFun_c.continuousOn heFun0]
    exact cfcₙ_congr fun t ht ↦ by
      rcases heFun_val t ht with rfl | h1 <;> [simp [heFun0]; rw [h1, one_mul]]
  have hez : e * z = z := by
    rw [he_cfc]; conv => enter [1, 2]; rw [(cfcₙ_id' ℝ z hz_sa).symm]
    conv_rhs => rw [(cfcₙ_id' ℝ z hz_sa).symm]
    rw [← cfcₙ_mul eFun (fun t : ℝ ↦ t) z heFun_c.continuousOn heFun0 continuousOn_id rfl]
    exact cfcₙ_congr fun t ht ↦ by
      rcases heFun_val t ht with rfl | h1 <;> [simp; rw [h1, one_mul]]
  have hep : StarProjection.ProjLe e p :=
    (StarProjection.projLe_iff_mul_eq_right he_proj hp).mpr (by dsimp [e]; rw [← mul_assoc, hpz])
  have hsub_proj : IsStarProjection (p - e) := hep.isStarProjection_sub he_proj hp
  have hpe_eq : p = e := by
    by_contra hne
    have hsub_self : (p - e) * (p - z) * (p - e) = p - e := by
      have h1 : (p - e) * (p - z) = p - e := by
        rw [mul_sub, sub_mul (p : B) e z, hpz, hez, sub_self, sub_zero, sub_mul,
          hp.isIdempotentElem.eq, hep.mul_eq]
      rw [h1, hsub_proj.isIdempotentElem.eq]
    have hnorm_pos : 0 < ‖p - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hnorm_le1 : ‖p - e‖ ≤ 1 := hsub_proj.norm_le
    have hineq : ‖p - e‖ ≤ ‖p - e‖ * ‖z - p‖ * ‖p - e‖ := by
      simpa only [norm_sub_rev p z] using (congrArg norm hsub_self.symm).trans_le norm_mul₃_le
    linarith [show 1 ≤ ‖z - p‖ * ‖p - e‖ by nlinarith,
      mul_le_mul_of_nonneg_left hnorm_le1 (norm_nonneg (z - p))]
  have hpu : p * u = u := by
    rw [hpe_eq, he_cfc, ← cfcₙ_mul eFun ψ z heFun_c.continuousOn heFun0 hψ_c.continuousOn hψ0]
    exact cfcₙ_congr fun t ht ↦ by
      rcases heFun_val t ht with rfl | h1 <;> [simp [hψ0]; rw [h1, one_mul]]
  let v : B := x * u
  have hvv : star v * v = p := by
    have hcomm_zu : Commute z u := by
      nth_rw 1 [(cfcₙ_id' ℝ z hz_sa).symm]
      exact cfcₙ_commute_cfcₙ (fun t : ℝ ↦ t) ψ z
    calc star v * v = u * (star x * x) * u := by
            simp only [v, star_mul, hu_sa.star_eq]; noncomm_ring
      _ = z * (u * u) := by change (u * z) * u = _; rw [← hcomm_zu.eq, mul_assoc]
      _ = p := hpe_eq.symm
  let q : B := v * star v
  have hq_proj : IsStarProjection q :=
    ⟨calc q * q = v * (star v * v) * star v := by simp only [q]; noncomm_ring
      _ = v * p * star v := by rw [hvv]
      _ = x * (u * p) * star v := by simp only [v, mul_assoc]
      _ = v * star v := by rw [hcomm_up.eq, hpu], .mul_star_self v⟩
  have hsqrt_mem : CFC.sqrt a ∈ CStarAlgebra.hereditaryGen ha :=
    cfcₙ_nnreal_mem NNReal.sqrt (CStarAlgebra.self_mem_hereditaryGen ha)
  have hq_mem : q ∈ CStarAlgebra.hereditaryGen ha := by
    have hq_eq : q = CFC.sqrt a * (w * p * u * star (w * p * u)) * CFC.sqrt a := by
      simp only [q, v, x, star_mul, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, mul_assoc]
    rw [hq_eq]
    exact (CStarAlgebra.isHereditary_hereditaryGen ha).mul_mem_sandwich hsqrt_mem hsqrt_mem _
  exact ⟨v, hvv, hq_proj, hq_mem⟩

private lemma plateau_mul_eq_of_mem_hereditaryGen_cutDown {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {a : B} {η : ℝ} (hη : 0 < η)
    {q : B} (hq : q ∈ CStarAlgebra.hereditaryGen (CStarAlgebra.cutDown_nonneg η a)) :
    cfcₙ (CStarAlgebra.plateauFun η) a * q = q ∧
      q * cfcₙ (CStarAlgebra.plateauFun η) a = q := by
  let f := cfcₙ (CStarAlgebra.plateauFun η) a
  have hf_sa : IsSelfAdjoint f := IsSelfAdjoint.cfcₙ
  have hf_c : Continuous (CStarAlgebra.plateauFun η) := CStarAlgebra.continuous_plateauFun η
  have hf_0 : CStarAlgebra.plateauFun η 0 = 0 := CStarAlgebra.plateauFun_zero η
  have hf_cut : f * CStarAlgebra.cutDown η a = CStarAlgebra.cutDown η a := by
    dsimp [f]; rw [CStarAlgebra.cutDown_def,
      ← cfcₙ_mul (CStarAlgebra.plateauFun η) (CStarAlgebra.cutFun η) a
        hf_c.continuousOn hf_0 (CStarAlgebra.continuous_cutFun η).continuousOn
        (CStarAlgebra.cutFun_zero_of_nonneg hη.le)]
    refine cfcₙ_congr fun t _ ↦ ?_
    by_cases ht : η ≤ t
    · have hp1 : CStarAlgebra.plateauFun η t = 1 := by
        rw [CStarAlgebra.plateauFun_apply]
        have h1 : 1 ≤ t / η := (one_le_div hη).mpr ht
        rw [max_eq_left (zero_le_one.trans h1), min_eq_right h1]
      rw [hp1, one_mul]
    · push Not at ht
      rw [CStarAlgebra.cutFun_apply, max_eq_right (sub_nonpos.mpr ht.le), mul_zero]
  have hcut_f : CStarAlgebra.cutDown η a * f = CStarAlgebra.cutDown η a := by
    have h := congrArg star hf_cut
    rw [star_mul, hf_sa.star_eq, (CStarAlgebra.cutDown_nonneg η a).isSelfAdjoint.star_eq] at h
    exact h
  let S : NonUnitalStarSubalgebra ℂ B :=
    { carrier := { x : B | f * x = x ∧ x * f = x }
      mul_mem' := fun {x y} hx hy ↦ ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩
      add_mem' := fun {x y} hx hy ↦ ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
      zero_mem' := ⟨mul_zero f, zero_mul f⟩
      smul_mem' := fun c {x} hx ↦
        ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩
      star_mem' := fun {x} hx ↦
        ⟨by have h := congrArg star hx.2; rwa [star_mul, hf_sa.star_eq] at h,
         by have h := congrArg star hx.1; rwa [star_mul, hf_sa.star_eq] at h⟩ }
  have hS_closed : IsClosed (S : Set B) :=
    (isClosed_eq (continuous_const_mul f) continuous_id).inter
      (isClosed_eq (continuous_mul_const f) continuous_id)
  have hgen_le : CStarAlgebra.hereditaryGen (CStarAlgebra.cutDown_nonneg η a) ≤ S := by
    refine NonUnitalStarSubalgebra.topologicalClosure_minimal _ ?_ hS_closed
    rintro _ ⟨y, rfl⟩
    exact ⟨by rw [← mul_assoc, ← mul_assoc, hf_cut], by rw [mul_assoc, hcut_f]⟩
  exact hgen_le hq

private lemma cuntzSubequiv_of_le_smul {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {x y : B} (hx : 0 ≤ x) (hy : 0 ≤ y) {K : ℝ} (hK : 0 < K)
    (hle : x ≤ K • y) :
    CStarAlgebra.CuntzSubequiv x y := by
  refine (CStarAlgebra.CuntzSubequiv.of_le hx hle).trans fun ε hε ↦ ?_
  obtain ⟨δ, _, he_bound⟩ := ratSatFun_conj_approx hy (div_pos hε hK)
  let e := cfcₙ (CStarAlgebra.ratSatFun δ) y
  have he_sa : IsSelfAdjoint e := IsSelfAdjoint.cfcₙ
  refine ⟨(Real.sqrt K : ℂ) • e, ?_⟩
  have hmul : star ((Real.sqrt K : ℂ) • e) * y * ((Real.sqrt K : ℂ) • e) - K • y =
      K • (e * y * e - y) := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, he_sa.star_eq,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hK.le]
    have hsmul : (K : ℂ) • (e * y * e) = K • (e * y * e) := algebraMap_smul ℂ K _
    rw [hsmul, ← smul_sub]
  rw [hmul, norm_smul, Real.norm_of_nonneg hK.le]
  exact (mul_lt_mul_of_pos_left he_bound hK).trans_eq (mul_div_cancel₀ ε hK.ne')

private lemma corner_cuntzEquiv_of_plateau_mul {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {q a : B} (hq : IsStarProjection q) (ha : 0 ≤ a)
    {η : ℝ} (hη : 0 < η)
    (hfq : cfcₙ (CStarAlgebra.plateauFun η) a * q = q)
    (hqf : q * cfcₙ (CStarAlgebra.plateauFun η) a = q) :
    ∃ b₀ : B, 0 ≤ b₀ ∧ q * b₀ = 0 ∧ CStarAlgebra.CuntzEquiv (q + b₀) a := by
  have hf_0 : CStarAlgebra.plateauFun η 0 = 0 := CStarAlgebra.plateauFun_zero η
  have ha_inr : (0 : Unitization ℂ B) ≤ (a : Unitization ℂ B) :=
    Unitization.inr_nonneg a ha
  have hcq_le_a : η • (q : Unitization ℂ B) ≤ (a : Unitization ℂ B) := by
    have hqf_U : (q : Unitization ℂ B) * cfc (CStarAlgebra.plateauFun η) (a : Unitization ℂ B) =
        (q : Unitization ℂ B) := by
      rw [← Unitization.real_cfcₙ_eq_cfc_inr a _ hf_0, ← Unitization.inr_mul, hqf]
    have hfq_U : cfc (CStarAlgebra.plateauFun η) (a : Unitization ℂ B) * (q : Unitization ℂ B) =
        (q : Unitization ℂ B) := by
      rw [← Unitization.real_cfcₙ_eq_cfc_inr a _ hf_0, ← Unitization.inr_mul, hfq]
    exact proj_le_cfc_plateau_of_comm hq.inr ha_inr hη hqf_U hfq_U
  let b₀ : B := a - q * a - a * q + q * a * q
  have hb₀_U : (b₀ : Unitization ℂ B) =
      ((1 : Unitization ℂ B) - (q : Unitization ℂ B)) * (a : Unitization ℂ B) *
        ((1 : Unitization ℂ B) - (q : Unitization ℂ B)) := by
    dsimp [b₀]
    simp only [Unitization.inr_add, Unitization.inr_sub, Unitization.inr_mul,
      sub_mul, mul_sub, one_mul, mul_one]
    abel
  have hb₀_nn : 0 ≤ b₀ := by
    rw [← Unitization.inr_le_inr_iff, Unitization.inr_zero, hb₀_U]
    have h1q : IsSelfAdjoint ((1 : Unitization ℂ B) - (q : Unitization ℂ B)) :=
      (IsSelfAdjoint.one (Unitization ℂ B)).sub (hq.isSelfAdjoint.inr ℂ)
    exact h1q.conjugate_nonneg ha_inr
  have hqb₀ : q * b₀ = 0 := by
    dsimp [b₀]
    simp only [mul_sub, mul_add, ← mul_assoc, hq.isIdempotentElem.eq]
    abel
  have hqb₀_sub_a : CStarAlgebra.CuntzSubequiv (q + b₀) a := by
    obtain ⟨K, hK_pos, hK_le⟩ := corner_domination_of_sub_smul_nonneg hq.inr hη hcq_le_a
    rw [← hb₀_U, ← Unitization.inr_add] at hK_le
    change ((q + b₀ : B) : Unitization ℂ B) ≤ (K : ℂ) • (a : Unitization ℂ B) at hK_le
    rw [← Unitization.inr_smul, Unitization.inr_le_inr_iff] at hK_le
    exact cuntzSubequiv_of_le_smul (add_nonneg hq.nonneg hb₀_nn) ha hK_pos hK_le
  have ha_sub_qb₀ : CStarAlgebra.CuntzSubequiv a (q + b₀) := by
    have hM_le := self_le_smul_add_corner hq.inr ha_inr
    rw [← hb₀_U, ← Unitization.inr_add] at hM_le
    change (a : Unitization ℂ B) ≤ ((2 * (‖(a : Unitization ℂ B)‖ + 1) : ℝ) : ℂ) •
      ((q + b₀ : B) : Unitization ℂ B) at hM_le
    rw [← Unitization.inr_smul, Unitization.inr_le_inr_iff] at hM_le
    exact cuntzSubequiv_of_le_smul ha (add_nonneg hq.nonneg hb₀_nn)
      (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)) hM_le
  exact ⟨b₀, hb₀_nn, hqb₀, ⟨hqb₀_sub_a, ha_sub_qb₀⟩⟩

/-! ### Orthogonal Complement of a Subequivalent Projection (Theorem 2.1(2)) -/

/-- **Theorem 2.1 (2)** (matrix-level form): let $a, p \in \mathrm{M}_N(A)_+$ with $p$ a
$*$-projection. If $p \precsim a$, then there exists $b \in \mathrm{M}_{2N}(A)_+$ such that
$b \cdot \iota_{N,2N}(p) = 0$ and $b + \iota_{N,2N}(p) \sim \iota_{N,2N}(a)$. -/
theorem exists_orthogonal_complement_of_proj_cuntzSubequiv {N : ℕ}
    {a p : CStarMatrix (Fin N) (Fin N) A} (ha : 0 ≤ a) (hp : IsStarProjection p)
    (hpa : CStarAlgebra.CuntzSubequiv p a) :
    ∃ b : CStarMatrix (Fin (N + N)) (Fin (N + N)) A,
      0 ≤ b ∧
      b * padToMatrix (N + N) p = 0 ∧
      CStarAlgebra.CuntzEquiv (b + padToMatrix (N + N) p) (padToMatrix (N + N) a) := by
  obtain ⟨w, hw⟩ := hpa (1 / 2) (by norm_num)
  let η : ℝ := 1 / (4 * (‖w‖ ^ 2 + 1))
  have hη : 0 < η := by positivity
  have hcut_norm : ‖star w * CStarAlgebra.cutDown η a * w - p‖ < 1 := by
    have hsplit : star w * CStarAlgebra.cutDown η a * w - p =
        star w * (CStarAlgebra.cutDown η a - a) * w + (star w * a * w - p) := by
      simp only [mul_sub, sub_mul]; abel
    have hdiff_le : ‖star w * (CStarAlgebra.cutDown η a - a) * w‖ ≤ ‖w‖ ^ 2 * η := by
      calc ‖star w * (CStarAlgebra.cutDown η a - a) * w‖
          ≤ ‖star w‖ * ‖CStarAlgebra.cutDown η a - a‖ * ‖w‖ := norm_mul₃_le
        _ ≤ ‖w‖ * η * ‖w‖ := by
            rw [norm_star]; gcongr
            exact CStarAlgebra.norm_cutDown_sub_self_le ha hη.le
        _ = ‖w‖ ^ 2 * η := by ring
    have hη_bound : ‖w‖ ^ 2 * η < 1 / 2 := by
      dsimp [η]; rw [mul_one_div, div_lt_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [sq_nonneg ‖w‖]
    rw [hsplit]
    calc ‖star w * (CStarAlgebra.cutDown η a - a) * w + (star w * a * w - p)‖
        ≤ ‖star w * (CStarAlgebra.cutDown η a - a) * w‖ + ‖star w * a * w - p‖ :=
          norm_add_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (hdiff_le.trans_lt hη_bound) hw
      _ = 1 := by norm_num
  obtain ⟨v, hvv, hq_proj, hq_mem⟩ :=
    exists_partialIsometry_of_proj_norm_lt_one hp (CStarAlgebra.cutDown_nonneg η a) hcut_norm
  set q : CStarMatrix (Fin N) (Fin N) A := v * star v
  obtain ⟨hfq, hqf⟩ := plateau_mul_eq_of_mem_hereditaryGen_cutDown hη hq_mem
  obtain ⟨b₀, hb₀_nn, hqb₀, hqb₀_equiv⟩ :=
    corner_cuntzEquiv_of_plateau_mul hq_proj ha hη hfq hqf
  have hpq_equiv : CStarAlgebra.CuntzEquiv p q := by
    rw [← hvv]
    exact CStarAlgebra.cuntzEquiv_star_mul_self_comm v
  refine ⟨blockDiagMatrix 0 b₀, blockDiagMatrix_nonneg le_rfl hb₀_nn, ?_, ?_⟩
  · rw [padToMatrix_add_self_eq_blockMatrix2x2, blockDiagMatrix_eq_blockMatrix2x2,
      blockMatrix2x2_mul]
    simp [blockMatrix2x2_zero]
  · have hadd_eq : blockDiagMatrix 0 b₀ + padToMatrix (N + N) p = blockDiagMatrix p b₀ := by
      rw [padToMatrix_add_self_eq_blockMatrix2x2, blockDiagMatrix_eq_blockMatrix2x2,
        blockDiagMatrix_eq_blockMatrix2x2, blockMatrix2x2_add]
      simp
    rw [hadd_eq]
    exact (blockDiagMatrix_cuntzEquiv_of_cuntzEquiv_left hpq_equiv hb₀_nn).trans
      ((blockDiagMatrix_cuntzEquiv_padToMatrix_add_of_mul_eq_zero hq_proj.nonneg hb₀_nn hqb₀).trans
        (padToMatrix_cuntzEquiv (Nat.le_add_right N N) hqb₀_equiv))

/-- **Theorem 2.1 (2)** (stabilized $\mathrm{M}_\infty(A)_+$ form):
if $a, p \in \mathrm{M}_\infty(A)_+$ with $p$ a $*$-projection and $p \precsim a$, then there exists
$b \in \mathrm{M}_\infty(A)_+$ such that $b \cdot p = 0$ and $b + p \sim a$ in
$\mathrm{M}_\infty(A)_+$. -/
theorem exists_orthogonal_complement_of_proj_stabCuntzSubequiv
    (a p : StabilizedPos A) (hp : IsStarProjection p.mat) (hpa : StabCuntzSubequiv p a) :
    ∃ (b : CStarMatrix (Fin (max p.size a.size + max p.size a.size))
        (Fin (max p.size a.size + max p.size a.size)) A),
      0 ≤ b ∧
      b * padToMatrix (max p.size a.size + max p.size a.size) p.mat = 0 ∧
      CStarAlgebra.CuntzEquiv
        (b + padToMatrix (max p.size a.size + max p.size a.size) p.mat)
        (padToMatrix (max p.size a.size + max p.size a.size) a.mat) := by
  let N := max p.size a.size
  obtain ⟨b, hb0, hbp, hb_eq⟩ := exists_orthogonal_complement_of_proj_cuntzSubequiv
    (padToMatrix_nonneg (le_max_right _ _) a.nonneg)
    (isStarProjection_padToMatrix (le_max_left _ _) hp) hpa
  have hpad_p : padToMatrix (N + N) (padToMatrix N p.mat) = padToMatrix (N + N) p.mat :=
    padToMatrix_padToMatrix (le_max_left _ _) (Nat.le_add_right _ _) p.mat
  have hpad_a : padToMatrix (N + N) (padToMatrix N a.mat) = padToMatrix (N + N) a.mat :=
    padToMatrix_padToMatrix (le_max_right _ _) (Nat.le_add_right _ _) a.mat
  rw [hpad_p] at hbp
  rw [hpad_p, hpad_a] at hb_eq
  exact ⟨b, hb0, hbp, hb_eq⟩

end ProjComplement

end Papers.arxiv_2310_12548
