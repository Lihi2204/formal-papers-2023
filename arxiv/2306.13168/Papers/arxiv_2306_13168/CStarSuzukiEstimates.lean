/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Shuzhou Wang, Zhenhua Wang,
   "Suzuki Type Estimates for Exponentiated Sums and Generalized Lie-Trotter Formulas in
   JB-Algebras", arXiv:2306.13168 (v1), https://arxiv.org/abs/2306.13168v1, DOI:
   https://doi.org/10.1016/j.laa.2023.10.004. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13168.SuzukiEstimates

/-!
# Classical Factor-Free Suzuki Estimates in $C^*$-Self-Adjoint Subalgebras

This module formalizes the classical factor-free $O(1/n^2)$ and $O(1/n)$ symmetrized Suzuki error
estimates for closed real Jordan subalgebras of `CStarAlgebra.selfAdjointSubalgebra C` (covering
$B(H)_{\mathrm{sa}}$ when `C = H →L[ℂ] H`) under standard Lean axioms, together with the
non-associative Pauli witness `Papers.arxiv_2306_13168.pauli_suzukiEstimates_witness`.

## Main declarations

* `Papers.arxiv_2306_13168.cstarSelfAdjoint_norm_exp_sum_sub_symmTrotterProduct_le_sq`
* `Papers.arxiv_2306_13168.cstarSelfAdjoint_norm_exp_sum_sub_symmTrotterProduct_le`
* `Papers.arxiv_2306_13168.selfAdjointSubalgebra_norm_exp_sum_sub_symmTrotterProduct_le_sq`
* `Papers.arxiv_2306_13168.selfAdjointSubalgebra_norm_exp_sum_sub_symmTrotterProduct_le`
* `Papers.arxiv_2306_13168.pauli_suzukiEstimates_witness`

## Source correspondence

* `main.tex`:
  - Classical Suzuki estimates remark in $B(H)_{\mathrm{sa}}$ following `\label{Tjsuzuki2}` —
    `Papers.arxiv_2306_13168.cstarSelfAdjoint_norm_exp_sum_sub_symmTrotterProduct_le_sq`,
    `Papers.arxiv_2306_13168.cstarSelfAdjoint_norm_exp_sum_sub_symmTrotterProduct_le`,
    `Papers.arxiv_2306_13168.selfAdjointSubalgebra_norm_exp_sum_sub_symmTrotterProduct_le_sq`,
    `Papers.arxiv_2306_13168.selfAdjointSubalgebra_norm_exp_sum_sub_symmTrotterProduct_le`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped JordanAlgHom Nat

namespace Papers.arxiv_2306_13168

open JordanBanach
open PaperLib
open PaperLib.CommJordan PaperLib.JordanBanach

/-! ### 1. Classical Factor-Free Suzuki Estimates in $C^*$-Self-Adjoint Subalgebras -/

section CStarSuzukiRemark

private lemma two_mul_two_mul_nat_inv (n : ℕ) : (2 : ℝ) * (2 * (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

private lemma two_smul_two_mul_nat_inv_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (v : E) : (2 : ℝ) • ((2 * (n : ℝ))⁻¹ • v) = (n : ℝ)⁻¹ • v := by
  rw [smul_smul, two_mul_two_mul_nat_inv]

private lemma norm_nat_inv_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (v : E) : ‖(n : ℝ)⁻¹ • v‖ = ‖v‖ / (n : ℝ) := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]

private lemma two_mul_norm_two_mul_nat_inv_smul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (v : E) : 2 * ‖(2 * (n : ℝ))⁻¹ • v‖ = ‖v‖ / (n : ℝ) := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
    two_mul_two_mul_nat_inv, inv_mul_eq_div]

private lemma cauchyMul_congr_le {B : Type*} [NonUnitalNonAssocSemiring B]
    {f₁ f₂ g₁ g₂ : ℕ → B} {p : ℕ}
    (hf : ∀ k ≤ p, f₁ k = f₂ k) (hg : ∀ k ≤ p, g₁ k = g₂ k) :
    cauchyMul f₁ g₁ p = cauchyMul f₂ g₂ p := by
  rw [cauchyMul_def, cauchyMul_def]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum : ij.1 + ij.2 = p := Finset.mem_antidiagonal.mp hij
  rw [hf ij.1 (by omega), hg ij.2 (by omega)]

private lemma summable_norm_of_pos_majorant {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    {C r : ℝ} (h : ∀ p, 0 < p → ‖f p‖ ≤ C * (r ^ p / (p ! : ℝ))) :
    Summable fun p ↦ ‖f p‖ := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ h (p + 1) p.succ_pos)
    ((summable_nat_add_iff 1).mpr ((Real.summable_pow_div_factorial r).mul_left C))

private lemma fwdQuadChain_sub {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin m → A) (n : ℕ) (u v : A) :
    fwdQuadChain x n (u - v) = fwdQuadChain x n u - fwdQuadChain x n v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [fwdQuadChain_succ, fwdQuadChain_succ, fwdQuadChain_succ, ih, map_sub]

private lemma norm_fwdQuadChain_le_of_quadOp_le {A : Type*} [JordanBanachAlgebra ℝ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (hquad : ∀ a b : A, ‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖)
    {m : ℕ} (x : Fin m → A) (n : ℕ) (z : A) :
    ‖fwdQuadChain x n z‖ ≤ Real.exp ((∑ j, ‖x j‖) / (n : ℝ)) * ‖z‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [fwdQuadChain_succ]
    have hexp_sq : ‖exp ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last m))‖ ^ 2 ≤
        Real.exp (‖x (Fin.last m)‖ / (n : ℝ)) := by
      calc
        ‖exp ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last m))‖ ^ 2
            ≤ (Real.exp ‖(2 * (n : ℝ))⁻¹ • x (Fin.last m)‖) ^ 2 := by
              gcongr; exact norm_exp_le_of_norm_one_le ℝ h1 _
        _ = Real.exp (2 * ‖(2 * (n : ℝ))⁻¹ • x (Fin.last m)‖) := by
              rw [← Real.exp_nat_mul]; push_cast; rfl
        _ = Real.exp (‖x (Fin.last m)‖ / (n : ℝ)) := by rw [two_mul_norm_two_mul_nat_inv_smul]
    calc
      ‖CommJordan.quadOp ℝ (exp ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last m)))
          (fwdQuadChain (fun j : Fin m ↦ x j.castSucc) n z)‖
          ≤ ‖exp ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last m))‖ ^ 2 *
              ‖fwdQuadChain (fun j : Fin m ↦ x j.castSucc) n z‖ := hquad _ _
      _ ≤ Real.exp (‖x (Fin.last m)‖ / (n : ℝ)) *
            (Real.exp ((∑ j : Fin m, ‖x j.castSucc‖) / (n : ℝ)) * ‖z‖) := by
            gcongr; exact ih (fun j ↦ x j.castSucc)
      _ = Real.exp ((∑ j : Fin (m + 1), ‖x j‖) / (n : ℝ)) * ‖z‖ := by
            rw [← mul_assoc, ← Real.exp_add, Fin.sum_univ_castSucc, add_div, add_comm]

private lemma norm_exp_sum_sub_symmTrotterProduct_le_of_step_diff
    {A : Type*} [JordanBanachAlgebra ℝ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (hquad : ∀ a b : A, ‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖)
    {m : ℕ} (x : Fin m → A) {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hdiff : ‖exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j) - symmTrotterStep ℝ x n‖ ≤ B) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      (n : ℝ) * B * Real.exp (((n : ℝ) - 1) / (n : ℝ) * ∑ j, ‖x j‖) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hdiff
  set S : ℝ := ∑ j, ‖x j‖
  set G : A := exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)
  set H : A := symmTrotterStep ℝ x n
  have hG_pow : unitalMulPow G n = exp ℝ (∑ j, x j) := by
    dsimp only [G]; rw [unitalMulPow_exp, smul_smul, mul_inv_cancel₀ hnR.ne', one_smul]
  have hG_norm : ‖G‖ ≤ Real.exp (S / (n : ℝ)) := by
    refine (norm_exp_le_of_norm_one_le ℝ h1 _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_nat_inv_smul]; exact div_le_div_of_nonneg_right (norm_sum_le _ _) hnR.le
  have hH_norm : ‖H‖ ≤ Real.exp (S / (n : ℝ)) := by
    rw [show H = fwdQuadChain x n 1 from (fwdQuadChain_one x n).symm]
    exact (norm_fwdQuadChain_le_of_quadOp_le h1 hquad x n 1).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le h1)
  have hmax_pow : max ‖G‖ ‖H‖ ^ (n - 1) ≤ Real.exp (((n : ℝ) - 1) / (n : ℝ) * S) := by
    calc
      max ‖G‖ ‖H‖ ^ (n - 1)
          ≤ (Real.exp (S / (n : ℝ))) ^ (n - 1) :=
            pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) (max_le hG_norm hH_norm) (n - 1)
      _ = Real.exp (((n : ℝ) - 1) * (S / (n : ℝ))) := by
            rw [← Real.exp_nat_mul, Nat.cast_pred hn]
      _ = Real.exp (((n : ℝ) - 1) / (n : ℝ) * S) := by ring_nf
  rw [← hG_pow, symmTrotterProduct_def]
  calc
    ‖unitalMulPow G n - unitalMulPow H n‖
        ≤ (n : ℝ) * ‖G - H‖ * max ‖G‖ ‖H‖ ^ (n - 1) :=
          norm_unitalMulPow_sub_unitalMulPow_le_max G H hn
    _ ≤ (n : ℝ) * B * Real.exp (((n : ℝ) - 1) / (n : ℝ) * S) := by gcongr

private lemma norm_exp_sum_sub_symmTrotterProduct_le_sq_of_step_taylor
    {A : Type*} [JordanBanachAlgebra ℝ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (hquad : ∀ a b : A, ‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖)
    {m : ℕ} (x : Fin m → A) {n : ℕ} (hn : 0 < n) {C₁ : ℝ}
    (hH : ‖symmTrotterStep ℝ x n - expPartialSum ℝ 2 ((n : ℝ)⁻¹ • ∑ j, x j)‖ ≤
      C₁ * ((∑ j, ‖x j‖) ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp ((∑ j, ‖x j‖) / (n : ℝ)))) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      (C₁ + 1) / (6 * (n : ℝ) ^ 2) * (∑ j, ‖x j‖) ^ 3 * Real.exp (∑ j, ‖x j‖) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set S : ℝ := ∑ j, ‖x j‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set G : A := exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)
  set F : A := expPartialSum ℝ 2 ((n : ℝ)⁻¹ • ∑ j, x j)
  set H : A := symmTrotterStep ℝ x n
  have hG_F : ‖G - F‖ ≤ S ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp (S / (n : ℝ)) := by
    have ht := norm_expTail_le ℝ 2 ((n : ℝ)⁻¹ • ∑ j, x j)
    rw [expTail_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at ht
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, sub_add_eq_sub_sub] at ht
    have hle : ‖(n : ℝ)⁻¹ • ∑ j, x j‖ ≤ S / (n : ℝ) := by
      rw [norm_nat_inv_smul]; exact div_le_div_of_nonneg_right (norm_sum_le _ _) hnR.le
    calc
      ‖G - F‖ ≤ ‖(n : ℝ)⁻¹ • ∑ j, x j‖ ^ 3 / 6 * Real.exp ‖(n : ℝ)⁻¹ • ∑ j, x j‖ :=
        ht.trans (Real.exp_sub_quadratic_le (norm_nonneg _))
      _ ≤ (S / (n : ℝ)) ^ 3 / 6 * Real.exp (S / (n : ℝ)) := by gcongr
      _ = S ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp (S / (n : ℝ)) := by
        rw [div_pow, div_div, mul_comm ((n : ℝ) ^ 3) 6]
  have hGH : ‖G - H‖ ≤ (C₁ + 1) * (S ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp (S / (n : ℝ))) := by
    rw [show G - H = (G - F) - (H - F) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hG_F hH).trans_eq (by ring))
  refine (norm_exp_sum_sub_symmTrotterProduct_le_of_step_diff h1 hquad x hn hGH).trans_eq ?_
  have hexp : Real.exp (S / (n : ℝ)) * Real.exp (((n : ℝ) - 1) / (n : ℝ) * S) = Real.exp S := by
    rw [← Real.exp_add]; congr 1; field_simp [hnR.ne']; ring
  calc
    (n : ℝ) * ((C₁ + 1) * (S ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp (S / (n : ℝ)))) *
        Real.exp (((n : ℝ) - 1) / (n : ℝ) * S)
        = ((n : ℝ) * (C₁ + 1) * S ^ 3 / (6 * (n : ℝ) ^ 3)) *
            (Real.exp (S / (n : ℝ)) * Real.exp (((n : ℝ) - 1) / (n : ℝ) * S)) := by ring
    _ = (C₁ + 1) / (6 * (n : ℝ) ^ 2) * S ^ 3 * Real.exp S := by rw [hexp]; field_simp [hnR.ne']

private lemma norm_exp_sum_sub_symmTrotterProduct_le_of_invQuad_bound
    {A : Type*} [JordanBanachAlgebra ℝ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (hquad : ∀ a b : A, ‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖)
    {m : ℕ} (x : Fin m → A) {n : ℕ} (hn : 0 < n) {C₂ : ℝ}
    (hU : ‖invQuadChain x n (exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)) - 1‖ ≤
      C₂ * (2 * (∑ j, ‖x j‖) ^ 2 / (n : ℝ) ^ 2 * Real.exp (2 * (∑ j, ‖x j‖) / (n : ℝ)))) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      2 * C₂ / (n : ℝ) * (∑ j, ‖x j‖) ^ 2 *
        Real.exp (((n : ℝ) + 2) / (n : ℝ) * ∑ j, ‖x j‖) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set S : ℝ := ∑ j, ‖x j‖
  set G : A := exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)
  set H : A := symmTrotterStep ℝ x n
  have hGH_eq : G - H = fwdQuadChain x n (invQuadChain x n G - 1) := by
    rw [fwdQuadChain_sub, fwdQuadChain_invQuadChain, fwdQuadChain_one]
  have hGH : ‖G - H‖ ≤
      Real.exp (S / (n : ℝ)) *
        (C₂ * (2 * S ^ 2 / (n : ℝ) ^ 2 * Real.exp (2 * S / (n : ℝ)))) := by
    rw [hGH_eq]
    exact (norm_fwdQuadChain_le_of_quadOp_le h1 hquad x n _).trans
      (mul_le_mul_of_nonneg_left hU (Real.exp_pos _).le)
  refine (norm_exp_sum_sub_symmTrotterProduct_le_of_step_diff h1 hquad x hn hGH).trans_eq ?_
  have hexp : Real.exp (S / (n : ℝ)) * Real.exp (2 * S / (n : ℝ)) *
      Real.exp (((n : ℝ) - 1) / (n : ℝ) * S) =
      Real.exp (((n : ℝ) + 2) / (n : ℝ) * S) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hnR.ne']; ring
  calc
    (n : ℝ) * (Real.exp (S / (n : ℝ)) *
        (C₂ * (2 * S ^ 2 / (n : ℝ) ^ 2 * Real.exp (2 * S / (n : ℝ))))) *
        Real.exp (((n : ℝ) - 1) / (n : ℝ) * S)
        = ((n : ℝ) * 2 * C₂ * S ^ 2 / (n : ℝ) ^ 2) *
            (Real.exp (S / (n : ℝ)) * Real.exp (2 * S / (n : ℝ)) *
              Real.exp (((n : ℝ) - 1) / (n : ℝ) * S)) := by ring
    _ = 2 * C₂ / (n : ℝ) * S ^ 2 * Real.exp (((n : ℝ) + 2) / (n : ℝ) * S) := by
          rw [hexp]; field_simp [hnR.ne']

private def ringExpTerm {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (b : B) (p : ℕ) : B :=
  (p !⁻¹ : ℝ) • b ^ p

@[simp]
private lemma ringExpTerm_zero {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (b : B) :
    ringExpTerm b 0 = 1 := by simp [ringExpTerm]

private lemma ringExpTerm_one {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (b : B) :
    ringExpTerm b 1 = b := by simp [ringExpTerm]

private lemma ringExpTerm_two {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (b : B) :
    ringExpTerm b 2 = (2⁻¹ : ℝ) • (b * b) := by simp [ringExpTerm, Nat.factorial_two, sq]

private lemma norm_ringExpTerm_le_of_pos {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (b : B) {p : ℕ} (hp : 0 < p) : ‖ringExpTerm b p‖ ≤ ‖b‖ ^ p / (p ! : ℝ) := by
  rw [ringExpTerm, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_pow_le' b hp) (by positivity)

private lemma summable_norm_ringExpTerm {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (b : B) :
    Summable fun p ↦ ‖ringExpTerm b p‖ :=
  summable_norm_of_pos_majorant (C := 1) fun p hp ↦ by
    simpa only [one_mul] using norm_ringExpTerm_le_of_pos b hp

private lemma tsum_ringExpTerm {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (b : B) : (∑' p, ringExpTerm b p) = NormedSpace.exp b :=
  (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) b).tsum_eq

private lemma norm_cauchyMul_ring_le_of_zero_one {B : Type*} [NormedRing B]
    {f g : ℕ → B} {α β : ℕ → ℝ} (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hα0 : α 0 = 1) (hβ0 : β 0 = 1)
    (hf : ∀ q, 0 < q → ‖f q‖ ≤ α q) (hg : ∀ q, 0 < q → ‖g q‖ ≤ β q) {p : ℕ} (hp : 0 < p) :
    ‖cauchyMul f g p‖ ≤ cauchyMul α β p := by
  rw [cauchyMul_def, cauchyMul_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij hij ↦ ?_)
  have hsum : ij.1 + ij.2 = p := Finset.mem_antidiagonal.mp hij
  rcases Nat.eq_zero_or_pos ij.1 with hi0 | hi_pos
  · rw [hi0, hf0, one_mul, hα0, one_mul]; exact hg ij.2 (by omega)
  · rcases Nat.eq_zero_or_pos ij.2 with hj0 | hj_pos
    · rw [hj0, hg0, mul_one, hβ0, mul_one]; exact hf ij.1 hi_pos
    · exact (norm_mul_le _ _).trans
        (mul_le_mul (hf ij.1 hi_pos) (hg ij.2 hj_pos) (norm_nonneg _)
          (le_trans (norm_nonneg _) (hf ij.1 hi_pos)))

private lemma summable_norm_cauchyMul_ring {B : Type*} [NormedRing B] {f g : ℕ → B}
    (hf : Summable fun p ↦ ‖f p‖) (hg : Summable fun p ↦ ‖g p‖) :
    Summable fun p ↦ ‖cauchyMul f g p‖ := by
  have hprod : Summable fun x : ℕ × ℕ ↦ ‖f x.1‖ * ‖g x.2‖ :=
    hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hanti : Summable (cauchyMul (fun p ↦ ‖f p‖) (fun p ↦ ‖g p‖)) :=
    summable_sum_mul_antidiagonal_of_summable_mul (A := ℕ)
      (f := fun p ↦ ‖f p‖) (g := fun p ↦ ‖g p‖) hprod
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hanti
  rw [cauchyMul_def, cauchyMul_def]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ ↦ norm_mul_le _ _)

private lemma tsum_mul_tsum_eq_tsum_cauchyMul_ring {B : Type*} [NormedRing B] [CompleteSpace B]
    {f g : ℕ → B} (hf : Summable fun p ↦ ‖f p‖) (hg : Summable fun p ↦ ‖g p‖) :
    (∑' p, f p) * (∑' p, g p) = ∑' p, cauchyMul f g p := by
  have hprod : Summable fun x : ℕ × ℕ ↦ ‖f x.1 * g x.2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ norm_mul_le _ _)
      (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  exact hf.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.of_norm hprod.of_norm

private def assocSandwich {B : Type*} [NormedRing B] (f g : ℕ → B) (p : ℕ) : B :=
  cauchyMul (cauchyMul f g) f p

private lemma assocSandwich_congr_le {B : Type*} [NormedRing B] {f₁ f₂ g₁ g₂ : ℕ → B} {p : ℕ}
    (hf : ∀ q ≤ p, f₁ q = f₂ q) (hg : ∀ q ≤ p, g₁ q = g₂ q) :
    assocSandwich f₁ g₁ p = assocSandwich f₂ g₂ p :=
  cauchyMul_congr_le
    (fun _ hk ↦ cauchyMul_congr_le (fun i hi ↦ hf i (hi.trans hk)) (fun i hi ↦ hg i (hi.trans hk)))
    hf

private lemma assocSandwich_ringExpTerm_deg {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (a c : B) :
    assocSandwich (ringExpTerm a) (ringExpTerm c) 0 = 1 ∧
      assocSandwich (ringExpTerm a) (ringExpTerm c) 1 = (2 : ℝ) • a + c ∧
      assocSandwich (ringExpTerm a) (ringExpTerm c) 2 = ringExpTerm ((2 : ℝ) • a + c) 2 := by
  refine ⟨by simp [assocSandwich], ?_, ?_⟩
  · simp only [assocSandwich, cauchyMul_one, cauchyMul_zero, ringExpTerm_zero, ringExpTerm_one,
      one_mul, mul_one, two_smul]; abel
  · have hhalf : (2⁻¹ : ℝ) • (a * a) + (2⁻¹ : ℝ) • (a * a) = a * a := by
      rw [← add_smul]; norm_num
    have h2_eq : (2 : ℝ) • (a * a) = a * a + ((2⁻¹ : ℝ) • (a * a) + (2⁻¹ : ℝ) • (a * a)) := by
      rw [hhalf, two_smul]
    have hlhs : assocSandwich (ringExpTerm a) (ringExpTerm c) 2 =
        (2 : ℝ) • (a * a) + (a * c + c * a) + (2⁻¹ : ℝ) • (c * c) := by
      simp only [assocSandwich, cauchyMul_two, cauchyMul_one, cauchyMul_zero, ringExpTerm_zero,
        ringExpTerm_one, ringExpTerm_two, one_mul, mul_one, add_mul]
      rw [h2_eq]; abel
    have hrhs : ringExpTerm ((2 : ℝ) • a + c) 2 =
        (2 : ℝ) • (a * a) + (a * c + c * a) + (2⁻¹ : ℝ) • (c * c) := by
      rw [ringExpTerm_two]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      norm_num; module
    rw [hlhs, hrhs]

private lemma norm_assocSandwich_ringExpTerm_le_of_pos {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] (a : B) {g : ℕ → B} {s : ℝ} (hg0 : g 0 = 1)
    (hg : ∀ q, 0 < q → ‖g q‖ ≤ s ^ q / (q ! : ℝ)) {p : ℕ} (hp : 0 < p) :
    ‖assocSandwich (ringExpTerm a) g p‖ ≤ (2 * ‖a‖ + s) ^ p / (p ! : ℝ) := by
  have h1 : ∀ q, 0 < q → ‖cauchyMul (ringExpTerm a) g q‖ ≤ (‖a‖ + s) ^ q / (q ! : ℝ) :=
    fun q hq ↦ (norm_cauchyMul_ring_le_of_zero_one (ringExpTerm_zero a) hg0 (by simp) (by simp)
      (fun k hk ↦ norm_ringExpTerm_le_of_pos a hk) hg hq).trans_eq
      (Real.cauchyMul_pow_div_factorial ‖a‖ s q)
  exact (norm_cauchyMul_ring_le_of_zero_one (by simp [hg0]) (ringExpTerm_zero a) (by simp)
    (by simp) h1 (fun k hk ↦ norm_ringExpTerm_le_of_pos a hk) hp).trans_eq
    (by rw [Real.cauchyMul_pow_div_factorial, show ‖a‖ + s + ‖a‖ = 2 * ‖a‖ + s by ring])

private lemma tsum_assocSandwich_ringExpTerm {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (a : B) {g : ℕ → B} (hg : Summable fun p ↦ ‖g p‖) :
    (∑' p, assocSandwich (ringExpTerm a) g p) =
      NormedSpace.exp a * (∑' p, g p) * NormedSpace.exp a := by
  have ha := summable_norm_ringExpTerm a
  have hag := summable_norm_cauchyMul_ring ha hg
  rw [← tsum_ringExpTerm a, tsum_mul_tsum_eq_tsum_cauchyMul_ring ha hg,
    tsum_mul_tsum_eq_tsum_cauchyMul_ring hag ha]; rfl

private def assocSymmSeries {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] :
    {k : ℕ} → (Fin (k + 1) → B) → ℕ → ℕ → B
  | 0, b, n, p => ringExpTerm ((n : ℝ)⁻¹ • b 0) p
  | k + 1, b, n, p =>
    assocSandwich (ringExpTerm ((2 * (n : ℝ))⁻¹ • b (Fin.last (k + 1))))
      (assocSymmSeries (fun j : Fin (k + 1) ↦ b j.castSucc) n) p

private lemma assocSymmSeries_eq_ringExpTerm_of_le_two {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] {k : ℕ} (b : Fin (k + 1) → B) (n : ℕ) {p : ℕ} (hp : p ≤ 2) :
    assocSymmSeries b n p = ringExpTerm ((n : ℝ)⁻¹ • ∑ j, b j) p := by
  induction k generalizing p with
  | zero => simp [assocSymmSeries]
  | succ k ih =>
    dsimp only [assocSymmSeries]
    have hcongr := assocSandwich_congr_le
      (f₂ := ringExpTerm ((2 * (n : ℝ))⁻¹ • b (Fin.last (k + 1))))
      (g₂ := ringExpTerm ((n : ℝ)⁻¹ • ∑ j : Fin (k + 1), b j.castSucc))
      (fun _ _ ↦ rfl) (fun q hq ↦ ih (fun j ↦ b j.castSucc) (hq.trans hp))
    rw [hcongr]
    have hlin : (2 : ℝ) • ((2 * (n : ℝ))⁻¹ • b (Fin.last (k + 1))) +
        (n : ℝ)⁻¹ • ∑ j : Fin (k + 1), b j.castSucc = (n : ℝ)⁻¹ • ∑ j : Fin (k + 2), b j := by
      rw [two_smul_two_mul_nat_inv_smul, ← smul_add, add_comm, ← Fin.sum_univ_castSucc]
    obtain ⟨hd0, hd1, hd2⟩ := assocSandwich_ringExpTerm_deg
      ((2 * (n : ℝ))⁻¹ • b (Fin.last (k + 1)))
      ((n : ℝ)⁻¹ • ∑ j : Fin (k + 1), b j.castSucc)
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
    · rw [hd0, ringExpTerm_zero]
    · rw [hd1, hlin, ringExpTerm_one]
    · rw [hd2, hlin]

private lemma norm_assocSymmSeries_le_of_pos {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {k : ℕ} (b : Fin (k + 1) → B) (n : ℕ) {p : ℕ} (hp : 0 < p) :
    ‖assocSymmSeries b n p‖ ≤ ((∑ j, ‖b j‖) / (n : ℝ)) ^ p / (p ! : ℝ) := by
  induction k generalizing p with
  | zero =>
    dsimp only [assocSymmSeries]; rw [Fin.sum_univ_one]
    simpa only [norm_nat_inv_smul] using norm_ringExpTerm_le_of_pos ((n : ℝ)⁻¹ • b 0) hp
  | succ k ih =>
    dsimp only [assocSymmSeries]
    have h0 : assocSymmSeries (fun j : Fin (k + 1) ↦ b j.castSucc) n 0 = 1 := by
      rw [assocSymmSeries_eq_ringExpTerm_of_le_two _ _ (by omega), ringExpTerm_zero]
    have hsum : (∑ i : Fin (k + 1), ‖b i.castSucc‖) + ‖b (Fin.last (k + 1))‖ = ∑ j, ‖b j‖ :=
      (Fin.sum_univ_castSucc (fun j : Fin (k + 2) ↦ ‖b j‖)).symm
    exact (norm_assocSandwich_ringExpTerm_le_of_pos
      ((2 * (n : ℝ))⁻¹ • b (Fin.last (k + 1))) h0
      (fun q hq ↦ ih (fun j ↦ b j.castSucc) hq) hp).trans_eq
      (by rw [two_mul_norm_two_mul_nat_inv_smul, ← add_div, add_comm ‖b (Fin.last (k + 1))‖, hsum])

private def assocInvSeriesAux {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] :
    {k : ℕ} → (Fin k → B) → ℕ → B → ℕ → B
  | 0, _, n, c, p => ringExpTerm ((n : ℝ)⁻¹ • c) p
  | _ + 1, b, n, c, p =>
    assocSandwich (ringExpTerm (-((2 * (n : ℝ))⁻¹ • b 0))) (assocInvSeriesAux (Fin.tail b) n c) p

private lemma assocInvSeriesAux_eq_ringExpTerm_of_le_one {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] {k : ℕ} (b : Fin k → B) (n : ℕ) (c : B) {p : ℕ} (hp : p ≤ 1) :
    assocInvSeriesAux b n c p = ringExpTerm ((n : ℝ)⁻¹ • (c - ∑ j, b j)) p := by
  induction k generalizing p with
  | zero => simp [assocInvSeriesAux]
  | succ k ih =>
    dsimp only [assocInvSeriesAux]
    have hcongr := assocSandwich_congr_le
      (f₂ := ringExpTerm (-((2 * (n : ℝ))⁻¹ • b 0)))
      (g₂ := ringExpTerm ((n : ℝ)⁻¹ • (c - ∑ j, Fin.tail b j)))
      (fun _ _ ↦ rfl) (fun q hq ↦ ih (Fin.tail b) (hq.trans hp))
    rw [hcongr]
    have hlin : (2 : ℝ) • (-((2 * (n : ℝ))⁻¹ • b 0)) +
        (n : ℝ)⁻¹ • (c - ∑ j, Fin.tail b j) = (n : ℝ)⁻¹ • (c - ∑ j, b j) := by
      rw [smul_neg, two_smul_two_mul_nat_inv_smul, Fin.sum_univ_succ, ← smul_neg, ← smul_add]
      congr 1; abel
    obtain ⟨hd0, hd1, _⟩ := assocSandwich_ringExpTerm_deg
      (-((2 * (n : ℝ))⁻¹ • b 0)) ((n : ℝ)⁻¹ • (c - ∑ j, Fin.tail b j))
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · rw [hd0, ringExpTerm_zero]
    · rw [hd1, hlin, ringExpTerm_one]

private lemma norm_assocInvSeriesAux_le_of_pos {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {k : ℕ} (b : Fin k → B) (n : ℕ) (c : B) {p : ℕ} (hp : 0 < p) :
    ‖assocInvSeriesAux b n c p‖ ≤ (((∑ j, ‖b j‖) + ‖c‖) / (n : ℝ)) ^ p / (p ! : ℝ) := by
  induction k generalizing p with
  | zero =>
    dsimp only [assocInvSeriesAux]; rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    simpa only [norm_nat_inv_smul] using norm_ringExpTerm_le_of_pos ((n : ℝ)⁻¹ • c) hp
  | succ k ih =>
    dsimp only [assocInvSeriesAux]
    have h0 : assocInvSeriesAux (Fin.tail b) n c 0 = 1 := by
      rw [assocInvSeriesAux_eq_ringExpTerm_of_le_one _ _ _ (by omega), ringExpTerm_zero]
    have hsum_b : ‖b 0‖ + ∑ i, ‖Fin.tail b i‖ = ∑ j, ‖b j‖ :=
      (Fin.sum_univ_succ (fun j ↦ ‖b j‖)).symm
    exact (norm_assocSandwich_ringExpTerm_le_of_pos
      (-((2 * (n : ℝ))⁻¹ • b 0)) h0 (fun q hq ↦ ih (Fin.tail b) hq) hp).trans_eq
      (by rw [norm_neg, two_mul_norm_two_mul_nat_inv_smul, ← add_div, ← add_assoc, hsum_b])

private lemma ofNormSym_unitalMulPow_selfAdjoint {C : Type*} [CStarAlgebra C]
    (x : CStarAlgebra.selfAdjointSubalgebra C) (k : ℕ) :
    NormSymAlg.ofNormSym ((unitalMulPow x k : CStarAlgebra.selfAdjointSubalgebra C) :
      NormSymAlg ℝ C) = (NormSymAlg.ofNormSym (x : NormSymAlg ℝ C)) ^ k := by
  cases k with
  | zero => simp [NormSymAlg.ofNormSym_one]
  | succ m =>
    rw [unitalMulPow_succ]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [rightMulPow_succ, CommJordan.ClosedJordanSubalgebra.coe_mul, NormSymAlg.ofNormSym_mul,
        ih, ← pow_succ', ← pow_succ, ← two_smul ℝ, smul_smul, invOf_eq_inv,
        inv_mul_cancel₀ two_ne_zero, one_smul]

private def cstarEmbedCLM {A C : Type*} [JordanBanachAlgebra ℝ A] [CStarAlgebra C]
    (f : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra C) (hf : Isometry f) : A →L[ℝ] C where
  toFun z := NormSymAlg.ofNormSym ((f z : CStarAlgebra.selfAdjointSubalgebra C) : NormSymAlg ℝ C)
  map_add' x y := by rw [map_add]; rfl
  map_smul' r x := by rw [map_smul]; rfl
  cont := ((Isometry.of_dist_eq (fun _ _ ↦ rfl) :
    Isometry (NormSymAlg.ofNormSym : NormSymAlg ℝ C → C)).comp
      ((_root_.CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom
        (CStarAlgebra.selfAdjointSubalgebra C)).comp hf)).continuous

private lemma norm_cstarEmbedCLM {A C : Type*} [JordanBanachAlgebra ℝ A] [CStarAlgebra C]
    (f : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra C) (hf : Isometry f) (z : A) :
    ‖cstarEmbedCLM f hf z‖ = ‖z‖ := by
  change ‖NormSymAlg.ofNormSym ((f z : CStarAlgebra.selfAdjointSubalgebra C) : NormSymAlg ℝ C)‖ =
    ‖z‖
  rw [NormSymAlg.norm_ofNormSym, CommJordan.ClosedJordanSubalgebra.norm_coe,
    ← dist_zero_right, ← map_zero f, hf.dist_eq, dist_zero_right]

private lemma cstarEmbedCLM_one {A C : Type*} [JordanBanachAlgebra ℝ A] [CStarAlgebra C]
    (f : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra C) (hf : Isometry f) :
    cstarEmbedCLM f hf 1 = 1 := by
  change NormSymAlg.ofNormSym ((f 1 : CStarAlgebra.selfAdjointSubalgebra C) : NormSymAlg ℝ C) = 1
  rw [map_one]; rfl

private lemma cstarEmbedCLM_expTerm {A C : Type*} [JordanBanachAlgebra ℝ A] [CStarAlgebra C]
    (f : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra C) (hf : Isometry f) (z : A) (p : ℕ) :
    cstarEmbedCLM f hf (expTerm ℝ z p) = ringExpTerm (cstarEmbedCLM f hf z) p := by
  rw [expTerm_def, map_smul, ringExpTerm]; congr 1
  change NormSymAlg.ofNormSym ((f (unitalMulPow z p) : CStarAlgebra.selfAdjointSubalgebra C) :
    NormSymAlg ℝ C) = _
  rw [JordanAlgHom.map_unitalMulPow, ofNormSym_unitalMulPow_selfAdjoint]; rfl

private lemma cstarEmbedCLM_exp {A C : Type*} [JordanBanachAlgebra ℝ A] [CStarAlgebra C]
    (f : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra C) (hf : Isometry f) (z : A) :
    cstarEmbedCLM f hf (exp ℝ z) = NormedSpace.exp (cstarEmbedCLM f hf z) := by
  have hsum := (hasSum_exp ℝ z).map (cstarEmbedCLM f hf) (cstarEmbedCLM f hf).continuous
  have hterm : ⇑(cstarEmbedCLM f hf) ∘ expTerm ℝ z =
      ringExpTerm (cstarEmbedCLM f hf z) := funext fun p ↦ cstarEmbedCLM_expTerm f hf z p
  rw [hterm] at hsum
  exact hsum.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _)

private lemma cstarEmbedCLM_quadOp {A C : Type*} [JordanBanachAlgebra ℝ A] [CStarAlgebra C]
    (f : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra C) (hf : Isometry f) (u v : A) :
    cstarEmbedCLM f hf (CommJordan.quadOp ℝ u v) =
      cstarEmbedCLM f hf u * cstarEmbedCLM f hf v * cstarEmbedCLM f hf u := by
  change NormSymAlg.ofNormSym
    ((f (CommJordan.quadOp ℝ u v) : CStarAlgebra.selfAdjointSubalgebra C) : NormSymAlg ℝ C) = _
  rw [JordanAlgHom.map_quadOp]
  have hcoe : ((CommJordan.quadOp ℝ (f u) (f v) : CStarAlgebra.selfAdjointSubalgebra C) :
      NormSymAlg ℝ C) =
      CommJordan.quadOp ℝ (f u : NormSymAlg ℝ C) (f v : NormSymAlg ℝ C) := by
    simp only [CommJordan.quadOp_apply, CommJordan.ClosedJordanSubalgebra.coe_sub,
      CommJordan.ClosedJordanSubalgebra.coe_smul, CommJordan.ClosedJordanSubalgebra.coe_mul]
  rw [hcoe, NormSymAlg.ofNormSym_quadOp]; rfl

private lemma cstarEmbedCLM_symmTrotterStep {A C : Type*} [JordanBanachAlgebra ℝ A]
    [CStarAlgebra C] (f : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra C) (hf : Isometry f)
    {k : ℕ} (x : Fin (k + 1) → A) (n : ℕ) :
    cstarEmbedCLM f hf (symmTrotterStep ℝ x n) =
      ∑' p, assocSymmSeries (fun j ↦ cstarEmbedCLM f hf (x j)) n p := by
  induction k with
  | zero => rw [symmTrotterStep_one, cstarEmbedCLM_exp, map_smul, ← tsum_ringExpTerm]; rfl
  | succ k ih =>
    have hsum : Summable fun p ↦
        ‖assocSymmSeries (fun j : Fin (k + 1) ↦ cstarEmbedCLM f hf (x j.castSucc)) n p‖ :=
      summable_norm_of_pos_majorant (C := 1) fun p hp ↦ by
        simpa only [one_mul] using
          norm_assocSymmSeries_le_of_pos
            (fun j : Fin (k + 1) ↦ cstarEmbedCLM f hf (x j.castSucc)) n hp
    rw [symmTrotterStep_succ_succ_eq_quadOp, ← mul_inv, cstarEmbedCLM_quadOp,
      cstarEmbedCLM_exp, map_smul, ih (fun j ↦ x j.castSucc),
      ← tsum_assocSandwich_ringExpTerm _ hsum]; rfl

private lemma cstarEmbedCLM_invQuadChain_exp {A C : Type*} [JordanBanachAlgebra ℝ A]
    [CStarAlgebra C] (f : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra C) (hf : Isometry f)
    {k : ℕ} (y : Fin k → A) (n : ℕ) (c : A) :
    cstarEmbedCLM f hf (invQuadChain y n (exp ℝ ((n : ℝ)⁻¹ • c))) =
      ∑' p, assocInvSeriesAux (fun j ↦ cstarEmbedCLM f hf (y j)) n (cstarEmbedCLM f hf c) p := by
  induction k with
  | zero => rw [invQuadChain_zero, cstarEmbedCLM_exp, map_smul, ← tsum_ringExpTerm]; rfl
  | succ k ih =>
    have htail : (fun j ↦ cstarEmbedCLM f hf (Fin.tail y j)) =
        Fin.tail (fun j ↦ cstarEmbedCLM f hf (y j)) := rfl
    have hsum : Summable fun p ↦
        ‖assocInvSeriesAux (Fin.tail (fun j ↦ cstarEmbedCLM f hf (y j))) n
          (cstarEmbedCLM f hf c) p‖ :=
      summable_norm_of_pos_majorant (C := 1) fun p hp ↦ by
        simpa only [one_mul] using
          norm_assocInvSeriesAux_le_of_pos
            (Fin.tail (fun j ↦ cstarEmbedCLM f hf (y j))) n (cstarEmbedCLM f hf c) hp
    rw [invQuadChain_succ, cstarEmbedCLM_quadOp, cstarEmbedCLM_exp, map_neg, map_smul,
      ih (Fin.tail y), htail, ← tsum_assocSandwich_ringExpTerm _ hsum]; rfl

private lemma norm_exp_sum_sub_symmTrotterProduct_le_sq_of_isometry_cstar
    {A C : Type*} [JordanBanachAlgebra ℝ A] [CStarAlgebra C]
    (f : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra C) (hf : Isometry f)
    {m : ℕ} (hm : 0 < m) (x : Fin m → A) {n : ℕ} (hn : 0 < n) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      1 / (3 * (n : ℝ) ^ 2) * (∑ j, ‖x j‖) ^ 3 * Real.exp (∑ j, ‖x j‖) := by
  cases m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ k =>
    let ι := cstarEmbedCLM f hf
    have h1 : ‖(1 : A)‖ ≤ 1 := by
      rw [← norm_cstarEmbedCLM f hf 1]
      change ‖(f 1 : CStarAlgebra.selfAdjointSubalgebra C)‖ ≤ 1
      rw [map_one]; exact JBAlgebra.norm_one_le
    have hquad : ∀ a b : A, ‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖ :=
      NormSymAlg.norm_quadOp_le_of_isometry
        ((_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom
          (CStarAlgebra.selfAdjointSubalgebra C)).comp f)
        ((_root_.CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom
          (CStarAlgebra.selfAdjointSubalgebra C)).comp hf)
    have hH : ‖symmTrotterStep ℝ x n - expPartialSum ℝ 2 ((n : ℝ)⁻¹ • ∑ j, x j)‖ ≤
        1 * ((∑ j, ‖x j‖) ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp ((∑ j, ‖x j‖) / (n : ℝ))) := by
      set r : ℝ := (∑ j, ‖x j‖) / (n : ℝ)
      have hr0 : 0 ≤ r := div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) n.cast_nonneg
      let b : Fin (k + 1) → C := fun j ↦ ι (x j)
      have hb_sum : ∑ j, ‖b j‖ = ∑ j, ‖x j‖ :=
        Finset.sum_congr rfl fun j _ ↦ norm_cstarEmbedCLM f hf _
      have hnorm_eq : ‖symmTrotterStep ℝ x n - expPartialSum ℝ 2 ((n : ℝ)⁻¹ • ∑ j, x j)‖ =
          ‖(∑' p, assocSymmSeries b n p) -
            ∑ q ∈ Finset.range 3, ringExpTerm ((n : ℝ)⁻¹ • ∑ j, b j) q‖ := by
        rw [← norm_cstarEmbedCLM f hf, map_sub, cstarEmbedCLM_symmTrotterStep, expPartialSum_def,
          map_sum]
        congr 2; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [cstarEmbedCLM_expTerm, map_smul, map_sum]
      have hsum_b : Summable fun p ↦ ‖assocSymmSeries b n p‖ :=
        summable_norm_of_pos_majorant (C := 1) fun p hp ↦ by
          simpa only [one_mul] using norm_assocSymmSeries_le_of_pos b n hp
      have htail := norm_tsum_sub_sum_range_le_of_ge hsum_b
        (fun p hp ↦ by
          simpa only [hb_sum] using
            norm_assocSymmSeries_le_of_pos b n (lt_of_lt_of_le (Nat.succ_pos 2) hp))
        (Real.summable_pow_div_factorial r)
        (fun q hq ↦ assocSymmSeries_eq_ringExpTerm_of_le_two b n (by omega))
      have htsum_r : (∑' p, r ^ p / (p ! : ℝ)) = Real.exp r := by
        simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
          (Real.exp_sub_sum_range_eq_tsum r 0).symm
      have hsum_r : ∑ q ∈ Finset.range 3, r ^ q / (q ! : ℝ) = 1 + r + r ^ 2 / 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat]
      rw [hnorm_eq]
      rw [htsum_r, hsum_r, sub_add_eq_sub_sub, sub_add_eq_sub_sub] at htail
      calc
        ‖(∑' p, assocSymmSeries b n p) -
            ∑ q ∈ Finset.range 3, ringExpTerm ((n : ℝ)⁻¹ • ∑ j, b j) q‖
            ≤ r ^ 3 / 6 * Real.exp r := htail.trans (Real.exp_sub_quadratic_le hr0)
        _ = 1 * ((∑ j, ‖x j‖) ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp r) := by
              dsimp only [r]; rw [one_mul, div_pow, div_div, mul_comm ((n : ℝ) ^ 3) 6]
    exact (norm_exp_sum_sub_symmTrotterProduct_le_sq_of_step_taylor h1 hquad x hn hH).trans_eq
      (by ring)

private lemma norm_exp_sum_sub_symmTrotterProduct_le_of_isometry_cstar
    {A C : Type*} [JordanBanachAlgebra ℝ A] [CStarAlgebra C]
    (f : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra C) (hf : Isometry f)
    {m : ℕ} (hm : 0 < m) (x : Fin m → A) {n : ℕ} (hn : 0 < n) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      2 / (n : ℝ) * (∑ j, ‖x j‖) ^ 2 *
        Real.exp (((n : ℝ) + 2) / (n : ℝ) * ∑ j, ‖x j‖) := by
  cases m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ k =>
    let ι := cstarEmbedCLM f hf
    have h1 : ‖(1 : A)‖ ≤ 1 := by
      rw [← norm_cstarEmbedCLM f hf 1]
      change ‖(f 1 : CStarAlgebra.selfAdjointSubalgebra C)‖ ≤ 1
      rw [map_one]; exact JBAlgebra.norm_one_le
    have hquad : ∀ a b : A, ‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖ :=
      NormSymAlg.norm_quadOp_le_of_isometry
        ((_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom
          (CStarAlgebra.selfAdjointSubalgebra C)).comp f)
        ((_root_.CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom
          (CStarAlgebra.selfAdjointSubalgebra C)).comp hf)
    have hU : ‖invQuadChain x n (exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)) - 1‖ ≤
        1 * (2 * (∑ j, ‖x j‖) ^ 2 / (n : ℝ) ^ 2 * Real.exp (2 * (∑ j, ‖x j‖) / (n : ℝ))) := by
      set r : ℝ := 2 * (∑ j, ‖x j‖) / (n : ℝ)
      have hr0 : 0 ≤ r :=
        div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          n.cast_nonneg
      let b : Fin (k + 1) → C := fun j ↦ ι (x j)
      let g : ℕ → C := fun q ↦ if q = 0 then 1 else 0
      have hb_sum : ∑ j, ‖b j‖ = ∑ j, ‖x j‖ :=
        Finset.sum_congr rfl fun j _ ↦ norm_cstarEmbedCLM f hf _
      have hc_eq : ι (∑ j, x j) = ∑ j, b j := map_sum ι _ _
      have hnorm_eq : ‖invQuadChain x n (exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)) - 1‖ =
          ‖(∑' p, assocInvSeriesAux b n (∑ j, b j) p) - ∑ q ∈ Finset.range 2, g q‖ := by
        rw [← norm_cstarEmbedCLM f hf, map_sub, cstarEmbedCLM_invQuadChain_exp,
          cstarEmbedCLM_one, hc_eq, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [g, ↓reduceIte, Nat.one_ne_zero, add_zero]
        rfl
      have hsum_b : Summable fun p ↦ ‖assocInvSeriesAux b n (∑ j, b j) p‖ :=
        summable_norm_of_pos_majorant (C := 1) fun p hp ↦ by
          simpa only [one_mul] using norm_assocInvSeriesAux_le_of_pos b n (∑ j, b j) hp
      have hfg : ∀ q < 2, assocInvSeriesAux b n (∑ j, b j) q = g q := fun q hq ↦ by
        rw [assocInvSeriesAux_eq_ringExpTerm_of_le_one b n (∑ j, b j) (by omega), sub_self,
          smul_zero]
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> simp [g, ringExpTerm_one]
      have hle_b : ∀ p, 2 ≤ p → ‖assocInvSeriesAux b n (∑ j, b j) p‖ ≤ r ^ p / (p ! : ℝ) :=
        fun p hp ↦ by
          refine (norm_assocInvSeriesAux_le_of_pos b n (∑ j, b j)
            (lt_of_lt_of_le Nat.zero_lt_two hp)).trans ?_
          have hnn : 0 ≤ ((∑ j, ‖b j‖) + ‖∑ j, b j‖) / (n : ℝ) :=
            div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
              n.cast_nonneg
          have hle_r : ((∑ j, ‖b j‖) + ‖∑ j, b j‖) / (n : ℝ) ≤ r := by
            dsimp only [r]; rw [← hb_sum]
            refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
            linarith [norm_sum_le Finset.univ b]
          gcongr
      have htail := norm_tsum_sub_sum_range_le_of_ge hsum_b hle_b
        (Real.summable_pow_div_factorial r) hfg
      have htsum_r : (∑' p, r ^ p / (p ! : ℝ)) = Real.exp r := by
        simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
          (Real.exp_sub_sum_range_eq_tsum r 0).symm
      have hsum_r : ∑ q ∈ Finset.range 2, r ^ q / (q ! : ℝ) = 1 + r := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
      rw [hnorm_eq]
      rw [htsum_r, hsum_r, sub_add_eq_sub_sub] at htail
      calc
        ‖(∑' p, assocInvSeriesAux b n (∑ j, b j) p) - ∑ q ∈ Finset.range 2, g q‖
            ≤ r ^ 2 / 2 * Real.exp r := htail.trans (Real.exp_sub_one_sub_le hr0)
        _ = 1 * (2 * (∑ j, ‖x j‖) ^ 2 / (n : ℝ) ^ 2 * Real.exp r) := by
              dsimp only [r]; rw [div_pow, mul_pow]; ring
    simpa only [mul_one] using
      norm_exp_sum_sub_symmTrotterProduct_le_of_invQuad_bound h1 hquad x hn hU

/-- Classical factor-free $O(1/n^2)$ symmetrized Suzuki error bound on any closed unital real
Jordan subalgebra `S` of `CStarAlgebra.selfAdjointSubalgebra C` for `0 < m` and `0 < n`. -/
theorem cstarSelfAdjoint_norm_exp_sum_sub_symmTrotterProduct_le_sq {C : Type*} [CStarAlgebra C]
    (S : CommJordan.ClosedJordanSubalgebra ℝ (CStarAlgebra.selfAdjointSubalgebra C))
    {m : ℕ} (hm : 0 < m) (x : Fin m → S) {n : ℕ} (hn : 0 < n) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      1 / (3 * (n : ℝ) ^ 2) * (∑ j, ‖x j‖) ^ 3 * Real.exp (∑ j, ‖x j‖) :=
  norm_exp_sum_sub_symmTrotterProduct_le_sq_of_isometry_cstar
    (_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom S)
    (_root_.CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom S) hm x hn

/-- Classical factor-free $O(1/n)$ symmetrized Suzuki error bound on any closed unital real Jordan
subalgebra `S` of `CStarAlgebra.selfAdjointSubalgebra C` for `0 < m` and `0 < n`. -/
theorem cstarSelfAdjoint_norm_exp_sum_sub_symmTrotterProduct_le {C : Type*} [CStarAlgebra C]
    (S : CommJordan.ClosedJordanSubalgebra ℝ (CStarAlgebra.selfAdjointSubalgebra C))
    {m : ℕ} (hm : 0 < m) (x : Fin m → S) {n : ℕ} (hn : 0 < n) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      2 / (n : ℝ) * (∑ j, ‖x j‖) ^ 2 *
        Real.exp (((n : ℝ) + 2) / (n : ℝ) * ∑ j, ‖x j‖) :=
  norm_exp_sum_sub_symmTrotterProduct_le_of_isometry_cstar
    (_root_.CommJordan.ClosedJordanSubalgebra.subtypeHom S)
    (_root_.CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom S) hm x hn

/-- Ambient specialization of the classical $O(1/n^2)$ symmetrized Suzuki error bound directly on
`CStarAlgebra.selfAdjointSubalgebra C` (covering $B(H)_{\mathrm{sa}}$ when `C = H →L[ℂ] H`) for
`0 < m` and `0 < n`. -/
theorem selfAdjointSubalgebra_norm_exp_sum_sub_symmTrotterProduct_le_sq
    {C : Type*} [CStarAlgebra C] {m : ℕ} (hm : 0 < m)
    (x : Fin m → CStarAlgebra.selfAdjointSubalgebra C) {n : ℕ} (hn : 0 < n) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      1 / (3 * (n : ℝ) ^ 2) * (∑ j, ‖x j‖) ^ 3 * Real.exp (∑ j, ‖x j‖) :=
  norm_exp_sum_sub_symmTrotterProduct_le_sq_of_isometry_cstar
    (JordanAlgHom.id ℝ _) isometry_id hm x hn

/-- Ambient specialization of the classical $O(1/n)$ symmetrized Suzuki error bound directly on
`CStarAlgebra.selfAdjointSubalgebra C` (covering $B(H)_{\mathrm{sa}}$ when `C = H →L[ℂ] H`) for
`0 < m` and `0 < n`. -/
theorem selfAdjointSubalgebra_norm_exp_sum_sub_symmTrotterProduct_le
    {C : Type*} [CStarAlgebra C] {m : ℕ} (hm : 0 < m)
    (x : Fin m → CStarAlgebra.selfAdjointSubalgebra C) {n : ℕ} (hn : 0 < n) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      2 / (n : ℝ) * (∑ j, ‖x j‖) ^ 2 *
        Real.exp (((n : ℝ) + 2) / (n : ℝ) * ∑ j, ‖x j‖) :=
  norm_exp_sum_sub_symmTrotterProduct_le_of_isometry_cstar
    (JordanAlgHom.id ℝ _) isometry_id hm x hn

end CStarSuzukiRemark

/-! ### 2. Non-Associative Pauli Operator Witness -/

section PauliWitness

/-- Joint non-associative witness on
`CStarAlgebra.selfAdjointSubalgebra (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))`
instantiating `CStarAlgebra.pauliX` and `CStarAlgebra.pauliZ` (`x * z * z ≠ x * (z * z)`) together
with all left-nested and symmetrized Suzuki error bounds, classical $C^*$ factor-free bounds, and
Lie–Trotter convergence limits. -/
theorem pauli_suzukiEstimates_witness :
    ∃ x z : CStarAlgebra.selfAdjointSubalgebra
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      NormSymAlg.ofNormSym x.1 = CStarAlgebra.pauliX ∧
      NormSymAlg.ofNormSym z.1 = CStarAlgebra.pauliZ ∧
      x * z * z ≠ x * (z * z) ∧
      (∀ {n : ℕ}, 0 < n →
        ‖exp ℝ (∑ j, ![x, z] j) - trotterProduct ℝ ![x, z] n‖ ≤
          1 / (3 * (n : ℝ) ^ 2) * (∑ j, ‖![x, z] j‖) ^ 3 * Real.exp (∑ j, ‖![x, z] j‖)) ∧
      Tendsto (fun n : ℕ ↦ trotterProduct ℝ ![x, z] n) atTop (𝓝 (exp ℝ (∑ j, ![x, z] j))) ∧
      Tendsto (fun n : ℕ ↦ unitalMulPow (exp ℝ ((n : ℝ)⁻¹ • x) * exp ℝ ((n : ℝ)⁻¹ • z)) n)
        atTop (𝓝 (exp ℝ (x + z))) ∧
      (∀ {n : ℕ}, 0 < n →
        ‖exp ℝ (∑ j, ![x, z] j) - symmTrotterProduct ℝ ![x, z] n‖ ≤
          ((3 : ℝ) ^ (2 - 1) + 1) / (6 * (n : ℝ) ^ 2) * (∑ j, ‖![x, z] j‖) ^ 3 *
            Real.exp (∑ j, ‖![x, z] j‖)) ∧
      (∀ {n : ℕ}, 0 < n →
        ‖exp ℝ (∑ j, ![x, z] j) - symmTrotterProduct ℝ ![x, z] n‖ ≤
          2 * (3 : ℝ) ^ 2 / (n : ℝ) * (∑ j, ‖![x, z] j‖) ^ 2 *
            Real.exp (((n : ℝ) + 2) / (n : ℝ) * ∑ j, ‖![x, z] j‖)) ∧
      (∀ {n : ℕ}, 0 < n →
        ‖exp ℝ (∑ j, ![x, z] j) - symmTrotterProduct ℝ ![x, z] n‖ ≤
          1 / (3 * (n : ℝ) ^ 2) * (∑ j, ‖![x, z] j‖) ^ 3 * Real.exp (∑ j, ‖![x, z] j‖)) ∧
      (∀ {n : ℕ}, 0 < n →
        ‖exp ℝ (∑ j, ![x, z] j) - symmTrotterProduct ℝ ![x, z] n‖ ≤
          2 / (n : ℝ) * (∑ j, ‖![x, z] j‖) ^ 2 *
            Real.exp (((n : ℝ) + 2) / (n : ℝ) * ∑ j, ‖![x, z] j‖)) ∧
      Tendsto (fun n : ℕ ↦ symmTrotterProduct ℝ ![x, z] n) atTop
        (𝓝 (exp ℝ (∑ j, ![x, z] j))) := by
  obtain ⟨x, z, hx, hz, hnassoc, _, _⟩ := CStarAlgebra.pauli_lieTrotter_witness
  refine ⟨x, z, hx, hz, hnassoc,
    fun hn ↦ jbAlgebra_norm_exp_sum_sub_trotterProduct_le ![x, z] hn,
    jbAlgebra_tendsto_trotterProduct ![x, z],
    jbAlgebra_tendsto_trotterProduct_two x z,
    fun hn ↦ jbAlgebra_norm_exp_sum_sub_symmTrotterProduct_le_sq Nat.zero_lt_two ![x, z] hn,
    fun hn ↦ jbAlgebra_norm_exp_sum_sub_symmTrotterProduct_le Nat.zero_lt_two ![x, z] hn,
    fun hn ↦ selfAdjointSubalgebra_norm_exp_sum_sub_symmTrotterProduct_le_sq
      Nat.zero_lt_two ![x, z] hn,
    fun hn ↦ selfAdjointSubalgebra_norm_exp_sum_sub_symmTrotterProduct_le
      Nat.zero_lt_two ![x, z] hn,
    jbAlgebra_tendsto_symmTrotterProduct ![x, z]⟩

end PauliWitness

end Papers.arxiv_2306_13168

end
