/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhua Wang, "Suzuki Type Estimates for
   Exponentiated Sums and Generalized Lie-Trotter Formulas in Banach Algebras", arXiv:2306.13791
   (v4), https://arxiv.org/abs/2306.13791. Original paper copyright (c) 2023 Zhenhua Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13791.JordanProduct

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Suzuki-Type Error Estimate and Generalized Lie–Trotter Formula via Jordan Products

Proves the $O(1/n^2)$ Suzuki-type error bound in a unital Banach algebra $\mathcal{A}$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ comparing $\exp(\sum_{j=1}^m A_j)$ with the $n$-th
power $g_n(\{A_j\})$ of the left-iterated Jordan product of $\exp(A_j / n)$, together with the
quadratic Taylor remainder bounds for $\exp(X)$ and for the left-iterated Jordan product of
exponentials, and the resulting generalized Lie–Trotter product formulas for $m$ elements and for
two elements. All declarations hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_13791.norm_leftJordanIter_exp_le`
* `Papers.arxiv_2306_13791.norm_leftJordanIter_exp_sub_one_le`
* `Papers.arxiv_2306_13791.norm_exp_sub_quadratic_le`
* `Papers.arxiv_2306_13791.norm_leftJordanIter_exp_sub_quadratic_le`
* `Papers.arxiv_2306_13791.tsuzuki_jordan_estimate`
* `Papers.arxiv_2306_13791.tendsto_suzukiJordanApprox`
* `Papers.arxiv_2306_13791.tendsto_suzukiJordanApprox_two`

## Source correspondence

* `arXiv:2306.13791v4`, Section 2:
  - Proof of Theorem 2.1 — `norm_leftJordanIter_exp_le`,
    `norm_leftJordanIter_exp_sub_one_le`, `norm_exp_sub_quadratic_le`,
    `norm_leftJordanIter_exp_sub_quadratic_le`
  - Theorem 2.1 — `tsuzuki_jordan_estimate`
  - Corollary 2.2 — `tendsto_suzukiJordanApprox`, `tendsto_suzukiJordanApprox_two`
-/

public section

noncomputable section

open PaperLib (NormSymAlg)

namespace Papers.arxiv_2306_13791

private theorem toNormSym_sum_eq (𝕜 : Type*) {𝔸 : Type*} [Semiring 𝕜] [AddCommGroup 𝔸]
    [Module 𝕜 𝔸] {m : ℕ} (X : Fin m → 𝔸) :
    NormSymAlg.toNormSym 𝕜 (∑ j, X j) = ∑ j, NormSymAlg.toNormSym 𝕜 (X j) := by
  simpa only [NormSymAlg.linearEquiv_apply] using map_sum (NormSymAlg.linearEquiv 𝕜) X Finset.univ

private theorem ofNormSym_expPartialSum_two {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸]
    [CompleteSpace 𝔸] [NormedAlgebra 𝕜 𝔸] (X : 𝔸) :
    NormSymAlg.ofNormSym (JordanBanach.expPartialSum 𝕜 2 (NormSymAlg.toNormSym 𝕜 X)) =
      1 + X + (2 : 𝕜)⁻¹ • X ^ 2 := by
  rw [JordanBanach.expPartialSum_two, NormSymAlg.ofNormSym_add, NormSymAlg.ofNormSym_add,
    NormSymAlg.ofNormSym_one, NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_smul,
    NormSymAlg.ofNormSym_mul_self, NormSymAlg.ofNormSym_toNormSym, sq]

/-- Norm bound `‖leftJordanIter 𝕜 (fun j ↦ exp (X j))‖ ≤ Real.exp (∑ j, ‖X j‖)` for the
left-iterated Jordan product of exponentials in a Banach algebra with `‖(1 : 𝔸)‖ ≤ 1`. -/
theorem norm_leftJordanIter_exp_le {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [CompleteSpace 𝔸]
    [NormedAlgebra 𝕜 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) {m : ℕ} (X : Fin m → 𝔸) :
    ‖leftJordanIter 𝕜 (fun j ↦ NormedSpace.exp (X j))‖ ≤ Real.exp (∑ j, ‖X j‖) := by
  have h1' : ‖(1 : NormSymAlg 𝕜 𝔸)‖ ≤ 1 := by
    rwa [← NormSymAlg.norm_ofNormSym, NormSymAlg.ofNormSym_one]
  refine (norm_leftJordanIter_le 𝕜 h1 _).trans ?_
  calc
    ∏ j, ‖NormedSpace.exp (X j)‖ ≤ ∏ j, Real.exp ‖X j‖ := by
      gcongr with j
      rw [← ofNormSym_jordanBanach_exp 𝕜 (X j), NormSymAlg.norm_ofNormSym]
      simpa only [NormSymAlg.norm_toNormSym] using
        JordanBanach.norm_exp_le_of_norm_one_le 𝕜 h1' (NormSymAlg.toNormSym 𝕜 (X j))
    _ = Real.exp (∑ j, ‖X j‖) := (Real.exp_sum Finset.univ fun j ↦ ‖X j‖).symm

/-- Unit-norm-free deviation bound
`‖leftJordanIter 𝕜 (fun j ↦ exp (X j)) - 1‖ ≤ Real.exp (∑ j, ‖X j‖) - 1`. -/
theorem norm_leftJordanIter_exp_sub_one_le {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸]
    [CompleteSpace 𝔸] [NormedAlgebra 𝕜 𝔸] {m : ℕ} (X : Fin m → 𝔸) :
    ‖leftJordanIter 𝕜 (fun j ↦ NormedSpace.exp (X j)) - 1‖ ≤
      Real.exp (∑ j, ‖X j‖) - 1 := by
  set x : Fin m → NormSymAlg 𝕜 𝔸 := fun j ↦ NormSymAlg.toNormSym 𝕜 (X j)
  have hexp :
      (fun j ↦ NormSymAlg.toNormSym 𝕜 (NormedSpace.exp (X j))) =
        (fun j ↦ JordanBanach.exp 𝕜 (x j)) := by
    ext j
    rw [← ofNormSym_jordanBanach_exp 𝕜 (X j), NormSymAlg.toNormSym_ofNormSym]
  have hdiff :
      leftJordanIter 𝕜 (fun j ↦ NormedSpace.exp (X j)) - 1 =
        NormSymAlg.ofNormSym
          ((∑' p : ℕ, JordanBanach.leftJordanExpSeries 𝕜 x p) -
            ∑ k ∈ Finset.range 1, (1 : NormSymAlg 𝕜 𝔸)) := by
    rw [leftJordanIter_eq_ofNormSym 𝕜, hexp, JordanBanach.tsum_leftJordanExpSeries,
      Finset.sum_range_one, NormSymAlg.ofNormSym_sub, NormSymAlg.ofNormSym_one]
  rw [hdiff, NormSymAlg.norm_ofNormSym]
  set s : ℝ := ∑ j, ‖X j‖
  have hs : ∀ j, ‖x j‖ = ‖X j‖ := fun j ↦ NormSymAlg.norm_toNormSym (X j)
  have hsum_norm : (∑ j, ‖x j‖) = s := by simp only [hs, s]
  have hbound := JordanBanach.norm_tsum_sub_sum_range_le_of_ge
    (f := JordanBanach.leftJordanExpSeries 𝕜 x)
    (g := fun _ ↦ (1 : NormSymAlg 𝕜 𝔸))
    (α := fun p ↦ s ^ p / (p.factorial : ℝ))
    (N := 1)
    (JordanBanach.summable_norm_leftJordanExpSeries 𝕜 x)
    (fun p hp ↦ by
      rw [← hsum_norm]
      exact JordanBanach.norm_leftJordanExpSeries_le_of_pos 𝕜 x hp)
    (Real.summable_pow_div_factorial s)
    (fun k hk ↦ by
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      exact JordanBanach.leftJordanExpSeries_zero 𝕜 x)
  refine hbound.trans_eq ?_
  have hsplit := (Real.summable_pow_div_factorial s).sum_add_tsum_nat_add 1
  rw [sub_eq_iff_eq_add'.mpr hsplit.symm]
  simp only [add_comm _ 1]
  rw [← Real.exp_sub_sum_range_eq_tsum s 1, Finset.sum_range_one]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]

/-- Cubic Taylor remainder estimate
`‖exp X - (1 + X + (2 : 𝕜)⁻¹ • X ^ 2)‖ ≤ ‖X‖ ^ 3 / 6 * Real.exp ‖X‖`
for the exponential in a Banach algebra over `𝕜`. -/
theorem norm_exp_sub_quadratic_le {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [CompleteSpace 𝔸]
    [NormedAlgebra 𝕜 𝔸] (X : 𝔸) :
    ‖NormedSpace.exp X - (1 + X + (2 : 𝕜)⁻¹ • X ^ 2)‖ ≤ ‖X‖ ^ 3 / 6 * Real.exp ‖X‖ := by
  set x : NormSymAlg 𝕜 𝔸 := NormSymAlg.toNormSym 𝕜 X
  have htail_eq :
      NormedSpace.exp X - (1 + X + (2 : 𝕜)⁻¹ • X ^ 2) =
        NormSymAlg.ofNormSym (JordanBanach.expTail 𝕜 2 x) := by
    rw [JordanBanach.expTail_def, NormSymAlg.ofNormSym_sub, ofNormSym_jordanBanach_exp,
      ofNormSym_expPartialSum_two]
  rw [htail_eq, NormSymAlg.norm_ofNormSym]
  have ht := JordanBanach.norm_expTail_le 𝕜 2 x
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at ht
  simp only [x, NormSymAlg.norm_toNormSym, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat, sub_add_eq_sub_sub] at ht
  exact ht.trans (Real.exp_sub_quadratic_le (norm_nonneg X))

/-- Cubic Taylor remainder estimate for the left-iterated Jordan product of exponentials against
the quadratic polynomial `1 + (∑ j, X j) + (2 : 𝕜)⁻¹ • (∑ j, X j) ^ 2`. -/
theorem norm_leftJordanIter_exp_sub_quadratic_le {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸]
    [CompleteSpace 𝔸] [NormedAlgebra 𝕜 𝔸] {m : ℕ} (X : Fin m → 𝔸) :
    ‖leftJordanIter 𝕜 (fun j ↦ NormedSpace.exp (X j)) -
        (1 + (∑ j, X j) + (2 : 𝕜)⁻¹ • (∑ j, X j) ^ 2)‖ ≤
      (∑ j, ‖X j‖) ^ 3 / 6 * Real.exp (∑ j, ‖X j‖) := by
  set x : Fin m → NormSymAlg 𝕜 𝔸 := fun j ↦ NormSymAlg.toNormSym 𝕜 (X j)
  have hexp :
      (fun j ↦ NormSymAlg.toNormSym 𝕜 (NormedSpace.exp (X j))) =
        (fun j ↦ JordanBanach.exp 𝕜 (x j)) := by
    ext j
    rw [← ofNormSym_jordanBanach_exp 𝕜 (X j), NormSymAlg.toNormSym_ofNormSym]
  have hdiff :
      leftJordanIter 𝕜 (fun j ↦ NormedSpace.exp (X j)) -
          (1 + (∑ j, X j) + (2 : 𝕜)⁻¹ • (∑ j, X j) ^ 2) =
        NormSymAlg.ofNormSym
          (JordanBanach.leftJordanProd (fun j ↦ JordanBanach.exp 𝕜 (x j)) -
            JordanBanach.expPartialSum 𝕜 2 (∑ j, x j)) := by
    rw [leftJordanIter_eq_ofNormSym 𝕜, hexp, NormSymAlg.ofNormSym_sub, ← toNormSym_sum_eq 𝕜 X,
      ofNormSym_expPartialSum_two]
  rw [hdiff, NormSymAlg.norm_ofNormSym]
  simpa only [x, NormSymAlg.norm_toNormSym] using
    JordanBanach.norm_leftJordanProd_exp_sub_expPartialSum_le (𝕜 := 𝕜) x

/-- Suzuki-type `O(1 / n ^ 2)` error estimate between `exp (∑ j, A j)` and the `n`-th power
`suzukiJordanApprox 𝕜 n A` of the left-iterated Jordan product of `exp ((n : 𝕜)⁻¹ • A j)`. -/
theorem tsuzuki_jordan_estimate {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [CompleteSpace 𝔸]
    [NormedAlgebra 𝕜 𝔸] {m : ℕ} (A : Fin m → 𝔸) {n : ℕ} (hn : 0 < n) :
    ‖NormedSpace.exp (∑ j, A j) - suzukiJordanApprox 𝕜 n A‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * (∑ j, ‖A j‖) ^ 3 * Real.exp (∑ j, ‖A j‖) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set X : Fin m → 𝔸 := fun j ↦ (n : 𝕜)⁻¹ • A j
  set S : ℝ := ∑ j, ‖A j‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ norm_nonneg (A j)
  set C : 𝔸 := NormedSpace.exp (∑ j, X j)
  set D : 𝔸 := leftJordanIter 𝕜 (fun j ↦ NormedSpace.exp (X j))
  set F : 𝔸 := 1 + (∑ j, X j) + (2 : 𝕜)⁻¹ • (∑ j, X j) ^ 2
  have hsum_norm_X : (∑ j, ‖X j‖) = S / (n : ℝ) := by
    simp only [X, norm_smul, norm_inv, RCLike.norm_natCast, ← Finset.mul_sum, S]
    ring
  have hnorm_sum_X : ‖∑ j, X j‖ ≤ S / (n : ℝ) :=
    (norm_sum_le Finset.univ X).trans_eq hsum_norm_X
  have hCn : C ^ n = NormedSpace.exp (∑ j, A j) := by
    rw [exp_pow_nat_smul 𝕜 (∑ j, X j) n]
    congr 1
    simp only [X, Finset.smul_sum, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  have hDn : suzukiJordanApprox 𝕜 n A = D ^ n := suzukiJordanApprox_def 𝕜 n A
  set r : ℝ := Real.exp (S / (n : ℝ)) - 1
  have hr : 0 ≤ r := sub_nonneg.mpr (Real.one_le_exp (div_nonneg hS_nonneg hn_pos.le))
  have h1r : 1 + r = Real.exp (S / (n : ℝ)) := add_sub_cancel 1 _
  have hC_sub : ‖C - 1‖ ≤ r :=
    (norm_exp_sub_one_le 𝕜 (∑ j, X j)).trans
      (sub_le_sub_right (Real.exp_le_exp.mpr hnorm_sum_X) 1)
  have hD_sub : ‖D - 1‖ ≤ r :=
    (norm_leftJordanIter_exp_sub_one_le X).trans_eq (by rw [hsum_norm_X])
  have hCF : ‖C - F‖ ≤ (S / (n : ℝ)) ^ 3 / 6 * Real.exp (S / (n : ℝ)) := by
    refine (norm_exp_sub_quadratic_le (∑ j, X j)).trans ?_
    gcongr
  have hDF : ‖D - F‖ ≤ (S / (n : ℝ)) ^ 3 / 6 * Real.exp (S / (n : ℝ)) :=
    (norm_leftJordanIter_exp_sub_quadratic_le X).trans_eq (by rw [hsum_norm_X])
  have hCD : ‖C - D‖ ≤ (S / (n : ℝ)) ^ 3 / 3 * Real.exp (S / (n : ℝ)) := by
    calc
      ‖C - D‖ = ‖(C - F) - (D - F)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖C - F‖ + ‖D - F‖ := norm_sub_le _ _
      _ ≤ (S / (n : ℝ)) ^ 3 / 6 * Real.exp (S / (n : ℝ)) +
            (S / (n : ℝ)) ^ 3 / 6 * Real.exp (S / (n : ℝ)) := add_le_add hCF hDF
      _ = (S / (n : ℝ)) ^ 3 / 3 * Real.exp (S / (n : ℝ)) := by ring
  rw [← hCn, hDn]
  refine (norm_pow_sub_pow_le_of_sub_one_le hr hC_sub hD_sub hn).trans ?_
  have hexp_pow :
      Real.exp (S / (n : ℝ)) * (Real.exp (S / (n : ℝ))) ^ (n - 1) = Real.exp S := by
    rw [← pow_succ' _ (n - 1), Nat.sub_add_cancel hn, ← Real.exp_nat_mul,
      mul_div_cancel₀ S hn_pos.ne']
  calc
    (n : ℝ) * ‖C - D‖ * (1 + r) ^ (n - 1)
      ≤ (n : ℝ) * ((S / (n : ℝ)) ^ 3 / 3 * Real.exp (S / (n : ℝ))) *
          (Real.exp (S / (n : ℝ))) ^ (n - 1) := by
        rw [h1r]
        gcongr
    _ = ((n : ℝ) * ((S / (n : ℝ)) ^ 3 / 3)) *
          (Real.exp (S / (n : ℝ)) * (Real.exp (S / (n : ℝ))) ^ (n - 1)) := by ring
    _ = (1 / (3 * (n : ℝ) ^ 2)) * S ^ 3 * Real.exp S := by
        rw [hexp_pow]
        have hn_ne_real : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp

/-- Generalized Lie–Trotter product formula for `suzukiJordanApprox` deduced directly from the
`O(1 / n ^ 2)` bound `tsuzuki_jordan_estimate`. -/
theorem tendsto_suzukiJordanApprox {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [CompleteSpace 𝔸]
    [NormedAlgebra 𝕜 𝔸] {m : ℕ} (A : Fin m → 𝔸) :
    Filter.Tendsto (fun n : ℕ ↦ suzukiJordanApprox 𝕜 n A)
      Filter.atTop (nhds (NormedSpace.exp (∑ j, A j))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := (3 : ℝ)⁻¹ * (∑ j, ‖A j‖) ^ 3 * Real.exp (∑ j, ‖A j‖)
  have hzero :
      Filter.Tendsto (fun n : ℕ ↦ (C / (n : ℝ)) * ((1 : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat C).mul
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [norm_sub_rev]
  refine (tsuzuki_jordan_estimate A hn).trans_eq ?_
  dsimp only [C]
  ring

/-- Symmetrized two-element Jordan Lie–Trotter product formula
`lim_{n → ∞} ((1/2) (exp(A/n) exp(B/n) + exp(B/n) exp(A/n)))^n = exp(A + B)`. -/
theorem tendsto_suzukiJordanApprox_two {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸]
    [CompleteSpace 𝔸] [NormedAlgebra 𝕜 𝔸] (A B : 𝔸) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((2 : 𝕜)⁻¹ •
          (NormedSpace.exp ((n : 𝕜)⁻¹ • A) * NormedSpace.exp ((n : 𝕜)⁻¹ • B) +
           NormedSpace.exp ((n : 𝕜)⁻¹ • B) * NormedSpace.exp ((n : 𝕜)⁻¹ • A))) ^ n)
      Filter.atTop (nhds (NormedSpace.exp (A + B))) := by
  simpa only [suzukiJordanApprox_def, leftJordanIter_two, jordanProd_def, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    tendsto_suzukiJordanApprox (𝕜 := 𝕜) ![A, B]

end Papers.arxiv_2306_13791
end
