module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards, "Complete
   Asymptotic Expansions and the High-Dimensional Bingham Distributions", arXiv:2303.10290,
   https://arxiv.org/abs/2303.10290v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2303_10290.Defs
public import Papers.arxiv_2303_10290.MatrixGradient
public import Papers.arxiv_2303_10290.PochhammerBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2303_10290.GeneratingFunctions
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Frobenius Norm and Asymptotic Tail Bounds for $\nabla R_m(\Sigma)$

Termwise Frobenius norm bounds for the zonal polynomial gradient expansion of $\nabla
\Psi_d(\Sigma)$
and summability, finite-$d$ tail estimates, and $O(d^{-[1+(m-1)(1-r)]/2})$ asymptotics for the
gradient remainder series $\nabla R_m(\Sigma)$ under standard Lean axioms.

## Main declarations

- `zonalPolyGradOnePart_one_term_frobNorm` and `zonalPolyGradOnePart_frobNorm_le`: Frobenius norm
  bounds for the $k$-th term of $\nabla \Psi_d(\Sigma)$.
- `binghamGradTailRemainder_summable`, `binghamGradTailRemainder_frobNorm_le`, and
  `binghamGradTailRemainder_isBigO`: Proposition `prop_termwise_diff`.

## Source correspondence

- `main.tex` (`arXiv:2303.10290` v1), Section 3 and Appendix A.2:
  `\label{prop_termwise_diff}` and `\label{eq_deriv_Rm_bound}`.

## Formalization notes

None in this module.
-/

public section

open Filter Asymptotics
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_10290

/-! ### Frobenius Norm Bounds for $\nabla C_{(k)}(\Sigma)$ and $\nabla R_m(\Sigma)$ -/

private lemma frobenius_norm_one (d : ℕ) :
    ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = Real.sqrt (d : ℝ) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  simp [Matrix.one_apply]

private lemma symm_trace_pow_eq_sum_eigenvalues' {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) (m : ℕ) :
    (S ^ m).trace = ∑ i : Fin d, (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues i ^ m := by
  have hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal hH.eigenvalues
  have hspec : S = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hpow : S ^ m = U * (D ^ m) * star U := by
    induction m with
    | zero => simp [U]
    | succ k ih =>
      calc
        S ^ (k + 1) = S ^ k * S := pow_succ S k
        _ = (U * (D ^ k) * star U) * (U * D * star U) := by rw [ih, hspec]
        _ = U * (D ^ k * (star U * U) * D) * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ (k + 1)) * star U := by rw [hU, Matrix.mul_one, pow_succ]
  rw [hpow, Matrix.trace_mul_cycle, hU]
  simp [D, Matrix.diagonal_pow, Matrix.trace_diagonal]

private lemma symm_trace_prod_bound_general {d k : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (hk : 1 ≤ k) (e : Fin k → ℕ) :
    ∏ j : Fin k, |(S ^ (j.val + 1)).trace| ^ e j ≤
      (d : ℝ) ^ ((e ⟨0, by omega⟩ : ℝ) / 2) *
        ‖S‖ ^ (∑ j : Fin k, (j.val + 1) * e j) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let lam : Fin d → ℝ := (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues
  have hS2 : ‖S‖ ^ 2 = ∑ i : Fin d, |lam i| ^ 2 := by
    rw [frobNorm_sq_eq_trace_sq hS, ← sq, symm_trace_pow_eq_sum_eigenvalues' hS 2]
    simp [lam, sq_abs]
  have hterm : ∀ j : Fin k,
      |(S ^ (j.val + 1)).trace| ^ e j ≤
        (d : ℝ) ^ (if j.val + 1 = 1 then (e j : ℝ) / 2 else 0) *
          ‖S‖ ^ ((j.val + 1) * e j) := by
    intro j
    have habs : |(S ^ (j.val + 1)).trace| ≤ ∑ i : Fin d, |lam i| ^ (j.val + 1) := by
      rw [symm_trace_pow_eq_sum_eigenvalues' hS (j.val + 1)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ abs_pow (lam i) (j.val + 1))
    calc
      |(S ^ (j.val + 1)).trace| ^ e j
          ≤ (∑ i : Fin d, |lam i| ^ (j.val + 1)) ^ e j :=
        pow_le_pow_left₀ (abs_nonneg _) habs _
      _ ≤ (d : ℝ) ^ (if j.val + 1 = 1 then (e j : ℝ) / 2 else 0) *
            (∑ i : Fin d, |lam i| ^ 2) ^ ((((j.val + 1) * e j : ℕ) : ℝ) / 2) :=
        reznick_power_sum_ratio_le d lam (by omega) (e j)
      _ = (d : ℝ) ^ (if j.val + 1 = 1 then (e j : ℝ) / 2 else 0) *
            ‖S‖ ^ ((j.val + 1) * e j) := by
        congr 1
        rw [← hS2, ← Real.rpow_natCast ‖S‖ 2, ← Real.rpow_mul (norm_nonneg S)]
        have h2 : ((2 : ℕ) : ℝ) = 2 := rfl
        rw [h2, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  calc
    ∏ j : Fin k, |(S ^ (j.val + 1)).trace| ^ e j
        ≤ ∏ j : Fin k,
            ((d : ℝ) ^ (if j.val + 1 = 1 then (e j : ℝ) / 2 else 0) *
              ‖S‖ ^ ((j.val + 1) * e j)) := by
      gcongr with j _
      exact hterm j
    _ = (∏ j : Fin k, (d : ℝ) ^ (if j.val + 1 = 1 then (e j : ℝ) / 2 else 0)) *
          (∏ j : Fin k, ‖S‖ ^ ((j.val + 1) * e j)) :=
      Finset.prod_mul_distrib
    _ = (d : ℝ) ^ ((e ⟨0, by omega⟩ : ℝ) / 2) *
          ‖S‖ ^ (∑ j : Fin k, (j.val + 1) * e j) := by
      congr 1
      · rw [← Real.rpow_sum_of_pos hd_pos]
        congr 1
        have hsum :
            (∑ j : Fin k, if j.val + 1 = 1 then (e j : ℝ) / 2 else 0) =
              ∑ j : Fin k, if j = ⟨0, by omega⟩ then (e j : ℝ) / 2 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj0 : j = ⟨0, by omega⟩
          · simp [hj0]
          · have hj_val : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            simp [hj0, hj_val]
        rw [hsum, Finset.sum_ite_eq']
        simp
      · rw [Finset.prod_pow_eq_pow_sum]

private lemma abs_trace_le_sqrt_dim_mul_frobNorm {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    |S.trace| ≤ Real.sqrt (d : ℝ) * ‖S‖ := by
  have h := symm_trace_prod_bound_general hd hS le_rfl (fun _ : Fin 1 ↦ 1)
  simp only [Fin.prod_univ_one, Fin.val_zero, zero_add, pow_one, Nat.cast_one, Fin.sum_univ_one,
    mul_one] at h
  rwa [Real.sqrt_eq_rpow]

/-- Exact Frobenius norm of the $k = 1$ term in $\nabla \Psi_d(\Sigma)$:
$\big\|\frac{(1/2)_1}{(d/2)_1} \frac{\nabla C_{(1)}(S)}{1!}\big\|_F = d^{-1/2}$. -/
theorem zonalPolyGradOnePart_one_term_frobNorm {d : ℕ} (hd : 1 ≤ d)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    ‖((risingFactorial (1 / 2) 1 / risingFactorial ((d : ℝ) / 2) 1) / (Nat.factorial 1 : ℝ)) •
        zonalPolyGradOnePart 1 S‖ =
      (d : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [zonalPolyGradOnePart_one, risingFactorial_one, risingFactorial_one, Nat.factorial_one,
    Nat.cast_one, div_one, norm_smul, frobenius_norm_one, Real.norm_of_nonneg (by positivity)]
  have h1 : ((1 / 2 : ℝ) / ((d : ℝ) / 2)) = (d : ℝ)⁻¹ := by
    field_simp [hd_pos.ne']
  rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hd_pos]
  norm_num

/-- Key Frobenius norm bound for the $k$-th term ($k \ge 2$) of $\nabla \Psi_d(\Sigma)$
(`main.tex`, Section A.2):
$\big\|\frac{(1/2)_k}{(d/2)_k} \frac{\nabla C_{(k)}(S)}{k!}\big\|_F \le
\frac{(d^{1/2}/2)_k}{(d/2)_k} \frac{\|S\|_F^{k-1}}{(k-1)!}$. -/
theorem zonalPolyGradOnePart_frobNorm_le {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    ‖((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
        zonalPolyGradOnePart k S‖ ≤
      (risingFactorial (Real.sqrt (d : ℝ) / 2) k / risingFactorial ((d : ℝ) / 2) k) *
        (‖S‖ ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hk1 : 1 ≤ k := by omega
  have hrf_half_ne : risingFactorial (1 / 2) k ≠ 0 :=
    (risingFactorial_pos (by norm_num) k).ne'
  have hrf_d_pos : 0 < risingFactorial ((d : ℝ) / 2) k :=
    risingFactorial_pos (by positivity) k
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [zonalPolyGradOnePart_def, smul_smul]
  have hpref_eq :
      ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) *
        ((k.factorial : ℝ) / risingFactorial (1 / 2) k) =
      (risingFactorial ((d : ℝ) / 2) k)⁻¹ := by
    field_simp [hrf_half_ne, hrf_d_pos.ne', hkf_ne]
  rw [hpref_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrf_d_pos.le)]
  let idx₀ : Fin k → Fin (k + 1) :=
    fun j ↦ if j.val = 0 then ⟨k, Nat.lt_succ_self k⟩ else ⟨0, Nat.zero_lt_succ k⟩
  have hidx₀_mem : idx₀ ∈ partitionIndexSet k := by
    rw [mem_partitionIndexSet]
    have heq : (∑ j : Fin k, (j.val + 1) * (idx₀ j).val) =
        ∑ j : Fin k, if j = ⟨0, hk1⟩ then k else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj0 : j = ⟨0, hk1⟩
      · simp [idx₀, hj0]
      · have hj_val : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        simp [idx₀, hj0, hj_val]
    rw [heq, Finset.sum_ite_eq']
    simp
  let termIdx : (Fin k → Fin (k + 1)) → Matrix (Fin d) (Fin d) ℝ := fun idx ↦
    ∑ l : Fin k,
      ((((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ) /
        (((idx l).val.factorial : ℝ) *
          (2 * ((l.val + 1 : ℕ) : ℝ)) ^ (idx l).val)) *
        (∏ j ∈ Finset.univ.erase l,
          ((S ^ (j.val + 1)).trace ^ (idx j).val) /
            (((idx j).val.factorial : ℝ) *
              (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
        ((S ^ (l.val + 1)).trace ^ ((idx l).val - 1))) •
      (S ^ l.val)
  have hsum_split : ∑ idx ∈ partitionIndexSet k, termIdx idx =
      termIdx idx₀ + ∑ idx ∈ (partitionIndexSet k).erase idx₀, termIdx idx :=
    (Finset.add_sum_erase (partitionIndexSet k) termIdx hidx₀_mem).symm
  have hterm₀ : termIdx idx₀ =
      (S.trace ^ (k - 1) / (((k - 1).factorial : ℝ) * (2 : ℝ) ^ k)) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
    dsimp only [termIdx]
    rw [Finset.sum_eq_single ⟨0, hk1⟩]
    · have hprod1 : (∏ j ∈ Finset.univ.erase (⟨0, hk1⟩ : Fin k),
          ((S ^ (j.val + 1)).trace ^ (idx₀ j).val) /
            (((idx₀ j).val.factorial : ℝ) *
              (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx₀ j).val)) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hj_ne : j ≠ ⟨0, hk1⟩ := (Finset.mem_erase.mp hj).1
        have hj_val : j.val ≠ 0 := fun h ↦ hj_ne (Fin.ext h)
        simp [idx₀, hj_val]
      simp only [idx₀, ↓reduceIte, zero_add, Nat.cast_one, one_mul, pow_one,
        pow_zero, hprod1, mul_one]
      congr 1
      have hkf : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkm1_ne : ((k - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
      rw [hkf]
      field_simp [hk_ne, hkm1_ne]
    · intro l _ hl
      have hl_val : l.val ≠ 0 := fun h ↦ hl (Fin.ext h)
      simp [idx₀, hl_val]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hterm₀_norm :
      ‖termIdx idx₀‖ ≤ ((Real.sqrt (d : ℝ) / 2) ^ k / ((k - 1).factorial : ℝ)) *
        ‖S‖ ^ (k - 1) := by
    have hden0_pos : 0 < (((k - 1).factorial : ℝ) * (2 : ℝ) ^ k) := by positivity
    rw [hterm₀, norm_smul, frobenius_norm_one, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos hden0_pos]
    have htr : |S.trace| ^ (k - 1) ≤ (Real.sqrt (d : ℝ) * ‖S‖) ^ (k - 1) :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_trace_le_sqrt_dim_mul_frobNorm hd hS) (k - 1)
    calc
      (|S.trace| ^ (k - 1) / (((k - 1).factorial : ℝ) * (2 : ℝ) ^ k)) * Real.sqrt (d : ℝ)
          ≤ ((Real.sqrt (d : ℝ) * ‖S‖) ^ (k - 1) /
              (((k - 1).factorial : ℝ) * (2 : ℝ) ^ k)) * Real.sqrt (d : ℝ) := by
            gcongr
      _ = ((Real.sqrt (d : ℝ) / 2) ^ k / ((k - 1).factorial : ℝ)) * ‖S‖ ^ (k - 1) := by
            rw [mul_pow, div_pow]
            have hpow_sqrt : Real.sqrt (d : ℝ) ^ (k - 1) * Real.sqrt (d : ℝ) =
                Real.sqrt (d : ℝ) ^ k := by
              conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            have hkm1_ne : ((k - 1).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
            calc
              (Real.sqrt (d : ℝ) ^ (k - 1) * ‖S‖ ^ (k - 1) /
                  (((k - 1).factorial : ℝ) * (2 : ℝ) ^ k)) * Real.sqrt (d : ℝ)
                  = ((Real.sqrt (d : ℝ) ^ (k - 1) * Real.sqrt (d : ℝ)) / (2 : ℝ) ^ k /
                      ((k - 1).factorial : ℝ)) * ‖S‖ ^ (k - 1) := by
                    field_simp [hkm1_ne]
              _ = ((Real.sqrt (d : ℝ) ^ k / (2 : ℝ) ^ k) / ((k - 1).factorial : ℝ)) *
                    ‖S‖ ^ (k - 1) := by
                    rw [hpow_sqrt]
  have hrem_term_norm : ∀ idx ∈ (partitionIndexSet k).erase idx₀,
      ‖termIdx idx‖ ≤
        (k : ℝ) * (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) *
          (∏ j : Fin k,
            1 / (((idx j).val.factorial : ℝ) *
              (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
          ‖S‖ ^ (k - 1) := by
    intro idx hidx_erase
    have hidx : ∑ j : Fin k, (j.val + 1) * (idx j).val = k :=
      mem_partitionIndexSet.mp (Finset.mem_of_mem_erase hidx_erase)
    dsimp only [termIdx]
    refine (norm_sum_le _ _).trans ?_
    have hinner : ∀ l : Fin k,
        ‖((((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ) /
            (((idx l).val.factorial : ℝ) *
              (2 * ((l.val + 1 : ℕ) : ℝ)) ^ (idx l).val)) *
          (∏ j ∈ Finset.univ.erase l,
            ((S ^ (j.val + 1)).trace ^ (idx j).val) /
              (((idx j).val.factorial : ℝ) *
                (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
          ((S ^ (l.val + 1)).trace ^ ((idx l).val - 1))) •
          (S ^ l.val)‖ ≤
        (((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ)) *
          (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) *
          (∏ j : Fin k,
            1 / (((idx j).val.factorial : ℝ) *
              (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
          ‖S‖ ^ (k - 1) := by
      intro l
      by_cases hil : (idx l).val = 0
      · simp [hil]
      have hil_pos : 1 ≤ (idx l).val := Nat.one_le_iff_ne_zero.mpr hil
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
      have hden_pos : ∀ j : Fin k,
          0 < ((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val := by
        intro j
        positivity
      have habs_l :
          |((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ) /
            (((idx l).val.factorial : ℝ) * (2 * ((l.val + 1 : ℕ) : ℝ)) ^ (idx l).val)| =
          (((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ)) *
            (1 / (((idx l).val.factorial : ℝ) *
              (2 * ((l.val + 1 : ℕ) : ℝ)) ^ (idx l).val)) := by
        rw [abs_of_nonneg (by positivity), div_eq_mul_one_div]
      have habs_prod :
          |∏ j ∈ Finset.univ.erase l,
            ((S ^ (j.val + 1)).trace ^ (idx j).val) /
              (((idx j).val.factorial : ℝ) *
                (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)| =
          (∏ j ∈ Finset.univ.erase l, |(S ^ (j.val + 1)).trace| ^ (idx j).val) *
            (∏ j ∈ Finset.univ.erase l,
              1 / (((idx j).val.factorial : ℝ) *
                (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) := by
        rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [abs_div, abs_pow, abs_of_pos (hden_pos j), div_eq_mul_one_div]
      let e : Fin k → ℕ := fun j ↦ if j = l then (idx l).val - 1 else (idx j).val
      have hprod_e :
          (∏ j ∈ Finset.univ.erase l, |(S ^ (j.val + 1)).trace| ^ (idx j).val) *
            |(S ^ (l.val + 1)).trace| ^ ((idx l).val - 1) =
          ∏ j : Fin k, |(S ^ (j.val + 1)).trace| ^ e j := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm]
        simp only [e, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
        simp [hjl]
      have hprod_den :
          (1 / (((idx l).val.factorial : ℝ) *
              (2 * ((l.val + 1 : ℕ) : ℝ)) ^ (idx l).val)) *
            (∏ j ∈ Finset.univ.erase l,
              1 / (((idx j).val.factorial : ℝ) *
                (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) =
          ∏ j : Fin k,
            1 / (((idx j).val.factorial : ℝ) *
              (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      have he_sum : ∑ j : Fin k, (j.val + 1) * e j = k - (l.val + 1) := by
        have h1 : (∑ j : Fin k, (j.val + 1) * e j) + (l.val + 1) =
            ∑ j : Fin k, (j.val + 1) * (idx j).val := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
          have her : ∑ j ∈ Finset.univ.erase l, (j.val + 1) * e j =
              ∑ j ∈ Finset.univ.erase l, (j.val + 1) * (idx j).val := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
            simp [e, hjl]
          rw [her]
          simp only [e, ↓reduceIte]
          have hsub_mul : (l.val + 1) * ((idx l).val - 1) + (l.val + 1) =
              (l.val + 1) * (idx l).val := by
            have h1 := Nat.mul_sub_left_distrib (l.val + 1) (idx l).val 1
            have h2 := Nat.mul_le_mul_left (l.val + 1) hil_pos
            omega
          linarith
        rw [hidx] at h1
        exact Nat.eq_sub_of_add_eq h1
      have hl_le_k : l.val + 1 ≤ k := by
        have hle : (l.val + 1) * (idx l).val ≤ ∑ j : Fin k, (j.val + 1) * (idx j).val :=
          Finset.single_le_sum (f := fun j : Fin k ↦ (j.val + 1) * (idx j).val)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
        nlinarith
      have hreznick := symm_trace_prod_bound_general hd hS hk1 e
      rw [he_sum] at hreznick
      have hd_pow_norm :
          (d : ℝ) ^ ((e ⟨0, hk1⟩ : ℝ) / 2) * ‖S‖ ^ (k - (l.val + 1)) * ‖S ^ l.val‖ ≤
            (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) * ‖S‖ ^ (k - 1) := by
        by_cases hl0 : l = ⟨0, hk1⟩
        · subst hl0
          simp only [e, ↓reduceIte, zero_add, pow_zero, frobenius_norm_one,
            Real.sqrt_eq_rpow]
          have hsub1 : (((idx ⟨0, hk1⟩).val - 1 : ℕ) : ℝ) = ((idx ⟨0, hk1⟩).val : ℝ) - 1 := by
            rw [Nat.cast_sub hil_pos, Nat.cast_one]
          have hd_comb : (d : ℝ) ^ ((((idx ⟨0, hk1⟩).val - 1 : ℕ) : ℝ) / 2) *
              (d : ℝ) ^ ((1 : ℝ) / 2) = (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) := by
            rw [← Real.rpow_add hd_pos, hsub1]
            congr 1
            ring
          refine le_of_eq ?_
          calc
            (d : ℝ) ^ ((((idx ⟨0, hk1⟩).val - 1 : ℕ) : ℝ) / 2) * ‖S‖ ^ (k - 1) *
                (d : ℝ) ^ ((1 : ℝ) / 2)
                = ((d : ℝ) ^ ((((idx ⟨0, hk1⟩).val - 1 : ℕ) : ℝ) / 2) *
                    (d : ℝ) ^ ((1 : ℝ) / 2)) * ‖S‖ ^ (k - 1) := by ring
            _ = (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) * ‖S‖ ^ (k - 1) := by rw [hd_comb]
        · have hl_val_pos : 1 ≤ l.val := by
            have : l.val ≠ 0 := fun h ↦ hl0 (Fin.ext h)
            omega
          have he0 : e ⟨0, hk1⟩ = (idx ⟨0, hk1⟩).val := by simp [e, Ne.symm hl0]
          rw [he0]
          calc
            (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) * ‖S‖ ^ (k - (l.val + 1)) * ‖S ^ l.val‖
                ≤ (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) *
                    (‖S‖ ^ (k - (l.val + 1)) * ‖S‖ ^ l.val) := by
                  rw [mul_assoc]
                  gcongr
                  exact frobNorm_pow_le S hl_val_pos
            _ = (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) * ‖S‖ ^ (k - 1) := by
                  rw [← pow_add, show k - (l.val + 1) + l.val = k - 1 by omega]
      rw [habs_l, habs_prod, abs_pow]
      calc
        (((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ)) *
            (1 / (((idx l).val.factorial : ℝ) *
              (2 * ((l.val + 1 : ℕ) : ℝ)) ^ (idx l).val)) *
            ((∏ j ∈ Finset.univ.erase l, |(S ^ (j.val + 1)).trace| ^ (idx j).val) *
              (∏ j ∈ Finset.univ.erase l,
                1 / (((idx j).val.factorial : ℝ) *
                  (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val))) *
            |(S ^ (l.val + 1)).trace| ^ ((idx l).val - 1) * ‖S ^ l.val‖
            = (((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ)) *
                (∏ j : Fin k,
                  1 / (((idx j).val.factorial : ℝ) *
                    (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
                ((∏ j : Fin k, |(S ^ (j.val + 1)).trace| ^ e j) * ‖S ^ l.val‖) := by
              rw [← hprod_e, ← hprod_den]
              ring
        _ ≤ (((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ)) *
              (∏ j : Fin k,
                1 / (((idx j).val.factorial : ℝ) *
                  (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
              ((d : ℝ) ^ ((e ⟨0, hk1⟩ : ℝ) / 2) * ‖S‖ ^ (k - (l.val + 1)) * ‖S ^ l.val‖) := by
              gcongr
        _ ≤ (((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ)) *
              (∏ j : Fin k,
                1 / (((idx j).val.factorial : ℝ) *
                  (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
              ((d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) * ‖S‖ ^ (k - 1)) := by
              gcongr
        _ = (((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ)) *
              (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) *
              (∏ j : Fin k,
                1 / (((idx j).val.factorial : ℝ) *
                  (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
              ‖S‖ ^ (k - 1) := by ring
    calc
      ∑ l : Fin k,
          ‖((((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ) /
              (((idx l).val.factorial : ℝ) *
                (2 * ((l.val + 1 : ℕ) : ℝ)) ^ (idx l).val)) *
            (∏ j ∈ Finset.univ.erase l,
              ((S ^ (j.val + 1)).trace ^ (idx j).val) /
                (((idx j).val.factorial : ℝ) *
                  (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
            ((S ^ (l.val + 1)).trace ^ ((idx l).val - 1))) •
            (S ^ l.val)‖
          ≤ ∑ l : Fin k,
              (((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ)) *
                (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) *
                (∏ j : Fin k,
                  1 / (((idx j).val.factorial : ℝ) *
                    (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
                ‖S‖ ^ (k - 1) :=
        Finset.sum_le_sum fun l _ ↦ hinner l
      _ = (∑ l : Fin k, ((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ)) *
            (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) *
            (∏ j : Fin k,
              1 / (((idx j).val.factorial : ℝ) *
                (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
            ‖S‖ ^ (k - 1) := by
        simp_rw [← Finset.sum_mul]
      _ = (k : ℝ) * (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) *
            (∏ j : Fin k,
              1 / (((idx j).val.factorial : ℝ) *
                (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
            ‖S‖ ^ (k - 1) := by
        congr 3
        exact_mod_cast hidx
  have hpart_idx₀ :
      (∏ j : Fin k,
        (if j.val = 0 then (Real.sqrt (d : ℝ)) ^ (idx₀ j).val else 1) /
          (((idx₀ j).val.factorial : ℝ) *
            (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx₀ j).val)) =
      (Real.sqrt (d : ℝ) / 2) ^ k / (k.factorial : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hk1⟩ : Fin k))]
    have hrest :
        (∏ j ∈ Finset.univ.erase (⟨0, hk1⟩ : Fin k),
          (if j.val = 0 then (Real.sqrt (d : ℝ)) ^ (idx₀ j).val else 1) /
            (((idx₀ j).val.factorial : ℝ) *
              (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx₀ j).val)) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj_ne : j ≠ ⟨0, hk1⟩ := (Finset.mem_erase.mp hj).1
      have hj_val : j.val ≠ 0 := fun h ↦ hj_ne (Fin.ext h)
      simp [idx₀, hj_val]
    rw [hrest, mul_one]
    simp only [idx₀, ↓reduceIte, zero_add, Nat.cast_one, mul_one, div_pow]
    ring
  have hrem_sum_norm :
      ‖∑ idx ∈ (partitionIndexSet k).erase idx₀, termIdx idx‖ ≤
        ((risingFactorial (Real.sqrt (d : ℝ) / 2) k - (Real.sqrt (d : ℝ) / 2) ^ k) /
          ((k - 1).factorial : ℝ)) *
          ‖S‖ ^ (k - 1) := by
    have hpart_erase :
        (∑ idx ∈ (partitionIndexSet k).erase idx₀,
          (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) *
            (∏ j : Fin k,
              1 / (((idx j).val.factorial : ℝ) *
                (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val))) =
        partitionWeightedSum k (Real.sqrt (d : ℝ)) -
          (Real.sqrt (d : ℝ) / 2) ^ k / (k.factorial : ℝ) := by
      rw [eq_sub_iff_add_eq, partitionWeightedSum_def,
        ← Finset.add_sum_erase (partitionIndexSet k) _ hidx₀_mem, hpart_idx₀, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hprod_eq :
          (∏ j : Fin k,
            (if j.val = 0 then (Real.sqrt (d : ℝ)) ^ (idx j).val else 1) /
              (((idx j).val.factorial : ℝ) *
                (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) =
          (∏ j : Fin k, if j.val = 0 then (Real.sqrt (d : ℝ)) ^ (idx j).val else 1) *
            (∏ j : Fin k,
              1 / (((idx j).val.factorial : ℝ) *
                (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        ring
      have hprod_d :
          (∏ j : Fin k, if j.val = 0 then (Real.sqrt (d : ℝ)) ^ (idx j).val else 1) =
            (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) := by
        have heq :
            (∏ j : Fin k, if j.val = 0 then (Real.sqrt (d : ℝ)) ^ (idx j).val else 1) =
            ∏ j : Fin k, if j = ⟨0, hk1⟩ then (Real.sqrt (d : ℝ)) ^ (idx j).val else 1 := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hj0 : j = ⟨0, hk1⟩
          · simp [hj0]
          · have hj_val : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            simp [hj0, hj_val]
        rw [heq, Finset.prod_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul hd_pos.le]
        ring_nf
      rw [hprod_eq, hprod_d]
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hd)
    have hcomtet := comtet_partition_sum_le_risingFactorial k hsqrt_ge
    have hkf : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkm1_ne : ((k - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
    calc
      ‖∑ idx ∈ (partitionIndexSet k).erase idx₀, termIdx idx‖
          ≤ ∑ idx ∈ (partitionIndexSet k).erase idx₀, ‖termIdx idx‖ :=
        norm_sum_le _ _
      _ ≤ ∑ idx ∈ (partitionIndexSet k).erase idx₀,
            (k : ℝ) * (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) *
              (∏ j : Fin k,
                1 / (((idx j).val.factorial : ℝ) *
                  (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
              ‖S‖ ^ (k - 1) :=
        Finset.sum_le_sum hrem_term_norm
      _ = (k : ℝ) *
            (∑ idx ∈ (partitionIndexSet k).erase idx₀,
              (d : ℝ) ^ (((idx ⟨0, hk1⟩).val : ℝ) / 2) *
                (∏ j : Fin k,
                  1 / (((idx j).val.factorial : ℝ) *
                    (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val))) *
            ‖S‖ ^ (k - 1) := by
        rw [← Finset.sum_mul]
        congr 1
        simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = (k : ℝ) *
            (partitionWeightedSum k (Real.sqrt (d : ℝ)) -
              (Real.sqrt (d : ℝ) / 2) ^ k / (k.factorial : ℝ)) *
            ‖S‖ ^ (k - 1) := by
        rw [hpart_erase]
      _ ≤ (k : ℝ) *
            (risingFactorial (Real.sqrt (d : ℝ) / 2) k / (k.factorial : ℝ) -
              (Real.sqrt (d : ℝ) / 2) ^ k / (k.factorial : ℝ)) *
            ‖S‖ ^ (k - 1) := by
        gcongr
      _ = ((risingFactorial (Real.sqrt (d : ℝ) / 2) k - (Real.sqrt (d : ℝ) / 2) ^ k) /
            ((k - 1).factorial : ℝ)) *
            ‖S‖ ^ (k - 1) := by
        rw [hkf]
        field_simp [hk_ne, hkm1_ne]
  have htotal : ‖∑ idx ∈ partitionIndexSet k, termIdx idx‖ ≤
      risingFactorial (Real.sqrt (d : ℝ) / 2) k *
        (‖S‖ ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
    rw [hsum_split]
    refine (norm_add_le _ _).trans ?_
    calc
      ‖termIdx idx₀‖ + ‖∑ idx ∈ (partitionIndexSet k).erase idx₀, termIdx idx‖
          ≤ ((Real.sqrt (d : ℝ) / 2) ^ k / ((k - 1).factorial : ℝ)) * ‖S‖ ^ (k - 1) +
              ((risingFactorial (Real.sqrt (d : ℝ) / 2) k - (Real.sqrt (d : ℝ) / 2) ^ k) /
                ((k - 1).factorial : ℝ)) *
                ‖S‖ ^ (k - 1) :=
        add_le_add hterm₀_norm hrem_sum_norm
      _ = risingFactorial (Real.sqrt (d : ℝ) / 2) k *
            (‖S‖ ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
        ring
  calc
    (risingFactorial ((d : ℝ) / 2) k)⁻¹ * ‖∑ idx ∈ partitionIndexSet k, termIdx idx‖
        ≤ (risingFactorial ((d : ℝ) / 2) k)⁻¹ *
            (risingFactorial (Real.sqrt (d : ℝ) / 2) k *
              (‖S‖ ^ (k - 1) / ((k - 1).factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hrf_d_pos.le)
    _ = (risingFactorial (Real.sqrt (d : ℝ) / 2) k / risingFactorial ((d : ℝ) / 2) k) *
          (‖S‖ ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
      ring

private lemma tsum_mul_sq_le_tsum_sq_mul_tsum_sq {f g : ℕ → ℝ}
    (hf : Summable fun k ↦ f k ^ 2) (hg : Summable fun k ↦ g k ^ 2)
    (hfg : Summable fun k ↦ f k * g k) :
    (∑' k : ℕ, f k * g k) ^ 2 ≤ (∑' k : ℕ, f k ^ 2) * (∑' k : ℕ, g k ^ 2) := by
  refine le_of_tendsto_of_tendsto' (hfg.hasSum.tendsto_sum_nat.pow 2)
    (hf.hasSum.tendsto_sum_nat.mul hg.hasSum.tendsto_sum_nat) fun N ↦ ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g

private lemma term_grad_bound_of_norm_le {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {γ0 r : ℝ} (hnorm : ‖S‖ ≤ γ0 * (d : ℝ) ^ (r / 2)) :
    ‖((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
        zonalPolyGradOnePart k S‖ ≤
      (d : ℝ) ^ (-(1 : ℝ) / 2) *
        ((gamma2 γ0 * (d : ℝ) ^ (-(1 - r) / 2)) ^ (k - 1) /
          Real.sqrt ((k - 1).factorial : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have h1 := zonalPolyGradOnePart_frobNorm_le hd hk hS
  have h2 := risingFactorial_half_sqrt_div_le (by omega : 1 ≤ k) hd_ge1
  have hpow_S : ‖S‖ ^ (k - 1) ≤ (γ0 * (d : ℝ) ^ (r / 2)) ^ (k - 1) :=
    pow_le_pow_left₀ (norm_nonneg S) hnorm (k - 1)
  have hg1_pos : 0 < gamma1 := by
    rw [gamma1_def]
    positivity
  have hsqrt_fac_ne : Real.sqrt ((k - 1).factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  have hfac_eq : (((k - 1).factorial : ℕ) : ℝ) = Real.sqrt ((k - 1).factorial : ℝ) ^ 2 :=
    (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hcancel :
      Real.sqrt ((k - 1).factorial : ℝ) / (((k - 1).factorial : ℕ) : ℝ) =
        (Real.sqrt ((k - 1).factorial : ℝ))⁻¹ := by
    conv_lhs => enter [2]; rw [hfac_eq]
    field_simp [hsqrt_fac_ne]
  calc
    ‖((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
        zonalPolyGradOnePart k S‖
        ≤ (risingFactorial (Real.sqrt (d : ℝ) / 2) k / risingFactorial ((d : ℝ) / 2) k) *
            (‖S‖ ^ (k - 1) / ((k - 1).factorial : ℝ)) := h1
    _ ≤ (gamma1 ^ (k - 1) * Real.sqrt ((k - 1).factorial : ℝ) * (d : ℝ) ^ (-(k : ℝ) / 2)) *
          ((γ0 * (d : ℝ) ^ (r / 2)) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
        gcongr
    _ = (d : ℝ) ^ (-(1 : ℝ) / 2) *
          ((gamma2 γ0 * (d : ℝ) ^ (-(1 - r) / 2)) ^ (k - 1) /
            Real.sqrt ((k - 1).factorial : ℝ)) := by
        have hd_exp :
            (d : ℝ) ^ (-(k : ℝ) / 2) * ((d : ℝ) ^ (r / 2)) ^ (k - 1) =
              (d : ℝ) ^ (-(1 : ℝ) / 2) * ((d : ℝ) ^ (-(1 - r) / 2)) ^ (k - 1) := by
          rw [← Real.rpow_natCast ((d : ℝ) ^ (r / 2)) (k - 1),
            ← Real.rpow_natCast ((d : ℝ) ^ (-(1 - r) / 2)) (k - 1),
            ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hd_pos.le,
            ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
          congr 1
          have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          rw [hkm1]
          ring
        calc
          (gamma1 ^ (k - 1) * Real.sqrt ((k - 1).factorial : ℝ) * (d : ℝ) ^ (-(k : ℝ) / 2)) *
              ((γ0 * (d : ℝ) ^ (r / 2)) ^ (k - 1) / ((k - 1).factorial : ℝ))
              = (gamma1 ^ (k - 1) * γ0 ^ (k - 1)) *
                  (Real.sqrt ((k - 1).factorial : ℝ) / (((k - 1).factorial : ℕ) : ℝ)) *
                  ((d : ℝ) ^ (-(k : ℝ) / 2) * ((d : ℝ) ^ (r / 2)) ^ (k - 1)) := by
                rw [mul_pow]
                ring
          _ = (gamma2 γ0) ^ (k - 1) * (Real.sqrt ((k - 1).factorial : ℝ))⁻¹ *
                ((d : ℝ) ^ (-(1 : ℝ) / 2) * ((d : ℝ) ^ (-(1 - r) / 2)) ^ (k - 1)) := by
              rw [hcancel, hd_exp, gamma2_def, mul_pow]
              ring
          _ = (d : ℝ) ^ (-(1 : ℝ) / 2) *
                ((gamma2 γ0 * (d : ℝ) ^ (-(1 - r) / 2)) ^ (k - 1) /
                  Real.sqrt ((k - 1).factorial : ℝ)) := by
              rw [mul_pow]
              ring

/-- Summability of the gradient remainder series $\nabla R_m(S)$ for $d \ge 1$ and $m \ge 2$
(`prop_termwise_diff`). -/
theorem binghamGradTailRemainder_summable {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    Summable fun k : ℕ ↦
      ((risingFactorial (1 / 2) (k + m) / risingFactorial ((d : ℝ) / 2) (k + m)) /
        ((k + m).factorial : ℝ)) •
        zonalPolyGradOnePart (k + m) S := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let γ0 : ℝ := ‖S‖ + 1
  have hγ0 : 0 < γ0 := by positivity
  have hnorm : ‖S‖ ≤ γ0 * (d : ℝ) ^ ((0 : ℝ) / 2) := by
    simp [γ0]
  have hdom : Summable fun k : ℕ ↦
      (d : ℝ) ^ (-(1 : ℝ) / 2) *
        ((gamma2 γ0 * (d : ℝ) ^ (-(1 - (0 : ℝ)) / 2)) ^ (k + m - 1) /
          Real.sqrt ((k + m - 1).factorial : ℝ)) := by
    have hbase := summable_pow_div_sqrt_factorial
      (gamma2 γ0 * (d : ℝ) ^ (-(1 - (0 : ℝ)) / 2)) (m - 1)
    refine (hbase.mul_left ((d : ℝ) ^ (-(1 : ℝ) / 2))).congr fun k ↦ ?_
    have hidx : k + (m - 1) = k + m - 1 := by omega
    rw [hidx]
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  exact term_grad_bound_of_norm_le hd (by omega) hS hnorm

/-- Proposition `prop_termwise_diff`, Eq.: explicit Frobenius norm
bound for $\nabla R_m(\Sigma)$ when $m \ge 2$, $r < 1$ (strictly generalizing the paper's
$0 \le r < 1$), and $d \ge (2\gamma_2^2)^{1/(1-r)}$. -/
theorem binghamGradTailRemainder_frobNorm_le {d m : ℕ} (hd2 : 2 ≤ d) (hm : 2 ≤ m)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (hnorm : ‖S‖ ≤ γ0 * (d : ℝ) ^ (r / 2))
    (hd : (2 * gamma2 γ0 ^ 2) ^ (1 / (1 - r)) ≤ (d : ℝ)) :
    ‖binghamGradTailRemainder d m S‖ ≤
      (Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1) /
        Real.sqrt ((m - 1).factorial : ℝ)) *
        (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hg1_pos : 0 < gamma1 := by
    rw [gamma1_def]
    positivity
  have hg2_pos : 0 < gamma2 γ0 := by
    rw [gamma2_def]
    exact mul_pos hγ0 hg1_pos
  let q : ℝ := gamma2 γ0 * (d : ℝ) ^ (-(1 - r) / 2)
  have hq_pos : 0 < q := by positivity
  have hq_sq_le : q ^ 2 ≤ 1 / 2 := by
    have hpow : 2 * gamma2 γ0 ^ 2 ≤ (d : ℝ) ^ (1 - r) := by
      have h0 : 0 ≤ 2 * gamma2 γ0 ^ 2 := by positivity
      calc
        2 * gamma2 γ0 ^ 2 = ((2 * gamma2 γ0 ^ 2) ^ (1 / (1 - r))) ^ (1 - r) := by
          rw [← Real.rpow_mul h0, one_div_mul_cancel h1mr.ne', Real.rpow_one]
        _ ≤ (d : ℝ) ^ (1 - r) := Real.rpow_le_rpow (by positivity) hd h1mr.le
    have hq_sq_eq : q ^ 2 = gamma2 γ0 ^ 2 * ((d : ℝ) ^ (1 - r))⁻¹ := by
      dsimp only [q]
      rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (-(1 - r) / 2)) 2,
        ← Real.rpow_mul hd_pos.le, ← Real.rpow_neg hd_pos.le]
      congr 1
      ring_nf
    rw [hq_sq_eq]
    have hd1mr_pos : 0 < (d : ℝ) ^ (1 - r) := Real.rpow_pos_of_pos hd_pos _
    rw [← div_eq_mul_inv, div_le_div_iff₀ hd1mr_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hq_sq_lt_one : q ^ 2 < 1 := lt_of_le_of_lt hq_sq_le (by norm_num)
  let f : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k + (m - 1)).factorial : ℝ)
  let g : ℕ → ℝ := fun k ↦ q ^ (k + (m - 1))
  have hf_sq_bound : ∀ k : ℕ,
      f k ^ 2 ≤ (1 / ((m - 1).factorial : ℝ)) * ((1 : ℝ) / (k.factorial : ℝ)) := by
    intro k
    dsimp only [f]
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hchoose : k.factorial * (m - 1).factorial ≤ (k + (m - 1)).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k (m - 1))
      rw [Nat.add_sub_cancel_left] at h1
      have hpos : 1 ≤ (k + (m - 1)).choose k :=
        Nat.choose_pos (Nat.le_add_right k (m - 1))
      nlinarith [Nat.factorial_pos k, Nat.factorial_pos (m - 1)]
    have hcast : ((k.factorial * (m - 1).factorial : ℕ) : ℝ) ≤ ((k + (m - 1)).factorial : ℝ) :=
      Nat.cast_le.mpr hchoose
    rw [Nat.cast_mul] at hcast
    have hden_pos : 0 < (k.factorial : ℝ) * ((m - 1).factorial : ℝ) := by positivity
    calc
      1 / ((k + (m - 1)).factorial : ℝ) ≤ 1 / ((k.factorial : ℝ) * ((m - 1).factorial : ℝ)) :=
        one_div_le_one_div_of_le hden_pos hcast
      _ = (1 / ((m - 1).factorial : ℝ)) * ((1 : ℝ) / (k.factorial : ℝ)) := by ring
  have hf2_sum : Summable fun k : ℕ ↦ f k ^ 2 := by
    have hexp : Summable fun k : ℕ ↦ (1 : ℝ) / (k.factorial : ℝ) := by
      simpa using (Real.summable_pow_div_factorial (1 : ℝ))
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hf_sq_bound
      (hexp.mul_left (1 / ((m - 1).factorial : ℝ)))
  have hf2_tsum : ∑' k : ℕ, f k ^ 2 ≤ Real.exp 1 / ((m - 1).factorial : ℝ) := by
    have hexp_tsum : ∑' k : ℕ, (1 : ℝ) / (k.factorial : ℝ) = Real.exp 1 := by
      simpa [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).tsum_eq
    have hexp_mul_sum :
        Summable fun k : ℕ ↦ (1 / ((m - 1).factorial : ℝ)) * ((1 : ℝ) / (k.factorial : ℝ)) := by
      simpa using (Real.summable_pow_div_factorial (1 : ℝ)).mul_left (1 / ((m - 1).factorial : ℝ))
    calc
      ∑' k : ℕ, f k ^ 2
          ≤ ∑' k : ℕ, (1 / ((m - 1).factorial : ℝ)) * ((1 : ℝ) / (k.factorial : ℝ)) :=
        hf2_sum.tsum_le_tsum hf_sq_bound hexp_mul_sum
      _ = (1 / ((m - 1).factorial : ℝ)) * ∑' k : ℕ, (1 : ℝ) / (k.factorial : ℝ) :=
        tsum_mul_left
      _ = Real.exp 1 / ((m - 1).factorial : ℝ) := by
        rw [hexp_tsum]
        ring
  have hg_sq_eq : ∀ k : ℕ, g k ^ 2 = (q ^ 2) ^ (m - 1) * (q ^ 2) ^ k := by
    intro k
    dsimp only [g]
    rw [← pow_mul, ← pow_mul, add_mul, pow_add]
    ring
  have hg2_sum : Summable fun k : ℕ ↦ g k ^ 2 := by
    simp_rw [hg_sq_eq]
    exact (summable_geometric_of_lt_one (sq_nonneg q) hq_sq_lt_one).mul_left _
  have hg2_tsum : ∑' k : ℕ, g k ^ 2 ≤ 2 * (q ^ 2) ^ (m - 1) := by
    simp_rw [hg_sq_eq]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq_sq_lt_one]
    have hinv : (1 - q ^ 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc
      (q ^ 2) ^ (m - 1) * (1 - q ^ 2)⁻¹ ≤ (q ^ 2) ^ (m - 1) * 2 :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * (q ^ 2) ^ (m - 1) := mul_comm _ _
  have hfg_sum : Summable fun k : ℕ ↦ f k * g k := by
    refine (summable_pow_div_sqrt_factorial q (m - 1)).congr fun k ↦ ?_
    dsimp only [f, g]
    ring
  have hcs : ∑' k : ℕ, f k * g k ≤
      (Real.sqrt (2 * Real.exp 1) / Real.sqrt ((m - 1).factorial : ℝ)) * q ^ (m - 1) := by
    have hsq := tsum_mul_sq_le_tsum_sq_mul_tsum_sq hf2_sum hg2_sum hfg_sum
    have hprod_le :
        (∑' k : ℕ, f k ^ 2) * (∑' k : ℕ, g k ^ 2) ≤
          (Real.exp 1 / ((m - 1).factorial : ℝ)) * (2 * (q ^ 2) ^ (m - 1)) :=
      mul_le_mul hf2_tsum hg2_tsum (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    have hsqrt_le :
        ∑' k : ℕ, f k * g k ≤
          Real.sqrt ((Real.exp 1 / ((m - 1).factorial : ℝ)) * (2 * (q ^ 2) ^ (m - 1))) := by
      have hfg_nonneg : 0 ≤ ∑' k : ℕ, f k * g k :=
        tsum_nonneg fun k ↦ mul_nonneg (by positivity) (by positivity)
      calc
        ∑' k : ℕ, f k * g k ≤ Real.sqrt ((∑' k : ℕ, f k * g k) ^ 2) :=
          (Real.sqrt_sq hfg_nonneg).symm.le
        _ ≤ Real.sqrt ((Real.exp 1 / ((m - 1).factorial : ℝ)) * (2 * (q ^ 2) ^ (m - 1))) :=
          Real.sqrt_le_sqrt (hsq.trans hprod_le)
    refine hsqrt_le.trans_eq ?_
    rw [show (Real.exp 1 / ((m - 1).factorial : ℝ)) * (2 * (q ^ 2) ^ (m - 1)) =
        ((2 * Real.exp 1) / ((m - 1).factorial : ℝ)) * (q ^ (m - 1)) ^ 2 by
      rw [← pow_mul, ← pow_mul, mul_comm 2 (m - 1)]
      ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_sq (pow_nonneg hq_pos.le _)]
  have hsum_u := binghamGradTailRemainder_summable hd1 hm hS
  have hdom_u : Summable fun k : ℕ ↦ (d : ℝ) ^ (-(1 : ℝ) / 2) * (f k * g k) := by
    refine (hfg_sum.mul_left ((d : ℝ) ^ (-(1 : ℝ) / 2))).congr fun k ↦ ?_
    ring
  rw [binghamGradTailRemainder_def]
  calc
    ‖∑' k : ℕ,
        ((risingFactorial (1 / 2) (k + m) / risingFactorial ((d : ℝ) / 2) (k + m)) /
          ((k + m).factorial : ℝ)) •
          zonalPolyGradOnePart (k + m) S‖
        ≤ ∑' k : ℕ,
            ‖((risingFactorial (1 / 2) (k + m) / risingFactorial ((d : ℝ) / 2) (k + m)) /
              ((k + m).factorial : ℝ)) •
              zonalPolyGradOnePart (k + m) S‖ :=
      norm_tsum_le_tsum_norm hsum_u.norm
    _ ≤ ∑' k : ℕ, (d : ℝ) ^ (-(1 : ℝ) / 2) * (f k * g k) := by
      refine hsum_u.norm.tsum_le_tsum (fun k ↦ ?_) hdom_u
      have hstep := term_grad_bound_of_norm_le hd1 (by omega : 2 ≤ k + m) hS hnorm
      have hidx : k + m - 1 = k + (m - 1) := by omega
      refine hstep.trans_eq ?_
      dsimp only [f, g, q]
      rw [hidx]
      ring
    _ = (d : ℝ) ^ (-(1 : ℝ) / 2) * ∑' k : ℕ, f k * g k := tsum_mul_left
    _ ≤ (d : ℝ) ^ (-(1 : ℝ) / 2) *
          ((Real.sqrt (2 * Real.exp 1) / Real.sqrt ((m - 1).factorial : ℝ)) * q ^ (m - 1)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1) /
          Real.sqrt ((m - 1).factorial : ℝ)) *
          (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2) := by
      dsimp only [q]
      rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (-(1 - r) / 2)) (m - 1),
        ← Real.rpow_mul hd_pos.le]
      have hd_comb :
          (d : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ) ^ (-(1 - r) / 2 * ((m - 1 : ℕ) : ℝ)) =
            (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2) := by
        rw [← Real.rpow_add hd_pos]
        congr 1
        ring
      calc
        (d : ℝ) ^ (-(1 : ℝ) / 2) *
            ((Real.sqrt (2 * Real.exp 1) / Real.sqrt ((m - 1).factorial : ℝ)) *
              (gamma2 γ0 ^ (m - 1) * (d : ℝ) ^ (-(1 - r) / 2 * ((m - 1 : ℕ) : ℝ))))
            = (Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1) /
                Real.sqrt ((m - 1).factorial : ℝ)) *
                ((d : ℝ) ^ (-(1 : ℝ) / 2) *
                  (d : ℝ) ^ (-(1 - r) / 2 * ((m - 1 : ℕ) : ℝ))) := by ring
        _ = (Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1) /
              Real.sqrt ((m - 1).factorial : ℝ)) *
              (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2) := by
            rw [hd_comb]

/-- Proposition `prop_termwise_diff` asymptotic corollary:
$\|\nabla R_m(\Sigma)\| = O\big(d^{-[1 + (m-1)(1-r)]/2}\big)$ as $d \to \infty$. -/
theorem binghamGradTailRemainder_isBigO {m : ℕ} (hm : 2 ≤ m)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    (S : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ d, 2 ≤ d → (S d).IsSymm)
    (hnorm : ∀ d, 2 ≤ d → ‖S d‖ ≤ γ0 * (d : ℝ) ^ (r / 2)) :
    (fun d : ℕ ↦ ‖binghamGradTailRemainder d m (S d)‖) =O[atTop]
      fun d : ℕ ↦ (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2) := by
  let C : ℝ := Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1) /
    Real.sqrt ((m - 1).factorial : ℝ)
  refine isBigO_iff.mpr ⟨C, ?_⟩
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge ((2 * gamma2 γ0 ^ 2) ^ (1 / (1 - r)))
  filter_upwards [eventually_ge_atTop (max 2 D₀)] with d hd
  have hd2 : 2 ≤ d := le_trans (le_max_left 2 D₀) hd
  have hdD : (2 * gamma2 γ0 ^ 2) ^ (1 / (1 - r)) ≤ (d : ℝ) :=
    hD₀.trans (Nat.cast_le.mpr (le_trans (le_max_right 2 D₀) hd))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
  exact binghamGradTailRemainder_frobNorm_le hd2 hm hγ0 hr1 (hS d hd2) (hnorm d hd2) hdD

end Papers.arxiv_2303_10290
