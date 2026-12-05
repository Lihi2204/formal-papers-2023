module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Papers.arxiv_2303_15992.LogSymmetricMiddle
public import Papers.arxiv_2303_15992.SawtoothRemainderDet

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2303_15992.LogAsymmetricPrep

/-!
# Deterministic Multi-Scale Symmetric-Log and Sawtooth-Comparison Bounds

This module provides the deterministic scale-`K` remainder infrastructure underlying the
unconditional proof of Theorem 3(i) (`\label{logthm}`(i)) and Remark 1.3(1) of Frühwirth and Hauke
(`arXiv:2303.15992`), without any `ψ(K) / (K log K) → ∞` hypothesis:

1. **Multi-scale periodic-BV and symmetric-logarithmic remainder bounds**
   (`abs_periodicBirkhoffSum_bv_scale_le`, `exists_abs_periodicBirkhoffSum_symLogKernel_scale_le`):
   at scale `K ≥ 16` with `N = b * q_{K-1} + N' < q_K`, `a_K < K^2`, and
   `∑_{i=1}^{K-1} a_i ≤ 2 K log K`, any `1`-periodic BV observable satisfies
   `|S_N(t, α, 0)| ≤ 2 V b + 2 V ∑_{i=1}^{K-1} a_i`, and any shifted symmetric logarithmic kernel
   `symLogKernel (· - y)` (`y : ℚ`) satisfies
   `|S_N(symLogKernel (· - y), α, 0)| ≤ 23 * a_K * log K + C_y * K * (K + L_prev + L_cut + 1)`.
2. **Deterministic comparison between `S_{N'}(log {· - q})` and `log q_ℓ`-weighted sawtooth sums**
   (`abs_periodicBirkhoffSum_log_fract_sub_ostrowski_sawtooth_le`): across the Ostrowski digits of
   `N' < q_{K-1}`, `S_{N'}(x ↦ log {x - q}, α, (b q_{K-1}) α)` agrees within
   `88 K^2 + K * (6 L_prev + 4 L_cut + 8)` with
   `∑_{ℓ < K-1} log q_ℓ * S_{b_ℓ(N') q_ℓ}(shiftedSawtooth q, α, P(ℓ + 1) α)`.

## Main declarations

- `abs_periodicBirkhoffSum_bv_scale_le`
- `exists_abs_periodicBirkhoffSum_symLogKernel_scale_le`
- `abs_periodicBirkhoffSum_log_fract_sub_ostrowski_sawtooth_le`

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - Deterministic Ostrowski-remainder comparison for Subsection 4.4 (lines 1296–1337) and
    Remark 1.3(1) (lines 222–228).

## Formalization notes

None.
-/

@[expose] public section

open Dynamics Finset Filter Function MeasureTheory Set
open PaperLib PaperLib.Dynamics
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2303_15992

/-! ### 1. Elementary Logarithm, Harmonic, and Integrability Helpers -/

section ElementaryHelpers

lemma log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) : (Real.log x) ^ 2 ≤ 4 * x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
    (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
  rw [Real.log_sqrt hx_pos.le] at h1
  have h2 : Real.log x ≤ 2 * Real.sqrt x := by linarith
  calc (Real.log x) ^ 2
      ≤ (2 * Real.sqrt x) ^ 2 := pow_le_pow_left₀ hlog_nn h2 2
    _ = 4 * (Real.sqrt x) ^ 2 := by ring
    _ = 4 * x := by rw [Real.sq_sqrt hx_pos.le]

lemma two_le_log_of_sixteen_le {K : ℕ} (hK16 : 16 ≤ K) : 2 ≤ Real.log (K : ℝ) := by
  have hKR : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
  have hexp2 : Real.exp 2 ≤ 16 := by
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  exact (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) (hexp2.trans hKR))

private lemma log_eight_mul_le_three_mul_log {K : ℕ} (hK16 : 16 ≤ K) {a : ℝ} (ha0 : 0 < a)
    (ha : a ≤ 2 * (K : ℝ) ^ 2) : Real.log (8 * a) ≤ 3 * Real.log (K : ℝ) := by
  have hKR : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
  have hcube : 8 * a ≤ (K : ℝ) ^ 3 := by nlinarith
  calc Real.log (8 * a)
      ≤ Real.log ((K : ℝ) ^ 3) := Real.log_le_log (by positivity) hcube
    _ = 3 * Real.log (K : ℝ) := by rw [Real.log_pow, Nat.cast_ofNat]

private lemma harmonic_Ico_bounds {q : ℕ} (hq : 1 ≤ q) :
    Real.log (q : ℝ) ≤ ∑ j ∈ Finset.Ico 1 q, (1 / (j : ℝ)) ∧
      (∑ j ∈ Finset.Ico 1 q, (1 / (j : ℝ))) ≤ 1 + Real.log (q : ℝ) := by
  refine ⟨?_, ?_⟩
  · have hstep : ∀ j ∈ Finset.Ico 1 q,
        Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ 1 / (j : ℝ) := fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      rw [← Real.log_div (by positivity) hj_pos.ne',
        show ((j + 1 : ℕ) : ℝ) / (j : ℝ) = 1 + 1 / (j : ℝ) by push_cast; field_simp [hj_pos.ne']]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (j : ℝ))]
    have htel : ∑ j ∈ Finset.Ico 1 q, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
        Real.log (q : ℝ) := by
      rw [Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) hq, Nat.cast_one, Real.log_one,
        sub_zero]
    exact htel ▸ Finset.sum_le_sum hstep
  · rcases eq_or_lt_of_le hq with rfl | hq2
    · simp
    · have hsplit : Finset.Ico 1 q = insert 1 (Finset.Ico 2 q) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), Nat.cast_one, div_one]
      have hstep : ∀ j ∈ Finset.Ico 2 q,
          (1 / (j : ℝ)) ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := fun j hj ↦ by
        have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
        have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
        have hjm1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdiv : ((j - 1 : ℕ) : ℝ) / (j : ℝ) = 1 - 1 / (j : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; field_simp [hj_pos.ne']
        have hsub := Real.log_le_sub_one_of_pos (hdiv ▸ div_pos hjm1_pos hj_pos)
        rw [← hdiv, Real.log_div hjm1_pos.ne' hj_pos.ne'] at hsub
        have hrhs : 1 - 1 / (j : ℝ) - 1 = -(1 / (j : ℝ)) := by ring
        linarith
      have hbij : ∑ j ∈ Finset.Ico 2 q, (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.Ico 1 (q - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
        Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega,
            by have := (Finset.mem_Ico.mp hj).2; omega⟩)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := (Finset.mem_Ico.mp hj₁).1; have := (Finset.mem_Ico.mp hj₂).1; omega)
          (fun k hk ↦ ⟨k + 1, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
            by have := (Finset.mem_Ico.mp hk).2; omega⟩, by omega⟩)
          (fun j hj ↦ by
            have : j - 1 + 1 = j := Nat.sub_add_cancel (by have := (Finset.mem_Ico.mp hj).1; omega)
            rw [this])
      have htel : ∑ k ∈ Finset.Ico 1 (q - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
          Real.log ((q - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) (by omega), Nat.cast_one,
          Real.log_one, sub_zero]
      have hmono : Real.log ((q - 1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.sub_le q 1))
      linarith [(Finset.sum_le_sum hstep).trans_eq (hbij.trans htel)]

private lemma two_mul_sum_range_cast (q : ℕ) :
    2 * (∑ j ∈ Finset.range q, (j : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma sum_range_grid_sawtooth_const {q : ℕ} (hq : 1 ≤ q) (θ₀ : ℝ) :
    (∑ j ∈ Finset.range q, (((j : ℝ) + θ₀) / (q : ℝ) - 1 / 2)) = θ₀ - 1 / 2 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hrew : ∀ j : ℕ, ((j : ℝ) + θ₀) / (q : ℝ) - 1 / 2 =
      (1 / (q : ℝ)) * (j : ℝ) + (θ₀ / (q : ℝ) - 1 / 2) := fun j ↦ by ring
  simp_rw [hrew]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum := two_mul_sum_range_cast q
  field_simp [hqR.ne']
  linarith

private lemma setIntegral_Ico_eq_intervalIntegral_local (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Ico a b, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc]

lemma integrableOn_log_fract_sub_det (c : ℝ) :
    IntegrableOn (fun x ↦ Real.log (Int.fract (x - c))) (Set.Ico (0 : ℝ) 1) := by
  have h0 : IntervalIntegrable (fun x ↦ Real.log (Int.fract x)) volume 0 (0 + 1) := by
    rw [zero_add, intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log').congr_fun
      (fun _ hx ↦ by rw [Int.fract_eq_self.mpr hx]) measurableSet_Ico
  have hper : Function.Periodic (fun x ↦ Real.log (Int.fract x)) 1 := fun x ↦ by
    dsimp only; rw [Int.fract_add_one]
  have hsh : IntervalIntegrable (fun x ↦ Real.log (Int.fract (x - c))) volume 0 1 := by
    have h1 := (hper.intervalIntegrable one_ne_zero h0 (-c) (1 - c)).comp_sub_right c
    simpa [sub_self, add_sub_cancel_right] using h1
  exact (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp hsh

lemma integrableOn_of_periodic_bv_Ico {t : ℝ → ℝ} (ht_per : Function.Periodic t 1)
    (ht_bv : BoundedVariationOn t (Set.Ico (0 : ℝ) 1)) :
    IntegrableOn t (Set.Ico (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp
    (((boundedVariationOn_Icc_iff_Ico_of_periodic ht_per).mpr ht_bv).intervalIntegrable
      (by rw [Set.uIcc_of_le zero_le_one]))

lemma periodicBirkhoffSum_finset_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IntegrableOn (g i) (Set.Ico (0 : ℝ) 1))
    (α phase : ℝ) (N : ℕ) :
    periodicBirkhoffSum (fun x ↦ ∑ i ∈ s, w i * g i x) α phase N =
      ∑ i ∈ s, w i * periodicBirkhoffSum (g i) α phase N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [periodicBirkhoffSum_const]
  | @insert a s ha ih =>
    have ha_int : IntegrableOn (fun x ↦ w a * g a x) (Set.Ico (0 : ℝ) 1) :=
      (hg a (Finset.mem_insert_self a s)).const_mul (w a)
    have hs_int : IntegrableOn (fun x ↦ ∑ i ∈ s, w i * g i x) (Set.Ico (0 : ℝ) 1) := by
      change Integrable (fun x ↦ ∑ i ∈ s, w i * g i x) _
      exact integrable_finsetSum s fun i hi ↦
        (hg i (Finset.mem_insert_of_mem hi)).const_mul (w i)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, w i * g i x) =
        fun x ↦ w a * g a x + ∑ i ∈ s, w i * g i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, periodicBirkhoffSum_add_fun ha_int hs_int, periodicBirkhoffSum_smul_fun,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

end ElementaryHelpers

/-! ### 2. Multi-Scale Deterministic Bounds for Periodic BV and Symmetric Log Kernels -/

section DeterministicSymAndBV

/-- Scale-`K` deterministic Birkhoff-sum bound for any `1`-periodic observable `t` of bounded
variation on `[0, 1)` at `N = b * convDen α (K - 1) + N'` (`N' < convDen α (K - 1)`). -/
lemma abs_periodicBirkhoffSum_bv_scale_le {t : ℝ → ℝ} (ht_per : Function.Periodic t 1)
    (ht_bv : BoundedVariationOn t (Set.Ico (0 : ℝ) 1)) {α : ℝ} (hα : Irrational α)
    {K b N' : ℕ} (hN' : N' < convDen α (K - 1)) :
    |periodicBirkhoffSum t α 0 (b * convDen α (K - 1) + N')| ≤
      2 * (eVariationOn t (Set.Ico (0 : ℝ) 1)).toReal * (b : ℝ) +
        2 * (eVariationOn t (Set.Ico (0 : ℝ) 1)).toReal *
          ∑ i ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α i : ℝ) := by
  let V : ℝ := (eVariationOn t (Set.Ico (0 : ℝ) 1)).toReal
  have hmul_b : ∀ m : ℕ, |periodicBirkhoffSum t α 0 (m * convDen α (K - 1))| ≤
      2 * V * (m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, periodicBirkhoffSum_add]
      have hstep := abs_periodicBirkhoffSum_convDen_le_two_mul_Ico ht_per ht_bv hα (K - 1)
        (0 + ((m * convDen α (K - 1) : ℕ) : ℝ) * α)
      calc |periodicBirkhoffSum t α 0 (m * convDen α (K - 1)) +
              periodicBirkhoffSum t α (0 + ((m * convDen α (K - 1) : ℕ) : ℝ) * α)
                (convDen α (K - 1))|
          ≤ 2 * V * (m : ℝ) + 2 * V := (abs_add_le _ _).trans (add_le_add ih hstep)
        _ = 2 * V * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [periodicBirkhoffSum_add, zero_add]
  exact (abs_add_le _ _).trans (add_le_add (hmul_b b)
    (abs_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_cfPartQuotNat ht_per ht_bv hα hN' _))

private lemma periodicBirkhoffSum_zero_eq_sum_ostrowski_blocks {α : ℝ} (hα : Irrational α)
    (f : ℝ → ℝ) {K N : ℕ} (hN : N < convDen α K) :
    periodicBirkhoffSum f α 0 N =
      ∑ ℓ ∈ Finset.range K,
        periodicBirkhoffSum f α
          (((∑ j ∈ Finset.Ico (ℓ + 1) K, ostrowskiDigit α N j * convDen α j : ℕ) : ℝ) * α)
          (ostrowskiDigit α N ℓ * convDen α ℓ) := by
  have hKL : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  let P : ℕ → ℕ := fun m ↦ ∑ j ∈ Finset.Ico m K, ostrowskiDigit α N j * convDen α j
  have hstep : ∀ {ℓ : ℕ}, ℓ < K → P ℓ = P (ℓ + 1) + ostrowskiDigit α N ℓ * convDen α ℓ :=
    fun {ℓ} hℓ ↦ by
      dsimp only [P]
      have hset : Finset.Ico ℓ K = insert ℓ (Finset.Ico (ℓ + 1) K) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      omega
  have hrec : ∀ m ≤ K,
      periodicBirkhoffSum f α ((P m : ℝ) * α)
          (∑ j ∈ Finset.range m, ostrowskiDigit α N j * convDen α j) =
        ∑ ℓ ∈ Finset.range m,
          periodicBirkhoffSum f α ((P (ℓ + 1) : ℝ) * α)
            (ostrowskiDigit α N ℓ * convDen α ℓ) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < K := hm
      rw [Finset.sum_range_succ, add_comm _ (ostrowskiDigit α N m * convDen α m),
        periodicBirkhoffSum_add, Finset.sum_range_succ]
      have hph : (P (m + 1) : ℝ) * α + ((ostrowskiDigit α N m * convDen α m : ℕ) : ℝ) * α =
          (P m : ℝ) * α := by rw [hstep hm_lt]; push_cast; ring
      rw [hph, ih hm_lt.le, add_comm]
  have htop := hrec K le_rfl
  have hPK : P K = 0 := by simp [P]
  rwa [hPK, Nat.cast_zero, zero_mul, sum_ostrowskiDigit_mul_convDen_eq hKL hN] at htop

/-- Multi-scale deterministic bound for `symLogKernel (· - y)` (`y : ℚ`) at scale `K ≥ 16`:
whenever `N < convDen α K`, `cfPartQuotNat α K < K ^ 2`, and
`∑_{i=1}^{K-1} cfPartQuotNat α i ≤ 2 * K * log K`, `|S_N(symLogKernel (· - y), α, 0)|` is bounded
by `23 * a_K * log K` plus an explicit `O_y(K * (K + log q_{K-1} + log q_{K + 2 y.den + 1} + 1))`
error uniform in `N`. -/
theorem exists_abs_periodicBirkhoffSum_symLogKernel_scale_le (y : ℚ) :
    ∃ C_sym > (0 : ℝ), ∀ {α : ℝ}, Irrational α → ∀ {K N : ℕ},
      16 ≤ K → N < convDen α K → cfPartQuotNat α K < K ^ 2 →
      ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
        2 * (K : ℝ) * Real.log (K : ℝ) →
      |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (y : ℝ))) α 0 N| ≤
        23 * (cfPartQuotNat α K : ℝ) * Real.log (K : ℝ) +
          C_sym * (K : ℝ) * ((K : ℝ) + Real.log (convDen α (K - 1) : ℝ) +
            Real.log (4 * (y.den : ℝ) * (convDen α (K + 2 * y.den + 1) : ℝ)) + 1) := by
  obtain ⟨C_mid, hC_mid_pos, hmid⟩ := exists_abs_middle_block_centeredSymLog_le y
  let C_sym : ℝ := 184 + 6 * C_mid
  refine ⟨C_sym, by positivity, fun {α} hα {K N} hK16 hN_lt haK_sq hsum_pref ↦ ?_⟩
  have hKR : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
  have hK1 : 1 ≤ K := by omega
  have hlogK_ge2 : 2 ≤ Real.log (K : ℝ) := two_le_log_of_sixteen_le hK16
  have hlogK_le_K : Real.log (K : ℝ) ≤ (K : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  obtain ⟨r₀, hr₀_pos, hr₀_qK, horb_r₀, hlog_r₀⟩ := exists_cutoff_radius_bounds hα y hN_lt
  set L_prev : ℝ := Real.log (convDen α (K - 1) : ℝ)
  set L_cut : ℝ := Real.log (4 * (y.den : ℝ) * (convDen α (K + 2 * y.den + 1) : ℝ))
  have hL_prev_nn : 0 ≤ L_prev := Real.log_nonneg (Nat.one_le_cast.mpr (one_le_convDen hα _))
  have hL_cut_nn : 0 ≤ L_cut := by
    have hy1 : (1 : ℝ) ≤ (y.den : ℝ) := Nat.one_le_cast.mpr y.pos
    have hq1 : (1 : ℝ) ≤ (convDen α (K + 2 * y.den + 1) : ℝ) :=
      Nat.one_le_cast.mpr (one_le_convDen hα _)
    exact Real.log_nonneg (by nlinarith)
  rw [periodicBirkhoffSum_symLog_eq_centered,
    periodicBirkhoffSum_zero_eq_sum_ostrowski_blocks hα (centeredSymLog y) hN_lt]
  have hterm_le : ∀ ℓ ∈ Finset.range K,
      |periodicBirkhoffSum (centeredSymLog y) α
          (((∑ j ∈ Finset.Ico (ℓ + 1) K, ostrowskiDigit α N j * convDen α j : ℕ) : ℝ) * α)
          (ostrowskiDigit α N ℓ * convDen α ℓ)| ≤
        23 * (cfPartQuotNat α (ℓ + 1) : ℝ) * Real.log (K : ℝ) +
          (2 * L_prev + (4 + 2 * C_mid) * (L_cut + 3)) := fun ℓ hℓ ↦ by
    have hℓ_lt : ℓ < K := Finset.mem_range.mp hℓ
    have hK₀_mem : ℓ + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm := hmid hα hK₀_mem hN_lt hr₀_pos hr₀_qK horb_r₀
    simp only [Nat.add_sub_cancel] at hm
    have hq_mono : Real.log (convDen α ℓ : ℝ) ≤ L_prev := by
      have hL : ((K - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
        rw [cfLength_eq_top_iff.mpr hα]; exact le_top
      exact Real.log_le_log (Nat.cast_pos.mpr (one_le_convDen hα ℓ))
        (Nat.cast_le.mpr (convDen_mono_of_le_cfLength (by omega) hL))
    have ha_pos : (0 : ℝ) < (cfPartQuotNat α (ℓ + 1) : ℝ) :=
      Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
    have ha_ub : (cfPartQuotNat α (ℓ + 1) : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by
      by_cases htop : ℓ + 1 = K
      · rw [htop]
        have h1 : (cfPartQuotNat α K : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast haK_sq.le
        nlinarith
      · have hmem : ℓ + 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hle_sum : (cfPartQuotNat α (ℓ + 1) : ℝ) ≤
            ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
        nlinarith [hle_sum.trans hsum_pref, mul_le_mul_of_nonneg_left hlogK_le_K
          (by positivity : 0 ≤ 2 * (K : ℝ))]
    have hlog8 := log_eight_mul_le_three_mul_log hK16 ha_pos ha_ub
    have ha_part : 14 * (cfPartQuotNat α (ℓ + 1) : ℝ) +
        4 * (cfPartQuotNat α (ℓ + 1) : ℝ) * (Real.log (8 * (cfPartQuotNat α (ℓ + 1) : ℝ)) + 2) ≤
        23 * (cfPartQuotNat α (ℓ + 1) : ℝ) * Real.log (K : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog8
        (by positivity : 0 ≤ 4 * (cfPartQuotNat α (ℓ + 1) : ℝ))
      nlinarith
    have hr_part : 4 * (-Real.log r₀ + 2) + 2 * C_mid * (-Real.log r₀ + 3) ≤
        (4 + 2 * C_mid) * (L_cut + 3) := by
      have h1 : -Real.log r₀ + 2 ≤ L_cut + 3 := by linarith
      have h2 : -Real.log r₀ + 3 ≤ L_cut + 3 := by linarith
      have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * C_mid)
      linarith
    linarith
  have hsum_abs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_abs
  have hsplit_K : ∑ ℓ ∈ Finset.range K, (23 * (cfPartQuotNat α (ℓ + 1) : ℝ) * Real.log (K : ℝ)) =
      23 * (∑ ℓ ∈ Finset.range (K - 1), (cfPartQuotNat α (ℓ + 1) : ℝ)) * Real.log (K : ℝ) +
        23 * (cfPartQuotNat α K : ℝ) * Real.log (K : ℝ) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, Finset.sum_range_succ]
    rw [show K - 1 + 1 = K by omega, ← Finset.sum_mul, ← Finset.mul_sum]
  have hbij_pref : ∑ ℓ ∈ Finset.range (K - 1), (cfPartQuotNat α (ℓ + 1) : ℝ) =
      ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_bij (fun ℓ _ ↦ ℓ + 1)
      (fun ℓ hℓ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hℓ; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
        by have := Finset.mem_Icc.mp hi; omega⟩)
      (fun _ _ ↦ rfl)
  have hpref_sq : 23 * (∑ ℓ ∈ Finset.range (K - 1), (cfPartQuotNat α (ℓ + 1) : ℝ)) *
        Real.log (K : ℝ) ≤ 184 * (K : ℝ) ^ 2 := by
    rw [hbij_pref]
    have h1 : ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) * Real.log (K : ℝ) ≤
        2 * (K : ℝ) * (Real.log (K : ℝ)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hsum_pref (by linarith : 0 ≤ Real.log (K : ℝ))
      linarith [show 2 * (K : ℝ) * Real.log (K : ℝ) * Real.log (K : ℝ) =
        2 * (K : ℝ) * (Real.log (K : ℝ)) ^ 2 by ring]
    have hsq4 := log_sq_le_four_mul (by linarith : (1 : ℝ) ≤ (K : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hsq4 (by positivity : 0 ≤ 2 * (K : ℝ))
    nlinarith
  have hrem_comb : 184 * (K : ℝ) ^ 2 + (K : ℝ) * (2 * L_prev + (4 + 2 * C_mid) * (L_cut + 3)) ≤
      C_sym * (K : ℝ) * ((K : ℝ) + L_prev + L_cut + 1) := by
    dsimp only [C_sym]
    have h1 : 0 ≤ C_mid * (K : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ C_mid * (K : ℝ) * L_prev := by positivity
    have h3 : 0 ≤ (K : ℝ) * L_prev := by positivity
    have h4 : 0 ≤ (K : ℝ) * L_cut := by positivity
    nlinarith
  linarith

end DeterministicSymAndBV

/-! ### 3. Deterministic Comparison Between `log {· - q}` and `log q_ℓ`-Weighted Sawtooth Sums -/

section AsymLogSawtoothComparison

private lemma distInt_le_fract_local (x : ℝ) : Real.distInt x ≤ Int.fract x := by
  have h := Real.distInt_le_abs_sub_int x ⌊x⌋
  rwa [show x - (⌊x⌋ : ℝ) = Int.fract x from rfl, abs_of_nonneg (Int.fract_nonneg x)] at h

private lemma distInt_on_first_half_local {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.distInt u = u := by
  have h := Real.distInt_eq_abs_sub_int_of_le_half (y := u) (m := 0)
    (by rw [Int.cast_zero, sub_zero, abs_of_nonneg hu0]; exact hu1)
  simpa [abs_of_nonneg hu0] using h

private lemma distInt_sub_le_add_local (x y : ℝ) :
    Real.distInt (x - y) ≤ Real.distInt x + Real.distInt y := by
  obtain ⟨m₁, hm₁⟩ := Real.exists_int_distInt_eq x
  obtain ⟨m₂, hm₂⟩ := Real.exists_int_distInt_eq y
  calc Real.distInt (x - y)
      ≤ |(x - y) - ((m₁ - m₂ : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ _
    _ = |(x - (m₁ : ℝ)) - (y - (m₂ : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (m₁ : ℝ)| + |y - (m₂ : ℝ)| := abs_sub _ _
    _ = Real.distInt x + Real.distInt y := by rw [hm₁, hm₂]

private lemma exists_convDen_perm_shifted_local (α : ℝ) (hα : Irrational α) (k : ℕ) (a : ℤ) :
    ∃ g : ℕ → ℕ,
      (∀ i < convDen α k, g i ∈ Finset.Icc 1 (convDen α k)) ∧
      Set.BijOn g (Finset.range (convDen α k)) (Finset.Icc 1 (convDen α k)) ∧
      ∀ i < convDen α k, ∃ c : ℤ,
        (a : ℝ) + (g i : ℝ) * (convNum α k : ℝ) = (c : ℝ) * (convDen α k : ℝ) + (i : ℝ) := by
  classical
  let m := convDen α k; let p := convNum α k
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast one_le_convDen hα k
  let res : ℕ → ℕ := fun n ↦ ((a + (n : ℤ) * p) % (m : ℤ)).toNat
  have hres_cast : ∀ n, (res n : ℤ) = (a + (n : ℤ) * p) % (m : ℤ) := fun n ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
  have hres_lt : ∀ n, res n < m := fun n ↦ by
    have hlt := Int.emod_lt_of_pos (a + (n : ℤ) * p) hmZ
    rw [← hres_cast n] at hlt; exact_mod_cast hlt
  have hinj : Set.InjOn res (Finset.Icc 1 m) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
    have hmod : (a + (n₁ : ℤ) * p) % (m : ℤ) = (a + (n₂ : ℤ) * p) % (m : ℤ) := by
      rw [← hres_cast n₁, ← hres_cast n₂, heq]
    have hdvd_p : (m : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) * p := by
      rw [show ((n₁ : ℤ) - (n₂ : ℤ)) * p = (a + (n₁ : ℤ) * p) - (a + (n₂ : ℤ) * p) by ring,
        Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    obtain ⟨d, hd⟩ :=
      (isCoprime_convNum_convDen_of_le_cfLength α k).symm.dvd_of_dvd_mul_right hdvd_p
    have hd0 : d = 0 := by nlinarith
    rw [hd0, mul_zero] at hd; omega
  have himg : (Finset.Icc 1 m).image res = Finset.range m := by
    refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hr; exact Finset.mem_range.mpr (hres_lt n)
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have hsurj : ∀ i < m, ∃ n ∈ Finset.Icc 1 m, res n = i := fun i hi ↦
    Finset.mem_image.mp (himg.symm ▸ Finset.mem_range.mpr hi)
  let g : ℕ → ℕ := fun i ↦ if hi : i < m then (hsurj i hi).choose else 0
  have hg_mem : ∀ i < m, g i ∈ Finset.Icc 1 m := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.1
  have hg_res : ∀ i < m, res (g i) = i := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.2
  refine ⟨g, hg_mem, ⟨fun i hi ↦ Finset.mem_coe.mpr (hg_mem i (Finset.mem_range.mp hi)),
    fun i₁ hi₁ i₂ hi₂ heq ↦ ?_, fun n hn ↦ ?_⟩, fun i hi ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    rw [← hg_res i₁ hi₁, ← hg_res i₂ hi₂, heq]
  · rw [Finset.mem_coe] at hn
    exact ⟨res n, Finset.mem_coe.mpr (Finset.mem_range.mpr (hres_lt n)),
      hinj (hg_mem (res n) (hres_lt n)) hn (hg_res (res n) (hres_lt n))⟩
  · refine ⟨(a + (g i : ℤ) * p) / (m : ℤ), ?_⟩
    have hdiv := (Int.mul_ediv_add_emod (a + (g i : ℤ) * p) (m : ℤ)).symm
    rw [← hres_cast (g i), hg_res i hi, mul_comm (m : ℤ)] at hdiv; exact_mod_cast hdiv

private lemma sum_boundary_distInt_log_le_local {α : ℝ} (hα : Irrational α) (q : ℚ)
    {ℓ b_top M_hi N : ℕ} (hb_le : b_top ≤ cfPartQuotNat α (ℓ + 1))
    (hb_k0 : ℓ = 0 → b_top < cfPartQuotNat α 1)
    (hN_bound : M_hi + b_top * convDen α ℓ ≤ N)
    {B : Finset ℕ} (hB_sub : B ⊆ Finset.range b_top)
    {n_star : ℕ} (hn_star : n_star ∈ Finset.Icc 1 (convDen α ℓ))
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le1 : r₀ ≤ 1)
    (horb_r₀ : ∀ m ∈ Finset.Icc 1 N, r₀ ≤ Real.distInt ((m : ℝ) * α - (q : ℝ))) :
    ∑ b ∈ B, (-Real.log ((convDen α ℓ : ℝ) *
        Real.distInt (((n_star + b * convDen α ℓ + M_hi : ℕ) : ℝ) * α - (q : ℝ))) + 2) ≤
      (cfPartQuotNat α (ℓ + 1) : ℝ) * (Real.log (8 * (cfPartQuotNat α (ℓ + 1) : ℝ)) + 2) +
        (-Real.log r₀ + 2) := by
  classical
  let q₀ : ℕ := convDen α ℓ
  let q₁ : ℕ := convDen α (ℓ + 1)
  let a₀ : ℕ := cfPartQuotNat α (ℓ + 1)
  have hq₀1 : 1 ≤ q₀ := one_le_convDen hα ℓ
  have hq₀R : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀1
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (one_le_convDen hα (ℓ + 1))
  have ha₀1 : 1 ≤ a₀ := one_le_cfPartQuotNat_succ hα ℓ
  have ha₀R : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀1
  obtain ⟨hn1, hnq₀⟩ := Finset.mem_Icc.mp hn_star
  let D : ℕ → ℝ := fun b ↦ Real.distInt (((n_star + b * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ))
  let S_close : Finset ℕ := B.filter fun b ↦ D b ≤ 1 / (4 * (q₁ : ℝ))
  have hcard_close : S_close.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ ?_
    by_contra hne
    obtain ⟨hb₁B, hD₁⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨hb₂B, hD₂⟩ := Finset.mem_filter.mp hb₂
    have hb₁_lt : b₁ < b_top := Finset.mem_range.mp (hB_sub hb₁B)
    have hb₂_lt : b₂ < b_top := Finset.mem_range.mp (hB_sub hb₂B)
    let d : ℕ := if b₂ < b₁ then b₁ - b₂ else b₂ - b₁
    have hd_pos : 1 ≤ d := by dsimp only [d]; split_ifs <;> omega
    have hd_lt : d * q₀ < q₁ := by
      have hd_b : d < b_top := by dsimp only [d]; split_ifs <;> omega
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
      · have hq0_eq : q₀ = 1 := convDen_zero α
        have hq1_eq : q₁ = a₀ := by dsimp only [q₁, a₀]; simp [convDen_one]
        have hk0 := hb_k0 rfl; rw [hq0_eq, hq1_eq, mul_one]; omega
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ_pos
        have hrec : q₁ = a₀ * q₀ + convDen α k := by
          dsimp only [q₁, q₀, a₀]; exact convDen_add_two α k
        have hqk1 : 1 ≤ convDen α k := one_le_convDen hα k
        have hmul_le : d * q₀ ≤ a₀ * q₀ := Nat.mul_le_mul_right q₀ (hd_b.le.trans hb_le)
        omega
    have hbest := cfApproxDist_le_distInt_of_lt hα ℓ (Nat.mul_pos hd_pos hq₀1) hd_lt
    have hgt := one_div_convDen_add_lt_cfApproxDist hα ℓ
    have hq0_le_q1 : (q₀ : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast convDen_le_succ hα ℓ
    have hlo : 1 / (2 * (q₁ : ℝ)) < Real.distInt (((d * q₀ : ℕ) : ℝ) * α) :=
      ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hgt).trans_le hbest
    have htri : Real.distInt (((d * q₀ : ℕ) : ℝ) * α) ≤ D b₁ + D b₂ := by
      by_cases hlt : b₂ < b₁
      · have hd_eq : d = b₁ - b₂ := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
        have hdiff : ((d * q₀ : ℕ) : ℝ) * α =
            (((n_star + b₁ * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ)) -
              (((n_star + b₂ * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ)) := by
          rw [hd_eq]; push_cast [Nat.cast_sub hlt.le]; ring
        rw [hdiff]; exact distInt_sub_le_add_local _ _
      · have hlt' : b₁ < b₂ := by omega
        have hd_eq : d = b₂ - b₁ := ite_eq_right_iff.mpr fun h ↦ absurd h hlt
        have hdiff : ((d * q₀ : ℕ) : ℝ) * α =
            (((n_star + b₂ * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ)) -
              (((n_star + b₁ * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ)) := by
          rw [hd_eq]; push_cast [Nat.cast_sub hlt'.le]; ring
        rw [hdiff]; linarith [distInt_sub_le_add_local
          (((n_star + b₂ * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ))
          (((n_star + b₁ * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ))]
    linarith [show 1 / (4 * (q₁ : ℝ)) + 1 / (4 * (q₁ : ℝ)) = 1 / (2 * (q₁ : ℝ)) by ring]
  let term : ℕ → ℝ := fun b ↦ -Real.log ((q₀ : ℝ) * D b) + 2
  rw [← Finset.sum_filter_add_sum_filter_not B (fun b ↦ D b ≤ 1 / (4 * (q₁ : ℝ))) term]
  have hlogr₀_nn : 0 ≤ -Real.log r₀ + 2 := by
    linarith [Real.log_nonpos hr₀_pos.le hr₀_le1]
  have hclose_sum : ∑ b ∈ S_close, term b ≤ -Real.log r₀ + 2 := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard_close with ⟨b₀, hsub⟩
    by_cases hne : S_close.Nonempty
    · obtain ⟨b, hb⟩ := hne
      have hb_eq : b = b₀ := Finset.mem_singleton.mp (hsub hb)
      have hS_eq : S_close = {b₀} := Finset.Subset.antisymm hsub
        (Finset.singleton_subset_iff.mpr (hb_eq ▸ hb))
      rw [hS_eq, Finset.sum_singleton]
      have hb₀_lt : b₀ < b_top :=
        Finset.mem_range.mp (hB_sub (Finset.mem_filter.mp (hb_eq ▸ hb)).1)
      have hm_le : n_star + b₀ * q₀ + M_hi ≤ N := by
        have h1 : (b₀ + 1) * q₀ ≤ b_top * q₀ := Nat.mul_le_mul_right q₀ hb₀_lt
        rw [Nat.succ_mul] at h1
        change n_star ≤ q₀ at hnq₀
        change M_hi + b_top * q₀ ≤ N at hN_bound
        omega
      have hD_ge : r₀ ≤ D b₀ := horb_r₀ _ (Finset.mem_Icc.mpr ⟨by omega, hm_le⟩)
      have hlog := Real.log_le_log hr₀_pos (by nlinarith : r₀ ≤ (q₀ : ℝ) * D b₀)
      dsimp only [term]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact hlogr₀_nn
  have hfar_sum : ∑ b ∈ B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ))), term b ≤
      (a₀ : ℝ) * (Real.log (8 * (a₀ : ℝ)) + 2) := by
    have hq1_le : (q₁ : ℝ) ≤ 2 * (a₀ : ℝ) * (q₀ : ℝ) := by
      have hrec : q₁ ≤ (a₀ + 1) * q₀ := convDen_succ_le_mul_of_le hα le_rfl
      have hrecR : (q₁ : ℝ) ≤ ((a₀ : ℝ) + 1) * (q₀ : ℝ) := by exact_mod_cast hrec
      nlinarith
    have hterm_le : ∀ b ∈ B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ))),
        term b ≤ Real.log (8 * (a₀ : ℝ)) + 2 := fun b hb ↦ by
      have hD_gt : 1 / (4 * (q₁ : ℝ)) < D b := not_le.mp (Finset.mem_filter.mp hb).2
      have hqD_ge : 1 / (8 * (a₀ : ℝ)) ≤ (q₀ : ℝ) * D b := by
        calc 1 / (8 * (a₀ : ℝ))
            = (q₀ : ℝ) * (1 / (4 * (2 * (a₀ : ℝ) * (q₀ : ℝ)))) := by
              field_simp [(zero_lt_one.trans_le hq₀R).ne', (zero_lt_one.trans_le ha₀R).ne']; ring
          _ ≤ (q₀ : ℝ) * (1 / (4 * (q₁ : ℝ))) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by linarith))
                (by positivity)
          _ ≤ (q₀ : ℝ) * D b := mul_le_mul_of_nonneg_left hD_gt.le (by positivity)
      have hlog := Real.log_le_log (by positivity) hqD_ge
      rw [one_div, Real.log_inv] at hlog; dsimp only [term]; linarith
    have hcard_le : ((B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ)))).card : ℝ) ≤ (a₀ : ℝ) := by
      have h1 : (B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ)))).card ≤ b_top :=
        (Finset.card_le_card ((Finset.filter_subset _ B).trans hB_sub)).trans_eq
          (Finset.card_range b_top)
      exact_mod_cast h1.trans hb_le
    have hlog8_nn : 0 ≤ Real.log (8 * (a₀ : ℝ)) + 2 := by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 8 * (a₀ : ℝ))]
    calc ∑ b ∈ B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ))), term b
        ≤ ∑ _ ∈ B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ))), (Real.log (8 * (a₀ : ℝ)) + 2) :=
          Finset.sum_le_sum hterm_le
      _ = ((B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ)))).card : ℝ) *
            (Real.log (8 * (a₀ : ℝ)) + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (a₀ : ℝ) * (Real.log (8 * (a₀ : ℝ)) + 2) := mul_le_mul_of_nonneg_right hcard_le hlog8_nn
  linarith

private lemma abs_periodicBirkhoffSum_log_fract_convDen_le {α : ℝ} (hα : Irrational α)
    (q : ℚ) {K ℓ : ℕ} (hℓK : ℓ ≤ K) (phase : ℝ) {r₀ : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀_qK : r₀ ≤ 1 / (4 * (convDen α K : ℝ)))
    (horb : ∀ n ∈ Finset.Icc 1 (convDen α ℓ), r₀ ≤ Real.distInt ((n : ℝ) * α + phase - (q : ℝ))) :
    |periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α phase (convDen α ℓ)| ≤
      2 * (-Real.log r₀) + 1 := by
  have hqK1 : (1 : ℝ) ≤ (convDen α K : ℝ) := Nat.one_le_cast.mpr (one_le_convDen hα K)
  have hr₀_lt1 : r₀ < 1 := hr₀_qK.trans_lt (by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
      (by linarith : 4 ≤ 4 * (convDen α K : ℝ))
    linarith)
  let f₀ : ℝ → ℝ := fun x ↦ Real.log (Int.fract x)
  have hf₀_per : Function.Periodic f₀ 1 := fun x ↦ by dsimp only [f₀]; rw [Int.fract_add_one]
  let g : ℝ → ℝ := fun x ↦ Real.log (max (Int.fract x) r₀)
  have hg_per : Function.Periodic g 1 := fun x ↦ by dsimp only [g]; rw [Int.fract_add_one]
  have hg_var : eVariationOn g (Set.Ico (0 : ℝ) 1) ≤ ENNReal.ofReal (-Real.log r₀) := by
    let g_lin : ℝ → ℝ := fun x ↦ Real.log (max x r₀)
    have heq : Set.EqOn g g_lin (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
      dsimp only [g, g_lin]; rw [Int.fract_eq_self.mpr hx]
    rw [eVariationOn.congr heq]
    have hg_mono : MonotoneOn g_lin (Set.Ico (0 : ℝ) 1) := fun x _ y _ hxy ↦
      Real.log_le_log (lt_of_lt_of_le hr₀_pos (le_max_right x r₀)) (max_le_max_right r₀ hxy)
    refine iSup_le ?_; rintro ⟨n, u, hu_mono, hu_mem⟩
    have hterm : ∀ i ∈ Finset.range n,
        edist (g_lin (u (i + 1))) (g_lin (u i)) =
          ENNReal.ofReal (g_lin (u (i + 1)) - g_lin (u i)) := fun i _ ↦ by
      have hle_i := hg_mono (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))
      rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_i)]
    rw [Finset.sum_congr rfl hterm,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        sub_nonneg.mpr (hg_mono (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))),
      Finset.sum_range_sub (fun i ↦ g_lin (u i))]
    have hhi : g_lin (u n) ≤ 0 :=
      Real.log_nonpos (lt_of_lt_of_le hr₀_pos (le_max_right _ _)).le
        (max_le (hu_mem n).2.le hr₀_lt1.le)
    have hlo : Real.log r₀ ≤ g_lin (u 0) := Real.log_le_log hr₀_pos (le_max_right _ _)
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hg_bv : BoundedVariationOn g (Set.Ico (0 : ℝ) 1) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg_var
  have hg_toReal : (eVariationOn g (Set.Ico (0 : ℝ) 1)).toReal ≤ -Real.log r₀ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_var
    rwa [ENNReal.toReal_ofReal (by linarith [Real.log_neg hr₀_pos hr₀_lt1])] at h
  have hint_f₀ : ∫ x in Set.Ico (0 : ℝ) 1, f₀ x = -1 := by
    have heq : Set.EqOn f₀ Real.log (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
      dsimp only [f₀]; rw [Int.fract_eq_self.mpr hx]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heq,
      setIntegral_Ico_eq_intervalIntegral_local _ 0 1 zero_le_one, integral_log]
    simp
  have hint_g : ∫ x in Set.Ico (0 : ℝ) 1, g x = -1 + r₀ := by
    have heq : Set.EqOn g (fun x ↦ Real.log (max x r₀)) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
      dsimp only [g]; rw [Int.fract_eq_self.mpr hx]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heq,
      setIntegral_Ico_eq_intervalIntegral_local _ 0 1 zero_le_one]
    have hcont : Continuous fun x : ℝ ↦ Real.log (max x r₀) :=
      Continuous.log (continuous_id.max continuous_const) fun x ↦
        (lt_of_lt_of_le hr₀_pos (le_max_right x r₀)).ne'
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := r₀)
        (hcont.intervalIntegrable 0 r₀) (hcont.intervalIntegrable r₀ 1)]
    have h1 : ∫ x in (0 : ℝ)..r₀, Real.log (max x r₀) = r₀ * Real.log r₀ := by
      rw [intervalIntegral.integral_congr fun x hx ↦
          congrArg Real.log (max_eq_right ((Set.uIcc_of_le hr₀_pos.le ▸ hx).2)),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h2 : ∫ x in r₀..1, Real.log (max x r₀) = -r₀ * Real.log r₀ - 1 + r₀ := by
      rw [intervalIntegral.integral_congr fun x hx ↦
          congrArg Real.log (max_eq_left ((Set.uIcc_of_le hr₀_lt1.le ▸ hx).1)),
        integral_log, Real.log_one]
      ring
    rw [h1, h2]; ring
  have htr : periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α phase
        (convDen α ℓ) = periodicBirkhoffSum f₀ α (phase + -(q : ℝ)) (convDen α ℓ) := by
    have hfun : (fun x : ℝ ↦ Real.log (Int.fract (x - (q : ℝ)))) = fun x ↦ f₀ (x + -(q : ℝ)) := by
      ext x; dsimp only [f₀]; rw [sub_eq_add_neg]
    rw [hfun, periodicBirkhoffSum_translate hf₀_per]
  rw [htr]
  have horb_eq : ∀ n ∈ Finset.Icc 1 (convDen α ℓ),
      f₀ ((n : ℝ) * α + (phase + -(q : ℝ))) = g ((n : ℝ) * α + (phase + -(q : ℝ))) :=
    fun n hn ↦ by
      dsimp only [f₀, g]
      have hge : r₀ ≤ Int.fract ((n : ℝ) * α + (phase + -(q : ℝ))) := by
        rw [show (n : ℝ) * α + (phase + -(q : ℝ)) = (n : ℝ) * α + phase - (q : ℝ) by ring]
        exact (horb n hn).trans (distInt_le_fract_local _)
      rw [max_eq_left hge]
  have hdiff : periodicBirkhoffSum f₀ α (phase + -(q : ℝ)) (convDen α ℓ) =
      periodicBirkhoffSum g α (phase + -(q : ℝ)) (convDen α ℓ) + (convDen α ℓ : ℝ) * r₀ := by
    rw [periodicBirkhoffSum_def, periodicBirkhoffSum_def, Finset.sum_congr rfl horb_eq,
      hint_f₀, hint_g]
    ring
  have hdk := (abs_periodicBirkhoffSum_convDen_le_two_mul_Ico hg_per hg_bv hα ℓ
    (phase + -(q : ℝ))).trans (mul_le_mul_of_nonneg_left hg_toReal zero_le_two)
  have hqr_le1 : (convDen α ℓ : ℝ) * r₀ ≤ 1 := by
    have hL : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
    have hq_le : (convDen α ℓ : ℝ) ≤ (convDen α K : ℝ) :=
      Nat.cast_le.mpr (convDen_mono_of_le_cfLength hℓK hL)
    calc (convDen α ℓ : ℝ) * r₀
        ≤ (convDen α K : ℝ) * (1 / (4 * (convDen α K : ℝ))) :=
          mul_le_mul hq_le hr₀_qK hr₀_pos.le (by positivity)
      _ = 1 / 4 := by field_simp [(zero_lt_one.trans_le hqK1).ne']
      _ ≤ 1 := by norm_num
  rw [hdiff]
  have htri := abs_add_le (periodicBirkhoffSum g α (phase + -(q : ℝ)) (convDen α ℓ))
    ((convDen α ℓ : ℝ) * r₀)
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hr₀_pos.le)] at htri
  linarith

private lemma absurd_of_linear_eq_int_local {α : ℝ} (hα : Irrational α) (q : ℚ)
    {q₀ M_hi b : ℕ} (hq₀ : 1 ≤ q₀) (hb : 1 ≤ b) (m_sh p₀ k : ℤ)
    (heq : (q₀ : ℝ) * (((M_hi : ℝ) + (b : ℝ) * (q₀ : ℝ)) * α - (q : ℝ)) =
      (m_sh : ℝ) + (b : ℝ) * (p₀ : ℝ) * (q₀ : ℝ) + (k : ℝ)) : False := by
  have hq₀R : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos : 1 ≤ M_hi + b * q₀ := by have := Nat.mul_pos hb hq₀; omega
  have hdenR : (M_hi : ℝ) + (b : ℝ) * (q₀ : ℝ) ≠ 0 := by
    exact_mod_cast (show M_hi + b * q₀ ≠ 0 by omega)
  let r_rat : ℚ := (((m_sh + (b : ℤ) * p₀ * (q₀ : ℤ) + k : ℤ) : ℚ) / (q₀ : ℚ) + q) /
    ((M_hi + b * q₀ : ℕ) : ℚ)
  refine hα ⟨r_rat, ?_⟩
  dsimp only [r_rat]; push_cast
  have hmul : ((M_hi : ℝ) + (b : ℝ) * (q₀ : ℝ)) * (q₀ : ℝ) * α =
      (m_sh : ℝ) + (b : ℝ) * (p₀ : ℝ) * (q₀ : ℝ) + (k : ℝ) + (q₀ : ℝ) * (q : ℝ) := by linarith
  field_simp [hq₀R, hdenR]; linarith

private lemma abs_sum_nonwrapping_asym_sawtooth_le {α : ℝ} (hα : Irrational α) (q : ℚ)
    {ℓ b_top M_hi N : ℕ} (hq₀2 : 2 ≤ convDen α ℓ)
    (hb_le : b_top ≤ cfPartQuotNat α (ℓ + 1))
    (hb_k0 : ℓ = 0 → b_top < cfPartQuotNat α 1)
    (hN_bound : M_hi + b_top * convDen α ℓ ≤ N)
    {B : Finset ℕ} (hB_sub : B ⊆ Finset.range b_top) (a_shift : ℤ)
    {θ : ℕ → ℕ → ℝ}
    (hθ_mem : ∀ b ∈ B, ∀ n ∈ Finset.Icc 1 (convDen α ℓ), 0 < θ b n ∧ θ b n < 1)
    (hθ_diff : ∀ b ∈ B, ∀ n₁ ∈ Finset.Icc 1 (convDen α ℓ),
      ∀ n₂ ∈ Finset.Icc 1 (convDen α ℓ),
      |θ b n₁ - θ b n₂| ≤ 1 / (cfPartQuotNat α (ℓ + 1) : ℝ))
    (hθ_arg : ∀ b ∈ B, ∀ n ∈ Finset.Icc 1 (convDen α ℓ),
      (convDen α ℓ : ℝ) * (((n + b * convDen α ℓ + M_hi : ℕ) : ℝ) * α - (q : ℝ)) =
        (a_shift : ℝ) + (n : ℝ) * (convNum α ℓ : ℝ) +
          ((b : ℤ) * convNum α ℓ : ℤ) * (convDen α ℓ : ℝ) + θ b n)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le1 : r₀ ≤ 1)
    (horb_r₀ : ∀ m ∈ Finset.Icc 1 N, r₀ ≤ Real.distInt ((m : ℝ) * α - (q : ℝ))) :
    |∑ b ∈ B, (periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α
          (((M_hi + b * convDen α ℓ : ℕ) : ℝ) * α) (convDen α ℓ) -
        Real.log (convDen α ℓ : ℝ) * periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α
          (((M_hi + b * convDen α ℓ : ℕ) : ℝ) * α) (convDen α ℓ))| ≤
      2 * Real.log (convDen α ℓ : ℝ) + 3 * (cfPartQuotNat α (ℓ + 1) : ℝ) +
        (cfPartQuotNat α (ℓ + 1) : ℝ) * (Real.log (8 * (cfPartQuotNat α (ℓ + 1) : ℝ)) + 2) +
        (-Real.log r₀ + 2) := by
  let q₀ : ℕ := convDen α ℓ
  let a₀ : ℕ := cfPartQuotNat α (ℓ + 1)
  have hq₀1 : 1 ≤ q₀ := by omega
  have hq₀R : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have hq₀R2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀2
  have ha₀1 : 1 ≤ a₀ := one_le_cfPartQuotNat_succ hα ℓ
  have ha₀R : (0 : ℝ) < (a₀ : ℝ) := by positivity
  have hlog_q₀_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by linarith)
  obtain ⟨g, hg_mem, hg_bij, hg_div⟩ := exists_convDen_perm_shifted_local α hα ℓ a_shift
  have hint_log_sub : ∫ x in Set.Ico (0 : ℝ) 1, Real.log (Int.fract (x - (q : ℝ))) =
      ∫ x in Set.Ico (0 : ℝ) 1, Real.log x := by
    let f₀ : ℝ → ℝ := fun x ↦ Real.log (Int.fract x)
    have hf₀_per : Function.Periodic f₀ 1 := fun x ↦ by dsimp only [f₀]; rw [Int.fract_add_one]
    have h0 : ∫ x in Set.Ico (0 : ℝ) 1, f₀ x = ∫ x in Set.Ico (0 : ℝ) 1, Real.log x :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
        dsimp only [f₀]; rw [Int.fract_eq_self.mpr hx]
    rw [setIntegral_Ico_eq_intervalIntegral_local _ 0 1 zero_le_one,
      intervalIntegral.integral_congr (g := fun x ↦ f₀ (x + -(q : ℝ)))
        (fun x _ ↦ by dsimp only [f₀]; rw [sub_eq_add_neg]),
      intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 (-(q : ℝ)),
      hf₀_per.intervalIntegral_add_eq (-(q : ℝ)) 0, zero_add,
      ← setIntegral_Ico_eq_intervalIntegral_local _ 0 1 zero_le_one, h0]
  have hblock_le : ∀ b ∈ B,
      |periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α
          (((M_hi + b * q₀ : ℕ) : ℝ) * α) q₀ -
        Real.log (q₀ : ℝ) * periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α
          (((M_hi + b * q₀ : ℕ) : ℝ) * α) q₀| ≤
      ((1 + 2 * Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 2) +
        (-Real.log ((q₀ : ℝ) *
          Real.distInt (((g 0 + b * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ))) + 2) := fun b hb ↦ by
    have hfract_gj : ∀ j < q₀,
        Int.fract ((g j : ℝ) * α + ((M_hi + b * q₀ : ℕ) : ℝ) * α - (q : ℝ)) =
          ((j : ℝ) + θ b (g j)) / (q₀ : ℝ) := fun j hj_lt ↦ by
      obtain ⟨c, hc⟩ := hg_div j hj_lt
      have harg_b := hθ_arg b hb (g j) (hg_mem j hj_lt)
      obtain ⟨hθ0, hθ1⟩ := hθ_mem b hb (g j) (hg_mem j hj_lt)
      have heq_arg : (g j : ℝ) * α + ((M_hi + b * q₀ : ℕ) : ℝ) * α - (q : ℝ) =
          (((c + (b : ℤ) * convNum α ℓ : ℤ) : ℝ) + ((j : ℝ) + θ b (g j)) / (q₀ : ℝ)) := by
        have hstep : (q₀ : ℝ) * ((g j : ℝ) * α + ((M_hi + b * q₀ : ℕ) : ℝ) * α - (q : ℝ)) =
            ((j : ℝ) + θ b (g j)) + ((c + (b : ℤ) * convNum α ℓ : ℤ) : ℝ) * (q₀ : ℝ) := by
          have h1 : ((g j + b * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ) =
              (g j : ℝ) * α + ((M_hi + b * q₀ : ℕ) : ℝ) * α - (q : ℝ) := by push_cast; ring
          rw [← h1, harg_b]
          have hc' : (a_shift : ℝ) + (g j : ℝ) * (convNum α ℓ : ℝ) =
              (c : ℝ) * (q₀ : ℝ) + (j : ℝ) := hc
          push_cast; linarith
        field_simp [hq₀R.ne']; linarith
      have hj_le : (j : ℝ) + 1 ≤ (q₀ : ℝ) := by exact_mod_cast hj_lt
      have hIco : ((j : ℝ) + θ b (g j)) / (q₀ : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨div_nonneg (by positivity) hq₀R.le, (div_lt_one hq₀R).mpr (by linarith)⟩
      rw [heq_arg, Int.fract_intCast_add, Int.fract_eq_self.mpr hIco]
    have hsum_log : periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α
          (((M_hi + b * q₀ : ℕ) : ℝ) * α) q₀ =
        (∑ j ∈ Finset.range q₀, Real.log (((j : ℝ) + θ b (g j)) / (q₀ : ℝ))) -
          (q₀ : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, Real.log x := by
      rw [periodicBirkhoffSum_def, hint_log_sub]
      congr 1
      rw [← Finset.sum_bij (fun j _ ↦ g j) (fun j hj ↦ hg_bij.mapsTo hj)
        (fun j₁ hj₁ j₂ hj₂ h ↦ hg_bij.injOn hj₁ hj₂ h)
        (fun n hn ↦ let ⟨j, hj, hgj⟩ := hg_bij.surjOn hn; ⟨j, Finset.mem_coe.mpr hj, hgj⟩)
        (fun _ _ ↦ rfl)]
      exact Finset.sum_congr rfl fun j hj ↦ congrArg Real.log (hfract_gj j (Finset.mem_range.mp hj))
    have hsum_saw : periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α
          (((M_hi + b * q₀ : ℕ) : ℝ) * α) q₀ =
        ∑ j ∈ Finset.range q₀, (((j : ℝ) + θ b (g j)) / (q₀ : ℝ) - 1 / 2) := by
      rw [periodicBirkhoffSum_shiftedSawtooth_eq,
        ← Finset.sum_bij (fun j _ ↦ g j) (fun j hj ↦ hg_bij.mapsTo hj)
          (fun j₁ hj₁ j₂ hj₂ h ↦ hg_bij.injOn hj₁ hj₂ h)
          (fun n hn ↦ let ⟨j, hj, hgj⟩ := hg_bij.surjOn hn; ⟨j, Finset.mem_coe.mpr hj, hgj⟩)
          (fun _ _ ↦ rfl)]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hfract_gj j (Finset.mem_range.mp hj)]
    have hgrid := abs_sum_log_convDen_grid_sub_integral_le hα ℓ (ε := fun j ↦ θ b (g j))
      fun j hj ↦ hθ_mem b hb (g j) (hg_mem j hj)
    rw [← hsum_log] at hgrid
    obtain ⟨hH_lo, hH_hi⟩ := harmonic_Ico_bounds hq₀1
    set H_q : ℝ := ∑ j ∈ Finset.Ico 1 q₀, (1 / (j : ℝ))
    set θ₀ : ℝ := θ b (g 0)
    obtain ⟨hθ₀_pos, hθ₀_lt1⟩ := hθ_mem b hb (g 0) (hg_mem 0 (by omega))
    have hθ_harm : |(∑ j ∈ Finset.Ico 1 q₀, (θ b (g j) - 1 / 2) / (j : ℝ)) -
        (θ₀ - 1 / 2) * H_q| ≤ (1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.Ico 1 q₀,
          |(θ b (g j) - 1 / 2) / (j : ℝ) - (θ₀ - 1 / 2) * (1 / (j : ℝ))| ≤
            (1 / (a₀ : ℝ)) * (1 / (j : ℝ)) := fun j hj ↦ by
        obtain ⟨hj1, hjq⟩ := Finset.mem_Ico.mp hj
        have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
        have hrew : (θ b (g j) - 1 / 2) / (j : ℝ) - (θ₀ - 1 / 2) * (1 / (j : ℝ)) =
            (θ b (g j) - θ₀) * (1 / (j : ℝ)) := by field_simp [hjR.ne']; ring
        rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hjR)]
        exact mul_le_mul_of_nonneg_right
          (hθ_diff b hb (g j) (hg_mem j hjq) (g 0) (hg_mem 0 (by omega))) (by positivity)
      calc |∑ j ∈ Finset.Ico 1 q₀,
              ((θ b (g j) - 1 / 2) / (j : ℝ) - (θ₀ - 1 / 2) * (1 / (j : ℝ)))|
          ≤ ∑ j ∈ Finset.Ico 1 q₀, (1 / (a₀ : ℝ)) * (1 / (j : ℝ)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
        _ = (1 / (a₀ : ℝ)) * H_q := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (a₀ : ℝ)) * (1 + Real.log (q₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hH_hi (by positivity)
        _ = (1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) := by ring
    have hH_log : |(θ₀ - 1 / 2) * H_q - (θ₀ - 1 / 2) * Real.log (q₀ : ℝ)| ≤ 1 := by
      rw [← mul_sub, abs_mul]
      have h1 : |θ₀ - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |H_q - Real.log (q₀ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (H_q - Real.log (q₀ : ℝ))]
    have hsaw_approx : |Real.log (q₀ : ℝ) * periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α
          (((M_hi + b * q₀ : ℕ) : ℝ) * α) q₀ - (θ₀ - 1 / 2) * Real.log (q₀ : ℝ)| ≤
        Real.log (q₀ : ℝ) / (a₀ : ℝ) := by
      rw [hsum_saw, ← sum_range_grid_sawtooth_const hq₀1 θ₀, mul_comm _ (Real.log (q₀ : ℝ)),
        ← mul_sub, abs_mul, abs_of_nonneg hlog_q₀_nn, ← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.range q₀,
          |(((j : ℝ) + θ b (g j)) / (q₀ : ℝ) - 1 / 2) -
            (((j : ℝ) + θ₀) / (q₀ : ℝ) - 1 / 2)| ≤ (1 / (a₀ : ℝ)) / (q₀ : ℝ) := fun j hj ↦ by
        have hrew : (((j : ℝ) + θ b (g j)) / (q₀ : ℝ) - 1 / 2) -
            (((j : ℝ) + θ₀) / (q₀ : ℝ) - 1 / 2) = (θ b (g j) - θ₀) / (q₀ : ℝ) := by ring
        rw [hrew, abs_div, abs_of_pos hq₀R]
        exact div_le_div_of_nonneg_right
          (hθ_diff b hb (g j) (hg_mem j (Finset.mem_range.mp hj)) (g 0) (hg_mem 0 (by omega)))
          hq₀R.le
      have hsum_le : |∑ j ∈ Finset.range q₀,
            ((((j : ℝ) + θ b (g j)) / (q₀ : ℝ) - 1 / 2) -
              (((j : ℝ) + θ₀) / (q₀ : ℝ) - 1 / 2))| ≤ 1 / (a₀ : ℝ) := by
        calc |∑ j ∈ Finset.range q₀, _|
            ≤ ∑ _ ∈ Finset.range q₀, ((1 / (a₀ : ℝ)) / (q₀ : ℝ)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
          _ = (q₀ : ℝ) * ((1 / (a₀ : ℝ)) / (q₀ : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = 1 / (a₀ : ℝ) := mul_div_cancel₀ _ hq₀R.ne'
      calc Real.log (q₀ : ℝ) * _
          ≤ Real.log (q₀ : ℝ) * (1 / (a₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le hlog_q₀_nn
        _ = Real.log (q₀ : ℝ) / (a₀ : ℝ) := by ring
    obtain ⟨c0, hc0⟩ := hg_div 0 (by omega)
    have harg0 := hθ_arg b hb (g 0) (hg_mem 0 (by omega))
    have hθ_half : θ₀ / (q₀ : ℝ) ≤ 1 / 2 := (div_le_iff₀ hq₀R).mpr (by linarith)
    have hdist0 : (q₀ : ℝ) * Real.distInt (((g 0 + b * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ)) = θ₀ := by
      have hstep : ((g 0 + b * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ) =
          θ₀ / (q₀ : ℝ) + ((c0 + (b : ℤ) * convNum α ℓ : ℤ) : ℝ) := by
        have hc0' : (a_shift : ℝ) + (g 0 : ℝ) * (convNum α ℓ : ℝ) =
            (c0 : ℝ) * (q₀ : ℝ) + 0 := by simpa using hc0
        dsimp only [θ₀] at *
        field_simp [hq₀R.ne']; push_cast at harg0 ⊢; linarith
      rw [hstep, Real.distInt_add_intCast, distInt_on_first_half_local (by positivity) hθ_half]
      field_simp [hq₀R.ne']
    have habs_logθ : |Real.log θ₀| = -Real.log ((q₀ : ℝ) *
        Real.distInt (((g 0 + b * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ))) := by
      rw [hdist0, abs_of_nonpos (Real.log_nonpos hθ₀_pos.le hθ₀_lt1.le)]
    set S_L : ℝ := periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α
      (((M_hi + b * q₀ : ℕ) : ℝ) * α) q₀
    set S_S : ℝ := Real.log (q₀ : ℝ) * periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α
      (((M_hi + b * q₀ : ℕ) : ℝ) * α) q₀
    set G_j : ℝ := ∑ j ∈ Finset.Ico 1 q₀, (θ b (g j) - 1 / 2) / (j : ℝ)
    have hid : S_L - S_S = (S_L - (G_j + Real.log θ₀)) + (G_j - (θ₀ - 1 / 2) * H_q) +
        ((θ₀ - 1 / 2) * H_q - (θ₀ - 1 / 2) * Real.log (q₀ : ℝ)) -
        (S_S - (θ₀ - 1 / 2) * Real.log (q₀ : ℝ)) + Real.log θ₀ := by ring
    have htri : |S_L - S_S| ≤ |S_L - (G_j + Real.log θ₀)| + |G_j - (θ₀ - 1 / 2) * H_q| +
        |(θ₀ - 1 / 2) * H_q - (θ₀ - 1 / 2) * Real.log (q₀ : ℝ)| +
        |S_S - (θ₀ - 1 / 2) * Real.log (q₀ : ℝ)| + |Real.log θ₀| := by
      rw [hid]
      have t1 := abs_add_le
        ((S_L - (G_j + Real.log θ₀)) + (G_j - (θ₀ - 1 / 2) * H_q) +
          ((θ₀ - 1 / 2) * H_q - (θ₀ - 1 / 2) * Real.log (q₀ : ℝ)) -
          (S_S - (θ₀ - 1 / 2) * Real.log (q₀ : ℝ)))
        (Real.log θ₀)
      have t2 := abs_sub
        ((S_L - (G_j + Real.log θ₀)) + (G_j - (θ₀ - 1 / 2) * H_q) +
          ((θ₀ - 1 / 2) * H_q - (θ₀ - 1 / 2) * Real.log (q₀ : ℝ)))
        (S_S - (θ₀ - 1 / 2) * Real.log (q₀ : ℝ))
      have t3 := abs_add_le
        ((S_L - (G_j + Real.log θ₀)) + (G_j - (θ₀ - 1 / 2) * H_q))
        ((θ₀ - 1 / 2) * H_q - (θ₀ - 1 / 2) * Real.log (q₀ : ℝ))
      have t4 := abs_add_le (S_L - (G_j + Real.log θ₀)) (G_j - (θ₀ - 1 / 2) * H_q)
      linarith only [t1, t2, t3, t4]
    have hdiv_add : (1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) + Real.log (q₀ : ℝ) / (a₀ : ℝ) =
        (1 + 2 * Real.log (q₀ : ℝ)) / (a₀ : ℝ) := by ring
    linarith only [htri, hgrid, hθ_harm, hH_log, hsaw_approx, habs_logθ, hdiv_add]
  have hB_card : (B.card : ℝ) ≤ (a₀ : ℝ) := by
    have h1 : B.card ≤ b_top := (Finset.card_le_card hB_sub).trans_eq (Finset.card_range b_top)
    exact_mod_cast h1.trans hb_le
  have hconst_sum : (B.card : ℝ) * ((1 + 2 * Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 2) ≤
      2 * Real.log (q₀ : ℝ) + 3 * (a₀ : ℝ) := by
    have h1_le_a : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀1
    have h1 : (B.card : ℝ) * ((1 + 2 * Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 2) ≤
        (a₀ : ℝ) * ((1 + 2 * Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hB_card (by positivity)
    have h2 : (a₀ : ℝ) * ((1 + 2 * Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 2) =
        1 + 2 * Real.log (q₀ : ℝ) + 2 * (a₀ : ℝ) := by field_simp [ha₀R.ne']
    linarith
  have hb0 := sum_boundary_distInt_log_le_local hα q hb_le hb_k0 hN_bound hB_sub
    (hg_mem 0 (by omega)) hr₀_pos hr₀_le1 horb_r₀
  have hle_sum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hblock_le)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hle_sum
  linarith

private lemma abs_level_asym_sub_sawtooth_le {α : ℝ} (hα : Irrational α) (q : ℚ)
    {K N ℓ M_hi b_top : ℕ} (hℓK : ℓ ≤ K)
    (hb_le : b_top ≤ cfPartQuotNat α (ℓ + 1))
    (hb_k0 : ℓ = 0 → b_top < cfPartQuotNat α 1)
    (hN_bound : M_hi + b_top * convDen α ℓ ≤ N)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_qK : r₀ ≤ 1 / (4 * (convDen α K : ℝ)))
    (horb_r₀ : ∀ m ∈ Finset.Icc 1 N, r₀ ≤ Real.distInt ((m : ℝ) * α - (q : ℝ))) :
    |periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α
          ((M_hi : ℝ) * α) (b_top * convDen α ℓ) -
        Real.log (convDen α ℓ : ℝ) * periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α
          ((M_hi : ℝ) * α) (b_top * convDen α ℓ)| ≤
      6 * Real.log (convDen α ℓ : ℝ) + 6 * (cfPartQuotNat α (ℓ + 1) : ℝ) +
        2 * (cfPartQuotNat α (ℓ + 1) : ℝ) * (Real.log (8 * (cfPartQuotNat α (ℓ + 1) : ℝ)) + 2) +
        4 * (-Real.log r₀ + 2) := by
  classical
  let q₀ : ℕ := convDen α ℓ
  let a₀ : ℕ := cfPartQuotNat α (ℓ + 1)
  have hq₀1 : 1 ≤ q₀ := one_le_convDen hα ℓ
  have hq₀R : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have ha₀1 : 1 ≤ a₀ := one_le_cfPartQuotNat_succ hα ℓ
  have ha₀R : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀1
  have hqK1 : (1 : ℝ) ≤ (convDen α K : ℝ) := Nat.one_le_cast.mpr (one_le_convDen hα K)
  have hr₀_le1 : r₀ ≤ 1 := hr₀_qK.trans (by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
      (by linarith : 4 ≤ 4 * (convDen α K : ℝ))
    linarith)
  have hlogr₀_nn : 0 ≤ -Real.log r₀ := neg_nonneg.mpr (Real.log_nonpos hr₀_pos.le hr₀_le1)
  have hlogq₀_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hq₀1)
  have hlog8a_nn : 0 ≤ Real.log (8 * (a₀ : ℝ)) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos b_top with rfl | hb_pos
  · simp only [zero_mul, periodicBirkhoffSum_zero, mul_zero, sub_self, abs_zero]
    positivity
  have hsplit_blocks : ∀ (f : ℝ → ℝ) (m : ℕ),
      periodicBirkhoffSum f α ((M_hi : ℝ) * α) (m * q₀) =
        ∑ b ∈ Finset.range m, periodicBirkhoffSum f α (((M_hi + b * q₀ : ℕ) : ℝ) * α) q₀ :=
    fun f m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, periodicBirkhoffSum_add, ih, Finset.sum_range_succ]
        congr 1; congr 1; push_cast; ring
  rw [hsplit_blocks _ b_top, hsplit_blocks _ b_top, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let D_blk : ℕ → ℝ := fun b ↦
    periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α
      (((M_hi + b * q₀ : ℕ) : ℝ) * α) q₀ -
    Real.log (q₀ : ℝ) * periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α
      (((M_hi + b * q₀ : ℕ) : ℝ) * α) q₀
  change |∑ b ∈ Finset.range b_top, D_blk b| ≤ _
  by_cases hq₀_eq1 : q₀ = 1
  · have hterm_q1 : ∀ b ∈ Finset.range b_top,
        |D_blk b| ≤ -Real.log ((q₀ : ℝ) *
          Real.distInt (((1 + b * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ))) + 2 := fun b hb ↦ by
      have hb_lt : b < b_top := Finset.mem_range.mp hb
      have hm_le : 1 + b * q₀ + M_hi ≤ N := by
        have h1 : (b + 1) * q₀ ≤ b_top * q₀ := Nat.mul_le_mul_right q₀ hb_lt
        rw [Nat.succ_mul] at h1
        change M_hi + b_top * q₀ ≤ N at hN_bound
        omega
      have hD_ge := horb_r₀ _ (Finset.mem_Icc.mpr ⟨by omega, hm_le⟩)
      have hfr_ge : r₀ ≤ Int.fract (((1 + b * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ)) :=
        hD_ge.trans (distInt_le_fract_local _)
      have hD_pos : 0 < Real.distInt (((1 + b * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ)) :=
        hr₀_pos.trans_le hD_ge
      have hint_f : ∫ x in Set.Ico (0 : ℝ) 1, Real.log (Int.fract (x - (q : ℝ))) = -1 := by
        let f₀ : ℝ → ℝ := fun x ↦ Real.log (Int.fract x)
        have hf₀_per : Function.Periodic f₀ 1 := fun x ↦ by dsimp only [f₀]; rw [Int.fract_add_one]
        have h0 : ∫ x in Set.Ico (0 : ℝ) 1, f₀ x = -1 := by
          have heq : Set.EqOn f₀ Real.log (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
            dsimp only [f₀]; rw [Int.fract_eq_self.mpr hx]
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heq,
            setIntegral_Ico_eq_intervalIntegral_local _ 0 1 zero_le_one, integral_log]
          simp
        rw [setIntegral_Ico_eq_intervalIntegral_local _ 0 1 zero_le_one,
          intervalIntegral.integral_congr (g := fun x ↦ f₀ (x + -(q : ℝ)))
            (fun x _ ↦ by dsimp only [f₀]; rw [sub_eq_add_neg]),
          intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 (-(q : ℝ)),
          hf₀_per.intervalIntegral_add_eq (-(q : ℝ)) 0, zero_add,
          ← setIntegral_Ico_eq_intervalIntegral_local f₀ 0 1 zero_le_one, h0]
      dsimp only [D_blk]
      rw [hq₀_eq1, Nat.cast_one, Real.log_one, zero_mul, sub_zero, periodicBirkhoffSum_one,
        hint_f, one_mul]
      have harg_eq : α + ((M_hi + b * 1 : ℕ) : ℝ) * α - (q : ℝ) =
          ((1 + b * 1 + M_hi : ℕ) : ℝ) * α - (q : ℝ) := by push_cast; ring
      rw [harg_eq]
      have hD_pos1 : 0 < Real.distInt (((1 + b * 1 + M_hi : ℕ) : ℝ) * α - (q : ℝ)) :=
        hq₀_eq1 ▸ hD_pos
      have hfr_ge1 : r₀ ≤ Int.fract (((1 + b * 1 + M_hi : ℕ) : ℝ) * α - (q : ℝ)) :=
        hq₀_eq1 ▸ hfr_ge
      have hlog_le : Real.log (Real.distInt (((1 + b * 1 + M_hi : ℕ) : ℝ) * α - (q : ℝ))) ≤
          Real.log (Int.fract (((1 + b * 1 + M_hi : ℕ) : ℝ) * α - (q : ℝ))) :=
        Real.log_le_log hD_pos1 (distInt_le_fract_local _)
      have hlog_np : Real.log (Int.fract (((1 + b * 1 + M_hi : ℕ) : ℝ) * α - (q : ℝ))) ≤ 0 :=
        Real.log_nonpos (hr₀_pos.trans_le hfr_ge1).le (Int.fract_lt_one _).le
      have htri := abs_sub (Real.log (Int.fract (((1 + b * 1 + M_hi : ℕ) : ℝ) * α - (q : ℝ)))) (-1)
      rw [abs_neg, abs_one, abs_of_nonpos hlog_np] at htri
      linarith
    have hbd := sum_boundary_distInt_log_le_local hα q hb_le hb_k0 hN_bound
      (Finset.Subset.refl (Finset.range b_top)) (n_star := 1)
      (Finset.mem_Icc.mpr ⟨le_rfl, hq₀1⟩) hr₀_pos hr₀_le1 horb_r₀
    have hsum1 := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_q1).trans hbd)
    change |∑ b ∈ Finset.range b_top, D_blk b| ≤
      (a₀ : ℝ) * (Real.log (8 * (a₀ : ℝ)) + 2) + (-Real.log r₀ + 2) at hsum1
    nlinarith
  have hq₀2 : 2 ≤ q₀ := by omega
  let Δ : ℝ := cfApproxDist α ℓ
  have hΔ_pos : 0 < Δ := cfApproxDist_pos hα ℓ
  have hq₀Δ_lt : (q₀ : ℝ) * Δ < 1 / (a₀ : ℝ) := by
    have hΔ_lt : Δ < 1 / (convDen α (ℓ + 1) : ℝ) := cfApproxDist_lt_one_div_convDen hα ℓ
    have hq1_ge : (a₀ : ℝ) * (q₀ : ℝ) ≤ (convDen α (ℓ + 1) : ℝ) := by
      dsimp only [a₀, q₀]
      exact_mod_cast (by rw [convDen_succ_eq]; exact Nat.le_add_right _ _ :
        cfPartQuotNat α (ℓ + 1) * convDen α ℓ ≤ convDen α (ℓ + 1))
    calc (q₀ : ℝ) * Δ
        < (q₀ : ℝ) * (1 / (convDen α (ℓ + 1) : ℝ)) := mul_lt_mul_of_pos_left hΔ_lt hq₀R
      _ ≤ (q₀ : ℝ) * (1 / ((a₀ : ℝ) * (q₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hq1_ge) hq₀R.le
      _ = 1 / (a₀ : ℝ) := by field_simp [hq₀R.ne', (zero_lt_one.trans_le ha₀R).ne']
  have hα_err : (q₀ : ℝ) * α = (convNum α ℓ : ℝ) + (-1 : ℝ) ^ ℓ * Δ := by
    have hsign := cfApproxDist_eq_neg_one_pow_mul hα ℓ
    have hsq : (-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ ℓ = 1 := by rw [← mul_pow]; norm_num
    have hmul : (q₀ : ℝ) * α - (convNum α ℓ : ℝ) = (-1 : ℝ) ^ ℓ * Δ := by
      dsimp only [q₀, Δ]; rw [hsign, ← mul_assoc, hsq, one_mul]
    linarith
  let m_sh : ℤ := ⌊(q₀ : ℝ) * ((M_hi : ℝ) * α - (q : ℝ))⌋
  let r' : ℝ := Int.fract ((q₀ : ℝ) * ((M_hi : ℝ) * α - (q : ℝ)))
  have hr'_mem : 0 ≤ r' ∧ r' < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hm_eq : (q₀ : ℝ) * ((M_hi : ℝ) * α - (q : ℝ)) = (m_sh : ℝ) + r' :=
    (Int.floor_add_fract _).symm
  have hB3_single : ∀ b < b_top,
      |D_blk b| ≤ 2 * Real.log (q₀ : ℝ) + 2 * (-Real.log r₀) + 1 := fun b hb_lt ↦ by
    have horb_b : ∀ n ∈ Finset.Icc 1 q₀,
        r₀ ≤ Real.distInt ((n : ℝ) * α + ((M_hi + b * q₀ : ℕ) : ℝ) * α - (q : ℝ)) := fun n hn ↦ by
      obtain ⟨hn1, hnq⟩ := Finset.mem_Icc.mp hn
      have hm_le : n + b * q₀ + M_hi ≤ N := by
        have h1 : (b + 1) * q₀ ≤ b_top * q₀ := Nat.mul_le_mul_right q₀ hb_lt
        rw [Nat.succ_mul] at h1
        change n ≤ q₀ at hnq
        change M_hi + b_top * q₀ ≤ N at hN_bound
        omega
      rw [show (n : ℝ) * α + ((M_hi + b * q₀ : ℕ) : ℝ) * α - (q : ℝ) =
        ((n + b * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ) by push_cast; ring]
      exact horb_r₀ _ (Finset.mem_Icc.mpr ⟨by omega, hm_le⟩)
    have h1 := abs_periodicBirkhoffSum_log_fract_convDen_le hα q hℓK
      (((M_hi + b * q₀ : ℕ) : ℝ) * α) hr₀_pos hr₀_qK horb_b
    have h2 : |Real.log (q₀ : ℝ) * periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α
        (((M_hi + b * q₀ : ℕ) : ℝ) * α) q₀| ≤ 2 * Real.log (q₀ : ℝ) := by
      rw [abs_mul, abs_of_nonneg hlogq₀_nn]
      have hsaw_bd := abs_periodicBirkhoffSum_shiftedSawtooth_convDen_le hα (q : ℝ)
        (((M_hi + b * q₀ : ℕ) : ℝ) * α) ℓ
      linarith [mul_le_mul_of_nonneg_left hsaw_bd hlogq₀_nn]
    exact (abs_sub _ _).trans (by linarith)
  let sgn : ℝ := (-1 : ℝ) ^ ℓ
  have hsgn_eq : sgn = 1 ∨ sgn = -1 := by
    rcases Nat.even_or_odd ℓ with hev | hodd
    · exact Or.inl hev.neg_one_pow
    · exact Or.inr hodd.neg_one_pow
  let step : ℝ := sgn * ((q₀ : ℝ) * Δ)
  let d : ℕ → ℝ := fun b ↦ r' + (b : ℝ) * step
  let p₁ : ℕ → Prop := fun b ↦ if sgn = 1 then d (b + 1) < 1 else 0 < d (b + 1)
  let p₂ : ℕ → Prop := fun b ↦ if sgn = 1 then 1 < d b else d b < 0
  let B₁ : Finset ℕ := (Finset.range b_top).filter p₁
  let B₂ : Finset ℕ := (Finset.range b_top).filter p₂
  let B₃ : Finset ℕ := (Finset.range b_top).filter fun b ↦ ¬ p₁ b ∧ ¬ p₂ b
  have hdb_val : ∀ b : ℕ, (q₀ : ℝ) * (((M_hi : ℝ) + (b : ℝ) * (q₀ : ℝ)) * α - (q : ℝ)) =
      (m_sh : ℝ) + (b : ℝ) * (convNum α ℓ : ℝ) * (q₀ : ℝ) + d b := fun b ↦ by
    dsimp only [d, step]
    calc (q₀ : ℝ) * (((M_hi : ℝ) + (b : ℝ) * (q₀ : ℝ)) * α - (q : ℝ))
        = (q₀ : ℝ) * ((M_hi : ℝ) * α - (q : ℝ)) +
            (b : ℝ) * (q₀ : ℝ) * ((q₀ : ℝ) * α) := by ring
      _ = ((m_sh : ℝ) + r') + (b : ℝ) * (q₀ : ℝ) * ((convNum α ℓ : ℝ) + sgn * Δ) := by
          rw [hm_eq, hα_err]
      _ = _ := by ring
  have hcard_B3 : B₃.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ ?_
    obtain ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp hb₂
    by_contra hne
    have hqΔ_pos : 0 < (q₀ : ℝ) * Δ := by positivity
    suffices haux : ∀ u v : ℕ, u < v → ¬ p₁ u → ¬ p₂ u → ¬ p₁ v → ¬ p₂ v → False by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact haux b₁ b₂ hlt h1a h1b h2a h2b
      · exact haux b₂ b₁ hgt h2a h2b h1a h1b
    intro u v huv hu1 _ _ hv2
    have hle : ((u + 1 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    rcases hsgn_eq with h1 | hm1
    · simp only [p₁, p₂, h1, ↓reduceIte] at hu1 hv2
      have hd_le : d (u + 1) ≤ d v := by
        dsimp only [d, step]; rw [h1, one_mul]
        linarith [mul_le_mul_of_nonneg_right hle hqΔ_pos.le]
      have hdv : d v = 1 := by linarith
      exact absurd_of_linear_eq_int_local hα q hq₀1 (by omega : 1 ≤ v) m_sh (convNum α ℓ) 1
        (by simpa [hdv] using hdb_val v)
    · have hne1 : sgn ≠ 1 := by linarith
      simp only [p₁, p₂, hne1, ↓reduceIte] at hu1 hv2
      have hd_le : d v ≤ d (u + 1) := by
        dsimp only [d, step]; rw [hm1, neg_one_mul]
        linarith [mul_le_mul_of_nonneg_right hle hqΔ_pos.le]
      have hdv : d v = 0 := by linarith
      exact absurd_of_linear_eq_int_local hα q hq₀1 (by omega : 1 ≤ v) m_sh (convNum α ℓ) 0
        (by simpa [hdv] using hdb_val v)
  have hdisj12 : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ by
    have h1 := (Finset.mem_filter.mp hb₁).2
    have h2 := (Finset.mem_filter.mp hb₂).2
    rcases hsgn_eq with hs | hs
    · simp only [p₁, p₂, hs, ↓reduceIte] at h1 h2
      have hlt : d b < d (b + 1) := by
        dsimp only [d, step]; rw [hs, one_mul]; push_cast; nlinarith [mul_pos hq₀R hΔ_pos]
      linarith
    · have hne1 : sgn ≠ 1 := by linarith
      simp only [p₁, p₂, hne1, ↓reduceIte] at h1 h2
      have hlt : d (b + 1) < d b := by
        dsimp only [d, step]; rw [hs, neg_one_mul]; push_cast; nlinarith [mul_pos hq₀R hΔ_pos]
      linarith
  have hdisj12_3 : Disjoint (B₁ ∪ B₂) B₃ := Finset.disjoint_left.mpr fun b hb12 hb3 ↦ by
    obtain ⟨_, h3a, h3b⟩ := Finset.mem_filter.mp hb3
    rcases Finset.mem_union.mp hb12 with h1 | h2
    · exact h3a (Finset.mem_filter.mp h1).2
    · exact h3b (Finset.mem_filter.mp h2).2
  have hcov : Finset.range b_top = (B₁ ∪ B₂) ∪ B₃ := by
    ext b; simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb
      by_cases h1 : p₁ b
      · exact Or.inl (Or.inl ⟨hb, h1⟩)
      · by_cases h2 : p₂ b
        · exact Or.inl (Or.inr ⟨hb, h2⟩)
        · exact Or.inr ⟨hb, h1, h2⟩
    · rintro ((⟨hb, _⟩ | ⟨hb, _⟩) | ⟨hb, _⟩) <;> exact hb
  have htop_lt : ∀ b < b_top, ∀ n ∈ Finset.Icc 1 q₀, ((b : ℝ) * (q₀ : ℝ) + (n : ℝ)) * Δ < 1 := by
    intro b hb_lt n hn
    have hnq : (n : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hb_add1 : (b : ℝ) + 1 ≤ (a₀ : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hb_lt).trans hb_le
    calc ((b : ℝ) * (q₀ : ℝ) + (n : ℝ)) * Δ
        ≤ ((b : ℝ) + 1) * ((q₀ : ℝ) * Δ) := by
          have := mul_le_mul_of_nonneg_right
            (by linarith : (b : ℝ) * (q₀ : ℝ) + (n : ℝ) ≤ ((b : ℝ) + 1) * (q₀ : ℝ)) hΔ_pos.le
          linarith
      _ ≤ (a₀ : ℝ) * ((q₀ : ℝ) * Δ) := mul_le_mul_of_nonneg_right hb_add1 (by positivity)
      _ < (a₀ : ℝ) * (1 / (a₀ : ℝ)) := mul_lt_mul_of_pos_left hq₀Δ_lt (by positivity)
      _ = 1 := by field_simp [(zero_lt_one.trans_le ha₀R).ne']
  have harg_gen : ∀ (k_sh : ℤ) (b n : ℕ),
      (q₀ : ℝ) * (((n + b * q₀ + M_hi : ℕ) : ℝ) * α - (q : ℝ)) =
        ((m_sh + k_sh : ℤ) : ℝ) + (n : ℝ) * (convNum α ℓ : ℝ) +
          ((b : ℤ) * convNum α ℓ : ℤ) * (q₀ : ℝ) +
          (d b - (k_sh : ℝ) + sgn * ((n : ℝ) * Δ)) := fun k_sh b n ↦ by
    dsimp only [d, step]; push_cast
    calc (q₀ : ℝ) * (((n : ℝ) + (b : ℝ) * (q₀ : ℝ) + (M_hi : ℝ)) * α - (q : ℝ))
        = (q₀ : ℝ) * ((M_hi : ℝ) * α - (q : ℝ)) +
            ((n : ℝ) + (b : ℝ) * (q₀ : ℝ)) * ((q₀ : ℝ) * α) := by ring
      _ = ((m_sh : ℝ) + r') +
            ((n : ℝ) + (b : ℝ) * (q₀ : ℝ)) * ((convNum α ℓ : ℝ) + sgn * Δ) := by
          rw [hm_eq, hα_err]
      _ = _ := by ring
  have hdiff_gen : ∀ (c : ℝ) (n₁ n₂ : ℕ),
      n₁ ∈ Finset.Icc 1 q₀ → n₂ ∈ Finset.Icc 1 q₀ →
      |(c + sgn * ((n₁ : ℝ) * Δ)) - (c + sgn * ((n₂ : ℝ) * Δ))| ≤ 1 / (a₀ : ℝ) := by
    intro c n₁ n₂ hn₁ hn₂
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hn₁
    obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hn₂
    have hEq : (c + sgn * ((n₁ : ℝ) * Δ)) - (c + sgn * ((n₂ : ℝ) * Δ)) =
        sgn * (((n₁ : ℝ) - (n₂ : ℝ)) * Δ) := by ring
    have hsgn_abs : |sgn| = 1 := by rcases hsgn_eq with h | h <;> simp [h]
    rw [hEq, abs_mul, hsgn_abs, one_mul, abs_mul, abs_of_pos hΔ_pos]
    have habs_n : |(n₁ : ℝ) - (n₂ : ℝ)| ≤ (q₀ : ℝ) := by
      rw [abs_le]; constructor <;>
        linarith [show (1 : ℝ) ≤ (n₁ : ℝ) by exact_mod_cast h1a,
          show (n₁ : ℝ) ≤ (q₀ : ℝ) by exact_mod_cast h1b,
          show (1 : ℝ) ≤ (n₂ : ℝ) by exact_mod_cast h2a,
          show (n₂ : ℝ) ≤ (q₀ : ℝ) by exact_mod_cast h2b]
    exact (mul_le_mul_of_nonneg_right habs_n hΔ_pos.le).trans hq₀Δ_lt.le
  rw [hcov, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
  have hB1_le := abs_sum_nonwrapping_asym_sawtooth_le hα q hq₀2 hb_le hb_k0 hN_bound
    (B := B₁) (Finset.filter_subset p₁ _) m_sh (θ := fun b n ↦ d b + sgn * ((n : ℝ) * Δ))
    (fun b hb n hn ↦ by
      obtain ⟨hn1, hnq⟩ := Finset.mem_Icc.mp hn
      have hp1 : p₁ b := (Finset.mem_filter.mp hb).2
      have hnΔ_pos : 0 < (n : ℝ) * Δ := mul_pos (Nat.cast_pos.mpr hn1) hΔ_pos
      have hnΔ_le : (n : ℝ) * Δ ≤ (q₀ : ℝ) * Δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hnq) hΔ_pos.le
      rcases hsgn_eq with hs | hs
      · simp only [p₁, hs, ↓reduceIte] at hp1
        have hstep_eq : d (b + 1) = d b + (q₀ : ℝ) * Δ := by
          dsimp only [d, step]; rw [hs, one_mul]; push_cast; ring
        have hdb_nn : 0 ≤ d b := by dsimp only [d, step]; rw [hs, one_mul]; positivity
        rw [hs, one_mul]; exact ⟨by linarith, by linarith⟩
      · have hne1 : sgn ≠ 1 := by linarith
        simp only [p₁, hne1, ↓reduceIte] at hp1
        have hstep_eq : d (b + 1) = d b - (q₀ : ℝ) * Δ := by
          dsimp only [d, step]; rw [hs, neg_one_mul]; push_cast; ring
        have hdb_lt1 : d b < 1 := by
          dsimp only [d, step]; rw [hs, neg_one_mul]
          linarith [hr'_mem.2, mul_nonneg (Nat.cast_nonneg b) (mul_nonneg hq₀R.le hΔ_pos.le)]
        rw [hs, neg_one_mul]; exact ⟨by linarith, by linarith⟩)
    (fun b _ n₁ hn₁ n₂ hn₂ ↦ hdiff_gen (d b) n₁ n₂ hn₁ hn₂)
    (fun b _ n _ ↦ by simpa using harg_gen 0 b n)
    hr₀_pos hr₀_le1 horb_r₀
  let k₂ : ℤ := if sgn = 1 then 1 else -1
  have hB2_le := abs_sum_nonwrapping_asym_sawtooth_le hα q hq₀2 hb_le hb_k0 hN_bound
    (B := B₂) (Finset.filter_subset p₂ _) (m_sh + k₂)
    (θ := fun b n ↦ (d b - (k₂ : ℝ)) + sgn * ((n : ℝ) * Δ))
    (fun b hb n hn ↦ by
      obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
      have hb_lt : b < b_top := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hp2 : p₂ b := (Finset.mem_filter.mp hb).2
      have hnΔ_pos : 0 < (n : ℝ) * Δ := mul_pos (Nat.cast_pos.mpr hn1) hΔ_pos
      have htop := htop_lt b hb_lt n hn
      rcases hsgn_eq with hs | hs
      · simp only [p₂, k₂, hs, ↓reduceIte] at hp2 ⊢
        rw [one_mul, Int.cast_one]
        dsimp only [d, step] at hp2 ⊢; rw [hs, one_mul] at hp2 ⊢
        exact ⟨by linarith, by linarith [hr'_mem.2]⟩
      · have hne1 : sgn ≠ 1 := by linarith
        simp only [p₂, k₂, hne1, ↓reduceIte] at hp2 ⊢
        rw [hs, neg_one_mul, Int.cast_neg, Int.cast_one]
        dsimp only [d, step] at hp2 ⊢; rw [hs, neg_one_mul] at hp2 ⊢
        exact ⟨by linarith [hr'_mem.1], by linarith⟩)
    (fun b _ n₁ hn₁ n₂ hn₂ ↦ hdiff_gen (d b - (k₂ : ℝ)) n₁ n₂ hn₁ hn₂)
    (fun b _ n _ ↦ harg_gen k₂ b n)
    hr₀_pos hr₀_le1 horb_r₀
  have hB3_le : |∑ b ∈ B₃, D_blk b| ≤ 2 * Real.log (q₀ : ℝ) + 2 * (-Real.log r₀) + 1 := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard_B3 with ⟨b₀, hsub⟩
    by_cases hne : B₃.Nonempty
    · obtain ⟨b, hb⟩ := hne
      have hb_eq : b = b₀ := Finset.mem_singleton.mp (hsub hb)
      have hS_eq : B₃ = {b₀} := Finset.Subset.antisymm hsub
        (Finset.singleton_subset_iff.mpr (hb_eq ▸ hb))
      rw [hS_eq, Finset.sum_singleton]
      exact hB3_single b₀ (Finset.mem_range.mp (Finset.mem_filter.mp (hb_eq ▸ hb)).1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]; positivity
  have htri1 := abs_add_le ((∑ b ∈ B₁, D_blk b) + ∑ b ∈ B₂, D_blk b) (∑ b ∈ B₃, D_blk b)
  have htri2 := abs_add_le (∑ b ∈ B₁, D_blk b) (∑ b ∈ B₂, D_blk b)
  dsimp only [D_blk, q₀, a₀] at hB1_le hB2_le hB3_le htri1 htri2 ⊢
  linarith

/-- Deterministic comparison across all Ostrowski levels `ℓ < K - 1` (`16 ≤ K`) between
`S_{N'}(x ↦ Real.log (Int.fract (x - q)), α, (b * q_{K-1}) * α)` and the `log q_ℓ`-weighted
shifted sawtooth Ostrowski sum, with uniform error `O_q(K^2 + K * (L_prev + L_cut + 1))`. -/
theorem abs_periodicBirkhoffSum_log_fract_sub_ostrowski_sawtooth_le {α : ℝ} (hα : Irrational α)
    (q : ℚ) {K b N' : ℕ} (hK16 : 16 ≤ K) (hN' : N' < convDen α (K - 1))
    (hN_lt : b * convDen α (K - 1) + N' < convDen α K)
    (hsum_pref : ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
      2 * (K : ℝ) * Real.log (K : ℝ)) :
    |periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α
          (((b * convDen α (K - 1) : ℕ) : ℝ) * α) N' -
        ∑ ℓ ∈ Finset.range (K - 1),
          Real.log (convDen α ℓ : ℝ) *
            periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α
              (((ostrowskiUpperTail α K b N' (ℓ + 1) : ℕ) : ℝ) * α)
              (ostrowskiDigit α N' ℓ * convDen α ℓ)| ≤
      88 * (K : ℝ) ^ 2 + (K : ℝ) * (6 * Real.log (convDen α (K - 1) : ℝ) +
        4 * Real.log (4 * (q.den : ℝ) * (convDen α (K + 2 * q.den + 1) : ℝ)) + 8) := by
  have hK1 : 1 ≤ K := by omega
  have hKR : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
  have hlogK_ge2 : 2 ≤ Real.log (K : ℝ) := two_le_log_of_sixteen_le hK16
  have hlogK_le_K : Real.log (K : ℝ) ≤ (K : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hKL : ((K - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
    rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hadm := isOstrowskiAdmissible_ostrowskiDigit hKL hN'
  obtain ⟨r₀, hr₀_pos, hr₀_qK, horb_r₀, hlog_r₀⟩ := exists_cutoff_radius_bounds hα q hN_lt
  set L_prev : ℝ := Real.log (convDen α (K - 1) : ℝ)
  set L_cut : ℝ := Real.log (4 * (q.den : ℝ) * (convDen α (K + 2 * q.den + 1) : ℝ))
  have hL_prev_nn : 0 ≤ L_prev := Real.log_nonneg (Nat.one_le_cast.mpr (one_le_convDen hα _))
  have hL_cut_nn : 0 ≤ L_cut := by
    have hq1 : (1 : ℝ) ≤ (q.den : ℝ) := Nat.one_le_cast.mpr q.pos
    have hc1 : (1 : ℝ) ≤ (convDen α (K + 2 * q.den + 1) : ℝ) :=
      Nat.one_le_cast.mpr (one_le_convDen hα _)
    exact Real.log_nonneg (by nlinarith)
  rw [periodicBirkhoffSum_eq_sum_ostrowskiUpperTail hα _ hK1 b hN', ← Finset.sum_sub_distrib]
  have hterm_le : ∀ ℓ ∈ Finset.range (K - 1),
      |periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α
            (((ostrowskiUpperTail α K b N' (ℓ + 1) : ℕ) : ℝ) * α)
            (ostrowskiDigit α N' ℓ * convDen α ℓ) -
          Real.log (convDen α ℓ : ℝ) *
            periodicBirkhoffSum (shiftedSawtooth (q : ℝ)) α
              (((ostrowskiUpperTail α K b N' (ℓ + 1) : ℕ) : ℝ) * α)
              (ostrowskiDigit α N' ℓ * convDen α ℓ)| ≤
        11 * (cfPartQuotNat α (ℓ + 1) : ℝ) * Real.log (K : ℝ) +
          (6 * L_prev + 4 * L_cut + 8) := fun ℓ hℓ ↦ by
    have hℓ_lt : ℓ < K - 1 := Finset.mem_range.mp hℓ
    have hN_bound : ostrowskiUpperTail α K b N' (ℓ + 1) +
        ostrowskiDigit α N' ℓ * convDen α ℓ ≤ b * convDen α (K - 1) + N' := by
      rw [← ostrowskiUpperTail_step α b N' hℓ_lt, ← ostrowskiUpperTail_zero hα hK1 b hN',
        ostrowskiUpperTail_def, ostrowskiUpperTail_def]
      exact Nat.add_le_add_left
        (Finset.sum_le_sum_of_subset fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le j,
          (Finset.mem_Ico.mp hj).2⟩) _
    have hlev := abs_level_asym_sub_sawtooth_le hα q (by omega : ℓ ≤ K)
      (hadm.2.1 ℓ hℓ_lt) (fun h0 ↦ by simpa [h0] using hadm.1 (by omega))
      hN_bound hr₀_pos hr₀_qK horb_r₀
    have hq_mono : Real.log (convDen α ℓ : ℝ) ≤ L_prev :=
      Real.log_le_log (Nat.cast_pos.mpr (one_le_convDen hα ℓ))
        (Nat.cast_le.mpr (convDen_mono_of_le_cfLength (by omega) hKL))
    have ha_pos : (0 : ℝ) < (cfPartQuotNat α (ℓ + 1) : ℝ) :=
      Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
    have ha_ub : (cfPartQuotNat α (ℓ + 1) : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by
      have hmem : ℓ + 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle_sum : (cfPartQuotNat α (ℓ + 1) : ℝ) ≤
          ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
      nlinarith [hle_sum.trans hsum_pref, mul_le_mul_of_nonneg_left hlogK_le_K
        (by positivity : 0 ≤ 2 * (K : ℝ))]
    have hlog8 := log_eight_mul_le_three_mul_log hK16 ha_pos ha_ub
    have ha_part : 6 * (cfPartQuotNat α (ℓ + 1) : ℝ) +
        2 * (cfPartQuotNat α (ℓ + 1) : ℝ) * (Real.log (8 * (cfPartQuotNat α (ℓ + 1) : ℝ)) + 2) ≤
        11 * (cfPartQuotNat α (ℓ + 1) : ℝ) * Real.log (K : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog8
        (by positivity : 0 ≤ 2 * (cfPartQuotNat α (ℓ + 1) : ℝ))
      nlinarith
    linarith
  have hsum_abs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_abs
  have hbij_pref : ∑ ℓ ∈ Finset.range (K - 1),
        (11 * (cfPartQuotNat α (ℓ + 1) : ℝ) * Real.log (K : ℝ)) =
      11 * ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) * Real.log (K : ℝ) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Nat.cast_sum]
    congr 2
    exact Finset.sum_bij (fun ℓ _ ↦ ℓ + 1)
      (fun ℓ hℓ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hℓ; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
        by have := Finset.mem_Icc.mp hi; omega⟩)
      (fun _ _ ↦ rfl)
  have hpref_sq : 11 * ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) *
      Real.log (K : ℝ) ≤ 88 * (K : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hsum_pref (by linarith : 0 ≤ Real.log (K : ℝ))
    have hsq4 := log_sq_le_four_mul (by linarith : (1 : ℝ) ≤ (K : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hsq4 (by positivity : 0 ≤ 2 * (K : ℝ))
    nlinarith [show 2 * (K : ℝ) * Real.log (K : ℝ) * Real.log (K : ℝ) =
      2 * (K : ℝ) * (Real.log (K : ℝ)) ^ 2 by ring]
  have hkm1_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K 1)
  have hconst_le := mul_le_mul_of_nonneg_right hkm1_le
    (by positivity : 0 ≤ 6 * L_prev + 4 * L_cut + 8)
  linarith [hbij_pref ▸ hsum_abs]

end AsymLogSawtoothComparison

end Papers.arxiv_2303_15992
