module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, "Closed-form
   expressions for the pure time delay in terms of the input and output Laguerre spectra",
   arXiv:2306.11805, https://arxiv.org/abs/2306.11805. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11805.MarkovHankel

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Repaired Continuous-Time Shifted Hankel Matrix Rank Theorem (`\label{th:Markov}`)

This module proves the repaired continuous-time rank theorem in Proposition `\label{th:Markov}`
(`closed_delay.tex`, lines 223--270):

* `Papers.«arxiv-2306.11805».rank_shiftedHankelMatrix_contDelayMarkov`: in continuous time,
  `rank ℋ_n^{(1)}(κ) = n` for all `0 < κ` and `n : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2306_11805

open Finset Matrix

/-- A square real matrix `A : Matrix (Fin n) (Fin n) ℝ` has full rank `n` iff `A.det ≠ 0`. -/
lemma matrix_rank_eq_iff_det_ne_zero' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.rank = n ↔ A.det ≠ 0 := by
  constructor
  · intro hrank hdet
    obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hker_mem : v ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.mpr hAv
    have hspan_le : Submodule.span ℝ ({v} : Set (Fin n → ℝ)) ≤ LinearMap.ker A.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker_mem)
    have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (Fin n → ℝ))) = 1 :=
        finrank_span_singleton hv0
      linarith [Submodule.finrank_mono hspan_le]
    have hrn := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = n at hrn
    omega
  · intro hdet
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet

/-- Coefficient of a finite sum of real polynomials. -/
lemma finset_sum_coeff {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℝ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hsum_int : ∀ t : Finset ι,
      (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) MeasureTheory.volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert d t hd ih' =>
      intro ht
      simp_rw [Finset.sum_insert hd]
      exact (ht _ (Finset.mem_insert_self _ _)).add
        (ih' fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    rw [intervalIntegral.integral_add (hf _ (Finset.mem_insert_self _ _))
        (hsum_int _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Hockey-stick identity on `Finset.Ico`: `∑ s ∈ Ico (r - 1) d, s.choose (r - 1) = d.choose r`. -/
lemma sum_Ico_choose_eq' {r d : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    ∑ s ∈ Finset.Ico (r - 1) d, s.choose (r - 1) = d.choose r := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le hrd with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : r - 1 ≤ d), ih (by omega)]
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      simp [Nat.choose_succ_succ, add_comm]

private lemma euler_beta_nat_integral (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow]
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [ha1]
    ring
  | succ b ih =>
    have hsplit : ∀ x : ℝ,
        x ^ a * (1 - x) ^ (b + 1) = x ^ a * (1 - x) ^ b - x ^ (a + 1) * (1 - x) ^ b := by
      intro x
      rw [pow_succ, pow_succ]
      ring
    simp_rw [hsplit]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ x ^ a * (1 - x) ^ b)
        MeasureTheory.volume 0 1 :=
      (Continuous.mul (continuous_pow a)
        ((continuous_const.sub continuous_id).pow b)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (a + 1) * (1 - x) ^ b)
        MeasureTheory.volume 0 1 :=
      (Continuous.mul (continuous_pow (a + 1))
        ((continuous_const.sub continuous_id).pow b)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hint1 hint2, ih a, ih (a + 1)]
    have heq' : a + (b + 1) + 1 = a + 1 + b + 1 := by omega
    rw [heq']
    have hfac1 : ((a + 1 + b + 1).factorial : ℝ) =
        ((a : ℝ) + (b : ℝ) + 2) * ((a + b + 1).factorial : ℝ) := by
      have heq : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
      rw [heq, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hfac2 : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hfac3 : ((b + 1).factorial : ℝ) = ((b : ℝ) + 1) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hden1 : ((a + b + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden2 : ((a + 1 + b + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac1, hfac2, hfac3]
    field_simp [hden1, hden2]
    ring

private lemma laguerreNegOne_succ_vandermonde (κ : ℝ) (i j : ℕ) :
    laguerreNegOne (i + j + 1) κ =
      ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1),
        (i.choose a : ℝ) * (j.choose b : ℝ) *
          (κ ^ (a + b + 1) / ((a + b + 1).factorial : ℝ)) := by
  rw [laguerreNegOne_eq_sum_Icc (by omega : 1 ≤ i + j + 1) κ]
  have hshift : (∑ n ∈ Finset.Icc 1 (i + j + 1),
        (1 / (n.factorial : ℝ)) *
          (((i + j + 1 - 1).choose (i + j + 1 - n) : ℕ) : ℝ) * κ ^ n) =
      ∑ r ∈ range (i + j + 1),
        (((i + j).choose r : ℕ) : ℝ) * (κ ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
    refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_Icc] at hn₁ hn₂
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have hsub : i + j + 1 - 1 = i + j := rfl
      have hsymm : (i + j).choose (i + j + 1 - n) = (i + j).choose (n - 1) := by
        have ha := Nat.choose_symm (by omega : n - 1 ≤ i + j)
        have hidx : i + j - (n - 1) = i + j + 1 - n := by omega
        rw [hidx] at ha
        exact ha
      have hn1 : n - 1 + 1 = n := by omega
      rw [hsub, hsymm, hn1]
      ring
  rw [hshift]
  have hvand : ∀ r : ℕ, (((i + j).choose r : ℕ) : ℝ) =
      ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1),
        if a + b = r then (i.choose a : ℝ) * (j.choose b : ℝ) else 0 := by
    intro r
    rw [Nat.add_choose_eq, Nat.cast_sum, ← Finset.sum_product']
    have hfilt : (∑ x ∈ range (i + 1) ×ˢ range (j + 1),
          if x.1 + x.2 = r then (i.choose x.1 : ℝ) * (j.choose x.2 : ℝ) else 0) =
        ∑ x ∈ (range (i + 1) ×ˢ range (j + 1)).filter (fun x ↦ x.1 + x.2 = r),
          (i.choose x.1 : ℝ) * (j.choose x.2 : ℝ) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    symm
    refine Finset.sum_subset_zero_on_sdiff (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (fun _ _ ↦ by push_cast; rfl)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      exact Finset.mem_antidiagonal.mpr hx.2
    · simp only [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, not_and] at hx
      have hnot : ¬ (x.1 < i + 1 ∧ x.2 < j + 1) := fun h ↦ hx.2 h hx.1
      push_cast
      by_cases hxi : x.1 < i + 1
      · have hxj : j < x.2 := by omega
        rw [Nat.choose_eq_zero_of_lt hxj, Nat.cast_zero, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : i < x.1), Nat.cast_zero, zero_mul]
  simp_rw [hvand, Finset.sum_mul]
  rw [Finset.sum_comm (s := range (i + j + 1)) (t := range (i + 1))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_comm (s := range (i + j + 1)) (t := range (j + 1))]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hab : a + b ∈ range (i + j + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (a + b)]
  · simp
  · intro r _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact absurd hab hnot

private lemma upper_binom_vec_eq_zero {n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ a : Fin n, ∑ j : Fin n, (j.1.choose a.1 : ℝ) * c j = 0) :
    c = 0 := by
  ext j
  induction hm : n - 1 - j.1 using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    have hca := hc j
    rw [Finset.sum_eq_single j] at hca
    · simp only [Nat.choose_self, Nat.cast_one, one_mul] at hca
      exact hca
    · intro l _ hlj
      by_cases hlt : l.1 < j.1
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
      · have hgt : j.1 < l.1 := by
          have hne : l.1 ≠ j.1 := Fin.val_ne_of_ne hlj
          omega
        have hj1 : j.1 < n := j.2
        have hl1 : l.1 < n := l.2
        have hm' : n - 1 - l.1 < m := by omega
        have hcl : c l = 0 := ih (n - 1 - l.1) hm' l rfl
        rw [hcl, mul_zero]
    · intro hjmem
      exact absurd (Finset.mem_univ j) hjmem

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_alternating_choose_mul_choose {a m : ℕ} (hm : m ≤ a) :
    ∑ u ∈ range (a + 1), (-1 : ℝ) ^ (a - u) * (a.choose u : ℝ) * (u.choose m : ℝ) =
      if m = a then 1 else 0 := by
  have hrew : ∀ u ∈ range (a + 1),
      (-1 : ℝ) ^ (a - u) * (a.choose u : ℝ) * (u.choose m : ℝ) =
        (a.choose m : ℝ) *
          (if m ≤ u then (-1 : ℝ) ^ (a - u) * ((a - m).choose (u - m) : ℝ) else 0) := by
    intro u hu
    have hu1 : u < a + 1 := Finset.mem_range.mp hu
    by_cases hmu : m ≤ u
    · simp only [hmu, ↓reduceIte]
      have hprod : (a.choose u : ℝ) * (u.choose m : ℝ) =
          (a.choose m : ℝ) * ((a - m).choose (u - m) : ℝ) := by
        exact_mod_cast Nat.choose_mul (n := a) (k := u) (s := m) (by omega)
      calc
        (-1 : ℝ) ^ (a - u) * (a.choose u : ℝ) * (u.choose m : ℝ)
          = (-1 : ℝ) ^ (a - u) * ((a.choose u : ℝ) * (u.choose m : ℝ)) := by ring
        _ = (-1 : ℝ) ^ (a - u) * ((a.choose m : ℝ) * ((a - m).choose (u - m) : ℝ)) := by
          rw [hprod]
        _ = (a.choose m : ℝ) * ((-1 : ℝ) ^ (a - u) * ((a - m).choose (u - m) : ℝ)) := by ring
    · simp only [hmu, ↓reduceIte, mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega : u < m), Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  split_ifs with hma
  · subst hma
    rw [Finset.sum_eq_single m]
    · simp
    · intro u hu hum
      have hu1 : u < m + 1 := Finset.mem_range.mp hu
      have hnot : ¬ m ≤ u := by omega
      simp [hnot]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  · have hlt : m < a := Nat.lt_of_le_of_ne hm hma
    have hshift_u : (∑ u ∈ range (a + 1),
          if m ≤ u then (-1 : ℝ) ^ (a - u) * ((a - m).choose (u - m) : ℝ) else 0) =
        ∑ k ∈ range (a - m + 1),
          (-1 : ℝ) ^ ((a - m) - k) * ((a - m).choose k : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ ↦ u - m) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at hu₁ hu₂; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨m + k, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu
        have hexp : a - u = (a - m) - (u - m) := by omega
        rw [hexp]
    rw [hshift_u]
    have hbinom := add_pow (-1 : ℝ) (1 : ℝ) (a - m)
    simp only [neg_add_cancel, zero_pow (by omega : a - m ≠ 0), one_pow, mul_one] at hbinom
    have hflip : (∑ k ∈ range (a - m + 1),
          (-1 : ℝ) ^ ((a - m) - k) * ((a - m).choose k : ℝ)) = 0 := by
      calc
        ∑ k ∈ range (a - m + 1), (-1 : ℝ) ^ ((a - m) - k) * ((a - m).choose k : ℝ)
          = ∑ k ∈ range (a - m + 1), (-1 : ℝ) ^ k * ((a - m).choose k : ℝ) := by
            refine Finset.sum_bij (fun k _ ↦ (a - m) - k) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
            · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
            · intro k hk
              rw [Finset.mem_range] at hk
              exact ⟨(a - m) - k, Finset.mem_range.mpr (by omega), by omega⟩
            · intro k hk
              rw [Finset.mem_range] at hk
              rw [Nat.choose_symm (by omega : k ≤ a - m)]
        _ = 0 := hbinom.symm
    rw [hflip, mul_zero]

/-- **Proposition `\label{th:Markov}`, Continuous time (repaired shifted Hankel matrix)**:
for all `0 < κ` and `n : ℕ`, the shifted Hankel matrix `(ℋ_n^{(1)}(κ))_{i,j} = h_{i+j+1}(κ)`
has full rank `n`. -/
theorem rank_shiftedHankelMatrix_contDelayMarkov {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    (shiftedHankelMatrix (contDelayMarkov κ) n).rank = n := by
  rw [matrix_rank_eq_iff_det_ne_zero']
  intro hdet
  obtain ⟨c, hc0, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : Fin n → ℝ := fun b ↦
    (κ ^ b.1 / (b.1.factorial : ℝ)) * ∑ j : Fin n, (j.1.choose b.1 : ℝ) * c j
  let Q : Polynomial ℝ := ∑ b : Fin n, Polynomial.C (w b) * Polynomial.X ^ b.1
  have horth : ∀ a : Fin n, ∫ x in (0 : ℝ)..1, x ^ a.1 * Q.eval (1 - x) = 0 := by
    intro a
    have hsum_lag : ∀ u : Fin n, ∑ j : Fin n, laguerreNegOne (u.1 + j.1 + 1) κ * c j = 0 := by
      intro u
      have hAu := congrFun hAc u
      simp only [Matrix.mulVec, dotProduct, shiftedHankelMatrix_apply,
        contDelayMarkov_def, Pi.zero_apply] at hAu
      have hexp_ne : Real.exp (-κ / 2) ≠ 0 := Real.exp_ne_zero _
      have hAu' : Real.exp (-κ / 2) * ∑ j : Fin n, laguerreNegOne (u.1 + j.1 + 1) κ * c j = 0 := by
        rw [Finset.mul_sum]
        simpa only [mul_assoc] using hAu
      exact (mul_eq_zero.mp hAu').resolve_left hexp_ne
    have hbeta_sum :
        (∑ b : Fin n, w b * ∫ x in (0 : ℝ)..1, x ^ a.1 * (1 - x) ^ b.1) = 0 := by
      have hrew : (∑ b : Fin n, w b * ∫ x in (0 : ℝ)..1, x ^ a.1 * (1 - x) ^ b.1) =
          (a.1.factorial : ℝ) / κ ^ (a.1 + 1) *
            ∑ u ∈ range (a.1 + 1), (-1 : ℝ) ^ (a.1 - u) * (a.1.choose u : ℝ) *
              ∑ j : Fin n, laguerreNegOne (u + j.1 + 1) κ * c j := by
        simp_rw [euler_beta_nat_integral]
        have hκ_ne : κ ≠ 0 := hκ.ne'
        have ha_fac : (a.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        simp_rw [laguerreNegOne_succ_vandermonde]
        simp only [w]
        calc
          ∑ b : Fin n, ((κ ^ b.1 / (b.1.factorial : ℝ)) *
                ∑ j : Fin n, (j.1.choose b.1 : ℝ) * c j) *
              (((a.1.factorial : ℝ) * (b.1.factorial : ℝ)) / ((a.1 + b.1 + 1).factorial : ℝ))
            = (a.1.factorial : ℝ) / κ ^ (a.1 + 1) *
                ∑ j : Fin n, (∑ b : Fin n, (j.1.choose b.1 : ℝ) *
                  (κ ^ (a.1 + b.1 + 1) / ((a.1 + b.1 + 1).factorial : ℝ))) * c j := by
              simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
              conv_lhs => rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              have hb_fac : (b.1.factorial : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hpow_split : κ ^ (a.1 + b.1 + 1) = κ ^ (a.1 + 1) * κ ^ b.1 := by
                rw [show a.1 + b.1 + 1 = (a.1 + 1) + b.1 by omega, pow_add]
              rw [hpow_split]
              field_simp [hκ_ne, ha_fac, hb_fac]
          _ = (a.1.factorial : ℝ) / κ ^ (a.1 + 1) *
                ∑ u ∈ range (a.1 + 1), (-1 : ℝ) ^ (a.1 - u) * (a.1.choose u : ℝ) *
                  ∑ j : Fin n, (∑ m ∈ range (u + 1), ∑ b' ∈ range (j.1 + 1),
                    (u.choose m : ℝ) * (j.1.choose b' : ℝ) *
                      (κ ^ (m + b' + 1) / ((m + b' + 1).factorial : ℝ))) * c j := by
              congr 1
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hfin_b : (∑ b : Fin n, (j.1.choose b.1 : ℝ) *
                    (κ ^ (a.1 + b.1 + 1) / ((a.1 + b.1 + 1).factorial : ℝ))) =
                  ∑ b' ∈ range (j.1 + 1), (j.1.choose b' : ℝ) *
                    (κ ^ (a.1 + b' + 1) / ((a.1 + b' + 1).factorial : ℝ)) := by
                rw [Fin.sum_univ_eq_sum_range (fun b' : ℕ ↦ (j.1.choose b' : ℝ) *
                  (κ ^ (a.1 + b' + 1) / ((a.1 + b' + 1).factorial : ℝ))) n]
                symm
                refine Finset.sum_subset_zero_on_sdiff (fun b' hb' ↦ ?_) (fun b' hb' ↦ ?_)
                  (fun _ _ ↦ rfl)
                · have hb1 : b' < j.1 + 1 := Finset.mem_range.mp hb'
                  have hj1 : j.1 < n := j.2
                  exact Finset.mem_range.mpr (by omega)
                · simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hb'
                  rw [Nat.choose_eq_zero_of_lt (by omega : j.1 < b'), Nat.cast_zero, zero_mul]
              rw [hfin_b]
              simp_rw [← mul_assoc]
              rw [← Finset.sum_mul]
              congr 1
              simp_rw [Finset.mul_sum]
              have hswap_mb : ∀ x ∈ range (a.1 + 1),
                  (∑ m ∈ range (x + 1), ∑ b' ∈ range (j.1 + 1),
                    (-1 : ℝ) ^ (a.1 - x) * (a.1.choose x : ℝ) *
                      ((x.choose m : ℝ) * (j.1.choose b' : ℝ) *
                        (κ ^ (m + b' + 1) / ((m + b' + 1).factorial : ℝ)))) =
                  ∑ b' ∈ range (j.1 + 1), ∑ m ∈ range (x + 1),
                    (-1 : ℝ) ^ (a.1 - x) * (a.1.choose x : ℝ) *
                      ((x.choose m : ℝ) * (j.1.choose b' : ℝ) *
                        (κ ^ (m + b' + 1) / ((m + b' + 1).factorial : ℝ))) :=
                fun _ _ ↦ Finset.sum_comm
              rw [Finset.sum_congr rfl hswap_mb, Finset.sum_comm]
              refine Finset.sum_congr rfl fun b' _ ↦ ?_
              have hinv : (j.1.choose b' : ℝ) *
                    (κ ^ (a.1 + b' + 1) / ((a.1 + b' + 1).factorial : ℝ)) =
                  ∑ x ∈ range (a.1 + 1), ∑ m ∈ range (x + 1),
                    (-1 : ℝ) ^ (a.1 - x) * (a.1.choose x : ℝ) *
                      ((x.choose m : ℝ) * (j.1.choose b' : ℝ) *
                        (κ ^ (m + b' + 1) / ((m + b' + 1).factorial : ℝ))) := by
                have hfilt : ∀ x ∈ range (a.1 + 1),
                    (∑ m ∈ range (x + 1),
                      (-1 : ℝ) ^ (a.1 - x) * (a.1.choose x : ℝ) *
                        ((x.choose m : ℝ) * (j.1.choose b' : ℝ) *
                          (κ ^ (m + b' + 1) / ((m + b' + 1).factorial : ℝ)))) =
                    ∑ m ∈ range (a.1 + 1),
                      (-1 : ℝ) ^ (a.1 - x) * (a.1.choose x : ℝ) *
                        ((x.choose m : ℝ) * (j.1.choose b' : ℝ) *
                          (κ ^ (m + b' + 1) / ((m + b' + 1).factorial : ℝ))) := by
                  intro x hx
                  have hx1 : x < a.1 + 1 := Finset.mem_range.mp hx
                  refine Finset.sum_subset_zero_on_sdiff
                    (fun m hm ↦ Finset.mem_range.mpr (by
                      have hm1 := Finset.mem_range.mp hm; omega))
                    (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
                  simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hm
                  rw [Nat.choose_eq_zero_of_lt (by omega : x < m), Nat.cast_zero, zero_mul,
                    zero_mul, mul_zero]
                rw [Finset.sum_congr rfl hfilt, Finset.sum_comm]
                have hfac_m : ∀ m ∈ range (a.1 + 1),
                    (∑ x ∈ range (a.1 + 1),
                      (-1 : ℝ) ^ (a.1 - x) * (a.1.choose x : ℝ) *
                        ((x.choose m : ℝ) * (j.1.choose b' : ℝ) *
                          (κ ^ (m + b' + 1) / ((m + b' + 1).factorial : ℝ)))) =
                    (∑ x ∈ range (a.1 + 1),
                      (-1 : ℝ) ^ (a.1 - x) * (a.1.choose x : ℝ) * (x.choose m : ℝ)) *
                      ((j.1.choose b' : ℝ) *
                        (κ ^ (m + b' + 1) / ((m + b' + 1).factorial : ℝ))) := by
                  intro m _
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x _ ↦ by ring
                rw [Finset.sum_congr rfl hfac_m]
                symm
                rw [Finset.sum_eq_single a.1]
                · rw [sum_alternating_choose_mul_choose (le_refl a.1)]
                  simp
                · intro m hm hma
                  have hm1 : m < a.1 + 1 := Finset.mem_range.mp hm
                  rw [sum_alternating_choose_mul_choose (by omega : m ≤ a.1)]
                  simp [hma]
                · intro hnot
                  exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a.1)) hnot
              exact hinv
      rw [hrew]
      have hzero_u : ∀ u ∈ range (a.1 + 1),
          (∑ j : Fin n, laguerreNegOne (u + j.1 + 1) κ * c j) = 0 := by
        intro u hu
        have hu1 : u < a.1 + 1 := Finset.mem_range.mp hu
        have ha1 : a.1 < n := a.2
        exact hsum_lag ⟨u, by omega⟩
      have hsum0 : (∑ u ∈ range (a.1 + 1), (-1 : ℝ) ^ (a.1 - u) * (a.1.choose u : ℝ) *
            ∑ j : Fin n, laguerreNegOne (u + j.1 + 1) κ * c j) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        rw [hzero_u u hu, mul_zero]
      rw [hsum0, mul_zero]
    have heval : ∀ x : ℝ,
        x ^ a.1 * Q.eval (1 - x) = ∑ b : Fin n, w b * (x ^ a.1 * (1 - x) ^ b.1) := by
      intro x
      dsimp only [Q]
      rw [poly_eval_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    simp_rw [heval]
    have hint_b : ∀ b ∈ (Finset.univ : Finset (Fin n)),
        IntervalIntegrable (fun x : ℝ ↦ w b * (x ^ a.1 * (1 - x) ^ b.1))
          MeasureTheory.volume 0 1 := fun b _ ↦
      ((continuous_const.mul ((continuous_pow a.1).mul
        ((continuous_const.sub continuous_id).pow b.1))).intervalIntegrable 0 1)
    rw [intervalIntegral_finset_sum' _ hint_b]
    simp_rw [intervalIntegral.integral_const_mul]
    exact hbeta_sum
  have hQ_sq : ∫ x in (0 : ℝ)..1, (Q.eval (1 - x)) ^ 2 = 0 := by
    have hsq_expand : ∀ x : ℝ, (Q.eval (1 - x)) ^ 2 =
        ∑ a : Fin n, w a * ((1 - x) ^ a.1 * Q.eval (1 - x)) := by
      intro x
      rw [sq]
      have hQ_eval : Q.eval (1 - x) = ∑ a : Fin n, w a * (1 - x) ^ a.1 := by
        dsimp only [Q]
        rw [poly_eval_finset_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      calc
        Q.eval (1 - x) * Q.eval (1 - x)
          = (∑ a : Fin n, w a * (1 - x) ^ a.1) * Q.eval (1 - x) := by rw [hQ_eval]
        _ = ∑ a : Fin n, w a * ((1 - x) ^ a.1 * Q.eval (1 - x)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [hsq_expand]
    have hint_a : ∀ a ∈ (Finset.univ : Finset (Fin n)),
        IntervalIntegrable (fun x : ℝ ↦ w a * ((1 - x) ^ a.1 * Q.eval (1 - x)))
          MeasureTheory.volume 0 1 := fun a _ ↦
      ((continuous_const.mul (((continuous_const.sub continuous_id).pow a.1).mul
        (Q.continuous.comp (continuous_const.sub continuous_id)))).intervalIntegrable 0 1)
    rw [intervalIntegral_finset_sum' _ hint_a]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hbinom_int : ∫ x in (0 : ℝ)..1, (1 - x) ^ a.1 * Q.eval (1 - x) = 0 := by
      have hexp : ∀ x : ℝ, (1 - x) ^ a.1 * Q.eval (1 - x) =
          ∑ r ∈ range (a.1 + 1), (a.1.choose r : ℝ) * (-1 : ℝ) ^ r * (x ^ r * Q.eval (1 - x)) := by
        intro x
        rw [sub_eq_add_neg, add_comm 1 (-x), add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [one_pow, mul_one]
        ring
      simp_rw [hexp]
      have hint_r : ∀ r ∈ range (a.1 + 1),
          IntervalIntegrable (fun x : ℝ ↦ (a.1.choose r : ℝ) * (-1 : ℝ) ^ r *
            (x ^ r * Q.eval (1 - x))) MeasureTheory.volume 0 1 := fun r _ ↦
        ((continuous_const.mul ((continuous_pow r).mul
          (Q.continuous.comp (continuous_const.sub continuous_id)))).intervalIntegrable 0 1)
      rw [intervalIntegral_finset_sum' _ hint_r]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      have ha1 : a.1 < n := a.2
      have hr1 : r < a.1 + 1 := Finset.mem_range.mp hr
      have hrn : r < n := by omega
      rw [horth ⟨r, hrn⟩, mul_zero]
    rw [hbinom_int, mul_zero]
  have hQ_zero_ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Q.eval (1 - x) = 0 := by
    have hcont : Continuous (fun x : ℝ ↦ (Q.eval (1 - x)) ^ 2) :=
      (Q.continuous.comp (continuous_const.sub continuous_id)).pow 2
    have hae : (fun x : ℝ ↦ (Q.eval (1 - x)) ^ 2) =ᵐ[MeasureTheory.volume.restrict
        (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 0)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hcont.intervalIntegrable 0 1)).mp hQ_sq
    intro x hx
    by_contra hne
    let U : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ {y : ℝ | (Q.eval (1 - y)) ^ 2 ≠ 0}
    have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_ne.preimage hcont)
    have hU_ne : U.Nonempty := ⟨x, hx, pow_ne_zero 2 hne⟩
    have hU_pos : 0 < MeasureTheory.volume U := hU_open.measure_pos MeasureTheory.volume hU_ne
    have hU_sub : U ⊆ Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 0 :=
      fun y hy ↦ Or.inl (Set.Ioo_subset_Ioc_self hy.1)
    have hU_null : MeasureTheory.volume U = 0 := by
      have hres : (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 0)) U = 0 :=
        MeasureTheory.measure_mono_null (fun _ hy ↦ hy.2) hae
      rwa [MeasureTheory.Measure.restrict_apply hU_open.measurableSet,
        Set.inter_eq_left.mpr hU_sub] at hres
    exact hU_pos.ne' hU_null
  have hQ_eq_zero : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q
      ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).mono fun x hx ↦ ?_)
    have hx' : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [Polynomial.IsRoot] using hQ_zero_ioo (1 - x) hx'
  have hw_zero : ∀ b : Fin n, w b = 0 := by
    intro b
    have hcoeff := congrArg (fun P : Polynomial ℝ ↦ P.coeff b.1) hQ_eq_zero
    simp only [Q, finset_sum_coeff, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single b] at hcoeff
    · simpa using hcoeff
    · intro b' _ hb'
      simp [Ne.symm (Fin.val_ne_of_ne hb')]
    · intro hbmem
      exact absurd (Finset.mem_univ b) hbmem
  have hc_zero : c = 0 := by
    refine upper_binom_vec_eq_zero fun b ↦ ?_
    have hwb := hw_zero b
    have hκ_pow : κ ^ b.1 ≠ 0 := pow_ne_zero _ hκ.ne'
    have hfac_ne : (b.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpref : κ ^ b.1 / (b.1.factorial : ℝ) ≠ 0 := div_ne_zero hκ_pow hfac_ne
    exact (mul_eq_zero.mp hwb).resolve_left hpref
  exact hc0 hc_zero

end Papers.arxiv_2306_11805
