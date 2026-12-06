module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Sanjeev Kumar,
   "Irreducibility via location of zeros", arXiv:2309.08502, https://arxiv.org/abs/2309.08502.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2309_08502.Example2Structure

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hensel Lifting and Sylvester Resultant Bounds for Example 2 (`p = 2`)

This internal support module proves the `2`-adic Sylvester resultant divisibility lemma, complex
resultant upper bound, and final contradiction for the residual `p = 2`, large-`m`, small-`c_out`
regime of `Papers.arxiv_2309_08502.Example2General`.
-/

public section

open Polynomial

namespace Papers.arxiv_2309_08502

private lemma coeff_finset_sum_loc'' {ι : Type*} (s : Finset ι) (g : ι → ℤ[X]) (i : ℕ) :
    (∑ x ∈ s, g x).coeff i = ∑ x ∈ s, (g x).coeff i :=
  map_sum (Polynomial.lcoeff ℤ i) g s

private lemma coeff_comp_C_mul_X_loc (f : ℤ[X]) (c : ℤ) (i : ℕ) :
    (f.comp (C c * X)).coeff i = c ^ i * f.coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      mul_pow, ← map_pow, mul_left_comm (C a), ← mul_assoc, ← map_mul,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma coeff_example2ScaledPoly {p ℓ j m k d : ℕ} (hp : 1 ≤ p) (hℓ : 2 ≤ ℓ)
    (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (ε : ℤ) (i : ℕ) :
    (example2ScaledPoly p ℓ j m k d ε).coeff i =
      if i = 0 then (p : ℤ) ^ (m - ℓ)
      else if i < ℓ then 1
      else if i = ℓ then -((ℓ : ℤ) - 1)
      else if i = j then ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ)
      else if i = m then -((p : ℤ) ^ (m - ℓ))
      else 0 := by
  have hcomp := example2Poly_comp_C_mul_X (p := p) (d := d) hℓ hj hm hk ε
  have hcoeff := congrArg (fun g : ℤ[X] ↦ g.coeff i) hcomp
  rw [coeff_comp_C_mul_X_loc, coeff_C_mul, coeff_example2Poly'' hℓ hj (by omega) ε i] at hcoeff
  have hpow_ne : (p : ℤ) ^ ℓ ≠ 0 := by positivity
  refine mul_left_cancel₀ hpow_ne ?_
  rw [← hcoeff]
  split_ifs with hi0 hil hiℓ hij him
  · subst hi0; simp [← pow_add, show ℓ + (m - ℓ) = m by omega]
  · simp [show (p : ℤ) ^ i * (p : ℤ) ^ (ℓ - i) = (p : ℤ) ^ ℓ by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hil)]]
  · subst hiℓ; ring
  · rw [hij]
    calc
      (p : ℤ) ^ j * (ε * (p : ℤ) ^ (k - j) * (d : ℤ))
          = ε * ((p : ℤ) ^ j * (p : ℤ) ^ (k - j)) * (d : ℤ) := by ring
      _ = ε * (p : ℤ) ^ k * (d : ℤ) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      _ = ε * ((p : ℤ) ^ ℓ * (p : ℤ) ^ (k - ℓ)) * (d : ℤ) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      _ = (p : ℤ) ^ ℓ * (ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ)) := by ring
  · rw [him]
    have hm_eq : ℓ + (m - ℓ) = m := by omega
    calc
      (p : ℤ) ^ m * (-1) = -((p : ℤ) ^ (ℓ + (m - ℓ))) := by rw [hm_eq]; ring
      _ = (p : ℤ) ^ ℓ * -((p : ℤ) ^ (m - ℓ)) := by rw [pow_add]; ring
  · simp

private lemma exists_hensel_factor_mod_pow_two {aP dP : ℕ} (ha1 : 1 ≤ aP) (had : aP ≤ dP)
    {f : ℤ[X]} (_hf0 : f.coeff 0 = 1) (hfa : ¬ (2 : ℤ) ∣ f.coeff aP)
    (hgt : ∀ i, aP < i → (2 : ℤ) ∣ f.coeff i) (hdeg : f.natDegree ≤ dP) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ A B : ℤ[X],
        A.Monic ∧ A.natDegree = aP ∧ B.natDegree ≤ dP - aP ∧
        ¬ (2 : ℤ) ∣ B.coeff 0 ∧ (∀ i, (2 : ℤ) ∣ (B - 1).coeff i) ∧
        (∀ i, (2 : ℤ) ^ n ∣ (f - A * B).coeff i) ∧ (f - A * B).natDegree ≤ dP := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    let A0 : ℤ[X] := X ^ aP + ∑ i ∈ Finset.range aP, C (f.coeff i % 2) * X ^ i
    have hsum_deg :
        (∑ i ∈ Finset.range aP, C (f.coeff i % 2) * (X : ℤ[X]) ^ i).degree <
          ((X : ℤ[X]) ^ aP).degree := by
      rw [degree_X_pow]
      refine (degree_sum_le _ _).trans_lt ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe aP)).mpr fun i hi ↦
        (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr (Finset.mem_range.mp hi))
    have hsum_ndeg :
        (∑ i ∈ Finset.range aP, C (f.coeff i % 2) * (X : ℤ[X]) ^ i).natDegree < aP := by
      have hle :
          (∑ i ∈ Finset.range aP, C (f.coeff i % 2) * (X : ℤ[X]) ^ i).natDegree ≤ aP - 1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      omega
    refine ⟨A0, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (monic_X_pow aP).add_of_left hsum_deg
    · dsimp only [A0]
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow aP
      · simpa [natDegree_X_pow] using hsum_ndeg
    · simp
    · simp
    · intro i; simp
    · intro i
      have hA0_coeff : A0.coeff i =
          (if i = aP then 1 else 0) + (if i < aP then f.coeff i % 2 else 0) := by
        dsimp only [A0]
        rw [coeff_add, coeff_X_pow, coeff_finset_sum_loc'']
        simp only [coeff_C_mul_X_pow]
        congr 1
        simp only [Finset.sum_ite_eq, Finset.mem_range]
      rw [mul_one, coeff_sub, hA0_coeff]
      rcases lt_trichotomy i aP with hi | heq | hi
      · have hne : i ≠ aP := ne_of_lt hi
        simp only [hne, ↓reduceIte, hi, zero_add]
        have hmod : f.coeff i - f.coeff i % 2 = 2 * (f.coeff i / 2) := by
          have := Int.mul_ediv_add_emod (f.coeff i) 2
          linarith
        rw [pow_one, hmod]
        exact dvd_mul_right 2 _
      · subst heq
        simp only [↓reduceIte, lt_self_iff_false, add_zero]
        have hodd : f.coeff i % 2 = 1 := by
          have h01 := Int.emod_nonneg (f.coeff i) (by norm_num : (2 : ℤ) ≠ 0)
          have h02 := Int.emod_lt_of_pos (f.coeff i) (by norm_num : (0 : ℤ) < 2)
          have hne0 : f.coeff i % 2 ≠ 0 := fun h ↦ hfa (Int.dvd_of_emod_eq_zero h)
          omega
        have hmod : f.coeff i - 1 = 2 * (f.coeff i / 2) := by
          have := Int.mul_ediv_add_emod (f.coeff i) 2
          linarith
        rw [pow_one, hmod]
        exact dvd_mul_right 2 _
      · have hne : i ≠ aP := ne_of_gt hi
        have hnlt : ¬ i < aP := not_lt.mpr (le_of_lt hi)
        simp only [hne, ↓reduceIte, hnlt, add_zero, sub_zero, pow_one]
        exact hgt i hi
    · refine (natDegree_sub_le _ _).trans (max_le hdeg ?_)
      rw [mul_one]
      have hA0_ndeg : A0.natDegree = aP := by
        dsimp only [A0]
        rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hsum_ndeg),
          natDegree_X_pow]
      omega
  | succ k hk IH =>
    rcases IH with ⟨A, B, hA_mon, hA_deg, hB_deg, hB0, hB_dvd, h_dvd, h_sub_deg⟩
    let E : ℤ[X] :=
      ∑ i ∈ Finset.range (dP + 1), C (((f - A * B).coeff i) / (2 : ℤ) ^ k) * X ^ i
    have hE_eq : C ((2 : ℤ) ^ k) * E = f - A * B := by
      ext i
      rw [coeff_C_mul]
      dsimp only [E]
      rw [coeff_finset_sum_loc'']
      simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hi
      · exact Int.mul_ediv_cancel' (h_dvd i)
      · have hi_gt : (f - A * B).natDegree < i := lt_of_le_of_lt h_sub_deg (not_lt.mp hi)
        rw [coeff_eq_zero_of_natDegree_lt hi_gt, mul_zero]
    have hE_deg : E.natDegree ≤ dP := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp hi)
    let q : ℤ[X] := E /ₘ A
    let r : ℤ[X] := E %ₘ A
    have hqr : A * q + r = E := by
      simpa [q, r, add_comm] using modByMonic_add_div E A
    have hA_ne : A ≠ 0 := hA_mon.ne_zero
    have hr_deg : r.natDegree < aP := by
      have hlt := degree_modByMonic_lt E hA_mon
      rcases eq_or_ne r 0 with hr0 | hr0
      · rw [hr0, natDegree_zero]; omega
      · rw [degree_eq_natDegree hr0, degree_eq_natDegree hA_ne, hA_deg] at hlt
        exact Nat.cast_lt.mp hlt
    have hq_deg : q.natDegree ≤ dP - aP := by
      rcases eq_or_ne q 0 with hq0 | hq0
      · simp [hq0]
      · have hAq_deg : (A * q).natDegree = aP + q.natDegree := by
          rw [hA_mon.natDegree_mul' hq0, hA_deg]
        have hAq_le : (A * q).natDegree ≤ dP := by
          have hsub : A * q = E - r := by
            have := congrArg (· - r) hqr
            simpa [add_sub_cancel_right] using this
          rw [hsub]
          exact (natDegree_sub_le _ _).trans (max_le hE_deg (hr_deg.le.trans had))
        omega
    let A' : ℤ[X] := A + C ((2 : ℤ) ^ k) * r
    let B' : ℤ[X] := B + C ((2 : ℤ) ^ k) * q
    refine ⟨A', B', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hlt_deg : (C ((2 : ℤ) ^ k) * r).degree < A.degree := by
        have hcr_ndeg : (C ((2 : ℤ) ^ k) * r).natDegree < aP :=
          (natDegree_C_mul_le _ _).trans_lt hr_deg
        rw [degree_eq_natDegree hA_ne, hA_deg]
        exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hcr_ndeg)
      exact hA_mon.add_of_left hlt_deg
    · have hlt_ndeg : (C ((2 : ℤ) ^ k) * r).natDegree < A.natDegree := by
        rw [hA_deg]
        exact (natDegree_C_mul_le _ _).trans_lt hr_deg
      rw [natDegree_add_eq_left_of_natDegree_lt hlt_ndeg, hA_deg]
    · refine (natDegree_add_le _ _).trans (max_le hB_deg ?_)
      exact (natDegree_C_mul_le _ _).trans hq_deg
    · intro hdvd
      have hk_dvd : (2 : ℤ) ∣ (2 : ℤ) ^ k * q.coeff 0 :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have h0' : B'.coeff 0 = B.coeff 0 + (2 : ℤ) ^ k * q.coeff 0 := by
        dsimp only [B']
        rw [coeff_add, coeff_C_mul]
      rw [h0'] at hdvd
      exact hB0 ((dvd_add_left hk_dvd).mp hdvd)
    · intro i
      have hB'_sub : B' - 1 = (B - 1) + C ((2 : ℤ) ^ k) * q := by ring
      rw [hB'_sub, coeff_add, coeff_C_mul]
      exact dvd_add (hB_dvd i) (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
    · intro i
      have hid : f - A' * B' =
          -(C ((2 : ℤ) ^ k) * ((B - 1) * r + C ((2 : ℤ) ^ k) * (q * r))) := by
        dsimp only [A', B']
        have hlin : C ((2 : ℤ) ^ k) * (A * q + r) = f - A * B := by
          rw [hqr, hE_eq]
        calc
          f - (A + C ((2 : ℤ) ^ k) * r) * (B + C ((2 : ℤ) ^ k) * q)
              = (f - A * B) - C ((2 : ℤ) ^ k) * (A * q + r) -
                  C ((2 : ℤ) ^ k) * ((B - 1) * r + C ((2 : ℤ) ^ k) * (q * r)) := by ring
          _ = -(C ((2 : ℤ) ^ k) * ((B - 1) * r + C ((2 : ℤ) ^ k) * (q * r))) := by
                rw [hlin, sub_self, zero_sub]
      rw [hid, coeff_neg, coeff_C_mul]
      refine dvd_neg.mpr ?_
      rw [coeff_add, coeff_C_mul, pow_succ]
      have hd1 : (2 : ℤ) ∣ ((B - 1) * r).coeff i := by
        rw [coeff_mul]
        exact Finset.dvd_sum fun xy _ ↦ dvd_mul_of_dvd_left (hB_dvd xy.1) _
      have hd2 : (2 : ℤ) ∣ (2 : ℤ) ^ k * (q * r).coeff i :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      exact mul_dvd_mul_left ((2 : ℤ) ^ k) (dvd_add hd1 hd2)
    · refine (natDegree_sub_le _ _).trans (max_le hdeg ?_)
      have hmul_le := natDegree_mul_le (p := A') (q := B')
      have hA'_deg : A'.natDegree = aP := by
        have hlt_ndeg : (C ((2 : ℤ) ^ k) * r).natDegree < A.natDegree := by
          rw [hA_deg]
          exact (natDegree_C_mul_le _ _).trans_lt hr_deg
        rw [natDegree_add_eq_left_of_natDegree_lt hlt_ndeg, hA_deg]
      have hB'_deg : B'.natDegree ≤ dP - aP := by
        refine (natDegree_add_le _ _).trans (max_le hB_deg ?_)
        exact (natDegree_C_mul_le _ _).trans hq_deg
      omega

private lemma coeff_P_ell_sub_H2_dvd {p ℓ j m k d M : ℕ} {ε : ℤ}
    (hp : 1 ≤ p) (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k)
    (hM : M ≤ m - ℓ) :
    let Pℓ : ℤ[X] := (∑ i ∈ Finset.Ico 1 ℓ, X ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ
    ∀ i, (p : ℤ) ^ M ∣ (example2ScaledPoly p ℓ j m k d ε - Pℓ).coeff i := by
  intro Pℓ i
  have hPℓ_coeff : Pℓ.coeff i =
      if i = 0 then 0 else if i < ℓ then 1 else if i = ℓ then -((ℓ : ℤ) - 1) else 0 := by
    dsimp only [Pℓ]
    rw [coeff_sub, coeff_finset_sum_loc'', coeff_C_mul_X_pow]
    simp only [coeff_X_pow, Finset.sum_ite_eq, Finset.mem_Ico]
    split_ifs <;> omega
  rw [coeff_sub, coeff_example2ScaledPoly hp hℓ hj hm hk ε i, hPℓ_coeff]
  have hkM : M ≤ k - ℓ := by omega
  split_ifs with hi0 hil hiℓ hij him
  · simp only [sub_zero]; exact pow_dvd_pow (p : ℤ) hM
  · simp only [sub_self, dvd_zero]
  · simp only [sub_self, dvd_zero]
  · simp only [sub_zero]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hkM) ε) _
  · simp only [sub_zero]
    exact dvd_neg.mpr (pow_dvd_pow (p : ℤ) hM)
  · simp only [sub_self, dvd_zero]

private lemma sylvester_left_col_sum {R : Type*} [CommRing R] (P g : R[X]) (ℓ dP : ℕ)
    {w : R[X]} (hw : w.natDegree < ℓ) (hg : g.natDegree ≤ dP) (i : Fin (ℓ + dP)) :
    (w * g).coeff i =
      ∑ k : Fin ℓ, sylvester P g ℓ dP i (Fin.castAdd dP k) * w.coeff k := by
  rw [coeff_mul]
  have hsum :
      ∑ xy ∈ Finset.antidiagonal (i : ℕ), w.coeff xy.1 * g.coeff xy.2 =
        ∑ k ∈ Finset.range ℓ, w.coeff k *
          (if (i : ℕ) ∈ Set.Icc k (k + dP) then g.coeff (i - k) else 0) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ w.coeff x * g.coeff y)]
    have hsplit : ∀ k ∈ Finset.range ((i : ℕ) + 1),
        w.coeff k * g.coeff ((i : ℕ) - k) =
          w.coeff k * (if (i : ℕ) ∈ Set.Icc k (k + dP) then g.coeff ((i : ℕ) - k) else 0) := by
      intro k hk
      rw [Finset.mem_range] at hk
      split_ifs with hIcc
      · rfl
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hIcc
        rcases hIcc with hbad | hgt
        · omega
        · have hdg : g.natDegree < (i : ℕ) - k := by omega
          rw [coeff_eq_zero_of_natDegree_lt hdg, mul_zero]
    rw [Finset.sum_congr rfl hsplit]
    rw [← Finset.sum_subset (s₁ := Finset.range (min ((i : ℕ) + 1) ℓ))
      (Finset.range_mono (min_le_left _ _))]
    · rw [Finset.sum_subset (s₁ := Finset.range (min ((i : ℕ) + 1) ℓ))
        (Finset.range_mono (min_le_right _ _))]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1 hx2
      have hgt : (i : ℕ) < x := by omega
      have hnot : ¬ (i : ℕ) ∈ Set.Icc x (x + dP) := fun h ↦ by linarith [h.1]
      simp [hnot]
    · intro x hx1 hx2
      rw [Finset.mem_range] at hx1 hx2
      have hx_ge : ℓ ≤ x := by omega
      have hw0 : w.coeff x = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hw hx_ge)
      simp [hw0]
  rw [hsum, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [sylvester, Matrix.of_apply, Fin.addCases_left, mul_comm]

private lemma sylvester_right_col_sum {R : Type*} [CommRing R] (P g : R[X]) (ℓ dP : ℕ)
    {w : R[X]} (hw : w.natDegree < dP) (hP : P.natDegree ≤ ℓ) (i : Fin (ℓ + dP)) :
    (w * P).coeff i =
      ∑ k : Fin dP, sylvester P g ℓ dP i (Fin.natAdd ℓ k) * w.coeff k := by
  rw [coeff_mul]
  have hsum :
      ∑ xy ∈ Finset.antidiagonal (i : ℕ), w.coeff xy.1 * P.coeff xy.2 =
        ∑ k ∈ Finset.range dP, w.coeff k *
          (if (i : ℕ) ∈ Set.Icc k (k + ℓ) then P.coeff (i - k) else 0) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ w.coeff x * P.coeff y)]
    have hsplit : ∀ k ∈ Finset.range ((i : ℕ) + 1),
        w.coeff k * P.coeff ((i : ℕ) - k) =
          w.coeff k * (if (i : ℕ) ∈ Set.Icc k (k + ℓ) then P.coeff ((i : ℕ) - k) else 0) := by
      intro k hk
      rw [Finset.mem_range] at hk
      split_ifs with hIcc
      · rfl
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hIcc
        rcases hIcc with hbad | hgt
        · omega
        · have hdP : P.natDegree < (i : ℕ) - k := by omega
          rw [coeff_eq_zero_of_natDegree_lt hdP, mul_zero]
    rw [Finset.sum_congr rfl hsplit]
    rw [← Finset.sum_subset (s₁ := Finset.range (min ((i : ℕ) + 1) dP))
      (Finset.range_mono (min_le_left _ _))]
    · rw [Finset.sum_subset (s₁ := Finset.range (min ((i : ℕ) + 1) dP))
        (Finset.range_mono (min_le_right _ _))]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1 hx2
      have hgt : (i : ℕ) < x := by omega
      have hnot : ¬ (i : ℕ) ∈ Set.Icc x (x + ℓ) := fun h ↦ by linarith [h.1]
      simp [hnot]
    · intro x hx1 hx2
      rw [Finset.mem_range] at hx1 hx2
      have hx_ge : dP ≤ x := by omega
      have hw0 : w.coeff x = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hw hx_ge)
      simp [hw0]
  rw [hsum, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [sylvester, Matrix.of_apply, Fin.addCases_right, mul_comm]

private lemma pow_mul_dvd_resultant_P_ell {ℓ j m k d M aP dP : ℕ} {ε : ℤ}
    (hℓ : 4 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k)
    (hM1 : 1 ≤ M) (hM : M ≤ m - ℓ) (ha1 : 1 ≤ aP) (haℓ : aP < ℓ) (had : aP ≤ dP)
    {hP hQ : ℤ[X]} (hmul : hP * hQ = example2ScaledPoly 2 ℓ j m k d ε)
    (hhP0 : (hP.coeff 0).natAbs = 1) (hgt : ∀ i, aP < i → (2 : ℤ) ∣ hP.coeff i)
    (hfa : ¬ (2 : ℤ) ∣ hP.coeff aP) (hdP : hP.natDegree = dP) :
    let Pℓ : ℤ[X] := (∑ i ∈ Finset.Ico 1 ℓ, X ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ
    (2 : ℤ) ^ (aP * M) ∣ Polynomial.resultant Pℓ hP ℓ dP := by
  intro Pℓ
  let s : ℤ := hP.coeff 0
  have hs_sq : s * s = 1 := by
    have hnat : s.natAbs = 1 := hhP0
    rcases Int.natAbs_eq s with h | h <;> rw [h, hnat] <;> norm_num
  have hs_abs : s = 1 ∨ s = -1 := by
    have hnat : s.natAbs = 1 := hhP0
    rcases Int.natAbs_eq s with h | h <;> [left; right] <;> rw [h, hnat] <;> norm_num
  let f : ℤ[X] := C s * hP
  have hf0 : f.coeff 0 = 1 := by
    dsimp only [f]
    rw [coeff_C_mul]
    exact hs_sq
  have hfa' : ¬ (2 : ℤ) ∣ f.coeff aP := by
    dsimp only [f]
    rw [coeff_C_mul]
    rcases hs_abs with h | h <;> simp [h, hfa]
  have hgt' : ∀ i, aP < i → (2 : ℤ) ∣ f.coeff i := by
    intro i hi
    dsimp only [f]
    rw [coeff_C_mul]
    exact dvd_mul_of_dvd_right (hgt i hi) s
  have hf_deg : f.natDegree ≤ dP := (natDegree_C_mul_le _ _).trans hdP.le
  rcases exists_hensel_factor_mod_pow_two ha1 had hf0 hfa' hgt' hf_deg M hM1 with
    ⟨A, B, hA_mon, hA_deg, hB_deg, hB0, _, h_f_dvd, _⟩
  let q : ℤ[X] := Pℓ /ₘ A
  let rℓ : ℤ[X] := Pℓ %ₘ A
  have hPℓ_eq : A * q + rℓ = Pℓ := by simpa [add_comm] using modByMonic_add_div Pℓ A
  have hPℓ_deg : Pℓ.natDegree ≤ ℓ := by
    dsimp only [Pℓ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      exact (natDegree_X_pow_le i).trans hi.2.le
    · exact (natDegree_C_mul_X_pow_le _ _).trans le_rfl
  have hrℓ_deg : rℓ.natDegree < aP := by
    have hlt := degree_modByMonic_lt Pℓ hA_mon
    rcases eq_or_ne rℓ 0 with hr0 | hr0
    · rw [hr0, natDegree_zero]; omega
    · rw [degree_eq_natDegree hr0, degree_eq_natDegree hA_mon.ne_zero, hA_deg] at hlt
      exact Nat.cast_lt.mp hlt
  have hq_deg : q.natDegree ≤ ℓ - aP := by
    rcases eq_or_ne q 0 with hq0 | hq0
    · simp [hq0]
    · have hAq_deg : (A * q).natDegree = aP + q.natDegree := by
        rw [hA_mon.natDegree_mul' hq0, hA_deg]
      have hAq_le : (A * q).natDegree ≤ ℓ := by
        have hsub : A * q = Pℓ - rℓ := by
          have := congrArg (· - rℓ) hPℓ_eq
          simpa [add_sub_cancel_right] using this
        rw [hsub]
        exact (natDegree_sub_le _ _).trans (max_le hPℓ_deg (hrℓ_deg.le.trans haℓ.le))
      omega
  have hrℓ_dvd : ∀ i, (2 : ℤ) ^ M ∣ rℓ.coeff i := by
    have hH2_dvd :=
      coeff_P_ell_sub_H2_dvd (p := 2) (d := d) (ε := ε) (by decide) (by omega) hj hm hk hM
    let φ : ℤ →+* ZMod (2 ^ M) := Int.castRingHom (ZMod (2 ^ M))
    have h2M_gt1 : 1 < 2 ^ M := by
      have : 2 ^ 1 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM1
      omega
    have : Nontrivial (ZMod (2 ^ M)) := ⟨⟨1, 0, fun h ↦ by
      have hd : ((2 ^ M : ℕ) : ℤ) ∣ (1 : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd 1 (2 ^ M)).mp (by simpa using h)
      have hnat : 2 ^ M ∣ 1 := Int.ofNat_dvd.mp hd
      have := Nat.le_of_dvd (by decide) hnat
      omega⟩⟩
    have hA_mon_mod : (A.map φ).Monic := hA_mon.map φ
    have hA_deg_mod : (A.map φ).natDegree = aP := by
      rw [hA_mon.natDegree_map φ, hA_deg]
    have hf_mod : f.map φ = (A * B).map φ := by
      ext i
      rw [coeff_map, coeff_map, ← sub_eq_zero, ← RingHom.map_sub, ← coeff_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h_f_dvd i)
    have hH2_mod : (example2ScaledPoly 2 ℓ j m k d ε).map φ = Pℓ.map φ := by
      ext i
      rw [coeff_map, coeff_map, ← sub_eq_zero, ← RingHom.map_sub, ← coeff_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hH2_dvd i)
    have hPℓ_mod : Pℓ.map φ = (A * (B * C s * hQ)).map φ := by
      rw [← hH2_mod, ← hmul]
      calc
        (hP * hQ).map φ = ((C s * hQ) * f).map φ := by
          congr 1
          dsimp only [f]
          calc
            hP * hQ = C (s * s) * (hP * hQ) := by rw [hs_sq, map_one, one_mul]
            _ = (C s * hQ) * (C s * hP) := by rw [map_mul]; ring
        _ = (C s * hQ).map φ * f.map φ := Polynomial.map_mul φ
        _ = (C s * hQ).map φ * (A * B).map φ := by rw [hf_mod]
        _ = (A * (B * C s * hQ)).map φ := by simp only [Polynomial.map_mul]; ring
    have hrℓ_mod_dvd : A.map φ ∣ rℓ.map φ := by
      have hsub : rℓ = Pℓ - A * q := by
        have := congrArg (· - A * q) hPℓ_eq
        simpa [add_sub_cancel_left] using this
      rw [hsub]
      simp only [Polynomial.map_sub, hPℓ_mod, Polynomial.map_mul, ← mul_sub]
      exact dvd_mul_right _ _
    have hrℓ_mod_zero : rℓ.map φ = 0 := by
      rcases eq_or_ne (rℓ.map φ) 0 with h0 | hne
      · exact h0
      · exfalso
        have hlt_deg : (rℓ.map φ).natDegree < (A.map φ).natDegree := by
          rw [hA_deg_mod]
          exact natDegree_map_le.trans_lt hrℓ_deg
        rcases hrℓ_mod_dvd with ⟨w, hw⟩
        have hw0 : w ≠ 0 := fun h ↦ hne (by simp [hw, h])
        have hdeg_eq := hA_mon_mod.natDegree_mul' hw0
        rw [← hw] at hdeg_eq
        omega
    intro i
    have hi0 : φ (rℓ.coeff i) = 0 := by
      rw [← coeff_map, hrℓ_mod_zero, coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi0
  let Msyl := sylvester Pℓ hP ℓ dP
  let U1 : Matrix (Fin (ℓ + dP)) (Fin (ℓ + dP)) ℤ := Matrix.of fun row col ↦
    col.addCases
      (fun j1 ↦ if row = Fin.castAdd dP j1 then 1 else 0)
      (fun j2 ↦ if (j2 : ℕ) < aP then
        row.addCases (fun _ ↦ 0)
          (fun k2 ↦ if (j2 : ℕ) ≤ (k2 : ℕ) then B.coeff ((k2 : ℕ) - (j2 : ℕ)) else 0)
        else if row = Fin.natAdd ℓ j2 then 1 else 0)
  let U2 : Matrix (Fin (ℓ + dP)) (Fin (ℓ + dP)) ℤ := Matrix.of fun row col ↦
    col.addCases
      (fun j1 ↦ if row = Fin.castAdd dP j1 then 1 else 0)
      (fun j2 ↦ if (j2 : ℕ) < aP then
        row.addCases
          (fun k1 ↦ if (j2 : ℕ) ≤ (k1 : ℕ) then -(s * q.coeff ((k1 : ℕ) - (j2 : ℕ))) else 0)
          (fun k2 ↦ if k2 = j2 then 1 else 0)
        else if row = Fin.natAdd ℓ j2 then 1 else 0)
  have hU1_low : U1.IsLowerTriangular := by
    intro row col hlt
    have hlt_nat : (row : ℕ) < (col : ℕ) := hlt
    dsimp only [U1, Matrix.of_apply]
    induction col using Fin.addCases with
    | left j1 =>
      simp only [Fin.addCases_left]
      split_ifs with heq
      · subst heq; omega
      · rfl
    | right j2 =>
      simp only [Fin.addCases_right]
      by_cases hja : (j2 : ℕ) < aP
      · simp only [hja, ↓reduceIte]
        induction row using Fin.addCases with
        | left k1 => simp
        | right k2 =>
          simp only [Fin.addCases_right]
          split_ifs with hle
          · simp only [Fin.val_natAdd] at hlt_nat; omega
          · rfl
      · simp only [hja, ↓reduceIte]
        split_ifs with heq
        · subst heq; simp only [Fin.val_natAdd] at hlt_nat; omega
        · rfl
  have hU2_upp : U2.IsUpperTriangular := by
    intro row col hlt
    have hlt_nat : (col : ℕ) < (row : ℕ) := hlt
    dsimp only [U2, Matrix.of_apply]
    induction col using Fin.addCases with
    | left j1 =>
      simp only [Fin.addCases_left]
      split_ifs with heq
      · subst heq; omega
      · rfl
    | right j2 =>
      simp only [Fin.addCases_right]
      by_cases hja : (j2 : ℕ) < aP
      · simp only [hja, ↓reduceIte]
        induction row using Fin.addCases with
        | left k1 =>
          simp only [Fin.addCases_left]
          split_ifs with hle
          · simp only [Fin.val_castAdd, Fin.val_natAdd] at hlt_nat; omega
          · rfl
        | right k2 =>
          simp only [Fin.addCases_right]
          split_ifs with heq
          · subst heq; omega
          · rfl
      · simp only [hja, ↓reduceIte]
        split_ifs with heq
        · subst heq; simp only [Fin.val_natAdd] at hlt_nat; omega
        · rfl
  have hU1_det : U1.det = B.coeff 0 ^ aP := by
    rw [Matrix.det_of_isLowerTriangular U1 hU1_low]
    have hdiag : ∀ i : Fin (ℓ + dP),
        U1 i i = if ℓ ≤ (i : ℕ) ∧ (i : ℕ) < ℓ + aP then B.coeff 0 else 1 := by
      intro i
      dsimp only [U1, Matrix.of_apply]
      induction i using Fin.addCases with
      | left j1 =>
        simp only [Fin.addCases_left, Fin.val_castAdd, ↓reduceIte]
        have hnot : ¬ (ℓ ≤ (j1 : ℕ) ∧ (j1 : ℕ) < ℓ + aP) := fun h ↦ by linarith [j1.isLt, h.1]
        simp only [hnot, ↓reduceIte]
      | right j2 =>
        simp only [Fin.addCases_right, Fin.val_natAdd]
        by_cases hja : (j2 : ℕ) < aP
        · have hdiag_cond : ℓ ≤ ℓ + (j2 : ℕ) ∧ ℓ + (j2 : ℕ) < ℓ + aP := by omega
          simp [hja, hdiag_cond]
        · have _ : ¬ (ℓ ≤ ℓ + (j2 : ℕ) ∧ ℓ + (j2 : ℕ) < ℓ + aP) := by omega
          simp [hja]
    simp_rw [hdiag]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (ℓ + dP) ↦ ℓ ≤ (i : ℕ) ∧ (i : ℕ) < ℓ + aP)]
    have h1 :
        ∏ x ∈ Finset.univ.filter (fun i : Fin (ℓ + dP) ↦ ℓ ≤ (i : ℕ) ∧ (i : ℕ) < ℓ + aP),
          (if ℓ ≤ (x : ℕ) ∧ (x : ℕ) < ℓ + aP then B.coeff 0 else 1) =
          B.coeff 0 ^ aP := by
      have hcongr :
          ∏ x ∈ Finset.univ.filter (fun i : Fin (ℓ + dP) ↦ ℓ ≤ (i : ℕ) ∧ (i : ℕ) < ℓ + aP),
            (if ℓ ≤ (x : ℕ) ∧ (x : ℕ) < ℓ + aP then B.coeff 0 else 1) =
            ∏ x ∈ Finset.univ.filter (fun i : Fin (ℓ + dP) ↦ ℓ ≤ (i : ℕ) ∧ (i : ℕ) < ℓ + aP),
              B.coeff 0 :=
        Finset.prod_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.prod_const]
      congr 1
      refine Finset.card_eq_of_bijective (fun r hr ↦ ⟨ℓ + r, by omega⟩) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact ⟨(i : ℕ) - ℓ, by omega, Fin.ext (by dsimp; omega)⟩
      · intro r hr
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro r₁ r₂ _ _ h
        have := congrArg Fin.val h
        dsimp at this
        omega
    have h2 :
        ∏ x ∈ Finset.univ.filter (fun i : Fin (ℓ + dP) ↦ ¬ (ℓ ≤ (i : ℕ) ∧ (i : ℕ) < ℓ + aP)),
          (if ℓ ≤ (x : ℕ) ∧ (x : ℕ) < ℓ + aP then B.coeff 0 else 1) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [h1, h2, mul_one]
  have hU2_det : U2.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU2_upp]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    dsimp only [U2, Matrix.of_apply]
    induction i using Fin.addCases <;> simp
  let Mfin := (Msyl * U1) * U2
  have hcol_dvd : ∀ i : Fin (ℓ + dP), ∀ j : Fin (ℓ + dP),
      ℓ ≤ (j : ℕ) ∧ (j : ℕ) < ℓ + aP → (2 : ℤ) ^ M ∣ Mfin i j := by
    intro i j ⟨hj1, hj2⟩
    let r : ℕ := (j : ℕ) - ℓ
    have hr_lt : r < aP := by omega
    have hj_eq : j = Fin.natAdd ℓ ⟨r, by omega⟩ := Fin.ext (by dsimp [r]; omega)
    have hr_coe : ((⟨r, by omega⟩ : Fin dP) : ℕ) < aP := hr_lt
    have hXrB_deg : (X ^ r * B).natDegree < dP := by
      rcases eq_or_ne B 0 with hB0' | hB0'
      · rw [hB0', mul_zero, natDegree_zero]; omega
      · have hle := natDegree_mul_le (p := X ^ r) (q := B)
        rw [natDegree_X_pow] at hle
        omega
    have hXrq_deg : (X ^ r * (C s * q)).natDegree < ℓ := by
      rcases eq_or_ne (C s * q) 0 with hq0 | hq0
      · rw [hq0, mul_zero, natDegree_zero]; omega
      · have hcq : (C s * q).natDegree ≤ ℓ - aP := (natDegree_C_mul_le _ _).trans hq_deg
        have hle := natDegree_mul_le (p := X ^ r) (q := C s * q)
        rw [natDegree_X_pow] at hle
        omega
    have hMU1_left : ∀ k1 : Fin ℓ,
        (Msyl * U1) i (Fin.castAdd dP k1) = Msyl i (Fin.castAdd dP k1) := by
      intro k1
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castAdd dP k1)]
      · simp [U1]
      · intro b _ hne
        have h0 : U1 b (Fin.castAdd dP k1) = 0 := by simp [U1, hne]
        rw [h0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hMU1_right : (Msyl * U1) i j = (X ^ r * B * Pℓ).coeff i := by
      rw [Matrix.mul_apply, hj_eq]
      have hsplit : ∑ x : Fin (ℓ + dP), Msyl i x * U1 x (Fin.natAdd ℓ ⟨r, by omega⟩) =
          ∑ k2 : Fin dP, Msyl i (Fin.natAdd ℓ k2) *
            (if r ≤ (k2 : ℕ) then B.coeff ((k2 : ℕ) - r) else 0) := by
        rw [Fin.sum_univ_add]
        have hzero : ∑ k1 : Fin ℓ,
            Msyl i (Fin.castAdd dP k1) * U1 (Fin.castAdd dP k1) (Fin.natAdd ℓ ⟨r, by omega⟩) =
              0 :=
          Finset.sum_eq_zero fun k1 _ ↦ by
            simp only [U1, Matrix.of_apply, Fin.addCases_right, Fin.addCases_left, hr_coe,
              ↓reduceIte, mul_zero]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun k2 _ ↦ ?_
        simp only [U1, Matrix.of_apply, Fin.addCases_right, hr_coe, ↓reduceIte]
      rw [hsplit]
      have hcoeff_XrB : ∀ k2 : Fin dP,
          (X ^ r * B).coeff k2 = if r ≤ (k2 : ℕ) then B.coeff ((k2 : ℕ) - r) else 0 := by
        intro k2
        rw [coeff_X_pow_mul']
      simp_rw [← hcoeff_XrB]
      rw [← sylvester_right_col_sum Pℓ hP ℓ dP hXrB_deg hPℓ_deg i, mul_assoc]
    have hMfin_eq : Mfin i j = (X ^ r * B * Pℓ - X ^ r * (C s * q) * hP).coeff i := by
      dsimp only [Mfin]
      rw [Matrix.mul_apply, Fin.sum_univ_add]
      have hterm1 : ∑ k1 : Fin ℓ,
          (Msyl * U1) i (Fin.castAdd dP k1) * U2 (Fin.castAdd dP k1) j =
          -(X ^ r * (C s * q) * hP).coeff i := by
        rw [hj_eq]
        have hsub : ∑ k1 : Fin ℓ, (Msyl * U1) i (Fin.castAdd dP k1) *
              U2 (Fin.castAdd dP k1) (Fin.natAdd ℓ ⟨r, by omega⟩) =
            -(∑ k1 : Fin ℓ, Msyl i (Fin.castAdd dP k1) *
              (if r ≤ (k1 : ℕ) then s * q.coeff ((k1 : ℕ) - r) else 0)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k1 _ ↦ ?_
          rw [hMU1_left k1]
          simp only [U2, Matrix.of_apply, Fin.addCases_right, Fin.addCases_left, hr_coe,
            ↓reduceIte]
          split_ifs <;> ring
        rw [hsub]
        congr 1
        have hcoeff_Xrq : ∀ k1 : Fin ℓ,
            (X ^ r * (C s * q)).coeff k1 =
              if r ≤ (k1 : ℕ) then s * q.coeff ((k1 : ℕ) - r) else 0 := by
          intro k1
          rw [coeff_X_pow_mul', coeff_C_mul]
        simp_rw [← hcoeff_Xrq]
        exact (sylvester_left_col_sum Pℓ hP ℓ dP hXrq_deg hdP.le i).symm
      have hterm2 : ∑ k2 : Fin dP, (Msyl * U1) i (Fin.natAdd ℓ k2) * U2 (Fin.natAdd ℓ k2) j =
          (Msyl * U1) i j := by
        rw [hj_eq, Finset.sum_eq_single ⟨r, by omega⟩]
        · simp only [U2, Matrix.of_apply, Fin.addCases_right, hr_coe, ↓reduceIte, mul_one]
        · intro k2 _ hne
          have h0 : U2 (Fin.natAdd ℓ k2) (Fin.natAdd ℓ ⟨r, by omega⟩) = 0 := by
            simp only [U2, Matrix.of_apply, Fin.addCases_right, hr_coe, ↓reduceIte, hne]
          rw [h0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hterm1, hterm2, hMU1_right, coeff_sub]
      ring
    rw [hMfin_eq]
    have hpoly : X ^ r * B * Pℓ - X ^ r * (C s * q) * hP =
        X ^ r * (B * rℓ - q * (f - A * B)) := by
      have hf_eq : C s * hP = f := rfl
      have hPℓ_sub : Pℓ = A * q + rℓ := hPℓ_eq.symm
      calc
        X ^ r * B * Pℓ - X ^ r * (C s * q) * hP
            = X ^ r * (B * (A * q + rℓ) - q * f) := by rw [← hf_eq, hPℓ_sub]; ring
        _ = X ^ r * (B * rℓ - q * (f - A * B)) := by ring
    rw [hpoly, coeff_X_pow_mul']
    split_ifs
    · rw [coeff_sub, coeff_mul, coeff_mul]
      refine dvd_sub ?_ ?_
      · exact Finset.dvd_sum fun xy _ ↦ dvd_mul_of_dvd_right (hrℓ_dvd xy.2) _
      · exact Finset.dvd_sum fun xy _ ↦ dvd_mul_of_dvd_right (h_f_dvd xy.2) _
    · exact dvd_zero _
  let v : Fin (ℓ + dP) → ℤ := fun j ↦
    if ℓ ≤ (j : ℕ) ∧ (j : ℕ) < ℓ + aP then (2 : ℤ) ^ M else 1
  let W : Matrix (Fin (ℓ + dP)) (Fin (ℓ + dP)) ℤ := Matrix.of fun i j ↦
    if ℓ ≤ (j : ℕ) ∧ (j : ℕ) < ℓ + aP then Mfin i j / (2 : ℤ) ^ M else Mfin i j
  have hMfin_eq_W : Mfin = Matrix.of (fun i j ↦ v j * W i j) := by
    ext i j
    dsimp only [v, W, Matrix.of_apply]
    split_ifs with h
    · exact (Int.mul_ediv_cancel' (hcol_dvd i j h)).symm
    · rw [one_mul]
  have hMfin_det : Mfin.det = (2 : ℤ) ^ (aP * M) * W.det := by
    rw [hMfin_eq_W, Matrix.det_mul_row]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin (ℓ + dP) ↦ ℓ ≤ (j : ℕ) ∧ (j : ℕ) < ℓ + aP)]
    have h1 :
        ∏ x ∈ Finset.univ.filter (fun j : Fin (ℓ + dP) ↦ ℓ ≤ (j : ℕ) ∧ (j : ℕ) < ℓ + aP), v x =
          (2 : ℤ) ^ (aP * M) := by
      have hcongr :
          ∏ x ∈ Finset.univ.filter (fun j : Fin (ℓ + dP) ↦ ℓ ≤ (j : ℕ) ∧ (j : ℕ) < ℓ + aP), v x =
            ∏ x ∈ Finset.univ.filter (fun j : Fin (ℓ + dP) ↦ ℓ ≤ (j : ℕ) ∧ (j : ℕ) < ℓ + aP),
              (2 : ℤ) ^ M :=
        Finset.prod_congr rfl fun x hx ↦ by
          dsimp only [v]
          simp [(Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.prod_const]
      have hcard :
          (Finset.univ.filter (fun i : Fin (ℓ + dP) ↦ ℓ ≤ (i : ℕ) ∧ (i : ℕ) < ℓ + aP)).card =
            aP := by
        refine Finset.card_eq_of_bijective (fun r hr ↦ ⟨ℓ + r, by omega⟩) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact ⟨(i : ℕ) - ℓ, by omega, Fin.ext (by dsimp; omega)⟩
        · intro r hr
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro r₁ r₂ _ _ h
          have := congrArg Fin.val h
          dsimp at this
          omega
      rw [hcard, ← pow_mul, mul_comm M aP]
    have h2 :
        ∏ x ∈ Finset.univ.filter
            (fun j : Fin (ℓ + dP) ↦ ¬ (ℓ ≤ (j : ℕ) ∧ (j : ℕ) < ℓ + aP)), v x = 1 :=
      Finset.prod_eq_one fun x hx ↦ by
        dsimp only [v]
        simp [(Finset.mem_filter.mp hx).2]
    rw [h1, h2, mul_one]
  have hdet_rel : Msyl.det * B.coeff 0 ^ aP = (2 : ℤ) ^ (aP * M) * W.det := by
    calc
      Msyl.det * B.coeff 0 ^ aP = (Msyl * U1 * U2).det := by
        rw [Matrix.det_mul, Matrix.det_mul, hU1_det, hU2_det, mul_one]
      _ = Mfin.det := rfl
      _ = (2 : ℤ) ^ (aP * M) * W.det := hMfin_det
  have hcop : IsCoprime ((2 : ℤ) ^ (aP * M)) (B.coeff 0 ^ aP) := by
    refine IsCoprime.pow ?_
    exact (Int.prime_two.irreducible).coprime_iff_not_dvd.mpr hB0
  exact hcop.dvd_of_dvd_mul_right ⟨W.det, hdet_rel⟩

private lemma le_three_pow_sub_two : ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ 3 ^ (ℓ - 2) := by
  intro ℓ hℓ
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_eq : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [hk_eq, pow_succ]
    nlinarith [pow_pos (by decide : 0 < 3) (k - 2)]

private lemma norm_root_P_ell_bounds {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {β : ℂ} (hβ0 : β ≠ 0)
    (hβ : aeval β ((∑ i ∈ Finset.Ico 1 ℓ, (X : ℤ[X]) ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ) = 0) :
    (1 / 3 : ℝ) < ‖β‖ ∧ ‖β‖ ≤ 1 := by
  have hsum_eq : ∑ i ∈ Finset.Ico 1 ℓ, β ^ i = ((ℓ : ℂ) - 1) * β ^ ℓ := by
    have h := hβ
    rw [map_sub, sub_eq_zero] at h
    simpa [aeval_X, aeval_C, eq_intCast] using h
  have hR : ∑ i ∈ Finset.range (ℓ - 1), β ^ i = ((ℓ : ℂ) - 1) * β ^ (ℓ - 1) := by
    have hmul : β * (∑ i ∈ Finset.range (ℓ - 1), β ^ i) =
        β * (((ℓ : ℂ) - 1) * β ^ (ℓ - 1)) := by
      have h1 : β * ∑ i ∈ Finset.range (ℓ - 1), β ^ i = ∑ i ∈ Finset.Ico 1 ℓ, β ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
        · intro a₁ a₂ _ _ h; omega
        · intro b hb
          rw [Finset.mem_Ico] at hb
          exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rw [pow_succ']
      have h2 : β * (((ℓ : ℂ) - 1) * β ^ (ℓ - 1)) = ((ℓ : ℂ) - 1) * β ^ ℓ := by
        have hℓ1 : 1 ≤ ℓ := by omega
        calc
          β * (((ℓ : ℂ) - 1) * β ^ (ℓ - 1)) = ((ℓ : ℂ) - 1) * (β * β ^ (ℓ - 1)) := by ring
          _ = ((ℓ : ℂ) - 1) * β ^ (ℓ - 1 + 1) := by rw [← pow_succ']
          _ = ((ℓ : ℂ) - 1) * β ^ ℓ := by rw [Nat.sub_add_cancel hℓ1]
      rw [h1, h2, hsum_eq]
    exact mul_left_cancel₀ hβ0 hmul
  have hle1 : ‖β‖ ≤ 1 := by
    by_contra hgt1
    push Not at hgt1
    have hnorm_eq : ((ℓ : ℝ) - 1) * ‖β‖ ^ (ℓ - 1) =
        ‖∑ i ∈ Finset.range (ℓ - 1), β ^ i‖ := by
      have := congrArg norm hR
      rw [norm_mul, norm_pow, show ‖((ℓ : ℂ) - 1)‖ = (ℓ : ℝ) - 1 by
        have hpos : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
          have : (4 : ℝ) ≤ ℓ := Nat.cast_le.mpr hℓ; linarith
        rw [show ((ℓ : ℂ) - 1) = (((ℓ : ℝ) - 1 : ℝ) : ℂ) by norm_cast, Complex.norm_real,
          Real.norm_of_nonneg hpos]] at this
      exact this.symm
    have hsum_lt : ‖∑ i ∈ Finset.range (ℓ - 1), β ^ i‖ < ((ℓ : ℝ) - 1) * ‖β‖ ^ (ℓ - 1) := by
      have htri := norm_sum_le (Finset.range (ℓ - 1)) (fun i ↦ β ^ i)
      have hlt_each : ∀ i ∈ Finset.range (ℓ - 1), ‖β ^ i‖ < ‖β‖ ^ (ℓ - 1) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [norm_pow]
        exact pow_lt_pow_right₀ hgt1 hi
      have hne : (Finset.range (ℓ - 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hsum_lt' := Finset.sum_lt_sum_of_nonempty hne hlt_each
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at hsum_lt'
      exact htri.trans_lt hsum_lt'
    linarith
  have hgt_third : (1 / 3 : ℝ) < ‖β‖ := by
    by_contra hle_third
    push Not at hle_third
    have hsplit : ∑ i ∈ Finset.range (ℓ - 1), β ^ i =
        1 + ∑ i ∈ Finset.Ico 1 (ℓ - 1), β ^ i := by
      have hpos : 0 < ℓ - 1 := by omega
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpos, pow_zero]
    have h1 : (1 : ℂ) = ((ℓ : ℂ) - 1) * β ^ (ℓ - 1) - ∑ i ∈ Finset.Ico 1 (ℓ - 1), β ^ i :=
      eq_sub_of_add_eq (hsplit.symm.trans hR)
    have hnorm1 : (1 : ℝ) ≤ ((ℓ : ℝ) - 1) * ‖β‖ ^ (ℓ - 1) +
        ∑ i ∈ Finset.Ico 1 (ℓ - 1), ‖β‖ ^ i := by
      calc
        (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖((ℓ : ℂ) - 1) * β ^ (ℓ - 1) - ∑ i ∈ Finset.Ico 1 (ℓ - 1), β ^ i‖ := by rw [← h1]
        _ ≤ ‖((ℓ : ℂ) - 1) * β ^ (ℓ - 1)‖ + ‖∑ i ∈ Finset.Ico 1 (ℓ - 1), β ^ i‖ :=
          norm_sub_le _ _
        _ ≤ ((ℓ : ℝ) - 1) * ‖β‖ ^ (ℓ - 1) + ∑ i ∈ Finset.Ico 1 (ℓ - 1), ‖β‖ ^ i := by
          gcongr
          · rw [norm_mul, norm_pow, show ‖((ℓ : ℂ) - 1)‖ = (ℓ : ℝ) - 1 by
              have hpos : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
                have : (4 : ℝ) ≤ ℓ := Nat.cast_le.mpr hℓ; linarith
              rw [show ((ℓ : ℂ) - 1) = (((ℓ : ℝ) - 1 : ℝ) : ℂ) by norm_cast, Complex.norm_real,
                Real.norm_of_nonneg hpos]]
          · refine (norm_sum_le _ _).trans_eq ?_
            simp_rw [norm_pow]
    have hterm1 : ((ℓ : ℝ) - 1) * ‖β‖ ^ (ℓ - 1) ≤ 1 / 3 := by
      have hle_pow : ‖β‖ ^ (ℓ - 1) ≤ (1 / 3 : ℝ) ^ (ℓ - 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hle_third _
      have hnonneg : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
        have : (4 : ℝ) ≤ ℓ := Nat.cast_le.mpr hℓ; linarith
      have h1' : ((ℓ : ℝ) - 1) * (1 / 3 : ℝ) ^ (ℓ - 1) ≤ 1 / 3 := by
        have hnat : ℓ ≤ 3 ^ (ℓ - 2) := le_three_pow_sub_two ℓ hℓ
        have hnat' : (ℓ : ℝ) - 1 ≤ (3 : ℝ) ^ (ℓ - 2) := by
          have : (ℓ : ℝ) ≤ (3 : ℝ) ^ (ℓ - 2) := by exact_mod_cast hnat
          linarith
        have hpow_eq : (1 / 3 : ℝ) ^ (ℓ - 1) = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (ℓ - 2) := by
          have hℓ2 : ℓ - 1 = (ℓ - 2) + 1 := by omega
          rw [hℓ2, pow_succ']
        rw [hpow_eq]
        have hmul : ((ℓ : ℝ) - 1) * (1 / 3 : ℝ) ^ (ℓ - 2) ≤ 1 := by
          rw [one_div, inv_pow]
          have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (ℓ - 2) := by positivity
          calc
            ((ℓ : ℝ) - 1) * ((3 : ℝ) ^ (ℓ - 2))⁻¹
                ≤ (3 : ℝ) ^ (ℓ - 2) * ((3 : ℝ) ^ (ℓ - 2))⁻¹ := by gcongr
            _ = 1 := mul_inv_cancel₀ hpos3.ne'
        linarith
      exact (mul_le_mul_of_nonneg_left hle_pow hnonneg).trans h1'
    have hterm2 : ∑ i ∈ Finset.Ico 1 (ℓ - 1), ‖β‖ ^ i < 1 / 2 := by
      have hle_sum : ∑ i ∈ Finset.Ico 1 (ℓ - 1), ‖β‖ ^ i ≤
          ∑ i ∈ Finset.Ico 1 (ℓ - 1), (1 / 3 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) hle_third _
      have hgeom : ∀ n : ℕ, 1 ≤ n →
          (1 - (1 / 3 : ℝ)) * ∑ i ∈ Finset.Ico 1 n, (1 / 3 : ℝ) ^ i =
            (1 / 3 : ℝ) - (1 / 3 : ℝ) ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Ico_succ_top hm, mul_add, ih]
          ring
      have hgeom' := hgeom (ℓ - 1) (by omega)
      have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (ℓ - 1) := by positivity
      linarith
    linarith
  exact ⟨hgt_third, hle1⟩

private lemma multiset_prod_le_prod_loc {α : Type*} {M : Multiset α} {f g : α → ℝ}
    (hf : ∀ x ∈ M, 0 ≤ f x) (hle : ∀ x ∈ M, f x ≤ g x) :
    (M.map f).prod ≤ (M.map g).prod := by
  induction M using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    have ha0 := hf a (Multiset.mem_cons_self _ _)
    have ha := hle a (Multiset.mem_cons_self _ _)
    have hs0 : 0 ≤ (s.map f).prod := Multiset.prod_nonneg fun y hy ↦ by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hf x (Multiset.mem_cons_of_mem hx)
    have ih' := ih (fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul ha ih' hs0 (le_trans ha0 ha)

private lemma norm_multiset_prod_loc (M : Multiset ℂ) : ‖M.prod‖ = (M.map norm).prod := by
  induction M using Multiset.induction with
  | empty => simp
  | @cons a s ih => simp [ih]

private lemma resultant_P_ell_ne_zero_and_norm_le {ℓ aP vP dP : ℕ} (hℓ : 4 ≤ ℓ)
    {P hP : ℤ[X]} (hPlc : P.leadingCoeff.natAbs = 1)
    (hhP0 : (hP.coeff 0).natAbs = 1) (hdP : hP.natDegree = dP)
    (hcomp : P.comp (C 2 * X) = C ((2 : ℤ) ^ aP) * hP)
    (hPeval2 : (P.eval 2).natAbs = 2 ^ (aP + vP))
    (hsep : ∀ θ : ℂ, aeval θ P = 0 → ‖θ‖ < (1 / 8 : ℝ) ∨ (4 : ℝ) < ‖θ‖) :
    let Pℓ : ℤ[X] := (∑ i ∈ Finset.Ico 1 ℓ, X ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ
    resultant Pℓ hP ℓ dP ≠ 0 ∧
      ((resultant Pℓ hP ℓ dP).natAbs : ℝ) ≤
        ((ℓ : ℝ) - 1) ^ dP * ((2 : ℝ) ^ vP * (3 : ℝ) ^ dP) ^ (ℓ - 1) := by
  intro Pℓ
  let PℓC : ℂ[X] := Pℓ.map (algebraMap ℤ ℂ)
  let hPC : ℂ[X] := hP.map (algebraMap ℤ ℂ)
  have hPℓ_coeff : ∀ i, Pℓ.coeff i =
      if 1 ≤ i ∧ i < ℓ then 1 else if i = ℓ then -((ℓ : ℤ) - 1) else 0 := by
    intro i
    dsimp only [Pℓ]
    rw [coeff_sub, coeff_finset_sum_loc'', coeff_C_mul_X_pow]
    simp only [coeff_X_pow, Finset.sum_ite_eq, Finset.mem_Ico]
    split_ifs <;> omega
  have hPℓ_lc_ne : Pℓ.coeff ℓ ≠ 0 := by
    rw [hPℓ_coeff]
    simp
    omega
  have hPℓ_deg : Pℓ.natDegree = ℓ := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hPℓ_lc_ne)
    dsimp only [Pℓ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      exact (natDegree_X_pow_le i).trans hi.2.le
    · exact (natDegree_C_mul_X_pow_le _ _).trans le_rfl
  have hPℓC_deg : PℓC.natDegree = ℓ := by
    dsimp only [PℓC]
    rw [natDegree_map_eq_of_injective Int.cast_injective, hPℓ_deg]
  have hPℓC_lc : PℓC.leadingCoeff = -((ℓ : ℂ) - 1) := by
    dsimp only [PℓC]
    rw [leadingCoeff, hPℓC_deg, coeff_map, eq_intCast, hPℓ_coeff]
    simp
  have hhPC_deg : hPC.natDegree = dP := by
    dsimp only [hPC]
    rw [natDegree_map_eq_of_injective Int.cast_injective, hdP]
  have hsplits : PℓC.Splits := IsAlgClosed.splits PℓC
  have hres_C : ((resultant Pℓ hP ℓ dP : ℤ) : ℂ) =
      (-((ℓ : ℂ) - 1)) ^ dP * (PℓC.roots.map hPC.eval).prod := by
    have hmap := resultant_map_map Pℓ hP ℓ dP (algebraMap ℤ ℂ)
    rw [eq_intCast] at hmap
    rw [← hmap]
    change resultant PℓC hPC ℓ dP = _
    have hres' := resultant_eq_prod_eval PℓC hPC dP hhPC_deg.le hsplits
    rw [hPℓC_deg, hPℓC_lc] at hres'
    exact hres'
  have h0_mem : (0 : ℂ) ∈ PℓC.roots := by
    rw [mem_roots (by
      intro h0
      have hdeg0 := congrArg natDegree h0
      rw [hPℓC_deg, natDegree_zero] at hdeg0
      omega)]
    rw [IsRoot, eval_map, ← aeval_def]
    simp only [Pℓ, map_sub, map_sum, map_pow, map_mul, aeval_X, aeval_C]
    have h1 : ∀ i ∈ Finset.Ico 1 ℓ, (0 : ℂ) ^ i = 0 := fun i hi ↦
      zero_pow (by rw [Finset.mem_Ico] at hi; omega)
    rw [Finset.sum_eq_zero h1, zero_pow (by omega)]
    ring
  have hhP0_norm : ‖hPC.eval 0‖ = 1 := by
    have hev : hPC.eval 0 = ((hP.coeff 0 : ℤ) : ℂ) := by
      simp [hPC, eval_map, coeff_zero_eq_eval_zero]
    rw [hev, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, hhP0, Nat.cast_one,
      Int.cast_one]
  have hPC_bound : ∀ β : ℂ, ‖β‖ ≤ 1 → ‖hPC.eval β‖ ≤ (2 : ℝ) ^ vP * (3 : ℝ) ^ dP := by
    intro β hβ_le
    let PC : ℂ[X] := P.map (algebraMap ℤ ℂ)
    have hP_deg_eq : P.natDegree = dP := by
      have hcoeff_iff : ∀ i, P.coeff i = 0 ↔ hP.coeff i = 0 := by
        intro i
        have hi := congrArg (fun g : ℤ[X] ↦ g.coeff i) hcomp
        rw [coeff_comp_C_mul_X_loc, coeff_C_mul] at hi
        have h2i : (2 : ℤ) ^ i ≠ 0 := by positivity
        have h2a : (2 : ℤ) ^ aP ≠ 0 := by positivity
        constructor
        · intro hPi; rw [hPi, mul_zero] at hi; exact (mul_eq_zero.mp hi.symm).resolve_left h2a
        · intro hhPi; rw [hhPi, mul_zero] at hi; exact (mul_eq_zero.mp hi).resolve_left h2i
      have hne_P : P ≠ 0 := fun h ↦ by simp [h] at hPlc
      have hne_hP : hP ≠ 0 := fun h ↦ by simp [h] at hhP0
      refine le_antisymm ?_ ?_
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro i hi
        exact (hcoeff_iff i).mpr (coeff_eq_zero_of_natDegree_lt (by omega))
      · rw [← hdP, natDegree_le_iff_coeff_eq_zero]
        intro i hi
        exact (hcoeff_iff i).mp (coeff_eq_zero_of_natDegree_lt hi)
    have hPC_deg : PC.natDegree = dP := by
      dsimp only [PC]
      rw [natDegree_map_eq_of_injective Int.cast_injective, hP_deg_eq]
    have hPC_splits : PC.Splits := IsAlgClosed.splits PC
    have hPC_roots_card : PC.roots.card = dP := by
      rw [← hPC_deg]
      exact hPC_splits.natDegree_eq_card_roots.symm
    have hPC_lc_norm : ‖PC.leadingCoeff‖ = 1 := by
      have hnat : PC.leadingCoeff = ((P.leadingCoeff : ℤ) : ℂ) := by
        dsimp only [PC]
        rw [leadingCoeff_map_of_injective Int.cast_injective, eq_intCast]
      rw [hnat, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, hPlc, Nat.cast_one,
        Int.cast_one]
    have hPC_eval : ∀ z : ℂ, ‖PC.eval z‖ = (PC.roots.map fun θ ↦ ‖z - θ‖).prod := by
      intro z
      have heq := hPC_splits.eq_prod_roots
      have hz := congrArg (eval z) heq
      rw [eval_mul, eval_C, eval_multiset_prod] at hz
      have hnorm := congrArg norm hz
      rw [norm_mul, hPC_lc_norm, one_mul, norm_multiset_prod_loc, Multiset.map_map] at hnorm
      simpa [Function.comp_def, eval_sub, eval_X, eval_C] using hnorm
    have hterm_le : ∀ θ ∈ PC.roots, ‖(2 : ℂ) * β - θ‖ ≤ 3 * ‖(2 : ℂ) - θ‖ := by
      intro θ hθ
      have hθ_root : aeval θ P = 0 := by
        have hne : PC ≠ 0 := by
          intro h0
          have := congrArg leadingCoeff h0
          simp only [leadingCoeff_zero] at this
          rw [this] at hPC_lc_norm
          norm_num at hPC_lc_norm
        rw [mem_roots hne, IsRoot, eval_map, ← aeval_def] at hθ
        exact hθ
      have h2β : ‖(2 : ℂ) * β‖ ≤ 2 := by
        rw [norm_mul, Complex.norm_ofNat]
        linarith
      rcases hsep θ hθ_root with hin | hout
      · have h1 : ‖(2 : ℂ) * β - θ‖ ≤ 17 / 8 := by
          calc
            ‖(2 : ℂ) * β - θ‖ ≤ ‖(2 : ℂ) * β‖ + ‖θ‖ := norm_sub_le _ _
            _ ≤ 2 + 1 / 8 := by linarith
            _ = 17 / 8 := by norm_num
        have h2 : (15 / 8 : ℝ) ≤ ‖(2 : ℂ) - θ‖ := by
          have htri := norm_sub_norm_le (2 : ℂ) θ
          rw [Complex.norm_ofNat] at htri
          linarith
        linarith
      · have h1 : ‖(2 : ℂ) * β - θ‖ ≤ 2 + ‖θ‖ := by
          calc
            ‖(2 : ℂ) * β - θ‖ ≤ ‖(2 : ℂ) * β‖ + ‖θ‖ := norm_sub_le _ _
            _ ≤ 2 + ‖θ‖ := by linarith
        have h2 : ‖θ‖ - 2 ≤ ‖(2 : ℂ) - θ‖ := by
          have htri := norm_sub_norm_le θ (2 : ℂ)
          rw [norm_sub_rev, Complex.norm_ofNat] at htri
          exact htri
        linarith
    have hprod_le : ‖PC.eval ((2 : ℂ) * β)‖ ≤ (3 : ℝ) ^ dP * ‖PC.eval 2‖ := by
      rw [hPC_eval, hPC_eval]
      have hmult_le :
          (PC.roots.map fun θ ↦ ‖(2 : ℂ) * β - θ‖).prod ≤
            (PC.roots.map fun θ ↦ 3 * ‖(2 : ℂ) - θ‖).prod :=
        multiset_prod_le_prod_loc (fun _ _ ↦ norm_nonneg _) hterm_le
      have hprod_const :
          (PC.roots.map fun θ ↦ 3 * ‖(2 : ℂ) - θ‖).prod =
            (3 : ℝ) ^ dP * (PC.roots.map fun θ ↦ ‖(2 : ℂ) - θ‖).prod := by
        have helem : ∀ M : Multiset ℂ,
            (M.map fun θ ↦ (3 : ℝ) * ‖(2 : ℂ) - θ‖).prod =
              (3 : ℝ) ^ M.card * (M.map fun θ ↦ ‖(2 : ℂ) - θ‖).prod := by
          intro M
          induction M using Multiset.induction with
          | empty => simp
          | @cons a s ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', ih]
            ring
        rw [helem PC.roots, hPC_roots_card]
      exact hmult_le.trans_eq hprod_const
    have hPC_2β : ‖PC.eval ((2 : ℂ) * β)‖ = (2 : ℝ) ^ aP * ‖hPC.eval β‖ := by
      have h1 := congrArg (aeval β) hcomp
      simp only [aeval_comp, map_mul, aeval_X, map_pow, map_ofNat] at h1
      have h2 := congrArg norm h1
      rw [norm_mul, norm_pow, Complex.norm_ofNat] at h2
      simpa [PC, hPC, eval_map, aeval_def] using h2
    have hPC_2 : ‖PC.eval 2‖ = (2 : ℝ) ^ (aP + vP) := by
      have hev : PC.eval 2 = ((P.eval 2 : ℤ) : ℂ) := by
        simp [PC, eval_map]
      rw [hev, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hPeval2
    rw [hPC_2β, hPC_2, pow_add] at hprod_le
    have hpow_le : (2 : ℝ) ^ aP * ‖hPC.eval β‖ ≤ (2 : ℝ) ^ aP * ((2 : ℝ) ^ vP * (3 : ℝ) ^ dP) :=
      hprod_le.trans_eq (by ring)
    exact le_of_mul_le_mul_left hpow_le (by positivity)
  have hℓ1_ne : (ℓ : ℂ) - 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at h'
    have : (4 : ℝ) ≤ ℓ := Nat.cast_le.mpr hℓ
    linarith
  have hne : resultant Pℓ hP ℓ dP ≠ 0 := by
    intro h0
    have h0C : ((resultant Pℓ hP ℓ dP : ℤ) : ℂ) = 0 := by exact_mod_cast h0
    rw [hres_C, mul_eq_zero, pow_eq_zero_iff'] at h0C
    rcases h0C with ⟨hzero, _⟩ | hprod
    · exact hℓ1_ne (neg_eq_zero.mp hzero)
    · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
      rcases hprod with ⟨β, hβ_mem, hβ_eval⟩
      rcases eq_or_ne β 0 with rfl | hβ0
      · have h2 := congrArg norm hβ_eval
        rw [hhP0_norm, norm_zero] at h2
        norm_num at h2
      · have hβ_root : aeval β Pℓ = 0 := by
          have hne_Pℓ : PℓC ≠ 0 := fun h ↦ by
            have := congrArg natDegree h
            rw [hPℓC_deg, natDegree_zero] at this
            omega
          rw [mem_roots hne_Pℓ, IsRoot, eval_map] at hβ_mem
          simpa [aeval_def] using hβ_mem
        have hβ_bnd := norm_root_P_ell_bounds hℓ hβ0 hβ_root
        have haeval_P : aeval ((2 : ℂ) * β) P = 0 := by
          have h1 := congrArg (aeval β) hcomp
          simp only [aeval_comp, map_mul, aeval_X, map_pow, map_ofNat] at h1
          have hhP_beta : aeval β hP = 0 := by simpa [hPC, aeval_def, eval_map] using hβ_eval
          rw [hhP_beta, mul_zero] at h1
          simpa [mul_comm] using h1
        rcases hsep ((2 : ℂ) * β) haeval_P with hin | hout
        · rw [norm_mul, Complex.norm_ofNat] at hin
          linarith
        · rw [norm_mul, Complex.norm_ofNat] at hout
          linarith
  refine ⟨hne, ?_⟩
  have hnat_eq : ((resultant Pℓ hP ℓ dP).natAbs : ℝ) =
      ((ℓ : ℝ) - 1) ^ dP * (PℓC.roots.map fun β ↦ ‖hPC.eval β‖).prod := by
    have hlc_norm : ‖-((ℓ : ℂ) - 1)‖ = (ℓ : ℝ) - 1 := by
      rw [norm_neg]
      have hpos : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
        have : (4 : ℝ) ≤ ℓ := Nat.cast_le.mpr hℓ
        linarith
      rw [show ((ℓ : ℂ) - 1) = (((ℓ : ℝ) - 1 : ℝ) : ℂ) by norm_cast, Complex.norm_real,
        Real.norm_of_nonneg hpos]
    have hres_norm : ((resultant Pℓ hP ℓ dP).natAbs : ℝ) =
        ‖((resultant Pℓ hP ℓ dP : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    calc
      ((resultant Pℓ hP ℓ dP).natAbs : ℝ) =
          ‖((resultant Pℓ hP ℓ dP : ℤ) : ℂ)‖ := hres_norm
      _ = ‖(-((ℓ : ℂ) - 1)) ^ dP * (PℓC.roots.map hPC.eval).prod‖ := by rw [hres_C]
      _ = ‖-((ℓ : ℂ) - 1)‖ ^ dP * ‖(PℓC.roots.map hPC.eval).prod‖ := by
        rw [norm_mul, norm_pow]
      _ = ((ℓ : ℝ) - 1) ^ dP * (PℓC.roots.map fun β ↦ ‖hPC.eval β‖).prod := by
        rw [hlc_norm, norm_multiset_prod_loc, Multiset.map_map]
        rfl
  rw [hnat_eq]
  have hPℓ_card : PℓC.roots.card = ℓ := by
    rw [← hPℓC_deg]
    exact hsplits.natDegree_eq_card_roots.symm
  have hsplit_roots :
      (PℓC.roots.map fun β ↦ ‖hPC.eval β‖).prod =
        ‖hPC.eval 0‖ * ((PℓC.roots.erase 0).map fun β ↦ ‖hPC.eval β‖).prod := by
    have hcons := Multiset.cons_erase h0_mem
    conv_lhs => rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
  rw [hsplit_roots, hhP0_norm, one_mul]
  have hcard_erase : (PℓC.roots.erase 0).card = ℓ - 1 := by
    rw [Multiset.card_erase_of_mem h0_mem, hPℓ_card, Nat.pred_eq_sub_one]
  have hle_prod :
      ((PℓC.roots.erase 0).map fun β ↦ ‖hPC.eval β‖).prod ≤
        ((2 : ℝ) ^ vP * (3 : ℝ) ^ dP) ^ (ℓ - 1) := by
    have hbound : ∀ β ∈ PℓC.roots.erase 0,
        ‖hPC.eval β‖ ≤ (2 : ℝ) ^ vP * (3 : ℝ) ^ dP := by
      intro β hβ
      have hβ_mem := Multiset.mem_of_mem_erase hβ
      rcases eq_or_ne β 0 with rfl | hβ0
      · exact hPC_bound 0 (by simp)
      · have hne_Pℓ : PℓC ≠ 0 := fun h ↦ by
          have := congrArg natDegree h
          rw [hPℓC_deg, natDegree_zero] at this
          omega
        rw [mem_roots hne_Pℓ, IsRoot, eval_map] at hβ_mem
        have hβ_root : aeval β Pℓ = 0 := by rw [aeval_def]; exact hβ_mem
        exact hPC_bound β (norm_root_P_ell_bounds hℓ hβ0 hβ_root).2
    have hle_m : ∀ M : Multiset ℝ, (∀ x ∈ M, 0 ≤ x ∧ x ≤ (2 : ℝ) ^ vP * (3 : ℝ) ^ dP) →
        M.prod ≤ ((2 : ℝ) ^ vP * (3 : ℝ) ^ dP) ^ M.card := by
      intro M hM
      induction M using Multiset.induction with
      | empty => simp
      | @cons a s ih =>
        have ha := hM a (Multiset.mem_cons_self _ _)
        have hs := ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
        have hprod_nonneg : 0 ≤ s.prod :=
          Multiset.prod_nonneg fun x hx ↦ (hM x (Multiset.mem_cons_of_mem hx)).1
        rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact mul_le_mul ha.2 hs hprod_nonneg (by positivity)
    rw [← hcard_erase]
    have hcard_map :
        ((PℓC.roots.erase 0).map fun β ↦ ‖hPC.eval β‖).card = (PℓC.roots.erase 0).card := by
      simp
    rw [← hcard_map]
    exact hle_m ((PℓC.roots.erase 0).map fun β ↦ ‖hPC.eval β‖) fun x hx ↦ by
      rw [Multiset.mem_map] at hx
      rcases hx with ⟨β, hβ, rfl⟩
      exact ⟨norm_nonneg _, hbound β hβ⟩
  have hℓ1_nonneg : 0 ≤ ((ℓ : ℝ) - 1) ^ dP := by
    have : (4 : ℝ) ≤ ℓ := Nat.cast_le.mpr hℓ
    have h0 : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by linarith
    exact pow_nonneg h0 dP
  exact mul_le_mul_of_nonneg_left hle_prod hℓ1_nonneg

private lemma pow_four_mul_162_lt_64_mul_256 :
    ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ^ 4 * 162 ^ (ℓ - 1) < 64 * 256 ^ ℓ := by
  intro ℓ hℓ
  by_cases h14 : ℓ < 14
  · interval_cases ℓ <;> norm_num
  · have hge : 14 ≤ ℓ := by omega
    clear hℓ h14
    induction ℓ, hge using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hm1 : 1 ≤ m := by omega
      have hstep1 : (m + 1) ^ 4 * 14 ^ 4 ≤ m ^ 4 * 15 ^ 4 := by
        have hlin : (m + 1) * 14 ≤ m * 15 := by omega
        calc
          (m + 1) ^ 4 * 14 ^ 4 = ((m + 1) * 14) ^ 4 := by ring
          _ ≤ (m * 15) ^ 4 := Nat.pow_le_pow_left hlin 4
          _ = m ^ 4 * 15 ^ 4 := by ring
      have hconst : 15 ^ 4 * 162 < 256 * 14 ^ 4 := by norm_num
      have hmul_lt :
          (m + 1) ^ 4 * 162 ^ m * 14 ^ 4 < 256 * (m ^ 4 * 162 ^ (m - 1)) * 14 ^ 4 := by
        calc
          (m + 1) ^ 4 * 162 ^ m * 14 ^ 4
              = ((m + 1) ^ 4 * 14 ^ 4) * 162 ^ m := by ring
          _ ≤ (m ^ 4 * 15 ^ 4) * 162 ^ m := Nat.mul_le_mul_right _ hstep1
          _ = (15 ^ 4 * 162) * (m ^ 4 * 162 ^ (m - 1)) := by
            have hpow_m : 162 ^ m = 162 * 162 ^ (m - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
            rw [hpow_m]
            ring
          _ < (256 * 14 ^ 4) * (m ^ 4 * 162 ^ (m - 1)) :=
            Nat.mul_lt_mul_of_pos_right hconst (by positivity)
          _ = 256 * (m ^ 4 * 162 ^ (m - 1)) * 14 ^ 4 := by ring
      have hm_lt : (m + 1) ^ 4 * 162 ^ m < 256 * (m ^ 4 * 162 ^ (m - 1)) :=
        lt_of_mul_lt_mul_right hmul_lt (by positivity)
      have hm_sub : m + 1 - 1 = m := by omega
      rw [hm_sub]
      have hmul256 : 256 * (m ^ 4 * 162 ^ (m - 1)) < 256 * (64 * 256 ^ m) :=
        Nat.mul_lt_mul_of_pos_left ih (by decide)
      calc
        (m + 1) ^ 4 * 162 ^ m < 256 * (m ^ 4 * 162 ^ (m - 1)) := hm_lt
        _ < 256 * (64 * 256 ^ m) := hmul256
        _ = 64 * 256 ^ (m + 1) := by rw [pow_succ']; ring

lemma contradiction_resultant_p_two {ℓ j m k d M aP vP dP : ℕ} {ε : ℤ}
    (hℓ : 4 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k)
    (hM1 : 1 ≤ M) (hM : M ≤ m - ℓ) (hM_lb : 4 * ℓ + 3 ≤ M)
    (ha1 : 1 ≤ aP) (haℓ : aP < ℓ) (had : aP ≤ dP)
    (hdP_deg : 3 * dP < 4 * (aP + vP)) (hvP_le : 2 * vP ≤ aP)
    {P hP hQ : ℤ[X]} (hPlc : P.leadingCoeff.natAbs = 1)
    (hhP0 : (hP.coeff 0).natAbs = 1) (hdP : hP.natDegree = dP)
    (hcomp : P.comp (C 2 * X) = C ((2 : ℤ) ^ aP) * hP)
    (hmul : hP * hQ = example2ScaledPoly 2 ℓ j m k d ε)
    (hgt : ∀ i, aP < i → (2 : ℤ) ∣ hP.coeff i)
    (hfa : ¬ (2 : ℤ) ∣ hP.coeff aP)
    (hPeval2 : (P.eval 2).natAbs = 2 ^ (aP + vP))
    (hsep : ∀ θ : ℂ, aeval θ P = 0 → ‖θ‖ < (1 / 8 : ℝ) ∨ (4 : ℝ) < ‖θ‖) :
    False := by
  let Pℓ : ℤ[X] := (∑ i ∈ Finset.Ico 1 ℓ, X ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ
  have hdvd := pow_mul_dvd_resultant_P_ell hℓ hj hm hk hM1 hM ha1 haℓ had hmul hhP0 hgt hfa hdP
  rcases resultant_P_ell_ne_zero_and_norm_le hℓ hPlc hhP0 hdP hcomp hPeval2 hsep with
    ⟨hne, hupper⟩
  have hres_pos : 0 < (resultant Pℓ hP ℓ dP).natAbs := Int.natAbs_pos.mpr hne
  have hdvd_nat : 2 ^ (aP * M) ∣ (resultant Pℓ hP ℓ dP).natAbs := by
    have : ((2 ^ (aP * M) : ℕ) : ℤ) ∣ resultant Pℓ hP ℓ dP := by exact_mod_cast hdvd
    exact Int.ofNat_dvd_left.mp this
  have hlow_nat : 2 ^ (aP * M) ≤ (resultant Pℓ hP ℓ dP).natAbs :=
    Nat.le_of_dvd hres_pos hdvd_nat
  have hdP_le : dP ≤ 2 * aP := by omega
  have hupper_nat :
      (resultant Pℓ hP ℓ dP).natAbs ≤
        ℓ ^ (2 * aP) * (2 ^ vP * 3 ^ (2 * aP)) ^ (ℓ - 1) := by
    have hupperR :
        ((resultant Pℓ hP ℓ dP).natAbs : ℝ) ≤
          ((ℓ : ℝ) ^ (2 * aP)) * ((2 : ℝ) ^ vP * (3 : ℝ) ^ (2 * aP)) ^ (ℓ - 1) := by
      have h1 : ((ℓ : ℝ) - 1) ^ dP ≤ (ℓ : ℝ) ^ (2 * aP) := by
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) - 1 := by
          have : (4 : ℝ) ≤ ℓ := Nat.cast_le.mpr hℓ
          linarith
        calc
          ((ℓ : ℝ) - 1) ^ dP ≤ (ℓ : ℝ) ^ dP := pow_le_pow_left₀ (by linarith) (by linarith) dP
          _ ≤ (ℓ : ℝ) ^ (2 * aP) := pow_le_pow_right₀ (by linarith) hdP_le
      have h2 : ((2 : ℝ) ^ vP * (3 : ℝ) ^ dP) ^ (ℓ - 1) ≤
          ((2 : ℝ) ^ vP * (3 : ℝ) ^ (2 * aP)) ^ (ℓ - 1) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) hdP_le
      exact hupper.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
    exact_mod_cast hupperR
  have hsq :
      (2 ^ (aP * M)) ^ 2 ≤ (ℓ ^ (2 * aP) * (2 ^ vP * 3 ^ (2 * aP)) ^ (ℓ - 1)) ^ 2 :=
    Nat.pow_le_pow_left (hlow_nat.trans hupper_nat) 2
  have hlhs : (64 * 256 ^ ℓ) ^ aP ≤ (2 ^ (aP * M)) ^ 2 := by
    have hexp : aP * (8 * ℓ + 6) ≤ aP * M * 2 := by
      have hmul := Nat.mul_le_mul_left aP hM_lb
      calc
        aP * (8 * ℓ + 6) = 2 * (aP * (4 * ℓ + 3)) := by ring
        _ ≤ 2 * (aP * M) := Nat.mul_le_mul_left 2 hmul
        _ = aP * M * 2 := by ring
    calc
      (64 * 256 ^ ℓ) ^ aP = (2 ^ 6 * (2 ^ 8) ^ ℓ) ^ aP := by norm_num
      _ = (2 ^ (8 * ℓ + 6)) ^ aP := by
        rw [← pow_mul, ← pow_add, Nat.add_comm 6 (8 * ℓ), Nat.mul_comm 8 ℓ]
      _ = 2 ^ (aP * (8 * ℓ + 6)) := by rw [← pow_mul, Nat.mul_comm aP _]
      _ ≤ 2 ^ (aP * M * 2) := Nat.pow_le_pow_right (by decide) hexp
      _ = (2 ^ (aP * M)) ^ 2 := by rw [pow_mul]
  have hrhs :
      (ℓ ^ (2 * aP) * (2 ^ vP * 3 ^ (2 * aP)) ^ (ℓ - 1)) ^ 2 ≤
        (ℓ ^ 4 * 162 ^ (ℓ - 1)) ^ aP := by
    have hv_pow : (2 ^ (2 * vP)) ^ (ℓ - 1) ≤ (2 ^ aP) ^ (ℓ - 1) :=
      pow_le_pow_left₀ (by positivity) (Nat.pow_le_pow_right (by decide) hvP_le) _
    have hstep :
        (ℓ ^ (2 * aP) * (2 ^ vP * 3 ^ (2 * aP)) ^ (ℓ - 1)) ^ 2 =
          ℓ ^ (4 * aP) * (2 ^ (2 * vP)) ^ (ℓ - 1) * (3 ^ (4 * aP)) ^ (ℓ - 1) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      ring_nf
    have hstep2 :
        ℓ ^ (4 * aP) * (2 ^ aP) ^ (ℓ - 1) * (3 ^ (4 * aP)) ^ (ℓ - 1) =
          (ℓ ^ 4 * 162 ^ (ℓ - 1)) ^ aP := by
      have h1 : ℓ ^ (4 * aP) = (ℓ ^ 4) ^ aP := pow_mul ℓ 4 aP
      have h2 : (2 ^ aP) ^ (ℓ - 1) = (2 ^ (ℓ - 1)) ^ aP := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have h3 : (3 ^ (4 * aP)) ^ (ℓ - 1) = ((3 ^ 4) ^ (ℓ - 1)) ^ aP := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        congr 1
        ring
      calc
        ℓ ^ (4 * aP) * (2 ^ aP) ^ (ℓ - 1) * (3 ^ (4 * aP)) ^ (ℓ - 1)
            = (ℓ ^ 4) ^ aP * (2 ^ (ℓ - 1)) ^ aP * ((3 ^ 4) ^ (ℓ - 1)) ^ aP := by rw [h1, h2, h3]
        _ = (ℓ ^ 4 * (2 ^ (ℓ - 1) * (3 ^ 4) ^ (ℓ - 1))) ^ aP := by
          rw [← mul_pow, ← mul_pow, mul_assoc]
        _ = (ℓ ^ 4 * 162 ^ (ℓ - 1)) ^ aP := by
          rw [← mul_pow]; norm_num
    calc
      (ℓ ^ (2 * aP) * (2 ^ vP * 3 ^ (2 * aP)) ^ (ℓ - 1)) ^ 2
          = ℓ ^ (4 * aP) * (2 ^ (2 * vP)) ^ (ℓ - 1) * (3 ^ (4 * aP)) ^ (ℓ - 1) := hstep
      _ ≤ ℓ ^ (4 * aP) * (2 ^ aP) ^ (ℓ - 1) * (3 ^ (4 * aP)) ^ (ℓ - 1) := by gcongr
      _ = (ℓ ^ 4 * 162 ^ (ℓ - 1)) ^ aP := hstep2
  have hlt := pow_four_mul_162_lt_64_mul_256 ℓ hℓ
  have hpow_lt : (ℓ ^ 4 * 162 ^ (ℓ - 1)) ^ aP < (64 * 256 ^ ℓ) ^ aP :=
    Nat.pow_lt_pow_left hlt (by omega)
  have hbad := (hlhs.trans hsq).trans hrhs
  exact absurd hpow_lt (not_lt.mpr hbad)

end Papers.arxiv_2309_08502
