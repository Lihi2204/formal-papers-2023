module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, Thomas W. Müller,
   "The congruence properties of Romik's sequence of Taylor coefficients of Jacobi's theta
   function $\theta_3$", arXiv:2304.11471, https://arxiv.org/abs/2304.11471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LaurentSeries.LagrangeInversion
public import Papers.arxiv_2304_11471.GeneratingSeries
public import Papers.arxiv_2304_11471.PartitionsAndMatrices

import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Lagrange Matrix Inversion and Partition Expansions for $\mathbf{R}$, $\mathbf{R}^{-1}$, and $v(n)$

Formal power-series and Laurent-series representations of $\mathbf{R}$, $\mathbf{R}^{-1}$, and $r$,
their mutual matrix inversion via Formal Lagrange Inversion, the inverted formula for $d(n)$ in
terms of $v(k)$, and the explicit partition-sum expansion for $v_x(n)$ and $v(n)$ from Sections 1,
2, 6, 8, and 9 of Krattenthaler and Müller (`arXiv:2304.11471`) under standard Lean axioms.

## Main declarations & source correspondence (`main.tex`)

* `\eqref{eq:r2}`, `\eqref{eq:R}`: `romikROf_eq_coeff_seriesUOf_pow`,
  `romikROf_eq_laurentPowerMat`, `romikR_eq_coeff_seriesU_pow`, `romikR_eq_laurentPowerMat`,
  `romikr_eq_coeff_seriesU_pow`, `romikr_two_one`.
* Proposition `\ref{prop:1}`, `\eqref{eq:R^{-1}}`, `\eqref{eq:Ry^{-1}}`, `\eqref{eq:R^(-1)}`,
  `\eqref{eq:R^(-1)p}`, `\eqref{eq:d-v}`, and Section 1 initial values:
  `romikRInvOf_eq_coeff_seriesUOf_zpow`, `romikRInvOf_eq_laurentInvPowerMat`,
  `romikRInv_eq_laurentInvPowerMat`, `romikRInv_eq_coeff_seriesU_zpow`, `romikRInv_two_mul`,
  `sum_romikROf_mul_romikRInvOf`, `sum_romikRInvOf_mul_romikROf`, `sum_romikR_mul_romikRInv`,
  `sum_romikRInv_mul_romikR`, `romikD_eq_sum_romikRInv_mul_romikV`, `romikD_one`, `romikD_two`.
* `\eqref{eq:v(n)Expr}`, `\eqref{eq:Sdef}`: `genVTerm`, `genVTerm_def`,
  `genRecV_eq_sum_partitionTuples`, `romikV_eq_sum_partitionTuples`.

## Formalization Notes

None.
-/

public section

open scoped Finset LaurentSeries Nat PowerSeries
open PaperLib

namespace Papers.arxiv_2304_11471

section MultinomialPowerSeries

@[to_additive]
private lemma prod_Icc_extend_of_support_subset {M : Type*} [CommMonoid M] {A B : ℕ}
    (hAB : A ≤ B) {c : ℕ →₀ ℕ} (hsupp : c.support ⊆ Finset.Icc 1 A)
    (f : ℕ → ℕ → M) (hf0 : ∀ i, f i 0 = 1) :
    ∏ i ∈ Finset.Icc 1 A, f i (c i) = ∏ i ∈ Finset.Icc 1 B, f i (c i) :=
  Finset.prod_subset (Finset.Icc_subset_Icc_right hAB) fun i _ hiA ↦ by
    rw [Finsupp.notMem_support_iff.mp fun hs ↦ hiA (hsupp hs), hf0]

private lemma prod_add_single_one {M : Type*} [CommMonoid M] {s : Finset ℕ} {j : ℕ} (hj : j ∈ s)
    (c₀ : ℕ →₀ ℕ) (f : ℕ → ℕ → M) :
    ∏ i ∈ s, f i ((c₀ + Finsupp.single j 1 : ℕ →₀ ℕ) i) =
      f j (c₀ j + 1) * ∏ i ∈ s.erase j, f i (c₀ i) := by
  rw [← Finset.mul_prod_erase s (fun i ↦ f i ((c₀ + Finsupp.single j 1 : ℕ →₀ ℕ) i)) hj]
  exact congrArg₂ _ (by simp) (Finset.prod_congr rfl fun i hi ↦ by
    simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)])

private lemma sum_single_one_pair {s : Finset ℕ} {j : ℕ} (hj : j ∈ s) :
    (∑ i ∈ s, (Finsupp.single j 1 : ℕ →₀ ℕ) i = 1) ∧
      (∑ i ∈ s, i * (Finsupp.single j 1 : ℕ →₀ ℕ) i = j) :=
  ⟨by rw [Finset.sum_eq_single j (fun i _ hij ↦ Finsupp.single_eq_of_ne hij) (absurd hj),
        Finsupp.single_eq_same],
   by rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [Finsupp.single_eq_of_ne hij, mul_zero])
        (absurd hj), Finsupp.single_eq_same, mul_one]⟩

private lemma add_single_mem_partitionTuples {N m j : ℕ} (hj : j ∈ Finset.Icc 1 N)
    {c₀ : ℕ →₀ ℕ} (hc₀ : c₀ ∈ partitionTuples (N - j) m) :
    c₀ + Finsupp.single j 1 ∈ (partitionTuples N (m + 1)).filter (fun c ↦ 1 ≤ c j) := by
  rcases mem_partitionTuples.mp hc₀ with ⟨hsupp, hsumK, hsumN⟩
  rcases sum_single_one_pair hj with ⟨hs1, hsj⟩
  rw [Finset.mem_filter, mem_partitionTuples]
  have hsumK_ext := (sum_Icc_extend_of_support_subset (Nat.sub_le N j) hsupp
    (fun _ r ↦ r) (fun _ ↦ rfl)).symm.trans hsumK
  have hsumN_ext := (sum_Icc_extend_of_support_subset (Nat.sub_le N j) hsupp
    (fun i r ↦ i * r) (fun _ ↦ mul_zero _)).symm.trans hsumN
  refine ⟨⟨fun i hi ↦ ?_, ?_, ?_⟩, by simp⟩
  · rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi0 | hij
    · exact Finset.Icc_subset_Icc_right (Nat.sub_le N j) (hsupp hi0)
    · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hij)) ▸ hj
  · simp_rw [Finsupp.add_apply, Finset.sum_add_distrib, hsumK_ext, hs1]
  · simp_rw [Finsupp.add_apply, mul_add, Finset.sum_add_distrib, hsumN_ext, hsj]
    exact Nat.sub_add_cancel (Finset.mem_Icc.mp hj).2

private lemma sub_single_mem_partitionTuples {N m j : ℕ} (hj : j ∈ Finset.Icc 1 N)
    {c : ℕ →₀ ℕ} (hc : c ∈ (partitionTuples N (m + 1)).filter (fun c ↦ 1 ≤ c j)) :
    ∃ c₀ ∈ partitionTuples (N - j) m, c₀ + Finsupp.single j 1 = c := by
  rcases Finset.mem_filter.mp hc with ⟨hc_part, hcj⟩
  rcases mem_partitionTuples.mp hc_part with ⟨hsupp, hsumK, hsumN⟩
  rcases sum_single_one_pair hj with ⟨hs1, hsj⟩
  let c₀ : ℕ →₀ ℕ := c.update j (c j - 1)
  have hadd : c₀ + Finsupp.single j 1 = c := by
    ext i; simp only [c₀, Finsupp.add_apply, Finsupp.update_apply]
    rcases eq_or_ne i j with rfl | hij <;> [simp [Nat.sub_add_cancel hcj]; simp [hij]]
  have hsumK0 : ∑ i ∈ Finset.Icc 1 N, c₀ i = m := by
    have h1 : ∑ i ∈ Finset.Icc 1 N, ((c₀ + Finsupp.single j 1 : ℕ →₀ ℕ) i) = m + 1 := by rwa [hadd]
    simp_rw [Finsupp.add_apply, Finset.sum_add_distrib, hs1] at h1; omega
  have hsumN0 : ∑ i ∈ Finset.Icc 1 N, i * c₀ i = N - j := by
    have h1 : ∑ i ∈ Finset.Icc 1 N, i * ((c₀ + Finsupp.single j 1 : ℕ →₀ ℕ) i) = N := by rwa [hadd]
    simp_rw [Finsupp.add_apply, mul_add, Finset.sum_add_distrib, hsj] at h1; omega
  have hsupp0 : c₀.support ⊆ Finset.Icc 1 (N - j) := fun i hi ↦ by
    have hci0 : c₀ i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hci : c i ≠ 0 := by rw [← hadd, Finsupp.add_apply]; omega
    have hi_N := hsupp (Finsupp.mem_support_iff.mpr hci)
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi_N).1,
      (Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero hci0)).trans
        ((Finset.single_le_sum (f := fun r ↦ r * c₀ r) (fun _ _ ↦ Nat.zero_le _) hi_N).trans
          hsumN0.le)⟩
  exact ⟨c₀, mem_partitionTuples.mpr ⟨hsupp0,
    (sum_Icc_extend_of_support_subset (Nat.sub_le N j) hsupp0 (fun _ r ↦ r) (fun _ ↦ rfl)).trans
      hsumK0,
    (sum_Icc_extend_of_support_subset (Nat.sub_le N j) hsupp0 (fun i r ↦ i * r)
      (fun _ ↦ mul_zero _)).trans hsumN0⟩, hadd⟩

private lemma coeff_pow_eq_sum_partitionTuples {K : Type*} [Field K] [CharZero K]
    {F : K⟦X⟧} (hF0 : PowerSeries.constantCoeff F = 0) (N m : ℕ) :
    PowerSeries.coeff N (F ^ m) =
      ∑ c ∈ partitionTuples N m,
        ((m ! : K) / ∏ i ∈ Finset.Icc 1 N, ((c i)! : K)) *
          ∏ i ∈ Finset.Icc 1 N, PowerSeries.coeff i F ^ c i := by
  induction m generalizing N with
  | zero =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hset : partitionTuples 0 0 = {0} := by ext c; simp [mem_partitionTuples, Finsupp.ext_iff]
      simp [hset]
    · have hset : partitionTuples N 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
        rcases mem_partitionTuples.mp hc with ⟨_, hsum0, hsumN⟩
        have hc0 := Finset.sum_eq_zero_iff.mp hsum0
        have h0 : ∑ i ∈ Finset.Icc 1 N, i * c i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hc0 i hi]
        omega
      simp [hset, hN.ne']
  | succ m ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hset : partitionTuples 0 (m + 1) = ∅ := by ext c; simp [mem_partitionTuples]
      rw [hset, Finset.sum_empty, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hF0,
        zero_pow (Nat.succ_ne_zero m)]
    · rw [pow_succ', coeff_mul_eq_sum_range,
        ← Finset.sum_subset (s₁ := Finset.Icc 1 N)
          (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
          (fun j hj1 hj2 ↦ by
            have hj0 : j = 0 := by rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2; omega
            rw [hj0, PowerSeries.coeff_zero_eq_constantCoeff, hF0, zero_mul])]
      have hstep : ∀ j ∈ Finset.Icc 1 N,
          PowerSeries.coeff j F * PowerSeries.coeff (N - j) (F ^ m) =
            ∑ c ∈ partitionTuples N (m + 1),
              (((c j : K) * (m ! : K)) / ∏ i ∈ Finset.Icc 1 N, ((c i)! : K)) *
                ∏ i ∈ Finset.Icc 1 N, PowerSeries.coeff i F ^ c i := by
        intro j hj; rw [ih (N - j), Finset.mul_sum]
        refine (Finset.sum_nbij (fun c₀ ↦ c₀ + Finsupp.single j 1)
          (fun c₀ hc₀ ↦ add_single_mem_partitionTuples hj hc₀)
          (fun _ _ _ _ h ↦ add_right_cancel h)
          (fun c hc ↦
            let ⟨c₀, hc₀, hadd⟩ := sub_single_mem_partitionTuples hj (Finset.mem_coe.mp hc)
            ⟨c₀, Finset.mem_coe.mpr hc₀, hadd⟩)
          (fun c₀ hc₀ ↦ ?_)).trans
          (Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnc ↦ ?_)
        · have hsupp := (mem_partitionTuples.mp hc₀).1
          rw [prod_Icc_extend_of_support_subset (Nat.sub_le N j) hsupp
              (fun _ r ↦ (r ! : K)) (fun _ ↦ by simp),
            prod_Icc_extend_of_support_subset (Nat.sub_le N j) hsupp
              (fun i r ↦ PowerSeries.coeff i F ^ r) (fun _ ↦ pow_zero _),
            prod_add_single_one hj c₀ (fun _ r ↦ (r ! : K)),
            prod_add_single_one hj c₀ (fun i r ↦ PowerSeries.coeff i F ^ r),
            ← Finset.mul_prod_erase (Finset.Icc 1 N) (fun i ↦ ((c₀ i)! : K)) hj,
            ← Finset.mul_prod_erase (Finset.Icc 1 N) (fun i ↦ PowerSeries.coeff i F ^ c₀ i) hj]
          have hcj : (c₀ + Finsupp.single j 1 : ℕ →₀ ℕ) j = c₀ j + 1 := by simp
          rw [hcj, Nat.factorial_succ, Nat.cast_mul, mul_assoc, pow_succ',
            mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))]
          ring
        · rw [Finset.mem_filter, not_and] at hnc
          simp [show c j = 0 by have := hnc hc; omega]
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hsumK_cast : ∑ j ∈ Finset.Icc 1 N, (c j : K) = ((m + 1 : ℕ) : K) := by
        exact_mod_cast (mem_partitionTuples.mp hc).2.1
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.sum_mul]
      rw [hsumK_cast, ← Nat.cast_mul, ← Nat.factorial_succ]

/-- Multinomial power-series identity $R_y(n, k) = 2^{(n - k)/2} \frac{n!}{k!} [X^n] U_y(X)^k$
over any characteristic-zero field `K`. -/
theorem romikROf_eq_coeff_seriesUOf_pow (K : Type*) [Field K] [CharZero K] (y : ℕ → ℤ) (n k : ℕ) :
    (romikROf y n k : K) =
      (2 : K) ^ ((n - k) / 2) * ((n ! : K) / (k ! : K)) *
        PowerSeries.coeff n (seriesUOf K y ^ k) := by
  rw [coeff_pow_eq_sum_partitionTuples (constantCoeff_seriesUOf K y) n k,
    ← Finset.sum_subset (s₁ := oddPartitionTuples n k)
      (fun _ hc ↦ (mem_oddPartitionTuples.mp hc).1) (fun c hc hnc ↦ by
        rw [mem_oddPartitionTuples] at hnc; push Not at hnc
        obtain ⟨i, hi, hi_even, hci⟩ := hnc hc
        have hzero : ∏ j ∈ Finset.Icc 1 n, PowerSeries.coeff j (seriesUOf K y) ^ c j = 0 :=
          Finset.prod_eq_zero hi (by
            rw [coeff_seriesUOf, ite_eq_right (Nat.not_odd_iff_even.mpr hi_even), zero_pow hci])
        rw [hzero, mul_zero]),
    Finset.mul_sum, romikROf_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hpow : ∏ i ∈ Finset.Icc 1 n, PowerSeries.coeff i (seriesUOf K y) ^ c i =
      (∏ i ∈ Finset.Icc 1 n, (y ((i - 1) / 2) : K) ^ c i) /
        ∏ i ∈ Finset.Icc 1 n, ((i ! : K) ^ c i) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rcases Nat.even_or_odd i with hi_ev | ⟨u, rfl⟩
    · simp [(mem_oddPartitionTuples.mp hc).2 i hi hi_ev]
    · rw [coeff_seriesUOf, ite_eq_left (by simp),
        show (2 * u + 1) / 2 = (2 * u + 1 - 1) / 2 by omega, div_pow]
  have hdvd :=
    partitionProdFactorial_dvd (mem_partitionTuples.mp (mem_oddPartitionTuples.mp hc).1).2.2
  have hprod_ne : Nat.cast (R := K) (∏ i ∈ Finset.Icc 1 n, (i ! ^ c i * (c i)!)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _))
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_div hdvd hprod_ne]
  push_cast; rw [hpow, Finset.prod_mul_distrib]
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hp1_ne : (∏ i ∈ Finset.Icc 1 n, ((c i)! : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp2_ne : (∏ i ∈ Finset.Icc 1 n, ((i ! : K) ^ c i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  field_simp

private lemma romikROf_eq_two_pow_mul_laurentPowerMat_one (K : Type*) [Field K] [CharZero K]
    (y : ℕ → ℤ) (n k : ℕ) :
    (romikROf y n k : K) =
      (2 : K) ^ ((n - k) / 2) * LaurentSeries.laurentPowerMat (1 : K) (seriesUOf K y) n k := by
  by_cases hkn : k ≤ n
  · rw [romikROf_eq_coeff_seriesUOf_pow K y n k,
      LaurentSeries.laurentPowerMat_eq_factorial_div (1 : K) (seriesUOf K y) hkn,
      one_pow, one_mul, mul_assoc]
  · have hlt := Nat.lt_of_not_ge hkn
    rw [romikROf_eq_zero_of_lt y hlt, Int.cast_zero,
      LaurentSeries.laurentPowerMat_eq_zero_of_lt (1 : K) (seriesUOf K y) hlt, mul_zero]

/-- Representation of `romikROf` as `LaurentSeries.laurentPowerMat c (seriesUOf K y)` over any
characteristic-zero field `K` with $c^2 = 2$. -/
theorem romikROf_eq_laurentPowerMat (K : Type*) [Field K] [CharZero K]
    {c : K} (hc : c ^ 2 = 2) (y : ℕ → ℤ) (n k : ℕ) :
    (romikROf y n k : K) = LaurentSeries.laurentPowerMat c (seriesUOf K y) n k := by
  by_cases hkn : k ≤ n
  · by_cases hpar : n % 2 = k % 2
    · rw [romikROf_eq_coeff_seriesUOf_pow K y n k,
        LaurentSeries.laurentPowerMat_eq_factorial_div c (seriesUOf K y) hkn,
        ← hc, ← pow_mul, show 2 * ((n - k) / 2) = n - k by omega]
    · rw [romikROf_eq_zero_of_parity_ne y hpar, Int.cast_zero,
        LaurentSeries.laurentPowerMat_eq_factorial_div c (seriesUOf K y) hkn,
        LaurentSeries.coeff_pow_eq_zero_of_isOdd (isOdd_seriesUOf K y) hpar, mul_zero]
  · have hlt := Nat.lt_of_not_ge hkn
    rw [romikROf_eq_zero_of_lt y hlt, Int.cast_zero,
      LaurentSeries.laurentPowerMat_eq_zero_of_lt c (seriesUOf K y) hlt]

/-- Multinomial power-series representation $R(n, k) = 2^{(n - k)/2} \frac{n!}{k!} [X^n] U(X)^k$. -/
theorem romikR_eq_coeff_seriesU_pow (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    (romikR n k : K) =
      (2 : K) ^ ((n - k) / 2) * ((n ! : K) / (k ! : K)) *
        PowerSeries.coeff n (seriesU K ^ k) := by
  rw [romikR_def, seriesU_def]; exact romikROf_eq_coeff_seriesUOf_pow K romikU n k

/-- Representation of `romikR` as `LaurentSeries.laurentPowerMat c (seriesU K)` when $c^2 = 2$. -/
theorem romikR_eq_laurentPowerMat (K : Type*) [Field K] [CharZero K]
    {c : K} (hc : c ^ 2 = 2) (n k : ℕ) :
    (romikR n k : K) = LaurentSeries.laurentPowerMat c (seriesU K) n k := by
  rw [romikR_def, seriesU_def]; exact romikROf_eq_laurentPowerMat K hc romikU n k

/-- Generating-series representation
$r(n, k) = 2^{n - k} \frac{(2n)!}{(2k)!} [X^{2n}] U(X)^{2k}$. -/
theorem romikr_eq_coeff_seriesU_pow (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    (romikr n k : K) =
      (2 : K) ^ (n - k) * (((2 * n)! : K) / ((2 * k)! : K)) *
        PowerSeries.coeff (2 * n) (seriesU K ^ (2 * k)) := by
  rw [romikr_def, romikR_eq_coeff_seriesU_pow K (2 * n) (2 * k),
    show (2 * n - 2 * k) / 2 = n - k by omega]

end MultinomialPowerSeries

section InverseMatrixAndRomikD

private noncomputable def seriesUShiftG (K : Type*) [Field K] (y : ℕ → ℤ) : K⟦X⟧ :=
  PowerSeries.mk fun j ↦ PowerSeries.coeff (j + 1) (seriesUOf K (Function.update y 0 0))

private lemma constantCoeff_seriesUShiftG (K : Type*) [Field K] (y : ℕ → ℤ) :
    PowerSeries.constantCoeff (seriesUShiftG K y) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, seriesUShiftG, PowerSeries.coeff_mk]; simp

private lemma seriesUOf_update_zero (K : Type*) [Field K] (y : ℕ → ℤ) :
    seriesUOf K (Function.update y 0 0) = PowerSeries.X * seriesUShiftG K y := by
  have h := PowerSeries.eq_X_mul_shift_add_const (seriesUOf K (Function.update y 0 0))
  rwa [constantCoeff_seriesUOf, map_zero, add_zero] at h

private lemma seriesUOf_eq_X_mul_one_add (K : Type*) [Field K] {y : ℕ → ℤ} (hy0 : y 0 = 1) :
    seriesUOf K y = PowerSeries.X * (1 + seriesUShiftG K y) := by
  rw [mul_add, mul_one, ← seriesUOf_update_zero]
  ext n; rw [map_add, PowerSeries.coeff_X, coeff_seriesUOf, coeff_seriesUOf]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [hy0]
  · rw [ite_eq_right hn1, zero_add]
    split_ifs with hodd
    · obtain ⟨u, rfl⟩ := hodd
      rw [show (2 * u + 1) / 2 = u by omega, Function.update_of_ne (by omega : u ≠ 0)]
    · rfl

private lemma coeff_inv_one_add_pow {K : Type*} [Field K] {G : K⟦X⟧}
    (hG0 : PowerSeries.constantCoeff G = 0) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    PowerSeries.coeff M (((1 + G)⁻¹ : K⟦X⟧) ^ n) =
      ∑ m ∈ Finset.range (M + 1),
        (-1 : K) ^ m * ((n + m - 1).choose m : K) * PowerSeries.coeff M (G ^ m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hnegG0 : PowerSeries.constantCoeff (-G) = 0 := by rw [map_neg, hG0, neg_zero]
  let fSub := PowerSeries.substAlgHom (R := K) (PowerSeries.HasSubst.of_constantCoeff_zero' hnegG0)
  have hmul :
      (PowerSeries.mk fun m ↦ ((d + m).choose d : K)).subst (-G) * (1 + G) ^ (d + 1) = 1 := by
    have h := congrArg fSub (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one K d)
    rw [map_mul, map_pow, map_sub, map_one, PowerSeries.substAlgHom_X, sub_neg_eq_add,
      PowerSeries.coe_substAlgHom] at h
    exact h
  have hpow : (((1 + G)⁻¹ : K⟦X⟧) ^ (d + 1)) =
      (PowerSeries.mk fun m ↦ ((d + m).choose d : K)).subst (-G) := by
    rw [← one_mul (((1 + G)⁻¹ : K⟦X⟧) ^ (d + 1))]; nth_rw 1 [← hmul]
    rw [mul_assoc, ← mul_pow, PowerSeries.mul_inv_cancel _ (by simp [hG0]), one_pow, mul_one]
  rw [hpow, PowerSeries.coeff_subst_eq_sum_range _ hnegG0 M]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcneg : ((-G) ^ m) = PowerSeries.C ((-1 : K) ^ m) * G ^ m := by
    rw [neg_eq_neg_one_mul, mul_pow, ← map_one PowerSeries.C, ← map_neg, ← map_pow]
  rw [PowerSeries.coeff_mk, hcneg, PowerSeries.coeff_C_mul, smul_eq_mul,
    show d + 1 + m - 1 = d + m by omega, Nat.choose_symm_add]
  ring

private lemma prod_filter_zero_one_eq {M : Type*} [CommMonoid M] {d m : ℕ} {c : ℕ →₀ ℕ}
    (hc : c ∈ (oddPartitionTuples (2 * d + m) m).filter (fun c ↦ c 1 = 0))
    (f : ℕ → ℕ → M) (hf0 : ∀ i, f i 0 = 1) :
    ∏ i ∈ Finset.Icc 1 (2 * d + m), f i (c i) = ∏ i ∈ Finset.Icc 1 (2 * d + 1), f i (c i) := by
  have hsupp : c.support ⊆ Finset.Icc 1 (min (2 * d + m) (2 * d + 1)) := fun i hi ↦ by
    rcases Finset.mem_filter.mp hc with ⟨hc_odd, hc1⟩
    have hi_m :=
      Finset.mem_Icc.mp ((mem_partitionTuples.mp (mem_oddPartitionTuples.mp hc_odd).1).1 hi)
    have hi_b := (oddPartitionTuples_zero_one_bound hc_odd hc1).1 i (Finsupp.mem_support_iff.mp hi)
    exact Finset.mem_Icc.mpr ⟨hi_m.1, le_min hi_m.2 hi_b.2⟩
  rw [← prod_Icc_extend_of_support_subset (min_le_left _ _) hsupp f hf0,
    prod_Icc_extend_of_support_subset (min_le_right _ _) hsupp f hf0]

private lemma oddPartitionTuples_filter_zero_one_dvd {d m : ℕ} {c : ℕ →₀ ℕ}
    (hc : c ∈ (oddPartitionTuples (2 * d + m) m).filter (fun c ↦ c 1 = 0)) :
    (∏ i ∈ Finset.Icc 1 (2 * d + 1), (i ! ^ c i * (c i)!)) ∣ (2 * d + m)! := by
  rw [← prod_filter_zero_one_eq hc (fun i r ↦ i ! ^ r * r !) (fun _ ↦ by simp)]
  exact partitionProdFactorial_dvd
    (mem_partitionTuples.mp (mem_oddPartitionTuples.mp (Finset.mem_filter.mp hc).1).1).2.2

private lemma romikROf_update_zero_eq (y : ℕ → ℤ) (d m : ℕ) :
    romikROf (Function.update y 0 0) (2 * d + m) m =
      ∑ c ∈ (oddPartitionTuples (2 * d + m) m).filter (fun c ↦ c 1 = 0),
        (2 ^ d : ℤ) *
          (((2 * d + m)! / ∏ i ∈ Finset.Icc 1 (2 * d + 1), (i ! ^ c i * (c i)!)) : ℤ) *
          ∏ i ∈ Finset.Icc 1 (2 * d + 1), y ((i - 1) / 2) ^ c i := by
  rw [romikROf_def, show (2 * d + m - m) / 2 = d by omega,
    ← Finset.sum_subset (Finset.filter_subset (fun c : ℕ →₀ ℕ ↦ c 1 = 0) _) (fun c hc hnc ↦ by
      have hc1 : c 1 ≠ 0 := fun h0 ↦ hnc (Finset.mem_filter.mpr ⟨hc, h0⟩)
      have h1_mem := (mem_partitionTuples.mp (mem_oddPartitionTuples.mp hc).1).1
        (Finsupp.mem_support_iff.mpr hc1)
      have hzero : ∏ i ∈ Finset.Icc 1 (2 * d + m), Function.update y 0 0 ((i - 1) / 2) ^ c i = 0 :=
        Finset.prod_eq_zero h1_mem (by
          rw [Nat.sub_self, Nat.zero_div, Function.update_self, zero_pow hc1])
      rw [hzero, mul_zero])]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hbound := (oddPartitionTuples_zero_one_bound (Finset.mem_filter.mp hc).1
    (Finset.mem_filter.mp hc).2).1
  have hy_prod : ∏ i ∈ Finset.Icc 1 (2 * d + m), Function.update y 0 0 ((i - 1) / 2) ^ c i =
      ∏ i ∈ Finset.Icc 1 (2 * d + 1), y ((i - 1) / 2) ^ c i := by
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
      (prod_filter_zero_one_eq hc (fun i r ↦ y ((i - 1) / 2) ^ r) (fun _ ↦ pow_zero _))
    by_cases hci : c i = 0
    · simp [hci]
    · have hi3 := (hbound i hci).1; rw [Function.update_of_ne (by omega : (i - 1) / 2 ≠ 0)]
  rw [prod_filter_zero_one_eq hc (fun i r ↦ i ! ^ r * r !) (fun _ ↦ by simp), hy_prod,
    ← Int.natCast_ediv]
  push_cast; ring

private lemma romikRInvShiftPoly_eq_sum_range_two_mul (y : ℕ → ℤ) (d : ℕ) (k : ℤ) :
    romikRInvShiftPoly y d k =
      ∑ m ∈ Finset.range (2 * d + 1),
        (-1 : ℤ) ^ m * Ring.choose (2 * (d : ℤ) + (m : ℤ) + k - 1) (2 * d + m) *
          romikROf (Function.update y 0 0) (2 * d + m) m := by
  rw [romikRInvShiftPoly_def]
  refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
    (Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hmd ↦ ?_)
  · rw [romikROf_update_zero_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.mem_range] at hmd
    have hemp : (oddPartitionTuples (2 * d + m) m).filter (fun c ↦ c 1 = 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
      have := (oddPartitionTuples_zero_one_bound (Finset.mem_filter.mp hc).1
        (Finset.mem_filter.mp hc).2).2
      omega
    rw [romikROf_update_zero_eq, hemp, Finset.sum_empty, mul_zero]

private lemma romikRInvOf_eq_two_pow_mul_laurentInvPowerMat_one (K : Type*) [Field K] [CharZero K]
    {y : ℕ → ℤ} (hy0 : y 0 = 1) (n k : ℕ) :
    (romikRInvOf y n k : K) =
      (2 : K) ^ ((n - k) / 2) * LaurentSeries.laurentInvPowerMat (1 : K) (seriesUOf K y) n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [romikRInvOf_zero_right, LaurentSeries.laurentInvPowerMat_zero_right]
    split_ifs with hn <;> simp [hn]
  · by_cases hkn : k ≤ n
    · have hn : 0 < n := lt_of_lt_of_le hk hkn
      have h1G_unit : IsUnit (PowerSeries.constantCoeff (1 + seriesUShiftG K y)) := by
        simp [constantCoeff_seriesUShiftG]
      rw [LaurentSeries.laurentInvPowerMat_eq_factorial_div (1 : K) (seriesUOf K y) hk hkn,
        one_pow, one_mul]
      by_cases hpar : n % 2 = k % 2
      · set d := (n - k) / 2
        have hn_eq : n = k + 2 * d := by omega
        rw [hn_eq, romikRInvOf_add_two_mul, ← hn_eq,
          LaurentSeries.coeff_neg_zpow_of_eq_X_mul (seriesUOf_eq_X_mul_one_add K hy0)
            h1G_unit hn hk, ite_eq_left hkn, show n - k = 2 * d by omega,
          coeff_inv_one_add_pow (constantCoeff_seriesUShiftG K y) hn (2 * d),
          romikRInvShiftPoly_eq_sum_range_two_mul, Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hchoose_int : Ring.choose (2 * (d : ℤ) + (m : ℤ) + (k : ℤ) - 1) (2 * d + m) =
            ((n + m - 1).choose (2 * d + m) : ℤ) := by
          rw [show 2 * (d : ℤ) + (m : ℤ) + (k : ℤ) - 1 = ((n + m - 1 : ℕ) : ℤ) by omega,
            Ring.choose_natCast]
        have hcoeff_eq : PowerSeries.coeff (2 * d + m) (seriesUOf K (Function.update y 0 0) ^ m) =
            PowerSeries.coeff (2 * d) (seriesUShiftG K y ^ m) := by
          rw [seriesUOf_update_zero, mul_pow, PowerSeries.coeff_X_pow_mul]
        rw [hchoose_int, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Int.cast_natCast, romikROf_eq_coeff_seriesUOf_pow K _ (2 * d + m) m,
          show (2 * d + m - m) / 2 = d by omega, hcoeff_eq]
        have hch1 := congrArg (Nat.cast (R := K))
          (Nat.choose_mul_factorial_mul_factorial (by omega : 2 * d + m ≤ n + m - 1))
        have hch2 := congrArg (Nat.cast (R := K))
          (Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n + m - 1))
        rw [show n + m - 1 - (2 * d + m) = k - 1 by omega] at hch1
        rw [show n + m - 1 - m = n - 1 by omega] at hch2
        push_cast at hch1 hch2
        have hk1_ne : (((k - 1)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm_ne : ((m ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hrel : ((n + m - 1).choose (2 * d + m) : K) * (((2 * d + m)! : K) / (m ! : K)) =
            (((n - 1)! : K) / ((k - 1)! : K)) * ((n + m - 1).choose m : K) := by
          rw [← mul_div_assoc, div_mul_eq_mul_div, div_eq_div_iff hm_ne hk1_ne, hch1, ← hch2]
          ring
        linear_combination ((2 : K) ^ d * (-1 : K) ^ m *
          PowerSeries.coeff (2 * d) (seriesUShiftG K y ^ m)) * hrel
      · rw [romikRInvOf_eq_zero_of_parity_ne y hpar, Int.cast_zero,
          LaurentSeries.coeff_neg_zpow_eq_zero_of_isOdd (isOdd_seriesUOf K y)
            (by simp [hy0]) hn hk hpar, mul_zero, mul_zero]
    · have hlt := Nat.lt_of_not_ge hkn
      rw [romikRInvOf_eq_zero_of_lt y hlt, Int.cast_zero,
        LaurentSeries.laurentInvPowerMat_eq_zero_of_lt (1 : K) (seriesUOf K y) hlt, mul_zero]

/-- Negative-Laurent-power formula
$R_y^{-1}(n, k) = 2^{(n - k)/2} \frac{(n - 1)!}{(k - 1)!} [X^{-k}] U_y(X)^{-n}$ for $y(0) = 1$
and $k \ge 1$. -/
theorem romikRInvOf_eq_coeff_seriesUOf_zpow (K : Type*) [Field K] [CharZero K]
    {y : ℕ → ℤ} (hy0 : y 0 = 1) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (romikRInvOf y n k : K) =
      (2 : K) ^ ((n - k) / 2) * (((n - 1)! : K) / ((k - 1)! : K)) *
        ((seriesUOf K y : K⸨X⸩) ^ (-(n : ℤ))).coeff (-(k : ℤ)) := by
  by_cases hkn : k ≤ n
  · rw [romikRInvOf_eq_two_pow_mul_laurentInvPowerMat_one K hy0 n k,
      LaurentSeries.laurentInvPowerMat_eq_factorial_div (1 : K) (seriesUOf K y) hk hkn,
      one_pow, one_mul, mul_assoc]
  · have hlt := Nat.lt_of_not_ge hkn
    rw [romikRInvOf_eq_zero_of_lt y hlt, Int.cast_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [HahnSeries.coeff_one]; omega
    · have h1G_unit : IsUnit (PowerSeries.constantCoeff (1 + seriesUShiftG K y)) := by
        simp [constantCoeff_seriesUShiftG]
      rw [LaurentSeries.coeff_neg_zpow_of_eq_X_mul (seriesUOf_eq_X_mul_one_add K hy0)
        h1G_unit hn hk, ite_eq_right hkn, mul_zero]

/-- Representation of `romikRInvOf` as `LaurentSeries.laurentInvPowerMat c (seriesUOf K y)` over
any characteristic-zero field `K` with $c^2 = 2$ when $y(0) = 1$. -/
theorem romikRInvOf_eq_laurentInvPowerMat (K : Type*) [Field K] [CharZero K]
    {c : K} (hc : c ^ 2 = 2) {y : ℕ → ℤ} (hy0 : y 0 = 1) (n k : ℕ) :
    (romikRInvOf y n k : K) = LaurentSeries.laurentInvPowerMat c (seriesUOf K y) n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [romikRInvOf_zero_right, LaurentSeries.laurentInvPowerMat_zero_right]; split_ifs <;> simp
  · by_cases hkn : k ≤ n
    · rw [LaurentSeries.laurentInvPowerMat_eq_factorial_div c (seriesUOf K y) hk hkn]
      by_cases hpar : n % 2 = k % 2
      · rw [romikRInvOf_eq_coeff_seriesUOf_zpow K hy0 n hk, ← hc, ← pow_mul,
          show 2 * ((n - k) / 2) = n - k by omega]
      · rw [romikRInvOf_eq_zero_of_parity_ne y hpar, Int.cast_zero,
          LaurentSeries.coeff_neg_zpow_eq_zero_of_isOdd (isOdd_seriesUOf K y)
            (by simp [hy0]) (lt_of_lt_of_le hk hkn) hk hpar, mul_zero]
    · have hlt := Nat.lt_of_not_ge hkn
      rw [romikRInvOf_eq_zero_of_lt y hlt, Int.cast_zero,
        LaurentSeries.laurentInvPowerMat_eq_zero_of_lt c (seriesUOf K y) hlt]

/-- Representation of `romikRInv` as `LaurentSeries.laurentInvPowerMat c (seriesU K)` when
$c^2 = 2$. -/
theorem romikRInv_eq_laurentInvPowerMat (K : Type*) [Field K] [CharZero K]
    {c : K} (hc : c ^ 2 = 2) (n k : ℕ) :
    (romikRInv n k : K) = LaurentSeries.laurentInvPowerMat c (seriesU K) n k := by
  rw [romikRInv_def, seriesU_def]; exact romikRInvOf_eq_laurentInvPowerMat K hc romikU_zero n k

/-- Negative-Laurent-power formula
$R^{-1}(n, k) = 2^{(n - k)/2} \frac{(n - 1)!}{(k - 1)!} [X^{-k}] U(X)^{-n}$ for $k \ge 1$. -/
theorem romikRInv_eq_coeff_seriesU_zpow (K : Type*) [Field K] [CharZero K]
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (romikRInv n k : K) =
      (2 : K) ^ ((n - k) / 2) * (((n - 1)! : K) / ((k - 1)! : K)) *
        ((seriesU K : K⸨X⸩) ^ (-(n : ℤ))).coeff (-(k : ℤ)) := by
  rw [romikRInv_def, seriesU_def]; exact romikRInvOf_eq_coeff_seriesUOf_zpow K romikU_zero n hk

/-- Explicit integer partition-sum formula for $R^{-1}(2n, 2k)$ when $1 \le k \le n$. -/
theorem romikRInv_two_mul {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    romikRInv (2 * n) (2 * k) =
      ∑ m ∈ Finset.range (n - k + 1),
        ∑ c ∈ (oddPartitionTuples (2 * n - 2 * k + m) m).filter (fun c ↦ c 1 = 0),
          (-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ) *
            (((2 * n + m - 1)! / ((2 * k - 1)! *
              ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!))) : ℤ) *
            ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), romikU ((i - 1) / 2) ^ c i := by
  have hn_eq : 2 * n = 2 * k + 2 * (n - k) := by omega
  have h2nk : 2 * (n - k) = 2 * n - 2 * k := by omega
  rw [romikRInv_def, hn_eq, romikRInvOf_add_two_mul, romikRInvShiftPoly_def, ← hn_eq]
  simp_rw [h2nk]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun c hc ↦ ?_
  obtain ⟨q, hq⟩ : (∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!)) ∣
      (2 * n - 2 * k + m)! := by
    rw [← h2nk]; exact oddPartitionTuples_filter_zero_one_dvd (by rwa [h2nk])
  have hchoose_int :
      Ring.choose ((2 * ((n - k : ℕ) : ℤ) + (m : ℤ)) + ((2 * k : ℕ) : ℤ) - 1) (2 * n - 2 * k + m) =
        (((2 * n + m - 1).choose (2 * n - 2 * k + m) : ℕ) : ℤ) := by
    rw [show (2 * ((n - k : ℕ) : ℤ) + (m : ℤ)) + ((2 * k : ℕ) : ℤ) - 1 =
      ((2 * n + m - 1 : ℕ) : ℤ) by omega, Ring.choose_natCast]
  have hfac_eq : (2 * n + m - 1)! =
      ((2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!)) *
        ((2 * n + m - 1).choose (2 * n - 2 * k + m) * q) := by
    have hch :=
      Nat.choose_mul_factorial_mul_factorial (by omega : 2 * n - 2 * k + m ≤ 2 * n + m - 1)
    rw [show 2 * n + m - 1 - (2 * n - 2 * k + m) = 2 * k - 1 by omega, hq] at hch; linarith
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!) :=
    Finset.prod_pos fun _ _ ↦ Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.factorial_pos _)
  rw [← Int.natCast_ediv, ← Int.natCast_mul, ← Int.natCast_ediv, hchoose_int, hq,
    Nat.mul_div_cancel_left q hprod_pos, hfac_eq,
    Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.factorial_pos _) hprod_pos)]
  push_cast; ring

private lemma sum_parity_scaled_orthogonality {A B : ℕ → ℕ → ℤ} {A' B' : ℕ → ℕ → ℚ}
    (hApar : ∀ {a b}, a % 2 ≠ b % 2 → A a b = 0) (hBpar : ∀ {a b}, a % 2 ≠ b % 2 → B a b = 0)
    (hAeq : ∀ a b, (A a b : ℚ) = (2 : ℚ) ^ ((a - b) / 2) * A' a b)
    (hBeq : ∀ a b, (B a b : ℚ) = (2 : ℚ) ^ ((a - b) / 2) * B' a b)
    (horth : ∀ a b, ∑ j ∈ Finset.Icc b a, A' a j * B' j b = if a = b then 1 else 0) (n k : ℕ) :
    ∑ j ∈ Finset.Icc k n, A n j * B j k = if n = k then 1 else 0 := by
  by_cases hpar : n % 2 = k % 2
  · apply Int.cast_injective (α := ℚ); push_cast
    have hterm : ∀ j ∈ Finset.Icc k n,
        (A n j : ℚ) * (B j k : ℚ) = (2 : ℚ) ^ ((n - k) / 2) * (A' n j * B' j k) := by
      intro j hj; rw [Finset.mem_Icc] at hj
      by_cases hjpar : j % 2 = k % 2
      · rw [hAeq n j, hBeq j k]
        have hpow : (2 : ℚ) ^ ((n - j) / 2) * (2 : ℚ) ^ ((j - k) / 2) =
            (2 : ℚ) ^ ((n - k) / 2) := by
          rw [← pow_add, show (n - j) / 2 + (j - k) / 2 = (n - k) / 2 by omega]
        linear_combination (A' n j * B' j k) * hpow
      · have h0 := hBeq j k; rw [hBpar hjpar, Int.cast_zero] at h0
        rw [hBpar hjpar, Int.cast_zero, mul_zero,
          (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ (by norm_num)), mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, horth n k]
    split_ifs with hnk <;> simp [hnk]
  · rw [ite_eq_right (fun h : n = k ↦ hpar (h ▸ rfl))]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjpar : j % 2 = k % 2
    · rw [hApar (by omega : n % 2 ≠ j % 2), zero_mul]
    · rw [hBpar hjpar, mul_zero]

/-- Right-inverse orthogonality $\sum_{j=k}^n R_y(n, j) R_y^{-1}(j, k) = \delta_{n, k}$ when
$y(0) = 1$. -/
theorem sum_romikROf_mul_romikRInvOf {y : ℕ → ℤ} (hy0 : y 0 = 1) (n k : ℕ) :
    ∑ j ∈ Finset.Icc k n, romikROf y n j * romikRInvOf y j k = if n = k then 1 else 0 :=
  sum_parity_scaled_orthogonality (romikROf_eq_zero_of_parity_ne y)
    (romikRInvOf_eq_zero_of_parity_ne y) (romikROf_eq_two_pow_mul_laurentPowerMat_one ℚ y)
    (romikRInvOf_eq_two_pow_mul_laurentInvPowerMat_one ℚ hy0)
    (LaurentSeries.sum_laurentPowerMat_mul_laurentInvPowerMat (1 : ℚ)
      (constantCoeff_seriesUOf ℚ y) (by simp [hy0])) n k

/-- Left-inverse orthogonality $\sum_{j=k}^n R_y^{-1}(n, j) R_y(j, k) = \delta_{n, k}$ when
$y(0) = 1$. -/
theorem sum_romikRInvOf_mul_romikROf {y : ℕ → ℤ} (hy0 : y 0 = 1) (n k : ℕ) :
    ∑ j ∈ Finset.Icc k n, romikRInvOf y n j * romikROf y j k = if n = k then 1 else 0 :=
  sum_parity_scaled_orthogonality (romikRInvOf_eq_zero_of_parity_ne y)
    (romikROf_eq_zero_of_parity_ne y) (romikRInvOf_eq_two_pow_mul_laurentInvPowerMat_one ℚ hy0)
    (romikROf_eq_two_pow_mul_laurentPowerMat_one ℚ y)
    (LaurentSeries.sum_laurentInvPowerMat_mul_laurentPowerMat (1 : ℚ)
      (constantCoeff_seriesUOf ℚ y) (by simp [hy0])) n k

/-- Right-inverse orthogonality $\sum_{j=k}^n R(n, j) R^{-1}(j, k) = \delta_{n, k}$. -/
theorem sum_romikR_mul_romikRInv (n k : ℕ) :
    ∑ j ∈ Finset.Icc k n, romikR n j * romikRInv j k = if n = k then 1 else 0 := by
  simp_rw [romikR_def, romikRInv_def]; exact sum_romikROf_mul_romikRInvOf romikU_zero n k

/-- Left-inverse orthogonality $\sum_{j=k}^n R^{-1}(n, j) R(j, k) = \delta_{n, k}$. -/
theorem sum_romikRInv_mul_romikR (n k : ℕ) :
    ∑ j ∈ Finset.Icc k n, romikRInv n j * romikR j k = if n = k then 1 else 0 := by
  simp_rw [romikRInv_def, romikR_def]; exact sum_romikRInvOf_mul_romikROf romikU_zero n k

private lemma sum_romikRInv_two_mul_mul_romikr (n m : ℕ) :
    ∑ k ∈ Finset.Icc m n, romikRInv (2 * n) (2 * k) * romikr k m = if n = m then 1 else 0 := by
  have hsub : (Finset.Icc m n).image (fun k ↦ 2 * k) ⊆ Finset.Icc (2 * m) (2 * n) := by
    intro j hj; simp only [Finset.mem_image, Finset.mem_Icc] at hj ⊢
    rcases hj with ⟨k, hk, rfl⟩; omega
  have hbij : ∑ j ∈ Finset.Icc (2 * m) (2 * n), romikRInv (2 * n) j * romikR j (2 * m) =
      ∑ k ∈ Finset.Icc m n, romikRInv (2 * n) (2 * k) * romikr k m := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [romikr_def]
    · intro j hj1 hj2; rw [Finset.mem_Icc] at hj1
      simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and] at hj2
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd (by omega) (hj2 k (by omega))
      · rw [romikR_eq_zero_of_parity_ne (by omega), mul_zero]
  rw [← hbij, sum_romikRInv_mul_romikR (2 * n) (2 * m)]; split_ifs <;> omega

/-- Inverted triangular formula $d(n) = \sum_{k=0}^n R^{-1}(2n, 2k) v(k)$ for Romik's sequence. -/
theorem romikD_eq_sum_romikRInv_mul_romikV (n : ℕ) :
    romikD n = ∑ k ∈ Finset.range (n + 1), romikRInv (2 * n) (2 * k) * romikV k := by
  have hexp : ∑ k ∈ Finset.range (n + 1), romikRInv (2 * n) (2 * k) * romikV k =
      ∑ k ∈ Finset.range (n + 1),
        ∑ m ∈ Finset.range (n + 1), (romikRInv (2 * n) (2 * k) * romikr k m) * romikD m := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rw [romikV_eq_sum_romikr_mul_romikD k, Finset.mul_sum]
    simp_rw [← mul_assoc]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hmk ↦ ?_
    rw [Finset.mem_range] at hmk; rw [romikr_eq_zero_of_lt (by omega : k < m), mul_zero, zero_mul]
  rw [hexp, Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1), (romikRInv (2 * n) (2 * k) * romikr k m) * romikD m =
        (if n = m then 1 else 0) * romikD m := by
    intro m hm; rw [Finset.mem_range] at hm
    rw [← Finset.sum_mul, ← sum_romikRInv_two_mul_mul_romikr n m]; congr 1
    refine (Finset.sum_subset (fun k hk ↦ ?_) fun k hk1 hk2 ↦ ?_).symm
    · exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
    · rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2
      rw [romikr_eq_zero_of_lt (by omega : k < m), mul_zero]
  rw [Finset.sum_congr rfl hinner,
    Finset.sum_eq_single n (fun m _ hmn ↦ by rw [ite_eq_right hmn.symm, zero_mul])
      (absurd (Finset.mem_range.mpr (Nat.lt_succ_self n))),
    ite_eq_left rfl, one_mul]

/-- Concrete subdiagonal entry $r(2, 1) = 48$ of Romik's lower-triangular matrix. -/
theorem romikr_two_one : romikr 2 1 = 48 := by
  apply Int.cast_injective (α := ℚ)
  rw [romikr_eq_coeff_seriesU_pow ℚ 2 1, sq, coeff_mul_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, seriesU_def, coeff_seriesUOf]
  rw [romikU_zero, romikU_one]; norm_num [Nat.odd_iff, Nat.factorial]

/-- Concrete initial value $d(1) = 1$ of Romik's sequence. -/
theorem romikD_one : romikD 1 = 1 := by
  rw [romikD_eq (by omega : 0 < 1), Finset.sum_range_one, romikV_one, romikr_zero_right,
    romikD_zero]; norm_num

/-- Concrete initial value $d(2) = -1$ of Romik's sequence. -/
theorem romikD_two : romikD 2 = -1 := by
  rw [romikD_eq (by omega : 0 < 2), Finset.sum_range_succ, Finset.sum_range_one, romikV_two,
    romikr_zero_right, romikD_zero, romikr_two_one, romikD_one]; norm_num

end InverseMatrixAndRomikD

section PartitionExpansionV

/-- Summand $S(n, k, c)$ in the explicit integer partition expansion of $v_x(n)$. -/
def genVTerm (x : ℕ → ℤ) (n k : ℕ) (c : ℕ →₀ ℕ) : ℤ :=
  (-1 : ℤ) ^ (k - 1) * (∏ j ∈ Finset.Icc 1 (k - 1), (2 * (j : ℤ) - 1)) * (2 ^ (n - k) : ℤ) *
    (((2 * n)! / ∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!)) : ℤ) *
    ∏ i ∈ Finset.Icc 1 n, x i ^ c i

/-- Definitional expansion of `genVTerm`. -/
theorem genVTerm_def (x : ℕ → ℤ) (n k : ℕ) (c : ℕ →₀ ℕ) :
    genVTerm x n k c =
      (-1 : ℤ) ^ (k - 1) * (∏ j ∈ Finset.Icc 1 (k - 1), (2 * (j : ℤ) - 1)) * (2 ^ (n - k) : ℤ) *
        (((2 * n)! / ∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!)) : ℤ) *
        ∏ i ∈ Finset.Icc 1 n, x i ^ c i := by
  rfl

private lemma ringChoose_half {k : ℕ} (hk : 1 ≤ k) :
    Ring.choose (1 / 2 : ℚ) k =
      (-1 : ℚ) ^ (k - 1) * (∏ j ∈ Finset.Icc 1 (k - 1), (2 * (j : ℚ) - 1)) /
        ((2 : ℚ) ^ k * (k ! : ℚ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => rw [Ring.choose_one_right]; norm_num
  | succ m ih =>
    have hrec := Ring.choose_smul_choose (1 / 2 : ℚ) (Nat.le_succ (m + 1))
    rw [Nat.choose_succ_self_right, show m + 2 - (m + 1) = 1 by omega, Ring.choose_one_right,
      nsmul_eq_mul] at hrec
    have hm2_ne : ((m + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : Ring.choose (1 / 2 : ℚ) (m + 1 + 1) =
        Ring.choose (1 / 2 : ℚ) (m + 1) * ((1 / 2 : ℚ) - ((m + 1 : ℕ) : ℚ)) /
          ((m + 2 : ℕ) : ℚ) := by rw [eq_div_iff hm2_ne, mul_comm]; exact hrec
    have hfac : (((m + 1 + 1)! : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) * (((m + 1)! : ℕ) : ℚ) := by
      exact_mod_cast Nat.factorial_succ (m + 1)
    rw [hstep, ih (Nat.le_add_left 1 m)]; simp only [Nat.add_sub_cancel]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), hfac, pow_succ']
    have hm1_fac : (((m + 1)! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2_pow : (2 : ℚ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast; field_simp; ring

private lemma binomialHalfSeries_sq :
    (PowerSeries.mk fun k ↦ Ring.choose (1 / 2 : ℚ) k) ^ 2 = 1 + PowerSeries.X := by
  ext k; rw [sq, PowerSeries.coeff_mul]; simp_rw [PowerSeries.coeff_mk]
  rw [← Ring.add_choose_eq k (Commute.refl _), show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    Ring.choose_natCast]
  rcases k with _ | _ | k <;> [simp; simp;
    (rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]; simp [PowerSeries.coeff_X])]

/-- Explicit integer partition-sum expansion
$v_x(n) = \sum_{k=1}^n \sum_{c \in \mathcal{P}_{n, k}} S(n, k, c)$ when $x(0) = 1$ and $n \ge 1$. -/
theorem genRecV_eq_sum_partitionTuples {x : ℕ → ℤ} (hx0 : x 0 = 1) {n : ℕ} (hn : 1 ≤ n) :
    genRecV x n = ∑ k ∈ Finset.Icc 1 n, ∑ c ∈ partitionTuples n k, genVTerm x n k c := by
  apply Int.cast_injective (α := ℚ)
  let B : ℚ⟦X⟧ := PowerSeries.mk fun k ↦ Ring.choose (1 / 2 : ℚ) k
  let F₁ : ℚ⟦X⟧ := PowerSeries.mk fun j ↦ if j = 0 then 0 else (x j : ℚ) / ((2 * j)! : ℚ)
  let V₁ : ℚ⟦X⟧ := PowerSeries.mk fun m ↦ PowerSeries.coeff (2 * m) (seriesVOf ℚ x)
  have hF₁0 : PowerSeries.constantCoeff F₁ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have hV₁_sq : V₁ ^ 2 = 1 + F₁ := by
    ext m; rw [sq, coeff_mul_eq_sum_range]
    have hsub : (Finset.range (m + 1)).image (fun j ↦ 2 * j) ⊆ Finset.range (2 * m + 1) := by
      intro r hr; simp only [Finset.mem_image, Finset.mem_range] at hr ⊢
      rcases hr with ⟨j, hj, rfl⟩; omega
    have hbij : ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff j V₁ * PowerSeries.coeff (m - j) V₁ =
        PowerSeries.coeff (2 * m) (seriesVOf ℚ x ^ 2) := by
      rw [sq, coeff_mul_eq_sum_range, ← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [V₁, PowerSeries.coeff_mk, show 2 * m - 2 * j = 2 * (m - j) by omega]
      · intro r hr1 hr2; rw [Finset.mem_range] at hr1
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hr2
        rcases Nat.even_or_odd r with ⟨j, rfl⟩ | hr_odd
        · exact absurd (by omega) (hr2 j (by omega))
        · simp [Nat.not_even_iff_odd.mpr hr_odd]
    rw [hbij, seriesVOf_sq ℚ hx0, PowerSeries.coeff_mk, ite_eq_left (even_two_mul m),
      Nat.mul_div_cancel_left _ (by omega : 0 < 2), map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos m with rfl | hm <;> [simp [hx0]; simp [hm.ne']]
  have hB_sq : (B.subst F₁) ^ 2 = V₁ ^ 2 := by
    rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hF₁0),
      ← map_pow, binomialHalfSeries_sq, map_add, map_one, PowerSeries.substAlgHom_X, hV₁_sq]
  have hsum_unit : IsUnit (V₁ + B.subst F₁) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst_eq_sum_range B hF₁0 0, Finset.sum_range_one]
    simp [V₁, B]
  have hV₁_eq : V₁ = B.subst F₁ :=
    sub_eq_zero.mp (hsum_unit.mul_left_eq_zero.mp (by linear_combination hB_sq.symm))
  have hcoeffV : PowerSeries.coeff (2 * n) (seriesVOf ℚ x) =
      ∑ k ∈ Finset.Icc 1 n, Ring.choose (1 / 2 : ℚ) k * PowerSeries.coeff n (F₁ ^ k) := by
    rw [show PowerSeries.coeff (2 * n) (seriesVOf ℚ x) = PowerSeries.coeff n (B.subst F₁) by
      rw [← hV₁_eq]; simp [V₁], PowerSeries.coeff_subst_eq_sum_range B hF₁0 n]
    simp_rw [B, PowerSeries.coeff_mk]
    refine (Finset.sum_subset (fun k hk ↦ ?_) fun k hk1 hk2 ↦ ?_).symm
    · exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
    · rw [show k = 0 by rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2; omega]
      simp [show n ≠ 0 by omega]
  rw [coeff_seriesVOf_eq_genRecV ℚ x n, hcoeffV, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [ringChoose_half hk.1, coeff_pow_eq_sum_partitionTuples hF₁0 n k, Int.cast_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hdvd := evenPartitionProdFactorial_dvd (mem_partitionTuples.mp hc).2.2
  have hprod_ne : Nat.cast (R := ℚ) (∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _))
  have hpowF : ∏ i ∈ Finset.Icc 1 n, PowerSeries.coeff i F₁ ^ c i =
      (∏ i ∈ Finset.Icc 1 n, (x i : ℚ) ^ c i) / ∏ i ∈ Finset.Icc 1 n, (((2 * i)! : ℚ) ^ c i) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [F₁, show i ≠ 0 by have := (Finset.mem_Icc.mp hi).1; omega, div_pow]
  rw [genVTerm_def, ← Int.natCast_ediv]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_natCast]
  rw [Nat.cast_div hdvd hprod_ne]; push_cast
  rw [hpowF, Finset.prod_mul_distrib,
    show (2 : ℚ) ^ n = (2 : ℚ) ^ (n - k) * (2 : ℚ) ^ k by rw [← pow_add, Nat.sub_add_cancel hk.2]]
  have hk_ne : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2k_ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hp1_ne : (∏ i ∈ Finset.Icc 1 n, ((c i)! : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp2_ne : (∏ i ∈ Finset.Icc 1 n, (((2 * i)! : ℚ) ^ c i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  field_simp

/-- Explicit integer partition-sum expansion for Romik's sequence $v(n)$ when $n \ge 1$. -/
theorem romikV_eq_sum_partitionTuples {n : ℕ} (hn : 1 ≤ n) :
    romikV n =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ c ∈ partitionTuples n k, genVTerm (fun j ↦ (pi3 j : ℤ)) n k c := by
  rw [romikV_def]; exact genRecV_eq_sum_partitionTuples (by simp) hn

end PartitionExpansionV

end Papers.arxiv_2304_11471

end
