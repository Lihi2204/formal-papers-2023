module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae san Kim, Hye Kyung Kim, Taekyun Kim,
   "New approach to $\lambda$-stirling numbers", arXiv:2308.09486,
   https://arxiv.org/abs/2308.09486. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09486.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Orthogonality and Inversion Relations for $\lambda$-Stirling and $\lambda$-$r$-Stirling Numbers

Formalization of Theorem 1 and Corollary 2 of Kim, Kim, and Kim,
*New approach to $\lambda$-Stirling numbers* (`arXiv:2308.09486v1`, Section 1): two-sided
orthogonality, finite forward/backward linear inversion, and infinite-series inversion for
$\lambda$-analogues of $r$-Stirling numbers and $\lambda$-Stirling numbers.

## Main declarations

- `sum_neg_one_pow_mul_lambdaRStirlingFirst_mul_lambdaRStirlingSecond`: Theorem 1(a),
  $\sum_{k=l}^{n} (-1)^{n-k} \genfrac{[}{]}{0pt}{}{n+r}{k+r}_{r,\lambda}
  \genfrac{\{}{\}}{0pt}{}{k+r}{l+r}_{r,\lambda} = \delta_{n, l}$.
- `sum_neg_one_pow_mul_lambdaRStirlingSecond_mul_lambdaRStirlingFirst`: Theorem 1(b),
  $\sum_{k=l}^{n} (-1)^{k-l} \genfrac{[}{]}{0pt}{}{k+r}{l+r}_{r,\lambda}
  \genfrac{\{}{\}}{0pt}{}{n+r}{k+r}_{r,\lambda} = \delta_{n, l}$.
- `lambdaRStirling_inversion_range_iff`, `lambdaRStirling_inversion_Icc_iff`: Theorem 1(c) and
  Theorem 1(d), finite lower- and upper-triangular inversion equivalences.
- `hasSum_lambdaRStirlingFirst_of_hasSum_lambdaRStirlingSecond`,
  `hasSum_lambdaRStirlingSecond_of_hasSum_lambdaRStirlingFirst`: Theorem 1(e), infinite-series
  inversion relations under joint Fubini summability.
- `sum_neg_one_pow_mul_lambdaStirlingFirst_mul_lambdaStirlingSecond`,
  `sum_neg_one_pow_mul_lambdaStirlingSecond_mul_lambdaStirlingFirst`,
  `lambdaStirling_inversion_range_iff`, `lambdaStirling_inversion_Icc_iff`,
  `hasSum_lambdaStirlingFirst_of_hasSum_lambdaStirlingSecond`,
  `hasSum_lambdaStirlingSecond_of_hasSum_lambdaStirlingFirst`: Corollary 2(a)–(e) ($r = 0$).

## Source correspondence

Source file: `main.tex` (`arXiv:2308.09486v1`, Section 1):

- Theorem 1 (`(a)`–`(e)`): `sum_neg_one_pow_mul_lambdaRStirlingFirst_mul_lambdaRStirlingSecond`,
  `sum_neg_one_pow_mul_lambdaRStirlingSecond_mul_lambdaRStirlingFirst`,
  `lambdaRStirling_inversion_range_iff`, `lambdaRStirling_inversion_Icc_iff`,
  `hasSum_lambdaRStirlingFirst_of_hasSum_lambdaRStirlingSecond`,
  `hasSum_lambdaRStirlingSecond_of_hasSum_lambdaRStirlingFirst`.
- Corollary 2 (`(a)`–`(e)`): `sum_neg_one_pow_mul_lambdaStirlingFirst_mul_lambdaStirlingSecond`,
  `sum_neg_one_pow_mul_lambdaStirlingSecond_mul_lambdaStirlingFirst`,
  `lambdaStirling_inversion_range_iff`, `lambdaStirling_inversion_Icc_iff`,
  `hasSum_lambdaStirlingFirst_of_hasSum_lambdaStirlingSecond`,
  `hasSum_lambdaStirlingSecond_of_hasSum_lambdaStirlingFirst`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_09486

open Finset Polynomial

/-! ### Theorem 1(a)–(b): Two-sided orthogonality for $\lambda$-$r$-Stirling numbers -/

section Orthogonality

variable {A : Type*} [CommRing A]

/-- **Theorem 1(b)**:
$\sum_{k=l}^{n} (-1)^{k - l} \genfrac{[}{]}{0pt}{}{k + r}{l + r}_{r, \lambda}
\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} = \delta_{n, l}$ for $l \le n$. -/
theorem sum_neg_one_pow_mul_lambdaRStirlingSecond_mul_lambdaRStirlingFirst
    (lam : A) (r : ℕ) {l n : ℕ} (hln : l ≤ n) :
    (∑ k ∈ Finset.Icc l n,
      (-1 : A) ^ (k - l) * lambdaRStirlingFirst lam r k l *
        lambdaRStirlingSecond lam r n k) = if n = l then 1 else 0 := by
  have hpowX : ∀ m : ℕ, (X : A[X]) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        C (lambdaStirlingSecond lam m k) * degenerateDescPochhammer A lam k := by
    intro m
    induction m with
    | zero => simp [degenerateDescPochhammer_zero]
    | succ m ih =>
      have hstep : ∀ k ∈ Finset.range (m + 1),
          C (lambdaStirlingSecond lam m k) * degenerateDescPochhammer A lam k * X =
            C (lambdaStirlingSecond lam m k) * degenerateDescPochhammer A lam (k + 1) +
              C ((k : A) * lam * lambdaStirlingSecond lam m k) *
                degenerateDescPochhammer A lam k := fun k _ ↦ by
        rw [degenerateDescPochhammer_succ]
        simp only [map_mul]
        ring
      have hrhs :
          ∑ k ∈ Finset.range (m + 2),
            C (lambdaStirlingSecond lam (m + 1) k) * degenerateDescPochhammer A lam k =
          ∑ k ∈ Finset.range (m + 1),
            C (lambdaStirlingSecond lam (m + 1) (k + 1)) *
              degenerateDescPochhammer A lam (k + 1) := by
        rw [Finset.sum_range_succ']
        simp [lambdaStirlingSecond_succ_zero]
      rw [pow_succ, ih, Finset.sum_mul, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hrhs,
        Finset.sum_range_succ' (fun k ↦ C ((k : A) * lam * lambdaStirlingSecond lam m k) *
          degenerateDescPochhammer A lam k) m, Nat.cast_zero, zero_mul, zero_mul, map_zero,
        zero_mul, add_zero,
        Finset.sum_range_succ (fun k ↦ C (lambdaStirlingSecond lam m k) *
          degenerateDescPochhammer A lam (k + 1)) m,
        Finset.sum_range_succ (fun k ↦ C (lambdaStirlingSecond lam (m + 1) (k + 1)) *
          degenerateDescPochhammer A lam (k + 1)) m,
        lambdaStirlingSecond_self, lambdaStirlingSecond_self,
        add_right_comm _ (C 1 * degenerateDescPochhammer A lam (m + 1)),
        ← Finset.sum_add_distrib]
      refine congrArg (· + C 1 * degenerateDescPochhammer A lam (m + 1))
        (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [lambdaStirlingSecond_succ_succ, Nat.cast_add, Nat.cast_one]
      simp only [map_add, map_mul]
      ring
  have hpoly1 : (X + C (r : A)) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        C (lambdaRStirlingSecond lam r n k) * degenerateDescPochhammer A lam k := by
    rw [add_pow]
    have h1 :
        ∑ m ∈ Finset.range (n + 1),
          X ^ m * C (r : A) ^ (n - m) * (n.choose m : A[X]) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1),
            (if k ≤ m then
              C ((n.choose m : A) * (Nat.stirlingSecond m k : A) * (r : A) ^ (n - m) *
                lam ^ (m - k)) * degenerateDescPochhammer A lam k
            else 0) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [hpowX m, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_subset (s₁ := Finset.range (m + 1)) (s₂ := Finset.range (n + 1))
          (Finset.range_mono (Nat.succ_le_succ hmn))
          (fun k _ hnot ↦ by
            simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hnot
            have hkm : ¬ k ≤ m := not_le.mpr hnot
            simp [hkm])]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hkm
      · simp only [lambdaStirlingSecond_def, map_mul, map_pow, map_natCast]
        ring
      · have hmk : m < k := Nat.lt_of_not_ge hkm
        simp [lambdaStirlingSecond_eq_zero_of_lt lam hmk]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [lambdaRStirlingSecond_def, map_sum, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      omega) fun _ _ ↦ rfl
  have hpoly2 : ∀ k : ℕ, degenerateDescPochhammer A lam k =
      ∑ j ∈ Finset.range (k + 1),
        C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j) *
          (X + C (r : A)) ^ j := fun k ↦ by
    induction k with
    | zero => simp [degenerateDescPochhammer_zero]
    | succ k ih =>
      have hfac : degenerateDescPochhammer A lam (k + 1) =
          degenerateDescPochhammer A lam k *
            ((X + C (r : A)) - C ((r : A) + (k : A) * lam)) := by
        rw [degenerateDescPochhammer_succ]
        simp only [map_add]
        ring
      have hstep : ∀ j ∈ Finset.range (k + 1),
          C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j) * (X + C (r : A)) ^ j *
            ((X + C (r : A)) - C ((r : A) + (k : A) * lam)) =
          C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j) * (X + C (r : A)) ^ (j + 1) +
            C ((-1 : A) ^ (k + 1 - j) *
              (((r : A) + (k : A) * lam) * lambdaRStirlingFirst lam r k j)) *
              (X + C (r : A)) ^ j := fun j hj ↦ by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow : (-1 : A) ^ (k + 1 - j) = -((-1 : A) ^ (k - j)) := by
          rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
          ring
        rw [hpow, pow_succ]
        simp only [map_neg, map_mul]
        ring
      have hrhs :
          ∑ j ∈ Finset.range (k + 2),
            C ((-1 : A) ^ (k + 1 - j) * lambdaRStirlingFirst lam r (k + 1) j) *
              (X + C (r : A)) ^ j =
          C ((-1 : A) ^ (k + 1) * lambdaRStirlingFirst lam r (k + 1) 0) * (X + C (r : A)) ^ 0 +
            ∑ j ∈ Finset.range (k + 1),
              C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r (k + 1) (j + 1)) *
                (X + C (r : A)) ^ (j + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
      rw [hfac, ih, Finset.sum_mul, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hrhs,
        Finset.sum_range_succ' (fun j ↦ C ((-1 : A) ^ (k + 1 - j) *
          (((r : A) + (k : A) * lam) * lambdaRStirlingFirst lam r k j)) *
          (X + C (r : A)) ^ j) k,
        Finset.sum_range_succ (fun j ↦ C ((-1 : A) ^ (k - j) *
          lambdaRStirlingFirst lam r k j) * (X + C (r : A)) ^ (j + 1)) k,
        Finset.sum_range_succ (fun j ↦ C ((-1 : A) ^ (k - j) *
          lambdaRStirlingFirst lam r (k + 1) (j + 1)) * (X + C (r : A)) ^ (j + 1)) k,
        Nat.sub_self, pow_zero, lambdaRStirlingFirst_self, lambdaRStirlingFirst_self,
        Nat.sub_zero, lambdaRStirlingFirst_zero_right, lambdaRStirlingFirst_zero_right,
        lambdaAscFactorial_succ]
      have hzero :
          C ((-1 : A) ^ (k + 1) * (((r : A) + (k : A) * lam) *
            lambdaAscFactorial lam (r : A) k)) * (X + C (r : A)) ^ 0 =
          C ((-1 : A) ^ (k + 1) * (lambdaAscFactorial lam (r : A) k *
            ((r : A) + (k : A) * lam))) * (X + C (r : A)) ^ 0 := by
        congr 2; ring
      rw [hzero]
      calc (∑ j ∈ Finset.range k,
              C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j) * (X + C (r : A)) ^ (j + 1)) +
            C (1 * 1) * (X + C (r : A)) ^ (k + 1) +
            ((∑ j ∈ Finset.range k,
              C ((-1 : A) ^ (k + 1 - (j + 1)) *
                (((r : A) + (k : A) * lam) * lambdaRStirlingFirst lam r k (j + 1))) *
                (X + C (r : A)) ^ (j + 1)) +
              C ((-1 : A) ^ (k + 1) * (lambdaAscFactorial lam (r : A) k *
                ((r : A) + (k : A) * lam))) * (X + C (r : A)) ^ 0)
        _ = C ((-1 : A) ^ (k + 1) * (lambdaAscFactorial lam (r : A) k *
              ((r : A) + (k : A) * lam))) * (X + C (r : A)) ^ 0 +
            ((∑ j ∈ Finset.range k,
              (C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j) *
                  (X + C (r : A)) ^ (j + 1) +
                C ((-1 : A) ^ (k - j) *
                  (((r : A) + (k : A) * lam) * lambdaRStirlingFirst lam r k (j + 1))) *
                  (X + C (r : A)) ^ (j + 1))) +
              C (1 * 1) * (X + C (r : A)) ^ (k + 1)) := by
            simp only [Nat.succ_sub_succ_eq_sub, Finset.sum_add_distrib]
            ring
        _ = C ((-1 : A) ^ (k + 1) * (lambdaAscFactorial lam (r : A) k *
              ((r : A) + (k : A) * lam))) * (X + C (r : A)) ^ 0 +
            ((∑ j ∈ Finset.range k,
              C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r (k + 1) (j + 1)) *
                (X + C (r : A)) ^ (j + 1)) +
              C (1 * 1) * (X + C (r : A)) ^ (k + 1)) := by
            congr 2
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [lambdaRStirlingFirst_succ_succ]
            simp only [map_add, map_mul]
            ring
  have hsubst : (X + C (r : A)) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n + 1),
          (if j ≤ k then
            C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j *
              lambdaRStirlingSecond lam r n k) * (X + C (r : A)) ^ j
          else 0) := by
    rw [hpoly1]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpoly2 k, Finset.mul_sum,
      ← Finset.sum_subset (s₁ := Finset.range (k + 1)) (s₂ := Finset.range (n + 1))
        (Finset.range_mono (Nat.succ_le_succ hkn))
        (fun j _ hnot ↦ by
          simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hnot
          have hjk : ¬ j ≤ k := not_le.mpr hnot
          simp [hjk])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hjk
    · simp only [map_mul]; ring
    · have hkj : k < j := Nat.lt_of_not_ge hjk
      simp [lambdaRStirlingFirst_eq_zero_of_lt lam r hkj]
  rw [Finset.sum_comm] at hsubst
  have hcomp := congrArg (fun P : A[X] ↦ P.comp (X - C (r : A))) hsubst
  have hbase : (X + C (r : A)).comp (X - C (r : A)) = (X : A[X]) := by
    simp [Polynomial.add_comp]
  rw [Polynomial.pow_comp, hbase] at hcomp
  have hcomp_rhs :
      (∑ j ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (n + 1),
          if j ≤ k then
            C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j *
              lambdaRStirlingSecond lam r n k) * (X + C (r : A)) ^ j
          else 0).comp (X - C (r : A)) =
      ∑ j ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (n + 1),
          if j ≤ k then
            C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j *
              lambdaRStirlingSecond lam r n k) * (X : A[X]) ^ j
          else 0 := by
    let φ := Polynomial.eval₂RingHom C (X - C (r : A))
    change φ (∑ j ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (n + 1),
          if j ≤ k then
            C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j *
              lambdaRStirlingSecond lam r n k) * (X + C (r : A)) ^ j
          else 0) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [map_mul, map_pow]
      have hC : φ (C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j *
          lambdaRStirlingSecond lam r n k)) =
          C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j *
            lambdaRStirlingSecond lam r n k) := Polynomial.eval₂_C _ _
      have hX : φ (X + C (r : A)) = (X : A[X]) := hbase
      rw [hC, hX]
    · exact map_zero φ
  rw [hcomp_rhs] at hcomp
  have hcoeff := congrArg (fun P : A[X] ↦ P.coeff l) hcomp
  rw [Polynomial.coeff_X_pow] at hcoeff
  have hrhs :
      (∑ j ∈ Finset.range (n + 1),
        (∑ k ∈ Finset.range (n + 1),
          if j ≤ k then
            C ((-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j *
              lambdaRStirlingSecond lam r n k) * (X : A[X]) ^ j
          else 0)).coeff l =
      ∑ k ∈ Finset.Icc l n,
        (-1 : A) ^ (k - l) * lambdaRStirlingFirst lam r k l *
          lambdaRStirlingSecond lam r n k := by
    rw [Polynomial.finsetSum_coeff,
      Finset.sum_eq_single l (fun j _ hjne ↦ ?_) (fun hnot ↦ absurd
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hln)) hnot)]
    · rw [Polynomial.finsetSum_coeff]
      have hterm :
          ∑ b ∈ Finset.range (n + 1),
            (if l ≤ b then
              C ((-1 : A) ^ (b - l) * lambdaRStirlingFirst lam r b l *
                lambdaRStirlingSecond lam r n b) * (X : A[X]) ^ l
            else 0).coeff l =
          ∑ b ∈ Finset.range (n + 1),
            if l ≤ b then
              (-1 : A) ^ (b - l) * lambdaRStirlingFirst lam r b l *
                lambdaRStirlingSecond lam r n b
            else 0 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs
        · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
        · simp
      rw [hterm, ← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        omega) fun _ _ ↦ rfl
    · rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs
      · rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · exact absurd h hjne.symm
        · rfl
      · simp
  rw [hrhs] at hcoeff
  simpa [eq_comm] using hcoeff.symm

/-- **Theorem 1(a)**:
$\sum_{k=l}^{n} (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n + r}{k + r}_{r, \lambda}
\genfrac{\{}{\}}{0pt}{}{k + r}{l + r}_{r, \lambda} = \delta_{n, l}$ for $l \le n$. -/
theorem sum_neg_one_pow_mul_lambdaRStirlingFirst_mul_lambdaRStirlingSecond
    (lam : A) (r : ℕ) {l n : ℕ} (hln : l ≤ n) :
    (∑ k ∈ Finset.Icc l n,
      (-1 : A) ^ (n - k) * lambdaRStirlingFirst lam r n k *
        lambdaRStirlingSecond lam r k l) = if n = l then 1 else 0 := by
  let U : ℕ → ℕ → A := fun i j ↦
    if j ≤ i then (-1 : A) ^ (i - j) * lambdaRStirlingFirst lam r i j else 0
  let L : ℕ → ℕ → A := fun i j ↦
    if j ≤ i then lambdaRStirlingSecond lam r i j else 0
  have hLU : ∀ {a b : ℕ}, a ≤ b →
      (∑ k ∈ Finset.Icc a b, L b k * U k a) = if b = a then 1 else 0 := by
    intro a b hab
    have hsum : (∑ k ∈ Finset.Icc a b, L b k * U k a) =
        ∑ k ∈ Finset.Icc a b,
          (-1 : A) ^ (k - a) * lambdaRStirlingFirst lam r k a *
            lambdaRStirlingSecond lam r b k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      simp only [L, U, hk'.1, hk'.2, ↓reduceIte]
      ring
    rw [hsum]
    exact sum_neg_one_pow_mul_lambdaRStirlingSecond_mul_lambdaRStirlingFirst lam r hab
  have hUL : ∀ d : ℕ, ∀ {a b : ℕ}, a ≤ b → b - a ≤ d →
      (∑ k ∈ Finset.Icc a b, U b k * L k a) = if b = a then 1 else 0 := by
    intro d
    induction d with
    | zero =>
      intro a b hab hdiff
      have heq : b = a := by omega
      subst heq
      simp [U, L]
    | succ d ih =>
      intro a b hab hdiff
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp [U, L]
      · simp only [hlt.ne', ↓reduceIte]
        have hswap :
            ∑ m ∈ Finset.Icc a b, L b m * (∑ k ∈ Finset.Icc a m, U m k * L k a) =
              ∑ k ∈ Finset.Icc a b, (∑ m ∈ Finset.Icc k b, L b m * U m k) * L k a := by
          have h1 : ∀ m ∈ Finset.Icc a b,
              L b m * (∑ k ∈ Finset.Icc a m, U m k * L k a) =
                ∑ k ∈ Finset.Icc a b, if k ≤ m then L b m * U m k * L k a else 0 := fun m hm ↦ by
            have hm' := Finset.mem_Icc.mp hm
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
              fun _ _ ↦ by ring
          have h2 : ∀ k ∈ Finset.Icc a b,
              (∑ m ∈ Finset.Icc k b, L b m * U m k) * L k a =
                ∑ m ∈ Finset.Icc a b, if k ≤ m then L b m * U m k * L k a else 0 := fun k hk ↦ by
            have hk' := Finset.mem_Icc.mp hk
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
              fun _ _ ↦ rfl
          rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
        have hrhs :
            ∑ k ∈ Finset.Icc a b, (∑ m ∈ Finset.Icc k b, L b m * U m k) * L k a = L b a := by
          rw [Finset.sum_eq_single b]
          · simp [U, L, hab]
          · intro k hk hkb
            have hk' := Finset.mem_Icc.mp hk
            have hkb_lt : k < b := lt_of_le_of_ne hk'.2 hkb
            rw [hLU hk'.2]
            split_ifs with h
            · exact absurd h hkb_lt.ne'
            · rw [zero_mul]
          · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩) hnot
        have hlhs_split :
            ∑ m ∈ Finset.Icc a b, L b m * (∑ k ∈ Finset.Icc a m, U m k * L k a) =
              (∑ k ∈ Finset.Icc a b, U b k * L k a) + L b a := by
          have hrange : Finset.Icc a b = insert b (Finset.Ico a b) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hrange, Finset.sum_insert (by simp),
            Finset.sum_eq_single a (fun m hm hma ↦ ?_) (fun hnot ↦ absurd
              (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩) hnot)]
          · simp [U, L, hab]
          · have hm' := Finset.mem_Ico.mp hm
            have ham : a < m := lt_of_le_of_ne hm'.1 hma.symm
            rw [ih hm'.1 (by omega : m - a ≤ d)]
            split_ifs with h
            · exact absurd h ham.ne'
            · rw [mul_zero]
        have hcancel : (∑ k ∈ Finset.Icc a b, U b k * L k a) + L b a = L b a := by
          rw [← hlhs_split, hswap, hrhs]
        exact add_right_cancel (hcancel.trans (zero_add _).symm)
  have hmain := hUL (n - l) hln le_rfl
  have hsum : (∑ k ∈ Finset.Icc l n, U n k * L k l) =
      ∑ k ∈ Finset.Icc l n,
        (-1 : A) ^ (n - k) * lambdaRStirlingFirst lam r n k *
          lambdaRStirlingSecond lam r k l := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    simp only [U, L, hk'.1, hk'.2, ↓reduceIte]
  rwa [hsum] at hmain

end Orthogonality

/-! ### Theorem 1(c)–(e): Finite and infinite linear inversion -/

section FiniteInversion

variable {A : Type*} [CommRing A]

/-- **Theorem 1(c)**: Lower-triangular finite inversion for $\lambda$-analogues of $r$-Stirling
numbers over any commutative ring $A$. -/
theorem lambdaRStirling_inversion_range_iff (lam : A) (r : ℕ) (a c : ℕ → A) :
    (∀ n : ℕ, a n = ∑ k ∈ Finset.range (n + 1), lambdaRStirlingSecond lam r n k * c k) ↔
      (∀ n : ℕ, c n = ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ (n - k) * lambdaRStirlingFirst lam r n k * a k) := by
  constructor
  · intro ha n
    have hsubst :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : A) ^ (n - k) * lambdaRStirlingFirst lam r n k * a k =
          ∑ k ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (n + 1),
              (if j ≤ k then
                (-1 : A) ^ (n - k) * lambdaRStirlingFirst lam r n k *
                  lambdaRStirlingSecond lam r k j * c j
              else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ha k, Finset.mul_sum,
        ← Finset.sum_subset (s₁ := Finset.range (k + 1)) (s₂ := Finset.range (n + 1))
          (Finset.range_mono (Nat.succ_le_succ hkn))
          (fun j _ hnot ↦ by
            simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hnot
            have hjk : ¬ j ≤ k := not_le.mpr hnot
            simp [hjk])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjk
      · ring
      · have hkj : k < j := Nat.lt_of_not_ge hjk
        simp [lambdaRStirlingSecond_eq_zero_of_lt lam r hkj]
    rw [hsubst, Finset.sum_comm,
      Finset.sum_eq_single n (fun j hj hjne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot)]
    · rw [Finset.sum_eq_single n (fun k hk hkne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot)]
      · simp [lambdaRStirlingFirst_self, lambdaRStirlingSecond_self]
      · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hnk : ¬ n ≤ k := fun hnk ↦ hkne (Nat.le_antisymm hkn hnk)
        simp [hnk]
    · have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hinner :
          (∑ k ∈ Finset.range (n + 1),
            if j ≤ k then
              (-1 : A) ^ (n - k) * lambdaRStirlingFirst lam r n k *
                lambdaRStirlingSecond lam r k j * c j
            else 0) =
          (∑ k ∈ Finset.Icc j n,
            (-1 : A) ^ (n - k) * lambdaRStirlingFirst lam r n k *
              lambdaRStirlingSecond lam r k j) * c j := by
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr (by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
          omega) fun _ _ ↦ rfl
      rw [hinner,
        sum_neg_one_pow_mul_lambdaRStirlingFirst_mul_lambdaRStirlingSecond lam r hjn]
      split_ifs with h
      · exact absurd h hjne.symm
      · rw [zero_mul]
  · intro hc n
    have hsubst :
        ∑ k ∈ Finset.range (n + 1), lambdaRStirlingSecond lam r n k * c k =
          ∑ k ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (n + 1),
              (if j ≤ k then
                (-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j *
                  lambdaRStirlingSecond lam r n k * a j
              else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hc k, Finset.mul_sum,
        ← Finset.sum_subset (s₁ := Finset.range (k + 1)) (s₂ := Finset.range (n + 1))
          (Finset.range_mono (Nat.succ_le_succ hkn))
          (fun j _ hnot ↦ by
            simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hnot
            have hjk : ¬ j ≤ k := not_le.mpr hnot
            simp [hjk])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjk
      · ring
      · have hkj : k < j := Nat.lt_of_not_ge hjk
        simp [lambdaRStirlingFirst_eq_zero_of_lt lam r hkj]
    rw [hsubst, Finset.sum_comm,
      Finset.sum_eq_single n (fun j hj hjne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot)]
    · rw [Finset.sum_eq_single n (fun k hk hkne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot)]
      · simp [lambdaRStirlingFirst_self, lambdaRStirlingSecond_self]
      · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hnk : ¬ n ≤ k := fun hnk ↦ hkne (Nat.le_antisymm hkn hnk)
        simp [hnk]
    · have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hinner :
          (∑ k ∈ Finset.range (n + 1),
            if j ≤ k then
              (-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j *
                lambdaRStirlingSecond lam r n k * a j
            else 0) =
          (∑ k ∈ Finset.Icc j n,
            (-1 : A) ^ (k - j) * lambdaRStirlingFirst lam r k j *
              lambdaRStirlingSecond lam r n k) * a j := by
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr (by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
          omega) fun _ _ ↦ rfl
      rw [hinner,
        sum_neg_one_pow_mul_lambdaRStirlingSecond_mul_lambdaRStirlingFirst lam r hjn]
      split_ifs with h
      · exact absurd h hjne.symm
      · rw [zero_mul]

/-- **Theorem 1(d)**: Upper-triangular finite inversion for $\lambda$-analogues of $r$-Stirling
numbers over any commutative ring $A$. -/
theorem lambdaRStirling_inversion_Icc_iff (lam : A) (r m : ℕ) (a c : ℕ → A) :
    (∀ n ≤ m, a n = ∑ k ∈ Finset.Icc n m, lambdaRStirlingSecond lam r k n * c k) ↔
      (∀ n ≤ m, c n = ∑ k ∈ Finset.Icc n m,
        (-1 : A) ^ (k - n) * lambdaRStirlingFirst lam r k n * a k) := by
  constructor
  · intro ha n hnm
    have hsubst :
        ∑ k ∈ Finset.Icc n m,
            (-1 : A) ^ (k - n) * lambdaRStirlingFirst lam r k n * a k =
          ∑ k ∈ Finset.Icc n m,
            ∑ j ∈ Finset.Icc n m,
              (if k ≤ j then
                (-1 : A) ^ (k - n) * lambdaRStirlingFirst lam r k n *
                  lambdaRStirlingSecond lam r j k * c j
              else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      rw [ha k hk'.2, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
        fun _ _ ↦ by ring
    rw [hsubst, Finset.sum_comm,
      Finset.sum_eq_single n (fun j hj hjne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hnm⟩) hnot)]
    · rw [Finset.sum_eq_single n (fun k hk hkne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hnm⟩) hnot)]
      · simp [lambdaRStirlingFirst_self, lambdaRStirlingSecond_self]
      · have hk' := Finset.mem_Icc.mp hk
        have hkn : ¬ k ≤ n := fun hkn ↦ hkne (Nat.le_antisymm hkn hk'.1)
        simp [hkn]
    · have hj' := Finset.mem_Icc.mp hj
      have hinner :
          (∑ k ∈ Finset.Icc n m,
            if k ≤ j then
              (-1 : A) ^ (k - n) * lambdaRStirlingFirst lam r k n *
                lambdaRStirlingSecond lam r j k * c j
            else 0) =
          (∑ k ∈ Finset.Icc n j,
            (-1 : A) ^ (k - n) * lambdaRStirlingFirst lam r k n *
              lambdaRStirlingSecond lam r j k) * c j := by
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
          fun _ _ ↦ rfl
      rw [hinner,
        sum_neg_one_pow_mul_lambdaRStirlingSecond_mul_lambdaRStirlingFirst lam r hj'.1]
      split_ifs with h
      · exact absurd h hjne
      · rw [zero_mul]
  · intro hc n hnm
    have hsubst :
        ∑ k ∈ Finset.Icc n m, lambdaRStirlingSecond lam r k n * c k =
          ∑ k ∈ Finset.Icc n m,
            ∑ j ∈ Finset.Icc n m,
              (if k ≤ j then
                (-1 : A) ^ (j - k) * lambdaRStirlingFirst lam r j k *
                  lambdaRStirlingSecond lam r k n * a j
              else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      rw [hc k hk'.2, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
        fun _ _ ↦ by ring
    rw [hsubst, Finset.sum_comm,
      Finset.sum_eq_single n (fun j hj hjne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hnm⟩) hnot)]
    · rw [Finset.sum_eq_single n (fun k hk hkne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hnm⟩) hnot)]
      · simp [lambdaRStirlingFirst_self, lambdaRStirlingSecond_self]
      · have hk' := Finset.mem_Icc.mp hk
        have hkn : ¬ k ≤ n := fun hkn ↦ hkne (Nat.le_antisymm hkn hk'.1)
        simp [hkn]
    · have hj' := Finset.mem_Icc.mp hj
      have hinner :
          (∑ k ∈ Finset.Icc n m,
            if k ≤ j then
              (-1 : A) ^ (j - k) * lambdaRStirlingFirst lam r j k *
                lambdaRStirlingSecond lam r k n * a j
            else 0) =
          (∑ k ∈ Finset.Icc n j,
            (-1 : A) ^ (j - k) * lambdaRStirlingFirst lam r j k *
              lambdaRStirlingSecond lam r k n) * a j := by
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
          fun _ _ ↦ rfl
      rw [hinner,
        sum_neg_one_pow_mul_lambdaRStirlingFirst_mul_lambdaRStirlingSecond lam r hj'.1]
      split_ifs with h
      · exact absurd h hjne
      · rw [zero_mul]

end FiniteInversion

/-! ### Theorem 1(e) and Corollary 2: Infinite inversion and $r = 0$ specializations -/

section InfiniteInversion

variable {A : Type*} [NormedCommRing A] [CompleteSpace A]

private def antiDiagEquiv : (Σ d : ℕ, {k : ℕ // k ∈ Finset.range (d + 1)}) ≃ ℕ × ℕ where
  toFun x := (x.2.1, x.1 - x.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Finset.mem_range.mpr (by omega)⟩⟩
  left_inv x := by
    rcases x with ⟨d, ⟨k, hk⟩⟩
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    ext
    · exact Nat.add_sub_of_le hkd
    · rfl
  right_inv p := by
    ext <;> simp

/-- **Theorem 1(e)** (forward direction): Infinite-series $\lambda$-$r$-Stirling inversion from
second-kind expansion to signed first-kind expansion under joint absolute summability. -/
theorem hasSum_lambdaRStirlingFirst_of_hasSum_lambdaRStirlingSecond
    (lam : A) (r n : ℕ) (a c : ℕ → A)
    (ha : ∀ k ≥ n,
      HasSum (fun m ↦ lambdaRStirlingSecond lam r (m + k) k * c (m + k)) (a k))
    (hfub : Summable (fun p : ℕ × ℕ ↦
      ‖(-1 : A) ^ p.1 * lambdaRStirlingFirst lam r (p.1 + n) n *
        (lambdaRStirlingSecond lam r (p.2 + (p.1 + n)) (p.1 + n) *
          c (p.2 + (p.1 + n)))‖)) :
    HasSum (fun k ↦ (-1 : A) ^ k * lambdaRStirlingFirst lam r (k + n) n * a (k + n)) (c n) := by
  let f : ℕ × ℕ → A := fun p ↦
    (-1 : A) ^ p.1 * lambdaRStirlingFirst lam r (p.1 + n) n *
      (lambdaRStirlingSecond lam r (p.2 + (p.1 + n)) (p.1 + n) * c (p.2 + (p.1 + n)))
  have hsum : Summable f := Summable.of_norm hfub
  have hrow : ∀ k : ℕ,
      HasSum (fun m ↦ f (k, m))
        ((-1 : A) ^ k * lambdaRStirlingFirst lam r (k + n) n * a (k + n)) := fun k ↦
    (ha (k + n) (by omega)).mul_left _
  have hdiag : ∀ d : ℕ,
      HasSum (fun x : {k : ℕ // k ∈ Finset.range (d + 1)} ↦ f (antiDiagEquiv ⟨d, x⟩))
        (if d = 0 then c n else 0) := fun d ↦ by
    have hval : ∑ x : {k : ℕ // k ∈ Finset.range (d + 1)}, f (antiDiagEquiv ⟨d, x⟩) =
        if d = 0 then c n else 0 := by
      have hfin : ∑ x : {k : ℕ // k ∈ Finset.range (d + 1)}, f (antiDiagEquiv ⟨d, x⟩) =
          ∑ k ∈ Finset.range (d + 1), f (k, d - k) := by
        refine Finset.sum_bij (fun x _ ↦ x.1)
          (fun x _ ↦ x.2)
          (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hfin]
      split_ifs with hd0
      · subst hd0
        simp [f, lambdaRStirlingFirst_self, lambdaRStirlingSecond_self]
      · have hsum_eq :
            ∑ k ∈ Finset.range (d + 1), f (k, d - k) =
              (∑ j ∈ Finset.Icc n (n + d),
                (-1 : A) ^ (j - n) * lambdaRStirlingFirst lam r j n *
                  lambdaRStirlingSecond lam r (n + d) j) * c (n + d) := by
          rw [Finset.sum_mul]
          refine Finset.sum_bij (fun k _ ↦ k + n)
            (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by
              have := Finset.mem_range.mp hk; omega⟩)
            (fun k₁ _ k₂ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - n, Finset.mem_range.mpr (by
              have := Finset.mem_Icc.mp hj; omega), by
              have := Finset.mem_Icc.mp hj; omega⟩)
            (fun k hk ↦ by
              have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              dsimp only [f]
              rw [show k + n - n = k by omega, show d - k + (k + n) = n + d by omega]
              ring)
        rw [hsum_eq,
          sum_neg_one_pow_mul_lambdaRStirlingSecond_mul_lambdaRStirlingFirst lam r (by omega)]
        split_ifs with h
        · omega
        · rw [zero_mul]
    rw [← hval]
    exact hasSum_fintype _
  have h1 : HasSum (fun k ↦ (-1 : A) ^ k * lambdaRStirlingFirst lam r (k + n) n * a (k + n))
      (∑' p, f p) := hsum.hasSum.prod_fiberwise hrow
  have h2 : HasSum (fun d : ℕ ↦ if d = 0 then c n else 0) (∑' p, f p) :=
    (antiDiagEquiv.hasSum_iff.mpr hsum.hasSum).sigma hdiag
  have h3 : HasSum (fun d : ℕ ↦ if d = 0 then c n else 0) (c n) := by
    refine hasSum_single (0 : ℕ) fun d hd ↦ ?_
    split_ifs with h
    · exact absurd h hd
    · rfl
  exact (h2.unique h3) ▸ h1

/-- **Theorem 1(e)** (backward direction): Infinite-series $\lambda$-$r$-Stirling inversion from
signed first-kind expansion to second-kind expansion under joint absolute summability. -/
theorem hasSum_lambdaRStirlingSecond_of_hasSum_lambdaRStirlingFirst
    (lam : A) (r n : ℕ) (a c : ℕ → A)
    (hc : ∀ k ≥ n,
      HasSum (fun m ↦ (-1 : A) ^ m * lambdaRStirlingFirst lam r (m + k) k * a (m + k)) (c k))
    (hfub : Summable (fun p : ℕ × ℕ ↦
      ‖lambdaRStirlingSecond lam r (p.1 + n) n *
        ((-1 : A) ^ p.2 * lambdaRStirlingFirst lam r (p.2 + (p.1 + n)) (p.1 + n) *
          a (p.2 + (p.1 + n)))‖)) :
    HasSum (fun k ↦ lambdaRStirlingSecond lam r (k + n) n * c (k + n)) (a n) := by
  let f : ℕ × ℕ → A := fun p ↦
    lambdaRStirlingSecond lam r (p.1 + n) n *
      ((-1 : A) ^ p.2 * lambdaRStirlingFirst lam r (p.2 + (p.1 + n)) (p.1 + n) *
        a (p.2 + (p.1 + n)))
  have hsum : Summable f := Summable.of_norm hfub
  have hrow : ∀ k : ℕ,
      HasSum (fun m ↦ f (k, m)) (lambdaRStirlingSecond lam r (k + n) n * c (k + n)) := fun k ↦
    (hc (k + n) (by omega)).mul_left _
  have hdiag : ∀ d : ℕ,
      HasSum (fun x : {k : ℕ // k ∈ Finset.range (d + 1)} ↦ f (antiDiagEquiv ⟨d, x⟩))
        (if d = 0 then a n else 0) := fun d ↦ by
    have hval : ∑ x : {k : ℕ // k ∈ Finset.range (d + 1)}, f (antiDiagEquiv ⟨d, x⟩) =
        if d = 0 then a n else 0 := by
      have hfin : ∑ x : {k : ℕ // k ∈ Finset.range (d + 1)}, f (antiDiagEquiv ⟨d, x⟩) =
          ∑ k ∈ Finset.range (d + 1), f (k, d - k) := by
        refine Finset.sum_bij (fun x _ ↦ x.1)
          (fun x _ ↦ x.2)
          (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hfin]
      split_ifs with hd0
      · subst hd0
        simp [f, lambdaRStirlingFirst_self, lambdaRStirlingSecond_self]
      · have hsum_eq :
            ∑ k ∈ Finset.range (d + 1), f (k, d - k) =
              (∑ j ∈ Finset.Icc n (n + d),
                (-1 : A) ^ (n + d - j) * lambdaRStirlingFirst lam r (n + d) j *
                  lambdaRStirlingSecond lam r j n) * a (n + d) := by
          rw [Finset.sum_mul]
          refine Finset.sum_bij (fun k _ ↦ k + n)
            (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by
              have := Finset.mem_range.mp hk; omega⟩)
            (fun k₁ _ k₂ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - n, Finset.mem_range.mpr (by
              have := Finset.mem_Icc.mp hj; omega), by
              have := Finset.mem_Icc.mp hj; omega⟩)
            (fun k hk ↦ by
              have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              dsimp only [f]
              rw [show n + d - (k + n) = d - k by omega, show d - k + (k + n) = n + d by omega]
              ring)
        rw [hsum_eq,
          sum_neg_one_pow_mul_lambdaRStirlingFirst_mul_lambdaRStirlingSecond lam r (by omega)]
        split_ifs with h
        · omega
        · rw [zero_mul]
    rw [← hval]
    exact hasSum_fintype _
  have h1 : HasSum (fun k ↦ lambdaRStirlingSecond lam r (k + n) n * c (k + n)) (∑' p, f p) :=
    hsum.hasSum.prod_fiberwise hrow
  have h2 : HasSum (fun d : ℕ ↦ if d = 0 then a n else 0) (∑' p, f p) :=
    (antiDiagEquiv.hasSum_iff.mpr hsum.hasSum).sigma hdiag
  have h3 : HasSum (fun d : ℕ ↦ if d = 0 then a n else 0) (a n) := by
    refine hasSum_single (0 : ℕ) fun d hd ↦ ?_
    split_ifs with h
    · exact absurd h hd
    · rfl
  exact (h2.unique h3) ▸ h1

end InfiniteInversion

/-! ### Corollary 2: Orthogonality and inversion for $\lambda$-Stirling numbers ($r = 0$) -/

section CorollaryTwo

variable {A : Type*} [CommRing A]

/-- **Corollary 2(a)**:
$\sum_{k=l}^{n} (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n}{k}_\lambda
\genfrac{\{}{\}}{0pt}{}{k}{l}_\lambda = \delta_{n, l}$ for $l \le n$. -/
theorem sum_neg_one_pow_mul_lambdaStirlingFirst_mul_lambdaStirlingSecond
    (lam : A) {l n : ℕ} (hln : l ≤ n) :
    (∑ k ∈ Finset.Icc l n,
      (-1 : A) ^ (n - k) * lambdaStirlingFirst lam n k * lambdaStirlingSecond lam k l) =
      if n = l then 1 else 0 := by
  simpa using sum_neg_one_pow_mul_lambdaRStirlingFirst_mul_lambdaRStirlingSecond lam 0 hln

/-- **Corollary 2(b)**:
$\sum_{k=l}^{n} (-1)^{k - l} \genfrac{[}{]}{0pt}{}{k}{l}_\lambda
\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda = \delta_{n, l}$ for $l \le n$. -/
theorem sum_neg_one_pow_mul_lambdaStirlingSecond_mul_lambdaStirlingFirst
    (lam : A) {l n : ℕ} (hln : l ≤ n) :
    (∑ k ∈ Finset.Icc l n,
      (-1 : A) ^ (k - l) * lambdaStirlingFirst lam k l * lambdaStirlingSecond lam n k) =
      if n = l then 1 else 0 := by
  simpa using sum_neg_one_pow_mul_lambdaRStirlingSecond_mul_lambdaRStirlingFirst lam 0 hln

/-- **Corollary 2(c)**: Lower-triangular finite inversion for $\lambda$-Stirling numbers. -/
theorem lambdaStirling_inversion_range_iff (lam : A) (a c : ℕ → A) :
    (∀ n : ℕ, a n = ∑ k ∈ Finset.range (n + 1), lambdaStirlingSecond lam n k * c k) ↔
      (∀ n : ℕ, c n = ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ (n - k) * lambdaStirlingFirst lam n k * a k) := by
  simpa using lambdaRStirling_inversion_range_iff lam 0 a c

/-- **Corollary 2(d)**: Upper-triangular finite inversion for $\lambda$-Stirling numbers. -/
theorem lambdaStirling_inversion_Icc_iff (lam : A) (m : ℕ) (a c : ℕ → A) :
    (∀ n ≤ m, a n = ∑ k ∈ Finset.Icc n m, lambdaStirlingSecond lam k n * c k) ↔
      (∀ n ≤ m, c n = ∑ k ∈ Finset.Icc n m,
        (-1 : A) ^ (k - n) * lambdaStirlingFirst lam k n * a k) := by
  simpa using lambdaRStirling_inversion_Icc_iff lam 0 m a c

end CorollaryTwo

section CorollaryTwoInfinite

variable {A : Type*} [NormedCommRing A] [CompleteSpace A]

/-- **Corollary 2(e)** (forward direction): Infinite-series $\lambda$-Stirling inversion from
second-kind expansion to signed first-kind expansion. -/
theorem hasSum_lambdaStirlingFirst_of_hasSum_lambdaStirlingSecond
    (lam : A) (n : ℕ) (a c : ℕ → A)
    (ha : ∀ k ≥ n, HasSum (fun m ↦ lambdaStirlingSecond lam (m + k) k * c (m + k)) (a k))
    (hfub : Summable (fun p : ℕ × ℕ ↦
      ‖(-1 : A) ^ p.1 * lambdaStirlingFirst lam (p.1 + n) n *
        (lambdaStirlingSecond lam (p.2 + (p.1 + n)) (p.1 + n) * c (p.2 + (p.1 + n)))‖)) :
    HasSum (fun k ↦ (-1 : A) ^ k * lambdaStirlingFirst lam (k + n) n * a (k + n)) (c n) := by
  have ha' : ∀ k ≥ n,
      HasSum (fun m ↦ lambdaRStirlingSecond lam 0 (m + k) k * c (m + k)) (a k) := by
    simpa using ha
  have hfub' : Summable (fun p : ℕ × ℕ ↦
      ‖(-1 : A) ^ p.1 * lambdaRStirlingFirst lam 0 (p.1 + n) n *
        (lambdaRStirlingSecond lam 0 (p.2 + (p.1 + n)) (p.1 + n) *
          c (p.2 + (p.1 + n)))‖) := by
    simpa using hfub
  simpa using hasSum_lambdaRStirlingFirst_of_hasSum_lambdaRStirlingSecond lam 0 n a c ha' hfub'

/-- **Corollary 2(e)** (backward direction): Infinite-series $\lambda$-Stirling inversion from
signed first-kind expansion to second-kind expansion. -/
theorem hasSum_lambdaStirlingSecond_of_hasSum_lambdaStirlingFirst
    (lam : A) (n : ℕ) (a c : ℕ → A)
    (hc : ∀ k ≥ n, HasSum (fun m ↦ (-1 : A) ^ m * lambdaStirlingFirst lam (m + k) k * a (m + k))
      (c k))
    (hfub : Summable (fun p : ℕ × ℕ ↦
      ‖lambdaStirlingSecond lam (p.1 + n) n *
        ((-1 : A) ^ p.2 * lambdaStirlingFirst lam (p.2 + (p.1 + n)) (p.1 + n) *
          a (p.2 + (p.1 + n)))‖)) :
    HasSum (fun k ↦ lambdaStirlingSecond lam (k + n) n * c (k + n)) (a n) := by
  have hc' : ∀ k ≥ n,
      HasSum (fun m ↦ (-1 : A) ^ m * lambdaRStirlingFirst lam 0 (m + k) k * a (m + k))
        (c k) := by
    simpa using hc
  have hfub' : Summable (fun p : ℕ × ℕ ↦
      ‖lambdaRStirlingSecond lam 0 (p.1 + n) n *
        ((-1 : A) ^ p.2 * lambdaRStirlingFirst lam 0 (p.2 + (p.1 + n)) (p.1 + n) *
          a (p.2 + (p.1 + n)))‖) := by
    simpa using hfub
  simpa using hasSum_lambdaRStirlingSecond_of_hasSum_lambdaRStirlingFirst lam 0 n a c hc' hfub'

end CorollaryTwoInfinite

end Papers.arxiv_2308_09486
