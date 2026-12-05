module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, "Combinatorial proofs
   of theorems of Merca on the sum of different parts congruent to $r$ modulo $m$ in all
   partitions of $n$", arXiv:2303.06764v1 (arXiv:2303.06764), https://arxiv.org/abs/2303.06764v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06764.CrankGeneratingSeries

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Roots

/-!
# Andrews–Garvan Finite Partial-Fraction Identity and $X$-Adic Crank Series Congruence

Formalization under standard Lean axioms of the finite Andrews–Garvan partial-fraction identity
and its $X$-adic formal power series limit in `(LaurentPolynomial ℚ)⟦X⟧`.

## Main declarations

- **Cleared polynomial partial-fraction identity**: `agClearedLHS`, `agClearedRHS`, and
  `ag_cleared_poly_eq`, proved via root evaluation at $T = 1$, $T = q^{-j}$, and $T = q^j$
  ($1 \le j \le N$) over any field and lifted to `(ℚ[T])[X]` via dyadic specializations
  $q = (1 / 2)^{m + 1}$.
- **Unit partial-fraction identity in `(LaurentPolynomial ℚ)⟦X⟧`**: `ag_finite_unit_id`,
  decomposing $(X; X)_{2N} / ((T X; X)_N (T^{-1} X; X)_N)$ into simple geometric poles in
  $T X^k$ and $T^{-1} X^k$.
- **$X$-adic congruence for `crankSeries`**: `X_pow_dvd_crankSeries_sub_partial_fractions`,
  showing $X^{N+1}$ divides the difference between `crankSeries + (T - 1) X` and the $N$-th
  Andrews–Garvan partial-fraction approximant.

## Source correspondence

Supports the nonnegative-crank / odd-`mex` identity $C(n) = |\{\lambda \vdash n \mid
\mathrm{Odd}(\mathrm{mex}(\lambda))\}|$ used in Section 2
of `main.tex` (`arXiv:2303.06764v1`, `arXiv:2303.06764`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2303_06764

/-! ### Arithmetic Helpers on $q$-Binomials and $q$-Pochhammer Products -/

private lemma qBinom_mul_qPochhammer_mul_qPochhammer {A : Type*} [CommRing A] (q : A)
    {n k : ℕ} (h : k ≤ n) :
    QAnalogue.qBinom q n k * QAnalogue.qPochhammer q q k *
      QAnalogue.qPochhammer q q (n - k) = QAnalogue.qPochhammer q q n := by
  calc QAnalogue.qBinom q n k * QAnalogue.qPochhammer q q k *
        QAnalogue.qPochhammer q q (n - k)
      = QAnalogue.qBinom q n k * ((1 - q) ^ k * QAnalogue.qFactorial q k) *
          ((1 - q) ^ (n - k) * QAnalogue.qFactorial q (n - k)) := by
          rw [QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q k,
            QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q (n - k)]
    _ = ((1 - q) ^ k * (1 - q) ^ (n - k)) *
          (QAnalogue.qBinom q n k * QAnalogue.qFactorial q k *
            QAnalogue.qFactorial q (n - k)) := by ring
    _ = (1 - q) ^ n * QAnalogue.qFactorial q n := by
          rw [← pow_add, Nat.add_sub_of_le h, QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q h]
    _ = QAnalogue.qPochhammer q q n :=
          (QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q n).symm

private lemma two_mul_tri_pred (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  rcases k with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [mul_comm (m + 1) m]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma sum_Icc_eq_tri (j : ℕ) : ∑ r ∈ Finset.Icc 1 j, r = j * (j + 1) / 2 := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
    refine Nat.eq_of_mul_eq_mul_left Nat.two_pos ?_
    have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    have h2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
    rw [mul_add, h1, h2]
    ring

private lemma sum_Icc_pred_eq_tri_pred (j : ℕ) :
    ∑ r ∈ Finset.Icc 1 (j - 1), r = j * (j - 1) / 2 := by
  rcases j with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [sum_Icc_eq_tri m]
    exact congrArg (· / 2) (mul_comm m (m + 1))

/-! ### Cleared Polynomial Identity over a Field -/

/-- Left-hand side $T^N (q; q)_{2N}$ of the cleared Andrews–Garvan partial-fraction identity
in `R[X]` (where `Polynomial.X` represents $T$). -/
@[expose] noncomputable def agClearedLHS {R : Type*} [CommRing R] (q : R) (N : ℕ) : Polynomial R :=
  Polynomial.C (QAnalogue.qPochhammer q q (2 * N)) * Polynomial.X ^ N

theorem agClearedLHS_def {R : Type*} [CommRing R] (q : R) (N : ℕ) :
    agClearedLHS q N = Polynomial.C (QAnalogue.qPochhammer q q (2 * N)) * Polynomial.X ^ N :=
  rfl

/-- Right-hand side of the cleared Andrews–Garvan partial-fraction identity in `R[X]`
(where `Polynomial.X` represents $T$). -/
@[expose] noncomputable def agClearedRHS {R : Type*} [CommRing R] (q : R) (N : ℕ) : Polynomial R :=
  let dPos : ℕ → Polynomial R := fun i ↦ 1 - Polynomial.C (q ^ i) * Polynomial.X
  let dNeg : ℕ → Polynomial R := fun i ↦ Polynomial.X - Polynomial.C (q ^ i)
  let pPosAll : Polynomial R := ∏ i ∈ Finset.Icc 1 N, dPos i
  let pNegAll : Polynomial R := ∏ i ∈ Finset.Icc 1 N, dNeg i
  Polynomial.C (QAnalogue.qBinom q (2 * N) N) * pPosAll * pNegAll +
    (∑ k ∈ Finset.Icc 1 N,
      Polynomial.C ((-1 : R) ^ k * q ^ (k * (k + 1) / 2) * QAnalogue.qBinom q (2 * N) (N - k)) *
        (1 - Polynomial.X) * (∏ i ∈ (Finset.Icc 1 N).erase k, dPos i) * pNegAll) +
    (∑ k ∈ Finset.Icc 1 N,
      Polynomial.C ((-1 : R) ^ (k - 1) * q ^ (k * (k - 1) / 2) *
          QAnalogue.qBinom q (2 * N) (N - k) * q ^ k) *
        (1 - Polynomial.X) * pPosAll * (∏ i ∈ (Finset.Icc 1 N).erase k, dNeg i))

private lemma natDegree_dPos_le {R : Type*} [CommRing R] (q : R) (i : ℕ) :
    (1 - Polynomial.C (q ^ i) * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by rw [Polynomial.natDegree_one]; omega) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

private lemma natDegree_dNeg_le {R : Type*} [CommRing R] (q : R) (i : ℕ) :
    (Polynomial.X - Polynomial.C (q ^ i)).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le ?_)
  rw [Polynomial.natDegree_C]
  omega

private lemma natDegree_prod_le_card {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).natDegree ≤ s.card := by
  refine (Polynomial.natDegree_prod_le s f).trans ?_
  calc ∑ i ∈ s, (f i).natDegree ≤ ∑ _ ∈ s, 1 := Finset.sum_le_sum hf
    _ = s.card := by simp

private lemma natDegree_agClearedLHS_le {R : Type*} [CommRing R] (q : R) (N : ℕ) :
    (agClearedLHS q N).natDegree ≤ 2 * N := by
  dsimp [agClearedLHS]
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le N).trans (by omega))

private lemma natDegree_agClearedRHS_le {R : Type*} [CommRing R] (q : R) (N : ℕ) :
    (agClearedRHS q N).natDegree ≤ 2 * N := by
  dsimp only [agClearedRHS]
  have hcard : (Finset.Icc 1 N).card = N := by simp
  have hpPos : (∏ i ∈ Finset.Icc 1 N, (1 - Polynomial.C (q ^ i) * Polynomial.X)).natDegree ≤ N :=
    (natDegree_prod_le_card _ _ fun i _ ↦ natDegree_dPos_le q i).trans_eq hcard
  have hpNeg : (∏ i ∈ Finset.Icc 1 N, (Polynomial.X - Polynomial.C (q ^ i))).natDegree ≤ N :=
    (natDegree_prod_le_card _ _ fun i _ ↦ natDegree_dNeg_le q i).trans_eq hcard
  have h1X : (1 - (Polynomial.X : Polynomial R)).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by rw [Polynomial.natDegree_one]; omega) Polynomial.natDegree_X_le)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (Polynomial.C (QAnalogue.qBinom q (2 * N) N) *
          ∏ i ∈ Finset.Icc 1 N, (1 - Polynomial.C (q ^ i) * Polynomial.X)).natDegree ≤ N :=
        (Polynomial.natDegree_C_mul_le _ _).trans hpPos
      omega
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
      have herase : ((Finset.Icc 1 N).erase k).card = N - 1 := by
        rw [Finset.card_erase_of_mem hk, hcard]
      have hk1 : 1 ≤ N := (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2
      have hpe : (∏ i ∈ (Finset.Icc 1 N).erase k,
          (1 - Polynomial.C (q ^ i) * Polynomial.X)).natDegree ≤ N - 1 :=
        (natDegree_prod_le_card _ _ fun i _ ↦ natDegree_dPos_le q i).trans_eq herase
      refine Polynomial.natDegree_mul_le.trans ?_
      have hm1 : (Polynomial.C ((-1 : R) ^ k * q ^ (k * (k + 1) / 2) *
            QAnalogue.qBinom q (2 * N) (N - k)) * (1 - Polynomial.X) *
          ∏ i ∈ (Finset.Icc 1 N).erase k,
            (1 - Polynomial.C (q ^ i) * Polynomial.X)).natDegree ≤ 1 + (N - 1) := by
        refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ hpe)
        exact (Polynomial.natDegree_C_mul_le _ _).trans h1X
      omega
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    have herase : ((Finset.Icc 1 N).erase k).card = N - 1 := by
      rw [Finset.card_erase_of_mem hk, hcard]
    have hk1 : 1 ≤ N := (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2
    have hne : (∏ i ∈ (Finset.Icc 1 N).erase k,
        (Polynomial.X - Polynomial.C (q ^ i))).natDegree ≤ N - 1 :=
      (natDegree_prod_le_card _ _ fun i _ ↦ natDegree_dNeg_le q i).trans_eq herase
    refine Polynomial.natDegree_mul_le.trans ?_
    have hm1 : (Polynomial.C ((-1 : R) ^ (k - 1) * q ^ (k * (k - 1) / 2) *
          QAnalogue.qBinom q (2 * N) (N - k) * q ^ k) * (1 - Polynomial.X) *
        ∏ i ∈ Finset.Icc 1 N, (1 - Polynomial.C (q ^ i) * Polynomial.X)).natDegree ≤ 1 + N := by
      refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ hpPos)
      exact (Polynomial.natDegree_C_mul_le _ _).trans h1X
    omega

private lemma prod_Icc_erase_split {M : Type*} [CommMonoid M] {N j : ℕ}
    (hj : j ∈ Finset.Icc 1 N) (f : ℕ → M) :
    (∏ i ∈ (Finset.Icc 1 N).erase j, f i) =
      (∏ i ∈ Finset.Icc 1 (j - 1), f i) * (∏ i ∈ Finset.Icc (j + 1) N, f i) := by
  have hdisj : Disjoint (Finset.Icc 1 (j - 1)) (Finset.Icc (j + 1) N) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : (Finset.Icc 1 N).erase j = Finset.Icc 1 (j - 1) ∪ Finset.Icc (j + 1) N := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    rw [Finset.mem_Icc] at hj
    omega
  rw [hunion, Finset.prod_union hdisj]

private lemma prod_one_sub_inv_pow {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (m : ℕ) :
    (∏ r ∈ Finset.Icc 1 m, (1 - (q ^ r)⁻¹)) =
      (-1 : K) ^ m * (q ^ (m * (m + 1) / 2))⁻¹ * QAnalogue.qPochhammer q q m := by
  have hfac : ∀ r ∈ Finset.Icc 1 m, (1 - (q ^ r)⁻¹) = (-1 : K) * (q ^ r)⁻¹ * (1 - q ^ r) := by
    intro r _
    have hqr : q ^ r ≠ 0 := pow_ne_zero r hq0
    field_simp [hqr]
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, show (Finset.Icc 1 m).card = m by simp, Finset.prod_inv_distrib,
    Finset.prod_pow_eq_pow_sum, sum_Icc_eq_tri, QAnalogue.qPochhammer_self_eq_prod_Icc]

private lemma prod_shift_one_sub_pow {R : Type*} [CommRing R] (q : R) (j N : ℕ) :
    (∏ i ∈ Finset.Icc 1 N, (1 - q ^ (j + i))) * QAnalogue.qPochhammer q q j =
      QAnalogue.qPochhammer q q (j + N) := by
  rw [mul_comm, QAnalogue.qPochhammer_add, QAnalogue.qPochhammer_def]
  congr 1
  refine Finset.prod_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
      by omega⟩)
    fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      rw [← pow_succ' q j, ← pow_add, show j + 1 + (i - 1) = j + i by omega]

private lemma eval_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → Polynomial R)
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma eval_agCleared_at_one {K : Type*} [Field K] (q : K) (N : ℕ) :
    (agClearedLHS q N).eval 1 = (agClearedRHS q N).eval 1 := by
  simp only [agClearedLHS, agClearedRHS, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_prod, eval_finset_sum,
    one_pow, mul_one, sub_self, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hp : (∏ i ∈ Finset.Icc 1 N, (1 - q ^ i)) = QAnalogue.qPochhammer q q N :=
    (QAnalogue.qPochhammer_self_eq_prod_Icc q N).symm
  rw [hp]
  have hqb := qBinom_mul_qPochhammer_mul_qPochhammer q (Nat.le_mul_of_pos_left N Nat.two_pos)
  rw [show 2 * N - N = N by omega] at hqb
  exact hqb.symm

private lemma eval_agCleared_at_inv_pow {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (N : ℕ) {j : ℕ} (hj : j ∈ Finset.Icc 1 N) :
    (agClearedLHS q N).eval ((q ^ j)⁻¹) = (agClearedRHS q N).eval ((q ^ j)⁻¹) := by
  have hqj0 : q ^ j ≠ 0 := pow_ne_zero j hq0
  have hdPos_zero : ((1 - Polynomial.C (q ^ j) * Polynomial.X : Polynomial K)).eval ((q ^ j)⁻¹) =
      0 := by
    simp [hqj0]
  have hpPos_zero : (∏ i ∈ Finset.Icc 1 N,
      (1 - Polynomial.C (q ^ i) * Polynomial.X)).eval ((q ^ j)⁻¹) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hj (by simpa using hdPos_zero)
  simp only [agClearedLHS, agClearedRHS, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, eval_finset_sum, hpPos_zero, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero]
  have hsum_single : (∑ k ∈ Finset.Icc 1 N,
      (-1 : K) ^ k * q ^ (k * (k + 1) / 2) * QAnalogue.qBinom q (2 * N) (N - k) *
        (1 - (q ^ j)⁻¹) *
        (∏ i ∈ (Finset.Icc 1 N).erase k,
          (1 - Polynomial.C (q ^ i) * Polynomial.X)).eval ((q ^ j)⁻¹) *
        (∏ i ∈ Finset.Icc 1 N, (Polynomial.X - Polynomial.C (q ^ i))).eval ((q ^ j)⁻¹)) =
      (-1 : K) ^ j * q ^ (j * (j + 1) / 2) * QAnalogue.qBinom q (2 * N) (N - j) *
        (1 - (q ^ j)⁻¹) *
        (∏ i ∈ (Finset.Icc 1 N).erase j, (1 - q ^ i * (q ^ j)⁻¹)) *
        (∏ i ∈ Finset.Icc 1 N, ((q ^ j)⁻¹ - q ^ i)) := by
    rw [Finset.sum_eq_single j]
    · simp [Polynomial.eval_prod]
    · intro k hk hkj
      have hmem : j ∈ (Finset.Icc 1 N).erase k := Finset.mem_erase.mpr ⟨hkj.symm, hj⟩
      have hev0 : (∏ i ∈ (Finset.Icc 1 N).erase k,
          (1 - Polynomial.C (q ^ i) * Polynomial.X)).eval ((q ^ j)⁻¹) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hmem (by simpa using hdPos_zero)
      rw [hev0, mul_zero, zero_mul]
    · exact fun hnot ↦ absurd hj hnot
  rw [hsum_single]
  obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
  -- Evaluate the erased positive product times (1 - q^{-j}):
  have hpos_prod : (1 - (q ^ j)⁻¹) * (∏ i ∈ (Finset.Icc 1 N).erase j, (1 - q ^ i * (q ^ j)⁻¹)) =
      (-1 : K) ^ j * (q ^ (j * (j + 1) / 2))⁻¹ * QAnalogue.qPochhammer q q j *
        QAnalogue.qPochhammer q q (N - j) := by
    rw [prod_Icc_erase_split hj]
    have hlow : (1 - (q ^ j)⁻¹) * (∏ i ∈ Finset.Icc 1 (j - 1), (1 - q ^ i * (q ^ j)⁻¹)) =
        ∏ r ∈ Finset.Icc 1 j, (1 - (q ^ r)⁻¹) := by
      have hbij : (∏ i ∈ Finset.Icc 1 (j - 1), (1 - q ^ i * (q ^ j)⁻¹)) =
          ∏ r ∈ Finset.Icc 1 (j - 1), (1 - (q ^ r)⁻¹) := by
        refine Finset.prod_bij (fun i _ ↦ j - i)
          (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
          (fun r hr ↦ ⟨j - r, by rw [Finset.mem_Icc] at hr ⊢; omega,
            by rw [Finset.mem_Icc] at hr; omega⟩)
          fun i hi ↦ by
            rw [Finset.mem_Icc] at hi
            congr 1
            have hqi : q ^ j = q ^ i * q ^ (j - i) := by rw [← pow_add]; congr 1; omega
            rw [hqi, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hq0), one_mul]
      rw [hbij, mul_comm]
      rcases j with _ | m
      · omega
      · simp only [Nat.add_sub_cancel]
        exact (Finset.prod_Icc_succ_top (Nat.succ_pos m) fun r ↦ 1 - (q ^ r)⁻¹).symm
    have hhigh : (∏ i ∈ Finset.Icc (j + 1) N, (1 - q ^ i * (q ^ j)⁻¹)) =
        QAnalogue.qPochhammer q q (N - j) := by
      rw [QAnalogue.qPochhammer_self_eq_prod_Icc]
      refine Finset.prod_bij (fun i _ ↦ i - j)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun s hs ↦ ⟨j + s, by rw [Finset.mem_Icc] at hs ⊢; omega, by omega⟩)
        fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          congr 1
          have hqi : q ^ i = q ^ (i - j) * q ^ j := by rw [← pow_add]; congr 1; omega
          rw [hqi, mul_assoc, mul_inv_cancel₀ hqj0, mul_one]
    rw [← mul_assoc, hlow, hhigh, prod_one_sub_inv_pow hq0 j]
  -- Evaluate the negative product times qPochhammer q q j:
  have hneg_prod : (∏ i ∈ Finset.Icc 1 N, ((q ^ j)⁻¹ - q ^ i)) * QAnalogue.qPochhammer q q j =
      ((q ^ j)⁻¹) ^ N * QAnalogue.qPochhammer q q (N + j) := by
    have hfac : ∀ i ∈ Finset.Icc 1 N, (q ^ j)⁻¹ - q ^ i = (q ^ j)⁻¹ * (1 - q ^ (j + i)) := by
      intro i _
      rw [pow_add, mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hqj0, one_mul]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
      show (Finset.Icc 1 N).card = N by simp, mul_assoc, prod_shift_one_sub_pow q j N,
      add_comm j N]
  have hqb := qBinom_mul_qPochhammer_mul_qPochhammer q (show N - j ≤ 2 * N by omega)
  rw [show 2 * N - (N - j) = N + j by omega] at hqb
  have htri0 : q ^ (j * (j + 1) / 2) ≠ 0 := pow_ne_zero _ hq0
  have hsign : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc QAnalogue.qPochhammer q q (2 * N) * ((q ^ j)⁻¹) ^ N
      = ((q ^ j)⁻¹) ^ N * (QAnalogue.qBinom q (2 * N) (N - j) *
          QAnalogue.qPochhammer q q (N - j) * QAnalogue.qPochhammer q q (N + j)) := by
          rw [hqb, mul_comm]
    _ = ((-1 : K) ^ j * (-1 : K) ^ j) * (q ^ (j * (j + 1) / 2) * (q ^ (j * (j + 1) / 2))⁻¹) *
          QAnalogue.qBinom q (2 * N) (N - j) * QAnalogue.qPochhammer q q (N - j) *
          (((q ^ j)⁻¹) ^ N * QAnalogue.qPochhammer q q (N + j)) := by
          rw [hsign, mul_inv_cancel₀ htri0]
          ring
    _ = (-1 : K) ^ j * q ^ (j * (j + 1) / 2) * QAnalogue.qBinom q (2 * N) (N - j) *
          ((-1 : K) ^ j * (q ^ (j * (j + 1) / 2))⁻¹ * QAnalogue.qPochhammer q q j *
            QAnalogue.qPochhammer q q (N - j)) *
          (∏ i ∈ Finset.Icc 1 N, ((q ^ j)⁻¹ - q ^ i)) := by
          rw [← hneg_prod]
          ring
    _ = (-1 : K) ^ j * q ^ (j * (j + 1) / 2) * QAnalogue.qBinom q (2 * N) (N - j) *
          (1 - (q ^ j)⁻¹) * (∏ i ∈ (Finset.Icc 1 N).erase j, (1 - q ^ i * (q ^ j)⁻¹)) *
          (∏ i ∈ Finset.Icc 1 N, ((q ^ j)⁻¹ - q ^ i)) := by
          rw [← hpos_prod]
          ring

private lemma eval_agCleared_at_pow {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (N : ℕ) {j : ℕ} (hj : j ∈ Finset.Icc 1 N) :
    (agClearedLHS q N).eval (q ^ j) = (agClearedRHS q N).eval (q ^ j) := by
  have hqj0 : q ^ j ≠ 0 := pow_ne_zero j hq0
  have hpNeg_zero : (∏ i ∈ Finset.Icc 1 N,
      (Polynomial.X - Polynomial.C (q ^ i))).eval (q ^ j) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hj (by simp)
  simp only [agClearedLHS, agClearedRHS, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, eval_finset_sum, hpNeg_zero, mul_zero,
    Finset.sum_const_zero, zero_add]
  have hsum_single : (∑ k ∈ Finset.Icc 1 N,
      (-1 : K) ^ (k - 1) * q ^ (k * (k - 1) / 2) *
        QAnalogue.qBinom q (2 * N) (N - k) * q ^ k * (1 - q ^ j) *
        (∏ i ∈ Finset.Icc 1 N,
          (1 - Polynomial.C (q ^ i) * Polynomial.X)).eval (q ^ j) *
        (∏ i ∈ (Finset.Icc 1 N).erase k,
          (Polynomial.X - Polynomial.C (q ^ i))).eval (q ^ j)) =
      (-1 : K) ^ (j - 1) * q ^ (j * (j - 1) / 2) *
        QAnalogue.qBinom q (2 * N) (N - j) * q ^ j * (1 - q ^ j) *
        (∏ i ∈ Finset.Icc 1 N, (1 - q ^ i * q ^ j)) *
        (∏ i ∈ (Finset.Icc 1 N).erase j, (q ^ j - q ^ i)) := by
    rw [Finset.sum_eq_single j]
    · simp [Polynomial.eval_prod]
    · intro k hk hkj
      have hmem : j ∈ (Finset.Icc 1 N).erase k := Finset.mem_erase.mpr ⟨hkj.symm, hj⟩
      have hev0 : (∏ i ∈ (Finset.Icc 1 N).erase k,
          (Polynomial.X - Polynomial.C (q ^ i))).eval (q ^ j) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hmem (by simp)
      rw [hev0, mul_zero]
    · exact fun hnot ↦ absurd hj hnot
  rw [hsum_single]
  obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
  -- Evaluate the erased negative product:
  have hneg_prod : q ^ j * (∏ i ∈ (Finset.Icc 1 N).erase j, (q ^ j - q ^ i)) =
      (q ^ j) ^ N * (-1 : K) ^ (j - 1) * (q ^ (j * (j - 1) / 2))⁻¹ *
        QAnalogue.qPochhammer q q (j - 1) * QAnalogue.qPochhammer q q (N - j) := by
    have hfac : ∀ i ∈ (Finset.Icc 1 N).erase j,
        q ^ j - q ^ i = q ^ j * (1 - q ^ i * (q ^ j)⁻¹) := fun i _ ↦ by
      rw [mul_sub, mul_one, mul_comm (q ^ i), ← mul_assoc, mul_inv_cancel₀ hqj0, one_mul]
    have hcard : ((Finset.Icc 1 N).erase j).card = N - 1 := by
      rw [Finset.card_erase_of_mem hj]
      simp
    have hpowN : q ^ j * (q ^ j) ^ (N - 1) = (q ^ j) ^ N := by
      rw [← pow_succ', show N - 1 + 1 = N by omega]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, hcard,
      ← mul_assoc, hpowN, prod_Icc_erase_split hj]
    have hlow : (∏ i ∈ Finset.Icc 1 (j - 1), (1 - q ^ i * (q ^ j)⁻¹)) =
        ∏ r ∈ Finset.Icc 1 (j - 1), (1 - (q ^ r)⁻¹) := by
      refine Finset.prod_bij (fun i _ ↦ j - i)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun r hr ↦ ⟨j - r, by rw [Finset.mem_Icc] at hr ⊢; omega,
          by rw [Finset.mem_Icc] at hr; omega⟩)
        fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          congr 1
          have hqi : q ^ j = q ^ i * q ^ (j - i) := by rw [← pow_add]; congr 1; omega
          rw [hqi, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hq0), one_mul]
    have hhigh : (∏ i ∈ Finset.Icc (j + 1) N, (1 - q ^ i * (q ^ j)⁻¹)) =
        QAnalogue.qPochhammer q q (N - j) := by
      rw [QAnalogue.qPochhammer_self_eq_prod_Icc]
      refine Finset.prod_bij (fun i _ ↦ i - j)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun s hs ↦ ⟨j + s, by rw [Finset.mem_Icc] at hs ⊢; omega, by omega⟩)
        fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          congr 1
          have hqi : q ^ i = q ^ (i - j) * q ^ j := by rw [← pow_add]; congr 1; omega
          rw [hqi, mul_assoc, mul_inv_cancel₀ hqj0, mul_one]
    rw [hlow, hhigh, prod_one_sub_inv_pow hq0 (j - 1),
      show (j - 1) * (j - 1 + 1) / 2 = j * (j - 1) / 2 by
        congr 1; rw [show j - 1 + 1 = j by omega, mul_comm]]
    ring
  -- Evaluate (1 - q^j) * prod(1 - q^{i+j}) * qPochhammer q q (j - 1):
  have hpos_prod : (1 - q ^ j) * (∏ i ∈ Finset.Icc 1 N, (1 - q ^ i * q ^ j)) *
      QAnalogue.qPochhammer q q (j - 1) = QAnalogue.qPochhammer q q (N + j) := by
    have h1 : QAnalogue.qPochhammer q q (j - 1) * (1 - q ^ j) = QAnalogue.qPochhammer q q j := by
      conv_rhs => rw [show j = (j - 1) + 1 by omega, QAnalogue.qPochhammer_succ_right,
        ← pow_succ', show j - 1 + 1 = j by omega]
    have h2 : (∏ i ∈ Finset.Icc 1 N, (1 - q ^ i * q ^ j)) =
        ∏ i ∈ Finset.Icc 1 N, (1 - q ^ (j + i)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, add_comm]
    calc (1 - q ^ j) * (∏ i ∈ Finset.Icc 1 N, (1 - q ^ i * q ^ j)) *
            QAnalogue.qPochhammer q q (j - 1)
        = (∏ i ∈ Finset.Icc 1 N, (1 - q ^ (j + i))) *
            (QAnalogue.qPochhammer q q (j - 1) * (1 - q ^ j)) := by rw [h2]; ring
      _ = QAnalogue.qPochhammer q q (N + j) := by
            rw [h1, prod_shift_one_sub_pow q j N, add_comm j N]
  have hqb := qBinom_mul_qPochhammer_mul_qPochhammer q (show N - j ≤ 2 * N by omega)
  rw [show 2 * N - (N - j) = N + j by omega] at hqb
  have htri0 : q ^ (j * (j - 1) / 2) ≠ 0 := pow_ne_zero _ hq0
  have hsign : (-1 : K) ^ (j - 1) * (-1 : K) ^ (j - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc QAnalogue.qPochhammer q q (2 * N) * (q ^ j) ^ N
      = (q ^ j) ^ N * (QAnalogue.qBinom q (2 * N) (N - j) *
          QAnalogue.qPochhammer q q (N - j) * QAnalogue.qPochhammer q q (N + j)) := by
          rw [hqb, mul_comm]
    _ = ((-1 : K) ^ (j - 1) * (-1 : K) ^ (j - 1)) *
          (q ^ (j * (j - 1) / 2) * (q ^ (j * (j - 1) / 2))⁻¹) *
          QAnalogue.qBinom q (2 * N) (N - j) * QAnalogue.qPochhammer q q (N - j) *
          ((q ^ j) ^ N * ((1 - q ^ j) * (∏ i ∈ Finset.Icc 1 N, (1 - q ^ i * q ^ j)) *
            QAnalogue.qPochhammer q q (j - 1))) := by
          rw [hsign, mul_inv_cancel₀ htri0, hpos_prod]
          ring
    _ = (-1 : K) ^ (j - 1) * q ^ (j * (j - 1) / 2) * QAnalogue.qBinom q (2 * N) (N - j) *
          (1 - q ^ j) * (∏ i ∈ Finset.Icc 1 N, (1 - q ^ i * q ^ j)) *
          (q ^ j * (∏ i ∈ (Finset.Icc 1 N).erase j, (q ^ j - q ^ i))) := by
          rw [hneg_prod]
          ring
    _ = (-1 : K) ^ (j - 1) * q ^ (j * (j - 1) / 2) * QAnalogue.qBinom q (2 * N) (N - j) *
          q ^ j * (1 - q ^ j) * (∏ i ∈ Finset.Icc 1 N, (1 - q ^ i * q ^ j)) *
          (∏ i ∈ (Finset.Icc 1 N).erase j, (q ^ j - q ^ i)) := by ring

private lemma pow_strictAnti_rat {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAnti (fun j : ℕ ↦ q ^ j) :=
  strictAnti_nat_of_succ_lt fun j ↦ by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hq0 j) hq1

/-- Over `ℚ`, for `0 < q < 1`, the cleared Andrews–Garvan polynomials `agClearedLHS q N` and
`agClearedRHS q N` are equal. -/
theorem ag_cleared_poly_eq_rat {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    agClearedLHS q N = agClearedRHS q N := by
  by_contra hne
  set P : Polynomial ℚ := agClearedLHS q N - agClearedRHS q N
  have hP0 : P ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : P.natDegree ≤ 2 * N :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_agClearedLHS_le q N) (natDegree_agClearedRHS_le q N))
  let S_pos : Finset ℚ := (Finset.Icc 1 N).image fun j : ℕ ↦ q ^ j
  let S_inv : Finset ℚ := (Finset.Icc 1 N).image fun j : ℕ ↦ (q ^ j)⁻¹
  let Z : Finset ℚ := insert (1 : ℚ) (S_pos ∪ S_inv)
  have hpow_strict : StrictAnti (fun j : ℕ ↦ q ^ j) := pow_strictAnti_rat hq0 hq1
  have hinv_strict : StrictMono (fun j : ℕ ↦ (q ^ j)⁻¹) := fun a b hab ↦ by
    exact inv_strictAnti₀ (pow_pos hq0 b) (hpow_strict hab)
  have hcard_pos : S_pos.card = N := by
    rw [Finset.card_image_of_injective _ hpow_strict.injective]
    simp
  have hcard_inv : S_inv.card = N := by
    rw [Finset.card_image_of_injective _ hinv_strict.injective]
    simp
  have hpos_lt_one : ∀ x ∈ S_pos, x < 1 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact pow_lt_one₀ hq0.le hq1 (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  have hone_lt_inv : ∀ x ∈ S_inv, 1 < x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact (one_lt_inv₀ (pow_pos hq0 j)).mpr
      (pow_lt_one₀ hq0.le hq1 (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1))
  have hdisj : Disjoint S_pos S_inv := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact absurd (hpos_lt_one x hx1) (not_lt.mpr (hone_lt_inv x hx2).le)
  have h1_notmem : (1 : ℚ) ∉ S_pos ∪ S_inv := by
    rw [Finset.mem_union]
    rintro (h1 | h2)
    · exact (lt_irrefl 1) (hpos_lt_one 1 h1)
    · exact (lt_irrefl 1) (hone_lt_inv 1 h2)
  have hcard_Z : Z.card = 2 * N + 1 := by
    rw [Finset.card_insert_of_notMem h1_notmem, Finset.card_union_of_disjoint hdisj,
      hcard_pos, hcard_inv]
    ring
  have hroots : Z.val ⊆ P.roots := by
    intro x hx
    rw [Finset.mem_val] at hx
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact eval_agCleared_at_one q N
    · rcases Finset.mem_union.mp hx' with hx_pos | hx_inv
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx_pos
        exact eval_agCleared_at_pow hq0.ne' N hj
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx_inv
        exact eval_agCleared_at_inv_pow hq0.ne' N hj
  have hle := Polynomial.card_le_degree_of_subset_roots hroots
  omega

/-- Universal cleared Andrews–Garvan polynomial identity over any commutative `ℚ`-algebra `A`:
`agClearedLHS q N = agClearedRHS q N`. -/
theorem ag_cleared_poly_eq {A : Type*} [CommRing A] [Algebra ℚ A] (q : A) (N : ℕ) :
    agClearedLHS q N = agClearedRHS q N := by
  -- First prove equality in `(Polynomial ℚ)[T]` for `q = Polynomial.X : Polynomial ℚ`
  -- by comparing each `T^d` coefficient (a polynomial in `ℚ[X]`) at `x_r = (1/2)^(r+1)`.
  have huniv : agClearedLHS (Polynomial.X : Polynomial ℚ) N =
      agClearedRHS (Polynomial.X : Polynomial ℚ) N := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
    set pL : Polynomial ℚ := (agClearedLHS (Polynomial.X : Polynomial ℚ) N).coeff d
    set pR : Polynomial ℚ := (agClearedRHS (Polynomial.X : Polynomial ℚ) N).coeff d
    by_contra hne
    have hdiff0 : pL - pR ≠ 0 := sub_ne_zero.mpr hne
    let M := (pL - pR).natDegree
    let pts : Finset ℚ := (Finset.range (M + 1)).image fun r : ℕ ↦ ((1 / 2 : ℚ) ^ (r + 1))
    have hpts_anti : StrictAnti (fun r : ℕ ↦ ((1 / 2 : ℚ) ^ (r + 1))) := fun a b hab ↦
      pow_strictAnti_rat (by norm_num) (by norm_num) (Nat.add_lt_add_right hab 1)
    have hcard_pts : pts.card = M + 1 := by
      rw [Finset.card_image_of_injective _ hpts_anti.injective]
      simp
    have hmap_eval : ∀ r : ℕ,
        ((agClearedLHS (Polynomial.X : Polynomial ℚ) N).map (Polynomial.evalRingHom
            ((1 / 2 : ℚ) ^ (r + 1)))) =
          agClearedLHS ((1 / 2 : ℚ) ^ (r + 1)) N ∧
        ((agClearedRHS (Polynomial.X : Polynomial ℚ) N).map (Polynomial.evalRingHom
            ((1 / 2 : ℚ) ^ (r + 1)))) =
          agClearedRHS ((1 / 2 : ℚ) ^ (r + 1)) N := fun r ↦ by
      set x : ℚ := (1 / 2 : ℚ) ^ (r + 1)
      set φ : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom x
      have hφX : φ Polynomial.X = x := Polynomial.eval_X
      have hφ_qpoch : ∀ m : ℕ, φ (QAnalogue.qPochhammer Polynomial.X Polynomial.X m) =
          QAnalogue.qPochhammer x x m := fun m ↦ by
        rw [QAnalogue.map_qPochhammer, hφX]
      have hφ_qbinom : ∀ m k : ℕ, φ (QAnalogue.qBinom Polynomial.X m k) =
          QAnalogue.qBinom x m k := fun m k ↦ by
        induction m generalizing k with
        | zero => cases k <;> simp
        | succ m ih =>
          cases k with
          | zero => simp
          | succ k =>
            rw [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_succ_succ, map_add, map_mul,
              map_pow, hφX, ih, ih]
      refine ⟨?_, ?_⟩
      · rw [agClearedLHS, agClearedLHS, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, hφ_qpoch]
      · simp only [agClearedRHS, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
          Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, Polynomial.map_prod,
          Polynomial.map_sum]
        simp only [map_mul, map_pow, map_neg, map_one, hφX, hφ_qbinom]
    have hsub_roots : pts.val ⊆ (pL - pR).roots := by
      intro y hy
      rw [Finset.mem_val] at hy
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Polynomial.mem_roots hdiff0, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
      obtain ⟨hL, hR⟩ := hmap_eval r
      have heq := ag_cleared_poly_eq_rat
        (pow_pos (by norm_num : (0 : ℚ) < 1 / 2) (r + 1))
        (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero r)) N
      have hc := congrArg (fun P ↦ P.coeff d) (hL.trans (heq.trans hR.symm))
      simpa [pL, pR, Polynomial.coeff_map] using hc
    have hle := Polynomial.card_le_degree_of_subset_roots hsub_roots
    omega
  -- Specialize `(Polynomial ℚ)[T]` to `A[T]` via `Polynomial.aeval q : Polynomial ℚ →ₐ[ℚ] A`
  set ψ : Polynomial ℚ →+* A := (Polynomial.aeval q).toRingHom
  have hψX : ψ Polynomial.X = q := Polynomial.aeval_X q
  have hψ_qpoch : ∀ m : ℕ, ψ (QAnalogue.qPochhammer Polynomial.X Polynomial.X m) =
      QAnalogue.qPochhammer q q m := fun m ↦ by
    rw [QAnalogue.map_qPochhammer, hψX]
  have hψ_qbinom : ∀ m k : ℕ, ψ (QAnalogue.qBinom Polynomial.X m k) =
      QAnalogue.qBinom q m k := fun m k ↦ by
    induction m generalizing k with
    | zero => cases k <;> simp
    | succ m ih =>
      cases k with
      | zero => simp
      | succ k =>
        rw [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_succ_succ, map_add, map_mul,
          map_pow, hψX, ih, ih]
  have hmap := congrArg (Polynomial.map ψ) huniv
  have hL : (agClearedLHS (Polynomial.X : Polynomial ℚ) N).map ψ = agClearedLHS q N := by
    rw [agClearedLHS, agClearedLHS, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, hψ_qpoch]
  have hR : (agClearedRHS (Polynomial.X : Polynomial ℚ) N).map ψ = agClearedRHS q N := by
    simp only [agClearedRHS, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, Polynomial.map_prod,
      Polynomial.map_sum]
    simp only [map_mul, map_pow, map_neg, map_one, hψX, hψ_qbinom]
  exact hL.symm.trans (hmap.trans hR)

/-! ### Unit Partial-Fraction Identity in `(LaurentPolynomial ℚ)⟦X⟧` -/

private lemma cc_one_sub_C_T_mul_X_pow (z : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.constantCoeff
      (1 - PowerSeries.C (LaurentPolynomial.T z) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ k) = 1 := by
  rw [map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by omega), mul_zero, sub_zero]

private lemma cc_prod_one_sub_C_T_mul_X_pow (z : ℤ) (N : ℕ) :
    PowerSeries.constantCoeff
      (∏ i ∈ Finset.Icc 1 N, (1 - PowerSeries.C (LaurentPolynomial.T z) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ i)) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun i hi ↦ cc_one_sub_C_T_mul_X_pow z (Finset.mem_Icc.mp hi).1

/-- **Andrews–Garvan finite unit partial-fraction identity** in `(LaurentPolynomial ℚ)⟦X⟧`:
for every $N \in \mathbb{N}$,
$$\frac{(X; X)_{2N}}{(T X; X)_N (T^{-1} X; X)_N}
  = \begin{bmatrix} 2N \\ N \end{bmatrix}_X
  + \sum_{k=1}^N (-1)^k X^{k(k+1)/2} \begin{bmatrix} 2N \\ N - k \end{bmatrix}_X
      \frac{1 - T}{1 - T X^k}
  + \sum_{k=1}^N (-1)^{k-1} X^{k(k-1)/2} \begin{bmatrix} 2N \\ N - k \end{bmatrix}_X
      \frac{(1 - T) T^{-1} X^k}{1 - T^{-1} X^k}.$$ -/
theorem ag_finite_unit_id (N : ℕ) :
    QAnalogue.qPochhammer (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) PowerSeries.X (2 * N) *
      PowerSeries.invOfUnit
        (∏ i ∈ Finset.Icc 1 N, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ i)) 1 *
      PowerSeries.invOfUnit
        (∏ i ∈ Finset.Icc 1 N, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ i)) 1 =
    QAnalogue.qBinom (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) (2 * N) N +
      (∑ k ∈ Finset.Icc 1 N,
        (-1 : (LaurentPolynomial ℚ)⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
          QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
          PowerSeries.C (1 - LaurentPolynomial.T 1) *
          PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T 1) *
            (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ k) 1) +
      (∑ k ∈ Finset.Icc 1 N,
        (-1 : (LaurentPolynomial ℚ)⟦X⟧) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
          QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
          PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
          PowerSeries.X ^ k *
          PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
            (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ k) 1) := by
  let R := (LaurentPolynomial ℚ)⟦X⟧
  let T₁ : R := PowerSeries.C (LaurentPolynomial.T 1)
  let T_inv : R := PowerSeries.C (LaurentPolynomial.T (-1))
  have hT_mul : T₁ * T_inv = 1 := by
    dsimp [T₁, T_inv]
    rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  have hT_inv_mul : T_inv * T₁ = 1 := mul_comm T_inv T₁ ▸ hT_mul
  have hT_pow_mul : T₁ ^ N * T_inv ^ N = 1 := by
    rw [← mul_pow, hT_mul, one_pow]
  set P_pos : R := ∏ i ∈ Finset.Icc 1 N, (1 - T₁ * PowerSeries.X ^ i)
  set P_neg : R := ∏ i ∈ Finset.Icc 1 N, (1 - T_inv * PowerSeries.X ^ i)
  have hcc_pos : PowerSeries.constantCoeff P_pos = 1 := cc_prod_one_sub_C_T_mul_X_pow 1 N
  have hcc_neg : PowerSeries.constantCoeff P_neg = 1 := cc_prod_one_sub_C_T_mul_X_pow (-1) N
  have hu_pos : IsUnit P_pos := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hcc_pos]; exact isUnit_one
  have hu_neg : IsUnit P_neg := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hcc_neg]; exact isUnit_one
  have hu_T : IsUnit (T₁ ^ N) :=
    ⟨⟨T₁ ^ N, T_inv ^ N, hT_pow_mul, by rw [← mul_pow, hT_inv_mul, one_pow]⟩, rfl⟩
  -- Evaluate `ag_cleared_poly_eq` at `q = X : R` and `Polynomial.X ↦ T₁`:
  have hpoly := congrArg (Polynomial.eval T₁) (ag_cleared_poly_eq (PowerSeries.X : R) N)
  simp only [agClearedLHS, agClearedRHS, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_prod, eval_finset_sum] at hpoly
  -- Relate `∏ (T₁ - X^i)` to `T₁ ^ N * P_neg`:
  have hneg_rel : (∏ i ∈ Finset.Icc 1 N, (T₁ - PowerSeries.X ^ i)) = T₁ ^ N * P_neg := by
    have hfac : ∀ i ∈ Finset.Icc 1 N, T₁ - (PowerSeries.X : R) ^ i =
        T₁ * (1 - T_inv * PowerSeries.X ^ i) := fun i _ ↦ by
      rw [mul_sub, mul_one, ← mul_assoc, hT_mul, one_mul]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
      show (Finset.Icc 1 N).card = N by simp]
  have hpPos_comm : (∏ i ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : R) ^ i * T₁)) = P_pos :=
    Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]
  -- Cancel `T₁ ^ N * P_pos * P_neg`:
  refine (hu_T.mul (hu_pos.mul hu_neg)).mul_left_cancel ?_
  have hL : T₁ ^ N * (P_pos * P_neg) *
      (QAnalogue.qPochhammer (PowerSeries.X : R) PowerSeries.X (2 * N) *
        PowerSeries.invOfUnit P_pos 1 * PowerSeries.invOfUnit P_neg 1) =
      QAnalogue.qPochhammer (PowerSeries.X : R) PowerSeries.X (2 * N) * T₁ ^ N := by
    calc T₁ ^ N * (P_pos * P_neg) *
          (QAnalogue.qPochhammer (PowerSeries.X : R) PowerSeries.X (2 * N) *
            PowerSeries.invOfUnit P_pos 1 * PowerSeries.invOfUnit P_neg 1)
        = QAnalogue.qPochhammer (PowerSeries.X : R) PowerSeries.X (2 * N) * T₁ ^ N *
            (P_pos * PowerSeries.invOfUnit P_pos 1) *
            (P_neg * PowerSeries.invOfUnit P_neg 1) := by ring
      _ = QAnalogue.qPochhammer (PowerSeries.X : R) PowerSeries.X (2 * N) * T₁ ^ N := by
            rw [PowerSeries.mul_invOfUnit P_pos 1 hcc_pos,
              PowerSeries.mul_invOfUnit P_neg 1 hcc_neg, mul_one, mul_one]
  rw [hL, hpoly, hpPos_comm, hneg_rel]
  -- Match the three summands on the right:
  have hC1 : PowerSeries.C (1 - LaurentPolynomial.T 1) = 1 - T₁ := by
    rw [map_sub, map_one]
  have hC2 : PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) =
      (1 - T₁) * T_inv := by
    rw [map_mul, map_sub, map_one]
  have hsum1 : T₁ ^ N * (P_pos * P_neg) *
      (∑ k ∈ Finset.Icc 1 N,
        (-1 : R) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
          QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
          PowerSeries.C (1 - LaurentPolynomial.T 1) *
          PowerSeries.invOfUnit (1 - T₁ * PowerSeries.X ^ k) 1) =
      ∑ k ∈ Finset.Icc 1 N,
        (-1 : R) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
          QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) * (1 - T₁) *
          (∏ i ∈ (Finset.Icc 1 N).erase k, (1 - PowerSeries.X ^ i * T₁)) *
          (T₁ ^ N * P_neg) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsplit : P_pos = (1 - T₁ * PowerSeries.X ^ k) *
        ∏ i ∈ (Finset.Icc 1 N).erase k, (1 - PowerSeries.X ^ i * T₁) := by
      dsimp [P_pos]
      rw [← Finset.mul_prod_erase _ _ hk]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]
    have hcc_k : PowerSeries.constantCoeff (1 - T₁ * PowerSeries.X ^ k) = 1 :=
      cc_one_sub_C_T_mul_X_pow 1 (Finset.mem_Icc.mp hk).1
    rw [hC1]
    calc T₁ ^ N * (P_pos * P_neg) *
          ((-1 : R) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
            QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) * (1 - T₁) *
            PowerSeries.invOfUnit (1 - T₁ * PowerSeries.X ^ k) 1)
        = (-1 : R) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
            QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) * (1 - T₁) *
            ((1 - T₁ * PowerSeries.X ^ k) *
              PowerSeries.invOfUnit (1 - T₁ * PowerSeries.X ^ k) 1) *
            (∏ i ∈ (Finset.Icc 1 N).erase k, (1 - PowerSeries.X ^ i * T₁)) *
            (T₁ ^ N * P_neg) := by
            conv_lhs => rw [hsplit]
            ring
      _ = (-1 : R) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
            QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) * (1 - T₁) *
            (∏ i ∈ (Finset.Icc 1 N).erase k, (1 - PowerSeries.X ^ i * T₁)) *
            (T₁ ^ N * P_neg) := by
            rw [PowerSeries.mul_invOfUnit _ 1 hcc_k, mul_one]
  have hsum2 : T₁ ^ N * (P_pos * P_neg) *
      (∑ k ∈ Finset.Icc 1 N,
        (-1 : R) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
          QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
          PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
          PowerSeries.X ^ k *
          PowerSeries.invOfUnit (1 - T_inv * PowerSeries.X ^ k) 1) =
      ∑ k ∈ Finset.Icc 1 N,
        (-1 : R) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
          QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) * PowerSeries.X ^ k *
          (1 - T₁) * P_pos *
          (∏ i ∈ (Finset.Icc 1 N).erase k, (T₁ - PowerSeries.X ^ i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ N := (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2
    have hsplit_neg : T₁ ^ N * P_neg =
        T₁ * (1 - T_inv * PowerSeries.X ^ k) *
          ∏ i ∈ (Finset.Icc 1 N).erase k, (T₁ - PowerSeries.X ^ i) := by
      rw [← hneg_rel, ← Finset.mul_prod_erase _ _ hk]
      congr 1
      rw [mul_sub, mul_one, ← mul_assoc, hT_mul, one_mul]
    have hcc_k : PowerSeries.constantCoeff (1 - T_inv * PowerSeries.X ^ k) = 1 :=
      cc_one_sub_C_T_mul_X_pow (-1) (Finset.mem_Icc.mp hk).1
    rw [hC2]
    calc T₁ ^ N * (P_pos * P_neg) *
          ((-1 : R) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
            QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) * ((1 - T₁) * T_inv) *
            PowerSeries.X ^ k * PowerSeries.invOfUnit (1 - T_inv * PowerSeries.X ^ k) 1)
        = (T₁ ^ N * P_neg) * P_pos *
            ((-1 : R) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
              QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) * ((1 - T₁) * T_inv) *
              PowerSeries.X ^ k * PowerSeries.invOfUnit (1 - T_inv * PowerSeries.X ^ k) 1) := by
            ring
      _ = (-1 : R) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
            QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) * PowerSeries.X ^ k *
            (1 - T₁) * (T₁ * T_inv) *
            ((1 - T_inv * PowerSeries.X ^ k) *
              PowerSeries.invOfUnit (1 - T_inv * PowerSeries.X ^ k) 1) * P_pos *
            (∏ i ∈ (Finset.Icc 1 N).erase k, (T₁ - PowerSeries.X ^ i)) := by
            rw [hsplit_neg]
            ring
      _ = (-1 : R) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
            QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) * PowerSeries.X ^ k *
            (1 - T₁) * P_pos *
            (∏ i ∈ (Finset.Icc 1 N).erase k, (T₁ - PowerSeries.X ^ i)) := by
            rw [hT_mul, PowerSeries.mul_invOfUnit _ 1 hcc_k, mul_one, mul_one]
  symm
  calc T₁ ^ N * (P_pos * P_neg) *
        (QAnalogue.qBinom (PowerSeries.X : R) (2 * N) N +
          (∑ k ∈ Finset.Icc 1 N,
            (-1 : R) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
              QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
              PowerSeries.C (1 - LaurentPolynomial.T 1) *
              PowerSeries.invOfUnit (1 - T₁ * PowerSeries.X ^ k) 1) +
          (∑ k ∈ Finset.Icc 1 N,
            (-1 : R) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
              QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
              PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
              PowerSeries.X ^ k *
              PowerSeries.invOfUnit (1 - T_inv * PowerSeries.X ^ k) 1))
      = QAnalogue.qBinom (PowerSeries.X : R) (2 * N) N * P_pos * (T₁ ^ N * P_neg) +
          T₁ ^ N * (P_pos * P_neg) *
            (∑ k ∈ Finset.Icc 1 N,
              (-1 : R) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
                QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
                PowerSeries.C (1 - LaurentPolynomial.T 1) *
                PowerSeries.invOfUnit (1 - T₁ * PowerSeries.X ^ k) 1) +
          T₁ ^ N * (P_pos * P_neg) *
            (∑ k ∈ Finset.Icc 1 N,
              (-1 : R) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
                QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
                PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
                PowerSeries.X ^ k *
                PowerSeries.invOfUnit (1 - T_inv * PowerSeries.X ^ k) 1) := by ring
    _ = QAnalogue.qBinom (PowerSeries.X : R) (2 * N) N * P_pos * (T₁ ^ N * P_neg) +
          (∑ k ∈ Finset.Icc 1 N,
            (-1 : R) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
              QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) * (1 - T₁) *
              (∏ i ∈ (Finset.Icc 1 N).erase k, (1 - PowerSeries.X ^ i * T₁)) *
              (T₁ ^ N * P_neg)) +
          (∑ k ∈ Finset.Icc 1 N,
            (-1 : R) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
              QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) * PowerSeries.X ^ k *
              (1 - T₁) * P_pos *
              (∏ i ∈ (Finset.Icc 1 N).erase k, (T₁ - PowerSeries.X ^ i))) := by
          rw [hsum1, hsum2]

/-! ### $X$-Adic Congruence Between `crankSeries` and Finite Partial Fractions -/

private lemma X_pow_dvd_prod_one_sub_sub_one {A : Type*} [CommRing A] {s : Finset ℕ}
    (g : ℕ → A⟦X⟧) {M : ℕ} (hg : ∀ i ∈ s, (PowerSeries.X : A⟦X⟧) ^ M ∣ g i) :
    (PowerSeries.X : A⟦X⟧) ^ M ∣ (∏ i ∈ s, (1 - g i)) - 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haM : (PowerSeries.X : A⟦X⟧) ^ M ∣ g a := hg a (Finset.mem_insert_self a s)
    have hsM : (PowerSeries.X : A⟦X⟧) ^ M ∣ (∏ i ∈ s, (1 - g i)) - 1 :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsplit : (1 - g a) * (∏ i ∈ s, (1 - g i)) - 1 =
        (1 - g a) * ((∏ i ∈ s, (1 - g i)) - 1) - g a := by ring
    rw [hsplit]
    exact dvd_sub (dvd_mul_of_dvd_right hsM _) haM

private lemma X_pow_dvd_tprod_sub_prod_Icc (c : LaurentPolynomial ℚ) (N : ℕ) :
    (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (N + 1) ∣
      (∏' n : ℕ, (1 - PowerSeries.C c *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))) -
      ∏ i ∈ Finset.Icc 1 N, (1 - PowerSeries.C c *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ i) := by
  let R := (LaurentPolynomial ℚ)⟦X⟧
  have hp := (PowerSeries.hasProd_one_sub_mul_pow
    (PowerSeries.C c * (PowerSeries.X : R)) PowerSeries.constantCoeff_X).tprod_eq
  have hfn : (fun n : ℕ ↦ 1 - PowerSeries.C c * (PowerSeries.X : R) * (PowerSeries.X : R) ^ n) =
      fun n : ℕ ↦ 1 - PowerSeries.C c * (PowerSeries.X : R) ^ (n + 1) :=
    funext fun n ↦ by rw [mul_assoc, ← pow_succ']
  rw [hfn] at hp
  rw [hp, PowerSeries.X_pow_dvd_iff]
  intro d hd
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  have hbij : (∏ i ∈ Finset.Icc 1 N, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ i)) =
      ∏ m ∈ Finset.range N, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1)) :=
    Finset.prod_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩,
        by omega⟩)
      fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [show i - 1 + 1 = i by omega]
  rw [hbij]
  symm
  refine coeff_eq_of_X_pow_dvd_sub ?_
  have hd_tail : ∀ K : ℕ, d ≤ K → (PowerSeries.X : R) ^ (d + 1) ∣
      (∏ m ∈ Finset.range K, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1))) -
      (∏ m ∈ Finset.range d, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1))) := by
    intro K hK
    have hdvd : (PowerSeries.X : R) ^ (d + 1) ∣
        (∏ m ∈ Finset.Ico d K, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1))) - 1 := by
      refine X_pow_dvd_prod_one_sub_sub_one _ fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _
    have hprod_split :
        (∏ m ∈ Finset.range K, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1))) -
        (∏ m ∈ Finset.range d, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1))) =
        (∏ m ∈ Finset.range d, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1))) *
          ((∏ m ∈ Finset.Ico d K, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1))) - 1) := by
      rw [← Finset.prod_range_mul_prod_Ico _ hK]
      ring
    rw [hprod_split]
    exact dvd_mul_of_dvd_right hdvd _
  have hdiff :
      (∏ m ∈ Finset.range N, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1))) -
      (∏ m ∈ Finset.range (d + 1), (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1))) =
      ((∏ m ∈ Finset.range N, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1))) -
        (∏ m ∈ Finset.range d, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1)))) -
      ((∏ m ∈ Finset.range (d + 1), (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1))) -
        (∏ m ∈ Finset.range d, (1 - PowerSeries.C c * (PowerSeries.X : R) ^ (m + 1)))) := by
    ring
  rw [hdiff]
  exact dvd_sub (hd_tail N (by omega)) (hd_tail (d + 1) (Nat.le_succ d))

private lemma X_pow_dvd_invOfUnit_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {M : ℕ}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1)
    (hdvd : (PowerSeries.X : R⟦X⟧) ^ M ∣ g - f) :
    (PowerSeries.X : R⟦X⟧) ^ M ∣ PowerSeries.invOfUnit f 1 - PowerSeries.invOfUnit g 1 := by
  have heq : PowerSeries.invOfUnit f 1 - PowerSeries.invOfUnit g 1 =
      PowerSeries.invOfUnit f 1 * PowerSeries.invOfUnit g 1 * (g - f) := by
    calc PowerSeries.invOfUnit f 1 - PowerSeries.invOfUnit g 1
        = PowerSeries.invOfUnit f 1 * (PowerSeries.invOfUnit g 1 * g) -
            (PowerSeries.invOfUnit f 1 * f) * PowerSeries.invOfUnit g 1 := by
            rw [PowerSeries.invOfUnit_mul g 1 hg, PowerSeries.invOfUnit_mul f 1 hf, mul_one,
              one_mul]
      _ = PowerSeries.invOfUnit f 1 * PowerSeries.invOfUnit g 1 * (g - f) := by ring
  rw [heq]
  exact dvd_mul_of_dvd_right hdvd _

/-- **$X$-adic congruence between `crankSeries + (T - 1) X` and the $N$-th Andrews–Garvan
partial-fraction approximant** modulo $X^{N+1}$ in `(LaurentPolynomial ℚ)⟦X⟧`. -/
theorem X_pow_dvd_crankSeries_sub_partial_fractions (N : ℕ) :
    (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (N + 1) ∣
      (crankSeries + PowerSeries.C (LaurentPolynomial.T 1 - 1) * PowerSeries.X) -
      (QAnalogue.qBinom (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) (2 * N) N +
        (∑ k ∈ Finset.Icc 1 N,
          (-1 : (LaurentPolynomial ℚ)⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
            QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
            PowerSeries.C (1 - LaurentPolynomial.T 1) *
            PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T 1) *
              (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ k) 1) +
        (∑ k ∈ Finset.Icc 1 N,
          (-1 : (LaurentPolynomial ℚ)⟦X⟧) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
            QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
            PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
            PowerSeries.X ^ k *
            PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
              (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ k) 1)) := by
  rw [crankSeries_eq, ← ag_finite_unit_id N]
  let R := (LaurentPolynomial ℚ)⟦X⟧
  set E_inf : R := ∏' n : ℕ, (1 - (PowerSeries.X : R) ^ (n + 1))
  set P_pos_inf : R := ∏' n : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
    (PowerSeries.X : R) ^ (n + 1))
  set P_neg_inf : R := ∏' n : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
    (PowerSeries.X : R) ^ (n + 1))
  set E_fin : R := QAnalogue.qPochhammer (PowerSeries.X : R) PowerSeries.X (2 * N)
  set P_pos_fin : R := ∏ i ∈ Finset.Icc 1 N, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
    (PowerSeries.X : R) ^ i)
  set P_neg_fin : R := ∏ i ∈ Finset.Icc 1 N, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
    (PowerSeries.X : R) ^ i)
  -- Show X^(N+1) | E_inf - E_fin:
  have hdE1 : (PowerSeries.X : R) ^ (N + 1) ∣
      E_inf - ∏ i ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : R) ^ i) := by
    simpa [E_inf] using X_pow_dvd_tprod_sub_prod_Icc 1 N
  have hdE2 : (PowerSeries.X : R) ^ (N + 1) ∣
      E_fin - ∏ i ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : R) ^ i) := by
    have hsplit : E_fin = (∏ i ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : R) ^ i)) *
        (∏ i ∈ Finset.Icc (N + 1) (2 * N), (1 - (PowerSeries.X : R) ^ i)) := by
      dsimp [E_fin]
      rw [QAnalogue.qPochhammer_self_eq_prod_Icc]
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
      have hunion : Finset.Icc 1 (2 * N) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.prod_union hdisj]
    have hsub : E_fin - (∏ i ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : R) ^ i)) =
        (∏ i ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : R) ^ i)) *
          ((∏ i ∈ Finset.Icc (N + 1) (2 * N), (1 - (PowerSeries.X : R) ^ i)) - 1) := by
      rw [hsplit]; ring
    rw [hsub]
    refine dvd_mul_of_dvd_right (X_pow_dvd_prod_one_sub_sub_one _ fun i hi ↦ ?_) _
    exact pow_dvd_pow PowerSeries.X (Finset.mem_Icc.mp hi).1
  have hdE : (PowerSeries.X : R) ^ (N + 1) ∣ E_inf - E_fin := by
    have h : E_inf - E_fin =
        (E_inf - ∏ i ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : R) ^ i)) -
        (E_fin - ∏ i ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : R) ^ i)) := by ring
    rw [h]
    exact dvd_sub hdE1 hdE2
  -- Show X^(N+1) | invOfUnit P_pos_inf 1 - invOfUnit P_pos_fin 1 (and similarly for P_neg):
  have hcc_pos_inf : PowerSeries.constantCoeff P_pos_inf = 1 := by
    have h := PowerSeries.constantCoeff_tprod_one_sub_mul_pow
      (PowerSeries.C (LaurentPolynomial.T 1) * (PowerSeries.X : R)) PowerSeries.constantCoeff_X
    have hfn : (fun k : ℕ ↦ 1 - PowerSeries.C (LaurentPolynomial.T 1) * (PowerSeries.X : R) *
        (PowerSeries.X : R) ^ k) =
        fun k : ℕ ↦ 1 - PowerSeries.C (LaurentPolynomial.T 1) * (PowerSeries.X : R) ^ (k + 1) :=
      funext fun k ↦ by rw [mul_assoc, ← pow_succ']
    rw [hfn] at h
    simpa [P_pos_inf] using h
  have hcc_neg_inf : PowerSeries.constantCoeff P_neg_inf = 1 := by
    have h := PowerSeries.constantCoeff_tprod_one_sub_mul_pow
      (PowerSeries.C (LaurentPolynomial.T (-1)) * (PowerSeries.X : R)) PowerSeries.constantCoeff_X
    have hfn : (fun k : ℕ ↦ 1 - PowerSeries.C (LaurentPolynomial.T (-1)) * (PowerSeries.X : R) *
        (PowerSeries.X : R) ^ k) =
        fun k : ℕ ↦ 1 - PowerSeries.C (LaurentPolynomial.T (-1)) * (PowerSeries.X : R) ^ (k + 1) :=
      funext fun k ↦ by rw [mul_assoc, ← pow_succ']
    rw [hfn] at h
    simpa [P_neg_inf] using h
  have hd_pos : (PowerSeries.X : R) ^ (N + 1) ∣
      PowerSeries.invOfUnit P_pos_inf 1 - PowerSeries.invOfUnit P_pos_fin 1 := by
    refine X_pow_dvd_invOfUnit_sub hcc_pos_inf (cc_prod_one_sub_C_T_mul_X_pow 1 N) ?_
    rw [show P_pos_fin - P_pos_inf = -(P_pos_inf - P_pos_fin) by ring]
    exact dvd_neg.mpr (X_pow_dvd_tprod_sub_prod_Icc (LaurentPolynomial.T 1) N)
  have hd_neg : (PowerSeries.X : R) ^ (N + 1) ∣
      PowerSeries.invOfUnit P_neg_inf 1 - PowerSeries.invOfUnit P_neg_fin 1 := by
    refine X_pow_dvd_invOfUnit_sub hcc_neg_inf (cc_prod_one_sub_C_T_mul_X_pow (-1) N) ?_
    rw [show P_neg_fin - P_neg_inf = -(P_neg_inf - P_neg_fin) by ring]
    exact dvd_neg.mpr (X_pow_dvd_tprod_sub_prod_Icc (LaurentPolynomial.T (-1)) N)
  -- Combine telescoping difference of 3-fold products:
  have htel : E_inf * PowerSeries.invOfUnit P_pos_inf 1 * PowerSeries.invOfUnit P_neg_inf 1 -
      E_fin * PowerSeries.invOfUnit P_pos_fin 1 * PowerSeries.invOfUnit P_neg_fin 1 =
      (E_inf - E_fin) * PowerSeries.invOfUnit P_pos_inf 1 * PowerSeries.invOfUnit P_neg_inf 1 +
      E_fin * (PowerSeries.invOfUnit P_pos_inf 1 - PowerSeries.invOfUnit P_pos_fin 1) *
        PowerSeries.invOfUnit P_neg_inf 1 +
      E_fin * PowerSeries.invOfUnit P_pos_fin 1 *
        (PowerSeries.invOfUnit P_neg_inf 1 - PowerSeries.invOfUnit P_neg_fin 1) := by ring
  rw [htel]
  refine dvd_add (dvd_add ?_ ?_) ?_
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdE _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_pos _) _
  · exact dvd_mul_of_dvd_right hd_neg _

end Papers.arxiv_2303_06764
