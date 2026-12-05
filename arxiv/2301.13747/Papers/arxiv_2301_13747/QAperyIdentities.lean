module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Zriaa, Mohammed Mouçouf, "Algebraic
   identities on q-harmonic numbers and q-binomial coefficients", arXiv:2301.13747,
   https://arxiv.org/abs/2301.13747v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13747.ConfluentQBinomial

/-!
# $q$-Apéry Partial Fractions and Double-Pole $q$-Harmonic Sums

This module formalizes the double-pole partial fraction specializations and $q$-Apéry identities
from Section 2 of Said Zriaa and Mohammed Mouçouf, *"Algebraic identities on q-harmonic numbers
and q-binomial coefficients"* (`arXiv:2301.13747v1`), together with compiling rational
counterexamples for the two missing-factor typos in the source preprint.

## Main declarations

* `Papers.arxiv_2301_13747.id_qPochhammerSq_div` and
  `Papers.arxiv_2301_13747.id_qPochhammerSq_eq`: double-pole partial fraction for
  $(q; q)_n^2 / (x; q)_{n+1}^2$ and its $x = 0$ specialization (Identity 2.4).
* `Papers.arxiv_2301_13747.polyShiftedRootSq`,
  `Papers.arxiv_2301_13747.id_polyShiftedRootSq_partialFraction`,
  `Papers.arxiv_2301_13747.id_zheng_qApery_partialFraction`, and
  `Papers.arxiv_2301_13747.id_zheng_qApery_partialFraction_literal_false`: auxiliary polynomial
  $R_{q, n}(X) = (1 - X)\prod_{k=1}^n (X - q^k)^2$, its $q^{-j}$-jet evaluations, and the repaired
  Zheng $q$-Apéry partial fraction identity including the missing $\binom{n + j}{j}_q^2$ factor,
  together with a rational counterexample to the literal text of Equation (1.2) and Identity 2.5.
* `Papers.arxiv_2301_13747.id_qApery_partialFraction`,
  `Papers.arxiv_2301_13747.id_qApery_partialFraction_proof_omission_false`, and
  `Papers.arxiv_2301_13747.id_qApery_partialFraction_zero`: Krattenthaler–Rivoal–Zudilin /
  Straub partial fraction representation of $(x q^{-n}; q)_n^2 / (x; q)_{n+1}^2$, a check that the
  omitted $(q; q)_n^2$ factor in the paper's intermediate proof formula fails at $n = 1, q = 3$,
  and the $x = 0$ specialization (Identities 2.6 and 2.7).
* `Papers.arxiv_2301_13747.id_qHarmonic_qBinomial_zero`,
  `Papers.arxiv_2301_13747.id_qHarmonic_qBinomial_qApery_sum`, and
  `Papers.arxiv_2301_13747.id_qHarmonic_qBinomial_qApery_sum_literal_false`: double-pole residue
  vanishing for $Q = 1$ (Identity 2.15), repaired $q$-Apéry $q$-harmonic sum including the missing
  $[j]_q$ factor on $2 q \mathcal{H}_{n-j}(q^{-1})$, and a rational counterexample to the literal
  printed Identity 2.16.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.13747v1`, Section 2):
* Identity 2.4: `id_qPochhammerSq_div`, `id_qPochhammerSq_eq`.
* Identity 2.5 (and Equation (1.2), repaired): `polyShiftedRootSq`,
  `id_polyShiftedRootSq_partialFraction`, `id_zheng_qApery_partialFraction` (counterexample:
  `id_zheng_qApery_partialFraction_literal_false`).
* Identity 2.6 (and Equation (1.1)): `id_qApery_partialFraction` (intermediate proof-text note:
  `id_qApery_partialFraction_proof_omission_false`).
* Identity 2.7: `id_qApery_partialFraction_zero`.
* Identity 2.15: `id_qHarmonic_qBinomial_zero`.
* Identity 2.16 (repaired): `id_qHarmonic_qBinomial_qApery_sum` (counterexample:
  `id_qHarmonic_qBinomial_qApery_sum_literal_false`).

## Formalization Notes

See `README.md#formalization-notes` for details of the missing $\binom{n + j}{j}_q^2$ factor
in Identity 2.5 (and Equation (1.2)), the missing $[j]_q$ factor in Identity 2.16, and the
intermediate proof-step omission in Identity 2.6.
-/

public section

namespace Papers.arxiv_2301_13747

open Finset
open scoped Polynomial

section Identity24

/-- **Identity 2.4 (Part 1)**: Specialization of Corollary 2.3 at $Q(x) = 1$,
$\frac{(q; q)_n^2}{(x; q)_{n+1}^2} = \sum_{j=0}^n \binom{n}{j}_q^2 q^{j(j+1)}
\left(\frac{1}{(1 - x q^j)^2} + \frac{2}{1 - x q^j}
\frac{\mathcal{H}_j(q) - q \mathcal{H}_{n-j}(q^{-1})}{1 - q}\right)$. -/
theorem id_qPochhammerSq_div {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1)
    {x : K} (hx : ∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) :
    TauCeti.qPochhammer q q n ^ 2 / TauCeti.qPochhammer x q (n + 1) ^ 2 =
      ∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ 2 * q ^ (j * (j + 1)) *
          (1 / (1 - x * q ^ j) ^ 2 +
            2 / (1 - x * q ^ j) *
              ((Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹) /
                (1 - q))) := by
  have hdeg : (1 : K[X]).degree < ((2 * (n + 1) : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_one, ← Nat.cast_zero]
    exact Nat.cast_lt.mpr (by omega)
  have hcor := cor_qBinomialDoublePolePartialFraction hq0 hq1 hqk hdeg hx
  simpa only [Polynomial.eval_one, mul_one, Polynomial.derivative_one, Polynomial.eval_zero,
    mul_zero, zero_div, sub_zero] using hcor

/-- **Identity 2.4 (Part 2)**: Specialization of Identity 2.4 at $x = 0$,
$(q; q)_n^2 = \sum_{j=0}^n \binom{n}{j}_q^2 q^{j(j+1)}
\left(1 + 2\frac{\mathcal{H}_j(q) - q \mathcal{H}_{n-j}(q^{-1})}{1 - q}\right)$. -/
theorem id_qPochhammerSq_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) :
    TauCeti.qPochhammer q q n ^ 2 =
      ∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ 2 * q ^ (j * (j + 1)) *
          (1 + 2 * ((Harmonic.qHarmonic j q -
            q * Harmonic.qHarmonic (n - j) q⁻¹) / (1 - q))) := by
  have hx0 : ∀ j ∈ Icc 0 n, 1 - (0 : K) * q ^ j ≠ 0 := by
    intro _ _
    simp
  have hmain := id_qPochhammerSq_div hq0 hq1 hqk hx0
  simpa only [TauCeti.qPochhammer_zero_left, one_pow, div_one, zero_mul, sub_zero] using hmain

end Identity24

section Identity25

private lemma pow_ne_one_of_Icc_le {K : Type*} [Field K] {q : K} {m n : ℕ} (hmn : m ≤ n)
    (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) : ∀ k ∈ Icc 1 m, q ^ k ≠ 1 :=
  fun k hk ↦ hqk k (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, le_trans (mem_Icc.mp hk).2 hmn⟩)

private lemma qInt_eq_neg_sub_div {K : Type*} [Field K] {q : K} (hq1 : q ≠ 1) (j : ℕ) :
    (q ^ j - 1) / (1 - q) = -QAnalogue.qInt q j := by
  rw [QCalculus.qInt_eq_one_sub_pow_div hq1, ← neg_div, neg_sub]

/-- Auxiliary numerator polynomial $R_{q, n}(X) = (1 - X) \prod_{k=1}^n (X - q^k)^2 \in R[X]$
constructed in the proofs of Identity 2.5 (`main.tex:232`) and Identity 2.16 (`main.tex:349`). -/
noncomputable def polyShiftedRootSq {R : Type*} [CommRing R] (q : R) (n : ℕ) : R[X] :=
  (1 - Polynomial.X) * ∏ k ∈ Icc 1 n, (Polynomial.X - Polynomial.C (q ^ k)) ^ 2

/-- Unfolding equation for `polyShiftedRootSq`. -/
lemma polyShiftedRootSq_def {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    polyShiftedRootSq q n =
      (1 - Polynomial.X) * ∏ k ∈ Icc 1 n, (Polynomial.X - Polynomial.C (q ^ k)) ^ 2 := by
  rfl

/-- At $n = 0$, $R_{q, 0}(X) = 1 - X$ in $R[X]$. -/
@[simp, grind =]
lemma polyShiftedRootSq_zero {R : Type*} [CommRing R] (q : R) :
    polyShiftedRootSq q 0 = 1 - Polynomial.X := by
  simp [polyShiftedRootSq_def]

/-- Factorization $R_{q, n}(X) = (1 - X) M_{q, q, n}(X)^2$ in $R[X]$ via
`Harmonic.polyShiftedRootProd`. -/
lemma polyShiftedRootSq_eq_mul_sq {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    polyShiftedRootSq q n = (1 - Polynomial.X) * Harmonic.polyShiftedRootProd q q n ^ 2 := by
  rw [polyShiftedRootSq_def]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (Nat.succ_pos n), ih, Harmonic.polyShiftedRootProd_succ,
      pow_succ' q n, mul_pow]

private lemma neg_polyShiftedRootSq_eq {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    -polyShiftedRootSq q n =
      (Polynomial.X - Polynomial.C 1) * Harmonic.polyShiftedRootProd q q n ^ 2 := by
  rw [polyShiftedRootSq_eq_mul_sq, map_one]
  ring

private lemma monic_neg_polyShiftedRootSq {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (-polyShiftedRootSq q n).Monic := by
  rw [neg_polyShiftedRootSq_eq]
  exact (Polynomial.monic_X_sub_C (1 : R)).mul
    ((Harmonic.monic_polyShiftedRootProd q q n).pow 2)

/-- Over a nontrivial commutative ring `R`, $R_{q, n}(X)$ has exact degree $2n + 1$ in
`WithBot ℕ`. -/
@[simp, grind =]
theorem degree_polyShiftedRootSq {R : Type*} [CommRing R] [Nontrivial R] (q : R) (n : ℕ) :
    (polyShiftedRootSq q n).degree = ((2 * n + 1 : ℕ) : WithBot ℕ) := by
  rw [← Polynomial.degree_neg, neg_polyShiftedRootSq_eq,
    ((Harmonic.monic_polyShiftedRootProd q q n).pow 2).degree_mul, Polynomial.degree_X_sub_C, sq,
    (Harmonic.monic_polyShiftedRootProd q q n).degree_mul, Harmonic.degree_polyShiftedRootProd,
    ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add]
  congr 1
  omega

/-- Over any commutative ring `R`, the leading coefficient of $R_{q, n}(X)$ is `-1`. -/
@[simp, grind =]
theorem leadingCoeff_polyShiftedRootSq {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (polyShiftedRootSq q n).leadingCoeff = -1 := by
  have h : (-polyShiftedRootSq q n).leadingCoeff = 1 :=
    (monic_neg_polyShiftedRootSq q n).leadingCoeff
  rw [Polynomial.leadingCoeff_neg] at h
  exact neg_eq_iff_eq_neg.mp h

/-- Evaluation of $R_{q, n}(X) = (1 - X)\prod_{k=1}^n (X - q^k)^2$ at $x \neq 0$ over a field `K`:
$R_{q, n}(x) = (1 - x) x^{2 n} (q / x; q)_n^2$ (`main.tex:233`). -/
theorem eval_polyShiftedRootSq_of_ne_zero {K : Type*} [Field K] (q : K) {x : K} (hx : x ≠ 0)
    (n : ℕ) :
    (polyShiftedRootSq q n).eval x =
      (1 - x) * x ^ (2 * n) * TauCeti.qPochhammer (q / x) q n ^ 2 := by
  rw [polyShiftedRootSq_eq_mul_sq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_pow, Harmonic.eval_polyShiftedRootProd_of_ne_zero q q hx n,
    mul_pow, ← pow_mul, mul_comm n 2]
  ring

/-- Evaluation of $R_{q, n}(q^{-j})$ in the proof of Identity 2.5 (`main.tex:236`):
$R_{q, n}(q^{-j}) = (q^{j(2 n + 1)})^{-1} (q^j - 1) (q; q)_n^2 \binom{n + j}{j}_q^2$. -/
theorem eval_polyShiftedRootSq_inv_pow {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) {n j : ℕ}
    (hqk : ∀ k ∈ Icc 1 (n + j), q ^ k ≠ 1) :
    (polyShiftedRootSq q n).eval ((q ^ j)⁻¹) =
      (q ^ (j * (2 * n + 1)))⁻¹ * (q ^ j - 1) *
        TauCeti.qPochhammer q q n ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 := by
  have hqj_poch : TauCeti.qPochhammer q q j ≠ 0 :=
    Harmonic.qPochhammer_self_ne_zero_of_pow_ne_one (Nat.le_add_left j n) hqk
  have hM : (Harmonic.polyShiftedRootProd q q n).eval ((q ^ j)⁻¹) =
      (q ^ (j * n))⁻¹ * (QAnalogue.qBinom q (n + j) j * TauCeti.qPochhammer q q n) := by
    rw [Harmonic.eval_polyShiftedRootProd_inv_pow q hq0 n j, ← pow_succ',
      Harmonic.qPochhammer_pow_succ_eq n hqj_poch]
  have h1x : 1 - (q ^ j)⁻¹ = (q ^ j)⁻¹ * (q ^ j - 1) := by field_simp [pow_ne_zero j hq0]
  have hexp : j * (2 * n + 1) = j + (j * n) * 2 := by ring
  rw [polyShiftedRootSq_eq_mul_sq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_pow, hM, h1x, mul_pow, inv_pow (q ^ (j * n)) 2,
    ← pow_mul, hexp, pow_add q j (j * n * 2), mul_inv]
  ring

/-- Evaluation of $R'_{q, n}(q^{-j})$ in the proof of Identity 2.5 (`main.tex:240`):
$R'_{q, n}(q^{-j}) = (q^{2 n j})^{-1} (q; q)_n^2 \binom{n + j}{j}_q^2
(-1 - 2 [j]_q (\mathcal{H}_{n + j}(q) - \mathcal{H}_j(q)))$. -/
theorem eval_derivative_polyShiftedRootSq_inv_pow {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) {n j : ℕ} (hqk : ∀ k ∈ Icc 1 (n + j), q ^ k ≠ 1) :
    (Polynomial.derivative (polyShiftedRootSq q n)).eval ((q ^ j)⁻¹) =
      (q ^ (2 * n * j))⁻¹ * TauCeti.qPochhammer q q n ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
        (-1 - 2 * QAnalogue.qInt q j *
          (Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q)) := by
  set M := Harmonic.polyShiftedRootProd q q n
  have hderiv :
      Polynomial.derivative (polyShiftedRootSq q n) =
        -(M ^ 2) + 2 * (1 - Polynomial.X) * M * Polynomial.derivative M := by
    rw [polyShiftedRootSq_eq_mul_sq, sq, Polynomial.derivative_mul, Polynomial.derivative_mul]
    have hd1 : Polynomial.derivative (1 - Polynomial.X : K[X]) = -1 := by simp
    rw [hd1]; ring
  have hnz : ∀ k ∈ range n, (q ^ j)⁻¹ - q * q ^ k ≠ 0 := by
    intro k hk h; rw [mem_range] at hk
    have heq : (q ^ j)⁻¹ = q ^ (k + 1) := by rw [pow_succ']; exact sub_eq_zero.mp h
    have h1 : q ^ (k + 1 + j) = 1 := by rw [pow_add, ← heq, inv_mul_cancel₀ (pow_ne_zero j hq0)]
    exact hqk (k + 1 + j) (mem_Icc.mpr ⟨by omega, by omega⟩) h1
  have hsum :
      (∑ k ∈ range n, 1 / ((q ^ j)⁻¹ - q * q ^ k)) =
        q ^ j * ((Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q) / (1 - q)) := by
    rw [Harmonic.qHarmonic_add_sub_div_one_sub hq1 n j, mul_sum]
    refine sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_range] at hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ heq; omega
    · intro r hr; rw [mem_Icc] at hr; exact ⟨r - 1, mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [mem_range] at hk
      have hden : (q ^ j)⁻¹ - q * q ^ k = (q ^ j)⁻¹ * (1 - q ^ (k + 1 + j)) := by
        field_simp [pow_ne_zero j hq0]; congr 1; rw [pow_add q (k + 1) j, pow_succ q k]; ring
      rw [hden, one_div, mul_inv, inv_inv, mul_one_div, div_eq_mul_inv]
  have hqj_poch : TauCeti.qPochhammer q q j ≠ 0 :=
    Harmonic.qPochhammer_self_ne_zero_of_pow_ne_one (Nat.le_add_left j n) hqk
  have hM_sq :
      (M.eval ((q ^ j)⁻¹)) ^ 2 =
        (q ^ (2 * n * j))⁻¹ * TauCeti.qPochhammer q q n ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 := by
    rw [Harmonic.eval_polyShiftedRootProd_inv_pow q hq0 n j, ← pow_succ',
      Harmonic.qPochhammer_pow_succ_eq n hqj_poch, mul_pow, ← inv_pow, ← pow_mul,
      show j * n * 2 = 2 * n * j by ring]
    ring
  have hcoeff :
      2 * (1 - (q ^ j)⁻¹) * q ^ j *
          ((Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q) / (1 - q)) =
        -2 * QAnalogue.qInt q j *
          (Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q) := by
    have hmul : (1 - (q ^ j)⁻¹) * q ^ j = -(1 - q ^ j) := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ (pow_ne_zero j hq0)]; ring
    rw [QCalculus.qInt_eq_one_sub_pow_div hq1 j]
    calc
      2 * (1 - (q ^ j)⁻¹) * q ^ j *
          ((Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q) / (1 - q))
          = 2 * ((1 - (q ^ j)⁻¹) * q ^ j) *
              ((Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q) / (1 - q)) := by ring
      _ = -2 * ((1 - q ^ j) / (1 - q)) *
            (Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q) := by
          rw [hmul]; field_simp [sub_ne_zero.mpr hq1.symm]
  rw [hderiv, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Harmonic.eval_derivative_polyShiftedRootProd hnz, hsum]
  calc
    -(M.eval ((q ^ j)⁻¹)) ^ 2 +
        2 * (1 - (q ^ j)⁻¹) * M.eval ((q ^ j)⁻¹) *
          (M.eval ((q ^ j)⁻¹) *
            (q ^ j * ((Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q) / (1 - q))))
        = (M.eval ((q ^ j)⁻¹)) ^ 2 *
            (-1 + 2 * (1 - (q ^ j)⁻¹) * q ^ j *
              ((Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q) / (1 - q))) := by ring
    _ = (M.eval ((q ^ j)⁻¹)) ^ 2 *
          (-1 - 2 * QAnalogue.qInt q j *
            (Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q)) := by
        rw [hcoeff]; ring
    _ = (q ^ (2 * n * j))⁻¹ * TauCeti.qPochhammer q q n ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
          (-1 - 2 * QAnalogue.qInt q j *
            (Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q)) := by rw [hM_sq]

/-- General polynomial form of **Identity 2.5** valid for all $x$ with $1 - x q^j \neq 0$,
evaluating `polyShiftedRootSq q n` at $x$ without dividing by $x$. -/
theorem id_polyShiftedRootSq_partialFraction {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqk : ∀ k ∈ Icc 1 (2 * n), q ^ k ≠ 1)
    {x : K} (hx : ∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) :
    (polyShiftedRootSq q n).eval x / TauCeti.qPochhammer x q (n + 1) ^ 2 =
      1 / (1 - x) +
        ∑ j ∈ Icc 1 n,
          QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
            q ^ ((j : ℤ) * ((j : ℤ) - 2 * (n : ℤ))) *
            ((q ^ j - 1) / (1 - x * q ^ j) ^ 2 +
              (1 - 4 * QAnalogue.qInt q j * Harmonic.qHarmonic j q +
                2 * QAnalogue.qInt q j * Harmonic.qHarmonic (n + j) q +
                2 * q * QAnalogue.qInt q j * Harmonic.qHarmonic (n - j) q⁻¹) /
                (1 - x * q ^ j)) := by
  let Q : K[X] := polyShiftedRootSq q n
  have hdeg : Q.degree < ((2 * (n + 1) : ℕ) : WithBot ℕ) := by
    rw [degree_polyShiftedRootSq]
    exact Nat.cast_lt.mpr (by omega)
  have hqk_n := pow_ne_one_of_Icc_le (by omega : n ≤ 2 * n) hqk
  have hqn_ne : TauCeti.qPochhammer q q n ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Harmonic.qPochhammer_self_ne_zero_of_pow_ne_one le_rfl hqk_n)
  have hcor := cor_qBinomialDoublePolePartialFraction hq0 hq1 hqk_n hdeg hx
  have hIcc_split : Icc 0 n = insert 0 (Icc 1 n) := by
    ext j; simp only [mem_Icc, zero_le, true_and, mem_insert]; omega
  have h0_notin : (0 : ℕ) ∉ Icc 1 n := by simp
  have hzero_term :
      QAnalogue.qBinom q n 0 ^ 2 * q ^ (0 * (0 + 1)) *
        (Q.eval ((q ^ 0)⁻¹) / (1 - x * q ^ 0) ^ 2 -
          (q ^ 0)⁻¹ * (Polynomial.derivative Q).eval ((q ^ 0)⁻¹) / (1 - x * q ^ 0) +
          2 * Q.eval ((q ^ 0)⁻¹) / (1 - x * q ^ 0) *
            ((Harmonic.qHarmonic 0 q - q * Harmonic.qHarmonic (n - 0) q⁻¹) / (1 - q))) =
        TauCeti.qPochhammer q q n ^ 2 * (1 / (1 - x)) := by
    have hqk0 := pow_ne_one_of_Icc_le (by omega : n + 0 ≤ 2 * n) hqk
    have hQ0 := eval_polyShiftedRootSq_inv_pow hq0 hqk0
    have hdQ0 := eval_derivative_polyShiftedRootSq_inv_pow hq0 hq1 hqk0
    simp only [pow_zero, inv_one, mul_zero, sub_self, mul_one, zero_mul,
      QAnalogue.qBinom_zero_right, QAnalogue.qInt_zero, one_pow, one_mul, add_zero,
      sub_zero] at hQ0 hdQ0 ⊢
    change Q.eval 1 = 0 at hQ0
    change (Polynomial.derivative Q).eval 1 = TauCeti.qPochhammer q q n ^ 2 * (-1) at hdQ0
    rw [hQ0, hdQ0]
    ring
  have hsum_terms :
      (∑ j ∈ Icc 1 n,
        QAnalogue.qBinom q n j ^ 2 * q ^ (j * (j + 1)) *
          (Q.eval ((q ^ j)⁻¹) / (1 - x * q ^ j) ^ 2 -
            (q ^ j)⁻¹ * (Polynomial.derivative Q).eval ((q ^ j)⁻¹) / (1 - x * q ^ j) +
            2 * Q.eval ((q ^ j)⁻¹) / (1 - x * q ^ j) *
              ((Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹) / (1 - q)))) =
        TauCeti.qPochhammer q q n ^ 2 *
          ∑ j ∈ Icc 1 n,
            QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
              q ^ ((j : ℤ) * ((j : ℤ) - 2 * (n : ℤ))) *
              ((q ^ j - 1) / (1 - x * q ^ j) ^ 2 +
                (1 - 4 * QAnalogue.qInt q j * Harmonic.qHarmonic j q +
                  2 * QAnalogue.qInt q j * Harmonic.qHarmonic (n + j) q +
                  2 * q * QAnalogue.qInt q j * Harmonic.qHarmonic (n - j) q⁻¹) /
                  (1 - x * q ^ j)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    have hqknj := pow_ne_one_of_Icc_le (by omega : n + j ≤ 2 * n) hqk
    have hQj := eval_polyShiftedRootSq_inv_pow hq0 hqknj
    have hdQj := eval_derivative_polyShiftedRootSq_inv_pow hq0 hq1 hqknj
    have hzpow :
        q ^ (j * (j + 1)) * (q ^ (j * (2 * n + 1)))⁻¹ =
          q ^ ((j : ℤ) * ((j : ℤ) - 2 * (n : ℤ))) := by
      have hexp :
          ((j : ℤ) * ((j : ℤ) - 2 * (n : ℤ))) =
            ((j * (j + 1) : ℕ) : ℤ) - ((j * (2 * n + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hexp, zpow_sub₀ hq0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    have hpow2 : (q ^ j)⁻¹ * (q ^ (2 * n * j))⁻¹ = (q ^ (j * (2 * n + 1)))⁻¹ := by
      rw [← mul_inv, ← pow_add, show j + 2 * n * j = j * (2 * n + 1) by ring]
    have hqint := qInt_eq_neg_sub_div hq1 j
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    have hxq : 1 - x * q ^ j ≠ 0 := hx j (mem_Icc.mpr ⟨by omega, hjn⟩)
    change Q.eval ((q ^ j)⁻¹) = _ at hQj
    change (Polynomial.derivative Q).eval ((q ^ j)⁻¹) = _ at hdQj
    rw [hQj, hdQj]
    have hqdiff : q ^ j - 1 = -((1 - q) * QAnalogue.qInt q j) := by
      rw [QAnalogue.one_sub_mul_qInt]
      ring
    calc
      QAnalogue.qBinom q n j ^ 2 * q ^ (j * (j + 1)) *
          ((q ^ (j * (2 * n + 1)))⁻¹ * (q ^ j - 1) * TauCeti.qPochhammer q q n ^ 2 *
              QAnalogue.qBinom q (n + j) j ^ 2 / (1 - x * q ^ j) ^ 2 -
            (q ^ j)⁻¹ *
                ((q ^ (2 * n * j))⁻¹ * TauCeti.qPochhammer q q n ^ 2 *
                  QAnalogue.qBinom q (n + j) j ^ 2 *
                  (-1 - 2 * QAnalogue.qInt q j *
                    (Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q))) /
                (1 - x * q ^ j) +
            2 * ((q ^ (j * (2 * n + 1)))⁻¹ * (q ^ j - 1) * TauCeti.qPochhammer q q n ^ 2 *
                QAnalogue.qBinom q (n + j) j ^ 2) / (1 - x * q ^ j) *
              ((Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹) / (1 - q)))
        = TauCeti.qPochhammer q q n ^ 2 *
            (QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
              (q ^ (j * (j + 1)) * (q ^ (j * (2 * n + 1)))⁻¹) *
              ((q ^ j - 1) / (1 - x * q ^ j) ^ 2 +
                (1 + 2 * QAnalogue.qInt q j *
                    (Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q) +
                  2 * ((q ^ j - 1) / (1 - q)) *
                    (Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹)) /
                  (1 - x * q ^ j))) := by
            rw [hqdiff]
            generalize QAnalogue.qBinom q n j = b1
            generalize QAnalogue.qBinom q (n + j) j = b2
            generalize TauCeti.qPochhammer q q n = qp
            generalize QAnalogue.qInt q j = qi
            generalize Harmonic.qHarmonic j q = hjq
            generalize Harmonic.qHarmonic (n + j) q = hnjq
            generalize Harmonic.qHarmonic (n - j) q⁻¹ = hinv
            have hmul : (q ^ j)⁻¹ * (q ^ (2 * n * j))⁻¹ = (q ^ (j * (2 * n + 1)))⁻¹ := hpow2
            calc
              b1 ^ 2 * q ^ (j * (j + 1)) *
                  ((q ^ (j * (2 * n + 1)))⁻¹ * -((1 - q) * qi) * qp ^ 2 * b2 ^ 2 /
                      (1 - x * q ^ j) ^ 2 -
                    (q ^ j)⁻¹ * ((q ^ (2 * n * j))⁻¹ * qp ^ 2 * b2 ^ 2 *
                        (-1 - 2 * qi * (hnjq - hjq))) / (1 - x * q ^ j) +
                    2 * ((q ^ (j * (2 * n + 1)))⁻¹ * -((1 - q) * qi) * qp ^ 2 * b2 ^ 2) /
                        (1 - x * q ^ j) * ((hjq - q * hinv) / (1 - q)))
                = b1 ^ 2 * q ^ (j * (j + 1)) *
                    ((q ^ (j * (2 * n + 1)))⁻¹ * -((1 - q) * qi) * qp ^ 2 * b2 ^ 2 /
                        (1 - x * q ^ j) ^ 2 -
                      ((q ^ j)⁻¹ * (q ^ (2 * n * j))⁻¹) * qp ^ 2 * b2 ^ 2 *
                          (-1 - 2 * qi * (hnjq - hjq)) / (1 - x * q ^ j) +
                      2 * ((q ^ (j * (2 * n + 1)))⁻¹ * -((1 - q) * qi) * qp ^ 2 * b2 ^ 2) /
                          (1 - x * q ^ j) * ((hjq - q * hinv) / (1 - q))) := by ring
              _ = qp ^ 2 * (b1 ^ 2 * b2 ^ 2 * (q ^ (j * (j + 1)) * (q ^ (j * (2 * n + 1)))⁻¹) *
                    (-((1 - q) * qi) / (1 - x * q ^ j) ^ 2 +
                      (1 + 2 * qi * (hnjq - hjq) +
                        2 * (-((1 - q) * qi) / (1 - q)) * (hjq - q * hinv)) /
                        (1 - x * q ^ j))) := by
                  rw [hmul]; field_simp [h1q, hxq]; ring
      _ = TauCeti.qPochhammer q q n ^ 2 *
            (QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
              q ^ ((j : ℤ) * ((j : ℤ) - 2 * (n : ℤ))) *
              ((q ^ j - 1) / (1 - x * q ^ j) ^ 2 +
                (1 - 4 * QAnalogue.qInt q j * Harmonic.qHarmonic j q +
                  2 * QAnalogue.qInt q j * Harmonic.qHarmonic (n + j) q +
                  2 * q * QAnalogue.qInt q j * Harmonic.qHarmonic (n - j) q⁻¹) /
                  (1 - x * q ^ j))) := by
            rw [hzpow, hqint]; ring
  rw [hIcc_split, sum_insert h0_notin, hzero_term, hsum_terms, ← mul_add] at hcor
  apply mul_left_cancel₀ hqn_ne
  calc
    TauCeti.qPochhammer q q n ^ 2 *
        (Q.eval x / TauCeti.qPochhammer x q (n + 1) ^ 2)
      = TauCeti.qPochhammer q q n ^ 2 * Q.eval x / TauCeti.qPochhammer x q (n + 1) ^ 2 := by
        ring
    _ = TauCeti.qPochhammer q q n ^ 2 *
          (1 / (1 - x) +
            ∑ j ∈ Icc 1 n,
              QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
                q ^ ((j : ℤ) * ((j : ℤ) - 2 * (n : ℤ))) *
                ((q ^ j - 1) / (1 - x * q ^ j) ^ 2 +
                  (1 - 4 * QAnalogue.qInt q j * Harmonic.qHarmonic j q +
                    2 * QAnalogue.qInt q j * Harmonic.qHarmonic (n + j) q +
                    2 * q * QAnalogue.qInt q j * Harmonic.qHarmonic (n - j) q⁻¹) /
                    (1 - x * q ^ j))) := hcor

/-- **Identity 2.5 (Zheng's $q$-Apéry identity, Equation (1.2), repaired)**:
For $x \neq 0$, $1 - x q^j \neq 0$ ($0 \le j \le n$), $q \neq 0, 1$, and $q^k \neq 1$
($1 \le k \le 2n$),
$\frac{x^{2n} (q / x; q)_n^2}{(1 - x) (x q; q)_n^2} = \frac{1}{1 - x} +
\sum_{j=1}^n \binom{n}{j}_q^2 \binom{n+j}{j}_q^2 q^{j(j - 2n)} \left(\cdots\right)$,
including the missing factor $\binom{n + j}{j}_q^2$ omitted in Equation (1.2) and Identity 2.5
of the preprint (present in the proof lines 236–240). -/
theorem id_zheng_qApery_partialFraction {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqk : ∀ k ∈ Icc 1 (2 * n), q ^ k ≠ 1)
    {x : K} (hx0 : x ≠ 0) (hx : ∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) :
    x ^ (2 * n) * TauCeti.qPochhammer (q / x) q n ^ 2 /
        ((1 - x) * TauCeti.qPochhammer (x * q) q n ^ 2) =
      1 / (1 - x) +
        ∑ j ∈ Icc 1 n,
          QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
            q ^ ((j : ℤ) * ((j : ℤ) - 2 * (n : ℤ))) *
            ((q ^ j - 1) / (1 - x * q ^ j) ^ 2 +
              (1 - 4 * QAnalogue.qInt q j * Harmonic.qHarmonic j q +
                2 * QAnalogue.qInt q j * Harmonic.qHarmonic (n + j) q +
                2 * q * QAnalogue.qInt q j * Harmonic.qHarmonic (n - j) q⁻¹) /
                (1 - x * q ^ j)) := by
  have hgen := id_polyShiftedRootSq_partialFraction hq0 hq1 hqk hx
  have h1x : 1 - x ≠ 0 := by simpa using hx 0 (mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩)
  have hlhs :
      (polyShiftedRootSq q n).eval x / TauCeti.qPochhammer x q (n + 1) ^ 2 =
        x ^ (2 * n) * TauCeti.qPochhammer (q / x) q n ^ 2 /
          ((1 - x) * TauCeti.qPochhammer (x * q) q n ^ 2) := by
    rw [eval_polyShiftedRootSq_of_ne_zero q hx0 n,
      TauCeti.qPochhammer_succ_left, mul_pow]
    field_simp [h1x]
  rwa [← hlhs]

/-- **Counterexample to literal Equation (1.2) and Identity 2.5**:
Without the $\binom{n + j}{j}_q^2$ factor omitted on lines 141 and 225 of the preprint,
the identity fails in $\mathbb{Q}$ at $n = 1$, $q = 2$, $x = 3$ (LHS $= -1/50$, RHS $= -67/150$).
-/
theorem id_zheng_qApery_partialFraction_literal_false :
    ∃ (n : ℕ) (q x : ℚ),
      1 ≤ n ∧ q ≠ 0 ∧ q ≠ 1 ∧ (∀ k ∈ Icc 1 (2 * n), q ^ k ≠ 1) ∧
      x ≠ 0 ∧ (∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) ∧
      x ^ (2 * n) * TauCeti.qPochhammer (q / x) q n ^ 2 /
          ((1 - x) * TauCeti.qPochhammer (x * q) q n ^ 2) ≠
        1 / (1 - x) +
          ∑ j ∈ Icc 1 n,
            QAnalogue.qBinom q n j ^ 2 *
              q ^ ((j : ℤ) * ((j : ℤ) - 2 * (n : ℤ))) *
              ((q ^ j - 1) / (1 - x * q ^ j) ^ 2 +
                (1 - 4 * QAnalogue.qInt q j * Harmonic.qHarmonic j q +
                  2 * QAnalogue.qInt q j * Harmonic.qHarmonic (n + j) q +
                  2 * q * QAnalogue.qInt q j * Harmonic.qHarmonic (n - j) q⁻¹) /
                  (1 - x * q ^ j)) := by
  refine ⟨1, 2, 3, le_rfl, by norm_num, by norm_num, ?_, by norm_num, ?_, ?_⟩
  · intro k hk
    rw [mem_Icc] at hk
    rcases hk with ⟨hk1, hk2⟩
    have : k ≤ 2 := by omega
    interval_cases k <;> norm_num
  · intro j hj
    rw [mem_Icc] at hj
    have : j ≤ 1 := by omega
    interval_cases j <;> norm_num
  · rw [show (Icc 1 1 : Finset ℕ) = {1} by decide, Finset.sum_singleton]
    norm_num [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero, Harmonic.qHarmonic_def,
      show (Icc 1 2 : Finset ℕ) = {1, 2} by decide,
      QAnalogue.qInt_succ, QAnalogue.qInt_zero, QAnalogue.qBinom_self]

end Identity25

section Identity26And27

private lemma two_mul_choose_succ_add_mul (n j : ℕ) :
    2 * ((n + 1).choose 2 + n * j) = n * (n + 2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hch : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, add_comm]
    rw [hch]
    nlinarith

/-- Evaluation of $Q(X) = (X q^{-n}; q)_n^2$ at $X = q^{-j}$ in the proof of Identity 2.6
(`main.tex:251`, including the $(q; q)_n^2$ factor):
$Q(q^{-j}) = (q^{n(n + 2j + 1)})^{-1} (q; q)_n^2 \binom{n + j}{j}_q^2$. -/
theorem eval_polyQPochhammerLinear_sq_inv_pow {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    {n j : ℕ} (hqk : ∀ k ∈ Icc 1 (n + j), q ^ k ≠ 1) :
    (Harmonic.polyQPochhammerLinear ((q ^ n)⁻¹) q n ^ 2).eval ((q ^ j)⁻¹) =
      (q ^ (n * (n + 2 * j + 1)))⁻¹ *
        TauCeti.qPochhammer q q n ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 := by
  have hsign : ((-1 : K) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  rw [Polynomial.eval_pow, Harmonic.eval_polyQPochhammerLinear, ← mul_inv, ← pow_add,
    Harmonic.qPochhammer_inv_pow_add_eq hq0 hqk]
  calc
    ((-1 : K) ^ n * (q ^ ((n + 1).choose 2 + n * j))⁻¹ *
        TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n + j) j) ^ 2
        = ((-1 : K) ^ n) ^ 2 * ((q ^ ((n + 1).choose 2 + n * j))⁻¹) ^ 2 *
            TauCeti.qPochhammer q q n ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 := by ring
    _ = (q ^ (n * (n + 2 * j + 1)))⁻¹ *
          TauCeti.qPochhammer q q n ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 := by
        rw [hsign, one_mul, inv_pow (q ^ ((n + 1).choose 2 + n * j)) 2, ← pow_mul,
          mul_comm _ 2, two_mul_choose_succ_add_mul]

/-- Evaluation of $Q'(q^{-j})$ for $Q(X) = (X q^{-n}; q)_n^2$ in the proof of Identity 2.6
(`main.tex:253`, including the $(q; q)_n^2$ factor):
$Q'(q^{-j}) = 2 ((q^{n(n + 2j + 1)})^{-1} q^j) (q; q)_n^2 \binom{n + j}{j}_q^2
\frac{\mathcal{H}_{n + j}(q) - \mathcal{H}_j(q)}{1 - q}$. -/
theorem eval_derivative_polyQPochhammerLinear_sq_inv_pow {K : Type*} [Field K] {q : K}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) {n j : ℕ} (hqk : ∀ k ∈ Icc 1 (n + j), q ^ k ≠ 1) :
    (Polynomial.derivative (Harmonic.polyQPochhammerLinear ((q ^ n)⁻¹) q n ^ 2)).eval ((q ^ j)⁻¹) =
      2 * ((q ^ (n * (n + 2 * j + 1)))⁻¹ * q ^ j) *
        TauCeti.qPochhammer q q n ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
        ((Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q) / (1 - q)) := by
  set Q₁ := Harmonic.polyQPochhammerLinear ((q ^ n)⁻¹) q n
  have hderiv_sq : Polynomial.derivative (Q₁ ^ 2) = 2 * Q₁ * Polynomial.derivative Q₁ := by
    rw [sq, Polynomial.derivative_mul]; ring
  have hnz : ∀ k ∈ range n, (q ^ n)⁻¹ * (q ^ j)⁻¹ * q ^ k ≠ 1 := by
    intro k hk h; rw [mem_range] at hk
    have hpow : q ^ (n + j) = q ^ k * q ^ (n + j - k) := by
      rw [← pow_add, show k + (n + j - k) = n + j by omega]
    rw [← mul_inv, ← pow_add, hpow, mul_inv, mul_right_comm,
      inv_mul_cancel₀ (pow_ne_zero k hq0), one_mul] at h
    exact hqk (n + j - k) (mem_Icc.mpr ⟨by omega, by omega⟩) (inv_eq_one.mp h)
  have hsum :
      -(∑ k ∈ range n, (q ^ n)⁻¹ * q ^ k / (1 - (q ^ n)⁻¹ * (q ^ j)⁻¹ * q ^ k)) =
        q ^ j * ((Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q) / (1 - q)) := by
    rw [Harmonic.qHarmonic_add_sub_div_one_sub hq1 n j, mul_sum, ← sum_neg_distrib]
    refine sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_range] at hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ _; rw [mem_range] at hk₁ hk₂; omega
    · intro s hs; rw [mem_Icc] at hs; exact ⟨n - s, mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [mem_range] at hk
      set s := n - k
      have hqn_eq : q ^ n = q ^ k * q ^ s := by rw [← pow_add, show k + s = n by omega]
      have hnum : (q ^ n)⁻¹ * q ^ k = (q ^ s)⁻¹ := by
        rw [hqn_eq, mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero k hq0), one_mul]
      have hden_term : (q ^ n)⁻¹ * (q ^ j)⁻¹ * q ^ k = (q ^ (s + j))⁻¹ := by
        rw [mul_right_comm, hnum, ← mul_inv, ← pow_add]
      have hsub1 : 1 - q ^ (s + j) ≠ 0 :=
        sub_ne_zero.mpr (hqk (s + j) (mem_Icc.mpr ⟨by omega, by omega⟩)).symm
      have hsub2 : 1 - (q ^ (s + j))⁻¹ ≠ 0 := fun h ↦
        hqk (s + j) (mem_Icc.mpr ⟨by omega, by omega⟩) (inv_eq_one.mp (sub_eq_zero.mp h).symm)
      rw [hnum, hden_term, pow_add]
      field_simp [pow_ne_zero s hq0, pow_ne_zero j hq0, hsub1, hsub2]
      rw [← div_neg, neg_sub]
  have hQ_eval := eval_polyQPochhammerLinear_sq_inv_pow hq0 hqk
  rw [Polynomial.eval_pow] at hQ_eval
  have hQ₁_eval : Q₁.eval ((q ^ j)⁻¹) = TauCeti.qPochhammer ((q ^ n)⁻¹ * (q ^ j)⁻¹) q n :=
    Harmonic.eval_polyQPochhammerLinear ((q ^ n)⁻¹) q ((q ^ j)⁻¹) n
  rw [hderiv_sq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Harmonic.eval_derivative_polyQPochhammerLinear hnz, ← hQ₁_eval]
  calc
    2 * Q₁.eval ((q ^ j)⁻¹) *
        (-Q₁.eval ((q ^ j)⁻¹) *
          ∑ k ∈ range n, (q ^ n)⁻¹ * q ^ k / (1 - (q ^ n)⁻¹ * (q ^ j)⁻¹ * q ^ k))
        = 2 * (Q₁.eval ((q ^ j)⁻¹)) ^ 2 *
            (-(∑ k ∈ range n, (q ^ n)⁻¹ * q ^ k / (1 - (q ^ n)⁻¹ * (q ^ j)⁻¹ * q ^ k))) := by ring
    _ = 2 * ((q ^ (n * (n + 2 * j + 1)))⁻¹ * q ^ j) *
          TauCeti.qPochhammer q q n ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
          ((Harmonic.qHarmonic (n + j) q - Harmonic.qHarmonic j q) / (1 - q)) := by
        rw [hQ_eval, hsum]; ring

/-- **Identity 2.6 (Explicit partial fraction for Equation (1.1))**:
$\frac{(x q^{-n}; q)_n^2}{(x; q)_{n+1}^2} = \sum_{j=0}^n \binom{n}{j}_q^2 \binom{n+j}{j}_q^2
q^{j(j+1) - n(n + 2j + 1)} \left(\frac{1}{(1 - x q^j)^2} +
\frac{4 \mathcal{H}_j(q) - 2 q \mathcal{H}_{n-j}(q^{-1}) - 2 \mathcal{H}_{n+j}(q)}
{(1 - q)(1 - x q^j)}\right)$. -/
theorem id_qApery_partialFraction {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqk : ∀ k ∈ Icc 1 (2 * n), q ^ k ≠ 1)
    {x : K} (hx : ∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) :
    TauCeti.qPochhammer (x * (q ^ n)⁻¹) q n ^ 2 /
        TauCeti.qPochhammer x q (n + 1) ^ 2 =
      ∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
          q ^ ((j * (j + 1) : ℤ) - (n * (n + 2 * j + 1) : ℤ)) *
          (1 / (1 - x * q ^ j) ^ 2 +
            (4 * Harmonic.qHarmonic j q - 2 * q * Harmonic.qHarmonic (n - j) q⁻¹ -
              2 * Harmonic.qHarmonic (n + j) q) /
              ((1 - q) * (1 - x * q ^ j))) := by
  let Q₁ : K[X] := Harmonic.polyQPochhammerLinear ((q ^ n)⁻¹) q n
  let Q : K[X] := Q₁ ^ 2
  have hdeg : Q.degree < ((2 * (n + 1) : ℕ) : WithBot ℕ) := by
    have hdeg1 := Harmonic.degree_polyQPochhammerLinear_le ((q ^ n)⁻¹) q n
    have hdeg2 : Q.degree ≤ ((2 * n : ℕ) : WithBot ℕ) := by
      calc
        Q.degree = (Q₁ * Q₁).degree := by dsimp only [Q]; rw [sq]
        _ ≤ Q₁.degree + Q₁.degree := Polynomial.degree_mul_le Q₁ Q₁
        _ ≤ (n : WithBot ℕ) + (n : WithBot ℕ) := add_le_add hdeg1 hdeg1
        _ = ((2 * n : ℕ) : WithBot ℕ) := by
          rw [← Nat.cast_add, two_mul]
    exact lt_of_le_of_lt hdeg2 (Nat.cast_lt.mpr (by omega))
  have hqk_n := pow_ne_one_of_Icc_le (by omega : n ≤ 2 * n) hqk
  have hqn_ne : TauCeti.qPochhammer q q n ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Harmonic.qPochhammer_self_ne_zero_of_pow_ne_one le_rfl hqk_n)
  have hcor := cor_qBinomialDoublePolePartialFraction hq0 hq1 hqk_n hdeg hx
  have hQ_eval_x : Q.eval x = TauCeti.qPochhammer (x * (q ^ n)⁻¹) q n ^ 2 := by
    simp only [Q, Q₁, Polynomial.eval_pow, Harmonic.eval_polyQPochhammerLinear, mul_comm]
  have hrhs :
      (∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ 2 * q ^ (j * (j + 1)) *
          (Q.eval ((q ^ j)⁻¹) / (1 - x * q ^ j) ^ 2 -
            (q ^ j)⁻¹ * (Polynomial.derivative Q).eval ((q ^ j)⁻¹) / (1 - x * q ^ j) +
            2 * Q.eval ((q ^ j)⁻¹) / (1 - x * q ^ j) *
              ((Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹) / (1 - q)))) =
        TauCeti.qPochhammer q q n ^ 2 *
          ∑ j ∈ Icc 0 n,
            QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
              q ^ ((j * (j + 1) : ℤ) - (n * (n + 2 * j + 1) : ℤ)) *
              (1 / (1 - x * q ^ j) ^ 2 +
                (4 * Harmonic.qHarmonic j q - 2 * q * Harmonic.qHarmonic (n - j) q⁻¹ -
                  2 * Harmonic.qHarmonic (n + j) q) /
                  ((1 - q) * (1 - x * q ^ j))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    have hqknj := pow_ne_one_of_Icc_le (by omega : n + j ≤ 2 * n) hqk
    have hQj := eval_polyQPochhammerLinear_sq_inv_pow hq0 hqknj
    have hdQj := eval_derivative_polyQPochhammerLinear_sq_inv_pow hq0 hq1 hqknj
    change Q.eval ((q ^ j)⁻¹) = _ at hQj
    change (Polynomial.derivative Q).eval ((q ^ j)⁻¹) = _ at hdQj
    have hzpow :
        q ^ (j * (j + 1)) * (q ^ (n * (n + 2 * j + 1)))⁻¹ =
          q ^ ((j * (j + 1) : ℤ) - (n * (n + 2 * j + 1) : ℤ)) := by
      have hexp :
          ((j * (j + 1) : ℕ) : ℤ) - ((n * (n + 2 * j + 1) : ℕ) : ℤ) =
            (j * (j + 1) : ℤ) - (n * (n + 2 * j + 1) : ℤ) := by
        push_cast; rfl
      rw [← hexp, zpow_sub₀ hq0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    have hqj_ne : q ^ j ≠ 0 := pow_ne_zero j hq0
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    have hxq : 1 - x * q ^ j ≠ 0 := hx j hj
    rw [hQj, hdQj, ← hzpow]
    generalize QAnalogue.qBinom q n j = b1
    generalize QAnalogue.qBinom q (n + j) j = b2
    generalize TauCeti.qPochhammer q q n = qp
    generalize Harmonic.qHarmonic j q = hjq
    generalize Harmonic.qHarmonic (n + j) q = hnjq
    generalize Harmonic.qHarmonic (n - j) q⁻¹ = hinv
    field_simp [hqj_ne, h1q, hxq]
    ring
  rw [hQ_eval_x, hrhs] at hcor
  apply mul_left_cancel₀ hqn_ne
  calc
    TauCeti.qPochhammer q q n ^ 2 *
        (TauCeti.qPochhammer (x * (q ^ n)⁻¹) q n ^ 2 / TauCeti.qPochhammer x q (n + 1) ^ 2)
      = TauCeti.qPochhammer q q n ^ 2 * TauCeti.qPochhammer (x * (q ^ n)⁻¹) q n ^ 2 /
          TauCeti.qPochhammer x q (n + 1) ^ 2 := by ring
    _ = _ := hcor

/-- **Proof-step remark on Identity 2.6 (lines 251–253)**:
The intermediate evaluations of $Q(q^{-j})$ and $Q'(q^{-j})$ written in the proof of Identity 2.6
omit the factor $(q; q)_n^2$ (here illustrated at $n = 1, j = 0, q = 3$ in $\mathbb{Q}$, where
$Q(1) = (1 - 3^{-1})^2 \cdot 1 = 4 / 9 \neq 3^{-2}$ without $(3; 3)_1^2 = 4$). The factor
cancels against $(q; q)_n^2$ in Corollary 2.3, so Identity 2.6 itself holds. -/
theorem id_qApery_partialFraction_proof_omission_false :
    let q : ℚ := 3
    let n : ℕ := 1
    let j : ℕ := 0
    (Harmonic.polyQPochhammerLinear ((q ^ n)⁻¹) q n ^ 2).eval ((q ^ j)⁻¹) ≠
      q ^ (-(n * (n + 2 * j + 1) : ℤ)) * QAnalogue.qBinom q (n + j) j ^ 2 := by
  norm_num [Harmonic.eval_polyQPochhammerLinear, TauCeti.qPochhammer_succ, QAnalogue.qBinom_def]

/-- **Identity 2.7**: Specialization of Identity 2.6 at $x = 0$,
$\sum_{j=0}^n \binom{n}{j}_q^2 \binom{n+j}{j}_q^2 q^{j(j+1) - 2nj}
\left(1 - q + 4\mathcal{H}_j(q) - 2q\mathcal{H}_{n-j}(q^{-1}) - 2\mathcal{H}_{n+j}(q)\right)
= q^{n(n+1)}(1 - q)$. -/
theorem id_qApery_partialFraction_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqk : ∀ k ∈ Icc 1 (2 * n), q ^ k ≠ 1) :
    (∑ j ∈ Icc 0 n,
      QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
        q ^ ((j * (j + 1) : ℤ) - (2 * n * j : ℤ)) *
        (1 - q + 4 * Harmonic.qHarmonic j q - 2 * q * Harmonic.qHarmonic (n - j) q⁻¹ -
          2 * Harmonic.qHarmonic (n + j) q)) =
      q ^ (n * (n + 1)) * (1 - q) := by
  have hx0 : ∀ j ∈ Icc 0 n, 1 - (0 : K) * q ^ j ≠ 0 := fun _ _ ↦ by simp
  have hmain := id_qApery_partialFraction hq0 hq1 hqk hx0
  simp only [zero_mul, TauCeti.qPochhammer_zero_left, one_pow, div_one, sub_zero,
    mul_one] at hmain
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hscale :
      q ^ (n * (n + 1)) * (1 - q) *
          (∑ j ∈ Icc 0 n,
            QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
              q ^ ((j * (j + 1) : ℤ) - (n * (n + 2 * j + 1) : ℤ)) *
              (1 + (4 * Harmonic.qHarmonic j q - 2 * q * Harmonic.qHarmonic (n - j) q⁻¹ -
                2 * Harmonic.qHarmonic (n + j) q) / (1 - q))) =
        ∑ j ∈ Icc 0 n,
          QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
            q ^ ((j * (j + 1) : ℤ) - (2 * n * j : ℤ)) *
            (1 - q + 4 * Harmonic.qHarmonic j q - 2 * q * Harmonic.qHarmonic (n - j) q⁻¹ -
              2 * Harmonic.qHarmonic (n + j) q) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hzpow :
        q ^ (n * (n + 1)) * q ^ ((j * (j + 1) : ℤ) - (n * (n + 2 * j + 1) : ℤ)) =
          q ^ ((j * (j + 1) : ℤ) - (2 * n * j : ℤ)) := by
      have hexp :
          ((n * (n + 1) : ℕ) : ℤ) + ((j * (j + 1) : ℤ) - (n * (n + 2 * j + 1) : ℤ)) =
            (j * (j + 1) : ℤ) - (2 * n * j : ℤ) := by
        push_cast; ring
      rw [← zpow_natCast, ← zpow_add₀ hq0, hexp]
    have hinner :
        (1 - q) * (1 + (4 * Harmonic.qHarmonic j q - 2 * q * Harmonic.qHarmonic (n - j) q⁻¹ -
          2 * Harmonic.qHarmonic (n + j) q) / (1 - q)) =
          1 - q + 4 * Harmonic.qHarmonic j q - 2 * q * Harmonic.qHarmonic (n - j) q⁻¹ -
            2 * Harmonic.qHarmonic (n + j) q := by
      field_simp [h1q]
      ring
    calc
      q ^ (n * (n + 1)) * (1 - q) *
          (QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
            q ^ ((j * (j + 1) : ℤ) - (n * (n + 2 * j + 1) : ℤ)) *
            (1 + (4 * Harmonic.qHarmonic j q - 2 * q * Harmonic.qHarmonic (n - j) q⁻¹ -
              2 * Harmonic.qHarmonic (n + j) q) / (1 - q)))
        = QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
            (q ^ (n * (n + 1)) * q ^ ((j * (j + 1) : ℤ) - (n * (n + 2 * j + 1) : ℤ))) *
            ((1 - q) * (1 + (4 * Harmonic.qHarmonic j q - 2 * q * Harmonic.qHarmonic (n - j) q⁻¹ -
              2 * Harmonic.qHarmonic (n + j) q) / (1 - q))) := by ring
      _ = _ := by rw [hzpow, hinner]
  rw [← hscale, ← hmain, mul_one]

end Identity26And27

section Identity215And216

/-- **Identity 2.15**: Setting $Q(x) = 1$ in Corollary 2.14 gives
$\sum_{j=0}^n \binom{n}{j}_q^2 q^{j^2} \bigl(\mathcal{H}_j(q) - q \mathcal{H}_{n-j}(q^{-1})\bigr)
= 0$. -/
theorem id_qHarmonic_qBinomial_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) :
    (∑ j ∈ Icc 0 n,
      QAnalogue.qBinom q n j ^ 2 * q ^ (j ^ 2) *
        (Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹)) = 0 := by
  have hdeg : (1 : K[X]).degree = ((0 : ℕ) : WithBot ℕ) := Polynomial.degree_one
  have hres := cor_qBinomialDoublePoleResidue (n := n) (l := 0) (by omega) hq0 hq1 hqk hdeg
  have hlt : 0 < 2 * n + 1 := by omega
  simp only [hlt, ↓reduceIte] at hres
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hfac : -(2 : K) / (1 - q) ≠ 0 := div_ne_zero (by norm_num) h1q
  have hrew :
      (∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ 2 * q ^ (j * (j - 1)) *
          ((Polynomial.derivative (1 : K[X])).eval ((q ^ j)⁻¹) -
            2 * q ^ j * (1 : K[X]).eval ((q ^ j)⁻¹) / (1 - q) *
              (Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹))) =
        (-(2 : K) / (1 - q)) *
          ∑ j ∈ Icc 0 n,
            QAnalogue.qBinom q n j ^ 2 * q ^ (j ^ 2) *
              (Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj_exp : j * (j - 1) + j = j ^ 2 := by
      cases j with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    simp only [Polynomial.derivative_one, Polynomial.eval_zero, Polynomial.eval_one, mul_one,
      zero_sub]
    rw [← hj_exp, pow_add]
    ring
  rw [hrew] at hres
  exact (mul_eq_zero.mp hres).resolve_left hfac

/-- **Identity 2.16 (Repaired)**: Choosing $Q(x) = R_{q, n}(x) = (1 - x) \prod_{k=1}^n (x - q^k)^2$
in Corollary 2.14 gives
$\sum_{j=0}^n \binom{n}{j}_q^2 \binom{n+j}{j}_q^2 q^{j(j-1) - 2nj}
\bigl(1 + 2 [j]_q \mathcal{H}_{n+j}(q) - 4 [j]_q \mathcal{H}_j(q) +
2 q [j]_q \mathcal{H}_{n-j}(q^{-1})\bigr) = q^{-n(n+1)}$,
including the missing factor $[j]_q$ on $2 q \mathcal{H}_{n-j}(q^{-1})$ omitted in line 351 of the
preprint. -/
theorem id_qHarmonic_qBinomial_qApery_sum {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqk : ∀ k ∈ Icc 1 (2 * n), q ^ k ≠ 1) :
    (∑ j ∈ Icc 0 n,
      QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
        q ^ ((j * (j - 1) : ℤ) - (2 * n * j : ℤ)) *
        (1 + 2 * QAnalogue.qInt q j * Harmonic.qHarmonic (n + j) q -
          4 * QAnalogue.qInt q j * Harmonic.qHarmonic j q +
          2 * q * QAnalogue.qInt q j * Harmonic.qHarmonic (n - j) q⁻¹)) =
      (q ^ (n * (n + 1)))⁻¹ := by
  let Q : K[X] := polyShiftedRootSq q n
  have hdeg : Q.degree = ((2 * n + 1 : ℕ) : WithBot ℕ) := degree_polyShiftedRootSq q n
  have hlead : Q.leadingCoeff = -1 := leadingCoeff_polyShiftedRootSq q n
  have hqk_n := pow_ne_one_of_Icc_le (by omega : n ≤ 2 * n) hqk
  have hqn_ne : TauCeti.qPochhammer q q n ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Harmonic.qPochhammer_self_ne_zero_of_pow_ne_one le_rfl hqk_n)
  have hres := cor_qBinomialDoublePoleResidue (l := 2 * n + 1) le_rfl hq0 hq1 hqk_n hdeg
  simp only [lt_self_iff_false, ↓reduceIte, hlead] at hres
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hrew :
      (∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ 2 * q ^ (j * (j - 1)) *
          ((Polynomial.derivative Q).eval ((q ^ j)⁻¹) -
            2 * q ^ j * Q.eval ((q ^ j)⁻¹) / (1 - q) *
              (Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹))) =
        -(TauCeti.qPochhammer q q n ^ 2) *
          ∑ j ∈ Icc 0 n,
            QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
              q ^ ((j * (j - 1) : ℤ) - (2 * n * j : ℤ)) *
              (1 + 2 * QAnalogue.qInt q j * Harmonic.qHarmonic (n + j) q -
                4 * QAnalogue.qInt q j * Harmonic.qHarmonic j q +
                2 * q * QAnalogue.qInt q j * Harmonic.qHarmonic (n - j) q⁻¹) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    have hqknj := pow_ne_one_of_Icc_le (by omega : n + j ≤ 2 * n) hqk
    have hQj := eval_polyShiftedRootSq_inv_pow hq0 hqknj
    have hdQj := eval_derivative_polyShiftedRootSq_inv_pow hq0 hq1 hqknj
    change Q.eval ((q ^ j)⁻¹) = _ at hQj
    change (Polynomial.derivative Q).eval ((q ^ j)⁻¹) = _ at hdQj
    have hzpow :
        q ^ (j * (j - 1)) * (q ^ (2 * n * j))⁻¹ =
          q ^ ((j * (j - 1) : ℤ) - (2 * n * j : ℤ)) := by
      have hexp :
          ((j * (j - 1) : ℕ) : ℤ) - ((2 * n * j : ℕ) : ℤ) =
            (j * (j - 1) : ℤ) - (2 * n * j : ℤ) := by
        cases j with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel]
          push_cast
          ring
      rw [← hexp, zpow_sub₀ hq0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    have hqdiff : q ^ j - 1 = -((1 - q) * QAnalogue.qInt q j) := by
      rw [QAnalogue.one_sub_mul_qInt]
      ring
    have hqpow_j : q ^ j * (q ^ (j * (2 * n + 1)))⁻¹ = (q ^ (2 * n * j))⁻¹ := by
      have hqj_ne : q ^ j ≠ 0 := pow_ne_zero j hq0
      rw [show j * (2 * n + 1) = j + 2 * n * j by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hqj_ne, one_mul]
    rw [hQj, hdQj, ← hzpow, hqdiff]
    generalize QAnalogue.qBinom q n j = b1
    generalize QAnalogue.qBinom q (n + j) j = b2
    generalize TauCeti.qPochhammer q q n = qp
    generalize QAnalogue.qInt q j = qi
    generalize Harmonic.qHarmonic j q = hjq
    generalize Harmonic.qHarmonic (n + j) q = hnjq
    generalize Harmonic.qHarmonic (n - j) q⁻¹ = hinv
    calc
      b1 ^ 2 * q ^ (j * (j - 1)) *
          ((q ^ (2 * n * j))⁻¹ * qp ^ 2 * b2 ^ 2 * (-1 - 2 * qi * (hnjq - hjq)) -
            2 * q ^ j * ((q ^ (j * (2 * n + 1)))⁻¹ * -((1 - q) * qi) * qp ^ 2 * b2 ^ 2) /
                (1 - q) * (hjq - q * hinv))
        = b1 ^ 2 * q ^ (j * (j - 1)) *
            ((q ^ (2 * n * j))⁻¹ * qp ^ 2 * b2 ^ 2 * (-1 - 2 * qi * (hnjq - hjq)) -
              2 * (q ^ j * (q ^ (j * (2 * n + 1)))⁻¹) * -((1 - q) * qi) * qp ^ 2 * b2 ^ 2 /
                  (1 - q) * (hjq - q * hinv)) := by ring
      _ = -(qp ^ 2) * (b1 ^ 2 * b2 ^ 2 * (q ^ (j * (j - 1)) * (q ^ (2 * n * j))⁻¹) *
            (1 + 2 * qi * hnjq - 4 * qi * hjq + 2 * q * qi * hinv)) := by
          rw [hqpow_j]
          field_simp [h1q]
          ring
  rw [hrew] at hres
  apply mul_left_cancel₀ (neg_ne_zero.mpr hqn_ne)
  calc
    -(TauCeti.qPochhammer q q n ^ 2) *
        (∑ j ∈ Icc 0 n,
          QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
            q ^ ((j * (j - 1) : ℤ) - (2 * n * j : ℤ)) *
            (1 + 2 * QAnalogue.qInt q j * Harmonic.qHarmonic (n + j) q -
              4 * QAnalogue.qInt q j * Harmonic.qHarmonic j q +
              2 * q * QAnalogue.qInt q j * Harmonic.qHarmonic (n - j) q⁻¹))
      = TauCeti.qPochhammer q q n ^ 2 * (q ^ (n * (n + 1)))⁻¹ * -1 := hres
    _ = -(TauCeti.qPochhammer q q n ^ 2) * (q ^ (n * (n + 1)))⁻¹ := by ring

/-- **Counterexample to literal Identity 2.16**:
Without the $[j]_q$ factor multiplying $2 q \mathcal{H}_{n-j}(q^{-1})$ omitted on line 351 of the
preprint, the identity fails in $\mathbb{Q}$ at $n = 1$, $q = 2$ (LHS $= 17/4$, RHS $= 1/4$). -/
theorem id_qHarmonic_qBinomial_qApery_sum_literal_false :
    ∃ (n : ℕ) (q : ℚ),
      1 ≤ n ∧ q ≠ 0 ∧ q ≠ 1 ∧ (∀ k ∈ Icc 1 (2 * n), q ^ k ≠ 1) ∧
      (∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ 2 * QAnalogue.qBinom q (n + j) j ^ 2 *
          q ^ ((j * (j - 1) : ℤ) - (2 * n * j : ℤ)) *
          (1 + 2 * QAnalogue.qInt q j * Harmonic.qHarmonic (n + j) q -
            4 * QAnalogue.qInt q j * Harmonic.qHarmonic j q +
            2 * q * Harmonic.qHarmonic (n - j) q⁻¹)) ≠
        (q ^ (n * (n + 1)))⁻¹ := by
  refine ⟨1, 2, le_rfl, by norm_num, by norm_num, ?_, ?_⟩
  · intro k hk
    rw [mem_Icc] at hk
    rcases hk with ⟨hk1, hk2⟩
    have : k ≤ 2 := by omega
    interval_cases k <;> norm_num
  · rw [show (Icc 0 1 : Finset ℕ) = {0, 1} by decide, Finset.sum_pair (by decide)]
    norm_num [Harmonic.qHarmonic_def, show (Icc 1 0 : Finset ℕ) = ∅ by decide,
      show (Icc 1 1 : Finset ℕ) = {1} by decide, show (Icc 1 2 : Finset ℕ) = {1, 2} by decide,
      QAnalogue.qInt_succ, QAnalogue.qInt_zero, QAnalogue.qBinom_zero_right,
      QAnalogue.qBinom_self, QAnalogue.qBinom_succ_succ]

end Identity215And216

section NonVacuity

/-- Joint non-vacuity check on a non-degenerate object ($n = 2$, $q = 2$, $x = 3$ over
$\mathbb{Q}$) confirming that all hypotheses of `id_zheng_qApery_partialFraction`,
`id_qApery_partialFraction`, and `id_qHarmonic_qBinomial_qApery_sum` are jointly satisfiable
and yield non-trivial rational identities. -/
theorem qApery_nonvacuity_witness :
    let q : ℚ := 2
    let x : ℚ := 3
    let n : ℕ := 2
    (q ≠ 0 ∧ q ≠ 1 ∧ (∀ k ∈ Icc 1 (2 * n), q ^ k ≠ 1) ∧
      x ≠ 0 ∧ (∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0)) ∧
      (x ^ (2 * n) * TauCeti.qPochhammer (q / x) q n ^ 2 /
          ((1 - x) * TauCeti.qPochhammer (x * q) q n ^ 2) = -1 / 6050) := by
  refine ⟨⟨by norm_num, by norm_num, ?_, by norm_num, ?_⟩, ?_⟩
  · intro k hk
    rw [mem_Icc] at hk
    rcases hk with ⟨hk1, hk2⟩
    have : k ≤ 4 := by omega
    interval_cases k <;> norm_num
  · intro j hj
    rw [mem_Icc] at hj
    have : j ≤ 2 := by omega
    interval_cases j <;> norm_num
  · norm_num [TauCeti.qPochhammer_succ]

end NonVacuity

end Papers.arxiv_2301_13747
