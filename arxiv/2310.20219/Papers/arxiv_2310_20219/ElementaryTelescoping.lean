module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaurav Bhatnagar, Archna Kumari, and Michael J. Schlosser, "An esoteric identity with many
parameters and other elliptic extensions of elementary identities", arXiv:2310.20219 (v1),
https://arxiv.org/abs/2310.20219. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.EllipticHypergeometric.EllipticNumber

/-!
# Elementary Elliptic Telescoping Summation Identities

Formalization in Lean 4 under standard Lean axioms of Section 2 (`\label{sec2}`, *"Elementary
Examples"*) of Gaurav Bhatnagar, Archna Kumari, and Michael J. Schlosser, *"An esoteric identity
with many parameters and other elliptic extensions of elementary identities"*
(`arXiv:2310.20219v1`), establishing:

1. **Classical telescoping identities**: `sum_odd_integers`, `sum_odd_integers_ring`,
   `sum_rising_factorial`, `sum_inv_rising_factorial`, `sum_triangular_nat`, and
   `sum_triangular_field`.
2. **Elliptic extension of the sum of the first $n$ odd integers**:
   `tel_c_quad_rel_step`, `tel_c_telescope_step`, and `elliptic_odd_telescoping`.
3. **Parameter evaluations of $a;q$- and $(b;q)$-numbers at $p = 0$**: `aqNumber_one`,
   `aqNumber_self`, `bqNumber_one`, and `bqNumber_self` from the Remark on `\eqref{z-aq}`.
4. **Elliptic rising-factorial sum and its $m = 1, 2$ specializations**:
   `elliptic_rising_factorial_sum`, `elliptic_even_sum`, and `elliptic_m3_rising_sum`.
5. **Elliptic inverse rising-factorial sum**:
   `elliptic_inv_rising_factorial_sum`, valid uniformly including $n = 0$ and $m = 0$.
6. **Concrete joint intended-domain witnesses**: witnesses at $p = 1/10$, $q = 1/3$, $a = 1/5$,
   $b = 1/7$ certifying all nonvanishing hypotheses and identities at $n = 2$, $m = 2$.

## Main declarations

* `Papers.arxiv_2310_20219.sum_odd_integers`, `Papers.arxiv_2310_20219.sum_odd_integers_ring`,
  `Papers.arxiv_2310_20219.sum_rising_factorial`,
  `Papers.arxiv_2310_20219.sum_inv_rising_factorial`,
  `Papers.arxiv_2310_20219.sum_triangular_nat`, `Papers.arxiv_2310_20219.sum_triangular_field`
* `Papers.arxiv_2310_20219.tel_c_quad_rel_step`, `Papers.arxiv_2310_20219.tel_c_telescope_step`,
  `Papers.arxiv_2310_20219.elliptic_odd_telescoping`
* `Papers.arxiv_2310_20219.aqNumber_one`, `Papers.arxiv_2310_20219.aqNumber_self`,
  `Papers.arxiv_2310_20219.bqNumber_one`, `Papers.arxiv_2310_20219.bqNumber_self`
* `Papers.arxiv_2310_20219.elliptic_rising_factorial_sum`,
  `Papers.arxiv_2310_20219.elliptic_even_sum`, `Papers.arxiv_2310_20219.elliptic_m3_rising_sum`,
  `Papers.arxiv_2310_20219.elliptic_inv_rising_factorial_sum`
* `Papers.arxiv_2310_20219.elliptic_odd_telescoping_witness`,
  `Papers.arxiv_2310_20219.elliptic_rising_factorial_sum_witness`,
  `Papers.arxiv_2310_20219.elliptic_even_sum_witness`,
  `Papers.arxiv_2310_20219.elliptic_m3_rising_sum_witness`,
  `Papers.arxiv_2310_20219.elliptic_inv_rising_factorial_sum_witness`

## Source correspondence

* `main.tex`:
  * `\label{sumofodd}`: `sum_odd_integers`, `sum_odd_integers_ring`.
  * `\label{rising-fact}`, `\label{rising-fact2}`: `sum_rising_factorial`,
    `sum_inv_rising_factorial`.
  * `\label{tel-c}` and proof (`L496`, `L498`, `L504`): `tel_c_quad_rel_step`,
    `tel_c_telescope_step`, `elliptic_odd_telescoping`, `elliptic_odd_telescoping_witness`.
  * Remark `\eqref{z-aq}` (`L510–517`) and `\eqref{z-bq}`: `aqNumber_one`, `aqNumber_self`,
    `bqNumber_one`, `bqNumber_self`.
  * `\label{tel-a}`, `\label{m3rising2}`:
    `elliptic_rising_factorial_sum`, `elliptic_rising_factorial_sum_witness`, `elliptic_even_sum`,
    `elliptic_even_sum_witness`, `sum_triangular_nat`, `sum_triangular_field`,
    `elliptic_m3_rising_sum`, `elliptic_m3_rising_sum_witness`.
  * `\label{tel-b}`: `elliptic_inv_rising_factorial_sum`,
    `elliptic_inv_rising_factorial_sum_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_20219

open PaperLib.EllipticHypergeometric

/-! ### Shared finite-product, finite-sum, and complex-power helpers -/

section Helpers

private lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (g : ℕ → M) (d : ℕ) :
    ∏ j ∈ Finset.Icc 1 d, g j = ∏ j ∈ Finset.range d, g (j + 1) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.prod_Icc_succ_top (Nat.succ_pos d), Finset.prod_range_succ, ih]

private lemma sum_Icc_one_eq_sum_range {A : Type*} [AddCommMonoid A] (g : ℕ → A) (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, g j = ∑ j ∈ Finset.range d, g (j + 1) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos d), Finset.sum_range_succ, ih]

private lemma prod_Icc_shift_bot {M : Type*} [CommMonoid M] (f : ℕ → M) (n d : ℕ) :
    ∏ j ∈ Finset.Icc 1 (d + 1), f (n + j) =
      (∏ j ∈ Finset.range d, f (n + 2 + j)) * f (n + 1) := by
  rw [prod_Icc_one_eq_prod_range, Finset.prod_range_succ']
  exact congrArg (· * f (n + 1)) (Finset.prod_congr rfl fun j _ ↦ congrArg f (by omega))

private lemma prod_Icc_shift_top {M : Type*} [CommMonoid M] (f : ℕ → M) (n d : ℕ) :
    ∏ j ∈ Finset.Icc 1 (d + 1), f (n + 1 + j) =
      (∏ j ∈ Finset.range d, f (n + 2 + j)) * f (n + 2 + d) := by
  rw [prod_Icc_one_eq_prod_range, Finset.prod_range_succ]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ congrArg f (by omega))
    (congrArg f (by omega))

private lemma prod_range_shift_both {M : Type*} [CommMonoid M] (f : ℕ → M) (n d : ℕ) :
    ∏ j ∈ Finset.range (d + 2), f (n + 1 + j) =
      (∏ j ∈ Finset.range d, f (n + 2 + j)) * f (n + 2 + d) * f (n + 1) := by
  rw [Finset.prod_range_succ', Finset.prod_range_succ, Nat.add_zero]
  exact congrArg (· * f (n + 1)) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j _ ↦ congrArg f (by omega)) (congrArg f (by omega)))

private lemma cpow_ne_zero_et {q : ℂ} (hq : q ≠ 0) (z : ℂ) : q ^ z ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl hq)

private lemma mul_cpow_eq_et {a q : ℂ} (hq : q ≠ 0) {u v w : ℂ} (h : u + v = w) :
    a * q ^ u * q ^ v = a * q ^ w := by rw [mul_assoc, ← Complex.cpow_add u v hq, h]

private lemma mul_cpow_one_eq_et {a q : ℂ} (hq : q ≠ 0) {u w : ℂ} (h : u + 1 = w) :
    a * q ^ u * q = a * q ^ w := by rw [mul_assoc, ← h, Complex.cpow_add u 1 hq, Complex.cpow_one]

private lemma mul_cpow_two_eq_et {a q : ℂ} (hq : q ≠ 0) {u w : ℂ} (h : u + 2 = w) :
    a * q ^ u * q ^ 2 = a * q ^ w := by
  rw [mul_assoc, ← h, Complex.cpow_add u 2 hq, Complex.cpow_two]

private lemma mul_cpow_div_cpow_et {a b q : ℂ} (hq : q ≠ 0) {u v w : ℂ} (h : u - v = w) :
    a * q ^ u / (b * q ^ v) = a * q ^ w / b := by
  have hqu : q ^ u = q ^ w * q ^ v := by rw [← Complex.cpow_add w v hq, ← h, sub_add_cancel]
  rw [hqu, ← mul_assoc, mul_div_mul_right _ _ (cpow_ne_zero_et hq v)]

private lemma mul_cpow_mul_div_cpow_et {a b q : ℂ} (hq : q ≠ 0) {u t v w : ℂ}
    (h : u + t - v = w) : a * q ^ u * q ^ t / (b * q ^ v) = a * q ^ w / b := by
  rw [mul_cpow_eq_et hq rfl, mul_cpow_div_cpow_et hq h]

private lemma mul_cpow_inv_div_cpow_et {a b q : ℂ} (hq : q ≠ 0) {u v w : ℂ}
    (h : u - 1 - v = w) : a * q ^ u * q⁻¹ / (b * q ^ v) = a * q ^ w / b := by
  rw [← Complex.cpow_neg_one, mul_cpow_eq_et hq rfl,
    mul_cpow_div_cpow_et hq (show u + -1 - v = w by rw [← h]; ring)]

private lemma ellipticNumber_den_factors_ne_zero {a b q p z : ℂ}
    (hne : ellipticNumber a b q p z ≠ 0) :
    TauCeti.qTheta p (b * q ^ (z + 1)) ≠ 0 ∧ TauCeti.qTheta p (a * q ^ (z - 1) / b) ≠ 0 := by
  rw [ellipticNumber_def] at hne
  have hden : TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
      TauCeti.qTheta p (b * q ^ (z + 1)) * TauCeti.qTheta p (a * q ^ (z - 1) / b) ≠ 0 :=
    fun h0 ↦ hne (by rw [h0, div_zero])
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hden), right_ne_zero_of_mul hden⟩

end Helpers

/-! ### Elementary telescoping identities -/

section ElementaryIdentities

/-- Sum of the first $n$ positive odd integers:
$\sum_{k=0}^{n-1} (2k + 1) = n^2$. -/
theorem sum_odd_integers (n : ℕ) : ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Commutative-ring form of `\label{sumofodd}`: $\sum_{k=0}^{n-1} (2k + 1) = n^2$. -/
theorem sum_odd_integers_ring {R : Type*} [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * (k : R) + 1) = (n : R) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- Sum of rising factorials of length $m$: over a characteristic-zero
field $K$, $\sum_{k=1}^n \prod_{j=0}^{m-1} (k + j) = \frac{1}{m + 1} \prod_{j=0}^m (n + j)$. -/
theorem sum_rising_factorial {K : Type*} [Field K] [CharZero K] (m n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (∏ j ∈ Finset.range m, ((k : K) + (j : K))) =
      (1 / ((m : K) + 1)) * ∏ j ∈ Finset.range (m + 1), ((n : K) + (j : K)) := by
  induction n with
  | zero => simp [Finset.prod_range_succ']
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    let P : K := ∏ j ∈ Finset.range m, (((n + 1 : ℕ) : K) + (j : K))
    have hbot : ∏ j ∈ Finset.range (m + 1), ((n : K) + (j : K)) = P * (n : K) := by
      rw [Finset.prod_range_succ', Nat.cast_zero, add_zero]
      exact congrArg (· * (n : K)) (Finset.prod_congr rfl fun j _ ↦ by push_cast; ring)
    have htop : ∏ j ∈ Finset.range (m + 1), (((n + 1 : ℕ) : K) + (j : K)) =
        P * (((n + 1 : ℕ) : K) + (m : K)) := Finset.prod_range_succ _ m
    have hm1 : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [hbot, htop]
    change (1 / ((m : K) + 1)) * (P * (n : K)) + P =
      (1 / ((m : K) + 1)) * (P * (((n + 1 : ℕ) : K) + (m : K)))
    field_simp [hm1]; push_cast; ring

private lemma prod_Icc_cast_eq_factorial {K : Type*} [CommRing K] (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, (j : K) = (Nat.factorial m : K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), Nat.factorial_succ, ih]; push_cast; ring

/-- Sum of reciprocal rising factorials: over a characteristic-zero field
$K$ for $1 \le m$, $\sum_{k=1}^n (\prod_{j=0}^m (k + j))^{-1} =
\frac{1}{m}(\frac{1}{m!} - (\prod_{j=1}^m (n + j))^{-1})$. -/
theorem sum_inv_rising_factorial {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (∏ j ∈ Finset.range (m + 1), ((k : K) + (j : K)))⁻¹ =
      (1 / (m : K)) *
        (1 / (Nat.factorial m : K) - (∏ j ∈ Finset.Icc 1 m, ((n : K) + (j : K)))⁻¹) := by
  cases m with
  | zero => omega
  | succ d =>
    induction n with
    | zero => simp [prod_Icc_cast_eq_factorial, one_div]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
      let f : ℕ → K := fun r ↦ (r : K)
      have hf_eq : ∀ a b : ℕ, ((a : K) + (b : K)) = f (a + b) := fun a b ↦ (Nat.cast_add a b).symm
      have h1 : ∏ j ∈ Finset.Icc 1 (d + 1), ((n : K) + (j : K)) =
          (∏ j ∈ Finset.range d, f (n + 2 + j)) * f (n + 1) := by
        simpa only [hf_eq] using prod_Icc_shift_bot f n d
      have h2 : ∏ j ∈ Finset.Icc 1 (d + 1), (((n + 1 : ℕ) : K) + (j : K)) =
          (∏ j ∈ Finset.range d, f (n + 2 + j)) * f (n + 2 + d) := by
        simpa only [hf_eq] using prod_Icc_shift_top f n d
      have h3 : ∏ j ∈ Finset.range (d + 1 + 1), (((n + 1 : ℕ) : K) + (j : K)) =
          (∏ j ∈ Finset.range d, f (n + 2 + j)) * f (n + 2 + d) * f (n + 1) := by
        simpa only [hf_eq] using prod_range_shift_both f n d
      let M : K := ∏ j ∈ Finset.range d, f (n + 2 + j)
      have hd1 : ((d + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      have hn1 : f (n + 1) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hnd2 : f (n + 2 + d) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (by omega)
      rw [h1, h2, h3]
      change (1 / ((d + 1 : ℕ) : K)) * (1 / (Nat.factorial (d + 1) : K) - (M * f (n + 1))⁻¹) +
          (M * f (n + 2 + d) * f (n + 1))⁻¹ =
        (1 / ((d + 1 : ℕ) : K)) * (1 / (Nat.factorial (d + 1) : K) - (M * f (n + 2 + d))⁻¹)
      have hstep : (M * f (n + 2 + d) * f (n + 1))⁻¹ =
          (1 / ((d + 1 : ℕ) : K)) * ((M * f (n + 1))⁻¹ - (M * f (n + 2 + d))⁻¹) := by
        field_simp [hd1, hn1, hnd2, hM]; simp only [f]; push_cast; ring
      rw [hstep]; ring

/-- Natural-number triangular sum: $2 \sum_{k=1}^n k = n(n + 1)$. -/
theorem sum_triangular_nat (n : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), mul_add, ih]; ring

/-- Field form of `\label{triangular}`: for $2 \ne 0$, $\sum_{k=1}^n k = n(n + 1) / 2$. -/
theorem sum_triangular_field {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : K) = (n : K) * ((n : K) + 1) / 2 := by
  have hcast := congrArg (Nat.cast (R := K)) (sum_triangular_nat n)
  push_cast at hcast; rw [eq_div_iff h2, mul_comm]; exact hcast

end ElementaryIdentities

/-! ### Elliptic extension of the sum of odd integers -/

section EllipticOddTelescoping

/-- Specialization of `ellipticNumber_quad_rel` at $r = 1, x = k, y = k$ (`main.tex` L496):
$[k]_{a,b;q,p} [k]_{a q^2, b q; q, p} =
[k + 1]_{a,b;q,p} [k - 1]_{a q^2, b q; q, p} + W_{a q^2, b q; q, p}(k - 1)$. -/
theorem tel_c_quad_rel_step {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0)
    (hq : q ≠ 0) (hqθ : TauCeti.qTheta p q ≠ 0) (haq : TauCeti.qTheta p (a * q) ≠ 0)
    (hbq2 : TauCeti.qTheta p (b * q ^ 2) ≠ 0) (hab : TauCeti.qTheta p (a / b) ≠ 0)
    (k : ℂ) (hak1 : TauCeti.qTheta p (a * q ^ (2 * k + 1)) ≠ 0)
    (hbk2 : TauCeti.qTheta p (b * q ^ (k + 2)) ≠ 0)
    (hakb : TauCeti.qTheta p (a * q ^ k / b) ≠ 0) :
    ellipticNumber a b q p k * ellipticNumber (a * q ^ 2) (b * q) q p k =
      ellipticNumber a b q p (k + 1) * ellipticNumber (a * q ^ 2) (b * q) q p (k - 1) +
        ellipticWeight (a * q ^ 2) (b * q) q p (k - 1) := by
  have h1 : TauCeti.qTheta p (b * q ^ (1 + k - k + 1)) ≠ 0 := by
    rwa [show (1 : ℂ) + k - k + 1 = 2 by ring, Complex.cpow_two]
  have h2 : TauCeti.qTheta p (a * q ^ (1 + k - k - 1) / b) ≠ 0 := by
    rwa [show (1 : ℂ) + k - k - 1 = 0 by ring, Complex.cpow_zero, mul_one]
  have hquad := ellipticNumber_quad_rel hp ha hq 1 k k h1 h2 hak1 hbk2 hakb
  rw [show (2 : ℂ) * 1 + 2 * k - 2 * k = 2 by ring, Complex.cpow_two,
    show (1 : ℂ) + k - k = 1 by ring, Complex.cpow_one] at hquad
  have hone_base : ellipticNumber a b q p 1 = 1 :=
    ellipticNumber_one (mul_ne_zero (mul_ne_zero (mul_ne_zero hqθ haq) hbq2) hab)
  have hone_shift : ellipticNumber (a * q ^ (2 * k)) (b * q ^ k) q p 1 = 1 := by
    refine ellipticNumber_one ?_
    rw [mul_cpow_one_eq_et hq rfl, mul_cpow_two_eq_et hq rfl,
      mul_cpow_div_cpow_et hq (by ring : 2 * k - k = k)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hqθ hak1) hbk2) hakb
  rw [hone_base, hone_shift, one_mul, one_mul] at hquad
  linear_combination hquad

/-- Single-step telescoping identity for `\label{tel-c}` (`main.tex` L498, L504): for
$k \in \mathbb{N}$ (using $(k : \mathbb{C}) - 1$ uniformly including $k = 0$),
$W_{a,b;q,p}(k)\big([k+1]_{a,b;q,p}[2]_{a q^{2k}, b q^k; q, p} - 1\big) =
W_{a,b;q,p}(1)\big([k+1]_{a,b;q,p}[k+1]_{a q^2, b q; q, p} -
[k]_{a,b;q,p}[k]_{a q^2, b q; q, p}\big)$. -/
theorem tel_c_telescope_step {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q ≠ 0) (hqθ : TauCeti.qTheta p q ≠ 0)
    (haq : TauCeti.qTheta p (a * q) ≠ 0) (haq3 : TauCeti.qTheta p (a * q ^ 3) ≠ 0)
    (hbq2 : TauCeti.qTheta p (b * q ^ 2) ≠ 0) (hbq3 : TauCeti.qTheta p (b * q ^ 3) ≠ 0)
    (hab : TauCeti.qTheta p (a / b) ≠ 0) (haqb : TauCeti.qTheta p (a * q / b) ≠ 0)
    (k : ℕ) (hak1 : TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0)
    (hbk1 : TauCeti.qTheta p (b * q ^ ((k : ℂ) + 1)) ≠ 0)
    (hbk2 : TauCeti.qTheta p (b * q ^ ((k : ℂ) + 2)) ≠ 0)
    (hbk3 : TauCeti.qTheta p (b * q ^ ((k : ℂ) + 3)) ≠ 0)
    (hakm1b : TauCeti.qTheta p (a * q ^ ((k : ℂ) - 1) / b) ≠ 0)
    (hakb : TauCeti.qTheta p (a * q ^ (k : ℂ) / b) ≠ 0)
    (hak1b : TauCeti.qTheta p (a * q ^ ((k : ℂ) + 1) / b) ≠ 0) :
    ellipticWeight a b q p (k : ℂ) *
        (ellipticNumber a b q p ((k : ℂ) + 1) *
          ellipticNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q p 2 - 1) =
      ellipticWeight a b q p 1 *
        (ellipticNumber a b q p ((k : ℂ) + 1) *
            ellipticNumber (a * q ^ 2) (b * q) q p ((k : ℂ) + 1) -
          ellipticNumber a b q p (k : ℂ) *
            ellipticNumber (a * q ^ 2) (b * q) q p (k : ℂ)) := by
  have hquad := tel_c_quad_rel_step hp ha hq hqθ haq hbq2 hab (k : ℂ) hak1 hbk2 hakb
  have ha2 : a * q ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hq)
  have hb1 : b * q ≠ 0 := mul_ne_zero hb hq
  have hq2c : a * q ^ 2 = a * q ^ (2 : ℂ) := by rw [Complex.cpow_two]
  have hq1c : b * q = b * q ^ (1 : ℂ) := by rw [Complex.cpow_one]
  have hadd := ellipticNumber_add hp ha2 hb1 hq ((k : ℂ) - 1) 2
    (by rwa [hq1c, mul_cpow_eq_et hq (by ring : (1 : ℂ) + ((k : ℂ) - 1 + 1) = (k : ℂ) + 1)])
    (by rwa [hq2c, hq1c, mul_cpow_mul_div_cpow_et hq
          (by ring : (2 : ℂ) + ((k : ℂ) - 1 - 1) - 1 = (k : ℂ) - 1)])
    (by rwa [hq1c, mul_cpow_eq_et hq (by ring : (1 : ℂ) + ((k : ℂ) - 1 + 2 + 1) = (k : ℂ) + 3)])
    (by rwa [hq2c, hq1c, mul_cpow_mul_div_cpow_et hq
          (by ring : (2 : ℂ) + ((k : ℂ) - 1 + 2 - 1) - 1 = (k : ℂ) + 1)])
    (by rwa [hq2c, mul_cpow_eq_et hq
          (by ring : (2 : ℂ) + (2 * ((k : ℂ) - 1) + 1) = 2 * (k : ℂ) + 1)])
    (by rwa [hq1c, mul_cpow_eq_et hq (by ring : (1 : ℂ) + ((k : ℂ) - 1 + 2) = (k : ℂ) + 2)])
    (by rwa [hq2c, hq1c, mul_cpow_mul_div_cpow_et hq
          (by ring : (2 : ℂ) + ((k : ℂ) - 1) - 1 = (k : ℂ))])
  rw [show (k : ℂ) - 1 + 2 = (k : ℂ) + 1 by ring,
    show a * q ^ 2 * q ^ (2 * ((k : ℂ) - 1)) = a * q ^ (2 * (k : ℂ)) by
      rw [hq2c, mul_cpow_eq_et hq (by ring : (2 : ℂ) + 2 * ((k : ℂ) - 1) = 2 * (k : ℂ))],
    show b * q * q ^ ((k : ℂ) - 1) = b * q ^ (k : ℂ) by
      rw [hq1c, mul_cpow_eq_et hq (by ring : (1 : ℂ) + ((k : ℂ) - 1) = (k : ℂ))]] at hadd
  have hw := ellipticWeight_add (a := a) (b := b) hq 1 ((k : ℂ) - 1)
    (by rwa [show (2 : ℂ) * 1 + 1 = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast])
    (by rwa [show (1 : ℂ) + 1 = 2 by norm_num, Complex.cpow_two])
    (by rwa [show (1 : ℂ) + 2 = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast])
    (by rwa [sub_self, Complex.cpow_zero, mul_one]) (by rwa [Complex.cpow_one])
  rw [show (1 : ℂ) + ((k : ℂ) - 1) = (k : ℂ) by ring,
    show (2 : ℂ) * 1 = 2 by norm_num, Complex.cpow_two, Complex.cpow_one] at hw
  rw [hw, hquad, hadd]; ring

/-- **Elliptic extension of the sum of the first $n$ odd integers**:
for $\lVert p \rVert < 1$, nonzero $a, b, q \in \mathbb{C}$, and nonvanishing cancelled theta
factors across $0 \le k \le n$,
$\sum_{k=0}^n W_{a,b;q,p}(k)\big([k+1]_{a,b;q,p}[2]_{a q^{2k}, b q^k; q, p} - 1\big) =
W_{a,b;q,p}(1) [n+1]_{a,b;q,p} [n+1]_{a q^2, b q; q, p}$. -/
theorem elliptic_odd_telescoping {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q ≠ 0) (hqθ : TauCeti.qTheta p q ≠ 0) (haq3 : TauCeti.qTheta p (a * q ^ 3) ≠ 0) (n : ℕ)
    (hk : ∀ k ≤ n, TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + 2)) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + 3)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ ((k : ℂ) - 1) / b) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ (k : ℂ) / b) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ ((k : ℂ) + 1) / b) ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), ellipticWeight a b q p (k : ℂ) *
        (ellipticNumber a b q p ((k : ℂ) + 1) *
          ellipticNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q p 2 - 1) =
      ellipticWeight a b q p 1 * ellipticNumber a b q p ((n : ℂ) + 1) *
        ellipticNumber (a * q ^ 2) (b * q) q p ((n : ℂ) + 1) := by
  obtain ⟨haq0, _, hbq2_0, hbq3_0, _, hab0, haqb0⟩ := hk 0 (Nat.zero_le n)
  have haq : TauCeti.qTheta p (a * q) ≠ 0 := by simpa [Complex.cpow_one] using haq0
  have hbq2 : TauCeti.qTheta p (b * q ^ 2) ≠ 0 := by simpa [Complex.cpow_two] using hbq2_0
  have hbq3 : TauCeti.qTheta p (b * q ^ 3) ≠ 0 := by
    rwa [Nat.cast_zero, zero_add, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast] at hbq3_0
  have hab : TauCeti.qTheta p (a / b) ≠ 0 := by simpa using hab0
  have haqb : TauCeti.qTheta p (a * q / b) ≠ 0 := by simpa [Complex.cpow_one] using haqb0
  let u : ℕ → ℂ := fun m ↦
    ellipticNumber a b q p (m : ℂ) * ellipticNumber (a * q ^ 2) (b * q) q p (m : ℂ)
  have hcongr : ∑ k ∈ Finset.range (n + 1), ellipticWeight a b q p (k : ℂ) *
          (ellipticNumber a b q p ((k : ℂ) + 1) *
            ellipticNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q p 2 - 1) =
        ∑ k ∈ Finset.range (n + 1), ellipticWeight a b q p 1 * (u (k + 1) - u k) := by
    refine Finset.sum_congr rfl fun k hkr ↦ ?_
    obtain ⟨hak1, hbk1, hbk2, hbk3, hakm1b, hakb, hak1b⟩ :=
      hk k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr))
    simpa only [u, Nat.cast_add, Nat.cast_one] using
      tel_c_telescope_step hp ha hb hq hqθ haq haq3 hbq2 hbq3 hab haqb k
        hak1 hbk1 hbk2 hbk3 hakm1b hakb hak1b
  rw [hcongr, ← Finset.mul_sum, Finset.sum_range_sub]
  simp only [u, Nat.cast_zero, ellipticNumber_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one,
    mul_assoc]

end EllipticOddTelescoping

/-! ### Remark (`L515–517`) and $p = 0$ parameter evaluations -/

section BasicSpecializations

private lemma two_factor_div_eq_qNumber {q z1 z2 z3 : ℂ} :
    ((1 - q ^ z1) * (1 - q ^ z2)) / ((1 - q) * (1 - q ^ z3)) =
      QCalculus.qNumber q z1 * QCalculus.qNumber q z2 / QCalculus.qNumber q z3 := by
  rw [QCalculus.qNumber_def, QCalculus.qNumber_def, QCalculus.qNumber_def]
  by_cases hq1 : 1 - q = 0
  · simp [hq1]
  by_cases hz3 : 1 - q ^ z3 = 0
  · simp [hz3]
  field_simp [hq1, hz3]

/-- Evaluation of the $a;q$-number at $a = 1$ (`main.tex` L516): $[z]_{1;q} = [z]_q^2 q^{1 - z}$. -/
theorem aqNumber_one (q z : ℂ) :
    aqNumber 1 q z = QCalculus.qNumber q z ^ 2 * q ^ (1 - z) := by
  rw [aqNumber_def, QCalculus.qNumber_def, one_mul, one_mul, sq, div_mul_div_comm]

/-- Evaluation of the $a;q$-number at $a = q$ (`main.tex` L516–517):
$[z]_{q;q} = q^{1 - z} [z]_q [z + 1]_q / [2]_q$. -/
theorem aqNumber_self {q : ℂ} (hq : q ≠ 0) (z : ℂ) :
    aqNumber q q z = q ^ (1 - z) * QCalculus.qNumber q z *
      QCalculus.qNumber q (z + 1) / QCalculus.qNumber q 2 := by
  have hqz1 : q * q ^ z = q ^ (z + 1) := by rw [Complex.cpow_add z 1 hq, Complex.cpow_one, mul_comm]
  rw [aqNumber_def, hqz1, show q * q = q ^ (2 : ℂ) by rw [Complex.cpow_two, sq],
    two_factor_div_eq_qNumber]; ring

/-- Evaluation of $[z]_{(b;q)}$ at $b = 1$: $[z]_{(1;q)} = [z]_q [2]_q / [z + 1]_q$. -/
theorem bqNumber_one (q z : ℂ) :
    bqNumber 1 q z =
      QCalculus.qNumber q z * QCalculus.qNumber q 2 / QCalculus.qNumber q (z + 1) := by
  rw [bqNumber_def, one_mul, one_mul, ← Complex.cpow_two, two_factor_div_eq_qNumber]

/-- Evaluation of $[z]_{(b;q)}$ at $b = q$: $[z]_{(q;q)} = [z]_q [3]_q / [z + 2]_q$. -/
theorem bqNumber_self {q : ℂ} (hq : q ≠ 0) (z : ℂ) :
    bqNumber q q z =
      QCalculus.qNumber q z * QCalculus.qNumber q 3 / QCalculus.qNumber q (z + 2) := by
  rw [bqNumber_def, show q * q ^ 2 = q ^ (3 : ℂ) by
      rw [show (3 : ℂ) = 1 + 2 by norm_num, Complex.cpow_add 1 2 hq, Complex.cpow_one,
        Complex.cpow_two],
    show q * q ^ (z + 1) = q ^ (z + 2) by
      rw [show z + 2 = 1 + (z + 1) by ring, Complex.cpow_add 1 (z + 1) hq, Complex.cpow_one],
    two_factor_div_eq_qNumber]

end BasicSpecializations

/-! ### Elliptic rising-factorial sum and $m = 1, 2$ specializations -/

section EllipticRisingFactorialSum

/-- **Elliptic extension of the rising-factorial sum**: for $\lVert p \rVert < 1$,
nonzero $a, b, q \in \mathbb{C}$, $n, m \in \mathbb{N}$, and nonvanishing cancelled theta factors
across $0 \le k \le n$,
$\sum_{k=0}^n W_{a,b;q,p}(k) [m+1]_{a q^{2k}, b q^k; q, p} \prod_{j=1}^m [k+j]_{a,b;q,p} =
\prod_{j=1}^{m+1} [n+j]_{a,b;q,p}$. -/
theorem elliptic_rising_factorial_sum {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q ≠ 0) (n m : ℕ)
    (hk : ∀ k ≤ n, TauCeti.qTheta p (b * q ^ ((k : ℂ) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ ((k : ℂ) - 1) / b) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + (m : ℂ) + 2)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ ((k : ℂ) + (m : ℂ)) / b) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + 2)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ (k : ℂ) / b) ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), ellipticWeight a b q p (k : ℂ) *
        ellipticNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q p ((m : ℂ) + 1) *
        (∏ j ∈ Finset.Icc 1 m, ellipticNumber a b q p ((k : ℂ) + (j : ℂ))) =
      ∏ j ∈ Finset.Icc 1 (m + 1), ellipticNumber a b q p ((n : ℂ) + (j : ℂ)) := by
  let V : ℕ → ℂ := fun r ↦ ∏ j ∈ Finset.range (m + 1), ellipticNumber a b q p ((r : ℂ) + (j : ℂ))
  have hV_succ : ∀ r : ℕ,
      V (r + 1) = ∏ j ∈ Finset.Icc 1 (m + 1), ellipticNumber a b q p ((r : ℂ) + (j : ℂ)) := by
    intro r; rw [prod_Icc_one_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ ↦ congrArg (ellipticNumber a b q p) (by push_cast; ring)
  have hcongr : ∑ k ∈ Finset.range (n + 1), ellipticWeight a b q p (k : ℂ) *
          ellipticNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q p ((m : ℂ) + 1) *
          (∏ j ∈ Finset.Icc 1 m, ellipticNumber a b q p ((k : ℂ) + (j : ℂ))) =
        ∑ k ∈ Finset.range (n + 1), (V (k + 1) - V k) := by
    refine Finset.sum_congr rfl fun k hkr ↦ ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hk k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr))
    have hadd := ellipticNumber_add hp ha hb hq (k : ℂ) ((m : ℂ) + 1) h1 h2
      (by rwa [show (k : ℂ) + ((m : ℂ) + 1) + 1 = (k : ℂ) + (m : ℂ) + 2 by ring])
      (by rwa [show (k : ℂ) + ((m : ℂ) + 1) - 1 = (k : ℂ) + (m : ℂ) by ring]) h5 h6 h7
    have htop : V (k + 1) = (∏ j ∈ Finset.Icc 1 m, ellipticNumber a b q p ((k : ℂ) + (j : ℂ))) *
        ellipticNumber a b q p ((k : ℂ) + ((m : ℂ) + 1)) := by
      rw [hV_succ, Finset.prod_Icc_succ_top (Nat.succ_pos m), Nat.cast_add, Nat.cast_one]
    have hbot : V k = (∏ j ∈ Finset.Icc 1 m, ellipticNumber a b q p ((k : ℂ) + (j : ℂ))) *
        ellipticNumber a b q p (k : ℂ) := by
      simp only [V]
      rw [Finset.prod_range_succ', prod_Icc_one_eq_prod_range, Nat.cast_zero, add_zero]
    rw [htop, hbot, hadd]; ring
  have hV0 : V 0 = 0 := by simp [V, Finset.prod_range_succ']
  rw [hcongr, Finset.sum_range_sub, hV0, sub_zero, hV_succ]

/-- **Elliptic analogue of the sum of the first $n$ even integers** (`\label{Elliptic-sumofeven}`,
obtained from `\label{tel-a}` at $m = 1$ after shifting $k \mapsto k - 1$ and $n \mapsto n - 1$):
$\sum_{k=1}^n W_{a,b;q,p}(k-1) [2]_{a q^{2k-2}, b q^{k-1}; q, p} [k]_{a,b;q,p} =
[n]_{a,b;q,p} [n+1]_{a,b;q,p}$. -/
theorem elliptic_even_sum {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q ≠ 0) (n : ℕ)
    (hk : ∀ k < n, TauCeti.qTheta p (b * q ^ ((k : ℂ) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ ((k : ℂ) - 1) / b) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + 3)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ ((k : ℂ) + 1) / b) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + 2)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ (k : ℂ) / b) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, ellipticWeight a b q p ((k : ℂ) - 1) *
        ellipticNumber (a * q ^ (2 * (k : ℂ) - 2)) (b * q ^ ((k : ℂ) - 1)) q p 2 *
        ellipticNumber a b q p (k : ℂ) =
      ellipticNumber a b q p (n : ℂ) * ellipticNumber a b q p ((n : ℂ) + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have htel := elliptic_rising_factorial_sum hp ha hb hq n 1 fun k hkn ↦ by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hk k (Nat.lt_succ_of_le hkn)
      refine ⟨h1, h2, ?_, ?_, h5, h6, h7⟩
      · rwa [Nat.cast_one, show (k : ℂ) + 1 + 2 = (k : ℂ) + 3 by ring]
      · rwa [Nat.cast_one]
    rw [sum_Icc_one_eq_sum_range]
    have hlhs : ∑ j ∈ Finset.range (n + 1), ellipticWeight a b q p (((j + 1 : ℕ) : ℂ) - 1) *
          ellipticNumber (a * q ^ (2 * ((j + 1 : ℕ) : ℂ) - 2))
            (b * q ^ (((j + 1 : ℕ) : ℂ) - 1)) q p 2 * ellipticNumber a b q p ((j + 1 : ℕ) : ℂ) =
        ∑ k ∈ Finset.range (n + 1), ellipticWeight a b q p (k : ℂ) *
          ellipticNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q p (((1 : ℕ) : ℂ) + 1) *
          (∏ j ∈ Finset.Icc (1 : ℕ) 1, ellipticNumber a b q p ((k : ℂ) + (j : ℂ))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.Icc_self, Finset.prod_singleton, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        show 2 * ((k : ℂ) + 1) - 2 = 2 * (k : ℂ) by ring, show (1 : ℂ) + 1 = 2 by norm_num]
    have hrhs : ∏ j ∈ Finset.Icc (1 : ℕ) 2, ellipticNumber a b q p ((n : ℂ) + (j : ℂ)) =
        ellipticNumber a b q p ((n + 1 : ℕ) : ℂ) *
          ellipticNumber a b q p (((n + 1 : ℕ) : ℂ) + 1) := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton]
      congr 1 <;> (congr 1; push_cast; ring)
    rw [hlhs, htel, hrhs]

/-- **Order-$3$ ($m = 2$) elliptic rising-factorial sum** (`\label{m3rising2}`, obtained from
`\label{tel-a}` at $m = 2$ after shifting $k \mapsto k - 1$ and $n \mapsto n - 1$):
$\sum_{k=1}^n W_{a,b;q,p}(k-1) [3]_{a q^{2k-2}, b q^{k-1}; q, p} [k]_{a,b;q,p} [k+1]_{a,b;q,p} =
[n]_{a,b;q,p} [n+1]_{a,b;q,p} [n+2]_{a,b;q,p}$. -/
theorem elliptic_m3_rising_sum {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q ≠ 0) (n : ℕ)
    (hk : ∀ k < n, TauCeti.qTheta p (b * q ^ ((k : ℂ) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ ((k : ℂ) - 1) / b) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + 4)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ ((k : ℂ) + 2) / b) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + 2)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ (k : ℂ) / b) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, ellipticWeight a b q p ((k : ℂ) - 1) *
        ellipticNumber (a * q ^ (2 * (k : ℂ) - 2)) (b * q ^ ((k : ℂ) - 1)) q p 3 *
        ellipticNumber a b q p (k : ℂ) * ellipticNumber a b q p ((k : ℂ) + 1) =
      ellipticNumber a b q p (n : ℂ) * ellipticNumber a b q p ((n : ℂ) + 1) *
        ellipticNumber a b q p ((n : ℂ) + 2) := by
  cases n with
  | zero => simp
  | succ n =>
    have htel := elliptic_rising_factorial_sum hp ha hb hq n 2 fun k hkn ↦ by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hk k (Nat.lt_succ_of_le hkn)
      refine ⟨h1, h2, ?_, ?_, h5, h6, h7⟩
      · rwa [Nat.cast_ofNat, show (k : ℂ) + 2 + 2 = (k : ℂ) + 4 by ring]
      · rwa [Nat.cast_ofNat]
    rw [sum_Icc_one_eq_sum_range]
    have hlhs : ∑ j ∈ Finset.range (n + 1), ellipticWeight a b q p (((j + 1 : ℕ) : ℂ) - 1) *
          ellipticNumber (a * q ^ (2 * ((j + 1 : ℕ) : ℂ) - 2))
            (b * q ^ (((j + 1 : ℕ) : ℂ) - 1)) q p 3 *
          ellipticNumber a b q p ((j + 1 : ℕ) : ℂ) *
          ellipticNumber a b q p (((j + 1 : ℕ) : ℂ) + 1) =
        ∑ k ∈ Finset.range (n + 1), ellipticWeight a b q p (k : ℂ) *
          ellipticNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q p (((2 : ℕ) : ℂ) + 1) *
          (∏ j ∈ Finset.Icc (1 : ℕ) 2, ellipticNumber a b q p ((k : ℂ) + (j : ℂ))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        show 2 * ((k : ℂ) + 1) - 2 = 2 * (k : ℂ) by ring,
        show ((2 : ℕ) : ℂ) + 1 = 3 by norm_num, mul_assoc]
      congr 2; congr 1; push_cast; ring
    have hrhs : ∏ j ∈ Finset.Icc (1 : ℕ) 3, ellipticNumber a b q p ((n : ℂ) + (j : ℂ)) =
        ellipticNumber a b q p ((n + 1 : ℕ) : ℂ) *
          ellipticNumber a b q p (((n + 1 : ℕ) : ℂ) + 1) *
          ellipticNumber a b q p (((n + 1 : ℕ) : ℂ) + 2) := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 3), Finset.prod_Icc_succ_top (by omega : 1 ≤ 2),
        Finset.Icc_self, Finset.prod_singleton]
      congr 1
      · congr 1 <;> (congr 1; push_cast; ring)
      · congr 1; push_cast; ring
    rw [hlhs, htel, hrhs]

end EllipticRisingFactorialSum

/-! ### Elliptic inverse rising-factorial sum -/

section EllipticInvRisingFactorialSum

/-- **Elliptic extension of the reciprocal rising-factorial sum**: for
$\lVert p \rVert < 1$, nonzero $a, b, q \in \mathbb{C}$, $n, m \in \mathbb{N}$ (including the
boundary cases $n = 0$ and $m = 0$), and nonvanishing elliptic denominator factors,
$\sum_{k=1}^n \frac{W_{a,b;q,p}(k) [m]_{a q^{2k}, b q^k; q, p}}{\prod_{j=0}^m [k+j]_{a,b;q,p}} =
\frac{1}{[m]_{a,b;q,p}!} - \frac{1}{\prod_{j=1}^m [n+j]_{a,b;q,p}}$. -/
theorem elliptic_inv_rising_factorial_sum {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0)
    (hb : b ≠ 0) (hq : q ≠ 0) (n m : ℕ)
    (hne : ∀ r ∈ Finset.Icc 1 (n + m), ellipticNumber a b q p (r : ℂ) ≠ 0)
    (hak : ∀ k ∈ Finset.Icc 1 n, TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, (ellipticWeight a b q p (k : ℂ) *
        ellipticNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q p (m : ℂ)) /
        (∏ j ∈ Finset.range (m + 1), ellipticNumber a b q p ((k : ℂ) + (j : ℂ))) =
      1 / ellipticFactorial a b q p m -
        1 / (∏ j ∈ Finset.Icc 1 m, ellipticNumber a b q p ((n : ℂ) + (j : ℂ))) := by
  cases m with
  | zero => simp
  | succ d =>
    induction n with
    | zero => simp [ellipticFactorial_def]
    | succ n ih =>
      have hne' : ∀ r ∈ Finset.Icc 1 (n + (d + 1)), ellipticNumber a b q p (r : ℂ) ≠ 0 :=
        fun r hr ↦ hne r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
          le_trans (Finset.mem_Icc.mp hr).2 (by omega)⟩)
      have hak' : ∀ k ∈ Finset.Icc 1 n, TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0 :=
        fun k hk_m ↦ hak k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk_m).1,
          le_trans (Finset.mem_Icc.mp hk_m).2 (Nat.le_succ n)⟩)
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih hak' hne']
      let f : ℕ → ℂ := fun r ↦ ellipticNumber a b q p (r : ℂ)
      have hf_eq : ∀ u v : ℕ, ellipticNumber a b q p ((u : ℂ) + (v : ℂ)) = f (u + v) :=
        fun u v ↦ by simp only [f, Nat.cast_add]
      have hQ_n : ∏ j ∈ Finset.Icc 1 (d + 1), ellipticNumber a b q p ((n : ℂ) + (j : ℂ)) =
          (∏ j ∈ Finset.range d, f (n + 2 + j)) * f (n + 1) := by
        simpa only [hf_eq] using prod_Icc_shift_bot f n d
      have hQ_succ : ∏ j ∈ Finset.Icc 1 (d + 1),
          ellipticNumber a b q p (((n + 1 : ℕ) : ℂ) + (j : ℂ)) =
            (∏ j ∈ Finset.range d, f (n + 2 + j)) * f (n + 2 + d) := by
        simpa only [hf_eq] using prod_Icc_shift_top f n d
      have hR : ∏ j ∈ Finset.range (d + 1 + 1),
          ellipticNumber a b q p (((n + 1 : ℕ) : ℂ) + (j : ℂ)) =
            (∏ j ∈ Finset.range d, f (n + 2 + j)) * f (n + 2 + d) * f (n + 1) := by
        simpa only [hf_eq] using prod_range_shift_both f n d
      have hfn1 : f (n + 1) ≠ 0 := hne (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hfn2 : f (n + 2) ≠ 0 := hne (n + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hfnd : f (n + 2 + d) ≠ 0 := hne (n + 2 + d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      let M : ℂ := ∏ j ∈ Finset.range d, f (n + 2 + j)
      have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ hne (n + 2 + j)
        (Finset.mem_Icc.mpr ⟨by omega, by have hlt := Finset.mem_range.mp hj; omega⟩)
      obtain ⟨hd1, hd2⟩ := ellipticNumber_den_factors_ne_zero hfn1
      obtain ⟨hd6, hd7⟩ := ellipticNumber_den_factors_ne_zero hfn2
      obtain ⟨hd3, hd4⟩ := ellipticNumber_den_factors_ne_zero hfnd
      have hd5 := hak (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_refl _⟩)
      have hadd := ellipticNumber_add hp ha hb hq ((n + 1 : ℕ) : ℂ) ((d + 1 : ℕ) : ℂ) hd1 hd2
        (by simpa only [show ((n + 1 : ℕ) : ℂ) + ((d + 1 : ℕ) : ℂ) + 1 =
              ((n + 2 + d : ℕ) : ℂ) + 1 by push_cast; ring] using hd3)
        (by simpa only [show ((n + 1 : ℕ) : ℂ) + ((d + 1 : ℕ) : ℂ) - 1 =
              ((n + 2 + d : ℕ) : ℂ) - 1 by push_cast; ring] using hd4) hd5
        (by simpa only [show ((n + 1 : ℕ) : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) + 1 by push_cast; ring]
              using hd6)
        (by simpa only [show ((n + 2 : ℕ) : ℂ) - 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring]
              using hd7)
      have hnum : ellipticWeight a b q p ((n + 1 : ℕ) : ℂ) *
          ellipticNumber (a * q ^ (2 * ((n + 1 : ℕ) : ℂ))) (b * q ^ ((n + 1 : ℕ) : ℂ)) q p
            ((d + 1 : ℕ) : ℂ) = f (n + 2 + d) - f (n + 1) := by
        rw [show ((n + 1 : ℕ) : ℂ) + ((d + 1 : ℕ) : ℂ) = ((n + 2 + d : ℕ) : ℂ) by push_cast; ring]
          at hadd
        simp only [f]; linear_combination -hadd
      rw [hQ_n, hQ_succ, hR, hnum]
      change (1 / ellipticFactorial a b q p (d + 1) - 1 / (M * f (n + 1))) +
          (f (n + 2 + d) - f (n + 1)) / (M * f (n + 2 + d) * f (n + 1)) =
        1 / ellipticFactorial a b q p (d + 1) - 1 / (M * f (n + 2 + d))
      have hfrac : (f (n + 2 + d) - f (n + 1)) / (M * f (n + 2 + d) * f (n + 1)) =
          1 / (M * f (n + 1)) - 1 / (M * f (n + 2 + d)) := by field_simp [hM, hfn1, hfnd]
      rw [hfrac]; ring

end EllipticInvRisingFactorialSum

/-! ### Concrete joint intended-domain witnesses at $p = 1/10$ -/

section Witnesses

private lemma qTheta_tenth_ne_zero_of_odd_div {n d : ℕ} (hn : n % 2 = 1) (hd : d % 2 = 1)
    (hnd : n ≠ d) : TauCeti.qTheta (1 / 10 : ℂ) ((n : ℂ) / (d : ℂ)) ≠ 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine (theta_ne_zero_iff (by norm_num) (div_ne_zero hn_ne hd_ne)).mpr fun k hk ↦ ?_
  have hreal : (n : ℝ) / (d : ℝ) = (1 / 10 : ℝ) ^ k :=
    Complex.ofReal_inj.mp (by push_cast; exact hk)
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, one_div, inv_pow] at hreal
    have hnat_r : ((n * 10 ^ m : ℕ) : ℝ) = (d : ℝ) := by
      push_cast; have h10m : (10 : ℝ) ^ m ≠ 0 := by positivity
      have hd_r : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      field_simp at hreal; linarith
    have hnat : n * 10 ^ m = d := Nat.cast_injective hnat_r
    cases m with
    | zero => exact hnd (by simpa using hnat)
    | succ m => have hd_even : d % 2 = 0 := by rw [← hnat, pow_succ, ← mul_assoc]; omega
                omega
  | negSucc m =>
    rw [zpow_negSucc, one_div, inv_pow, inv_inv] at hreal
    have hnat_r : (n : ℝ) = ((d * 10 ^ (m + 1) : ℕ) : ℝ) := by
      push_cast; have hd_r : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      field_simp at hreal; exact hreal
    have hnat : n = d * 10 ^ (m + 1) := Nat.cast_injective hnat_r
    have hn_even : n % 2 = 0 := by rw [hnat, pow_succ, ← mul_assoc]; omega
    omega

private lemma qTheta_tenth_q_pow_ne_zero {z : ℂ} {m : ℕ} (hm : m ≠ 0) (hz : z = m) :
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 3 : ℂ) ^ z) ≠ 0 := by
  rw [show (1 / 3 : ℂ) ^ z = ((1 : ℕ) : ℂ) / ((3 ^ m : ℕ) : ℂ) by
    rw [hz, Complex.cpow_natCast]; push_cast; simp [one_div]]
  refine qTheta_tenth_ne_zero_of_odd_div rfl (by simp [Nat.pow_mod]) ?_
  have h3m : 1 < 3 ^ m := one_lt_pow₀ (by norm_num) hm; omega

private lemma qTheta_tenth_c_q_pow_ne_zero {c : ℕ} (hc : c % 2 = 1) (hc1 : 1 < c)
    {z : ℂ} {m : ℕ} (hz : z = m) :
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / (c : ℂ)) * (1 / 3 : ℂ) ^ z) ≠ 0 := by
  rw [show (1 / (c : ℂ)) * (1 / 3 : ℂ) ^ z = ((1 : ℕ) : ℂ) / ((c * 3 ^ m : ℕ) : ℂ) by
    rw [hz, Complex.cpow_natCast]; push_cast; simp [one_div]; ring]
  refine qTheta_tenth_ne_zero_of_odd_div rfl ?_ ?_
  · have hpow : 3 ^ m % 2 = 1 := by simp [Nat.pow_mod]
    rw [Nat.mul_mod, hc, hpow]
  · have h3m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num); nlinarith

private lemma qTheta_tenth_ab_q_pow_ne_zero {z : ℂ} {m : ℤ} (hz : z = m) :
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ z / (1 / 7 : ℂ)) ≠ 0 := by
  rw [hz, Complex.cpow_intCast]
  cases m with
  | ofNat k =>
    rw [show (1 / 5 : ℂ) * (1 / 3 : ℂ) ^ Int.ofNat k / (1 / 7 : ℂ) =
        ((7 : ℕ) : ℂ) / ((5 * 3 ^ k : ℕ) : ℂ) by
      rw [Int.ofNat_eq_natCast, zpow_natCast]; push_cast; simp [one_div]; ring]
    refine qTheta_tenth_ne_zero_of_odd_div (by norm_num) ?_ ?_
    · have hpow : 3 ^ k % 2 = 1 := by simp [Nat.pow_mod]
      rw [Nat.mul_mod, hpow]
    · intro heq; have hdvd : 5 ∣ 7 := heq ▸ dvd_mul_right 5 (3 ^ k); omega
  | negSucc k =>
    rw [show (1 / 5 : ℂ) * (1 / 3 : ℂ) ^ Int.negSucc k / (1 / 7 : ℂ) =
        ((7 * 3 ^ (k + 1) : ℕ) : ℂ) / ((5 : ℕ) : ℂ) by
      rw [zpow_negSucc]; push_cast; simp [one_div]; ring]
    refine qTheta_tenth_ne_zero_of_odd_div ?_ (by norm_num) ?_
    · have hpow : 3 ^ (k + 1) % 2 = 1 := by simp [Nat.pow_mod]
      rw [Nat.mul_mod, hpow]
    · intro heq
      have h3k : 5 ∣ 3 ^ (k + 1) :=
        (by decide : Nat.Coprime 5 7).dvd_of_dvd_mul_left (heq ▸ dvd_refl _)
      have hpow5 : 3 ^ (k + 1) % 5 ≠ 0 := by
        induction k with
        | zero => norm_num
        | succ k ih => rw [pow_succ, Nat.mul_mod]; omega
      omega

private lemma witness10_ellipticNumber_ne_zero (m n z : ℕ) (hz : z ≠ 0) :
    ellipticNumber ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (m : ℂ))
      ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ (n : ℂ)) (1 / 3) (1 / 10) (z : ℂ) ≠ 0 := by
  have hq : (1 / 3 : ℂ) ≠ 0 := by norm_num
  rw [ellipticNumber_def,
    mul_cpow_eq_et hq (by push_cast; ring : (m : ℂ) + (z : ℂ) = ((m + z : ℕ) : ℂ)),
    mul_cpow_two_eq_et hq (by push_cast; ring : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ)),
    mul_cpow_div_cpow_et hq (by push_cast; ring : (m : ℂ) - (n : ℂ) = (((m : ℤ) - n : ℤ) : ℂ)),
    mul_cpow_one_eq_et hq (by push_cast; ring : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ)),
    mul_cpow_eq_et hq (by push_cast; ring : (n : ℂ) + ((z : ℂ) + 1) = ((n + z + 1 : ℕ) : ℂ)),
    mul_cpow_mul_div_cpow_et hq
      (by push_cast; ring : (m : ℂ) + ((z : ℂ) - 1) - (n : ℂ) = (((m : ℤ) + z - 1 - n : ℤ) : ℂ))]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (qTheta_tenth_q_pow_ne_zero hz rfl)
      (qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) rfl))
      (qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_tenth_ab_q_pow_ne_zero rfl))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by simpa using qTheta_tenth_q_pow_ne_zero (z := (1 : ℂ)) one_ne_zero (by norm_num))
      (qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) rfl))
      (qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_tenth_ab_q_pow_ne_zero rfl))

private lemma witness10_base_ellipticNumber_ne_zero {z : ℂ} (m : ℕ) (hm : m ≠ 0)
    (hz : z = (m : ℂ)) :
    ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 10) z ≠ 0 := by
  have h := witness10_ellipticNumber_ne_zero 0 0 m hm
  rwa [Nat.cast_zero, Complex.cpow_zero, mul_one, mul_one, ← hz] at h

private lemma witness10_ellipticWeight_one_ne_zero :
    ellipticWeight (1 / 5) (1 / 7) (1 / 3) (1 / 10) 1 ≠ 0 := by
  have ht1 : TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (2 * (1 : ℂ) + 1)) ≠ 0 :=
    qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) (m := 3) (by norm_num)
  have ht2 : TauCeti.qTheta (1 / 10 : ℂ) ((1 / 7 : ℂ) * (1 / 3 : ℂ)) ≠ 0 := by
    simpa [Complex.cpow_one] using
      qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (z := 1) (m := 1)
        (by norm_num)
  have ht3 : TauCeti.qTheta (1 / 10 : ℂ) ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ 2) ≠ 0 := by
    simpa [Complex.cpow_two] using
      qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (z := 2) (m := 2)
        (by norm_num)
  have ht4 : TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ)⁻¹ / (1 / 7 : ℂ)) ≠ 0 := by
    simpa [Complex.cpow_neg_one] using
      qTheta_tenth_ab_q_pow_ne_zero (z := -1) (m := -1) (by norm_num)
  have ht5 : TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) / (1 / 7 : ℂ)) ≠ 0 := by
    simpa using qTheta_tenth_ab_q_pow_ne_zero (z := 0) (m := 0) (by norm_num)
  have hd1 : TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ)) ≠ 0 := by
    simpa [Complex.cpow_one] using
      qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) (z := 1) (m := 1)
        (by norm_num)
  have hd2 : TauCeti.qTheta (1 / 10 : ℂ) ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ ((1 : ℂ) + 1)) ≠ 0 :=
    qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 2) (by norm_num)
  have hd3 : TauCeti.qTheta (1 / 10 : ℂ) ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ ((1 : ℂ) + 2)) ≠ 0 :=
    qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 3) (by norm_num)
  have hd4 : TauCeti.qTheta (1 / 10 : ℂ)
      ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ ((1 : ℂ) - 1) / (1 / 7 : ℂ)) ≠ 0 :=
    qTheta_tenth_ab_q_pow_ne_zero (m := 0) (by norm_num)
  have hd5 : TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (1 : ℂ) / (1 / 7 : ℂ)) ≠ 0 :=
    qTheta_tenth_ab_q_pow_ne_zero (m := 1) (by norm_num)
  rw [ellipticWeight_def]
  exact mul_ne_zero
    (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ht1 ht2) ht3) ht4) ht5)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) hd4) hd5))
    (cpow_ne_zero_et (by norm_num) 1)

private lemma witness10_odd_theta_bundle (k : ℕ) :
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (2 * (k : ℂ) + 1)) ≠ 0 ∧
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ ((k : ℂ) + 1)) ≠ 0 ∧
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ ((k : ℂ) + 2)) ≠ 0 ∧
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ ((k : ℂ) + 3)) ≠ 0 ∧
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ ((k : ℂ) - 1) / (1 / 7 : ℂ)) ≠ 0 ∧
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (k : ℂ) / (1 / 7 : ℂ)) ≠ 0 ∧
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ ((k : ℂ) + 1) / (1 / 7 : ℂ)) ≠ 0 :=
  ⟨qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num)
      (z := 2 * (k : ℂ) + 1) (m := 2 * k + 1) (by push_cast; ring),
    qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num)
      (z := (k : ℂ) + 1) (m := k + 1) (by push_cast; ring),
    qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num)
      (z := (k : ℂ) + 2) (m := k + 2) (by push_cast; ring),
    qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num)
      (z := (k : ℂ) + 3) (m := k + 3) (by push_cast; ring),
    qTheta_tenth_ab_q_pow_ne_zero (z := (k : ℂ) - 1) (m := (k : ℤ) - 1) (by push_cast; ring),
    qTheta_tenth_ab_q_pow_ne_zero (z := (k : ℂ)) (m := (k : ℤ)) (by push_cast; ring),
    qTheta_tenth_ab_q_pow_ne_zero (z := (k : ℂ) + 1) (m := (k : ℤ) + 1) (by push_cast; ring)⟩

private lemma witness10_rising_theta_bundle (k m : ℕ) :
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ ((k : ℂ) + 1)) ≠ 0 ∧
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ ((k : ℂ) - 1) / (1 / 7 : ℂ)) ≠ 0 ∧
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ ((k : ℂ) + (m : ℂ) + 2)) ≠ 0 ∧
    TauCeti.qTheta (1 / 10 : ℂ)
      ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ ((k : ℂ) + (m : ℂ)) / (1 / 7 : ℂ)) ≠ 0 ∧
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (2 * (k : ℂ) + 1)) ≠ 0 ∧
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ ((k : ℂ) + 2)) ≠ 0 ∧
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (k : ℂ) / (1 / 7 : ℂ)) ≠ 0 :=
  ⟨qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num)
      (z := (k : ℂ) + 1) (m := k + 1) (by push_cast; ring),
    qTheta_tenth_ab_q_pow_ne_zero (z := (k : ℂ) - 1) (m := (k : ℤ) - 1) (by push_cast; ring),
    qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num)
      (z := (k : ℂ) + (m : ℂ) + 2) (m := k + m + 2) (by push_cast; ring),
    qTheta_tenth_ab_q_pow_ne_zero (z := (k : ℂ) + (m : ℂ)) (m := (k : ℤ) + m) (by push_cast; ring),
    qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num)
      (z := 2 * (k : ℂ) + 1) (m := 2 * k + 1) (by push_cast; ring),
    qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num)
      (z := (k : ℂ) + 2) (m := k + 2) (by push_cast; ring),
    qTheta_tenth_ab_q_pow_ne_zero (z := (k : ℂ)) (m := (k : ℤ)) (by push_cast; ring)⟩

/-- Joint intended-domain witness for `elliptic_odd_telescoping` at $p = 1/10$, $q = 1/3$,
$a = 1/5$, $b = 1/7$, and $n = 2$, certifying all nonvanishing hypotheses and the identity. -/
theorem elliptic_odd_telescoping_witness :
    let a : ℂ := 1 / 5; let b : ℂ := 1 / 7; let q : ℂ := 1 / 3; let p : ℂ := 1 / 10; let n : ℕ := 2
    ‖p‖ < 1 ∧ p ≠ 0 ∧ TauCeti.qTheta p q ≠ 0 ∧ TauCeti.qTheta p (a * q ^ 3) ≠ 0 ∧
      (∀ k ≤ n, TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0 ∧
        TauCeti.qTheta p (b * q ^ ((k : ℂ) + 1)) ≠ 0 ∧
        TauCeti.qTheta p (b * q ^ ((k : ℂ) + 2)) ≠ 0 ∧
        TauCeti.qTheta p (b * q ^ ((k : ℂ) + 3)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ ((k : ℂ) - 1) / b) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ (k : ℂ) / b) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ ((k : ℂ) + 1) / b) ≠ 0) ∧
      ellipticWeight a b q p 1 * ellipticNumber a b q p ((n : ℂ) + 1) *
        ellipticNumber (a * q ^ 2) (b * q) q p ((n : ℂ) + 1) ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), ellipticWeight a b q p (k : ℂ) *
          (ellipticNumber a b q p ((k : ℂ) + 1) *
            ellipticNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q p 2 - 1) =
        ellipticWeight a b q p 1 * ellipticNumber a b q p ((n : ℂ) + 1) *
          ellipticNumber (a * q ^ 2) (b * q) q p ((n : ℂ) + 1) := by
  intro a b q p n; have hp : ‖p‖ < 1 := by simp only [p]; norm_num
  have hqθ : TauCeti.qTheta p q ≠ 0 := by
    simpa [p, q] using qTheta_tenth_q_pow_ne_zero (z := (1 : ℂ)) one_ne_zero (by norm_num)
  have haq3 : TauCeti.qTheta p (a * q ^ 3) ≠ 0 := by
    have h := qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) (m := 3)
      (z := ((3 : ℕ) : ℂ)) rfl
    rwa [Complex.cpow_natCast] at h
  have hk : ∀ k ≤ n, _ := fun k _ ↦ witness10_odd_theta_bundle k
  have hn3 : ellipticNumber a b q p ((n : ℂ) + 1) ≠ 0 :=
    witness10_base_ellipticNumber_ne_zero 3 (by norm_num) (by simp only [n]; norm_num)
  have hn3s : ellipticNumber (a * q ^ 2) (b * q) q p ((n : ℂ) + 1) ≠ 0 := by
    simpa [a, b, q, p, n, Complex.cpow_two, Complex.cpow_one,
      show (2 : ℂ) + 1 = ((3 : ℕ) : ℂ) by norm_num] using
      witness10_ellipticNumber_ne_zero 2 1 3 (by norm_num)
  exact ⟨hp, by simp only [p]; norm_num, hqθ, haq3, hk,
    mul_ne_zero (mul_ne_zero witness10_ellipticWeight_one_ne_zero hn3) hn3s,
    elliptic_odd_telescoping hp (by norm_num) (by norm_num) (by norm_num) hqθ haq3 n hk⟩

/-- Joint intended-domain witness for `elliptic_rising_factorial_sum` at $p = 1/10$, $q = 1/3$,
$a = 1/5$, $b = 1/7$, $n = 2$, and $m = 2$, certifying all nonvanishing hypotheses and the sum. -/
theorem elliptic_rising_factorial_sum_witness :
    let a : ℂ := 1 / 5; let b : ℂ := 1 / 7; let q : ℂ := 1 / 3; let p : ℂ := 1 / 10
    let n : ℕ := 2; let m : ℕ := 2
    ‖p‖ < 1 ∧ p ≠ 0 ∧
      (∀ k ≤ n, TauCeti.qTheta p (b * q ^ ((k : ℂ) + 1)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ ((k : ℂ) - 1) / b) ≠ 0 ∧
        TauCeti.qTheta p (b * q ^ ((k : ℂ) + (m : ℂ) + 2)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ ((k : ℂ) + (m : ℂ)) / b) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0 ∧
        TauCeti.qTheta p (b * q ^ ((k : ℂ) + 2)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ (k : ℂ) / b) ≠ 0) ∧
      (∏ j ∈ Finset.Icc 1 (m + 1), ellipticNumber a b q p ((n : ℂ) + (j : ℂ))) ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), ellipticWeight a b q p (k : ℂ) *
          ellipticNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q p ((m : ℂ) + 1) *
          (∏ j ∈ Finset.Icc 1 m, ellipticNumber a b q p ((k : ℂ) + (j : ℂ))) =
        ∏ j ∈ Finset.Icc 1 (m + 1), ellipticNumber a b q p ((n : ℂ) + (j : ℂ)) := by
  intro a b q p n m; have hp : ‖p‖ < 1 := by simp only [p]; norm_num
  have hk : ∀ k ≤ n, _ := fun k _ ↦ witness10_rising_theta_bundle k m
  have hrhs : (∏ j ∈ Finset.Icc 1 (m + 1), ellipticNumber a b q p ((n : ℂ) + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ witness10_base_ellipticNumber_ne_zero (n + j)
      (by have h1 := (Finset.mem_Icc.mp hj).1; omega) (by push_cast; rfl)
  exact ⟨hp, by simp only [p]; norm_num, hk, hrhs,
    elliptic_rising_factorial_sum hp (by norm_num) (by norm_num) (by norm_num) n m hk⟩

/-- Joint intended-domain witness for `elliptic_even_sum` at $p = 1/10$, $q = 1/3$, $a = 1/5$,
$b = 1/7$, and $n = 2$, certifying all nonvanishing hypotheses and the summation identity. -/
theorem elliptic_even_sum_witness :
    let a : ℂ := 1 / 5; let b : ℂ := 1 / 7; let q : ℂ := 1 / 3; let p : ℂ := 1 / 10; let n : ℕ := 2
    ‖p‖ < 1 ∧ p ≠ 0 ∧
      (∀ k < n, TauCeti.qTheta p (b * q ^ ((k : ℂ) + 1)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ ((k : ℂ) - 1) / b) ≠ 0 ∧
        TauCeti.qTheta p (b * q ^ ((k : ℂ) + 3)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ ((k : ℂ) + 1) / b) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0 ∧
        TauCeti.qTheta p (b * q ^ ((k : ℂ) + 2)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ (k : ℂ) / b) ≠ 0) ∧
      ellipticNumber a b q p (n : ℂ) * ellipticNumber a b q p ((n : ℂ) + 1) ≠ 0 ∧
      ∑ k ∈ Finset.Icc 1 n, ellipticWeight a b q p ((k : ℂ) - 1) *
          ellipticNumber (a * q ^ (2 * (k : ℂ) - 2)) (b * q ^ ((k : ℂ) - 1)) q p 2 *
          ellipticNumber a b q p (k : ℂ) =
        ellipticNumber a b q p (n : ℂ) * ellipticNumber a b q p ((n : ℂ) + 1) := by
  intro a b q p n; have hp : ‖p‖ < 1 := by simp only [p]; norm_num
  have hk := fun k (_ : k < n) ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := witness10_rising_theta_bundle k 1
    rw [Nat.cast_one, show (k : ℂ) + 1 + 2 = (k : ℂ) + 3 by ring] at h3; rw [Nat.cast_one] at h4
    exact And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 (And.intro h5 (And.intro h6 h7)))))
  have hrhs : ellipticNumber a b q p (n : ℂ) * ellipticNumber a b q p ((n : ℂ) + 1) ≠ 0 :=
    mul_ne_zero (witness10_base_ellipticNumber_ne_zero n (by decide) rfl)
      (witness10_base_ellipticNumber_ne_zero (n + 1) (by decide) (by push_cast; rfl))
  exact ⟨hp, by simp only [p]; norm_num, hk, hrhs,
    elliptic_even_sum hp (by norm_num) (by norm_num) (by norm_num) n hk⟩

/-- Joint intended-domain witness for `elliptic_m3_rising_sum` at $p = 1/10$, $q = 1/3$,
$a = 1/5$, $b = 1/7$, and $n = 2$, certifying all nonvanishing hypotheses and the identity. -/
theorem elliptic_m3_rising_sum_witness :
    let a : ℂ := 1 / 5; let b : ℂ := 1 / 7; let q : ℂ := 1 / 3; let p : ℂ := 1 / 10; let n : ℕ := 2
    ‖p‖ < 1 ∧ p ≠ 0 ∧
      (∀ k < n, TauCeti.qTheta p (b * q ^ ((k : ℂ) + 1)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ ((k : ℂ) - 1) / b) ≠ 0 ∧
        TauCeti.qTheta p (b * q ^ ((k : ℂ) + 4)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ ((k : ℂ) + 2) / b) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0 ∧
        TauCeti.qTheta p (b * q ^ ((k : ℂ) + 2)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ (k : ℂ) / b) ≠ 0) ∧
      ellipticNumber a b q p (n : ℂ) * ellipticNumber a b q p ((n : ℂ) + 1) *
        ellipticNumber a b q p ((n : ℂ) + 2) ≠ 0 ∧
      ∑ k ∈ Finset.Icc 1 n, ellipticWeight a b q p ((k : ℂ) - 1) *
          ellipticNumber (a * q ^ (2 * (k : ℂ) - 2)) (b * q ^ ((k : ℂ) - 1)) q p 3 *
          ellipticNumber a b q p (k : ℂ) * ellipticNumber a b q p ((k : ℂ) + 1) =
        ellipticNumber a b q p (n : ℂ) * ellipticNumber a b q p ((n : ℂ) + 1) *
          ellipticNumber a b q p ((n : ℂ) + 2) := by
  intro a b q p n; have hp : ‖p‖ < 1 := by simp only [p]; norm_num
  have hk := fun k (_ : k < n) ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := witness10_rising_theta_bundle k 2
    rw [Nat.cast_ofNat, show (k : ℂ) + 2 + 2 = (k : ℂ) + 4 by ring] at h3; rw [Nat.cast_ofNat] at h4
    exact And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 (And.intro h5 (And.intro h6 h7)))))
  have hrhs : ellipticNumber a b q p (n : ℂ) * ellipticNumber a b q p ((n : ℂ) + 1) *
      ellipticNumber a b q p ((n : ℂ) + 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (witness10_base_ellipticNumber_ne_zero n (by decide) rfl)
      (witness10_base_ellipticNumber_ne_zero (n + 1) (by decide) (by push_cast; rfl)))
      (witness10_base_ellipticNumber_ne_zero (n + 2) (by decide) (by push_cast; rfl))
  exact ⟨hp, by simp only [p]; norm_num, hk, hrhs,
    elliptic_m3_rising_sum hp (by norm_num) (by norm_num) (by norm_num) n hk⟩

/-- Joint intended-domain witness for `elliptic_inv_rising_factorial_sum` at $p = 1/10$, $q = 1/3$,
$a = 1/5$, $b = 1/7$, $n = 2$, and $m = 2$, certifying all nonvanishing hypotheses and the sum. -/
theorem elliptic_inv_rising_factorial_sum_witness :
    let a : ℂ := 1 / 5; let b : ℂ := 1 / 7; let q : ℂ := 1 / 3; let p : ℂ := 1 / 10
    let n : ℕ := 2; let m : ℕ := 2
    ‖p‖ < 1 ∧ p ≠ 0 ∧ (∀ r ∈ Finset.Icc 1 (n + m), ellipticNumber a b q p (r : ℂ) ≠ 0) ∧
      (∀ k ∈ Finset.Icc 1 n, TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0) ∧
      ellipticFactorial a b q p m ≠ 0 ∧
      (∏ j ∈ Finset.Icc 1 m, ellipticNumber a b q p ((n : ℂ) + (j : ℂ))) ≠ 0 ∧
      ∑ k ∈ Finset.Icc 1 n, (ellipticWeight a b q p (k : ℂ) *
          ellipticNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q p (m : ℂ)) /
          (∏ j ∈ Finset.range (m + 1), ellipticNumber a b q p ((k : ℂ) + (j : ℂ))) =
        1 / ellipticFactorial a b q p m -
          1 / (∏ j ∈ Finset.Icc 1 m, ellipticNumber a b q p ((n : ℂ) + (j : ℂ))) := by
  intro a b q p n m; have hp : ‖p‖ < 1 := by simp only [p]; norm_num
  have hne : ∀ r ∈ Finset.Icc 1 (n + m), ellipticNumber a b q p (r : ℂ) ≠ 0 := fun r hr ↦
    witness10_base_ellipticNumber_ne_zero r (by have h1 := (Finset.mem_Icc.mp hr).1; omega) rfl
  have hak : ∀ k ∈ Finset.Icc 1 n, TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0 :=
    fun k _ ↦ (witness10_odd_theta_bundle k).1
  have hfac : ellipticFactorial a b q p m ≠ 0 := by
    rw [ellipticFactorial_def]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hne j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 (by omega)⟩)
  have hprod : (∏ j ∈ Finset.Icc 1 m, ellipticNumber a b q p ((n : ℂ) + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      rw [← Nat.cast_add]; exact hne (n + j) (Finset.mem_Icc.mpr
        ⟨by have h1 := (Finset.mem_Icc.mp hj).1; omega,
         by have h2 := (Finset.mem_Icc.mp hj).2; omega⟩)
  exact ⟨hp, by simp only [p]; norm_num, hne, hak, hfac, hprod,
    elliptic_inv_rising_factorial_sum hp (by norm_num) (by norm_num) (by norm_num) n m hne hak⟩

end Witnesses

end Papers.arxiv_2310_20219
