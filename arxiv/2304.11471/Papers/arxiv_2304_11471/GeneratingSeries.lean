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

public import PaperLib.RingTheory.PowerSeries.OddQuotient
public import Papers.arxiv_2304_11471.Defs

/-!
# Formal Exponential Generating Series for $u(n)$ and $v(n)$

This module formalizes the formal exponential generating functions $U(t)$ and $V(t)$ of Romik's
auxiliary sequences $u(n)$ and $v(n)$ and their formal quotient and squaring identities from
Sections 1--2 of Krattenthaler and Müller (`arXiv:2304.11471`) under standard Lean axioms.

## Main declarations

* `seriesUOf`, `seriesF1`, `seriesF3`, `seriesU`, `seriesVOf`, `seriesV`: formal exponential
  generating functions for $u(n)$, $v(n)$, $\Pi_1(n)$, and $\Pi_3(n)$.
* `seriesF3_mul_seriesU`, `seriesU_eq_seriesF1_mul_inv`, `seriesVOf_sq`, `seriesV_sq_eq_seriesF3`,
  `coeff_seriesVOf_eq_genRecV`: formal power-series quotient and squaring identities.

## Source correspondence

* `main.tex` (`arXiv:2304.11471`, Sections 1--2):
  * `\eqref{eq:u-def}`: `seriesUOf`, `seriesF1`, `seriesF3`, `seriesU`, `seriesF3_mul_seriesU`,
    `seriesU_eq_seriesF1_mul_inv`.
  * `\eqref{eq:v-def}`, `\eqref{eq:vxdef}`: `seriesVOf`, `seriesV`, `seriesVOf_sq`,
    `seriesV_sq_eq_seriesF3`, `coeff_seriesVOf_eq_genRecV`.

## Formalization Notes

None.
-/

public section

open scoped Finset Nat PowerSeries

namespace Papers.arxiv_2304_11471

/-- The odd formal exponential generating function
$U_y(t) = \sum_{j \ge 0} \frac{y(j)}{(2j + 1)!} t^{2j + 1}$ over a field `K`. -/
noncomputable def seriesUOf (K : Type*) [Field K] (y : ℕ → ℤ) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Odd n then (y (n / 2) : K) / (n ! : K) else 0

/-- Definitional expansion of `seriesUOf`. -/
theorem seriesUOf_def (K : Type*) [Field K] (y : ℕ → ℤ) :
    seriesUOf K y =
      PowerSeries.mk fun n ↦ if Odd n then (y (n / 2) : K) / (n ! : K) else 0 := by
  rfl

@[simp]
theorem coeff_seriesUOf (K : Type*) [Field K] (y : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff n (seriesUOf K y) =
      if Odd n then (y (n / 2) : K) / (n ! : K) else 0 := by
  simp [seriesUOf]

/-- The odd formal power series $\sum_{j \ge 0} \frac{\Pi_1(j)}{(2j + 1)!} t^{2j + 1}$. -/
noncomputable def seriesF1 (K : Type*) [Field K] : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Odd n then (pi1 (n / 2) : K) / (n ! : K) else 0

@[simp]
theorem coeff_seriesF1 (K : Type*) [Field K] (n : ℕ) :
    PowerSeries.coeff n (seriesF1 K) =
      if Odd n then (pi1 (n / 2) : K) / (n ! : K) else 0 := by
  simp [seriesF1]

/-- The even formal power series $\sum_{j \ge 0} \frac{\Pi_3(j)}{(2j)!} t^{2j}$. -/
noncomputable def seriesF3 (K : Type*) [Field K] : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Even n then (pi3 (n / 2) : K) / (n ! : K) else 0

@[simp]
theorem coeff_seriesF3 (K : Type*) [Field K] (n : ℕ) :
    PowerSeries.coeff n (seriesF3 K) =
      if Even n then (pi3 (n / 2) : K) / (n ! : K) else 0 := by
  simp [seriesF3]

/-- Romik's formal exponential generating function
$U(t) = \sum_{n \ge 0} \frac{u(n)}{(2n + 1)!} t^{2n + 1}$. -/
noncomputable def seriesU (K : Type*) [Field K] : K⟦X⟧ :=
  seriesUOf K romikU

/-- Definitional expansion of `seriesU`. -/
theorem seriesU_def (K : Type*) [Field K] : seriesU K = seriesUOf K romikU := by
  rfl

/-- The even formal exponential generating function
$\sum_{n \ge 0} \frac{v_x(n)}{2^n (2n)!} t^{2n}$ over a field `K`. -/
noncomputable def seriesVOf (K : Type*) [Field K] (x : ℕ → ℤ) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if Even n then (genRecV x (n / 2) : K) / ((2 : K) ^ (n / 2) * (n ! : K)) else 0

@[simp]
theorem coeff_seriesVOf (K : Type*) [Field K] (x : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff n (seriesVOf K x) =
      if Even n then (genRecV x (n / 2) : K) / ((2 : K) ^ (n / 2) * (n ! : K)) else 0 := by
  simp [seriesVOf]

/-- Romik's formal exponential generating function
$V(t) = \sum_{n \ge 0} \frac{v(n)}{2^n (2n)!} t^{2n}$. -/
noncomputable def seriesV (K : Type*) [Field K] : K⟦X⟧ :=
  seriesVOf K (fun j ↦ (pi3 j : ℤ))

/-- Definitional expansion of `seriesV`. -/
theorem seriesV_def (K : Type*) [Field K] :
    seriesV K = seriesVOf K (fun j ↦ (pi3 j : ℤ)) := by
  rfl

/-- Every `seriesUOf K y` is an odd formal power series. -/
theorem isOdd_seriesUOf (K : Type*) [Field K] (y : ℕ → ℤ) : (seriesUOf K y).IsOdd := by
  intro n hn
  rw [coeff_seriesUOf, ite_eq_right (Nat.not_odd_iff_even.mpr hn)]

@[simp]
theorem constantCoeff_seriesUOf (K : Type*) [Field K] (y : ℕ → ℤ) :
    PowerSeries.constantCoeff (seriesUOf K y) = 0 :=
  (isOdd_seriesUOf K y).constantCoeff_eq_zero

/-- The linear coefficient of `seriesUOf K y` equals `y 0`. -/
theorem coeff_one_seriesUOf (K : Type*) [Field K] (y : ℕ → ℤ) :
    PowerSeries.coeff 1 (seriesUOf K y) = (y 0 : K) := by
  simp [odd_one]

/-- Cauchy product coefficient formula for formal power series over `Finset.range (n + 1)`. -/
theorem coeff_mul_eq_sum_range {R : Type*} [Semiring R] (f g : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j f * PowerSeries.coeff (n - j) g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g) n]

/-- Formal power series identity
$\left(\sum_{j \ge 0} \frac{\Pi_3(j)}{(2j)!} t^{2j}\right) U(t) =
\sum_{n \ge 0} \frac{\Pi_1(n)}{(2n + 1)!} t^{2n + 1}$. -/
theorem seriesF3_mul_seriesU (K : Type*) [Field K] [CharZero K] :
    seriesF3 K * seriesU K = seriesF1 K := by
  ext k
  rw [coeff_mul_eq_sum_range, coeff_seriesF1]
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨n, rfl⟩
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr ⟨a, rfl⟩)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rcases Nat.even_or_odd j with ⟨b, rfl⟩ | hj_odd
    · have hsub_even : Even (a + a - (b + b)) := ⟨a - b, by omega⟩
      simp [seriesU_def, Nat.not_odd_iff_even.mpr hsub_even]
    · simp [Nat.not_even_iff_odd.mpr hj_odd]
  · rw [ite_eq_left (by simp), show (2 * n + 1) / 2 = n by omega]
    have hinj : Set.InjOn (fun m : ℕ ↦ 2 * (n - m)) ↑(Finset.range (n + 1)) := fun a ha b hb h ↦ by
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at h
      omega
    have hsub : (Finset.range (n + 1)).image (fun m ↦ 2 * (n - m)) ⊆ Finset.range (2 * n + 2) := by
      intro j hj
      simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
      rcases hj with ⟨m, hm, rfl⟩
      omega
    have hbij :
        ∑ j ∈ Finset.range (2 * n + 1 + 1),
          PowerSeries.coeff j (seriesF3 K) * PowerSeries.coeff (2 * n + 1 - j) (seriesU K) =
          ∑ m ∈ Finset.range (n + 1),
            ((pi3 (n - m) : K) / ((2 * (n - m))! : K)) *
              ((romikU m : K) / ((2 * m + 1)! : K)) := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        have hrem : 2 * n + 1 - 2 * (n - m) = 2 * m + 1 := by omega
        rw [hrem, coeff_seriesF3, ite_eq_left (even_two_mul _),
          Nat.mul_div_cancel_left _ (by omega : 0 < 2), seriesU_def, coeff_seriesUOf,
          ite_eq_left (by simp), show (2 * m + 1) / 2 = m by omega]
      · intro j hj1 hj2
        rw [Finset.mem_range] at hj1
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hj2
        rcases Nat.even_or_odd j with ⟨a, rfl⟩ | hj_odd
        · exact absurd (by omega) (hj2 (n - a) (by omega))
        · simp [Nat.not_even_iff_odd.mpr hj_odd]
    rw [hbij]
    have hfac_ne : (((2 * n + 1)! : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff hfac_ne, Finset.sum_mul]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        ((pi3 (n - m) : K) / ((2 * (n - m))! : K)) * ((romikU m : K) / ((2 * m + 1)! : K)) *
          ((2 * n + 1)! : K) =
          ((2 * n + 1).choose (2 * m + 1) : K) * (pi3 (n - m) : K) * (romikU m : K) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hnat := Nat.add_choose_mul_factorial_mul_factorial (2 * (n - m)) (2 * m + 1)
      rw [show 2 * (n - m) + (2 * m + 1) = 2 * n + 1 by omega] at hnat
      have hch := congrArg (Nat.cast (R := K)) hnat
      push_cast at hch
      have h1 : (((2 * (n - m))! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (((2 * m + 1)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← hch]
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, Nat.sub_self, Nat.choose_self,
      pi3_zero, Nat.cast_one, mul_one, one_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hrec := congrArg (Int.cast (R := K)) (romikU_eq hn)
      push_cast at hrec
      rw [hrec, add_sub_cancel]

/-- Quotient representation $U(t) = F_1(t) F_3(t)^{-1}$ in formal power series. -/
theorem seriesU_eq_seriesF1_mul_inv (K : Type*) [Field K] [CharZero K] :
    seriesU K = seriesF1 K * (seriesF3 K)⁻¹ := by
  have hconst : PowerSeries.constantCoeff (seriesF3 K) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesF3]
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm, seriesF3_mul_seriesU]

/-- Squaring identity for `seriesVOf`: when $x(0) = 1$,
$\left(\sum_{n \ge 0} \frac{v_x(n)}{2^n (2n)!} t^{2n}\right)^2 =
\sum_{n \ge 0} \frac{x(n)}{(2n)!} t^{2n}$. -/
theorem seriesVOf_sq (K : Type*) [Field K] [CharZero K] {x : ℕ → ℤ} (hx0 : x 0 = 1) :
    (seriesVOf K x) ^ 2 =
      PowerSeries.mk fun n ↦ if Even n then (x (n / 2) : K) / (n ! : K) else 0 := by
  ext k
  rw [sq, coeff_mul_eq_sum_range, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨a, rfl⟩
  · rw [ite_eq_left (by simp), show (n + n) / 2 = n by omega, show n + n = 2 * n by omega]
    have hinj : Set.InjOn (fun m : ℕ ↦ 2 * m) ↑(Finset.range (n + 1)) := fun a _ b _ h ↦ by
      dsimp only at h
      omega
    have hsub : (Finset.range (n + 1)).image (fun m ↦ 2 * m) ⊆ Finset.range (2 * n + 1) := by
      intro j hj
      simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
      rcases hj with ⟨m, hm, rfl⟩
      omega
    have hbij :
        ∑ j ∈ Finset.range (2 * n + 1),
          PowerSeries.coeff j (seriesVOf K x) * PowerSeries.coeff (2 * n - j) (seriesVOf K x) =
          ∑ m ∈ Finset.range (n + 1),
            ((genRecV x m : K) / ((2 : K) ^ m * ((2 * m)! : K))) *
              ((genRecV x (n - m) : K) / ((2 : K) ^ (n - m) * ((2 * (n - m))! : K))) := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        have hrem : 2 * n - 2 * m = 2 * (n - m) := by omega
        rw [hrem, coeff_seriesVOf, coeff_seriesVOf, ite_eq_left (even_two_mul m),
          ite_eq_left (even_two_mul (n - m)), Nat.mul_div_cancel_left _ (by omega : 0 < 2),
          Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      · intro j hj1 hj2
        rw [Finset.mem_range] at hj1
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hj2
        rcases Nat.even_or_odd j with ⟨m, rfl⟩ | hj_odd
        · exact absurd (by omega) (hj2 m (by omega))
        · simp [Nat.not_even_iff_odd.mpr hj_odd]
    rw [hbij]
    have h2n_ne : (((2 * n)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2_ne : (2 : K) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hden_ne : (2 : K) ^ n * ((2 * n)! : K) ≠ 0 := mul_ne_zero h2_ne h2n_ne
    refine mul_right_cancel₀ hden_ne ?_
    have hrhs : (x n : K) / ((2 * n)! : K) * ((2 : K) ^ n * ((2 * n)! : K)) =
        (2 : K) ^ n * (x n : K) := by
      field_simp
    rw [Finset.sum_mul, hrhs]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        ((genRecV x m : K) / ((2 : K) ^ m * ((2 * m)! : K))) *
          ((genRecV x (n - m) : K) / ((2 : K) ^ (n - m) * ((2 * (n - m))! : K))) *
          ((2 : K) ^ n * ((2 * n)! : K)) =
          ((2 * n).choose (2 * m) : K) * (genRecV x m : K) * (genRecV x (n - m) : K) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hnat := Nat.add_choose_mul_factorial_mul_factorial (2 * (n - m)) (2 * m)
      rw [show 2 * (n - m) + 2 * m = 2 * n by omega] at hnat
      have hch := congrArg (Nat.cast (R := K)) hnat
      push_cast at hch
      have hpow : (2 : K) ^ n = (2 : K) ^ m * (2 : K) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hm)]
      have h1 : (((2 * m)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (((2 * (n - m))! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2m : (2 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      have h2nm : (2 : K) ^ (n - m) ≠ 0 := pow_ne_zero (n - m) (by norm_num)
      rw [← hch, hpow]
      field_simp
    rw [Finset.sum_congr rfl hterm]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hx0]
    · rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_self, genRecV_zero, Int.cast_one,
        mul_one, Nat.cast_one, one_mul, Finset.sum_range_eq_add_Ico _ hn, Nat.sub_zero, mul_zero,
        Nat.choose_zero_right, genRecV_zero, Int.cast_one, Nat.cast_one, one_mul, one_mul]
      have hrec := congrArg (Int.cast (R := K)) (two_mul_genRecV x hn)
      push_cast at hrec
      linear_combination hrec
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨a, rfl⟩)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rcases Nat.even_or_odd j with ⟨b, rfl⟩ | hj_odd
    · have hsub_odd : Odd (2 * a + 1 - (b + b)) := ⟨a - b, by omega⟩
      simp [Nat.not_even_iff_odd.mpr hsub_odd]
    · simp [Nat.not_even_iff_odd.mpr hj_odd]

/-- Squaring identity for Romik's $v$-series: $V(t)^2 = F_3(t)$. -/
theorem seriesV_sq_eq_seriesF3 (K : Type*) [Field K] [CharZero K] :
    (seriesV K) ^ 2 = seriesF3 K := by
  rw [seriesV_def, seriesVOf_sq K (x := fun j ↦ (pi3 j : ℤ)) (by simp)]
  ext n
  simp [seriesF3]

/-- Extraction of $v_x(n)$ from the $2n$-th coefficient of `seriesVOf K x`. -/
theorem coeff_seriesVOf_eq_genRecV (K : Type*) [Field K] [CharZero K] (x : ℕ → ℤ) (n : ℕ) :
    (genRecV x n : K) =
      (2 : K) ^ n * ((2 * n)! : K) * PowerSeries.coeff (2 * n) (seriesVOf K x) := by
  rw [coeff_seriesVOf, ite_eq_left (by simp),
    Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  have hden : (2 : K) ^ n * ((2 * n)! : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact (mul_div_cancel₀ _ hden).symm

end Papers.arxiv_2304_11471

end
