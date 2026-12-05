module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews, Ken
   Ono, Ajit Singh, "Hook lengths in self-conjugate partitions", arXiv:2312.02933,
   https://arxiv.org/abs/2312.02933, DOI: https://doi.org/10.1090/bproc/220. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02933.GeorgeLemma

/-!
# Formal Evaluation at $x = 1$, $\partial_x|_{x = 1}$ Calculus, and Coefficient Extraction

This module develops formal evaluation at $x = 1$ (`evalOne`) and $\partial_x|_{x = 1}$
differentiation (`evalDerivOne`) on bivariate formal power series `(Polynomial R)⟦X⟧` over an
arbitrary commutative ring `R`, computes the values and derivatives at $x = 1$ of
$((1 - x^2) q^m; q^m)_\infty$, $\mathrm{hStarSum1}(1 - x^2)$, and
$\mathrm{hStarSum2}(1 - x^2)$, and establishes coefficient extraction formulas for
$q^m / (1 - q^m)$ and $q^t / (1 + q^t)^2$ needed to deduce Theorem 1.2
from Theorem 1.1 in Amdeberhan–Andrews–Ono–Singh, *Hook lengths in
self-conjugate partitions* (`arXiv:2312.02933`).

## Main declarations

- `Papers.arxiv_2312_02933.evalOne`, `Papers.arxiv_2312_02933.evalDerivOne`: evaluation at
  $x = 1$ and $\partial_x|_{x = 1}$ differentiation on `(Polynomial R)⟦X⟧`, with Leibniz, power,
  `expand`, and `qPochInf` rules.
- `Papers.arxiv_2312_02933.evalOne_qPochInf_one_sub_sq`,
  `Papers.arxiv_2312_02933.evalDerivOne_qPochInf_one_sub_sq`,
  `Papers.arxiv_2312_02933.evalOne_hStarSum1_one_sub_sq`,
  `Papers.arxiv_2312_02933.evalOne_hStarSum2_one_sub_sq`,
  `Papers.arxiv_2312_02933.evalDerivOne_hStarSum2_one_sub_sq`: values and $\partial_x|_{x = 1}$
  derivatives of the bivariate $q$-series factors appearing in Theorem 1.1.
- `Papers.arxiv_2312_02933.coeff_X_pow_mul_invOfUnit_one_sub_X_pow`,
  `Papers.arxiv_2312_02933.coeff_X_pow_mul_invOfUnit_one_add_X_pow_sq`: coefficient extraction
  formulas for rational power-series multipliers in Theorem 1.2.

## Source correspondence

Source file: `Self-ConjugatePartitions_revision.tex` (Section 3.3,
`arXiv:2312.02933`):

- Supporting formal $\partial_x|_{x = 1}$ differentiation and rational coefficient extraction for
  `\label{ExactFormula}`: `evalOne`, `evalDerivOne`, `evalOne_qPochInf_one_sub_sq`,
  `evalDerivOne_qPochInf_one_sub_sq`, `evalOne_hStarSum1_one_sub_sq`,
  `evalOne_hStarSum2_one_sub_sq`, `evalDerivOne_hStarSum2_one_sub_sq`,
  `coeff_X_pow_mul_invOfUnit_one_sub_X_pow`, `coeff_X_pow_mul_invOfUnit_one_add_X_pow_sq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_02933

open PowerSeries QAnalogue

section FormalDiffDefs

/-- Evaluation at $x = 1$ on bivariate formal power series `(Polynomial R)⟦X⟧ →+* R⟦X⟧`,
applied coefficientwise to each polynomial coefficient. -/
noncomputable def evalOne (R : Type*) [CommRing R] : (Polynomial R)⟦X⟧ →+* R⟦X⟧ :=
  map (Polynomial.evalRingHom 1)

/-- Formal $\partial_x|_{x = 1}$ differentiation operator `(Polynomial R)⟦X⟧ →ₗ[R] R⟦X⟧`,
differentiating each polynomial coefficient in $x$ and evaluating at $x = 1$. -/
noncomputable def evalDerivOne (R : Type*) [CommRing R] : (Polynomial R)⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun f := mk fun n ↦ (Polynomial.derivative (coeff n f)).eval 1
  map_add' f g := by ext n; simp
  map_smul' r f := by
    ext n
    rw [RingHom.id_apply, coeff_mk, coeff_smul, coeff_smul, coeff_mk, smul_eq_mul,
      Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

end FormalDiffDefs

section FormalDiffAtOne

variable {R : Type*} [CommRing R]

private lemma coeff_eq_of_X_pow_dvd_sub'' {f g : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have h0 : coeff n (f - g) = 0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

private lemma constantCoeff_qPochhammer_eq_one' {a q : R⟦X⟧} (ha : constantCoeff a = 0) (k : ℕ) :
    constantCoeff (qPochhammer a q k) = 1 := by
  rw [qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp [ha]

private lemma map_invOfUnit' {S : Type*} [CommRing S] (φ : R →+* S) {f : R⟦X⟧}
    (hf : constantCoeff f = 1) :
    map φ (invOfUnit f 1) = invOfUnit (map φ f) 1 := by
  have hmap : constantCoeff (map φ f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf,
      map_one]
  refine (isUnit_iff_constantCoeff.mpr (hmap ▸ isUnit_one)).mul_left_cancel ?_
  rw [← map_mul, mul_invOfUnit _ 1 hf, map_one, mul_invOfUnit _ 1 hmap]

private lemma invOfUnit_one' : invOfUnit (1 : R⟦X⟧) 1 = 1 := by
  simpa using mul_invOfUnit (1 : R⟦X⟧) 1 (by simp)

lemma evalOne_def : evalOne R = map (Polynomial.evalRingHom 1) := rfl

@[simp, grind =] lemma coeff_evalOne (n : ℕ) (f : (Polynomial R)⟦X⟧) :
    coeff n (evalOne R f) = (coeff n f).eval 1 := coeff_map (Polynomial.evalRingHom 1) n f

@[simp, grind =] lemma evalOne_C (p : Polynomial R) : evalOne R (C p) = C (p.eval 1) :=
  map_C (Polynomial.evalRingHom 1) p

@[simp, grind =] lemma evalOne_X : evalOne R (X : (Polynomial R)⟦X⟧) = X :=
  map_X (Polynomial.evalRingHom 1)

lemma evalOne_C_polyX : evalOne R (C (Polynomial.X : Polynomial R)) = 1 := by simp

@[simp, grind =] lemma evalOne_map_C (f : R⟦X⟧) : evalOne R (map Polynomial.C f) = f := by
  ext n; simp

/-- `evalOne` commutes with `PowerSeries.expand`. -/
theorem evalOne_expand {m : ℕ} (hm : m ≠ 0) (f : (Polynomial R)⟦X⟧) :
    evalOne R (expand m hm f) = expand m hm (evalOne R f) := by
  ext n; by_cases h : m ∣ n
  · obtain ⟨k, rfl⟩ := h; rw [coeff_evalOne, coeff_expand_mul, coeff_expand_mul, coeff_evalOne]
  · rw [coeff_evalOne, coeff_expand_of_not_dvd m hm f h, Polynomial.eval_zero,
      coeff_expand_of_not_dvd m hm _ h]

/-- `evalOne` commutes with `qPochInf`. -/
@[simp] theorem evalOne_qPochInf (a q : (Polynomial R)⟦X⟧) :
    evalOne R (qPochInf a q) = qPochInf (evalOne R a) (evalOne R q) := by
  rw [evalOne_def]; exact map_qPochInf (Polynomial.evalRingHom 1) a q

lemma evalDerivOne_def (f : (Polynomial R)⟦X⟧) :
    evalDerivOne R f = mk fun n ↦ (Polynomial.derivative (coeff n f)).eval 1 := rfl

@[simp, grind =] lemma coeff_evalDerivOne (n : ℕ) (f : (Polynomial R)⟦X⟧) :
    coeff n (evalDerivOne R f) = (Polynomial.derivative (coeff n f)).eval 1 := by
  rw [evalDerivOne_def, coeff_mk]

@[simp, grind =] lemma evalDerivOne_C (p : Polynomial R) :
    evalDerivOne R (C p) = C ((Polynomial.derivative p).eval 1) := by
  ext n; cases n with | zero => simp | succ n => simp [coeff_succ_C]

@[simp, grind =] lemma evalDerivOne_one : evalDerivOne R (1 : (Polynomial R)⟦X⟧) = 0 := by
  ext n; rw [coeff_evalDerivOne, coeff_one]; split_ifs <;> simp

@[simp, grind =] lemma evalDerivOne_X : evalDerivOne R (X : (Polynomial R)⟦X⟧) = 0 := by
  ext n; rw [coeff_evalDerivOne, coeff_X]; split_ifs <;> simp

@[simp, grind =] lemma evalDerivOne_X_pow (k : ℕ) :
    evalDerivOne R ((X : (Polynomial R)⟦X⟧) ^ k) = 0 := by
  ext n; rw [coeff_evalDerivOne, coeff_X_pow]; split_ifs <;> simp

@[simp, grind =] lemma evalDerivOne_map_C (f : R⟦X⟧) :
    evalDerivOne R (map Polynomial.C f) = 0 := by ext n; simp

lemma evalDerivOne_C_polyX :
    evalDerivOne R (C (Polynomial.X : Polynomial R)) = 1 := by simp

/-- Leibniz product rule for `evalDerivOne`. -/
theorem evalDerivOne_mul (f g : (Polynomial R)⟦X⟧) :
    evalDerivOne R (f * g) = evalDerivOne R f * evalOne R g + evalOne R f * evalDerivOne R g := by
  ext n
  rw [coeff_evalDerivOne, coeff_mul, map_sum, ← Polynomial.coe_evalRingHom, map_sum, map_add,
    coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.derivative_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_mul, coeff_evalDerivOne, coeff_evalDerivOne,
    coeff_evalOne, coeff_evalOne]

/-- Power rule for `evalDerivOne`. -/
theorem evalDerivOne_pow (f : (Polynomial R)⟦X⟧) (k : ℕ) :
    evalDerivOne R (f ^ k) = (k : R⟦X⟧) * evalOne R f ^ (k - 1) * evalDerivOne R f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, evalDerivOne_mul, ih, map_pow]
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring

/-- `evalDerivOne` commutes with `PowerSeries.expand`. -/
theorem evalDerivOne_expand {m : ℕ} (hm : m ≠ 0) (f : (Polynomial R)⟦X⟧) :
    evalDerivOne R (expand m hm f) = expand m hm (evalDerivOne R f) := by
  ext n; by_cases h : m ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_evalDerivOne, coeff_expand_mul, coeff_expand_mul, coeff_evalDerivOne]
  · rw [coeff_evalDerivOne, coeff_expand_of_not_dvd m hm f h, map_zero, Polynomial.eval_zero,
      coeff_expand_of_not_dvd m hm _ h]

private lemma evalDerivOne_finset_prod {ι : Type*} (s : Finset ι) (f : ι → (Polynomial R)⟦X⟧)
    (h1 : ∀ i ∈ s, evalOne R (f i) = 1) :
    evalDerivOne R (∏ i ∈ s, f i) = ∑ i ∈ s, evalDerivOne R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, evalDerivOne_mul,
      ih fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi), h1 a (Finset.mem_insert_self a t),
      map_prod, Finset.prod_eq_one fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi), mul_one, one_mul]

/-- Evaluation at $x = 1$ of `((1 - x^2) q^m; q^m)_\infty` equals `1`. -/
theorem evalOne_qPochInf_one_sub_sq (m : ℕ) :
    evalOne R (qPochInf (C (1 - Polynomial.X ^ 2) * X ^ m) (X ^ m)) = 1 := by
  rw [evalOne_qPochInf, map_mul, evalOne_C]; simp

/-- Derivative at $x = 1$ of `((1 - x^2) q^m; q^m)_\infty` for `1 ≤ m`:
`2 * X ^ m * invOfUnit (1 - X ^ m) 1`. -/
theorem evalDerivOne_qPochInf_one_sub_sq {m : ℕ} (hm : 1 ≤ m) :
    evalDerivOne R (qPochInf (C (1 - Polynomial.X ^ 2) * X ^ m) (X ^ m)) =
      2 * X ^ m * invOfUnit (1 - X ^ m) 1 := by
  have hm0 : m ≠ 0 := by omega
  have hcc : constantCoeff (1 - (X : R⟦X⟧) ^ m) = 1 := by simp [hm0]
  ext d
  rw [coeff_evalDerivOne, qPochInf_def, coeff_mk, ← coeff_evalDerivOne, evalDerivOne_finset_prod]
  · have hterm : ∀ k : ℕ,
        evalDerivOne R (1 - C (1 - Polynomial.X ^ 2) * (X : (Polynomial R)⟦X⟧) ^ m *
          (X ^ m) ^ k) = 2 * (X : R⟦X⟧) ^ m * ((X : R⟦X⟧) ^ m) ^ k := fun k ↦ by
      rw [map_sub, evalDerivOne_one, zero_sub, mul_assoc, evalDerivOne_mul, evalDerivOne_C]
      have hX0 : evalDerivOne R ((X : (Polynomial R)⟦X⟧) ^ m * (X ^ m) ^ k) = 0 := by
        rw [← pow_mul, ← pow_add, evalDerivOne_X_pow]
      have hderiv :
          (Polynomial.derivative (1 - (Polynomial.X : Polynomial R) ^ 2)).eval 1 = -2 := by
        simp [Polynomial.derivative_pow]
      rw [hX0, mul_zero, add_zero, hderiv, map_mul, map_pow, map_pow, map_pow, evalOne_X, map_neg,
        map_ofNat, neg_mul, neg_neg, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    refine coeff_eq_of_X_pow_dvd_sub'' ?_; rw [← mul_sub]
    refine dvd_mul_of_dvd_right ?_ (2 * (X : R⟦X⟧) ^ m)
    have htele : (1 - (X : R⟦X⟧) ^ m) * ∑ k ∈ Finset.range (d + 1), ((X : R⟦X⟧) ^ m) ^ k =
        1 - ((X : R⟦X⟧) ^ m) ^ (d + 1) := one_sub_mul_qInt ((X : R⟦X⟧) ^ m) (d + 1)
    have hdiff : (∑ k ∈ Finset.range (d + 1), ((X : R⟦X⟧) ^ m) ^ k) -
        invOfUnit (1 - (X : R⟦X⟧) ^ m) 1 =
        -(((X : R⟦X⟧) ^ m) ^ (d + 1)) * invOfUnit (1 - X ^ m) 1 := by
      have h1 := congrArg (· * invOfUnit (1 - (X : R⟦X⟧) ^ m) 1) htele
      rw [mul_comm (1 - (X : R⟦X⟧) ^ m), mul_assoc, mul_invOfUnit _ 1 hcc, mul_one,
        sub_mul, one_mul] at h1
      rw [h1]; ring
    rw [hdiff, ← pow_mul]
    exact dvd_mul_of_dvd_left
      (dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (Nat.le_mul_of_pos_left (d + 1) hm))) _
  · intro k _; rw [map_sub, map_one, map_mul, map_mul, evalOne_C]; simp

/-- Evaluation at $x = 1$ of `hStarSum1 (1 - x^2)` equals `invOfUnit (1 + X) 1`. -/
theorem evalOne_hStarSum1_one_sub_sq :
    evalOne R (hStarSum1 (1 - Polynomial.X ^ 2)) = invOfUnit (1 + (X : R⟦X⟧)) 1 := by
  rw [evalOne_def, map_hStarSum1]; simp

/-- Evaluation at $x = 1$ of `hStarSum2 (1 - x^2)` equals `1`. -/
theorem evalOne_hStarSum2_one_sub_sq : evalOne R (hStarSum2 (1 - Polynomial.X ^ 2)) = 1 := by
  rw [evalOne_def, map_hStarSum2]; simp

/-- Derivative at $x = 1$ of `hStarSum2 (1 - x^2)` equals
`2 * X * invOfUnit ((1 - X ^ 2) * (1 + X)) 1`. -/
theorem evalDerivOne_hStarSum2_one_sub_sq :
    evalDerivOne R (hStarSum2 (1 - Polynomial.X ^ 2)) =
      2 * X * invOfUnit ((1 - X ^ 2) * (1 + X)) 1 := by
  have hterm : ∀ k : ℕ, evalDerivOne R (hStarSum2Term (1 - Polynomial.X ^ 2) k) =
      if k = 1 then 2 * X * invOfUnit ((1 - X ^ 2) * (1 + X)) 1 else 0 := fun k ↦ by
    set g : R⟦X⟧ := X ^ (2 * k ^ 2 - k) *
      invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) k) 1
    have hcc : constantCoeff (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
        qPochhammer (-X) (X ^ 2) k) = 1 := by
      rw [map_mul, constantCoeff_qPochhammer_eq_one' (by simp),
        constantCoeff_qPochhammer_eq_one' (by simp), mul_one]
    have hsplit : hStarSum2Term (1 - (Polynomial.X : Polynomial R) ^ 2) k =
        C (-(1 - Polynomial.X ^ 2)) ^ k * map Polynomial.C g := by
      rw [hStarSum2Term_def, map_mul, map_invOfUnit' Polynomial.C hcc, mul_assoc]
      simp only [map_mul, map_pow, map_qPochhammer, map_neg, map_X]
    rw [hsplit, evalDerivOne_mul, evalDerivOne_map_C, mul_zero, add_zero, evalOne_map_C,
      evalDerivOne_pow, evalOne_C, evalDerivOne_C]
    have heval : (-(1 - (Polynomial.X : Polynomial R) ^ 2)).eval 1 = 0 := by simp
    have hderiv :
        (Polynomial.derivative (-(1 - (Polynomial.X : Polynomial R) ^ 2))).eval 1 = 2 := by
      simp [Polynomial.derivative_pow]
    rw [heval, hderiv]
    rcases k with _ | _ | m
    · simp
    · simp only [↓reduceIte, Nat.sub_self, pow_zero, map_ofNat, g]
      simp [sub_neg_eq_add, mul_assoc]
    · simp [zero_pow (Nat.succ_ne_zero m)]
  ext d
  rw [coeff_evalDerivOne, hStarSum2_def, coeff_mk, ← coeff_evalDerivOne, map_sum]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (Finset.range (d + 2)) 1]
  simp [Finset.mem_range.mpr (by omega : 1 < d + 2)]

private lemma coeff_mul_of_dvd_supp (f g : R⟦X⟧) {m : ℕ} (hm : 1 ≤ m) (c : ℕ → R)
    (hg : ∀ k : ℕ, coeff k g = if 1 ≤ k ∧ m ∣ k then c (k / m) else 0) (n : ℕ) :
    coeff n (g * f) = ∑ j ∈ Finset.Icc 1 (n / m), c j * coeff (n - m * j) f := by
  have hm0 : 0 < m := hm
  rw [coeff_mul,
    ← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ ↦ 1 ≤ p.1 ∧ m ∣ p.1) fun p _ hne ↦ by
      by_contra hnot; exact hne (by simp only [hg p.1, hnot, ↓reduceIte, zero_mul])]
  symm
  refine Finset.sum_nbij' (fun j ↦ (m * j, n - m * j)) (fun p ↦ p.1 / m) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj
    have hmj : m * j ≤ n := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm0).mp hj.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_antidiagonal.mpr (by omega), ⟨by nlinarith, dvd_mul_right m j⟩⟩
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    rcases hp with ⟨hsum, h1, ⟨j, hj⟩⟩
    rw [Finset.mem_Icc, hj, Nat.mul_div_cancel_left j hm0]
    refine ⟨?_, (Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm]; omega)⟩
    cases j with | zero => simp at hj; omega | succ _ => exact Nat.succ_pos _
  · intro j _; exact Nat.mul_div_cancel_left j hm0
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    rcases hp with ⟨hsum, _, hdvd⟩
    have hmul : m * (p.1 / m) = p.1 := Nat.mul_div_cancel' hdvd
    exact Prod.ext hmul (by omega)
  · intro j hj; rw [Finset.mem_Icc] at hj
    have hpos : 1 ≤ m * j ∧ m ∣ m * j := ⟨by nlinarith, dvd_mul_right m j⟩
    simp only [hg (m * j), hpos.1, hpos.2, and_self, ↓reduceIte, Nat.mul_div_cancel_left j hm0]

/-- Coefficient extraction for `X ^ m * invOfUnit (1 - X ^ m) 1 * f` when `1 ≤ m`:
`[X^n] (X^m / (1 - X^m) * f) = ∑_{j = 1}^{⌊n / m⌋} [X^{n - m j}] f`. -/
theorem coeff_X_pow_mul_invOfUnit_one_sub_X_pow (f : R⟦X⟧) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    coeff n (X ^ m * invOfUnit (1 - X ^ m) 1 * f) =
      ∑ j ∈ Finset.Icc 1 (n / m), coeff (n - m * j) f := by
  have hm0 : m ≠ 0 := by omega
  have hcc : constantCoeff (1 - (X : R⟦X⟧) ^ m) = 1 := by simp [hm0]
  let g : R⟦X⟧ := mk fun k ↦ if 1 ≤ k ∧ m ∣ k then (1 : R) else 0
  have hg : ∀ r : ℕ, coeff r g = if 1 ≤ r ∧ m ∣ r then (1 : R) else 0 := fun r ↦ coeff_mk r _
  have hg_eq : (X : R⟦X⟧) ^ m * invOfUnit (1 - X ^ m) 1 = g := by
    refine (isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
    rw [mul_left_comm, mul_invOfUnit _ 1 hcc, mul_one]; ext k
    rw [sub_mul, one_mul, map_sub, coeff_X_pow, coeff_X_pow_mul', hg k]
    by_cases hmk : m ≤ k
    · simp only [hmk, ↓reduceIte, hg (k - m)]
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · simp [hm]
      · have hne : k ≠ m := by omega
        have hdvd : m ∣ k ↔ m ∣ k - m := (Nat.dvd_sub_iff_left hmk (dvd_refl m)).symm
        simp only [hne, ↓reduceIte]
        by_cases h : m ∣ k
        · simp [show 1 ≤ k by omega, h, show 1 ≤ k - m by omega, hdvd.mp h]
        · simp [h, show ¬ m ∣ k - m from fun hc ↦ h (hdvd.mpr hc)]
    · have hnd : ¬ (1 ≤ k ∧ m ∣ k) := fun ⟨h1, ⟨j, hj⟩⟩ ↦ by
        cases j with | zero => simp at hj; omega | succ _ => nlinarith
      simp [hmk, show k ≠ m by omega, hnd]
  rw [hg_eq]
  simpa only [one_mul] using coeff_mul_of_dvd_supp f g hm (fun _ ↦ (1 : R)) hg n

/-- Coefficient extraction for `X ^ t * invOfUnit ((1 + X ^ t) ^ 2) 1 * f` when `1 ≤ t`:
`[X^n] (X^t / (1 + X^t)^2 * f) = ∑_{j = 1}^{⌊n / t⌋} (-1)^{j - 1} j * [X^{n - t j}] f`. -/
theorem coeff_X_pow_mul_invOfUnit_one_add_X_pow_sq (f : R⟦X⟧) {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    coeff n (X ^ t * invOfUnit ((1 + X ^ t) ^ 2) 1 * f) =
      ∑ j ∈ Finset.Icc 1 (n / t), (-1 : R) ^ (j - 1) * (j : R) * coeff (n - t * j) f := by
  have ht0 : t ≠ 0 := by omega
  have hcc : constantCoeff ((1 + (X : R⟦X⟧) ^ t) ^ 2) = 1 := by simp [ht0]
  let c : ℕ → R := fun j ↦ (-1 : R) ^ (j - 1) * (j : R)
  let g : R⟦X⟧ := mk fun k ↦ if 1 ≤ k ∧ t ∣ k then c (k / t) else 0
  have hg : ∀ r : ℕ, coeff r g = if 1 ≤ r ∧ t ∣ r then c (r / t) else 0 := fun r ↦ coeff_mk r _
  have hg_eq : (X : R⟦X⟧) ^ t * invOfUnit ((1 + X ^ t) ^ 2) 1 = g := by
    refine (isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
    rw [mul_left_comm, mul_invOfUnit _ 1 hcc, mul_one]
    have hsq : (1 + (X : R⟦X⟧) ^ t) ^ 2 = 1 + 2 * X ^ t + X ^ (2 * t) := by
      rw [show 2 * t = t + t by omega, pow_add]; ring
    rw [hsq]; ext k
    rw [add_mul, add_mul, one_mul, mul_assoc, map_add, map_add,
      show (2 : R⟦X⟧) * (X ^ t * g) = (2 : ℕ) • (X ^ t * g) by simp, map_nsmul, nsmul_eq_mul,
      Nat.cast_ofNat, coeff_X_pow, coeff_X_pow_mul', coeff_X_pow_mul']
    have h0 : coeff 0 g = 0 := by simp [hg]
    by_cases hdvd : t ∣ k
    · obtain ⟨j, rfl⟩ := hdvd
      have heval : ∀ m : ℕ, 1 ≤ m → coeff (t * m) g = c m := fun m hm ↦ by
        have hpos : 1 ≤ t * m ∧ t ∣ t * m := ⟨by nlinarith, dvd_mul_right t m⟩
        simp only [hg (t * m), hpos.1, hpos.2, and_self, ↓reduceIte, Nat.mul_div_cancel_left m ht]
      rcases j with _ | _ | _ | r
      · rw [mul_zero]
        simp only [ht0.symm, Nat.not_le.mpr ht, show ¬ (2 * t ≤ 0) by omega, ↓reduceIte, h0]
        ring
      · rw [zero_add, mul_one]
        simp only [le_refl, Nat.sub_self, show ¬ (2 * t ≤ t) by omega, ↓reduceIte, h0]
        have h1 : coeff t g = 1 := by simpa [c] using heval 1 le_rfl
        rw [h1]; ring
      · have hne : t * 2 ≠ t := by omega
        have hle1 : t ≤ t * 2 := by omega
        have hle2 : 2 * t ≤ t * 2 := by omega
        simp only [hne, hle1, hle2, ↓reduceIte, show t * 2 - t = t by omega,
          show t * 2 - 2 * t = 0 by omega, h0]
        have h1 : coeff t g = 1 := by simpa [c] using heval 1 le_rfl
        have h2 : coeff (t * 2) g = -2 := by simpa [c] using heval 2 (by omega)
        rw [h1, h2]; ring
      · have hne : t * (r + 3) ≠ t := by nlinarith
        have hle1 : t ≤ t * (r + 3) := by nlinarith
        have hle2 : 2 * t ≤ t * (r + 3) := by nlinarith
        simp only [hne, hle1, hle2, ↓reduceIte,
          show t * (r + 3) - t = t * (r + 2) by
            have : t * (r + 3) = t * (r + 2) + t := by ring
            omega,
          show t * (r + 3) - 2 * t = t * (r + 1) by
            have : t * (r + 3) = t * (r + 1) + 2 * t := by ring
            omega]
        rw [heval (r + 3) (by omega), heval (r + 2) (by omega), heval (r + 1) (by omega)]
        simp only [c, show r + 3 - 1 = r + 2 by omega, show r + 2 - 1 = r + 1 by omega,
          show r + 1 - 1 = r by omega, pow_succ, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        ring
    · have hnot : ∀ r : ℕ, ¬ t ∣ r → coeff r g = 0 := fun r hr ↦ by rw [hg]; simp [hr]
      have hne : k ≠ t := fun h ↦ hdvd (h ▸ dvd_refl t)
      have hk0 : coeff k g = 0 := hnot k hdvd
      have hk1 : (if t ≤ k then coeff (k - t) g else 0) = 0 := by
        split_ifs with hle
        · exact hnot (k - t) fun hc ↦ hdvd ((Nat.dvd_sub_iff_left hle (dvd_refl t)).mp hc)
        · rfl
      have hk2 : (if 2 * t ≤ k then coeff (k - 2 * t) g else 0) = 0 := by
        split_ifs with hle
        · exact hnot (k - 2 * t) fun hc ↦ hdvd ((Nat.dvd_sub_iff_left hle (dvd_mul_left t 2)).mp hc)
        · rfl
      simp only [hne, ↓reduceIte, hk0, hk1, hk2]; ring
  rw [hg_eq]
  exact coeff_mul_of_dvd_supp f g ht c hg n

end FormalDiffAtOne

end Papers.arxiv_2312_02933

end
