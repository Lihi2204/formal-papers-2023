module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Elizabeth Thomas, K Vishnu
   Namboothiri, "A computable formula for evaluating the mean square sum of $L$-functions",
   arXiv:2307.01889, https://arxiv.org/abs/2307.01889v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.ZetaValues
public import Papers.arxiv_2307_01889.ChebyshevTrigonometric
public import Papers.arxiv_2307_01889.Defs

import TauCeti.NumberTheory.LSeries.ZMod

/-!
# Alkan's Special-Value Formula for $L(r, \chi)$ and Inductive Sine Power Sum Recursion

This module formalizes Section 3.1 (Equation `(11)`) and Section 3.2 (Equations
`(20)`, `(21)`, `(22)`, and **Lemma 3.3**) of Neha Elizabeth Thomas and K Vishnu Namboothiri,
*A computable formula for evaluating the mean square sum of $L$-functions* (`arXiv:2307.01889v1`):

1. **Alkan's special-value formula for $L(r, \chi)$** (`dirichletLFunction_eq_sum_bernoulli`,
   Equation `(11)`): for $k \ge 3$, $r \ge 2$, and any Dirichlet character $\chi$
   modulo $k$ with $\chi(-1) = (-1)^v$ where $v$ and $r$ share parity,
   $$L(r, \chi) = \frac{i^r 2^{r-1} \pi^r}{(-1)^{v+1} k r!}
     \sum_{q=0}^{2\lfloor r/2 \rfloor} \binom{r}{q} B_q S(r - q, \chi),$$
   proved unconditionally via `ZMod.hasSum_mul_zpow_neg_bernoulli`.
2. **Trivial-character evaluations** (`dirichletLFunction_triv_eq_jordanTotient`, Equation
`(21)`, and `dirichletLFunction_triv_eq_sinPowSum`, Equation `(22)`): for even $r \ge 2$,
comparing the Euler-product / Riemann-zeta evaluation
   of $L(r, \chi_0)$ with its trigonometric expansion in terms of $\mathrm{SIN}(\cdot)$.
3. **Inductive formula for $\mathrm{SIN}(r)$** (`sinPowSum_even_rec`, **Lemma 3.3**): isolating
the leading $\mathrm{SIN}(r)$ term at
   $(q, j, \alpha, d) = (0, 1, r, 0)$ yields the recursive formula expressing $\mathrm{SIN}(r)$ for
   even $r \ge 2$ in terms of $J_r(k)$, $B_q$, $A_{r-q-j, \alpha}$, $E(\alpha)$, and
   $\mathrm{SIN}(2\lfloor \alpha/2 \rfloor - 2d)$ with $\alpha - 2d \ne r$.

## Main declarations

- `Papers.arxiv_2307_01889.dirichletLFunction_eq_sum_bernoulli`: Equation `(11)`,
  Alkan's Bernoulli-moment representation of $L(r, \chi)$.
- `dirichletLFunction_triv_eq_jordanTotient`: Equation `(21)`, $L(r, \chi_0)$ in terms of
  Bernoulli numbers and Jordan's totient
  $J_r(k)$.
- `dirichletLFunction_triv_eq_sinPowSum`: Equation `(22)`, $L(r, \chi_0)$ expanded in terms of
  $\mathrm{SIN}(\cdot)$.
- `Papers.arxiv_2307_01889.sinPowSum_even_rec`: **Lemma 3.3**,
  the inductive formula for $\mathrm{SIN}(r)$ when $r \ge 2$ is even.

## Source correspondence (`main.tex`, `arXiv:2307.01889v1`)

- Section 3.1 (`\label{1}`, line 214): `dirichletLFunction_eq_sum_bernoulli`.
- Section 3.2 (`\label{lrchinot}`, line 422; `\label{lrchinotapostol}`, line 427;
  `\label{L(r,x_0)}`, line 445): `dirichletLFunction_triv_eq_jordanTotient`,
  `dirichletLFunction_triv_eq_sinPowSum`.
- Section 3.2 (`\label{lem:sineevenpowersum}`, line 464): `sinPowSum_even_rec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01889

open Finset Complex ZMod
open scoped Real

/-! ### 1. Alkan's special-value formula for $L(r, \chi)$ (`\label{1}`, Equation `(11)`) -/

section AlkanLValue

/-- Identification of the discrete Fourier transform `𝓕 (fun x : ZMod k ↦ χ x) j` with
`(-1)^v * gaussSumC (j.val : ℂ) χ` when `χ (-1) = (-1)^v` and `k ≥ 3`. -/
private lemma dft_dirichletChar_eq_gaussSumC {k v : ℕ} [NeZero k] (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ k) (hχ : χ (-1) = (-1 : ℂ) ^ v) (j : ZMod k) :
    𝓕 (fun x : ZMod k ↦ χ x) j = (-1 : ℂ) ^ v * gaussSumC (j.val : ℂ) χ := by
  rw [dft_apply, gaussSumC_def]
  have hsum_zmod :
      ∑ m : ZMod k, stdAddChar (-(m * j)) • χ m =
        ∑ m ∈ Finset.Icc 1 k, stdAddChar (-((m : ZMod k) * j)) • χ (m : ℕ) := by
    have hbij :
        ∑ m : ZMod k, stdAddChar (-(m * j)) • χ m =
          ∑ m ∈ Finset.range k, stdAddChar (-((m : ZMod k) * j)) • χ (m : ℕ) := by
      refine Finset.sum_bij (fun (m : ZMod k) _ ↦ m.val) ?_ ?_ ?_ ?_
      · intro m _
        exact Finset.mem_range.mpr (ZMod.val_lt m)
      · intro m₁ _ m₂ _ h
        exact ZMod.val_injective k h
      · intro m hm
        refine ⟨(m : ZMod k), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩
      · intro m _
        rw [ZMod.natCast_zmod_val]
    rw [hbij]
    have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hrange, hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega)]
    simp [χ.map_zero' (by omega)]
  rw [hsum_zmod, Finset.mul_sum]
  -- Reindex `m ∈ Icc 1 k` by `m ↦ if m = k then k else k - m`
  refine Finset.sum_bij (fun m _ ↦ if m = k then k else k - m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    split_ifs <;> simp only [Finset.mem_Icc] <;> omega
  · intro m₁ hm₁ m₂ hm₂ h
    simp only [Finset.mem_Icc] at hm₁ hm₂
    split_ifs at h with h1 h2 h2 <;> omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    by_cases hmk : m = k
    · subst m
      refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ite_eq_left rfl⟩
    · refine ⟨k - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [ite_eq_right (by omega), Nat.sub_sub_self hm.2]
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    split_ifs with hmk
    · subst m
      simp [χ.map_zero' (by omega)]
    · have hcast_sub : (((k - m : ℕ) : ZMod k)) = -(m : ZMod k) := by
        rw [Nat.cast_sub hm.2, ZMod.natCast_self, zero_sub]
      have hχ_neg : χ (-(m : ZMod k)) = (-1 : ℂ) ^ v * χ (m : ZMod k) := by
        rw [← neg_one_mul (m : ZMod k), map_mul, hχ]
      have hadd_arg : -((m : ZMod k) * j) = (((-(m : ℤ)) * (j.val : ℤ) : ℤ) : ZMod k) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
      conv_rhs => rw [hcast_sub, hχ_neg]
      rw [hadd_arg, ZMod.stdAddChar_coe, smul_eq_mul]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp_arg :
          (2 * Real.pi * Complex.I * ((k - m : ℕ) : ℂ) * ((j.val : ℕ) : ℂ) / (k : ℂ)) =
            2 * Real.pi * Complex.I * (((-(m : ℤ)) * (j.val : ℤ) : ℤ) : ℂ) / (k : ℂ) +
              ((j.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Nat.cast_sub hm.2]
        push_cast
        field_simp
        ring
      have hv2 : (-1 : ℂ) ^ (v * 2) = 1 := Even.neg_one_pow ⟨v, by ring⟩
      rw [hexp_arg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      ring_nf
      rw [hv2]
      ring

/-- **Alkan's special-value formula for $L(r, \chi)$** (Equation `(11)`, line 214 of
`arXiv:2307.01889v1`, citing Alkan 2011, Theorem 1): for $k \ge 3$, $r \ge 2$, and any Dirichlet
character $\chi$ modulo $k$ satisfying $\chi(-1) = (-1)^v$ where $v$ and $r$ have the same parity,
$$L(r, \chi) = \frac{i^r 2^{r-1} \pi^r}{(-1)^{v+1} k r!}
\sum_{q=0}^{2\lfloor r/2 \rfloor} \binom{r}{q} B_q S(r - q, \chi).$$ -/
theorem dirichletLFunction_eq_sum_bernoulli {k r v : ℕ} [NeZero k] (hk : 3 ≤ k) (hr : 2 ≤ r)
    (χ : DirichletCharacter ℂ k) (hχ : χ (-1) = (-1 : ℂ) ^ v) (hv : Even (r + v)) :
    χ.LFunction r =
      (Complex.I ^ r * (2 : ℂ) ^ (r - 1) * (Real.pi : ℂ) ^ r) /
        ((-1 : ℂ) ^ (v + 1) * (k : ℂ) * (r.factorial : ℂ)) *
        ∑ q ∈ Finset.Icc 0 (2 * (r / 2)),
          (Nat.choose r q : ℂ) * (bernoulli q : ℂ) * charWeightedMoment (r - q) χ := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrfac_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  -- Step 1: Relate `2 * χ.LFunction r` to `∑' n : ℤ, χ n * (n : ℂ) ^ (-(r : ℤ))`
  have h1_lt : (1 : ℝ) < (r : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < r)
  have hL_tsum : χ.LFunction r = ∑' n : ℕ, χ (n : ℤ) * ((n : ℤ) : ℂ) ^ (-((r : ℕ) : ℂ)) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ h1_lt, LSeries]
    refine tsum_congr fun n ↦ ?_
    exact (LSeries.term_def₀ (f := fun m : ℕ ↦ (χ (m : ZMod k) : ℂ))
      (by rw [Nat.cast_zero]; exact χ.map_zero' (by omega)) r n).trans
      (by simp only [Int.cast_natCast])
  have heven_int (z : ℤ) :
      χ (-z) * ((-z : ℤ) : ℂ) ^ (-((r : ℕ) : ℂ)) = χ z * (z : ℂ) ^ (-((r : ℕ) : ℂ)) := by
    have hχz : χ (-z) = (-1 : ℂ) ^ r * χ z := by
      rw [← neg_one_mul (z : ZMod k), map_mul, hχ]
      congr 1
      obtain ⟨m, hm⟩ := hv
      have hrv : (-1 : ℂ) ^ (r + v) = 1 := Even.neg_one_pow ⟨m, hm⟩
      rw [pow_add] at hrv
      have hr_sq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, ← two_mul]
        exact Even.neg_one_pow ⟨r, by ring⟩
      calc
        (-1 : ℂ) ^ v = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * (-1 : ℂ) ^ v := by rw [hr_sq, one_mul]
        _ = (-1 : ℂ) ^ r * ((-1 : ℂ) ^ r * (-1 : ℂ) ^ v) := by ring
        _ = (-1 : ℂ) ^ r := by rw [hrv, mul_one]
    have hpow_neg :
        ((-z : ℤ) : ℂ) ^ (-((r : ℕ) : ℂ)) = (-1 : ℂ) ^ r * (z : ℂ) ^ (-((r : ℕ) : ℂ)) := by
      rw [Int.cast_neg, cpow_neg, cpow_neg, cpow_natCast, cpow_natCast,
        neg_eq_neg_one_mul (z : ℂ), mul_pow, mul_inv]
      have hm1_inv : ((-1 : ℂ) ^ r)⁻¹ = (-1 : ℂ) ^ r := by
        have hpow : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
          rw [← pow_add, ← two_mul]
          exact Even.neg_one_pow ⟨r, by ring⟩
        exact inv_eq_of_mul_eq_one_right hpow
      rw [hm1_inv]
    rw [hχz, hpow_neg]
    have hr_sq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
      rw [← pow_add, ← two_mul]
      exact Even.neg_one_pow ⟨r, by ring⟩
    calc
      (-1 : ℂ) ^ r * χ z * ((-1 : ℂ) ^ r * (z : ℂ) ^ (-((r : ℕ) : ℂ)))
        = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * (χ z * (z : ℂ) ^ (-((r : ℕ) : ℂ))) := by ring
      _ = χ z * (z : ℂ) ^ (-((r : ℕ) : ℂ)) := by rw [hr_sq, one_mul]
  have hsum_nat : Summable (fun n : ℕ ↦ χ (n : ℤ) * ((n : ℤ) : ℂ) ^ (-((r : ℕ) : ℂ))) := by
    have hs := ZMod.LSeriesSummable_of_one_lt_re (fun x : ZMod k ↦ χ x) h1_lt
    refine hs.congr fun n ↦ ?_
    exact (LSeries.term_def₀ (f := fun m : ℕ ↦ (χ (m : ZMod k) : ℂ))
      (by rw [Nat.cast_zero]; exact χ.map_zero' (by omega)) r n).trans
      (by simp only [Int.cast_natCast])
  have htwo_L : 2 * χ.LFunction r = ∑' n : ℤ, χ n * (n : ℂ) ^ (-((r : ℕ) : ℂ)) := by
    let f : ℤ → ℂ := fun z ↦ χ z * (z : ℂ) ^ (-((r : ℕ) : ℂ))
    have hfn_even : Function.Even f := by
      intro z
      dsimp only [f]
      rw [Int.cast_neg]
      exact heven_int z
    have hsum_f : Summable (fun n : ℕ ↦ f n) := hsum_nat
    have hsum_f_int : Summable f :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨hsum_f, hsum_f.congr fun n ↦ (hfn_even n).symm⟩
    have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat hfn_even hsum_f_int
    have h0 : f 0 = 0 := by
      simp [f, χ.map_zero' (by omega)]
    have h0_nat : f (0 : ℕ) = 0 := by
      simp [f, χ.map_zero' (by omega)]
    have hnat_pnat : ∑' n : ℕ, f n = ∑' n : ℕ+, f n := by
      rw [hsum_f.tsum_eq_zero_add, h0_nat, zero_add,
        ← tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f n)]
    exact (hsplit.trans
      (by rw [h0, zero_add, ← hnat_pnat, ← hL_tsum, nsmul_eq_mul, Nat.cast_ofNat])).symm
  -- Step 2: Apply `ZMod.hasSum_mul_zpow_neg_bernoulli`
  have hbern := (ZMod.hasSum_mul_zpow_neg_bernoulli (fun x : ZMod k ↦ χ x) hr).tsum_eq
  have hbern_cast :
      (∑' n : ℤ, χ n * (n : ℂ) ^ (-(r : ℤ))) =
        ∑' n : ℤ, χ n * (n : ℂ) ^ (-((r : ℕ) : ℂ)) := by
    refine tsum_congr fun n ↦ ?_
    congr 1
    rw [zpow_neg_coe_of_pos (n := r) (n : ℂ) (by omega), cpow_neg, cpow_natCast]
  rw [hbern_cast, ← htwo_L] at hbern
  -- Step 3: Reindex `j : ZMod k` to `j ∈ Icc 1 k`, then expand `Polynomial.bernoulli`
  have hsum_j :
      ∑ j : ZMod k, 𝓕 (fun x : ZMod k ↦ χ x) j *
          (((Polynomial.bernoulli r).eval ((j.val : ℚ) / k) : ℚ) : ℂ) =
        (-1 : ℂ) ^ v * ∑ q ∈ Finset.Icc 0 r,
          (Nat.choose r q : ℂ) * (bernoulli q : ℂ) * charWeightedMoment (r - q) χ := by
    have hreidx :
        ∑ j : ZMod k, 𝓕 (fun x : ZMod k ↦ χ x) j *
            (((Polynomial.bernoulli r).eval ((j.val : ℚ) / k) : ℚ) : ℂ) =
          ∑ j ∈ Finset.Icc 1 k, (-1 : ℂ) ^ v * gaussSumC (j : ℂ) χ *
            (((Polynomial.bernoulli r).eval ((j : ℚ) / k) : ℚ) : ℂ) := by
      refine Finset.sum_bij (fun (j : ZMod k) _ ↦ if j.val = 0 then k else j.val) ?_ ?_ ?_ ?_
      · intro j _
        have hlt := ZMod.val_lt j
        split_ifs with hj0 <;> simp only [Finset.mem_Icc] <;> omega
      · intro j₁ _ j₂ _ h
        have hlt₁ := ZMod.val_lt j₁
        have hlt₂ := ZMod.val_lt j₂
        split_ifs at h with h1 h2 h2
        · exact ZMod.val_injective k (h1.trans h2.symm)
        · omega
        · omega
        · exact ZMod.val_injective k h
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        by_cases hmk : m = k
        · subst hmk
          refine ⟨0, Finset.mem_univ _, ?_⟩
          simp
        · refine ⟨(m : ZMod k), Finset.mem_univ _, ?_⟩
          have hval : ((m : ZMod k)).val = m := ZMod.val_natCast_of_lt (by omega)
          simp [hval, show m ≠ 0 by omega]
      · intro j _
        rw [dft_dirichletChar_eq_gaussSumC hk χ hχ j]
        split_ifs with hj0
        · have hj_eq : j = 0 := ZMod.val_injective k (by simpa using hj0)
          subst hj_eq
          have hg0 : gaussSumC (k : ℂ) χ = gaussSumC (0 : ℂ) χ := by
            rw [gaussSumC_def, gaussSumC_def]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            congr 1
            have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (k : ℂ) =
                2 * Real.pi * Complex.I * (m : ℂ) * 0 / (k : ℂ) +
                  ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast
              field_simp
              ring
            rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          have hbern_0_1 :
              (Polynomial.bernoulli r).eval ((0 : ℚ) / k) =
                (Polynomial.bernoulli r).eval ((k : ℚ) / k) := by
            have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [zero_div, div_self hk_q, Polynomial.bernoulli_eval_zero,
              Polynomial.bernoulli_eval_one, bernoulli_eq_bernoulli'_of_ne_one (by omega : r ≠ 1)]
          simp only [ZMod.val_zero, Nat.cast_zero, hg0, hbern_0_1]
        · rfl
    rw [hreidx]
    have hterm_j (j : ℕ) :
        (-1 : ℂ) ^ v * gaussSumC (j : ℂ) χ *
            (((Polynomial.bernoulli r).eval ((j : ℚ) / k) : ℚ) : ℂ) =
          (-1 : ℂ) ^ v * ∑ q ∈ Finset.Icc 0 r,
            (Nat.choose r q : ℂ) * (bernoulli q : ℂ) *
              ((j : ℂ) / k) ^ (r - q) * gaussSumC (j : ℂ) χ := by
      rw [Polynomial.bernoulli]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_pow, Rat.cast_div]
      have hIcc_r : Finset.Icc 0 r = Finset.range (r + 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_range]
        omega
      rw [hIcc_r, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    simp_rw [hterm_j]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 2
  -- Step 4: Truncate `q ∈ Icc 0 r` to `q ∈ Icc 0 (2 * (r / 2))` using `bernoulli_eq_zero_of_odd`
  have htrunc :
      ∑ q ∈ Finset.Icc 0 r,
          (Nat.choose r q : ℂ) * (bernoulli q : ℂ) * charWeightedMoment (r - q) χ =
        ∑ q ∈ Finset.Icc 0 (2 * (r / 2)),
          (Nat.choose r q : ℂ) * (bernoulli q : ℂ) * charWeightedMoment (r - q) χ := by
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hdiv : 2 * ((m + m) / 2) = m + m := by omega
      rw [hdiv]
    · have hdiv : 2 * ((2 * m + 1) / 2) = 2 * m := by omega
      rw [hdiv]
      have hIcc_split : Finset.Icc 0 (2 * m + 1) = insert (2 * m + 1) (Finset.Icc 0 (2 * m)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc_split, Finset.sum_insert (by simp)]
      have hbern_odd : bernoulli (2 * m + 1) = 0 :=
        bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega : 1 < 2 * m + 1)
      simp [hbern_odd]
  rw [hsum_j, htrunc] at hbern
  -- Step 5: Divide by `2` and match prefactors
  have hr_sub : (2 : ℂ) ^ r = (2 : ℂ) * (2 : ℂ) ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hv_pow : (-1 : ℂ) ^ (v + 1) = -((-1 : ℂ) ^ v) := by
    rw [pow_succ']
    ring
  calc
    χ.LFunction r = (2 * χ.LFunction r) / 2 := by field_simp
    _ = (-(2 * Real.pi * Complex.I) ^ r / (r.factorial * k) *
          ((-1 : ℂ) ^ v * ∑ q ∈ Finset.Icc 0 (2 * (r / 2)),
            (Nat.choose r q : ℂ) * (bernoulli q : ℂ) * charWeightedMoment (r - q) χ)) / 2 := by
        rw [hbern]
    _ = (Complex.I ^ r * (2 : ℂ) ^ (r - 1) * (Real.pi : ℂ) ^ r) /
          ((-1 : ℂ) ^ (v + 1) * (k : ℂ) * (r.factorial : ℂ)) *
          ∑ q ∈ Finset.Icc 0 (2 * (r / 2)),
            (Nat.choose r q : ℂ) * (bernoulli q : ℂ) * charWeightedMoment (r - q) χ := by
        have hm1_ne : (-1 : ℂ) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
        have hv2 : ((-1 : ℂ) ^ v) ^ 2 = 1 := by
          rw [← pow_mul]
          exact Even.neg_one_pow ⟨v, by ring⟩
        rw [mul_pow, mul_pow, hr_sub, hv_pow]
        field_simp
        rw [hv2]
        ring

end AlkanLValue

/-! ### 2. Trivial-character evaluations (Equations `(21)` and `(22)`) and Lemma 3.3 -/

section TrivialCharacterAndSineRec

/-- For any $r \ge 2$, $\sum_{q=0}^{r-1} \binom{r}{q} B_q = 0$ (since
$\sum_{q=0}^r \binom{r}{q} B_q = B_r(1) = B_r(0) = B_r$). -/
lemma sum_choose_mul_bernoulli_Icc_pred {r : ℕ} (hr : 2 ≤ r) :
    ∑ q ∈ Finset.Icc 0 (r - 1), (Nat.choose r q : ℝ) * (bernoulli q : ℝ) = 0 := by
  have heval1 : (((Polynomial.bernoulli r).eval 1 : ℚ) : ℝ) = (bernoulli r : ℝ) := by
    exact_mod_cast
      (Polynomial.bernoulli_eval_one r).trans
        (bernoulli_eq_bernoulli'_of_ne_one (by omega : r ≠ 1)).symm
  rw [Polynomial.bernoulli] at heval1
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, one_pow, mul_one,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] at heval1
  have hrange : Finset.range (r + 1) = insert r (Finset.Icc 0 (r - 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp; omega)] at heval1
  simp only [Nat.choose_self, Nat.cast_one, mul_one] at heval1
  linarith [show ∑ x ∈ Finset.Icc 0 (r - 1), (bernoulli x : ℝ) * (Nat.choose r x : ℝ) =
    ∑ q ∈ Finset.Icc 0 (r - 1), (Nat.choose r q : ℝ) * (bernoulli q : ℝ) from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]

/-- Evaluation of $L(r, \chi_0)$ for even $r \ge 2$ via Riemann zeta and Jordan's totient
(Equation `(21)`, line 427 of `arXiv:2307.01889v1`):
$$L(r, \chi_0) = \frac{(-1)^{r/2 + 1} (2\pi)^r B_r}{2 r!} \frac{J_r(k)}{k^r}.$$ -/
theorem dirichletLFunction_triv_eq_jordanTotient {k r : ℕ} [NeZero k] (hk : 3 ≤ k) (hr : 2 ≤ r)
    (heven : Even r) :
    (1 : DirichletCharacter ℂ k).LFunction r =
      (((-1 : ℝ) ^ (r / 2 + 1) * (2 * Real.pi) ^ r * (bernoulli r : ℝ) /
          (2 * (r.factorial : ℝ))) *
        ((ArithmeticFunction.jordanTotient r k : ℝ) / (k : ℝ) ^ r) : ℝ) := by
  have hr_ne_one : (r : ℂ) ≠ 1 := by
    exact_mod_cast (by omega : r ≠ 1)
  have htriv := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := k) hr_ne_one
  change (1 : DirichletCharacter ℂ k).LFunction r = _ at htriv
  rw [htriv]
  obtain ⟨m, rfl⟩ := heven
  have hm_ne : m ≠ 0 := by omega
  have hdiv : (m + m) / 2 = m := by omega
  have hzeta_real : riemannZeta ((m + m : ℕ) : ℂ) =
      (((-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
        (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < m + m)]
    have hsum := (hasSum_zeta_nat hm_ne).tsum_eq
    have hcast_sum :
        (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (m + m)) =
          ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * m) : ℝ) : ℂ) := by
      have h2m : m + m = 2 * m := by ring
      rw [h2m, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      push_cast
      rfl
    rw [hcast_sum, hsum]
  have hprod_real :
      (∏ p ∈ k.primeFactors, (1 - (p : ℂ) ^ (-((m + m : ℕ) : ℂ)))) =
        ((∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ) ^ (m + m)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [cpow_neg, cpow_natCast, one_div]
    push_cast
    rfl
  rw [hprod_real, hzeta_real, ← Complex.ofReal_mul]
  congr 1
  rw [jordanTotient_real_eq_mul_prod (m + m) (by omega : 1 ≤ k), hdiv]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkpow_ne : (k : ℝ) ^ (m + m) ≠ 0 := pow_ne_zero _ hk_ne
  have h2m : m + m = 2 * m := by ring
  have h2pow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
  rw [h2m, mul_pow, h2pow]
  field_simp

/-- Trigonometric expansion of $L(r, \chi_0)$ for even $r \ge 2$ (Equation `(22)`, line 445 of
`arXiv:2307.01889v1`). -/
theorem dirichletLFunction_triv_eq_sinPowSum {k r : ℕ} [NeZero k] (hk : 3 ≤ k) (hr : 2 ≤ r)
    (heven : Even r) :
    (1 : DirichletCharacter ℂ k).LFunction r =
      (((-1 : ℝ) ^ (r / 2 + 1) * (2 : ℝ) ^ (r - 1) * Real.pi ^ r /
          ((k : ℝ) * (r.factorial : ℝ))) *
        ∑ q ∈ Finset.Icc 0 r,
          (Nat.choose r q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (r - q)) *
            ∑ j ∈ Finset.Icc 1 (r - q),
              (Nat.choose (r - q) j : ℝ) * (k : ℝ) ^ j *
                ((∑ α ∈ (Finset.Icc 1 (r - q - j + 1)).filter (fun α ↦ Even α),
                    (alkanCoeff (r - q - j) α : ℝ) * (α : ℝ) *
                      ∑ c ∈ Finset.Icc 0 (α / 2),
                        ((-1 : ℝ) ^ (c + α / 2) * ((α - c - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                            ((α - 2 * c).factorial : ℝ))) *
                          ∑ d ∈ Finset.Icc 0 ((α - 2 * c) / 2),
                            (-1 : ℝ) ^ d * (Nat.choose ((α - 2 * c) / 2) d : ℝ) *
                              sinPowSum k (α - 2 * d)) +
                 (∑ α ∈ (Finset.Icc 1 (r - q - j + 1)).filter (fun α ↦ ¬ Even α),
                    (alkanCoeff (r - q - j) α : ℝ) *
                      ∑ e ∈ Finset.Icc 0 ((α - 1) / 2),
                        ((-1 : ℝ) ^ (e + (α + 1) / 2) * ((α - 1 - e).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                            ((α - 1 - 2 * e).factorial : ℝ))) *
                          ∑ f ∈ Finset.Icc 0 ((α - 1 - 2 * e) / 2),
                            (-1 : ℝ) ^ f * (Nat.choose ((α - 1 - 2 * e) / 2) f : ℝ) *
                              sinPowSum k (α - 2 * f - 1))) : ℝ) := by
  obtain ⟨m, rfl⟩ := heven
  have hdiv : (m + m) / 2 = m := by omega
  have htriv1 : (1 : DirichletCharacter ℂ k) (-1) = (-1 : ℂ) ^ (m + m) := by
    have hu : IsUnit (-1 : ZMod k) := ⟨⟨-1, -1, by ring, by ring⟩, rfl⟩
    rw [MulChar.one_apply hu, Even.neg_one_pow ⟨m, rfl⟩]
  have hL := dirichletLFunction_eq_sum_bernoulli hk hr (1 : DirichletCharacter ℂ k) htriv1
    ⟨m + m, by ring⟩
  have hreal : ((1 : DirichletCharacter ℂ k).LFunction ((m + m : ℕ) : ℂ)).im = 0 := by
    rw [dirichletLFunction_triv_eq_jordanTotient hk hr ⟨m, rfl⟩, Complex.ofReal_im]
  have hre_eq : (1 : DirichletCharacter ℂ k).LFunction ((m + m : ℕ) : ℂ) =
      (((1 : DirichletCharacter ℂ k).LFunction ((m + m : ℕ) : ℂ)).re : ℂ) :=
    Complex.ext rfl hreal
  rw [hre_eq]
  congr 1
  rw [hL, hdiv]
  have hpref_real :
      (Complex.I ^ (m + m) * (2 : ℂ) ^ (m + m - 1) * (Real.pi : ℂ) ^ (m + m)) /
          ((-1 : ℂ) ^ (m + m + 1) * (k : ℂ) * ((m + m).factorial : ℂ)) =
        (((-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + m - 1) * Real.pi ^ (m + m) /
          ((k : ℝ) * ((m + m).factorial : ℝ)) : ℝ) : ℂ) := by
    have hI : (Complex.I : ℂ) ^ (m + m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
      rw [← two_mul, pow_mul, Complex.I_sq]
      norm_cast
    have hm1 : (-1 : ℂ) ^ (m + m + 1) = -1 := by
      rw [pow_succ', Even.neg_one_pow ⟨m, rfl⟩]
      ring
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : (((m + m).factorial : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (m + m)
    rw [hI, hm1]
    push_cast
    field_simp
    ring
  rw [hpref_real, Complex.re_ofReal_mul]
  congr 1
  have hdiv2 : 2 * m = m + m := by ring
  rw [hdiv2]
  -- Split `q ∈ Icc 0 (m + m)` into `q < m + m` and `q = m + m`
  have hIcc_q : Finset.Icc 0 (m + m) = insert (m + m) (Finset.Icc 0 (m + m - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc_q, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
  have hq_top_lhs :
      ((Nat.choose (m + m) (m + m) : ℂ) * (bernoulli (m + m) : ℂ) *
        charWeightedMoment (m + m - (m + m)) (1 : DirichletCharacter ℂ k)).re = 0 := by
    simp [charWeightedMoment_zero_eq_zero hk]
  have hq_top_rhs :
      (Nat.choose (m + m) (m + m) : ℝ) * ((bernoulli (m + m) : ℝ) / (k : ℝ) ^ (m + m - (m + m))) *
        ∑ j ∈ Finset.Icc 1 (m + m - (m + m)),
          (Nat.choose (m + m - (m + m)) j : ℝ) * (k : ℝ) ^ j *
            ((∑ α ∈ (Finset.Icc 1 (m + m - (m + m) - j + 1)).filter (fun α ↦ Even α),
                (alkanCoeff (m + m - (m + m) - j) α : ℝ) * (α : ℝ) *
                  ∑ c ∈ Finset.Icc 0 (α / 2),
                    ((-1 : ℝ) ^ (c + α / 2) * ((α - c - 1).factorial : ℝ) /
                      ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                        ((α - 2 * c).factorial : ℝ))) *
                      ∑ d ∈ Finset.Icc 0 ((α - 2 * c) / 2),
                        (-1 : ℝ) ^ d * (Nat.choose ((α - 2 * c) / 2) d : ℝ) *
                          sinPowSum k (α - 2 * d)) +
             (∑ α ∈ (Finset.Icc 1 (m + m - (m + m) - j + 1)).filter (fun α ↦ ¬ Even α),
                (alkanCoeff (m + m - (m + m) - j) α : ℝ) *
                  ∑ e ∈ Finset.Icc 0 ((α - 1) / 2),
                    ((-1 : ℝ) ^ (e + (α + 1) / 2) * ((α - 1 - e).factorial : ℝ) /
                      ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                        ((α - 1 - 2 * e).factorial : ℝ))) *
                      ∑ f ∈ Finset.Icc 0 ((α - 1 - 2 * e) / 2),
                        (-1 : ℝ) ^ f * (Nat.choose ((α - 1 - 2 * e) / 2) f : ℝ) *
                          sinPowSum k (α - 2 * f - 1))) = 0 := by
    simp
  rw [Complex.add_re, hq_top_lhs, hq_top_rhs, zero_add, zero_add]
  -- For `q ∈ Icc 0 (m + m - 1)`, separate the `j = k` term `φ(k)` from `S(m + m - q, 1)`
  have hG_triv (j : ℕ) :
      gaussSumC j (1 : DirichletCharacter ℂ k) =
        ∑ m' ∈ coprimeResidues k, Complex.exp (2 * Real.pi * Complex.I * m' * j / k) := by
    rw [gaussSumC_def, coprimeResidues_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    by_cases hcop : Nat.Coprime m' k
    · have hu : IsUnit ((m' : ℕ) : ZMod k) := (ZMod.isUnit_iff_coprime m' k).mpr hcop
      rw [ite_eq_left hcop, MulChar.one_apply hu, one_mul]
    · rw [ite_eq_right hcop]
      have hnu : ¬ IsUnit ((m' : ℕ) : ZMod k) := fun hu ↦
        hcop ((ZMod.isUnit_iff_coprime m' k).mp hu)
      rw [(1 : DirichletCharacter ℂ k).map_nonunit hnu, zero_mul]
  have hS_split (q : ℕ) (hq : q ∈ Finset.Icc 0 (m + m - 1)) :
      ((Nat.choose (m + m) q : ℂ) * (bernoulli q : ℂ) *
        charWeightedMoment (m + m - q) (1 : DirichletCharacter ℂ k)).re =
      (Nat.choose (m + m) q : ℝ) * (bernoulli q : ℝ) * (k.totient : ℝ) +
      (Nat.choose (m + m) q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (m + m - q)) *
        ∑ j ∈ Finset.Icc 1 (m + m - q),
          (Nat.choose (m + m - q) j : ℝ) * (k : ℝ) ^ j *
            ((∑ α ∈ (Finset.Icc 1 (m + m - q - j + 1)).filter (fun α ↦ Even α),
                (alkanCoeff (m + m - q - j) α : ℝ) * (α : ℝ) *
                  ∑ c ∈ Finset.Icc 0 (α / 2),
                    ((-1 : ℝ) ^ (c + α / 2) * ((α - c - 1).factorial : ℝ) /
                      ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                        ((α - 2 * c).factorial : ℝ))) *
                      ∑ d ∈ Finset.Icc 0 ((α - 2 * c) / 2),
                        (-1 : ℝ) ^ d * (Nat.choose ((α - 2 * c) / 2) d : ℝ) *
                          sinPowSum k (α - 2 * d)) +
             (∑ α ∈ (Finset.Icc 1 (m + m - q - j + 1)).filter (fun α ↦ ¬ Even α),
                (alkanCoeff (m + m - q - j) α : ℝ) *
                  ∑ e ∈ Finset.Icc 0 ((α - 1) / 2),
                    ((-1 : ℝ) ^ (e + (α + 1) / 2) * ((α - 1 - e).factorial : ℝ) /
                      ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                        ((α - 1 - 2 * e).factorial : ℝ))) *
                      ∑ f ∈ Finset.Icc 0 ((α - 1 - 2 * e) / 2),
                        (-1 : ℝ) ^ f * (Nat.choose ((α - 1 - 2 * e) / 2) f : ℝ) *
                          sinPowSum k (α - 2 * f - 1))) := by
    simp only [Finset.mem_Icc] at hq
    have hcoeff_real :
        (Nat.choose (m + m) q : ℂ) * (bernoulli q : ℂ) =
          (((Nat.choose (m + m) q : ℝ) * (bernoulli q : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcoeff_real, Complex.re_ofReal_mul, charWeightedMoment_def]
    have hIcc_k : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc_k, Finset.sum_insert (by simp; omega)]
    have hk_term :
        (((k : ℕ) : ℂ) / k) ^ (m + m - q) * gaussSumC k (1 : DirichletCharacter ℂ k) =
          (k.totient : ℂ) := by
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_self hk_ne, one_pow, one_mul, hG_triv k]
      have hexp1 (m' : ℕ) : Complex.exp (2 * Real.pi * Complex.I * m' * k / k) = 1 := by
        have harg : 2 * Real.pi * Complex.I * (m' : ℂ) * (k : ℂ) / (k : ℂ) =
            ((m' : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      simp_rw [hexp1, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_coprimeResidues_eq_totient (by omega : 1 ≤ k)]
    rw [hk_term, Complex.add_re, Complex.natCast_re, mul_add]
    congr 1
    -- Express the remaining `j ∈ Icc 1 (k - 1)` sum via `sum_pow_mul_cexp_eq_sum_alkanCoeff`
    have hrem :
        (∑ j ∈ Finset.Icc 1 (k - 1),
            ((j : ℂ) / k) ^ (m + m - q) * gaussSumC j (1 : DirichletCharacter ℂ k)).re =
          (1 / (k : ℝ) ^ (m + m - q)) *
            ∑ j ∈ Finset.Icc 1 (m + m - q),
              (Nat.choose (m + m - q) j : ℝ) * (k : ℝ) ^ j *
                ((∑ α ∈ (Finset.Icc 1 (m + m - q - j + 1)).filter (fun α ↦ Even α),
                    (alkanCoeff (m + m - q - j) α : ℝ) * (α : ℝ) *
                      ∑ c ∈ Finset.Icc 0 (α / 2),
                        ((-1 : ℝ) ^ (c + α / 2) * ((α - c - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                            ((α - 2 * c).factorial : ℝ))) *
                          ∑ d ∈ Finset.Icc 0 ((α - 2 * c) / 2),
                            (-1 : ℝ) ^ d * (Nat.choose ((α - 2 * c) / 2) d : ℝ) *
                              sinPowSum k (α - 2 * d)) +
                 (∑ α ∈ (Finset.Icc 1 (m + m - q - j + 1)).filter (fun α ↦ ¬ Even α),
                    (alkanCoeff (m + m - q - j) α : ℝ) *
                      ∑ e ∈ Finset.Icc 0 ((α - 1) / 2),
                        ((-1 : ℝ) ^ (e + (α + 1) / 2) * ((α - 1 - e).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                            ((α - 1 - 2 * e).factorial : ℝ))) *
                          ∑ f ∈ Finset.Icc 0 ((α - 1 - 2 * e) / 2),
                            (-1 : ℝ) ^ f * (Nat.choose ((α - 1 - 2 * e) / 2) f : ℝ) *
                              sinPowSum k (α - 2 * f - 1))) := by
      simp_rw [hG_triv, div_pow, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.Icc 1 (k - 1))]
      have hsub_m' (m' : ℕ) (hm' : m' ∈ coprimeResidues k) :
          ∑ j ∈ Finset.Icc 1 (k - 1),
              (j : ℂ) ^ (m + m - q) / (k : ℂ) ^ (m + m - q) *
                Complex.exp (2 * Real.pi * Complex.I * m' * j / k) =
            ((1 / (k : ℝ) ^ (m + m - q) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 (m + m - q),
                (Nat.choose (m + m - q) j : ℂ) * (k : ℂ) ^ j *
                  ∑ α ∈ Finset.Icc 1 (m + m - q - j + 1),
                    (alkanCoeff (m + m - q - j) α : ℂ) *
                      (Complex.exp (2 * Real.pi * Complex.I * m' / k) - 1)⁻¹ ^ α := by
        rw [← sum_pow_mul_cexp_eq_sum_alkanCoeff hk hm' (by omega : 1 ≤ m + m - q), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring
      rw [Finset.sum_congr rfl fun m' hm' ↦ hsub_m' m' hm', ← Finset.mul_sum,
        Complex.re_ofReal_mul]
      simp_rw [Complex.re_sum]
      conv_lhs => rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
      have hreal1 : ((Nat.choose (m + m - q) j : ℂ) * (k : ℂ) ^ j) =
          (((Nat.choose (m + m - q) j : ℝ) * (k : ℝ) ^ j : ℝ) : ℂ) := by
        push_cast
        rfl
      simp_rw [hreal1, Complex.re_ofReal_mul, ← Finset.mul_sum]
      simp_rw [Complex.re_sum]
      rw [Finset.sum_comm (s := coprimeResidues k)]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (m + m - q - j + 1))
        (fun α ↦ Even α)]
      congr 1
      refine congrArg (fun x ↦ (Nat.choose (m + m - q) j : ℝ) * (k : ℝ) ^ j * x)
        (congrArg₂ (· + ·) ?_ ?_)
      · refine Finset.sum_congr (M := ℝ) rfl fun α hα ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hα
        have hreal2 : (alkanCoeff (m + m - q - j) α : ℂ) =
            ((alkanCoeff (m + m - q - j) α : ℝ) : ℂ) := by
          push_cast
          rfl
        simp_rw [hreal2, Complex.re_ofReal_mul, ← Finset.mul_sum]
        conv_rhs => rw [mul_assoc]
        congr 1
        rw [Finset.sum_congr (M := ℝ) rfl fun m' hm' ↦
          re_inv_cexp_sub_one_pow_of_even hk hm' hα.1.1 hα.2]
        rw [← Finset.mul_sum (s := coprimeResidues k), Finset.sum_comm (s := coprimeResidues k)]
        congr 1
        refine Finset.sum_congr (M := ℝ) rfl fun c _ ↦ ?_
        rw [← Finset.mul_sum (s := coprimeResidues k), Finset.sum_comm (s := coprimeResidues k)]
        congr 1
        refine Finset.sum_congr (M := ℝ) rfl fun d _ ↦ ?_
        simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, sinPowSum_def]
        congr 1
        congr 1
        refine Finset.sum_congr (M := ℝ) rfl fun m' _ ↦ ?_
        simp [div_eq_mul_inv, mul_assoc]
      · refine Finset.sum_congr (M := ℝ) rfl fun α hα ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hα
        have hreal2 : (alkanCoeff (m + m - q - j) α : ℂ) =
            ((alkanCoeff (m + m - q - j) α : ℝ) : ℂ) := by
          push_cast
          rfl
        simp_rw [hreal2, Complex.re_ofReal_mul, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_congr (M := ℝ) rfl fun m' hm' ↦
          re_inv_cexp_sub_one_pow_of_odd hk hm' hα.2]
        rw [Finset.sum_comm (s := coprimeResidues k)]
        refine Finset.sum_congr (M := ℝ) rfl fun e _ ↦ ?_
        rw [← Finset.mul_sum (s := coprimeResidues k), Finset.sum_comm (s := coprimeResidues k)]
        congr 1
        · congr 4 <;> omega
        · refine Finset.sum_congr (M := ℝ) (by congr 2; omega) fun f _ ↦ ?_
          have hsub_e : α - 2 * e - 1 = α - 1 - 2 * e := by omega
          rw [hsub_e]
          simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, sinPowSum_def]
          congr 1
          congr 1
          refine Finset.sum_congr (M := ℝ) rfl fun m' _ ↦ ?_
          simp [div_eq_mul_inv, mul_assoc]
    rw [hrem]
    ring
  rw [Complex.re_sum, Finset.sum_congr rfl hS_split, Finset.sum_add_distrib]
  have hvanish :
      ∑ q ∈ Finset.Icc 0 (m + m - 1),
        (Nat.choose (m + m) q : ℝ) * (bernoulli q : ℝ) * (k.totient : ℝ) = 0 := by
    rw [← Finset.sum_mul, sum_choose_mul_bernoulli_Icc_pred hr, zero_mul]
  rw [hvanish, zero_add]

/-- **Lemma 3.3** (`\label{lem:sineevenpowersum}`, line 464 of `arXiv:2307.01889`): inductive
formula for $\mathrm{SIN}(r) = \sum_{1 \le m \le k,\, (m, k)=1} \sin(\pi m / k)^{-r}$ when $r \ge 2$
is even and $k \ge 3$:
$$\mathrm{SIN}(r) = \frac{(-1)^{r/2 + 1} 2^r B_r}{r!} J_r(k) +
\frac{(-1)^{r/2} 2^r k^{r-1}}{r!} \sum_{q=0}^r \binom{r}{q} \frac{B_q}{k^{r-q}}
\sum_{j=1}^{r-q} \binom{r-q}{j} k^j \sum_{\alpha=1}^{r-q-j+1} A_{r-q-j, \alpha} E(\alpha)
\sum_{c=0}^{\lfloor \alpha/2 \rfloor}
\frac{(-1)^{c + \lfloor (\alpha+1)/2 \rfloor} (\alpha - c - 1)!}
{2^{2c+1} c! (2\lfloor \alpha/2 \rfloor - 2c)!}
\sum_{\substack{d=0 \\ \alpha - 2d \ne r}}^{\lfloor \alpha/2 \rfloor - c}
(-1)^d \binom{\lfloor \alpha/2 \rfloor - c}{d}
\mathrm{SIN}\!\left(2\left\lfloor \frac{\alpha}{2} \right\rfloor - 2d\right).$$ -/
theorem sinPowSum_even_rec {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) (heven : Even r) :
    sinPowSum k r =
      ((-1 : ℝ) ^ (r / 2 + 1) * (2 : ℝ) ^ r * (bernoulli r : ℝ) / (r.factorial : ℝ)) *
          (ArithmeticFunction.jordanTotient r k : ℝ) +
        ((-1 : ℝ) ^ (r / 2) * (2 : ℝ) ^ r * (k : ℝ) ^ (r - 1) / (r.factorial : ℝ)) *
          ∑ q ∈ Finset.Icc 0 r,
            (Nat.choose r q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (r - q)) *
              ∑ j ∈ Finset.Icc 1 (r - q),
                (Nat.choose (r - q) j : ℝ) * (k : ℝ) ^ j *
                  ∑ α ∈ Finset.Icc 1 (r - q - j + 1),
                    (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                      ∑ c ∈ Finset.Icc 0 (α / 2),
                        ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                            ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                          ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ r),
                            (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                              sinPowSum k (2 * (α / 2) - 2 * d) := by
  let _ : NeZero k := ⟨by omega⟩
  -- Step 1: Equate the two formulas for `L(r, 1)` from Equations `(21)` and `(22)`
  have h16 := dirichletLFunction_triv_eq_jordanTotient (k := k) hk hr heven
  have h18 := dirichletLFunction_triv_eq_sinPowSum (k := k) hk hr heven
  have hreal_eq :
      ((-1 : ℝ) ^ (r / 2 + 1) * (2 * Real.pi) ^ r * (bernoulli r : ℝ) /
          (2 * (r.factorial : ℝ))) *
        ((ArithmeticFunction.jordanTotient r k : ℝ) / (k : ℝ) ^ r) =
      ((-1 : ℝ) ^ (r / 2 + 1) * (2 : ℝ) ^ (r - 1) * Real.pi ^ r /
          ((k : ℝ) * (r.factorial : ℝ))) *
        ∑ q ∈ Finset.Icc 0 r,
          (Nat.choose r q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (r - q)) *
            ∑ j ∈ Finset.Icc 1 (r - q),
              (Nat.choose (r - q) j : ℝ) * (k : ℝ) ^ j *
                ((∑ α ∈ (Finset.Icc 1 (r - q - j + 1)).filter (fun α ↦ Even α),
                    (alkanCoeff (r - q - j) α : ℝ) * (α : ℝ) *
                      ∑ c ∈ Finset.Icc 0 (α / 2),
                        ((-1 : ℝ) ^ (c + α / 2) * ((α - c - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                            ((α - 2 * c).factorial : ℝ))) *
                          ∑ d ∈ Finset.Icc 0 ((α - 2 * c) / 2),
                            (-1 : ℝ) ^ d * (Nat.choose ((α - 2 * c) / 2) d : ℝ) *
                              sinPowSum k (α - 2 * d)) +
                 (∑ α ∈ (Finset.Icc 1 (r - q - j + 1)).filter (fun α ↦ ¬ Even α),
                    (alkanCoeff (r - q - j) α : ℝ) *
                      ∑ e ∈ Finset.Icc 0 ((α - 1) / 2),
                        ((-1 : ℝ) ^ (e + (α + 1) / 2) * ((α - 1 - e).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                            ((α - 1 - 2 * e).factorial : ℝ))) *
                          ∑ f ∈ Finset.Icc 0 ((α - 1 - 2 * e) / 2),
                            (-1 : ℝ) ^ f * (Nat.choose ((α - 1 - 2 * e) / 2) f : ℝ) *
                              sinPowSum k (α - 2 * f - 1))) :=
    Complex.ofReal_injective (h16.symm.trans h18)
  -- Step 2: Unify the `Even α` and `¬ Even α` sums into a single `evenParityWeight α` sum
  have hunify (q j : ℕ) :
      ((∑ α ∈ (Finset.Icc 1 (r - q - j + 1)).filter (fun α ↦ Even α),
          (alkanCoeff (r - q - j) α : ℝ) * (α : ℝ) *
            ∑ c ∈ Finset.Icc 0 (α / 2),
              ((-1 : ℝ) ^ (c + α / 2) * ((α - c - 1).factorial : ℝ) /
                ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                  ((α - 2 * c).factorial : ℝ))) *
                ∑ d ∈ Finset.Icc 0 ((α - 2 * c) / 2),
                  (-1 : ℝ) ^ d * (Nat.choose ((α - 2 * c) / 2) d : ℝ) *
                    sinPowSum k (α - 2 * d)) +
       (∑ α ∈ (Finset.Icc 1 (r - q - j + 1)).filter (fun α ↦ ¬ Even α),
          (alkanCoeff (r - q - j) α : ℝ) *
            ∑ e ∈ Finset.Icc 0 ((α - 1) / 2),
              ((-1 : ℝ) ^ (e + (α + 1) / 2) * ((α - 1 - e).factorial : ℝ) /
                ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                  ((α - 1 - 2 * e).factorial : ℝ))) *
                ∑ f ∈ Finset.Icc 0 ((α - 1 - 2 * e) / 2),
                  (-1 : ℝ) ^ f * (Nat.choose ((α - 1 - 2 * e) / 2) f : ℝ) *
                    sinPowSum k (α - 2 * f - 1))) =
      ∑ α ∈ Finset.Icc 1 (r - q - j + 1),
        (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
          ∑ c ∈ Finset.Icc 0 (α / 2),
            ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
              ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
              ∑ d ∈ Finset.Icc 0 (α / 2 - c),
                (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                  sinPowSum k (2 * (α / 2) - 2 * d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (r - q - j + 1)) (fun α ↦ Even α)]
    congr 1
    · refine Finset.sum_congr rfl fun α hα ↦ ?_
      simp only [Finset.mem_filter] at hα
      rw [evenParityWeight_of_even hα.2]
      obtain ⟨u, rfl⟩ := hα.2
      have hdiv1 : (u + u) / 2 = u := by omega
      have hdiv2 : (u + u + 1) / 2 = u := by omega
      rw [hdiv1, hdiv2]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hsub1 : 2 * u - 2 * c = u + u - 2 * c := by omega
      have hdiv3 : (u + u - 2 * c) / 2 = u - c := by omega
      rw [hsub1, hdiv3]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hsub2 : 2 * u - 2 * d = u + u - 2 * d := by omega
      rw [hsub2]
    · refine Finset.sum_congr rfl fun α hα ↦ ?_
      simp only [Finset.mem_filter] at hα
      have hodd : Odd α := Nat.not_even_iff_odd.mp hα.2
      rw [evenParityWeight_of_odd hodd, Nat.cast_one, mul_one]
      obtain ⟨u, rfl⟩ := hodd
      have hdiv1 : (2 * u + 1) / 2 = u := by omega
      have hdiv2 : (2 * u + 1 - 1) / 2 = u := by omega
      rw [hdiv1, hdiv2]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hsub1 : 2 * u + 1 - 1 - c = 2 * u + 1 - c - 1 := by omega
      have hsub2 : 2 * u - 2 * c = 2 * u + 1 - 1 - 2 * c := by omega
      have hdiv3 : (2 * u + 1 - 1 - 2 * c) / 2 = u - c := by omega
      rw [hsub1, hsub2, hdiv3]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hsub3 : 2 * u - 2 * d = 2 * u + 1 - 2 * d - 1 := by omega
      rw [hsub3]
  simp_rw [hunify] at hreal_eq
  -- Step 3: Split the `d` sum into `α - 2 * d = r` (which occurs iff `(q, j, α, d) = (0, 1, r, 0)`)
  -- and `α - 2 * d ≠ r`
  have hsplit_inner (q : ℕ) (hq : q ∈ Finset.Icc 0 r) (j : ℕ) (hj : j ∈ Finset.Icc 1 (r - q)) :
      (∑ α ∈ Finset.Icc 1 (r - q - j + 1),
          (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
            ∑ c ∈ Finset.Icc 0 (α / 2),
              ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                  ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                ∑ d ∈ Finset.Icc 0 (α / 2 - c),
                  (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                    sinPowSum k (2 * (α / 2) - 2 * d)) =
        (if q = 0 ∧ j = 1 then
          (alkanCoeff (r - 1) r : ℝ) * (r : ℝ) *
            (∑ c ∈ Finset.Icc 0 (r / 2),
              (-1 : ℝ) ^ (c + r / 2) * ((r - c - 1).factorial : ℝ) /
                ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) * ((r - 2 * c).factorial : ℝ))) *
              sinPowSum k r
        else 0) +
        (∑ α ∈ Finset.Icc 1 (r - q - j + 1),
          (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
            ∑ c ∈ Finset.Icc 0 (α / 2),
              ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                  ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ r),
                  (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                    sinPowSum k (2 * (α / 2) - 2 * d)) := by
    simp only [Finset.mem_Icc] at hq hj
    have hterm_α (α : ℕ) (hα : α ∈ Finset.Icc 1 (r - q - j + 1)) :
        (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
            ∑ c ∈ Finset.Icc 0 (α / 2),
              ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                  ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                ∑ d ∈ Finset.Icc 0 (α / 2 - c),
                  (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                    sinPowSum k (2 * (α / 2) - 2 * d) =
          (if q = 0 ∧ j = 1 ∧ α = r then
            (alkanCoeff (r - 1) r : ℝ) * (r : ℝ) *
              (∑ c ∈ Finset.Icc 0 (r / 2),
                (-1 : ℝ) ^ (c + r / 2) * ((r - c - 1).factorial : ℝ) /
                  ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) * ((r - 2 * c).factorial : ℝ))) *
                sinPowSum k r
          else 0) +
          (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
            ∑ c ∈ Finset.Icc 0 (α / 2),
              ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                  ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ r),
                  (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                    sinPowSum k (2 * (α / 2) - 2 * d) := by
      simp only [Finset.mem_Icc] at hα
      have hd_split (c : ℕ) (hc : c ∈ Finset.Icc 0 (α / 2)) :
          ∑ d ∈ Finset.Icc 0 (α / 2 - c),
              (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) * sinPowSum k (2 * (α / 2) - 2 * d) =
            (if q = 0 ∧ j = 1 ∧ α = r then sinPowSum k r else 0) +
            ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ r),
              (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                sinPowSum k (2 * (α / 2) - 2 * d) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 0 (α / 2 - c))
          (fun d ↦ α - 2 * d = r)]
        congr 1
        simp only [Finset.mem_Icc] at hc
        by_cases hcond : q = 0 ∧ j = 1 ∧ α = r
        · obtain ⟨hq0, hj1, hαr⟩ := hcond
          subst hq0 hj1 α
          rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
          have hfilt : (Finset.Icc 0 (r / 2 - c)).filter (fun d ↦ r - 2 * d = r) = {0} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
            omega
          rw [hfilt, Finset.sum_singleton]
          obtain ⟨m, rfl⟩ := heven
          have hdiv : 2 * ((m + m) / 2) - 0 = m + m := by omega
          simp [hdiv]
        · rw [ite_eq_right hcond]
          refine Finset.sum_eq_zero fun d hd ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hd
          omega
      have hsum_c :
          (∑ c ∈ Finset.Icc 0 (α / 2),
              ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                  ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                ∑ d ∈ Finset.Icc 0 (α / 2 - c),
                  (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                    sinPowSum k (2 * (α / 2) - 2 * d)) =
            ∑ c ∈ Finset.Icc 0 (α / 2),
              ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                  ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                ((if q = 0 ∧ j = 1 ∧ α = r then sinPowSum k r else 0) +
                  ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ r),
                    (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                      sinPowSum k (2 * (α / 2) - 2 * d)) :=
        Finset.sum_congr rfl fun c hc ↦ by rw [hd_split c hc]
      rw [hsum_c]
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      by_cases hcond : q = 0 ∧ j = 1 ∧ α = r
      · obtain ⟨hq0, hj1, hαr⟩ := hcond
        subst hq0 hj1 α
        rw [ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_left ⟨rfl, rfl, rfl⟩,
          evenParityWeight_of_even heven]
        obtain ⟨m, rfl⟩ := heven
        have hsub0 : m + m - 0 - 1 = m + m - 1 := by omega
        have hdiv1 : (m + m + 1) / 2 = (m + m) / 2 := by omega
        have hdiv2 : 2 * ((m + m) / 2) = m + m := by omega
        rw [hsub0, hdiv1, hdiv2, ← Finset.sum_mul]
        ring
      · rw [ite_eq_right hcond, ite_eq_right hcond]
        simp
    rw [Finset.sum_congr rfl hterm_α, Finset.sum_add_distrib]
    congr 1
    by_cases hqj : q = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := hqj
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have hr_mem : r ∈ Finset.Icc 1 (r - 0 - 1 + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single r
        (fun b _ hb ↦ by
          have hne : ¬ (0 = 0 ∧ 1 = 1 ∧ b = r) := by omega
          rw [ite_eq_right hne])
        (fun h ↦ absurd hr_mem h), ite_eq_left ⟨rfl, rfl, rfl⟩]
    · rw [ite_eq_right hqj]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : ¬ (q = 0 ∧ j = 1 ∧ b = r) := fun h ↦ hqj ⟨h.1, h.2.1⟩
      rw [ite_eq_right hne]
  -- Collapse the `(q = 0 ∧ j = 1)` isolated `sinPowSum k r` term across the `q` and `j` sums
  have hcollapse :
      (∑ q ∈ Finset.Icc 0 r,
          (Nat.choose r q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (r - q)) *
            ∑ j ∈ Finset.Icc 1 (r - q),
              (Nat.choose (r - q) j : ℝ) * (k : ℝ) ^ j *
                ∑ α ∈ Finset.Icc 1 (r - q - j + 1),
                  (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                    ∑ c ∈ Finset.Icc 0 (α / 2),
                      ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                        ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                          ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                        ∑ d ∈ Finset.Icc 0 (α / 2 - c),
                          (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                            sinPowSum k (2 * (α / 2) - 2 * d)) =
        ((1 / (k : ℝ) ^ r) * ((r : ℝ) * (k : ℝ)) * (alkanCoeff (r - 1) r : ℝ) *
          ((r : ℝ) * ∑ c ∈ Finset.Icc 0 (r / 2),
            (-1 : ℝ) ^ (c + r / 2) * ((r - c - 1).factorial : ℝ) /
              ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) * ((r - 2 * c).factorial : ℝ))) *
          sinPowSum k r) +
        (∑ q ∈ Finset.Icc 0 r,
          (Nat.choose r q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (r - q)) *
            ∑ j ∈ Finset.Icc 1 (r - q),
              (Nat.choose (r - q) j : ℝ) * (k : ℝ) ^ j *
                ∑ α ∈ Finset.Icc 1 (r - q - j + 1),
                  (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                    ∑ c ∈ Finset.Icc 0 (α / 2),
                      ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                        ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                          ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                        ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ r),
                          (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                            sinPowSum k (2 * (α / 2) - 2 * d)) := by
    have hq_step (q : ℕ) (hq : q ∈ Finset.Icc 0 r) :
        (Nat.choose r q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (r - q)) *
          ∑ j ∈ Finset.Icc 1 (r - q),
            (Nat.choose (r - q) j : ℝ) * (k : ℝ) ^ j *
              ∑ α ∈ Finset.Icc 1 (r - q - j + 1),
                (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                  ∑ c ∈ Finset.Icc 0 (α / 2),
                    ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                      ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                        ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                      ∑ d ∈ Finset.Icc 0 (α / 2 - c),
                        (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                          sinPowSum k (2 * (α / 2) - 2 * d) =
        (if q = 0 then
          (1 / (k : ℝ) ^ r) * ((r : ℝ) * (k : ℝ)) * (alkanCoeff (r - 1) r : ℝ) *
            ((r : ℝ) * ∑ c ∈ Finset.Icc 0 (r / 2),
              (-1 : ℝ) ^ (c + r / 2) * ((r - c - 1).factorial : ℝ) /
                ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) * ((r - 2 * c).factorial : ℝ))) *
            sinPowSum k r
        else 0) +
        (Nat.choose r q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (r - q)) *
          ∑ j ∈ Finset.Icc 1 (r - q),
            (Nat.choose (r - q) j : ℝ) * (k : ℝ) ^ j *
              ∑ α ∈ Finset.Icc 1 (r - q - j + 1),
                (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                  ∑ c ∈ Finset.Icc 0 (α / 2),
                    ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                      ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                        ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                      ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ r),
                        (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                          sinPowSum k (2 * (α / 2) - 2 * d) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hsplit_inner q hq j hj]]
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      by_cases hq0 : q = 0
      · subst hq0
        rw [ite_eq_left rfl]
        have h1_mem : 1 ∈ Finset.Icc 1 (r - 0) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        rw [Finset.sum_eq_single 1
          (fun b _ hb ↦ by
            have hne : ¬ (0 = 0 ∧ b = 1) := by omega
            rw [ite_eq_right hne, mul_zero])
          (fun h ↦ absurd h1_mem h), ite_eq_left ⟨rfl, rfl⟩]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, bernoulli_zero, Rat.cast_one,
          Nat.sub_zero, Nat.choose_one_right, pow_one]
        ring
      · rw [ite_eq_right hq0]
        have hzero :
            ∑ j ∈ Finset.Icc 1 (r - q),
              (Nat.choose (r - q) j : ℝ) * (k : ℝ) ^ j *
                (if q = 0 ∧ j = 1 then
                  (alkanCoeff (r - 1) r : ℝ) * (r : ℝ) *
                    (∑ c ∈ Finset.Icc 0 (r / 2),
                      (-1 : ℝ) ^ (c + r / 2) * ((r - c - 1).factorial : ℝ) /
                        ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) * ((r - 2 * c).factorial : ℝ))) *
                      sinPowSum k r
                else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hne : ¬ (q = 0 ∧ b = 1) := fun h ↦ hq0 h.1
          rw [ite_eq_right hne, mul_zero]
        rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl hq_step, Finset.sum_add_distrib]
    congr 1
    have h0_mem : 0 ∈ Finset.Icc 0 r := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [Finset.sum_eq_single 0 (fun b _ hb ↦ ite_eq_right hb) (fun h ↦ absurd h0_mem h),
      ite_eq_left rfl]
  rw [hcollapse] at hreal_eq
  -- Step 4: Evaluate the isolated `sinPowSum k r` coefficient to `π ^ r / (2 * k ^ r)` and solve
  have hlead_coeff :
      ((-1 : ℝ) ^ (r / 2 + 1) * (2 : ℝ) ^ (r - 1) * Real.pi ^ r /
          ((k : ℝ) * (r.factorial : ℝ))) *
        ((1 / (k : ℝ) ^ r) * ((r : ℝ) * (k : ℝ)) * (alkanCoeff (r - 1) r : ℝ) *
          ((r : ℝ) * ∑ c ∈ Finset.Icc 0 (r / 2),
            (-1 : ℝ) ^ (c + r / 2) * ((r - c - 1).factorial : ℝ) /
              ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) * ((r - 2 * c).factorial : ℝ)))) =
        Real.pi ^ r / (2 * (k : ℝ) ^ r) := by
    rw [alkanCoeff_pred_self (by omega : 1 ≤ r), sum_chebyshevT_coeff_eq hr]
    obtain ⟨m, rfl⟩ := heven
    have hdiv : (m + m) / 2 = m := by omega
    have hr_fac :
        (((m + m).factorial : ℝ)) = ((m + m : ℕ) : ℝ) * ((m + m - 1).factorial : ℝ) := by
      have h1 : m + m = (m + m - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [Nat.cast_mul]
      congr 1
      exact_mod_cast h1.symm
    have hm1_r : (-1 : ℝ) ^ (m + m - 1) = -1 := by
      have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
      exact Odd.neg_one_pow hodd
    have h2pow : (2 : ℝ) ^ (m + m) = (2 : ℝ) ^ (m + m - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m + m)]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkpow_ne : (k : ℝ) ^ (m + m) ≠ 0 := pow_ne_zero _ hk_ne
    have hfac1_ne : ((m + m - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2m_ne : ((m + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hdiv, hr_fac, h2pow]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [hm1_r]
    field_simp
    rw [← pow_add, Odd.neg_one_pow ⟨m, by ring⟩]
    norm_num
  -- Multiply `hreal_eq` by `(2 * k ^ r) / π ^ r`
  have hpi_ne : Real.pi ^ r ≠ 0 := pow_ne_zero r Real.pi_ne_zero
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkpow_ne : (k : ℝ) ^ r ≠ 0 := pow_ne_zero r hk_ne
  have hk1_ne : (k : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) hk_ne
  have h2pow_ne : (2 : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) (by norm_num)
  have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hk_split : (k : ℝ) ^ r = (k : ℝ) ^ (r - 1) * (k : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have h2_split : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hm1_flip : (-1 : ℝ) ^ (r / 2 + 1) = -((-1 : ℝ) ^ (r / 2)) := by
    rw [pow_succ']
    ring
  -- Rearrange `hreal_eq` using `mul_add` and `hlead_coeff`
  have h_isolated :
      Real.pi ^ r / (2 * (k : ℝ) ^ r) * sinPowSum k r =
        ((-1 : ℝ) ^ (r / 2 + 1) * (2 * Real.pi) ^ r * (bernoulli r : ℝ) /
            (2 * (r.factorial : ℝ))) *
          ((ArithmeticFunction.jordanTotient r k : ℝ) / (k : ℝ) ^ r) -
        ((-1 : ℝ) ^ (r / 2 + 1) * (2 : ℝ) ^ (r - 1) * Real.pi ^ r /
            ((k : ℝ) * (r.factorial : ℝ))) *
          ∑ q ∈ Finset.Icc 0 r,
            (Nat.choose r q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (r - q)) *
              ∑ j ∈ Finset.Icc 1 (r - q),
                (Nat.choose (r - q) j : ℝ) * (k : ℝ) ^ j *
                  ∑ α ∈ Finset.Icc 1 (r - q - j + 1),
                    (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                      ∑ c ∈ Finset.Icc 0 (α / 2),
                        ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                            ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                          ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ r),
                            (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                              sinPowSum k (2 * (α / 2) - 2 * d) := by
    rw [mul_add, ← mul_assoc _ _ (sinPowSum k r), hlead_coeff] at hreal_eq
    linarith
  calc
    sinPowSum k r
      = (2 * (k : ℝ) ^ r / Real.pi ^ r) * (Real.pi ^ r / (2 * (k : ℝ) ^ r) * sinPowSum k r) := by
          field_simp
    _ = (2 * (k : ℝ) ^ r / Real.pi ^ r) *
          (((-1 : ℝ) ^ (r / 2 + 1) * (2 * Real.pi) ^ r * (bernoulli r : ℝ) /
              (2 * (r.factorial : ℝ))) *
            ((ArithmeticFunction.jordanTotient r k : ℝ) / (k : ℝ) ^ r) -
          ((-1 : ℝ) ^ (r / 2 + 1) * (2 : ℝ) ^ (r - 1) * Real.pi ^ r /
              ((k : ℝ) * (r.factorial : ℝ))) *
            ∑ q ∈ Finset.Icc 0 r,
              (Nat.choose r q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (r - q)) *
                ∑ j ∈ Finset.Icc 1 (r - q),
                  (Nat.choose (r - q) j : ℝ) * (k : ℝ) ^ j *
                    ∑ α ∈ Finset.Icc 1 (r - q - j + 1),
                      (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                        ∑ c ∈ Finset.Icc 0 (α / 2),
                          ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                            ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                              ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                            ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ r),
                              (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                                sinPowSum k (2 * (α / 2) - 2 * d)) := by
          rw [h_isolated]
    _ = ((-1 : ℝ) ^ (r / 2 + 1) * (2 : ℝ) ^ r * (bernoulli r : ℝ) / (r.factorial : ℝ)) *
            (ArithmeticFunction.jordanTotient r k : ℝ) +
          ((-1 : ℝ) ^ (r / 2) * (2 : ℝ) ^ r * (k : ℝ) ^ (r - 1) / (r.factorial : ℝ)) *
            ∑ q ∈ Finset.Icc 0 r,
              (Nat.choose r q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (r - q)) *
                ∑ j ∈ Finset.Icc 1 (r - q),
                  (Nat.choose (r - q) j : ℝ) * (k : ℝ) ^ j *
                    ∑ α ∈ Finset.Icc 1 (r - q - j + 1),
                      (alkanCoeff (r - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                        ∑ c ∈ Finset.Icc 0 (α / 2),
                          ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                            ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                              ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                            ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ r),
                              (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                                sinPowSum k (2 * (α / 2) - 2 * d) := by
          rw [mul_pow, hk_split, h2_split, hm1_flip]
          field_simp
          ring

end TrivialCharacterAndSineRec

end Papers.arxiv_2307_01889
