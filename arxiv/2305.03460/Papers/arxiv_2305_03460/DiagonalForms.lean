module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On a polynomial
   bound for the orbital diameter of primitive affine groups", arXiv:2305.03460 (v1),
   https://arxiv.org/abs/2305.03460v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.CarlitzUchiyama

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Carlitz–Uchiyama Bound, Karatsuba's Diagonal Congruence System, and Binomial Power-Sum Elimination

This module formalizes the exponential-sum and diagonal-congruence machinery in Section 2 of
Saveliy V. Skresanov, *On a polynomial bound for the orbital diameter of primitive affine groups*
(`main.tex`, `arXiv:2305.03460v1`), proved unconditionally under
standard Lean axioms:

1. **Carlitz–Uchiyama polynomial additive character sum bound**
   (`Papers.arxiv_2305_03460.norm_sum_addChar_eval_le`), recalled 1-to-1 from
   `PaperLib.NumberTheory.ExponentialSum.CarlitzUchiyama`
   (`Polynomial.norm_sum_addChar_eval_le`): for a finite field $k$ of prime characteristic $p$, a
   polynomial $f \in k[X]$ of degree $d \ge 1$ with $p \nmid d$, and any nontrivial additive
   character $\psi : k \to \mathbb{C}^\times$,
   $$
     \left\| \sum_{a \in k} \psi(f(a)) \right\| \le (d - 1)\sqrt{|k|}.
   $$
2. **Karatsuba's diagonal congruence system**
   (`Papers.arxiv_2305_03460.exists_pow_sum_eq`,
   `Papers.arxiv_2305_03460.exists_newtonPowerSumMap_eq`), recalled 1-to-1 from
   `PaperLib.NumberTheory.ExponentialSum.CarlitzUchiyama` (`ZMod.exists_pow_sum_eq`,
   `ZMod.exists_newtonPowerSumMap_eq`): for any $k \ge 1$, prime $p \ge 9k^2$, integer
   $m > 4k \log k$, and target tuple $(b_1, \dots, b_k) \in \mathbb{F}_p^k$, there exist
   $x_1, \dots, x_m \in \mathbb{F}_p$ such that $\sum_{j=1}^m x_j^i = b_i$ for all
   $1 \le i \le k$.
3. **Binomial-polynomial identity and power-sum elimination**
   (`Papers.arxiv_2305_03460.natCast_factorial_mul_val_choose`,
   `Papers.arxiv_2305_03460.val_choose_eq_prod_div_factorial`,
   `Papers.arxiv_2305_03460.exists_sum_val_choose_eq`): in $\mathbb{F}_p$,
   $i! \binom{x}{i} = \prod_{r=0}^{i-1}(x - r)$ for the canonical representative of
   $x \in \mathbb{F}_p$, and for $k \ge 2$, $p \ge 9(k - 1)^2$, $m > 4(k - 1)\log(k - 1)$, and
   $\alpha \in \mathbb{F}_p$, there exist $x_1, \dots, x_m \in \mathbb{F}_p$ whose binomial sums
   equal $m$ at $i = 0$, $0$ for $0 < i < k - 1$, and $\alpha$ at $i = k - 1$.

## Main declarations

- `Papers.arxiv_2305_03460.norm_sum_addChar_eval_le`: 1-to-1 recall of the Carlitz–Uchiyama
  bound `Polynomial.norm_sum_addChar_eval_le` from
  `PaperLib.NumberTheory.ExponentialSum.CarlitzUchiyama`.
- `Papers.arxiv_2305_03460.exists_pow_sum_eq`,
  `Papers.arxiv_2305_03460.exists_newtonPowerSumMap_eq`: 1-to-1 recalls of Karatsuba's diagonal
  congruence theorem from `PaperLib.NumberTheory.ExponentialSum.CarlitzUchiyama`.
- `Papers.arxiv_2305_03460.natCast_factorial_mul_val_choose`,
  `Papers.arxiv_2305_03460.val_choose_eq_prod_div_factorial`: falling factorial polynomial
  representation of $\binom{x}{i}$ in $\mathbb{F}_p$.
- `Papers.arxiv_2305_03460.exists_sum_val_choose_eq`: simultaneous binomial-coefficient sum
  prescribes $m$ at $0$, $0$ on $0 < i < k - 1$, and an arbitrary $\alpha \in \mathbb{F}_p$ at
  $k - 1$.
- `Papers.arxiv_2305_03460.exists_newtonPowerSumMap_eq_37_two`,
  `Papers.arxiv_2305_03460.exists_sum_val_choose_eq_37_three`: concrete sharp-threshold
  benchmark witnesses at $p = 37$.

## Source correspondence

`main.tex` (`arXiv:2305.03460v1`), Section 2:
- Weil / Carlitz–Uchiyama exponential sum input (lines 118–120):
  `Papers.arxiv_2305_03460.norm_sum_addChar_eval_le`.
- Lemma 2 (`\label{forms}`, lines 122–134): `Papers.arxiv_2305_03460.exists_pow_sum_eq`,
  `Papers.arxiv_2305_03460.exists_newtonPowerSumMap_eq`.
- Binomial polynomial identity and elimination system in the proof of Theorem 1 (lines 152–179):
  `Papers.arxiv_2305_03460.natCast_factorial_mul_val_choose`,
  `Papers.arxiv_2305_03460.val_choose_eq_prod_div_factorial`,
  `Papers.arxiv_2305_03460.exists_sum_val_choose_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03460

open scoped BigOperators Polynomial

/-! ### 1. Carlitz–Uchiyama bound and Karatsuba's diagonal congruence system -/

section DiagonalSystem

/-- **Carlitz–Uchiyama bound for polynomial additive character sums**: over a finite field $k$ of
prime characteristic $p$, for every polynomial $f \in k[X]$ of degree $d \ge 1$ with $p \nmid d$
and every nontrivial additive character $\psi : \mathrm{AddChar}\,k\,\mathbb{C}$,
$\left\|\sum_{a \in k} \psi(f(a))\right\| \le (d - 1)\sqrt{|k|}$. Recalled 1-to-1 from
`Polynomial.norm_sum_addChar_eval_le` in
`PaperLib.NumberTheory.ExponentialSum.CarlitzUchiyama`. -/
theorem norm_sum_addChar_eval_le
    {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [CharP k p]
    {f : k[X]} (hf : 1 ≤ f.natDegree) (hp_ndvd : ¬ p ∣ f.natDegree)
    {ψ : AddChar k ℂ} (hψ : ψ ≠ 1) :
    ‖∑ a : k, (ψ (f.eval a) : ℂ)‖ ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k) :=
  Polynomial.norm_sum_addChar_eval_le hf hp_ndvd hψ

/-- **Karatsuba's diagonal congruence theorem**: for any integer $k \ge 1$, prime $p \ge 9k^2$,
integer $m > 4k \log k$, and target values $b_0, \dots, b_{k-1} \in \mathbb{Z}/p\mathbb{Z}$, there
exists $x : \mathrm{Fin}\,m \to \mathbb{Z}/p\mathbb{Z}$ such that
$\sum_{j \in \mathrm{Fin}\,m} x_j^{i + 1} = b_i$ for every $i \in \mathrm{Fin}\,k$. Recalled
1-to-1 from `ZMod.exists_pow_sum_eq` in
`PaperLib.NumberTheory.ExponentialSum.CarlitzUchiyama`. -/
theorem exists_pow_sum_eq
    {p k m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hpk : 9 * k ^ 2 ≤ p)
    (hm : 4 * (k : ℝ) * Real.log k < (m : ℝ)) (b : Fin k → ZMod p) :
    ∃ x : Fin m → ZMod p, ∀ i : Fin k, ∑ j : Fin m, x j ^ (i.val + 1) = b i :=
  ZMod.exists_pow_sum_eq hk hpk hm b

/-- Reformulation of `Papers.arxiv_2305_03460.exists_pow_sum_eq` in terms of
`Pi.newtonPowerSumMap`: for $k \ge 1$, prime $p \ge 9k^2$, $m > 4k \log k$, and
$b : \mathrm{Fin}\,k \to \mathbb{Z}/p\mathbb{Z}$, the simultaneous Newton power-sum map
`Pi.newtonPowerSumMap k` hits $b$ on $(\mathbb{Z}/p\mathbb{Z})^m$. Recalled 1-to-1 from
`ZMod.exists_newtonPowerSumMap_eq` in
`PaperLib.NumberTheory.ExponentialSum.CarlitzUchiyama`. -/
theorem exists_newtonPowerSumMap_eq
    {p k m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hpk : 9 * k ^ 2 ≤ p)
    (hm : 4 * (k : ℝ) * Real.log k < (m : ℝ)) (b : Fin k → ZMod p) :
    ∃ x : Fin m → ZMod p, Pi.newtonPowerSumMap k x = b :=
  ZMod.exists_newtonPowerSumMap_eq hk hpk hm b

end DiagonalSystem

/-! ### 2. Falling factorial polynomial identity and binomial-sum elimination -/

section BinomialSums

/-- In $\mathbb{Z}/p\mathbb{Z}$ ($p \ne 0$), multiplying $\binom{\mathrm{val}(x)}{i}$ by $i!$ gives
the falling factorial product $\prod_{r=0}^{i-1} (x - r)$. -/
theorem natCast_factorial_mul_val_choose {p : ℕ} [NeZero p] (x : ZMod p) (i : ℕ) :
    ((i.factorial : ℕ) : ZMod p) * ((x.val.choose i : ℕ) : ZMod p) =
      ∏ r ∈ Finset.range i, (x - (r : ZMod p)) := by
  have hx : (x.val : ZMod p) = x := ZMod.natCast_zmod_val x
  by_cases hlt : x.val < i
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by rw [hx, sub_self])).symm
  · have hle : i ≤ x.val := Nat.le_of_not_lt hlt
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrx : r ≤ x.val := le_trans (Nat.le_of_lt (Finset.mem_range.mp hr)) hle
    rw [Nat.cast_sub hrx, hx]

private lemma natCast_factorial_ne_zero {p i : ℕ} [Fact p.Prime] (hi : i < p) :
    ((i.factorial : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  have hp : p.Prime := Fact.out
  induction i with
  | zero => exact hp.not_dvd_one
  | succ r ih =>
    rw [Nat.factorial_succ, hp.dvd_mul, not_or]
    exact ⟨fun hd ↦ not_le_of_gt hi (Nat.le_of_dvd (Nat.succ_pos r) hd), ih (by omega)⟩

/-- For a prime $p$ and $i < p$, $\binom{\mathrm{val}(x)}{i}$ in $\mathbb{Z}/p\mathbb{Z}$ equals
$\left(\prod_{r=0}^{i-1} (x - r)\right) / i!$. -/
theorem val_choose_eq_prod_div_factorial {p : ℕ} [Fact p.Prime] (x : ZMod p) {i : ℕ}
    (hi : i < p) :
    ((x.val.choose i : ℕ) : ZMod p) =
      (∏ r ∈ Finset.range i, (x - (r : ZMod p))) / ((i.factorial : ℕ) : ZMod p) := by
  rw [← natCast_factorial_mul_val_choose x i,
    mul_div_cancel_left₀ _ (natCast_factorial_ne_zero hi)]

private noncomputable def fallingPoly (p i : ℕ) : (ZMod p)[X] :=
  ∏ r ∈ Finset.range i, (Polynomial.X - Polynomial.C (r : ZMod p))

private lemma eval_fallingPoly {p : ℕ} (i : ℕ) (t : ZMod p) :
    (fallingPoly p i).eval t = ∏ r ∈ Finset.range i, (t - (r : ZMod p)) := by
  simp [fallingPoly, Polynomial.eval_prod]

private lemma monic_fallingPoly (p i : ℕ) : (fallingPoly p i).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (r : ZMod p)

private lemma natDegree_fallingPoly {p : ℕ} [Nontrivial (ZMod p)] (i : ℕ) :
    (fallingPoly p i).natDegree = i := by
  rw [fallingPoly, Polynomial.natDegree_prod_of_monic (Finset.range i)
    (fun r ↦ Polynomial.X - Polynomial.C (r : ZMod p))
    (fun r _ ↦ Polynomial.monic_X_sub_C (r : ZMod p))]
  have hsum : (∑ r ∈ Finset.range i, (Polynomial.X - Polynomial.C (r : ZMod p)).natDegree) =
      ∑ _r ∈ Finset.range i, 1 :=
    Finset.sum_congr rfl fun r _ ↦ Polynomial.natDegree_X_sub_C (r : ZMod p)
  rw [hsum]
  simp

private lemma coeff_zero_fallingPoly {p i : ℕ} (hi : 0 < i) :
    (fallingPoly p i).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_fallingPoly]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp)

private lemma eval_fallingPoly_eq_pow_add_sum {p : ℕ} [Nontrivial (ZMod p)] {i : ℕ}
    (hi : 0 < i) (t : ZMod p) :
    (fallingPoly p i).eval t =
      t ^ i + ∑ r ∈ Finset.range (i - 1), (fallingPoly p i).coeff (r + 1) * t ^ (r + 1) := by
  set q := fallingPoly p i
  rw [Polynomial.eval_eq_sum_range, show q.natDegree = i from natDegree_fallingPoly i,
    Finset.sum_range_succ]
  have hlead : q.coeff i = 1 := by
    simpa [q, natDegree_fallingPoly i] using (monic_fallingPoly p i).coeff_natDegree
  have hlow : (∑ s ∈ Finset.range i, q.coeff s * t ^ s) =
      ∑ r ∈ Finset.range (i - 1), q.coeff (r + 1) * t ^ (r + 1) := by
    rw [show Finset.range i = Finset.range (i - 1 + 1) by congr 1; omega, Finset.sum_range_succ',
      show q.coeff 0 = 0 from coeff_zero_fallingPoly hi, zero_mul, add_zero]
  rw [hlead, one_mul, hlow, add_comm]

/-- For any $k \ge 2$, prime $p \ge 9(k - 1)^2$, integer $m > 4(k - 1)\log(k - 1)$, and target
$\alpha \in \mathbb{Z}/p\mathbb{Z}$, there exists $x : \mathrm{Fin}\,m \to \mathbb{Z}/p\mathbb{Z}$
such that $\sum_{j} \binom{\mathrm{val}(x_j)}{0} = m$,
$\sum_{j} \binom{\mathrm{val}(x_j)}{i} = 0$ for all $0 < i < k - 1$, and
$\sum_{j} \binom{\mathrm{val}(x_j)}{k - 1} = \alpha$ in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_sum_val_choose_eq
    {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hpk : 9 * (k - 1) ^ 2 ≤ p)
    (hm : 4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ) < (m : ℝ)) (α : ZMod p) :
    ∃ x : Fin m → ZMod p,
      (∑ j : Fin m, ((x j).val.choose 0 : ZMod p) = (m : ZMod p)) ∧
      (∀ i : ℕ, 0 < i → i < k - 1 → ∑ j : Fin m, ((x j).val.choose i : ZMod p) = 0) ∧
      (∑ j : Fin m, ((x j).val.choose (k - 1) : ZMod p) = α) := by
  set k' : ℕ := k - 1
  have hk' : 1 ≤ k' := by omega
  let b : Fin k' → ZMod p :=
    fun s ↦ if s.val + 1 = k' then α * ((k'.factorial : ℕ) : ZMod p) else 0
  obtain ⟨x, hx⟩ := exists_pow_sum_eq hk' hpk hm b
  have hsum_pos : ∀ i : ℕ, 0 < i → i ≤ k' →
      ∑ j : Fin m, (((x j).val.choose i : ℕ) : ZMod p) = if i = k' then α else 0 := by
    intro i hi_pos hi_le
    have hi_lt_p : i < p := by nlinarith
    apply mul_left_cancel₀ (natCast_factorial_ne_zero hi_lt_p)
    rw [Finset.mul_sum]
    have hlhs : (∑ j : Fin m, ((i.factorial : ℕ) : ZMod p) * (((x j).val.choose i : ℕ) : ZMod p)) =
        (∑ j : Fin m, x j ^ i) +
          ∑ r ∈ Finset.range (i - 1),
            (fallingPoly p i).coeff (r + 1) * ∑ j : Fin m, x j ^ (r + 1) := by
      simp_rw [natCast_factorial_mul_val_choose, ← eval_fallingPoly,
        eval_fallingPoly_eq_pow_add_sum hi_pos]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    have hlow_zero : (∑ r ∈ Finset.range (i - 1),
        (fallingPoly p i).coeff (r + 1) * ∑ j : Fin m, x j ^ (r + 1)) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < i - 1 := Finset.mem_range.mp hr
      have hr_k' : r < k' := by omega
      have hpow_r := hx ⟨r, hr_k'⟩
      have hne_k' : r + 1 ≠ k' := by omega
      simp only [b, hne_k', ↓reduceIte] at hpow_r
      rw [hpow_r, mul_zero]
    have htop := hx ⟨i - 1, by omega⟩
    have hsub_add : i - 1 + 1 = i := by omega
    simp only [b, hsub_add] at htop
    rw [hlhs, hlow_zero, add_zero, htop]
    split_ifs with hik
    · subst hik
      ring
    · simp
  refine ⟨x, ?_, fun i hi0 hik ↦ ?_, ?_⟩
  · simp [Nat.choose_zero_right]
  · simpa [show i ≠ k' by omega] using hsum_pos i hi0 (by omega)
  · simpa using hsum_pos k' (by omega) le_rfl

end BinomialSums

/-! ### 3. Concrete sharp-threshold benchmark checks -/

section Benchmarks

private lemma prime_37 : Nat.Prime 37 := by decide

/-- Concrete sharp-threshold solvability check for
`Papers.arxiv_2305_03460.exists_newtonPowerSumMap_eq` at the smallest admissible prime $p = 37$
for $k = 2$ ($9 \cdot 2^2 = 36 \le 37$) and $m = 6$ ($4 \cdot 2 \log 2 < 6$). Recalled 1-to-1 from
`ZMod.exists_newtonPowerSumMap_eq_37_two` in
`PaperLib.NumberTheory.ExponentialSum.CarlitzUchiyama`. -/
theorem exists_newtonPowerSumMap_eq_37_two (b : Fin 2 → ZMod 37) :
    ∃ x : Fin 6 → ZMod 37, Pi.newtonPowerSumMap 2 x = b :=
  ZMod.exists_newtonPowerSumMap_eq_37_two b

/-- Concrete non-vacuous three-branch check for `Papers.arxiv_2305_03460.exists_sum_val_choose_eq`
at $p = 37$, $k = 3$ ($9 \cdot (3 - 1)^2 = 36 \le 37$), and $m = 6$, simultaneously exercising
$i = 0$, the vanishing middle branch $i = 1$, and the target top branch $i = 2$. -/
theorem exists_sum_val_choose_eq_37_three (α : ZMod 37) :
    ∃ x : Fin 6 → ZMod 37,
      (∑ j : Fin 6, ((x j).val.choose 0 : ZMod 37) = (6 : ZMod 37)) ∧
      (∑ j : Fin 6, ((x j).val.choose 1 : ZMod 37) = 0) ∧
      (∑ j : Fin 6, ((x j).val.choose 2 : ZMod 37) = α) := by
  have _ : Fact (Nat.Prime 37) := ⟨prime_37⟩
  have hlog : 4 * ((3 - 1 : ℕ) : ℝ) * Real.log (3 - 1 : ℕ) < ((6 : ℕ) : ℝ) := by
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    norm_num at h2 ⊢
    linarith
  obtain ⟨x, h0, hmid, h2⟩ := exists_sum_val_choose_eq (k := 3) (by decide) (by decide) hlog α
  exact ⟨x, h0, hmid 1 (by decide) (by decide), h2⟩

end Benchmarks

end Papers.arxiv_2305_03460
