module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, Robert
   Troeger, "Zeros Transfer For Recursively defined Polynomials", arXiv:2304.02694,
   https://arxiv.org/abs/2304.02694v1, DOI: https://doi.org/10.1007/s40993-023-00480-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Papers.arxiv_2304_02694.DegreeAndRoots
public import TauCeti.RingTheory.PowerSeries.Log

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Recursively Defined Polynomials: Formal Generating Series, Partitions, and Dedekind $\eta$-Powers

Formal generating series for arithmetic functions, Volterra polynomials $Q_n^g(X)$, hereditary
polynomials $P_n^g(X)$, and general recursive polynomials $P_n^{g,h}(X)$, logarithmic and
exponential formal power series representations, integer-valuedness of D'Arcais polynomials on
$\mathbb{Z}$, Euler's partition recurrence, analytic Euler-product expansions on the open unit disc,
and the Fourier expansion of Dedekind $\eta(\omega)^r$ on the complex upper half-plane from
B. Heim, M. Neuhauser, and R. Tröger, *Zeros Transfer For Recursively defined Polynomials*
(`arXiv:2304.02694v1`, `HNT_2023_Transfer_04042023.tex`).

## Main declarations
- Formal generating series: `arithSeries`, `recPolySeries`, `volterraSeries`, `hereditarySeries`,
  `one_sub_C_mul_arithSeries_mul_recPolySeries`, `one_sub_C_mul_arithSeries_mul_volterraSeries`,
  `volterraSeries_mul_one_sub_C_mul_arithSeries`, `derivative_hereditarySeries`,
  `logOf_hereditarySeries`, `hereditarySeries_eq_subst_exp`.
- D'Arcais partition bridges and integer-valuedness: `eval_natCast_dArcaisPoly`,
  `eval_one_dArcaisPoly`, `mul_card_partition_eq_sum_sigma_one`,
  `hereditarySeries_sigma_neg_natCast_mul_weightedPartitionSeries`, `exists_int_eval_dArcaisPoly`.
- Analytic Euler product and Dedekind $\eta$-power expansion:
  `hasSum_complex_eval_dArcaisPoly_neg_natCast_mul_pow`,
  `tsum_complex_eval_dArcaisPoly_neg_natCast_mul_pow`,
  `hasSum_dArcaisPoly_qParam_eq_eta_pow`, `tsum_dArcaisPoly_qParam_eq_eta_pow`.

## Source correspondence
Source file: `HNT_2023_Transfer_04042023.tex`
(`arXiv:2304.02694v1`):
- Section 1, Dedekind $\eta(\omega)^r$ Fourier expansion, D'Arcais exponential generating series,
  integer-valuedness of $P_n(z)$, and Euler's partition recurrence (lines 190–239):
  `derivative_hereditarySeries`, `logOf_hereditarySeries`, `hereditarySeries_eq_subst_exp`,
  `eval_natCast_dArcaisPoly`, `eval_one_dArcaisPoly`, `mul_card_partition_eq_sum_sigma_one`,
  `hereditarySeries_sigma_neg_natCast_mul_weightedPartitionSeries`, `exists_int_eval_dArcaisPoly`,
  `hasSum_complex_eval_dArcaisPoly_neg_natCast_mul_pow`,
  `tsum_complex_eval_dArcaisPoly_neg_natCast_mul_pow`,
  `hasSum_dArcaisPoly_qParam_eq_eta_pow`, `tsum_dArcaisPoly_qParam_eq_eta_pow`.
- Section 2.1, formal generating-series identities (lines 735–744): `arithSeries`,
  `recPolySeries`, `volterraSeries`, `one_sub_C_mul_arithSeries_mul_recPolySeries`,
  `one_sub_C_mul_arithSeries_mul_volterraSeries`, `volterraSeries_mul_one_sub_C_mul_arithSeries`.

## Formalization Notes
None.
-/

public section

open Polynomial
open scoped Nat Polynomial PowerSeries

namespace Papers.arxiv_2304_02694

/-! ### Formal generating series -/

/-- The **arithmetic formal power series**
$\sum_{k=1}^\infty g(k)\, X^k \in R\llbracket X \rrbracket$ associated to
$g \colon \mathbb{N} \to R$ (extending $g$ by $0$ at $k = 0$). -/
noncomputable def arithSeries {R : Type*} [Semiring R] (g : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else g k

theorem arithSeries_def {R : Type*} [Semiring R] (g : ℕ → R) :
    arithSeries g = PowerSeries.mk fun k ↦ if k = 0 then 0 else g k := by rfl

@[simp, grind =] theorem coeff_arithSeries {R : Type*} [Semiring R] (g : ℕ → R) (k : ℕ) :
    PowerSeries.coeff k (arithSeries g) = if k = 0 then 0 else g k :=
  PowerSeries.coeff_mk k _

@[simp, grind =] theorem constantCoeff_arithSeries {R : Type*} [Semiring R] (g : ℕ → R) :
    PowerSeries.constantCoeff (arithSeries g) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_arithSeries, ite_eq_left rfl]

/-- For `1 ≤ k`, the `k`-th coefficient of `arithSeries g` is `g k`. -/
theorem coeff_arithSeries_of_pos {R : Type*} [Semiring R] (g : ℕ → R) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k (arithSeries g) = g k := by
  rw [coeff_arithSeries, ite_eq_right (by omega)]

section FormalGeneratingSeries
variable {K : Type*} [Field K]

/-- The **general recursive-polynomial formal generating series**
$\sum_{n=0}^\infty P_n^{g,h}(y)\, X^n \in K\llbracket X \rrbracket$. -/
noncomputable def recPolySeries (g h : ℕ → K) (y : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (recPoly g h n).eval y

theorem recPolySeries_def (g h : ℕ → K) (y : K) :
    recPolySeries g h y = PowerSeries.mk fun n ↦ (recPoly g h n).eval y := by rfl

@[simp, grind =] theorem coeff_recPolySeries (g h : ℕ → K) (y : K) (n : ℕ) :
    PowerSeries.coeff n (recPolySeries g h y) = (recPoly g h n).eval y :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem constantCoeff_recPolySeries (g h : ℕ → K) (y : K) :
    PowerSeries.constantCoeff (recPolySeries g h y) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_recPolySeries, eval_recPoly_zero]

/-- The **Volterra formal generating series**
$\sum_{n=0}^\infty Q_n^g(x)\, X^n \in K\llbracket X \rrbracket$. -/
noncomputable def volterraSeries (g : ℕ → K) (x : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (volterraPoly g n).eval x

theorem volterraSeries_def (g : ℕ → K) (x : K) :
    volterraSeries g x = PowerSeries.mk fun n ↦ (volterraPoly g n).eval x := by rfl

@[simp, grind =] theorem coeff_volterraSeries (g : ℕ → K) (x : K) (n : ℕ) :
    PowerSeries.coeff n (volterraSeries g x) = (volterraPoly g n).eval x :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem constantCoeff_volterraSeries (g : ℕ → K) (x : K) :
    PowerSeries.constantCoeff (volterraSeries g x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_volterraSeries, eval_volterraPoly_zero]

/-- The **hereditary formal generating series**
$\sum_{n=0}^\infty P_n^g(z)\, X^n \in K\llbracket X \rrbracket$. -/
noncomputable def hereditarySeries (g : ℕ → K) (z : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (hereditaryPoly g n).eval z

theorem hereditarySeries_def (g : ℕ → K) (z : K) :
    hereditarySeries g z = PowerSeries.mk fun n ↦ (hereditaryPoly g n).eval z := by rfl

@[simp, grind =] theorem coeff_hereditarySeries (g : ℕ → K) (z : K) (n : ℕ) :
    PowerSeries.coeff n (hereditarySeries g z) = (hereditaryPoly g n).eval z :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem constantCoeff_hereditarySeries (g : ℕ → K) (z : K) :
    PowerSeries.constantCoeff (hereditarySeries g z) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hereditarySeries,
    eval_hereditaryPoly_zero]

private lemma sum_range_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range (n + 1), f (i + 1) (n - i)) =
      ∑ k ∈ Finset.Icc 1 (n + 1), f k (n + 1 - k) :=
  Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ ↦ by simp only [Nat.add_sub_add_right])

private lemma coeff_succ_arithSeries_mul {R : Type*} [CommSemiring R] (g : ℕ → R) (f : R⟦X⟧)
    (n : ℕ) :
    PowerSeries.coeff (n + 1) (arithSeries g * f) =
      ∑ k ∈ Finset.Icc 1 (n + 1), g k * PowerSeries.coeff (n + 1 - k) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (arithSeries g) * PowerSeries.coeff j f),
    Finset.sum_range_succ', coeff_arithSeries, ite_eq_left rfl, zero_mul, add_zero]
  simp only [coeff_arithSeries, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub]
  exact sum_range_succ_eq_sum_Icc n (fun k r ↦ g k * PowerSeries.coeff r f)

/-- Formal generating-series identity for `recPolySeries`: when `y ≠ 0` and `h n ≠ 0` for `n ≥ 1`,
$$\left(1 - x \sum_{k=1}^\infty g(k)\, X^k\right) \sum_{n=0}^\infty P_n^{g,h}(y)\, X^n
  = \sum_{n=0}^\infty \left(1 - \frac{x\, h(n)}{y}\right) P_n^{g,h}(y)\, X^n$$
(extending $h$ by $0$ at $n = 0$). -/
theorem one_sub_C_mul_arithSeries_mul_recPolySeries (g : ℕ → K) {h : ℕ → K} (x : K) {y : K}
    (hy : y ≠ 0) (hh : ∀ n, 1 ≤ n → h n ≠ 0) :
    (1 - PowerSeries.C x * arithSeries g) * recPolySeries g h y =
      PowerSeries.mk fun n ↦
        (1 - x * (if n = 0 then 0 else h n) / y) * (recPoly g h n).eval y := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
  cases n with
  | zero => simp [mul_assoc, PowerSeries.coeff_C_mul]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), mul_assoc, PowerSeries.coeff_C_mul,
      coeff_succ_arithSeries_mul, coeff_recPolySeries]
    simp only [coeff_recPolySeries]
    have hrec : h (m + 1) * (recPoly g h (m + 1)).eval y =
        y * ∑ k ∈ Finset.Icc 1 (m + 1), g k * (recPoly g h (m + 1 - k)).eval y :=
      mul_eval_recPoly_eq_mul_sum g (Nat.succ_pos m) (hh (m + 1) (Nat.succ_pos m)) y
    have hsum :
        ∑ k ∈ Finset.Icc 1 (m + 1), g k * (recPoly g h (m + 1 - k)).eval y =
          h (m + 1) * (recPoly g h (m + 1)).eval y / y := by
      rw [hrec, mul_div_cancel_left₀ _ hy]
    rw [hsum]; ring

/-- **Volterra formal generating-series inverse identity** (left inverse):
$$\left(1 - x \sum_{k=1}^\infty g(k)\, X^k\right) \sum_{n=0}^\infty Q_n^g(x)\, X^n = 1.$$ -/
theorem one_sub_C_mul_arithSeries_mul_volterraSeries (g : ℕ → K) (x : K) :
    (1 - PowerSeries.C x * arithSeries g) * volterraSeries g x = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases n with
  | zero => simp [mul_assoc, PowerSeries.coeff_C_mul]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), mul_assoc, PowerSeries.coeff_C_mul,
      coeff_succ_arithSeries_mul, coeff_volterraSeries]
    simp only [coeff_volterraSeries]
    rw [← eval_volterraPoly_succ, sub_self]

/-- **Volterra formal generating-series inverse identity** (right inverse):
$$\left(\sum_{n=0}^\infty Q_n^g(x)\, X^n\right) \left(1 - x \sum_{k=1}^\infty g(k)\, X^k\right)
  = 1.$$ -/
theorem volterraSeries_mul_one_sub_C_mul_arithSeries (g : ℕ → K) (x : K) :
    volterraSeries g x * (1 - PowerSeries.C x * arithSeries g) = 1 := by
  rw [mul_comm, one_sub_C_mul_arithSeries_mul_volterraSeries]

/-- **Formal differential equation for `hereditarySeries`** over any characteristic-zero field:
$$\frac{\mathrm{d}}{\mathrm{d}X} \sum_{n=0}^\infty P_n^g(z)\, X^n
  = z \left(\sum_{k=0}^\infty g(k + 1)\, X^k\right) \sum_{n=0}^\infty P_n^g(z)\, X^n.$$ -/
theorem derivative_hereditarySeries [CharZero K] (g : ℕ → K) (z : K) :
    PowerSeries.derivative (hereditarySeries g z) =
      PowerSeries.C z * (PowerSeries.mk fun k ↦ g (k + 1)) * hereditarySeries g z := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_hereditarySeries, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk fun k ↦ g (k + 1)) *
        PowerSeries.coeff j (hereditarySeries g z))]
  simp only [PowerSeries.coeff_mk, coeff_hereditarySeries]
  rw [sum_range_succ_eq_sum_Icc n (fun k r ↦ g k * (hereditaryPoly g r).eval z),
    ← mul_eval_hereditaryPoly_eq_mul_sum g (Nat.succ_pos n) z, Nat.cast_succ, mul_comm]

/-- Formal logarithm of `hereditarySeries`:
$$\log \sum_{n=0}^\infty P_n^g(z)\, X^n = z \sum_{k=1}^\infty \frac{g(k)}{k}\, X^k.$$ -/
theorem logOf_hereditarySeries [CharZero K] (g : ℕ → K) (z : K) :
    PowerSeries.logOf (hereditarySeries g z) =
      PowerSeries.C z * PowerSeries.mk fun k ↦ if k = 0 then 0 else g k / (k : K) := by
  have hlog :
      PowerSeries.logOf (hereditarySeries g z) =
        PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • (z * g k) := by
    rw [PowerSeries.logOf_eq_mk_iff (constantCoeff_hereditarySeries g z),
      derivative_hereditarySeries]
    congr 1; ext k; simp [PowerSeries.coeff_C_mul]
  rw [hlog]
  ext k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ite_eq_right hk, Algebra.smul_def, map_inv₀, map_natCast, div_eq_mul_inv]
    ring

/-- **Exponential generating-series representation of `hereditarySeries`** over any
characteristic-zero field:
$$\sum_{n=0}^\infty P_n^g(z)\, X^n
  = \exp\!\left(z \sum_{k=1}^\infty \frac{g(k)}{k}\, X^k\right).$$ -/
theorem hereditarySeries_eq_subst_exp [CharZero K] (g : ℕ → K) (z : K) :
    hereditarySeries g z =
      (PowerSeries.exp K).subst
        (PowerSeries.C z * PowerSeries.mk fun k ↦ if k = 0 then 0 else g k / (k : K)) := by
  rw [← logOf_hereditarySeries, PowerSeries.subst_exp_logOf (constantCoeff_hereditarySeries g z)]

end FormalGeneratingSeries

/-! ### D'Arcais partition bridges, integer-valuedness, and Dedekind $\eta$-powers -/

section DArcaisBridges

private lemma weightedDivisorSum_const_eq (r k : ℕ) :
    Combinatorics.weightedDivisorSum (fun _ ↦ r) k = r * ArithmeticFunction.sigma 1 k := by
  rw [Combinatorics.weightedDivisorSum_def, ArithmeticFunction.sigma_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [pow_one, mul_comm]

/-- Evaluating the D'Arcais polynomial $P_n(X)$ at any non-negative integer $r \in \mathbb{N}$ over
a characteristic-zero field yields the $r$-colored partition count
`Combinatorics.weightedPartitionCount (fun _ ↦ r) n`. -/
theorem eval_natCast_dArcaisPoly {K : Type*} [Field K] [CharZero K] (r n : ℕ) :
    (dArcaisPoly K n).eval (r : K) =
      (Combinatorics.weightedPartitionCount (fun _ ↦ r) n : K) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have h1 := mul_eval_dArcaisPoly_eq_mul_sum (K := K) (Nat.succ_pos m) (r : K)
      have h2 :
          ((m + 1 : ℕ) : K) * (Combinatorics.weightedPartitionCount (fun _ ↦ r) (m + 1) : K) =
            (r : K) * ∑ k ∈ Finset.Icc 1 (m + 1),
              (ArithmeticFunction.sigma 1 k : K) *
                (dArcaisPoly K (m + 1 - k)).eval (r : K) := by
        have hrec := congrArg (Nat.cast (R := K))
          (Combinatorics.mul_weightedPartitionCount_eq_sum_Icc (fun _ ↦ r) (m + 1))
        push_cast at hrec
        rw [Nat.cast_succ, hrec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
        rw [weightedDivisorSum_const_eq, Nat.cast_mul, ih (m + 1 - k) (by omega), mul_assoc]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) (h1.trans h2.symm)

/-- Evaluating the D'Arcais polynomial $P_n(X)$ at $1$ over a characteristic-zero field recovers
the ordinary integer partition number $p(n) = |\mathrm{Partition}(n)|$. -/
theorem eval_one_dArcaisPoly {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (dArcaisPoly K n).eval 1 = (Fintype.card n.Partition : K) := by
  simpa [Combinatorics.weightedPartitionCount_const_one] using
    eval_natCast_dArcaisPoly (K := K) 1 n

/-- **Euler's partition recurrence** recovered as the $z = 1$ specialization of the D'Arcais
polynomial recurrence (`1 ≤ n`):
$$n\, p(n) = \sum_{k=1}^n \sigma_1(k)\, p(n - k).$$ -/
theorem mul_card_partition_eq_sum_sigma_one {n : ℕ} (hn : 1 ≤ n) :
    n * Fintype.card n.Partition =
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 k * Fintype.card (n - k).Partition := by
  have h := mul_eval_dArcaisPoly_eq_mul_sum (K := ℚ) hn 1
  simp only [eval_one_dArcaisPoly, one_mul] at h
  exact_mod_cast h

/-- In $K\llbracket X \rrbracket$ over any characteristic-zero field $K$, the D'Arcais generating
series at $z = -r$ ($r \in \mathbb{N}$) is the formal multiplicative inverse of the $r$-colored
partition generating series $\prod_{m=1}^\infty (1 - X^m)^{-r}$. -/
theorem hereditarySeries_sigma_neg_natCast_mul_weightedPartitionSeries
    {K : Type*} [Field K] [CharZero K] (r : ℕ) :
    hereditarySeries (fun k ↦ (ArithmeticFunction.sigma 1 k : K)) (-(r : K)) *
        PowerSeries.weightedPartitionSeries K (fun _ ↦ r) = 1 := by
  have hcF : PowerSeries.constantCoeff
      (hereditarySeries (fun k ↦ (ArithmeticFunction.sigma 1 k : K)) (-(r : K))) = 1 :=
    constantCoeff_hereditarySeries _ _
  have hcW : PowerSeries.constantCoeff (PowerSeries.weightedPartitionSeries K (fun _ ↦ r)) = 1 :=
    PowerSeries.constantCoeff_weightedPartitionSeries K (fun _ ↦ r)
  have hcFW : PowerSeries.constantCoeff
      (hereditarySeries (fun k ↦ (ArithmeticFunction.sigma 1 k : K)) (-(r : K)) *
        PowerSeries.weightedPartitionSeries K (fun _ ↦ r)) = 1 := by
    rw [map_mul, hcF, hcW, one_mul]
  rw [← PowerSeries.logOf_inj hcFW PowerSeries.constantCoeff_one,
    PowerSeries.logOf_mul hcF hcW, PowerSeries.logOf_one, logOf_hereditarySeries,
    PowerSeries.logOf_weightedPartitionSeries]
  ext m
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    map_zero (PowerSeries.coeff m)]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ite_eq_right hm, weightedDivisorSum_const_eq, Nat.cast_mul, Algebra.smul_def, map_inv₀,
      map_natCast, div_eq_mul_inv]
    ring

/-- Right-multiplied form of `hereditarySeries_sigma_neg_natCast_mul_weightedPartitionSeries`. -/
theorem weightedPartitionSeries_mul_hereditarySeries_sigma_neg_natCast
    {K : Type*} [Field K] [CharZero K] (r : ℕ) :
    PowerSeries.weightedPartitionSeries K (fun _ ↦ r) *
        hereditarySeries (fun k ↦ (ArithmeticFunction.sigma 1 k : K)) (-(r : K)) = 1 := by
  rw [mul_comm, hereditarySeries_sigma_neg_natCast_mul_weightedPartitionSeries]

/-- **Integer-valuedness of D'Arcais polynomials**: for every $n \in \mathbb{N}$ and every integer
$m \in \mathbb{Z}$, $P_n(m)$ is an integer. -/
theorem exists_int_eval_dArcaisPoly {K : Type*} [Field K] [CharZero K] (n : ℕ) (m : ℤ) :
    ∃ c : ℤ, (dArcaisPoly K n).eval (m : K) = (c : K) := by
  cases m with
  | ofNat r =>
    exact ⟨Combinatorics.weightedPartitionCount (fun _ ↦ r) n,
      by simpa using eval_natCast_dArcaisPoly (K := K) r n⟩
  | negSucc r =>
    let s : ℕ := r + 1
    let W : ℤ⟦X⟧ :=
      PowerSeries.mk fun k ↦ (Combinatorics.weightedPartitionCount (fun _ ↦ s) k : ℤ)
    have hcW : IsUnit (PowerSeries.constantCoeff W) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
        Combinatorics.weightedPartitionCount_zero, Nat.cast_one]
      exact isUnit_one
    obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr hcW
    let U : ℤ⟦X⟧ := ↑u⁻¹
    have hUW : U * W = 1 := by
      rw [← hu]
      exact Units.inv_mul u
    have hmapW : W.map (Int.castRingHom K) = PowerSeries.weightedPartitionSeries K (fun _ ↦ s) := by
      ext k
      simp [W]
    have hmapUW : U.map (Int.castRingHom K) *
        PowerSeries.weightedPartitionSeries K (fun _ ↦ s) = 1 := by
      rw [← hmapW, ← map_mul, hUW, map_one]
    have hinv := weightedPartitionSeries_mul_hereditarySeries_sigma_neg_natCast (K := K) s
    have heq :
        hereditarySeries (fun k ↦ (ArithmeticFunction.sigma 1 k : K)) (-(s : K)) =
          U.map (Int.castRingHom K) := by
      calc hereditarySeries (fun k ↦ (ArithmeticFunction.sigma 1 k : K)) (-(s : K))
          = 1 * hereditarySeries (fun k ↦ (ArithmeticFunction.sigma 1 k : K)) (-(s : K)) :=
            (one_mul _).symm
        _ = U.map (Int.castRingHom K) * PowerSeries.weightedPartitionSeries K (fun _ ↦ s) *
              hereditarySeries (fun k ↦ (ArithmeticFunction.sigma 1 k : K)) (-(s : K)) := by
            rw [hmapUW]
        _ = U.map (Int.castRingHom K) * 1 := by rw [mul_assoc, hinv]
        _ = U.map (Int.castRingHom K) := mul_one _
    refine ⟨PowerSeries.coeff n U, ?_⟩
    have hc := congrArg (PowerSeries.coeff n) heq
    rw [coeff_hereditarySeries, PowerSeries.coeff_map, eq_intCast, ← dArcaisPoly_def] at hc
    have hm_eq : (Int.negSucc r : K) = -(s : K) := by
      simp [s, Int.negSucc_eq]
    rwa [hm_eq]

private lemma norm_eval_dArcaisPoly_neg_natCast_le (r n : ℕ) :
    ‖(dArcaisPoly ℂ n).eval (-(r : ℂ))‖ ≤
      (Combinatorics.weightedPartitionCount (fun _ ↦ r) n : ℝ) := by
  have hmap : dArcaisPoly ℂ n = (dArcaisPoly ℝ n).map (algebraMap ℝ ℂ) :=
    (map_dArcaisPoly (algebraMap ℝ ℂ) n).symm
  rw [hmap, eval_map, eval₂_eq_sum_range]
  calc ‖∑ i ∈ Finset.range ((dArcaisPoly ℝ n).natDegree + 1),
          algebraMap ℝ ℂ ((dArcaisPoly ℝ n).coeff i) * (-(r : ℂ)) ^ i‖
      ≤ ∑ i ∈ Finset.range ((dArcaisPoly ℝ n).natDegree + 1),
          ‖algebraMap ℝ ℂ ((dArcaisPoly ℝ n).coeff i) * (-(r : ℂ)) ^ i‖ :=
        norm_sum_le _ _
    _ = ∑ i ∈ Finset.range ((dArcaisPoly ℝ n).natDegree + 1),
          (dArcaisPoly ℝ n).coeff i * (r : ℝ) ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, Complex.coe_algebraMap, Complex.norm_real,
          Real.norm_of_nonneg (coeff_dArcaisPoly_nonneg (K := ℝ) n i), norm_pow, norm_neg,
          Complex.norm_natCast]
    _ = (dArcaisPoly ℝ n).eval (r : ℝ) := (eval_eq_sum_range (r : ℝ)).symm
    _ = (Combinatorics.weightedPartitionCount (fun _ ↦ r) n : ℝ) :=
        eval_natCast_dArcaisPoly (K := ℝ) r n

/-- Absolute summability of $\sum_{n=0}^\infty P_n(-r)\, q^n$ on the open unit disc
$\lVert q \rVert < 1$ in $\mathbb{C}$ for every $r \in \mathbb{N}$. -/
theorem summable_norm_complex_eval_dArcaisPoly_neg_natCast_mul_pow (r : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(dArcaisPoly ℂ n).eval (-(r : ℂ)) * q ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
      (Combinatorics.hasPolyWeightGrowth_const r) hq)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (norm_eval_dArcaisPoly_neg_natCast_le r n) (norm_nonneg (q ^ n))

/-- Summability of $\sum_{n=0}^\infty P_n(-r)\, q^n$ on $\lVert q \rVert < 1$ in $\mathbb{C}$ for
every $r \in \mathbb{N}$. -/
theorem summable_complex_eval_dArcaisPoly_neg_natCast_mul_pow (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (dArcaisPoly ℂ n).eval (-(r : ℂ)) * q ^ n) :=
  Summable.of_norm (summable_norm_complex_eval_dArcaisPoly_neg_natCast_mul_pow r hq)

/-- **Analytic Euler product for D'Arcais polynomials at negative integers (`HasSum` form)**: for
every $r \in \mathbb{N}$ and $q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$$\sum_{n=0}^\infty P_n(-r)\, q^n = \prod_{m=0}^\infty (1 - q^{m+1})^r.$$ -/
theorem hasSum_complex_eval_dArcaisPoly_neg_natCast_mul_pow (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (dArcaisPoly ℂ n).eval (-(r : ℂ)) * q ^ n)
      (∏' m : ℕ, (1 - q ^ (m + 1)) ^ r) := by
  have hAnorm := summable_norm_complex_eval_dArcaisPoly_neg_natCast_mul_pow r hq
  have hBnorm := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    (Combinatorics.hasPolyWeightGrowth_const r) hq
  have hBne : (∏' m : ℕ, ((1 - q ^ (m + 1)) ^ r)⁻¹) ≠ 0 :=
    Combinatorics.tprod_inv_one_sub_pow_ne_zero (Combinatorics.hasPolyWeightGrowth_const r) hq
  have hBtsum := Combinatorics.tsum_complex_weightedPartitionCount_eq_tprod
    (Combinatorics.hasPolyWeightGrowth_const r) hq
  have hmul :
      (∑' n : ℕ, (dArcaisPoly ℂ n).eval (-(r : ℂ)) * q ^ n) *
        (∏' m : ℕ, ((1 - q ^ (m + 1)) ^ r)⁻¹) = 1 := by
    rw [← hBtsum, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hAnorm hBnorm]
    have hcongr :
        (fun n : ℕ ↦ ∑ ij ∈ Finset.antidiagonal n,
            ((dArcaisPoly ℂ ij.1).eval (-(r : ℂ)) * q ^ ij.1) *
              ((Combinatorics.weightedPartitionCount (fun _ ↦ r) ij.2 : ℂ) * q ^ ij.2)) =
          fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0 := by
      funext n
      have hps := congrArg (PowerSeries.coeff n)
        (hereditarySeries_sigma_neg_natCast_mul_weightedPartitionSeries (K := ℂ) r)
      rw [PowerSeries.coeff_one] at hps
      calc ∑ ij ∈ Finset.antidiagonal n,
              ((dArcaisPoly ℂ ij.1).eval (-(r : ℂ)) * q ^ ij.1) *
                ((Combinatorics.weightedPartitionCount (fun _ ↦ r) ij.2 : ℂ) * q ^ ij.2)
          = (∑ ij ∈ Finset.antidiagonal n,
              (dArcaisPoly ℂ ij.1).eval (-(r : ℂ)) *
                (Combinatorics.weightedPartitionCount (fun _ ↦ r) ij.2 : ℂ)) * q ^ n := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ij hij ↦ ?_
            rw [← Finset.mem_antidiagonal.mp hij, pow_add]; ring
        _ = PowerSeries.coeff n
              (hereditarySeries (fun k ↦ (ArithmeticFunction.sigma 1 k : ℂ)) (-(r : ℂ)) *
                PowerSeries.weightedPartitionSeries ℂ (fun _ ↦ r)) * q ^ n := by
            rw [PowerSeries.coeff_mul]
            congr 1
            refine Finset.sum_congr rfl fun ij _ ↦ ?_
            rw [coeff_hereditarySeries, PowerSeries.coeff_weightedPartitionSeries, dArcaisPoly_def]
        _ = (if n = 0 then (1 : ℂ) else 0) * q ^ n := by rw [hps]
        _ = if n = 0 then (1 : ℂ) else 0 := by
            by_cases hn : n = 0
            · subst hn; simp
            · simp [hn]
    rw [hcongr, tsum_ite_eq]
  have hprod_inv :
      HasProd (fun m : ℕ ↦ (1 - q ^ (m + 1)) ^ r)
        ((∏' m : ℕ, ((1 - q ^ (m + 1)) ^ r)⁻¹)⁻¹) := by
    have hp := Combinatorics.hasProd_complex_weightedPartitionCount
      (Combinatorics.hasPolyWeightGrowth_const r) hq
    rw [hBtsum] at hp
    have htend := (continuousAt_inv₀ hBne).tendsto.comp hp
    exact htend.congr fun s ↦ by
      dsimp only [Function.comp_apply]
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ inv_inv _
  have htsum_eq :
      (∑' n : ℕ, (dArcaisPoly ℂ n).eval (-(r : ℂ)) * q ^ n) =
        ∏' m : ℕ, (1 - q ^ (m + 1)) ^ r := by
    rw [hprod_inv.tprod_eq]
    exact mul_right_cancel₀ hBne (hmul.trans (inv_mul_cancel₀ hBne).symm)
  rw [← htsum_eq]
  exact (Summable.of_norm hAnorm).hasSum

/-- **Analytic Euler product for D'Arcais polynomials at negative integers (`tsum`/`tprod`
form)**: for every $r \in \mathbb{N}$ and $q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$$\sum_{n=0}^\infty P_n(-r)\, q^n = \prod_{m=0}^\infty (1 - q^{m+1})^r.$$ -/
theorem tsum_complex_eval_dArcaisPoly_neg_natCast_mul_pow (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (dArcaisPoly ℂ n).eval (-(r : ℂ)) * q ^ n) =
      ∏' m : ℕ, (1 - q ^ (m + 1)) ^ r :=
  (hasSum_complex_eval_dArcaisPoly_neg_natCast_mul_pow r hq).tsum_eq

/-- **Dedekind $\eta$-power Fourier expansion via D'Arcais polynomials (`HasSum` form)**: for every
$\omega$ in the complex upper half-plane $\mathbb{H}$ and $r \in \mathbb{N}$, writing
$q = e^{2\pi i\omega}$ and $q^{1/24} = e^{2\pi i\omega / 24}$,
$$\sum_{n=0}^\infty P_n(-r)\, q^n = \bigl(q^{1/24}\bigr)^{-r}\, \eta(\omega)^r.$$ -/
theorem hasSum_dArcaisPoly_qParam_eq_eta_pow (r : ℕ) (ω : UpperHalfPlane) :
    HasSum
      (fun n : ℕ ↦ (dArcaisPoly ℂ n).eval (-(r : ℂ)) * Function.Periodic.qParam 1 (ω : ℂ) ^ n)
      ((Function.Periodic.qParam 24 (ω : ℂ) ^ r)⁻¹ * ModularForm.eta (ω : ℂ) ^ r) := by
  have hq : ‖Function.Periodic.qParam 1 (ω : ℂ)‖ < 1 := by
    simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one ω
  have hq24_ne : Function.Periodic.qParam 24 (ω : ℂ) ^ r ≠ 0 :=
    pow_ne_zero r (Complex.exp_ne_zero _)
  have heta :
      (Function.Periodic.qParam 24 (ω : ℂ) ^ r)⁻¹ * ModularForm.eta (ω : ℂ) ^ r =
        ∏' m : ℕ, (1 - Function.Periodic.qParam 1 (ω : ℂ) ^ (m + 1)) ^ r := by
    rw [ModularForm.eta, mul_pow, inv_mul_cancel_left₀ hq24_ne,
      (ModularForm.multipliable_one_sub_pow hq).tprod_pow]
  rw [heta]
  exact hasSum_complex_eval_dArcaisPoly_neg_natCast_mul_pow r hq

/-- **Dedekind $\eta$-power Fourier expansion via D'Arcais polynomials (`tsum` form)**: for every
$\omega \in \mathbb{H}$ and $r \in \mathbb{N}$,
$$\sum_{n=0}^\infty P_n(-r)\, q^n = \bigl(q^{1/24}\bigr)^{-r}\, \eta(\omega)^r.$$ -/
theorem tsum_dArcaisPoly_qParam_eq_eta_pow (r : ℕ) (ω : UpperHalfPlane) :
    (∑' n : ℕ, (dArcaisPoly ℂ n).eval (-(r : ℂ)) * Function.Periodic.qParam 1 (ω : ℂ) ^ n) =
      (Function.Periodic.qParam 24 (ω : ℂ) ^ r)⁻¹ * ModularForm.eta (ω : ℂ) ^ r :=
  (hasSum_dArcaisPoly_qParam_eq_eta_pow r ω).tsum_eq

end DArcaisBridges

end Papers.arxiv_2304_02694
