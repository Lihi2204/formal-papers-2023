module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, "Polynomization of the Bessenrodt-Ono type inequalities for A-partition
   functions", arXiv:2308.07698, https://arxiv.org/abs/2308.07698. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import PaperLib.Combinatorics.Partition.Restricted
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Polynomization of $A$-Partition Functions and Preliminary Properties

Foundations for the polynomization $f_{\alpha, n}(x) \in \mathbb{Q}[x]$ of sequence-weighted
partition functions $p_\alpha(n)$, covering the defining generating series and plethystic
exponential product representation, recurrence and derivative formulas, combinatorial evaluations,
scaling, positivity, degree and monotonicity theorems, the singleton specialization $A_I = \{1\}$,
and elementary divisor-sum bounds.

## Main declarations

- `Papers.arxiv_2308_07698.weightedPartitionPoly`,
  `Papers.arxiv_2308_07698.weightedPartitionPoly_succ`,
  `Papers.arxiv_2308_07698.natCast_mul_weightedPartitionPoly_eq_sum_Icc`:
  partition polynomials $f_{\alpha, n}(x) \in \mathbb{Q}[x]$ and their defining recurrence.
- `Papers.arxiv_2308_07698.weightedPartitionPolySeries`,
  `Papers.arxiv_2308_07698.logOf_weightedPartitionPolySeries`,
  `Papers.arxiv_2308_07698.weightedPartitionPolySeries_eq_plethysticExp`,
  `Papers.arxiv_2308_07698.hasProd_weightedPartitionPolySeries`:
  generating series, formal logarithm, plethystic exponential identity, and Euler product.
- `Papers.arxiv_2308_07698.derivative_weightedPartitionPoly`:
  derivative recurrence for $f_{\alpha, n}'(x)$.
- `Papers.arxiv_2308_07698.weightedPartitionPoly_eval_natCast`,
  `Papers.arxiv_2308_07698.weightedPartitionPoly_scale`,
  `Papers.arxiv_2308_07698.weightedPartitionPoly_coeff_nonneg`,
  `Papers.arxiv_2308_07698.natDegree_weightedPartitionPoly`:
  combinatorial evaluations at natural numbers, multiplicity scaling, nonnegativity, and degree.
- `Papers.arxiv_2308_07698.deltaPoly`, `Papers.arxiv_2308_07698.thm1_1`:
  difference polynomial $\Delta_{\alpha, n}(x)$ and monotonicity of $f_{\alpha, n}(x)$ and
  $f_{\alpha, n}'(x)$ for $x \ge 1$.
- `Papers.arxiv_2308_07698.singletonOne`, `Papers.arxiv_2308_07698.lemma0_eq_ascPochhammer`,
  `Papers.arxiv_2308_07698.lemma0_eq_multichoose`,
  `Papers.arxiv_2308_07698.lemma0_eq_sum_stirlingFirst`,
  `Papers.arxiv_2308_07698.lemma0_le`, `Papers.arxiv_2308_07698.cor_A_II`:
  singleton specialization $A_I = \{1\}$, rising Pochhammer / Stirling expansions, lower bound, and
  constant-one multiplicity scaling $A_{II}$.
- `Papers.arxiv_2308_07698.sigma_one_le_mul_one_add_log`,
  `Papers.arxiv_2308_07698.sigma_two_le_mul_two_mul_sub_one`:
  elementary upper bounds on $\sigma_1(n)$ and $\sigma_2(n)$.

## Source correspondence

Source file: `Polynomization_A_partiiton.tex` (arXiv:2308.07698):
- Section 1, eq. `(1.1)`: `weightedPartitionPolySeries`,
  `logOf_weightedPartitionPolySeries`, `weightedPartitionPolySeries_eq_plethysticExp`,
  `hasProd_weightedPartitionPolySeries`.
- Section 1, eq. `(1.3)`: `weightedPartitionPoly_scale`.
- Section 2, Proposition 2.1, eqs. `(2.1)`–`(2.2)`: `weightedPartitionPoly_succ`,
  `natCast_mul_weightedPartitionPoly_eq_sum_Icc`, `derivative_weightedPartitionPoly`.
- Section 2, Theorem 2.2: `deltaPoly`, `thm1_1`.
- Section 3, Lemma 3.1 and Corollary 3.2: `singletonOne`,
  `lemma0_eq_ascPochhammer`, `lemma0_eq_multichoose`, `lemma0_eq_choose`,
  `lemma0_eq_prod_range`, `lemma0_eq_sum_stirlingFirst`, `lemma0_le`, `constOneMult`, `cor_A_II`.
- Sections 3–4 divisor estimates: `sigma_one_le_mul_one_add_log`,
  `sigma_two_le_mul_two_mul_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07698

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Definition and recurrence of weighted partition polynomials -/

/-- The sequence-weighted partition polynomial $f_{\alpha, n}(x) \in \mathbb{Q}[x]$ associated to
a multiplicity sequence $\alpha : \mathbb{N} \to \mathbb{N}$, defined recursively by
$f_{\alpha, 0}(x) = 1$ and $n f_{\alpha, n}(x) = x \sum_{j=1}^n \sigma_\alpha(j)
f_{\alpha, n-j}(x)$. -/
noncomputable def weightedPartitionPoly (α : ℕ → ℕ) : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 =>
    (Polynomial.C ((n + 1 : ℚ)⁻¹) * Polynomial.X) *
      ∑ i : Fin (n + 1),
        (Combinatorics.weightedDivisorSum α (i.1 + 1) : ℚ) •
          weightedPartitionPoly α (n - i.1)

/-- Base value $f_{\alpha, 0}(x) = 1$. -/
@[simp, grind =]
theorem weightedPartitionPoly_zero (α : ℕ → ℕ) :
    weightedPartitionPoly α 0 = 1 := by
  rw [weightedPartitionPoly]

private lemma sum_fin_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    (∑ i : Fin (n + 1), f (i.1 + 1) (n - i.1)) =
      ∑ j ∈ Finset.Icc 1 (n + 1), f j (n + 1 - j) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1) (n - i)) (n + 1)]
  refine Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega), by
      rw [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ by simp only [Nat.add_sub_add_right])

/-- Successor recurrence for $f_{\alpha, n + 1}(x)$:
$f_{\alpha, n + 1}(x) = \frac{x}{n + 1} \sum_{j=1}^{n+1} \sigma_\alpha(j)
f_{\alpha, n + 1 - j}(x)$. -/
theorem weightedPartitionPoly_succ (α : ℕ → ℕ) (n : ℕ) :
    weightedPartitionPoly α (n + 1) =
      (Polynomial.C ((n + 1 : ℚ)⁻¹) * Polynomial.X) *
        ∑ j ∈ Finset.Icc 1 (n + 1),
          (Combinatorics.weightedDivisorSum α j : ℚ) • weightedPartitionPoly α (n + 1 - j) := by
  conv_lhs => rw [weightedPartitionPoly]
  rw [sum_fin_succ_eq_sum_Icc n
    (fun j r ↦ (Combinatorics.weightedDivisorSum α j : ℚ) • weightedPartitionPoly α r)]

/-- Defining recurrence for $f_{\alpha, n}(x)$ in cleared-denominator form for all $n \in
\mathbb{N}$:
$n\, f_{\alpha, n}(x) = x \sum_{j=1}^n \sigma_\alpha(j)\, f_{\alpha, n - j}(x)$. -/
theorem natCast_mul_weightedPartitionPoly_eq_sum_Icc (α : ℕ → ℕ) (n : ℕ) :
    (n : Polynomial ℚ) * weightedPartitionPoly α n =
      Polynomial.X *
        ∑ j ∈ Finset.Icc 1 n,
          (Combinatorics.weightedDivisorSum α j : ℚ) • weightedPartitionPoly α (n - j) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [weightedPartitionPoly_succ, ← Polynomial.C_eq_natCast, Nat.cast_succ]
    have hmul :
        Polynomial.C ((k : ℚ) + 1) * (Polynomial.C (((k : ℚ) + 1)⁻¹) * Polynomial.X) =
          Polynomial.X := by
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (by positivity), Polynomial.C_1, one_mul]
    rw [← mul_assoc, hmul]

/-- Linear evaluation $f_{\alpha, 1}(x) = \alpha(1) x$. -/
@[simp, grind =]
theorem weightedPartitionPoly_one (α : ℕ → ℕ) :
    weightedPartitionPoly α 1 = (α 1 : ℚ) • Polynomial.X := by
  rw [weightedPartitionPoly_succ, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton,
    Nat.sub_self, weightedPartitionPoly_zero, Combinatorics.weightedDivisorSum_one]
  simp [Polynomial.smul_eq_C_mul]
  ring

/-- Quadratic evaluation
$f_{\alpha, 2}(x) = \frac{1}{2}\bigl(\alpha(1)^2 x^2 + (\alpha(1) + 2\alpha(2)) x\bigr)$. -/
theorem weightedPartitionPoly_two (α : ℕ → ℕ) :
    weightedPartitionPoly α 2 =
      Polynomial.C (1 / 2 : ℚ) *
        (((α 1 : ℚ) ^ 2) • Polynomial.X ^ 2 +
          ((α 1 + 2 * α 2 : ℕ) : ℚ) • Polynomial.X) := by
  rw [weightedPartitionPoly_succ, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide), show (2 - 1 : ℕ) = 1 by decide, show (2 - 2 : ℕ) = 0 by decide,
    weightedPartitionPoly_one, weightedPartitionPoly_zero,
    Combinatorics.weightedDivisorSum_one, Combinatorics.weightedDivisorSum_two]
  simp only [Polynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  norm_num; ring

/-- Cubic evaluation
$f_{\alpha, 3}(x) = \frac{1}{6}\bigl(\alpha(1)^3 x^3 + 3\alpha(1)(\alpha(1) + 2\alpha(2)) x^2 +
2(\alpha(1) + 3\alpha(3)) x\bigr)$. -/
theorem weightedPartitionPoly_three (α : ℕ → ℕ) :
    weightedPartitionPoly α 3 =
      Polynomial.C (1 / 6 : ℚ) *
        (((α 1 : ℚ) ^ 3) • Polynomial.X ^ 3 +
          (3 * (α 1 : ℚ) * ((α 1 + 2 * α 2 : ℕ) : ℚ)) • Polynomial.X ^ 2 +
          (2 * ((α 1 + 3 * α 3 : ℕ) : ℚ)) • Polynomial.X) := by
  have hdiv3 : Combinatorics.weightedDivisorSum α 3 = α 1 + 3 * α 3 := by
    rw [Combinatorics.weightedDivisorSum_def, Nat.Prime.divisors (by decide : Nat.Prime 3),
      Finset.sum_pair (by decide), one_mul]
  rw [weightedPartitionPoly_succ, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show (3 - 1 : ℕ) = 2 by decide, show (3 - 2 : ℕ) = 1 by decide,
    show (3 - 3 : ℕ) = 0 by decide,
    weightedPartitionPoly_two, weightedPartitionPoly_one, weightedPartitionPoly_zero,
    Combinatorics.weightedDivisorSum_one, Combinatorics.weightedDivisorSum_two, hdiv3]
  simp only [Polynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (2 + 1 : ℚ)⁻¹ = 1 / 3 by norm_num]
  set a := Polynomial.C (α 1 : ℚ)
  set b := Polynomial.C (α 2 : ℚ)
  set c := Polynomial.C (α 3 : ℚ)
  have ha : ((α 1 : ℕ) : Polynomial ℚ) = a := (Polynomial.C_eq_natCast _).symm
  have ha2 : Polynomial.C ((α 1 : ℚ) ^ 2) = a ^ 2 := by simp [a, Polynomial.C_pow]
  have ha3 : Polynomial.C ((α 1 : ℚ) ^ 3) = a ^ 3 := by simp [a, Polynomial.C_pow]
  have hab : Polynomial.C ((α 1 : ℚ) + 2 * (α 2 : ℚ)) = a + 2 * b := by
    rw [Polynomial.C_add, Polynomial.C_mul]; simp [a, b, Polynomial.C_ofNat]
  have hac : Polynomial.C ((α 1 : ℚ) + 3 * (α 3 : ℚ)) = a + 3 * c := by
    rw [Polynomial.C_add, Polynomial.C_mul]; simp [a, c, Polynomial.C_ofNat]
  have h12 : Polynomial.C (3 * (α 1 : ℚ) * ((α 1 : ℚ) + 2 * (α 2 : ℚ))) =
      3 * a * (a + 2 * b) := by
    rw [Polynomial.C_mul, Polynomial.C_mul, hab]; simp [a, Polynomial.C_ofNat]
  have h13 : Polynomial.C (2 * ((α 1 : ℚ) + 3 * (α 3 : ℚ))) = 2 * (a + 3 * c) := by
    rw [Polynomial.C_mul, hac]; simp [Polynomial.C_ofNat]
  have hq13 : Polynomial.C (1 / 3 : ℚ) = Polynomial.C (1 / 6 : ℚ) * 2 := by
    have h2 : (2 : Polynomial ℚ) = Polynomial.C 2 := rfl
    rw [h2, ← Polynomial.C_mul]; norm_num
  have hq12 : Polynomial.C (1 / 2 : ℚ) = Polynomial.C (1 / 6 : ℚ) * 3 := by
    have h3 : (3 : Polynomial ℚ) = Polynomial.C 3 := rfl
    rw [h3, ← Polynomial.C_mul]; norm_num
  have hq16 : Polynomial.C (1 / 6 : ℚ) * 6 = 1 := by
    have h6 : (6 : Polynomial ℚ) = Polynomial.C 6 := rfl
    rw [h6, ← Polynomial.C_mul]; norm_num
  rw [ha2, ha3, hab, hac, h12, h13, hq13, hq12]
  calc
    Polynomial.C (1 / 6 : ℚ) * 2 * Polynomial.X *
        (a * (Polynomial.C (1 / 6 : ℚ) * 3 *
            (a ^ 2 * Polynomial.X ^ 2 + (a + 2 * b) * Polynomial.X)) +
          ((a + 2 * b) * (a * Polynomial.X) + (a + 3 * c) * 1))
        = Polynomial.C (1 / 6 : ℚ) *
            ((Polynomial.C (1 / 6 : ℚ) * 6) *
                (a ^ 3 * Polynomial.X ^ 3 + a * (a + 2 * b) * Polynomial.X ^ 2) +
              2 * a * (a + 2 * b) * Polynomial.X ^ 2 + 2 * (a + 3 * c) * Polynomial.X) := by ring
    _ = Polynomial.C (1 / 6 : ℚ) *
          (a ^ 3 * Polynomial.X ^ 3 + 3 * a * (a + 2 * b) * Polynomial.X ^ 2 +
            2 * (a + 3 * c) * Polynomial.X) := by
        rw [hq16]; ring

/-- Congruence of `weightedPartitionPoly α n`: depends only on `α m` for `1 ≤ m ≤ n`. -/
theorem weightedPartitionPoly_congr {α β : ℕ → ℕ} :
    ∀ n : ℕ, (∀ m, 1 ≤ m → m ≤ n → α m = β m) →
      weightedPartitionPoly α n = weightedPartitionPoly β n
  | 0, _ => by rw [weightedPartitionPoly_zero, weightedPartitionPoly_zero]
  | n + 1, h => by
    rw [weightedPartitionPoly_succ, weightedPartitionPoly_succ]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    have hdiv : Combinatorics.weightedDivisorSum α j = Combinatorics.weightedDivisorSum β j :=
      Combinatorics.weightedDivisorSum_congr fun d hd ↦
        h d (Nat.pos_of_mem_divisors hd)
          ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hj_mem.2)
    have hrec : weightedPartitionPoly α (n + 1 - j) = weightedPartitionPoly β (n + 1 - j) :=
      weightedPartitionPoly_congr (n + 1 - j) fun m hm1 hmn ↦ h m hm1 (by omega)
    rw [hdiv, hrec]

/-! ### Generating series, formal logarithm, and plethystic exponential -/

/-- The formal generating series
$\sum_{n=0}^\infty f_{\alpha, n}(x)\, q^n \in \mathbb{Q}[x]\llbracket q \rrbracket$
of the weighted partition polynomials. -/
noncomputable def weightedPartitionPolySeries (α : ℕ → ℕ) : (Polynomial ℚ)⟦X⟧ :=
  PowerSeries.mk (weightedPartitionPoly α)

/-- Definitional unfolding of `weightedPartitionPolySeries`. -/
theorem weightedPartitionPolySeries_def (α : ℕ → ℕ) :
    weightedPartitionPolySeries α = PowerSeries.mk (weightedPartitionPoly α) := rfl

/-- The `n`-th coefficient of `weightedPartitionPolySeries α` is `weightedPartitionPoly α n`. -/
@[simp, grind =]
theorem coeff_weightedPartitionPolySeries (α : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (weightedPartitionPolySeries α) = weightedPartitionPoly α n :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `weightedPartitionPolySeries α` is `1`. -/
@[simp, grind =]
theorem constantCoeff_weightedPartitionPolySeries (α : ℕ → ℕ) :
    PowerSeries.constantCoeff (weightedPartitionPolySeries α) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_weightedPartitionPolySeries,
    weightedPartitionPoly_zero]

private lemma sum_range_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range (k + 1), f (i + 1) (k - i)) =
      ∑ j ∈ Finset.Icc 1 (k + 1), f j (k + 1 - j) :=
  Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega), by
      rw [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ by simp only [Nat.add_sub_add_right])

/-- Formal logarithm of `weightedPartitionPolySeries α`:
$\log\Bigl(\sum_{n=0}^\infty f_{\alpha, n}(x)\, q^n\Bigr) =
\sum_{m=1}^\infty \frac{\sigma_\alpha(m)\, x}{m}\, q^m$. -/
theorem logOf_weightedPartitionPolySeries (α : ℕ → ℕ) :
    PowerSeries.logOf (weightedPartitionPolySeries α) =
      PowerSeries.mk fun m ↦
        (m : ℚ)⁻¹ • ((Combinatorics.weightedDivisorSum α m : ℚ) • Polynomial.X) := by
  rw [PowerSeries.logOf_eq_mk_iff (constantCoeff_weightedPartitionPolySeries α)]
  refine PowerSeries.ext fun k ↦ ?_
  rw [PowerSeries.coeff_derivative, coeff_weightedPartitionPolySeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦
        PowerSeries.coeff i
            (PowerSeries.mk fun m ↦
              (Combinatorics.weightedDivisorSum α (m + 1) : ℚ) • Polynomial.X) *
          PowerSeries.coeff j (weightedPartitionPolySeries α))]
  simp only [PowerSeries.coeff_mk, coeff_weightedPartitionPolySeries]
  rw [mul_comm (weightedPartitionPoly α (k + 1)), ← Nat.cast_succ,
    natCast_mul_weightedPartitionPoly_eq_sum_Icc, Finset.mul_sum]
  rw [← sum_range_succ_eq_sum_Icc k
    (fun m r ↦ Polynomial.X * ((Combinatorics.weightedDivisorSum α m : ℚ) •
      weightedPartitionPoly α r))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.smul_eq_C_mul]
  ring

/-- Plethystic exponential representation:
$\sum_{n=0}^\infty f_{\alpha, n}(x)\, q^n = \mathrm{PExp}\Bigl(\sum_{m=1}^\infty \alpha(m) x\,
q^m\Bigr)$. -/
theorem weightedPartitionPolySeries_eq_plethysticExp (α : ℕ → ℕ) :
    weightedPartitionPolySeries α =
      PowerSeries.plethysticExp
        (PowerSeries.mk fun m ↦ if m = 0 then 0 else (α m : ℚ) • Polynomial.X) := by
  rw [← PowerSeries.logOf_inj (constantCoeff_weightedPartitionPolySeries α)
    (PowerSeries.constantCoeff_plethysticExp _),
    logOf_weightedPartitionPolySeries, PowerSeries.plethysticExp_def,
    PowerSeries.logOf_subst_exp (PowerSeries.constantCoeff_divisorTransform _)]
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_divisorTransform, PowerSeries.coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ite_eq_right hm]
    have hsum :
        (∑ d ∈ m.divisors,
          algebraMap ℚ (Polynomial ℚ) (1 / (d : ℚ)) *
            PowerSeries.coeff (m / d)
              (PowerSeries.mk fun k ↦ if k = 0 then 0 else (α k : ℚ) • Polynomial.X)) =
          (∑ d ∈ m.divisors, (1 / (d : ℚ)) * (α (m / d) : ℚ)) • Polynomial.X := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hmd : m / d ≠ 0 := fun h0 ↦
        hm (by rw [← Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd), h0, zero_mul])
      rw [PowerSeries.coeff_mk, ite_eq_right hmd]
      simp only [Polynomial.algebraMap_eq, Polynomial.smul_eq_C_mul, Polynomial.C_mul]
      ring
    have hbij :
        (∑ d ∈ m.divisors, (1 / (d : ℚ)) * (α (m / d) : ℚ)) =
          ∑ c ∈ m.divisors, ((c * α c : ℕ) : ℚ) / (m : ℚ) := by
      rw [← Nat.sum_div_divisors m (fun c ↦ ((c * α c : ℕ) : ℚ) / (m : ℚ))]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
      have hmd0 : ((m / d : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr fun h0 ↦ hm (by rw [← Nat.div_mul_cancel hd_dvd, h0, zero_mul])
      have hm_eq : (m : ℚ) = ((m / d : ℕ) : ℚ) * (d : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hd_dvd).symm
      push_cast; rw [hm_eq]; field_simp
    rw [hsum, hbij, ← Finset.sum_div, smul_smul, div_eq_inv_mul, mul_comm (m : ℚ)⁻¹]
    rw [Combinatorics.weightedDivisorSum_def, Nat.cast_sum]
    simp only [mul_comm _ ((m : ℚ)⁻¹)]

private lemma X_pow_dvd_divisorTransform_of_X_pow_dvd {A : Type*} [CommRing A] [Algebra ℚ A]
    {N : ℕ} {f : A⟦X⟧} (hf : PowerSeries.X ^ N ∣ f) :
    PowerSeries.X ^ N ∣ PowerSeries.divisorTransform f := by
  rw [PowerSeries.X_pow_dvd_iff] at hf ⊢
  intro k hk
  rw [PowerSeries.coeff_divisorTransform]
  split_ifs with hk0
  · rfl
  · exact Finset.sum_eq_zero fun d _ ↦ by
      rw [hf (k / d) (lt_of_le_of_lt (Nat.div_le_self k d) hk), mul_zero]

private lemma X_pow_dvd_plethysticExp_sub_one {A : Type*} [CommRing A] [Algebra ℚ A]
    {N : ℕ} {f : A⟦X⟧} (hf : PowerSeries.X ^ N ∣ f) :
    PowerSeries.X ^ N ∣ PowerSeries.plethysticExp f - 1 := by
  have hdiv :
      PowerSeries.X ^ N ∣ PowerSeries.divisorTransform f - PowerSeries.divisorTransform 0 := by
    simpa using X_pow_dvd_divisorTransform_of_X_pow_dvd hf
  have hsubst := PowerSeries.X_pow_dvd_subst_sub_subst
    (PowerSeries.constantCoeff_divisorTransform f) hdiv (PowerSeries.exp A)
  simpa [PowerSeries.plethysticExp_def] using hsubst

/-- Euler-type infinite product expansion of the polynomial generating series in
`PowerSeries.WithPiTopology`:
$\prod_{m=1}^\infty \mathrm{PExp}(\alpha(m) x\, q^m) = \sum_{n=0}^\infty f_{\alpha, n}(x)\, q^n$. -/
theorem hasProd_weightedPartitionPolySeries (α : ℕ → ℕ) :
    let _ : TopologicalSpace (Polynomial ℚ) := ⊥
    HasProd
      (fun m : ℕ ↦
        PowerSeries.plethysticExp
          (PowerSeries.C (((α (m + 1) : ℚ) • Polynomial.X)) *
            (PowerSeries.X : (Polynomial ℚ)⟦X⟧) ^ (m + 1)))
      (weightedPartitionPolySeries α) := by
  let _ : TopologicalSpace (Polynomial ℚ) := ⊥
  have _ : DiscreteTopology (Polynomial ℚ) := ⟨rfl⟩
  let g : ℕ → (Polynomial ℚ)⟦X⟧ := fun m ↦
    PowerSeries.plethysticExp
      (PowerSeries.C ((α (m + 1) : ℚ) • Polynomial.X) *
        (PowerSeries.X : (Polynomial ℚ)⟦X⟧) ^ (m + 1))
  have hprod := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (g := g)
    Finset.range fun n m hm ↦ by
      have hle : n + 1 ≤ m + 1 := by rw [Finset.mem_range] at hm; omega
      have hdvd_term :
          (PowerSeries.X : (Polynomial ℚ)⟦X⟧) ^ (n + 1) ∣
            PowerSeries.C ((α (m + 1) : ℚ) • Polynomial.X) *
              (PowerSeries.X : (Polynomial ℚ)⟦X⟧) ^ (m + 1) :=
        dvd_mul_of_dvd_right (pow_dvd_pow (PowerSeries.X : (Polynomial ℚ)⟦X⟧) hle) _
      exact X_pow_dvd_plethysticExp_sub_one hdvd_term
  have heq :
      (PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ m ∈ Finset.range n, g m)) =
        weightedPartitionPolySeries α := by
    rw [weightedPartitionPolySeries_eq_plethysticExp]
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_mk]
    let f : (Polynomial ℚ)⟦X⟧ :=
      PowerSeries.mk fun m ↦ if m = 0 then 0 else (α m : ℚ) • Polynomial.X
    let fn : (Polynomial ℚ)⟦X⟧ :=
      ∑ m ∈ Finset.range n,
        PowerSeries.C ((α (m + 1) : ℚ) • Polynomial.X) *
          (PowerSeries.X : (Polynomial ℚ)⟦X⟧) ^ (m + 1)
    have hprod_fn : ∏ m ∈ Finset.range n, g m = PowerSeries.plethysticExp fn := by
      let φ : Multiplicative (Polynomial ℚ)⟦X⟧ →* (Polynomial ℚ)⟦X⟧ :=
        (Units.coeHom (Polynomial ℚ)⟦X⟧).comp PowerSeries.plethysticExpUnits
      have hmap :
          φ (∏ m ∈ Finset.range n,
              Multiplicative.ofAdd
                (PowerSeries.C ((α (m + 1) : ℚ) • Polynomial.X) *
                  (PowerSeries.X : (Polynomial ℚ)⟦X⟧) ^ (m + 1))) =
            ∏ m ∈ Finset.range n, g m :=
        map_prod φ _ (Finset.range n)
      have hLHS :
          φ (∏ m ∈ Finset.range n,
              Multiplicative.ofAdd
                (PowerSeries.C ((α (m + 1) : ℚ) • Polynomial.X) *
                  (PowerSeries.X : (Polynomial ℚ)⟦X⟧) ^ (m + 1))) =
            PowerSeries.plethysticExp fn := by
        change PowerSeries.plethysticExp
          (Multiplicative.toAdd (∏ m ∈ Finset.range n, Multiplicative.ofAdd
            (PowerSeries.C ((α (m + 1) : ℚ) • Polynomial.X) *
              (PowerSeries.X : (Polynomial ℚ)⟦X⟧) ^ (m + 1)))) =
          PowerSeries.plethysticExp fn
        rw [toAdd_prod]
        rfl
      exact hmap.symm.trans hLHS
    have hdvd_diff : (PowerSeries.X : (Polynomial ℚ)⟦X⟧) ^ (n + 1) ∣ f - fn := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro k hk
      rw [map_sub, PowerSeries.coeff_mk]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [fn]
      · simp only [hk0, ite_false, fn, map_sum, PowerSeries.coeff_C_mul_X_pow]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hjm
          rw [ite_eq_right (fun h ↦ hjm (Nat.succ.inj h).symm)]
        · exact fun hm_not ↦ absurd (Finset.mem_range.mpr (Nat.succ_lt_succ_iff.mp hk)) hm_not
    have hdiv : (PowerSeries.X : (Polynomial ℚ)⟦X⟧) ^ (n + 1) ∣
        PowerSeries.divisorTransform f - PowerSeries.divisorTransform fn := by
      rw [← map_sub]
      exact X_pow_dvd_divisorTransform_of_X_pow_dvd hdvd_diff
    have hexp := PowerSeries.X_pow_dvd_subst_sub_subst
      (PowerSeries.constantCoeff_divisorTransform f) hdiv (PowerSeries.exp (Polynomial ℚ))
    have hcoeff := PowerSeries.X_pow_dvd_iff.mp hexp n (Nat.lt_succ_self n)
    rw [map_sub, ← PowerSeries.plethysticExp_def, ← PowerSeries.plethysticExp_def, sub_eq_zero]
      at hcoeff
    rw [hprod_fn, hcoeff]
  rwa [heq] at hprod

/-! ### Derivative formula -/

private lemma sum_Icc_insert_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 (n + 1), g j = g (n + 1) + ∑ j ∈ Finset.Icc 1 n, g j := by
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hset, Finset.sum_insert (by simp)]

/-- Derivative formula for $f_{\alpha, n}(x)$ when $1 \le n$:
$f_{\alpha, n}'(x) = \sum_{j=1}^n \frac{\sigma_\alpha(j)}{j}\, f_{\alpha, n - j}(x)$. -/
theorem derivative_weightedPartitionPoly (α : ℕ → ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      Polynomial.derivative (weightedPartitionPoly α n) =
        ∑ j ∈ Finset.Icc 1 n,
          ((Combinatorics.weightedDivisorSum α j : ℚ) / (j : ℚ)) •
            weightedPartitionPoly α (n - j)
  | 0, hn => absurd hn (by decide)
  | n + 1, _ => by
    let f := weightedPartitionPoly α
    let σ : ℕ → ℚ := fun j ↦ (Combinatorics.weightedDivisorSum α j : ℚ)
    have hderiv := congrArg Polynomial.derivative
      (natCast_mul_weightedPartitionPoly_eq_sum_Icc α (n + 1))
    have hLHS :
        Polynomial.derivative (((n + 1 : ℕ) : Polynomial ℚ) * f (n + 1)) =
          ((n + 1 : ℕ) : Polynomial ℚ) * Polynomial.derivative (f (n + 1)) := by
      rw [← Polynomial.C_eq_natCast, Polynomial.derivative_C_mul]
    have hRHS :
        Polynomial.derivative (Polynomial.X * ∑ j ∈ Finset.Icc 1 (n + 1), σ j • f (n + 1 - j)) =
          (∑ j ∈ Finset.Icc 1 (n + 1), σ j • f (n + 1 - j)) +
            Polynomial.X *
              ∑ j ∈ Finset.Icc 1 (n + 1), σ j • Polynomial.derivative (f (n + 1 - j)) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_sum]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul, ← Polynomial.smul_eq_C_mul]
    rw [hLHS, hRHS] at hderiv
    have hsplit :
        (∑ j ∈ Finset.Icc 1 (n + 1), σ j • Polynomial.derivative (f (n + 1 - j))) =
          ∑ j ∈ Finset.Icc 1 n,
            σ j • ∑ i ∈ Finset.Icc 1 (n + 1 - j), (σ i / (i : ℚ)) • f (n + 1 - j - i) := by
      rw [sum_Icc_insert_succ, Nat.sub_self]
      have h0 : Polynomial.derivative (f 0) = 0 := by simp [f]
      rw [h0, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_mem := Finset.mem_Icc.mp hj
      rw [derivative_weightedPartitionPoly α (n + 1 - j) (by omega)]
    have hswap :
        (∑ j ∈ Finset.Icc 1 n,
            ∑ i ∈ Finset.Icc 1 (n + 1 - j), (σ j * (σ i / (i : ℚ))) • f (n + 1 - j - i)) =
          ∑ i ∈ Finset.Icc 1 n,
            (σ i / (i : ℚ)) • ∑ j ∈ Finset.Icc 1 (n + 1 - i), σ j • f (n + 1 - i - j) := by
      let g : ℕ → ℕ → Polynomial ℚ := fun j i ↦
        if i ≤ n + 1 - j then (σ j * (σ i / (i : ℚ))) • f (n + 1 - j - i) else 0
      have h1 :
          (∑ j ∈ Finset.Icc 1 n,
              ∑ i ∈ Finset.Icc 1 (n + 1 - j), (σ j * (σ i / (i : ℚ))) • f (n + 1 - j - i)) =
            ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n, g j i := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        symm
        rw [← Finset.sum_filter]
        have hflt : (Finset.Icc 1 n).filter (· ≤ n + 1 - j) = Finset.Icc 1 (n + 1 - j) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hflt]
      have h2 :
          (∑ i ∈ Finset.Icc 1 n,
              (σ i / (i : ℚ)) • ∑ j ∈ Finset.Icc 1 (n + 1 - i), σ j • f (n + 1 - i - j)) =
            ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, g j i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_mem := Finset.mem_Icc.mp hi
        rw [Finset.smul_sum]; symm
        rw [← Finset.sum_filter]
        have hflt : (Finset.Icc 1 n).filter (fun j ↦ i ≤ n + 1 - j) = Finset.Icc 1 (n + 1 - i) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hflt]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hsub : n + 1 - j - i = n + 1 - i - j := by omega
        rw [smul_smul, mul_comm (σ i / (i : ℚ)) (σ j), hsub]
      rw [h1, Finset.sum_comm, h2]
    have hX_sum :
        Polynomial.X * ∑ j ∈ Finset.Icc 1 (n + 1), σ j • Polynomial.derivative (f (n + 1 - j)) =
          ∑ i ∈ Finset.Icc 1 (n + 1),
            (((n + 1 - i : ℕ) : ℚ) * (σ i / (i : ℚ))) • f (n + 1 - i) := by
      rw [hsplit]; simp_rw [Finset.smul_sum, smul_smul]; rw [hswap, Finset.mul_sum]
      have hbody :
          (∑ i ∈ Finset.Icc 1 n, Polynomial.X *
              ((σ i / (i : ℚ)) • ∑ j ∈ Finset.Icc 1 (n + 1 - i), σ j • f (n + 1 - i - j))) =
            ∑ i ∈ Finset.Icc 1 n, (((n + 1 - i : ℕ) : ℚ) * (σ i / (i : ℚ))) • f (n + 1 - i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.smul_eq_C_mul, mul_left_comm, ← Polynomial.smul_eq_C_mul,
          ← natCast_mul_weightedPartitionPoly_eq_sum_Icc α (n + 1 - i),
          ← Polynomial.C_eq_natCast, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
          Polynomial.C_mul]
        ring
      rw [hbody, sum_Icc_insert_succ n
        (fun i ↦ (((n + 1 - i : ℕ) : ℚ) * (σ i / (i : ℚ))) • f (n + 1 - i))]
      simp
    have htotal :
        ((n + 1 : ℕ) : Polynomial ℚ) * Polynomial.derivative (f (n + 1)) =
          ((n + 1 : ℕ) : Polynomial ℚ) *
            ∑ i ∈ Finset.Icc 1 (n + 1), (σ i / (i : ℚ)) • f (n + 1 - i) := by
      rw [hderiv, hX_sum, ← Finset.sum_add_distrib]
      have hterm :
          (∑ i ∈ Finset.Icc 1 (n + 1),
              (σ i • f (n + 1 - i) + (((n + 1 - i : ℕ) : ℚ) * (σ i / (i : ℚ))) • f (n + 1 - i))) =
            ∑ i ∈ Finset.Icc 1 (n + 1), ((n + 1 : ℚ) * (σ i / (i : ℚ))) • f (n + 1 - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_mem := Finset.mem_Icc.mp hi
        have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [← add_smul]; congr 1; rw [Nat.cast_sub hi_mem.2, Nat.cast_succ]; field_simp; ring
      rw [hterm, ← Polynomial.C_eq_natCast, Nat.cast_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.C_mul, mul_assoc]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) htotal

/-! ### Combinatorial evaluations, scaling, nonnegativity, and degree -/

private lemma weightedDivisorSum_const_mul (k : ℕ) (α : ℕ → ℕ) (m : ℕ) :
    Combinatorics.weightedDivisorSum (fun j ↦ k * α j) m =
      k * Combinatorics.weightedDivisorSum α m := by
  simp only [Combinatorics.weightedDivisorSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Evaluation at natural numbers $k \in \mathbb{N}$ gives the $k$-colored weighted partition
count: $f_{\alpha, n}(k) = p_{k \cdot \alpha}(n)$ for all $k, n \in \mathbb{N}$. -/
theorem weightedPartitionPoly_eval_natCast (α : ℕ → ℕ) (k : ℕ) :
    ∀ n : ℕ,
      (weightedPartitionPoly α n).eval (k : ℚ) =
        (Combinatorics.weightedPartitionCount (fun m ↦ k * α m) n : ℚ)
  | 0 => by simp
  | n + 1 => by
    rw [weightedPartitionPoly_succ, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_finsetSum]
    have hsum :
        (∑ j ∈ Finset.Icc 1 (n + 1),
            ((Combinatorics.weightedDivisorSum α j : ℚ) •
              weightedPartitionPoly α (n + 1 - j)).eval (k : ℚ)) =
          ∑ j ∈ Finset.Icc 1 (n + 1),
            (Combinatorics.weightedDivisorSum α j : ℚ) *
              (Combinatorics.weightedPartitionCount (fun m ↦ k * α m) (n + 1 - j) : ℚ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_mem := Finset.mem_Icc.mp hj
      rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        weightedPartitionPoly_eval_natCast α k (n + 1 - j)]
    rw [hsum, mul_assoc, Finset.mul_sum]
    have hrec :
        ((k : ℚ) *
            ∑ j ∈ Finset.Icc 1 (n + 1),
              (Combinatorics.weightedDivisorSum α j : ℚ) *
                (Combinatorics.weightedPartitionCount (fun m ↦ k * α m) (n + 1 - j) : ℚ)) =
          ((n + 1 : ℚ) *
            (Combinatorics.weightedPartitionCount (fun m ↦ k * α m) (n + 1) : ℚ)) := by
      have hnat := Combinatorics.mul_weightedPartitionCount_eq_sum_Icc (fun m ↦ k * α m) (n + 1)
      have hq := congrArg (Nat.cast (R := ℚ)) hnat
      push_cast at hq
      have hsum_cast :
          (∑ x ∈ Finset.Icc 1 (n + 1),
              (Combinatorics.weightedDivisorSum (fun m ↦ k * α m) x : ℚ) *
                (Combinatorics.weightedPartitionCount (fun m ↦ k * α m) (n + 1 - x) : ℚ)) =
            (n + 1 : ℚ) * (Combinatorics.weightedPartitionCount (fun m ↦ k * α m) (n + 1) : ℚ) :=
        hq.symm
      rw [← hsum_cast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [weightedDivisorSum_const_mul, Nat.cast_mul]
      ring
    rw [Finset.mul_sum] at hrec
    have hsum2 :
        (∑ j ∈ Finset.Icc 1 (n + 1),
            (k : ℚ) * ((Combinatorics.weightedDivisorSum α j : ℚ) *
              (Combinatorics.weightedPartitionCount (fun m ↦ k * α m) (n + 1 - j) : ℚ))) =
          ((n + 1 : ℚ) *
            (Combinatorics.weightedPartitionCount (fun m ↦ k * α m) (n + 1) : ℚ)) := hrec
    rw [hsum2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
termination_by n => n

/-- Evaluating $f_{\alpha, n}(x)$ at $x = 1$ recovers $p_\alpha(n)$. -/
@[simp, grind =]
theorem weightedPartitionPoly_eval_one (α : ℕ → ℕ) (n : ℕ) :
    (weightedPartitionPoly α n).eval 1 = (Combinatorics.weightedPartitionCount α n : ℚ) := by
  simpa using weightedPartitionPoly_eval_natCast α 1 n

/-- Bridge between subset-restricted weighted partition counts at weight $1$ and
`Nat.Partition.restrictedCount`. -/
theorem weightedPartitionCountOn_const_one (S : Set ℕ) (n : ℕ) :
    Combinatorics.weightedPartitionCountOn S (fun _ ↦ 1) n = Nat.Partition.restrictedCount S n := by
  classical
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have h1 := PowerSeries.hasProd_weightedPartitionSeries (R := ℤ) (S.indicator fun _ ↦ 1)
  have h2 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (· ∈ S)
  have hterm :
      (fun i : ℕ ↦
          if i + 1 ∈ S then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) =
        fun m : ℕ ↦
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
            (S.indicator (fun _ ↦ 1) (m + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    ext1 m
    by_cases hm : m + 1 ∈ S
    · simp only [hm, ↓reduceIte, Set.indicator_of_mem hm, pow_one]
      have hmul :
          (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
            ((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
        rw [PowerSeries.val_oneSubXPowUnit]
        simp_rw [pow_mul]
        exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
      calc
        (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j))
            = (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
                (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) *
                  (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := by
              rw [Units.mul_inv, mul_one]
        _ = (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
              rw [← mul_assoc, hmul, one_mul]
    · simp only [hm, ↓reduceIte, Set.indicator_of_notMem hm, pow_zero, Units.val_one]
  rw [hterm] at h2
  have hser := h1.unique h2
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  simp only [PowerSeries.coeff_weightedPartitionSeries, PowerSeries.coeff_mk] at hcoeff
  have hnat :
      Combinatorics.weightedPartitionCount (S.indicator fun _ ↦ 1) n =
        #(Nat.Partition.restricted n (· ∈ S)) :=
    Int.ofNat.inj hcoeff
  rw [Combinatorics.weightedPartitionCountOn_def, hnat,
    Nat.Partition.restrictedCount_eq_card_restricted, Fintype.card_coe]

/-- Evaluating at $1$ for $\alpha = S.\mathrm{indicator}\, 1$ recovers $p_S(n)$. -/
theorem weightedPartitionPoly_eval_one_indicator (S : Set ℕ) (n : ℕ) :
    (weightedPartitionPoly (S.indicator fun _ ↦ 1) n).eval 1 =
      (Nat.Partition.restrictedCount S n : ℚ) := by
  rw [weightedPartitionPoly_eval_one, ← Combinatorics.weightedPartitionCountOn_def,
    weightedPartitionCountOn_const_one]

/-- When $S = \{m \mid 1 \le m\}$, evaluating at $1$ recovers both
`Nat.Partition.restrictedCount {m | 1 ≤ m} n` and `Fintype.card n.Partition`. -/
theorem weightedPartitionPoly_eval_one_pos_set (n : ℕ) :
    (weightedPartitionPoly (({m : ℕ | 1 ≤ m} : Set ℕ).indicator fun _ ↦ 1) n).eval 1 =
        (Nat.Partition.restrictedCount {m | 1 ≤ m} n : ℚ) ∧
      (Nat.Partition.restrictedCount {m | 1 ≤ m} n : ℚ) = (Fintype.card n.Partition : ℚ) := by
  refine ⟨weightedPartitionPoly_eval_one_indicator {m | 1 ≤ m} n, ?_⟩
  have hset : ({m : ℕ | 1 ≤ m} : Set ℕ) = Set.univ \ {0} := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and]; omega
  rw [hset, Nat.Partition.restrictedCount_diff_zero, Nat.Partition.restrictedCount_univ]

/-- Multiplicity scaling identity: scaling $\alpha$ by $m \in \mathbb{N}$ corresponds to
substituting $x \mapsto m x$. -/
theorem weightedPartitionPoly_scale (α : ℕ → ℕ) (m : ℕ) :
    ∀ n : ℕ,
      weightedPartitionPoly (fun j ↦ m * α j) n =
        (weightedPartitionPoly α n).comp (Polynomial.C (m : ℚ) * Polynomial.X)
  | 0 => by simp
  | n + 1 => by
    rw [weightedPartitionPoly_succ, weightedPartitionPoly_succ, Polynomial.mul_comp,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.sum_comp]
    have hsum :
        (∑ j ∈ Finset.Icc 1 (n + 1),
            ((Combinatorics.weightedDivisorSum α j : ℚ) •
              weightedPartitionPoly α (n + 1 - j)).comp
                (Polynomial.C (m : ℚ) * Polynomial.X)) =
          ∑ j ∈ Finset.Icc 1 (n + 1),
            (Combinatorics.weightedDivisorSum α j : ℚ) •
              weightedPartitionPoly (fun k ↦ m * α k) (n + 1 - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_mem := Finset.mem_Icc.mp hj
      rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
        ← Polynomial.smul_eq_C_mul, ← weightedPartitionPoly_scale α m (n + 1 - j)]
    rw [hsum]
    have hpull :
        (Polynomial.C ((n + 1 : ℚ)⁻¹) * (Polynomial.C (m : ℚ) * Polynomial.X)) *
            ∑ j ∈ Finset.Icc 1 (n + 1),
              (Combinatorics.weightedDivisorSum α j : ℚ) •
                weightedPartitionPoly (fun k ↦ m * α k) (n + 1 - j) =
          (Polynomial.C ((n + 1 : ℚ)⁻¹) * Polynomial.X) *
            ∑ j ∈ Finset.Icc 1 (n + 1),
              (Combinatorics.weightedDivisorSum (fun k ↦ m * α k) j : ℚ) •
                weightedPartitionPoly (fun k ↦ m * α k) (n + 1 - j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [weightedDivisorSum_const_mul, Nat.cast_mul]
      simp only [Polynomial.smul_eq_C_mul, Polynomial.C_mul]
      ring
    exact hpull.symm
termination_by n => n

/-- All coefficients of $f_{\alpha, n}(x)$ are nonnegative. -/
theorem weightedPartitionPoly_coeff_nonneg (α : ℕ → ℕ) :
    ∀ n k : ℕ, 0 ≤ (weightedPartitionPoly α n).coeff k
  | 0, k => by
    rw [weightedPartitionPoly_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | n + 1, k => by
    rw [weightedPartitionPoly_succ, mul_assoc, Polynomial.coeff_C_mul]
    refine mul_nonneg (by positivity) ?_
    cases k with
    | zero => simp
    | succ k' =>
      rw [Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hj_mem := Finset.mem_Icc.mp hj
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (weightedPartitionPoly_coeff_nonneg α (n + 1 - j) k')

/-- Nonnegativity of $f_{\alpha, n}(x)$ at $x \ge 0$ in $\mathbb{Q}$. -/
theorem weightedPartitionPoly_eval_nonneg (α : ℕ → ℕ) {x : ℚ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 0 ≤ (weightedPartitionPoly α n).eval x
  | 0 => by simp
  | n + 1 => by
    rw [weightedPartitionPoly_succ, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_finsetSum]
    refine mul_nonneg (mul_nonneg (by positivity) hx) (Finset.sum_nonneg fun j hj ↦ ?_)
    have hj_mem := Finset.mem_Icc.mp hj
    rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_nonneg (Nat.cast_nonneg _) (weightedPartitionPoly_eval_nonneg α hx (n + 1 - j))
termination_by n => n

/-- Nonnegativity of $f_{\alpha, n}(x)$ at $x \ge 0$ in $\mathbb{R}$. -/
theorem weightedPartitionPoly_aeval_nonneg (α : ℕ → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 0 ≤ Polynomial.aeval x (weightedPartitionPoly α n)
  | 0 => by simp
  | n + 1 => by
    rw [weightedPartitionPoly_succ, map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      map_sum]
    refine mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (by positivity)) hx)
      (Finset.sum_nonneg fun j hj ↦ ?_)
    have hj_mem := Finset.mem_Icc.mp hj
    rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C]
    exact mul_nonneg (Rat.cast_nonneg.mpr (Nat.cast_nonneg _))
      (weightedPartitionPoly_aeval_nonneg α hx (n + 1 - j))
termination_by n => n

private lemma one_le_weightedDivisorSum_of_pos {α : ℕ → ℕ} (h1 : 1 ≤ α 1) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ Combinatorics.weightedDivisorSum α j := by
  rw [Combinatorics.weightedDivisorSum_def]
  have hmem : 1 ∈ j.divisors := Nat.one_mem_divisors.mpr (by omega)
  calc
    1 ≤ 1 * α 1 := by omega
    _ ≤ ∑ d ∈ j.divisors, d * α d :=
      Finset.single_le_sum (f := fun d ↦ d * α d) (fun _ _ ↦ Nat.zero_le _) hmem

/-- Strict positivity of $f_{\alpha, n}(x)$ for $x > 0$ when $\alpha(1) \ge 1$. -/
theorem weightedPartitionPoly_aeval_pos {α : ℕ → ℕ} (h1 : 1 ≤ α 1) {x : ℝ} (hx : 0 < x) :
    ∀ n : ℕ, 0 < Polynomial.aeval x (weightedPartitionPoly α n)
  | 0 => by simp
  | n + 1 => by
    rw [weightedPartitionPoly_succ, map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      map_sum]
    have hsum_pos :
        0 < ∑ j ∈ Finset.Icc 1 (n + 1),
          Polynomial.aeval x ((Combinatorics.weightedDivisorSum α j : ℚ) •
            weightedPartitionPoly α (n + 1 - j)) := by
      have h1mem : 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩
      have hterm :
          0 < Polynomial.aeval x ((Combinatorics.weightedDivisorSum α 1 : ℚ) •
            weightedPartitionPoly α (n + 1 - 1)) := by
        rw [Nat.add_sub_cancel, Combinatorics.weightedDivisorSum_one, Polynomial.smul_eq_C_mul,
          map_mul, Polynomial.aeval_C]
        refine mul_pos ?_ (weightedPartitionPoly_aeval_pos h1 hx n)
        simpa using (show (0 : ℝ) < (α 1 : ℝ) from by exact_mod_cast (by omega : 0 < α 1))
      refine lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun j ↦ Polynomial.aeval x
        ((Combinatorics.weightedDivisorSum α j : ℚ) •
          weightedPartitionPoly α (n + 1 - j))) (fun j hj ↦ ?_) h1mem)
      rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C]
      exact mul_nonneg (Rat.cast_nonneg.mpr (Nat.cast_nonneg _))
        (weightedPartitionPoly_aeval_nonneg α hx.le (n + 1 - j))
    exact mul_pos (mul_pos (Rat.cast_pos.mpr (by positivity)) hx) hsum_pos

/-- Lower bound $f_{\alpha, n}(x) \ge 1$ for all $x \ge 1$ when $\alpha(1) \ge 1$. -/
theorem weightedPartitionPoly_aeval_ge_one {α : ℕ → ℕ} (h1 : 1 ≤ α 1) {x : ℝ} (hx : 1 ≤ x) :
    ∀ n : ℕ, 1 ≤ Polynomial.aeval x (weightedPartitionPoly α n)
  | 0 => by simp
  | n + 1 => by
    rw [weightedPartitionPoly_succ, map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      map_sum]
    have hsum_ge :
        ((n + 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.Icc 1 (n + 1),
          Polynomial.aeval x ((Combinatorics.weightedDivisorSum α j : ℚ) •
            weightedPartitionPoly α (n + 1 - j)) := by
      have hcard :
          ((n + 1 : ℕ) : ℝ) = ∑ _j ∈ Finset.Icc 1 (n + 1), (1 : ℝ) := by
        simp
      rw [hcard]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_mem := Finset.mem_Icc.mp hj
      rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C]
      have hσ : (1 : ℝ) ≤ algebraMap ℚ ℝ (Combinatorics.weightedDivisorSum α j : ℚ) := by
        simpa using (show (1 : ℕ) ≤ Combinatorics.weightedDivisorSum α j from
          one_le_weightedDivisorSum_of_pos h1 hj_mem.1)
      have hf := weightedPartitionPoly_aeval_ge_one h1 hx (n + 1 - j)
      exact one_le_mul_of_one_le_of_one_le hσ hf
    have hmul1 :
        (algebraMap ℚ ℝ ((n + 1 : ℚ)⁻¹) * x) * ((n + 1 : ℕ) : ℝ) = x := by
      simp only [eq_ratCast, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
        Nat.cast_add, Nat.cast_one]
      field_simp
    calc
      1 ≤ x := hx
      _ = (algebraMap ℚ ℝ ((n + 1 : ℚ)⁻¹) * x) * ((n + 1 : ℕ) : ℝ) := hmul1.symm
      _ ≤ (algebraMap ℚ ℝ ((n + 1 : ℚ)⁻¹) * x) *
            ∑ j ∈ Finset.Icc 1 (n + 1),
              Polynomial.aeval x ((Combinatorics.weightedDivisorSum α j : ℚ) •
                weightedPartitionPoly α (n + 1 - j)) :=
          mul_le_mul_of_nonneg_left hsum_ge
            (mul_nonneg (Rat.cast_nonneg.mpr (by positivity)) (by linarith))
termination_by n => n

/-- Strict positivity of $f_{\alpha, n}'(x)$ for $x \ge 0$ when $\alpha(1) \ge 1$ and $n \ge 1$. -/
theorem weightedPartitionPoly_deriv_aeval_pos {α : ℕ → ℕ} (h1 : 1 ≤ α 1) {x : ℝ} (hx : 0 ≤ x)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < Polynomial.aeval x (Polynomial.derivative (weightedPartitionPoly α n)) := by
  rw [derivative_weightedPartitionPoly α n hn, map_sum]
  have hnmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hterm :
      0 < Polynomial.aeval x
        (((Combinatorics.weightedDivisorSum α n : ℚ) / (n : ℚ)) •
          weightedPartitionPoly α (n - n)) := by
    rw [Nat.sub_self, weightedPartitionPoly_zero, Polynomial.smul_eq_C_mul, mul_one,
      Polynomial.aeval_C]
    have hσ : (1 : ℝ) ≤ (Combinatorics.weightedDivisorSum α n : ℝ) := by
      exact_mod_cast one_le_weightedDivisorSum_of_pos h1 hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]
    exact div_pos (by linarith) hn0
  refine lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun j ↦ Polynomial.aeval x
    (((Combinatorics.weightedDivisorSum α j : ℚ) / (j : ℚ)) •
      weightedPartitionPoly α (n - j))) (fun j hj ↦ ?_) hnmem)
  rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C]
  exact mul_nonneg (Rat.cast_nonneg.mpr (by positivity))
    (weightedPartitionPoly_aeval_nonneg α hx (n - j))

private lemma natDegree_and_leadingCoeff_weightedPartitionPoly {α : ℕ → ℕ} (h1 : 1 ≤ α 1) :
    ∀ n : ℕ,
      (weightedPartitionPoly α n).natDegree = n ∧
        (weightedPartitionPoly α n).leadingCoeff = (α 1 : ℚ) ^ n / (n.factorial : ℚ)
  | 0 => by simp
  | n + 1 => by
    let f := weightedPartitionPoly α
    let σ : ℕ → ℚ := fun j ↦ (Combinatorics.weightedDivisorSum α j : ℚ)
    let S_tail : Polynomial ℚ := ∑ j ∈ Finset.Icc 2 (n + 1), σ j • f (n + 1 - j)
    let leadTerm : Polynomial ℚ := σ 1 • f n
    have hIcc : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : 1 ∉ Finset.Icc 2 (n + 1) := by simp
    have hsum_eq :
        (∑ j ∈ Finset.Icc 1 (n + 1), σ j • f (n + 1 - j)) = leadTerm + S_tail := by
      rw [hIcc, Finset.sum_insert hnot]
      simp [leadTerm, S_tail, f]
    obtain ⟨hdeg_n, hlead_n⟩ := natDegree_and_leadingCoeff_weightedPartitionPoly h1 n
    have hσ1_ne : σ 1 ≠ 0 := by
      simp only [σ, Combinatorics.weightedDivisorSum_one]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hdeg_lead : leadTerm.natDegree = n := by
      dsimp only [leadTerm]
      rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hσ1_ne, hdeg_n]
    have hlead_lead : leadTerm.leadingCoeff = (α 1 : ℚ) ^ (n + 1) / (n.factorial : ℚ) := by
      dsimp only [leadTerm]
      rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlead_n]
      simp only [σ, Combinatorics.weightedDivisorSum_one]
      rw [pow_succ']
      ring
    have htail_lt : S_tail.natDegree < leadTerm.natDegree ∨ n = 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr rfl
      · refine Or.inl ?_
        rw [hdeg_lead]
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        change (Finset.Icc 2 (n + 1)).sup (fun j ↦ (σ j • f (n + 1 - j)).natDegree) < n
        rw [Finset.sup_lt_iff (by omega : 0 < n)]
        intro j hj
        have hj_mem := Finset.mem_Icc.mp hj
        obtain ⟨hdeg_j, _⟩ := natDegree_and_leadingCoeff_weightedPartitionPoly h1 (n + 1 - j)
        calc
          (σ j • f (n + 1 - j)).natDegree ≤ (f (n + 1 - j)).natDegree :=
            Polynomial.natDegree_smul_le _ _
          _ = n + 1 - j := hdeg_j
          _ < n := by omega
    have hS_deg : (leadTerm + S_tail).natDegree = n := by
      rcases htail_lt with hlt | rfl
      · exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans hdeg_lead
      · have h0 : S_tail = 0 := by simp [S_tail]
        rw [h0, add_zero, hdeg_lead]
    have hS_lead :
        (leadTerm + S_tail).leadingCoeff = (α 1 : ℚ) ^ (n + 1) / (n.factorial : ℚ) := by
      rcases htail_lt with hlt | rfl
      · rw [Polynomial.leadingCoeff, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
          Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, add_zero,
          ← Polynomial.leadingCoeff, hlead_lead]
      · have h0 : S_tail = 0 := by simp [S_tail]
        rw [h0, add_zero, hlead_lead]
    have hS_ne : leadTerm + S_tail ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hS_lead
      have hpos : (0 : ℚ) < (α 1 : ℚ) ^ (n + 1) / (n.factorial : ℚ) :=
        div_pos (pow_pos (by exact_mod_cast h1) _) (Nat.cast_pos.mpr (Nat.factorial_pos n))
      linarith
    have hCX_deg : (Polynomial.C ((n + 1 : ℚ)⁻¹) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ (by positivity)
    have hCX_lead :
        (Polynomial.C ((n + 1 : ℚ)⁻¹) * Polynomial.X).leadingCoeff = (n + 1 : ℚ)⁻¹ := by
      rw [Polynomial.leadingCoeff_C_mul_X]
    have hCX_ne : Polynomial.C ((n + 1 : ℚ)⁻¹) * Polynomial.X ≠ 0 := by
      intro h0
      have := congrArg Polynomial.leadingCoeff h0
      rw [hCX_lead, Polynomial.leadingCoeff_zero] at this
      exact absurd this (by positivity)
    rw [weightedPartitionPoly_succ, show ∑ j ∈ Finset.Icc 1 (n + 1),
      (Combinatorics.weightedDivisorSum α j : ℚ) • weightedPartitionPoly α (n + 1 - j) =
      leadTerm + S_tail from hsum_eq]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.natDegree_mul hCX_ne hS_ne, hCX_deg, hS_deg, add_comm]
    · rw [Polynomial.leadingCoeff_mul, hCX_lead, hS_lead, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ]
      field_simp
termination_by n => n

/-- Exact degree of $f_{\alpha, n}(x)$ when $\alpha(1) \ge 1$: $\deg f_{\alpha, n} = n$. -/
theorem natDegree_weightedPartitionPoly {α : ℕ → ℕ} (h1 : 1 ≤ α 1) (n : ℕ) :
    (weightedPartitionPoly α n).natDegree = n :=
  (natDegree_and_leadingCoeff_weightedPartitionPoly h1 n).1

/-- Leading coefficient of $f_{\alpha, n}(x)$ when $\alpha(1) \ge 1$: $\alpha(1)^n / n!$. -/
theorem leadingCoeff_weightedPartitionPoly {α : ℕ → ℕ} (h1 : 1 ≤ α 1) (n : ℕ) :
    (weightedPartitionPoly α n).leadingCoeff = (α 1 : ℚ) ^ n / (n.factorial : ℚ) :=
  (natDegree_and_leadingCoeff_weightedPartitionPoly h1 n).2

/-- Monotonicity of $f_{\alpha, n}(x)$ in $\alpha$ on $\{1, \dots, n\}$ for $x \ge 0$. -/
theorem weightedPartitionPoly_aeval_le_of_le {α β : ℕ → ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, (∀ m, 1 ≤ m → m ≤ n → α m ≤ β m) →
      Polynomial.aeval x (weightedPartitionPoly α n) ≤
        Polynomial.aeval x (weightedPartitionPoly β n)
  | 0, _ => by simp
  | n + 1, h => by
    rw [weightedPartitionPoly_succ, weightedPartitionPoly_succ, map_mul, map_mul, map_mul,
      map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_sum, map_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_)
      (mul_nonneg (Rat.cast_nonneg.mpr (by positivity)) hx)
    have hj_mem := Finset.mem_Icc.mp hj
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, map_mul, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_C]
    refine mul_le_mul ?_
      (weightedPartitionPoly_aeval_le_of_le hx (n + 1 - j) fun m hm1 hmn ↦ h m hm1 (by omega))
      (weightedPartitionPoly_aeval_nonneg α hx (n + 1 - j))
      (Rat.cast_nonneg.mpr (Nat.cast_nonneg _))
    have hdiv : Combinatorics.weightedDivisorSum α j ≤ Combinatorics.weightedDivisorSum β j :=
      Combinatorics.weightedDivisorSum_mono fun d hd ↦
        h d (Nat.pos_of_mem_divisors hd)
          ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hj_mem.2)
    simpa using hdiv
termination_by n => n

/-- Monotonicity of $f_{\alpha, n}'(x)$ in $\alpha$ on $\{1, \dots, n\}$ for $x \ge 0$ and
$1 \le n$. -/
theorem weightedPartitionPoly_deriv_aeval_le_of_le {α β : ℕ → ℕ} {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hn : 1 ≤ n) (h : ∀ m, 1 ≤ m → m ≤ n → α m ≤ β m) :
    Polynomial.aeval x (Polynomial.derivative (weightedPartitionPoly α n)) ≤
      Polynomial.aeval x (Polynomial.derivative (weightedPartitionPoly β n)) := by
  rw [derivative_weightedPartitionPoly α n hn, derivative_weightedPartitionPoly β n hn,
    map_sum, map_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.mp hj
  rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, map_mul, map_mul,
    Polynomial.aeval_C, Polynomial.aeval_C]
  refine mul_le_mul ?_
    (weightedPartitionPoly_aeval_le_of_le hx (n - j) fun m hm1 hmn ↦ h m hm1 (by omega))
    (weightedPartitionPoly_aeval_nonneg α hx (n - j))
    (Rat.cast_nonneg.mpr (by positivity))
  have hdiv : Combinatorics.weightedDivisorSum α j ≤ Combinatorics.weightedDivisorSum β j :=
    Combinatorics.weightedDivisorSum_mono fun d hd ↦
      h d (Nat.pos_of_mem_divisors hd)
        ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hj_mem.2)
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hdiv) (Nat.cast_nonneg j)

/-! ### Difference polynomial and monotonicity in $n$ for $x \ge 1$ -/

/-- The forward-difference polynomial $\Delta_{\alpha, n}(x) := f_{\alpha, n+1}(x) -
f_{\alpha, n}(x)$. -/
noncomputable def deltaPoly (α : ℕ → ℕ) (n : ℕ) : Polynomial ℚ :=
  weightedPartitionPoly α (n + 1) - weightedPartitionPoly α n

/-- Definitional unfolding of `deltaPoly`. -/
theorem deltaPoly_def (α : ℕ → ℕ) (n : ℕ) :
    deltaPoly α n = weightedPartitionPoly α (n + 1) - weightedPartitionPoly α n := rfl

/-- When $\alpha(1) \ge 1$, the weighted partition counts satisfy
$p_\alpha(n) \le p_\alpha(n + 1)$. -/
theorem weightedPartitionCount_le_succ {α : ℕ → ℕ} (h1 : 1 ≤ α 1) (n : ℕ) :
    Combinatorics.weightedPartitionCount α n ≤ Combinatorics.weightedPartitionCount α (n + 1) := by
  let δ : ℕ → ℕ := fun k ↦ if k = 1 then 1 else 0
  let γ : ℕ → ℕ := fun k ↦ α k - δ k
  have hcongr : ∀ m, Combinatorics.weightedPartitionCount α m =
      ∑ j ∈ Finset.range (m + 1), Combinatorics.weightedPartitionCount γ j := fun m ↦ by
    rw [Combinatorics.weightedPartitionCount_congr (β := fun k ↦ γ k + δ k) (fun k hk _ ↦ by
      by_cases hk1 : k = 1
      · subst hk1; simp only [γ, δ, ↓reduceIte]; omega
      · simp only [γ, δ, hk1, ↓reduceIte]; omega),
      Combinatorics.weightedPartitionCount_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Combinatorics.weightedPartitionCount_singleton_one le_rfl (m - j),
      Nat.add_sub_cancel_left, Nat.choose_self, mul_one]
  have hsum_le :
      ∑ j ∈ Finset.range (n + 1), Combinatorics.weightedPartitionCount γ j ≤
        ∑ j ∈ Finset.range (n + 2), Combinatorics.weightedPartitionCount γ j := by
    rw [Finset.sum_range_succ (fun j ↦ Combinatorics.weightedPartitionCount γ j) (n + 1)]
    exact Nat.le_add_right _ _
  rw [hcongr n, hcongr (n + 1)]
  exact hsum_le

private lemma thm1_1_aux {α : ℕ → ℕ} (h1 : α 1 = 1) :
    ∀ n : ℕ,
      (∀ x : ℝ, 1 ≤ x →
        Polynomial.aeval x (weightedPartitionPoly α n) ≤
          Polynomial.aeval x (weightedPartitionPoly α (n + 1))) ∧
      (∀ x : ℝ, 1 ≤ x → 1 ≤ n →
        Polynomial.aeval x (Polynomial.derivative (weightedPartitionPoly α n)) <
          Polynomial.aeval x (Polynomial.derivative (weightedPartitionPoly α (n + 1)))) ∧
      (∀ x : ℝ, 1 < x →
        Polynomial.aeval x (weightedPartitionPoly α n) <
          Polynomial.aeval x (weightedPartitionPoly α (n + 1)))
  | 0 => by
    refine ⟨fun x hx ↦ ?_, fun _ _ hn ↦ absurd hn (by decide), fun x hx ↦ ?_⟩
    · simpa [h1] using hx
    · simpa [h1] using hx
  | n + 1 => by
    have ih : ∀ m ≤ n, ∀ x : ℝ, 1 ≤ x →
        Polynomial.aeval x (weightedPartitionPoly α m) ≤
          Polynomial.aeval x (weightedPartitionPoly α (m + 1)) := fun m _ x hx ↦
      (thm1_1_aux h1 m).1 x hx
    have hderiv_lt : ∀ x : ℝ, 1 ≤ x →
        Polynomial.aeval x (Polynomial.derivative (weightedPartitionPoly α (n + 1))) <
          Polynomial.aeval x (Polynomial.derivative (weightedPartitionPoly α (n + 2))) := by
      intro x hx
      rw [derivative_weightedPartitionPoly α (n + 1) (by omega),
        derivative_weightedPartitionPoly α (n + 2) (by omega), map_sum, map_sum,
        sum_Icc_insert_succ (n + 1)]
      have hlast_pos :
          0 < Polynomial.aeval x
            (((Combinatorics.weightedDivisorSum α (n + 2) : ℚ) / ((n + 2 : ℕ) : ℚ)) •
              weightedPartitionPoly α (n + 2 - (n + 2))) := by
        rw [Nat.sub_self, weightedPartitionPoly_zero, Polynomial.smul_eq_C_mul, mul_one,
          Polynomial.aeval_C]
        have hσ : (1 : ℝ) ≤ (Combinatorics.weightedDivisorSum α (n + 2) : ℝ) := by
          exact_mod_cast one_le_weightedDivisorSum_of_pos (by omega) (by omega)
        simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]
        exact div_pos (by linarith) (by positivity)
      have hsum_le :
          (∑ j ∈ Finset.Icc 1 (n + 1),
              Polynomial.aeval x
                (((Combinatorics.weightedDivisorSum α j : ℚ) / (j : ℚ)) •
                  weightedPartitionPoly α (n + 1 - j))) ≤
            ∑ j ∈ Finset.Icc 1 (n + 1),
              Polynomial.aeval x
                (((Combinatorics.weightedDivisorSum α j : ℚ) / (j : ℚ)) •
                  weightedPartitionPoly α (n + 2 - j)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_mem := Finset.mem_Icc.mp hj
        simp only [Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C]
        refine mul_le_mul_of_nonneg_left ?_ (Rat.cast_nonneg.mpr (by positivity))
        have hsub : n + 2 - j = (n + 1 - j) + 1 := by omega
        rw [hsub]
        exact ih (n + 1 - j) (by omega) x hx
      linarith
    have hstrictMono :
        StrictMonoOn (fun y : ℝ ↦ Polynomial.aeval y (deltaPoly α (n + 1))) (Set.Ici 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 1)
        (fun y _ ↦
          (Polynomial.differentiable_aeval (deltaPoly α (n + 1)) y).continuousAt.continuousWithinAt)
        fun y hy ↦ ?_
      have hy1 : 1 ≤ y := Set.mem_Ici.mp (interior_subset hy)
      rw [Polynomial.deriv_aeval, deltaPoly_def, map_sub, map_sub]
      linarith [hderiv_lt y hy1]
    have hval1 : 0 ≤ Polynomial.aeval (1 : ℝ) (deltaPoly α (n + 1)) := by
      rw [deltaPoly_def, map_sub, sub_nonneg]
      have hle := weightedPartitionCount_le_succ (by omega : 1 ≤ α 1) (n + 1)
      have h1_eq : ∀ m, Polynomial.aeval (1 : ℝ) (weightedPartitionPoly α m) =
          (Combinatorics.weightedPartitionCount α m : ℝ) := fun m ↦ by
        have he := congrArg (algebraMap ℚ ℝ) (weightedPartitionPoly_eval_one α m)
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        simp [Polynomial.eval_map]
      rw [h1_eq (n + 1), h1_eq (n + 2)]
      exact_mod_cast hle
    refine ⟨fun x hx ↦ ?_, fun x hx _ ↦ hderiv_lt x hx, fun x hx ↦ ?_⟩
    · rcases eq_or_lt_of_le hx with rfl | hgt
      · linarith [hval1, show Polynomial.aeval (1 : ℝ) (deltaPoly α (n + 1)) =
          Polynomial.aeval 1 (weightedPartitionPoly α (n + 2)) -
            Polynomial.aeval 1 (weightedPartitionPoly α (n + 1)) by simp [deltaPoly_def]]
      · have hlt := hstrictMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hgt
        linarith [hval1, show Polynomial.aeval x (deltaPoly α (n + 1)) =
          Polynomial.aeval x (weightedPartitionPoly α (n + 2)) -
            Polynomial.aeval x (weightedPartitionPoly α (n + 1)) by simp [deltaPoly_def]]
    · have hlt := hstrictMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
      linarith [hval1, show Polynomial.aeval x (deltaPoly α (n + 1)) =
        Polynomial.aeval x (weightedPartitionPoly α (n + 2)) -
          Polynomial.aeval x (weightedPartitionPoly α (n + 1)) by simp [deltaPoly_def]]

/-- Monotonicity of $f_{\alpha, n}(x)$ and $f_{\alpha, n}'(x)$ for $\alpha(1) = 1$, $n \ge 1$,
and $x \ge 1$. -/
theorem thm1_1 {α : ℕ → ℕ} (h1 : α 1 = 1) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    Polynomial.aeval x (weightedPartitionPoly α n) ≤
        Polynomial.aeval x (weightedPartitionPoly α (n + 1)) ∧
      1 ≤ Polynomial.aeval x (Polynomial.derivative (weightedPartitionPoly α n)) ∧
      Polynomial.aeval x (Polynomial.derivative (weightedPartitionPoly α n)) <
        Polynomial.aeval x (Polynomial.derivative (weightedPartitionPoly α (n + 1))) ∧
      (1 < x →
        Polynomial.aeval x (weightedPartitionPoly α n) <
          Polynomial.aeval x (weightedPartitionPoly α (n + 1))) := by
  have haux := thm1_1_aux h1 n
  refine ⟨haux.1 x hx, ?_, haux.2.1 x hx hn, fun hxgt ↦ haux.2.2 x hxgt⟩
  rw [derivative_weightedPartitionPoly α n hn, map_sum]
  have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hterm :
      (1 : ℝ) ≤ Polynomial.aeval x
        (((Combinatorics.weightedDivisorSum α 1 : ℚ) / (1 : ℚ)) •
          weightedPartitionPoly α (n - 1)) := by
    rw [Combinatorics.weightedDivisorSum_one, h1]
    simp only [Nat.cast_one, div_one, one_smul]
    exact weightedPartitionPoly_aeval_ge_one (by omega) hx (n - 1)
  refine hterm.trans (Finset.single_le_sum (f := fun j ↦ Polynomial.aeval x
    (((Combinatorics.weightedDivisorSum α j : ℚ) / (j : ℚ)) •
      weightedPartitionPoly α (n - j))) (fun j hj ↦ ?_) h1mem)
  rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C]
  exact mul_nonneg (Rat.cast_nonneg.mpr (by positivity))
    (weightedPartitionPoly_aeval_nonneg α (by linarith) (n - j))

/-! ### Singleton specialization $A_I = \{1\}$ and constant-one multiplicity $A_{II}$ -/

/-- The singleton weight sequence supported at $1$ with multiplicity $1$, modeling $A_I = \{1\}$. -/
def singletonOne : ℕ → ℕ := fun j ↦ if j = 1 then 1 else 0

/-- Weighted divisor sum of `singletonOne` at $m \ge 1$ equals $1$. -/
@[simp, grind =]
theorem weightedDivisorSum_singletonOne {m : ℕ} (hm : 1 ≤ m) :
    Combinatorics.weightedDivisorSum singletonOne m = 1 := by
  rw [Combinatorics.weightedDivisorSum_def]
  have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
  rw [Finset.sum_eq_single 1]
  · simp [singletonOne]
  · intro d _ hd1; simp [singletonOne, hd1]
  · exact fun hnot ↦ absurd h1 hnot

private lemma sum_inv_factorial_mul_ascPochhammer :
    ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), (k.factorial : ℚ)⁻¹ • ascPochhammer ℚ k) =
        (n.factorial : ℚ)⁻¹ • (ascPochhammer ℚ n).comp (Polynomial.X + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_inv_factorial_mul_ascPochhammer n]
    have h1 :
        (n.factorial : ℚ)⁻¹ • (ascPochhammer ℚ n).comp (Polynomial.X + 1) =
          ((n + 1).factorial : ℚ)⁻¹ •
            (Polynomial.C ((n + 1 : ℚ)) * (ascPochhammer ℚ n).comp (Polynomial.X + 1)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Polynomial.smul_eq_C_mul,
        Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
      congr 2; field_simp
    have hcomp :
        (ascPochhammer ℚ (n + 1)).comp (Polynomial.X + 1) =
          (Polynomial.X + Polynomial.C ((n + 1 : ℚ))) *
            (ascPochhammer ℚ n).comp (Polynomial.X + 1) := by
      rw [ascPochhammer_succ_right, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.natCast_comp, ← Polynomial.C_eq_natCast, Polynomial.C_add, Polynomial.C_1]
      ring
    rw [h1, ← smul_add, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, hcomp]
    congr 1
    rw [ascPochhammer_succ_left ℚ n]
    ring

/-- Explicit rising-Pochhammer formula for the singleton $A_I = \{1\}$:
$f_{A_I, n}(x) = \frac{1}{n!} x^{\overline{n}}$. -/
theorem lemma0_eq_ascPochhammer :
    ∀ n : ℕ, weightedPartitionPoly singletonOne n = (n.factorial : ℚ)⁻¹ • ascPochhammer ℚ n
  | 0 => by simp
  | n + 1 => by
    rw [weightedPartitionPoly_succ]
    have hsum :
        (∑ j ∈ Finset.Icc 1 (n + 1),
            (Combinatorics.weightedDivisorSum singletonOne j : ℚ) •
              weightedPartitionPoly singletonOne (n + 1 - j)) =
          ∑ k ∈ Finset.range (n + 1), (k.factorial : ℚ)⁻¹ • ascPochhammer ℚ k := by
      have hstep :
          (∑ j ∈ Finset.Icc 1 (n + 1),
              (Combinatorics.weightedDivisorSum singletonOne j : ℚ) •
                weightedPartitionPoly singletonOne (n + 1 - j)) =
            ∑ j ∈ Finset.Icc 1 (n + 1),
              ((n + 1 - j).factorial : ℚ)⁻¹ • ascPochhammer ℚ (n + 1 - j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_mem := Finset.mem_Icc.mp hj
        rw [weightedDivisorSum_singletonOne hj_mem.1, Nat.cast_one, one_smul,
          lemma0_eq_ascPochhammer (n + 1 - j)]
      rw [hstep]
      refine Finset.sum_bij (fun j _ ↦ n + 1 - j)
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun k hk ↦ ⟨n + 1 - k, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega), by
          rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hsum, sum_inv_factorial_mul_ascPochhammer n, Polynomial.smul_eq_C_mul ((n.factorial : ℚ)⁻¹),
      Polynomial.smul_eq_C_mul (((n + 1).factorial : ℚ)⁻¹)]
    calc
      Polynomial.C ((n + 1 : ℚ)⁻¹) * Polynomial.X *
            (Polynomial.C ((n.factorial : ℚ)⁻¹) * (ascPochhammer ℚ n).comp (Polynomial.X + 1))
          = (Polynomial.C ((n + 1 : ℚ)⁻¹) * Polynomial.C ((n.factorial : ℚ)⁻¹)) *
              (Polynomial.X * (ascPochhammer ℚ n).comp (Polynomial.X + 1)) := by ring
      _ = Polynomial.C (((n + 1).factorial : ℚ)⁻¹) * ascPochhammer ℚ (n + 1) := by
          rw [← Polynomial.C_mul, ← ascPochhammer_succ_left, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_succ, mul_inv]
termination_by n => n

private lemma ascPochhammer_eval_eq_prod_range {R : Type*} [CommSemiring R] (x : R) :
    ∀ n : ℕ, (ascPochhammer R n).eval x = ∏ i ∈ Finset.range n, (x + (i : R))
  | 0 => by simp
  | n + 1 => by
    rw [ascPochhammer_succ_eval, ascPochhammer_eval_eq_prod_range x n, Finset.prod_range_succ]

private lemma aeval_ascPochhammer {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    ∀ n : ℕ, Polynomial.aeval x (ascPochhammer ℚ n) = (ascPochhammer R n).eval x
  | 0 => by simp
  | n + 1 => by
    rw [ascPochhammer_succ_right, map_mul, map_add, Polynomial.aeval_X, map_natCast,
      aeval_ascPochhammer x n, ascPochhammer_succ_eval, mul_comm]

/-- Evaluation of $f_{A_I, n}(x)$ via `Ring.multichoose` in any commutative $\mathbb{Q}$-algebra
carrying a `BinomialRing` instance. -/
theorem lemma0_eq_multichoose {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]
    (x : R) (n : ℕ) :
    Polynomial.aeval x (weightedPartitionPoly singletonOne n) = Ring.multichoose x n := by
  have h1 : n.factorial • Ring.multichoose x n = (ascPochhammer R n).eval x := by
    rw [Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]
  have h2 :
      n.factorial • Polynomial.aeval x (weightedPartitionPoly singletonOne n) =
        (ascPochhammer R n).eval x := by
    rw [lemma0_eq_ascPochhammer, Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C,
      nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
      aeval_ascPochhammer]
  have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  exact nsmul_right_injective (Nat.factorial_ne_zero n) (h2.trans h1.symm)

/-- Evaluation of $f_{A_I, n}(x)$ as a generalized binomial coefficient
$\binom{x + n - 1}{n}$ in any commutative $\mathbb{Q}$-algebra carrying a `BinomialRing`
instance. -/
theorem lemma0_eq_choose {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]
    (x : R) (n : ℕ) :
    Polynomial.aeval x (weightedPartitionPoly singletonOne n) = Ring.choose (x + n - 1) n := by
  rw [lemma0_eq_multichoose, Ring.multichoose_eq]

/-- Product evaluation $f_{A_I, n}(x) = \frac{1}{n!} \prod_{i=0}^{n-1} (x + i)$ in any field
containing $\mathbb{Q}$. -/
theorem lemma0_eq_prod_range {K : Type*} [Field K] [Algebra ℚ K] (x : K) (n : ℕ) :
    Polynomial.aeval x (weightedPartitionPoly singletonOne n) =
      (∏ i ∈ Finset.range n, (x + (i : K))) / (n.factorial : K) := by
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  rw [lemma0_eq_ascPochhammer, Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C,
    eq_ratCast, Rat.cast_inv, Rat.cast_natCast, aeval_ascPochhammer,
    ascPochhammer_eval_eq_prod_range, div_eq_inv_mul]

/-- Unsigned Stirling number expansion of $f_{A_I, n}(x)$:
$f_{A_I, n}(x) = \frac{1}{n!} \sum_{k=0}^n \genfrac{[}{]}{0pt}{}{n}{k} x^k$. -/
theorem lemma0_eq_sum_stirlingFirst (n : ℕ) :
    weightedPartitionPoly singletonOne n =
      (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : ℚ) • Polynomial.X ^ k := by
  rw [lemma0_eq_ascPochhammer, ascPochhammer_eq_sum_stirlingFirst]

/-- Lower-bound comparison against the singleton $A_I = \{1\}$: for every $\beta$ with
$\beta(1) \ge 1$ and $x \ge 0$, $f_{A_I, n}(x) \le f_{\beta, n}(x)$. -/
theorem lemma0_le {β : ℕ → ℕ} (h1 : 1 ≤ β 1) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Polynomial.aeval x (weightedPartitionPoly singletonOne n) ≤
      Polynomial.aeval x (weightedPartitionPoly β n) :=
  weightedPartitionPoly_aeval_le_of_le hx n fun m _ _ ↦ by
    by_cases hm : m = 1
    · subst hm; simpa [singletonOne] using h1
    · simp [singletonOne, hm]

/-- The constant-one multiplicity sequence $A_{II}$ with $\mu(1) = m$ and $\mu(j) = 0$ for
$j \ne 1$. -/
def constOneMult (m : ℕ) : ℕ → ℕ := fun j ↦ if j = 1 then m else 0

/-- Scaling specialization for $A_{II}$: $f_{A_{II}, n}(x) = f_{A_I, n}(m x)$. -/
theorem cor_A_II (m n : ℕ) :
    weightedPartitionPoly (constOneMult m) n =
      (weightedPartitionPoly singletonOne n).comp (Polynomial.C (m : ℚ) * Polynomial.X) := by
  have hfun : constOneMult m = fun j ↦ m * singletonOne j := by
    funext j; by_cases hj : j = 1 <;> simp [constOneMult, singletonOne, hj]
  rw [hfun]; exact weightedPartitionPoly_scale singletonOne m n

/-! ### Elementary divisor-sum upper bounds -/

/-- Logarithmic upper bound on the sum-of-divisors function:
$\sigma_1(n) \le n(1 + \log n)$ for $n \ge 1$. -/
theorem sigma_one_le_mul_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ (n : ℝ) * (1 + Real.log n) := by
  have hdiv_sum :
      (ArithmeticFunction.sigma 1 n : ℝ) = ∑ d ∈ n.divisors, (n : ℝ) / (d : ℝ) := by
    rw [ArithmeticFunction.sigma_apply]
    simp only [pow_one, Nat.cast_sum]
    rw [← Nat.sum_div_divisors n (fun d ↦ (d : ℝ))]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have hn_eq : (n : ℝ) = ((n / d : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hd_dvd).symm
    rw [hn_eq, mul_div_cancel_right₀ _ hd0]
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦
    Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
  have hsum_le :
      (∑ d ∈ n.divisors, (n : ℝ) / (d : ℝ)) ≤ (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ := by
    simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (Nat.cast_nonneg n)
  have hharm : (∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹) = (harmonic n : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp
  calc
    (ArithmeticFunction.sigma 1 n : ℝ) = ∑ d ∈ n.divisors, (n : ℝ) / (d : ℝ) := hdiv_sum
    _ ≤ (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ := hsum_le
    _ = (n : ℝ) * (harmonic n : ℝ) := by rw [hharm]
    _ ≤ (n : ℝ) * (1 + Real.log n) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (Nat.cast_nonneg n)

private lemma sum_Icc_two_inv_sq_le :
    ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 2 n, ((k : ℚ) ^ 2)⁻¹) ≤ 1 - (n : ℚ)⁻¹
  | 0, hn => absurd hn (by decide)
  | 1, _ => by simp
  | n + 1, _ => by
    cases n with
    | zero => simp
    | succ m =>
      have ih := sum_Icc_two_inv_sq_le (m + 1) (by omega)
      have hset : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp)]
      have hstep : (((m + 2 : ℕ) : ℚ) ^ 2)⁻¹ ≤ ((m + 1 : ℕ) : ℚ)⁻¹ - ((m + 2 : ℕ) : ℚ)⁻¹ := by
        have hm1 : (0 : ℚ) < (m + 1 : ℕ) := by positivity
        have hm2 : (0 : ℚ) < (m + 2 : ℕ) := by positivity
        rw [← one_div, ← one_div, ← one_div]
        have hdiff : 1 / ((m + 1 : ℕ) : ℚ) - 1 / ((m + 2 : ℕ) : ℚ) =
            1 / (((m + 1 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ)) := by
          field_simp; push_cast; ring
        rw [hdiff]; refine one_div_le_one_div_of_le (mul_pos hm1 hm2) ?_
        push_cast; nlinarith
      linarith

/-- Quadratic upper bound on $\sigma_2(n)$: $\sigma_2(n) \le n(2n - 1)$ for $n \ge 1$. -/
theorem sigma_two_le_mul_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma 2 n : ℚ) ≤ (n : ℚ) * (2 * n - 1) := by
  have hdiv_sum :
      (ArithmeticFunction.sigma 2 n : ℚ) =
        (n : ℚ) ^ 2 * ∑ k ∈ n.divisors, ((k : ℚ) ^ 2)⁻¹ := by
    rw [ArithmeticFunction.sigma_apply, Nat.cast_sum]
    simp_rw [Nat.cast_pow]
    rw [← Nat.sum_div_divisors n (fun d ↦ (d : ℚ) ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_dvd : k ∣ n := Nat.dvd_of_mem_divisors hk
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hk).ne'
    have hn_eq : (n : ℚ) = ((n / k : ℕ) : ℚ) * (k : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hk_dvd).symm
    rw [hn_eq]; field_simp
  have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hsplit :
      (∑ k ∈ n.divisors, ((k : ℚ) ^ 2)⁻¹) =
        1 + ∑ k ∈ n.divisors.erase 1, ((k : ℚ) ^ 2)⁻¹ := by
    rw [← Finset.add_sum_erase n.divisors _ h1mem]; simp
  have hsub : n.divisors.erase 1 ⊆ Finset.Icc 2 n := fun k hk ↦ by
    have hke := Finset.mem_erase.mp hk
    have hk_pos := Nat.pos_of_mem_divisors hke.2
    have hk_le := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hke.2)
    exact Finset.mem_Icc.mpr ⟨by omega, hk_le⟩
  have hsum_le :
      (∑ k ∈ n.divisors, ((k : ℚ) ^ 2)⁻¹) ≤ 2 - (n : ℚ)⁻¹ := by
    rw [hsplit]
    have h1 : (∑ k ∈ n.divisors.erase 1, ((k : ℚ) ^ 2)⁻¹) ≤
        ∑ k ∈ Finset.Icc 2 n, ((k : ℚ) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ inv_nonneg.mpr (sq_nonneg _)
    have h2 := sum_Icc_two_inv_sq_le n hn
    linarith
  calc
    (ArithmeticFunction.sigma 2 n : ℚ)
        = (n : ℚ) ^ 2 * ∑ k ∈ n.divisors, ((k : ℚ) ^ 2)⁻¹ := hdiv_sum
    _ ≤ (n : ℚ) ^ 2 * (2 - (n : ℚ)⁻¹) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = (n : ℚ) * (2 * n - 1) := by
      have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp

end Papers.arxiv_2308_07698

end
