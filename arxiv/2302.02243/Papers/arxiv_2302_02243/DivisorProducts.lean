module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel B. Shapiro, "Divisibility Properties
   of Integer Sequences", arXiv:2302.02243, https://arxiv.org/abs/2302.02243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02243.Defs
public import PaperLib.Algebra.LinearRecurrence.Lucas
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Homogeneous
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Divisor-Product Sequences

Formalization of Section 3 of Daniel B. Shapiro's *Divisibility Properties for Integer Sequences*
(`arXiv:2302.02243`) under standard Lean axioms: homogeneous cyclotomic factorizations of
$G_{a,b}$, closure properties (`DP_basics`), multiplicative Möbius inversion (`mobius`), the
binomid pyramid theorem `IsDivisorProd.isBinomidAtEveryLevel` (`DP_Bin`), Lucas sequences via
`MvPolynomial.esymmAlgEquiv` (`lucas`), multiplicative divisibility sequences and `Nat.totient`,
and `Aside` equivalences and separation examples.
-/

public section

namespace Papers.arxiv_2302_02243

open Finset

/-! ### Compatibility aliases for `LucasSequence` -/

namespace LucasSequence

/-- Lucas sequence of the first kind, aliasing `LinearRecurrence.lucasU`. -/
abbrev lucasU {R : Type*} [CommRing R] (p q : R) : ℕ → R :=
  LinearRecurrence.lucasU p q

/-- Lucas sequence of the second kind, aliasing `LinearRecurrence.lucasV`. -/
abbrev lucasV {R : Type*} [CommRing R] (p q : R) : ℕ → R :=
  LinearRecurrence.lucasV p q

/-- Base case `U_0 = 0`. -/
@[simp, grind =] theorem lucasU_zero {R : Type*} [CommRing R] (p q : R) :
    lucasU p q 0 = 0 := LinearRecurrence.lucasU_zero p q

/-- Base case `U_1 = 1`. -/
@[simp, grind =] theorem lucasU_one {R : Type*} [CommRing R] (p q : R) :
    lucasU p q 1 = 1 := LinearRecurrence.lucasU_one p q

/-- Evaluation `U_2 = p`. -/
theorem lucasU_two {R : Type*} [CommRing R] (p q : R) :
    lucasU p q 2 = p := LinearRecurrence.lucasU_two p q

/-- Evaluation `U_3 = p ^ 2 - q`. -/
theorem lucasU_three {R : Type*} [CommRing R] (p q : R) :
    lucasU p q 3 = p ^ 2 - q := LinearRecurrence.lucasU_three p q

/-- Step recurrence `U_{n + 2} = p * U_{n + 1} - q * U_n`. -/
@[simp, grind =] theorem lucasU_add_two {R : Type*} [CommRing R] (p q : R) (n : ℕ) :
    lucasU p q (n + 2) = p * lucasU p q (n + 1) - q * lucasU p q n :=
  LinearRecurrence.lucasU_add_two p q n

/-- Base case `V_0 = 2`. -/
@[simp, grind =] theorem lucasV_zero {R : Type*} [CommRing R] (p q : R) :
    lucasV p q 0 = 2 := LinearRecurrence.lucasV_zero p q

/-- Symmetric-root identity `(α - β) * U_n(α + β, α * β) = α ^ n - β ^ n`. -/
theorem sub_mul_lucasU_eq {R : Type*} [CommRing R] (α β : R) (n : ℕ) :
    (α - β) * lucasU (α + β) (α * β) n = α ^ n - β ^ n :=
  LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β n

/-- Ring homomorphism compatibility for `lucasU`. -/
theorem map_lucasU {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p q : R) (n : ℕ) :
    f (lucasU p q n) = lucasU (f p) (f q) n :=
  LinearRecurrence.map_lucasU f p q n

/-- Fibonacci specialization `U_n(1, -1) = Nat.fib n`. -/
theorem lucasU_one_neg_one_eq_fib (n : ℕ) :
    lucasU (1 : ℤ) (-1) n = (Nat.fib n : ℤ) :=
  LinearRecurrence.lucasU_one_neg_one_eq_fib n

/-- Addition law `U_{m + n + 1} = U_{m + 1} * U_{n + 1} - q * U_m * U_n`. -/
theorem lucasU_add_one {R : Type*} [CommRing R] (p q : R) (m n : ℕ) :
    lucasU p q (m + n + 1) =
      lucasU p q (m + 1) * lucasU p q (n + 1) - q * lucasU p q m * lucasU p q n :=
  LinearRecurrence.lucasU_add_one p q m n

/-- Duplication law `U_{2 * n} = U_n * V_n`. -/
theorem lucasU_two_mul {R : Type*} [CommRing R] (p q : R) (n : ℕ) :
    lucasU p q (2 * n) = lucasU p q n * lucasV p q n :=
  LinearRecurrence.lucasU_two_mul p q n

/-- Subtraction identity `U_{n + m} - q ^ m * U_{n - m} = U_m * V_n` for `m ≤ n`. -/
theorem lucasU_add_sub_mul_sub {R : Type*} [CommRing R] (p q : R) {m n : ℕ} (hmn : m ≤ n) :
    lucasU p q (n + m) - q ^ m * lucasU p q (n - m) = lucasU p q m * lucasV p q n :=
  LinearRecurrence.lucasU_add_sub_mul_sub p q hmn

end LucasSequence

/-! ### Homogeneous cyclotomic polynomials and $G_{a,b}$ -/

/-- Geometric-difference sequence $G_{a,b}(n) = \sum_{i=0}^{n-1} a^{n-1-i} b^i$. -/
def geomDiff (a b : ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, a ^ (n - 1 - i) * b ^ i
/-- Unfolding equality for `geomDiff`. -/
theorem geomDiff_def (a b : ℤ) (n : ℕ) :
    geomDiff a b n = ∑ i ∈ range n, a ^ (n - 1 - i) * b ^ i := by rfl
/-- Base evaluation `geomDiff a b 0 = 0`. -/
@[simp, grind =]
theorem geomDiff_zero (a b : ℤ) : geomDiff a b 0 = 0 := by rw [geomDiff_def, sum_range_zero]
/-- Unit evaluation `geomDiff a b 1 = 1`. -/
@[simp, grind =]
theorem geomDiff_one (a b : ℤ) : geomDiff a b 1 = 1 := by rw [geomDiff_def, sum_range_one]; simp

/-- Step recurrence `geomDiff a b (n + 1) = a ^ n + b * geomDiff a b n`. -/
theorem geomDiff_succ (a b : ℤ) (n : ℕ) : geomDiff a b (n + 1) = a ^ n + b * geomDiff a b n := by
  rw [geomDiff_def, geomDiff_def, sum_range_succ', mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one, pow_succ]
  rw [add_comm]; exact congrArg (a ^ n + ·) (sum_congr rfl fun i hi ↦ by
    rw [show n - 1 - i = n - (i + 1) by have := mem_range.mp hi; omega]; ring)

/-- Division-free geometric sum identity $(a - b) G_{a,b}(n) = a^n - b^n$. -/
theorem sub_mul_geomDiff (a b : ℤ) (n : ℕ) : (a - b) * geomDiff a b n = a ^ n - b ^ n := by
  induction n with | zero => simp | succ n ih => rw [geomDiff_succ]; linear_combination b * ih

/-- Repeated-base evaluation $G_{a,a}(n) = n a^{n-1}$. -/
theorem geomDiff_self (a : ℤ) (n : ℕ) : geomDiff a a n = (n : ℤ) * a ^ (n - 1) := by
  rcases n with _ | m; · simp
  rw [geomDiff_def, Nat.add_sub_cancel, sum_congr rfl (fun i hi ↦ by rw [← pow_add,
    Nat.sub_add_cancel (by rw [mem_range] at hi; omega)]), sum_const, card_range, nsmul_eq_mul]

/-- Identification of $G_{a,b}$ with the Lucas sequence $U_n(a + b, ab)$. -/
theorem geomDiff_eq_lucasU (a b : ℤ) (n : ℕ) :
    geomDiff a b n = LucasSequence.lucasU (a + b) (a * b) n := by
  induction n using Nat.twoStepInduction with | zero => simp | one => simp | more n ih0 ih1 =>
    rw [LucasSequence.lucasU_add_two]
    linear_combination (geomDiff_succ a b (n + 1)) - a * (geomDiff_succ a b n) +
      (a + b) * ih1 - (a * b) * ih0

/-- Every $G_{a,b}$ ($a, b \in \mathbb{Z}$) is the divisor-product of homogeneous cyclotomic
values $\Phi_d(a, b)$ (with value $1$ at $d = 1$). -/
theorem geomDiff_eq_divProd (a b : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    geomDiff a b n =
      divProd (fun d ↦ if d = 1 then 1 else TauCeti.homogeneousCyclotomic d a b) n := by
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  rw [divProd_def, ← mul_prod_erase n.divisors _ h1]; simp only [↓reduceIte, one_mul]
  rw [prod_congr rfl fun d hd ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hd).1]
  by_cases hab : a = b
  · subst hab; rw [geomDiff_self]
    have htot : ∑ d ∈ n.divisors.erase 1, d.totient = n - 1 := by
      have hs := add_sum_erase n.divisors Nat.totient h1
      rw [Nat.sum_totient, Nat.totient_one] at hs; omega
    have hev : ∏ d ∈ n.divisors.erase 1, (Polynomial.cyclotomic d ℤ).eval 1 = (n : ℤ) := by
      simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using congrArg
        (Polynomial.eval (1 : ℤ)) (Polynomial.prod_cyclotomic_eq_geom_sum (by omega : 0 < n) ℤ)
    rw [prod_congr rfl fun d _ ↦ by simpa [TauCeti.homogeneousCyclotomic_one_right] using
      TauCeti.homogeneousCyclotomic_mul_mul d a 1 1, prod_mul_distrib, prod_pow_eq_pow_sum,
      htot, hev, mul_comm]
  · have hprod := TauCeti.prod_homogeneousCyclotomic_eq_pow_sub_pow (by omega : 0 < n) a b
    rw [← mul_prod_erase n.divisors _ h1, TauCeti.homogeneousCyclotomic_one] at hprod
    exact mul_left_cancel₀ (sub_ne_zero.mpr hab) (by rw [sub_mul_geomDiff, hprod])

/-- Positivity of $G_{a,b}(n)$ for $n \ge 1$ when $0 \le b < a$. -/
theorem geomDiff_pos_of_gt {a b : ℤ} (hb : 0 ≤ b) (hba : b < a) {n : ℕ} (hn : 1 ≤ n) :
    0 < geomDiff a b n := pos_of_mul_pos_right
  (by rw [sub_mul_geomDiff, sub_pos]; exact pow_lt_pow_left₀ hba hb (by omega)) (by linarith)

/-- Non-vanishing of $G_{a,b}$ when $0 \le b < a$. -/
theorem isNeverZero_geomDiff_of_gt {a b : ℤ} (hb : 0 ≤ b) (hba : b < a) :
    IsNeverZero (geomDiff a b) :=
  isNeverZero_iff.mpr fun _ hn ↦ (geomDiff_pos_of_gt hb hba hn).ne'

/-- Non-vanishing of $G_{a,a}$ when $a \ne 0$. -/
theorem isNeverZero_geomDiff_self {a : ℤ} (ha : a ≠ 0) : IsNeverZero (geomDiff a a) :=
  isNeverZero_iff.mpr fun _ hn ↦ by
    rw [geomDiff_self]; exact mul_ne_zero (Int.natCast_ne_zero.mpr (by omega)) (pow_ne_zero _ ha)

/-! ### Basic properties of divisor-product sequences -/

private lemma divisors_gcd_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (Nat.gcd m n).divisors = m.divisors ∩ n.divisors := by
  ext d; simp only [Nat.mem_divisors, mem_inter, Nat.dvd_gcd_iff, hm, hn,
    Nat.gcd_ne_zero_left hm, ne_eq, not_false_eq_true, and_true]

/-- Every divisor-product sequence is divisible: $k \mid n \implies f_k \mid f_n$. -/
theorem IsDivisorProd.isDivisible {f : ℕ → ℤ} (hf : IsDivisorProd f) : IsDivisible f := by
  obtain ⟨hnz, g, hg⟩ := isDivisorProd_iff.mp hf
  refine isDivisible_iff.mpr ⟨hnz, fun k n hk hn hkn ↦ ?_⟩
  rw [hg k hk, hg n hn, divProd_def, divProd_def,
    ← prod_sdiff (Nat.divisors_subset_of_dvd (by omega) hkn)]; exact dvd_mul_left _ _

/-- For any divisor-product $f$ and $m, n \ge 1$, $f(m) f(n) \mid f(mn) f(\gcd(m, n))$. -/
theorem IsDivisorProd.dvd_mul_gcd {f : ℕ → ℤ} (hf : IsDivisorProd f) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) : f m * f n ∣ f (m * n) * f (Nat.gcd m n) := by
  obtain ⟨_, g, hg⟩ := isDivisorProd_iff.mp hf
  rw [hg m hm, hg n hn, hg (m * n) (Nat.mul_pos hm hn),
    hg (Nat.gcd m n) (Nat.gcd_pos_of_pos_left n (by omega))]
  simp only [divProd_def]; rw [← prod_union_inter, ← divisors_gcd_eq (by omega) (by omega)]
  have hsub : m.divisors ∪ n.divisors ⊆ (m * n).divisors := fun d hd ↦ Nat.mem_divisors.mpr
    ⟨(mem_union.mp hd).elim (fun h ↦ dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors h) n)
      (fun h ↦ dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors h) m),
      Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [← prod_sdiff hsub]; exact ⟨∏ x ∈ (m * n).divisors \ (m.divisors ∪ n.divisors), g x, by ring⟩

/-- Whenever $G_{a,b}$ is never-zero, it is a divisor-product sequence. -/
theorem isDivisorProd_geomDiff {a b : ℤ} (h : IsNeverZero (geomDiff a b)) :
    IsDivisorProd (geomDiff a b) :=
  isDivisorProd_iff.mpr ⟨h, _, fun _ hn ↦ geomDiff_eq_divProd a b hn⟩

/-- Whenever $0 \le b < a$, the geometric-difference sequence $G_{a,b}$ is a divisor-product. -/
theorem isDivisorProd_geomDiff_of_gt {a b : ℤ} (hb : 0 ≤ b) (hba : b < a) :
    IsDivisorProd (geomDiff a b) := isDivisorProd_geomDiff (isNeverZero_geomDiff_of_gt hb hba)

/-- Whenever $a \ne 0$, the repeated-base sequence $G_{a,a}$ is a divisor-product. -/
theorem isDivisorProd_geomDiff_self {a : ℤ} (ha : a ≠ 0) : IsDivisorProd (geomDiff a a) :=
  isDivisorProd_geomDiff (isNeverZero_geomDiff_self ha)

/-- Explicit prime-power divisor-product representation of the identity sequence $I(n) = n$. -/
theorem divProd_id_explicit {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) = divProd (fun d ↦ if IsPrimePow d then (d.minFac : ℤ) else 1) n := by
  have hg11 := geomDiff_eq_divProd 1 1 hn; rw [geomDiff_self, one_pow, mul_one] at hg11
  rw [hg11, divProd_def, divProd_def]; refine prod_congr rfl fun d _ ↦ ?_
  by_cases h1 : d = 1; · subst h1; simp [not_isPrimePow_one]
  simp only [h1, ↓reduceIte, TauCeti.homogeneousCyclotomic_one_right]
  by_cases hpp : IsPrimePow d
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp; have : Fact p.Prime := ⟨hp⟩
    rcases k with _ | k <;> [omega; simp [hpp, hp.pow_minFac (Nat.succ_ne_zero k)]]
  · simp only [hpp, ↓reduceIte]
    refine Polynomial.eval_one_cyclotomic_not_prime_pow fun {p} hp k hk ↦ hpp ?_
    subst hk; rcases k with _ | k <;> [exact absurd rfl h1; exact hp.isPrimePow.pow (by omega)]

/-- The identity sequence $I(n) = n$ is a divisor-product. -/
theorem isDivisorProd_id : IsDivisorProd (fun n : ℕ ↦ (n : ℤ)) :=
  isDivisorProd_iff.mpr ⟨isNeverZero_iff.mpr fun _ hn ↦ Int.natCast_ne_zero.mpr (by omega), _,
    fun _ hn ↦ divProd_id_explicit hn⟩

/-- Every nonzero constant sequence $n \mapsto c$ is a divisor-product. -/
theorem isDivisorProd_const {c : ℤ} (hc : c ≠ 0) : IsDivisorProd (fun _ : ℕ ↦ c) := by
  refine isDivisorProd_iff.mpr
    ⟨isNeverZero_iff.mpr fun _ _ ↦ hc, fun d ↦ if d = 1 then c else 1, fun n hn ↦ ?_⟩
  rw [divProd_def, ← mul_prod_erase n.divisors _ (Nat.one_mem_divisors.mpr (by omega)),
    prod_eq_one fun d hd ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hd).1]; simp

/-- Divisor-product identity $c^n = \prod_{d \mid n} c^{\varphi(d)}$. -/
theorem divProd_pow_totient (c : ℤ) (n : ℕ) : c ^ n = divProd (fun d ↦ c ^ d.totient) n := by
  rw [divProd_def, prod_pow_eq_pow_sum, Nat.sum_totient]

/-- Every geometric sequence $n \mapsto c^n$ ($c \ne 0$) is a divisor-product. -/
theorem isDivisorProd_pow {c : ℤ} (hc : c ≠ 0) : IsDivisorProd (fun n : ℕ ↦ c ^ n) :=
  isDivisorProd_iff.mpr
    ⟨isNeverZero_iff.mpr fun n _ ↦ pow_ne_zero n hc, _, fun n _ ↦ divProd_pow_totient c n⟩

/-- Pointwise multiplicativity of `divProd`. -/
theorem divProd_mul (g h : ℕ → ℤ) (n : ℕ) :
    divProd (fun d ↦ g d * h d) n = divProd g n * divProd h n := by
  rw [divProd_def, divProd_def, divProd_def, prod_mul_distrib]

/-- The pointwise product of two divisor-product sequences is a divisor-product. -/
theorem IsDivisorProd.mul {a b : ℕ → ℤ} (ha : IsDivisorProd a) (hb : IsDivisorProd b) :
    IsDivisorProd (fun n ↦ a n * b n) := by
  obtain ⟨hanz, ga, hga⟩ := isDivisorProd_iff.mp ha
  obtain ⟨hbnz, gb, hgb⟩ := isDivisorProd_iff.mp hb
  exact isDivisorProd_iff.mpr ⟨isNeverZero_iff.mpr fun n hn ↦
    mul_ne_zero (hanz.ne_zero hn) (hbnz.ne_zero hn),
    fun d ↦ ga d * gb d, fun n hn ↦ by rw [hga n hn, hgb n hn, divProd_mul]⟩

/-- Composing a positive divisor-product sequence with a totally multiplicative never-zero
sequence $\psi : \mathbb{N} \to \mathbb{Z}$ yields a divisor-product sequence. -/
theorem IsDivisorProd.comp_homomorphic {f ψ : ℕ → ℤ} (hf : IsDivisorProd f)
    (hpos : ∀ n, 1 ≤ n → 0 < f n) (hψnz : IsNeverZero ψ)
    (hψ : ∀ m n, 1 ≤ m → 1 ≤ n → ψ (m * n) = ψ m * ψ n) :
    IsDivisorProd (fun n ↦ ψ (f n).toNat) := by
  classical
  obtain ⟨_, g, hg⟩ := isDivisorProd_iff.mp hf
  have hψ1 : ψ 1 = 1 :=
    mul_left_cancel₀ (hψnz.ne_zero le_rfl) (by simpa using (hψ 1 1 le_rfl le_rfl).symm)
  have hgpos : ∀ d, 1 ≤ d → 0 < g d := fun d hd ↦ by
    induction d using Nat.strong_induction_on with | _ d ih
    have hfac : f d = g d * ∏ x ∈ d.properDivisors, g x := by
      rw [hg d hd, divProd_def, ← Nat.cons_self_properDivisors (by omega), prod_cons]
    exact pos_of_mul_pos_left (hfac ▸ hpos d hd) (prod_pos fun x hx ↦
      ih x (Nat.mem_properDivisors.mp hx).2 (Nat.pos_of_mem_properDivisors hx)).le
  have hmap : ∀ (s : Finset ℕ) (u : ℕ → ℕ), (∀ i ∈ s, 1 ≤ u i) →
      ψ (∏ i ∈ s, u i) = ∏ i ∈ s, ψ (u i) := fun s u ↦ Finset.induction_on s (fun _ ↦ by
    simp [hψ1]) fun a s ha ih hu ↦ by
    have hs1 : ∀ i ∈ s, 1 ≤ u i := fun i hi ↦ hu i (mem_insert_of_mem hi)
    rw [prod_insert ha, prod_insert ha,
      hψ _ _ (hu a (mem_insert_self a s)) (one_le_prod hs1), ih hs1]
  refine isDivisorProd_iff.mpr
    ⟨isNeverZero_iff.mpr fun n hn ↦ hψnz.ne_zero (Int.lt_toNat.mpr (hpos n hn)),
      fun d ↦ ψ (g d).toNat, fun n hn ↦ ?_⟩
  have hnat : (f n).toNat = ∏ d ∈ n.divisors, (g d).toNat := by
    zify; rw [Int.toNat_of_nonneg (hpos n hn).le, hg n hn, divProd_def]
    exact prod_congr rfl fun d hd ↦
      (Int.toNat_of_nonneg (hgpos d (Nat.pos_of_mem_divisors hd)).le).symm
  rw [hnat, hmap _ _ fun d hd ↦ Int.lt_toNat.mpr (hgpos d (Nat.pos_of_mem_divisors hd)),
    divProd_def]

/-- Multiplicative maps on $\mathbb{Z}$ commute with `divProd`. -/
theorem divProd_comp_intHomomorphic {ψ : ℤ → ℤ} (h1 : ψ 1 = 1)
    (hmul : ∀ x y : ℤ, ψ (x * y) = ψ x * ψ y) (g : ℕ → ℤ) (n : ℕ) :
    ψ (divProd g n) = divProd (ψ ∘ g) n := by
  rw [divProd_def, divProd_def]
  exact map_prod ({ toFun := ψ, map_one' := h1, map_mul' := hmul } : ℤ →* ℤ) g n.divisors

/-- Composing any divisor-product sequence with a non-vanishing multiplicative map
$\psi : \mathbb{Z} \to \mathbb{Z}$ gives a divisor-product sequence. -/
theorem IsDivisorProd.comp_intHomomorphic {f : ℕ → ℤ} {ψ : ℤ → ℤ} (hf : IsDivisorProd f)
    (h1 : ψ 1 = 1) (hmul : ∀ x y : ℤ, ψ (x * y) = ψ x * ψ y)
    (hnz : ∀ x : ℤ, x ≠ 0 → ψ x ≠ 0) : IsDivisorProd (fun n ↦ ψ (f n)) := by
  obtain ⟨hfnz, g, hg⟩ := isDivisorProd_iff.mp hf
  exact isDivisorProd_iff.mpr ⟨isNeverZero_iff.mpr fun n hn ↦ hnz (f n) (hfnz.ne_zero hn),
    ψ ∘ g, fun n hn ↦ by rw [hg n hn, divProd_comp_intHomomorphic h1 hmul g n]⟩

/-! ### Multiplicative Möbius inversion -/

/-- Multiplicative Möbius inversion on $\mathbb{Q}$: for sequences
$f, g : \mathbb{N} \to \mathbb{Q}$ non-vanishing on $n \ge 1$, $f = \mathscr{P}(g)$ iff
$g(n) = \prod_{d \mid n} f(d)^{\mu(n/d)}$. -/
theorem divProdQ_inversion {f g : ℕ → ℚ} (hf : ∀ n, 1 ≤ n → f n ≠ 0)
    (hg : ∀ n, 1 ≤ n → g n ≠ 0) :
    (∀ n, 1 ≤ n → f n = divProdQ g n) ↔
      ∀ n, 1 ≤ n → g n = ∏ d ∈ n.divisors, f d ^ ArithmeticFunction.moebius (n / d) := by
  have hiff := ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero hg hf
  exact (forall_congr' fun n ↦ imp_congr_right fun _ ↦ by rw [divProdQ_def, eq_comm]).symm.trans
    (hiff.trans (forall_congr' fun n ↦ imp_congr_right fun _ ↦ by
      rw [← Nat.map_div_left_divisors, prod_map, eq_comm]; rfl))

/-- Möbius inversion criterion: a never-zero integer sequence $f$ is a divisor-product iff
$\prod_{d \mid n} f(d)^{\mu(n/d)}$ is an integer for every $n \ge 1$. -/
theorem isDivisorProd_iff_mobius_int {f : ℕ → ℤ} (hf : IsNeverZero f) :
    IsDivisorProd f ↔ ∀ n, 1 ≤ n →
      ∃ z : ℤ, (∏ d ∈ n.divisors, (f d : ℚ) ^ ArithmeticFunction.moebius (n / d)) = (z : ℚ) := by
  have hfQ : ∀ n, 1 ≤ n → (f n : ℚ) ≠ 0 := fun n hn ↦ Int.cast_ne_zero.mpr (hf.ne_zero hn)
  constructor
  · intro hdp n hn; obtain ⟨_, g, hg⟩ := isDivisorProd_iff.mp hdp
    have hg0 : ∀ d, 1 ≤ d → (g d : ℚ) ≠ 0 := fun d hd ↦ Int.cast_ne_zero.mpr fun h0 ↦
      hf.ne_zero hd (zero_dvd_iff.mp (h0 ▸ (hg d hd).symm ▸ (by
        rw [divProd_def]; exact dvd_prod_of_mem g (Nat.mem_divisors_self d (by omega)))))
    exact ⟨g n, ((divProdQ_inversion hfQ hg0).mp
      (fun m hm ↦ by rw [divProdQ_intCast, hg m hm]) n hn).symm⟩
  · intro hex; classical
    let g : ℕ → ℤ := fun n ↦ if h : 1 ≤ n then (hex n h).choose else 1
    have hgval : ∀ n, 1 ≤ n →
        (g n : ℚ) = ∏ d ∈ n.divisors, (f d : ℚ) ^ ArithmeticFunction.moebius (n / d) :=
      fun n hn ↦ by simp only [g, hn, ↓reduceDIte]; exact (hex n hn).choose_spec.symm
    exact isDivisorProd_iff.mpr ⟨hf, g, fun n hn ↦ by
      have hg0 : ∀ m, 1 ≤ m → (g m : ℚ) ≠ 0 := fun m hm ↦ hgval m hm ▸
        prod_ne_zero_iff.mpr fun d hd ↦ zpow_ne_zero _ (hfQ d (Nat.pos_of_mem_divisors hd))
      have hq := (divProdQ_inversion hfQ hg0).mpr hgval n hn; rw [divProdQ_intCast] at hq
      exact_mod_cast hq⟩

/-! ### Divisor-product sequences are binomid at every level -/

private noncomputable def binomidFactorialPoly (n : ℕ) : MvPolynomial ℕ ℤ :=
  ∏ j ∈ Icc 1 n, ∏ d ∈ j.divisors, MvPolynomial.X d

private noncomputable def deltaWindowPoly_aux (n : ℕ) : MvPolynomial ℕ ℤ :=
  ∏ r ∈ Icc 1 n, MvPolynomial.X r ^ (n / r)

private lemma eval_binomidFactorialPoly (g : ℕ → ℤ) (n : ℕ) :
    MvPolynomial.eval g (binomidFactorialPoly n) = binomidFactorial (divProd g) n := by
  rw [binomidFactorialPoly, binomidFactorial_eq_prod_Icc, map_prod]
  exact prod_congr rfl fun j _ ↦ by rw [divProd_def, map_prod]; simp only [MvPolynomial.eval_X]

private lemma binomidFactorialPoly_eq (n : ℕ) :
    binomidFactorialPoly n = deltaWindowPoly_aux n := by
  induction n with | zero => simp [binomidFactorialPoly, deltaWindowPoly_aux] | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    have hdiv : (n + 1).divisors = insert (n + 1) {r ∈ Icc 1 n | r ∣ n + 1} := by
      ext r; simp only [Nat.mem_divisors, mem_insert, mem_filter, mem_Icc, ne_eq,
        Nat.succ_ne_zero, not_false_eq_true, and_true]
      exact ⟨fun h ↦ (eq_or_lt_of_le (Nat.le_of_dvd (Nat.succ_pos n) h)).imp id fun hlt ↦
        ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.succ_pos n), by omega⟩, h⟩,
        fun h ↦ h.elim (fun h ↦ h ▸ dvd_refl _) (·.2)⟩
    rw [binomidFactorialPoly, hIcc, prod_insert (by simp), mul_comm, ← binomidFactorialPoly, ih,
      deltaWindowPoly_aux, deltaWindowPoly_aux, hIcc, prod_insert (by simp),
      Nat.div_self (Nat.succ_pos n), pow_one, hdiv, prod_insert (by simp),
      mul_left_comm _ (MvPolynomial.X (n + 1))]
    congr 1; rw [prod_filter, ← prod_mul_distrib]; refine prod_congr rfl fun r _ ↦ ?_
    have hsucc := @Nat.succ_div n r; split_ifs at hsucc with hd <;> simp [hd, hsucc, pow_succ]

/-- Exact exponent-counting formula for the $f$-factorial of a divisor-product sequence:
$\langle n \rangle_{\mathscr{P}(g)}! = \prod_{r=1}^n g(r)^{\lfloor n/r \rfloor}$. -/
theorem binomidFactorial_divProd (g : ℕ → ℤ) (n : ℕ) :
    binomidFactorial (divProd g) n = ∏ r ∈ Icc 1 n, g r ^ (n / r) := by
  simpa only [eval_binomidFactorialPoly, deltaWindowPoly_aux, map_prod, map_pow,
    MvPolynomial.eval_X] using congrArg (MvPolynomial.eval g) (binomidFactorialPoly_eq n)

/-- The floor-difference exponent $\delta_{m,r}(j) = \lfloor (m + j)/r \rfloor -
\lfloor m/r \rfloor - \lfloor j/r \rfloor$. -/
def deltaWindow (m r j : ℕ) : ℕ := (m + j) / r - m / r - j / r
/-- Unfolding equality for `deltaWindow`. -/
theorem deltaWindow_def (m r j : ℕ) : deltaWindow m r j = (m + j) / r - m / r - j / r := by rfl

private lemma deltaWindow_symm (m r j : ℕ) : deltaWindow m r j = deltaWindow j r m := by
  rw [deltaWindow_def, deltaWindow_def, add_comm m j, Nat.sub_right_comm]

private lemma deltaWindow_add_eq (m r j : ℕ) :
    m / r + j / r + deltaWindow m r j = (m + j) / r := by
  have hle : m / r + j / r ≤ (m + j) / r := Nat.div_add_div_le_add_div
  rw [deltaWindow_def]; omega

/-- Periodicity of `deltaWindow m r j` in $m$ modulo $r$. -/
theorem deltaWindow_mod_left (m : ℕ) {r : ℕ} (hr : 0 < r) (j : ℕ) :
    deltaWindow (m % r) r j = deltaWindow m r j := by
  have h1 : (m + j) / r = m / r + (m % r + j) / r := by
    conv_lhs => rw [← Nat.div_add_mod m r, add_assoc, Nat.mul_add_div hr]
  rw [deltaWindow_def, deltaWindow_def, h1, Nat.div_eq_of_lt (Nat.mod_lt m hr)]; omega

/-- Periodicity of `deltaWindow m r j` in $j$ with period $r$. -/
theorem deltaWindow_add_right (m : ℕ) {r : ℕ} (hr : 0 < r) (j : ℕ) :
    deltaWindow m r (j + r) = deltaWindow m r j := by
  rw [deltaWindow_def, deltaWindow_def, ← add_assoc, Nat.add_div_right _ hr,
    Nat.add_div_right j hr]; omega

/-- Explicit `{0, 1}` value of `deltaWindow m r j` when $m < r$ and $j < r$. -/
theorem deltaWindow_lt {m r j : ℕ} (hm : m < r) (hj : j < r) :
    deltaWindow m r j = if r ≤ m + j then 1 else 0 := by
  rw [deltaWindow_def, Nat.div_eq_of_lt hm, Nat.div_eq_of_lt hj]; split_ifs with h
  · have := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega : 1 * r ≤ m + j)
    have := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega : m + j < 2 * r); omega
  · rw [Nat.div_eq_of_lt (not_le.mp h)]

private lemma sum_range_r_shift_deltaWindow {m r : ℕ} (hm : m < r) (c : ℕ) :
    ∑ j ∈ range r, deltaWindow m r (c + j) = m := by
  have hr : 0 < r := by omega
  let f : ℕ → ℕ := fun k ↦ (c + k) / r
  have hsum : (∑ j ∈ range r, deltaWindow m r (c + j)) + ∑ j ∈ range r, f j =
      ∑ j ∈ range r, f (m + j) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    have h := deltaWindow_add_eq m r (c + j); rw [Nat.div_eq_of_lt hm, zero_add, add_comm] at h
    simpa [f, add_assoc, add_left_comm m c j] using h
  have hL : ∑ j ∈ range r, f j = (∑ j ∈ range m, f j) + ∑ j ∈ range (r - m), f (m + j) := by
    rw [show range r = range (m + (r - m)) from congrArg range (by omega), sum_range_add]
  have hR : ∑ j ∈ range r, f (m + j) =
      (∑ j ∈ range (r - m), f (m + j)) + ∑ j ∈ range m, (f j + 1) := by
    rw [show range r = range ((r - m) + m) from congrArg range (by omega), sum_range_add]
    exact congrArg _ (sum_congr rfl fun j _ ↦ by
      simp only [f, show c + (m + (r - m + j)) = (c + j) + r by omega, Nat.add_div_right _ hr])
  rw [hL, hR, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, mul_one] at hsum
  omega

/-- Window-sum minimality: the initial $n$-term window of `deltaWindow m r` minimizes every
shifted $n$-term window sum. -/
theorem sum_range_deltaWindow_le (m : ℕ) {r : ℕ} (hr : 0 < r) (n a : ℕ) :
    ∑ j ∈ range n, deltaWindow m r j ≤ ∑ j ∈ range n, deltaWindow m r (a + j) := by
  rw [sum_congr rfl (fun j _ ↦ (deltaWindow_mod_left m hr j).symm),
    sum_congr rfl (fun j _ ↦ (deltaWindow_mod_left m hr (a + j)).symm)]
  have hm : m % r < r := Nat.mod_lt m hr
  have hmul_sum : ∀ c k q : ℕ, ∑ j ∈ range (k + r * q), deltaWindow (m % r) r (c + j) =
      (∑ j ∈ range k, deltaWindow (m % r) r (c + j)) + q * (m % r) := fun c k q ↦ by
    induction q with | zero => simp | succ q ih =>
      rw [mul_add, mul_one, ← add_assoc, sum_range_add, ih, add_assoc]
      simp only [← add_assoc]; rw [sum_range_r_shift_deltaWindow hm]; ring
  have hlt : ∑ j ∈ range (n % r), deltaWindow (m % r) r j ≤
      ∑ j ∈ range (n % r), deltaWindow (m % r) r (a + j) := by
    have hn : n % r < r := Nat.mod_lt n hr
    have hlhs : ∑ j ∈ range (n % r), deltaWindow (m % r) r j = n % r - (r - m % r) := by
      rw [sum_congr rfl (fun j hj ↦ deltaWindow_lt hm (lt_of_lt_of_le (mem_range.mp hj) hn.le)),
        sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, Nat.cast_id, mul_one,
        show {x ∈ range (n % r) | r ≤ m % r + x} = Ico (r - m % r) (n % r) from by
          ext x; simp only [mem_filter, mem_range, mem_Ico]; omega, Nat.card_Ico]
    have hfull := sum_range_r_shift_deltaWindow hm a
    rw [show range r = range (n % r + (r - n % r)) from congrArg range (by omega),
      sum_range_add] at hfull
    have hle1 : ∀ j, deltaWindow (m % r) r j ≤ 1 := fun j ↦ by
      rw [deltaWindow_symm, ← deltaWindow_mod_left j hr (m % r), deltaWindow_symm,
        deltaWindow_lt hm (Nat.mod_lt j hr)]; split_ifs <;> omega
    have htail : ∑ j ∈ range (r - n % r), deltaWindow (m % r) r (a + (n % r + j)) ≤ r - n % r :=
      (sum_le_sum fun _ _ ↦ hle1 _).trans (by simp)
    omega
  rw [show n = n % r + r * (n / r) by have := Nat.div_add_mod n r; omega]
  have h1 := hmul_sum 0 (n % r) (n / r); simp only [zero_add] at h1
  rw [h1, hmul_sum a (n % r) (n / r)]; exact Nat.add_le_add_right hlt _

private noncomputable def colPoly (m N : ℕ) : MvPolynomial ℕ ℤ :=
  ∏ r ∈ Icc 1 (N + m - 1), MvPolynomial.X r ^ deltaWindow m r (N - 1)

private lemma eval_colPoly (g : ℕ → ℤ) (m N : ℕ) : MvPolynomial.eval g (colPoly m N) =
    ∏ r ∈ Icc 1 (N + m - 1), g r ^ deltaWindow m r (N - 1) := by
  rw [colPoly, map_prod]; simp only [map_pow, MvPolynomial.eval_X]

private lemma prod_Icc_pad {α : Type*} [CommMonoid α] {k M : ℕ} (hk : k ≤ M) (u : ℕ → α)
    (hu : ∀ r, k < r → u r = 1) : ∏ r ∈ Icc 1 k, u r = ∏ r ∈ Icc 1 M, u r :=
  prod_subset (Icc_subset_Icc_right hk) fun r hr hnk ↦ hu r (by rw [mem_Icc] at hr hnk; omega)

private lemma colPoly_mul_denom (m N : ℕ) (hN : 1 ≤ N) :
    colPoly m N * (binomidFactorialPoly m * binomidFactorialPoly (N - 1)) =
      binomidFactorialPoly (N + m - 1) := by
  rw [binomidFactorialPoly_eq, binomidFactorialPoly_eq, binomidFactorialPoly_eq, colPoly,
    deltaWindowPoly_aux, deltaWindowPoly_aux, deltaWindowPoly_aux,
    prod_Icc_pad (show m ≤ N + m - 1 by omega) _ (fun _ h ↦ by rw [Nat.div_eq_of_lt h, pow_zero]),
    prod_Icc_pad (show N - 1 ≤ N + m - 1 by omega) _ (fun _ h ↦ by
      rw [Nat.div_eq_of_lt h, pow_zero]), ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ ↦ ?_
  have h := deltaWindow_add_eq m r (N - 1); rw [show m + (N - 1) = N + m - 1 by omega] at h
  rw [← pow_add, ← pow_add, show deltaWindow m r (N - 1) + (m / r + (N - 1) / r) =
    (N + m - 1) / r by omega]

private lemma colPoly_prod_dvd (m n a : ℕ) :
    (∏ i ∈ Icc 1 n, colPoly m i) ∣ ∏ i ∈ Icc 1 n, colPoly m (a + i) := by
  let K := a + n + m
  have hprod_eq : ∀ c : ℕ, c ≤ a → ∏ i ∈ Icc 1 n, colPoly m (c + i) = ∏ r ∈ Icc 1 K,
      MvPolynomial.X r ^ ∑ j ∈ range n, deltaWindow m r (c + j) := fun c _ ↦ by
    have hcol : ∀ i ∈ Icc 1 n, colPoly m (c + i) =
        ∏ r ∈ Icc 1 K, MvPolynomial.X r ^ deltaWindow m r (c + i - 1) := fun i hi ↦ by
      rw [mem_Icc] at hi; rw [colPoly]
      exact prod_Icc_pad (by omega) _ fun r hr ↦ by
        rw [deltaWindow_lt (by omega) (by omega), ite_eq_right_iff.mpr (by omega), pow_zero]
    rw [prod_congr rfl hcol, prod_comm]; refine prod_congr rfl fun r _ ↦ ?_
    rw [prod_pow_eq_pow_sum]; congr 1
    exact sum_bij (fun i _ ↦ i - 1) (fun i hi ↦ mem_range.mpr (by rw [mem_Icc] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨j + 1, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hj; omega⟩, by omega⟩)
      (fun i hi ↦ by rw [mem_Icc] at hi; rw [show c + i - 1 = c + (i - 1) by omega])
  have h0 := hprod_eq 0 (Nat.zero_le a); simp only [zero_add] at h0; rw [h0, hprod_eq a le_rfl]
  refine ⟨∏ r ∈ Icc 1 K, MvPolynomial.X r ^
    ((∑ j ∈ range n, deltaWindow m r (a + j)) - ∑ j ∈ range n, deltaWindow m r j), ?_⟩
  rw [← prod_mul_distrib]; exact prod_congr rfl fun r hr ↦ by
    rw [← pow_add, Nat.add_sub_cancel' (sum_range_deltaWindow_le m (mem_Icc.mp hr).1 n a)]

/-- Explicit integer product formula for the column sequence $C_m(N)$ of a divisor-product
sequence $\mathscr{P}(g)$ at $N \ge 1$. -/
theorem divProd_colSeq_eq_prod {g : ℕ → ℤ} (hg : IsNeverZero (divProd g)) {m N : ℕ}
    (hN : 1 ≤ N) :
    colSeq (divProd g) m N =
      ((∏ r ∈ Icc 1 (N + m - 1), g r ^ deltaWindow m r (N - 1) : ℤ) : ℚ) := by
  have hint := congrArg (MvPolynomial.eval g) (colPoly_mul_denom m N hN)
  simp only [map_mul, eval_colPoly, eval_binomidFactorialPoly] at hint
  rw [colSeq_apply, binomidCoeff_of_le (by omega : m ≤ N + m - 1), show N + m - 1 - m = N - 1 by
    omega, div_eq_iff (mul_ne_zero (Int.cast_ne_zero.mpr (hg.binomidFactorial_ne_zero m))
    (Int.cast_ne_zero.mpr (hg.binomidFactorial_ne_zero (N - 1))))]
  exact_mod_cast hint.symm

/-- Every divisor-product sequence is binomid at every level. -/
theorem IsDivisorProd.isBinomidAtEveryLevel {f : ℕ → ℤ} (hf : IsDivisorProd f) :
    IsBinomidAtEveryLevel f := by
  obtain ⟨hnz, g, hg⟩ := isDivisorProd_iff.mp hf
  have hgnz : IsNeverZero (divProd g) :=
    isNeverZero_iff.mpr fun n hn ↦ by rw [← hg n hn]; exact hnz.ne_zero hn
  refine isBinomidAtEveryLevel_iff.mpr ⟨hnz, fun m ↦ ?_⟩; rw [isBinomidAtLevel_iff]
  let c : ℕ → ℤ := fun N ↦ ∏ r ∈ Icc 1 (N + m - 1), g r ^ deltaWindow m r (N - 1)
  have hc_nz : IsNeverZero c := isNeverZero_iff.mpr fun N hN h0 ↦ by
    have hm := congrArg (MvPolynomial.eval g) (colPoly_mul_denom m N hN)
    simp only [map_mul, eval_colPoly, eval_binomidFactorialPoly] at hm
    rw [show (∏ r ∈ Icc 1 (N + m - 1), g r ^ deltaWindow m r (N - 1)) = 0 from h0, zero_mul] at hm
    exact hgnz.binomidFactorial_ne_zero (N + m - 1) hm.symm
  have hc_bin := isIntBinomidQ_intCast_iff.mpr (isBinomid_iff_dvd.mpr ⟨hc_nz, fun a n _ _ ↦ by
    simpa only [map_prod, eval_colPoly] using
      map_dvd (MvPolynomial.eval g) (colPoly_prod_dvd m n a)⟩)
  rw [isIntBinomidQ_iff] at hc_bin ⊢
  have hcol_eq : ∀ N, 1 ≤ N → colSeq f m N = (c N : ℚ) := fun N hN ↦ by
    have hfeq : ∀ k, binomidFactorial f k = binomidFactorial (divProd g) k := fun k ↦ by
      rw [binomidFactorial_eq_prod_Icc, binomidFactorial_eq_prod_Icc]
      exact prod_congr rfl fun j hj ↦ hg j (mem_Icc.mp hj).1
    rw [colSeq_apply, binomidCoeff_of_le (by omega : m ≤ N + m - 1), hfeq, hfeq, hfeq,
      ← binomidCoeff_of_le (by omega : m ≤ N + m - 1), ← colSeq_apply,
      divProd_colSeq_eq_prod hgnz hN]
  have hfac : ∀ k, binomidFactorialQ (colSeq f m) k = binomidFactorialQ (fun i ↦ (c i : ℚ)) k :=
    fun k ↦ by rw [binomidFactorialQ_eq_prod_Icc, binomidFactorialQ_eq_prod_Icc]
               exact prod_congr rfl fun j hj ↦ hcol_eq j (mem_Icc.mp hj).1
  refine ⟨fun N hN ↦ let ⟨z, hz0, hz⟩ := hc_bin.1 N hN; ⟨z, hz0, by rw [hcol_eq N hN, hz]⟩,
    fun n k hk ↦ let ⟨z, hz⟩ := hc_bin.2 n k hk; ⟨z, ?_⟩⟩
  rw [binomidCoeffQ_of_le hk, hfac n, hfac k, hfac (n - k), ← binomidCoeffQ_of_le hk, hz]

/-- Every divisor-product sequence is binomid. -/
theorem IsDivisorProd.isBinomid {f : ℕ → ℤ} (hf : IsDivisorProd f) : IsBinomid f := by
  obtain ⟨hnz, g, hg⟩ := isDivisorProd_iff.mp hf
  refine isBinomid_iff_factorial_dvd.mpr ⟨hnz, fun n k hk ↦ ?_⟩
  have hfac : ∀ m, binomidFactorial f m = ∏ r ∈ Icc 1 m, g r ^ (m / r) := fun m ↦ by
    rw [binomidFactorial_eq_prod_Icc, prod_congr rfl fun j hj ↦ hg j (mem_Icc.mp hj).1,
      ← binomidFactorial_eq_prod_Icc, binomidFactorial_divProd]
  rw [hfac n, hfac k, hfac (n - k),
    prod_Icc_pad hk _ (fun _ h ↦ by rw [Nat.div_eq_of_lt h, pow_zero]),
    prod_Icc_pad (Nat.sub_le n k) _ (fun _ h ↦ by rw [Nat.div_eq_of_lt h, pow_zero])]
  refine ⟨∏ r ∈ Icc 1 n, g r ^ (n / r - (k / r + (n - k) / r)), ?_⟩
  rw [← prod_mul_distrib, ← prod_mul_distrib]; refine prod_congr rfl fun r _ ↦ ?_
  have hle : k / r + (n - k) / r ≤ n / r := (Nat.div_add_div_le_add_div (x := k)
    (y := n - k) (z := r)).trans_eq (congrArg (· / r) (Nat.add_sub_cancel' hk))
  rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hle]

/-! ### Lucas sequences -/

private noncomputable def lucasSymmPoly (d : ℕ) : MvPolynomial (Fin 2) ℤ :=
  if d = 1 then 1 else TauCeti.homogeneousCyclotomic d (MvPolynomial.X 0) (MvPolynomial.X 1)

private lemma lucasSymmPoly_isSymmetric (d : ℕ) : (lucasSymmPoly d).IsSymmetric := by
  by_cases hd : d = 1; · simp [lucasSymmPoly, hd, MvPolynomial.IsSymmetric.one]
  intro e; simp only [lucasSymmPoly, hd, ↓reduceIte]
  change (MvPolynomial.rename e).toRingHom
    (TauCeti.homogeneousCyclotomic d (MvPolynomial.X 0) (MvPolynomial.X 1)) = _
  rw [RingHom.map_homogeneousCyclotomic]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
  rcases (show e 0 = 0 ∨ e 0 = 1 by omega) with h0 | h0 <;>
    rcases (show e 1 = 0 ∨ e 1 = 1 by omega) with h1 | h1 <;>
    first | exact absurd (h0.trans h1.symm) (e.injective.ne (by decide)) |
      rw [h0, h1, TauCeti.homogeneousCyclotomic_comm hd]

private noncomputable def lucasDivGenPoly (d : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (MvPolynomial.esymmAlgEquiv (Fin 2) ℤ (Fintype.card_fin 2)).symm
    ⟨lucasSymmPoly d, (MvPolynomial.mem_symmetricSubalgebra _).mpr (lucasSymmPoly_isSymmetric d)⟩

/-- Every integer Lucas sequence $U_{P,Q}$ ($n \ge 1$) equals $\mathscr{P}(g)$ for an integer
sequence $g$ constructed via `MvPolynomial.esymmAlgEquiv` on `(Fin 2)`. -/
theorem lucasU_eq_divProd (P Q : ℤ) :
    ∃ g : ℕ → ℤ, ∀ n, 1 ≤ n → LucasSequence.lucasU P Q n = divProd g n := by
  refine ⟨fun d ↦ MvPolynomial.eval ![P, Q] (lucasDivGenPoly d), fun n hn ↦ ?_⟩
  let x₀ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hsplit : ∏ d ∈ n.divisors, lucasSymmPoly d =
      ∏ d ∈ n.divisors.erase 1, TauCeti.homogeneousCyclotomic d x₀ x₁ := by
    rw [← mul_prod_erase n.divisors _ h1]; simp only [lucasSymmPoly, ↓reduceIte, one_mul]
    exact prod_congr rfl fun d hd ↦ by simp only [(mem_erase.mp hd).1, ↓reduceIte]; rfl
  have hcyc := TauCeti.prod_homogeneousCyclotomic_eq_pow_sub_pow (by omega : 0 < n) x₀ x₁
  rw [← mul_prod_erase n.divisors _ h1, TauCeti.homogeneousCyclotomic_one] at hcyc
  have hprod : ∏ d ∈ n.divisors, lucasSymmPoly d = LucasSequence.lucasU (x₀ + x₁) (x₀ * x₁) n :=
    mul_left_cancel₀ (a := x₀ - x₁) (fun h0 ↦ by
      have hev := congrArg (MvPolynomial.eval ![1, 0]) h0; simp [x₀, x₁] at hev)
      (by rw [hsplit, hcyc, LucasSequence.sub_mul_lucasU_eq])
  let S := MvPolynomial.symmetricSubalgebra (Fin 2) ℤ
  let e1 : S := ⟨MvPolynomial.esymm (Fin 2) ℤ 1, MvPolynomial.esymm_isSymmetric _ _ 1⟩
  let e2 : S := ⟨MvPolynomial.esymm (Fin 2) ℤ 2, MvPolynomial.esymm_isSymmetric _ _ 2⟩
  have hsub : ∏ d ∈ n.divisors, (⟨lucasSymmPoly d,
      (MvPolynomial.mem_symmetricSubalgebra _).mpr (lucasSymmPoly_isSymmetric d)⟩ : S) =
      LucasSequence.lucasU e1 e2 n := Subtype.ext <| by
    have he1 : S.val e1 = x₀ + x₁ := by
      change MvPolynomial.esymm (Fin 2) ℤ 1 = _; rw [MvPolynomial.esymm_one, Fin.sum_univ_two]
    have he2 : S.val e2 = x₀ * x₁ := by
      change MvPolynomial.esymm (Fin 2) ℤ 2 = _
      rw [MvPolynomial.esymm, show (univ : Finset (Fin 2)).powersetCard 2 = {univ} by decide,
        sum_singleton, Fin.prod_univ_two]
    change S.val.toRingHom _ = S.val.toRingHom _; rw [map_prod, LucasSequence.map_lucasU]
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, he1, he2,
      Subalgebra.coe_val] using hprod
  let eqv := (MvPolynomial.esymmAlgEquiv (Fin 2) ℤ (Fintype.card_fin 2)).symm
  let φ : S →+* ℤ := (MvPolynomial.eval ![P, Q]).comp eqv.toRingHom
  have hφ := congrArg φ hsub; rw [map_prod, LucasSequence.map_lucasU] at hφ
  have he1 : eqv.toRingHom e1 = x₀ := MvPolynomial.esymmAlgEquiv_symm_apply ℤ _ 0
  have he2 : eqv.toRingHom e2 = x₁ := MvPolynomial.esymmAlgEquiv_symm_apply ℤ _ 1
  change ∏ d ∈ n.divisors, MvPolynomial.eval ![P, Q] (lucasDivGenPoly d) =
    LucasSequence.lucasU (MvPolynomial.eval ![P, Q] (eqv.toRingHom e1))
      (MvPolynomial.eval ![P, Q] (eqv.toRingHom e2)) n at hφ
  rw [he1, he2, ← divProd_def] at hφ; simpa [x₀, x₁] using hφ.symm

/-- Every never-zero integer Lucas sequence $U_{P,Q}$ is a divisor-product. -/
theorem isDivisorProd_lucasU {P Q : ℤ} (hU : IsNeverZero (LucasSequence.lucasU P Q)) :
    IsDivisorProd (LucasSequence.lucasU P Q) := isDivisorProd_iff.mpr ⟨hU, lucasU_eq_divProd P Q⟩

/-- Every never-zero integer Lucas sequence $U_{P,Q}$ is binomid at every level. -/
theorem isBinomidAtEveryLevel_lucasU {P Q : ℤ} (hU : IsNeverZero (LucasSequence.lucasU P Q)) :
    IsBinomidAtEveryLevel (LucasSequence.lucasU P Q) :=
  (isDivisorProd_lucasU hU).isBinomidAtEveryLevel

/-- The Fibonacci sequence $(F_n)$ is a divisor-product. -/
theorem isDivisorProd_fib : IsDivisorProd (fun n ↦ (Nat.fib n : ℤ)) := by
  obtain ⟨g, hg⟩ := lucasU_eq_divProd 1 (-1)
  exact isDivisorProd_iff.mpr
    ⟨isNeverZero_iff.mpr fun _ hn ↦ Int.natCast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne',
      g, fun n hn ↦ by rw [← LucasSequence.lucasU_one_neg_one_eq_fib n, hg n hn]⟩

/-- The Fibonacci sequence $(F_n)$ is binomid at every level. -/
theorem isBinomidAtEveryLevel_fib : IsBinomidAtEveryLevel (fun n ↦ (Nat.fib n : ℤ)) :=
  isDivisorProd_fib.isBinomidAtEveryLevel

/-! ### Multiplicative divisibility sequences and Euler totient -/

/-- A sequence $f : \mathbb{N} \to \mathbb{Z}$ is *multiplicative* if $f(1) = 1$ and
$f(ab) = f(a) f(b)$ for all coprime $a, b \ge 1$. -/
def IsMultiplicativeSeq (f : ℕ → ℤ) : Prop :=
  f 1 = 1 ∧ ∀ a b, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → f (a * b) = f a * f b
/-- Unfolding equality for `IsMultiplicativeSeq`. -/
theorem isMultiplicativeSeq_def (f : ℕ → ℤ) :
    IsMultiplicativeSeq f =
      (f 1 = 1 ∧ ∀ a b, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → f (a * b) = f a * f b) := by rfl
/-- Unfolding equivalence for `IsMultiplicativeSeq`. -/
@[simp, grind =]
theorem isMultiplicativeSeq_iff {f : ℕ → ℤ} :
    IsMultiplicativeSeq f ↔
      f 1 = 1 ∧ ∀ a b, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → f (a * b) = f a * f b := by rfl

private lemma divProd_prime_pow_succ (g : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divProd g (p ^ (k + 1)) = divProd g (p ^ k) * g (p ^ (k + 1)) := by
  rw [divProd_def, Nat.divisors_prime_pow hp, range_add_one, map_insert,
    Function.Embedding.coeFn_mk, ← Nat.divisors_prime_pow hp, prod_insert fun hmem ↦ by
      have := Nat.divisor_le hmem; have := lt_mul_of_one_lt_right (pow_pos hp.pos k) hp.one_lt
      rw [← pow_succ] at this; omega, ← divProd_def, mul_comm]

private lemma properDivProd_coprime_mul {g : ℕ → ℤ} {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hab : Nat.Coprime a b) (hnp : ∀ d, d ∣ a * b → d < a * b → ¬ IsPrimePow d → g d = 1) :
    ∏ d ∈ (a * b).properDivisors, g d = divProd g a * divProd g b := by
  have hfilt : ∀ m : ℕ, (∀ d ∈ m.divisors, ¬ IsPrimePow d → g d = 1) →
      divProd g m = ∏ d ∈ {d ∈ m.divisors | IsPrimePow d}, g d := fun m hm ↦ by
    rw [divProd_def, ← prod_filter_mul_prod_filter_not m.divisors IsPrimePow,
      prod_eq_one fun d hd ↦ hm d (mem_filter.mp hd).1 (mem_filter.mp hd).2, mul_one]
  have hunion : {d ∈ (a * b).properDivisors | IsPrimePow d} =
      {d ∈ a.divisors | IsPrimePow d} ∪ {d ∈ b.divisors | IsPrimePow d} := by
    ext d; simp only [mem_union, mem_filter, Nat.mem_properDivisors, Nat.mem_divisors]
    refine ⟨fun ⟨⟨hdab, _⟩, hpp⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
      rcases hp.dvd_mul.mp (dvd_trans (dvd_pow_self p (by omega)) hdab) with hpa | hpb
      · exact Or.inl ⟨⟨((hab.coprime_dvd_left hpa).pow_left k).dvd_of_dvd_mul_right hdab,
          by omega⟩, hpp⟩
      · exact Or.inr ⟨⟨((hab.symm.coprime_dvd_left hpb).pow_left k).dvd_of_dvd_mul_left hdab,
          by omega⟩, hpp⟩
    · rcases h with ⟨⟨hd, _⟩, hpp⟩ | ⟨⟨hd, _⟩, hpp⟩
      · exact ⟨⟨dvd_mul_of_dvd_left hd b,
          (Nat.le_of_dvd (by omega) hd).trans_lt (lt_mul_of_one_lt_right (by omega) hb)⟩, hpp⟩
      · exact ⟨⟨dvd_mul_of_dvd_right hd a,
          (Nat.le_of_dvd (by omega) hd).trans_lt (lt_mul_of_one_lt_left (by omega) ha)⟩, hpp⟩
  have hdisj : Disjoint {d ∈ a.divisors | IsPrimePow d} {d ∈ b.divisors | IsPrimePow d} :=
    disjoint_left.mpr fun d hda hdb ↦ (mem_filter.mp hda).2.ne_one (Nat.dvd_one.mp
      (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_divisors (mem_filter.mp hda).1)
        (Nat.dvd_of_mem_divisors (mem_filter.mp hdb).1)))
  rw [← prod_filter_mul_prod_filter_not (a * b).properDivisors IsPrimePow, prod_eq_one (fun d hd ↦
    have hm := Nat.mem_properDivisors.mp (mem_filter.mp hd).1
    hnp d hm.1 hm.2 (mem_filter.mp hd).2), mul_one, hunion, prod_union hdisj,
    ← hfilt a fun d hd ↦ hnp d (dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hd) b)
      (lt_of_le_of_lt (Nat.divisor_le hd) (lt_mul_of_one_lt_right (by omega) hb)),
    ← hfilt b fun d hd ↦ hnp d (dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors hd) a)
      (lt_of_le_of_lt (Nat.divisor_le hd) (lt_mul_of_one_lt_left (by omega) ha))]

private lemma divProd_coprime_mul {g : ℕ → ℤ}
    (hg_np : ∀ n, 1 ≤ n → ¬ IsPrimePow n → g n = 1) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) : divProd g (a * b) = divProd g a * divProd g b := by
  rcases eq_or_lt_of_le ha with rfl | ha1; · simp [hg_np 1 le_rfl not_isPrimePow_one]
  rcases eq_or_lt_of_le hb with rfl | hb1; · simp [hg_np 1 le_rfl not_isPrimePow_one]
  have hnot_pp : ¬ IsPrimePow (a * b) := fun hpp ↦ by
    obtain ⟨p, k, hp, _, hpk⟩ := (isPrimePow_nat_iff (a * b)).mp hpp
    have hpd : ∀ {x}, 1 < x → x ∣ p ^ k → p ∣ x := fun {x} hx hxd ↦ by
      have hm := (@Nat.minFac_prime x (by omega)).dvd_of_dvd_pow ((Nat.minFac_dvd x).trans hxd)
      rw [(hp.dvd_iff_eq (@Nat.minFac_prime x (by omega)).ne_one).mp hm]; exact Nat.minFac_dvd x
    exact hp.ne_one (Nat.dvd_one.mp (hab.gcd_eq_one ▸ Nat.dvd_gcd
      (hpd ha1 (hpk ▸ dvd_mul_right a b)) (hpd hb1 (hpk ▸ dvd_mul_left b a))))
  rw [divProd_def, ← Nat.cons_self_properDivisors (Nat.mul_ne_zero (by omega) (by omega)),
    prod_cons, hg_np (a * b) (Nat.mul_pos ha hb) hnot_pp, one_mul]
  exact properDivProd_coprime_mul ha1 hb1 hab fun d hd _ ↦
    hg_np d (Nat.pos_of_dvd_of_pos hd (Nat.mul_pos ha hb))

private lemma exists_coprime_mul_of_not_isPrimePow {n : ℕ} (hn : 1 < n) (hnpp : ¬ IsPrimePow n) :
    ∃ a b, 1 < a ∧ a < n ∧ 1 < b ∧ b < n ∧ Nat.Coprime a b ∧ a * b = n := by
  set p := n.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
  have hk : 0 < n.factorization p := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
  set a := p ^ n.factorization p; set b := n / a
  have hmul : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have ha1 : 1 < a := one_lt_pow₀ hp.one_lt (by omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hb1 : 1 < b := Nat.lt_of_le_of_ne hb0 fun h1 ↦
    hnpp (by rw [← hmul, ← h1, mul_one]; exact hp.isPrimePow.pow hk.ne')
  exact ⟨a, b, ha1, by nlinarith, hb1, by nlinarith,
    (Nat.coprime_ordCompl hp (by omega)).pow_left _, hmul⟩

/-- Explicit divisor-product formula for multiplicative divisibility sequences:
$g(p^m) = f(p^m) / f(p^{m-1})$ on prime powers $p^m > 1$ and $g(n) = 1$ otherwise. -/
theorem divProd_multiplicative_eq {f : ℕ → ℤ} (hmul : IsMultiplicativeSeq f)
    (hdiv : IsDivisible f) {n : ℕ} (hn : 1 ≤ n) :
    f n = divProd (fun d ↦ if IsPrimePow d then f d / f (d / d.minFac) else 1) n := by
  let g : ℕ → ℤ := fun d ↦ if IsPrimePow d then f d / f (d / d.minFac) else 1
  have hgnp : ∀ d, 1 ≤ d → ¬ IsPrimePow d → g d = 1 := fun d _ hd ↦ by simp [g, hd]
  induction n using Nat.strong_induction_on with | _ n ih
  rcases eq_or_lt_of_le hn with rfl | hn1; · rw [divProd_one]; simp [hmul.1, not_isPrimePow_one]
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp; clear hpp hk ih hn hn1
    induction k with
    | zero => rw [pow_zero, divProd_one]; simp [hmul.1, not_isPrimePow_one]
    | succ k ihk =>
      have hdvd := (isDivisible_iff.mp hdiv).2 _ _ (Nat.one_le_pow k p hp.pos)
        (Nat.one_le_pow (k + 1) p hp.pos) ⟨p, by rw [pow_succ]⟩
      rw [divProd_prime_pow_succ g hp k, ← ihk]
      simp only [g, hp.isPrimePow.pow (Nat.succ_ne_zero k), ↓reduceIte,
        hp.pow_minFac (Nat.succ_ne_zero k),
        show p ^ (k + 1) / p = p ^ k by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]]
      exact (Int.mul_ediv_cancel' hdvd).symm
  · obtain ⟨a, b, _, halt, _, hblt, hcop, rfl⟩ := exists_coprime_mul_of_not_isPrimePow hn1 hpp
    rw [hmul.2 a b (by omega) (by omega) hcop,
      divProd_coprime_mul hgnp (by omega) (by omega) hcop, ih a halt (by omega),
      ih b hblt (by omega)]

/-- Every multiplicative divisibility sequence is a divisor-product. -/
theorem isDivisorProd_of_multiplicative_isDivisible {f : ℕ → ℤ} (hmul : IsMultiplicativeSeq f)
    (hdiv : IsDivisible f) : IsDivisorProd f := isDivisorProd_iff.mpr
  ⟨(isDivisible_iff.mp hdiv).1, _, fun _ hn ↦ divProd_multiplicative_eq hmul hdiv hn⟩

/-- Euler's totient function $\varphi(n)$ is a divisor-product sequence. -/
theorem isDivisorProd_totient : IsDivisorProd (fun n ↦ (n.totient : ℤ)) :=
  isDivisorProd_of_multiplicative_isDivisible (isMultiplicativeSeq_iff.mpr
    ⟨by simp, fun _ _ _ _ hab ↦ by exact_mod_cast Nat.totient_mul hab⟩)
    (isDivisible_iff.mpr ⟨isNeverZero_iff.mpr fun _ hn ↦ Int.natCast_ne_zero.mpr
      (Nat.totient_pos.mpr (by omega)).ne',
      fun _ _ _ _ hkn ↦ Int.ofNat_dvd.mpr (Nat.totient_dvd_of_dvd hkn)⟩)

/-- Euler's totient function $\varphi(n)$ is binomid at every level. -/
theorem isBinomidAtEveryLevel_totient : IsBinomidAtEveryLevel (fun n ↦ (n.totient : ℤ)) :=
  isDivisorProd_totient.isBinomidAtEveryLevel

/-! ### Structural equivalences and separation examples -/

/-- Characterization of multiplicative divisor-products: when $f = \mathscr{P}(g)$ is
never-zero with $g(1) = 1$, $f$ is multiplicative iff $g(n) = 1$ for non-prime-powers
$n \ge 1$. -/
theorem isMultiplicativeSeq_divProd_iff {f g : ℕ → ℤ} (hg1 : g 1 = 1) (hf : IsNeverZero f)
    (hfg : ∀ n, 1 ≤ n → f n = divProd g n) :
    IsMultiplicativeSeq f ↔ ∀ n, 1 ≤ n → ¬ IsPrimePow n → g n = 1 := by
  constructor
  · intro hmul n hn hnpp; induction n using Nat.strong_induction_on with | _ n ih
    rcases eq_or_lt_of_le hn with rfl | hn1; · exact hg1
    obtain ⟨a, b, ha1, _, hb1, _, hcop, rfl⟩ := exists_coprime_mul_of_not_isPrimePow hn1 hnpp
    have hfn : f (a * b) = g (a * b) * (f a * f b) := by
      rw [hfg (a * b) hn, divProd_def, ← Nat.cons_self_properDivisors (by omega), prod_cons,
        properDivProd_coprime_mul ha1 hb1 hcop fun d hd hlt ↦
          ih d hlt (Nat.pos_of_dvd_of_pos hd (by omega)), ← hfg a (by omega), ← hfg b (by omega)]
    rw [hmul.2 a b (by omega) (by omega) hcop] at hfn
    exact mul_right_cancel₀ (mul_ne_zero (hf.ne_zero (by omega : 1 ≤ a))
      (hf.ne_zero (by omega : 1 ≤ b))) (by rw [← hfn, one_mul])
  · exact fun hnp ↦ isMultiplicativeSeq_iff.mpr ⟨by rw [hfg 1 le_rfl, divProd_one, hg1],
      fun a b ha hb hab ↦ by rw [hfg _ (Nat.mul_pos ha hb), hfg a ha, hfg b hb,
        divProd_coprime_mul hnp ha hb hab]⟩

/-- Characterization of homomorphic divisor-products: when $f = \mathscr{P}(g)$ is never-zero
with $g(1) = 1$, $f$ is totally multiplicative iff $g(n) = 1$ for non-prime-powers and
$g(p^k) = g(p)$ for all prime powers $p^k > 1$. -/
theorem isHomomorphic_divProd_iff {f g : ℕ → ℤ} (hg1 : g 1 = 1) (hf : IsNeverZero f)
    (hfg : ∀ n, 1 ≤ n → f n = divProd g n) :
    (∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n) ↔
      (∀ n, 1 ≤ n → ¬ IsPrimePow n → g n = 1) ∧
        ∀ p k, p.Prime → 1 ≤ k → g (p ^ k) = g p := by
  constructor
  · intro hhom
    refine ⟨(isMultiplicativeSeq_divProd_iff hg1 hf hfg).mp (isMultiplicativeSeq_iff.mpr
      ⟨by rw [hfg 1 le_rfl, divProd_one, hg1], fun a b ha hb _ ↦ hhom a b ha hb⟩),
      fun p k hp hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hpm : f (p ^ (m + 1)) = f (p ^ m) * f p :=
      pow_succ p m ▸ hhom (p ^ m) p (Nat.one_le_pow m p hp.pos) hp.one_le
    rw [hfg (p ^ (m + 1)) (Nat.one_le_pow (m + 1) p hp.pos), divProd_prime_pow_succ g hp m,
      ← hfg (p ^ m) (Nat.one_le_pow m p hp.pos), show f p = g p by
        rw [hfg p hp.one_le, divProd_def, hp.divisors, prod_pair hp.ne_one.symm, hg1, one_mul]]
      at hpm
    exact mul_left_cancel₀ (hf.ne_zero (Nat.one_le_pow m p hp.pos)) hpm
  · rintro ⟨hnp, hpk⟩
    have hmul : IsMultiplicativeSeq f := (isMultiplicativeSeq_divProd_iff hg1 hf hfg).mpr hnp
    have hfact : ∀ n, 1 ≤ n → f n = n.factorization.prod (fun p e ↦ g p ^ e) := fun n hn ↦ by
      induction n using Nat.strong_induction_on with | _ n ih
      rcases eq_or_lt_of_le hn with rfl | hn1; · simp [hmul.1]
      by_cases hpp : IsPrimePow n
      · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp; clear hpp hk ih hn hn1
        have hpk' : f (p ^ k) = g p ^ k := by
          induction k with | zero => simp [hmul.1] | succ k ihk =>
            rw [hfg (p ^ (k + 1)) (Nat.one_le_pow (k + 1) p hp.pos),
              divProd_prime_pow_succ g hp k, ← hfg (p ^ k) (Nat.one_le_pow k p hp.pos),
              ihk, hpk p (k + 1) hp (by omega), ← pow_succ]
        rw [hpk', hp.factorization_pow,
          Finsupp.prod_single_index (h := fun p e ↦ g p ^ e) (pow_zero (g p))]
      · obtain ⟨a, b, _, halt, _, hblt, hcop, rfl⟩ := exists_coprime_mul_of_not_isPrimePow hn1 hpp
        rw [hmul.2 a b (by omega) (by omega) hcop, ih a halt (by omega), ih b hblt (by omega),
          Nat.factorization_mul (by omega) (by omega),
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _)]
    exact fun m n hm hn ↦ by rw [hfact _ (Nat.mul_pos hm hn), hfact m hm, hfact n hn,
      Nat.factorization_mul (by omega) (by omega),
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _)]

/-- Characterization of GCD divisor-products: when $f = \mathscr{P}(g)$ is never-zero, $f$ is
a GCD sequence iff $g(m)$ and $g(n)$ are coprime whenever $m \nmid n$ and $n \nmid m$. -/
theorem isGCDSeq_divProd_iff {f g : ℕ → ℤ} (hf : IsNeverZero f)
    (hfg : ∀ n, 1 ≤ n → f n = divProd g n) :
    IsGCDSeq f ↔ ∀ m n, 1 ≤ m → 1 ≤ n → ¬ m ∣ n → ¬ n ∣ m → IsCoprime (g m) (g n) := by
  rw [isGCDSeq_iff_explicit]
  have hmul_sdiff : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v →
      f u = f (Nat.gcd u v) * ∏ x ∈ u.divisors \ v.divisors, g x := fun u v hu hv ↦ by
    have hd := divisors_gcd_eq (show u ≠ 0 by omega) (show v ≠ 0 by omega)
    rw [hfg u hu, divProd_def, ← prod_sdiff (hd ▸ inter_subset_left),
      show u.divisors \ (Nat.gcd u v).divisors = u.divisors \ v.divisors by
        ext x; simp only [mem_sdiff, hd, mem_inter]; tauto,
      ← divProd_def, ← hfg _ (Nat.gcd_pos_of_pos_left v (by omega)), mul_comm]
  have hdiff : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (Int.gcd (f m) (f n) = (f (Nat.gcd m n)).natAbs ↔
      IsCoprime (∏ x ∈ m.divisors \ n.divisors, g x)
        (∏ y ∈ n.divisors \ m.divisors, g y)) := fun m n hm hn ↦ by
    have hD0 : (f (Nat.gcd m n)).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (hf.ne_zero (Nat.gcd_pos_of_pos_left n (by omega)))
    rw [hmul_sdiff m n hm hn, hmul_sdiff n m hn hm, Nat.gcd_comm n m, Int.gcd_mul_left,
      Int.isCoprime_iff_gcd_eq_one]
    exact ⟨fun h ↦ mul_left_cancel₀ hD0 (by simpa only [mul_one] using h),
      fun h ↦ by rw [h, mul_one]⟩
  refine ⟨fun ⟨_, hgcd⟩ m n hm hn hmn hnm ↦ ?_, fun hcop ↦ ⟨hf, fun m n hm hn ↦ ?_⟩⟩
  · have hmem : ∀ u v : ℕ, 1 ≤ u → ¬ u ∣ v → u ∈ u.divisors \ v.divisors := fun u v hu huv ↦
      mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl u, by omega⟩,
        fun h ↦ huv (Nat.dvd_of_mem_divisors h)⟩
    exact (((hdiff m n hm hn).mp (hgcd m n hm hn)).of_isCoprime_of_dvd_left
      (dvd_prod_of_mem g (hmem m n hm hmn))).of_isCoprime_of_dvd_right
      (dvd_prod_of_mem g (hmem n m hn hnm))
  · refine (hdiff m n hm hn).mpr
      (IsCoprime.prod_left fun x hx ↦ IsCoprime.prod_right fun y hy ↦ ?_)
    rw [mem_sdiff, Nat.mem_divisors, Nat.mem_divisors] at hx hy
    exact hcop x y (Nat.pos_of_dvd_of_pos hx.1.1 (by omega))
      (Nat.pos_of_dvd_of_pos hy.1.1 (by omega))
      (fun h ↦ hx.2 ⟨dvd_trans h hy.1.1, by omega⟩) (fun h ↦ hy.2 ⟨dvd_trans h hx.1.1, by omega⟩)

/-- The triangular sequence $T(n) = n(n + 1)/2$ is not divisible ($T(2) = 3 \nmid 10 = T(4)$). -/
theorem not_isDivisible_triangularSeq : ¬ IsDivisible (fun n : ℕ ↦ (n * (n + 1) / 2 : ℤ)) :=
  fun h ↦ absurd ((isDivisible_iff.mp h).2 2 4 (by omega) (by omega) ⟨2, by omega⟩) (by decide)

/-- The triangular sequence $T(n) = n(n + 1)/2$ is not a divisor-product. -/
theorem not_isDivisorProd_triangularSeq : ¬ IsDivisorProd (fun n : ℕ ↦ (n * (n + 1) / 2 : ℤ)) :=
  fun h ↦ not_isDivisible_triangularSeq h.isDivisible

/-- The almost-constant sequence $w = (1, c, c, c, \dots)$. -/
def almostConstSeq (c : ℤ) (n : ℕ) : ℤ := if n = 1 then 1 else c
/-- Unfolding equality for `almostConstSeq`. -/
theorem almostConstSeq_def (c : ℤ) (n : ℕ) :
    almostConstSeq c n = if n = 1 then 1 else c := by rfl
/-- Evaluation lemma for `almostConstSeq`. -/
@[simp, grind =]
theorem almostConstSeq_apply (c : ℤ) (n : ℕ) :
    almostConstSeq c n = if n = 1 then 1 else c := by rfl

/-- For any $c \ne 0$, the almost-constant sequence $w = (1, c, c, \dots)$ is a divisor-chain. -/
theorem isDivisorChain_almostConst {c : ℤ} (hc : c ≠ 0) : IsDivisorChain (almostConstSeq c) :=
  isDivisorChain_iff.mpr ⟨isNeverZero_iff.mpr fun n _ ↦ by
    simp only [almostConstSeq_apply]; split_ifs <;> simp [hc], fun n _ ↦ by
    simp only [almostConstSeq_apply, show n + 1 ≠ 1 by omega, ↓reduceIte]; split_ifs <;> simp⟩

/-- For $c > 1$, the sequence $w = (1, c, c, c, \dots)$ is not a divisor-product, since
$w_2 w_3 = c^2 \nmid c = w_1 w_6$. -/
theorem not_isDivisorProd_almostConst {c : ℤ} (hc : 1 < c) :
    ¬ IsDivisorProd (almostConstSeq c) := by
  intro h; have hdvd := h.dvd_mul_gcd (m := 2) (n := 3) (by omega) (by omega)
  suffices hcc : c * c ∣ c by have := Int.le_of_dvd (by omega) hcc; nlinarith
  simpa [show Nat.gcd 2 3 = 1 by decide, almostConstSeq_apply] using hdvd

/-- The sequence $h(n) = 1$ if $n \in \{1, 5, 7\}$ and $c$ otherwise. -/
def exH (c : ℤ) (n : ℕ) : ℤ := if n = 1 ∨ n = 5 ∨ n = 7 then 1 else c
/-- Unfolding equality for `exH`. -/
theorem exH_def (c : ℤ) (n : ℕ) : exH c n = if n = 1 ∨ n = 5 ∨ n = 7 then 1 else c := by rfl
/-- Evaluation lemma for `exH`. -/
@[simp, grind =]
theorem exH_apply (c : ℤ) (n : ℕ) : exH c n = if n = 1 ∨ n = 5 ∨ n = 7 then 1 else c := by rfl

/-- For any $c \ne 0$, the sequence `exH c` is divisible. -/
theorem isDivisible_exH {c : ℤ} (hc : c ≠ 0) : IsDivisible (exH c) := by
  refine isDivisible_iff.mpr ⟨isNeverZero_iff.mpr fun n _ ↦ by
    simp only [exH_apply]; split_ifs <;> simp [hc], fun k n _ _ hkn ↦ ?_⟩
  simp only [exH_apply]; split_ifs with hk <;> try simp
  rename_i hn; exfalso; rcases hn with rfl | rfl | rfl
  · exact hk (Or.inl (Nat.dvd_one.mp hkn))
  · rcases (Nat.dvd_prime Nat.prime_five).mp hkn with rfl | rfl <;> tauto
  · rcases (Nat.dvd_prime Nat.prime_seven).mp hkn with rfl | rfl <;> tauto

/-- For $c > 1$, the divisible sequence `exH c` is not binomid, since $h_1 h_2 h_3 = c^2$ does
not divide $h_5 h_6 h_7 = c$. -/
theorem not_isBinomid_exH {c : ℤ} (hc : 1 < c) : ¬ IsBinomid (exH c) := by
  intro hbin; have hdvd := (isBinomid_iff_dvd.mp hbin).2 4 3 (by omega) (by omega)
  suffices hcc : c * c ∣ c by have := Int.le_of_dvd (by omega) hcc; nlinarith
  simpa [show Icc 1 3 = {1, 2, 3} by decide, exH_apply] using hdvd

end Papers.arxiv_2302_02243
