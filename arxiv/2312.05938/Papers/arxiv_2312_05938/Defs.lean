module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K Vishnu Namboothiri, Vinod Sivadasan, "A
   reciprocity theorem for the Cohen-Ramanujan sums and its application to Cohen-Ramanujan
   expansions in the second variable", arXiv:2312.05938, https://arxiv.org/abs/2312.05938.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Definitions, Radical Decomposition, Series Predicates, and Hardy–Wright Inversion

This module sets up the shared definitions, arithmetic radical/star-part decomposition API,
series-expansion predicates, and absolute Hardy–Wright Möbius inversion needed for
`arXiv:2312.05938` (*A reciprocity theorem for the Cohen-Ramanujan sums and its application to
Cohen-Ramanujan expansions in the second variable* by K Vishnu Namboothiri and Vinod Sivadasan).

## Main declarations

- `core`, `starPart`: the squarefree radical $\overline{n}$ (`UniqueFactorizationMonoid.radical n`)
  and quotient $n^* = n / \overline{n}$, together with positivity, factorization, coprimality, and
  power-characterization lemmas (`core_mul_starPart`, `starPart_eq_one_iff`,
  `eq_core_pow_iff`).
- `xiIndicator`, `divIndicator`, `xiPow`: the paper's divisor weight $\xi_d(k) = d\,\mathbf{1}_{d
  \mid k}$, the unit divisibility indicator $\mathbf{1}_{d \mid k}$, and the $s$-power divisor
  indicator $\xi_d^{(s)}(n) = d^s\,\mathbf{1}_{d^s \mid n}$.
- `HasDoubleAbsConv`, `HasDoubleProductSummable`, `HasCRSeries`, `HasCRPrimeSeriesLiteral`,
  `HasCRPrimeSeries`: predicates for double absolute convergence, $CR$-series expansions, and the
  literal and repaired $CR'$-series expansions in the second variable.
- `hardy_wright_inversion_forward`, `hardy_wright_inversion_backward`: both directions of
  Hardy–Wright's infinite Möbius inversion formula under double absolute summability.

## Source correspondence (`main.tex`)

- Section 1–2 (`main.tex:86-127`): `core`, `starPart`, `xiIndicator`, `xiPow`,
  `hardy_wright_inversion_forward`, `hardy_wright_inversion_backward`.
- Section 3 (`main.tex:203-284`): `HasDoubleAbsConv`, `HasCRSeries`, `HasCRPrimeSeriesLiteral`,
  `HasCRPrimeSeries`.
-/

public section

namespace Papers.arxiv_2312_05938

open PaperLib
open scoped ArithmeticFunction.Moebius

/-! ### Core (Squarefree Radical) and Star Part -/

section CoreAndStar

/-- The core $\overline{n}$ of a natural number $n$, defined as its squarefree radical
`UniqueFactorizationMonoid.radical n` (the largest squarefree divisor of $n$ for $n \ge 1$, and $1$
for $n = 0$). -/
@[expose] noncomputable def core (n : ℕ) : ℕ :=
  UniqueFactorizationMonoid.radical n

/-- Definitional expansion of `core`. -/
theorem core_def (n : ℕ) : core n = UniqueFactorizationMonoid.radical n :=
  rfl

/-- Unfolding lemma for `core` in terms of `Nat.primeFactors`. -/
theorem core_eq_prod_primeFactors (n : ℕ) : core n = ∏ p ∈ n.primeFactors, p :=
  Nat.radical_eq_prod_primeFactors

/-- At $n = 0$, `core 0 = 1`. -/
@[simp]
theorem core_zero : core 0 = 1 :=
  UniqueFactorizationMonoid.radical_zero

/-- At $n = 1$, `core 1 = 1`. -/
@[simp]
theorem core_one : core 1 = 1 :=
  UniqueFactorizationMonoid.radical_one

/-- Positivity of `core n` for every $n \in \mathbb{N}$. -/
theorem core_pos (n : ℕ) : 0 < core n :=
  Nat.radical_pos n

/-- Nonvanishing of `core n` for every $n \in \mathbb{N}$. -/
theorem core_ne_zero (n : ℕ) : core n ≠ 0 :=
  (core_pos n).ne'

/-- For every $n \in \mathbb{N}$, `core n` is squarefree. -/
theorem squarefree_core (n : ℕ) : Squarefree (core n) :=
  UniqueFactorizationMonoid.squarefree_radical (a := n)

/-- For every $n \in \mathbb{N}$, `core n` divides $n$. -/
theorem core_dvd (n : ℕ) : core n ∣ n :=
  UniqueFactorizationMonoid.radical_dvd_self

/-- For $1 \le s$, `core (n ^ s) = core n`. -/
@[simp]
theorem core_pow (n : ℕ) {s : ℕ} (hs : 1 ≤ s) : core (n ^ s) = core n :=
  UniqueFactorizationMonoid.radical_pow n (by omega)

/-- Idempotence of `core`. -/
@[simp]
theorem core_core (n : ℕ) : core (core n) = core n :=
  UniqueFactorizationMonoid.radical_radical (a := n)

/-- For a squarefree integer $n$, `core n = n`. -/
theorem core_eq_self_of_squarefree {n : ℕ} (hn : Squarefree n) : core n = n := by
  rw [core_def, Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree hn]

/-- For any $n \in \mathbb{N}$, `core n = n` if and only if $n$ is squarefree. -/
theorem core_eq_self_iff (n : ℕ) : core n = n ↔ Squarefree n :=
  ⟨fun h ↦ h ▸ squarefree_core n, fun h ↦ core_eq_self_of_squarefree h⟩

/-- Prime factors of `core n` coincide with those of $n$. -/
theorem primeFactors_core (n : ℕ) : (core n).primeFactors = n.primeFactors :=
  Nat.primeFactors_radical n

/-- For any prime $p$ and $n \ge 1$, $p \mid \overline{n}$ if and only if $p \mid n$. -/
theorem prime_dvd_core_iff {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) : p ∣ core n ↔ p ∣ n :=
  UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hp (by omega)

/-- For squarefree $d$ and $n \ge 1$, $d \mid \overline{n}$ if and only if $d \mid n$. -/
theorem dvd_core_iff_of_squarefree {d n : ℕ} (hd : Squarefree d) (hn : 1 ≤ n) :
    d ∣ core n ↔ d ∣ n := by
  have h1 : core d ∣ core n ↔ core d ∣ n := by
    rw [core_def, Nat.radical_dvd_iff (core_ne_zero n), primeFactors_core,
      ← Nat.radical_dvd_iff (by omega : n ≠ 0)]
  simpa only [core_eq_self_of_squarefree hd] using h1

/-- Coprime multiplicativity of `core`. -/
theorem core_mul_of_coprime {m n : ℕ} (hmn : Nat.Coprime m n) :
    core (m * n) = core m * core n := by
  have hrel : IsRelPrime m n := fun z hzm hzn ↦
    Nat.isUnit_iff.mpr (Nat.dvd_one.mp (hmn.gcd_eq_one ▸ Nat.dvd_gcd hzm hzn))
  exact UniqueFactorizationMonoid.radical_mul hrel

/-- The star part $n^* = n / \overline{n}$ of a natural number $n$. -/
@[expose] noncomputable def starPart (n : ℕ) : ℕ :=
  n / core n

/-- Definitional expansion of `starPart`. -/
theorem starPart_def (n : ℕ) : starPart n = n / core n :=
  rfl

/-- At $n = 0$, `starPart 0 = 0`. -/
@[simp]
theorem starPart_zero : starPart 0 = 0 := by
  simp [starPart_def]

/-- At $n = 1$, `starPart 1 = 1`. -/
@[simp]
theorem starPart_one : starPart 1 = 1 := by
  simp [starPart_def]

/-- Canonical factorization `core n * starPart n = n`. -/
@[simp]
theorem core_mul_starPart (n : ℕ) : core n * starPart n = n := by
  rw [starPart_def]
  exact Nat.mul_div_cancel' (core_dvd n)

/-- Commuted factorization `starPart n * core n = n`. -/
theorem starPart_mul_core (n : ℕ) : starPart n * core n = n := by
  rw [mul_comm, core_mul_starPart]

/-- For $1 \le n$, `1 ≤ starPart n`. -/
theorem starPart_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ starPart n := by
  by_contra hlt
  have h0 : starPart n = 0 := by omega
  have hmul := core_mul_starPart n
  rw [h0, mul_zero] at hmul
  omega

/-- Nonvanishing of `starPart n` for $1 \le n$. -/
theorem starPart_ne_zero {n : ℕ} (hn : 1 ≤ n) : starPart n ≠ 0 :=
  Nat.ne_of_gt (starPart_pos hn)

/-- `starPart n` divides $n$. -/
theorem starPart_dvd (n : ℕ) : starPart n ∣ n :=
  ⟨core n, (starPart_mul_core n).symm⟩

/-- For $1 \le n$, `starPart n = 1` if and only if $n$ is squarefree. -/
theorem starPart_eq_one_iff {n : ℕ} (hn : 1 ≤ n) : starPart n = 1 ↔ Squarefree n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := core_mul_starPart n
    rw [h, mul_one] at hmul
    exact hmul ▸ squarefree_core n
  · have hmul := core_mul_starPart n
    rw [core_eq_self_of_squarefree h] at hmul
    exact Nat.mul_left_cancel (by omega : 0 < n) (hmul.trans (mul_one n).symm)

/-- For squarefree $n$, `starPart n = 1`. -/
theorem starPart_of_squarefree {n : ℕ} (hn : Squarefree n) : starPart n = 1 :=
  (starPart_eq_one_iff (Nat.pos_of_ne_zero hn.ne_zero)).mpr hn

/-- For prime $p$ and $1 \le r$, `core (p ^ r) = p`. -/
theorem core_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) : core (p ^ r) = p := by
  rw [core_pow p hr, core_def, UniqueFactorizationMonoid.radical_of_prime hp.prime, normalize_eq]

/-- For prime $p$ and $1 \le r$, `starPart (p ^ r) = p ^ (r - 1)`. -/
theorem starPart_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    starPart (p ^ r) = p ^ (r - 1) := by
  have hmul := core_mul_starPart (p ^ r)
  rw [core_prime_pow hp hr] at hmul
  have hpow : p * p ^ (r - 1) = p ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  exact Nat.mul_left_cancel hp.pos (hmul.trans hpow.symm)

/-- Coprime multiplicativity of `starPart`. -/
theorem starPart_mul_of_coprime {m n : ℕ} (hmn : Nat.Coprime m n) :
    starPart (m * n) = starPart m * starPart n := by
  have h1 := core_mul_starPart (m * n)
  have h2 : (core m * core n) * (starPart m * starPart n) = m * n := by
    calc
      (core m * core n) * (starPart m * starPart n)
        = (core m * starPart m) * (core n * starPart n) := by ring
      _ = m * n := by rw [core_mul_starPart, core_mul_starPart]
  rw [core_mul_of_coprime hmn] at h1
  exact Nat.mul_left_cancel (mul_pos (core_pos m) (core_pos n)) (h1.trans h2.symm)

/-- For $1 \le n$ and prime $p$, the $p$-adic valuation of `starPart n` is `n.factorization p - 1`.
-/
theorem factorization_starPart {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    (starPart n).factorization p = n.factorization p - 1 := by
  have hmul := core_mul_starPart n
  have hfac := congrArg (fun x ↦ x.factorization p) hmul
  rw [Nat.factorization_mul (core_ne_zero n) (starPart_ne_zero hn), Finsupp.add_apply] at hfac
  by_cases hpdvd : p ∣ n
  · have hcp : p ∣ core n := (prime_dvd_core_iff hp hn).mpr hpdvd
    have hcore_le : (core n).factorization p ≤ 1 :=
      (squarefree_core n).natFactorization_le_one p
    have hcore_pos : 1 ≤ (core n).factorization p :=
      (hp.dvd_iff_one_le_factorization (core_ne_zero n)).mp hcp
    have hcore_eq : (core n).factorization p = 1 := le_antisymm hcore_le hcore_pos
    omega
  · have hnot : ¬ p ∣ starPart n := fun h ↦ hpdvd (h.trans (starPart_dvd n))
    rw [Nat.factorization_eq_zero_of_not_dvd hnot, Nat.factorization_eq_zero_of_not_dvd hpdvd]

/-- Characterization of $k = (\overline{k})^s$ for $1 \le s$: $k = (\overline{k})^s$ if and only
if $k = r^s$ for some squarefree $r \ge 1$. -/
theorem eq_core_pow_iff {s k : ℕ} (hs : 1 ≤ s) :
    k = core k ^ s ↔ ∃ r : ℕ, 1 ≤ r ∧ Squarefree r ∧ k = r ^ s := by
  refine ⟨fun h ↦ ⟨core k, core_pos k, squarefree_core k, h⟩, ?_⟩
  rintro ⟨r, _, hsq, rfl⟩
  rw [core_pow r hs, core_eq_self_of_squarefree hsq]

/-- On an $s$-th power $m^s$ with $1 \le s$, $m^s = (\overline{m^s})^s$ if and only if $m$ is
squarefree. -/
theorem pow_eq_core_pow_iff {s m : ℕ} (hs : 1 ≤ s) :
    m ^ s = core (m ^ s) ^ s ↔ Squarefree m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [zero_pow (by omega : s ≠ 0), not_squarefree_zero]
  · rw [core_pow m hs]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [core_eq_self_of_squarefree h]⟩
    have hinj : core m = m := Nat.pow_left_injective (by omega) h.symm
    exact (core_eq_self_iff m).mp hinj

end CoreAndStar

/-! ### Divisor Indicators and Series Predicates -/

section IndicatorsAndSeries

/-- The divisor weight $\xi_d(k)$ from the source paper (`main.tex:88`): equals $d$ if $d \mid k$
and $0$ otherwise. -/
@[expose] noncomputable def xiIndicator (d k : ℕ) : ℂ :=
  if d ∣ k then (d : ℂ) else 0

/-- Definitional expansion of `xiIndicator`. -/
theorem xiIndicator_def (d k : ℕ) :
    xiIndicator d k = if d ∣ k then (d : ℂ) else 0 :=
  rfl

/-- Evaluation of `xiIndicator` at `d, k : ℕ`. -/
@[simp, grind =]
theorem xiIndicator_apply (d k : ℕ) :
    xiIndicator d k = if d ∣ k then (d : ℂ) else 0 :=
  rfl

/-- The unit divisibility indicator $\mathbf{1}_{d \mid k}$: equals $1$ if $d \mid k$ and $0$
otherwise. Used in the repaired $CR'$-series expansion. -/
@[expose] noncomputable def divIndicator (d k : ℕ) : ℂ :=
  if d ∣ k then 1 else 0

/-- Definitional expansion of `divIndicator`. -/
theorem divIndicator_def (d k : ℕ) :
    divIndicator d k = if d ∣ k then 1 else 0 :=
  rfl

/-- Evaluation of `divIndicator` at `d, k : ℕ`. -/
@[simp, grind =]
theorem divIndicator_apply (d k : ℕ) :
    divIndicator d k = if d ∣ k then 1 else 0 :=
  rfl

/-- The $s$-power divisor weight $\xi_d^{(s)}(n)$ (`main.tex:322`): equals $d^s$ if $d^s \mid n$
and $0$ otherwise. -/
@[expose] noncomputable def xiPow (s d n : ℕ) : ℂ :=
  if d ^ s ∣ n then ((d ^ s : ℕ) : ℂ) else 0

/-- Definitional expansion of `xiPow`. -/
theorem xiPow_def (s d n : ℕ) :
    xiPow s d n = if d ^ s ∣ n then ((d ^ s : ℕ) : ℂ) else 0 :=
  rfl

/-- Evaluation of `xiPow` at `s, d, n : ℕ`. -/
@[simp, grind =]
theorem xiPow_apply (s d n : ℕ) :
    xiPow s d n = if d ^ s ∣ n then ((d ^ s : ℕ) : ℂ) else 0 :=
  rfl

/-- Double absolute convergence condition $\sum_{k=1}^\infty \sum_{n=1}^\infty |g(nk)| < \infty$
used in Hardy–Wright infinite Möbius inversion. -/
@[expose] def HasDoubleProductSummable (g : ℕ → ℂ) : Prop :=
  Summable (fun p : ℕ × ℕ ↦ ‖g ((p.1 + 1) * (p.2 + 1))‖)

/-- Definitional expansion of `HasDoubleProductSummable`. -/
theorem hasDoubleProductSummable_def (g : ℕ → ℂ) :
    HasDoubleProductSummable g =
      Summable (fun p : ℕ × ℕ ↦ ‖g ((p.1 + 1) * (p.2 + 1))‖) :=
  rfl

/-- Characterization of `HasDoubleProductSummable`. -/
@[simp, grind =]
theorem hasDoubleProductSummable_iff (g : ℕ → ℂ) :
    HasDoubleProductSummable g ↔
      Summable (fun p : ℕ × ℕ ↦ ‖g ((p.1 + 1) * (p.2 + 1))‖) :=
  Iff.rfl

/-- Double absolute convergence condition $\sum_{k=1}^\infty \sum_{n=1}^\infty |a(n^s k^s)| <
\infty$ on $s$-th powers. -/
@[expose] def HasDoubleAbsConv (s : ℕ) (a : ℕ → ℂ) : Prop :=
  Summable (fun p : ℕ × ℕ ↦ ‖a ((p.1 + 1) ^ s * (p.2 + 1) ^ s)‖)

/-- Definitional expansion of `HasDoubleAbsConv`. -/
theorem hasDoubleAbsConv_def (s : ℕ) (a : ℕ → ℂ) :
    HasDoubleAbsConv s a =
      Summable (fun p : ℕ × ℕ ↦ ‖a ((p.1 + 1) ^ s * (p.2 + 1) ^ s)‖) :=
  rfl

/-- Equivalence between `HasDoubleAbsConv s a` and
`HasDoubleProductSummable (fun k ↦ a (k ^ s))`. -/
@[simp, grind =]
theorem hasDoubleAbsConv_iff (s : ℕ) (a : ℕ → ℂ) :
    HasDoubleAbsConv s a ↔ HasDoubleProductSummable (fun k ↦ a (k ^ s)) := by
  simp only [hasDoubleAbsConv_def, hasDoubleProductSummable_def, mul_pow]

/-- Predicate expressing that $f$ admits an absolutely convergent Cohen–Ramanujan expansion in the
first variable, $f(n) = \sum_{k=1}^\infty a(k) c_k^{(s)}(n^s)$ for all $n \ge 1$, with $a(k) = 0$
whenever $k \ge 1$ is not squarefree. -/
@[expose] def HasCRSeries (s : ℕ) (f a : ℕ → ℂ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → ¬ Squarefree k → a k = 0) ∧
    ∀ n : ℕ, 1 ≤ n →
      Summable (fun k : ℕ ↦
        ‖a (k + 1) * Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ)‖) ∧
        f n = ∑' k : ℕ, a (k + 1) * Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ)

/-- Definitional expansion of `HasCRSeries`. -/
theorem hasCRSeries_def (s : ℕ) (f a : ℕ → ℂ) :
    HasCRSeries s f a =
      ((∀ k : ℕ, 1 ≤ k → ¬ Squarefree k → a k = 0) ∧
        ∀ n : ℕ, 1 ≤ n →
          Summable (fun k : ℕ ↦
            ‖a (k + 1) * Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ)‖) ∧
            f n = ∑' k : ℕ, a (k + 1) * Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ)) :=
  rfl

/-- Characterization of `HasCRSeries`. -/
@[simp, grind =]
theorem hasCRSeries_iff (s : ℕ) (f a : ℕ → ℂ) :
    HasCRSeries s f a ↔
      ((∀ k : ℕ, 1 ≤ k → ¬ Squarefree k → a k = 0) ∧
        ∀ n : ℕ, 1 ≤ n →
          Summable (fun k : ℕ ↦
            ‖a (k + 1) * Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ)‖) ∧
            f n = ∑' k : ℕ, a (k + 1) *
              Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ)) :=
  Iff.rfl

/-- Literal source predicate (`main.tex:283`) for a $CR'$-series expansion in the second variable
using `xiIndicator (starPart n) (k + 1)` (which inserts an erroneous extra factor of $n^*$ when
$n$ is not squarefree). -/
@[expose] def HasCRPrimeSeriesLiteral (s : ℕ) (f b : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Summable (fun k : ℕ ↦
      ‖xiIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
        Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)‖) ∧
      f n = (ArithmeticFunction.moebius (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
        ∑' k : ℕ, xiIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
          Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)

/-- Definitional expansion of `HasCRPrimeSeriesLiteral`. -/
theorem hasCRPrimeSeriesLiteral_def (s : ℕ) (f b : ℕ → ℂ) :
    HasCRPrimeSeriesLiteral s f b =
      (∀ n : ℕ, 1 ≤ n →
        Summable (fun k : ℕ ↦
          ‖xiIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
            Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)‖) ∧
          f n = (ArithmeticFunction.moebius (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
            ∑' k : ℕ, xiIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
              Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)) :=
  rfl

/-- Characterization of `HasCRPrimeSeriesLiteral`. -/
@[simp, grind =]
theorem hasCRPrimeSeriesLiteral_iff (s : ℕ) (f b : ℕ → ℂ) :
    HasCRPrimeSeriesLiteral s f b ↔
      (∀ n : ℕ, 1 ≤ n →
        Summable (fun k : ℕ ↦
          ‖xiIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
            Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)‖) ∧
          f n = (ArithmeticFunction.moebius (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
            ∑' k : ℕ, xiIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
              Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)) :=
  Iff.rfl

/-- Repaired predicate for a $CR'$-series expansion in the second variable using the unit
divisibility indicator `divIndicator (starPart n) (k + 1)`. -/
@[expose] def HasCRPrimeSeries (s : ℕ) (f b : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Summable (fun k : ℕ ↦
      ‖divIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
        Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)‖) ∧
      f n = (ArithmeticFunction.moebius (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
        ∑' k : ℕ, divIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
          Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)

/-- Definitional expansion of `HasCRPrimeSeries`. -/
theorem hasCRPrimeSeries_def (s : ℕ) (f b : ℕ → ℂ) :
    HasCRPrimeSeries s f b =
      (∀ n : ℕ, 1 ≤ n →
        Summable (fun k : ℕ ↦
          ‖divIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
            Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)‖) ∧
          f n = (ArithmeticFunction.moebius (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
            ∑' k : ℕ, divIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
              Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)) :=
  rfl

/-- Characterization of `HasCRPrimeSeries`. -/
@[simp, grind =]
theorem hasCRPrimeSeries_iff (s : ℕ) (f b : ℕ → ℂ) :
    HasCRPrimeSeries s f b ↔
      (∀ n : ℕ, 1 ≤ n →
        Summable (fun k : ℕ ↦
          ‖divIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
            Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)‖) ∧
          f n = (ArithmeticFunction.moebius (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
            ∑' k : ℕ, divIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
              Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)) :=
  Iff.rfl

end IndicatorsAndSeries

/-! ### Hardy–Wright Infinite Möbius Inversion (Theorem 270) -/

section HardyWright

private lemma abs_moebius_le_one_real (m : ℕ) : |(μ m : ℝ)| ≤ 1 := by
  have h : |μ m| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast h

private lemma summable_norm_mul_right {g : ℕ → ℂ} (hg : HasDoubleProductSummable g)
    {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun p : ℕ × ℕ ↦ ‖g ((p.1 + 1) * (p.2 + 1) * k)‖) := by
  let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, (p.2 + 1) * k - 1)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    have hge1 : 1 ≤ (b₁ + 1) * k := Nat.mul_pos (by omega) hk
    have hge2 : 1 ≤ (b₂ + 1) * k := Nat.mul_pos (by omega) hk
    have hb : (b₁ + 1) * k = (b₂ + 1) * k := by omega
    have hb' := Nat.eq_of_mul_eq_mul_right hk hb
    exact Prod.ext h.1 (by omega)
  have hcomp := (hasDoubleProductSummable_iff g |>.mp hg).comp_injective hφ_inj
  refine hcomp.congr fun p ↦ ?_
  dsimp only [Function.comp_def, φ]
  have hge : 1 ≤ (p.2 + 1) * k := Nat.mul_pos (by omega) hk
  rw [Nat.sub_add_cancel hge, mul_assoc]

private lemma summable_norm_moebius_mul {g : ℕ → ℂ} (hg : HasDoubleProductSummable g)
    {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun p : ℕ × ℕ ↦ ‖(μ (p.1 + 1) : ℂ) * g ((p.1 + 1) * (p.2 + 1) * k)‖) := by
  refine (summable_norm_mul_right hg hk).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [norm_mul, Complex.norm_intCast]
  calc
    |(μ (p.1 + 1) : ℝ)| * ‖g ((p.1 + 1) * (p.2 + 1) * k)‖
      ≤ 1 * ‖g ((p.1 + 1) * (p.2 + 1) * k)‖ :=
        mul_le_mul_of_nonneg_right (abs_moebius_le_one_real _) (norm_nonneg _)
    _ = ‖g ((p.1 + 1) * (p.2 + 1) * k)‖ := one_mul _

private lemma tsum_moebius_mul_prod_eq {g : ℕ → ℂ} (hg : HasDoubleProductSummable g)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑' p : ℕ × ℕ, (μ (p.1 + 1) : ℂ) * g ((p.1 + 1) * (p.2 + 1) * k) = g k := by
  have hsum : Summable (fun p : ℕ × ℕ ↦ (μ (p.1 + 1) : ℂ) * g ((p.1 + 1) * (p.2 + 1) * k)) :=
    (summable_norm_moebius_mul hg hk).of_norm
  let fiberMap : ℕ × ℕ → ℕ := fun p ↦ (p.1 + 1) * (p.2 + 1)
  have hfib := (hsum.hasSum.tsum_fiberwise fiberMap).tsum_eq
  rw [← hfib]
  have hterm : ∀ d : ℕ,
      (∑' b : fiberMap ⁻¹' {d}, (μ (b.1.1 + 1) : ℂ) * g ((b.1.1 + 1) * (b.1.2 + 1) * k)) =
        if d = 1 then g k else 0 := by
    intro d
    rcases eq_or_ne d 0 with rfl | hd0
    · have hempty : IsEmpty (fiberMap ⁻¹' {0}) := ⟨fun ⟨p, hp⟩ ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, fiberMap] at hp
        have hpos : 0 < (p.1 + 1) * (p.2 + 1) := mul_pos (by omega) (by omega)
        omega⟩
      simp
    · let e : (d.divisorsAntidiagonal : Type _) ≃ (fiberMap ⁻¹' {d}) :=
        { toFun := fun x ↦ ⟨(x.1.1 - 1, x.1.2 - 1), by
            have hx := Nat.mem_divisorsAntidiagonal.mp x.2
            have hx1 : x.1.1 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal x.2).1
            have hx2 : x.1.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal x.2).2
            simp only [Set.mem_preimage, Set.mem_singleton_iff, fiberMap]
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hx1),
              Nat.sub_add_cancel (Nat.pos_of_ne_zero hx2), hx.1]⟩
          invFun := fun b ↦ ⟨(b.1.1 + 1, b.1.2 + 1), by
            have hb : (b.1.1 + 1) * (b.1.2 + 1) = d := b.2
            exact Nat.mem_divisorsAntidiagonal.mpr ⟨hb, hd0⟩⟩
          left_inv := fun x ↦ by
            have hx1 : x.1.1 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal x.2).1
            have hx2 : x.1.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal x.2).2
            ext <;> simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hx1),
              Nat.sub_add_cancel (Nat.pos_of_ne_zero hx2)]
          right_inv := fun b ↦ by
            ext <;> simp }
      rw [← Equiv.tsum_eq e, tsum_fintype]
      have hsum_eq :
          (∑ x : d.divisorsAntidiagonal,
            (μ ((e x).1.1 + 1) : ℂ) * g (((e x).1.1 + 1) * ((e x).1.2 + 1) * k)) =
          (∑ x ∈ d.divisorsAntidiagonal, (μ x.1 : ℂ) * g (d * k)) := by
        rw [Finset.univ_eq_attach]
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
          (Finset.sum_attach d.divisorsAntidiagonal fun x ↦ (μ x.1 : ℂ) * g (d * k))
        have hx1 : x.1.1 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal x.2).1
        have hx2 : x.1.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal x.2).2
        have hxd : x.1.1 * x.1.2 = d := (Nat.mem_divisorsAntidiagonal.mp x.2).1
        dsimp only [e, Equiv.coe_fn_mk]
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hx1),
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hx2), hxd]
      rw [hsum_eq, ← Finset.sum_mul, Nat.sum_divisorsAntidiagonal (f := fun a _ ↦ (μ a : ℂ))]
      have hmu : (∑ a ∈ d.divisors, (μ a : ℂ)) = if d = 1 then 1 else 0 := by
        have h1 : (∑ a ∈ d.divisors, μ a : ℤ) = (1 : ArithmeticFunction ℤ) d := by
          rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
        have h2 := congrArg (Int.cast : ℤ → ℂ) h1
        rw [Int.cast_sum] at h2
        rw [h2, ArithmeticFunction.one_apply]
        split_ifs <;> simp
      rw [hmu]
      split_ifs with hd1
      · subst hd1; simp
      · simp
  simp_rw [hterm]
  rw [tsum_ite_eq]

/-- Forward direction of Hardy–Wright's infinite Möbius inversion (Theorem 270): under double
absolute summability of $g$, if $f(k) = \sum_{n=1}^\infty \mu(n) g(nk)$ for all $k \ge 1$, then
$g(k) = \sum_{n=1}^\infty f(nk)$ (with absolute convergence) for all $k \ge 1$. -/
theorem hardy_wright_inversion_forward {f g : ℕ → ℂ} (hg : HasDoubleProductSummable g)
    (hfg : ∀ k : ℕ, 1 ≤ k → f k = ∑' n : ℕ, (μ (n + 1) : ℂ) * g ((n + 1) * k))
    {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun m : ℕ ↦ ‖f ((m + 1) * k)‖) ∧ g k = ∑' m : ℕ, f ((m + 1) * k) := by
  have hsum : Summable (fun p : ℕ × ℕ ↦ ‖(μ (p.1 + 1) : ℂ) * g ((p.1 + 1) * (p.2 + 1) * k)‖) :=
    summable_norm_moebius_mul hg hk
  have hsum_swap :
      Summable (fun p : ℕ × ℕ ↦ ‖(μ (p.2 + 1) : ℂ) * g ((p.2 + 1) * ((p.1 + 1) * k))‖) := by
    have heq : (fun p : ℕ × ℕ ↦ ‖(μ (p.2 + 1) : ℂ) * g ((p.2 + 1) * ((p.1 + 1) * k))‖) =
        (fun p : ℕ × ℕ ↦ ‖(μ (p.1 + 1) : ℂ) * g ((p.1 + 1) * (p.2 + 1) * k)‖) ∘ Prod.swap := by
      ext p; simp [mul_assoc]
    rw [heq]
    exact hsum.comp_injective Prod.swap_injective
  have hnorm_bound : ∀ m : ℕ, ‖f ((m + 1) * k)‖ ≤
      ∑' n : ℕ, ‖(μ (n + 1) : ℂ) * g ((n + 1) * ((m + 1) * k))‖ := by
    intro m
    rw [hfg ((m + 1) * k) (Nat.mul_pos (by omega) hk)]
    exact norm_tsum_le_tsum_norm (hsum_swap.prod_factor m)
  have hf_sum : Summable (fun m : ℕ ↦ ‖f ((m + 1) * k)‖) :=
    hsum_swap.prod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_bound
  refine ⟨hf_sum, ?_⟩
  have hprod_sum :
      Summable (fun p : ℕ × ℕ ↦ (μ (p.2 + 1) : ℂ) * g ((p.2 + 1) * ((p.1 + 1) * k))) :=
    hsum_swap.of_norm
  have heq_f : ∑' m : ℕ, f ((m + 1) * k) =
      ∑' m : ℕ, ∑' n : ℕ, (μ (n + 1) : ℂ) * g ((n + 1) * ((m + 1) * k)) := by
    refine tsum_congr fun m ↦ ?_
    exact hfg ((m + 1) * k) (Nat.mul_pos (by omega) hk)
  rw [heq_f, ← hprod_sum.tsum_prod, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  · simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    have hcongr : (∑' p : ℕ × ℕ, (μ (p.1 + 1) : ℂ) * g ((p.1 + 1) * ((p.2 + 1) * k))) =
        ∑' p : ℕ × ℕ, (μ (p.1 + 1) : ℂ) * g ((p.1 + 1) * (p.2 + 1) * k) :=
      tsum_congr fun p ↦ by rw [mul_assoc]
    rw [hcongr, tsum_moebius_mul_prod_eq hg hk]

/-- Backward direction of Hardy–Wright's infinite Möbius inversion (Theorem 270): under double
absolute summability of $g$, if $f(k) = \sum_{n=1}^\infty g(nk)$ for all $k \ge 1$, then
$g(k) = \sum_{n=1}^\infty \mu(n) f(nk)$ (with absolute convergence) for all $k \ge 1$. -/
theorem hardy_wright_inversion_backward {f g : ℕ → ℂ} (hg : HasDoubleProductSummable g)
    (hfg : ∀ k : ℕ, 1 ≤ k → f k = ∑' n : ℕ, g ((n + 1) * k))
    {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ ↦ ‖(μ (n + 1) : ℂ) * f ((n + 1) * k)‖) ∧
      g k = ∑' n : ℕ, (μ (n + 1) : ℂ) * f ((n + 1) * k) := by
  have hsum : Summable (fun p : ℕ × ℕ ↦ ‖g ((p.1 + 1) * (p.2 + 1) * k)‖) :=
    summable_norm_mul_right hg hk
  have hsum_swap : Summable (fun p : ℕ × ℕ ↦ ‖g ((p.2 + 1) * ((p.1 + 1) * k))‖) := by
    have heq : (fun p : ℕ × ℕ ↦ ‖g ((p.2 + 1) * ((p.1 + 1) * k))‖) =
        (fun p : ℕ × ℕ ↦ ‖g ((p.1 + 1) * (p.2 + 1) * k)‖) ∘ Prod.swap := by
      ext p; simp [mul_assoc]
    rw [heq]
    exact hsum.comp_injective Prod.swap_injective
  have hnorm_bound : ∀ n : ℕ, ‖(μ (n + 1) : ℂ) * f ((n + 1) * k)‖ ≤
      ∑' m : ℕ, ‖g ((m + 1) * ((n + 1) * k))‖ := by
    intro n
    rw [norm_mul, Complex.norm_intCast, hfg ((n + 1) * k) (Nat.mul_pos (by omega) hk)]
    calc
      |(μ (n + 1) : ℝ)| * ‖∑' m : ℕ, g ((m + 1) * ((n + 1) * k))‖
        ≤ 1 * ‖∑' m : ℕ, g ((m + 1) * ((n + 1) * k))‖ :=
          mul_le_mul_of_nonneg_right (abs_moebius_le_one_real _) (norm_nonneg _)
      _ = ‖∑' m : ℕ, g ((m + 1) * ((n + 1) * k))‖ := one_mul _
      _ ≤ ∑' m : ℕ, ‖g ((m + 1) * ((n + 1) * k))‖ :=
          norm_tsum_le_tsum_norm (hsum_swap.prod_factor n)
  have hf_sum : Summable (fun n : ℕ ↦ ‖(μ (n + 1) : ℂ) * f ((n + 1) * k)‖) :=
    hsum_swap.prod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_bound
  refine ⟨hf_sum, ?_⟩
  have hprod_sum :
      Summable (fun p : ℕ × ℕ ↦ (μ (p.1 + 1) : ℂ) * g ((p.1 + 1) * (p.2 + 1) * k)) :=
    (summable_norm_moebius_mul hg hk).of_norm
  have heq_f : ∑' n : ℕ, (μ (n + 1) : ℂ) * f ((n + 1) * k) =
      ∑' n : ℕ, ∑' m : ℕ, (μ (n + 1) : ℂ) * g ((n + 1) * (m + 1) * k) := by
    refine tsum_congr fun n ↦ ?_
    rw [hfg ((n + 1) * k) (Nat.mul_pos (by omega) hk), ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [← mul_assoc (m + 1) (n + 1) k, mul_comm (m + 1) (n + 1)]
  rw [heq_f, ← hprod_sum.tsum_prod, tsum_moebius_mul_prod_eq hg hk]

end HardyWright

end Papers.arxiv_2312_05938
