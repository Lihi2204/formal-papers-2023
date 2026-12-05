module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinod Sivadasan, K Vishnu Namboothiri, "On
   an identity of Delange and its application to Cohen-Ramanujan expansions", arXiv:2312.05936,
   https://arxiv.org/abs/2312.05936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Papers.arxiv_2312_05936.DelangeBound

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Complex

/-!
# Cohen–Ramanujan Expansions of Arithmetical Functions

This module formalizes the Cohen–Ramanujan expansion theory from Section 3 of Vinod Sivadasan and
K. Vishnu Namboothiri, *On an identity of Delange and its application to Cohen-Ramanujan expansions*
(`arXiv:2312.05936`).

## Main declarations

- `Papers.arxiv_2312_05936.moebiusTransform`: the Möbius transform
  $f'(k) = \sum_{d \mid k} \mu(d) f(k / d)$ (`moebiusTransform_def`, `moebiusTransform_zero`,
  `sum_divisors_moebiusTransform`).
- `Papers.arxiv_2312_05936.cohenRamanujanCoeff`: the $q$-th Cohen–Ramanujan coefficient
  $a_q = \sum_{m=1}^{\infty} \frac{f'(mq)}{(mq)^s}$ (`cohenRamanujanCoeff_def`,
  `cohenRamanujanCoeff_zero`).
- `Papers.arxiv_2312_05936.sum_divisors_cohenRamanujanSum_pow`: the divisor-sum indicator
  identity $\sum_{q \mid k} c_q^{(s)}(n^s) = k^s$ if $k \mid n$ and $0$ otherwise.
- `Papers.arxiv_2312_05936.summable_cohenRamanujanCoeff`,
  `Papers.arxiv_2312_05936.summable_norm_cohenRamanujan_expansion`,
  `Papers.arxiv_2312_05936.hasSum_cohenRamanujan_expansion`,
  `Papers.arxiv_2312_05936.tsum_cohenRamanujan_expansion`: Delange-type sufficient condition
  $\sum_{k=1}^{\infty} 2^{\omega(k)} \frac{\lVert f'(k) \rVert}{k^s} < \infty$ guaranteeing
  absolute convergence of $\sum_{q=1}^{\infty} a_q c_q^{(s)}(n^s)$ to $f(n)$.
- `Papers.arxiv_2312_05936.summable_two_pow_omega_mul_norm_div` and
  `Papers.arxiv_2312_05936.summable_two_pow_omega_mul_norm_div_of_prod`: Grytczuk-type converse
  implication for absolute convergence of the double series.
- `Papers.arxiv_2312_05936.exists_nontrivial_cohenRamanujan_expansion`: explicit non-vacuity
  witness with $s = 2$ and $f(n) = \sum_{d \mid n} d^{-2}$.

## Source correspondence (`main.tex`)

- Eq. (2): `Papers.arxiv_2312_05936.moebiusTransform` and
  `Papers.arxiv_2312_05936.sum_divisors_moebiusTransform`.
- Theorem 3.3: `Papers.arxiv_2312_05936.summable_cohenRamanujanCoeff`,
  `Papers.arxiv_2312_05936.summable_norm_cohenRamanujan_expansion`,
  `Papers.arxiv_2312_05936.hasSum_cohenRamanujan_expansion`,
  `Papers.arxiv_2312_05936.tsum_cohenRamanujan_expansion`.
- Theorem 3.7:
  `Papers.arxiv_2312_05936.summable_two_pow_omega_mul_norm_div` and
  `Papers.arxiv_2312_05936.summable_two_pow_omega_mul_norm_div_of_prod`.
-/

@[expose] public section

namespace Papers.arxiv_2312_05936

open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega ArithmeticFunction.zeta
open PaperLib

/-! ### Möbius Transform and Cohen–Ramanujan Coefficients -/

/-- The Möbius transform $f'(k) = \sum_{d \mid k} \mu(d) f(k / d)$ of an arithmetical function
$f : \mathbb{N} \to \mathbb{C}$, returning $0$ at $k = 0$. -/
def moebiusTransform (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ d ∈ k.divisors, (μ d : ℂ) * f (k / d)

/-- Definitional unfolding of `moebiusTransform`. -/
theorem moebiusTransform_def (f : ℕ → ℂ) (k : ℕ) :
    moebiusTransform f k = ∑ d ∈ k.divisors, (μ d : ℂ) * f (k / d) :=
  rfl

/-- At $k = 0$, `moebiusTransform` vanishes identically. -/
@[simp]
theorem moebiusTransform_zero (f : ℕ → ℂ) : moebiusTransform f 0 = 0 := by
  simp [moebiusTransform_def]

private lemma arithmeticFunction_mul_zeta_apply (h : ArithmeticFunction ℂ) (n : ℕ) :
    (h * (ζ : ArithmeticFunction ℂ)) n = ∑ k ∈ n.divisors, h k := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ h x * (ζ : ArithmeticFunction ℂ) y)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hnk : k ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hk))
      (Nat.dvd_of_mem_divisors hk)
  have hnk0 : n / k ≠ 0 := (Nat.div_pos hnk (Nat.pos_of_mem_divisors hk)).ne'
  simp [hnk0]

private lemma moebius_mul_arithmeticFunction_apply (h : ArithmeticFunction ℂ) (k : ℕ) :
    ((μ : ArithmeticFunction ℂ) * h) k = ∑ d ∈ k.divisors, (μ d : ℂ) * h (k / d) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ (μ : ArithmeticFunction ℂ) x * h y)]
  simp

/-- **Möbius inversion formula**: for any $f : \mathbb{N} \to \mathbb{C}$ and any positive integer
$n \ge 1$,
$$\sum_{k \mid n} f'(k) = f(n).$$ -/
theorem sum_divisors_moebiusTransform (f : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ n.divisors, moebiusTransform f k = f n := by
  let g : ArithmeticFunction ℂ := ⟨fun m ↦ if m = 0 then 0 else f m, rfl⟩
  have hid : (((μ : ArithmeticFunction ℂ) * g) * (ζ : ArithmeticFunction ℂ)) n = g n := by
    rw [mul_assoc, mul_comm g, ← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  rw [arithmeticFunction_mul_zeta_apply] at hid
  have hcongr : ∑ k ∈ n.divisors, moebiusTransform f k =
      ∑ k ∈ n.divisors, ((μ : ArithmeticFunction ℂ) * g) k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [moebius_mul_arithmeticFunction_apply, moebiusTransform_def]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdk : d ≤ k := Nat.le_of_dvd (Nat.pos_of_mem_divisors hk) (Nat.dvd_of_mem_divisors hd)
    have hkd0 : k / d ≠ 0 := (Nat.div_pos hdk (Nat.pos_of_mem_divisors hd)).ne'
    simp [g, hkd0]
  rw [hcongr, hid]
  have hn0 : n ≠ 0 := by omega
  simp only [g, ArithmeticFunction.coe_mk, ite_eq_right hn0]

/-- The $q$-th Cohen–Ramanujan expansion coefficient of $f : \mathbb{N} \to \mathbb{C}$ of order
$s$:
$$a_q = \sum_{m=1}^{\infty} \frac{f'(mq)}{(mq)^s},$$
returning $0$ at $q = 0$. -/
noncomputable def cohenRamanujanCoeff (f : ℕ → ℂ) (s q : ℕ) : ℂ :=
  if q = 0 then 0
  else ∑' m : ℕ, if m = 0 then 0 else moebiusTransform f (m * q) / ((m * q : ℕ) : ℂ) ^ s

/-- Definitional unfolding of `cohenRamanujanCoeff`. -/
theorem cohenRamanujanCoeff_def (f : ℕ → ℂ) (s q : ℕ) :
    cohenRamanujanCoeff f s q =
      if q = 0 then 0
      else ∑' m : ℕ, if m = 0 then 0 else moebiusTransform f (m * q) / ((m * q : ℕ) : ℂ) ^ s :=
  rfl

/-- At $q = 0$, `cohenRamanujanCoeff` vanishes identically. -/
@[simp]
theorem cohenRamanujanCoeff_zero (f : ℕ → ℂ) (s : ℕ) : cohenRamanujanCoeff f s 0 = 0 := by
  rw [cohenRamanujanCoeff_def, ite_eq_left rfl]

/-- **Divisor-sum indicator identity at $s$-th powers**: for $1 \le s$, $1 \le k$, and
$n \in \mathbb{N}$,
$$\sum_{q \mid k} c_q^{(s)}(n^s) =
\begin{cases} k^s & \text{if } k \mid n, \\ 0 & \text{otherwise.} \end{cases}$$ -/
theorem sum_divisors_cohenRamanujanSum_pow {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (n : ℕ) :
    ∑ q ∈ k.divisors, Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ) =
      if k ∣ n then ((k ^ s : ℕ) : ℂ) else 0 := by
  rw [Complex.sum_divisors_cohenRamanujanSum hs hk ((n ^ s : ℕ) : ℤ)]
  simp only [Int.natCast_dvd_natCast, Nat.pow_dvd_pow_iff (by omega : s ≠ 0)]

/-! ### Private Double-Series Reindexing Helpers -/

section Helpers

private lemma sigma_divisors_ext {k₁ k₂ : ℕ} {q₁ : k₁.divisors} {q₂ : k₂.divisors}
    (hk : k₁ = k₂) (hq : q₁.1 = q₂.1) :
    (⟨k₁, q₁⟩ : Σ k : ℕ, k.divisors) = ⟨k₂, q₂⟩ := by
  subst hk
  congr 1
  exact Subtype.ext hq

private def divPairEquivPosPair :
    (Σ k : ℕ, k.divisors) ≃ {p : ℕ × ℕ // p.1 ≠ 0 ∧ p.2 ≠ 0} where
  toFun x := ⟨(x.1 / x.2.1, x.2.1),
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors x.2.2))
      (Nat.dvd_of_mem_divisors x.2.2)) (Nat.pos_of_mem_divisors x.2.2)).ne',
    (Nat.pos_of_mem_divisors x.2.2).ne'⟩
  invFun p := ⟨p.1.1 * p.1.2, ⟨p.1.2,
    Nat.mem_divisors.mpr ⟨dvd_mul_left p.1.2 p.1.1, mul_ne_zero p.2.1 p.2.2⟩⟩⟩
  left_inv x := by
    rcases x with ⟨k, ⟨q, hq⟩⟩
    exact sigma_divisors_ext (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hq)) rfl
  right_inv p := by
    rcases p with ⟨⟨m, q⟩, ⟨hm, hq⟩⟩
    ext
    · exact Nat.mul_div_cancel m (Nat.pos_of_ne_zero hq)
    · rfl

private lemma hasSum_sigma_iff_prod {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : ℕ × ℕ → E) (hf0 : ∀ m q, m = 0 ∨ q = 0 → f (m, q) = 0) (a : E) :
    HasSum (fun x : (Σ k : ℕ, k.divisors) ↦ f (x.1 / x.2.1, x.2.1)) a ↔ HasSum f a := by
  have h1 : HasSum (fun x : (Σ k : ℕ, k.divisors) ↦ f (x.1 / x.2.1, x.2.1)) a ↔
      HasSum (fun p : {p : ℕ × ℕ // p.1 ≠ 0 ∧ p.2 ≠ 0} ↦ f p.1) a :=
    divPairEquivPosPair.hasSum_iff (f := fun p : {p : ℕ × ℕ // p.1 ≠ 0 ∧ p.2 ≠ 0} ↦ f p.1)
  have h2 : HasSum (fun p : {p : ℕ × ℕ // p.1 ≠ 0 ∧ p.2 ≠ 0} ↦ f p.1) a ↔ HasSum f a :=
    hasSum_subtype_iff_of_support_subset (f := f) (s := {p : ℕ × ℕ | p.1 ≠ 0 ∧ p.2 ≠ 0})
      fun p hp ↦ by
        rcases p with ⟨m, q⟩
        by_contra hne
        simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hne
        exact hp (hf0 m q hne)
  exact h1.trans h2

private lemma summable_sigma_iff_prod {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : ℕ × ℕ → E) (hf0 : ∀ m q, m = 0 ∨ q = 0 → f (m, q) = 0) :
    Summable (fun x : (Σ k : ℕ, k.divisors) ↦ f (x.1 / x.2.1, x.2.1)) ↔ Summable f :=
  exists_congr (hasSum_sigma_iff_prod f hf0)

private lemma tsum_prod_eq_sigma {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E]
    (f : ℕ × ℕ → E) (hf0 : ∀ m q, m = 0 ∨ q = 0 → f (m, q) = 0) :
    (∑' p : ℕ × ℕ, f p) = ∑' x : (Σ k : ℕ, k.divisors), f (x.1 / x.2.1, x.2.1) := by
  by_cases hs : Summable f
  · exact ((hasSum_sigma_iff_prod f hf0 _).mpr hs.hasSum).tsum_eq.symm
  · have hs' : ¬ Summable (fun x : (Σ k : ℕ, k.divisors) ↦ f (x.1 / x.2.1, x.2.1)) := by
      rwa [summable_sigma_iff_prod f hf0]
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs']

private lemma two_pow_omega_le_self {g : ℕ} (hg : 1 ≤ g) : 2 ^ ω g ≤ g := by
  have hg0 : g ≠ 0 := by omega
  have homega : ω g = g.primeFactors.card := rfl
  rw [homega, ← Finset.prod_const]
  calc
    ∏ _p ∈ g.primeFactors, 2
      ≤ ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
        refine Finset.prod_le_prod fun p hp ↦ ?_
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ g := Nat.dvd_of_mem_primeFactors hp
        have hfac : 1 ≤ g.factorization p := hp_prime.factorization_pos_of_dvd hg0 hp_dvd
        calc
          2 ≤ p := hp_prime.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ g.factorization p := Nat.pow_le_pow_right hp_prime.pos hfac
    _ = g := Nat.prod_factorization_pow_eq_self hg0

private lemma two_pow_omega_le_two_pow_omega_div_mul {k g : ℕ} (hk : 1 ≤ k) (hg : g ∣ k) :
    2 ^ ω k ≤ 2 ^ ω (k / g) * g := by
  have hk0 : k ≠ 0 := by omega
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero hk0 hg
  have hdiv0 : k / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hk hg) (Nat.pos_of_ne_zero hg0)).ne'
  have hpf : k.primeFactors = (k / g).primeFactors ∪ g.primeFactors := by
    conv_lhs => rw [← Nat.div_mul_cancel hg]
    exact Nat.primeFactors_mul hdiv0 hg0
  have homega : ω k ≤ ω (k / g) + ω g := by
    change k.primeFactors.card ≤ (k / g).primeFactors.card + g.primeFactors.card
    rw [hpf]
    exact Finset.card_union_le _ _
  calc
    2 ^ ω k ≤ 2 ^ (ω (k / g) + ω g) := Nat.pow_le_pow_right (by omega) homega
    _ = 2 ^ ω (k / g) * 2 ^ ω g := pow_add 2 _ _
    _ ≤ 2 ^ ω (k / g) * g := Nat.mul_le_mul_left _ (two_pow_omega_le_self (Nat.pos_of_ne_zero hg0))

private lemma tsum_zero_divisors {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : (0 : ℕ).divisors → E) : (∑' q : (0 : ℕ).divisors, f q) = 0 := by
  have : IsEmpty (0 : ℕ).divisors := ⟨fun ⟨q, hq⟩ ↦ by simp at hq⟩
  exact tsum_empty

private lemma tsum_divisors_prod_term {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {k : ℕ} (hk : 1 ≤ k) (φ : ℕ → ℕ → E) :
    (∑' q : k.divisors,
      if k / q.1 = 0 ∨ q.1 = 0 then 0 else φ (k / q.1 * q.1) q.1) =
      ∑ q ∈ k.divisors, φ k q := by
  rw [tsum_fintype, ← Finset.sum_attach k.divisors]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hqk : q.1 ∣ k := Nat.dvd_of_mem_divisors q.2
  have hq0 : q.1 ≠ 0 := (Nat.pos_of_mem_divisors q.2).ne'
  have hkq0 : k / q.1 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hk hqk) (Nat.pos_of_mem_divisors q.2)).ne'
  rw [ite_eq_right (not_or.mpr ⟨hkq0, hq0⟩), Nat.div_mul_cancel hqk]

private lemma tsum_divisors_norm_cohenRamanujanTerm (s n : ℕ) (f : ℕ → ℂ)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑' q : k.divisors,
      if k / q.1 = 0 ∨ q.1 = 0 then (0 : ℝ)
      else (‖moebiusTransform f (k / q.1 * q.1)‖ / ((k / q.1 * q.1 : ℕ) : ℝ) ^ s) *
        ‖Complex.cohenRamanujanSum s q.1 ((n ^ s : ℕ) : ℤ)‖) =
      (‖moebiusTransform f k‖ / (k : ℝ) ^ s) *
        ∑ q ∈ k.divisors, ‖Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)‖ := by
  rw [tsum_divisors_prod_term hk fun m q ↦
    (‖moebiusTransform f m‖ / (m : ℝ) ^ s) * ‖Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)‖,
    ← Finset.mul_sum]

end Helpers

/-! ### Sufficient Condition for Cohen–Ramanujan Expansions -/

/-- **Summability of Cohen–Ramanujan coefficients**: under Delange's summability condition
$\sum_{k=1}^{\infty} 2^{\omega(k)} \frac{\lVert f'(k) \rVert}{k^s} < \infty$, the series defining
$a_q = \sum_{m=1}^{\infty} \frac{f'(mq)}{(mq)^s}$ converges absolutely for every $q \ge 1$. -/
theorem summable_cohenRamanujanCoeff {s : ℕ} (f : ℕ → ℂ)
    (hf : Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else (2 : ℝ) ^ ω k * (‖moebiusTransform f k‖ / (k : ℝ) ^ s)))
    {q : ℕ} (hq : 1 ≤ q) :
    Summable (fun m : ℕ ↦
      if m = 0 then (0 : ℂ) else moebiusTransform f (m * q) / ((m * q : ℕ) : ℂ) ^ s) := by
  let g : ℕ → ℂ := fun k ↦
    if k = 0 then 0 else moebiusTransform f k / (k : ℂ) ^ s
  have hg : Summable g := by
    refine Summable.of_norm_bounded hf fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [g]
    · simp only [g, ite_eq_right hk0, norm_div, Complex.norm_pow, Complex.norm_natCast]
      have hnonneg : 0 ≤ ‖moebiusTransform f k‖ / (k : ℝ) ^ s := by positivity
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ω k := one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_left hnonneg hpow
  have hcomp : Summable (fun m : ℕ ↦ g (m * q)) :=
    hg.comp_injective (mul_left_injective₀ (by omega : q ≠ 0))
  refine hcomp.congr fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [g]
  · have hmq0 : m * q ≠ 0 := mul_ne_zero hm0 (by omega)
    simp [g, hm0, hmq0]

private lemma summable_prod_cohenRamanujanTerm {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    (f : ℕ → ℂ)
    (hf : Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else (2 : ℝ) ^ ω k * (‖moebiusTransform f k‖ / (k : ℝ) ^ s))) :
    Summable (fun p : ℕ × ℕ ↦
      if p.1 = 0 ∨ p.2 = 0 then (0 : ℂ)
      else (moebiusTransform f (p.1 * p.2) / ((p.1 * p.2 : ℕ) : ℂ) ^ s) *
        Complex.cohenRamanujanSum s p.2 ((n ^ s : ℕ) : ℤ)) := by
  let F : ℕ × ℕ → ℂ := fun p ↦
    if p.1 = 0 ∨ p.2 = 0 then 0
    else (moebiusTransform f (p.1 * p.2) / ((p.1 * p.2 : ℕ) : ℂ) ^ s) *
      Complex.cohenRamanujanSum s p.2 ((n ^ s : ℕ) : ℤ)
  have hF0 : ∀ m q, m = 0 ∨ q = 0 → ‖F (m, q)‖ = 0 := by
    intro m q hmq
    simp [F, hmq]
  refine Summable.of_norm ?_
  rw [← summable_sigma_iff_prod (fun p ↦ ‖F p‖) hF0]
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
  have hmaj : Summable (fun k : ℕ ↦ ((n ^ s : ℕ) : ℝ) *
      (if k = 0 then (0 : ℝ) else (2 : ℝ) ^ ω k * (‖moebiusTransform f k‖ / (k : ℝ) ^ s))) :=
    hf.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmaj
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [tsum_zero_divisors]
    simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [ite_eq_right hk0]
    have hnorm : (fun q : k.divisors ↦ ‖F (k / q.1, q.1)‖) = fun q : k.divisors ↦
        if k / q.1 = 0 ∨ q.1 = 0 then (0 : ℝ)
        else (‖moebiusTransform f (k / q.1 * q.1)‖ / ((k / q.1 * q.1 : ℕ) : ℝ) ^ s) *
          ‖Complex.cohenRamanujanSum s q.1 ((n ^ s : ℕ) : ℤ)‖ := by
      ext q
      dsimp only [F]
      split_ifs <;> simp
    rw [hnorm, tsum_divisors_norm_cohenRamanujanTerm s n f hk1]
    have hdel := sum_divisors_norm_cohenRamanujanSum_le hk1 (Nat.one_le_pow s n hn) hs
    calc
      (‖moebiusTransform f k‖ / (k : ℝ) ^ s) *
          ∑ q ∈ k.divisors, ‖Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)‖
        ≤ (‖moebiusTransform f k‖ / (k : ℝ) ^ s) * (((n ^ s : ℕ) : ℝ) * (2 : ℝ) ^ ω k) :=
          mul_le_mul_of_nonneg_left hdel (by positivity)
      _ = ((n ^ s : ℕ) : ℝ) * ((2 : ℝ) ^ ω k * (‖moebiusTransform f k‖ / (k : ℝ) ^ s)) := by
          ring

/-- **Absolute convergence of the Cohen–Ramanujan expansion**: under Delange's summability
condition, $\sum_{q=1}^{\infty} \lVert a_q c_q^{(s)}(n^s) \rVert < \infty$ for all $n \ge 1$. -/
theorem summable_norm_cohenRamanujan_expansion {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    (f : ℕ → ℂ)
    (hf : Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else (2 : ℝ) ^ ω k * (‖moebiusTransform f k‖ / (k : ℝ) ^ s))) :
    Summable (fun q : ℕ ↦
      if q = 0 then (0 : ℝ)
      else ‖cohenRamanujanCoeff f s q * Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)‖) := by
  let F : ℕ × ℕ → ℂ := fun p ↦
    if p.1 = 0 ∨ p.2 = 0 then 0
    else (moebiusTransform f (p.1 * p.2) / ((p.1 * p.2 : ℕ) : ℂ) ^ s) *
      Complex.cohenRamanujanSum s p.2 ((n ^ s : ℕ) : ℤ)
  have hF : Summable F := summable_prod_cohenRamanujanTerm hs hn f hf
  have hF_norm_swap : Summable (fun p : ℕ × ℕ ↦ ‖F (p.2, p.1)‖) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF.norm
  have hfib_norm : ∀ q : ℕ, Summable (fun m : ℕ ↦ ‖F (m, q)‖) :=
    fun q ↦ hF.norm.comp_injective (Prod.mk_left_injective q)
  have hsum_norm : Summable (fun q : ℕ ↦ ∑' m : ℕ, ‖F (m, q)‖) :=
    (hF_norm_swap.hasSum.prod_fiberwise fun q ↦ (hfib_norm q).hasSum).summable
  refine Summable.of_nonneg_of_le (fun q ↦ by split_ifs <;> positivity) (fun q ↦ ?_) hsum_norm
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [tsum_nonneg]
  · rw [ite_eq_right hq0]
    have hcoeff : Summable (fun m : ℕ ↦
        if m = 0 then (0 : ℂ) else moebiusTransform f (m * q) / ((m * q : ℕ) : ℂ) ^ s) :=
      summable_cohenRamanujanCoeff f hf (Nat.pos_of_ne_zero hq0)
    have hterm_eq : (∑' m : ℕ, F (m, q)) =
        cohenRamanujanCoeff f s q * Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ) := by
      rw [cohenRamanujanCoeff_def, ite_eq_right hq0, ← hcoeff.tsum_mul_right]
      refine tsum_congr fun m ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [F]
      · simp [F, hm0, hq0]
    rw [← hterm_eq]
    exact norm_tsum_le_tsum_norm (hfib_norm q)

/-- **Pointwise convergence of the Cohen–Ramanujan expansion (`HasSum` form)**: under Delange's
summability condition, $\sum_{q=1}^{\infty} a_q c_q^{(s)}(n^s)$ converges to $f(n)$ for all
$n \ge 1$. -/
theorem hasSum_cohenRamanujan_expansion {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    (f : ℕ → ℂ)
    (hf : Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else (2 : ℝ) ^ ω k * (‖moebiusTransform f k‖ / (k : ℝ) ^ s))) :
    HasSum (fun q : ℕ ↦
      if q = 0 then (0 : ℂ)
      else cohenRamanujanCoeff f s q * Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)) (f n) := by
  let F : ℕ × ℕ → ℂ := fun p ↦
    if p.1 = 0 ∨ p.2 = 0 then 0
    else (moebiusTransform f (p.1 * p.2) / ((p.1 * p.2 : ℕ) : ℂ) ^ s) *
      Complex.cohenRamanujanSum s p.2 ((n ^ s : ℕ) : ℤ)
  have hF : Summable F := summable_prod_cohenRamanujanTerm hs hn f hf
  have hF0 : ∀ m q, m = 0 ∨ q = 0 → F (m, q) = 0 := by
    intro m q hmq
    simp [F, hmq]
  have houter_norm : Summable (fun q : ℕ ↦
      ‖if q = 0 then (0 : ℂ)
       else cohenRamanujanCoeff f s q * Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)‖) := by
    refine (summable_norm_cohenRamanujan_expansion hs hn f hf).congr fun q ↦ ?_
    split_ifs <;> simp
  have houter : Summable (fun q : ℕ ↦
      if q = 0 then (0 : ℂ)
      else cohenRamanujanCoeff f s q * Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)) :=
    Summable.of_norm houter_norm
  refine houter.hasSum_iff.mpr ?_
  have hinner_eq : ∀ q : ℕ,
      (if q = 0 then (0 : ℂ)
       else cohenRamanujanCoeff f s q * Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)) =
      ∑' m : ℕ, F (m, q) := by
    intro q
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [F]
    · rw [ite_eq_right hq0]
      have hcoeff : Summable (fun m : ℕ ↦
          if m = 0 then (0 : ℂ) else moebiusTransform f (m * q) / ((m * q : ℕ) : ℂ) ^ s) :=
        summable_cohenRamanujanCoeff f hf (Nat.pos_of_ne_zero hq0)
      rw [cohenRamanujanCoeff_def, ite_eq_right hq0, ← hcoeff.tsum_mul_right]
      refine tsum_congr fun m ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [F]
      · simp [F, hm0, hq0]
  simp_rw [hinner_eq]
  have hF_swap : Summable (fun p : ℕ × ℕ ↦ F (p.2, p.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF
  have hfib : ∀ q : ℕ, Summable (fun m : ℕ ↦ F (m, q)) :=
    fun q ↦ hF.comp_injective (Prod.mk_left_injective q)
  have hcomm : (∑' q : ℕ, ∑' m : ℕ, F (m, q)) = ∑' p : ℕ × ℕ, F p := by
    rw [(hF_swap.hasSum.prod_fiberwise fun q ↦ (hfib q).hasSum).tsum_eq]
    exact (Equiv.prodComm ℕ ℕ).tsum_eq F
  rw [hcomm, tsum_prod_eq_sigma F hF0]
  have hsigma : Summable (fun x : (Σ k : ℕ, k.divisors) ↦ F (x.1 / x.2.1, x.2.1)) :=
    (summable_sigma_iff_prod F hF0).mpr hF
  rw [hsigma.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  have hfib_k : ∀ k : ℕ, (∑' q : k.divisors, F (k / q.1, q.1)) =
      if k ∈ n.divisors then moebiusTransform f k else 0 := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [tsum_zero_divisors]
      simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hcongr : (∑' q : k.divisors, F (k / q.1, q.1)) =
          ∑ q ∈ k.divisors,
            (moebiusTransform f k / (k : ℂ) ^ s) *
              Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ) :=
        tsum_divisors_prod_term hk1 fun m q ↦
          (moebiusTransform f m / (m : ℂ) ^ s) *
            Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)
      rw [hcongr, ← Finset.mul_sum, sum_divisors_cohenRamanujanSum_pow hs hk1 n]
      by_cases hdvd : k ∣ n
      · have hmem : k ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
        rw [ite_eq_left hdvd, ite_eq_left hmem]
        have hks0 : (k : ℂ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hk0)
        push_cast
        exact div_mul_cancel₀ _ hks0
      · have hmem : k ∉ n.divisors := fun h ↦ hdvd (Nat.dvd_of_mem_divisors h)
        rw [ite_eq_right hdvd, ite_eq_right hmem, mul_zero]
  simp_rw [hfib_k]
  rw [tsum_eq_sum (s := n.divisors) (fun k hk ↦ ite_eq_right hk)]
  have hsum_eq : (∑ k ∈ n.divisors, if k ∈ n.divisors then moebiusTransform f k else 0) =
      ∑ k ∈ n.divisors, moebiusTransform f k :=
    Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk
  rw [hsum_eq]
  exact sum_divisors_moebiusTransform f hn

/-- **Pointwise convergence of the Cohen–Ramanujan expansion (`tsum` form)**: under Delange's
summability condition,
$$\sum_{q=1}^{\infty} a_q c_q^{(s)}(n^s) = f(n)$$
for all $n \ge 1$. -/
theorem tsum_cohenRamanujan_expansion {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    (f : ℕ → ℂ)
    (hf : Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else (2 : ℝ) ^ ω k * (‖moebiusTransform f k‖ / (k : ℝ) ^ s))) :
    (∑' q : ℕ,
      if q = 0 then (0 : ℂ)
      else cohenRamanujanCoeff f s q * Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)) = f n :=
  (hasSum_cohenRamanujan_expansion hs hn f hf).tsum_eq

/-! ### Grytczuk-Type Converse for Absolute Convergence -/

/-- **Grytczuk-type converse (double-product form)**: if the double series
$\sum_{m, q \ge 1} \frac{\lVert f'(mq) \rVert}{(mq)^s} \lVert c_q^{(s)}(n^s) \rVert$ converges
for some $n \ge 1$, then Delange's condition
$\sum_{k=1}^{\infty} 2^{\omega(k)} \frac{\lVert f'(k) \rVert}{k^s} < \infty$ holds. -/
theorem summable_two_pow_omega_mul_norm_div_of_prod {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    (f : ℕ → ℂ)
    (hprod : Summable (fun p : ℕ × ℕ ↦
      if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ)
      else (‖moebiusTransform f (p.1 * p.2)‖ / ((p.1 * p.2 : ℕ) : ℝ) ^ s) *
        ‖Complex.cohenRamanujanSum s p.2 ((n ^ s : ℕ) : ℤ)‖)) :
    Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else (2 : ℝ) ^ ω k * (‖moebiusTransform f k‖ / (k : ℝ) ^ s)) := by
  let G : ℕ × ℕ → ℝ := fun p ↦
    if p.1 = 0 ∨ p.2 = 0 then 0
    else (‖moebiusTransform f (p.1 * p.2)‖ / ((p.1 * p.2 : ℕ) : ℝ) ^ s) *
      ‖Complex.cohenRamanujanSum s p.2 ((n ^ s : ℕ) : ℤ)‖
  have hG0 : ∀ m q, m = 0 ∨ q = 0 → G (m, q) = 0 := by
    intro m q hmq
    simp [G, hmq]
  have hsigma : Summable (fun x : (Σ k : ℕ, k.divisors) ↦ G (x.1 / x.2.1, x.2.1)) :=
    (summable_sigma_iff_prod G hG0).mpr hprod
  have houter : Summable (fun k ↦ ∑' q : k.divisors, G (k / q.1, q.1)) :=
    ((summable_sigma_of_nonneg fun x ↦ by
      dsimp only [G]
      split_ifs <;> positivity).mp hsigma).2
  refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_) houter
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [tsum_zero_divisors]
    simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [ite_eq_right hk0]
    have hG_eq : (∑' q : k.divisors, G (k / q.1, q.1)) =
        (‖moebiusTransform f k‖ / (k : ℝ) ^ s) *
          ∑ q ∈ k.divisors, ‖Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)‖ :=
      tsum_divisors_norm_cohenRamanujanTerm s n f hk1
    rw [hG_eq, sum_divisors_norm_cohenRamanujanSum hk1 hs (Nat.one_le_pow s n hn)]
    set g := Nat.genGcd s (k ^ s) (n ^ s)
    have hks1 : 1 ≤ k ^ s := Nat.one_le_pow s k hk1
    have hgdvd : g ∣ k ^ s := Nat.genGcd_dvd_left hs
    have hineq_nat : 2 ^ ω (k ^ s) ≤ 2 ^ ω (k ^ s / g) * g :=
      two_pow_omega_le_two_pow_omega_div_mul hks1 hgdvd
    have homega_pow : ω (k ^ s) = ω k := by
      change (k ^ s).primeFactors.card = k.primeFactors.card
      rw [Nat.primeFactors_pow k (by omega)]
    rw [homega_pow] at hineq_nat
    have hineq_real : (2 : ℝ) ^ ω k ≤ (2 : ℝ) ^ ω (k ^ s / g) * (g : ℝ) := by
      have hcast := Nat.cast_le (α := ℝ).mpr hineq_nat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    calc
      (2 : ℝ) ^ ω k * (‖moebiusTransform f k‖ / (k : ℝ) ^ s)
        ≤ ((2 : ℝ) ^ ω (k ^ s / g) * (g : ℝ)) * (‖moebiusTransform f k‖ / (k : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_right hineq_real (by positivity)
      _ = (‖moebiusTransform f k‖ / (k : ℝ) ^ s) * ((2 : ℝ) ^ ω (k ^ s / g) * (g : ℝ)) := by
          ring

/-- **Grytczuk-type converse (iterated-series form)**: if for some $n \ge 1$ the iterated series
$\sum_{q=1}^{\infty} \sum_{m=1}^{\infty} \frac{\lVert f'(mq) \rVert}{(mq)^s}
\lVert c_q^{(s)}(n^s) \rVert$
converges, then Delange's condition
$\sum_{k=1}^{\infty} 2^{\omega(k)} \frac{\lVert f'(k) \rVert}{k^s} < \infty$ holds. -/
theorem summable_two_pow_omega_mul_norm_div {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    (f : ℕ → ℂ)
    (hq : ∀ q : ℕ, 1 ≤ q → Summable (fun m : ℕ ↦
      if m = 0 then (0 : ℝ)
      else (‖moebiusTransform f (m * q)‖ / ((m * q : ℕ) : ℝ) ^ s) *
        ‖Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)‖))
    (hsum : Summable (fun q : ℕ ↦
      if q = 0 then (0 : ℝ)
      else ∑' m : ℕ, if m = 0 then (0 : ℝ)
        else (‖moebiusTransform f (m * q)‖ / ((m * q : ℕ) : ℝ) ^ s) *
          ‖Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)‖)) :
    Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else (2 : ℝ) ^ ω k * (‖moebiusTransform f k‖ / (k : ℝ) ^ s)) := by
  let G : ℕ × ℕ → ℝ := fun p ↦
    if p.1 = 0 ∨ p.2 = 0 then 0
    else (‖moebiusTransform f (p.1 * p.2)‖ / ((p.1 * p.2 : ℕ) : ℝ) ^ s) *
      ‖Complex.cohenRamanujanSum s p.2 ((n ^ s : ℕ) : ℤ)‖
  have hprod_swap : Summable (fun p : ℕ × ℕ ↦ G (p.2, p.1)) := by
    refine (summable_prod_of_nonneg fun p ↦ by
      dsimp only [G]
      split_ifs <;> positivity).mpr ⟨fun q ↦ ?_, ?_⟩
    · rcases eq_or_ne q 0 with rfl | hq0
      · simp [G]
      · refine (hq q (Nat.pos_of_ne_zero hq0)).congr fun m ↦ ?_
        rcases eq_or_ne m 0 with rfl | hm0
        · simp [G]
        · simp [G, hm0, hq0]
    · refine hsum.congr fun q ↦ ?_
      rcases eq_or_ne q 0 with rfl | hq0
      · simp [G]
      · rw [ite_eq_right hq0]
        refine tsum_congr fun m ↦ ?_
        rcases eq_or_ne m 0 with rfl | hm0
        · simp [G]
        · simp [G, hm0, hq0]
  have hprod : Summable G := (Equiv.prodComm ℕ ℕ).summable_iff.mp hprod_swap
  exact summable_two_pow_omega_mul_norm_div_of_prod hs hn f hprod

/-! ### Non-Vacuity Witness -/

/-- **Non-vacuity witness**: for $s = 2$ and the nontrivial arithmetical function
$f(n) = \sum_{d \mid n} d^{-2}$ ($n \ge 1$), $f(1) \neq f(2)$, $f(1) \neq 0$, Delange's majorant
series $\sum_{k=1}^{\infty} 2^{\omega(k)} \frac{\lVert f'(k) \rVert}{k^2}$ converges, and the
Cohen–Ramanujan expansion $\sum_{q=1}^{\infty} a_q c_q^{(2)}(n^2) = f(n)$ holds for all
$n \ge 1$. -/
theorem exists_nontrivial_cohenRamanujan_expansion :
    ∃ (s : ℕ) (f : ℕ → ℂ),
      1 ≤ s ∧ f 1 ≠ f 2 ∧ f 1 ≠ 0 ∧
        Summable (fun k : ℕ ↦
          if k = 0 then (0 : ℝ) else (2 : ℝ) ^ ω k * (‖moebiusTransform f k‖ / (k : ℝ) ^ s)) ∧
        ∀ n : ℕ, 1 ≤ n →
          (∑' q : ℕ, if q = 0 then (0 : ℂ)
            else cohenRamanujanCoeff f s q * Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)) =
          f n := by
  let g : ArithmeticFunction ℂ :=
    ⟨fun k ↦ if k = 0 then 0 else ((k : ℂ) ^ 2)⁻¹, rfl⟩
  let f : ℕ → ℂ := ⇑(g * (ζ : ArithmeticFunction ℂ))
  have hmoeb : ∀ k : ℕ, moebiusTransform f k = g k := by
    intro k
    rw [moebiusTransform_def, ← moebius_mul_arithmeticFunction_apply]
    have hmul : (μ : ArithmeticFunction ℂ) * (g * (ζ : ArithmeticFunction ℂ)) = g := by
      rw [mul_comm g, ← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
    rw [hmul]
  have hf1 : f 1 = 1 := by
    change (g * (ζ : ArithmeticFunction ℂ)) 1 = 1
    rw [arithmeticFunction_mul_zeta_apply]
    simp [g]
  have hf2 : f 2 = 5 / 4 := by
    change (g * (ζ : ArithmeticFunction ℂ)) 2 = 5 / 4
    rw [arithmeticFunction_mul_zeta_apply, Nat.Prime.divisors Nat.prime_two]
    simp only [Finset.sum_insert (by norm_num : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton]
    simp only [g, ArithmeticFunction.coe_mk, ↓reduceIte, OfNat.ofNat_ne_zero]
    norm_num
  have hp3 : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hf_sum : Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else (2 : ℝ) ^ ω k * (‖moebiusTransform f k‖ / (k : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hp3
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [ite_eq_right hk0, hmoeb k]
      simp only [g, ArithmeticFunction.coe_mk, ite_eq_right hk0, norm_inv, norm_pow,
        Complex.norm_natCast]
      have homega_le : (2 : ℝ) ^ ω k ≤ (k : ℝ) := by
        have hcast := Nat.cast_le (α := ℝ).mpr (two_pow_omega_le_self hk1)
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      calc
        (2 : ℝ) ^ ω k * (((k : ℝ) ^ 2)⁻¹ / (k : ℝ) ^ 2)
          ≤ (k : ℝ) * (((k : ℝ) ^ 2)⁻¹ / (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right homega_le (by positivity)
        _ = 1 / (k : ℝ) ^ 3 := by
            field_simp
  refine ⟨2, f, by norm_num, ?_, ?_, hf_sum, fun n hn ↦ ?_⟩
  · rw [hf1, hf2]
    norm_num
  · rw [hf1]
    norm_num
  · exact tsum_cohenRamanujan_expansion (by norm_num) hn f hf_sum

end Papers.arxiv_2312_05936
