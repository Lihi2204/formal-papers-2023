module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. En-naoui, "Additive transform of an
   arithmetic function : Part I", arXiv:2312.08929 (v1), https://arxiv.org/abs/2312.08929.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08929.Basic
public import Mathlib.Data.Nat.Totient

/-!
# Additive Transform and Dirichlet Convolutions

This module formalizes the Dirichlet convolution theory of the additive transform `Φ_f` of an
arithmetic function, including coprime convolution splitting, prime-factor summation formulas,
Möbius convolution formulas, the main theorem for `μ * (Id · f)`, repaired statements and
counterexamples, and concrete intended-domain checks at `n = 12`, all proved under standard Lean
axioms.

## Main declarations

* `mul_apply_prime`, `mul_apply_prime_pow_eq_sum_range`: Dirichlet convolution on primes and prime
  powers.
* `mul_additiveTransform_mul_of_coprime`: coprime Leibniz splitting for `f * additiveTransform g`
  when `f` is multiplicative.
* `mul_additiveTransform_eq_sum_erase`, `mul_additiveTransform_eq_mul_sum`,
  `exists_isMultiplicative_mul_additiveTransform_ne`: unconditional division-free and guarded
  quotient prime-factor expansions of `f * additiveTransform g`, with counterexample at `n = 6`
  when `((ArithmeticFunction.id : ArithmeticFunction ℝ) * f) 2 = 0`.
* `moebius_mul_additiveTransform_prime`, `moebius_mul_additiveTransform_prime_pow_of_one_lt`,
  `moebius_mul_additiveTransform_prime_pow`: prime-power evaluation of `μ * additiveTransform f`.
* `id_mul_moebius_apply`: `(ArithmeticFunction.id * μ) n = n.totient` over any commutative ring.
* `moebius_mul_additiveTransform`, `moebius_mul_additiveTransform_of_powerful`,
  `moebius_mul_additiveTransform_of_isSquare`, `moebius_mul_additiveTransform_of_squarefree`,
  `moebius_mul_additiveTransform_of_map_one_eq_zero`: general, powerful, perfect-square,
  squarefree, and vanishing-at-one formulas for `μ * additiveTransform f`.
* `moebius_mul_additiveTransform_of_isCompletelyAdditive`,
  `exists_isCompletelyAdditive_moebius_mul_additiveTransform_ne`: repaired formula for completely
  additive functions (restoring the `n.totient` factor) and counterexample at `n = 6` for `Ω`.
* `additiveTransform_id_pmul_apply`, `additiveTransform_id_pmul_of_isAdditive`: identity
  `Φ_{Id · f}(n) = n * f(n)` for additive `f`.
* `moebius_mul_id_pmul_of_isAdditive`,
  `exists_isAdditive_moebius_mul_additiveTransform_id_pmul_ne`,
  `moebius_mul_id_pmul_of_isCompletelyAdditive`: main theorem for `μ * (Id · f)`, counterexample
  showing `(μ * Φ_{Id · f}) n ≠ n * f n`, and completely additive corollary.
* `moebius_mul_id_pmul_cardDistinctFactors_twelve`, `moebius_mul_id_pmul_cardFactors_twelve`,
  `moebius_mul_id_pmul_log_twelve`: concrete verifications at `n = 12` over `ℂ` and `ℝ`.

## Source correspondence

Corresponds to the Dirichlet convolution material of Section 2 of
`Additive_transform.tex` (`arXiv:2312.08929v1`):

* Prime and prime-power Dirichlet convolution identities: `mul_apply_prime`,
  `mul_apply_prime_pow_eq_sum_range`.
* Proposition 2.5 (`\label{prop-2-5}`): `mul_additiveTransform_mul_of_coprime`.
* Corollary 2.1 (`\label{cor-2-1}`): `mul_additiveTransform_eq_sum_erase`,
  `mul_additiveTransform_eq_mul_sum`.
* Lemma 2.2 (`\label{lem-2-2}`): `moebius_mul_additiveTransform_prime`,
  `moebius_mul_additiveTransform_prime_pow_of_one_lt`, `moebius_mul_additiveTransform_prime_pow`.
* Proposition 2.6 (`\label{prop-2-6}`): `moebius_mul_additiveTransform`,
  `moebius_mul_additiveTransform_of_powerful`, `moebius_mul_additiveTransform_of_isSquare`,
  `moebius_mul_additiveTransform_of_squarefree`, `moebius_mul_additiveTransform_of_map_one_eq_zero`.
* Remark on completely additive functions:
  `moebius_mul_additiveTransform_of_isCompletelyAdditive`.
* Proposition 2.7 (`\label{prop-2-7}`): `additiveTransform_id_pmul_apply`,
  `additiveTransform_id_pmul_of_isAdditive`.
* Main Theorem and Corollary 2.2 (`\label{cor-2-2}`): `moebius_mul_id_pmul_of_isAdditive`,
  `moebius_mul_id_pmul_of_isCompletelyAdditive`.
-/

public section

namespace Papers.arxiv_2312_08929

open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega ArithmeticFunction.Omega
  ArithmeticFunction.zeta

/-! ### Basic Dirichlet convolution evaluations on primes and prime powers -/

section BasicDirichletEvaluations

/-- Evaluation of a Dirichlet convolution `(f * g) (p ^ m)` at any prime power `p ^ m` as a sum
over `j ∈ Finset.range (m + 1)`. -/
theorem mul_apply_prime_pow_eq_sum_range {R : Type*} [Semiring R] {f g : ArithmeticFunction R}
    {p m : ℕ} (hp : p.Prime) :
    (f * g) (p ^ m) = ∑ j ∈ Finset.range (m + 1), f (p ^ j) * g (p ^ (m - j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun x y ↦ f x * g y,
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.pow_div hjm hp.pos]

/-- Evaluation of a Dirichlet convolution `(f * g) p` at any prime `p`. -/
theorem mul_apply_prime {R : Type*} [Semiring R] {f g : ArithmeticFunction R}
    {p : ℕ} (hp : p.Prime) : (f * g) p = f 1 * g p + f p * g 1 := by
  have h := mul_apply_prime_pow_eq_sum_range (f := f) (g := g) (m := 1) hp
  simp only [_root_.pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    tsub_zero, tsub_self, _root_.pow_zero] at h
  exact h

end BasicDirichletEvaluations

/-! ### Coprime convolution splitting and prime-factor expansion -/

section CoprimeAndFactorization

private lemma sum_divisorsAntidiagonal_mul_of_coprime {α : Type*} [AddCommMonoid α] {m n : ℕ}
    (hcop : m.Coprime n) (F : ℕ × ℕ → α) :
    ∑ z ∈ (m * n).divisorsAntidiagonal, F z =
      ∑ x ∈ m.divisorsAntidiagonal ×ˢ n.divisorsAntidiagonal,
        F (x.1.1 * x.2.1, x.1.2 * x.2.2) := by
  symm
  refine Finset.sum_nbij' (fun x ↦ (x.1.1 * x.2.1, x.1.2 * x.2.2))
    (fun z ↦ ((z.1.gcd m, z.2.gcd m), (z.1.gcd n, z.2.gcd n))) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hx
    simp only [mem_product, mem_divisorsAntidiagonal] at hx ⊢
    refine ⟨?_, mul_ne_zero hx.1.2 hx.2.2⟩
    calc
      a₁ * a₂ * (b₁ * b₂) = a₁ * b₁ * (a₂ * b₂) := mul_mul_mul_comm a₁ a₂ b₁ b₂
      _ = m * n := by rw [hx.1.1, hx.2.1]
  · rintro ⟨u, v⟩ hz
    simp only [mem_divisorsAntidiagonal] at hz
    refine mem_product.mpr ⟨mem_divisorsAntidiagonal.mpr
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hcop hz.1, left_ne_zero_of_mul hz.2⟩,
      mem_divisorsAntidiagonal.mpr
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hcop.symm (by rw [mul_comm n m, hz.1]),
        right_ne_zero_of_mul hz.2⟩⟩
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hx
    simp only [mem_product, mem_divisorsAntidiagonal] at hx
    rcases hx with ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩
    have hc11 : a₂.Coprime b₁ := hcop.coprime_mul_left.coprime_mul_right_right.symm
    have hc12 : a₁.Coprime b₂ := hcop.coprime_mul_right.coprime_mul_left_right
    ext <;> dsimp only
    · rw [Nat.gcd_mul_left, hc11.gcd_eq_one, mul_one]
    · rw [mul_comm a₁ b₁, Nat.gcd_mul_left, hc12.symm.gcd_eq_one, mul_one]
    · rw [mul_comm a₁ a₂, Nat.gcd_mul_left, hc12.gcd_eq_one, mul_one]
    · rw [mul_comm b₁ b₂, mul_comm a₂ b₂, Nat.gcd_mul_left, hc11.symm.gcd_eq_one, mul_one]
  · rintro ⟨u, v⟩ hz
    simp only [mem_divisorsAntidiagonal] at hz
    ext <;> dsimp only
    · rw [← hcop.gcd_mul u, ← hz.1, Nat.gcd_eq_left (dvd_mul_right u v)]
    · rw [← hcop.gcd_mul v, ← hz.1, Nat.gcd_eq_left (dvd_mul_left v u)]

/-- For any multiplicative function `f`, arbitrary `g`, and coprime `m, n : ℕ`,
`(f * Φ_g) (m * n) = (Id * f) n * (f * Φ_g) m + (Id * f) m * (f * Φ_g) n`. -/
theorem mul_additiveTransform_mul_of_coprime {R : Type*} [CommSemiring R]
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) {m n : ℕ} (hmn : m.Coprime n) :
    (f * additiveTransform g) (m * n) =
      ((ArithmeticFunction.id : ArithmeticFunction R) * f) n * (f * additiveTransform g) m +
        ((ArithmeticFunction.id : ArithmeticFunction R) * f) m * (f * additiveTransform g) n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hid (k : ℕ) :
      ∑ w ∈ k.divisorsAntidiagonal, (w.2 : R) * f w.1 =
        ((ArithmeticFunction.id : ArithmeticFunction R) * f) k := by
    rw [ArithmeticFunction.mul_apply, ← Nat.map_swap_divisorsAntidiagonal, Finset.sum_map]
    simp [natCoe_apply, ArithmeticFunction.id_apply]
  rw [ArithmeticFunction.mul_apply, sum_divisorsAntidiagonal_mul_of_coprime hmn]
  have hcongr : ∑ x ∈ m.divisorsAntidiagonal ×ˢ n.divisorsAntidiagonal,
      f (x.1.1 * x.2.1) * additiveTransform g (x.1.2 * x.2.2) =
      ∑ x ∈ m.divisorsAntidiagonal ×ˢ n.divisorsAntidiagonal,
        ((f x.1.1 * additiveTransform g x.1.2) * ((x.2.2 : R) * f x.2.1) +
          ((x.1.2 : R) * f x.1.1) * (f x.2.1 * additiveTransform g x.2.2)) := by
    refine Finset.sum_congr rfl fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hx ↦ ?_
    simp only [mem_product, mem_divisorsAntidiagonal] at hx
    have hcop_a : a₁.Coprime a₂ :=
      (hmn.coprime_dvd_left ⟨b₁, hx.1.1.symm⟩).coprime_dvd_right ⟨b₂, hx.2.1.symm⟩
    have hcop_b : b₁.Coprime b₂ :=
      (hmn.coprime_dvd_left ⟨a₁, by rw [mul_comm, hx.1.1]⟩).coprime_dvd_right
        ⟨a₂, by rw [mul_comm, hx.2.1]⟩
    rw [hf.map_mul_of_coprime hcop_a, additiveTransform_mul_of_coprime_ring g hcop_b]
    ring
  rw [hcongr, Finset.sum_add_distrib]
  congr 1
  · rw [← hid n, ArithmeticFunction.mul_apply, mul_comm, Finset.sum_mul_sum,
      ← Finset.sum_product']
  · rw [← hid m, ArithmeticFunction.mul_apply, Finset.sum_mul_sum, ← Finset.sum_product']

private lemma mul_additiveTransform_prod {R : Type*} [CommSemiring R]
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (s : Finset ℕ) (a : ℕ → ℕ)
    (hcop : (s : Set ℕ).Pairwise fun p q ↦ (a p).Coprime (a q)) :
    (f * additiveTransform g) (∏ p ∈ s, a p) =
      ∑ p ∈ s,
        (∏ q ∈ s.erase p, ((ArithmeticFunction.id : ArithmeticFunction R) * f) (a q)) *
          (f * additiveTransform g) (a p) := by
  classical
  have hidf : ((ArithmeticFunction.id : ArithmeticFunction R) * f).IsMultiplicative :=
    isMultiplicative_id.natCast.mul hf
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hcop_s : (s : Set ℕ).Pairwise fun x y ↦ (a x).Coprime (a y) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert p s))
    have hcop_prod : (a p).Coprime (∏ q ∈ s, a q) :=
      Nat.Coprime.prod_right fun q hq ↦
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self p s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hq))
          (ne_of_mem_of_not_mem hq hp).symm
    rw [Finset.prod_insert hp, mul_additiveTransform_mul_of_coprime hf hcop_prod,
      hidf.map_prod a s hcop_s, ih hcop_s, Finset.sum_insert hp, Finset.erase_insert hp,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqp : p ≠ q := (ne_of_mem_of_not_mem hq hp).symm
    have hp_not : p ∉ s.erase q := fun hmem ↦ hp (Finset.erase_subset q s hmem)
    rw [Finset.erase_insert_of_ne hqp, Finset.prod_insert hp_not, mul_assoc]

/-- Unconditional division-free prime-factor formula for `(f * additiveTransform g) n` when `f` is
multiplicative. -/
theorem mul_additiveTransform_eq_sum_erase {R : Type*} [CommSemiring R]
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (n : ℕ) :
    (f * additiveTransform g) n =
      ∑ p ∈ n.primeFactors,
        (∏ q ∈ n.primeFactors.erase p,
          ((ArithmeticFunction.id : ArithmeticFunction R) * f) (q ^ n.factorization q)) *
          (f * additiveTransform g) (p ^ n.factorization p) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization hn]
  refine mul_additiveTransform_prod hf n.primeFactors (fun p ↦ p ^ n.factorization p) ?_
  intro p hp q hq hpq
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

/-- Guarded quotient prime-factor formula for `(f * additiveTransform g) n` over a field `K` when
`((ArithmeticFunction.id : ArithmeticFunction K) * f) (p ^ n.factorization p) ≠ 0` for every prime
factor `p` of `n`. -/
theorem mul_additiveTransform_eq_mul_sum {K : Type*} [Field K]
    {f g : ArithmeticFunction K} (hf : f.IsMultiplicative) {n : ℕ}
    (hne : ∀ p ∈ n.primeFactors,
      ((ArithmeticFunction.id : ArithmeticFunction K) * f) (p ^ n.factorization p) ≠ 0) :
    (f * additiveTransform g) n =
      ((ArithmeticFunction.id : ArithmeticFunction K) * f) n *
        ∑ p ∈ n.primeFactors,
          (f * additiveTransform g) (p ^ n.factorization p) /
            ((ArithmeticFunction.id : ArithmeticFunction K) * f) (p ^ n.factorization p) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hidf : ((ArithmeticFunction.id : ArithmeticFunction K) * f).IsMultiplicative :=
    isMultiplicative_id.natCast.mul hf
  have hcop : (n.primeFactors : Set ℕ).Pairwise
      fun p q ↦ (p ^ n.factorization p).Coprime (q ^ n.factorization q) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hidf_n : ((ArithmeticFunction.id : ArithmeticFunction K) * f) n =
      ∏ q ∈ n.primeFactors,
        ((ArithmeticFunction.id : ArithmeticFunction K) * f) (q ^ n.factorization q) := by
    nth_rw 1 [Nat.prod_primeFactors_pow_factorization hn]
    exact hidf.map_prod _ n.primeFactors hcop
  rw [mul_additiveTransform_eq_sum_erase hf n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [hidf_n, ← Finset.mul_prod_erase n.primeFactors _ hp, mul_right_comm,
    mul_div_cancel₀ _ (hne p hp), mul_comm]

/-- Counterexample showing that the prime-factor quotient formula fails when the prime-power
nonvanishing guard is omitted: for `n = 6`, `g = ζ`, and the completely multiplicative function
`f : ArithmeticFunction ℝ` with `f 2 = -2` and `f 3 = 1`, we have `((id * f) 2) = 0`, so the
quotient formula gives `0` whereas `(f * additiveTransform g) 6 = 4`. -/
theorem exists_isMultiplicative_mul_additiveTransform_ne :
    ∃ f g : ArithmeticFunction ℝ, ∃ n : ℕ, 1 ≤ n ∧ f.IsMultiplicative ∧
      (f * additiveTransform g) n ≠
        ((ArithmeticFunction.id : ArithmeticFunction ℝ) * f) n *
          ∑ p ∈ n.primeFactors,
            (f * additiveTransform g) (p ^ n.factorization p) /
              ((ArithmeticFunction.id : ArithmeticFunction ℝ) * f) (p ^ n.factorization p) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun k ↦ if k = 0 then 0 else (-2 : ℝ) ^ k.factorization 2, by simp⟩
  let g : ArithmeticFunction ℝ := (ζ : ArithmeticFunction ℝ)
  have hf_mult : f.IsMultiplicative := by
    refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [f], fun {a b} ha hb _ ↦ ?_⟩
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [f, coe_mk, hab, ↓reduceIte, ha, hb, Nat.factorization_mul ha hb,
      Finsupp.add_apply, pow_add]
  have hf2 : f 2 = -2 := by simp [f, Nat.prime_two.factorization_self]
  have hf3 : f 3 = 1 := by
    have h32 : (3 : ℕ).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    simp [f, h32]
  have hidf2 : ((ArithmeticFunction.id : ArithmeticFunction ℝ) * f) 2 = 0 := by
    rw [mul_apply_prime Nat.prime_two]
    simp only [natCoe_apply, ArithmeticFunction.id_apply, Nat.cast_one, Nat.cast_ofNat,
      hf2, hf_mult.map_one]
    norm_num
  have hcop : Nat.Coprime 2 3 := by decide
  have hidf6 : ((ArithmeticFunction.id : ArithmeticFunction ℝ) * f) 6 = 0 := by
    have hidf : ((ArithmeticFunction.id : ArithmeticFunction ℝ) * f).IsMultiplicative :=
      isMultiplicative_id.natCast.mul hf_mult
    rw [show (6 : ℕ) = 2 * 3 by norm_num, hidf.map_mul_of_coprime hcop, hidf2, zero_mul]
  have hidf3 : ((ArithmeticFunction.id : ArithmeticFunction ℝ) * f) 3 = 4 := by
    rw [mul_apply_prime Nat.prime_three]
    simp only [natCoe_apply, ArithmeticFunction.id_apply, Nat.cast_one, Nat.cast_ofNat,
      hf3, hf_mult.map_one]
    norm_num
  have hfg2 : (f * additiveTransform g) 2 = 1 := by
    rw [mul_apply_prime Nat.prime_two, additiveTransform_prime g Nat.prime_two,
      additiveTransform_one g, hf_mult.map_one]
    simp [g]
  have hfg6 : (f * additiveTransform g) 6 = 4 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_additiveTransform_mul_of_coprime hf_mult hcop,
      hidf3, hidf2, hfg2]
    norm_num
  refine ⟨f, g, 6, by norm_num, hf_mult, ?_⟩
  rw [hfg6, hidf6, zero_mul]
  norm_num

end CoprimeAndFactorization

/-! ### Möbius convolutions with the additive transform -/

section MoebiusConvolutions

/-- Prime evaluation of `μ * additiveTransform f`:
`((μ : ArithmeticFunction R) * additiveTransform f) p = f p` for every prime `p`. -/
theorem moebius_mul_additiveTransform_prime {R : Type*} [Ring R]
    (f : ArithmeticFunction R) {p : ℕ} (hp : p.Prime) :
    ((μ : ArithmeticFunction R) * additiveTransform f) p = f p := by
  rw [mul_apply_prime hp, additiveTransform_prime f hp, additiveTransform_one f, mul_zero,
    add_zero, intCoe_apply, moebius_apply_one, Int.cast_one, one_mul]

/-- Higher prime-power evaluation of `μ * additiveTransform f`:
`((μ : ArithmeticFunction R) * additiveTransform f) (p ^ α) = f (p ^ α) - f (p ^ (α - 1))` for
every prime `p` and exponent `α > 1`. -/
theorem moebius_mul_additiveTransform_prime_pow_of_one_lt {R : Type*} [Ring R]
    (f : ArithmeticFunction R) {p α : ℕ} (hp : p.Prime) (hα : 1 < α) :
    ((μ : ArithmeticFunction R) * additiveTransform f) (p ^ α) =
      f (p ^ α) - f (p ^ (α - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ α)
  rw [mul_apply_prime_pow_eq_sum_range hp, show k + 2 + 1 = (k + 1) + 2 by omega,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : ∑ j ∈ Finset.range (k + 1),
      (μ : ArithmeticFunction R) (p ^ (j + 2)) *
        additiveTransform f (p ^ (k + 2 - (j + 2))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hμ : μ (p ^ (j + 2)) = 0 := by
      rw [moebius_apply_prime_pow hp (by omega)]
      simp
    simp [hμ]
  rw [htail, zero_add, _root_.pow_zero, _root_.pow_one, tsub_zero,
    additiveTransform_prime_pow f hp (by omega),
    additiveTransform_prime_pow f hp (by omega)]
  simp only [intCoe_apply, moebius_apply_one, Int.cast_one, one_mul,
    moebius_apply_prime hp, Int.cast_neg, neg_one_mul]
  rw [add_comm, sub_eq_add_neg]

/-- Combined prime-power evaluation of `μ * additiveTransform f` for every prime `p` and
`α ≠ 0`. -/
theorem moebius_mul_additiveTransform_prime_pow {R : Type*} [Ring R]
    (f : ArithmeticFunction R) {p α : ℕ} (hp : p.Prime) (hα : α ≠ 0) :
    ((μ : ArithmeticFunction R) * additiveTransform f) (p ^ α) =
      if 1 < α then f (p ^ α) - f (p ^ (α - 1)) else f p := by
  split_ifs with hlt
  · exact moebius_mul_additiveTransform_prime_pow_of_one_lt f hp hlt
  · have hα1 : α = 1 := by omega
    subst hα1
    rw [_root_.pow_one]
    exact moebius_mul_additiveTransform_prime f hp

/-- Over any commutative ring `R`, `(ArithmeticFunction.id * μ) n = n.totient` for all `n`. -/
theorem id_mul_moebius_apply {R : Type*} [CommRing R] (n : ℕ) :
    ((ArithmeticFunction.id : ArithmeticFunction R) * (μ : ArithmeticFunction R)) n =
      (n.totient : R) := by
  let tot : ArithmeticFunction R := ⟨fun k ↦ (k.totient : R), by simp⟩
  have htot_mul_zeta :
      tot * (ζ : ArithmeticFunction R) = (ArithmeticFunction.id : ArithmeticFunction R) := by
    ext k
    rw [coe_mul_zeta_apply]
    simp only [tot, coe_mk, natCoe_apply, ArithmeticFunction.id_apply]
    rw [← Nat.cast_sum, Nat.sum_totient k]
  have hmul :
      (ArithmeticFunction.id : ArithmeticFunction R) * (μ : ArithmeticFunction R) = tot := by
    rw [← htot_mul_zeta, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
  rw [hmul]
  rfl

private lemma cast_totient_prime_pow {K : Type*} [Ring K] {p α : ℕ} (hp : p.Prime)
    (hα : α ≠ 0) :
    ((p ^ α).totient : K) = (p ^ α : K) - (p ^ (α - 1) : K) := by
  have hpos : 0 < α := Nat.pos_of_ne_zero hα
  have hle : p ^ (α - 1) ≤ p ^ α := Nat.pow_le_pow_right hp.pos (Nat.sub_le α 1)
  have hnat : (p ^ α).totient = p ^ α - p ^ (α - 1) := by
    rw [Nat.totient_prime_pow hp hpos, Nat.mul_sub_left_distrib, mul_one,
      ← _root_.pow_succ, Nat.sub_add_cancel hpos]
  rw [hnat, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]

/-- General formula for `(μ * additiveTransform f) n` over any characteristic-zero field `K` and
arbitrary `n : ℕ`. -/
theorem moebius_mul_additiveTransform {K : Type*} [Field K] [CharZero K]
    (f : ArithmeticFunction K) (n : ℕ) :
    ((μ : ArithmeticFunction K) * additiveTransform f) n =
      (n.totient : K) * ∑ p ∈ n.primeFactors,
        if 1 < n.factorization p then
          (f (p ^ n.factorization p) - f (p ^ (n.factorization p - 1))) /
            ((p ^ n.factorization p : K) - (p ^ (n.factorization p - 1) : K))
        else f p / ((p : K) - 1) := by
  have hne : ∀ p ∈ n.primeFactors,
      ((ArithmeticFunction.id : ArithmeticFunction K) * (μ : ArithmeticFunction K))
        (p ^ n.factorization p) ≠ 0 := by
    intro p hp
    have hα : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpow_pos : 0 < p ^ n.factorization p := pow_pos hp_prime.pos _
    rw [id_mul_moebius_apply]
    exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hpow_pos).ne'
  rw [mul_additiveTransform_eq_mul_sum isMultiplicative_moebius.intCast hne,
    id_mul_moebius_apply]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hα : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  rw [moebius_mul_additiveTransform_prime_pow f hp_prime hα, id_mul_moebius_apply,
    cast_totient_prime_pow hp_prime hα]
  split_ifs with hlt
  · rfl
  · have hα1 : n.factorization p = 1 := by omega
    simp [hα1]

/-- Powerful-number form for `(μ * additiveTransform f) n`: when every prime factor `p` of `n` has
multiplicity at least `2`, the `1 < n.factorization p` branch holds for every summand. -/
theorem moebius_mul_additiveTransform_of_powerful {K : Type*} [Field K] [CharZero K]
    (f : ArithmeticFunction K) {n : ℕ} (hn : ∀ p ∈ n.primeFactors, 1 < n.factorization p) :
    ((μ : ArithmeticFunction K) * additiveTransform f) n =
      (n.totient : K) * ∑ p ∈ n.primeFactors,
        (f (p ^ n.factorization p) - f (p ^ (n.factorization p - 1))) /
          ((p ^ n.factorization p : K) - (p ^ (n.factorization p - 1) : K)) := by
  rw [moebius_mul_additiveTransform]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  exact ite_eq_left_iff.mpr fun h ↦ absurd (hn p hp) h

/-- Perfect-square evaluation of `(μ * additiveTransform f) n`. -/
theorem moebius_mul_additiveTransform_of_isSquare {K : Type*} [Field K] [CharZero K]
    (f : ArithmeticFunction K) {n : ℕ} (hn : IsSquare n) :
    ((μ : ArithmeticFunction K) * additiveTransform f) n =
      (n.totient : K) * ∑ p ∈ n.primeFactors,
        (f (p ^ n.factorization p) - f (p ^ (n.factorization p - 1))) /
          ((p ^ n.factorization p : K) - (p ^ (n.factorization p - 1) : K)) := by
  refine moebius_mul_additiveTransform_of_powerful f fun p hp ↦ ?_
  rcases hn with ⟨m, rfl⟩
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hp
  have hmem : p ∈ m.primeFactors := by
    rwa [Nat.primeFactors_mul hm0 hm0, Finset.union_self] at hp
  have hm_pos : 0 < m.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hmem))
  rw [Nat.factorization_mul hm0 hm0, Finsupp.add_apply]
  omega

/-- Squarefree evaluation of `(μ * additiveTransform f) n`. -/
theorem moebius_mul_additiveTransform_of_squarefree {K : Type*} [Field K] [CharZero K]
    (f : ArithmeticFunction K) {n : ℕ} (hn : Squarefree n) :
    ((μ : ArithmeticFunction K) * additiveTransform f) n =
      (n.totient : K) * ∑ p ∈ n.primeFactors, f p / ((p : K) - 1) := by
  rw [moebius_mul_additiveTransform]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hn.natFactorization_le_one p))

/-- Unified evaluation of `(μ * additiveTransform f) n` when `f 1 = 0`, valid for all `n : ℕ`
without square or squarefree restrictions. -/
theorem moebius_mul_additiveTransform_of_map_one_eq_zero {K : Type*} [Field K] [CharZero K]
    {f : ArithmeticFunction K} (hf1 : f 1 = 0) (n : ℕ) :
    ((μ : ArithmeticFunction K) * additiveTransform f) n =
      (n.totient : K) * ∑ p ∈ n.primeFactors,
        (f (p ^ n.factorization p) - f (p ^ (n.factorization p - 1))) /
          ((p ^ n.factorization p : K) - (p ^ (n.factorization p - 1) : K)) := by
  rw [moebius_mul_additiveTransform]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hα : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  split_ifs with hlt
  · rfl
  · have hα1 : n.factorization p = 1 := by omega
    simp [hα1, hf1]

/-- Repaired remark for completely additive functions `f`: restores the missing factor
`n.totient` in `(μ * Φ_f) n`. -/
theorem moebius_mul_additiveTransform_of_isCompletelyAdditive {K : Type*} [Field K] [CharZero K]
    {f : ArithmeticFunction K} (hf : f.IsCompletelyAdditive) (n : ℕ) :
    ((μ : ArithmeticFunction K) * additiveTransform f) n =
      (n.totient : K) * ∑ p ∈ n.primeFactors,
        f p / ((p ^ n.factorization p : K) - (p ^ (n.factorization p - 1) : K)) := by
  rw [moebius_mul_additiveTransform_of_map_one_eq_zero hf.map_one]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hα : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  rw [hf.map_pow hp_prime.ne_zero (n.factorization p),
    hf.map_pow hp_prime.ne_zero (n.factorization p - 1), nsmul_eq_mul, nsmul_eq_mul]
  have hsub : (n.factorization p : K) - ((n.factorization p - 1 : ℕ) : K) = 1 := by
    have h1 : 1 ≤ n.factorization p := Nat.pos_of_ne_zero hα
    rw [Nat.cast_sub h1, Nat.cast_one]
    ring
  rw [← sub_mul, hsub, one_mul]

/-- Counterexample showing that `(μ * additiveTransform f) n` does not equal the unscaled prime
sum without the leading `φ(n)` factor: for `f = (Ω : ArithmeticFunction ℝ)` and `n = 6`,
`((μ : ArithmeticFunction ℝ) * Φ_Ω) 6 = 3` whereas the sum without `φ(6) = 2` equals `3 / 2`. -/
theorem exists_isCompletelyAdditive_moebius_mul_additiveTransform_ne :
    ∃ f : ArithmeticFunction ℝ, ∃ n : ℕ, 1 ≤ n ∧ f.IsCompletelyAdditive ∧
      ((μ : ArithmeticFunction ℝ) * additiveTransform f) n ≠
        ∑ p ∈ n.primeFactors,
          f p / ((p ^ n.factorization p : ℝ) - (p ^ (n.factorization p - 1) : ℝ)) := by
  let f : ArithmeticFunction ℝ := (Ω : ArithmeticFunction ℕ)
  have hf_ca : f.IsCompletelyAdditive := isCompletelyAdditive_cardFactors.natCast
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]
    ext x; simp
  have hf2 : f 2 = 1 := by simp [f, cardFactors_apply_prime Nat.prime_two]
  have hf3 : f 3 = 1 := by simp [f, cardFactors_apply_prime Nat.prime_three]
  have hfac2 : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have hfac3 : (6 : ℕ).factorization 3 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide),
      Nat.prime_three.factorization_self]
  have htot6 : (6 : ℕ).totient = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.totient_mul (by decide),
      Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three]
  have hsum : ∑ p ∈ (6 : ℕ).primeFactors,
      f p / ((p ^ (6 : ℕ).factorization p : ℝ) - (p ^ ((6 : ℕ).factorization p - 1) : ℝ)) =
      3 / 2 := by
    rw [hpf6, Finset.sum_pair (by decide), hfac2, hfac3, hf2, hf3]
    norm_num
  refine ⟨f, 6, by norm_num, hf_ca, ?_⟩
  rw [moebius_mul_additiveTransform_of_isCompletelyAdditive hf_ca 6, hsum, htot6]
  norm_num

end MoebiusConvolutions

/-! ### Additive transform of `Id · f` and Möbius convolution formulas -/

section MainTheoremAndCorollaries

/-- Pointwise identity `additiveTransform ((ArithmeticFunction.id : ArithmeticFunction R).pmul f) n
= (n : R) * f n` for any additive `f : ArithmeticFunction R`. -/
theorem additiveTransform_id_pmul_apply {R : Type*} [CommSemiring R]
    {f : ArithmeticFunction R} (hf : f.IsAdditive) (n : ℕ) :
    additiveTransform ((ArithmeticFunction.id : ArithmeticFunction R).pmul f) n =
      (n : R) * f n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [additiveTransform_apply]
  have hsum :
      (∑ p ∈ n.primeFactors,
          (n / p ^ n.factorization p) •
            ((ArithmeticFunction.id : ArithmeticFunction R).pmul f) (p ^ n.factorization p)) =
        ∑ p ∈ n.primeFactors, (n : R) * f (p ^ n.factorization p) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hn_eq :
        ((n / p ^ n.factorization p : ℕ) : R) * (p ^ n.factorization p : R) = (n : R) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    rw [nsmul_eq_mul, pmul_apply, natCoe_apply, ArithmeticFunction.id_apply, Nat.cast_pow,
      ← mul_assoc, hn_eq]
  rw [hsum, ← Finset.mul_sum, ← hf.sum_primeFactors hn]

/-- Function-equality identity
`additiveTransform ((ArithmeticFunction.id : ArithmeticFunction R).pmul f) = id.pmul f` for any
additive `f : ArithmeticFunction R`. -/
theorem additiveTransform_id_pmul_of_isAdditive {R : Type*} [CommSemiring R]
    {f : ArithmeticFunction R} (hf : f.IsAdditive) :
    additiveTransform ((ArithmeticFunction.id : ArithmeticFunction R).pmul f) =
      (ArithmeticFunction.id : ArithmeticFunction R).pmul f := by
  ext n
  rw [additiveTransform_id_pmul_apply hf n, pmul_apply, natCoe_apply, ArithmeticFunction.id_apply]

/-- For any additive `f : ArithmeticFunction K` over a characteristic-zero field `K` and any
`n : ℕ`,
`(μ * (Id · f)) n =`
`φ(n) * f n + φ(n) * ∑ p ∈ n.primeFactors, (f (p ^ α) - f (p ^ (α - 1))) / (p - 1)`. -/
theorem moebius_mul_id_pmul_of_isAdditive {K : Type*} [Field K] [CharZero K]
    {f : ArithmeticFunction K} (hf : f.IsAdditive) (n : ℕ) :
    ((μ : ArithmeticFunction K) * ((ArithmeticFunction.id : ArithmeticFunction K).pmul f)) n =
      (n.totient : K) * f n +
        (n.totient : K) * ∑ p ∈ n.primeFactors,
          (f (p ^ n.factorization p) - f (p ^ (n.factorization p - 1))) / ((p : K) - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let g : ArithmeticFunction K := (ArithmeticFunction.id : ArithmeticFunction K).pmul f
  have hg1 : g 1 = 0 := by simp [g, hf.map_one]
  rw [← additiveTransform_id_pmul_of_isAdditive hf,
    moebius_mul_additiveTransform_of_map_one_eq_zero hg1 n]
  have hsum : ∑ p ∈ n.primeFactors,
      (g (p ^ n.factorization p) - g (p ^ (n.factorization p - 1))) /
        ((p ^ n.factorization p : K) - (p ^ (n.factorization p - 1) : K)) =
      ∑ p ∈ n.primeFactors,
        (f (p ^ n.factorization p) +
          (f (p ^ n.factorization p) - f (p ^ (n.factorization p - 1))) / ((p : K) - 1)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hα : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
    have h1α : 1 ≤ n.factorization p := Nat.pos_of_ne_zero hα
    have hp_sub : (p : K) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hp_prime.ne_one)
    have hpow_ne : (p ^ (n.factorization p - 1) : K) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
    have hpow_mul :
        (p ^ n.factorization p : K) = (p ^ (n.factorization p - 1) : K) * (p : K) := by
      rw [← _root_.pow_succ, Nat.sub_add_cancel h1α]
    have hden_ne : (p ^ n.factorization p : K) - (p ^ (n.factorization p - 1) : K) ≠ 0 := by
      rw [hpow_mul]
      have : (p ^ (n.factorization p - 1) : K) * (p : K) - (p ^ (n.factorization p - 1) : K) =
          (p ^ (n.factorization p - 1) : K) * ((p : K) - 1) := by ring
      rw [this]
      exact mul_ne_zero hpow_ne hp_sub
    simp only [g, pmul_apply, natCoe_apply, ArithmeticFunction.id_apply, Nat.cast_pow]
    field_simp
    rw [hpow_mul]
    ring
  rw [hsum, Finset.sum_add_distrib, mul_add, ← hf.sum_primeFactors hn]

/-- Counterexample showing that `(μ * Φ_{Id · f}) n` does not equal `n * f n` in general
(in contrast to `Φ_{Id · f}(n) = n * f n`): for `f = Ω` and `n = 6`,
`((μ : ArithmeticFunction ℝ) * Φ_{Id · Ω}) 6 = 7 ≠ 12 = 6 * Ω 6`. -/
theorem exists_isAdditive_moebius_mul_additiveTransform_id_pmul_ne :
    ∃ f : ArithmeticFunction ℝ, ∃ n : ℕ, 1 ≤ n ∧ f.IsAdditive ∧
      ((μ : ArithmeticFunction ℝ) *
        additiveTransform ((ArithmeticFunction.id : ArithmeticFunction ℝ).pmul f)) n ≠
        (n : ℝ) * f n := by
  let f : ArithmeticFunction ℝ := (Ω : ArithmeticFunction ℕ)
  have hf_ca : f.IsCompletelyAdditive := isCompletelyAdditive_cardFactors.natCast
  have hf_add : f.IsAdditive := hf_ca.isAdditive
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]
    ext x; simp
  have hf2 : f 2 = 1 := by simp [f, cardFactors_apply_prime Nat.prime_two]
  have hf3 : f 3 = 1 := by simp [f, cardFactors_apply_prime Nat.prime_three]
  have hf6 : f 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, hf_ca.map_mul (by decide) (by decide), hf2, hf3]
    norm_num
  have htot6 : (6 : ℕ).totient = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.totient_mul (by decide),
      Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three]
  have hlhs :
      ((μ : ArithmeticFunction ℝ) *
        additiveTransform ((ArithmeticFunction.id : ArithmeticFunction ℝ).pmul f)) 6 = 7 := by
    rw [additiveTransform_id_pmul_of_isAdditive hf_add,
      moebius_mul_id_pmul_of_isAdditive hf_add 6]
    have hfac2 : (6 : ℕ).factorization 2 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    have hfac3 : (6 : ℕ).factorization 3 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide),
        Nat.prime_three.factorization_self]
    rw [hpf6, Finset.sum_pair (by decide), hfac2, hfac3]
    norm_num [hf2, hf3, hf6, htot6, hf_add.map_one]
  refine ⟨f, 6, by norm_num, hf_add, ?_⟩
  rw [hlhs, hf6]
  norm_num

/-- For any completely additive `f : ArithmeticFunction K` over a characteristic-zero field `K`
and any `n : ℕ`,
`(μ * (Id · f)) n = φ(n) * f n + φ(n) * ∑ p ∈ n.primeFactors, f p / (p - 1)`. -/
theorem moebius_mul_id_pmul_of_isCompletelyAdditive {K : Type*} [Field K] [CharZero K]
    {f : ArithmeticFunction K} (hf : f.IsCompletelyAdditive) (n : ℕ) :
    ((μ : ArithmeticFunction K) * ((ArithmeticFunction.id : ArithmeticFunction K).pmul f)) n =
      (n.totient : K) * f n + (n.totient : K) * ∑ p ∈ n.primeFactors, f p / ((p : K) - 1) := by
  rw [moebius_mul_id_pmul_of_isAdditive hf.isAdditive n]
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hα : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  rw [hf.map_pow hp_prime.ne_zero (n.factorization p),
    hf.map_pow hp_prime.ne_zero (n.factorization p - 1), nsmul_eq_mul, nsmul_eq_mul]
  have hsub : (n.factorization p : K) - ((n.factorization p - 1 : ℕ) : K) = 1 := by
    have h1 : 1 ≤ n.factorization p := Nat.pos_of_ne_zero hα
    rw [Nat.cast_sub h1, Nat.cast_one]
    ring
  rw [← sub_mul, hsub, one_mul]

private lemma primeFactors_twelve : (12 : ℕ).primeFactors = {2, 3} := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_pow 2 (by decide),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  ext x; simp

private lemma factorization_twelve_two : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by decide)]

private lemma factorization_twelve_three : (12 : ℕ).factorization 3 = 1 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide), smul_zero, zero_add,
    Nat.prime_three.factorization_self]

private lemma totient_twelve : (12 : ℕ).totient = 4 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.totient_mul (by decide),
    Nat.totient_prime_pow Nat.prime_two (by decide), Nat.totient_prime Nat.prime_three]
  norm_num

/-- Intended-domain check at `n = 12` over `ℂ` for `f = ω` (strictly additive, not completely
additive), verifying both `1 < 12.factorization 2` and `12.factorization 3 = 1`:
`((μ : ArithmeticFunction ℂ) * (Id · ω)) 12 = 10` and `((μ : ArithmeticFunction ℂ) * Φ_ω) 12 = 2`.
-/
theorem moebius_mul_id_pmul_cardDistinctFactors_twelve :
    let f : ArithmeticFunction ℂ := (ω : ArithmeticFunction ℕ)
    f.IsAdditive ∧ ¬ f.IsCompletelyAdditive ∧
      ((μ : ArithmeticFunction ℂ) * ((ArithmeticFunction.id : ArithmeticFunction ℂ).pmul f)) 12 =
        10 ∧
      ((μ : ArithmeticFunction ℂ) * additiveTransform f) 12 = 2 := by
  let f : ArithmeticFunction ℂ := (ω : ArithmeticFunction ℕ)
  have hf_add : f.IsAdditive := isAdditive_cardDistinctFactors.natCast
  have hf_not_ca : ¬ f.IsCompletelyAdditive := by
    intro h
    have h22 := h.map_mul (by decide : 2 ≠ 0) (by decide : 2 ≠ 0)
    have h4 : ω (2 * 2) = 1 :=
      cardDistinctFactors_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)
    have h2 : ω 2 = 1 := cardDistinctFactors_apply_prime Nat.prime_two
    simp only [f, natCoe_apply, h4, h2, Nat.cast_one] at h22
    norm_num at h22
  have hf2 : f 2 = 1 := by simp [f, cardDistinctFactors_apply_prime Nat.prime_two]
  have hf3 : f 3 = 1 := by simp [f, cardDistinctFactors_apply_prime Nat.prime_three]
  have hf4 : f 4 = 1 := by
    simpa [f] using
      congrArg (Nat.cast : ℕ → ℂ)
        (cardDistinctFactors_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0))
  have hf12 : f 12 = 2 := by
    rw [show (12 : ℕ) = 4 * 3 by norm_num,
      hf_add.map_mul_of_coprime (by decide) (by decide) (by decide), hf4, hf3]
    norm_num
  refine ⟨hf_add, hf_not_ca, ?_, ?_⟩
  · rw [moebius_mul_id_pmul_of_isAdditive hf_add 12, primeFactors_twelve,
      Finset.sum_pair (by decide), factorization_twelve_two, factorization_twelve_three,
      totient_twelve, hf12]
    norm_num [hf4, hf2, hf3, hf_add.map_one]
  · rw [moebius_mul_additiveTransform f 12, primeFactors_twelve, Finset.sum_pair (by decide),
      factorization_twelve_two, factorization_twelve_three, totient_twelve]
    norm_num [hf4, hf2, hf3]

/-- Intended-domain check at `n = 12` over `ℂ` for the completely additive function `f = Ω`,
evaluating `((μ : ArithmeticFunction ℂ) * (Id · Ω)) 12 = 18`. -/
theorem moebius_mul_id_pmul_cardFactors_twelve :
    let f : ArithmeticFunction ℂ := (Ω : ArithmeticFunction ℕ)
    f.IsCompletelyAdditive ∧
      ((μ : ArithmeticFunction ℂ) * ((ArithmeticFunction.id : ArithmeticFunction ℂ).pmul f)) 12 =
        18 := by
  let f : ArithmeticFunction ℂ := (Ω : ArithmeticFunction ℕ)
  have hf_ca : f.IsCompletelyAdditive := isCompletelyAdditive_cardFactors.natCast
  have hf2 : f 2 = 1 := by simp [f, cardFactors_apply_prime Nat.prime_two]
  have hf3 : f 3 = 1 := by simp [f, cardFactors_apply_prime Nat.prime_three]
  have hf12 : f 12 = 3 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, hf_ca.map_mul (by decide) (by decide),
      hf_ca.map_pow (by decide) 2, nsmul_eq_mul, hf2, hf3]
    norm_num
  refine ⟨hf_ca, ?_⟩
  rw [moebius_mul_id_pmul_of_isCompletelyAdditive hf_ca 12, primeFactors_twelve,
    Finset.sum_pair (by decide), totient_twelve, hf12, hf2, hf3]
  norm_num

/-- Intended-domain check at `n = 12` over `ℝ` for `ArithmeticFunction.log`:
`((μ : ArithmeticFunction ℝ) * (Id · log)) 12 =`
`4 * Real.log 12 + 4 * (Real.log 2 + Real.log 3 / 2)`. -/
theorem moebius_mul_id_pmul_log_twelve :
    ((μ : ArithmeticFunction ℝ) *
      ((ArithmeticFunction.id : ArithmeticFunction ℝ).pmul ArithmeticFunction.log)) 12 =
      4 * Real.log 12 + 4 * (Real.log 2 + Real.log 3 / 2) := by
  rw [moebius_mul_id_pmul_of_isCompletelyAdditive isCompletelyAdditive_log 12,
    primeFactors_twelve, Finset.sum_pair (by decide), totient_twelve]
  simp only [log_apply, Nat.cast_ofNat]
  norm_num

end MainTheoremAndCorollaries

end Papers.arxiv_2312_08929

end
