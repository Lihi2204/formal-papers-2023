module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, "A New Lower Bound in the
   $abc$ Conjecture", arXiv:2301.11056 (v2), https://arxiv.org/abs/2301.11056v2, DOI:
   https://doi.org/10.4153/S0008439523000784. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.RankinL1
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Index

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# The Odd Prime Number Lattice and Kernel Sublattices

This module formalizes the lattice-theoretic preliminaries of Curtis Bright,
*A new lower bound in the $abc$ conjecture* (`arXiv:2301.11056`, Section 1 and
Subsections 2.1–2.2):

1. **$abc$ triples (`IsAbcTriple`)**: positive coprime integers `a + b = c`, with global GCD and
   pairwise coprimality properties.
2. **Rational height (`ratHeight`)**: the naive multiplicative height $h(p/q) = \max\{|p|, |q|\}$ of
   a reduced rational number.
3. **Odd prime enumeration (`oddPrime`)**: $p_i$ defined as `Nat.nth Nat.Prime (i + 1)`
   ($p_0 = 3, p_1 = 5, \dots$), together with primality, oddness, lower bound $3 \le p_i$, and
   strict monotonicity.
4. **The odd prime number lattice (`oddPrimeBasisVec`, `oddPrimeLattice`, `oddPrimeCoordEquiv`)**:
   the rank-$n$ sublattice $L_n \subset \mathbb{R}^{n+1}$ spanned over $\mathbb{Z}$ by
   $\mathbf{b}_{i+1} = (\dots, \log p_i, \dots, \log p_i)$.
5. **Isomorphism with $\{p_1, \dots, p_n\}$-units and height identity (`posOddPrimeUnits`,
   `oddPrimeLatticeMulEquiv`, `l1Norm_oddPrimeCoordEquiv_eq_two_mul_log_ratHeight`)**: the
   multiplicative isomorphism $L_n \simeq \langle p_1, \dots, p_n \rangle \le \mathbb{Q}^\times$
   and the $\ell_1$-norm height formula $\|\mathbf{x}\|_1 = 2 \log h(p/q)$.
6. **The kernel sublattice (`oddPrimeModHom`, `kernelSublattice`,
   `zmod_two_pow_units_generated_by_three_five`, `oddPrimeModHom_surjective`,
   `relIndex_kernelSublattice`)**: modular reduction modulo $2^m$, generation of
   $(\mathbb{Z}/2^m\mathbb{Z})^\times$ by $3$ and $5$ for $m \ge 1$, and the index formula
   $[L_n : L_{n,m}] = 2^{m-1}$ for $n \ge 2$ and $m \ge 1$.

## Main declarations

- `IsAbcTriple`, `isAbcTriple_def`, `isAbcTriple_iff`, `IsAbcTriple.gcd_eq_one`,
  `IsAbcTriple.pairwise_coprime`
- `ratHeight`, `ratHeight_def`, `ratHeight_pos`, `ratHeight_inv`
- `oddPrime`, `oddPrime_def`, `oddPrime_zero`, `oddPrime_one`, `oddPrime_prime`, `oddPrime_odd`,
  `three_le_oddPrime`, `oddPrime_strictMono`, `oddPrime_injective`, `log_oddPrime_pos`,
  `one_le_log_oddPrime`, `oddPrime_coprime_two_pow`
- `oddPrimeBasisVec`, `oddPrimeBasisVec_def`, `oddPrimeLattice`, `oddPrimeLattice_def`,
  `linearIndependent_oddPrimeBasisVec`, `oddPrimeCoordEquiv`
- `posOddPrimeUnits`, `posOddPrimeUnits_def`, `oddPrimeLatticeMulEquiv`,
  `l1Norm_oddPrimeCoordEquiv_eq_two_mul_log_ratHeight`
- `oddPrimeModHom`, `kernelSublattice`, `kernelSublattice_def`,
  `zmod_two_pow_units_generated_by_three_five`, `oddPrimeModHom_surjective`,
  `relIndex_kernelSublattice`

## Source correspondence

- `abc-lower-clean.tex`, Section 1: `IsAbcTriple`
- `abc-lower-clean.tex`, Section 2: `ratHeight`
- `abc-lower-clean.tex`, Subsection 2.1:
  `oddPrime`, `oddPrimeBasisVec`, `oddPrimeLattice`, `oddPrimeCoordEquiv`, `posOddPrimeUnits`,
  `oddPrimeLatticeMulEquiv`, `l1Norm_oddPrimeCoordEquiv_eq_two_mul_log_ratHeight`
- `abc-lower-clean.tex`, Subsection 2.2:
  `oddPrimeModHom`, `kernelSublattice`, `zmod_two_pow_units_generated_by_three_five`,
  `oddPrimeModHom_surjective`, `relIndex_kernelSublattice`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_11056

open Finset Module Submodule

/-! ### $abc$ Triples -/

/-- A triple `(a, b, c)` of positive natural numbers is an $abc$ triple if `a + b = c` and
`Nat.Coprime a b`. -/
def IsAbcTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧ Nat.Coprime a b

/-- Definitional unfolding of `IsAbcTriple`. -/
theorem isAbcTriple_def (a b c : ℕ) :
    IsAbcTriple a b c ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧ Nat.Coprime a b :=
  Iff.rfl

/-- Characterization of `IsAbcTriple`. -/
@[simp, grind =]
theorem isAbcTriple_iff (a b c : ℕ) :
    IsAbcTriple a b c ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧ Nat.Coprime a b :=
  Iff.rfl

/-- The three entries of an $abc$ triple have greatest common divisor `1`. -/
theorem IsAbcTriple.gcd_eq_one {a b c : ℕ} (h : IsAbcTriple a b c) :
    Nat.gcd a (Nat.gcd b c) = 1 := by
  rw [← Nat.gcd_assoc, h.2.2.2.2, Nat.gcd_one_left]

/-- The entries of an $abc$ triple are pairwise coprime. -/
theorem IsAbcTriple.pairwise_coprime {a b c : ℕ} (h : IsAbcTriple a b c) :
    Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c := by
  obtain ⟨-, -, -, habc, hab⟩ := h
  refine ⟨hab, ?_, ?_⟩
  · rw [← habc]
    exact (Nat.coprime_add_self_left.mpr hab).symm
  · rw [← habc, add_comm]
    exact Nat.coprime_add_self_right.mpr hab

/-! ### Rational Height -/

/-- The naive multiplicative height `max |p| |q|` of a reduced rational number `r = p / q`. -/
def ratHeight (r : ℚ) : ℕ :=
  max r.num.natAbs r.den

/-- Definitional equation for `ratHeight`. -/
@[simp]
theorem ratHeight_def (r : ℚ) : ratHeight r = max r.num.natAbs r.den :=
  rfl

/-- The height of every rational number is strictly positive. -/
theorem ratHeight_pos (r : ℚ) : 0 < ratHeight r :=
  lt_max_of_lt_right r.pos

/-- Inversion preserves the rational height. -/
theorem ratHeight_inv (r : ℚ) : ratHeight r⁻¹ = ratHeight r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [ratHeight_def, ratHeight_def, Rat.num_inv, Rat.den_inv]
    simp only [Rat.num_ne_zero.mpr hr, ↓reduceIte, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_sign, one_mul, Nat.max_comm]

private theorem ratHeight_div_of_coprime {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) :
    ratHeight ((p : ℚ) / (q : ℚ)) = max p q := by
  let r : ℚ := Rat.mk' (p : ℤ) q hq.ne' (by simpa using hpq)
  have hdiv : (p : ℚ) / (q : ℚ) = r := by
    simpa [r] using Rat.num_div_den r
  rw [hdiv, ratHeight_def]
  rfl

/-! ### Odd Prime Enumeration -/

/-- The `i`-th odd prime number `p_{i+1}`, indexed from `oddPrime 0 = 3`. -/
noncomputable def oddPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i + 1)

/-- Definitional equation for `oddPrime`. -/
theorem oddPrime_def (i : ℕ) : oddPrime i = Nat.nth Nat.Prime (i + 1) :=
  rfl

/-- The initial odd prime (`i = 0`) is `3`. -/
@[simp]
theorem oddPrime_zero : oddPrime 0 = 3 := by
  have hp : Nat.Prime 3 := by decide
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  rw [oddPrime_def, zero_add, ← hc, Nat.nth_count hp]

/-- The second odd prime (`i = 1`) is `5`. -/
@[simp]
theorem oddPrime_one : oddPrime 1 = 5 := by
  have hp : Nat.Prime 5 := by decide
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  rw [oddPrime_def, show (1 : ℕ) + 1 = 2 from rfl, ← hc, Nat.nth_count hp]

/-- Every value of `oddPrime` is prime. -/
theorem oddPrime_prime (i : ℕ) : (oddPrime i).Prime :=
  Nat.prime_nth_prime (i + 1)

/-- Strict monotonicity of `oddPrime`. -/
theorem oddPrime_strictMono : StrictMono oddPrime :=
  fun _ _ h ↦ Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_right h 1)

/-- Injectivity of `oddPrime`. -/
theorem oddPrime_injective : Function.Injective oddPrime :=
  oddPrime_strictMono.injective

/-- Every odd prime is at least `3`. -/
theorem three_le_oddPrime (i : ℕ) : 3 ≤ oddPrime i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · exact le_of_lt (oddPrime_zero ▸ oddPrime_strictMono hi)

/-- Every value of `oddPrime` is odd. -/
theorem oddPrime_odd (i : ℕ) : Odd (oddPrime i) :=
  (oddPrime_prime i).odd_of_ne_two (by have := three_le_oddPrime i; omega)

/-- The natural logarithm of every odd prime is strictly positive. -/
theorem log_oddPrime_pos (i : ℕ) : 0 < Real.log (oddPrime i) := by
  have h3 : (3 : ℝ) ≤ oddPrime i := by exact_mod_cast three_le_oddPrime i
  exact Real.log_pos (by linarith)

/-- The natural logarithm of every odd prime is at least `1`. -/
theorem one_le_log_oddPrime (i : ℕ) : 1 ≤ Real.log (oddPrime i) := by
  have h3 : (3 : ℝ) ≤ oddPrime i := by exact_mod_cast three_le_oddPrime i
  have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (hexp.le.trans h3)

/-- Every odd prime is coprime to `2 ^ m`. -/
theorem oddPrime_coprime_two_pow (i m : ℕ) : Nat.Coprime (oddPrime i) (2 ^ m) :=
  (oddPrime_odd i).coprime_two_right.pow_right m

/-! ### The Odd Prime Number Lattice -/

/-- The `i`-th generator `b_{i+1} ∈ ℝ^{n+1}` of the odd prime number lattice, having
`Real.log (oddPrime i)` in coordinates `i.castSucc` and `Fin.last n` and `0` elsewhere. -/
noncomputable def oddPrimeBasisVec (n : ℕ) (i : Fin n) : Fin (n + 1) → ℝ :=
  fun j ↦ if j = i.castSucc ∨ j = Fin.last n then Real.log (oddPrime i) else 0

/-- Definitional equation for `oddPrimeBasisVec`. -/
theorem oddPrimeBasisVec_def (n : ℕ) (i : Fin n) :
    oddPrimeBasisVec n i =
      fun j ↦ if j = i.castSucc ∨ j = Fin.last n then Real.log (oddPrime i) else 0 :=
  rfl

/-- Evaluation of `oddPrimeBasisVec n i` at `i.castSucc`. -/
@[simp]
theorem oddPrimeBasisVec_castSucc_self (n : ℕ) (i : Fin n) :
    oddPrimeBasisVec n i i.castSucc = Real.log (oddPrime i) := by
  simp [oddPrimeBasisVec]

/-- Evaluation of `oddPrimeBasisVec n i` at `Fin.last n`. -/
@[simp]
theorem oddPrimeBasisVec_last (n : ℕ) (i : Fin n) :
    oddPrimeBasisVec n i (Fin.last n) = Real.log (oddPrime i) := by
  simp [oddPrimeBasisVec]

/-- Off-diagonal entries of `oddPrimeBasisVec n i` vanish. -/
theorem oddPrimeBasisVec_castSucc_of_ne (n : ℕ) {i k : Fin n} (h : k ≠ i) :
    oddPrimeBasisVec n i k.castSucc = 0 := by
  have h1 : k.castSucc ≠ i.castSucc := (Fin.castSucc_injective n).ne h
  have h2 : k.castSucc ≠ Fin.last n := Fin.castSucc_ne_last k
  simp [oddPrimeBasisVec, h1, h2]

/-- The odd prime number lattice `L_n ⊆ ℝ^{n+1}`, generated over `ℤ` by `oddPrimeBasisVec n`. -/
noncomputable def oddPrimeLattice (n : ℕ) : Submodule ℤ (Fin (n + 1) → ℝ) :=
  Submodule.span ℤ (Set.range (oddPrimeBasisVec n))

/-- Definitional equation for `oddPrimeLattice`. -/
theorem oddPrimeLattice_def (n : ℕ) :
    oddPrimeLattice n = Submodule.span ℤ (Set.range (oddPrimeBasisVec n)) :=
  rfl

private theorem linearIndependent_real_oddPrimeBasisVec (n : ℕ) :
    LinearIndependent ℝ (oddPrimeBasisVec n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hk := congrFun hc k.castSucc
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
  rw [Finset.sum_eq_single k] at hk
  · rw [oddPrimeBasisVec_castSucc_self, mul_eq_zero] at hk
    exact hk.resolve_right (log_oddPrime_pos k).ne'
  · intro i _ hik
    rw [oddPrimeBasisVec_castSucc_of_ne n hik.symm, mul_zero]
  · intro hkmem
    exact absurd (Finset.mem_univ k) hkmem

/-- The generators `oddPrimeBasisVec n` are linearly independent over `ℤ`. -/
theorem linearIndependent_oddPrimeBasisVec (n : ℕ) :
    LinearIndependent ℤ (oddPrimeBasisVec n) :=
  (linearIndependent_real_oddPrimeBasisVec n).restrict_scalars' ℤ

/-- Coordinate isomorphism `(Fin n → ℤ) ≃+ oddPrimeLattice n` sending `e` to
`∑ i, e i • b_{i+1}`. -/
noncomputable def oddPrimeCoordEquiv (n : ℕ) : (Fin n → ℤ) ≃+ oddPrimeLattice n :=
  ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).symm.trans
    ((LinearEquiv.ofInjective (Finsupp.linearCombination ℤ (oddPrimeBasisVec n))
      (linearIndependent_oddPrimeBasisVec n)).trans
      (LinearEquiv.ofEq _ _ (Finsupp.range_linearCombination ℤ)))).toAddEquiv

/-- Underlying vector in `Fin (n + 1) → ℝ` of `oddPrimeCoordEquiv n e`. -/
@[simp]
theorem coe_oddPrimeCoordEquiv_apply (n : ℕ) (e : Fin n → ℤ) :
    (oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ) = ∑ i : Fin n, e i • oddPrimeBasisVec n i := by
  change Finsupp.linearCombination ℤ (oddPrimeBasisVec n)
    ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).symm e) = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  · simp
  · intro i; simp

private theorem oddPrimeCoordEquiv_apply_castSucc (n : ℕ) (e : Fin n → ℤ) (k : Fin n) :
    (oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ) k.castSucc =
      (e k : ℝ) * Real.log (oddPrime k) := by
  rw [coe_oddPrimeCoordEquiv_apply, Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [oddPrimeBasisVec_castSucc_of_ne n hik.symm]
  · intro hkmem
    exact absurd (Finset.mem_univ k) hkmem

private theorem oddPrimeCoordEquiv_apply_last (n : ℕ) (e : Fin n → ℤ) :
    (oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ) (Fin.last n) =
      ∑ i : Fin n, (e i : ℝ) * Real.log (oddPrime i) := by
  rw [coe_oddPrimeCoordEquiv_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-! ### Positive `{p_1, ..., p_n}`-Units and the Height Formula -/

/-- The odd prime `p_{i+1}` as a unit in `ℚˣ`. -/
noncomputable def oddPrimeRatUnit (i : ℕ) : ℚˣ :=
  Units.mk0 (oddPrime i : ℚ) (Nat.cast_ne_zero.mpr (oddPrime_prime i).ne_zero)

/-- The multiplicative subgroup of `ℚˣ` generated by the first `n` odd primes `p_1, ..., p_n`. -/
noncomputable def posOddPrimeUnits (n : ℕ) : Subgroup ℚˣ :=
  Subgroup.closure (Set.range fun i : Fin n ↦
    Units.mk0 (oddPrime i : ℚ) (Nat.cast_ne_zero.mpr (oddPrime_prime i).ne_zero))

/-- Definitional equation for `posOddPrimeUnits`. -/
theorem posOddPrimeUnits_def (n : ℕ) :
    posOddPrimeUnits n = Subgroup.closure (Set.range fun i : Fin n ↦
      Units.mk0 (oddPrime i : ℚ) (Nat.cast_ne_zero.mpr (oddPrime_prime i).ne_zero)) :=
  rfl

/-- Homomorphism sending an exponent vector `e : Fin n → ℤ` to `∏ i, p_{i+1}^{e_i} ∈ ℚˣ`. -/
noncomputable def oddPrimePowHom (n : ℕ) : Multiplicative (Fin n → ℤ) →* ℚˣ where
  toFun e := ∏ i : Fin n, oddPrimeRatUnit i ^ (Multiplicative.toAdd e i)
  map_one' := by simp
  map_mul' e₁ e₂ := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- Coprime numerator-denominator decomposition of `∏ i, p_{i+1}^{e_i}`. -/
lemma oddPrimePow_split (n : ℕ) (e : Fin n → ℤ) :
    let P := ∏ i : Fin n with 0 ≤ e i, oddPrime i ^ (e i).natAbs
    let Q := ∏ i : Fin n with e i < 0, oddPrime i ^ (e i).natAbs
    0 < P ∧ 0 < Q ∧ Nat.Coprime P Q ∧
      (∏ i : Fin n, ((oddPrime i : ℚ)) ^ e i) = (P : ℚ) / (Q : ℚ) := by
  intro P Q
  have hP_pos : 0 < P :=
    Finset.prod_pos fun i _ ↦ pow_pos (oddPrime_prime i).pos _
  have hQ_pos : 0 < Q :=
    Finset.prod_pos fun i _ ↦ pow_pos (oddPrime_prime i).pos _
  have hPQ_coprime : Nat.Coprime P Q := by
    refine Nat.Coprime.prod_left fun i hi ↦ Nat.Coprime.prod_right fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hij : i ≠ j := fun h ↦ by subst h; omega
    have hpq : Nat.Coprime (oddPrime i) (oddPrime j) :=
      (Nat.coprime_primes (oddPrime_prime i) (oddPrime_prime j)).mpr
        (oddPrime_injective.ne (Fin.val_injective.ne hij))
    exact hpq.pow _ _
  have hprod : (∏ i : Fin n, ((oddPrime i : ℚ)) ^ e i) = (P : ℚ) / (Q : ℚ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ 0 ≤ e i)]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i ↦ 0 ≤ e i), ((oddPrime i : ℚ)) ^ e i) = (P : ℚ) := by
      dsimp only [P]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have he : e i = ((e i).natAbs : ℤ) := (Int.natAbs_of_nonneg hi).symm
      conv_lhs => rw [he, zpow_natCast]
      push_cast
      rfl
    have h2 : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 ≤ e i), ((oddPrime i : ℚ)) ^ e i) =
        ((Q : ℚ))⁻¹ := by
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ ¬ 0 ≤ e i) =
          Finset.univ.filter (fun i : Fin n ↦ e i < 0) := by
        ext i; simp [not_le]
      rw [hfilt]
      dsimp only [Q]
      rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have he : e i = -((e i).natAbs : ℤ) := by omega
      conv_lhs => rw [he, zpow_neg, zpow_natCast]
      push_cast
      rfl
    rw [h1, h2, div_eq_mul_inv]
  exact ⟨hP_pos, hQ_pos, hPQ_coprime, hprod⟩

/-- Injectivity of `oddPrimePowHom`. -/
theorem oddPrimePowHom_injective (n : ℕ) : Function.Injective (oddPrimePowHom n) := by
  rw [injective_iff_map_eq_one]
  intro e he
  obtain ⟨_, hQ_pos, hPQ_coprime, hprod⟩ := oddPrimePow_split n (Multiplicative.toAdd e)
  set P := ∏ i : Fin n with 0 ≤ Multiplicative.toAdd e i,
    oddPrime i ^ (Multiplicative.toAdd e i).natAbs
  set Q := ∏ i : Fin n with Multiplicative.toAdd e i < 0,
    oddPrime i ^ (Multiplicative.toAdd e i).natAbs
  have hval := congrArg (Units.val : ℚˣ → ℚ) he
  simp only [oddPrimePowHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod,
    Units.val_zpow_eq_zpow_val, oddPrimeRatUnit, Units.val_mk0, Units.val_one] at hval
  rw [hprod, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hQ_pos.ne')] at hval
  have hPQ_eq : P = Q := Nat.cast_injective hval
  have hP1 : P = 1 := hPQ_coprime.eq_one_of_dvd (hPQ_eq ▸ dvd_rfl)
  have hQ1 : Q = 1 := hPQ_eq ▸ hP1
  apply Multiplicative.toAdd.injective
  ext i
  simp only [toAdd_one, Pi.zero_apply]
  by_cases hi : 0 ≤ Multiplicative.toAdd e i
  · have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ 0 ≤ Multiplicative.toAdd e j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hdvd : oddPrime i ^ (Multiplicative.toAdd e i).natAbs ∣ P :=
      Finset.dvd_prod_of_mem _ hmem
    rw [hP1, Nat.dvd_one, pow_eq_one_iff] at hdvd
    rcases hdvd with hp1 | habs
    · exact absurd hp1 (oddPrime_prime i).ne_one
    · omega
  · have hlt : Multiplicative.toAdd e i < 0 := not_le.mp hi
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ Multiplicative.toAdd e j < 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    have hdvd : oddPrime i ^ (Multiplicative.toAdd e i).natAbs ∣ Q :=
      Finset.dvd_prod_of_mem _ hmem
    rw [hQ1, Nat.dvd_one, pow_eq_one_iff] at hdvd
    rcases hdvd with hp1 | habs
    · exact absurd hp1 (oddPrime_prime i).ne_one
    · omega

/-- The range of `oddPrimePowHom` equals `posOddPrimeUnits n`. -/
theorem oddPrimePowHom_range (n : ℕ) :
    (oddPrimePowHom n).range = posOddPrimeUnits n := by
  apply le_antisymm
  · rintro _ ⟨e, rfl⟩
    dsimp only [oddPrimePowHom, MonoidHom.coe_mk, OneHom.coe_mk]
    refine Subgroup.prod_mem (posOddPrimeUnits n) fun i _ ↦ ?_
    refine Subgroup.zpow_mem (posOddPrimeUnits n) (Subgroup.subset_closure ⟨i, rfl⟩) _
  · rw [posOddPrimeUnits_def, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Multiplicative.ofAdd (Pi.single i 1), ?_⟩
    simp only [oddPrimePowHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single i]
    · simp [oddPrimeRatUnit]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro him
      exact absurd (Finset.mem_univ i) him

/-- Multiplicative isomorphism between `Multiplicative (oddPrimeLattice n)` and the subgroup
`posOddPrimeUnits n` of positive `{p_1, ..., p_n}`-units in `ℚˣ`. -/
noncomputable def oddPrimeLatticeMulEquiv (n : ℕ) :
    Multiplicative (oddPrimeLattice n) ≃* posOddPrimeUnits n :=
  (oddPrimeCoordEquiv n).symm.toMultiplicative.trans
    ((MonoidHom.ofInjective (oddPrimePowHom_injective n)).trans
      (MulEquiv.subgroupCongr (oddPrimePowHom_range n)))

/-- Expressing the $\ell_1$ norm of a lattice vector in `L_n` in terms of the rational height of
the corresponding `{p_1, ..., p_n}`-unit: `‖x‖₁ = 2 log h(∏ p_i^{e_i})`. -/
theorem l1Norm_oddPrimeCoordEquiv_eq_two_mul_log_ratHeight (n : ℕ) (e : Fin n → ℤ) :
    ZLattice.l1Norm (oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ) =
      2 * Real.log (ratHeight (∏ i : Fin n, ((oddPrime i : ℚ)) ^ e i)) := by
  obtain ⟨hP_pos, hQ_pos, hPQ_coprime, hprod⟩ := oddPrimePow_split n e
  set P := ∏ i : Fin n with 0 ≤ e i, oddPrime i ^ (e i).natAbs
  set Q := ∏ i : Fin n with e i < 0, oddPrime i ^ (e i).natAbs
  have hlogP : ∑ i : Fin n with 0 ≤ e i, ((e i).natAbs : ℝ) * Real.log (oddPrime i) =
      Real.log (P : ℝ) := by
    dsimp only [P]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro i _
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (oddPrime_prime (i : ℕ)).ne_zero)
  have hlogQ : ∑ i : Fin n with e i < 0, ((e i).natAbs : ℝ) * Real.log (oddPrime i) =
      Real.log (Q : ℝ) := by
    dsimp only [Q]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro i _
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (oddPrime_prime (i : ℕ)).ne_zero)
  have hfilt_not : Finset.univ.filter (fun i : Fin n ↦ ¬ 0 ≤ e i) =
      Finset.univ.filter (fun i : Fin n ↦ e i < 0) := by
    ext i; simp [not_le]
  have hsum_abs : ∑ k : Fin n, |(e k : ℝ) * Real.log (oddPrime k)| =
      Real.log (P : ℝ) + Real.log (Q : ℝ) := by
    have hterm (k : Fin n) : |(e k : ℝ) * Real.log (oddPrime k)| =
        ((e k).natAbs : ℝ) * Real.log (oddPrime k) := by
      rw [abs_mul, abs_of_pos (log_oddPrime_pos k), ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast]
    simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ 0 ≤ e i),
      hfilt_not, hlogP, hlogQ]
  have hsum_signed : ∑ i : Fin n, (e i : ℝ) * Real.log (oddPrime i) =
      Real.log (P : ℝ) - Real.log (Q : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ 0 ≤ e i), hfilt_not]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 ≤ e i),
        (e i : ℝ) * Real.log (oddPrime i) = Real.log (P : ℝ) := by
      rw [← hlogP]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have he : (e i : ℝ) = ((e i).natAbs : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hi]
      rw [he]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ e i < 0),
        (e i : ℝ) * Real.log (oddPrime i) = -Real.log (Q : ℝ) := by
      rw [← hlogQ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have he : (e i : ℝ) = -((e i).natAbs : ℝ) := by
        exact_mod_cast (show e i = -((e i).natAbs : ℤ) by omega)
      rw [he, neg_mul]
    rw [h1, h2, sub_eq_add_neg]
  rw [ZLattice.l1Norm_def, Fin.sum_univ_castSucc]
  simp_rw [oddPrimeCoordEquiv_apply_castSucc]
  rw [oddPrimeCoordEquiv_apply_last, hsum_abs, hsum_signed, hprod,
    ratHeight_div_of_coprime hQ_pos hPQ_coprime]
  rcases le_or_gt Q P with hle | hlt
  · rw [max_eq_left hle]
    have hlog_le : Real.log (Q : ℝ) ≤ Real.log (P : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hQ_pos) (Nat.cast_le.mpr hle)
    rw [abs_of_nonneg (sub_nonneg.mpr hlog_le)]
    ring
  · rw [max_eq_right hlt.le]
    have hlog_lt : Real.log (P : ℝ) < Real.log (Q : ℝ) :=
      Real.log_lt_log (Nat.cast_pos.mpr hP_pos) (Nat.cast_lt.mpr hlt)
    rw [abs_of_neg (sub_neg.mpr hlog_lt)]
    ring

/-! ### The Kernel Sublattice -/

/-- Modular reduction homomorphism `oddPrimeLattice n →+ Additive (ZMod (2 ^ m))ˣ` sending
`oddPrimeCoordEquiv n e` to `∏ i, (p_{i+1} mod 2^m)^{e_i}`. -/
noncomputable def oddPrimeModHom (n m : ℕ) :
    oddPrimeLattice n →+ Additive (ZMod (2 ^ m))ˣ :=
  ({ toFun := fun e ↦ Additive.ofMul
      (∏ i : Fin n, ZMod.unitOfCoprime (oddPrime i)
        ((oddPrime_odd i).coprime_two_right.pow_right m) ^ e i)
     map_zero' := by simp
     map_add' := fun e₁ e₂ ↦ by
      simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, ofMul_mul] } :
      (Fin n → ℤ) →+ Additive (ZMod (2 ^ m))ˣ).comp
    (oddPrimeCoordEquiv n).symm.toAddMonoidHom

/-- Evaluation of `oddPrimeModHom n m` on `oddPrimeCoordEquiv n e`. -/
@[simp]
theorem oddPrimeModHom_oddPrimeCoordEquiv (n m : ℕ) (e : Fin n → ℤ) :
    oddPrimeModHom n m (oddPrimeCoordEquiv n e) =
      Additive.ofMul
        (∏ i : Fin n, ZMod.unitOfCoprime (oddPrime i)
          ((oddPrime_odd i).coprime_two_right.pow_right m) ^ e i) := by
  simp [oddPrimeModHom]

/-- The kernel sublattice `L_{n,m} ⊆ L_n ⊆ ℝ^{n+1}` consisting of vectors whose corresponding
`{p_1, ..., p_n}`-units are congruent to `1` modulo `2 ^ m`. -/
noncomputable def kernelSublattice (n m : ℕ) : Submodule ℤ (Fin (n + 1) → ℝ) :=
  ((oddPrimeModHom n m).ker.map (oddPrimeLattice n).subtype.toAddMonoidHom).toIntSubmodule

/-- Definitional equation for `kernelSublattice`. -/
theorem kernelSublattice_def (n m : ℕ) :
    kernelSublattice n m =
      ((oddPrimeModHom n m).ker.map (oddPrimeLattice n).subtype.toAddMonoidHom).toIntSubmodule :=
  rfl

/-- `kernelSublattice n m` is a submodule of `oddPrimeLattice n`. -/
theorem kernelSublattice_le_oddPrimeLattice (n m : ℕ) :
    kernelSublattice n m ≤ oddPrimeLattice n := by
  rintro x ⟨y, -, rfl⟩
  exact y.2

/-- The integers `3` and `5` generate the unit group `(ZMod (2 ^ m))ˣ` for every `m ≥ 1`. -/
theorem zmod_two_pow_units_generated_by_three_five {m : ℕ} (hm : 1 ≤ m) :
    Subgroup.closure ({ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right m),
      ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right m)} :
        Set (ZMod (2 ^ m))ˣ) = ⊤ := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hsub : Subsingleton (ZMod (2 ^ 1))ˣ :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [ZMod.card_units_eq_totient]; decide)
    ext x
    simp [Subsingleton.elim x 1]
  · obtain ⟨e, rfl⟩ : ∃ e, m = e + 2 := ⟨m - 2, by omega⟩
    let u3 : (ZMod (2 ^ (e + 2)))ˣ :=
      ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right (e + 2))
    let u5 : (ZMod (2 ^ (e + 2)))ˣ :=
      ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right (e + 2))
    let G := Subgroup.closure ({u3, u5} : Set (ZMod (2 ^ (e + 2)))ˣ)
    have hu3_mem : u3 ∈ G := Subgroup.subset_closure (by simp)
    have hu5_mem : u5 ∈ G := Subgroup.subset_closure (by simp)
    have hu5_eq : u5 = _root_.ZMod.unitFive := by
      ext
      rw [ZMod.coe_unitOfCoprime, _root_.ZMod.coe_unitFive]
      norm_num
    let φ := TauCeti.ZMod.unitsTwoPowEquiv e
    obtain ⟨⟨s, k⟩, hsk⟩ : ∃ x : ZMod 2 × ZMod (2 ^ e), φ u3 = Multiplicative.ofAdd x :=
      ⟨(φ u3).toAdd, rfl⟩
    have hs1 : s = 1 := by
      have hu3_prod : u3 = (-1) ^ s.val * _root_.ZMod.unitFive ^ k.val := by
        have h := congrArg φ.symm hsk
        simpa [φ] using h
      have h4 : 4 ∣ 2 ^ (e + 2) := ⟨2 ^ e, by ring⟩
      have hcast := congrArg (fun u : (ZMod (2 ^ (e + 2)))ˣ ↦ ZMod.unitsMap h4 u) hu3_prod
      rw [map_mul, map_pow, map_pow, TauCeti.ZMod.unitsMap_unitFive_eq_one e h4, one_pow,
        mul_one] at hcast
      have hval := congrArg Units.val hcast
      simp only [u3, ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast h4,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hval
      rcases eq_or_ne s 0 with rfl | hs0
      · exfalso
        rw [ZMod.val_zero, pow_zero] at hval
        exact absurd hval (by decide)
      · have hs_lt : s.val < 2 := ZMod.val_lt s
        have hs_ne : s.val ≠ 0 := fun h0 ↦ hs0 ((ZMod.val_eq_zero s).mp h0)
        have hs_val1 : s.val = 1 := by omega
        exact ZMod.val_injective 2 (hs_val1.trans (ZMod.val_one'' (by decide)).symm)
    have hneg_one_mem : (-1 : (ZMod (2 ^ (e + 2)))ˣ) ∈ G := by
      have hu3_prod : u3 = (-1) * _root_.ZMod.unitFive ^ k.val := by
        have h := congrArg φ.symm hsk
        rw [MulEquiv.symm_apply_apply, hs1, TauCeti.ZMod.unitsTwoPowEquiv_symm_apply,
          ZMod.val_one'' (by decide), pow_one] at h
        exact h
      have h5k_mem : (_root_.ZMod.unitFive : (ZMod (2 ^ (e + 2)))ˣ) ^ k.val ∈ G :=
        Subgroup.pow_mem G (hu5_eq ▸ hu5_mem) k.val
      have hmul_mem : u3 * ((_root_.ZMod.unitFive : (ZMod (2 ^ (e + 2)))ˣ) ^ k.val)⁻¹ ∈ G :=
        Subgroup.mul_mem G hu3_mem (Subgroup.inv_mem G h5k_mem)
      rwa [hu3_prod, mul_inv_cancel_right] at hmul_mem
    ext u
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨⟨a, b⟩, hab⟩ : ∃ x : ZMod 2 × ZMod (2 ^ e), φ u = Multiplicative.ofAdd x :=
      ⟨(φ u).toAdd, rfl⟩
    have hu_prod : u = (-1) ^ a.val * _root_.ZMod.unitFive ^ b.val := by
      have h := congrArg φ.symm hab
      simpa [φ] using h
    rw [hu_prod]
    exact Subgroup.mul_mem G (Subgroup.pow_mem G hneg_one_mem a.val)
      (Subgroup.pow_mem G (hu5_eq ▸ hu5_mem) b.val)

/-- Modular reduction `oddPrimeModHom n m` is surjective whenever `2 ≤ n` and `1 ≤ m`. -/
theorem oddPrimeModHom_surjective {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    Function.Surjective (oddPrimeModHom n m) := by
  intro y
  let ψ : Multiplicative (oddPrimeLattice n) →* (ZMod (2 ^ m))ˣ :=
    AddMonoidHom.toMultiplicativeLeft (oddPrimeModHom n m)
  suffices hy : Additive.toMul y ∈ ψ.range by
    obtain ⟨x, hx⟩ := hy
    exact ⟨Multiplicative.toAdd x, Additive.toMul.injective hx⟩
  have hgen := zmod_two_pow_units_generated_by_three_five hm
  have hsub :
      ({ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right m),
        ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right m)} :
          Set (ZMod (2 ^ m))ˣ) ⊆ ψ.range := by
    rintro _ (rfl | rfl)
    · refine ⟨Multiplicative.ofAdd (oddPrimeCoordEquiv n (Pi.single ⟨0, by omega⟩ 1)), ?_⟩
      simp only [ψ, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd,
        oddPrimeModHom_oddPrimeCoordEquiv, toMul_ofMul]
      rw [Finset.prod_eq_single ⟨0, by omega⟩]
      · simp only [Pi.single_eq_same, zpow_one]
        ext
        simp [ZMod.coe_unitOfCoprime]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro hm0
        exact absurd (Finset.mem_univ _) hm0
    · refine ⟨Multiplicative.ofAdd (oddPrimeCoordEquiv n (Pi.single ⟨1, by omega⟩ 1)), ?_⟩
      simp only [ψ, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd,
        oddPrimeModHom_oddPrimeCoordEquiv, toMul_ofMul]
      rw [Finset.prod_eq_single ⟨1, by omega⟩]
      · simp only [Pi.single_eq_same, zpow_one]
        ext
        simp [ZMod.coe_unitOfCoprime]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro hm1
        exact absurd (Finset.mem_univ _) hm1
  have hcl := (Subgroup.closure_le ψ.range).mpr hsub
  rw [hgen] at hcl
  exact hcl (Subgroup.mem_top _)

/-- The kernel sublattice `L_{n,m}` has index `2 ^ (m - 1)` in `L_n` for `2 ≤ n` and `1 ≤ m`. -/
theorem relIndex_kernelSublattice {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (kernelSublattice n m).toAddSubgroup.relIndex (oddPrimeLattice n).toAddSubgroup =
      2 ^ (m - 1) := by
  rw [kernelSublattice_def, AddSubgroup.toIntSubmodule_toAddSubgroup]
  have hmap : (oddPrimeLattice n).toAddSubgroup =
      (⊤ : AddSubgroup (oddPrimeLattice n)).map (oddPrimeLattice n).subtype.toAddMonoidHom := by
    ext x
    simp
  rw [hmap, AddSubgroup.relIndex_map_map_of_injective _ _ Subtype.val_injective,
    AddSubgroup.relIndex_top_right]
  have hquot := QuotientAddGroup.quotientKerEquivOfSurjective
    (oddPrimeModHom n m) (oddPrimeModHom_surjective hn hm)
  rw [AddSubgroup.index_eq_card, Nat.card_congr hquot.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_additive, ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two hm]
  simp

end Papers.arxiv_2301_11056
