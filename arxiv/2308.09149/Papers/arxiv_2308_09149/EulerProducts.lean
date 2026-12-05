module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie De Koninck, William Verreault,
   "On the tower factorization of integers", arXiv:2308.09149, https://arxiv.org/abs/2308.09149v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09149.WintnerAndSquarefree
public import Mathlib.NumberTheory.EulerProduct.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Euler Product Factorizations and Convergence for Tower Height Indicator Functions

This module formalizes the Euler product expansions and convergence proofs in Sections 3–5 of
De Koninck and Verreault, *"On the tower factorization of integers"* (`arXiv:2308.09149`):

- `eulerInnerSum`, `eulerFactor`, `eulerProdF`: the Euler product
  $$F_{k+1}(s) = \prod_p \left(1 - \frac{1}{p^s}\right)
  \left(1 + \sum_{r=1}^\infty \frac{\lambda_k(r)}{p^{rs}}\right).$$
- `eulerFactor_sub_one_abs_le` and `multipliable_eulerFactor`: for every $k \ge 1$ and $s \ge 1$,
  the $p$-th Euler factor differs from $1$ by at most $1/p^2$, so $F_{k+1}(s)$ converges
  absolutely for all $s \ge 1$.
- `LSeries_towerIndicator_succ_eq_zeta_mul_eulerProdF`: for every $k \ge 1$ and $s > 1$,
  $$\sum_{n=1}^\infty \frac{\lambda_{k+1}(n)}{n^s} = \zeta(s) F_{k+1}(s).$$
- `hasNatDensity_towerHeightSetLe_succ`: by Wintner's mean-value theorem, $C_{k+1}$ has natural
  density $c_{k+1} = F_{k+1}(1)$ for every $k \ge 1$.
-/

@[expose] public section

open Filter Topology BigOperators
open scoped LSeries.notation

namespace Papers.arxiv_2308_09149

/-- The inner prime-power Dirichlet series `∑_{r=1}^∞ λ_k(r) p^{-r s}`. -/
noncomputable def eulerInnerSum (k p : ℕ) (s : ℝ) : ℝ :=
  ∑' r : ℕ, towerIndicator k (r + 1) / (p : ℝ) ^ (((r + 1 : ℕ) : ℝ) * s)

theorem eulerInnerSum_eq (k p : ℕ) (s : ℝ) :
    eulerInnerSum k p s =
      ∑' r : ℕ, towerIndicator k (r + 1) / (p : ℝ) ^ (((r + 1 : ℕ) : ℝ) * s) :=
  rfl

/-- The `p`-th Euler factor `(1 - p^{-s}) (1 + ∑_{r=1}^∞ λ_k(r) p^{-r s})` of `F_{k+1}(s)`. -/
noncomputable def eulerFactor (k p : ℕ) (s : ℝ) : ℝ :=
  (1 - (p : ℝ) ^ (-s)) * (1 + eulerInnerSum k p s)

theorem eulerFactor_eq (k p : ℕ) (s : ℝ) :
    eulerFactor k p s = (1 - (p : ℝ) ^ (-s)) * (1 + eulerInnerSum k p s) :=
  rfl

/-- The Euler product `F_{k+1}(s) = ∏_p (1 - p^{-s}) (1 + ∑_{r=1}^∞ λ_k(r) p^{-r s})`. -/
noncomputable def eulerProdF (k : ℕ) (s : ℝ) : ℝ :=
  ∏' p : Nat.Primes, eulerFactor k p.1 s

theorem eulerProdF_eq (k : ℕ) (s : ℝ) :
    eulerProdF k s = ∏' p : Nat.Primes, eulerFactor k p.1 s :=
  rfl

private theorem rpow_neg_mul_nat_eq_pow (p : ℕ) (s : ℝ) (n : ℕ) :
    ((p : ℝ) ^ ((n : ℝ) * s))⁻¹ = ((p : ℝ) ^ (-s)) ^ n := by
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  rw [← Real.rpow_neg hp_nonneg, ← Real.rpow_natCast ((p : ℝ) ^ (-s)) n,
    ← Real.rpow_mul hp_nonneg]
  congr 1
  ring

private theorem prime_rpow_neg_lt_one {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    (p : ℝ) ^ (-s) < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)

private theorem summable_eulerInnerTerm (k : ℕ) {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun r : ℕ ↦ towerIndicator k (r + 1) / (p : ℝ) ^ (((r + 1 : ℕ) : ℝ) * s)) := by
  have hx_nonneg : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hx_lt : (p : ℝ) ^ (-s) < 1 := prime_rpow_neg_lt_one hp hs
  have hgeom : Summable (fun r : ℕ ↦ ((p : ℝ) ^ (-s)) ^ (r + 1)) :=
    (summable_geometric_of_lt_one hx_nonneg hx_lt).comp_injective (add_left_injective 1)
  refine hgeom.of_nonneg_of_le (fun r ↦ ?_) (fun r ↦ ?_)
  · exact div_nonneg (towerIndicator_nonneg k (r + 1)) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  · rw [div_eq_mul_inv, rpow_neg_mul_nat_eq_pow p s (r + 1)]
    exact mul_le_of_le_one_left (pow_nonneg hx_nonneg _) (towerIndicator_le_one k (r + 1))

/-- Algebraic decomposition `(1 - p^{-s})(1 + ∑_{r ≥ 1} λ_k(r) p^{-rs}) - 1 =
(1 - p^{-s}) ∑_{r ≥ 2} λ_k(r) p^{-rs} - p^{-2s}` and bound `|a_{k,p}(s)| ≤ 1 / p^2` for `s ≥ 1`
(Section 3, equations (11)–(13)). -/
theorem eulerFactor_sub_one_abs_le (k : ℕ) {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    |eulerFactor k p s - 1| ≤ 1 / (p : ℝ) ^ 2 := by
  let x : ℝ := (p : ℝ) ^ (-s)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _
  have hx_lt : x < 1 := prime_rpow_neg_lt_one hp hs
  have hsum_inner := summable_eulerInnerTerm k hp hs
  have hsplit : eulerInnerSum k p s =
      x + ∑' r : ℕ, towerIndicator k (r + 2) / (p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * s) := by
    rw [eulerInnerSum, hsum_inner.tsum_eq_zero_add]
    congr 1
    simp [x, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg p) s]
  have htail_nonneg :
      0 ≤ ∑' r : ℕ, towerIndicator k (r + 2) / (p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * s) :=
    tsum_nonneg fun r ↦ div_nonneg (towerIndicator_nonneg k (r + 2))
      (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hgeom2 : Summable (fun r : ℕ ↦ x ^ (r + 2)) :=
    (summable_geometric_of_lt_one hx_pos.le hx_lt).comp_injective (add_left_injective 2)
  have htail_le :
      (∑' r : ℕ, towerIndicator k (r + 2) / (p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * s)) ≤
        x ^ 2 * (1 - x)⁻¹ := by
    have h1 : (∑' r : ℕ, towerIndicator k (r + 2) / (p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * s)) ≤
        ∑' r : ℕ, x ^ (r + 2) := by
      refine (hsum_inner.comp_injective (add_left_injective 1)).tsum_le_tsum (fun r ↦ ?_) hgeom2
      rw [div_eq_mul_inv, rpow_neg_mul_nat_eq_pow p s (r + 2)]
      exact mul_le_of_le_one_left (pow_nonneg hx_pos.le _) (towerIndicator_le_one k (r + 2))
    have h2 : (∑' r : ℕ, x ^ (r + 2)) = x ^ 2 * (1 - x)⁻¹ := by
      have hfun : (fun r : ℕ ↦ x ^ (r + 2)) = fun r : ℕ ↦ x ^ 2 * x ^ r := funext fun r ↦ by ring
      rw [hfun, (summable_geometric_of_lt_one hx_pos.le hx_lt).tsum_mul_left (x ^ 2),
        tsum_geometric_of_lt_one hx_pos.le hx_lt]
    exact h1.trans_eq h2
  have hid : eulerFactor k p s - 1 =
      (1 - x) * (∑' r : ℕ, towerIndicator k (r + 2) / (p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * s)) -
        x ^ 2 := by
    rw [eulerFactor, hsplit]
    change (1 - x) * (1 + (x + _)) - 1 = _
    ring
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt
  have hupper : eulerFactor k p s - 1 ≤ 0 := by
    rw [hid, sub_nonpos]
    calc (1 - x) * (∑' r : ℕ, towerIndicator k (r + 2) / (p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * s))
        ≤ (1 - x) * (x ^ 2 * (1 - x)⁻¹) := mul_le_mul_of_nonneg_left htail_le h1x_pos.le
      _ = x ^ 2 := by field_simp [h1x_pos.ne']
  have hlower : -x ^ 2 ≤ eulerFactor k p s - 1 := by
    rw [hid]
    have hnn : 0 ≤ (1 - x) *
        (∑' r : ℕ, towerIndicator k (r + 2) / (p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * s)) :=
      mul_nonneg h1x_pos.le htail_nonneg
    linarith
  have habs : |eulerFactor k p s - 1| ≤ x ^ 2 := by
    rw [abs_le]
    exact ⟨hlower, by linarith [sq_nonneg x]⟩
  have hx2_le : x ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    have hx_le : x ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
    calc x ^ 2 ≤ ((p : ℝ) ^ (-1 : ℝ)) ^ 2 := by nlinarith
      _ = 1 / (p : ℝ) ^ 2 := by rw [Real.rpow_neg_one, inv_pow, one_div]
  exact habs.trans hx2_le

/-- Absolute convergence of the infinite product `F_{k+1}(s)` for every `k ≥ 1` and `s ≥ 1`
(Sections 3–5). -/
theorem multipliable_eulerFactor (k : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    Multipliable (fun p : Nat.Primes ↦ eulerFactor k p.1 s) := by
  have hsum_abs : Summable (fun p : Nat.Primes ↦ |eulerFactor k p.1 s - 1|) := by
    have hprime_sq : Summable (fun p : Nat.Primes ↦ (1 : ℝ) / (p.1 : ℝ) ^ 2) :=
      hasSum_zeta_two.summable.comp_injective Subtype.val_injective
    refine hprime_sq.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun p ↦ ?_
    exact eulerFactor_sub_one_abs_le k p.2 hs
  have hsum : Summable (fun p : Nat.Primes ↦ eulerFactor k p.1 s - 1) :=
    hsum_abs.of_abs
  simpa using Real.multipliable_one_add_of_summable hsum

/-- The real-valued Möbius arithmetic function `n ↦ (μ(n) : ℝ)`. -/
def moebiusReal : ArithmeticFunction ℝ where
  toFun n := (ArithmeticFunction.moebius n : ℝ)
  map_zero' := by simp

/-- The Möbius-inverted Dirichlet coefficient `g_k = μ * λ_{k+1}`, so that `λ_{k+1} = 1 ⋆ g_k`. -/
noncomputable def towerInvCoeff (k : ℕ) : ArithmeticFunction ℝ :=
  moebiusReal * towerIndicator (k + 1)

private theorem zeta_mul_towerInvCoeff (k : ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * towerInvCoeff k =
      towerIndicator (k + 1) := by
  have hmoeb : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * moebiusReal = 1 := by
    ext n
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply]
    have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x * moebiusReal y)]
    rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦
      ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h
    have hcast : ∑ d ∈ n.divisors,
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) d * moebiusReal (n / d) =
        ((∑ d ∈ n.divisors,
          ArithmeticFunction.moebius (n / d) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℤ) d : ℤ) : ℝ) := by
      simp only [moebiusReal, ArithmeticFunction.coe_mk]
      push_cast
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      exact mul_comm _ _
    rw [hcast]
    exact_mod_cast h
  rw [towerInvCoeff, ← mul_assoc, hmoeb, one_mul]

private theorem towerInvCoeff_isMultiplicative {k : ℕ} (hk : 1 ≤ k) :
    (towerInvCoeff k).IsMultiplicative := by
  rw [towerInvCoeff]
  refine ArithmeticFunction.IsMultiplicative.mul ?_ (towerIndicator_isMultiplicative (by omega))
  refine ⟨by simp [moebiusReal], fun {a b} hcop ↦ ?_⟩
  simp [moebiusReal, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]

private theorem towerInvCoeff_prime_pow {k p r : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hr : 1 ≤ r) :
    towerInvCoeff k (p ^ r) =
      if r = 1 then 0 else towerIndicator k r - towerIndicator k (r - 1) := by
  rw [towerInvCoeff, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun x y ↦ moebiusReal x * towerIndicator (k + 1) y),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [moebiusReal, ArithmeticFunction.coe_mk, Function.Embedding.coeFn_mk]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : ∑ i ∈ Finset.range m,
      (ArithmeticFunction.moebius (p ^ (i + 2)) : ℝ) *
        towerIndicator (k + 1) (p ^ (m + 1) / p ^ (i + 2)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp
  rw [htail]
  simp only [pow_zero, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul,
    Nat.div_one, pow_one, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, neg_one_mul,
    zero_add]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [zero_add, pow_one, Nat.div_self hp.pos, towerIndicator_one_apply, ↓reduceIte,
      towerIndicator_apply_of_pos hp.pos, towerHeight_prime hp]
    have hk1 : 1 ≤ k + 1 := by omega
    simp [hk1]
  · have hm1 : m + 1 ≠ 1 := by omega
    have hdiv : p ^ (m + 1) / p = p ^ m := by
      rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
    simp only [hm1, ↓reduceIte, hdiv, Nat.add_sub_cancel]
    rw [towerIndicator_prime_pow hp (by omega : 1 ≤ m + 1),
      towerIndicator_prime_pow hp (by omega : 1 ≤ m)]
    ring

private theorem eulerFactor_eq_tsum_prime_pow {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    {s : ℝ} (hs : 1 ≤ s) :
    (∑' r : ℕ, towerInvCoeff k (p ^ r) / (p : ℝ) ^ ((r : ℝ) * s)) = eulerFactor k p s := by
  let x : ℝ := (p : ℝ) ^ (-s)
  let t : ℕ → ℝ := fun r ↦ towerIndicator k r / (p : ℝ) ^ ((r : ℝ) * s)
  have ht_sum : Summable (fun r : ℕ ↦ t (r + 1)) := summable_eulerInnerTerm k hp hs
  have ht2_sum : Summable (fun r : ℕ ↦ t (r + 2)) :=
    ht_sum.comp_injective (add_left_injective 1)
  have hterm : ∀ r : ℕ,
      towerInvCoeff k (p ^ (r + 2)) / (p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * s) =
        t (r + 2) - x * t (r + 1) := by
    intro r
    rw [towerInvCoeff_prime_pow hk hp (by omega)]
    have hr2 : r + 2 ≠ 1 := by omega
    have hsub : r + 2 - 1 = r + 1 := rfl
    simp only [hr2, ↓reduceIte, hsub, t, x, sub_div]
    congr 1
    rw [div_eq_mul_inv, div_eq_mul_inv, rpow_neg_mul_nat_eq_pow p s (r + 2),
      rpow_neg_mul_nat_eq_pow p s (r + 1), pow_succ']
    ring
  have hsum2 : Summable (fun r : ℕ ↦
      towerInvCoeff k (p ^ (r + 2)) / (p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * s)) := by
    refine (ht2_sum.sub (ht_sum.mul_left x)).congr fun r ↦ (hterm r).symm
  have hsum0 : Summable (fun r : ℕ ↦ towerInvCoeff k (p ^ r) / (p : ℝ) ^ ((r : ℝ) * s)) :=
    (summable_nat_add_iff 2).mp hsum2
  rw [hsum0.tsum_eq_zero_add, (summable_nat_add_iff 1).mp hsum2 |>.tsum_eq_zero_add]
  have h0 : towerInvCoeff k (p ^ 0) / (p : ℝ) ^ (((0 : ℕ) : ℝ) * s) = 1 := by
    simp [(towerInvCoeff_isMultiplicative hk).1]
  have h1 : towerInvCoeff k (p ^ 1) / (p : ℝ) ^ (((1 : ℕ) : ℝ) * s) = 0 := by
    rw [towerInvCoeff_prime_pow hk hp le_rfl]
    simp
  rw [h0, h1]
  simp_rw [hterm]
  rw [ht2_sum.tsum_sub (ht_sum.mul_left x), tsum_mul_left]
  have ht1 : t 1 = x := by
    simp [t, x, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg p) s]
  have hinner_eq : (∑' r : ℕ, t (r + 1)) = x + ∑' r : ℕ, t (r + 2) := by
    rw [ht_sum.tsum_eq_zero_add, ht1]
  have hsplit : eulerInnerSum k p s = x + ∑' r : ℕ, t (r + 2) := hinner_eq
  rw [eulerFactor, hsplit, hinner_eq]
  set S2 := ∑' r : ℕ, t (r + 2)
  dsimp only [x]
  ring

private noncomputable def squarefullMajorant : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, if n.factorization p = 1 then (0 : ℝ) else 1
  map_zero' := rfl

private theorem squarefullMajorant_isMultiplicative : squarefullMajorant.IsMultiplicative := by
  refine ⟨by simp [squarefullMajorant], fun {m n} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [squarefullMajorant]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [squarefullMajorant]
  have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
  simp only [squarefullMajorant, ArithmeticFunction.coe_mk, hmn0, hm0, hn0, ↓reduceIte,
    hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors,
    Nat.factorization_mul hm0 hn0]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hndvd : ¬p ∣ n := fun h ↦
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
    simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hndvd : ¬p ∣ m := fun h ↦
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hcop ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp))
    simp [Nat.factorization_eq_zero_of_not_dvd hndvd]

private theorem squarefullMajorant_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    squarefullMajorant (p ^ r) = if r = 1 then 0 else 1 := by
  have hp0 : p ^ r ≠ 0 := pow_ne_zero _ hp.ne_zero
  simp only [squarefullMajorant, ArithmeticFunction.coe_mk, hp0, ↓reduceIte,
    Nat.primeFactors_pow p (by omega : r ≠ 0), hp.primeFactors, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

private theorem prod_factorization_pow_eq_self {n : ℕ} (hn0 : n ≠ 0) :
    n.factorization.prod (· ^ ·) = n := by
  have hne : n.factorization.prod (· ^ ·) ≠ 0 := by
    rw [Finsupp.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact Nat.factorization_inj hne hn0
    (Nat.factorization_prod_pow_eq_self fun p hp ↦ Nat.prime_of_mem_primeFactors hp)

private theorem abs_towerInvCoeff_le_squarefullMajorant {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ‖towerInvCoeff k n‖ ≤ squarefullMajorant n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [squarefullMajorant]
  have hmult := towerInvCoeff_isMultiplicative hk
  rw [← prod_factorization_pow_eq_self hn0]
  have hprod1 : towerInvCoeff k (n.factorization.prod (· ^ ·)) =
      ∏ p ∈ n.primeFactors, towerInvCoeff k (p ^ n.factorization p) := by
    rw [Finsupp.prod, Nat.support_factorization]
    exact hmult.map_prod (fun p ↦ p ^ n.factorization p) n.primeFactors fun p hp q hq hpq ↦
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq |>.pow _ _
  have hprod2 : squarefullMajorant (n.factorization.prod (· ^ ·)) =
      ∏ p ∈ n.primeFactors, squarefullMajorant (p ^ n.factorization p) := by
    rw [Finsupp.prod, Nat.support_factorization]
    exact squarefullMajorant_isMultiplicative.map_prod
      (fun p ↦ p ^ n.factorization p) n.primeFactors fun p hp q hq hpq ↦
        (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq |>.pow _ _
  rw [hprod1, hprod2, Real.norm_eq_abs, Finset.abs_prod]
  gcongr with p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hr : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [towerInvCoeff_prime_pow hk hp_prime hr, squarefullMajorant_prime_pow hp_prime hr]
  split_ifs with hr1
  · simp
  · have h0 := towerIndicator_nonneg k (n.factorization p)
    have h1 := towerIndicator_le_one k (n.factorization p)
    have h2 := towerIndicator_nonneg k (n.factorization p - 1)
    have h3 := towerIndicator_le_one k (n.factorization p - 1)
    rw [abs_le]
    constructor <;> linarith

private theorem squarefullMajorant_nonneg (n : ℕ) : 0 ≤ squarefullMajorant n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [squarefullMajorant]
  · simp only [squarefullMajorant, ArithmeticFunction.coe_mk, hn0, ↓reduceIte]
    exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private theorem squarefullMajorant_le_one (n : ℕ) : squarefullMajorant n ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [squarefullMajorant]
  · simp only [squarefullMajorant, ArithmeticFunction.coe_mk, hn0, ↓reduceIte]
    exact (Finset.prod_induction (fun p ↦ if n.factorization p = 1 then (0 : ℝ) else 1)
      (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
      (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦ ⟨mul_nonneg ha0 hb0, by nlinarith⟩)
      ⟨zero_le_one, le_rfl⟩ (fun _ _ ↦ by split_ifs <;> norm_num)).2

private theorem squarefull_cube_sq_decomp {n : ℕ} (hn0 : n ≠ 0)
    (hfull : squarefullMajorant n ≠ 0) :
    ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧ b ^ 3 * c ^ 2 = n := by
  let b : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)
  let c : ℕ := ∏ p ∈ n.primeFactors,
    p ^ ((n.factorization p - 3 * (n.factorization p % 2)) / 2)
  refine ⟨b, c, ?_, ?_, ?_⟩
  · exact Finset.one_le_prod fun p hp ↦
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  · exact Finset.one_le_prod fun p hp ↦
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  · have hnot1 : ∀ p ∈ n.primeFactors, n.factorization p ≠ 1 := by
      intro p hp h1
      apply hfull
      simp only [squarefullMajorant, ArithmeticFunction.coe_mk, hn0, ↓reduceIte]
      exact Finset.prod_eq_zero hp (by simp [h1])
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hprod_eq : ∏ p ∈ n.primeFactors,
        (p ^ (n.factorization p % 2)) ^ 3 *
          (p ^ ((n.factorization p - 3 * (n.factorization p % 2)) / 2)) ^ 2 =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have hne1 := hnot1 p hp
      omega
    rw [hprod_eq, ← Nat.support_factorization, ← Finsupp.prod]
    exact prod_factorization_pow_eq_self hn0

/-- Absolute convergence of `∑_{n ≥ 1} g_k(n) / n^s` for every `k ≥ 1` and `s ≥ 1`. -/
theorem summable_towerInvCoeff_div_rpow {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun n : ℕ ↦ ‖towerInvCoeff k n‖ / (n : ℝ) ^ s) := by
  have hmaj_sum : Summable (fun n : ℕ ↦ squarefullMajorant n / (n : ℝ) ^ s) := by
    refine summable_of_sum_le (c := (Real.pi ^ 2 / 6) ^ 2)
      (fun n ↦ div_nonneg (squarefullMajorant_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (fun S ↦ ?_)
    let N : ℕ := S.sup id + 1
    let S' : Finset ℕ := S.filter (fun n ↦ n ≠ 0 ∧ squarefullMajorant n ≠ 0)
    have hsum_filter : ∑ n ∈ S, squarefullMajorant n / (n : ℝ) ^ s =
        ∑ n ∈ S', squarefullMajorant n / (n : ℝ) ^ s := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun n ↦ n ≠ 0 ∧ squarefullMajorant n ≠ 0)]
      have hrest : ∑ n ∈ S.filter (fun n ↦ ¬(n ≠ 0 ∧ squarefullMajorant n ≠ 0)),
          squarefullMajorant n / (n : ℝ) ^ s = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hcond := (Finset.mem_filter.mp hn).2
        by_cases hn0 : n = 0
        · simp [hn0, squarefullMajorant]
        · push Not at hcond
          simp [hcond hn0]
      rw [hrest, add_zero]
    rw [hsum_filter]
    have hex : ∀ n ∈ S', ∃ bc : ℕ × ℕ,
        1 ≤ bc.1 ∧ 1 ≤ bc.2 ∧ bc.1 ^ 3 * bc.2 ^ 2 = n := by
      intro n hn
      have hcond := (Finset.mem_filter.mp hn).2
      obtain ⟨b, c, hb, hc, hbc⟩ := squarefull_cube_sq_decomp hcond.1 hcond.2
      exact ⟨(b, c), hb, hc, hbc⟩
    choose φ hφ using hex
    let φ' : ℕ → ℕ × ℕ := fun n ↦ if hn : n ∈ S' then φ n hn else (1, 1)
    have hle_prod : ∑ n ∈ S', squarefullMajorant n / (n : ℝ) ^ s ≤
        ∑ bc ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          (1 / (bc.1 : ℝ) ^ 2) * (1 / (bc.2 : ℝ) ^ 2) := by
      refine Finset.sum_le_sum_of_injOn φ' ?_ ?_ ?_ (fun _ _ _ ↦ by positivity)
      · intro a ha b hb hab
        have ha' : a ∈ S' := ha
        have hb' : b ∈ S' := hb
        simp only [φ', ha', hb', ↓reduceDIte] at hab
        have ha_eq := (hφ a ha').2.2
        have hb_eq := (hφ b hb').2.2
        rw [← ha_eq, ← hb_eq, hab]
      · intro bc hbc
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hbc
        simp only [φ', hn, ↓reduceDIte]
        obtain ⟨hb, hc, hbc_eq⟩ := hφ n hn
        have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
        have hnN : n ≤ N := by
          have := Finset.le_sup (f := id) hnS
          simp at this
          omega
        have hb_le_n : (φ n hn).1 ≤ n := by
          calc (φ n hn).1 ≤ (φ n hn).1 ^ 3 := Nat.le_self_pow (by decide) _
            _ = (φ n hn).1 ^ 3 * 1 := (mul_one _).symm
            _ ≤ (φ n hn).1 ^ 3 * (φ n hn).2 ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hc)
            _ = n := hbc_eq
        have hc_le_n : (φ n hn).2 ≤ n := by
          calc (φ n hn).2 ≤ (φ n hn).2 ^ 2 := Nat.le_self_pow (by decide) _
            _ = 1 * (φ n hn).2 ^ 2 := (one_mul _).symm
            _ ≤ (φ n hn).1 ^ 3 * (φ n hn).2 ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hb)
            _ = n := hbc_eq
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb, hb_le_n.trans hnN⟩,
          Finset.mem_Icc.mpr ⟨hc, hc_le_n.trans hnN⟩⟩
      · intro n hn
        simp only [φ', hn, ↓reduceDIte]
        obtain ⟨hb, hc, hbc⟩ := hφ n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
          have hn0 := (Finset.mem_filter.mp hn).2.1
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        have hrpow_ge : (n : ℝ) ≤ (n : ℝ) ^ s := by
          simpa using Real.rpow_le_rpow_of_exponent_le hn1 hs
        calc squarefullMajorant n / (n : ℝ) ^ s
            ≤ 1 / (n : ℝ) ^ s :=
              div_le_div_of_nonneg_right (squarefullMajorant_le_one n)
                (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le (by linarith) hrpow_ge
          _ = 1 / (((φ n hn).1 : ℝ) ^ 3 * ((φ n hn).2 : ℝ) ^ 2) := by
              have hcast : (n : ℝ) = ((φ n hn).1 : ℝ) ^ 3 * ((φ n hn).2 : ℝ) ^ 2 := by
                exact_mod_cast hbc.symm
              rw [hcast]
          _ ≤ (1 / ((φ n hn).1 : ℝ) ^ 2) * (1 / ((φ n hn).2 : ℝ) ^ 2) := by
              have hbR : (1 : ℝ) ≤ ((φ n hn).1 : ℝ) := by exact_mod_cast hb
              have hcR : (1 : ℝ) ≤ ((φ n hn).2 : ℝ) := by exact_mod_cast hc
              rw [one_div_mul_one_div]
              refine one_div_le_one_div_of_le (by positivity) ?_
              have hb23 : ((φ n hn).1 : ℝ) ^ 2 ≤ ((φ n hn).1 : ℝ) ^ 3 := by nlinarith
              exact mul_le_mul_of_nonneg_right hb23 (by positivity)
    refine hle_prod.trans ?_
    rw [Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    have hzeta2_le : ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
      have h := hasSum_zeta_two.summable.sum_le_tsum (Finset.Icc 1 N) fun _ _ ↦ by positivity
      rwa [hasSum_zeta_two.tsum_eq] at h
    have hnonneg : 0 ≤ ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [sq]
    exact mul_le_mul hzeta2_le hzeta2_le hnonneg (by positivity)
  refine hmaj_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  exact div_le_div_of_nonneg_right (abs_towerInvCoeff_le_squarefullMajorant hk n)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Euler product identity `∑_{n ≥ 1} g_k(n) / n^s = F_{k+1}(s)` for every `k ≥ 1` and `s ≥ 1`. -/
theorem tsum_towerInvCoeff_div_rpow_eq_eulerProdF {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 1 ≤ s) :
    (∑' n : ℕ, towerInvCoeff k n / (n : ℝ) ^ s) = eulerProdF k s := by
  let f : ArithmeticFunction ℝ := {
    toFun := fun n ↦ towerInvCoeff k n / (n : ℝ) ^ s
    map_zero' := by simp
  }
  have hf_mult : f.IsMultiplicative := by
    refine ⟨by simp [f, (towerInvCoeff_isMultiplicative hk).1], fun {m n} hcop ↦ ?_⟩
    simp only [f, ArithmeticFunction.coe_mk,
      (towerInvCoeff_isMultiplicative hk).map_mul_of_coprime hcop, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have hf_sum : Summable (fun n : ℕ ↦ ‖f n‖) := by
    refine (summable_towerInvCoeff_div_rpow hk hs).congr fun n ↦ ?_
    simp [f, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have hep := hf_mult.eulerProduct_tprod hf_sum
  rw [eulerProdF]
  refine hep.symm.trans (tprod_congr fun p ↦ ?_)
  simp only [f, ArithmeticFunction.coe_mk, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg p.1)]
  exact eulerFactor_eq_tsum_prime_pow hk p.2 hs

/-- For every `k ≥ 1` and real `s > 1`, the Dirichlet series of `λ_{k+1}` factors as
`∑_{n ≥ 1} λ_{k+1}(n) / n^s = ζ(s) F_{k+1}(s)` (Sections 3–5). -/
theorem LSeries_towerIndicator_succ_eq_zeta_mul_eulerProdF {k : ℕ} (hk : 1 ≤ k)
    {s : ℝ} (hs : 1 < s) :
    LSeries (fun n ↦ (towerIndicator (k + 1) n : ℂ)) s =
      riemannZeta s * (eulerProdF k s : ℂ) := by
  have hs_re : (1 : ℝ) < (s : ℂ).re := by simpa using hs
  have hg_summable : LSeriesSummable (fun n ↦ (towerInvCoeff k n : ℂ)) s := by
    unfold LSeriesSummable
    rw [← summable_norm_iff]
    refine (summable_towerInvCoeff_div_rpow hk hs.le).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Real.zero_rpow (by linarith : s ≠ 0)]
    · simp [LSeries.term_of_ne_zero hn0]
  have h1_summable : LSeriesSummable (fun _ : ℕ ↦ (1 : ℂ)) s := by
    unfold LSeriesSummable
    rw [← summable_norm_iff]
    refine (Real.summable_one_div_nat_rpow.mpr hs).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Real.zero_rpow (by linarith : s ≠ 0)]
    · simp [LSeries.term_of_ne_zero hn0]
  have hconv_eq : LSeries (fun n ↦ (towerIndicator (k + 1) n : ℂ)) (s : ℂ) =
      LSeries ((fun _ : ℕ ↦ (1 : ℂ)) ⍟ fun n ↦ (towerInvCoeff k n : ℂ)) (s : ℂ) := by
    refine LSeries_congr (s := (s : ℂ)) fun {n} _ ↦ ?_
    rw [LSeries.convolution_def]
    simp only [one_mul]
    rw [Nat.sum_divisorsAntidiagonal' (fun _ d ↦ (towerInvCoeff k d : ℂ))]
    have hzeta := congrFun (congrArg DFunLike.coe (zeta_mul_towerInvCoeff k)) n
    simp only [ArithmeticFunction.mul_apply] at hzeta
    rw [Nat.sum_divisorsAntidiagonal' (fun x y ↦
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x * towerInvCoeff k y)] at hzeta
    have hclean : ∑ d ∈ n.divisors,
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (n / d) * towerInvCoeff k d =
        ∑ d ∈ n.divisors, towerInvCoeff k d := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hne := (Nat.mem_divisors.mp hd).2
      have hd0 := ne_zero_of_dvd_ne_zero hne hdvd
      have hnd0 : n / d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) (Nat.pos_of_ne_zero hd0)).ne'
      simp [hnd0]
    have hnat : towerIndicator (k + 1) n = ∑ d ∈ n.divisors, towerInvCoeff k d :=
      hzeta.symm.trans hclean
    exact_mod_cast hnat
  rw [hconv_eq, LSeries_convolution' h1_summable hg_summable]
  congr 1
  · rw [zeta_eq_tsum_one_div_nat_cpow hs_re, LSeries]
    congr 1 with n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs_re)]
    · simp [LSeries.term_of_ne_zero hn0]
  · rw [← tsum_towerInvCoeff_div_rpow_eq_eulerProdF hk hs.le, Complex.ofReal_tsum, LSeries]
    congr 1 with n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Real.zero_rpow (by linarith : s ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn0, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast]

/-- **Natural density of `C_{k+1}`** (Sections 3–5): for every `k ≥ 1`, the set
`C_{k+1} = {n ≥ 1 : h(n) ≤ k + 1}` has natural density `c_{k+1} = F_{k+1}(1)`. -/
theorem hasNatDensity_towerHeightSetLe_succ {k : ℕ} (hk : 1 ≤ k) :
    HasNatDensity (towerHeightSetLe (k + 1)) (eulerProdF k 1) := by
  classical
  have hconv : ∀ n : ℕ, 1 ≤ n → towerIndicator (k + 1) n = ∑ d ∈ n.divisors, towerInvCoeff k d := by
    intro n _
    have hzeta := congrFun (congrArg DFunLike.coe (zeta_mul_towerInvCoeff k)) n
    simp only [ArithmeticFunction.mul_apply] at hzeta
    rw [Nat.sum_divisorsAntidiagonal' (fun x y ↦
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x * towerInvCoeff k y)] at hzeta
    have hclean : ∑ d ∈ n.divisors,
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (n / d) * towerInvCoeff k d =
        ∑ d ∈ n.divisors, towerInvCoeff k d := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hne := (Nat.mem_divisors.mp hd).2
      have hd0 := ne_zero_of_dvd_ne_zero hne hdvd
      have hnd0 : n / d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) (Nat.pos_of_ne_zero hd0)).ne'
      simp [hnd0]
    exact hzeta.symm.trans hclean
  have hg_sum : Summable (fun d : ℕ ↦ ‖towerInvCoeff k d‖ / (d : ℝ)) := by
    simpa using summable_towerInvCoeff_div_rpow hk (s := 1) le_rfl
  have hw := wintner_mean_value hconv hg_sum
  have htsum : (∑' d : ℕ, if d = 0 then 0 else towerInvCoeff k d / (d : ℝ)) = eulerProdF k 1 := by
    rw [← tsum_towerInvCoeff_div_rpow_eq_eulerProdF hk le_rfl]
    refine tsum_congr fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · simp [hd0]
  rw [htsum] at hw
  rw [hasNatDensity_iff]
  refine hw.congr fun N ↦ ?_
  congr 1
  have hcard : (towerHeightSetLe (k + 1) ∩ Set.Icc 1 N).ncard =
      ((Finset.Icc 1 N).filter (fun n ↦ n ∈ towerHeightSetLe (k + 1))).card := by
    rw [Set.ncard_eq_toFinset_card _ ((Set.finite_Icc 1 N).inter_of_right _)]
    congr 1
    ext x
    simp [and_comm]
  rw [hcard, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 := (Finset.mem_Icc.mp hn).1
  rw [towerIndicator_apply_of_pos hn1]
  simp only [mem_towerHeightSetLe, hn1, true_and]

end Papers.arxiv_2308_09149
