module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
T. M. A. Fink, "Number of ordered factorizations and recursive divisors", arXiv:2307.16691,
https://arxiv.org/abs/2307.16691. Original paper copyright (c) 2023 T. M. A. Fink, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PaperLib.NumberTheory.SelbergDelange.DivisorPower

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordered Factorizations, Recursive Divisors, Divisor Trees, and Auxiliary Sequences

Foundational definitions and structural identities for `arXiv:2307.16691` ("Number of ordered
factorizations and recursive divisors" by T. M. A. Fink):

1. **Ordered factorizations and Kalmár's function $K(n)$**:
   `Nat.orderedFactorizations` enumerates ordered factorizations of $n$ into integers $> 1$;
   `ArithmeticFunction.kalmarK` counts them (`kalmarK n = #(Nat.orderedFactorizations n)`) and
   satisfies $K(n) = \varepsilon(n) + \sum_{d \divprop n} K(d)$ and $2 K = \varepsilon + \mathbf{1}
   \star K$.
2. **Recursive divisor functions $\kappa_0(n)$ and $\kappa_x(n)$**:
   `ArithmeticFunction.kappaWeight`, `ArithmeticFunction.kappaZero`
   ($\kappa_0(n) = 1 + \sum_{d \divprop n} \kappa_0(d)$), and `ArithmeticFunction.kappaReal`,
   together with $\kappa_0 = \mathbf{1} \star K$, $2 K = \varepsilon + \kappa_0$,
   $\kappa_0(n) = 2 K(n)$ ($n \ge 2$), and the prime-dependence witness
   $\kappa_1(2) \ne \kappa_1(3)$.
3. **Geometric divisor trees**:
   `Nat.DivisorTree` and `Nat.divisorTree` formalize the square-arm divisor tree of $n$ with total
   square count `DivisorTree.numSquares`, unit-square count `DivisorTree.numUnitSquares`,
   generation counts `DivisorTree.generationCount`, and tree depth `DivisorTree.treeDepth` matching
   $\kappa_0(n)$, $K(n)$, $\upsilon_{i+1}(n)$, and $\Omega(n)$.
4. **Auxiliary sequences $\tau_i$ and $\upsilon_i$**:
   `ArithmeticFunction.piltzTau` ($\tau_i = \mathbf{1}^{\star i}$) with its prime-factor binomial
   product formula via `ArithmeticFunction.divisorPow`, and `ArithmeticFunction.treeGenUpsilon`
   ($\upsilon_1 = \mathbf{1}$, $\upsilon_i(n) = \sum_{d \divprop n} \upsilon_{i-1}(d)$) with
   $\upsilon_{i+1} = \mathbf{1} \star (\mathbf{1} - \varepsilon)^{\star i}$,
   $\upsilon_{i+1} + \upsilon_i = \mathbf{1} \star \upsilon_i$, vanishing above depth $\Omega(n)$,
   and $\kappa_0(n) = \sum_{i=0}^{\Omega(n)} \upsilon_{i+1}(n)$.
5. **Prime signature invariance and maximal prime exponent**:
   `Nat.maxPrimeExponent` ($\alpha^*(n)$) and invariance of $K$, $\kappa_0$, $\tau_i$, and
   $\upsilon_i$ under prime-factor exponent-preserving bijections.

## Main declarations

* `Nat.orderedFactorizations`, `Nat.mem_orderedFactorizations`,
  `Nat.orderedFactorizations_eight`.
* `ArithmeticFunction.kalmarK`, `ArithmeticFunction.kalmarK_rec`,
  `ArithmeticFunction.two_smul_kalmarK`, `ArithmeticFunction.kalmarK_prime_pow`.
* `ArithmeticFunction.kappaWeight`, `ArithmeticFunction.kappaZero`,
  `ArithmeticFunction.kappaZero_apply_of_ne_zero`,
  `ArithmeticFunction.kappaZero_eq_zeta_mul_kalmarK`,
  `ArithmeticFunction.two_smul_kalmarK_eq_one_add_kappaZero`,
  `ArithmeticFunction.kappaZero_eq_two_mul_kalmarK`, `ArithmeticFunction.kappaReal`,
  `ArithmeticFunction.kappaReal_one_two_ne_kappaReal_one_three`.
* `Nat.DivisorTree`, `Nat.divisorTree`, `Nat.DivisorTree.numSquares_divisorTree`,
  `Nat.DivisorTree.numUnitSquares_divisorTree`, `Nat.DivisorTree.treeDepth_divisorTree`,
  `Nat.DivisorTree.generationCount_divisorTree`.
* `ArithmeticFunction.piltzTau`, `ArithmeticFunction.piltzTau_apply_eq_prod_primeFactors`,
  `ArithmeticFunction.piltzTau_apply_eq_prod_of_prime_pow`, `ArithmeticFunction.treeGenUpsilon`,
  `ArithmeticFunction.intCast_treeGenUpsilon_succ_eq_zeta_mul_sub_one_pow`,
  `ArithmeticFunction.intCast_treeGenUpsilon_succ_apply`,
  `ArithmeticFunction.kappaZero_eq_sum_treeGenUpsilon`.
* `Nat.maxPrimeExponent`, `ArithmeticFunction.kappaZero_eq_of_primeFactors_equiv`,
  `ArithmeticFunction.kalmarK_eq_of_primeFactors_equiv`.

## Source correspondence

* `paper6.tex` (Section 1, Eq. (1), Eq. (2), Fig. 1, Table 1, Eq. (5), Eq. (6), Eq. (7), Eq. (8),
  and Section 5 `\upsilon_i` recurrence).
-/

@[expose] public section

open Finset Nat
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Omega

namespace Papers.arxiv_2307_16691

/-! ### 1. Ordered Factorizations and Kalmár's Function -/

namespace Nat

/-- The finite set of ordered factorizations of `n` as lists of integers strictly greater than
`1`. Returns `∅` for `n = 0` and `{[]}` for `n = 1`. -/
def orderedFactorizations (n : ℕ) : Finset (List ℕ) :=
  if _ : n = 0 then ∅
  else if _ : n = 1 then {[]}
  else
    n.properDivisors.attach.biUnion fun ⟨d, hd⟩ ↦
      have : d < n := (mem_properDivisors.mp hd).2
      (orderedFactorizations d).image fun l ↦ (n / d) :: l
termination_by n

@[simp]
theorem orderedFactorizations_zero : orderedFactorizations 0 = ∅ := by
  rw [orderedFactorizations, dite_eq_left rfl]

@[simp]
theorem orderedFactorizations_one : orderedFactorizations 1 = {[]} := by
  rw [orderedFactorizations, dite_eq_right one_ne_zero, dite_eq_left rfl]

private theorem orderedFactorizations_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    orderedFactorizations n =
      n.properDivisors.biUnion fun d ↦
        (orderedFactorizations d).image fun l ↦ (n / d) :: l := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  conv_lhs => rw [orderedFactorizations, dite_eq_right hn0, dite_eq_right hn1]
  ext l
  simp only [mem_biUnion, mem_attach, true_and, Subtype.exists, mem_image, exists_prop]

/-- Characterization of `Nat.orderedFactorizations n`: a list `l` belongs to
`Nat.orderedFactorizations n` if and only if every factor in `l` exceeds `1` and `l.prod = n`. -/
theorem mem_orderedFactorizations {n : ℕ} {l : List ℕ} :
    l ∈ orderedFactorizations n ↔ (∀ m ∈ l, 1 < m) ∧ l.prod = n := by
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp only [orderedFactorizations_zero, notMem_empty, false_iff, not_and]
      intro hl
      have hpos : 0 < l.prod := List.prod_pos fun m hm ↦ lt_trans zero_lt_one (hl m hm)
      exact hpos.ne'
    · rw [orderedFactorizations_one, mem_singleton]
      constructor
      · rintro rfl
        exact ⟨fun _ h ↦ (List.not_mem_nil h).elim, rfl⟩
      · rintro ⟨hl, hprod⟩
        cases l with
        | nil => rfl
        | cons m t =>
          have hm1 : 1 < m := hl m List.mem_cons_self
          have htpos : 0 < t.prod := List.prod_pos fun x hx ↦
            lt_trans zero_lt_one (hl x (List.mem_cons_of_mem m hx))
          rw [List.prod_cons] at hprod
          nlinarith
    · rw [orderedFactorizations_of_two_le (by omega)]
      simp only [mem_biUnion, mem_image]
      constructor
      · rintro ⟨d, hd, l', hl', rfl⟩
        have hd_dvd : d ∣ n + 2 := (mem_properDivisors.mp hd).1
        have hd_lt : d < n + 2 := (mem_properDivisors.mp hd).2
        obtain ⟨hl'1, hl'prod⟩ := (ih d hd_lt).mp hl'
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hxt
          · exact Nat.one_lt_div_of_mem_properDivisors hd
          · exact hl'1 x hxt
        · rw [List.prod_cons, hl'prod, Nat.div_mul_cancel hd_dvd]
      · rintro ⟨hl1, hprod⟩
        cases l with
        | nil => simp at hprod
        | cons m t =>
          have hm1 : 1 < m := hl1 m List.mem_cons_self
          have ht1 : ∀ x ∈ t, 1 < x := fun x hx ↦ hl1 x (List.mem_cons_of_mem m hx)
          have htpos : 0 < t.prod := List.prod_pos fun x hx ↦ lt_trans zero_lt_one (ht1 x hx)
          rw [List.prod_cons] at hprod
          have hdn : t.prod ∣ n + 2 := ⟨m, by linarith⟩
          have hdlt : t.prod < n + 2 := by nlinarith
          have hdmem : t.prod ∈ (n + 2).properDivisors := mem_properDivisors.mpr ⟨hdn, hdlt⟩
          refine ⟨t.prod, hdmem, t, (ih t.prod hdlt).mpr ⟨ht1, rfl⟩, ?_⟩
          have hm_eq : (n + 2) / t.prod = m :=
            Nat.div_eq_of_eq_mul_left htpos (by linarith)
          rw [hm_eq]

/-- Explicit enumeration of the `4` ordered factorizations of `8`: `[8]`, `[4, 2]`, `[2, 4]`, and
`[2, 2, 2]`. -/
theorem orderedFactorizations_eight :
    orderedFactorizations 8 = {[8], [4, 2], [2, 4], [2, 2, 2]} := by
  ext l
  simp only [mem_orderedFactorizations, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hl, hprod⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · simp at hprod
    · simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      simp [hprod]
    · have ha : 1 < a := hl a List.mem_cons_self
      have hb : 1 < b := hl b (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      have ha4 : a ≤ 4 := by nlinarith
      interval_cases a
      · have : b = 4 := by omega
        simp [this]
      · omega
      · have : b = 2 := by omega
        simp [this]
    · have ha : 1 < a := hl a List.mem_cons_self
      have hb : 1 < b := hl b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hc : 1 < c := hl c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      have ha2 : a ≤ 2 := by have : 4 ≤ b * c := Nat.mul_le_mul hb hc; nlinarith
      have hb2 : b ≤ 2 := by have : 4 ≤ a * c := Nat.mul_le_mul ha hc; nlinarith
      have hc2 : c ≤ 2 := by have : 4 ≤ a * b := Nat.mul_le_mul ha hb; nlinarith
      have ha_eq : a = 2 := by omega
      have hb_eq : b = 2 := by omega
      have hc_eq : c = 2 := by omega
      simp [ha_eq, hb_eq, hc_eq]
    · have ha : 1 < a := hl a List.mem_cons_self
      have hb : 1 < b := hl b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hc : 1 < c := hl c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hd : 1 < d := hl d (by simp)
      have ht : 1 ≤ t.prod := List.one_le_prod_of_one_le fun x hx ↦
        (hl x (by simp [hx])).le
      simp only [List.prod_cons] at hprod
      have hge : 2 * (2 * (2 * (2 * 1))) ≤ a * (b * (c * (d * t.prod))) := by
        gcongr <;> omega
      omega
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Sorted list of proper divisors of `n`, matching the main-arm square ordering of a divisor
tree. -/
def properDivisorsList (n : ℕ) : List ℕ :=
  (List.range n).filter (fun d ↦ 0 < d ∧ d ∣ n)

@[simp]
theorem mem_properDivisorsList {n d : ℕ} :
    d ∈ properDivisorsList n ↔ d ∈ n.properDivisors := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [properDivisorsList]
  · simp only [properDivisorsList, List.mem_filter, List.mem_range, mem_properDivisors,
      decide_eq_true_eq]
    exact ⟨fun ⟨hdn, _, hd⟩ ↦ ⟨hd, hdn⟩,
      fun ⟨hd, hdn⟩ ↦ ⟨hdn, pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn), hd⟩⟩

private theorem nodup_properDivisorsList (n : ℕ) : (properDivisorsList n).Nodup :=
  List.nodup_range.filter _

private lemma sum_map_eq_sum_toFinset {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (l : List α) (hl : l.Nodup) (f : α → M) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert
      (by simpa [List.mem_toFinset] using hl.1), ih hl.2]

private theorem sum_map_properDivisorsList {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((properDivisorsList n).map f).sum = ∑ d ∈ n.properDivisors, f d := by
  rw [sum_map_eq_sum_toFinset _ (nodup_properDivisorsList n)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d
  simp [mem_properDivisorsList]

end Nat

namespace ArithmeticFunction

open _root_.ArithmeticFunction

/-- Kalmár's ordered factorization function `K(n)` (`A074206`), equal to the number of ordered
factorizations of `n` into integers greater than `1` (with `K(0) = 0` and `K(1) = 1`). -/
def kalmarK : ArithmeticFunction ℕ where
  toFun n := #(Nat.orderedFactorizations n)
  map_zero' := by simp

/-- Definitional unfolding of `ArithmeticFunction.kalmarK`. -/
theorem kalmarK_def : kalmarK = ⟨fun n ↦ #(Nat.orderedFactorizations n), by simp⟩ := rfl

@[simp, grind =]
theorem kalmarK_apply (n : ℕ) : kalmarK n = #(Nat.orderedFactorizations n) := rfl

/-- Evaluation `K(1) = 1`. -/
theorem kalmarK_one : kalmarK 1 = 1 := by
  simp [kalmarK_apply]

/-- For `2 ≤ n`, `K(n) = ∑_{d ⋖ n} K(d)` over proper divisors of `n`. -/
theorem kalmarK_apply_eq_sum_properDivisors {n : ℕ} (hn : 2 ≤ n) :
    kalmarK n = ∑ d ∈ n.properDivisors, kalmarK d := by
  rw [kalmarK_apply, Nat.orderedFactorizations_of_two_le hn, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), kalmarK_apply]
  · intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl₁ hl₂
    rcases Finset.mem_image.mp hl₁ with ⟨l₁, hl₁', rfl⟩
    rcases Finset.mem_image.mp hl₂ with ⟨l₂, hl₂', heq⟩
    have hl_eq : l₁ = l₂ := (List.cons.inj heq).2.symm
    have hprod₁ : l₁.prod = d₁ := (Nat.mem_orderedFactorizations.mp hl₁').2
    have hprod₂ : l₂.prod = d₂ := (Nat.mem_orderedFactorizations.mp hl₂').2
    exact absurd (hprod₁.symm.trans (hl_eq ▸ hprod₂)) hne

/-- Unified recurrence `K(n) = ε(n) + ∑_{d ⋖ n} K(d)` for all `n ≥ 1`. -/
theorem kalmarK_rec {n : ℕ} (hn : n ≠ 0) :
    kalmarK n = (1 : ArithmeticFunction ℕ) n + ∑ d ∈ n.properDivisors, kalmarK d := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · have hn2 : 2 ≤ n := by omega
    rw [ArithmeticFunction.one_apply_ne hn1, zero_add, kalmarK_apply_eq_sum_properDivisors hn2]

/-- Uniqueness characterization of `ArithmeticFunction.kalmarK` from its initial condition and
proper-divisor recurrence. -/
theorem eq_kalmarK_of_rec {f : ArithmeticFunction ℕ}
    (hrec : ∀ ⦃n : ℕ⦄, n ≠ 0 → f n = (1 : ArithmeticFunction ℕ) n + ∑ d ∈ n.properDivisors, f d) :
    f = kalmarK := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [hrec hn, kalmarK_rec hn]
      congr 1
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      exact ih d (Nat.mem_properDivisors.mp hd).2

/-- Divisor-sum form `2 * K(n) = ε(n) + ∑_{d ∣ n} K(d)` for all `n ≥ 1`. -/
theorem two_mul_kalmarK_apply {n : ℕ} (hn : n ≠ 0) :
    2 * kalmarK n = (1 : ArithmeticFunction ℕ) n + ∑ d ∈ n.divisors, kalmarK d := by
  rw [← Nat.cons_self_properDivisors hn, Finset.sum_cons, ← add_assoc,
    add_comm ((1 : ArithmeticFunction ℕ) n), add_assoc, ← kalmarK_rec hn, two_mul]

/-- Dirichlet convolution equation `2 • K = 1 + ζ * K`. -/
theorem two_smul_kalmarK : 2 • kalmarK = 1 + ζ * kalmarK := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [smul_apply, smul_eq_mul, add_apply, zeta_mul_apply, two_mul_kalmarK_apply hn]

/-- For every prime `p`, `K(p) = 1`. -/
theorem kalmarK_prime {p : ℕ} (hp : p.Prime) : kalmarK p = 1 := by
  rw [kalmarK_apply_eq_sum_properDivisors hp.two_le, hp.properDivisors, Finset.sum_singleton,
    kalmarK_one]

/-- For every prime `p` and exponent `k ≥ 1`, `K(p ^ k) = 2 ^ (k - 1)`. -/
theorem kalmarK_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    kalmarK (p ^ k) = 2 ^ (k - 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.add_sub_cancel]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [kalmarK_prime hp]
    · have h2 : 2 ≤ p ^ (m + 1) :=
        le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero m) p)
      rw [kalmarK_apply_eq_sum_properDivisors h2, Nat.properDivisors_prime_pow hp,
        Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      rw [Finset.sum_range_succ', pow_zero, kalmarK_one]
      have hsum : ∑ j ∈ Finset.range m, kalmarK (p ^ (j + 1)) = ∑ j ∈ Finset.range m, 2 ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hj)
        simpa using ih (j + 1) hjm (Nat.succ_pos j)
      have hgeom : ∀ r : ℕ, ∑ j ∈ Finset.range r, 2 ^ j + 1 = 2 ^ r := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ihr => rw [Finset.sum_range_succ, pow_succ]; linarith
      rw [hsum, hgeom m]

/-- Explicit evaluation `K(8) = 4`. -/
theorem kalmarK_eight : kalmarK 8 = 4 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, kalmarK_prime_pow Nat.prime_two (by decide)]
  norm_num

/-! ### 2. Recursive Divisor Functions `κ₀` and `κₓ` -/

/-- Well-founded recursion evaluating the weighted recursive divisor sum `κ_w(n)`. -/
def kappaWeightFun {R : Type*} [AddCommMonoid R] (w : ℕ → R) (n : ℕ) : R :=
  if _ : n = 0 then 0
  else
    w n + ∑ d ∈ n.properDivisors.attach,
      have : d.1 < n := (Nat.mem_properDivisors.mp d.2).2
      kappaWeightFun w d.1
termination_by n

/-- Evaluation of `kappaWeightFun` at `0`. -/
@[simp]
theorem kappaWeightFun_zero {R : Type*} [AddCommMonoid R] (w : ℕ → R) :
    kappaWeightFun w 0 = 0 := by
  rw [kappaWeightFun, dite_eq_left rfl]

private theorem kappaWeightFun_of_ne_zero {R : Type*} [AddCommMonoid R] (w : ℕ → R) {n : ℕ}
    (hn : n ≠ 0) :
    kappaWeightFun w n = w n + ∑ d ∈ n.properDivisors, kappaWeightFun w d := by
  conv_lhs => rw [kappaWeightFun, dite_eq_right hn]
  congr 1
  exact Finset.sum_attach n.properDivisors (kappaWeightFun w)

/-- Weighted recursive divisor arithmetic function `κ_w`, defined by `κ_w(0) = 0` and
`κ_w(n) = w(n) + ∑_{d ⋖ n} κ_w(d)` for `n ≥ 1`. -/
def kappaWeight {R : Type*} [AddCommMonoid R] (w : ℕ → R) : ArithmeticFunction R where
  toFun := kappaWeightFun w
  map_zero' := kappaWeightFun_zero w

/-- Definitional unfolding of `ArithmeticFunction.kappaWeight`. -/
theorem kappaWeight_def {R : Type*} [AddCommMonoid R] (w : ℕ → R) :
    kappaWeight w = ⟨kappaWeightFun w, kappaWeightFun_zero w⟩ := rfl

/-- Proper-divisor recurrence for `ArithmeticFunction.kappaWeight` at `n ≠ 0`. -/
theorem kappaWeight_apply_of_ne_zero {R : Type*} [AddCommMonoid R] (w : ℕ → R) {n : ℕ}
    (hn : n ≠ 0) :
    kappaWeight w n = w n + ∑ d ∈ n.properDivisors, kappaWeight w d :=
  kappaWeightFun_of_ne_zero w hn

@[simp]
theorem kappaWeight_one {R : Type*} [AddCommMonoid R] (w : ℕ → R) : kappaWeight w 1 = w 1 := by
  rw [kappaWeight_apply_of_ne_zero w one_ne_zero, Nat.properDivisors_one, Finset.sum_empty,
    add_zero]

/-- Uniqueness characterization of `ArithmeticFunction.kappaWeight`. -/
theorem eq_kappaWeight_of_rec {R : Type*} [AddCommMonoid R] {w : ℕ → R}
    {f : ArithmeticFunction R}
    (hrec : ∀ ⦃n : ℕ⦄, n ≠ 0 → f n = w n + ∑ d ∈ n.properDivisors, f d) :
    f = kappaWeight w := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [hrec hn, kappaWeight_apply_of_ne_zero w hn]
      congr 1
      exact Finset.sum_congr rfl fun d hd ↦ ih d (Nat.mem_properDivisors.mp hd).2

/-- The number of recursive divisors `κ₀(n)` (`A067824`), satisfying
`κ₀(n) = 1 + ∑_{d ⋖ n} κ₀(d)` for `n ≥ 1`. -/
def kappaZero : ArithmeticFunction ℕ :=
  kappaWeight fun _ ↦ 1

/-- Definitional unfolding of `ArithmeticFunction.kappaZero`. -/
theorem kappaZero_def : kappaZero = kappaWeight (fun _ ↦ 1) := rfl

/-- Proper-divisor recurrence `κ₀(n) = 1 + ∑_{d ⋖ n} κ₀(d)` for `n ≠ 0`. -/
theorem kappaZero_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    kappaZero n = 1 + ∑ d ∈ n.properDivisors, kappaZero d :=
  kappaWeight_apply_of_ne_zero _ hn

@[simp]
theorem kappaZero_one : kappaZero 1 = 1 :=
  kappaWeight_one _

/-- Uniqueness characterization of `ArithmeticFunction.kappaZero`. -/
theorem eq_kappaZero_of_rec {f : ArithmeticFunction ℕ}
    (hrec : ∀ ⦃n : ℕ⦄, n ≠ 0 → f n = 1 + ∑ d ∈ n.properDivisors, f d) :
    f = kappaZero :=
  eq_kappaWeight_of_rec hrec

/-- Divisor-sum form `2 * κ₀(n) = 1 + ∑_{d ∣ n} κ₀(d)` for `n ≠ 0`. -/
theorem two_mul_kappaZero_apply {n : ℕ} (hn : n ≠ 0) :
    2 * kappaZero n = 1 + ∑ d ∈ n.divisors, kappaZero d := by
  rw [← Nat.cons_self_properDivisors hn, Finset.sum_cons, ← add_assoc, add_comm 1, add_assoc,
    ← kappaZero_apply_of_ne_zero hn, two_mul]

/-- Dirichlet convolution equation `2 • κ₀ = ζ + ζ * κ₀`. -/
theorem two_smul_kappaZero : 2 • kappaZero = ζ + ζ * kappaZero := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [smul_apply, smul_eq_mul, add_apply, zeta_apply_ne hn, zeta_mul_apply,
      two_mul_kappaZero_apply hn]

/-- Convolution relation `κ₀ = ζ * K`, i.e. `κ₀(n) = ∑_{d ∣ n} K(d)`. -/
theorem kappaZero_eq_zeta_mul_kalmarK : kappaZero = ζ * kalmarK := by
  symm
  refine eq_kappaZero_of_rec fun n hn ↦ ?_
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · have hn2 : 2 ≤ n := by omega
    have h2n : 2 * kalmarK n = (ζ * kalmarK) n := by
      have h := two_mul_kalmarK_apply hn
      rw [ArithmeticFunction.one_apply_ne hn1, zero_add, ← zeta_mul_apply] at h
      exact h
    have hsum :
        ∑ d ∈ n.properDivisors, (ζ * kalmarK) d =
          ∑ d ∈ n.properDivisors, (2 * kalmarK d - (1 : ArithmeticFunction ℕ) d) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_properDivisors hd).ne'
      have h := two_mul_kalmarK_apply hd0
      rw [← zeta_mul_apply] at h
      omega
    have hsum2 :
        ∑ d ∈ n.properDivisors, (2 * kalmarK d - (1 : ArithmeticFunction ℕ) d) +
            ∑ d ∈ n.properDivisors, (1 : ArithmeticFunction ℕ) d =
          ∑ d ∈ n.properDivisors, 2 * kalmarK d := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_properDivisors hd).ne'
      have h := two_mul_kalmarK_apply hd0
      omega
    have hone : ∑ d ∈ n.properDivisors, (1 : ArithmeticFunction ℕ) d = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro d _ hd1
        exact ArithmeticFunction.one_apply_ne hd1
      · intro hnot
        exact absurd (Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)) hnot
    have hmul : ∑ d ∈ n.properDivisors, 2 * kalmarK d = 2 * kalmarK n := by
      rw [← Finset.mul_sum, kalmarK_apply_eq_sum_properDivisors hn2]
    omega

/-- Pointwise divisor sum `κ₀(n) = ∑_{d ∣ n} K(d)` for all `n`. -/
theorem kappaZero_apply_eq_sum_divisors_kalmarK (n : ℕ) :
    kappaZero n = ∑ d ∈ n.divisors, kalmarK d := by
  rw [kappaZero_eq_zeta_mul_kalmarK, zeta_mul_apply]

/-- Identity `2 • K = 1 + κ₀`, i.e. `2 * K(n) = ε(n) + κ₀(n)` for all `n`. -/
theorem two_smul_kalmarK_eq_one_add_kappaZero : 2 • kalmarK = 1 + kappaZero := by
  rw [two_smul_kalmarK, kappaZero_eq_zeta_mul_kalmarK]

/-- For all `n ≥ 2`, `κ₀(n) = 2 * K(n)`. -/
theorem kappaZero_eq_two_mul_kalmarK {n : ℕ} (hn : 2 ≤ n) : kappaZero n = 2 * kalmarK n := by
  have h := DFunLike.congr_fun two_smul_kalmarK_eq_one_add_kappaZero n
  simp only [smul_apply, smul_eq_mul, add_apply, one_apply_ne (by omega : n ≠ 1), zero_add] at h
  exact h.symm

/-- For every prime `p` and exponent `k`, `κ₀(p ^ k) = 2 ^ k`. -/
theorem kappaZero_prime_pow {p k : ℕ} (hp : p.Prime) : kappaZero (p ^ k) = 2 ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk p)
    rw [kappaZero_eq_two_mul_kalmarK h2, kalmarK_prime_pow hp (Nat.pos_of_ne_zero hk),
      ← _root_.pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]

/-- Explicit evaluation `κ₀(8) = 8`. -/
theorem kappaZero_eight : kappaZero 8 = 8 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, kappaZero_prime_pow Nat.prime_two]

/-- Real-parameter recursive divisor function `κₓ(n) = n^x + ∑_{d ⋖ n} κₓ(d)` (`n ≥ 1`). -/
noncomputable def kappaReal (x : ℝ) : ArithmeticFunction ℝ :=
  kappaWeight fun n ↦ (n : ℝ) ^ x

/-- Definitional unfolding of `ArithmeticFunction.kappaReal`. -/
theorem kappaReal_def (x : ℝ) : kappaReal x = kappaWeight (fun n ↦ (n : ℝ) ^ x) := rfl

/-- Proper-divisor recurrence `κₓ(n) = n^x + ∑_{d ⋖ n} κₓ(d)` for `n ≠ 0`. -/
theorem kappaReal_apply_of_ne_zero (x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    kappaReal x n = (n : ℝ) ^ x + ∑ d ∈ n.properDivisors, kappaReal x d :=
  kappaWeight_apply_of_ne_zero _ hn

/-- Specialization at `x = 0`: `κ₀(n)` cast to `ℝ` equals `κ_0(n)` for every `n`. -/
theorem kappaReal_zero_eq_kappaZero (n : ℕ) : kappaReal 0 n = (kappaZero n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [kappaReal_apply_of_ne_zero 0 hn, Real.rpow_zero, kappaZero_apply_of_ne_zero hn,
        Nat.cast_add, Nat.cast_one, Nat.cast_sum]
      congr 1
      exact Finset.sum_congr rfl fun d hd ↦ ih d (Nat.mem_properDivisors.mp hd).2

/-- Unlike `K` and `κ₀`, `κₓ` depends on the primes themselves when `x ≠ 0`: `κ₁(2) = 3 ≠ 4 =
κ₁(3)`. -/
theorem kappaReal_one_two_ne_kappaReal_one_three : kappaReal 1 2 ≠ kappaReal 1 3 := by
  have h1 : kappaReal 1 1 = 1 := by
    rw [kappaReal_def, kappaWeight_one]; norm_num
  have h2 : kappaReal 1 2 = 3 := by
    rw [kappaReal_apply_of_ne_zero 1 (by decide), Nat.Prime.properDivisors Nat.prime_two,
      Finset.sum_singleton, h1]
    norm_num
  have h3 : kappaReal 1 3 = 4 := by
    rw [kappaReal_apply_of_ne_zero 1 (by decide), Nat.Prime.properDivisors Nat.prime_three,
      Finset.sum_singleton, h1]
    norm_num
  rw [h2, h3]
  norm_num

/-! ### 3. Auxiliary Sequences `τ_i` and `υ_i` -/

/-- The `i`-fold Piltz divisor function `τ_i = ζ ^ i` under Dirichlet convolution, with `τ_0 = 1`,
`τ_1 = ζ`, and `τ_{i+1}(n) = ∑_{d ∣ n} τ_i(d)`. -/
def piltzTau (i : ℕ) : ArithmeticFunction ℕ :=
  ζ ^ i

/-- Definitional unfolding of `ArithmeticFunction.piltzTau`. -/
theorem piltzTau_def (i : ℕ) : piltzTau i = ζ ^ i := rfl

@[simp]
theorem piltzTau_zero : piltzTau 0 = 1 :=
  pow_zero _

@[simp]
theorem piltzTau_one : piltzTau 1 = ζ :=
  pow_one _

/-- Divisor-sum recurrence `τ_{i+1}(n) = ∑_{d ∣ n} τ_i(d)`. -/
theorem piltzTau_succ_apply (i n : ℕ) : piltzTau (i + 1) n = ∑ d ∈ n.divisors, piltzTau i d := by
  rw [piltzTau_def, _root_.pow_succ', zeta_mul_apply, piltzTau_def]

private lemma coe_zeta_pow (i : ℕ) :
    ((ζ ^ i : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) = (ζ : ArithmeticFunction ℤ) ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, natCoe_mul, ih, pow_succ]

/-- Cast of `piltzTau i` to `ℤ` equals `ArithmeticFunction.divisorPow (i : ℤ)`. -/
theorem coe_piltzTau_eq_divisorPow (i : ℕ) :
    (piltzTau i : ArithmeticFunction ℤ) = divisorPow (i : ℤ) := by
  rw [piltzTau_def, divisorPow_natCast, coe_zeta_pow]

private lemma int_multichoose_eq_nat (i k : ℕ) :
    Ring.multichoose (i : ℤ) k = (Nat.multichoose i k : ℤ) := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Ring.multichoose_zero_succ]
  | succ i ihi =>
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Nat.cast_add, Nat.cast_one] at ihk
      rw [Nat.cast_add, Nat.cast_one, Ring.multichoose_succ_succ, ihi (k + 1), ihk,
        Nat.multichoose_succ_succ, Nat.cast_add]

/-- Binomial prime-factorization formula
`τ_i(n) = ∏_{p ∣ n} (v_p(n) + i - 1).choose (v_p(n))` for `n ≠ 0` and all `i : ℕ`. -/
theorem piltzTau_apply_eq_prod_primeFactors (i : ℕ) {n : ℕ} (hn : n ≠ 0) :
    piltzTau i n =
      ∏ p ∈ n.primeFactors, (n.factorization p + i - 1).choose (n.factorization p) := by
  have hcast := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) (coe_piltzTau_eq_divisorPow i)
  rw [natCoe_apply, divisorPow_apply_of_ne_zero (i : ℤ) hn] at hcast
  have hprod :
      ∏ p ∈ n.primeFactors, Ring.multichoose (i : ℤ) (n.factorization p) =
        ((∏ p ∈ n.primeFactors,
          (n.factorization p + i - 1).choose (n.factorization p) : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [int_multichoose_eq_nat, Nat.multichoose_eq, add_comm i (n.factorization p)]
  exact Nat.cast_injective (R := ℤ) (hcast.trans hprod)

/-- Symmetric binomial prime-factorization formula
`τ_i(n) = ∏_{p ∣ n} (v_p(n) + i - 1).choose (i - 1)` for `n ≠ 0` and `1 ≤ i`. -/
theorem piltzTau_apply_eq_prod_primeFactors_symm {i n : ℕ} (hi : 1 ≤ i) (hn : n ≠ 0) :
    piltzTau i n = ∏ p ∈ n.primeFactors, (n.factorization p + i - 1).choose (i - 1) := by
  rw [piltzTau_apply_eq_prod_primeFactors i hn]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hle : n.factorization p ≤ n.factorization p + i - 1 := by omega
  rw [← Nat.choose_symm hle]
  congr 1
  omega

/-- Arbitrary `Fin ω`-indexed prime-factorization formula for `piltzTau`: for distinct primes
`p : Fin ω → ℕ` and any exponents `α : Fin ω → ℕ`,
`τ_i(∏ k, p k ^ α k) = ∏ k, (α k + i - 1).choose (α k)`. -/
theorem piltzTau_apply_eq_prod_of_prime_pow {ω : ℕ} (i : ℕ) {p α : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    piltzTau i (∏ k : Fin ω, p k ^ α k) = ∏ k : Fin ω, (α k + i - 1).choose (α k) := by
  have hism : (piltzTau i).IsMultiplicative := isMultiplicative_zeta.pow
  have hcop :
      ((Finset.univ : Finset (Fin ω)) : Set (Fin ω)).Pairwise
        (Function.onFun Nat.Coprime fun k ↦ p k ^ α k) := by
    intro a _ b _ hab
    exact ((Nat.coprime_primes (hp a) (hp b)).mpr (hp_inj.ne hab)).pow _ _
  rw [hism.map_prod _ Finset.univ hcop]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hne : p k ^ α k ≠ 0 := pow_ne_zero _ (hp k).ne_zero
  rw [piltzTau_apply_eq_prod_primeFactors i hne]
  rcases eq_or_ne (α k) 0 with h0 | hpos
  · simp [h0]
  · have hpf : (p k ^ α k).primeFactors = {p k} := by
      rw [← Nat.support_factorization, (hp k).factorization_pow, Finsupp.support_single _ hpos]
    rw [hpf, Finset.prod_singleton, (hp k).factorization_pow, Finsupp.single_eq_same]

/-- Generation-count sequence `υ_i` of the divisor tree: `υ_0 = 0`, `υ_1 = ζ`, and
`υ_{i+1}(n) = ∑_{d ⋖ n} υ_i(d)` for `i ≥ 1`. -/
def treeGenUpsilon : ℕ → ArithmeticFunction ℕ
  | 0 => 0
  | 1 => ζ
  | i + 2 =>
    ⟨fun n ↦ if n = 0 then 0 else ∑ d ∈ n.properDivisors, treeGenUpsilon (i + 1) d, by simp⟩

@[simp]
theorem treeGenUpsilon_zero : treeGenUpsilon 0 = 0 := rfl

@[simp]
theorem treeGenUpsilon_one : treeGenUpsilon 1 = ζ := rfl

/-- Proper-divisor recurrence `υ_{i+2}(n) = ∑_{d ⋖ n} υ_{i+1}(d)` for `n ≠ 0`. -/
theorem treeGenUpsilon_succ_succ_apply (i : ℕ) {n : ℕ} (hn : n ≠ 0) :
    treeGenUpsilon (i + 2) n = ∑ d ∈ n.properDivisors, treeGenUpsilon (i + 1) d := by
  rw [treeGenUpsilon, coe_mk, ite_eq_right hn]

/-- Over `ℤ`, `υ_{i+1} = ζ * (ζ - 1) ^ i` under Dirichlet convolution. -/
theorem intCast_treeGenUpsilon_succ_eq_zeta_mul_sub_one_pow (i : ℕ) :
    ((treeGenUpsilon (i + 1) : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) =
      (ζ : ArithmeticFunction ℤ) * ((ζ : ArithmeticFunction ℤ) - 1) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hmul :
        (ζ : ArithmeticFunction ℤ) * ((ζ : ArithmeticFunction ℤ) - 1) ^ (i + 1) =
          ((ζ : ArithmeticFunction ℤ) - 1) *
            ((ζ : ArithmeticFunction ℤ) * ((ζ : ArithmeticFunction ℤ) - 1) ^ i) := by
      rw [_root_.pow_succ']
      ring
    rw [hmul, ← ih]
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [natCoe_apply, treeGenUpsilon_succ_succ_apply i hn, Nat.cast_sum,
        sub_mul, one_mul, sub_apply, coe_zeta_mul_apply, natCoe_apply,
        ← Nat.cons_self_properDivisors hn, Finset.sum_cons]
      simp only [natCoe_apply]
      ring

private lemma natCoe_add_fn (f g : ArithmeticFunction ℕ) :
    ((f + g : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) =
      (f : ArithmeticFunction ℤ) + (g : ArithmeticFunction ℤ) := by
  ext n; simp

/-- Convolution identity `υ_{i+2} + υ_{i+1} = ζ * υ_{i+1}` for all `i : ℕ`. -/
theorem treeGenUpsilon_add_eq_zeta_mul (i : ℕ) :
    treeGenUpsilon (i + 2) + treeGenUpsilon (i + 1) = ζ * treeGenUpsilon (i + 1) := by
  have hz :
      ((treeGenUpsilon (i + 2) + treeGenUpsilon (i + 1) : ArithmeticFunction ℕ) :
          ArithmeticFunction ℤ) =
        ((ζ * treeGenUpsilon (i + 1) : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) := by
    rw [natCoe_add_fn, natCoe_mul,
      intCast_treeGenUpsilon_succ_eq_zeta_mul_sub_one_pow (i + 1),
      intCast_treeGenUpsilon_succ_eq_zeta_mul_sub_one_pow i, _root_.pow_succ]
    ring
  ext n
  exact Nat.cast_injective (R := ℤ) (DFunLike.congr_fun hz n)

/-- Every proper divisor `d ∈ n.properDivisors` has strictly fewer prime factors with multiplicity:
`Ω d < Ω n`. -/
theorem cardFactors_lt_of_mem_properDivisors {d n : ℕ} (hd : d ∈ n.properDivisors) :
    Ω d < Ω n := by
  have hn0 : n ≠ 0 := by
    have := Nat.one_lt_of_mem_properDivisors hd
    omega
  obtain ⟨k, hk1, hmul⟩ := (Nat.mem_properDivisors_iff_exists hn0).mp hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_properDivisors hd).ne'
  have hk0 : k ≠ 0 := by omega
  have hOm : Ω n = Ω d + Ω k := by rw [hmul, cardFactors_mul hd0 hk0]
  have hkOm : 0 < Ω k := cardFactors_pos_iff_one_lt.mpr hk1
  omega

/-- Beyond depth `Ω(n)`, the generation counts vanish: `υ_{i+1}(n) = 0` for `Ω(n) < i`. -/
theorem treeGenUpsilon_eq_zero_of_lt {n i : ℕ} (hn : n ≠ 0) (hi : Ω n < i) :
    treeGenUpsilon (i + 1) n = 0 := by
  induction i generalizing n with
  | zero => omega
  | succ i ih =>
    rw [treeGenUpsilon_succ_succ_apply i hn]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_properDivisors hd).ne'
    have hlt := cardFactors_lt_of_mem_properDivisors hd
    exact ih hd0 (by omega)

/-- Decomposition of `κ₀(n)` by divisor-tree generations:
`κ₀(n) = ∑_{i=0}^{Ω(n)} υ_{i+1}(n)` for every `n ≠ 0`. -/
theorem kappaZero_eq_sum_treeGenUpsilon {n : ℕ} (hn : n ≠ 0) :
    kappaZero n = ∑ i ∈ Finset.range (Ω n + 1), treeGenUpsilon (i + 1) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Finset.sum_range_succ', treeGenUpsilon_one, zeta_apply_ne hn, add_comm]
    rw [kappaZero_apply_of_ne_zero hn]
    congr 1
    have hstep :
        ∑ x ∈ Finset.range (Ω n), treeGenUpsilon (x + 1 + 1) n =
          ∑ x ∈ Finset.range (Ω n), ∑ d ∈ n.properDivisors, treeGenUpsilon (x + 1) d :=
      Finset.sum_congr rfl fun x _ ↦ treeGenUpsilon_succ_succ_apply x hn
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_properDivisors hd).ne'
    have hdlt : d < n := (Nat.mem_properDivisors.mp hd).2
    have hOm : Ω d + 1 ≤ Ω n := cardFactors_lt_of_mem_properDivisors hd
    rw [ih d hdlt hd0]
    refine Finset.sum_subset (Finset.range_mono hOm) fun i _ hi ↦ ?_
    have hi_gt : Ω d < i :=
      Nat.lt_of_not_ge fun hle ↦ hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    exact treeGenUpsilon_eq_zero_of_lt hd0 hi_gt

end ArithmeticFunction

/-! ### 4. Geometric Divisor Trees -/

namespace Nat

/-- Rooted tree representing the geometric divisor tree of a positive integer: each node stores
the square side length `side` and the list of subtrees `arms` for its proper divisors. -/
inductive DivisorTree : Type
  | node (side : ℕ) (arms : List DivisorTree) : DivisorTree

/-- The divisor tree of `n`, rooted at a square of side length `n` with arms given recursively by
the divisor trees of its proper divisors. -/
def divisorTree (n : ℕ) : DivisorTree :=
  if _ : n = 0 then .node 0 []
  else
    .node n <|
      (properDivisorsList n).attach.map fun ⟨d, hd⟩ ↦
        have : d < n := (mem_properDivisors.mp (mem_properDivisorsList.mp hd)).2
        divisorTree d
termination_by n

@[simp]
theorem divisorTree_zero : divisorTree 0 = .node 0 [] := by
  rw [divisorTree, dite_eq_left rfl]

/-- Recursive unfolding of `Nat.divisorTree n` for `n ≠ 0`. -/
theorem divisorTree_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    divisorTree n = .node n ((properDivisorsList n).map divisorTree) := by
  conv_lhs => rw [divisorTree, dite_eq_right hn]
  congr 1
  simp

@[simp]
theorem divisorTree_one : divisorTree 1 = .node 1 [] := by
  rw [divisorTree_of_ne_zero one_ne_zero]
  simp [properDivisorsList]

namespace DivisorTree

/-- Total number of squares in a divisor tree. -/
def numSquares : DivisorTree → ℕ
  | .node _ arms => 1 + (arms.map numSquares).sum

@[simp, grind =]
theorem numSquares_node (s : ℕ) (arms : List DivisorTree) :
    numSquares (.node s arms) = 1 + (arms.map numSquares).sum := by
  rw [numSquares]

/-- Number of unit squares (squares of side length `1`) in a divisor tree. -/
def numUnitSquares : DivisorTree → ℕ
  | .node s arms => (if s = 1 then 1 else 0) + (arms.map numUnitSquares).sum

@[simp, grind =]
theorem numUnitSquares_node (s : ℕ) (arms : List DivisorTree) :
    numUnitSquares (.node s arms) = (if s = 1 then 1 else 0) + (arms.map numUnitSquares).sum := by
  rw [numUnitSquares]

/-- Number of squares at generation `i` (depth `i` from the root) in a divisor tree. -/
def generationCount : ℕ → DivisorTree → ℕ
  | 0, .node _ _ => 1
  | i + 1, .node _ arms => (arms.map (generationCount i)).sum

@[simp, grind =]
theorem generationCount_zero (t : DivisorTree) : generationCount 0 t = 1 := by
  cases t; rfl

@[simp, grind =]
theorem generationCount_succ (i s : ℕ) (arms : List DivisorTree) :
    generationCount (i + 1) (.node s arms) = (arms.map (generationCount i)).sum := rfl

/-- Maximum depth (longest root-to-leaf path) in a divisor tree. -/
def treeDepth : DivisorTree → ℕ
  | .node _ arms => (arms.map fun t ↦ t.treeDepth + 1).foldr max 0

@[simp, grind =]
theorem treeDepth_node (s : ℕ) (arms : List DivisorTree) :
    treeDepth (.node s arms) = (arms.map fun t ↦ t.treeDepth + 1).foldr max 0 := by
  rw [treeDepth]

private theorem foldr_max_le_iff (l : List ℕ) (m : ℕ) :
    l.foldr max 0 ≤ m ↔ ∀ x ∈ l, x ≤ m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

private theorem le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 :=
  (foldr_max_le_iff l (l.foldr max 0)).mp le_rfl x hx

/-- Total square count of `divisorTree n` equals `κ₀(n)` for all `n ≥ 1`. -/
theorem numSquares_divisorTree {n : ℕ} (hn : n ≠ 0) :
    (divisorTree n).numSquares = ArithmeticFunction.kappaZero n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [divisorTree_of_ne_zero hn, numSquares_node, List.map_map,
      ArithmeticFunction.kappaZero_apply_of_ne_zero hn]
    congr 1
    change ((properDivisorsList n).map (fun x ↦ (divisorTree x).numSquares)).sum = _
    rw [sum_map_properDivisorsList]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    exact ih d (mem_properDivisors.mp hd).2 (pos_of_mem_properDivisors hd).ne'

/-- Unit-square count of `divisorTree n` equals `K(n)` for all `n ≥ 1`. -/
theorem numUnitSquares_divisorTree {n : ℕ} (hn : n ≠ 0) :
    (divisorTree n).numUnitSquares = ArithmeticFunction.kalmarK n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [divisorTree_of_ne_zero hn, numUnitSquares_node, List.map_map,
      ArithmeticFunction.kalmarK_rec hn]
    have hhead : (if n = 1 then 1 else 0) = (1 : ArithmeticFunction ℕ) n := rfl
    rw [hhead]
    congr 1
    change ((properDivisorsList n).map (fun x ↦ (divisorTree x).numUnitSquares)).sum = _
    rw [sum_map_properDivisorsList]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    exact ih d (mem_properDivisors.mp hd).2 (pos_of_mem_properDivisors hd).ne'

/-- Generation count at depth `i` in `divisorTree n` equals `υ_{i+1}(n)` for all `n ≥ 1`. -/
theorem generationCount_divisorTree (i : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (divisorTree n).generationCount i = ArithmeticFunction.treeGenUpsilon (i + 1) n := by
  induction i generalizing n with
  | zero => simp [ArithmeticFunction.zeta_apply_ne hn]
  | succ i ih =>
    rw [divisorTree_of_ne_zero hn, generationCount_succ, List.map_map,
      ArithmeticFunction.treeGenUpsilon_succ_succ_apply i hn]
    change ((properDivisorsList n).map (fun x ↦ (divisorTree x).generationCount i)).sum = _
    rw [sum_map_properDivisorsList]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    exact ih (pos_of_mem_properDivisors hd).ne'

/-- Depth of `divisorTree n` equals `Ω(n)` for all `n ≥ 1`. -/
theorem treeDepth_divisorTree {n : ℕ} (hn : n ≠ 0) : (divisorTree n).treeDepth = Ω n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [divisorTree_of_ne_zero hn, treeDepth_node, List.map_map]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [properDivisorsList]
    · have hle :
          ((properDivisorsList n).map ((fun t ↦ t.treeDepth + 1) ∘ divisorTree)).foldr max 0 ≤
            Ω n := by
        rw [foldr_max_le_iff]
        intro y hy
        rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
        have hdm : d ∈ n.properDivisors := mem_properDivisorsList.mp hd
        have hd0 : d ≠ 0 := (pos_of_mem_properDivisors hdm).ne'
        have hdlt : d < n := (mem_properDivisors.mp hdm).2
        simp only [Function.comp_apply, ih d hdlt hd0]
        exact ArithmeticFunction.cardFactors_lt_of_mem_properDivisors hdm
      have hp : n.minFac.Prime := Nat.minFac_prime hn1
      let d₀ : ℕ := n / n.minFac
      have hdvd : d₀ ∣ n := Nat.div_dvd_of_dvd (Nat.minFac_dvd n)
      have hd0_pos : 0 < d₀ := Nat.div_pos (Nat.minFac_le (Nat.pos_of_ne_zero hn)) hp.pos
      have hd0_lt : d₀ < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
      have hd0_mem : d₀ ∈ n.properDivisors := mem_properDivisors.mpr ⟨hdvd, hd0_lt⟩
      have hOm_eq : Ω n = Ω d₀ + 1 := by
        have hmul : n = d₀ * n.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm
        conv_lhs => rw [hmul]
        rw [ArithmeticFunction.cardFactors_mul hd0_pos.ne' hp.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hp]
      have hge :
          Ω n ≤
            ((properDivisorsList n).map ((fun t ↦ t.treeDepth + 1) ∘ divisorTree)).foldr max 0 := by
        have hmem_map :
            (divisorTree d₀).treeDepth + 1 ∈
              (properDivisorsList n).map ((fun t ↦ t.treeDepth + 1) ∘ divisorTree) :=
          List.mem_map.mpr ⟨d₀, mem_properDivisorsList.mpr hd0_mem, rfl⟩
        have hle_max := le_foldr_max_of_mem hmem_map
        rw [ih d₀ hd0_lt hd0_pos.ne', ← hOm_eq] at hle_max
        exact hle_max
      exact le_antisymm hle hge

/-- Generations beyond `Ω(n)` in `divisorTree n` are empty. -/
theorem generationCount_divisorTree_eq_zero_of_lt {n i : ℕ} (hn : n ≠ 0) (hi : Ω n < i) :
    (divisorTree n).generationCount i = 0 := by
  rw [generationCount_divisorTree i hn]
  exact ArithmeticFunction.treeGenUpsilon_eq_zero_of_lt hn hi

/-- Total square count of `divisorTree n` equals the sum of its generation counts `0 ≤ i ≤ Ω(n)`. -/
theorem numSquares_divisorTree_eq_sum_generationCount {n : ℕ} (hn : n ≠ 0) :
    (divisorTree n).numSquares =
      ∑ i ∈ Finset.range (Ω n + 1), (divisorTree n).generationCount i := by
  rw [numSquares_divisorTree hn, ArithmeticFunction.kappaZero_eq_sum_treeGenUpsilon hn]
  exact Finset.sum_congr rfl fun i _ ↦ (generationCount_divisorTree i hn).symm

end DivisorTree

/-! ### 5. Maximal Prime Exponent and Prime-Signature Invariance -/

/-- The largest prime exponent `α*(n) = max_{p ∣ n} v_p(n)` in the prime factorization of `n`
(`0` for `n ≤ 1`). -/
def maxPrimeExponent (n : ℕ) : ℕ :=
  n.primeFactors.sup n.factorization

/-- Definitional unfolding of `Nat.maxPrimeExponent`. -/
theorem maxPrimeExponent_def (n : ℕ) :
    maxPrimeExponent n = n.primeFactors.sup n.factorization := rfl

@[simp]
theorem maxPrimeExponent_zero : maxPrimeExponent 0 = 0 := by
  simp [maxPrimeExponent_def]

@[simp]
theorem maxPrimeExponent_one : maxPrimeExponent 1 = 0 := by
  simp [maxPrimeExponent_def]

/-- For every prime `p` and exponent `k`, `maxPrimeExponent (p ^ k) = k`. -/
@[simp]
theorem maxPrimeExponent_prime_pow {p k : ℕ} (hp : p.Prime) :
    maxPrimeExponent (p ^ k) = k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hpf : (p ^ k).primeFactors = {p} := by
      rw [← Nat.support_factorization, hp.factorization_pow, Finsupp.support_single _ hk]
    simp [maxPrimeExponent_def, hpf, hp.factorization_pow]

/-- Every prime exponent `n.factorization p` is bounded by `n.maxPrimeExponent`. -/
theorem factorization_le_maxPrimeExponent (n p : ℕ) :
    n.factorization p ≤ maxPrimeExponent n := by
  by_cases hp : p ∈ n.primeFactors
  · exact Finset.le_sup (f := n.factorization) hp
  · have h0 : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [support_factorization])
    rw [h0]
    exact Nat.zero_le _

/-- `1 ≤ maxPrimeExponent n` if and only if `2 ≤ n`. -/
theorem one_le_maxPrimeExponent_iff {n : ℕ} : 1 ≤ maxPrimeExponent n ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra! hlt
    interval_cases n <;> simp at h
  · intro h
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmem : n.minFac ∈ n.primeFactors :=
      mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, by omega⟩
    have hpos : 1 ≤ n.factorization n.minFac :=
      hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
    exact hpos.trans (factorization_le_maxPrimeExponent n n.minFac)

/-- For `2 ≤ n`, there exists a prime `p ∈ n.primeFactors` achieving `maxPrimeExponent n`. -/
theorem exists_prime_factorization_eq_maxPrimeExponent {n : ℕ} (hn : 2 ≤ n) :
    ∃ p ∈ n.primeFactors, n.factorization p = maxPrimeExponent n := by
  have hne : n.primeFactors.Nonempty := by
    refine ⟨n.minFac, mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup n.primeFactors hne n.factorization
  exact ⟨p, hp, hmax.symm⟩

end Nat

namespace ArithmeticFunction

open _root_.ArithmeticFunction

/-- `piltzTau i` depends only on the prime signature of `n`. -/
theorem piltzTau_eq_of_primeFactors_equiv {i m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (e : m.primeFactors ≃ n.primeFactors)
    (he : ∀ p : m.primeFactors, n.factorization (e p) = m.factorization p.1) :
    piltzTau i m = piltzTau i n := by
  rw [piltzTau_apply_eq_prod_primeFactors i hm,
    piltzTau_apply_eq_prod_primeFactors i hn,
    ← Finset.prod_coe_sort m.primeFactors, ← Finset.prod_coe_sort n.primeFactors]
  exact Fintype.prod_equiv e _ _ fun p ↦ by rw [he p]

private lemma cardFactors_eq_of_primeFactors_equiv {m n : ℕ}
    (e : m.primeFactors ≃ n.primeFactors)
    (he : ∀ p : m.primeFactors, n.factorization (e p) = m.factorization p.1) :
    Ω m = Ω n := by
  have hm_sum : Ω m = ∑ p ∈ m.primeFactors, m.factorization p := by
    rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hn_sum : Ω n = ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  rw [hm_sum, hn_sum, ← Finset.sum_coe_sort m.primeFactors, ← Finset.sum_coe_sort n.primeFactors]
  exact Fintype.sum_equiv e _ _ fun p ↦ (he p).symm

/-- Inclusion-exclusion formula expressing `υ_{i+1}(x)` in terms of Piltz divisor functions
`τ_{j+1}(x)`: `(υ_{i+1}(x) : ℤ) = ∑ j ∈ range (i + 1), (-1)^(i - j) * i.choose j * τ_{j+1}(x)`. -/
theorem intCast_treeGenUpsilon_succ_apply (i x : ℕ) :
    ((treeGenUpsilon (i + 1) x : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * (piltzTau (j + 1) x : ℤ) := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f x)
    (intCast_treeGenUpsilon_succ_eq_zeta_mul_sub_one_pow i)
  rw [natCoe_apply, sub_eq_add_neg, add_pow, Finset.mul_sum, sum_apply] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hpow :
      (ζ : ArithmeticFunction ℤ) *
          ((ζ : ArithmeticFunction ℤ) ^ j * (-1 : ArithmeticFunction ℤ) ^ (i - j) *
            ((i.choose j : ℕ) : ArithmeticFunction ℤ)) =
        ((-1 : ℤ) ^ (i - j) * (i.choose j : ℤ)) • (ζ : ArithmeticFunction ℤ) ^ (j + 1) := by
    rw [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      _root_.pow_succ']
    ring
  have hpow2 :
      (ζ : ArithmeticFunction ℤ) ^ (j + 1) = (piltzTau (j + 1) : ArithmeticFunction ℤ) := by
    rw [piltzTau_def, coe_zeta_pow]
  rw [hpow, hpow2, smul_apply, smul_eq_mul, natCoe_apply]

/-- `treeGenUpsilon i` depends only on the prime signature of `n`. -/
theorem treeGenUpsilon_eq_of_primeFactors_equiv (i : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (e : m.primeFactors ≃ n.primeFactors)
    (he : ∀ p : m.primeFactors, n.factorization (e p) = m.factorization p.1) :
    treeGenUpsilon i m = treeGenUpsilon i n := by
  rcases i with _ | i
  · simp
  · apply Nat.cast_injective (R := ℤ)
    rw [intCast_treeGenUpsilon_succ_apply, intCast_treeGenUpsilon_succ_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [piltzTau_eq_of_primeFactors_equiv hm hn e he]

/-- `κ₀(n)` depends only on the prime signature of `n`. -/
theorem kappaZero_eq_of_primeFactors_equiv {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (e : m.primeFactors ≃ n.primeFactors)
    (he : ∀ p : m.primeFactors, n.factorization (e p) = m.factorization p.1) :
    kappaZero m = kappaZero n := by
  rw [kappaZero_eq_sum_treeGenUpsilon hm, kappaZero_eq_sum_treeGenUpsilon hn,
    cardFactors_eq_of_primeFactors_equiv e he]
  exact Finset.sum_congr rfl fun i _ ↦ treeGenUpsilon_eq_of_primeFactors_equiv (i + 1) hm hn e he

/-- `K(n)` depends only on the prime signature of `n`. -/
theorem kalmarK_eq_of_primeFactors_equiv {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (e : m.primeFactors ≃ n.primeFactors)
    (he : ∀ p : m.primeFactors, n.factorization (e p) = m.factorization p.1) :
    kalmarK m = kalmarK n := by
  have hk := kappaZero_eq_of_primeFactors_equiv hm hn e he
  have h2m := DFunLike.congr_fun two_smul_kalmarK_eq_one_add_kappaZero m
  have h2n := DFunLike.congr_fun two_smul_kalmarK_eq_one_add_kappaZero n
  simp only [smul_apply, smul_eq_mul, add_apply] at h2m h2n
  have h1mn : (1 : ArithmeticFunction ℕ) m = (1 : ArithmeticFunction ℕ) n := by
    by_cases hm1 : m = 1
    · subst hm1
      have hcard : n.primeFactors.card = 0 := by
        simpa using (Fintype.card_congr e).symm
      have hn1 : n = 1 := by
        by_contra hn1
        have hp : n.minFac.Prime := Nat.minFac_prime hn1
        have hmem : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn⟩
        have : 0 < n.primeFactors.card := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      simp [hn1]
    · have hm_ne : m.primeFactors.Nonempty := by
        refine ⟨m.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm1, Nat.minFac_dvd m, hm⟩⟩
      have hcard : 0 < n.primeFactors.card := by
        have := Fintype.card_congr e
        have hpos : 0 < m.primeFactors.card := Finset.card_pos.mpr hm_ne
        simp only [Fintype.card_coe] at this
        omega
      have hn1 : n ≠ 1 := by rintro rfl; simp at hcard
      simp [one_apply_ne hm1, one_apply_ne hn1]
  omega

end ArithmeticFunction

end Papers.arxiv_2307_16691
