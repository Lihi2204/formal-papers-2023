module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiya Duan, Guangjun Zhu, Yijun Cui, Jiaxin
   Li, "Integral closure and normality of edge ideals of some edge-weighted graphs",
   arXiv:2308.06016v1, https://arxiv.org/abs/2308.06016v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Path-Edge Monomial Divisibility and Floor-Ceiling Rounding

This module formalizes elementary floor-ceiling rounding inequalities on nonnegative real numbers
and path-edge monomial divisibility results for exponent vectors constrained by linear path
inequalities. Given an exponent vector `a : Fin n →₀ ℕ` and a real vector `y` satisfying the
adjacent-sum bounds along a path of `n` vertices, we construct an integral path edge packing
`c : Fin (n - 1) → ℕ` beneath `a` of total weight at least `⌈∑ y⌉₊`, and bridge such packings to
divisibility of `MvPolynomial.monomial a 1` by a product of `⌈∑ y⌉₊` path-edge monomials
`X i * X (i + 1)` over any commutative semiring.

## Main declarations

* `Real.le_natCeil_add_natFloor_of_le_add`, `Real.natCeil_add_natFloor_le_of_add_le`,
  `Real.mul_natFloor_add_natCeil_le`: floor-ceiling rounding bounds for nonnegative real numbers.
* `MvPolynomial.altPrefixSum`, `MvPolynomial.altPrefixSum_def`, `MvPolynomial.altPrefixSum_zero`,
  `MvPolynomial.altPrefixSum_succ`: alternating prefix sums of a natural-number exponent vector.
* `MvPolynomial.IsPathEdgePack`, `MvPolynomial.isPathEdgePack_def`,
  `MvPolynomial.isPathEdgePack_iff`, `MvPolynomial.exists_prod_pathEdge_dvd_of_isPathEdgePack`:
  path edge-packing predicate and divisibility bridge to products of path-edge monomials.
* `MvPolynomial.exists_pathEdgePack_of_system2_part1`,
  `MvPolynomial.exists_pathEdgePack_of_system2_part2`,
  `MvPolynomial.exists_prod_pathEdge_dvd_of_system2`: edge packings and monomial divisibility for
  the two-sided path system with `n` variables.
* `MvPolynomial.exists_pathEdgePack_of_system3_part1`,
  `MvPolynomial.exists_pathEdgePack_of_system3_part2`,
  `MvPolynomial.exists_pathEdgePack_of_system3_part3`,
  `MvPolynomial.exists_pathEdgePack_of_system3_part4`,
  `MvPolynomial.exists_prod_pathEdge_dvd_of_system3`: edge packings and monomial divisibility for
  the four structural regimes of the `(n - 1)`-variable path system.
* `MvPolynomial.exists_pathEdgePack_of_pathSystem`,
  `MvPolynomial.exists_prod_pathEdge_dvd_of_pathSystem`: unconditional path edge packing and
  monomial divisibility for every path system on `n ≥ 2` vertices.

## Source correspondence

Formalizes Section 4 rounding and path-divisibility results from
`main.tex` (S. Duan, G. Zhu, Y. Cui, J. Li, *Integral closure and
normality of edge ideals of some edge-weighted graphs*):

* `\label{Rounding}` (items `\label{Rounding_1}`, `\label{Rounding_2}`, and the weighted form used
  in `\label{eqn: May3_1}`): `Real.le_natCeil_add_natFloor_of_le_add`,
  `Real.natCeil_add_natFloor_le_of_add_le`, `Real.mul_natFloor_add_natCeil_le`.
* `\label{divide}` (items `\label{divide-1}`, `\label{divide-2}`):
  `MvPolynomial.exists_pathEdgePack_of_system2_part1`,
  `MvPolynomial.exists_pathEdgePack_of_system2_part2`,
  `MvPolynomial.exists_prod_pathEdge_dvd_of_system2`.
* `\label{divide2}` (items `\label{divide-3}`, `\label{divide-4}`, `\label{divide-5}`,
  `\label{divide-6}`):
  `MvPolynomial.exists_pathEdgePack_of_system3_part1`,
  `MvPolynomial.exists_pathEdgePack_of_system3_part2`,
  `MvPolynomial.exists_pathEdgePack_of_system3_part3`,
  `MvPolynomial.exists_pathEdgePack_of_system3_part4`,
  `MvPolynomial.exists_prod_pathEdge_dvd_of_system3`.
* `\label{divide3}`: `MvPolynomial.exists_pathEdgePack_of_pathSystem`,
  `MvPolynomial.exists_prod_pathEdge_dvd_of_pathSystem`.

-/

@[expose] public section

namespace Papers.arxiv_2308_06016

namespace Real

/-- If `x, y ≥ 0` and `k ≤ x + y` for a natural number `k`, then `k ≤ ⌈x⌉₊ + ⌊y⌋₊`. -/
theorem le_natCeil_add_natFloor_of_le_add {k : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (k : ℝ) ≤ x + y) : k ≤ ⌈x⌉₊ + ⌊y⌋₊ := by
  have h1 : (((k : ℤ) - ⌈x⌉ : ℤ) : ℝ) ≤ y := by
    have hceil : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
    push_cast
    linarith
  have h2 : (k : ℤ) - ⌈x⌉ ≤ ⌊y⌋ := Int.le_floor.mpr h1
  have hx' : ⌈x⌉ = (⌈x⌉₊ : ℤ) := by
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · cases hcx : ⌈x⌉₊ with
      | zero => push_cast; linarith
      | succ m =>
        have hnot : ¬ x ≤ (m : ℝ) := by
          intro hle
          have hle' : ⌈x⌉₊ ≤ m := Nat.ceil_le.mpr hle
          omega
        push_cast
        linarith
    · exact_mod_cast Nat.le_ceil x
  have hy' : ⌊y⌋ = (⌊y⌋₊ : ℤ) := (Int.natCast_floor_eq_floor hy).symm
  omega

/-- If `x, y ≥ 0` and `x + y ≤ k` for a natural number `k`, then `⌈x⌉₊ + ⌊y⌋₊ ≤ k`. -/
theorem natCeil_add_natFloor_le_of_add_le {k : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x + y ≤ (k : ℝ)) : ⌈x⌉₊ + ⌊y⌋₊ ≤ k := by
  have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have hfl_le : ⌊y⌋₊ ≤ k := by
    exact_mod_cast (show (⌊y⌋₊ : ℝ) ≤ k by linarith)
  have hceil : ⌈x⌉₊ ≤ k - ⌊y⌋₊ := by
    rw [Nat.ceil_le, Nat.cast_sub hfl_le]
    linarith
  omega

/-- If `x, y ≥ 0` and `w * y + x ≤ a` for natural numbers `w, a`, then `w * ⌊y⌋₊ + ⌈x⌉₊ ≤ a`. -/
theorem mul_natFloor_add_natCeil_le {w a : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (w : ℝ) * y + x ≤ (a : ℝ)) : w * ⌊y⌋₊ + ⌈x⌉₊ ≤ a := by
  have hwy : (w : ℝ) * (⌊y⌋₊ : ℝ) ≤ (w : ℝ) * y :=
    mul_le_mul_of_nonneg_left (Nat.floor_le hy) (Nat.cast_nonneg w)
  have hmul_le : w * ⌊y⌋₊ ≤ a := by
    exact_mod_cast (show ((w * ⌊y⌋₊ : ℕ) : ℝ) ≤ a by push_cast; linarith)
  have hceil : ⌈x⌉₊ ≤ a - w * ⌊y⌋₊ := by
    rw [Nat.ceil_le, Nat.cast_sub hmul_le]
    push_cast
    linarith
  omega

end Real

namespace MvPolynomial

open _root_.MvPolynomial

/-! ### Alternating prefix sums -/

/-- The alternating prefix sum `a j - a (j - 1) + ⋯ + (-1)^j * a 0` in `ℤ`. -/
def altPrefixSum {n : ℕ} (a : Fin n → ℕ) (j : Fin n) : ℤ :=
  ∑ i : Fin (j.1 + 1), (-1 : ℤ) ^ (j.1 - i.1) * (a ⟨i.1, by omega⟩ : ℤ)

/-- Definitional unfolding of `altPrefixSum`. -/
lemma altPrefixSum_def {n : ℕ} (a : Fin n → ℕ) (j : Fin n) :
    altPrefixSum a j =
      ∑ i : Fin (j.1 + 1), (-1 : ℤ) ^ (j.1 - i.1) * (a ⟨i.1, by omega⟩ : ℤ) := rfl

@[simp, grind =]
lemma altPrefixSum_zero {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) :
    altPrefixSum a ⟨0, hn⟩ = (a ⟨0, hn⟩ : ℤ) := by
  rw [altPrefixSum_def]
  simp

/-- One-step recurrence for alternating prefix sums:
`altPrefixSum a (j + 1) = a (j + 1) - altPrefixSum a j`. -/
lemma altPrefixSum_succ {n : ℕ} (a : Fin n → ℕ) {j : ℕ} (h : j + 1 < n) :
    altPrefixSum a ⟨j + 1, h⟩ = (a ⟨j + 1, h⟩ : ℤ) - altPrefixSum a ⟨j, by omega⟩ := by
  rw [altPrefixSum_def, altPrefixSum_def, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul, Fin.val_castSucc]
  rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : j + 1 - i.1 = (j - i.1) + 1 := by omega
  rw [hi, pow_succ]
  ring

/-! ### Path edge packings and monomial divisibility -/

/-- A vector `c : Fin (n - 1) → ℕ` of multiplicities on the path edges `{i, i + 1}` is a valid
edge packing beneath an exponent vector `a : Fin n →₀ ℕ` if the total multiplicity incident to each
vertex `v` is at most `a v`. -/
def IsPathEdgePack {n : ℕ} (a : Fin n →₀ ℕ) (c : Fin (n - 1) → ℕ) : Prop :=
  ∀ v : Fin n,
    (if h : 0 < v.1 then c ⟨v.1 - 1, by omega⟩ else 0) +
      (if h : v.1 + 1 < n then c ⟨v.1, by omega⟩ else 0) ≤ a v

/-- Definitional unfolding of `IsPathEdgePack`. -/
lemma isPathEdgePack_def {n : ℕ} (a : Fin n →₀ ℕ) (c : Fin (n - 1) → ℕ) :
    IsPathEdgePack a c =
      ∀ v : Fin n,
        (if h : 0 < v.1 then c ⟨v.1 - 1, by omega⟩ else 0) +
          (if h : v.1 + 1 < n then c ⟨v.1, by omega⟩ else 0) ≤ a v := rfl

@[simp, grind =]
lemma isPathEdgePack_iff {n : ℕ} (a : Fin n →₀ ℕ) (c : Fin (n - 1) → ℕ) :
    IsPathEdgePack a c ↔
      ∀ v : Fin n,
        (if h : 0 < v.1 then c ⟨v.1 - 1, by omega⟩ else 0) +
          (if h : v.1 + 1 < n then c ⟨v.1, by omega⟩ else 0) ≤ a v := Iff.rfl

private lemma exists_le_sum_eq : ∀ {m : ℕ} (c : Fin m → ℕ) {h : ℕ},
    h ≤ ∑ i : Fin m, c i → ∃ c' : Fin m → ℕ, (∀ i, c' i ≤ c i) ∧ ∑ i : Fin m, c' i = h
  | 0, _, h, hh => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at hh
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hh]⟩
  | m + 1, c, h, hh => by
    rw [Fin.sum_univ_castSucc] at hh
    let lastVal := min h (c (Fin.last m))
    have hrem : h - lastVal ≤ ∑ i : Fin m, c i.castSucc := by omega
    obtain ⟨c₀, hc₀_le, hc₀_sum⟩ := exists_le_sum_eq (fun i : Fin m ↦ c i.castSucc) hrem
    refine ⟨Fin.snoc c₀ lastVal, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [lastVal]
      · simpa using hc₀_le j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hc₀_sum]
      omega

private lemma prod_monomial_one {R ι : Type*} [CommSemiring R] {α : Type*} (s : Finset α)
    (f : α → ι →₀ ℕ) :
    ∏ i ∈ s, monomial (f i) (1 : R) = monomial (∑ i ∈ s, f i) (1 : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, monomial_mul_monomial, one_mul]

private lemma pathEdge_prod_eq_monomial {R : Type*} [CommSemiring R] {n : ℕ}
    (c : Fin (n - 1) → ℕ) :
    (∏ i : Fin (n - 1),
      (X ⟨i.1, by omega⟩ * X ⟨i.1 + 1, by omega⟩ : MvPolynomial (Fin n) R) ^ c i) =
      monomial
        (∑ i : Fin (n - 1),
          c i • (Finsupp.single (⟨i.1, by omega⟩ : Fin n) 1 +
            Finsupp.single (⟨i.1 + 1, by omega⟩ : Fin n) 1))
        (1 : R) := by
  have hterm : ∀ i : Fin (n - 1),
      (X ⟨i.1, by omega⟩ * X ⟨i.1 + 1, by omega⟩ : MvPolynomial (Fin n) R) ^ c i =
        monomial (c i • (Finsupp.single (⟨i.1, by omega⟩ : Fin n) 1 +
          Finsupp.single (⟨i.1 + 1, by omega⟩ : Fin n) 1)) (1 : R) := by
    intro i
    rw [X, X, monomial_mul_monomial, one_mul, monomial_pow, one_pow]
  simp_rw [hterm]
  exact prod_monomial_one Finset.univ _

private lemma finsupp_sum_apply_aux {ι α : Type*} (s : Finset α) (f : α → ι →₀ ℕ) (v : ι) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

private lemma pathEdge_degree_apply {n : ℕ} (c : Fin (n - 1) → ℕ) (v : Fin n) :
    (∑ i : Fin (n - 1),
      (c i • (Finsupp.single (⟨i.1, by omega⟩ : Fin n) 1 +
        Finsupp.single (⟨i.1 + 1, by omega⟩ : Fin n) 1) : Fin n →₀ ℕ)) v =
      (if h : 0 < v.1 then c ⟨v.1 - 1, by omega⟩ else 0) +
        (if h : v.1 + 1 < n then c ⟨v.1, by omega⟩ else 0) := by
  rw [finsupp_sum_apply_aux]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.add_apply,
    Finsupp.single_apply, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · by_cases hv : 0 < v.1
    · simp only [hv, ↓reduceDIte]
      have hmem : (⟨v.1 - 1, by omega⟩ : Fin (n - 1)) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨v.1 - 1, by omega⟩]
      · have heq : (⟨(v.1 - 1) + 1, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
        simp [heq]
      · intro i _ hne
        have hne' : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ v := by
          intro h
          apply hne
          have hval : i.1 + 1 = v.1 := congrArg Fin.val h
          exact Fin.ext (by dsimp; omega)
        simp [hne']
      · intro h; exact (h hmem).elim
    · simp only [hv, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ v := by
        intro h
        have hval : i.1 + 1 = v.1 := congrArg Fin.val h
        omega
      simp [hne]
  · by_cases hv : v.1 + 1 < n
    · simp only [hv, ↓reduceDIte]
      have hmem : (⟨v.1, by omega⟩ : Fin (n - 1)) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨v.1, by omega⟩]
      · simp
      · intro i _ hne
        have hne' : (⟨i.1, by omega⟩ : Fin n) ≠ v := by
          intro h
          apply hne
          have hval : i.1 = v.1 := congrArg Fin.val h
          exact Fin.ext hval
        simp [hne']
      · intro h; exact (h hmem).elim
    · simp only [hv, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (⟨i.1, by omega⟩ : Fin n) ≠ v := by
        intro h
        have hval : i.1 = v.1 := congrArg Fin.val h
        omega
      simp [hne]

/-- Any path edge packing `c` beneath `a` with total weight at least `h` yields `h` path-edge
monomials `X (e t) * X (e t + 1)` whose product divides `monomial a 1`. -/
theorem exists_prod_pathEdge_dvd_of_isPathEdgePack {R : Type*} [CommSemiring R] {n : ℕ}
    {a : Fin n →₀ ℕ} {c : Fin (n - 1) → ℕ} (hpack : IsPathEdgePack a c) {h : ℕ}
    (hh : h ≤ ∑ i : Fin (n - 1), c i) :
    ∃ e : Fin h → Fin (n - 1),
      (∏ t : Fin h,
        (X ⟨(e t).1, by omega⟩ * X ⟨(e t).1 + 1, by omega⟩ : MvPolynomial (Fin n) R)) ∣
        monomial a (1 : R) := by
  obtain ⟨c', hc'_le, hc'_sum⟩ := exists_le_sum_eq c hh
  have hpack' : IsPathEdgePack a c' := by
    rw [isPathEdgePack_iff] at hpack ⊢
    intro v
    refine le_trans ?_ (hpack v)
    gcongr
    · split_ifs
      · exact hc'_le _
      · exact le_rfl
    · split_ifs
      · exact hc'_le _
      · exact le_rfl
  have hcard : Fintype.card (Σ i : Fin (n - 1), Fin (c' i)) = h := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using hc'_sum
  obtain ⟨eqv⟩ : Nonempty (Fin h ≃ Σ i : Fin (n - 1), Fin (c' i)) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  refine ⟨fun t ↦ (eqv t).1, ?_⟩
  let g : Fin (n - 1) → MvPolynomial (Fin n) R := fun i ↦
    X ⟨i.1, by omega⟩ * X ⟨i.1 + 1, by omega⟩
  have hprod : (∏ t : Fin h, g (eqv t).1) = ∏ i : Fin (n - 1), g i ^ c' i := by
    calc
      (∏ t : Fin h, g (eqv t).1)
          = ∏ p : (Σ i : Fin (n - 1), Fin (c' i)), g p.1 :=
            Equiv.prod_comp eqv (fun p : (Σ i : Fin (n - 1), Fin (c' i)) ↦ g p.1)
      _ = ∏ i : Fin (n - 1), ∏ _ : Fin (c' i), g i := Fintype.prod_sigma _
      _ = ∏ i : Fin (n - 1), g i ^ c' i := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp
  change (∏ t : Fin h, g (eqv t).1) ∣ monomial a (1 : R)
  rw [hprod]
  dsimp only [g]
  rw [pathEdge_prod_eq_monomial]
  let d : Fin n →₀ ℕ :=
    ∑ i : Fin (n - 1),
      c' i • (Finsupp.single (⟨i.1, by omega⟩ : Fin n) 1 +
        Finsupp.single (⟨i.1 + 1, by omega⟩ : Fin n) 1)
  have hd_le : d ≤ a := by
    intro v
    dsimp only [d]
    rw [pathEdge_degree_apply]
    exact (isPathEdgePack_iff a c').mp hpack' v
  refine ⟨monomial (a - d) (1 : R), ?_⟩
  rw [monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hd_le]

/-! ### Helper sum lemmas for alternating prefixes and `Fin` splits -/

private lemma sum_fin_cast {M : Type*} [AddCommMonoid M] {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (f : Fin m₁ → M) :
    ∑ i : Fin m₁, f i = ∑ j : Fin m₂, f ⟨j.1, by omega⟩ := by
  subst h
  rfl

private lemma sum_fin_split_one {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 1 ≤ k)
    (f : Fin k → M) :
    ∑ i : Fin k, f i = f ⟨0, by omega⟩ + ∑ j : Fin (k - 1), f ⟨j.1 + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Fin.sum_univ_succ]
  rfl

private lemma sum_fin_split_last {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 1 ≤ k)
    (f : Fin k → M) :
    ∑ i : Fin k, f i = (∑ j : Fin (k - 1), f ⟨j.1, by omega⟩) + f ⟨k - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma sum_altPrefixSum_add_two {n : ℕ} (a : Fin n → ℕ) {m : ℕ} (hm : m + 2 ≤ n) :
    ∑ i : Fin (m + 2), altPrefixSum a ⟨i.1, by omega⟩ =
      (∑ i : Fin m, altPrefixSum a ⟨i.1, by omega⟩) + (a ⟨m + 1, by omega⟩ : ℤ) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc]
  have h1 : altPrefixSum a ⟨m + 1, by omega⟩ =
      (a ⟨m + 1, by omega⟩ : ℤ) - altPrefixSum a ⟨m, by omega⟩ :=
    altPrefixSum_succ a (by omega)
  omega

private lemma sum_y_le_sum_altPrefixSum {n k : ℕ} (hkn : k ≤ n) {a : Fin n → ℕ} {y : Fin k → ℝ}
    (hy_first : ∀ h0 : 0 < k, y ⟨0, h0⟩ ≤ (a ⟨0, by omega⟩ : ℝ))
    (hy_step : ∀ i : Fin (k - 1),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ)) :
    ∀ m : ℕ, (hm : m ≤ k) →
      ∑ i : Fin m, y ⟨i.1, by omega⟩ ≤
        ((∑ i : Fin m, altPrefixSum a ⟨i.1, by omega⟩ : ℤ) : ℝ)
  | 0, _ => by simp
  | 1, hm => by
    have h0 : 0 < k := by omega
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    have hzero : altPrefixSum a ⟨0, by omega⟩ = (a ⟨0, by omega⟩ : ℤ) :=
      altPrefixSum_zero (by omega) a
    simpa [hzero] using hy_first h0
  | m + 2, hm => by
    have ih := sum_y_le_sum_altPrefixSum hkn hy_first hy_step m (by omega)
    rw [sum_altPrefixSum_add_two a (by omega), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    have hstep := hy_step ⟨m, by omega⟩
    dsimp only at hstep
    rw [Int.cast_add, Int.cast_natCast]
    linarith

private lemma sum_y_le_sum_altPrefixSum_last {n : ℕ} {a : Fin n → ℕ} {y : Fin n → ℝ}
    (hy_first : ∀ h0 : 0 < n, y ⟨0, h0⟩ ≤ (a ⟨0, h0⟩ : ℝ))
    (hy_step : ∀ i : Fin (n - 1),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    {m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    ∑ i : Fin m, y ⟨i.1, by omega⟩ ≤
      ((∑ i : Fin (m - 2), altPrefixSum a ⟨i.1, by omega⟩ : ℤ) : ℝ) +
        (a ⟨m - 1, by omega⟩ : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm2
  have ih := sum_y_le_sum_altPrefixSum le_rfl hy_first hy_step k (by omega)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc]
  have hstep := hy_step ⟨k, by omega⟩
  dsimp only at hstep
  have h1 : (⟨k + 2 - 1, by omega⟩ : Fin n) = ⟨k + 1, by omega⟩ := Fin.ext rfl
  rw [h1]
  have hsub : k + 2 - 2 = k := by omega
  have hcast : (∑ i : Fin (k + 2 - 2), altPrefixSum a ⟨i.1, by omega⟩) =
      ∑ i : Fin k, altPrefixSum a ⟨i.1, by omega⟩ := sum_fin_cast hsub _
  rw [hcast]
  linarith

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] {r : ℕ} (f : Fin (2 * r) → M) :
    ∑ i : Fin (2 * r), f i =
      ∑ j : Fin r, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_fin_cast (show 2 * (r + 1) = 2 * r + 2 by omega),
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [ih (fun j ↦ f ⟨j.1, by omega⟩), add_assoc]

private lemma sum_even_indexed_eq {m r : ℕ} (hm : m ≤ 2 * r) (f : Fin m → ℕ)
    (hodd : ∀ i : Fin m, ¬ i.1 % 2 = 0 → f i = 0)
    (heven : ∀ j : Fin r, 2 * j.1 < m) :
    ∑ i : Fin m, f i = ∑ j : Fin r, f ⟨2 * j.1, heven j⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.1 % 2 = 0)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 % 2 = 0), f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hodd i hi
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.1 / 2, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have := congrArg Fin.val h
      dsimp at this
      exact Fin.ext (by omega))
    (fun j _ ↦ ⟨⟨2 * j.1, heven j⟩, by simp, Fin.ext (by dsimp; omega)⟩)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      congr 1
      exact Fin.ext (by dsimp; omega))

/-! ### Structured path-system lemmas -/

/-- For a path system on `n ≥ 3` vertices satisfying the alternating-prefix inequalities up to
`n - 2` and the reversed inequality at `n - 1`, there is a path edge packing beneath `a` of total
weight at least `⌈∑ i, y i⌉₊`. -/
theorem exists_pathEdgePack_of_system2_part1 {n : ℕ} (hn : 3 ≤ n) {a : Fin n →₀ ℕ}
    {y : Fin n → ℝ}
    (hy_first : y ⟨0, by omega⟩ ≤ (a ⟨0, by omega⟩ : ℝ))
    (hy_step : ∀ i : Fin (n - 1),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hmid : ∀ j : ℕ, (hj : 1 ≤ j ∧ j + 1 < n) →
      altPrefixSum a ⟨j - 1, by omega⟩ ≤ (a ⟨j, by omega⟩ : ℤ))
    (hlast : (a ⟨n - 1, by omega⟩ : ℤ) ≤ altPrefixSum a ⟨n - 2, by omega⟩) :
    ∃ c : Fin (n - 1) → ℕ, IsPathEdgePack a c ∧
      ⌈∑ i : Fin n, y i⌉₊ ≤ ∑ i : Fin (n - 1), c i := by
  have hb_nonneg : ∀ k : ℕ, (hk : k + 1 < n) → 0 ≤ altPrefixSum a ⟨k, by omega⟩ := by
    intro k hk
    cases k with
    | zero =>
      rw [altPrefixSum_zero]
      exact Int.natCast_nonneg _
    | succ k =>
      rw [altPrefixSum_succ]
      have := hmid (k + 1) ⟨by omega, hk⟩
      simpa using sub_nonneg.mpr this
  let c : Fin (n - 1) → ℕ := fun i ↦
    if hi : i.1 < n - 2 then (altPrefixSum a ⟨i.1, by omega⟩).toNat else a ⟨n - 1, by omega⟩
  refine ⟨c, ?_, ?_⟩
  · rw [isPathEdgePack_iff]
    intro v
    by_cases hv0 : v.1 = 0
    · simp only [c, hv0, lt_self_iff_false, ↓reduceDIte, zero_add,
        show 1 < n by omega, show 0 < n - 2 by omega, altPrefixSum_zero, Int.toNat_natCast]
      have hv_eq : (⟨0, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
      rw [hv_eq]
    · by_cases hvlast : v.1 = n - 1
      · have hpos : 0 < v.1 := by omega
        have hnotlt : ¬ v.1 + 1 < n := by omega
        have hnotlt2 : ¬ v.1 - 1 < n - 2 := by omega
        simp only [c, hpos, ↓reduceDIte, hnotlt, add_zero, hnotlt2]
        have hv_eq : (⟨n - 1, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
        rw [hv_eq]
      · by_cases hvpen : v.1 = n - 2
        · have hpos : 0 < v.1 := by omega
          have hlt : v.1 + 1 < n := by omega
          have h1 : v.1 - 1 < n - 2 := by omega
          have h2 : ¬ v.1 < n - 2 := by omega
          simp only [c, hpos, ↓reduceDIte, hlt, h1, h2]
          have hnn := hb_nonneg (n - 3) (by omega)
          have hsucc : altPrefixSum a ⟨n - 2, by omega⟩ =
              (a ⟨n - 2, by omega⟩ : ℤ) - altPrefixSum a ⟨n - 3, by omega⟩ := by
            have := altPrefixSum_succ a (j := n - 3) (by omega)
            have heq : (⟨n - 3 + 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rwa [heq] at this
          have ha_eq : a v = a ⟨n - 2, by omega⟩ := congrArg a (Fin.ext (by dsimp; omega))
          have hv1_eq : (⟨v.1 - 1, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hv1_eq, ha_eq]
          omega
        · have hpos : 0 < v.1 := by omega
          have hlt : v.1 + 1 < n := by omega
          have h1 : v.1 - 1 < n - 2 := by omega
          have h2 : v.1 < n - 2 := by omega
          simp only [c, hpos, ↓reduceDIte, hlt, h1, h2]
          have hnn1 := hb_nonneg (v.1 - 1) (by omega)
          have hnn2 := hb_nonneg v.1 (by omega)
          have hsucc := altPrefixSum_succ a (j := v.1 - 1) (by omega)
          have hveq : (⟨v.1 - 1 + 1, by omega⟩ : Fin n) = ⟨v.1, v.isLt⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hveq] at hsucc
          have ha_eq : a v = a ⟨v.1, v.isLt⟩ := rfl
          rw [ha_eq]
          omega
  · rw [Nat.ceil_le]
    have hsum_c : ((∑ i : Fin (n - 1), c i : ℕ) : ℤ) =
        (∑ i : Fin (n - 2), altPrefixSum a ⟨i.1, by omega⟩) + (a ⟨n - 1, by omega⟩ : ℤ) := by
      rw [sum_fin_split_last (by omega)]
      simp only [c, show ¬ n - 1 - 1 < n - 2 by omega, ↓reduceDIte, Nat.cast_add, Nat.cast_sum]
      congr 1
      rw [sum_fin_cast (show n - 1 - 1 = n - 2 by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.1 < n - 2 := j.isLt
      simp only [hj, ↓reduceDIte]
      exact Int.toNat_of_nonneg (hb_nonneg j.1 (by omega))
    have hsum_cR : ((∑ i : Fin (n - 1), c i : ℕ) : ℝ) =
        ((∑ i : Fin (n - 2), altPrefixSum a ⟨i.1, by omega⟩ : ℤ) : ℝ) +
          (a ⟨n - 1, by omega⟩ : ℝ) := by
      exact_mod_cast hsum_c
    rw [hsum_cR]
    exact sum_y_le_sum_altPrefixSum_last (fun _ ↦ hy_first) hy_step (by omega) le_rfl

/-- For an even-length path `n = 2 * r` with `a (2 * i + 1) ≤ a (2 * i)` for all `i < r`, there is
a path edge packing beneath `a` of total weight at least `⌈∑ i, y i⌉₊`. -/
theorem exists_pathEdgePack_of_system2_part2 {n : ℕ} {a : Fin n →₀ ℕ} {y : Fin n → ℝ}
    (hy_step : ∀ i : Fin (n - 1),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hcond : ∃ (r : ℕ) (hr : n = 2 * r),
      ∀ i : Fin r, a ⟨2 * i.1 + 1, by omega⟩ ≤ a ⟨2 * i.1, by omega⟩) :
    ∃ c : Fin (n - 1) → ℕ, IsPathEdgePack a c ∧
      ⌈∑ i : Fin n, y i⌉₊ ≤ ∑ i : Fin (n - 1), c i := by
  obtain ⟨r, rfl, ha⟩ := hcond
  let c : Fin (2 * r - 1) → ℕ := fun i ↦
    if i.1 % 2 = 0 then a ⟨i.1 + 1, by omega⟩ else 0
  refine ⟨c, ?_, ?_⟩
  · rw [isPathEdgePack_iff]
    intro v
    by_cases heven : v.1 % 2 = 0
    · have hlt : v.1 + 1 < 2 * r := by omega
      have hstep := ha ⟨v.1 / 2, by omega⟩
      have h1 : (⟨2 * (v.1 / 2) + 1, by omega⟩ : Fin (2 * r)) = ⟨v.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨2 * (v.1 / 2), by omega⟩ : Fin (2 * r)) = v := Fin.ext (by dsimp; omega)
      rw [h1, h2] at hstep
      by_cases hpos : 0 < v.1
      · have hodd : ¬ (v.1 - 1) % 2 = 0 := by omega
        simp only [c, hpos, ↓reduceDIte, hodd, ↓reduceIte, zero_add, hlt, heven]
        exact hstep
      · simp only [c, hpos, ↓reduceDIte, zero_add, hlt, heven, ↓reduceIte]
        exact hstep
    · have hpos : 0 < v.1 := by omega
      have heven' : (v.1 - 1) % 2 = 0 := by omega
      simp only [c, hpos, ↓reduceDIte, heven', ↓reduceIte, heven]
      have hv_eq : (⟨v.1 - 1 + 1, by omega⟩ : Fin (2 * r)) = v := Fin.ext (by dsimp; omega)
      split_ifs <;> simp [hv_eq]
  · rw [Nat.ceil_le, sum_fin_two_mul]
    have hsum_c : ∑ i : Fin (2 * r - 1), c i = ∑ j : Fin r, a ⟨2 * j.1 + 1, by omega⟩ := by
      rw [sum_even_indexed_eq (r := r) (by omega) c (fun i hi ↦ by simp [c, hi])
        (fun j ↦ by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [c]
    rw [hsum_c, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact hy_step ⟨2 * j.1, by omega⟩

/-- Combined monomial divisibility for the `n`-variable path system under either the alternating-sum
condition or the even-length pairwise condition. -/
theorem exists_prod_pathEdge_dvd_of_system2 {R : Type*} [CommSemiring R] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n →₀ ℕ} {y : Fin n → ℝ}
    (hy_first : y ⟨0, by omega⟩ ≤ (a ⟨0, by omega⟩ : ℝ))
    (hy_step : ∀ i : Fin (n - 1),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hcond :
      (3 ≤ n ∧
        (∀ j : ℕ, (hj : 1 ≤ j ∧ j + 1 < n) →
          altPrefixSum a ⟨j - 1, by omega⟩ ≤ (a ⟨j, by omega⟩ : ℤ)) ∧
        (a ⟨n - 1, by omega⟩ : ℤ) ≤ altPrefixSum a ⟨n - 2, by omega⟩) ∨
      (∃ (r : ℕ) (hr : n = 2 * r),
        ∀ i : Fin r, a ⟨2 * i.1 + 1, by omega⟩ ≤ a ⟨2 * i.1, by omega⟩)) :
    ∃ e : Fin ⌈∑ i : Fin n, y i⌉₊ → Fin (n - 1),
      (∏ t : Fin ⌈∑ i : Fin n, y i⌉₊,
        (X ⟨(e t).1, by omega⟩ * X ⟨(e t).1 + 1, by omega⟩ : MvPolynomial (Fin n) R)) ∣
        monomial a (1 : R) := by
  rcases hcond with ⟨hn3, hmid, hlast⟩ | h2
  · obtain ⟨c, hpack, hsum⟩ :=
      exists_pathEdgePack_of_system2_part1 hn3 hy_first hy_step hmid hlast
    exact exists_prod_pathEdge_dvd_of_isPathEdgePack hpack hsum
  · obtain ⟨c, hpack, hsum⟩ := exists_pathEdgePack_of_system2_part2 hy_step h2
    exact exists_prod_pathEdge_dvd_of_isPathEdgePack hpack hsum

/-- For an `(n - 1)`-variable path system where all alternating prefix inequalities
`altPrefixSum a (j - 1) ≤ a j` hold for `1 ≤ j < n`, there is a path edge packing beneath `a` of
total weight at least `⌈∑ i, y i⌉₊`. -/
theorem exists_pathEdgePack_of_system3_part1 {n : ℕ} (hn : 2 ≤ n) {a : Fin n →₀ ℕ}
    {y : Fin (n - 1) → ℝ}
    (hy_first : y ⟨0, by omega⟩ ≤ (a ⟨0, by omega⟩ : ℝ))
    (hy_mid : ∀ i : Fin (n - 2),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hcond : ∀ j : ℕ, (hj : 1 ≤ j ∧ j < n) →
      altPrefixSum a ⟨j - 1, by omega⟩ ≤ (a ⟨j, by omega⟩ : ℤ)) :
    ∃ c : Fin (n - 1) → ℕ, IsPathEdgePack a c ∧
      ⌈∑ i : Fin (n - 1), y i⌉₊ ≤ ∑ i : Fin (n - 1), c i := by
  have hb_nonneg : ∀ k : ℕ, (hk : k < n) → 0 ≤ altPrefixSum a ⟨k, hk⟩ := by
    intro k hk
    cases k with
    | zero =>
      rw [altPrefixSum_zero]
      exact Int.natCast_nonneg _
    | succ k =>
      rw [altPrefixSum_succ]
      have := hcond (k + 1) ⟨by omega, hk⟩
      simpa using sub_nonneg.mpr this
  let c : Fin (n - 1) → ℕ := fun i ↦ (altPrefixSum a ⟨i.1, by omega⟩).toNat
  refine ⟨c, ?_, ?_⟩
  · rw [isPathEdgePack_iff]
    intro v
    by_cases hv0 : v.1 = 0
    · simp only [c, hv0, lt_self_iff_false, ↓reduceDIte, zero_add,
        show 1 < n by omega, altPrefixSum_zero, Int.toNat_natCast]
      have hv_eq : (⟨0, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
      rw [hv_eq]
    · by_cases hvlast : v.1 + 1 < n
      · have hpos : 0 < v.1 := by omega
        simp only [c, hpos, ↓reduceDIte, hvlast]
        have hnn1 := hb_nonneg (v.1 - 1) (by omega)
        have hnn2 := hb_nonneg v.1 v.isLt
        have hsucc := altPrefixSum_succ a (j := v.1 - 1) (by omega)
        have hveq : (⟨v.1 - 1 + 1, by omega⟩ : Fin n) = ⟨v.1, v.isLt⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hveq] at hsucc
        have ha_eq : a v = a ⟨v.1, v.isLt⟩ := rfl
        rw [ha_eq]
        omega
      · have hpos : 0 < v.1 := by omega
        simp only [c, hpos, ↓reduceDIte, hvlast, add_zero]
        have hnn := hb_nonneg (v.1 - 1) (by omega)
        have hle := hcond v.1 ⟨by omega, v.isLt⟩
        have hveq : (⟨v.1, v.isLt⟩ : Fin n) = v := Fin.ext rfl
        rw [hveq] at hle
        omega
  · rw [Nat.ceil_le]
    have hsum_c : ((∑ i : Fin (n - 1), c i : ℕ) : ℤ) =
        ∑ i : Fin (n - 1), altPrefixSum a ⟨i.1, by omega⟩ := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Int.toNat_of_nonneg (hb_nonneg i.1 (by omega))
    have hsum_cR : ((∑ i : Fin (n - 1), c i : ℕ) : ℝ) =
        ((∑ i : Fin (n - 1), altPrefixSum a ⟨i.1, by omega⟩ : ℤ) : ℝ) := by
      exact_mod_cast hsum_c
    rw [hsum_cR]
    exact sum_y_le_sum_altPrefixSum (by omega) (fun _ ↦ hy_first) hy_mid (n - 1) le_rfl

private lemma system3_extend_step {n : ℕ} (hn : 2 ≤ n) {a : Fin n →₀ ℕ} {y : Fin (n - 1) → ℝ}
    (hy_mid : ∀ i : Fin (n - 2),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hy_last : y ⟨n - 2, by omega⟩ ≤ (a ⟨n - 1, by omega⟩ : ℝ)) :
    let y' : Fin n → ℝ := fun i ↦ if hi : i.1 < n - 1 then y ⟨i.1, hi⟩ else 0
    (∀ i : Fin (n - 1),
      y' ⟨i.1, by omega⟩ + y' ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ)) ∧
    ∑ i : Fin n, y' i = ∑ i : Fin (n - 1), y i := by
  intro y'
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i.1 + 1 < n - 1
    · simp only [y', show i.1 < n - 1 by omega, ↓reduceDIte, hi]
      exact hy_mid ⟨i.1, by omega⟩
    · simp only [y', show i.1 < n - 1 by omega, ↓reduceDIte, hi, add_zero]
      have h1 : (⟨i.1, i.isLt⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨i.1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [h1, h2]
  · rw [sum_fin_split_last (by omega)]
    simp only [y', lt_self_iff_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.isLt]

/-- For an `(n - 1)`-variable path system on `n ≥ 3` vertices satisfying the alternating-prefix
inequalities up to `n - 2` and the reversed inequality at `n - 1`, there is a path edge packing
beneath `a` of total weight at least `⌈∑ i, y i⌉₊`. -/
theorem exists_pathEdgePack_of_system3_part2 {n : ℕ} (hn : 3 ≤ n) {a : Fin n →₀ ℕ}
    {y : Fin (n - 1) → ℝ}
    (hy_first : y ⟨0, by omega⟩ ≤ (a ⟨0, by omega⟩ : ℝ))
    (hy_mid : ∀ i : Fin (n - 2),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hy_last : y ⟨n - 2, by omega⟩ ≤ (a ⟨n - 1, by omega⟩ : ℝ))
    (hmid : ∀ j : ℕ, (hj : 1 ≤ j ∧ j + 1 < n) →
      altPrefixSum a ⟨j - 1, by omega⟩ ≤ (a ⟨j, by omega⟩ : ℤ))
    (hlast : (a ⟨n - 1, by omega⟩ : ℤ) ≤ altPrefixSum a ⟨n - 2, by omega⟩) :
    ∃ c : Fin (n - 1) → ℕ, IsPathEdgePack a c ∧
      ⌈∑ i : Fin (n - 1), y i⌉₊ ≤ ∑ i : Fin (n - 1), c i := by
  let y' : Fin n → ℝ := fun i ↦ if hi : i.1 < n - 1 then y ⟨i.1, hi⟩ else 0
  have ⟨hy'_step, hsum_y⟩ := system3_extend_step (by omega) hy_mid hy_last
  have hy'_first : y' ⟨0, by omega⟩ ≤ (a ⟨0, by omega⟩ : ℝ) := by
    simpa [y', show 0 < n - 1 by omega] using hy_first
  obtain ⟨c, hpack, hsum⟩ :=
    exists_pathEdgePack_of_system2_part1 hn hy'_first hy'_step hmid hlast
  rw [hsum_y] at hsum
  exact ⟨c, hpack, hsum⟩

/-- For an `(n - 1)`-variable path system of even length `n = 2 * r` with
`a (2 * i + 1) ≤ a (2 * i)` for all `i < r`, there is a path edge packing beneath `a` of total
weight at least `⌈∑ i, y i⌉₊`. -/
theorem exists_pathEdgePack_of_system3_part3 {n : ℕ} (hn : 2 ≤ n) {a : Fin n →₀ ℕ}
    {y : Fin (n - 1) → ℝ}
    (hy_mid : ∀ i : Fin (n - 2),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hy_last : y ⟨n - 2, by omega⟩ ≤ (a ⟨n - 1, by omega⟩ : ℝ))
    (hcond : ∃ (r : ℕ) (hr : n = 2 * r),
      ∀ i : Fin r, a ⟨2 * i.1 + 1, by omega⟩ ≤ a ⟨2 * i.1, by omega⟩) :
    ∃ c : Fin (n - 1) → ℕ, IsPathEdgePack a c ∧
      ⌈∑ i : Fin (n - 1), y i⌉₊ ≤ ∑ i : Fin (n - 1), c i := by
  let y' : Fin n → ℝ := fun i ↦ if hi : i.1 < n - 1 then y ⟨i.1, hi⟩ else 0
  have ⟨hy'_step, hsum_y⟩ := system3_extend_step hn hy_mid hy_last
  obtain ⟨c, hpack, hsum⟩ := exists_pathEdgePack_of_system2_part2 (y := y') hy'_step hcond
  rw [hsum_y] at hsum
  exact ⟨c, hpack, hsum⟩

/-- For an `(n - 1)`-variable path system of odd length `n = 2 * r - 1` (`r ≥ 2`) with
`a (2 * i + 1) ≤ a (2 * i)` for all `i < r - 1`, there is a path edge packing beneath `a` of total
weight at least `⌈∑ i, y i⌉₊`. -/
theorem exists_pathEdgePack_of_system3_part4 {n : ℕ} {a : Fin n →₀ ℕ} {y : Fin (n - 1) → ℝ}
    (hy_mid : ∀ i : Fin (n - 2),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hcond : ∃ (r : ℕ) (hr2 : 2 ≤ r) (hr : n = 2 * r - 1),
      ∀ i : Fin (r - 1), a ⟨2 * i.1 + 1, by omega⟩ ≤ a ⟨2 * i.1, by omega⟩) :
    ∃ c : Fin (n - 1) → ℕ, IsPathEdgePack a c ∧
      ⌈∑ i : Fin (n - 1), y i⌉₊ ≤ ∑ i : Fin (n - 1), c i := by
  obtain ⟨r, hr2, rfl, ha⟩ := hcond
  let c : Fin (2 * r - 1 - 1) → ℕ := fun i ↦
    if i.1 % 2 = 0 then a ⟨i.1 + 1, by omega⟩ else 0
  refine ⟨c, ?_, ?_⟩
  · rw [isPathEdgePack_iff]
    intro v
    by_cases hvlast : v.1 + 1 < 2 * r - 1
    · by_cases heven : v.1 % 2 = 0
      · have hstep := ha ⟨v.1 / 2, by omega⟩
        have h1 : (⟨2 * (v.1 / 2) + 1, by omega⟩ : Fin (2 * r - 1)) = ⟨v.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨2 * (v.1 / 2), by omega⟩ : Fin (2 * r - 1)) = v := Fin.ext (by dsimp; omega)
        rw [h1, h2] at hstep
        by_cases hpos : 0 < v.1
        · have hodd : ¬ (v.1 - 1) % 2 = 0 := by omega
          simp only [c, hpos, ↓reduceDIte, hodd, ↓reduceIte, zero_add, hvlast, heven]
          exact hstep
        · simp only [c, hpos, ↓reduceDIte, zero_add, hvlast, heven, ↓reduceIte]
          exact hstep
      · have hpos : 0 < v.1 := by omega
        have heven' : (v.1 - 1) % 2 = 0 := by omega
        simp only [c, hpos, ↓reduceDIte, heven', ↓reduceIte, hvlast, heven, add_zero]
        have hv_eq : (⟨v.1 - 1 + 1, by omega⟩ : Fin (2 * r - 1)) = v := Fin.ext (by dsimp; omega)
        rw [hv_eq]
    · have hpos : 0 < v.1 := by omega
      have hodd : ¬ (v.1 - 1) % 2 = 0 := by omega
      simp only [c, hpos, ↓reduceDIte, hodd, ↓reduceIte, hvlast, add_zero, Nat.zero_le]
  · rw [Nat.ceil_le]
    have hsum_y : ∑ i : Fin (2 * r - 1 - 1), y i =
        ∑ j : Fin (r - 1), (y ⟨2 * j.1, by omega⟩ + y ⟨2 * j.1 + 1, by omega⟩) := by
      rw [sum_fin_cast (show 2 * r - 1 - 1 = 2 * (r - 1) by omega), sum_fin_two_mul]
    have hsum_c : ∑ i : Fin (2 * r - 1 - 1), c i =
        ∑ j : Fin (r - 1), a ⟨2 * j.1 + 1, by omega⟩ := by
      rw [sum_even_indexed_eq (r := r - 1) (by omega) c (fun i hi ↦ by simp [c, hi])
        (fun j ↦ by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [c]
    rw [hsum_y, hsum_c, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact hy_mid ⟨2 * j.1, by omega⟩

/-- Combined monomial divisibility for the `(n - 1)`-variable path system under any of the four
structural exponent conditions. -/
theorem exists_prod_pathEdge_dvd_of_system3 {R : Type*} [CommSemiring R] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n →₀ ℕ} {y : Fin (n - 1) → ℝ}
    (hy_first : y ⟨0, by omega⟩ ≤ (a ⟨0, by omega⟩ : ℝ))
    (hy_mid : ∀ i : Fin (n - 2),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hy_last : y ⟨n - 2, by omega⟩ ≤ (a ⟨n - 1, by omega⟩ : ℝ))
    (hcond :
      (∀ j : ℕ, (hj : 1 ≤ j ∧ j < n) →
        altPrefixSum a ⟨j - 1, by omega⟩ ≤ (a ⟨j, by omega⟩ : ℤ)) ∨
      (3 ≤ n ∧
        (∀ j : ℕ, (hj : 1 ≤ j ∧ j + 1 < n) →
          altPrefixSum a ⟨j - 1, by omega⟩ ≤ (a ⟨j, by omega⟩ : ℤ)) ∧
        (a ⟨n - 1, by omega⟩ : ℤ) ≤ altPrefixSum a ⟨n - 2, by omega⟩) ∨
      (∃ (r : ℕ) (hr : n = 2 * r),
        ∀ i : Fin r, a ⟨2 * i.1 + 1, by omega⟩ ≤ a ⟨2 * i.1, by omega⟩) ∨
      (∃ (r : ℕ) (hr2 : 2 ≤ r) (hr : n = 2 * r - 1),
        ∀ i : Fin (r - 1), a ⟨2 * i.1 + 1, by omega⟩ ≤ a ⟨2 * i.1, by omega⟩)) :
    ∃ e : Fin ⌈∑ i : Fin (n - 1), y i⌉₊ → Fin (n - 1),
      (∏ t : Fin ⌈∑ i : Fin (n - 1), y i⌉₊,
        (X ⟨(e t).1, by omega⟩ * X ⟨(e t).1 + 1, by omega⟩ : MvPolynomial (Fin n) R)) ∣
        monomial a (1 : R) := by
  rcases hcond with h1 | ⟨hn3, hmid, hlast⟩ | h3 | h4
  · obtain ⟨c, hpack, hsum⟩ :=
      exists_pathEdgePack_of_system3_part1 hn hy_first hy_mid h1
    exact exists_prod_pathEdge_dvd_of_isPathEdgePack hpack hsum
  · obtain ⟨c, hpack, hsum⟩ :=
      exists_pathEdgePack_of_system3_part2 hn3 hy_first hy_mid hy_last hmid hlast
    exact exists_prod_pathEdge_dvd_of_isPathEdgePack hpack hsum
  · obtain ⟨c, hpack, hsum⟩ :=
      exists_pathEdgePack_of_system3_part3 hn hy_mid hy_last h3
    exact exists_prod_pathEdge_dvd_of_isPathEdgePack hpack hsum
  · obtain ⟨c, hpack, hsum⟩ :=
      exists_pathEdgePack_of_system3_part4 hy_mid h4
    exact exists_prod_pathEdge_dvd_of_isPathEdgePack hpack hsum

/-! ### Unconditional path edge packing and monomial divisibility -/

private lemma pathSystem_step_le {n : ℕ} (hn : 3 ≤ n) {a : Fin n →₀ ℕ} {y : Fin (n - 1) → ℝ}
    (ha01 : a ⟨0, by omega⟩ ≤ a ⟨1, by omega⟩)
    (hy0 : ∀ i, 0 ≤ y i)
    (hy_first : y ⟨0, by omega⟩ ≤ (a ⟨0, by omega⟩ : ℝ))
    (hy_mid : ∀ i : Fin (n - 2),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hy_last : y ⟨n - 2, by omega⟩ ≤ (a ⟨n - 1, by omega⟩ : ℝ))
    (ih : ∀ {a' : Fin (n - 1) →₀ ℕ} {y' : Fin (n - 1 - 1) → ℝ},
      (∀ i, 0 ≤ y' i) →
      y' ⟨0, by omega⟩ ≤ (a' ⟨0, by omega⟩ : ℝ) →
      (∀ i : Fin (n - 1 - 2),
        y' ⟨i.1, by omega⟩ + y' ⟨i.1 + 1, by omega⟩ ≤ (a' ⟨i.1 + 1, by omega⟩ : ℝ)) →
      y' ⟨n - 1 - 2, by omega⟩ ≤ (a' ⟨n - 1 - 1, by omega⟩ : ℝ) →
      ∃ c' : Fin (n - 1 - 1) → ℕ, IsPathEdgePack a' c' ∧
        ⌈∑ i : Fin (n - 1 - 1), y' i⌉₊ ≤ ∑ i : Fin (n - 1 - 1), c' i) :
    ∃ c : Fin (n - 1) → ℕ, IsPathEdgePack a c ∧
      ⌈∑ i : Fin (n - 1), y i⌉₊ ≤ ∑ i : Fin (n - 1), c i := by
  let a' : Fin (n - 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun j ↦
      if j.1 = 0 then a ⟨1, by omega⟩ - a ⟨0, by omega⟩ else a ⟨j.1 + 1, by omega⟩
  have ha' : ∀ j : Fin (n - 1),
      a' j = if j.1 = 0 then a ⟨1, by omega⟩ - a ⟨0, by omega⟩ else a ⟨j.1 + 1, by omega⟩ :=
    fun _ ↦ rfl
  let y' : Fin (n - 1 - 1) → ℝ := fun j ↦
    if j.1 = 0 then max 0 (y ⟨0, by omega⟩ + y ⟨1, by omega⟩ - (a ⟨0, by omega⟩ : ℝ))
    else y ⟨j.1 + 1, by omega⟩
  have hy0' : ∀ j, 0 ≤ y' j := fun j ↦ by
    dsimp only [y']
    split_ifs
    · exact le_max_left _ _
    · exact hy0 _
  have hy_first' : y' ⟨0, by omega⟩ ≤ (a' ⟨0, by omega⟩ : ℝ) := by
    rw [ha']
    simp only [y', ↓reduceIte, Nat.cast_sub ha01]
    refine max_le ?_ ?_
    · have : (a ⟨0, by omega⟩ : ℝ) ≤ (a ⟨1, by omega⟩ : ℝ) := by exact_mod_cast ha01
      linarith
    · have h0 := hy_mid ⟨0, by omega⟩
      linarith
  have hy_mid' : ∀ j : Fin (n - 1 - 2),
      y' ⟨j.1, by omega⟩ + y' ⟨j.1 + 1, by omega⟩ ≤ (a' ⟨j.1 + 1, by omega⟩ : ℝ) := by
    intro j
    rw [ha']
    simp only [y', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte, Nat.zero_add]
      have h1 := hy_mid ⟨1, by omega⟩
      have hy1 := hy0 ⟨1, by omega⟩
      have hmax : max 0 (y ⟨0, by omega⟩ + y ⟨1, by omega⟩ - (a ⟨0, by omega⟩ : ℝ)) ≤
          y ⟨1, by omega⟩ := max_le hy1 (by linarith)
      linarith
    · simp only [hj0, ↓reduceIte]
      exact hy_mid ⟨j.1 + 1, by omega⟩
  have hy_last' : y' ⟨n - 1 - 2, by omega⟩ ≤ (a' ⟨n - 1 - 1, by omega⟩ : ℝ) := by
    rw [ha']
    simp only [y', show n - 1 - 1 ≠ 0 by omega, ↓reduceIte]
    have hlast_idx : (⟨n - 1 - 1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hlast_idx]
    by_cases hm2 : n - 1 - 2 = 0
    · simp only [hm2, ↓reduceIte]
      refine max_le (Nat.cast_nonneg _) ?_
      have hidx : (⟨1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      linarith
    · simp only [hm2, ↓reduceIte]
      have hidx : (⟨n - 1 - 2 + 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx]
  obtain ⟨c', hc'_pack, hc'_sum⟩ := ih hy0' hy_first' hy_mid' hy_last'
  let c : Fin (n - 1) → ℕ := fun i ↦
    if hi : i.1 = 0 then a ⟨0, by omega⟩ else c' ⟨i.1 - 1, by omega⟩
  refine ⟨c, ?_, ?_⟩
  · rw [isPathEdgePack_iff] at hc'_pack ⊢
    intro v
    by_cases hv0 : v.1 = 0
    · simp only [c, hv0, lt_self_iff_false, ↓reduceDIte, zero_add, show 1 < n by omega]
      have hveq : (⟨0, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
      rw [hveq]
    · by_cases hv1 : v.1 = 1
      · simp only [c, hv1, Nat.zero_lt_one, ↓reduceDIte, Nat.sub_self, show 1 + 1 < n by omega,
          one_ne_zero]
        have h0' := hc'_pack ⟨0, by omega⟩
        rw [ha'] at h0'
        simp only [lt_self_iff_false, ↓reduceDIte, zero_add, show 0 + 1 < n - 1 by omega,
          ↓reduceIte] at h0'
        have ha_eq : a v = a ⟨1, by omega⟩ := congrArg a (Fin.ext (by dsimp; omega))
        rw [ha_eq]
        omega
      · have hpos : 0 < v.1 := by omega
        have hv' := hc'_pack ⟨v.1 - 1, by omega⟩
        rw [ha'] at hv'
        simp only [show 0 < v.1 - 1 by omega, ↓reduceDIte, show v.1 - 1 ≠ 0 by omega,
          ↓reduceIte] at hv'
        have hveq : (⟨v.1 - 1 + 1, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
        rw [hveq] at hv'
        simp only [c, hpos, ↓reduceDIte, show v.1 - 1 ≠ 0 by omega, hv0]
        by_cases hlt : v.1 + 1 < n
        · have hlt' : v.1 - 1 + 1 < n - 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte] at hv' ⊢
          exact hv'
        · have hlt' : ¬ v.1 - 1 + 1 < n - 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte] at hv' ⊢
          exact hv'
  · rw [Nat.ceil_le]
    have hsum_c : ∑ i : Fin (n - 1), c i = a ⟨0, by omega⟩ + ∑ j : Fin (n - 1 - 1), c' j := by
      rw [sum_fin_split_one (by omega)]
      simp only [c, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    have hsum_y : ∑ i : Fin (n - 1), y i ≤
        (a ⟨0, by omega⟩ : ℝ) + ∑ j : Fin (n - 1 - 1), y' j := by
      rw [sum_fin_split_one (by omega), sum_fin_split_one (k := n - 1 - 1) (by omega),
        sum_fin_split_one (k := n - 1 - 1) (by omega)]
      simp only [y', ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have hmax := le_max_right 0 (y ⟨0, by omega⟩ + y ⟨1, by omega⟩ - (a ⟨0, by omega⟩ : ℝ))
      linarith
    have hceil_y' : ∑ j : Fin (n - 1 - 1), y' j ≤ ((∑ j : Fin (n - 1 - 1), c' j : ℕ) : ℝ) := by
      calc
        ∑ j : Fin (n - 1 - 1), y' j ≤ (⌈∑ j : Fin (n - 1 - 1), y' j⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((∑ j : Fin (n - 1 - 1), c' j : ℕ) : ℝ) := by exact_mod_cast hc'_sum
    rw [hsum_c, Nat.cast_add]
    linarith

private lemma pathSystem_step_lt {n : ℕ} (hn : 4 ≤ n) {a : Fin n →₀ ℕ} {y : Fin (n - 1) → ℝ}
    (ha10 : a ⟨1, by omega⟩ < a ⟨0, by omega⟩)
    (hy0 : ∀ i, 0 ≤ y i)
    (hy_mid : ∀ i : Fin (n - 2),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hy_last : y ⟨n - 2, by omega⟩ ≤ (a ⟨n - 1, by omega⟩ : ℝ))
    (ih : ∀ {a' : Fin (n - 2) →₀ ℕ} {y' : Fin (n - 2 - 1) → ℝ},
      (∀ i, 0 ≤ y' i) →
      y' ⟨0, by omega⟩ ≤ (a' ⟨0, by omega⟩ : ℝ) →
      (∀ i : Fin (n - 2 - 2),
        y' ⟨i.1, by omega⟩ + y' ⟨i.1 + 1, by omega⟩ ≤ (a' ⟨i.1 + 1, by omega⟩ : ℝ)) →
      y' ⟨n - 2 - 2, by omega⟩ ≤ (a' ⟨n - 2 - 1, by omega⟩ : ℝ) →
      ∃ c' : Fin (n - 2 - 1) → ℕ, IsPathEdgePack a' c' ∧
        ⌈∑ i : Fin (n - 2 - 1), y' i⌉₊ ≤ ∑ i : Fin (n - 2 - 1), c' i) :
    ∃ c : Fin (n - 1) → ℕ, IsPathEdgePack a c ∧
      ⌈∑ i : Fin (n - 1), y i⌉₊ ≤ ∑ i : Fin (n - 1), c i := by
  let a' : Fin (n - 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ a ⟨j.1 + 2, by omega⟩
  have ha' : ∀ j : Fin (n - 2), a' j = a ⟨j.1 + 2, by omega⟩ := fun _ ↦ rfl
  let y' : Fin (n - 2 - 1) → ℝ := fun j ↦ y ⟨j.1 + 2, by omega⟩
  have hy0' : ∀ j, 0 ≤ y' j := fun j ↦ hy0 _
  have hy_first' : y' ⟨0, by omega⟩ ≤ (a' ⟨0, by omega⟩ : ℝ) := by
    rw [ha']
    simp only [y', Nat.zero_add]
    have h1 := hy_mid ⟨1, by omega⟩
    have hy1 := hy0 ⟨1, by omega⟩
    linarith
  have hy_mid' : ∀ j : Fin (n - 2 - 2),
      y' ⟨j.1, by omega⟩ + y' ⟨j.1 + 1, by omega⟩ ≤ (a' ⟨j.1 + 1, by omega⟩ : ℝ) := by
    intro j
    rw [ha']
    simp only [y']
    have hstep := hy_mid ⟨j.1 + 2, by omega⟩
    have h1 : j.1 + 1 + 2 = j.1 + 2 + 1 := by omega
    simpa [h1] using hstep
  have hy_last' : y' ⟨n - 2 - 2, by omega⟩ ≤ (a' ⟨n - 2 - 1, by omega⟩ : ℝ) := by
    rw [ha']
    simp only [y']
    have h1 : (⟨n - 2 - 2 + 2, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨n - 2 - 1 + 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [h1, h2]
  obtain ⟨c', hc'_pack, hc'_sum⟩ := ih hy0' hy_first' hy_mid' hy_last'
  let c : Fin (n - 1) → ℕ := fun i ↦
    if hi0 : i.1 = 0 then a ⟨1, by omega⟩
    else if hi1 : i.1 = 1 then 0
    else c' ⟨i.1 - 2, by omega⟩
  refine ⟨c, ?_, ?_⟩
  · rw [isPathEdgePack_iff] at hc'_pack ⊢
    intro v
    by_cases hv0 : v.1 = 0
    · simp only [c, hv0, lt_self_iff_false, ↓reduceDIte, zero_add, show 1 < n by omega]
      have ha_eq : a v = a ⟨0, by omega⟩ := congrArg a (Fin.ext (by dsimp; omega))
      rw [ha_eq]
      omega
    · by_cases hv1 : v.1 = 1
      · simp only [c, hv1, Nat.zero_lt_one, ↓reduceDIte, Nat.sub_self,
          show 1 + 1 < n by omega, one_ne_zero, add_zero]
        have hveq : (⟨1, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
        rw [hveq]
      · by_cases hv2 : v.1 = 2
        · have h0' := hc'_pack ⟨0, by omega⟩
          rw [ha'] at h0'
          simp only [lt_self_iff_false, ↓reduceDIte, zero_add] at h0'
          have hveq : (⟨2, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
          rw [hveq] at h0'
          simp only [c, hv2, show 0 < 2 by omega, ↓reduceDIte,
            show 2 - 1 ≠ 0 by omega, show 2 - 1 = 1 by omega, zero_add,
            show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, Nat.sub_self]
          by_cases hlt : 2 + 1 < n
          · have hlt' : 0 + 1 < n - 2 := by omega
            simp only [hlt, hlt', ↓reduceDIte] at h0' ⊢
            exact h0'
          · have hlt' : ¬ 0 + 1 < n - 2 := by omega
            simp only [hlt, hlt', ↓reduceDIte] at h0' ⊢
            exact h0'
        · have hv' := hc'_pack ⟨v.1 - 2, by omega⟩
          rw [ha'] at hv'
          simp only [show 0 < v.1 - 2 by omega, ↓reduceDIte] at hv'
          have hveq : (⟨v.1 - 2 + 2, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
          rw [hveq] at hv'
          simp only [c, show 0 < v.1 by omega, ↓reduceDIte,
            show v.1 - 1 ≠ 0 by omega, show v.1 - 1 ≠ 1 by omega, hv0, hv1]
          have hsub : (⟨v.1 - 1 - 2, by omega⟩ : Fin (n - 2 - 1)) =
              ⟨v.1 - 2 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hsub]
          by_cases hlt : v.1 + 1 < n
          · have hlt' : v.1 - 2 + 1 < n - 2 := by omega
            simp only [hlt, hlt', ↓reduceDIte] at hv' ⊢
            exact hv'
          · have hlt' : ¬ v.1 - 2 + 1 < n - 2 := by omega
            simp only [hlt, hlt', ↓reduceDIte] at hv' ⊢
            exact hv'
  · rw [Nat.ceil_le]
    have hsum_c : ∑ i : Fin (n - 1), c i = a ⟨1, by omega⟩ + ∑ j : Fin (n - 2 - 1), c' j := by
      rw [sum_fin_split_one (by omega), sum_fin_split_one (k := n - 1 - 1) (by omega)]
      simp only [c, ↓reduceDIte, one_ne_zero, zero_add,
        show ∀ j : Fin (n - 1 - 1 - 1), j.1 + 1 + 1 ≠ 0 by intro j; omega,
        show ∀ j : Fin (n - 1 - 1 - 1), j.1 + 1 + 1 ≠ 1 by intro j; omega]
      congr 1
    have hsum_y : ∑ i : Fin (n - 1), y i ≤
        (a ⟨1, by omega⟩ : ℝ) + ∑ j : Fin (n - 2 - 1), y' j := by
      rw [sum_fin_split_one (by omega), sum_fin_split_one (k := n - 1 - 1) (by omega),
        sum_fin_cast (show n - 1 - 1 - 1 = n - 2 - 1 by omega)]
      have h0 := hy_mid ⟨0, by omega⟩
      linarith
    have hceil_y' : ∑ j : Fin (n - 2 - 1), y' j ≤ ((∑ j : Fin (n - 2 - 1), c' j : ℕ) : ℝ) := by
      calc
        ∑ j : Fin (n - 2 - 1), y' j ≤ (⌈∑ j : Fin (n - 2 - 1), y' j⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((∑ j : Fin (n - 2 - 1), c' j : ℕ) : ℝ) := by exact_mod_cast hc'_sum
    rw [hsum_c, Nat.cast_add]
    linarith

/-- Every nonnegative real solution `y : Fin (n - 1) → ℝ` to the path inequality system on
`n ≥ 2` vertices with exponent vector `a : Fin n →₀ ℕ` admits an integral path edge packing
`c : Fin (n - 1) → ℕ` beneath `a` whose total weight is at least `⌈∑ i, y i⌉₊`. -/
theorem exists_pathEdgePack_of_pathSystem {n : ℕ} (hn : 2 ≤ n) {a : Fin n →₀ ℕ}
    {y : Fin (n - 1) → ℝ}
    (hy0 : ∀ i, 0 ≤ y i)
    (hy_first : y ⟨0, by omega⟩ ≤ (a ⟨0, by omega⟩ : ℝ))
    (hy_mid : ∀ i : Fin (n - 2),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hy_last : y ⟨n - 2, by omega⟩ ≤ (a ⟨n - 1, by omega⟩ : ℝ)) :
    ∃ c : Fin (n - 1) → ℕ, IsPathEdgePack a c ∧
      ⌈∑ i : Fin (n - 1), y i⌉₊ ≤ ∑ i : Fin (n - 1), c i := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn2 : n = 2
    · subst hn2
      let c : Fin 1 → ℕ := fun _ ↦ min (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)
      refine ⟨c, ?_, ?_⟩
      · rw [isPathEdgePack_iff]
        intro v
        fin_cases v <;> simp [c]
      · rw [Nat.ceil_le, Fin.sum_univ_one, Fin.sum_univ_one]
        simp only [c, Nat.cast_min, le_min_iff]
        exact ⟨hy_first, hy_last⟩
    · have hn3 : 3 ≤ n := by omega
      by_cases ha01 : a ⟨0, by omega⟩ ≤ a ⟨1, by omega⟩
      · exact pathSystem_step_le hn3 ha01 hy0 hy_first hy_mid hy_last
          (fun hy0' hyf' hym' hyl' ↦ ih (n - 1) (by omega) (by omega) hy0' hyf' hym' hyl')
      · have ha10 : a ⟨1, by omega⟩ < a ⟨0, by omega⟩ := by omega
        by_cases hn3eq : n = 3
        · subst hn3eq
          let c : Fin 2 → ℕ := fun i ↦ if i.1 = 0 then a ⟨1, by omega⟩ else 0
          refine ⟨c, ?_, ?_⟩
          · rw [isPathEdgePack_iff]
            intro v
            fin_cases v
            · simp only [Fin.zero_eta, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
                show 1 < 3 by omega, c, ↓reduceIte]
              exact le_of_lt ha10
            · simp [c]
            · simp [c]
          · rw [Nat.ceil_le, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [c, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, add_zero]
            exact hy_mid ⟨0, by omega⟩
        · exact pathSystem_step_lt (by omega) ha10 hy0 hy_mid hy_last
            (fun hy0' hyf' hym' hyl' ↦ ih (n - 2) (by omega) (by omega) hy0' hyf' hym' hyl')

/-- For every nonnegative real solution `y : Fin (n - 1) → ℝ` to the path inequality system on
`n ≥ 2` vertices with exponent vector `a : Fin n →₀ ℕ`, there exist `⌈∑ i, y i⌉₊` path-edge
monomials `X (e t) * X (e t + 1)` whose product divides `monomial a 1`. -/
theorem exists_prod_pathEdge_dvd_of_pathSystem {R : Type*} [CommSemiring R] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n →₀ ℕ} {y : Fin (n - 1) → ℝ}
    (hy0 : ∀ i, 0 ≤ y i)
    (hy_first : y ⟨0, by omega⟩ ≤ (a ⟨0, by omega⟩ : ℝ))
    (hy_mid : ∀ i : Fin (n - 2),
      y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, by omega⟩ ≤ (a ⟨i.1 + 1, by omega⟩ : ℝ))
    (hy_last : y ⟨n - 2, by omega⟩ ≤ (a ⟨n - 1, by omega⟩ : ℝ)) :
    ∃ e : Fin ⌈∑ i : Fin (n - 1), y i⌉₊ → Fin (n - 1),
      (∏ t : Fin ⌈∑ i : Fin (n - 1), y i⌉₊,
        (X ⟨(e t).1, by omega⟩ * X ⟨(e t).1 + 1, by omega⟩ : MvPolynomial (Fin n) R)) ∣
        monomial a (1 : R) := by
  obtain ⟨c, hpack, hsum⟩ := exists_pathEdgePack_of_pathSystem hn hy0 hy_first hy_mid hy_last
  exact exists_prod_pathEdge_dvd_of_isPathEdgePack hpack hsum

end MvPolynomial

end Papers.arxiv_2308_06016
