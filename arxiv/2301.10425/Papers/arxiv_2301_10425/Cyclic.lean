module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi V, M S Sunitha, "k-Power Graphs of
   Finite Groups", arXiv:2301.10425 (v1), https://arxiv.org/abs/2301.10425v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10425.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic $k$-Power Graphs: Congruences, Degrees, Connectedness, and Components

This module formalizes the first part of Section 3 of Swathi V V and M S Sunitha, *"k-Power
Graphs of Finite Groups"* (`arXiv:2301.10425v1`), under standard Lean axioms (Sections 3.1–3.4:
linear congruences, Theorem 10 repair and refutations, Theorem 11, Proposition 12, and Theorem 13).
Component classification and parity decompositions reside in
`Papers.arxiv_2301_10425.CyclicStructure`, and directed $k$-power graphs and the Shifting Chair
Problem reside in `Papers.arxiv_2301_10425.Application`:

1. **Linear congruences & vertex degrees (`cyclicKPowerGraph n k`)**: solvability and exact counts
   for $k x = a$ in `ZMod n`, maximum degree $\gcd(n, k) + 1$, the repaired exact degree formula
   `degree_cyclicKPowerGraph` (accounting for $k^2 a = a$), counterexample
   `counterexample_degree_cyclicKPowerGraph_three_two`, and formal refutations
   `not_degree_cyclicKPowerGraph_fourth_branch` and `not_and_nsmul_ne_addOrderOf_dvd`.
2. **Prime-divisor connectedness**: `(cyclicKPowerGraph n k).Connected` iff
   `n.primeFactors ⊆ k.primeFactors` (`n.primeFactors \ k.primeFactors = ∅`).
3. **Coprime cyclic $k$-power graphs**: isolation of `0`, order invariance, component isomorphism to
   `cycleGraph (mulOrderMod (addOrderOf x) k)`, component count, and `#n.divisors` equality iff
   `k` is a primitive root modulo every `d ∣ n`.

## Main declarations (in `Papers.arxiv_2301_10425`)

- `exists_nsmul_eq_zmod_iff`, `card_filter_nsmul_eq`, `neighborFinset_cyclicKPowerGraph`,
  `degree_cyclicKPowerGraph_le`, `degree_kPowerGraph_le_of_isCyclic`,
  `nsmul_sq_eq_self_iff_addOrderOf_dvd_sq_sub_one`, `degree_cyclicKPowerGraph_of_not_dvd`,
  `degree_cyclicKPowerGraph_of_dvd`, `degree_cyclicKPowerGraph`,
  `counterexample_degree_cyclicKPowerGraph_three_two`,
  `not_degree_cyclicKPowerGraph_fourth_branch`, `not_and_nsmul_ne_addOrderOf_dvd`,
  `degree_cyclicKPowerGraph_benchmarks`
- `connected_cyclicKPowerGraph_iff_primeFactors_subset`,
  `connected_cyclicKPowerGraph_iff_primeFactors_sdiff_eq_empty`,
  `connected_cyclicKPowerGraph_twelve_benchmarks`
- `addOrderOf_dvd_mod`, `not_adj_zero_cyclicKPowerGraph_of_coprime`,
  `degree_zero_cyclicKPowerGraph_of_coprime`, `addOrderOf_eq_of_cyclicKPowerGraph_adj`,
  `addOrderOf_eq_of_reachable_cyclicKPowerGraph`,
  `reachable_cyclicKPowerGraph_iff_exists_pow_nsmul`,
  `pow_nsmul_eq_pow_nsmul_iff`, `connectedComponent_cyclicKPowerGraph_iso_cycleGraph`,
  `card_connectedComponent_cyclicKPowerGraph`,
  `card_connectedComponent_cyclicKPowerGraph_eq_sum`,
  `card_divisors_le_card_connectedComponent_cyclicKPowerGraph`,
  `card_connectedComponent_cyclicKPowerGraph_eq_card_divisors_iff`,
  `card_connectedComponent_cyclicKPowerGraph_ten_benchmarks`

## Source correspondence

- `main.tex`:
  - Section 3 (`line 424`): `exists_nsmul_eq_zmod_iff`, `card_filter_nsmul_eq`,
    `degree_cyclicKPowerGraph_le`, `degree_kPowerGraph_le_of_isCyclic`.
  - Section 3, Theorem 10 (`lines 425–445`): `degree_cyclicKPowerGraph_of_not_dvd`,
    `degree_cyclicKPowerGraph_of_dvd`, `degree_cyclicKPowerGraph`,
    `counterexample_degree_cyclicKPowerGraph_three_two`,
    `not_degree_cyclicKPowerGraph_fourth_branch`, and `not_and_nsmul_ne_addOrderOf_dvd`.
  - Section 3, Theorem 11 (`lines 447–456`):
    `connected_cyclicKPowerGraph_iff_primeFactors_subset`,
    `connected_cyclicKPowerGraph_iff_primeFactors_sdiff_eq_empty`.
  - Section 3 (`line 458`) and Proposition 12 (`lines 459–464`):
    `not_adj_zero_cyclicKPowerGraph_of_coprime`, `degree_zero_cyclicKPowerGraph_of_coprime`,
    `addOrderOf_eq_of_cyclicKPowerGraph_adj`, `addOrderOf_eq_of_reachable_cyclicKPowerGraph`.
  - Section 3, Theorem 13 (`lines 467–476`):
    `card_connectedComponent_cyclicKPowerGraph_eq_sum`,
    `card_divisors_le_card_connectedComponent_cyclicKPowerGraph`,
    `card_connectedComponent_cyclicKPowerGraph_eq_card_divisors_iff`.

## Formalization Notes

1. `main.tex` (`arXiv:2301.10425v1`), Section 3, Theorem 10
   (`lines 425–445`): the fourth branch of the $d \mid a$ degree formula asserts $\deg(a) = d + 1$
   when $d \mid a$, $k a \not\equiv a \pmod n$, and $o(a) \nmid k - 1$ (and the second/third
   branches pair $k a \equiv a \pmod n$ with $o(a) \mid k - 1$, which are equivalent, as proved in
   `not_and_nsmul_ne_addOrderOf_dvd`). When $k^2 a \equiv a \pmod n$ and $k a \not\equiv a \pmod n$,
   the outgoing neighbor $k a$ already lies among the $d$ preimages of $a$, reducing $\deg(a)$ to
   $d$. Counterexample: $n = 3$, $k = 2$, $a = 1 \in \mathbb{Z}_3$
   (`counterexample_degree_cyclicKPowerGraph_three_two`), yielding the formal refutation
   `not_degree_cyclicKPowerGraph_fourth_branch`; repaired in `degree_cyclicKPowerGraph` via
   $o(a) \mid k^2 - 1$.
-/

@[expose] public section

namespace Papers.arxiv_2301_10425

open Finset

/-! ### Linear Congruences and Vertex Degrees in Cyclic $k$-Power Graphs -/

section LinearCongruenceAndDegree

/-- A congruence `k • x = a` in `ZMod n` (`n ≠ 0`) has a solution if and only if `Nat.gcd n k`
divides `a.val`. -/
theorem exists_nsmul_eq_zmod_iff {n k : ℕ} [NeZero n] {a : ZMod n} :
    (∃ x : ZMod n, k • x = a) ↔ Nat.gcd n k ∣ a.val := by
  constructor
  · rintro ⟨x, hx⟩
    have hmod : k * x.val ≡ a.val [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hx]
    have hmod_d : k * x.val ≡ a.val [MOD Nat.gcd n k] := hmod.of_dvd (Nat.gcd_dvd_left n k)
    have hzero : k * x.val ≡ 0 [MOD Nat.gcd n k] :=
      Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_right n k).trans (dvd_mul_right k x.val))
    exact Nat.modEq_zero_iff_dvd.mp (hmod_d.symm.trans hzero)
  · rintro ⟨q, hq⟩
    refine ⟨((Nat.gcdB n k * (q : ℤ) : ℤ) : ZMod n), ?_⟩
    have hbez : (Nat.gcd n k : ℤ) = n * Nat.gcdA n k + k * Nat.gcdB n k := Nat.gcd_eq_gcd_ab n k
    have hbez_q : (a.val : ℤ) =
        (n : ℤ) * (Nat.gcdA n k * q) + (k : ℤ) * (Nat.gcdB n k * q) := by
      calc
        (a.val : ℤ) = ((Nat.gcd n k * q : ℕ) : ℤ) := by rw [hq]
        _ = (Nat.gcd n k : ℤ) * q := by push_cast; ring
        _ = (n : ℤ) * (Nat.gcdA n k * q) + (k : ℤ) * (Nat.gcdB n k * q) := by rw [hbez]; ring
    have hcast : ((a.val : ℤ) : ZMod n) =
        ((k : ℤ) : ZMod n) * ((Nat.gcdB n k * (q : ℤ) : ℤ) : ZMod n) := by
      simpa [ZMod.natCast_self] using congrArg (Int.cast (R := ZMod n)) hbez_q
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
    simpa [nsmul_eq_mul] using hcast.symm

/-- The number of solutions `x : ZMod n` (`n ≠ 0`) to `k • x = a` is `Nat.gcd n k` when
`Nat.gcd n k ∣ a.val` and `0` otherwise. -/
theorem card_filter_nsmul_eq {n k : ℕ} [NeZero n] (a : ZMod n) :
    #{x : ZMod n | k • x = a} = if Nat.gcd n k ∣ a.val then Nat.gcd n k else 0 := by
  classical
  set d := Nat.gcd n k
  have hn_pos : 0 < n := NeZero.pos n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hn_pos
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n k
  have hd_dvd_k : d ∣ k := Nat.gcd_dvd_right n k
  by_cases ha : d ∣ a.val
  · rw [ite_eq_left ha]
    obtain ⟨x₀, hx₀⟩ := exists_nsmul_eq_zmod_iff.mpr ha
    set m := n / d
    have hm_mul : m * d = n := Nat.div_mul_cancel hd_dvd_n
    have hcop : Nat.Coprime m (k / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd_n) hd_pos
    have hker : ∀ y : ZMod n, k • y = 0 ↔ ∃ j : Fin d, y = ((m * j.val : ℕ) : ZMod n) := by
      intro y
      constructor
      · intro hy
        have hdvd_n : n ∣ k * y.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          rw [ZMod.natCast_zmod_val, ← nsmul_eq_mul, hy]
        have hdvd_d : d * m ∣ d * ((k / d) * y.val) := by
          have hk_mul : k = d * (k / d) := (Nat.mul_div_cancel' hd_dvd_k).symm
          have hn_mul : n = d * m := by rw [← hm_mul, mul_comm]
          rw [hk_mul, mul_assoc] at hdvd_n
          rwa [← hn_mul]
        obtain ⟨j, hj⟩ := hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd_d)
        have hj_lt : j < d := by
          have hy_lt : j * m < d * m := by simpa [hj, ← hm_mul, mul_comm] using y.val_lt
          exact Nat.lt_of_mul_lt_mul_right hy_lt
        exact ⟨⟨j, hj_lt⟩, by rw [← ZMod.natCast_zmod_val y, hj]⟩
      · rintro ⟨j, rfl⟩
        have hmul_eq : k * (m * j.val) = n * ((k / d) * j.val) := by
          calc
            k * (m * j.val) = (k / d * d) * (m * j.val) := by rw [Nat.div_mul_cancel hd_dvd_k]
            _ = (m * d) * ((k / d) * j.val) := by ring
            _ = n * ((k / d) * j.val) := by rw [hm_mul]
        rw [nsmul_eq_mul, ← Nat.cast_mul, hmul_eq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hinj : Function.Injective (fun j : Fin d ↦ x₀ + ((m * j.val : ℕ) : ZMod n)) := by
      intro j₁ j₂ hj
      have hcast : ((m * j₁.val : ℕ) : ZMod n) = ((m * j₂.val : ℕ) : ZMod n) :=
        add_left_cancel hj
      have hlt₁ : m * j₁.val < n := by
        rw [← hm_mul]; exact Nat.mul_lt_mul_of_pos_left j₁.isLt hm_pos
      have hlt₂ : m * j₂.val < n := by
        rw [← hm_mul]; exact Nat.mul_lt_mul_of_pos_left j₂.isLt hm_pos
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm_pos hval)
    refine Finset.card_bij (fun j _ ↦ x₀ + ((m * j.val : ℕ) : ZMod n)) ?_ (fun _ _ _ _ h ↦ hinj h)
      ?_ |>.symm.trans (Finset.card_fin d)
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, smul_add, hx₀]
      rw [(hker _).mpr ⟨j, rfl⟩, add_zero]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨j, hj⟩ := (hker (x - x₀)).mp (by rw [smul_sub, hx, hx₀, sub_self])
      exact ⟨j, Finset.mem_univ j, by rw [← hj, add_sub_cancel]⟩
  · rw [ite_eq_right ha, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact ha (exists_nsmul_eq_zmod_iff.mp ⟨x, hx⟩)

/-- Neighbor finset of `a : ZMod n` (`n ≠ 0`) in `cyclicKPowerGraph n k`, consisting of all
preimages `x ≠ a` with `k • x = a` together with `k • a` when `k • a ≠ a`. -/
lemma neighborFinset_cyclicKPowerGraph {n k : ℕ} [NeZero n] (a : ZMod n) :
    (cyclicKPowerGraph n k).neighborFinset a =
      ((Finset.univ.filter fun x : ZMod n ↦ k • x = a).erase a) ∪
        (({k • a} : Finset (ZMod n)).erase a) := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, cyclicKPowerGraph_adj, mem_union, mem_erase,
    mem_filter, mem_univ, true_and, mem_singleton]
  tauto

/-- **Maximum degree bound for `cyclicKPowerGraph n k`**: every vertex in `ZMod n` (`n ≠ 0`) has
degree at most `Nat.gcd n k + 1`. -/
theorem degree_cyclicKPowerGraph_le {n k : ℕ} [NeZero n] (a : ZMod n) :
    (cyclicKPowerGraph n k).degree a ≤ Nat.gcd n k + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_cyclicKPowerGraph]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : #((Finset.univ.filter fun x : ZMod n ↦ k • x = a).erase a) ≤ Nat.gcd n k := by
    refine (Finset.card_erase_le).trans ?_
    rw [card_filter_nsmul_eq]
    split_ifs <;> omega
  have h2 : #(Finset.erase ({k • a} : Finset (ZMod n)) a) ≤ 1 :=
    (Finset.card_erase_le).trans (Finset.card_singleton _).le
  omega

/-- **Maximum degree bound for finite cyclic groups**: every vertex in `kPowerGraph G k` has
degree at most `Nat.gcd (Fintype.card G) k + 1`. -/
theorem degree_kPowerGraph_le_of_isCyclic {G : Type*} [Group G] [IsCyclic G] [Fintype G]
    [DecidableEq G] (k : ℕ) (x : G) :
    (kPowerGraph G k).degree x ≤ Nat.gcd (Fintype.card G) k + 1 := by
  have hcard : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  have : NeZero (Nat.card G) := ⟨hcard.symm ▸ Fintype.card_pos.ne'⟩
  let e : cyclicKPowerGraph (Nat.card G) k ≃g kPowerGraph G k :=
    cyclicKPowerGraphIsoOfIsCyclic G k
  have hdeg :
      (kPowerGraph G k).degree x = (cyclicKPowerGraph (Nat.card G) k).degree (e.symm x) := by
    simp
  rw [hdeg, ← hcard]
  exact degree_cyclicKPowerGraph_le (e.symm x)

/-- For `1 ≤ k` and `a` in an additive group `A`, `(k ^ 2) • a = a` if and only if
`addOrderOf a ∣ k ^ 2 - 1`. -/
theorem nsmul_sq_eq_self_iff_addOrderOf_dvd_sq_sub_one {A : Type*} [AddGroup A] {k : ℕ}
    (hk : 1 ≤ k) {a : A} : (k ^ 2) • a = a ↔ addOrderOf a ∣ k ^ 2 - 1 :=
  nsmul_eq_self_iff_addOrderOf_dvd_sub_one (by nlinarith)

/-- Exact degree of `a : ZMod n` in `cyclicKPowerGraph n k` when `1 ≤ k` and
`¬ Nat.gcd n k ∣ a.val`. -/
theorem degree_cyclicKPowerGraph_of_not_dvd {n k : ℕ} [NeZero n] (hk : 1 ≤ k) {a : ZMod n}
    (hdvd : ¬ Nat.gcd n k ∣ a.val) :
    (cyclicKPowerGraph n k).degree a = if addOrderOf a ∣ k - 1 then 0 else 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_cyclicKPowerGraph]
  have hempty : (Finset.univ.filter fun x : ZMod n ↦ k • x = a) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hdvd (exists_nsmul_eq_zmod_iff.mp ⟨x, hx⟩)
  rw [hempty, Finset.erase_empty, Finset.empty_union]
  split_ifs with hd
  · have hka : k • a = a := (nsmul_eq_self_iff_addOrderOf_dvd_sub_one hk).mpr hd
    rw [hka, Finset.erase_singleton, Finset.card_empty]
  · have hka : k • a ≠ a := mt (nsmul_eq_self_iff_addOrderOf_dvd_sub_one hk).mp hd
    rw [Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hka.symm), Finset.card_singleton]

/-- Exact degree of `a : ZMod n` in `cyclicKPowerGraph n k` when `1 ≤ k` and
`Nat.gcd n k ∣ a.val`. -/
theorem degree_cyclicKPowerGraph_of_dvd {n k : ℕ} [NeZero n] (hk : 1 ≤ k) {a : ZMod n}
    (hdvd : Nat.gcd n k ∣ a.val) :
    (cyclicKPowerGraph n k).degree a =
      if addOrderOf a ∣ k - 1 then Nat.gcd n k - 1
      else if addOrderOf a ∣ k ^ 2 - 1 then Nat.gcd n k
      else Nat.gcd n k + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_cyclicKPowerGraph]
  set S : Finset (ZMod n) := Finset.univ.filter fun x : ZMod n ↦ k • x = a
  have hScard : #S = Nat.gcd n k := by rw [card_filter_nsmul_eq, ite_eq_left hdvd]
  split_ifs with hd1 hd2
  · have hka : k • a = a := (nsmul_eq_self_iff_addOrderOf_dvd_sub_one hk).mpr hd1
    have ha_mem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hka⟩
    rw [hka, Finset.erase_singleton, Finset.union_empty, Finset.card_erase_of_mem ha_mem, hScard]
  · have hka : k • a ≠ a := mt (nsmul_eq_self_iff_addOrderOf_dvd_sub_one hk).mp hd1
    have hsq : (k ^ 2) • a = a := (nsmul_sq_eq_self_iff_addOrderOf_dvd_sq_sub_one hk).mpr hd2
    have ha_not : a ∉ S := fun h ↦ hka (Finset.mem_filter.mp h).2
    have hmem_ka : k • a ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rwa [← mul_nsmul, ← sq]⟩
    rw [Finset.erase_eq_of_notMem ha_not,
      Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hka.symm),
      Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hmem_ka), hScard]
  · have hka : k • a ≠ a := mt (nsmul_eq_self_iff_addOrderOf_dvd_sub_one hk).mp hd1
    have hsq : (k ^ 2) • a ≠ a := mt (nsmul_sq_eq_self_iff_addOrderOf_dvd_sq_sub_one hk).mp hd2
    have ha_not : a ∉ S := fun h ↦ hka (Finset.mem_filter.mp h).2
    have hnot_ka : k • a ∉ S := fun h ↦ hsq (by
      have := (Finset.mem_filter.mp h).2; rwa [← mul_nsmul, ← sq] at this)
    rw [Finset.erase_eq_of_notMem ha_not,
      Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hka.symm), Finset.union_comm,
      Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hnot_ka),
      Finset.card_singleton, hScard, add_comm]

/-- **Exact vertex degree in `cyclicKPowerGraph n k`**: complete case split for `[NeZero n]` and
`1 ≤ k`, accounting for the self-overlap `(k ^ 2) • a = a` when `Nat.gcd n k ∣ a.val` and
`k • a ≠ a`. -/
theorem degree_cyclicKPowerGraph {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (a : ZMod n) :
    (cyclicKPowerGraph n k).degree a =
      if Nat.gcd n k ∣ a.val then
        if addOrderOf a ∣ k - 1 then Nat.gcd n k - 1
        else if addOrderOf a ∣ k ^ 2 - 1 then Nat.gcd n k
        else Nat.gcd n k + 1
      else if addOrderOf a ∣ k - 1 then 0 else 1 := by
  by_cases hdvd : Nat.gcd n k ∣ a.val
  · rw [ite_eq_left hdvd]; exact degree_cyclicKPowerGraph_of_dvd hk hdvd
  · rw [ite_eq_right hdvd]; exact degree_cyclicKPowerGraph_of_not_dvd hk hdvd

/-- **Counterexample to the fourth `d ∣ a` degree branch**: for `n = 3`, `k = 2`, and
`a = (1 : ZMod 3)`, we have `Nat.gcd 3 2 = 1 ∣ a.val`, `(2 : ℕ) • a ≠ a`, and
`¬ addOrderOf a ∣ 2 - 1`, yet `(cyclicKPowerGraph 3 2).degree a = 1 ≠ Nat.gcd 3 2 + 1`. -/
theorem counterexample_degree_cyclicKPowerGraph_three_two :
    Nat.gcd 3 2 ∣ (1 : ZMod 3).val ∧ (2 : ℕ) • (1 : ZMod 3) ≠ 1 ∧
      ¬ addOrderOf (1 : ZMod 3) ∣ 2 - 1 ∧
      (cyclicKPowerGraph 3 2).degree (1 : ZMod 3) = 1 ∧
      (cyclicKPowerGraph 3 2).degree (1 : ZMod 3) ≠ Nat.gcd 3 2 + 1 := by
  rw [ZMod.addOrderOf_one]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Formal refutation of the fourth branch of Section 3, Theorem 10 (`main.tex`, lines 425–436)
under the paper's standing assumptions (`2 ≤ n` and `2 ≤ k ≤ n`). -/
theorem not_degree_cyclicKPowerGraph_fourth_branch :
    ¬ (∀ (n k : ℕ) [NeZero n], 2 ≤ n → 2 ≤ k → k ≤ n → ∀ a : ZMod n,
      Nat.gcd n k ∣ a.val → k • a ≠ a → ¬ addOrderOf a ∣ k - 1 →
      (cyclicKPowerGraph n k).degree a = Nat.gcd n k + 1) := by
  intro h
  have h32 := h 3 2 (by decide) (by decide) (by decide) (1 : ZMod 3)
    counterexample_degree_cyclicKPowerGraph_three_two.1
    counterexample_degree_cyclicKPowerGraph_three_two.2.1
    counterexample_degree_cyclicKPowerGraph_three_two.2.2.1
  exact counterexample_degree_cyclicKPowerGraph_three_two.2.2.2.2 h32

/-- For `1 ≤ k` and `a : ZMod n`, `k • a = a` is equivalent to `addOrderOf a ∣ k - 1`, so the
second and third branches of the printed Theorem 10 display (`k • a ≠ a ∧ addOrderOf a ∣ k - 1`
and `k • a = a ∧ ¬ addOrderOf a ∣ k - 1`) have inconsistent hypotheses. -/
theorem not_and_nsmul_ne_addOrderOf_dvd {n k : ℕ} (hk : 1 ≤ k) (a : ZMod n) :
    ¬ (k • a ≠ a ∧ addOrderOf a ∣ k - 1) ∧ ¬ (k • a = a ∧ ¬ addOrderOf a ∣ k - 1) := by
  rw [ne_eq, nsmul_eq_self_iff_addOrderOf_dvd_sub_one hk]
  tauto

/-- Non-vacuity witnesses for the remaining branches of `degree_cyclicKPowerGraph`:
`(5, 2, 1)` realizes `d + 1 = 2`, `(6, 2, 2)` realizes `d = 2` with `d > 1`, `(6, 4, 2)` realizes
`d - 1 = 1`, and `(6, 4, 1)` realizes `1` in the `¬ d ∣ a.val` branch. -/
theorem degree_cyclicKPowerGraph_benchmarks :
    (cyclicKPowerGraph 5 2).degree (1 : ZMod 5) = 2 ∧
      (cyclicKPowerGraph 6 2).degree (2 : ZMod 6) = 2 ∧
      (cyclicKPowerGraph 6 4).degree (2 : ZMod 6) = 1 ∧
      (cyclicKPowerGraph 6 4).degree (1 : ZMod 6) = 1 :=
  ⟨by decide, by decide, by decide, by decide⟩

end LinearCongruenceAndDegree

/-! ### Prime-Divisor Connectedness Characterization -/

section PrimeDivisorConnectedness

/-- For `n ≠ 0` and `1 ≤ k`, `cyclicKPowerGraph n k` is connected if and only if every prime
factor of `n` divides `k`. -/
theorem connected_cyclicKPowerGraph_iff_primeFactors_subset {n k : ℕ} [NeZero n] (hk : 1 ≤ k) :
    (cyclicKPowerGraph n k).Connected ↔ n.primeFactors ⊆ k.primeFactors := by
  rw [connected_cyclicKPowerGraph_iff_exists_dvd_pow]
  have hn_ne : n ≠ 0 := NeZero.ne n
  have hk_ne : k ≠ 0 := by omega
  constructor
  · rintro ⟨m, hm⟩ p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.1.dvd_of_dvd_pow (hp.2.1.trans hm), hk_ne⟩
  · intro hsub
    refine ⟨n, (Nat.factorization_le_iff_dvd hn_ne (pow_ne_zero n hk_ne)).mp fun p ↦ ?_⟩
    rw [Nat.factorization_pow]
    by_cases hp_prime : p.Prime
    · by_cases hp : p ∈ n.primeFactors
      · have hpk : p ∈ k.primeFactors := hsub hp
        rw [Nat.mem_primeFactors] at hp hpk
        have hkf : 1 ≤ k.factorization p := Nat.Prime.factorization_pos_of_dvd hpk.1 hk_ne hpk.2.1
        have hnf_le_n : n.factorization p ≤ n := by
          have hlt : n.factorization p < p ^ (n.factorization p) := Nat.lt_pow_self hp.1.one_lt
          have hle : p ^ (n.factorization p) ≤ n := Nat.ordProj_le p hn_ne
          omega
        exact hnf_le_n.trans (Nat.le_mul_of_pos_right n hkf)
      · have hnot_dvd : ¬ p ∣ n := fun hdvd ↦ hp (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hn_ne⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hnot_dvd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime n hp_prime]
      exact Nat.zero_le _

/-- For `n ≠ 0` and `1 ≤ k`, `cyclicKPowerGraph n k` is connected if and only if
`n.primeFactors \ k.primeFactors = ∅`. -/
theorem connected_cyclicKPowerGraph_iff_primeFactors_sdiff_eq_empty {n k : ℕ} [NeZero n]
    (hk : 1 ≤ k) :
    (cyclicKPowerGraph n k).Connected ↔ n.primeFactors \ k.primeFactors = ∅ := by
  rw [connected_cyclicKPowerGraph_iff_primeFactors_subset hk, Finset.sdiff_eq_empty_iff_subset]

/-- Concrete connectedness and disconnectedness witnesses for `n = 12`: `cyclicKPowerGraph 12 6`
is connected while `cyclicKPowerGraph 12 4` is disconnected. -/
theorem connected_cyclicKPowerGraph_twelve_benchmarks :
    (cyclicKPowerGraph 12 6).Connected ∧ ¬ (cyclicKPowerGraph 12 4).Connected := by
  rw [connected_cyclicKPowerGraph_iff_exists_dvd_pow,
    connected_cyclicKPowerGraph_iff_exists_dvd_pow]
  refine ⟨⟨2, by decide⟩, ?_⟩
  rintro ⟨m, hm⟩
  have h3 : 3 ∣ 4 ^ m := dvd_trans (by decide) hm
  have h34 : 3 ∣ 4 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
  revert h34
  decide

end PrimeDivisorConnectedness

/-! ### Coprime Case: Isolated Identity, Order Invariance, and Component Count -/

section CoprimeComponents

/-- The additive order of any element `x : ZMod n` divides `n`. -/
lemma addOrderOf_dvd_mod {n : ℕ} (x : ZMod n) : addOrderOf x ∣ n :=
  addOrderOf_dvd_of_nsmul_eq_zero (by simp [nsmul_eq_mul])

/-- When `Nat.Coprime n k`, `0 : ZMod n` has no neighbors in `cyclicKPowerGraph n k`. -/
theorem not_adj_zero_cyclicKPowerGraph_of_coprime {n k : ℕ} (hcop : Nat.Coprime n k)
    (x : ZMod n) : ¬ (cyclicKPowerGraph n k).Adj 0 x := by
  intro hadj
  rcases cyclicKPowerGraph_adj.mp hadj with ⟨hne, hk0 | hkx⟩
  · exact hne (by simpa using hk0)
  · have hdvd_n : addOrderOf x ∣ n := addOrderOf_dvd_mod x
    have hdvd_k : addOrderOf x ∣ k := addOrderOf_dvd_of_nsmul_eq_zero hkx
    have hdvd_one : addOrderOf x ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd_n hdvd_k
    have hx1 : 1 • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd_one
    exact hne.symm (by simpa using hx1)

/-- When `Nat.Coprime n k` (`n ≠ 0`), `0 : ZMod n` has degree `0` in `cyclicKPowerGraph n k`. -/
theorem degree_zero_cyclicKPowerGraph_of_coprime {n k : ℕ} [NeZero n] (hcop : Nat.Coprime n k) :
    (cyclicKPowerGraph n k).degree (0 : ZMod n) = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro x hx
  exact not_adj_zero_cyclicKPowerGraph_of_coprime hcop x
    ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)

private lemma addOrderOf_eq_of_nsmul_eq {n k : ℕ} (hcop : Nat.Coprime n k)
    {x y : ZMod n} (hxy : k • x = y) : addOrderOf x = addOrderOf y := by
  have hy_dvd : addOrderOf y ∣ addOrderOf x := by
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    rw [← hxy, ← mul_nsmul, mul_comm, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hx_dvd_mul : addOrderOf x ∣ k * addOrderOf y := by
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    rw [mul_nsmul, hxy, addOrderOf_nsmul_eq_zero]
  have hcop_x : Nat.Coprime (addOrderOf x) k := hcop.coprime_dvd_left (addOrderOf_dvd_mod x)
  exact Nat.dvd_antisymm (hcop_x.dvd_of_dvd_mul_left hx_dvd_mul) hy_dvd

/-- Whenever `Nat.Coprime n k`, adjacent vertices in `cyclicKPowerGraph n k` have equal additive
order. -/
theorem addOrderOf_eq_of_cyclicKPowerGraph_adj {n k : ℕ} (hcop : Nat.Coprime n k)
    {x y : ZMod n} (hadj : (cyclicKPowerGraph n k).Adj x y) : addOrderOf x = addOrderOf y := by
  rcases (cyclicKPowerGraph_adj.mp hadj).2 with h | h
  · exact addOrderOf_eq_of_nsmul_eq hcop h
  · exact (addOrderOf_eq_of_nsmul_eq hcop h).symm

/-- Whenever `Nat.Coprime n k`, reachable vertices in `cyclicKPowerGraph n k` have equal additive
order. -/
theorem addOrderOf_eq_of_reachable_cyclicKPowerGraph {n k : ℕ} (hcop : Nat.Coprime n k)
    {x y : ZMod n} (hreach : (cyclicKPowerGraph n k).Reachable x y) :
    addOrderOf x = addOrderOf y := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (addOrderOf_eq_of_cyclicKPowerGraph_adj hcop hadj).trans ih

/-- When `Nat.Coprime n k`, `y` is reachable from `x` in `cyclicKPowerGraph n k` if and only if
`y = (k ^ i) • x` for some `i : ℕ`. -/
theorem reachable_cyclicKPowerGraph_iff_exists_pow_nsmul {n k : ℕ}
    (hcop : Nat.Coprime n k) {x y : ZMod n} :
    (cyclicKPowerGraph n k).Reachable x y ↔ ∃ i : ℕ, (k ^ i) • x = y := by
  have hstep : ∀ a : ZMod n, (cyclicKPowerGraph n k).Reachable a (k • a) := fun a ↦ by
    by_cases hka : k • a = a
    · rw [hka]
    · exact SimpleGraph.Adj.reachable ⟨Ne.symm hka, .inl rfl⟩
  have hpow_reach : ∀ (a : ZMod n) (i : ℕ), (cyclicKPowerGraph n k).Reachable a ((k ^ i) • a) := by
    intro a i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, mul_nsmul]
      exact ih.trans (hstep _)
  constructor
  · intro hreach
    have hsymm : ∀ {a b : ZMod n}, (∃ i : ℕ, (k ^ i) • a = b) → ∃ j : ℕ, (k ^ j) • b = a := by
      rintro a b ⟨i, rfl⟩
      let u : (ZMod n)ˣ := ZMod.unitOfCoprime k hcop.symm
      refine ⟨i * orderOf u - i, ?_⟩
      have hle : i ≤ i * orderOf u := Nat.le_mul_of_pos_right i (orderOf_pos u)
      rw [← mul_nsmul, ← pow_add, Nat.add_sub_of_le hle, mul_comm i (orderOf u), pow_mul,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, ← ZMod.coe_unitOfCoprime k hcop.symm,
        ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, one_pow, one_mul]
    obtain ⟨w⟩ := hreach
    induction w with
    | nil => exact ⟨0, by simp⟩
    | @cons a b _ hadj _ ih =>
      rcases (cyclicKPowerGraph_adj.mp hadj).2 with h | h
      · obtain ⟨j, hj⟩ := ih
        exact ⟨j + 1, by rw [pow_succ', mul_nsmul, h, hj]⟩
      · obtain ⟨j, hj⟩ := ih
        obtain ⟨r, hr⟩ := hsymm ⟨1, by simpa using h⟩
        exact ⟨j + r, by rw [pow_add, mul_comm (k ^ j) (k ^ r), mul_nsmul, hr, hj]⟩
  · rintro ⟨i, rfl⟩
    exact hpow_reach x i

private lemma pow_nsmul_eq_self_iff_aux {n k : ℕ} [NeZero n] (hcop : Nat.Coprime n k) {x : ZMod n}
    {t : ℕ} : (k ^ t) • x = x ↔ mulOrderMod (addOrderOf x) k ∣ t := by
  rcases eq_or_ne k 0 with rfl | hk_ne
  · obtain rfl : n = 1 := (Nat.coprime_zero_right n).mp hcop
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp [mulOrderMod_eq_orderOf, Subsingleton.elim ((0 : ℕ) : ZMod 1) 1]
  · have hpos : 1 ≤ k ^ t := Nat.one_le_pow t k (Nat.pos_of_ne_zero hk_ne)
    rw [nsmul_eq_self_iff_addOrderOf_dvd_sub_one hpos, ← Nat.modEq_iff_dvd' hpos, Nat.ModEq.comm,
      ← mulOrderMod_dvd_iff_pow_modEq_one]

/-- Under `Nat.Coprime n k` (`n ≠ 0`), `(k ^ i) • x = (k ^ j) • x` in `ZMod n` if and only if
`i ≡ j [MOD mulOrderMod (addOrderOf x) k]`. -/
theorem pow_nsmul_eq_pow_nsmul_iff {n k : ℕ} [NeZero n] (hcop : Nat.Coprime n k)
    {x : ZMod n} {i j : ℕ} :
    (k ^ i) • x = (k ^ j) • x ↔ i ≡ j [MOD mulOrderMod (addOrderOf x) k] := by
  wlog hij : j ≤ i
  · rw [eq_comm, Nat.ModEq.comm]
    exact this hcop (le_of_not_ge hij)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hpow : (k ^ (j + t)) • x = (k ^ j) • ((k ^ t) • x) := by
    rw [pow_add, mul_comm (k ^ j), mul_nsmul]
  let uj : (ZMod n)ˣ := ZMod.unitOfCoprime (k ^ j) (hcop.symm.pow_left j)
  have hj_inj : ∀ a b : ZMod n, (k ^ j) • a = (k ^ j) • b ↔ a = b := fun a b ↦ by
    rw [nsmul_eq_mul, nsmul_eq_mul, ← ZMod.coe_unitOfCoprime (k ^ j) (hcop.symm.pow_left j)]
    exact Units.mul_right_inj uj
  rw [hpow, hj_inj, pow_nsmul_eq_self_iff_aux hcop, Nat.ModEq.comm,
    Nat.modEq_iff_dvd' (Nat.le_add_right j t), Nat.add_sub_cancel_left]

/-- Under `Nat.Coprime n k` (`n ≠ 0`), the induced simple graph on the connected component of
`x : ZMod n` in `cyclicKPowerGraph n k` is isomorphic to
`SimpleGraph.cycleGraph (mulOrderMod (addOrderOf x) k)`. -/
noncomputable def connectedComponent_cyclicKPowerGraph_iso_cycleGraph {n k : ℕ} [NeZero n]
    (hcop : Nat.Coprime n k) (x : ZMod n) :
    ((cyclicKPowerGraph n k).connectedComponentMk x).toSimpleGraph ≃g
      SimpleGraph.cycleGraph (mulOrderMod (addOrderOf x) k) := by
  classical
  have hm_pos : 0 < mulOrderMod (addOrderOf x) k :=
    mulOrderMod_pos (hcop.symm.coprime_dvd_right
      (addOrderOf_dvd_of_nsmul_eq_zero (by simp [nsmul_eq_mul])))
  let C := (cyclicKPowerGraph n k).connectedComponentMk x
  let m := mulOrderMod (addOrderOf x) k
  let toFun : Fin m → C := fun i ↦
    ⟨(k ^ i.val) • x, by
      change (k ^ i.val) • x ∈ C.supp
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact ((reachable_cyclicKPowerGraph_iff_exists_pow_nsmul hcop).mpr ⟨i.val, rfl⟩).symm⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro i j hij
      have hmod := (pow_nsmul_eq_pow_nsmul_iff hcop).mp (congrArg Subtype.val hij)
      rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
      exact Fin.ext hmod
    · rintro ⟨y, hy⟩
      change y ∈ C.supp at hy
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hy
      obtain ⟨t, rfl⟩ := (reachable_cyclicKPowerGraph_iff_exists_pow_nsmul hcop).mp hy.symm
      refine ⟨⟨t % m, Nat.mod_lt t hm_pos⟩, Subtype.ext ?_⟩
      exact (pow_nsmul_eq_pow_nsmul_iff hcop).mpr (Nat.mod_modEq t m)
  let eqv : Fin m ≃ C := Equiv.ofBijective toFun hbij
  have hadj_eqv : ∀ i j : Fin m, C.toSimpleGraph.Adj (eqv i) (eqv j) ↔
      i ≠ j ∧ ((i.val + 1) ≡ j.val [MOD m] ∨ (j.val + 1) ≡ i.val [MOD m]) := by
    intro i j
    change (cyclicKPowerGraph n k).Adj ((k ^ i.val) • x) ((k ^ j.val) • x) ↔ _
    rw [cyclicKPowerGraph_adj, ne_eq]
    have hinj : (k ^ i.val) • x = (k ^ j.val) • x ↔ i = j := by
      simpa [eqv, toFun] using eqv.injective.eq_iff (a := i) (b := j)
    have hstep1 : k • ((k ^ i.val) • x) = (k ^ j.val) • x ↔ (i.val + 1) ≡ j.val [MOD m] := by
      rw [← mul_nsmul, ← pow_succ]
      exact pow_nsmul_eq_pow_nsmul_iff hcop
    have hstep2 : k • ((k ^ j.val) • x) = (k ^ i.val) • x ↔ (j.val + 1) ≡ i.val [MOD m] := by
      rw [← mul_nsmul, ← pow_succ]
      exact pow_nsmul_eq_pow_nsmul_iff hcop
    rw [hinj, hstep1, hstep2]
  have buildIso : ∀ {r : ℕ} (hr : 0 < r) (e : Fin r ≃ C),
      (∀ i j : Fin r, C.toSimpleGraph.Adj (e i) (e j) ↔
        i ≠ j ∧ ((i.val + 1) ≡ j.val [MOD r] ∨ (j.val + 1) ≡ i.val [MOD r])) →
      C.toSimpleGraph ≃g SimpleGraph.cycleGraph r
    | 0, hr, _, _ => (Nat.not_lt_zero 0 hr).elim
    | 1, _, e, _ =>
      SimpleGraph.Iso.symm
        { toEquiv := e
          map_rel_iff' := @fun i j ↦ by
            have hsub : Subsingleton C := e.symm.injective.subsingleton
            rw [Subsingleton.elim i j, Subsingleton.elim (e j) (e j)]
            simp [SimpleGraph.irrefl] }
    | r' + 2, _, e, he =>
      SimpleGraph.Iso.symm
        { toEquiv := e
          map_rel_iff' := @fun i j ↦ by
            have hmod : ∀ u v : Fin (r' + 2),
                (u.val + 1) ≡ v.val [MOD r' + 2] ↔ v - u = 1 := fun u v ↦ by
              have hval : (u + 1).val = (u.val + 1) % (r' + 2) := by simp [Fin.val_add]
              rw [Nat.ModEq, Nat.mod_eq_of_lt v.isLt, ← hval, ← Fin.ext_iff,
                sub_eq_iff_eq_add, add_comm 1 u, eq_comm]
            have hne : ∀ u v : Fin (r' + 2), v - u = 1 → u ≠ v := by
              rintro u v hsub rfl
              rw [sub_self] at hsub
              have hval := congrArg Fin.val hsub.symm
              rw [Fin.val_zero, Fin.val_one] at hval
              omega
            rw [he i j, hmod i j, hmod j i, SimpleGraph.cycleGraph_adj]
            constructor
            · rintro ⟨_, hji | hij⟩
              · exact .inr hji
              · exact .inl hij
            · rintro (hij | hji)
              · exact ⟨(hne j i hij).symm, .inr hij⟩
              · exact ⟨hne i j hji, .inl hji⟩ }
  exact buildIso hm_pos eqv hadj_eqv

/-- Under `Nat.Coprime n k` (`n ≠ 0`), the connected component of `x : ZMod n` in
`cyclicKPowerGraph n k` has exact cardinality `mulOrderMod (addOrderOf x) k`. -/
theorem card_connectedComponent_cyclicKPowerGraph {n k : ℕ} [NeZero n] (hcop : Nat.Coprime n k)
    (x : ZMod n) :
    Nat.card ((cyclicKPowerGraph n k).connectedComponentMk x) = mulOrderMod (addOrderOf x) k :=
  (Nat.card_congr (connectedComponent_cyclicKPowerGraph_iso_cycleGraph hcop x).toEquiv).trans
    (Nat.card_fin _)

private lemma card_addOrderOf_eq_totient {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    #{x : ZMod n | addOrderOf x = d} = d.totient := by
  classical
  have hd' : d ∣ Fintype.card (Multiplicative (ZMod n)) := by
    rwa [Fintype.card_multiplicative, ZMod.card]
  rw [← IsCyclic.card_orderOf_eq_totient hd']
  refine Finset.card_bij (fun x _ ↦ Multiplicative.ofAdd x) ?_
    (fun _ _ _ _ h ↦ Multiplicative.ofAdd.injective h) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simpa [orderOf_ofAdd_eq_addOrderOf] using hx
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨Multiplicative.toAdd y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← hy, ← orderOf_ofAdd_eq_addOrderOf]
    rfl

/-- **Exact connected-component count of `cyclicKPowerGraph n k` (`Nat.Coprime n k`)**:
`Nat.card (cyclicKPowerGraph n k).ConnectedComponent` equals
`∑ d ∈ n.divisors, d.totient / mulOrderMod d k`. -/
theorem card_connectedComponent_cyclicKPowerGraph_eq_sum {n k : ℕ} [NeZero n]
    (hcop : Nat.Coprime n k) :
    Nat.card (cyclicKPowerGraph n k).ConnectedComponent =
      ∑ d ∈ n.divisors, d.totient / mulOrderMod d k := by
  classical
  set G := cyclicKPowerGraph n k
  let compOrder : G.ConnectedComponent → ℕ :=
    Quot.lift addOrderOf fun _ _ hreach ↦ addOrderOf_eq_of_reachable_cyclicKPowerGraph hcop hreach
  have hmem_div : ∀ C : G.ConnectedComponent, compOrder C ∈ n.divisors := by
    intro C
    obtain ⟨x, rfl⟩ := C.exists_rep
    exact Nat.mem_divisors.mpr ⟨addOrderOf_dvd_mod x, NeZero.ne n⟩
  have hpart : Nat.card G.ConnectedComponent =
      ∑ d ∈ n.divisors, #(Finset.univ.filter fun C : G.ConnectedComponent ↦ compOrder C = d) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun C _ ↦ hmem_div C
  rw [hpart]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hm_pos : 0 < mulOrderMod d k := mulOrderMod_pos (hcop.symm.coprime_dvd_right hd_dvd)
  set C_d := Finset.univ.filter fun C : G.ConnectedComponent ↦ compOrder C = d
  have hfib : ∀ x ∈ (Finset.univ.filter fun x : ZMod n ↦ addOrderOf x = d),
      G.connectedComponentMk x ∈ C_d := by
    intro x hx
    simp only [C_d, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  have hsum_verts :
      #{x : ZMod n | addOrderOf x = d} =
        ∑ C ∈ C_d, #{x : ZMod n | addOrderOf x = d ∧ G.connectedComponentMk x = C} := by
    have h := Finset.card_eq_sum_card_fiberwise hfib
    refine h.trans (Finset.sum_congr rfl fun C _ ↦ ?_)
    congr 1
    ext x
    simp [Finset.mem_filter]
  have hcard_each : ∀ C ∈ C_d,
      #{x : ZMod n | addOrderOf x = d ∧ G.connectedComponentMk x = C} = mulOrderMod d k := by
    intro C hC
    simp only [C_d, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    obtain ⟨x, rfl⟩ := C.exists_rep
    have hx_ord : addOrderOf x = d := hC
    have hfilt_eq : (Finset.univ.filter fun y : ZMod n ↦
          addOrderOf y = d ∧ G.connectedComponentMk y = G.connectedComponentMk x) =
        (Finset.univ.filter fun y : ZMod n ↦
          G.connectedComponentMk y = G.connectedComponentMk x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hy
      have hreach : G.Reachable y x := SimpleGraph.ConnectedComponent.eq.mp hy
      exact (addOrderOf_eq_of_reachable_cyclicKPowerGraph hcop hreach).trans hx_ord
    have hcomp_card : #{y : ZMod n | G.connectedComponentMk y = G.connectedComponentMk x} =
        Nat.card (G.connectedComponentMk x) := by
      rw [Nat.card_eq_fintype_card]
      refine Finset.card_bij (fun y hy ↦ ⟨y, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hy⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨y, hy⟩ _ ↦ ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hy⟩, rfl⟩)
    change #{y : ZMod n | addOrderOf y = d ∧ G.connectedComponentMk y = G.connectedComponentMk x} =
      mulOrderMod d k
    rw [hfilt_eq, hcomp_card, card_connectedComponent_cyclicKPowerGraph hcop x, hx_ord]
  have htot_eq : #C_d * mulOrderMod d k = d.totient := by
    calc
      #C_d * mulOrderMod d k = ∑ _C ∈ C_d, mulOrderMod d k := by simp [smul_eq_mul]
      _ = ∑ C ∈ C_d, #{x : ZMod n | addOrderOf x = d ∧ G.connectedComponentMk x = C} :=
        (Finset.sum_congr rfl hcard_each).symm
      _ = #{x : ZMod n | addOrderOf x = d} := hsum_verts.symm
      _ = d.totient := card_addOrderOf_eq_totient hd_dvd
  exact Nat.eq_div_of_mul_eq_left hm_pos.ne' htot_eq

/-- When `Nat.Coprime n k` (`n ≠ 0`), the number of connected components of
`cyclicKPowerGraph n k` is at least `#n.divisors`. -/
theorem card_divisors_le_card_connectedComponent_cyclicKPowerGraph {n k : ℕ} [NeZero n]
    (hcop : Nat.Coprime n k) :
    #n.divisors ≤ Nat.card (cyclicKPowerGraph n k).ConnectedComponent := by
  rw [card_connectedComponent_cyclicKPowerGraph_eq_sum hcop]
  calc
    #n.divisors = ∑ _d ∈ n.divisors, 1 := by simp
    _ ≤ ∑ d ∈ n.divisors, d.totient / mulOrderMod d k := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hcop_kd : Nat.Coprime k d := hcop.symm.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
      exact Nat.div_pos
        (Nat.le_of_dvd (Nat.totient_pos.mpr hd_pos) (mulOrderMod_dvd_totient hcop_kd))
        (mulOrderMod_pos hcop_kd)

/-- When `Nat.Coprime n k` (`n ≠ 0`), the number of connected components of
`cyclicKPowerGraph n k` equals `#n.divisors` if and only if `k` is a primitive root modulo every
divisor `d` of `n`. -/
theorem card_connectedComponent_cyclicKPowerGraph_eq_card_divisors_iff {n k : ℕ} [NeZero n]
    (hcop : Nat.Coprime n k) :
    Nat.card (cyclicKPowerGraph n k).ConnectedComponent = #n.divisors ↔
      ∀ d : ℕ, d ∣ n → IsPrimitiveRootMod d k := by
  rw [card_connectedComponent_cyclicKPowerGraph_eq_sum hcop]
  have hle : ∀ d ∈ n.divisors, 1 ≤ d.totient / mulOrderMod d k := fun d hd ↦ by
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hcop_kd : Nat.Coprime k d := hcop.symm.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
    exact Nat.div_pos
      (Nat.le_of_dvd (Nat.totient_pos.mpr hd_pos) (mulOrderMod_dvd_totient hcop_kd))
      (mulOrderMod_pos hcop_kd)
  have hsum_iff :
      ∑ d ∈ n.divisors, d.totient / mulOrderMod d k = #n.divisors ↔
        ∀ d ∈ n.divisors, d.totient / mulOrderMod d k = 1 := by
    have hcard : #n.divisors = ∑ _d ∈ n.divisors, 1 := by simp
    rw [hcard, eq_comm]
    exact (Finset.sum_eq_sum_iff_of_le hle).trans (by simp_rw [eq_comm])
  rw [hsum_iff]
  constructor
  · intro h d hd_dvd
    have hd_mem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd_dvd, NeZero.ne n⟩
    have hcop_kd : Nat.Coprime k d := hcop.symm.coprime_dvd_right hd_dvd
    have htot_eq : mulOrderMod d k = d.totient := by
      calc
        mulOrderMod d k = mulOrderMod d k * (d.totient / mulOrderMod d k) := by
          rw [h d hd_mem, mul_one]
        _ = d.totient := Nat.mul_div_cancel' (mulOrderMod_dvd_totient hcop_kd)
    exact isPrimitiveRootMod_iff.mpr ⟨hcop_kd, htot_eq⟩
  · intro h d hd_mem
    have hprim := (isPrimitiveRootMod_iff.mp (h d (Nat.dvd_of_mem_divisors hd_mem))).2
    rw [hprim, Nat.div_self (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd_mem))]

/-- Composite equality and strict-inequality benchmarks on `ZMod 10`: `k = 3` is a primitive root
modulo every divisor `1, 2, 5, 10` of `10` so `cyclicKPowerGraph 10 3` has `4 = #(10).divisors`
components, whereas `cyclicKPowerGraph 10 9` has strictly more than `4` components. -/
theorem card_connectedComponent_cyclicKPowerGraph_ten_benchmarks :
    Nat.card (cyclicKPowerGraph 10 3).ConnectedComponent = 4 ∧
      #(10 : ℕ).divisors = 4 ∧
      4 < Nat.card (cyclicKPowerGraph 10 9).ConnectedComponent := by
  have h10_div : #(10 : ℕ).divisors = 4 := by decide
  have hcop3 : Nat.Coprime 10 3 := by decide
  have hcop9 : Nat.Coprime 10 9 := by decide
  have hmul_eq4 : ∀ {d : ℕ} [NeZero d] (hcop : Nat.Coprime 3 d) (htot : d.totient = 4)
      (h4 : 3 ^ 4 ≡ 1 [MOD d]) (h2 : ¬ 3 ^ 2 ≡ 1 [MOD d]), mulOrderMod d 3 = d.totient := by
    intro d _ hcop htot h4 h2
    have hdvd4 : mulOrderMod d 3 ∣ 4 := mulOrderMod_dvd_iff_pow_modEq_one.mpr h4
    have hdvd_tot : mulOrderMod d 3 ∣ 4 := htot ▸ mulOrderMod_dvd_totient hcop
    have hm_pos : 0 < mulOrderMod d 3 := mulOrderMod_pos hcop
    have hle : mulOrderMod d 3 ≤ 4 := Nat.le_of_dvd (by decide) hdvd_tot
    have hm_val : mulOrderMod d 3 = 1 ∨ mulOrderMod d 3 = 2 ∨ mulOrderMod d 3 = 4 := by
      have : mulOrderMod d 3 = 1 ∨ mulOrderMod d 3 = 2 ∨ mulOrderMod d 3 = 3 ∨
          mulOrderMod d 3 = 4 := by omega
      rcases this with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · rw [h] at hdvd4; norm_num at hdvd4
      · exact .inr (.inr h)
    have hnot2 : ¬ mulOrderMod d 3 ∣ 2 := fun hdvd2 ↦
      h2 (mulOrderMod_dvd_iff_pow_modEq_one.mp hdvd2)
    rcases hm_val with h | h | h
    · exact absurd (by rw [h]; decide : mulOrderMod d 3 ∣ 2) hnot2
    · exact absurd (by rw [h] : mulOrderMod d 3 ∣ 2) hnot2
    · exact h.trans htot.symm
  have hprim3 : ∀ d : ℕ, d ∣ 10 → IsPrimitiveRootMod d 3 := by
    intro d hd
    have hle : d ≤ 10 := Nat.le_of_dvd (by decide) hd
    interval_cases d
    · exact absurd hd (by decide)
    · exact isPrimitiveRootMod_one 3
    · refine isPrimitiveRootMod_iff.mpr ⟨by decide, ?_⟩
      rw [mulOrderMod_eq_orderOf]
      have h2 : ((3 : ℕ) : ZMod 2) = 1 := by decide
      rw [h2, orderOf_one]
      decide
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact isPrimitiveRootMod_iff.mpr
        ⟨by decide, hmul_eq4 (by decide) (by decide) (by decide) (by decide)⟩
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact isPrimitiveRootMod_iff.mpr
        ⟨by decide, hmul_eq4 (by decide) (by decide) (by decide) (by decide)⟩
  have heq3 : Nat.card (cyclicKPowerGraph 10 3).ConnectedComponent = 4 :=
    ((card_connectedComponent_cyclicKPowerGraph_eq_card_divisors_iff hcop3).mpr
      hprim3).trans h10_div
  have hge9 := card_divisors_le_card_connectedComponent_cyclicKPowerGraph hcop9
  have hne9 : Nat.card (cyclicKPowerGraph 10 9).ConnectedComponent ≠ 4 := by
    intro heq
    have hall := (card_connectedComponent_cyclicKPowerGraph_eq_card_divisors_iff hcop9).mp
      (heq.trans h10_div.symm)
    have h5 := (isPrimitiveRootMod_iff.mp (hall 5 (by decide))).2
    have hdvd : mulOrderMod 5 9 ∣ 2 := mulOrderMod_dvd_iff_pow_modEq_one.mpr (by decide)
    have htot5 : (5 : ℕ).totient = 4 := by decide
    rw [h5, htot5] at hdvd
    omega
  exact ⟨heq3, h10_div, by omega⟩

end CoprimeComponents

end Papers.arxiv_2301_10425
