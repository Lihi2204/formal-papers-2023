module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Meszka, A. Pasotti, M. A. Pellegrini,
   "The seating couple problem in even case", arXiv:2308.16553v1,
   https://arxiv.org/abs/2308.16553v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2308_16553.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Length Perfect Matchings with Odd Lengths and Signed Parity Obstruction

This module formalizes in Lean with standard axioms the constructive existence results for
two-length perfect matchings of $K_{2n}$ involving unit edges and an odd edge length, together
with the signed modular sum necessary condition for arbitrary lists of odd circular edge lengths:

- Constructive realization of $\{1^a, x^{n-a}\}$ on $K_{2n}$ for odd $x$ with $1 < x < n$ and
  $n / 2 \le a < n$ (`exists_perfectMatching_one_odd_of_half_le`), following all four structural
  cases ($t = 0$, $t$ odd, $t \ge 2$ even with $s > 0$ or $x < 2(n - x)$, and $t \ge 2$ even with
  $s = 0$ and $2(n - x) \le x$).
- Explicit verification of the $K_{18}$ example realizing $\{1^5, 7^4\}$ (`oddLargeExampleK18`).
- Full realization of $\{1^a, x^{n-a}\}$ on $K_{2n}$ for all $1 \le a < n$ when $1 < x < n$ and
  $\gcd(x, 2n) = 1$ (`exists_perfectMatching_one_coprime`), via modular inversion and unit
  relabeling.
- Realization of $\{1^a, n^{n-a}\}$ on $K_{2n}$ for odd $n$ and even $2 \le a < n$
  (`exists_perfectMatching_one_halfOrder`), along with the general even-$a$ boundary version
  (`exists_perfectMatching_one_halfOrder_of_even`).
- The necessary signed modular sum obstruction $\sum_{i=1}^n \varepsilon_i x_i \equiv n \pmod{2n}$
  ($\varepsilon_i \in \{-1, 1\}$) for perfect matchings of $K_{2n}$ whose edge lengths are all odd
  (`exists_signed_sum_modEq_of_odd_edgeLengths` and `exists_signed_sum_modEq_of_odd_multiset`),
  its specialization to two odd lengths (`exists_signed_sum_modEq_of_odd_two_lengths`), and a
  concrete non-existence witness on $K_{12}$ (`not_exists_perfectMatching_K12_one_three_five`).

## Main declarations

- `Papers.«arxiv-2308.16553».exists_perfectMatching_one_odd_of_half_le`
- `Papers.«arxiv-2308.16553».oddLargeExampleK18`,
  `Papers.«arxiv-2308.16553».oddLargeExampleK18_spec`
- `Papers.«arxiv-2308.16553».exists_perfectMatching_one_coprime`
- `Papers.«arxiv-2308.16553».exists_perfectMatching_one_halfOrder`,
  `Papers.«arxiv-2308.16553».exists_perfectMatching_one_halfOrder_of_even`
- `Papers.«arxiv-2308.16553».exists_signed_sum_modEq_of_odd_edgeLengths`,
  `Papers.«arxiv-2308.16553».exists_signed_sum_modEq_of_odd_multiset`,
  `Papers.«arxiv-2308.16553».exists_signed_sum_modEq_of_odd_two_lengths`
- `Papers.«arxiv-2308.16553».not_exists_perfectMatching_K12_one_three_five`

## Source correspondence

- Section 3 (`main.tex` lines 500–573, Lemma `\label{large_a}`):
  `exists_perfectMatching_one_odd_of_half_le`.
- Section 3 (`main.tex` lines 576–582, Example following `\label{large_a}`):
  `oddLargeExampleK18`, `edgeSet_oddLargeExampleK18`, `isPerfectMatching_oddLargeExampleK18`,
  `edgeLengths_oddLargeExampleK18`, and `oddLargeExampleK18_spec`.
- Section 3 (`main.tex` lines 586–598, Proposition `\label{small_a}`):
  `exists_perfectMatching_one_coprime`.
- Section 3 (`main.tex` lines 601–614, Lemma `\label{large_an}`):
  `exists_perfectMatching_one_halfOrder` and `exists_perfectMatching_one_halfOrder_of_even`.
- Section 3 (`main.tex` lines 620–631, Lemma `\label{necessary}`):
  `exists_signed_sum_modEq_of_odd_edgeLengths`, `exists_signed_sum_modEq_of_odd_multiset`,
  `exists_signed_sum_modEq_of_odd_two_lengths`, and
  `not_exists_perfectMatching_K12_one_three_five`.

-/

public section

namespace Papers.arxiv_2308_16553

/-! ### 1. Endpoint-Family Combinators for Two-Length Matchings -/

private theorem multiset_map_sumElim {α β γ : Type*} [Fintype α] [Fintype β] (f : α ⊕ β → γ) :
    (Finset.univ : Finset (α ⊕ β)).val.map f =
      (Finset.univ : Finset α).val.map (f ∘ Sum.inl) +
        (Finset.univ : Finset β).val.map (f ∘ Sum.inr) := by
  have hdisj : Disjoint
      ((Finset.univ : Finset α).map Function.Embedding.inl)
      ((Finset.univ : Finset β).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply, true_and] at hx hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, hb⟩
    exact Sum.inr_ne_inl hb
  have huniv : (Finset.univ : Finset (α ⊕ β)) =
      ((Finset.univ : Finset α).map Function.Embedding.inl).disjUnion
        ((Finset.univ : Finset β).map Function.Embedding.inr) hdisj := by
    ext x
    cases x <;> simp
  rw [huniv]
  change (((Finset.univ : Finset α).val.map Sum.inl +
      (Finset.univ : Finset β).val.map Sum.inr).map f) = _
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]

private theorem multiset_map_const_univ {ι α : Type*} [Fintype ι] {f : ι → α} {c : α}
    (hf : ∀ i, f i = c) :
    (Finset.univ : Finset ι).val.map f = Multiset.replicate (Fintype.card ι) c := by
  have hcongr : (Finset.univ : Finset ι).val.map f =
      (Finset.univ : Finset ι).val.map (fun _ ↦ c) :=
    Multiset.map_congr rfl fun i _ ↦ hf i
  rw [hcongr]
  simp

private theorem exists_pm_of_two_families {n a d : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u₁ w₁ : ι₁ → Fin (2 * n)) (u₂ w₂ : ι₂ → Fin (2 * n))
    (ha : a ≤ n)
    (hcard₁ : Fintype.card ι₁ = a)
    (hcard₂ : Fintype.card ι₂ = n - a)
    (hlen₁ : ∀ i, circDist (u₁ i) (w₁ i) = 1)
    (hlen₂ : ∀ j, circDist (u₂ j) (w₂ j) = d)
    (hcov : ∀ v : Fin (2 * n),
      (∃ i, u₁ i = v ∨ w₁ i = v) ∨ (∃ j, u₂ j = v ∨ w₂ j = v)) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate a 1 + Multiset.replicate (n - a) d := by
  have hcard : Fintype.card (ι₁ ⊕ ι₂) = n := by
    rw [Fintype.card_sum, hcard₁, hcard₂]
    omega
  have hrng : Set.range (Sum.elim u₁ u₂) ∪ Set.range (Sum.elim w₁ w₂) = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr,
      Set.mem_univ, iff_true]
    rcases hcov v with ⟨i, rfl | rfl⟩ | ⟨j, rfl | rfl⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, rfl⟩)
  have hinj := injective_sumElim_of_range_union_eq_univ hcard hrng
  refine ⟨subgraphOfDisjointPairs (Sum.elim u₁ u₂) (Sum.elim w₁ w₂) hinj,
    isPerfectMatching_subgraphOfDisjointPairs _ _ hinj hcard, ?_⟩
  rw [edgeLengths_subgraphOfDisjointPairs, multiset_map_sumElim]
  change (Finset.univ : Finset ι₁).val.map (fun i ↦ circDist (u₁ i) (w₁ i)) +
      (Finset.univ : Finset ι₂).val.map (fun j ↦ circDist (u₂ j) (w₂ j)) = _
  rw [multiset_map_const_univ hlen₁, multiset_map_const_univ hlen₂, hcard₁, hcard₂]

/-- Left endpoints `lo + 2 * r` pairing the even-length interval `[lo, lo + 2 * k)`. -/
private def unitLeft {n : ℕ} (lo k : ℕ) (h : lo + 2 * k ≤ 2 * n) (r : Fin k) : Fin (2 * n) :=
  ⟨lo + 2 * r.val, by omega⟩

/-- Right endpoints `lo + 2 * r + 1` pairing the even-length interval `[lo, lo + 2 * k)`. -/
private def unitRight {n : ℕ} (lo k : ℕ) (h : lo + 2 * k ≤ 2 * n) (r : Fin k) : Fin (2 * n) :=
  ⟨lo + 2 * r.val + 1, by omega⟩

private theorem circDist_unitPair {n : ℕ} (hn : 1 ≤ n) (lo k : ℕ) (h : lo + 2 * k ≤ 2 * n)
    (r : Fin k) :
    circDist (unitLeft lo k h r) (unitRight lo k h r) = 1 := by
  have hlin : linearDist (unitLeft lo k h r) (unitRight lo k h r) = 1 := by
    rw [linearDist_eq_sub_of_le (by simp [unitLeft, unitRight])]
    simp [unitLeft, unitRight]
  rw [circDist_eq_linearDist_of_le (by omega), hlin]

private theorem mem_unitPair {n : ℕ} (lo k : ℕ) (h : lo + 2 * k ≤ 2 * n) (v : Fin (2 * n))
    (hlo : lo ≤ v.val) (hhi : v.val < lo + 2 * k) :
    ∃ r : Fin k, unitLeft lo k h r = v ∨ unitRight lo k h r = v := by
  refine ⟨⟨(v.val - lo) / 2, by omega⟩, ?_⟩
  by_cases hpar : (v.val - lo) % 2 = 0
  · left
    exact Fin.ext (by simp only [unitLeft]; omega)
  · right
    exact Fin.ext (by simp only [unitRight]; omega)

/-- Left endpoints `base + j` of a linear shift block of `m` edges of step `d`. -/
private def shiftLeft {n : ℕ} (base d m : ℕ) (h : base + d + m ≤ 2 * n) (j : Fin m) :
    Fin (2 * n) :=
  ⟨base + j.val, by omega⟩

/-- Right endpoints `base + d + j` of a linear shift block of `m` edges of step `d`. -/
private def shiftRight {n : ℕ} (base d m : ℕ) (h : base + d + m ≤ 2 * n) (j : Fin m) :
    Fin (2 * n) :=
  ⟨base + d + j.val, by omega⟩

private theorem circDist_shiftPair {n : ℕ} (base d m : ℕ) (hd : d ≤ n)
    (h : base + d + m ≤ 2 * n) (j : Fin m) :
    circDist (shiftLeft base d m h j) (shiftRight base d m h j) = d := by
  have hlin : linearDist (shiftLeft base d m h j) (shiftRight base d m h j) = d := by
    rw [linearDist_eq_sub_of_le (by simp only [shiftLeft, shiftRight]; omega)]
    simp only [shiftLeft, shiftRight]
    omega
  rw [circDist_eq_linearDist_of_le (by omega), hlin]

private theorem mem_shiftLeft {n : ℕ} (base d m : ℕ) (h : base + d + m ≤ 2 * n)
    (v : Fin (2 * n)) (hlo : base ≤ v.val) (hhi : v.val < base + m) :
    ∃ j : Fin m, shiftLeft base d m h j = v ∨ shiftRight base d m h j = v :=
  ⟨⟨v.val - base, by omega⟩, Or.inl (Fin.ext (by simp only [shiftLeft]; omega))⟩

private theorem mem_shiftRight {n : ℕ} (base d m : ℕ) (h : base + d + m ≤ 2 * n)
    (v : Fin (2 * n)) (hlo : base + d ≤ v.val) (hhi : v.val < base + d + m) :
    ∃ j : Fin m, shiftLeft base d m h j = v ∨ shiftRight base d m h j = v :=
  ⟨⟨v.val - (base + d), by omega⟩, Or.inr (Fin.ext (by simp only [shiftRight]; omega))⟩

private theorem stride_bound {s x n : ℕ} (h : 2 * s * x ≤ 2 * n) (p : Fin s × Fin x) :
    (2 * p.1.val + 1) * x + p.2.val < 2 * n := by
  have h1 : 2 * p.1.val + 2 ≤ 2 * s := by omega
  have h2 : (2 * p.1.val + 2) * x ≤ (2 * s) * x := Nat.mul_le_mul_right x h1
  nlinarith [p.2.isLt]

/-- Left endpoints `2 * i * x + j` for `i < s`, `j < x`. -/
private def strideLeft {n : ℕ} (s x : ℕ) (h : 2 * s * x ≤ 2 * n) (p : Fin s × Fin x) :
    Fin (2 * n) :=
  ⟨2 * p.1.val * x + p.2.val, by have := stride_bound h p; nlinarith⟩

/-- Right endpoints `(2 * i + 1) * x + j` for `i < s`, `j < x`. -/
private def strideRight {n : ℕ} (s x : ℕ) (h : 2 * s * x ≤ 2 * n) (p : Fin s × Fin x) :
    Fin (2 * n) :=
  ⟨(2 * p.1.val + 1) * x + p.2.val, stride_bound h p⟩

private theorem circDist_stridePair {n : ℕ} (s x : ℕ) (hx : x ≤ n) (h : 2 * s * x ≤ 2 * n)
    (p : Fin s × Fin x) :
    circDist (strideLeft s x h p) (strideRight s x h p) = x := by
  have hle : (strideLeft s x h p).val ≤ (strideRight s x h p).val := by
    simp only [strideLeft, strideRight]
    nlinarith
  have hlin : linearDist (strideLeft s x h p) (strideRight s x h p) = x := by
    rw [linearDist_eq_sub_of_le hle]
    simp only [strideLeft, strideRight]
    have heq : (2 * p.1.val + 1) * x + p.2.val = (2 * p.1.val * x + p.2.val) + x := by ring
    omega
  rw [circDist_eq_linearDist_of_le (by omega), hlin]

private theorem mem_stridePair {n : ℕ} (s x : ℕ) (hx_pos : 0 < x) (h : 2 * s * x ≤ 2 * n)
    (v : Fin (2 * n)) (hv : v.val < 2 * s * x) :
    ∃ p : Fin s × Fin x, strideLeft s x h p = v ∨ strideRight s x h p = v := by
  let q := v.val / x
  let j := v.val % x
  have hqj : q * x + j = v.val := by
    change (v.val / x) * x + v.val % x = v.val
    rw [Nat.mul_comm]
    exact Nat.div_add_mod v.val x
  have hj_lt : j < x := Nat.mod_lt v.val hx_pos
  have hq_lt : q < 2 * s := by
    by_contra hge
    push Not at hge
    have : (2 * s) * x ≤ q * x := Nat.mul_le_mul_right x hge
    omega
  refine ⟨(⟨q / 2, by omega⟩, ⟨j, hj_lt⟩), ?_⟩
  by_cases hpar : q % 2 = 0
  · left
    apply Fin.ext
    simp only [strideLeft]
    have hq_eq : 2 * (q / 2) = q := by omega
    rw [hq_eq, hqj]
  · right
    apply Fin.ext
    simp only [strideRight]
    have hq_eq : 2 * (q / 2) + 1 = q := by omega
    rw [hq_eq, hqj]

/-! ### 2. Odd Length $x < n$ with Large Unit Multiplicity -/

/-- Case I ($t = 0$): $b = s x$ edges of length $x$ and one contiguous interval of $a$ unit
edges. -/
private theorem exists_pm_one_odd_case_zero {n x a s : ℕ}
    (hx_pos : 0 < x) (hx_lt : x < n) (ha_ge : n ≤ 2 * a) (ha_lt : a < n)
    (hb : n - a = s * x) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate a 1 + Multiset.replicate (n - a) x := by
  have h2sx_eq : 2 * s * x = 2 * (n - a) := by
    rw [Nat.mul_assoc, ← hb]
  have h2sx : 2 * s * x ≤ 2 * n := by omega
  have hH : 2 * s * x + 2 * a ≤ 2 * n := by omega
  refine exists_pm_of_two_families
    (unitLeft (2 * s * x) a hH) (unitRight (2 * s * x) a hH)
    (strideLeft s x h2sx) (strideRight s x h2sx)
    ha_lt.le (Fintype.card_fin a) ?_
    (circDist_unitPair (by omega) _ _ hH)
    (circDist_stridePair s x hx_lt.le h2sx) ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hb]
  · intro v
    have hv_lt := v.isLt
    by_cases hv : v.val < 2 * s * x
    · exact Or.inr (mem_stridePair s x hx_pos h2sx v hv)
    · exact Or.inl (mem_unitPair (2 * s * x) a hH v (by omega) (by omega))

/-- Case II ($t$ odd): $A$ ($s x$ edges) and $B$ ($t$ edges) of length $x$, plus two even-length
intervals $H$ and $I$ totaling $a$ unit edges. -/
private theorem exists_pm_one_odd_case_odd {n x a s t : ℕ}
    (hx_odd : Odd x) (hx_lt : x < n) (ha_ge : n ≤ 2 * a) (ha_lt : a < n)
    (ht_lt : t < x) (ht_odd : Odd t) (hb : n - a = s * x + t) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate a 1 + Multiset.replicate (n - a) x := by
  rcases hx_odd with ⟨kx, hkx⟩
  rcases ht_odd with ⟨kt, hkt⟩
  have h2sx_assoc : 2 * s * x = 2 * (s * x) := Nat.mul_assoc 2 s x
  let kH := (x - t) / 2
  let kI := (2 * n - (2 * s * x + x + t)) / 2
  have hkH_eq : 2 * kH = x - t := by omega
  have hkI_eq : 2 * kI = 2 * n - (2 * s * x + x + t) := by omega
  have h2sx : 2 * s * x ≤ 2 * n := by omega
  have hB : (2 * s * x) + x + t ≤ 2 * n := by omega
  have hH : (2 * s * x + t) + 2 * kH ≤ 2 * n := by omega
  have hI : (2 * s * x + x + t) + 2 * kI ≤ 2 * n := by omega
  refine exists_pm_of_two_families
    (Sum.elim (unitLeft (2 * s * x + t) kH hH) (unitLeft (2 * s * x + x + t) kI hI))
    (Sum.elim (unitRight (2 * s * x + t) kH hH) (unitRight (2 * s * x + x + t) kI hI))
    (Sum.elim (strideLeft s x h2sx) (shiftLeft (2 * s * x) x t hB))
    (Sum.elim (strideRight s x h2sx) (shiftRight (2 * s * x) x t hB))
    ha_lt.le ?_ ?_ ?_ ?_ ?_
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  · rintro (r | r)
    · exact circDist_unitPair (by omega) _ _ hH r
    · exact circDist_unitPair (by omega) _ _ hI r
  · rintro (p | j)
    · exact circDist_stridePair s x hx_lt.le h2sx p
    · exact circDist_shiftPair (2 * s * x) x t hx_lt.le hB j
  · intro v
    have hv_lt := v.isLt
    by_cases h1 : v.val < 2 * s * x
    · rcases mem_stridePair s x (by omega) h2sx v h1 with ⟨p, hp | hp⟩
      · exact Or.inr ⟨.inl p, Or.inl hp⟩
      · exact Or.inr ⟨.inl p, Or.inr hp⟩
    · by_cases h2 : v.val < 2 * s * x + t
      · rcases mem_shiftLeft (2 * s * x) x t hB v (by omega) h2 with ⟨j, hj | hj⟩
        · exact Or.inr ⟨.inr j, Or.inl hj⟩
        · exact Or.inr ⟨.inr j, Or.inr hj⟩
      · by_cases h3 : v.val < 2 * s * x + x
        · rcases mem_unitPair (2 * s * x + t) kH hH v (by omega) (by omega) with ⟨r, hr | hr⟩
          · exact Or.inl ⟨.inl r, Or.inl hr⟩
          · exact Or.inl ⟨.inl r, Or.inr hr⟩
        · by_cases h4 : v.val < 2 * s * x + x + t
          · rcases mem_shiftRight (2 * s * x) x t hB v (by omega) h4 with ⟨j, hj | hj⟩
            · exact Or.inr ⟨.inr j, Or.inl hj⟩
            · exact Or.inr ⟨.inr j, Or.inr hj⟩
          · rcases mem_unitPair (2 * s * x + x + t) kI hI v (by omega) (by omega) with
              ⟨r, hr | hr⟩
            · exact Or.inl ⟨.inr r, Or.inl hr⟩
            · exact Or.inl ⟨.inr r, Or.inr hr⟩

/-- Subcase III.A ($t \ge 2$ even, with $s > 0$ or $x < 2(n - x)$): $A$, $B$, $C$ totaling
$b = s x + t$ edges of length $x$, plus three even-length intervals $H, I, J$ totaling $a$ unit
edges. -/
private theorem exists_pm_one_odd_case_even_small {n x a s t : ℕ}
    (hx_odd : Odd x) (hx_gt : 1 < x) (hx_lt : x < n) (ha_ge : n ≤ 2 * a) (ha_lt : a < n)
    (ht_ge : 2 ≤ t) (ht_lt : t < x) (ht_even : Even t) (hb : n - a = s * x + t)
    (hsub : 0 < s ∨ x < 2 * (n - x)) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate a 1 + Multiset.replicate (n - a) x := by
  rcases hx_odd with ⟨kx, hkx⟩
  rcases ht_even with ⟨kt, hkt⟩
  have h2sx_assoc : 2 * s * x = 2 * (s * x) := Nat.mul_assoc 2 s x
  have htop : 2 * s * x + 2 * x + t < 2 * n := by
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · rcases hsub with hs_pos | hk0
      · omega
      · omega
    · have hx_le_sx : x ≤ s * x := Nat.le_mul_of_pos_left x hs_pos
      omega
  let kH := (x - 1) / 2
  let kI := (x + 1 - t) / 2
  let kJ := (2 * n - (2 * s * x + 2 * x + t)) / 2
  have hkH_eq : 2 * kH = x - 1 := by omega
  have hkI_eq : 2 * kI = x + 1 - t := by omega
  have hkJ_eq : 2 * kJ = 2 * n - (2 * s * x + 2 * x + t) := by omega
  have h2sx : 2 * s * x ≤ 2 * n := by omega
  have hB : (2 * s * x) + x + 1 ≤ 2 * n := by omega
  have hC : (2 * s * x + x + 1) + x + (t - 1) ≤ 2 * n := by omega
  have hH : (2 * s * x + 1) + 2 * kH ≤ 2 * n := by omega
  have hI : (2 * s * x + x + t) + 2 * kI ≤ 2 * n := by omega
  have hJ : (2 * s * x + 2 * x + t) + 2 * kJ ≤ 2 * n := by omega
  refine exists_pm_of_two_families
    (Sum.elim (unitLeft (2 * s * x + 1) kH hH)
      (Sum.elim (unitLeft (2 * s * x + x + t) kI hI) (unitLeft (2 * s * x + 2 * x + t) kJ hJ)))
    (Sum.elim (unitRight (2 * s * x + 1) kH hH)
      (Sum.elim (unitRight (2 * s * x + x + t) kI hI) (unitRight (2 * s * x + 2 * x + t) kJ hJ)))
    (Sum.elim (strideLeft s x h2sx)
      (Sum.elim (shiftLeft (2 * s * x) x 1 hB) (shiftLeft (2 * s * x + x + 1) x (t - 1) hC)))
    (Sum.elim (strideRight s x h2sx)
      (Sum.elim (shiftRight (2 * s * x) x 1 hB) (shiftRight (2 * s * x + x + 1) x (t - 1) hC)))
    ha_lt.le ?_ ?_ ?_ ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · rintro (r | r | r)
    · exact circDist_unitPair (by omega) _ _ hH r
    · exact circDist_unitPair (by omega) _ _ hI r
    · exact circDist_unitPair (by omega) _ _ hJ r
  · rintro (p | j | j)
    · exact circDist_stridePair s x hx_lt.le h2sx p
    · exact circDist_shiftPair _ x 1 hx_lt.le hB j
    · exact circDist_shiftPair _ x (t - 1) hx_lt.le hC j
  · intro v
    have hv_lt := v.isLt
    by_cases h1 : v.val < 2 * s * x
    · rcases mem_stridePair s x (by omega) h2sx v h1 with ⟨p, hp | hp⟩
      · exact Or.inr ⟨.inl p, Or.inl hp⟩
      · exact Or.inr ⟨.inl p, Or.inr hp⟩
    · by_cases h2 : v.val < 2 * s * x + 1
      · rcases mem_shiftLeft (2 * s * x) x 1 hB v (by omega) h2 with ⟨j, hj | hj⟩
        · exact Or.inr ⟨.inr (.inl j), Or.inl hj⟩
        · exact Or.inr ⟨.inr (.inl j), Or.inr hj⟩
      · by_cases h3 : v.val < 2 * s * x + x
        · rcases mem_unitPair (2 * s * x + 1) kH hH v (by omega) (by omega) with ⟨r, hr | hr⟩
          · exact Or.inl ⟨.inl r, Or.inl hr⟩
          · exact Or.inl ⟨.inl r, Or.inr hr⟩
        · by_cases h4 : v.val < 2 * s * x + x + 1
          · rcases mem_shiftRight (2 * s * x) x 1 hB v (by omega) h4 with ⟨j, hj | hj⟩
            · exact Or.inr ⟨.inr (.inl j), Or.inl hj⟩
            · exact Or.inr ⟨.inr (.inl j), Or.inr hj⟩
          · by_cases h5 : v.val < 2 * s * x + x + t
            · rcases mem_shiftLeft (2 * s * x + x + 1) x (t - 1) hC v (by omega) (by omega) with
                ⟨j, hj | hj⟩
              · exact Or.inr ⟨.inr (.inr j), Or.inl hj⟩
              · exact Or.inr ⟨.inr (.inr j), Or.inr hj⟩
            · by_cases h6 : v.val < 2 * s * x + 2 * x + 1
              · rcases mem_unitPair (2 * s * x + x + t) kI hI v (by omega) (by omega) with
                  ⟨r, hr | hr⟩
                · exact Or.inl ⟨.inr (.inl r), Or.inl hr⟩
                · exact Or.inl ⟨.inr (.inl r), Or.inr hr⟩
              · by_cases h7 : v.val < 2 * s * x + 2 * x + t
                · rcases mem_shiftRight (2 * s * x + x + 1) x (t - 1) hC v (by omega) (by omega)
                    with ⟨j, hj | hj⟩
                  · exact Or.inr ⟨.inr (.inr j), Or.inl hj⟩
                  · exact Or.inr ⟨.inr (.inr j), Or.inr hj⟩
                · rcases mem_unitPair (2 * s * x + 2 * x + t) kJ hJ v (by omega) (by omega) with
                    ⟨r, hr | hr⟩
                  · exact Or.inl ⟨.inr (.inr r), Or.inl hr⟩
                  · exact Or.inl ⟨.inr (.inr r), Or.inr hr⟩

/-- Left endpoints of the interlocked $A \cup B$ family in Subcase III.B: $2 i z + j$ for
$i < p$ and $j < 2 z$. -/
private def wrapBlockLeft {n : ℕ} (p z : ℕ) (hpz : 2 * p * z < 2 * n)
    (q : Fin p × Fin (2 * z)) : Fin (2 * n) :=
  ⟨2 * q.1.val * z + q.2.val, by
    have h1 : q.1.val + 1 ≤ p := q.1.isLt
    have h2 : (q.1.val + 1) * (2 * z) ≤ p * (2 * z) := Nat.mul_le_mul_right (2 * z) h1
    nlinarith [q.2.isLt]⟩

/-- Right endpoints of the interlocked $A \cup B$ family in Subcase III.B:
$2(i + 1)z + x$ when $j = 0$ (matching $A$) and $2 i z + x + j$ when $j > 0$ (matching $B$). -/
private def wrapBlockRight {n : ℕ} (p z x : ℕ) (hbound : 2 * p * z + x < 2 * n)
    (q : Fin p × Fin (2 * z)) : Fin (2 * n) :=
  ⟨if q.2.val = 0 then 2 * (q.1.val + 1) * z + x else 2 * q.1.val * z + x + q.2.val, by
    have h1 : q.1.val + 1 ≤ p := q.1.isLt
    have h2 : (q.1.val + 1) * (2 * z) ≤ p * (2 * z) := Nat.mul_le_mul_right (2 * z) h1
    split_ifs <;> nlinarith [q.2.isLt]⟩

private theorem circDist_wrapBlock {n : ℕ} (p z x : ℕ) (hx_lt : x < n) (hz : z = n - x)
    (hpz : 2 * p * z < 2 * n) (hbound : 2 * p * z + x < 2 * n) (q : Fin p × Fin (2 * z)) :
    circDist (wrapBlockLeft p z hpz q) (wrapBlockRight p z x hbound q) = x := by
  by_cases hj : q.2.val = 0
  · have hle : (wrapBlockLeft p z hpz q).val ≤ (wrapBlockRight p z x hbound q).val := by
      simp only [wrapBlockLeft, wrapBlockRight, hj, ↓reduceIte]
      nlinarith
    have hlin : linearDist (wrapBlockLeft p z hpz q) (wrapBlockRight p z x hbound q) =
        2 * n - x := by
      rw [linearDist_eq_sub_of_le hle]
      simp only [wrapBlockLeft, wrapBlockRight, hj, ↓reduceIte]
      have hdiff : 2 * (q.1.val + 1) * z + x = (2 * q.1.val * z + 0) + (2 * z + x) := by ring
      omega
    rw [circDist_def, hlin]
    omega
  · have hle : (wrapBlockLeft p z hpz q).val ≤ (wrapBlockRight p z x hbound q).val := by
      simp only [wrapBlockLeft, wrapBlockRight, hj, ↓reduceIte]
      omega
    have hlin : linearDist (wrapBlockLeft p z hpz q) (wrapBlockRight p z x hbound q) = x := by
      rw [linearDist_eq_sub_of_le hle]
      simp only [wrapBlockLeft, wrapBlockRight, hj, ↓reduceIte]
      omega
    rw [circDist_eq_linearDist_of_le (by omega), hlin]

private theorem mem_wrapBlock_left {n : ℕ} (p z : ℕ) (hz_pos : 0 < z)
    (hpz : 2 * p * z < 2 * n) (x : ℕ) (hbound : 2 * p * z + x < 2 * n)
    (v : Fin (2 * n)) (hv : v.val < 2 * p * z) :
    ∃ q : Fin p × Fin (2 * z),
      wrapBlockLeft p z hpz q = v ∨ wrapBlockRight p z x hbound q = v := by
  let i := v.val / (2 * z)
  let j := v.val % (2 * z)
  have hij : 2 * i * z + j = v.val := by
    calc
      2 * i * z + j = (2 * z) * (v.val / (2 * z)) + v.val % (2 * z) := by ring
      _ = v.val := Nat.div_add_mod v.val (2 * z)
  have hj_lt : j < 2 * z := Nat.mod_lt v.val (by omega)
  have hi_lt : i < p := by
    by_contra hge
    push Not at hge
    have hmul : p * (2 * z) ≤ i * (2 * z) := Nat.mul_le_mul_right (2 * z) hge
    have heq1 : 2 * p * z = p * (2 * z) := by ring
    have heq2 : 2 * i * z = i * (2 * z) := by ring
    omega
  refine ⟨(⟨i, hi_lt⟩, ⟨j, hj_lt⟩), Or.inl (Fin.ext ?_)⟩
  simp only [wrapBlockLeft]
  exact hij

private theorem mem_wrapBlock_right {n : ℕ} (p z : ℕ) (hz_pos : 0 < z)
    (hpz : 2 * p * z < 2 * n) (x : ℕ) (hbound : 2 * p * z + x < 2 * n)
    (v : Fin (2 * n)) (hlo : x + 1 ≤ v.val) (hhi : v.val < x + 1 + 2 * p * z) :
    ∃ q : Fin p × Fin (2 * z),
      wrapBlockLeft p z hpz q = v ∨ wrapBlockRight p z x hbound q = v := by
  let d := v.val - (x + 1)
  let i := d / (2 * z)
  let rem := d % (2 * z)
  have hd_eq : 2 * i * z + rem = d := by
    calc
      2 * i * z + rem = (2 * z) * (d / (2 * z)) + d % (2 * z) := by ring
      _ = d := Nat.div_add_mod d (2 * z)
  have hrem_lt : rem < 2 * z := Nat.mod_lt d (by omega)
  have hi_lt : i < p := by
    by_contra hge
    push Not at hge
    have hmul : p * (2 * z) ≤ i * (2 * z) := Nat.mul_le_mul_right (2 * z) hge
    have heq1 : 2 * p * z = p * (2 * z) := by ring
    have heq2 : 2 * i * z = i * (2 * z) := by ring
    have hd_lt : d < 2 * p * z := by omega
    omega
  by_cases hlast : rem + 1 = 2 * z
  · refine ⟨(⟨i, hi_lt⟩, ⟨0, by omega⟩), Or.inr (Fin.ext ?_)⟩
    simp only [wrapBlockRight, ↓reduceIte]
    have hstep : 2 * (i + 1) * z = 2 * i * z + 2 * z := by ring
    have hv_eq : x + 1 + d = v.val := by omega
    omega
  · refine ⟨(⟨i, hi_lt⟩, ⟨rem + 1, by omega⟩), Or.inr (Fin.ext ?_)⟩
    simp only [wrapBlockRight, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hv_eq : x + 1 + d = v.val := by omega
    omega

/-- Left endpoints of $C \cup D$ in Subcase III.B: $2 p z + j$ for $j < r$. -/
private def wrapTailLeft {n : ℕ} (p z r : ℕ) (hb : 2 * p * z + r < 2 * n) (j : Fin r) :
    Fin (2 * n) :=
  ⟨2 * p * z + j.val, by omega⟩

/-- Right endpoints of $C \cup D$ in Subcase III.B: $2(p + 1)z + x$ when $j = 0$ (matching $D$)
and $2 p z + x + j$ when $1 \le j < r$ (matching $C$). -/
private def wrapTailRight {n : ℕ} (p z x r : ℕ)
    (hD : 0 < r → 2 * (p + 1) * z + x < 2 * n)
    (hC : 2 * p * z + x + r ≤ 2 * n) (j : Fin r) : Fin (2 * n) :=
  ⟨if j.val = 0 then 2 * (p + 1) * z + x else 2 * p * z + x + j.val, by
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (by have := j.isLt; omega)
    have := hD hr_pos
    split_ifs <;> omega⟩

private theorem circDist_wrapTail {n : ℕ} (p z x r : ℕ) (hx_lt : x < n) (hz : z = n - x)
    (hb : 2 * p * z + r < 2 * n)
    (hD : 0 < r → 2 * (p + 1) * z + x < 2 * n)
    (hC : 2 * p * z + x + r ≤ 2 * n) (j : Fin r) :
    circDist (wrapTailLeft p z r hb j) (wrapTailRight p z x r hD hC j) = x := by
  by_cases hj : j.val = 0
  · have hle : (wrapTailLeft p z r hb j).val ≤ (wrapTailRight p z x r hD hC j).val := by
      simp only [wrapTailLeft, wrapTailRight, hj, ↓reduceIte]
      nlinarith
    have hlin : linearDist (wrapTailLeft p z r hb j) (wrapTailRight p z x r hD hC j) =
        2 * n - x := by
      rw [linearDist_eq_sub_of_le hle]
      simp only [wrapTailLeft, wrapTailRight, hj, ↓reduceIte]
      have hdiff : 2 * (p + 1) * z + x = (2 * p * z + 0) + (2 * z + x) := by ring
      omega
    rw [circDist_def, hlin]
    omega
  · have hle : (wrapTailLeft p z r hb j).val ≤ (wrapTailRight p z x r hD hC j).val := by
      simp only [wrapTailLeft, wrapTailRight, hj, ↓reduceIte]
      omega
    have hlin : linearDist (wrapTailLeft p z r hb j) (wrapTailRight p z x r hD hC j) = x := by
      rw [linearDist_eq_sub_of_le hle]
      simp only [wrapTailLeft, wrapTailRight, hj, ↓reduceIte]
      omega
    rw [circDist_eq_linearDist_of_le (by omega), hlin]

/-- Subcase III.B ($t \ge 2$ even, $s = 0$, and $2(n - x) \le x$): interlocked wrap-around
matchings $A, B, C, D$ totaling $b$ edges of length $x$, plus even-length intervals $H, I, J$
totaling $a$ unit edges. -/
private theorem exists_pm_one_odd_case_even_large {n x a : ℕ}
    (hx_odd : Odd x) (hx_lt : x < n) (ha_ge : n ≤ 2 * a) (ha_lt : a < n)
    (hb_lt : n - a < x) (hb_even : Even (n - a))
    (hk_pos : 2 * (n - x) ≤ x) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate a 1 + Multiset.replicate (n - a) x := by
  let b := n - a
  let z := n - x
  have hb_def : b = n - a := rfl
  have hz_def : z = n - x := rfl
  have hz_pos : 0 < z := by omega
  let p := b / (2 * z)
  let r := b % (2 * z)
  have hdiv : 2 * p * z + r = b := by
    calc
      2 * p * z + r = (2 * z) * (b / (2 * z)) + b % (2 * z) := by ring
      _ = b := Nat.div_add_mod b (2 * z)
  have hr_lt : r < 2 * z := Nat.mod_lt b (by omega)
  have hpz_assoc : 2 * p * z = 2 * (p * z) := Nat.mul_assoc 2 p z
  rcases hx_odd with ⟨kx, hkx⟩
  rcases hb_even with ⟨kb, hkb⟩
  have hkb_b : b = 2 * kb := by omega
  have hr_even : Even r := ⟨kb - p * z, by omega⟩
  rcases hr_even with ⟨kr, hkr⟩
  have hpz : 2 * p * z < 2 * n := by omega
  have hbound : 2 * p * z + x < 2 * n := by omega
  have hb_lt_2n : 2 * p * z + r < 2 * n := by omega
  have hC_bound : 2 * p * z + x + r ≤ 2 * n := by omega
  have h2p1_step : 2 * (p + 1) * z = 2 * p * z + 2 * z := by ring
  have hD_bound : 0 < r → 2 * (p + 1) * z + x < 2 * n := fun _ ↦ by omega
  by_cases hr0 : r = 0
  · let kH := (x + 1 - b) / 2
    let kI := z
    let kJ := (x - b - 1) / 2
    have hkH_eq : 2 * kH = x + 1 - b := by omega
    have hkI_eq : 2 * kI = 2 * z := rfl
    have hkJ_eq : 2 * kJ = x - b - 1 := by omega
    have hH : b + 2 * kH ≤ 2 * n := by omega
    have hI : (x + b + 1) + 2 * kI ≤ 2 * n := by omega
    have hJ : (2 * (p + 1) * z + x + 1) + 2 * kJ ≤ 2 * n := by omega
    refine exists_pm_of_two_families
      (Sum.elim (unitLeft b kH hH)
        (Sum.elim (unitLeft (x + b + 1) kI hI) (unitLeft (2 * (p + 1) * z + x + 1) kJ hJ)))
      (Sum.elim (unitRight b kH hH)
        (Sum.elim (unitRight (x + b + 1) kI hI) (unitRight (2 * (p + 1) * z + x + 1) kJ hJ)))
      (wrapBlockLeft p z hpz) (wrapBlockRight p z x hbound)
      ha_lt.le ?_ ?_ ?_ ?_ ?_
    · simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have : p * (2 * z) = 2 * p * z := by ring
      omega
    · rintro (q | q | q)
      · exact circDist_unitPair (by omega) _ _ hH q
      · exact circDist_unitPair (by omega) _ _ hI q
      · exact circDist_unitPair (by omega) _ _ hJ q
    · exact circDist_wrapBlock p z x hx_lt rfl hpz hbound
    · intro v
      have hv_lt := v.isLt
      by_cases h1 : v.val < b
      · exact Or.inr (mem_wrapBlock_left p z hz_pos hpz x hbound v (by omega))
      · by_cases h2 : v.val < x + 1
        · rcases mem_unitPair b kH hH v (by omega) (by omega) with ⟨q, hq | hq⟩
          · exact Or.inl ⟨.inl q, Or.inl hq⟩
          · exact Or.inl ⟨.inl q, Or.inr hq⟩
        · by_cases h3 : v.val < x + b + 1
          · exact Or.inr (mem_wrapBlock_right p z hz_pos hpz x hbound v (by omega) (by omega))
          · by_cases h4 : v.val < 2 * (p + 1) * z + x + 1
            · rcases mem_unitPair (x + b + 1) kI hI v (by omega) (by omega) with ⟨q, hq | hq⟩
              · exact Or.inl ⟨.inr (.inl q), Or.inl hq⟩
              · exact Or.inl ⟨.inr (.inl q), Or.inr hq⟩
            · rcases mem_unitPair (2 * (p + 1) * z + x + 1) kJ hJ v (by omega) (by omega) with
                ⟨q, hq | hq⟩
              · exact Or.inl ⟨.inr (.inr q), Or.inl hq⟩
              · exact Or.inl ⟨.inr (.inr q), Or.inr hq⟩
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    let kH := (x + 1 - b) / 2
    let kI := (2 * z - r) / 2
    let kJ := (x + r - b - 1) / 2
    have hkH_eq : 2 * kH = x + 1 - b := by omega
    have hkI_eq : 2 * kI = 2 * z - r := by omega
    have hkJ_eq : 2 * kJ = x + r - b - 1 := by omega
    have hH : b + 2 * kH ≤ 2 * n := by omega
    have hI : (x + b) + 2 * kI ≤ 2 * n := by omega
    have hJ : (2 * (p + 1) * z + x + 1) + 2 * kJ ≤ 2 * n := by omega
    refine exists_pm_of_two_families
      (Sum.elim (unitLeft b kH hH)
        (Sum.elim (unitLeft (x + b) kI hI) (unitLeft (2 * (p + 1) * z + x + 1) kJ hJ)))
      (Sum.elim (unitRight b kH hH)
        (Sum.elim (unitRight (x + b) kI hI) (unitRight (2 * (p + 1) * z + x + 1) kJ hJ)))
      (Sum.elim (wrapBlockLeft p z hpz) (wrapTailLeft p z r hb_lt_2n))
      (Sum.elim (wrapBlockRight p z x hbound) (wrapTailRight p z x r hD_bound hC_bound))
      ha_lt.le ?_ ?_ ?_ ?_ ?_
    · simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin]
      have : p * (2 * z) = 2 * p * z := by ring
      omega
    · rintro (q | q | q)
      · exact circDist_unitPair (by omega) _ _ hH q
      · exact circDist_unitPair (by omega) _ _ hI q
      · exact circDist_unitPair (by omega) _ _ hJ q
    · rintro (q | j)
      · exact circDist_wrapBlock p z x hx_lt rfl hpz hbound q
      · exact circDist_wrapTail p z x r hx_lt rfl hb_lt_2n hD_bound hC_bound j
    · intro v
      have hv_lt := v.isLt
      by_cases h1 : v.val < 2 * p * z
      · rcases mem_wrapBlock_left p z hz_pos hpz x hbound v h1 with ⟨q, hq | hq⟩
        · exact Or.inr ⟨.inl q, Or.inl hq⟩
        · exact Or.inr ⟨.inl q, Or.inr hq⟩
      · by_cases h2 : v.val < b
        · refine Or.inr ⟨.inr ⟨v.val - 2 * p * z, by omega⟩, Or.inl (Fin.ext ?_)⟩
          change 2 * p * z + (v.val - 2 * p * z) = v.val
          omega
        · by_cases h3 : v.val < x + 1
          · rcases mem_unitPair b kH hH v (by omega) (by omega) with ⟨q, hq | hq⟩
            · exact Or.inl ⟨.inl q, Or.inl hq⟩
            · exact Or.inl ⟨.inl q, Or.inr hq⟩
          · by_cases h4 : v.val < x + 1 + 2 * p * z
            · rcases mem_wrapBlock_right p z hz_pos hpz x hbound v (by omega) h4 with
                ⟨q, hq | hq⟩
              · exact Or.inr ⟨.inl q, Or.inl hq⟩
              · exact Or.inr ⟨.inl q, Or.inr hq⟩
            · by_cases h5 : v.val < x + b
              · refine Or.inr ⟨.inr ⟨v.val - (2 * p * z + x), by omega⟩, Or.inr (Fin.ext ?_)⟩
                change (if v.val - (2 * p * z + x) = 0 then 2 * (p + 1) * z + x
                  else 2 * p * z + x + (v.val - (2 * p * z + x))) = v.val
                split_ifs <;> omega
              · by_cases h6 : v.val < 2 * (p + 1) * z + x
                · rcases mem_unitPair (x + b) kI hI v (by omega) (by omega) with ⟨q, hq | hq⟩
                  · exact Or.inl ⟨.inr (.inl q), Or.inl hq⟩
                  · exact Or.inl ⟨.inr (.inl q), Or.inr hq⟩
                · by_cases h7 : v.val = 2 * (p + 1) * z + x
                  · refine Or.inr ⟨.inr ⟨0, hr_pos⟩, Or.inr (Fin.ext ?_)⟩
                    change 2 * (p + 1) * z + x = v.val
                    exact h7.symm
                  · rcases mem_unitPair (2 * (p + 1) * z + x + 1) kJ hJ v (by omega) (by omega)
                      with ⟨q, hq | hq⟩
                    · exact Or.inl ⟨.inr (.inr q), Or.inl hq⟩
                    · exact Or.inl ⟨.inr (.inr q), Or.inr hq⟩

/-- For any odd integer $x$ with $1 < x < n$ and any integer $a$ with $n / 2 \le a < n$
(expressed arithmetically on $\mathbb{N}$ as `n ≤ 2 * a`), the complete graph $K_{2n}$ admits a
perfect matching $F$ whose circular edge-length multiset is $\{1^a, x^{n-a}\}$. -/
theorem exists_perfectMatching_one_odd_of_half_le {n x a : ℕ}
    (hx_odd : Odd x) (hx_gt : 1 < x) (hx_lt : x < n) (ha_ge : n ≤ 2 * a) (ha_lt : a < n) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate a 1 + Multiset.replicate (n - a) x := by
  let b := n - a
  let s := b / x
  let t := b % x
  have hb_eq : n - a = s * x + t := by
    change b = (b / x) * x + b % x
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod b x).symm
  have ht_lt : t < x := Nat.mod_lt b (by omega)
  by_cases ht0 : t = 0
  · have hb0 : n - a = s * x := by rw [hb_eq, ht0, add_zero]
    exact exists_pm_one_odd_case_zero (by omega) hx_lt ha_ge ha_lt hb0
  · rcases Nat.even_or_odd t with ht_even | ht_odd
    · have ht_ge : 2 ≤ t := by
        rcases ht_even with ⟨k, hk⟩
        omega
      by_cases hsub : 0 < s ∨ x < 2 * (n - x)
      · exact exists_pm_one_odd_case_even_small hx_odd hx_gt hx_lt ha_ge ha_lt ht_ge ht_lt
          ht_even hb_eq hsub
      · push Not at hsub
        rcases hsub with ⟨hs_le, hk_pos⟩
        have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs_le
        have hb_t : n - a = t := by
          rw [hb_eq, hs0, zero_mul, zero_add]
        exact exists_pm_one_odd_case_even_large hx_odd hx_lt ha_ge ha_lt
          (hb_t ▸ ht_lt) (hb_t ▸ ht_even) hk_pos
    · exact exists_pm_one_odd_case_odd hx_odd hx_lt ha_ge ha_lt ht_lt ht_odd hb_eq

/-! #### Explicit Example on $K_{18}$ Realizing $\{1^5, 7^4\}$ -/

/-- Explicit perfect matching on $K_{18}$ ($n = 9, x = 7, a = 5$) constructed via Subcase III.B:
$A = \{\{0, 11\}\}$, $B = \{\{1, 8\}, \{2, 9\}, \{3, 10\}\}$, and unit pairs
$E = \{\{4, 5\}, \{6, 7\}, \{12, 13\}, \{14, 15\}, \{16, 17\}\}$. -/
def oddLargeExampleK18 : (SimpleGraph.completeGraph (Fin 18)).Subgraph :=
  subgraphOfDisjointPairs
    (![0, 1, 2, 3, 4, 6, 12, 14, 16] : Fin 9 → Fin 18)
    ![11, 8, 9, 10, 5, 7, 13, 15, 17]
    (by decide)

/-- Explicit edge set of `oddLargeExampleK18`. -/
theorem edgeSet_oddLargeExampleK18 :
    oddLargeExampleK18.edgeSet =
      {s(0, 11), s(1, 8), s(2, 9), s(3, 10), s(4, 5), s(6, 7), s(12, 13), s(14, 15),
        s(16, 17)} := by
  ext e
  simp only [oddLargeExampleK18, edgeSet_subgraphOfDisjointPairs, Set.mem_range,
    Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp [eq_comm]

/-- `oddLargeExampleK18` is a perfect matching of $K_{18}$. -/
theorem isPerfectMatching_oddLargeExampleK18 : oddLargeExampleK18.IsPerfectMatching :=
  isPerfectMatching_subgraphOfDisjointPairs (n := 9) _ _ _ rfl

/-- The circular edge-length multiset of `oddLargeExampleK18` is $\{1^5, 7^4\}$. -/
theorem edgeLengths_oddLargeExampleK18 :
    edgeLengths oddLargeExampleK18 = Multiset.replicate 5 1 + Multiset.replicate 4 7 := by
  rw [oddLargeExampleK18, edgeLengths_subgraphOfDisjointPairs]
  simp only [circDist_def, linearDist_def]
  decide

/-- Combined specification for the $K_{18}$ perfect matching realizing $\{1^5, 7^4\}$. -/
theorem oddLargeExampleK18_spec :
    oddLargeExampleK18.IsPerfectMatching ∧
      edgeLengths oddLargeExampleK18 = Multiset.replicate 5 1 + Multiset.replicate 4 7 :=
  ⟨isPerfectMatching_oddLargeExampleK18, edgeLengths_oddLargeExampleK18⟩

/-! ### 3. Coprime Length $x < n$ for All Unit Multiplicities -/

private theorem odd_of_coprime_two_mul {x n : ℕ} (hcop : Nat.Coprime x (2 * n)) : Odd x := by
  rw [← Nat.coprime_two_right]
  exact (Nat.coprime_mul_iff_right.mp hcop).1

private theorem exists_folded_inv {n x : ℕ} (hx_gt : 1 < x) (hx_lt : x < n)
    (hcop : Nat.Coprime x (2 * n)) :
    ∃ y' : ℕ, Odd y' ∧ 1 < y' ∧ y' < n ∧
      min ((x * y') % (2 * n)) (2 * n - (x * y') % (2 * n)) = 1 := by
  have hn_gt : 1 < 2 * n := by omega
  let yFin : Fin (2 * n) := (relabelUnitEquiv x hcop).symm ⟨1, hn_gt⟩
  let y : ℕ := yFin.val
  have hy_lt : y < 2 * n := yFin.isLt
  have hxy_mod : (x * y) % (2 * n) = 1 := by
    have happ := congrArg Fin.val ((relabelUnitEquiv x hcop).apply_symm_apply ⟨1, hn_gt⟩)
    rwa [val_relabelUnitEquiv] at happ
  have hy_cop : Nat.Coprime y (2 * n) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hdvd_xy : Nat.gcd y (2 * n) ∣ x * y := dvd_mul_of_dvd_right (Nat.gcd_dvd_left y (2 * n)) x
    have hdvd_2n : Nat.gcd y (2 * n) ∣ 2 * n := Nat.gcd_dvd_right y (2 * n)
    have hdvd_mod : Nat.gcd y (2 * n) ∣ (x * y) % (2 * n) :=
      (Nat.dvd_mod_iff hdvd_2n).mpr hdvd_xy
    rwa [hxy_mod] at hdvd_mod
  have hy_odd : Odd y := odd_of_coprime_two_mul hy_cop
  have hy_ne_one : y ≠ 1 := by
    intro hy1
    rw [hy1, mul_one, Nat.mod_eq_of_lt (by omega)] at hxy_mod
    omega
  have hy_ne_n : y ≠ n := by
    intro hyn
    rw [hyn] at hy_cop
    have hgcd : Nat.gcd n (2 * n) = n := Nat.gcd_eq_left ⟨2, mul_comm 2 n⟩
    have hn1 : n = 1 := hgcd.symm.trans hy_cop
    omega
  have hy_ne_last : y ≠ 2 * n - 1 := by
    intro hyl
    have hprod : x * (2 * n - 1) = (x - 1) * (2 * n) + (2 * n - x) := by
      have : 1 ≤ x := by omega
      have : x ≤ 2 * n := by omega
      zify [‹1 ≤ x›, ‹x ≤ 2 * n›, (show 1 ≤ 2 * n by omega)]
      ring
    rw [hyl, hprod, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)] at hxy_mod
    omega
  rcases min_choice y (2 * n - y) with hmin | hmin
  · refine ⟨y, hy_odd, ?_, ?_, ?_⟩
    · rcases hy_odd with ⟨k, hk⟩
      omega
    · omega
    · rw [hxy_mod]
      omega
  · refine ⟨2 * n - y, ?_, ?_, ?_, ?_⟩
    · rcases hy_odd with ⟨k, hk⟩
      exact ⟨n - k - 1, by omega⟩
    · omega
    · rcases hy_odd with ⟨k, hk⟩
      omega
    · let q := x * y / (2 * n)
      have hq : x * y = q * (2 * n) + 1 := by
        calc
          x * y = (2 * n) * (x * y / (2 * n)) + (x * y) % (2 * n) := (Nat.div_add_mod _ _).symm
          _ = q * (2 * n) + 1 := by rw [hxy_mod]; ring
      have hq_lt : q < x := by
        have hlt : x * y < x * (2 * n) := Nat.mul_lt_mul_of_pos_left hy_lt (by omega)
        by_contra hge
        push Not at hge
        have : x * (2 * n) ≤ q * (2 * n) := Nat.mul_le_mul_right (2 * n) hge
        omega
      have hprod : x * (2 * n - y) = (x - (q + 1)) * (2 * n) + (2 * n - 1) := by
        have hy_le : y ≤ 2 * n := hy_lt.le
        have hq_le : q + 1 ≤ x := hq_lt
        zify [hy_le, hq_le, (show 1 ≤ 2 * n by omega)]
        have hqz : (x : ℤ) * (y : ℤ) = (q : ℤ) * (2 * (n : ℤ)) + 1 := by exact_mod_cast hq
        linarith
      have hmod : (x * (2 * n - y)) % (2 * n) = 2 * n - 1 := by
        rw [hprod, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega

/-- Whenever $1 < x < n$, $\gcd(x, 2n) = 1$, and $1 \le a < n$, the complete graph $K_{2n}$
contains a perfect matching $F$ whose circular edge-length multiset is $\{1^a, x^{n-a}\}$. -/
theorem exists_perfectMatching_one_coprime {n x a : ℕ}
    (hx_gt : 1 < x) (hx_lt : x < n) (hcop : Nat.Coprime x (2 * n))
    (ha_ge : 1 ≤ a) (ha_lt : a < n) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate a 1 + Multiset.replicate (n - a) x := by
  have hx_odd : Odd x := odd_of_coprime_two_mul hcop
  by_cases ha_half : n ≤ 2 * a
  · exact exists_perfectMatching_one_odd_of_half_le hx_odd hx_gt hx_lt ha_half ha_lt
  · rcases exists_folded_inv hx_gt hx_lt hcop with ⟨y', hy'_odd, hy'_gt, hy'_lt, hy'_mul⟩
    have ha'_ge : n ≤ 2 * (n - a) := by omega
    have ha'_lt : n - a < n := by omega
    rcases exists_perfectMatching_one_odd_of_half_le hy'_odd hy'_gt hy'_lt ha'_ge ha'_lt with
      ⟨F', hF'_pm, hF'_len⟩
    refine ⟨relabelUnit x hcop F', (isPerfectMatching_relabelUnit x hcop).mpr hF'_pm, ?_⟩
    have hsub : n - (n - a) = a := by omega
    rw [edgeLengths_relabelUnit, hF'_len, hsub, Multiset.map_add, Multiset.map_replicate,
      Multiset.map_replicate, hy'_mul]
    have hx_mod : min ((x * 1) % (2 * n)) (2 * n - (x * 1) % (2 * n)) = x := by
      rw [mul_one, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hx_mod, add_comm]

/-! ### 4. Antipodal Length $n$ with Even Unit Multiplicity -/

/-- For any $n, a \in \mathbb{N}$ with $a$ even and $a \le n$, the complete graph $K_{2n}$ admits
a perfect matching $F$ with circular edge-length multiset $\{1^a, n^{n-a}\}$. -/
theorem exists_perfectMatching_one_halfOrder_of_even {n a : ℕ}
    (ha_even : Even a) (ha_le : a ≤ n) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate a 1 + Multiset.replicate (n - a) n := by
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨⊥, ⟨fun x hx ↦ hx.elim, fun x ↦ x.elim0⟩, by simp⟩
    · have hA : 0 + n + n ≤ 2 * n := by omega
      refine exists_pm_of_two_families
        Fin.elim0 Fin.elim0
        (shiftLeft 0 n n hA) (shiftRight 0 n n hA)
        (Nat.zero_le n) (Fintype.card_fin 0) (by simp)
        (fun i ↦ i.elim0) (circDist_shiftPair 0 n n le_rfl hA) ?_
      intro v
      have hv_lt := v.isLt
      by_cases hv : v.val < n
      · exact Or.inr (mem_shiftLeft 0 n n hA v (Nat.zero_le _) (by omega))
      · exact Or.inr (mem_shiftRight 0 n n hA v (by omega) (by omega))
  · rcases ha_even with ⟨k, rfl⟩
    have hk_pos : 1 ≤ k := by omega
    have hn_ge : 2 ≤ n := by omega
    have hA : 0 + n + (n - (k + k)) ≤ 2 * n := by omega
    have hH : (n - (k + k)) + 2 * k ≤ 2 * n := by omega
    have hI : (2 * n - (k + k)) + 2 * k ≤ 2 * n := by omega
    refine exists_pm_of_two_families
      (Sum.elim (unitLeft (n - (k + k)) k hH) (unitLeft (2 * n - (k + k)) k hI))
      (Sum.elim (unitRight (n - (k + k)) k hH) (unitRight (2 * n - (k + k)) k hI))
      (shiftLeft 0 n (n - (k + k)) hA) (shiftRight 0 n (n - (k + k)) hA)
      ha_le ?_ (Fintype.card_fin _) ?_ (circDist_shiftPair 0 n (n - (k + k)) le_rfl hA) ?_
    · simp only [Fintype.card_sum, Fintype.card_fin]
    · rintro (r | r)
      · exact circDist_unitPair (by omega) _ _ hH r
      · exact circDist_unitPair (by omega) _ _ hI r
    · intro v
      have hv_lt := v.isLt
      by_cases h1 : v.val < n - (k + k)
      · exact Or.inr (mem_shiftLeft 0 n (n - (k + k)) hA v (Nat.zero_le _) (by omega))
      · by_cases h2 : v.val < n
        · rcases mem_unitPair (n - (k + k)) k hH v (by omega) (by omega) with ⟨r, hr | hr⟩
          · exact Or.inl ⟨.inl r, Or.inl hr⟩
          · exact Or.inl ⟨.inl r, Or.inr hr⟩
        · by_cases h3 : v.val < 2 * n - (k + k)
          · exact Or.inr (mem_shiftRight 0 n (n - (k + k)) hA v (by omega) (by omega))
          · rcases mem_unitPair (2 * n - (k + k)) k hI v (by omega) (by omega) with ⟨r, hr | hr⟩
            · exact Or.inl ⟨.inr r, Or.inl hr⟩
            · exact Or.inl ⟨.inr r, Or.inr hr⟩

/-- For odd $n$ and even $a$ with $2 \le a < n$, the complete graph $K_{2n}$ contains a perfect
matching $F$ whose circular edge-length multiset is $\{1^a, n^{n-a}\}$, constructed from the
antipodal pairs $A = \{\{j, n + j\} : j \in [0, n - a - 1]\}$ together with the unit-step matchings
on $H = [n - a, n - 1]$ and $I = [2n - a, 2n - 1]$. -/
theorem exists_perfectMatching_one_halfOrder {n a : ℕ}
    (hn_odd : Odd n) (ha_even : Even a) (ha_ge : 2 ≤ a) (ha_lt : a < n) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate a 1 + Multiset.replicate (n - a) n := by
  rcases hn_odd with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by omega
  have hn_pos : 1 ≤ n := le_trans hm_pos (by omega)
  rcases ha_even with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by omega
  have hA : 0 + n + (n - a) ≤ 2 * n := by omega
  have hH : (n - a) + 2 * k ≤ 2 * n := by omega
  have hI : (2 * n - a) + 2 * k ≤ 2 * n := by omega
  refine exists_pm_of_two_families
    (Sum.elim (unitLeft (n - a) k hH) (unitLeft (2 * n - a) k hI))
    (Sum.elim (unitRight (n - a) k hH) (unitRight (2 * n - a) k hI))
    (shiftLeft 0 n (n - a) hA) (shiftRight 0 n (n - a) hA)
    ha_lt.le ?_ (Fintype.card_fin _) ?_ (circDist_shiftPair 0 n (n - a) le_rfl hA) ?_
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · rintro (r | r)
    · exact circDist_unitPair hn_pos _ _ hH r
    · exact circDist_unitPair hn_pos _ _ hI r
  · intro v
    have hv_lt := v.isLt
    by_cases h1 : v.val < n - a
    · exact Or.inr (mem_shiftLeft 0 n (n - a) hA v (Nat.zero_le _) (by omega))
    · by_cases h2 : v.val < n
      · rcases mem_unitPair (n - a) k hH v (by omega) (by omega) with ⟨r, hr | hr⟩
        · exact Or.inl ⟨.inl r, Or.inl hr⟩
        · exact Or.inl ⟨.inl r, Or.inr hr⟩
      · by_cases h3 : v.val < 2 * n - a
        · exact Or.inr (mem_shiftRight 0 n (n - a) hA v (by omega) (by omega))
        · rcases mem_unitPair (2 * n - a) k hI v (by omega) (by omega) with ⟨r, hr | hr⟩
          · exact Or.inl ⟨.inr r, Or.inl hr⟩
          · exact Or.inl ⟨.inr r, Or.inr hr⟩

/-! ### 5. Signed Modular Sum Necessary Condition for Odd Edge Lengths -/

private theorem equiv_of_multiset_map_eq {α β : Type*} [Fintype α] [Fintype β]
    {f : α → ℕ} {g : β → ℕ}
    (hmap : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ φ : β ≃ α, ∀ b, f (φ b) = g b := by
  classical
  have hcard : ∀ c : ℕ, Fintype.card {b : β // g b = c} = Fintype.card {a : α // f a = c} := by
    intro c
    have hc := congrArg (Multiset.count c) hmap
    rw [Multiset.count_map, Multiset.count_map] at hc
    have ha : ((Finset.univ : Finset α).val.filter (fun a ↦ c = f a)).card =
        Fintype.card {a : α // f a = c} := by
      rw [Fintype.card_subtype]
      simp only [Finset.card_def, Finset.filter_val]
      congr 2
      ext a
      exact eq_comm
    have hb : ((Finset.univ : Finset β).val.filter (fun b ↦ c = g b)).card =
        Fintype.card {b : β // g b = c} := by
      rw [Fintype.card_subtype]
      simp only [Finset.card_def, Finset.filter_val]
      congr 2
      ext b
      exact eq_comm
    omega
  let e : ∀ c : ℕ, {b : β // g b = c} ≃ {a : α // f a = c} :=
    fun c ↦ Fintype.equivOfCardEq (hcard c)
  refine ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f)), fun b ↦ ?_⟩
  exact (e (g b) ⟨b, rfl⟩).prop

private def oddVertexEmb (n : ℕ) (k : Fin n) : Fin (2 * n) :=
  ⟨2 * k.val + 1, by omega⟩

private def evenVertexEmb (n : ℕ) (k : Fin n) : Fin (2 * n) :=
  ⟨2 * k.val, by omega⟩

private theorem injective_oddVertexEmb (n : ℕ) : Function.Injective (oddVertexEmb n) := by
  intro i j h
  have hval : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

private theorem injective_evenVertexEmb (n : ℕ) : Function.Injective (evenVertexEmb n) := by
  intro i j h
  have hval : 2 * i.val = 2 * j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

private theorem sum_odd_sub_even_endpoints {n : ℕ} {u w : Fin n → Fin (2 * n)}
    (hu_inj : Function.Injective u) (hw_inj : Function.Injective w)
    (hu_odd : ∀ i, Odd (u i).val) (hw_not_odd : ∀ i, ¬ Odd (w i).val) :
    ∑ i : Fin n, (((u i).val : ℤ) - ((w i).val : ℤ)) = (n : ℤ) := by
  classical
  have hu_img : Finset.univ.image u = Finset.univ.image (oddVertexEmb n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      rcases hu_odd i with ⟨k, hk⟩
      have hk_lt : k < n := by have := (u i).isLt; omega
      exact Finset.mem_image.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _,
        Fin.ext (by simp [oddVertexEmb, hk])⟩
    · rw [Finset.card_image_of_injective _ hu_inj,
        Finset.card_image_of_injective _ (injective_oddVertexEmb n)]
  have hw_img : Finset.univ.image w = Finset.univ.image (evenVertexEmb n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      have heven : Even (w i).val := Nat.not_odd_iff_even.mp (hw_not_odd i)
      rcases heven with ⟨k, hk⟩
      have hk_lt : k < n := by have := (w i).isLt; omega
      exact Finset.mem_image.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _,
        Fin.ext (by simp only [evenVertexEmb]; omega)⟩
    · rw [Finset.card_image_of_injective _ hw_inj,
        Finset.card_image_of_injective _ (injective_evenVertexEmb n)]
  have hsum_u : ∑ i : Fin n, ((u i).val : ℤ) = ∑ k : Fin n, (2 * (k.val : ℤ) + 1) := by
    calc
      ∑ i : Fin n, ((u i).val : ℤ)
        = ∑ v ∈ Finset.univ.image u, (v.val : ℤ) :=
            (Finset.sum_image (f := fun v : Fin (2 * n) ↦ (v.val : ℤ))
              fun _ _ _ _ h ↦ hu_inj h).symm
      _ = ∑ v ∈ Finset.univ.image (oddVertexEmb n), (v.val : ℤ) := by rw [hu_img]
      _ = ∑ k : Fin n, ((oddVertexEmb n k).val : ℤ) :=
            Finset.sum_image (f := fun v : Fin (2 * n) ↦ (v.val : ℤ))
              fun _ _ _ _ h ↦ injective_oddVertexEmb n h
      _ = ∑ k : Fin n, (2 * (k.val : ℤ) + 1) := by simp [oddVertexEmb]
  have hsum_w : ∑ i : Fin n, ((w i).val : ℤ) = ∑ k : Fin n, (2 * (k.val : ℤ)) := by
    calc
      ∑ i : Fin n, ((w i).val : ℤ)
        = ∑ v ∈ Finset.univ.image w, (v.val : ℤ) :=
            (Finset.sum_image (f := fun v : Fin (2 * n) ↦ (v.val : ℤ))
              fun _ _ _ _ h ↦ hw_inj h).symm
      _ = ∑ v ∈ Finset.univ.image (evenVertexEmb n), (v.val : ℤ) := by rw [hw_img]
      _ = ∑ k : Fin n, ((evenVertexEmb n k).val : ℤ) :=
            Finset.sum_image (f := fun v : Fin (2 * n) ↦ (v.val : ℤ))
              fun _ _ _ _ h ↦ injective_evenVertexEmb n h
      _ = ∑ k : Fin n, (2 * (k.val : ℤ)) := by simp [evenVertexEmb]
  rw [Finset.sum_sub_distrib, hsum_u, hsum_w, ← Finset.sum_sub_distrib]
  simp

/-- Let $x : \mathrm{Fin}\, n \to \mathbb{N}$ be a list of $n$ odd positive integers not exceeding
$n$. If $K_{2n}$ contains a perfect matching $F$ whose circular edge-length multiset equals the
multiset of values of $x$, then there exist signs $\varepsilon_i \in \{1, -1\}$ such that
$\sum_{i=0}^{n-1} \varepsilon_i x_i \equiv n \pmod{2n}$. -/
theorem exists_signed_sum_modEq_of_odd_edgeLengths {n : ℕ} {x : Fin n → ℕ}
    (hx_odd : ∀ i, Odd (x i)) (hx_bounds : ∀ i, 1 ≤ x i ∧ x i ≤ n)
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph}
    (hF : F.IsPerfectMatching)
    (hlen : edgeLengths F = (Finset.univ : Finset (Fin n)).val.map x) :
    ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∑ i : Fin n, ε i * (x i : ℤ)) ≡ (n : ℤ) [ZMOD (2 * n : ℤ)] := by
  classical
  let E : Finset (Sym2 (Fin (2 * n))) := (Set.toFinite F.edgeSet).toFinset
  have hE_map : (Finset.univ : Finset E).val.map (fun e ↦ edgeLength e.val) =
      (Finset.univ : Finset (Fin n)).val.map x := by
    have huniv : (Finset.univ : Finset E).val.map Subtype.val = E.val := by
      rw [Finset.univ_eq_attach]
      exact Multiset.attach_map_val E.val
    change (Finset.univ : Finset E).val.map (edgeLength ∘ Subtype.val) = _
    rw [← Multiset.map_map, huniv]
    exact (edgeLengths_def F).symm.trans hlen
  rcases equiv_of_multiset_map_eq hE_map with ⟨φ, hφ⟩
  have hex_endpts : ∀ i : Fin n, ∃ p : Fin (2 * n) × Fin (2 * n),
      (φ i).val = s(p.1, p.2) ∧ Odd p.1.val ∧ ¬ Odd p.2.val := by
    intro i
    suffices ∀ e : Sym2 (Fin (2 * n)), edgeLength e = x i →
        ∃ p : Fin (2 * n) × Fin (2 * n), e = s(p.1, p.2) ∧ Odd p.1.val ∧ ¬ Odd p.2.val from
      this (φ i).val (hφ i)
    intro e hlen_i
    induction e using Sym2.ind with
    | _ a b =>
      rw [edgeLength_mk] at hlen_i
      have hpar := (odd_circDist_iff ⟨n, two_mul n⟩ a b).mp (hlen_i ▸ hx_odd i)
      by_cases ha : Odd a.val
      · exact ⟨(a, b), rfl, ha, hpar.mp ha⟩
      · have hb : Odd b.val := by
          by_contra hnb
          exact ha (hpar.mpr hnb)
        exact ⟨(b, a), Sym2.eq_swap, hb, ha⟩
  let u : Fin n → Fin (2 * n) := fun i ↦ (Classical.choose (hex_endpts i)).1
  let w : Fin n → Fin (2 * n) := fun i ↦ (Classical.choose (hex_endpts i)).2
  have hpair : ∀ i, (φ i).val = s(u i, w i) := fun i ↦ (Classical.choose_spec (hex_endpts i)).1
  have hu_odd : ∀ i, Odd (u i).val := fun i ↦ (Classical.choose_spec (hex_endpts i)).2.1
  have hw_not_odd : ∀ i, ¬ Odd (w i).val := fun i ↦ (Classical.choose_spec (hex_endpts i)).2.2
  have hadj : ∀ i, F.Adj (u i) (w i) := by
    intro i
    have hmem : (φ i).val ∈ F.edgeSet := (Set.Finite.mem_toFinset _).mp (φ i).prop
    rwa [hpair i] at hmem
  have hu_inj : Function.Injective u := by
    intro i j hij
    rcases hF.1 (hadj i).fst_mem with ⟨v, _, hv_uniq⟩
    have hw_eq : w i = w j :=
      (hv_uniq (w i) (hadj i)).trans (hv_uniq (w j) (hij ▸ hadj j)).symm
    have hval_eq : (φ i).val = (φ j).val := by rw [hpair i, hpair j, hij, hw_eq]
    exact φ.injective (Subtype.ext hval_eq)
  have hw_inj : Function.Injective w := by
    intro i j hij
    rcases hF.1 (hadj i).snd_mem with ⟨v, _, hv_uniq⟩
    have hu_eq : u i = u j :=
      (hv_uniq (u i) (hadj i).symm).trans (hv_uniq (u j) (hij ▸ (hadj j).symm)).symm
    have hval_eq : (φ i).val = (φ j).val := by rw [hpair i, hpair j, hu_eq, hij]
    exact φ.injective (Subtype.ext hval_eq)
  have hdist : ∀ i, circDist (u i) (w i) = x i := by
    intro i
    have := hφ i
    rwa [hpair i, edgeLength_mk] at this
  have hsign : ∀ i : Fin n, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ((s * (x i : ℤ) : ℤ) : ZMod (2 * n)) =
        ((((u i).val : ℤ) - ((w i).val : ℤ) : ℤ) : ZMod (2 * n)) := by
    intro i
    have hx_le : x i ≤ (2 * n) / 2 := by
      have := (hx_bounds i).2
      omega
    rcases (circDist_eq_iff_zmod_sub (u i) (w i) hx_le).mp (hdist i) with hpos | hneg
    · refine ⟨1, Or.inl rfl, ?_⟩
      push_cast
      rw [one_mul, hpos]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      push_cast
      rw [neg_one_mul, ← hneg]
      ring
  let ε : Fin n → ℤ := fun i ↦ Classical.choose (hsign i)
  refine ⟨ε, fun i ↦ (Classical.choose_spec (hsign i)).1, ?_⟩
  have hmod_cast : (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) := by push_cast; rfl
  rw [hmod_cast, ← ZMod.intCast_eq_intCast_iff]
  calc
    ((∑ i : Fin n, ε i * (x i : ℤ) : ℤ) : ZMod (2 * n))
      = ∑ i : Fin n, ((ε i * (x i : ℤ) : ℤ) : ZMod (2 * n)) := by push_cast; rfl
    _ = ∑ i : Fin n, ((((u i).val : ℤ) - ((w i).val : ℤ) : ℤ) : ZMod (2 * n)) :=
          Finset.sum_congr rfl fun i _ ↦ (Classical.choose_spec (hsign i)).2
    _ = ((∑ i : Fin n, (((u i).val : ℤ) - ((w i).val : ℤ)) : ℤ) : ZMod (2 * n)) := by
          push_cast; rfl
    _ = ((n : ℤ) : ZMod (2 * n)) := by
          rw [sum_odd_sub_even_endpoints hu_inj hw_inj hu_odd hw_not_odd]

/-- Multiset formulation of the signed modular sum obstruction: if $L$ is a multiset of $n$ odd
integers in $[1, n]$ realized as `edgeLengths F` for a perfect matching $F$ of $K_{2n}$, then $L$
admits an indexing $x : \mathrm{Fin}\, n \to \mathbb{N}$ and signs $\varepsilon_i \in \{1, -1\}$
satisfying $\sum_{i=0}^{n-1} \varepsilon_i x_i \equiv n \pmod{2n}$. -/
theorem exists_signed_sum_modEq_of_odd_multiset {n : ℕ} {L : Multiset ℕ}
    (hcard : L.card = n) (hodd : ∀ d ∈ L, Odd d) (hbounds : ∀ d ∈ L, 1 ≤ d ∧ d ≤ n)
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph}
    (hF : F.IsPerfectMatching) (hlen : edgeLengths F = L) :
    ∃ (x : Fin n → ℕ) (ε : Fin n → ℤ),
      (Finset.univ : Finset (Fin n)).val.map x = L ∧
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∑ i : Fin n, ε i * (x i : ℤ)) ≡ (n : ℤ) [ZMOD (2 * n : ℤ)] := by
  let l : List ℕ := L.toList
  have hlen_l : l.length = n := by
    simpa [l] using hcard
  let x : Fin n → ℕ := fun i ↦ l[i.val]'(by omega)
  have hx_map : (Finset.univ : Finset (Fin n)).val.map x = L := by
    have hlist : ((List.finRange l.length).map fun j : Fin l.length ↦ l[j.val]) = l :=
      List.map_getElem_finRange l
    calc
      (Finset.univ : Finset (Fin n)).val.map x
        = (((List.finRange l.length).map (finCongr hlen_l) : List (Fin n)) : Multiset (Fin n)).map
            x := by
              congr 1
              apply Multiset.eq_of_le_of_card_le
              · rw [Multiset.le_iff_subset (Finset.univ : Finset (Fin n)).nodup]
                intro i _
                rw [Multiset.mem_coe, List.mem_map]
                exact ⟨(finCongr hlen_l).symm i, List.mem_finRange _, by simp⟩
              · simp [hlen_l]
      _ = (((List.finRange l.length).map fun j : Fin l.length ↦ l[j.val] : List ℕ) :
            Multiset ℕ) := by
              rw [Multiset.map_coe, List.map_map]
              rfl
      _ = (l : Multiset ℕ) := by rw [hlist]
      _ = L := Multiset.coe_toList L
  have hx_mem : ∀ i : Fin n, x i ∈ L := by
    intro i
    rw [← hx_map]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rcases exists_signed_sum_modEq_of_odd_edgeLengths
      (fun i ↦ hodd (x i) (hx_mem i))
      (fun i ↦ hbounds (x i) (hx_mem i))
      hF (hlen.trans hx_map.symm) with ⟨ε, hε_sign, hε_mod⟩
  exact ⟨x, ε, hx_map, hε_sign, hε_mod⟩

/-- Two-length specialization of the signed modular sum obstruction: if a perfect matching $F$ of
$K_{2n}$ ($a \le n$) has circular edge-length multiset $\{y^a, x^{n-a}\}$ with $x, y$ odd in
$[1, n]$, then there exist $\pm 1$-valued vectors $\varepsilon_1 : \mathrm{Fin}\, a \to \mathbb{Z}$
and $\varepsilon_2 : \mathrm{Fin}\, (n - a) \to \mathbb{Z}$ such that
$y \sum_i \varepsilon_{1,i} + x \sum_j \varepsilon_{2,j} \equiv n \pmod{2n}$. -/
theorem exists_signed_sum_modEq_of_odd_two_lengths {n x y a : ℕ}
    (hx_odd : Odd x) (hy_odd : Odd y)
    (hx_bounds : 1 ≤ x ∧ x ≤ n) (hy_bounds : 1 ≤ y ∧ y ≤ n) (ha_le : a ≤ n)
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph}
    (hF : F.IsPerfectMatching)
    (hlen : edgeLengths F = Multiset.replicate a y + Multiset.replicate (n - a) x) :
    ∃ (ε₁ : Fin a → ℤ) (ε₂ : Fin (n - a) → ℤ),
      (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) ∧
      (∀ j, ε₂ j = 1 ∨ ε₂ j = -1) ∧
      (y : ℤ) * (∑ i : Fin a, ε₁ i) + (x : ℤ) * (∑ j : Fin (n - a), ε₂ j) ≡
        (n : ℤ) [ZMOD (2 * n : ℤ)] := by
  let seq : Fin n → ℕ := fun k ↦ if k.val < a then y else x
  have hseq_odd : ∀ k, Odd (seq k) := by
    intro k
    dsimp [seq]
    split_ifs <;> assumption
  have hseq_bounds : ∀ k, 1 ≤ seq k ∧ seq k ≤ n := by
    intro k
    dsimp [seq]
    split_ifs <;> assumption
  let splitEquiv : Fin a ⊕ Fin (n - a) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega))
  have hmap : (Finset.univ : Finset (Fin n)).val.map seq =
      Multiset.replicate a y + Multiset.replicate (n - a) x := by
    have huniv : (Finset.univ : Finset (Fin n)).val =
        (Finset.univ : Finset (Fin a ⊕ Fin (n - a))).val.map splitEquiv := by
      have hfin : (Finset.univ : Finset (Fin n)) =
          (Finset.univ : Finset (Fin a ⊕ Fin (n - a))).map splitEquiv.toEmbedding := by
        ext k
        simp
      rw [hfin, Finset.map_val]
      rfl
    rw [huniv, Multiset.map_map, multiset_map_sumElim]
    have hleft : ∀ i : Fin a, ((seq ∘ splitEquiv) ∘ Sum.inl) i = y := by
      intro i
      simp [seq, splitEquiv]
    have hright : ∀ j : Fin (n - a), ((seq ∘ splitEquiv) ∘ Sum.inr) j = x := by
      intro j
      simp [seq, splitEquiv]
    rw [multiset_map_const_univ hleft, multiset_map_const_univ hright,
      Fintype.card_fin, Fintype.card_fin]
  rcases exists_signed_sum_modEq_of_odd_edgeLengths hseq_odd hseq_bounds hF (hlen.trans hmap.symm)
    with ⟨ε, hε_sign, hε_mod⟩
  let ε₁ : Fin a → ℤ := fun i ↦ ε (splitEquiv (.inl i))
  let ε₂ : Fin (n - a) → ℤ := fun j ↦ ε (splitEquiv (.inr j))
  refine ⟨ε₁, ε₂, fun i ↦ hε_sign _, fun j ↦ hε_sign _, ?_⟩
  have hsum_eq :
      (y : ℤ) * (∑ i : Fin a, ε₁ i) + (x : ℤ) * (∑ j : Fin (n - a), ε₂ j) =
        ∑ k : Fin n, ε k * (seq k : ℤ) := by
    rw [← Equiv.sum_comp splitEquiv (fun k ↦ ε k * (seq k : ℤ)), Fintype.sum_sum_type]
    have hl : (∑ i : Fin a, ε (splitEquiv (.inl i)) * (seq (splitEquiv (.inl i)) : ℤ)) =
        (y : ℤ) * ∑ i : Fin a, ε₁ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [seq, splitEquiv, ε₁, mul_comm]
    have hr : (∑ j : Fin (n - a), ε (splitEquiv (.inr j)) * (seq (splitEquiv (.inr j)) : ℤ)) =
        (x : ℤ) * ∑ j : Fin (n - a), ε₂ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [seq, splitEquiv, ε₂, mul_comm]
    rw [hl, hr]
  rwa [hsum_eq]

/-- Sharpness witness for the lower bound $n \le 2a$ when $\gcd(x, 2n) > 1$: on $K_{12}$ ($n = 6$,
$x = 3$, $a = 1$, where $\gcd(3, 12) = 3 > 1$ and $2a = 2 < 6$), no perfect matching realizes the
circular edge-length multiset $\{1^1, 3^5\}$. -/
theorem not_exists_perfectMatching_K12_one_three_five :
    ¬ ∃ F : (SimpleGraph.completeGraph (Fin 12)).Subgraph,
        F.IsPerfectMatching ∧
          edgeLengths F = Multiset.replicate 1 1 + Multiset.replicate 5 3 := by
  rintro ⟨F, hF, hlen⟩
  have hF' : (F : (SimpleGraph.completeGraph (Fin (2 * 6))).Subgraph).IsPerfectMatching := hF
  rcases exists_signed_sum_modEq_of_odd_two_lengths (n := 6) (x := 3) (y := 1) (a := 1)
      ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) hF' hlen with
    ⟨ε₁, ε₂, hε₁, _, hmod⟩
  have hsum1 : ∑ i : Fin 1, ε₁ i = ε₁ 0 := Fin.sum_univ_one ε₁
  rw [hsum1, Nat.cast_one, one_mul] at hmod
  have hdvd : (12 : ℤ) ∣ (6 : ℤ) - (ε₁ 0 + 3 * ∑ j : Fin 5, ε₂ j) :=
    Int.modEq_iff_dvd.mp hmod
  have hdvd3 : (3 : ℤ) ∣ (6 : ℤ) - (ε₁ 0 + 3 * ∑ j : Fin 5, ε₂ j) :=
     dvd_trans ⟨4, by norm_num⟩ hdvd
  rcases hdvd3 with ⟨k, hk⟩
  rcases hε₁ 0 with h1 | hm1 <;> omega

end Papers.arxiv_2308_16553
