module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, "Sum-free sets in
   $Z_5^n$", arXiv:2301.06750 (v2), https://arxiv.org/abs/2301.06750v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06750.Defs

import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
# Sharpness Construction in `Z_5^n` (`Example \ref{x:Ex1}`)

This module formalizes Example 1 from Section 1 of Vsevolod F. Lev,
*Sum-free sets in $\Z_5^n$* (`arXiv:2301.06750v2`), showing that the cardinality hypothesis
$|A| > \frac{3}{2} \cdot 5^{n-1}$ of `Theorem \ref{t:main}` cannot be relaxed to
$|A| > 5^{n-1}$ for $n \ge 3$.

Given an integer `n ≥ 3` (with sum-freeness and cardinality holding for all `n ≥ 1`), an
index-`5` subgroup `H < Fin n → ZMod 5`, an element `e ∉ H`, and a subset `S ⊆ H` satisfying
`Disjoint S (-S)` and `S ∪ (-S) = H \ {0}`, the set
- `example1Set`: the construction
  `(e +ᵥ S) ∪ {(2 : ZMod 5) • e, -(2 : ZMod 5) • e} ∪ ((-e) +ᵥ (-S))`.

## Main results

- `example1Set_def`, `mem_example1Set_iff`: unfolding and membership characterizations of
  `example1Set`.
- `isSumFree_example1Set`: `example1Set e S` is sum-free.
- `ncard_example1Set`, `five_pow_lt_ncard_example1Set`:
  `(example1Set e S).ncard = 5 ^ (n - 1) + 1` and `5 ^ (n - 1) < (example1Set e S).ncard`.
- `not_subset_two_cosets_example1Set`: `example1Set e S` is not contained in two cosets of any
  proper subgroup `F < Fin n → ZMod 5` when `3 ≤ n`.
- `exists_nonvacuous_example1`, `exists_nonvacuous_example1_rank_three`: unconditional existence
  witnesses for all `3 ≤ n` and specifically `n = 3`.

## Source correspondence

Compiled `main.tex` (`arXiv:2301.06750v2`), Section 1, lines 164–182
(`Example 1`, ).
-/

public section

namespace Papers.arxiv_2301_06750

open Finset
open scoped Pointwise

/-! ### 1. Definition and coset-decomposition helpers -/

/-- For an element `e : Fin n → ZMod 5` and a subset `S : Set (Fin n → ZMod 5)`,
`example1Set e S` is the set `(e + S) ∪ {2e, -2e} ∪ (-e - S)` from Example 1. -/
def example1Set {n : ℕ} (e : Fin n → ZMod 5) (S : Set (Fin n → ZMod 5)) :
    Set (Fin n → ZMod 5) :=
  (e +ᵥ S) ∪ {(2 : ZMod 5) • e, -(2 : ZMod 5) • e} ∪ ((-e) +ᵥ (-S))

/-- Definitional unfolding of `example1Set`. -/
theorem example1Set_def {n : ℕ} (e : Fin n → ZMod 5) (S : Set (Fin n → ZMod 5)) :
    example1Set e S =
      (e +ᵥ S) ∪ {(2 : ZMod 5) • e, -(2 : ZMod 5) • e} ∪ ((-e) +ᵥ (-S)) := by
  unfold example1Set
  rfl

/-- Membership characterization for `example1Set`. -/
@[grind =]
theorem mem_example1Set_iff {n : ℕ} {e : Fin n → ZMod 5}
    {S : Set (Fin n → ZMod 5)} {x : Fin n → ZMod 5} :
    x ∈ example1Set e S ↔
      x ∈ e +ᵥ S ∨ x = (2 : ZMod 5) • e ∨ x = -(2 : ZMod 5) • e ∨ x ∈ (-e) +ᵥ (-S) := by
  simp only [example1Set_def, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]

private lemma coset_eq_iff {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : H.index = 5)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    {i j : ZMod 5} {h₁ h₂ : Fin n → ZMod 5} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) :
    i • e + h₁ = j • e + h₂ ↔ i = j ∧ h₁ = h₂ := by
  constructor
  · intro heq
    have hcoat : IsCoatom H := (isCoatom_iff_index_eq_five hn H).mpr hH
    have hu := (existsUnique_coset_decomp hn hcoat he (i • e + h₁)).unique
      (y₁ := (i, h₁)) (y₂ := (j, h₂)) ⟨hh₁, rfl⟩ ⟨hh₂, heq.symm⟩
    exact ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma neg_subset_subgroup {n : ℕ} {H : AddSubgroup (Fin n → ZMod 5)}
    {S : Set (Fin n → ZMod 5)} (hSH : S ⊆ (H : Set (Fin n → ZMod 5))) :
    -S ⊆ (H : Set (Fin n → ZMod 5)) := by
  intro x hx
  have hneg : -x ∈ H := hSH hx
  simpa using H.neg_mem hneg

private lemma zero_notMem_S {n : ℕ} {H : AddSubgroup (Fin n → ZMod 5)}
    {S : Set (Fin n → ZMod 5)} (hSunion : S ∪ (-S) = (H : Set (Fin n → ZMod 5)) \ {0}) :
    (0 : Fin n → ZMod 5) ∉ S := by
  intro h0
  have h0u : (0 : Fin n → ZMod 5) ∈ (H : Set (Fin n → ZMod 5)) \ {0} :=
    hSunion ▸ Or.inl h0
  exact h0u.2 rfl

private lemma zero_notMem_neg_S {n : ℕ} {H : AddSubgroup (Fin n → ZMod 5)}
    {S : Set (Fin n → ZMod 5)} (hSunion : S ∪ (-S) = (H : Set (Fin n → ZMod 5)) \ {0}) :
    (0 : Fin n → ZMod 5) ∉ -S := by
  intro h0
  have h0S : (0 : Fin n → ZMod 5) ∈ S := by simpa using h0
  exact zero_notMem_S hSunion h0S

private lemma add_eq_zero_absurd_S {n : ℕ} {S : Set (Fin n → ZMod 5)}
    (hSdisj : Disjoint S (-S)) {s₁ s₂ : Fin n → ZMod 5}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hsum : s₁ + s₂ = 0) : False := by
  have hneg : -s₁ = s₂ := neg_eq_iff_add_eq_zero.mpr hsum
  have hs₁_neg : s₁ ∈ -S := by
    change -s₁ ∈ S
    rw [hneg]
    exact hs₂
  exact (Set.disjoint_left.mp hSdisj) hs₁ hs₁_neg

private lemma add_eq_zero_absurd_neg_S {n : ℕ} {S : Set (Fin n → ZMod 5)}
    (hSdisj : Disjoint S (-S)) {t₁ t₂ : Fin n → ZMod 5}
    (ht₁ : t₁ ∈ -S) (ht₂ : t₂ ∈ -S) (hsum : t₁ + t₂ = 0) : False := by
  have hneg : t₁ = -t₂ := eq_neg_of_add_eq_zero_left hsum
  have ht₁_S : t₁ ∈ S := by
    rw [hneg]
    exact ht₂
  exact (Set.disjoint_left.mp hSdisj) ht₁_S ht₁

private lemma neg_two_smul_eq_three_smul {n : ℕ} (e : Fin n → ZMod 5) :
    -(2 : ZMod 5) • e = (3 : ZMod 5) • e := by
  have h : -(2 : ZMod 5) = (3 : ZMod 5) := by decide
  rw [h]

private lemma neg_eq_four_smul {n : ℕ} (e : Fin n → ZMod 5) :
    -e = (4 : ZMod 5) • e := by
  have h : (-1 : ZMod 5) = 4 := by decide
  calc
    -e = (-1 : ZMod 5) • e := (neg_one_smul (ZMod 5) e).symm
    _ = (4 : ZMod 5) • e := by rw [h]

private lemma coset_add_coset {n : ℕ} (a b : ZMod 5) (e h₁ h₂ : Fin n → ZMod 5) :
    (a • e + h₁) + (b • e + h₂) = (a + b) • e + (h₁ + h₂) := by
  rw [add_smul]
  abel

private lemma mem_example1Set_coset {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : H.index = 5)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    {S : Set (Fin n → ZMod 5)} (hSH : S ⊆ (H : Set (Fin n → ZMod 5)))
    {i : ZMod 5} {h : Fin n → ZMod 5} (hh : h ∈ H)
    (hmem : i • e + h ∈ example1Set e S) :
    (i = 1 ∧ h ∈ S) ∨ (i = 2 ∧ h = 0) ∨ (i = 3 ∧ h = 0) ∨ (i = 4 ∧ h ∈ -S) := by
  rw [mem_example1Set_iff] at hmem
  rcases hmem with ⟨s, hs, hse⟩ | he2 | he3 | ⟨t, ht, hte⟩
  · have h1 : (1 : ZMod 5) • e + s = i • e + h := by
      simpa only [vadd_eq_add, one_smul] using hse
    obtain ⟨hi, hs_eq⟩ := (coset_eq_iff hn hH he (hSH hs) hh).mp h1
    exact Or.inl ⟨hi.symm, hs_eq ▸ hs⟩
  · have h2 : (2 : ZMod 5) • e + 0 = i • e + h := by
      simpa only [add_zero] using he2.symm
    obtain ⟨hi, hz⟩ := (coset_eq_iff hn hH he H.zero_mem hh).mp h2
    exact Or.inr (Or.inl ⟨hi.symm, hz.symm⟩)
  · have h3 : (3 : ZMod 5) • e + 0 = i • e + h := by
      rw [add_zero, ← neg_two_smul_eq_three_smul]
      exact he3.symm
    obtain ⟨hi, hz⟩ := (coset_eq_iff hn hH he H.zero_mem hh).mp h3
    exact Or.inr (Or.inr (Or.inl ⟨hi.symm, hz.symm⟩))
  · have h4 : (4 : ZMod 5) • e + t = i • e + h := by
      rw [← neg_eq_four_smul]
      simpa only [vadd_eq_add] using hte
    obtain ⟨hi, ht_eq⟩ := (coset_eq_iff hn hH he (neg_subset_subgroup hSH ht) hh).mp h4
    exact Or.inr (Or.inr (Or.inr ⟨hi.symm, ht_eq ▸ ht⟩))

private lemma coset_zero_notMem_example1Set {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : H.index = 5)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    {S : Set (Fin n → ZMod 5)} (hSH : S ⊆ (H : Set (Fin n → ZMod 5)))
    {h : Fin n → ZMod 5} (hh : h ∈ H)
    (hmem : (0 : ZMod 5) • e + h ∈ example1Set e S) : False := by
  rcases mem_example1Set_coset hn hH he hSH hh hmem with
    ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact absurd hi (by decide)

private lemma coset_one_mem_example1Set {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : H.index = 5)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    {S : Set (Fin n → ZMod 5)} (hSH : S ⊆ (H : Set (Fin n → ZMod 5)))
    {h : Fin n → ZMod 5} (hh : h ∈ H)
    (hmem : (1 : ZMod 5) • e + h ∈ example1Set e S) : h ∈ S := by
  rcases mem_example1Set_coset hn hH he hSH hh hmem with
    ⟨_, hs⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩
  · exact hs
  all_goals exact absurd hi (by decide)

private lemma coset_two_mem_example1Set {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : H.index = 5)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    {S : Set (Fin n → ZMod 5)} (hSH : S ⊆ (H : Set (Fin n → ZMod 5)))
    {h : Fin n → ZMod 5} (hh : h ∈ H)
    (hmem : (2 : ZMod 5) • e + h ∈ example1Set e S) : h = 0 := by
  rcases mem_example1Set_coset hn hH he hSH hh hmem with
    ⟨hi, _⟩ | ⟨_, h0⟩ | ⟨hi, _⟩ | ⟨hi, _⟩
  · exact absurd hi (by decide)
  · exact h0
  all_goals exact absurd hi (by decide)

private lemma coset_three_mem_example1Set {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : H.index = 5)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    {S : Set (Fin n → ZMod 5)} (hSH : S ⊆ (H : Set (Fin n → ZMod 5)))
    {h : Fin n → ZMod 5} (hh : h ∈ H)
    (hmem : (3 : ZMod 5) • e + h ∈ example1Set e S) : h = 0 := by
  rcases mem_example1Set_coset hn hH he hSH hh hmem with
    ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨_, h0⟩ | ⟨hi, _⟩
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact h0
  · exact absurd hi (by decide)

private lemma coset_four_mem_example1Set {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : H.index = 5)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    {S : Set (Fin n → ZMod 5)} (hSH : S ⊆ (H : Set (Fin n → ZMod 5)))
    {h : Fin n → ZMod 5} (hh : h ∈ H)
    (hmem : (4 : ZMod 5) • e + h ∈ example1Set e S) : h ∈ -S := by
  rcases mem_example1Set_coset hn hH he hSH hh hmem with
    ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨_, ht⟩
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact ht

/-! ### 2. Sum-freeness and cardinality (`Example \ref{x:Ex1}`, parts 1–2) -/

/-- **Example 1, Part 1**: for `1 ≤ n`, an index-`5` subgroup `H`, `e ∉ H`, and
`S ⊆ H` with `Disjoint S (-S)` and `S ∪ (-S) = H \ {0}`, the set `example1Set e S` is
sum-free. -/
theorem isSumFree_example1Set {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : H.index = 5)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    {S : Set (Fin n → ZMod 5)} (hSH : S ⊆ (H : Set (Fin n → ZMod 5)))
    (hSdisj : Disjoint S (-S))
    (hSunion : S ∪ (-S) = (H : Set (Fin n → ZMod 5)) \ {0}) :
    Set.IsSumFree (example1Set e S) := by
  intro x hx y hy hxy
  have hnegSH : -S ⊆ (H : Set (Fin n → ZMod 5)) := neg_subset_subgroup hSH
  rw [mem_example1Set_iff] at hx hy
  rcases hx with ⟨s₁, hs₁, rfl⟩ | rfl | rfl | ⟨t₁, ht₁, rfl⟩ <;>
    rcases hy with ⟨s₂, hs₂, rfl⟩ | rfl | rfl | ⟨t₂, ht₂, rfl⟩
  · have hmem : (2 : ZMod 5) • e + (s₁ + s₂) ∈ example1Set e S := by
      have h : (e +ᵥ s₁) + (e +ᵥ s₂) = (2 : ZMod 5) • e + (s₁ + s₂) := by
        simpa only [vadd_eq_add, one_smul, show (1 : ZMod 5) + 1 = 2 from by decide] using
          coset_add_coset 1 1 e s₁ s₂
      exact h ▸ hxy
    exact add_eq_zero_absurd_S hSdisj hs₁ hs₂
      (coset_two_mem_example1Set hn hH he hSH (H.add_mem (hSH hs₁) (hSH hs₂)) hmem)
  · have hmem : (3 : ZMod 5) • e + s₁ ∈ example1Set e S := by
      have h : (e +ᵥ s₁) + (2 : ZMod 5) • e = (3 : ZMod 5) • e + s₁ := by
        simpa only [vadd_eq_add, one_smul, add_zero,
          show (1 : ZMod 5) + 2 = 3 from by decide] using coset_add_coset 1 2 e s₁ 0
      exact h ▸ hxy
    exact zero_notMem_S hSunion
      ((coset_three_mem_example1Set hn hH he hSH (hSH hs₁) hmem) ▸ hs₁)
  · have hmem : (4 : ZMod 5) • e + s₁ ∈ example1Set e S := by
      have h : (e +ᵥ s₁) + -(2 : ZMod 5) • e = (4 : ZMod 5) • e + s₁ := by
        simpa only [vadd_eq_add, one_smul, add_zero, neg_two_smul_eq_three_smul,
          show (1 : ZMod 5) + 3 = 4 from by decide] using coset_add_coset 1 3 e s₁ 0
      exact h ▸ hxy
    exact (Set.disjoint_left.mp hSdisj) hs₁
      (coset_four_mem_example1Set hn hH he hSH (hSH hs₁) hmem)
  · have hmem : (0 : ZMod 5) • e + (s₁ + t₂) ∈ example1Set e S := by
      have h : (e +ᵥ s₁) + ((-e) +ᵥ t₂) = (0 : ZMod 5) • e + (s₁ + t₂) := by
        simpa only [vadd_eq_add, one_smul, neg_eq_four_smul,
          show (1 : ZMod 5) + 4 = 0 from by decide] using coset_add_coset 1 4 e s₁ t₂
      exact h ▸ hxy
    exact coset_zero_notMem_example1Set hn hH he hSH (H.add_mem (hSH hs₁) (hnegSH ht₂)) hmem
  · have hmem : (3 : ZMod 5) • e + s₂ ∈ example1Set e S := by
      have h : (2 : ZMod 5) • e + (e +ᵥ s₂) = (3 : ZMod 5) • e + s₂ := by
        simpa only [vadd_eq_add, one_smul, add_zero, zero_add,
          show (2 : ZMod 5) + 1 = 3 from by decide] using coset_add_coset 2 1 e 0 s₂
      exact h ▸ hxy
    exact zero_notMem_S hSunion
      ((coset_three_mem_example1Set hn hH he hSH (hSH hs₂) hmem) ▸ hs₂)
  · have hmem : (4 : ZMod 5) • e + 0 ∈ example1Set e S := by
      have h : (2 : ZMod 5) • e + (2 : ZMod 5) • e = (4 : ZMod 5) • e + 0 := by
        simpa only [add_zero, show (2 : ZMod 5) + 2 = 4 from by decide] using
          coset_add_coset 2 2 e 0 0
      exact h ▸ hxy
    exact zero_notMem_neg_S hSunion (coset_four_mem_example1Set hn hH he hSH H.zero_mem hmem)
  · have hmem : (0 : ZMod 5) • e + 0 ∈ example1Set e S := by
      have h : (2 : ZMod 5) • e + -(2 : ZMod 5) • e = (0 : ZMod 5) • e + 0 := by
        simpa only [add_zero, neg_two_smul_eq_three_smul,
          show (2 : ZMod 5) + 3 = 0 from by decide] using coset_add_coset 2 3 e 0 0
      exact h ▸ hxy
    exact coset_zero_notMem_example1Set hn hH he hSH H.zero_mem hmem
  · have hmem : (1 : ZMod 5) • e + t₂ ∈ example1Set e S := by
      have h : (2 : ZMod 5) • e + ((-e) +ᵥ t₂) = (1 : ZMod 5) • e + t₂ := by
        simpa only [vadd_eq_add, add_zero, zero_add, neg_eq_four_smul,
          show (2 : ZMod 5) + 4 = 1 from by decide] using coset_add_coset 2 4 e 0 t₂
      exact h ▸ hxy
    exact (Set.disjoint_left.mp hSdisj)
      (coset_one_mem_example1Set hn hH he hSH (hnegSH ht₂) hmem) ht₂
  · have hmem : (4 : ZMod 5) • e + s₂ ∈ example1Set e S := by
      have h : -(2 : ZMod 5) • e + (e +ᵥ s₂) = (4 : ZMod 5) • e + s₂ := by
        simpa only [vadd_eq_add, one_smul, add_zero, zero_add, neg_two_smul_eq_three_smul,
          show (3 : ZMod 5) + 1 = 4 from by decide] using coset_add_coset 3 1 e 0 s₂
      exact h ▸ hxy
    exact (Set.disjoint_left.mp hSdisj) hs₂
      (coset_four_mem_example1Set hn hH he hSH (hSH hs₂) hmem)
  · have hmem : (0 : ZMod 5) • e + 0 ∈ example1Set e S := by
      have h : -(2 : ZMod 5) • e + (2 : ZMod 5) • e = (0 : ZMod 5) • e + 0 := by
        simpa only [add_zero, neg_two_smul_eq_three_smul,
          show (3 : ZMod 5) + 2 = 0 from by decide] using coset_add_coset 3 2 e 0 0
      exact h ▸ hxy
    exact coset_zero_notMem_example1Set hn hH he hSH H.zero_mem hmem
  · have hmem : (1 : ZMod 5) • e + 0 ∈ example1Set e S := by
      have h : -(2 : ZMod 5) • e + -(2 : ZMod 5) • e = (1 : ZMod 5) • e + 0 := by
        simpa only [add_zero, neg_two_smul_eq_three_smul,
          show (3 : ZMod 5) + 3 = 1 from by decide] using coset_add_coset 3 3 e 0 0
      exact h ▸ hxy
    exact zero_notMem_S hSunion (coset_one_mem_example1Set hn hH he hSH H.zero_mem hmem)
  · have hmem : (2 : ZMod 5) • e + t₂ ∈ example1Set e S := by
      have h : -(2 : ZMod 5) • e + ((-e) +ᵥ t₂) = (2 : ZMod 5) • e + t₂ := by
        simpa only [vadd_eq_add, add_zero, zero_add, neg_two_smul_eq_three_smul, neg_eq_four_smul,
          show (3 : ZMod 5) + 4 = 2 from by decide] using coset_add_coset 3 4 e 0 t₂
      exact h ▸ hxy
    exact zero_notMem_neg_S hSunion
      ((coset_two_mem_example1Set hn hH he hSH (hnegSH ht₂) hmem) ▸ ht₂)
  · have hmem : (0 : ZMod 5) • e + (t₁ + s₂) ∈ example1Set e S := by
      have h : ((-e) +ᵥ t₁) + (e +ᵥ s₂) = (0 : ZMod 5) • e + (t₁ + s₂) := by
        simpa only [vadd_eq_add, one_smul, neg_eq_four_smul,
          show (4 : ZMod 5) + 1 = 0 from by decide] using coset_add_coset 4 1 e t₁ s₂
      exact h ▸ hxy
    exact coset_zero_notMem_example1Set hn hH he hSH (H.add_mem (hnegSH ht₁) (hSH hs₂)) hmem
  · have hmem : (1 : ZMod 5) • e + t₁ ∈ example1Set e S := by
      have h : ((-e) +ᵥ t₁) + (2 : ZMod 5) • e = (1 : ZMod 5) • e + t₁ := by
        simpa only [vadd_eq_add, add_zero, neg_eq_four_smul,
          show (4 : ZMod 5) + 2 = 1 from by decide] using coset_add_coset 4 2 e t₁ 0
      exact h ▸ hxy
    exact (Set.disjoint_left.mp hSdisj)
      (coset_one_mem_example1Set hn hH he hSH (hnegSH ht₁) hmem) ht₁
  · have hmem : (2 : ZMod 5) • e + t₁ ∈ example1Set e S := by
      have h : ((-e) +ᵥ t₁) + -(2 : ZMod 5) • e = (2 : ZMod 5) • e + t₁ := by
        simpa only [vadd_eq_add, add_zero, neg_eq_four_smul, neg_two_smul_eq_three_smul,
          show (4 : ZMod 5) + 3 = 2 from by decide] using coset_add_coset 4 3 e t₁ 0
      exact h ▸ hxy
    exact zero_notMem_neg_S hSunion
      ((coset_two_mem_example1Set hn hH he hSH (hnegSH ht₁) hmem) ▸ ht₁)
  · have hmem : (3 : ZMod 5) • e + (t₁ + t₂) ∈ example1Set e S := by
      have h : ((-e) +ᵥ t₁) + ((-e) +ᵥ t₂) = (3 : ZMod 5) • e + (t₁ + t₂) := by
        simpa only [vadd_eq_add, neg_eq_four_smul,
          show (4 : ZMod 5) + 4 = 3 from by decide] using coset_add_coset 4 4 e t₁ t₂
      exact h ▸ hxy
    exact add_eq_zero_absurd_neg_S hSdisj ht₁ ht₂
      (coset_three_mem_example1Set hn hH he hSH (H.add_mem (hnegSH ht₁) (hnegSH ht₂)) hmem)

private lemma ncard_neg_eq {n : ℕ} (S : Set (Fin n → ZMod 5)) :
    (-S).ncard = S.ncard := by
  have himg : (-S : Set (Fin n → ZMod 5)) = Neg.neg '' S := by
    ext x
    simp only [Set.mem_neg, Set.mem_image]
    exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ by
      rw [← hyx, neg_neg]
      exact hy⟩
  rw [himg, Set.ncard_image_of_injective S neg_injective]

private lemma two_mul_ncard_S {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : H.index = 5)
    {S : Set (Fin n → ZMod 5)} (hSdisj : Disjoint S (-S))
    (hSunion : S ∪ (-S) = (H : Set (Fin n → ZMod 5)) \ {0}) :
    2 * S.ncard = 5 ^ (n - 1) - 1 := by
  have hcoat : IsCoatom H := (isCoatom_iff_index_eq_five hn H).mpr hH
  have hcardH : Nat.card H = 5 ^ (n - 1) := (isCoatom_iff_natCard_eq_five_pow hn H).mp hcoat
  have hH_ncard : (H : Set (Fin n → ZMod 5)).ncard = 5 ^ (n - 1) := by
    rw [← Nat.card_coe_set_eq]
    exact hcardH
  have hunion_ncard : (S ∪ (-S)).ncard = 2 * S.ncard := by
    rw [Set.ncard_union_eq hSdisj, ncard_neg_eq]
    omega
  rw [← hunion_ncard, hSunion, Set.ncard_sdiff_singleton_of_mem H.zero_mem, hH_ncard]

/-- **Example 1, Part 2**: for `1 ≤ n`, an index-`5` subgroup `H`, `e ∉ H`, and
`S ⊆ H` with `Disjoint S (-S)` and `S ∪ (-S) = H \ {0}`, we have
`(example1Set e S).ncard = 5 ^ (n - 1) + 1`. -/
theorem ncard_example1Set {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : H.index = 5)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    {S : Set (Fin n → ZMod 5)} (hSH : S ⊆ (H : Set (Fin n → ZMod 5)))
    (hSdisj : Disjoint S (-S))
    (hSunion : S ∪ (-S) = (H : Set (Fin n → ZMod 5)) \ {0}) :
    (example1Set e S).ncard = 5 ^ (n - 1) + 1 := by
  have hnegSH : -S ⊆ (H : Set (Fin n → ZMod 5)) := neg_subset_subgroup hSH
  have hpair_ne : (2 : ZMod 5) • e ≠ -(2 : ZMod 5) • e := by
    intro heq
    have h23 : (2 : ZMod 5) • e + 0 = (3 : ZMod 5) • e + 0 := by
      rw [add_zero, add_zero, ← neg_two_smul_eq_three_smul]
      exact heq
    have hcontra := ((coset_eq_iff hn hH he H.zero_mem H.zero_mem).mp h23).1
    exact absurd hcontra (by decide)
  have hdisj12 : Disjoint (e +ᵥ S) {(2 : ZMod 5) • e, -(2 : ZMod 5) • e} := by
    rw [Set.disjoint_left]
    rintro x ⟨s, hs, rfl⟩ (hx2 | hx3)
    · have h12 : (1 : ZMod 5) • e + s = (2 : ZMod 5) • e + 0 := by
        simpa only [vadd_eq_add, one_smul, add_zero] using hx2
      exact absurd ((coset_eq_iff hn hH he (hSH hs) H.zero_mem).mp h12).1 (by decide)
    · have hx3_eq : e +ᵥ s = -(2 : ZMod 5) • e := Set.mem_singleton_iff.mp hx3
      have h13 : (1 : ZMod 5) • e + s = (3 : ZMod 5) • e + 0 := by
        rw [add_zero, ← neg_two_smul_eq_three_smul]
        simpa only [vadd_eq_add, one_smul] using hx3_eq
      exact absurd ((coset_eq_iff hn hH he (hSH hs) H.zero_mem).mp h13).1 (by decide)
  have hdisj12_3 :
      Disjoint ((e +ᵥ S) ∪ {(2 : ZMod 5) • e, -(2 : ZMod 5) • e}) ((-e) +ᵥ (-S)) := by
    rw [Set.disjoint_right]
    rintro x ⟨t, ht, rfl⟩ (⟨s, hs, hsx⟩ | hx2 | hx3)
    · have h14 : (1 : ZMod 5) • e + s = (4 : ZMod 5) • e + t := by
        rw [← neg_eq_four_smul]
        simpa only [vadd_eq_add, one_smul] using hsx
      exact absurd ((coset_eq_iff hn hH he (hSH hs) (hnegSH ht)).mp h14).1 (by decide)
    · have h24 : (2 : ZMod 5) • e + 0 = (4 : ZMod 5) • e + t := by
        rw [add_zero, ← neg_eq_four_smul]
        simpa only [vadd_eq_add] using hx2.symm
      exact absurd ((coset_eq_iff hn hH he H.zero_mem (hnegSH ht)).mp h24).1 (by decide)
    · have hx3_eq : (-e) +ᵥ t = -(2 : ZMod 5) • e := Set.mem_singleton_iff.mp hx3
      have h34 : (3 : ZMod 5) • e + 0 = (4 : ZMod 5) • e + t := by
        rw [add_zero, ← neg_two_smul_eq_three_smul, ← neg_eq_four_smul]
        simpa only [vadd_eq_add] using hx3_eq.symm
      exact absurd ((coset_eq_iff hn hH he H.zero_mem (hnegSH ht)).mp h34).1 (by decide)
  have hcard_eS : (e +ᵥ S).ncard = S.ncard := by
    change ((e + ·) '' S).ncard = S.ncard
    exact Set.ncard_image_of_injective S (add_right_injective e)
  have hcard_negeS : ((-e) +ᵥ (-S)).ncard = S.ncard := by
    change ((-e + ·) '' (-S)).ncard = S.ncard
    rw [Set.ncard_image_of_injective (-S) (add_right_injective (-e)), ncard_neg_eq]
  rw [example1Set_def, Set.ncard_union_eq hdisj12_3, Set.ncard_union_eq hdisj12,
    Set.ncard_pair hpair_ne, hcard_eS, hcard_negeS]
  have h2S : 2 * S.ncard = 5 ^ (n - 1) - 1 := two_mul_ncard_S hn hH hSdisj hSunion
  have hpow : 1 ≤ 5 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Strict inequality `5 ^ (n - 1) < (example1Set e S).ncard` (`Example \ref{x:Ex1}`). -/
theorem five_pow_lt_ncard_example1Set {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : H.index = 5)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    {S : Set (Fin n → ZMod 5)} (hSH : S ⊆ (H : Set (Fin n → ZMod 5)))
    (hSdisj : Disjoint S (-S))
    (hSunion : S ∪ (-S) = (H : Set (Fin n → ZMod 5)) \ {0}) :
    5 ^ (n - 1) < (example1Set e S).ncard := by
  rw [ncard_example1Set hn hH he hSH hSdisj hSunion]
  omega

/-! ### 3. Non-containment in two cosets of any proper subgroup (`Example \ref{x:Ex1}`, part 3) -/

private lemma coset_inter_coset_ncard_le {n : ℕ}
    {H F : AddSubgroup (Fin n → ZMod 5)} {m : ℕ}
    (hm : Nat.card (↥(H ⊓ F)) ≤ m) (e f : Fin n → ZMod 5) :
    ((e +ᵥ (H : Set (Fin n → ZMod 5))) ∩ (f +ᵥ (F : Set (Fin n → ZMod 5)))).ncard ≤ m := by
  let I : Set (Fin n → ZMod 5) :=
    (e +ᵥ (H : Set (Fin n → ZMod 5))) ∩ (f +ᵥ (F : Set (Fin n → ZMod 5)))
  rcases Set.eq_empty_or_nonempty I with hI | ⟨x₀, ⟨h₀, hh₀, hx₀H⟩, ⟨g₀, hg₀, hx₀F⟩⟩
  · change I.ncard ≤ m
    rw [hI, Set.ncard_empty]
    exact Nat.zero_le m
  · have hI_eq :
        I = x₀ +ᵥ ((H ⊓ F : AddSubgroup (Fin n → ZMod 5)) : Set (Fin n → ZMod 5)) := by
      ext y
      simp only [I, Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        SetLike.mem_coe, AddSubgroup.mem_inf]
      have hx₀H' : e + h₀ = x₀ := hx₀H
      have hx₀F' : f + g₀ = x₀ := hx₀F
      have hH_iff : -e + y ∈ H ↔ -x₀ + y ∈ H := by
        have hdiff : -x₀ + y = (-e + y) - h₀ := by
          rw [← hx₀H']
          abel
        rw [hdiff]
        exact ⟨fun hy ↦ H.sub_mem hy hh₀, fun hy ↦ by
          have := H.add_mem hy hh₀
          simpa using this⟩
      have hF_iff : -f + y ∈ F ↔ -x₀ + y ∈ F := by
        have hdiff : -x₀ + y = (-f + y) - g₀ := by
          rw [← hx₀F']
          abel
        rw [hdiff]
        exact ⟨fun hy ↦ F.sub_mem hy hg₀, fun hy ↦ by
          have := F.add_mem hy hg₀
          simpa using this⟩
      rw [hH_iff, hF_iff]
    change I.ncard ≤ m
    have hcard_inf :
        (x₀ +ᵥ ((H ⊓ F : AddSubgroup (Fin n → ZMod 5)) : Set (Fin n → ZMod 5))).ncard =
          Nat.card (↥(H ⊓ F)) := by
      change ((x₀ + ·) ''
        ((H ⊓ F : AddSubgroup (Fin n → ZMod 5)) : Set (Fin n → ZMod 5))).ncard =
          Nat.card (↥(H ⊓ F))
      rw [Set.ncard_image_of_injective _ (add_right_injective x₀), ← Nat.card_coe_set_eq]
      rfl
    rw [hI_eq, hcard_inf]
    exact hm

/-- **Example 1, Part 3**: for `3 ≤ n`, an index-`5` subgroup `H`, `e ∉ H`, and
`S ⊆ H` with `Disjoint S (-S)` and `S ∪ (-S) = H \ {0}`, the set `example1Set e S` is not
contained in any union of two cosets of a proper subgroup `F < Fin n → ZMod 5`. -/
theorem not_subset_two_cosets_example1Set {n : ℕ} (hn : 3 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : H.index = 5)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    {S : Set (Fin n → ZMod 5)} (hSH : S ⊆ (H : Set (Fin n → ZMod 5)))
    (hSdisj : Disjoint S (-S))
    (hSunion : S ∪ (-S) = (H : Set (Fin n → ZMod 5)) \ {0})
    {F : AddSubgroup (Fin n → ZMod 5)} (hF : F ≠ ⊤)
    (f₁ f₂ : Fin n → ZMod 5) :
    ¬ (example1Set e S ⊆
      (f₁ +ᵥ (F : Set (Fin n → ZMod 5))) ∪ (f₂ +ᵥ (F : Set (Fin n → ZMod 5)))) := by
  intro hsub
  have hn1 : 1 ≤ n := by omega
  have h2S : 2 * S.ncard = 5 ^ (n - 1) - 1 := two_mul_ncard_S hn1 hH hSdisj hSunion
  have hS_ne : S.Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    intro h0
    rw [h0, mul_zero] at h2S
    have hpow : 5 ^ 2 ≤ 5 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨s₀, hs₀⟩ := hS_ne
  have hF_ne_H : F ≠ H := by
    intro hFH
    have hsame : ∀ {g : Fin n → ZMod 5} {i j : ZMod 5} {h₁ h₂ : Fin n → ZMod 5},
        h₁ ∈ H → h₂ ∈ H →
        i • e + h₁ ∈ g +ᵥ (H : Set (Fin n → ZMod 5)) →
        j • e + h₂ ∈ g +ᵥ (H : Set (Fin n → ZMod 5)) → i = j := by
      intro g i j h₁ h₂ hh₁ hh₂ ha hb
      obtain ⟨k₁, hk₁, hka⟩ := ha
      obtain ⟨k₂, hk₂, hkb⟩ := hb
      have hdiff : i • e + h₁ = j • e + (h₂ + (k₁ - k₂)) := by
        have hka' : g + k₁ = i • e + h₁ := hka
        have hkb' : g + k₂ = j • e + h₂ := hkb
        have hd : (i • e + h₁) - (j • e + h₂) = k₁ - k₂ := by
          rw [← hka', ← hkb']
          abel
        rw [← hd]
        abel
      exact ((coset_eq_iff hn1 hH he hh₁ (H.add_mem hh₂ (H.sub_mem hk₁ hk₂))).mp hdiff).1
    have hsubH : example1Set e S ⊆
        (f₁ +ᵥ (H : Set (Fin n → ZMod 5))) ∪ (f₂ +ᵥ (H : Set (Fin n → ZMod 5))) := by
      simpa only [hFH] using hsub
    have hx1 : (1 : ZMod 5) • e + s₀ ∈ example1Set e S := by
      rw [mem_example1Set_iff, one_smul]
      exact Or.inl ⟨s₀, hs₀, rfl⟩
    have hx2 : (2 : ZMod 5) • e + 0 ∈ example1Set e S := by
      rw [mem_example1Set_iff, add_zero]
      exact Or.inr (Or.inl rfl)
    have hx3 : (3 : ZMod 5) • e + 0 ∈ example1Set e S := by
      rw [mem_example1Set_iff, add_zero, neg_two_smul_eq_three_smul]
      exact Or.inr (Or.inr (Or.inl rfl))
    rcases hsubH hx1 with h11 | h12 <;>
      rcases hsubH hx2 with h21 | h22 <;>
      rcases hsubH hx3 with h31 | h32
    · exact absurd (hsame (hSH hs₀) H.zero_mem h11 h21) (by decide)
    · exact absurd (hsame (hSH hs₀) H.zero_mem h11 h21) (by decide)
    · exact absurd (hsame (hSH hs₀) H.zero_mem h11 h31) (by decide)
    · exact absurd (hsame H.zero_mem H.zero_mem h22 h32) (by decide)
    · exact absurd (hsame H.zero_mem H.zero_mem h21 h31) (by decide)
    · exact absurd (hsame (hSH hs₀) H.zero_mem h12 h32) (by decide)
    · exact absurd (hsame (hSH hs₀) H.zero_mem h12 h22) (by decide)
    · exact absurd (hsame (hSH hs₀) H.zero_mem h12 h22) (by decide)
  have hcoat : IsCoatom H := (isCoatom_iff_index_eq_five hn1 H).mpr hH
  have hHF_lt : H ⊓ F < H := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
    have hle : H ≤ F := heq ▸ inf_le_right
    rcases lt_or_eq_of_le hle with hlt | hEq
    · exact hF (hcoat.2 F hlt)
    · exact hF_ne_H hEq.symm
  have hcard_inf : Nat.card (↥(H ⊓ F)) ≤ 5 ^ (n - 2) := by
    obtain ⟨k, _, hk⟩ := natCard_addSubgroup_eq_five_pow (H ⊓ F)
    have hcard_lt : Nat.card (↥(H ⊓ F)) < Nat.card H := by
      let _ : Fintype (↥(H ⊓ F)) := Fintype.ofFinite _
      let _ : Fintype H := Fintype.ofFinite H
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hHF_lt)
    have hcardH : Nat.card H = 5 ^ (n - 1) := (isCoatom_iff_natCard_eq_five_pow hn1 H).mp hcoat
    rw [hk, hcardH] at hcard_lt
    have hk_lt : k < n - 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 5)).mp hcard_lt
    rw [hk]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have heS_sub : e +ᵥ S ⊆
      ((e +ᵥ (H : Set (Fin n → ZMod 5))) ∩ (f₁ +ᵥ (F : Set (Fin n → ZMod 5)))) ∪
        ((e +ᵥ (H : Set (Fin n → ZMod 5))) ∩ (f₂ +ᵥ (F : Set (Fin n → ZMod 5)))) := by
    rintro x ⟨s, hs, rfl⟩
    have hx_ex : e +ᵥ s ∈ example1Set e S := by
      rw [mem_example1Set_iff]
      exact Or.inl ⟨s, hs, rfl⟩
    have hx_H : e +ᵥ s ∈ e +ᵥ (H : Set (Fin n → ZMod 5)) := ⟨s, hSH hs, rfl⟩
    rcases hsub hx_ex with hxF1 | hxF2
    · exact Or.inl ⟨hx_H, hxF1⟩
    · exact Or.inr ⟨hx_H, hxF2⟩
  have hS_le : S.ncard ≤ 2 * 5 ^ (n - 2) := by
    have hcard_eS : (e +ᵥ S).ncard = S.ncard := by
      change ((e + ·) '' S).ncard = S.ncard
      exact Set.ncard_image_of_injective S (add_right_injective e)
    let I₁ : Set (Fin n → ZMod 5) :=
      (e +ᵥ (H : Set (Fin n → ZMod 5))) ∩ (f₁ +ᵥ (F : Set (Fin n → ZMod 5)))
    let I₂ : Set (Fin n → ZMod 5) :=
      (e +ᵥ (H : Set (Fin n → ZMod 5))) ∩ (f₂ +ᵥ (F : Set (Fin n → ZMod 5)))
    have h1 : I₁.ncard ≤ 5 ^ (n - 2) := coset_inter_coset_ncard_le hcard_inf e f₁
    have h2 : I₂.ncard ≤ 5 ^ (n - 2) := coset_inter_coset_ncard_le hcard_inf e f₂
    calc S.ncard = (e +ᵥ S).ncard := hcard_eS.symm
      _ ≤ (I₁ ∪ I₂).ncard := Set.ncard_le_ncard heS_sub
      _ ≤ I₁.ncard + I₂.ncard := Set.ncard_union_le I₁ I₂
      _ ≤ 5 ^ (n - 2) + 5 ^ (n - 2) := Nat.add_le_add h1 h2
      _ = 2 * 5 ^ (n - 2) := by omega
  have hpow_split : 5 ^ (n - 1) = 5 * 5 ^ (n - 2) := by
    have hpow_eq : n - 1 = (n - 2) + 1 := by omega
    rw [hpow_eq, pow_succ']
  have hpow_ge : 5 ≤ 5 ^ (n - 2) := Nat.le_self_pow (by omega) 5
  omega

/-! ### 4. Joint non-vacuity witnesses -/

/-- Unconditional joint non-vacuity witness for **Example 1** for all
`3 ≤ n`. -/
theorem exists_nonvacuous_example1 {n : ℕ} (hn : 3 ≤ n) :
    ∃ (H : AddSubgroup (Fin n → ZMod 5)) (e : Fin n → ZMod 5) (S : Set (Fin n → ZMod 5)),
      H.index = 5 ∧ e ∉ H ∧ S ⊆ (H : Set (Fin n → ZMod 5)) ∧
      Disjoint S (-S) ∧ S ∪ (-S) = (H : Set (Fin n → ZMod 5)) \ {0} ∧
      Set.IsSumFree (example1Set e S) ∧
      (example1Set e S).ncard = 5 ^ (n - 1) + 1 ∧
      ∀ (F : AddSubgroup (Fin n → ZMod 5)), F ≠ ⊤ → ∀ f₁ f₂ : Fin n → ZMod 5,
        ¬ (example1Set e S ⊆
          (f₁ +ᵥ (F : Set (Fin n → ZMod 5))) ∪ (f₂ +ᵥ (F : Set (Fin n → ZMod 5)))) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let H : AddSubgroup (Fin n → ZMod 5) :=
    { carrier := {x | x i₀ = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
        rw [ha, hb, add_zero]
      neg_mem' := fun ha ↦ by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_eq_zero] at ha ⊢
        exact ha }
  have hH : H.index = 5 := by
    have hn1 : 1 ≤ n := by omega
    refine (isCoatom_iff_index_eq_five hn1 H).mp ?_
    refine (isCoatom_iff_natCard_eq_five_pow hn1 H).mpr ?_
    let rest := {j : Fin n // j ≠ i₀}
    let eqv : H ≃ (rest → ZMod 5) :=
      { toFun := fun x j ↦ x.1 j.1
        invFun := fun y ↦ ⟨fun j ↦ if hj : j = i₀ then 0 else y ⟨j, hj⟩, by simp [H]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          ext j
          by_cases hj : j = i₀
          · subst hj; simpa [H] using hx.symm
          · simp [hj]
        right_inv := fun y ↦ by
          funext ⟨j, hj⟩
          simp [hj] }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {j : Fin n // j = i₀} = 1 := Fintype.card_unique
    rw [h1]
  let e : Fin n → ZMod 5 := Pi.single i₀ (1 : ZMod 5)
  have he : e ∉ H := by
    change e i₀ ≠ 0
    simp only [e, Pi.single_eq_same]
    decide
  let S : Set (Fin n → ZMod 5) :=
    {h | h ∈ H ∧ ∃ i : Fin n, (∀ j < i, h j = 0) ∧ (h i = 1 ∨ h i = 2)}
  have hSH : S ⊆ (H : Set (Fin n → ZMod 5)) := fun _ h ↦ h.1
  have hSdisj : Disjoint S (-S) := by
    rw [Set.disjoint_left]
    rintro h ⟨_, i₁, h1_lt, h1_eq⟩ ⟨_, i₂, h2_lt, h2_eq⟩
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have h0 : (-h) i₁ = 0 := h2_lt i₁ hlt
      simp only [Pi.neg_apply, neg_eq_zero] at h0
      rcases h1_eq with h1 | h1 <;> (rw [h0] at h1; exact absurd h1 (by decide))
    · simp only [Pi.neg_apply] at h2_eq
      rcases h1_eq with h1 | h1 <;> rcases h2_eq with h2 | h2 <;>
        (rw [h1] at h2; exact absurd h2 (by decide))
    · have h0 : h i₂ = 0 := h1_lt i₂ hgt
      simp only [Pi.neg_apply, h0, neg_zero] at h2_eq
      rcases h2_eq with h2 | h2 <;> exact absurd h2 (by decide)
  have hSunion : S ∪ (-S) = (H : Set (Fin n → ZMod 5)) \ {0} := by
    ext h
    simp only [Set.mem_union, Set.mem_neg, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hhH, i, _, hi⟩ | ⟨hnegH, i, _, hi⟩)
      · refine ⟨hhH, fun h0 ↦ ?_⟩
        rw [h0, Pi.zero_apply] at hi
        rcases hi with h1 | h1 <;> exact absurd h1 (by decide)
      · refine ⟨by simpa using H.neg_mem hnegH, fun h0 ↦ ?_⟩
        rw [h0, neg_zero, Pi.zero_apply] at hi
        rcases hi with h1 | h1
        · exact absurd h1 (by decide : (0 : ZMod 5) ≠ 1)
        · exact absurd h1 (by decide : (0 : ZMod 5) ≠ 2)
    · rintro ⟨hhH, hne0⟩
      let idx : Finset (Fin n) := Finset.univ.filter fun i ↦ h i ≠ 0
      have hidx_ne : idx.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hne0
        ext i
        have hi : i ∉ idx := hemp ▸ Finset.notMem_empty i
        simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      let i : Fin n := idx.min' hidx_ne
      have hi_mem : i ∈ idx := Finset.min'_mem idx hidx_ne
      have hi_ne : h i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
      have hlt_zero : ∀ j < i, h j = 0 := by
        intro j hj
        by_contra hj_ne
        have hj_mem : j ∈ idx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
        exact absurd (Finset.min'_le idx j hj_mem) (not_le_of_gt hj)
      have hcases : (h i = 1 ∨ h i = 2) ∨ ((-h) i = 1 ∨ (-h) i = 2) := by
        have hval : ∀ c : ZMod 5, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by decide
        rcases hval (h i) with h0 | h1 | h2 | h3 | h4
        · exact absurd h0 hi_ne
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (Or.inr (by rw [Pi.neg_apply, h3]; decide))
        · exact Or.inr (Or.inl (by rw [Pi.neg_apply, h4]; decide))
      rcases hcases with hpos | hneg
      · exact Or.inl ⟨hhH, i, hlt_zero, hpos⟩
      · refine Or.inr ⟨H.neg_mem hhH, i, fun j hj ↦ ?_, hneg⟩
        simp only [Pi.neg_apply, hlt_zero j hj, neg_zero]
  exact ⟨H, e, S, hH, he, hSH, hSdisj, hSunion,
    isSumFree_example1Set (by omega) hH he hSH hSdisj hSunion,
    ncard_example1Set (by omega) hH he hSH hSdisj hSunion,
    fun F hF f₁ f₂ ↦
      not_subset_two_cosets_example1Set hn hH he hSH hSdisj hSunion hF f₁ f₂⟩

/-- Unconditional joint non-vacuity witness for **Example 1** at `n = 3`. -/
theorem exists_nonvacuous_example1_rank_three :
    ∃ (H : AddSubgroup (Fin 3 → ZMod 5)) (e : Fin 3 → ZMod 5) (S : Set (Fin 3 → ZMod 5)),
      H.index = 5 ∧ e ∉ H ∧ S ⊆ (H : Set (Fin 3 → ZMod 5)) ∧
      Disjoint S (-S) ∧ S ∪ (-S) = (H : Set (Fin 3 → ZMod 5)) \ {0} ∧
      Set.IsSumFree (example1Set e S) ∧
      (example1Set e S).ncard = 5 ^ (3 - 1) + 1 ∧
      ∀ (F : AddSubgroup (Fin 3 → ZMod 5)), F ≠ ⊤ → ∀ f₁ f₂ : Fin 3 → ZMod 5,
        ¬ (example1Set e S ⊆
          (f₁ +ᵥ (F : Set (Fin 3 → ZMod 5))) ∪ (f₂ +ᵥ (F : Set (Fin 3 → ZMod 5)))) :=
  exists_nonvacuous_example1 (by norm_num)

end Papers.arxiv_2301_06750
