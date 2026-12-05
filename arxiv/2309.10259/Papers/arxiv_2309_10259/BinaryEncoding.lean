/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Rational deformations of the
   set of multiple zeta-star values", arXiv:2309.10259v1, https://arxiv.org/abs/2309.10259v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Data.Nat.Log

/-!
# Binary Encoding of Multiple Zeta Index Sequences

Binary representation of infinite integer index sequences $\widehat{\mathcal{T}}$,
$\widehat{\mathcal{T}}_p$, $\widehat{\mathcal{T}}^R$, and $\mathcal{T}$ from Jiangtao Li,
*Rational deformations of the set of multiple zeta-star values* (`arXiv:2309.10259`), via the
order-reversing bijection $\tau : \widehat{\mathcal{T}} \to (0, 1]$ and its inverse $\tau^{-1}$.

Sequences $k : \mathbb{N} \to \mathbb{N}$ are $0$-indexed (`k 0` corresponds to $k_1$).

## Main declarations

- **Index sets and sequence constructors**:
  `MultipleZeta.RationalDeformation.infIndexSet` ($\widehat{\mathcal{T}}$),
  `MultipleZeta.RationalDeformation.infIndexSetGe` ($\widehat{\mathcal{T}}_p$),
  `MultipleZeta.RationalDeformation.dyadicIndexSet` ($\widehat{\mathcal{T}}^R$),
  `MultipleZeta.RationalDeformation.admissibleInfIndexSet` ($\mathcal{T}$),
  `MultipleZeta.RationalDeformation.constOneSeq`,
  `MultipleZeta.RationalDeformation.constTwoSeq`,
  `MultipleZeta.RationalDeformation.prefixSumSeq`,
  `MultipleZeta.RationalDeformation.tailConstSeq`,
  `MultipleZeta.RationalDeformation.dyadicFinRep`.
- **Reverse-lexicographic order (`RevLexGt`)**:
  `MultipleZeta.RationalDeformation.RevLexGt`,
  `MultipleZeta.RationalDeformation.revLexGt_irrefl`,
  `MultipleZeta.RationalDeformation.revLexGt_asymm`,
  `MultipleZeta.RationalDeformation.revLexGt_trans`,
  `MultipleZeta.RationalDeformation.revLexGt_trichotomous`,
  `MultipleZeta.RationalDeformation.revLexGt_of_le_ne`,
  `MultipleZeta.RationalDeformation.revLexGt_sandwich`.
- **Binary evaluation `tau` and inverse `tauInv`**:
  `MultipleZeta.RationalDeformation.tau`,
  `MultipleZeta.RationalDeformation.summable_tau`,
  `MultipleZeta.RationalDeformation.tau_split`,
  `MultipleZeta.RationalDeformation.tau_lt_tau_iff`,
  `MultipleZeta.RationalDeformation.tau_bijOn`,
  `MultipleZeta.RationalDeformation.tauInv`,
  `MultipleZeta.RationalDeformation.revLexGt_tauInv_iff`.
- **Dyadic image, countability, density, and prefix stability**:
  `MultipleZeta.RationalDeformation.tau_image_dyadicIndexSet`,
  `MultipleZeta.RationalDeformation.countable_tau_dyadicIndexSet`,
  `MultipleZeta.RationalDeformation.dense_tau_dyadicIndexSet`,
  `MultipleZeta.RationalDeformation.dyadicIndexSet_inter_admissibleInfIndexSet`,
  `MultipleZeta.RationalDeformation.dyadicFinRep_injOn`,
  `MultipleZeta.RationalDeformation.tau_sub_tau_bounds_ge_two`,
  `MultipleZeta.RationalDeformation.eventually_tauInv_eq_prefix_of_notMem_dyadic`,
  `MultipleZeta.RationalDeformation.eventually_tauInv_eq_left_dyadic`,
  `MultipleZeta.RationalDeformation.eventually_tauInv_eq_right_dyadic`.

## Source correspondence

In `main.tex`:
- **Section 1 (`lines 89–158`, Theorem 1.1)**: $\mathcal{T}$ (`admissibleInfIndexSet`),
  $\widehat{\mathcal{T}}$ (`infIndexSet`), $\widehat{\mathcal{T}}_p$ (`infIndexSetGe`),
  $\widehat{\mathcal{T}}^R$ (`dyadicIndexSet`), $\succ$ (`RevLexGt`), $\tau$ (`tau`),
  order-reversing bijection `tau_bijOn` and `tau_lt_tau_iff`, dyadic image
  `tau_image_dyadicIndexSet`, `countable_tau_dyadicIndexSet`, `dense_tau_dyadicIndexSet`, and
  `dyadicIndexSet_inter_admissibleInfIndexSet`.
- **Section 3 (`lines 493–506`)**: prefix-agreement bounds on $\widehat{\mathcal{T}}_2$
  (`tau_sub_tau_bounds_ge_two`, supporting bi-Lipschitz equivalence on $\widehat{\mathcal{T}}_2$).
- **Section 4 (`lines 603–618`, `lines 666–996`, Lemma 4.2, Lemma 4.4, Theorem 4.5)**:
  dyadic finite representations (`dyadicFinRep`, `tau_dyadicFinRep`, `dyadicFinRep_injOn`) and
  left/right prefix stabilization (`eventually_tauInv_eq_prefix_of_notMem_dyadic`,
  `eventually_tauInv_eq_left_dyadic` for $z_l$, `eventually_tauInv_eq_right_dyadic` for $w_l$).
-/

@[expose] public section

open Filter Finset Function Set
open scoped Topology

namespace Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation

section IndexSets

/-- The set $\widehat{\mathcal{T}}$ of all $0$-indexed infinite positive integer sequences
`k : ℕ → ℕ` ($k_i \ge 1$ for all $i$). -/
def infIndexSet : Set (ℕ → ℕ) := {k | ∀ i, 1 ≤ k i}

/-- Definitional formula for `MultipleZeta.RationalDeformation.infIndexSet`. -/
lemma infIndexSet_def : infIndexSet = {k : ℕ → ℕ | ∀ i, 1 ≤ k i} := rfl

/-- Membership characterization for `MultipleZeta.RationalDeformation.infIndexSet`. -/
@[simp, grind =]
lemma mem_infIndexSet_iff {k : ℕ → ℕ} : k ∈ infIndexSet ↔ ∀ i, 1 ≤ k i := Iff.rfl

/-- The set $\widehat{\mathcal{T}}_p$ of infinite integer sequences bounded below by `p`. -/
def infIndexSetGe (p : ℕ) : Set (ℕ → ℕ) := {k | ∀ i, p ≤ k i}

/-- Definitional formula for `MultipleZeta.RationalDeformation.infIndexSetGe`. -/
lemma infIndexSetGe_def (p : ℕ) : infIndexSetGe p = {k : ℕ → ℕ | ∀ i, p ≤ k i} := rfl

/-- Membership characterization for `MultipleZeta.RationalDeformation.infIndexSetGe`. -/
@[simp, grind =]
lemma mem_infIndexSetGe_iff {p : ℕ} {k : ℕ → ℕ} : k ∈ infIndexSetGe p ↔ ∀ i, p ≤ k i := Iff.rfl

/-- $\widehat{\mathcal{T}}_1 = \widehat{\mathcal{T}}$. -/
@[simp]
lemma infIndexSetGe_one : infIndexSetGe 1 = infIndexSet := rfl

/-- If $1 \le p$, then $\widehat{\mathcal{T}}_p \subseteq \widehat{\mathcal{T}}$. -/
lemma infIndexSetGe_subset_infIndexSet {p : ℕ} (hp : 1 ≤ p) : infIndexSetGe p ⊆ infIndexSet :=
  fun _ hk i ↦ le_trans hp (hk i)

/-- If $p \le q$, then $\widehat{\mathcal{T}}_q \subseteq \widehat{\mathcal{T}}_p$. -/
lemma infIndexSetGe_antitone {p q : ℕ} (hpq : p ≤ q) : infIndexSetGe q ⊆ infIndexSetGe p :=
  fun _ hk i ↦ le_trans hpq (hk i)

/-- The dyadic index set $\widehat{\mathcal{T}}^R$ of sequences in $\widehat{\mathcal{T}}$ with a
last entry $\ge 2$ followed exclusively by $1$'s. -/
def dyadicIndexSet : Set (ℕ → ℕ) :=
  {k ∈ infIndexSet | ∃ s, 2 ≤ k s ∧ ∀ i, s < i → k i = 1}

/-- Definitional formula for `MultipleZeta.RationalDeformation.dyadicIndexSet`. -/
lemma dyadicIndexSet_def :
    dyadicIndexSet = {k ∈ infIndexSet | ∃ s, 2 ≤ k s ∧ ∀ i, s < i → k i = 1} := rfl

/-- Membership characterization for `MultipleZeta.RationalDeformation.dyadicIndexSet`. -/
@[simp, grind =]
lemma mem_dyadicIndexSet_iff {k : ℕ → ℕ} :
    k ∈ dyadicIndexSet ↔ k ∈ infIndexSet ∧ ∃ s, 2 ≤ k s ∧ ∀ i, s < i → k i = 1 := Iff.rfl

/-- Inclusion $\widehat{\mathcal{T}}^R \subseteq \widehat{\mathcal{T}}$. -/
lemma dyadicIndexSet_subset_infIndexSet : dyadicIndexSet ⊆ infIndexSet := fun _ hk ↦ hk.1

/-- The admissible index set $\mathcal{T}$ of sequences in $\widehat{\mathcal{T}}$ with $k_0 \ge 2$
and, if $k_0 = 2$, some $s \ge 1$ with $k_s \ge 2$. -/
def admissibleInfIndexSet : Set (ℕ → ℕ) :=
  {k ∈ infIndexSet | 2 ≤ k 0 ∧ (k 0 = 2 → ∃ s, 1 ≤ s ∧ 2 ≤ k s)}

/-- Definitional formula for `MultipleZeta.RationalDeformation.admissibleInfIndexSet`. -/
lemma admissibleInfIndexSet_def :
    admissibleInfIndexSet = {k ∈ infIndexSet | 2 ≤ k 0 ∧ (k 0 = 2 → ∃ s, 1 ≤ s ∧ 2 ≤ k s)} := rfl

/-- Membership characterization for `MultipleZeta.RationalDeformation.admissibleInfIndexSet`. -/
@[simp, grind =]
lemma mem_admissibleInfIndexSet_iff {k : ℕ → ℕ} :
    k ∈ admissibleInfIndexSet ↔ k ∈ infIndexSet ∧ 2 ≤ k 0 ∧ (k 0 = 2 → ∃ s, 1 ≤ s ∧ 2 ≤ k s) :=
  Iff.rfl

/-- Inclusion $\mathcal{T} \subseteq \widehat{\mathcal{T}}$. -/
lemma admissibleInfIndexSet_subset_infIndexSet : admissibleInfIndexSet ⊆ infIndexSet :=
  fun _ hk ↦ hk.1

/-- Inclusion $\widehat{\mathcal{T}}_2 \subseteq \mathcal{T}$. -/
lemma infIndexSetGe_two_subset_admissible : infIndexSetGe 2 ⊆ admissibleInfIndexSet :=
  fun _ hk ↦ ⟨infIndexSetGe_subset_infIndexSet (by decide) hk, hk 0, fun _ ↦ ⟨1, le_rfl, hk 1⟩⟩

/-- Constant sequence $(1, 1, 1, \dots)$. -/
def constOneSeq : ℕ → ℕ := fun _ ↦ 1

/-- Definitional formula for `MultipleZeta.RationalDeformation.constOneSeq`. -/
lemma constOneSeq_def : constOneSeq = fun _ : ℕ ↦ 1 := rfl

/-- Pointwise evaluation of `constOneSeq`. -/
@[simp, grind =]
lemma constOneSeq_apply (i : ℕ) : constOneSeq i = 1 := rfl

/-- `constOneSeq` belongs to $\widehat{\mathcal{T}}$. -/
lemma constOneSeq_mem_infIndexSet : constOneSeq ∈ infIndexSet := fun _ ↦ le_rfl

/-- `constOneSeq` does not belong to $\widehat{\mathcal{T}}^R$. -/
lemma constOneSeq_notMem_dyadicIndexSet : constOneSeq ∉ dyadicIndexSet := by
  rintro ⟨_, s, hs, _⟩; simp at hs

/-- `constOneSeq` does not belong to $\mathcal{T}$. -/
lemma constOneSeq_notMem_admissibleInfIndexSet : constOneSeq ∉ admissibleInfIndexSet := by
  rintro ⟨_, h0, _⟩; simp at h0

/-- Constant sequence $(2, 2, 2, \dots)$. -/
def constTwoSeq : ℕ → ℕ := fun _ ↦ 2

/-- Definitional formula for `MultipleZeta.RationalDeformation.constTwoSeq`. -/
lemma constTwoSeq_def : constTwoSeq = fun _ : ℕ ↦ 2 := rfl

/-- Pointwise evaluation of `constTwoSeq`. -/
@[simp, grind =]
lemma constTwoSeq_apply (i : ℕ) : constTwoSeq i = 2 := rfl

/-- `constTwoSeq` belongs to $\widehat{\mathcal{T}}_2$. -/
lemma constTwoSeq_mem_infIndexSetGe_two : constTwoSeq ∈ infIndexSetGe 2 := fun _ ↦ le_rfl

/-- `constTwoSeq` belongs to $\widehat{\mathcal{T}}$. -/
lemma constTwoSeq_mem_infIndexSet : constTwoSeq ∈ infIndexSet :=
  infIndexSetGe_subset_infIndexSet (by decide) constTwoSeq_mem_infIndexSetGe_two

/-- `constTwoSeq` belongs to $\mathcal{T}$. -/
lemma constTwoSeq_mem_admissibleInfIndexSet : constTwoSeq ∈ admissibleInfIndexSet :=
  infIndexSetGe_two_subset_admissible constTwoSeq_mem_infIndexSetGe_two

/-- Prefix sum $\sum_{i=0}^{r-1} k_i$ of a sequence `k : ℕ → ℕ`. -/
def prefixSumSeq (k : ℕ → ℕ) (r : ℕ) : ℕ := ∑ i ∈ Finset.range r, k i

/-- Definitional formula for `MultipleZeta.RationalDeformation.prefixSumSeq`. -/
lemma prefixSumSeq_def :
    prefixSumSeq = fun (k : ℕ → ℕ) (r : ℕ) ↦ ∑ i ∈ Finset.range r, k i := rfl

/-- Pointwise evaluation formula for `prefixSumSeq`. -/
lemma prefixSumSeq_apply (k : ℕ → ℕ) (r : ℕ) :
    prefixSumSeq k r = ∑ i ∈ Finset.range r, k i := rfl

/-- Empty prefix sum is $0$. -/
@[simp, grind =]
lemma prefixSumSeq_zero (k : ℕ → ℕ) : prefixSumSeq k 0 = 0 := by simp [prefixSumSeq]

/-- Succ-step recurrence for `prefixSumSeq`. -/
@[simp, grind =]
lemma prefixSumSeq_succ (k : ℕ → ℕ) (r : ℕ) :
    prefixSumSeq k (r + 1) = prefixSumSeq k r + k r := by simp [prefixSumSeq, Finset.sum_range_succ]

/-- Prefix sums of `constOneSeq` equal the length. -/
@[simp]
lemma prefixSumSeq_constOneSeq (r : ℕ) : prefixSumSeq constOneSeq r = r := by simp [prefixSumSeq]

/-- Prefix sums of `constTwoSeq` equal `2 * r`. -/
@[simp]
lemma prefixSumSeq_constTwoSeq (r : ℕ) : prefixSumSeq constTwoSeq r = 2 * r := by
  simp [prefixSumSeq, mul_comm]

/-- Splitting `prefixSumSeq` at index `r`. -/
lemma prefixSumSeq_add (k : ℕ → ℕ) (r s : ℕ) :
    prefixSumSeq k (r + s) = prefixSumSeq k r + prefixSumSeq (fun i ↦ k (r + i)) s := by
  simp [prefixSumSeq, Finset.sum_range_add]

/-- Agreement of two sequences on `< r` implies equal `r`-th prefix sums. -/
lemma prefixSumSeq_congr {k l : ℕ → ℕ} {r : ℕ} (h : ∀ i < r, k i = l i) :
    prefixSumSeq k r = prefixSumSeq l r :=
  Finset.sum_congr rfl fun i hi ↦ h i (Finset.mem_range.mp hi)

/-- For `k ∈ infIndexSet`, `r ≤ prefixSumSeq k r`. -/
lemma le_prefixSumSeq_of_mem {k : ℕ → ℕ} (hk : k ∈ infIndexSet) (r : ℕ) :
    r ≤ prefixSumSeq k r := by
  induction r with
  | zero => simp
  | succ r ih => rw [prefixSumSeq_succ]; have := hk r; omega

/-- For `k ∈ infIndexSetGe p`, `p * r ≤ prefixSumSeq k r`. -/
lemma mul_le_prefixSumSeq_of_mem_ge {p : ℕ} {k : ℕ → ℕ} (hk : k ∈ infIndexSetGe p) (r : ℕ) :
    p * r ≤ prefixSumSeq k r := by
  induction r with
  | zero => simp
  | succ r ih => rw [prefixSumSeq_succ, Nat.mul_succ]; exact Nat.add_le_add ih (hk r)

/-- For `k ∈ infIndexSet`, `prefixSumSeq k` is strictly monotone. -/
lemma prefixSumSeq_strictMono_of_mem {k : ℕ → ℕ} (hk : k ∈ infIndexSet) :
    StrictMono (prefixSumSeq k) :=
  strictMono_nat_of_lt_succ fun r ↦ by rw [prefixSumSeq_succ]; have := hk r; omega

/-- Sequence extending a finite prefix `u : List ℕ` by a constant tail `c`. -/
def tailConstSeq (u : List ℕ) (c : ℕ) : ℕ → ℕ :=
  fun i ↦ if h : i < u.length then u[i]'h else c

/-- Definitional formula for `MultipleZeta.RationalDeformation.tailConstSeq`. -/
lemma tailConstSeq_def :
    tailConstSeq = fun (u : List ℕ) (c : ℕ) (i : ℕ) ↦
      if h : i < u.length then u[i]'h else c := rfl

/-- Pointwise evaluation of `tailConstSeq`. -/
lemma tailConstSeq_apply (u : List ℕ) (c i : ℕ) :
    tailConstSeq u c i = if h : i < u.length then u[i]'h else c := rfl

/-- Evaluation of `tailConstSeq` on indices within the prefix. -/
@[simp]
lemma tailConstSeq_of_lt {u : List ℕ} {c i : ℕ} (hi : i < u.length) :
    tailConstSeq u c i = u[i]'hi := dite_eq_left hi

/-- Evaluation of `tailConstSeq` on the constant tail. -/
@[simp]
lemma tailConstSeq_of_le {u : List ℕ} {c i : ℕ} (hi : u.length ≤ i) :
    tailConstSeq u c i = c := dite_eq_right (Nat.not_lt_of_ge hi)

/-- `tailConstSeq [] c` is the constant sequence `c`. -/
@[simp]
lemma tailConstSeq_nil (c : ℕ) : tailConstSeq [] c = fun _ ↦ c :=
  funext fun _ ↦ dite_eq_right (Nat.not_lt_zero _)

/-- `tailConstSeq u c` belongs to $\widehat{\mathcal{T}}_p$ when `c ≥ p` and all entries of `u`
are `≥ p`. -/
lemma tailConstSeq_mem_infIndexSetGe {u : List ℕ} {c p : ℕ} (hu : ∀ x ∈ u, p ≤ x) (hc : p ≤ c) :
    tailConstSeq u c ∈ infIndexSetGe p := fun i ↦ by
  by_cases hi : i < u.length
  · rw [tailConstSeq_of_lt hi]; exact hu _ (List.getElem_mem hi)
  · rw [tailConstSeq_of_le (Nat.le_of_not_lt hi)]; exact hc

/-- `tailConstSeq u c` belongs to $\widehat{\mathcal{T}}$ when `c ≥ 1` and all entries of `u` are
`≥ 1`. -/
lemma tailConstSeq_mem_infIndexSet {u : List ℕ} {c : ℕ} (hu : ∀ x ∈ u, 1 ≤ x) (hc : 1 ≤ c) :
    tailConstSeq u c ∈ infIndexSet := tailConstSeq_mem_infIndexSetGe hu hc

/-- Canonical dyadic representative $(u_0, \dots, u_{r-2}, u_{r-1} + 1, 1, 1, \dots)$ associated
to a finite list `u : List ℕ` (defaulting to `constOneSeq` on `[]`). -/
def dyadicFinRep (u : List ℕ) : ℕ → ℕ :=
  fun i ↦ if h : i < u.length then (if i + 1 = u.length then u[i]'h + 1 else u[i]'h) else 1

/-- Definitional formula for `MultipleZeta.RationalDeformation.dyadicFinRep`. -/
lemma dyadicFinRep_def :
    dyadicFinRep = fun (u : List ℕ) (i : ℕ) ↦
      if h : i < u.length then (if i + 1 = u.length then u[i]'h + 1 else u[i]'h) else 1 := rfl

/-- Pointwise evaluation of `dyadicFinRep`. -/
lemma dyadicFinRep_apply (u : List ℕ) (i : ℕ) :
    dyadicFinRep u i =
      if h : i < u.length then (if i + 1 = u.length then u[i]'h + 1 else u[i]'h) else 1 := rfl

/-- `dyadicFinRep []` equals `constOneSeq`. -/
@[simp, grind =]
lemma dyadicFinRep_nil : dyadicFinRep [] = constOneSeq :=
  funext fun _ ↦ dite_eq_right (Nat.not_lt_zero _)

/-- On indices `i` with `i + 1 < u.length`, `dyadicFinRep u i = u[i]`. -/
lemma dyadicFinRep_of_lt_pred {u : List ℕ} {i : ℕ} (hi : i + 1 < u.length) :
    dyadicFinRep u i = u[i]'(Nat.lt_of_succ_lt hi) := by
  simp [dyadicFinRep, Nat.lt_of_succ_lt hi, Nat.ne_of_lt hi]

/-- At the last index `u.length - 1` of a nonempty list `u`, `dyadicFinRep` adds `1`. -/
lemma dyadicFinRep_last {u : List ℕ} (hu : u ≠ []) :
    dyadicFinRep u (u.length - 1) =
      u[u.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hu) zero_lt_one) + 1 := by
  have hpos := List.length_pos_of_ne_nil hu
  simp [dyadicFinRep, Nat.sub_lt hpos zero_lt_one, Nat.sub_add_cancel hpos]

/-- On the tail `u.length ≤ i`, `dyadicFinRep u i = 1`. -/
@[simp]
lemma dyadicFinRep_of_le {u : List ℕ} {i : ℕ} (hi : u.length ≤ i) :
    dyadicFinRep u i = 1 := dite_eq_right (Nat.not_lt_of_ge hi)

/-- `dyadicFinRep u` lies in $\widehat{\mathcal{T}}$ whenever all entries of `u` are `≥ 1`. -/
lemma dyadicFinRep_mem_infIndexSet {u : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) :
    dyadicFinRep u ∈ infIndexSet := fun i ↦ by
  by_cases hi : i < u.length
  · by_cases hlast : i + 1 = u.length
    · simp only [dyadicFinRep, hi, hlast, ↓reduceDIte, ↓reduceIte]; exact Nat.le_add_left 1 _
    · simp only [dyadicFinRep, hi, hlast, ↓reduceDIte, ↓reduceIte]; exact hu _ (List.getElem_mem hi)
  · simp [dyadicFinRep, hi]

/-- `dyadicFinRep u` belongs to $\widehat{\mathcal{T}}^R$ whenever `u ≠ []` and all entries of `u`
are `≥ 1`. -/
lemma dyadicFinRep_mem_dyadicIndexSet {u : List ℕ} (hu : u ≠ []) (hu1 : ∀ c ∈ u, 1 ≤ c) :
    dyadicFinRep u ∈ dyadicIndexSet := by
  have hpos := List.length_pos_of_ne_nil hu
  refine ⟨dyadicFinRep_mem_infIndexSet hu1, u.length - 1, ?_,
    fun i hi ↦ dyadicFinRep_of_le (by omega)⟩
  rw [dyadicFinRep_last hu]
  exact Nat.succ_le_succ (hu1 _ (List.getElem_mem (Nat.sub_lt hpos zero_lt_one)))

/-- For `u ≠ []` with entries `≥ 1`, `dyadicFinRep u ∈ admissibleInfIndexSet ↔ 2 ≤ u.head!`. -/
lemma dyadicFinRep_mem_admissibleInfIndexSet_iff {u : List ℕ} (hu : u ≠ [])
    (hu1 : ∀ c ∈ u, 1 ≤ c) : dyadicFinRep u ∈ admissibleInfIndexSet ↔ 2 ≤ u.head! := by
  rcases u with _ | ⟨a, as⟩
  · exact absurd rfl hu
  · cases as with
    | nil =>
      have ha1 := hu1 a (by simp)
      have h0 : dyadicFinRep [a] 0 = a + 1 := by simp [dyadicFinRep]
      simp only [List.head!_cons, mem_admissibleInfIndexSet_iff, dyadicFinRep_mem_infIndexSet hu1,
        true_and]
      constructor
      · rintro ⟨_, h2⟩; by_contra hlt; have ha_eq : a = 1 := by omega
        subst ha_eq; obtain ⟨s, hs1, hs2⟩ := h2 (by simp [h0])
        have := dyadicFinRep_of_le (u := [1]) (i := s) (by simp; omega); omega
      · intro ha2; exact ⟨by omega, fun h2 ↦ by omega⟩
    | cons b bs =>
      have h0 : dyadicFinRep (a :: b :: bs) 0 = a := by
        rw [dyadicFinRep_of_lt_pred (by simp)]; rfl
      have hlast : 2 ≤ dyadicFinRep (a :: b :: bs) (b :: bs).length := by
        have hlt : (b :: bs).length < (a :: b :: bs).length := by simp
        have h1 := hu1 _ (List.getElem_mem hlt)
        simp only [dyadicFinRep, hlt, show (b :: bs).length + 1 = (a :: b :: bs).length by simp,
          ↓reduceDIte, ↓reduceIte]
        omega
      simp only [List.head!_cons, mem_admissibleInfIndexSet_iff, dyadicFinRep_mem_infIndexSet hu1,
        true_and, h0]
      exact ⟨fun h ↦ h.1, fun ha2 ↦ ⟨ha2, fun _ ↦ ⟨(b :: bs).length, by simp, hlast⟩⟩⟩

end IndexSets

section RevLexOrder

/-- Reverse-lexicographic strict order $k \succ l$ on `ℕ → ℕ`: at the first differing coordinate
`r`, `k r < l r`. -/
def RevLexGt (k l : ℕ → ℕ) : Prop := ∃ r : ℕ, (∀ i < r, k i = l i) ∧ k r < l r

/-- Definitional equivalence for `MultipleZeta.RationalDeformation.RevLexGt`. -/
lemma revLexGt_def (k l : ℕ → ℕ) :
    RevLexGt k l ↔ ∃ r : ℕ, (∀ i < r, k i = l i) ∧ k r < l r := Iff.rfl

/-- `RevLexGt` is irreflexive. -/
lemma revLexGt_irrefl (k : ℕ → ℕ) : ¬ RevLexGt k k := by
  rintro ⟨r, _, hr⟩; exact Nat.lt_irrefl _ hr

/-- `RevLexGt` is asymmetric. -/
lemma revLexGt_asymm {k l : ℕ → ℕ} (hkl : RevLexGt k l) : ¬ RevLexGt l k := by
  obtain ⟨r₁, heq₁, hlt₁⟩ := hkl
  rintro ⟨r₂, heq₂, hlt₂⟩
  rcases lt_trichotomy r₁ r₂ with h | rfl | h
  · have := heq₂ r₁ h; omega
  · omega
  · have := heq₁ r₂ h; omega

/-- `RevLexGt` is transitive. -/
lemma revLexGt_trans {k l m : ℕ → ℕ} (hkl : RevLexGt k l) (hlm : RevLexGt l m) :
    RevLexGt k m := by
  obtain ⟨r₁, heq₁, hlt₁⟩ := hkl
  obtain ⟨r₂, heq₂, hlt₂⟩ := hlm
  rcases lt_trichotomy r₁ r₂ with h | rfl | h
  · exact ⟨r₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i (lt_trans hi h)),
      by rw [← heq₂ r₁ h]; exact hlt₁⟩
  · exact ⟨r₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i hi), lt_trans hlt₁ hlt₂⟩
  · exact ⟨r₂, fun i hi ↦ (heq₁ i (lt_trans hi h)).trans (heq₂ i hi), by rw [heq₁ r₂ h]; exact hlt₂⟩

/-- `RevLexGt` satisfies trichotomy on `ℕ → ℕ`. -/
theorem revLexGt_trichotomous (k l : ℕ → ℕ) : RevLexGt k l ∨ k = l ∨ RevLexGt l k := by
  classical
  by_cases hkl : k = l
  · exact Or.inr (Or.inl hkl)
  · have hex : ∃ i : ℕ, k i ≠ l i := by by_contra h; push Not at h; exact hkl (funext h)
    let r := Nat.find hex
    have hmin : ∀ i < r, k i = l i := fun i hi ↦ by by_contra hne; exact Nat.find_min hex hi hne
    rcases Nat.lt_or_gt_of_ne (Nat.find_spec hex) with hlt | hgt
    · exact Or.inl ⟨r, hmin, hlt⟩
    · exact Or.inr (Or.inr ⟨r, fun i hi ↦ (hmin i hi).symm, hgt⟩)

/-- Pointwise `≤` and inequality imply `RevLexGt`. -/
lemma revLexGt_of_le_ne {k l : ℕ → ℕ} (hle : ∀ i, k i ≤ l i) (hne : k ≠ l) : RevLexGt k l := by
  rcases revLexGt_trichotomous k l with h | rfl | ⟨r, _, hr⟩
  · exact h
  · exact absurd rfl hne
  · exact absurd (hle r) (Nat.not_le_of_gt hr)

/-- Sandwich property: any sequence `m` strictly between `a` and `b` in `RevLexGt` agrees with `a`
on every prefix where `a` and `b` agree. -/
lemma revLexGt_sandwich {a m b : ℕ → ℕ} {N : ℕ} (ham : RevLexGt a m) (hmb : RevLexGt m b)
    (hab : ∀ i < N, a i = b i) : ∀ i < N, m i = a i := by
  classical
  by_contra h; push Not at h
  let i₀ := Nat.find h
  obtain ⟨hi₀N, hi₀ne⟩ := Nat.find_spec h
  have hagree : ∀ j < i₀, a j = m j := fun j hj ↦ by
    by_contra hne; exact Nat.find_min h hj ⟨lt_trans hj hi₀N, Ne.symm hne⟩
  have h1 : a i₀ < m i₀ := by
    obtain ⟨r, heq, hlt⟩ := ham
    rcases lt_trichotomy r i₀ with hr | rfl | hr
    · exact absurd (hagree r hr) (Nat.ne_of_lt hlt)
    · exact hlt
    · exact absurd (heq i₀ hr).symm hi₀ne
  have h2 : m i₀ < b i₀ := by
    obtain ⟨r, heq, hlt⟩ := hmb
    rcases lt_trichotomy r i₀ with hr | rfl | hr
    · exact absurd ((hagree r hr).symm.trans (hab r (lt_trans hr hi₀N))) (Nat.ne_of_lt hlt)
    · exact hlt
    · exact absurd (heq i₀ hr) (fun h' ↦ hi₀ne (h'.trans (hab i₀ hi₀N).symm))
  have := hab i₀ hi₀N; omega

/-- For any `k ∈ infIndexSetGe p` and prefix length `r`, replacing the tail after `r` by constant
`p` yields a sequence `≥ k` in `RevLexGt` (or equal to `k`). -/
lemma revLexGt_tailConstSeq_of_mem_ge {p : ℕ} {k : ℕ → ℕ} (hk : k ∈ infIndexSetGe p) (r : ℕ) :
    let t := tailConstSeq (List.ofFn fun i : Fin r ↦ k i) p
    RevLexGt t k ∨ t = k := by
  intro t
  by_cases h : t = k
  · exact Or.inr h
  · refine Or.inl (revLexGt_of_le_ne (fun i ↦ ?_) h)
    change tailConstSeq (List.ofFn fun i : Fin r ↦ k i) p i ≤ k i
    by_cases hi : i < r
    · have hi' : i < (List.ofFn fun i : Fin r ↦ k i).length := by simpa using hi
      rw [tailConstSeq_of_lt hi', List.getElem_ofFn]
    · have hi' : (List.ofFn fun i : Fin r ↦ k i).length ≤ i := by simpa using Nat.le_of_not_lt hi
      rw [tailConstSeq_of_le hi']; exact hk i

/-- Extending a prefix of `k` by `k r + 1` and tail `1` yields a sequence strictly smaller than
`k` in `RevLexGt`. -/
lemma revLexGt_tailConstSeq_succ (k : ℕ → ℕ) (r : ℕ) :
    RevLexGt k (tailConstSeq ((List.ofFn fun i : Fin r ↦ k i) ++ [k r + 1]) 1) := by
  refine ⟨r, fun i hi ↦ ?_, ?_⟩
  · have hi' : i < (List.ofFn fun i : Fin r ↦ k i).length := by simpa using hi
    rw [tailConstSeq_of_lt (Nat.lt_trans hi' (by simp)), List.getElem_append_left hi',
      List.getElem_ofFn]
  · have hr : r < ((List.ofFn fun i : Fin r ↦ k i) ++ [k r + 1]).length := by simp
    rw [tailConstSeq_of_lt hr, List.getElem_append_right (by simp)]
    simp [List.length_ofFn]

/-- For a nonempty `u` and `l : ℕ`, `tailConstSeq (u ++ [l + 1]) 1` dominates `dyadicFinRep u`
in `RevLexGt`. -/
lemma revLexGt_tailConstSeq_dyadicFinRep {u : List ℕ} (hu : u ≠ []) (l : ℕ) :
    RevLexGt (tailConstSeq (u ++ [l + 1]) 1) (dyadicFinRep u) := by
  have hpos := List.length_pos_of_ne_nil hu
  refine ⟨u.length - 1, fun i hi ↦ ?_, ?_⟩
  · have hi_pred : i + 1 < u.length := by omega
    have hi_u := Nat.lt_of_succ_lt hi_pred
    rw [tailConstSeq_of_lt (Nat.lt_trans hi_u (by simp)), List.getElem_append_left hi_u,
      dyadicFinRep_of_lt_pred hi_pred]
  · have hlt := Nat.sub_lt hpos zero_lt_one
    rw [tailConstSeq_of_lt (Nat.lt_trans hlt (by simp)), List.getElem_append_left hlt,
      dyadicFinRep_last hu]
    exact Nat.lt_succ_self _

end RevLexOrder

section TauMap

/-- Binary series evaluation $\tau(k) = \sum_{r=0}^\infty 2^{-(k_0 + \dots + k_r)}$. -/
noncomputable def tau (k : ℕ → ℕ) : ℝ := ∑' r : ℕ, (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1)

/-- Definitional formula for `MultipleZeta.RationalDeformation.tau`. -/
lemma tau_def : tau = fun k : ℕ → ℕ ↦ ∑' r : ℕ, (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1) := rfl

/-- Pointwise evaluation formula for `MultipleZeta.RationalDeformation.tau`. -/
lemma tau_apply (k : ℕ → ℕ) : tau k = ∑' r : ℕ, (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1) := rfl

private lemma summable_half_pow_succ : Summable fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ (r + 1) := by
  simpa [pow_succ'] using
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left (2 : ℝ)⁻¹

private lemma tsum_half_pow_succ : (∑' r : ℕ, (2 : ℝ)⁻¹ ^ (r + 1)) = 1 := by
  have hgeom : (∑' r : ℕ, (2 : ℝ)⁻¹ ^ r) = 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)]; norm_num
  have hmul : (∑' r : ℕ, (2 : ℝ)⁻¹ ^ (r + 1)) = (2 : ℝ)⁻¹ * ∑' r : ℕ, (2 : ℝ)⁻¹ ^ r := by
    simp_rw [pow_succ']; exact tsum_mul_left
  rw [hmul, hgeom]; norm_num

/-- Summability of the defining series of `tau k` for `k ∈ infIndexSet`. -/
lemma summable_tau {k : ℕ → ℕ} (hk : k ∈ infIndexSet) :
    Summable fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) summable_half_pow_succ
  exact pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
    (le_prefixSumSeq_of_mem hk (r + 1))

private lemma summable_tau_of_tail_ge {k : ℕ → ℕ} {m : ℕ} (hm : ∀ i ≥ m, 1 ≤ k i) :
    Summable fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1) := by
  rw [← summable_nat_add_iff m]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) summable_half_pow_succ
  have hle : r + 1 ≤ prefixSumSeq k (r + m + 1) := by
    rw [add_comm r m, Nat.add_assoc, prefixSumSeq_add]
    exact Nat.le_trans (le_prefixSumSeq_of_mem (fun i ↦ hm _ (Nat.le_add_right m i)) (r + 1))
      (Nat.le_add_left _ _)
  exact pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) hle

/-- Evaluation $\tau(1, 1, 1, \dots) = 1$. -/
@[simp, grind =]
lemma tau_constOne : tau constOneSeq = 1 := by
  simpa [tau_apply, prefixSumSeq_constOneSeq] using tsum_half_pow_succ

/-- Evaluation $\tau(2, 2, 2, \dots) = 1/3$. -/
@[simp]
lemma tau_constTwo : tau constTwoSeq = 1 / 3 := by
  have hpow : (fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ prefixSumSeq constTwoSeq (r + 1)) =
      fun r : ℕ ↦ (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ r := by
    ext r; have hsq : ((2 : ℝ)⁻¹ ^ 2) = (4 : ℝ)⁻¹ := by norm_num
    rw [prefixSumSeq_constTwoSeq, pow_mul, hsq, pow_succ']
  rw [tau_apply, hpow, tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity) (by norm_num : (4 : ℝ)⁻¹ < 1)]
  norm_num

private lemma tau_split_of_summable {k : ℕ → ℕ}
    (hsum : Summable fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1)) (m : ℕ) :
    tau k = (∑ r ∈ Finset.range m, (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1)) +
      (2 : ℝ)⁻¹ ^ prefixSumSeq k m * tau (fun i ↦ k (m + i)) := by
  rw [tau_apply, ← Summable.sum_add_tsum_nat_add m hsum]
  congr 1; rw [tau_apply, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [add_comm i m, Nat.add_assoc, prefixSumSeq_add, pow_add]

/-- Splitting `tau k` after `m` terms. -/
lemma tau_split {k : ℕ → ℕ} (hk : k ∈ infIndexSet) (m : ℕ) :
    tau k = (∑ r ∈ Finset.range m, (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1)) +
      (2 : ℝ)⁻¹ ^ prefixSumSeq k m * tau (fun i ↦ k (m + i)) :=
  tau_split_of_summable (summable_tau hk) m

/-- Single-step recurrence for `tau`: $\tau(k) = 2^{-k_0}(1 + \tau(\mathrm{shift}\, k))$. -/
lemma tau_succ_shift {k : ℕ → ℕ} (hk : k ∈ infIndexSet) :
    tau k = (2 : ℝ)⁻¹ ^ k 0 * (1 + tau (fun i ↦ k (i + 1))) := by
  have h := tau_split hk 1
  simp only [Finset.sum_range_one, prefixSumSeq_zero, prefixSumSeq_succ, zero_add] at h
  rw [h, show (fun i ↦ k (1 + i)) = fun i ↦ k (i + 1) from funext fun i ↦ by rw [add_comm]]
  ring

private lemma tau_prefix_sum_eq {k l : ℕ → ℕ} {r : ℕ} (h : ∀ i < r, k i = l i) :
    ∑ i ∈ Finset.range r, (2 : ℝ)⁻¹ ^ prefixSumSeq k (i + 1) =
    ∑ i ∈ Finset.range r, (2 : ℝ)⁻¹ ^ prefixSumSeq l (i + 1) :=
  Finset.sum_congr rfl fun _ hi ↦ congrArg ((2 : ℝ)⁻¹ ^ ·) <|
    prefixSumSeq_congr fun j hj ↦
      h j (lt_of_lt_of_le hj (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))

/-- Evaluation of `tau (dyadicFinRep u)` as a finite dyadic sum for nonempty `u : List ℕ`. -/
lemma tau_dyadicFinRep {u : List ℕ} (hu : u ≠ []) :
    tau (dyadicFinRep u) =
      ∑ i ∈ Finset.range u.length, (2 : ℝ)⁻¹ ^ (∑ j ∈ Finset.range (i + 1), u[j]!) := by
  have hsum : Summable fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ prefixSumSeq (dyadicFinRep u) (r + 1) :=
    summable_tau_of_tail_ge fun i hi ↦ by rw [dyadicFinRep_of_le hi]
  have hsplit := tau_split_of_summable hsum u.length
  have htail_one : (fun i ↦ dyadicFinRep u (u.length + i)) = constOneSeq :=
    funext fun i ↦ dyadicFinRep_of_le (Nat.le_add_right u.length i)
  rw [hsplit, htail_one, tau_constOne, mul_one]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (List.length_pos_of_ne_nil hu))
  have hpre : ∀ r ≤ m, prefixSumSeq (dyadicFinRep u) r = ∑ j ∈ Finset.range r, u[j]! :=
    fun r hr ↦ Finset.sum_congr rfl fun j hj ↦ by
      have hj_lt : j + 1 < u.length := by have := Finset.mem_range.mp hj; omega
      rw [dyadicFinRep_of_lt_pred hj_lt, getElem!_pos u j (Nat.lt_of_succ_lt hj_lt)]
  have hlast : dyadicFinRep u m = u[m]! + 1 := by
    have hm_lt : m < u.length := by omega
    have hm_last : m + 1 = u.length := by omega
    simp only [dyadicFinRep, hm_lt, hm_last, ↓reduceDIte, ↓reduceIte, getElem!_pos u m hm_lt]
  have hfull : prefixSumSeq (dyadicFinRep u) (m + 1) = (∑ j ∈ Finset.range (m + 1), u[j]!) + 1 := by
    rw [prefixSumSeq_succ, Finset.sum_range_succ, hpre m le_rfl, hlast]; ring
  rw [hm, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_congr rfl fun r hr ↦ by
      rw [hpre (r + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))],
    hfull, pow_succ]
  ring

/-- Positivity of `tau k` for `k ∈ infIndexSet`. -/
lemma tau_pos_of_mem {k : ℕ → ℕ} (hk : k ∈ infIndexSet) : 0 < tau k :=
  lt_of_lt_of_le (by positivity) ((summable_tau hk).le_tsum 0 fun _ _ ↦ by positivity)

/-- Upper bound `tau k ≤ 1` for `k ∈ infIndexSet`. -/
lemma tau_le_one_of_mem {k : ℕ → ℕ} (hk : k ∈ infIndexSet) : tau k ≤ 1 := by
  rw [← tau_constOne, tau_apply, tau_apply]
  refine (summable_tau hk).tsum_le_tsum (fun r ↦ ?_) (summable_tau constOneSeq_mem_infIndexSet)
  rw [prefixSumSeq_constOneSeq]
  exact pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
    (le_prefixSumSeq_of_mem hk (r + 1))

/-- Upper bound `tau k ≤ 1 / 3` for `k ∈ infIndexSetGe 2`. -/
lemma tau_le_one_third_of_mem_ge_two {k : ℕ → ℕ} (hk : k ∈ infIndexSetGe 2) : tau k ≤ 1 / 3 := by
  rw [← tau_constTwo, tau_apply, tau_apply]
  refine (summable_tau (infIndexSetGe_subset_infIndexSet (by decide) hk)).tsum_le_tsum
    (fun r ↦ ?_) (summable_tau constTwoSeq_mem_infIndexSet)
  rw [prefixSumSeq_constTwoSeq]
  exact pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
    (mul_le_prefixSumSeq_of_mem_ge hk (r + 1))

/-- Order-reversing property of `tau` on $\widehat{\mathcal{T}}$: `RevLexGt k l ↔ tau l < tau k`. -/
theorem tau_lt_tau_iff {k l : ℕ → ℕ} (hk : k ∈ infIndexSet) (hl : l ∈ infIndexSet) :
    RevLexGt k l ↔ tau l < tau k := by
  have hfwd : ∀ {a b}, a ∈ infIndexSet → b ∈ infIndexSet → RevLexGt a b → tau b < tau a := by
    intro a b ha hb ⟨r, heq, hlt⟩
    rw [tau_split ha r, tau_split hb r, tau_prefix_sum_eq heq, prefixSumSeq_congr heq]
    have hlt_tail : tau (fun i ↦ b (r + i)) < tau (fun i ↦ a (r + i)) := by
      let a' := fun i ↦ a (r + i)
      let b' := fun i ↦ b (r + i)
      have ha' : a' ∈ infIndexSet := fun i ↦ ha (r + i)
      have hb' : b' ∈ infIndexSet := fun i ↦ hb (r + i)
      change tau b' < tau a'
      rw [tau_succ_shift ha', tau_succ_shift hb']
      have hpos_a' : (0 : ℝ) < tau fun i ↦ a' (i + 1) := tau_pos_of_mem fun i ↦ ha (r + (i + 1))
      have hle_b' : tau (fun i ↦ b' (i + 1)) ≤ 1 := tau_le_one_of_mem fun i ↦ hb (r + (i + 1))
      have hpos_b' : (0 : ℝ) < tau fun i ↦ b' (i + 1) := tau_pos_of_mem fun i ↦ hb (r + (i + 1))
      have hpow : (2 : ℝ)⁻¹ ^ b' 0 ≤ (2 : ℝ)⁻¹ ^ (a' 0 + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) hlt
      calc
        (2 : ℝ)⁻¹ ^ b' 0 * (1 + tau fun i ↦ b' (i + 1)) ≤ (2 : ℝ)⁻¹ ^ (a' 0 + 1) * 2 :=
          mul_le_mul hpow (by linarith) (by linarith) (by positivity)
        _ = (2 : ℝ)⁻¹ ^ a' 0 := by rw [pow_succ]; ring
        _ < (2 : ℝ)⁻¹ ^ a' 0 * (1 + tau fun i ↦ a' (i + 1)) :=
          lt_mul_of_one_lt_right (by positivity) (by linarith)
    have hpos_pow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ prefixSumSeq b r := by positivity
    exact add_lt_add_right (mul_lt_mul_of_pos_left hlt_tail hpos_pow) _
  refine ⟨hfwd hk hl, fun hlt ↦ ?_⟩
  rcases revLexGt_trichotomous k l with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (lt_trans hlt (hfwd hl hk h)) (lt_irrefl _)

/-- Injectivity of `tau` on $\widehat{\mathcal{T}}$. -/
lemma tau_injOn : Set.InjOn tau infIndexSet := by
  intro k hk l hl hEq
  rcases revLexGt_trichotomous k l with h | rfl | h
  · exact absurd ((tau_lt_tau_iff hk hl).mp h) (by rw [hEq]; exact lt_irrefl _)
  · rfl
  · exact absurd ((tau_lt_tau_iff hl hk).mp h) (by rw [hEq]; exact lt_irrefl _)

/-- Strict upper bound `tau k < 1` for `k ∈ dyadicIndexSet`. -/
lemma tau_lt_one_of_dyadic {k : ℕ → ℕ} (hk : k ∈ dyadicIndexSet) : tau k < 1 := by
  rw [← tau_constOne]
  refine (tau_lt_tau_iff constOneSeq_mem_infIndexSet hk.1).mp
    (revLexGt_of_le_ne (fun i ↦ hk.1 i) fun hEq ↦ constOneSeq_notMem_dyadicIndexSet (hEq ▸ hk))

private noncomputable def tauStepK (x : ℝ) : ℕ := Nat.log 2 ⌊x⁻¹⌋₊ + 1
private noncomputable def tauStepRem (x : ℝ) : ℝ := (2 : ℝ) ^ tauStepK x * x - 1

private lemma tauStep_bounds {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (2 : ℝ) ^ (tauStepK x - 1) * x ≤ 1 ∧ 1 < (2 : ℝ) ^ tauStepK x * x ∧
      tauStepRem x ∈ Ioc (0 : ℝ) 1 := by
  have hfl_ne : ⌊x⁻¹⌋₊ ≠ 0 := by
    have : 0 < ⌊x⁻¹⌋₊ := Nat.floor_pos.mpr ((one_le_inv₀ hx.1).mpr hx.2)
    omega
  have hpow_le : (2 : ℝ) ^ (tauStepK x - 1) ≤ x⁻¹ := by
    calc
      (2 : ℝ) ^ (tauStepK x - 1) = ((2 ^ Nat.log 2 ⌊x⁻¹⌋₊ : ℕ) : ℝ) := by
        simp [tauStepK]
      _ ≤ (⌊x⁻¹⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.pow_log_le_self 2 hfl_ne)
      _ ≤ x⁻¹ := Nat.floor_le (inv_nonneg.mpr hx.1.le)
  have hle : (2 : ℝ) ^ (tauStepK x - 1) * x ≤ 1 :=
    (mul_le_mul_of_nonneg_right hpow_le hx.1.le).trans_eq (inv_mul_cancel₀ hx.1.ne')
  have hnat_lt : (⌊x⁻¹⌋₊ + 1 : ℕ) ≤ 2 ^ tauStepK x := by
    simpa [tauStepK] using Nat.lt_pow_succ_log_self one_lt_two ⌊x⁻¹⌋₊
  have hinv_lt : x⁻¹ < (2 : ℝ) ^ tauStepK x :=
    (Nat.lt_floor_add_one x⁻¹).trans_le (by exact_mod_cast hnat_lt)
  have hgt : 1 < (2 : ℝ) ^ tauStepK x * x :=
    (inv_mul_cancel₀ hx.1.ne').symm.trans_lt (mul_lt_mul_of_pos_right hinv_lt hx.1)
  have hpow2 : (2 : ℝ) ^ tauStepK x * x = 2 * ((2 : ℝ) ^ (tauStepK x - 1) * x) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by simp [tauStepK])]
  exact ⟨hle, hgt, by rw [tauStepRem]; linarith, by rw [tauStepRem]; linarith⟩

private lemma tau_surjOn : Set.SurjOn tau infIndexSet (Ioc (0 : ℝ) 1) := by
  intro x hx
  let seqRem : ℕ → ℝ := fun n ↦ tauStepRem^[n] x
  let k : ℕ → ℕ := fun n ↦ tauStepK (seqRem n)
  have hk : k ∈ infIndexSet := fun n ↦ by simp [k, tauStepK]
  have hrem_mem : ∀ n : ℕ, seqRem n ∈ Ioc (0 : ℝ) 1 := by
    intro n; induction n with
    | zero => exact hx
    | succ n ih =>
      change tauStepRem^[n + 1] x ∈ Ioc (0 : ℝ) 1
      rw [Function.iterate_succ_apply']; exact (tauStep_bounds ih).2.2
  have hexp : ∀ n : ℕ, x = (∑ r ∈ Finset.range n, (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1)) +
      (2 : ℝ)⁻¹ ^ prefixSumSeq k n * seqRem n := by
    intro n; induction n with
    | zero => simp [seqRem]
    | succ n ih =>
      have hstep : seqRem n = (2 : ℝ)⁻¹ ^ k n * (1 + seqRem (n + 1)) := by
        have hrem_eq : seqRem (n + 1) = (2 : ℝ) ^ k n * seqRem n - 1 := by
          change tauStepRem^[n + 1] x = (2 : ℝ) ^ tauStepK (seqRem n) * seqRem n - 1
          rw [Function.iterate_succ_apply', tauStepRem]
        have hpos : (2 : ℝ) ^ k n ≠ 0 := by positivity
        rw [hrem_eq, inv_pow]; field_simp [hpos]; ring
      rw [Finset.sum_range_succ, prefixSumSeq_succ, pow_add, ih]
      nth_rw 1 [hstep]; ring
  have hrem_tendsto :
      Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ prefixSumSeq k n * seqRem n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1))
      (fun n ↦ mul_nonneg (by positivity) (hrem_mem n).1.le) (fun n ↦ ?_)
    have h1 := pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
      (le_prefixSumSeq_of_mem hk n)
    exact (mul_le_mul_of_nonneg_left (hrem_mem n).2 (by positivity)).trans (by simpa using h1)
  have hsum_tendsto : Tendsto (fun n ↦
      (∑ r ∈ Finset.range n, (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1)) +
        (2 : ℝ)⁻¹ ^ prefixSumSeq k n * seqRem n) atTop (𝓝 (tau k + 0)) :=
    (summable_tau hk).tendsto_sum_tsum_nat.add hrem_tendsto
  have hconst_tendsto : Tendsto (fun n ↦
      (∑ r ∈ Finset.range n, (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1)) +
        (2 : ℝ)⁻¹ ^ prefixSumSeq k n * seqRem n) atTop (𝓝 x) :=
    tendsto_const_nhds.congr fun n ↦ hexp n
  exact ⟨k, hk, by linarith [tendsto_nhds_unique hconst_tendsto hsum_tendsto]⟩

/-- $\tau : \widehat{\mathcal{T}} \to (0, 1]$ is a bijection. -/
theorem tau_bijOn : Set.BijOn tau infIndexSet (Ioc (0 : ℝ) 1) :=
  ⟨fun _ hk ↦ ⟨tau_pos_of_mem hk, tau_le_one_of_mem hk⟩, tau_injOn, tau_surjOn⟩

/-- Canonical inverse $\tau^{-1} : \mathbb{R} \to (\mathbb{N} \to \mathbb{N})$ of `tau` on
$(0, 1]$, defaulting to `constOneSeq` outside $(0, 1]$. -/
noncomputable def tauInv (x : ℝ) : ℕ → ℕ :=
  if 0 < x ∧ x ≤ 1 then Function.invFunOn tau infIndexSet x else constOneSeq

/-- Definitional formula for `MultipleZeta.RationalDeformation.tauInv`. -/
lemma tauInv_def :
    tauInv = fun x : ℝ ↦
      if 0 < x ∧ x ≤ 1 then Function.invFunOn tau infIndexSet x else constOneSeq := rfl

/-- Pointwise evaluation formula for `MultipleZeta.RationalDeformation.tauInv`. -/
lemma tauInv_apply (x : ℝ) :
    tauInv x = if 0 < x ∧ x ≤ 1 then Function.invFunOn tau infIndexSet x else constOneSeq := rfl

/-- Outside $(0, 1]$, `tauInv` defaults to `constOneSeq`. -/
lemma tauInv_of_notMem {x : ℝ} (hx : x ∉ Ioc (0 : ℝ) 1) : tauInv x = constOneSeq :=
  ite_eq_right hx

/-- Every value of `tauInv` lies in $\widehat{\mathcal{T}}$. -/
lemma tauInv_mem_infIndexSet (x : ℝ) : tauInv x ∈ infIndexSet := by
  by_cases hx : 0 < x ∧ x ≤ 1
  · rw [tauInv_apply, ite_eq_left hx]; exact tau_bijOn.surjOn.mapsTo_invFunOn hx
  · rw [tauInv_apply, ite_eq_right hx]; exact constOneSeq_mem_infIndexSet

/-- Right-inverse identity $\tau(\tau^{-1}(x)) = x$ for $x \in (0, 1]$. -/
@[simp]
lemma tau_tauInv {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : tau (tauInv x) = x := by
  have hx' : 0 < x ∧ x ≤ 1 := hx
  rw [tauInv_apply, ite_eq_left hx']; exact tau_bijOn.surjOn.rightInvOn_invFunOn hx

/-- Left-inverse identity $\tau^{-1}(\tau(k)) = k$ for $k \in \widehat{\mathcal{T}}$. -/
@[simp]
lemma tauInv_tau {k : ℕ → ℕ} (hk : k ∈ infIndexSet) : tauInv (tau k) = k := by
  have hx : 0 < tau k ∧ tau k ≤ 1 := tau_bijOn.mapsTo hk
  rw [tauInv_apply, ite_eq_left hx]; exact tau_bijOn.injOn.leftInvOn_invFunOn hk

/-- $\tau^{-1}(1) = (1, 1, 1, \dots)$. -/
@[simp, grind =]
lemma tauInv_one : tauInv 1 = constOneSeq := by
  calc tauInv 1 = tauInv (tau constOneSeq) := by rw [tau_constOne]
    _ = constOneSeq := tauInv_tau constOneSeq_mem_infIndexSet

/-- Order-reversing property of `tauInv` on $(0, 1]$: `x < y ↔ RevLexGt (tauInv y) (tauInv x)`. -/
theorem revLexGt_tauInv_iff {x y : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hy : y ∈ Ioc (0 : ℝ) 1) :
    x < y ↔ RevLexGt (tauInv y) (tauInv x) := by
  rw [tau_lt_tau_iff (tauInv_mem_infIndexSet y) (tauInv_mem_infIndexSet x),
    tau_tauInv hx, tau_tauInv hy]

end TauMap

section DyadicCharacterization

private lemma mem_dyadicIndexSet_of_tail_one {k : ℕ → ℕ} (hk : k ∈ infIndexSet)
    (hne : k ≠ constOneSeq) {m : ℕ} (htail : ∀ i, m ≤ i → k i = 1) : k ∈ dyadicIndexSet := by
  have hex : ∃ i ∈ Finset.range m, 2 ≤ k i := by
    by_contra hnone; push Not at hnone; apply hne; ext i
    by_cases hi : i < m
    · have := hnone i (Finset.mem_range.mpr hi); have := hk i; simp; omega
    · exact htail i (Nat.le_of_not_lt hi)
  let S := (Finset.range m).filter (fun i ↦ 2 ≤ k i)
  obtain ⟨i₀, hi₀, h2⟩ := hex
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, h2⟩⟩
  let s := S.max' hS
  refine ⟨hk, s, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun i hi ↦ ?_⟩
  by_cases him : i < m
  · have hns : i ∉ S := fun h ↦ Nat.not_lt_of_ge (Finset.le_max' S i h) hi
    have hlt : ¬ 2 ≤ k i := fun h2' ↦ hns (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, h2'⟩)
    have := hk i; omega
  · exact htail i (Nat.le_of_not_lt him)

private lemma exists_dyadicFinRep_of_mem_dyadicIndexSet {k : ℕ → ℕ} (hk : k ∈ dyadicIndexSet) :
    ∃ u : List ℕ, u ≠ [] ∧ (∀ c ∈ u, 1 ≤ c) ∧ k = dyadicFinRep u := by
  obtain ⟨hk1, s, hs2, htail⟩ := hk
  let u : List ℕ := List.ofFn fun i : Fin (s + 1) ↦ if i.1 = s then k s - 1 else k i.1
  have hu_ne : u ≠ [] := fun h ↦ by have := congrArg List.length h; simp [u] at this
  have hu1 : ∀ c ∈ u, 1 ≤ c := fun c hc ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    by_cases his : i.1 = s
    · simp only [his, ↓reduceIte]; omega
    · simp only [his, ↓reduceIte]; exact hk1 i.1
  refine ⟨u, hu_ne, hu1, funext fun i ↦ ?_⟩
  rcases lt_trichotomy i s with his | rfl | his
  · rw [dyadicFinRep_of_lt_pred (by simp [u]; omega)]
    dsimp only [u]
    rw [List.getElem_ofFn]
    simp [Nat.ne_of_lt his]
  · have hs_len : i + 1 = u.length := by simp [u]
    have hs_lt : i < u.length := by omega
    have hu_i : u[i]'hs_lt = k i - 1 := by
      dsimp only [u]; rw [List.getElem_ofFn]; simp
    simp only [dyadicFinRep, hs_lt, hs_len, ↓reduceDIte, ↓reduceIte, hu_i]
    omega
  · rw [dyadicFinRep_of_le (by simp [u]; omega), htail i his]

/-- Equality of `dyadicFinRep u` and `dyadicFinRep v` forces `u = v` whenever all entries are
`≥ 1`. -/
lemma eq_of_dyadicFinRep_eq {u v : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) (hv : ∀ c ∈ v, 1 ≤ c)
    (h : dyadicFinRep u = dyadicFinRep v) : u = v := by
  have hlen_le : ∀ {a b : List ℕ}, (∀ c ∈ a, 1 ≤ c) → (∀ c ∈ b, 1 ≤ c) →
      dyadicFinRep a = dyadicFinRep b → a.length ≤ b.length := by
    intro a b ha hb hab
    by_contra hgt; have hlt := Nat.lt_of_not_ge hgt
    have ha_ne := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hlt1 := Nat.sub_lt (List.length_pos_of_ne_nil ha_ne) zero_lt_one
    have h1 := dyadicFinRep_last ha_ne
    have h2 := dyadicFinRep_of_le (u := b) (i := a.length - 1) (by omega)
    have hge1 := ha _ (List.getElem_mem hlt1)
    have hcon := congr_fun hab (a.length - 1); omega
  have hlen : u.length = v.length := le_antisymm (hlen_le hu hv h) (hlen_le hv hu h.symm)
  refine List.ext_getElem hlen fun i hi hi' ↦ ?_
  have hcon := congr_fun h i
  by_cases hlast : i + 1 = u.length
  · simp only [dyadicFinRep, hi, hlast, ← hlen, ↓reduceDIte, ↓reduceIte] at hcon; omega
  · simp only [dyadicFinRep, hi, hlast, ← hlen, ↓reduceDIte, ↓reduceIte] at hcon; exact hcon

/-- Injectivity of `dyadicFinRep` on finite lists with entries `≥ 1`. -/
lemma dyadicFinRep_injOn : Set.InjOn dyadicFinRep {u : List ℕ | ∀ c ∈ u, 1 ≤ c} :=
  fun _ hu _ hv h ↦ eq_of_dyadicFinRep_eq hu hv h

/-- Characterization of $\widehat{\mathcal{T}}^R \cap \mathcal{T}$ via `dyadicFinRep`. -/
lemma dyadicIndexSet_inter_admissibleInfIndexSet {k : ℕ → ℕ} :
    k ∈ dyadicIndexSet ∩ admissibleInfIndexSet ↔
      ∃ u : List ℕ, u ≠ [] ∧ 2 ≤ u.head! ∧ (∀ c ∈ u, 1 ≤ c) ∧ k = dyadicFinRep u := by
  constructor
  · rintro ⟨hk_dyad, hk_adm⟩
    obtain ⟨u, hu_ne, hu1, rfl⟩ := exists_dyadicFinRep_of_mem_dyadicIndexSet hk_dyad
    exact ⟨u, hu_ne, (dyadicFinRep_mem_admissibleInfIndexSet_iff hu_ne hu1).mp hk_adm, hu1, rfl⟩
  · rintro ⟨u, hu_ne, hhead, hu1, rfl⟩
    exact ⟨dyadicFinRep_mem_dyadicIndexSet hu_ne hu1,
      (dyadicFinRep_mem_admissibleInfIndexSet_iff hu_ne hu1).mpr hhead⟩

/-- Exact characterization of $\tau(\widehat{\mathcal{T}}^R)$ as the dyadic rationals in
$(0, 1)$. -/
theorem tau_image_dyadicIndexSet :
    tau '' dyadicIndexSet = {x ∈ Ioo (0 : ℝ) 1 | ∃ l m : ℕ, (2 : ℝ) ^ l * x = (m : ℝ)} := by
  ext x; constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨tau_pos_of_mem hk.1, tau_lt_one_of_dyadic hk⟩, ?_⟩
    obtain ⟨u, hu_ne, _, rfl⟩ := exists_dyadicFinRep_of_mem_dyadicIndexSet hk
    let l : ℕ := ∑ j ∈ Finset.range u.length, u[j]!
    let m : ℕ := ∑ i ∈ Finset.range u.length, 2 ^ (l - ∑ j ∈ Finset.range (i + 1), u[j]!)
    refine ⟨l, m, ?_⟩
    rw [tau_dyadicFinRep hu_ne, Finset.mul_sum]
    rw [show (m : ℝ) = ∑ i ∈ Finset.range u.length,
        (2 : ℝ) ^ (l - ∑ j ∈ Finset.range (i + 1), u[j]!) by simp [m]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : ∑ j ∈ Finset.range (i + 1), u[j]! ≤ l :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
    have hpow : (2 : ℝ) ^ l =
        (2 : ℝ) ^ (l - ∑ j ∈ Finset.range (i + 1), u[j]!) *
          (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), u[j]!) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, inv_pow]
    have hpos : (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), u[j]!) ≠ 0 := by positivity
    field_simp [hpos]
  · rintro ⟨⟨hx0, hx1⟩, l, m, hlm⟩
    let k : ℕ → ℕ := tauInv x
    have hk : k ∈ infIndexSet := tauInv_mem_infIndexSet x
    have htau_k : tau k = x := tau_tauInv ⟨hx0, hx1.le⟩
    let k' : ℕ → ℕ := fun i ↦ k (l + i)
    have hk' : k' ∈ infIndexSet := fun i ↦ hk (l + i)
    have hmul : (2 : ℝ) ^ prefixSumSeq k l * x =
        (∑ r ∈ Finset.range l, (2 : ℝ) ^ (prefixSumSeq k l - prefixSumSeq k (r + 1))) + tau k' := by
      calc (2 : ℝ) ^ prefixSumSeq k l * x
          = (2 : ℝ) ^ prefixSumSeq k l * ((∑ r ∈ Finset.range l,
              (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1)) + (2 : ℝ)⁻¹ ^ prefixSumSeq k l * tau k') := by
            rw [← htau_k, tau_split hk l]
        _ = (∑ r ∈ Finset.range l,
              (2 : ℝ) ^ prefixSumSeq k l * (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1)) +
              ((2 : ℝ) ^ prefixSumSeq k l * (2 : ℝ)⁻¹ ^ prefixSumSeq k l) * tau k' := by
            rw [mul_add, Finset.mul_sum, mul_assoc]
        _ = _ := by
            rw [inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
            congr 1
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr_le := (prefixSumSeq_strictMono_of_mem hk).monotone
              (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
            have hpow : (2 : ℝ) ^ prefixSumSeq k l =
                (2 : ℝ) ^ (prefixSumSeq k l - prefixSumSeq k (r + 1)) *
                  (2 : ℝ) ^ prefixSumSeq k (r + 1) := by
              rw [← pow_add, Nat.sub_add_cancel hr_le]
            rw [hpow, inv_pow]
            have hpos : (2 : ℝ) ^ prefixSumSeq k (r + 1) ≠ 0 := by positivity
            field_simp [hpos]
    let N₁ : ℕ := 2 ^ (prefixSumSeq k l - l) * m
    let N₂ : ℕ := ∑ r ∈ Finset.range l, 2 ^ (prefixSumSeq k l - prefixSumSeq k (r + 1))
    have hN₁ : (N₁ : ℝ) = (2 : ℝ) ^ prefixSumSeq k l * x := by
      have hpow : (2 : ℝ) ^ prefixSumSeq k l = (2 : ℝ) ^ (prefixSumSeq k l - l) * (2 : ℝ) ^ l := by
        rw [← pow_add, Nat.sub_add_cancel (le_prefixSumSeq_of_mem hk l)]
      rw [hpow, mul_assoc, hlm]; simp [N₁]
    have hN₂ : (N₂ : ℝ) =
        ∑ r ∈ Finset.range l, (2 : ℝ) ^ (prefixSumSeq k l - prefixSumSeq k (r + 1)) := by simp [N₂]
    rw [← hN₁, ← hN₂] at hmul
    have hpos_k' := tau_pos_of_mem hk'
    have hle_k' := tau_le_one_of_mem hk'
    have hlt_N : N₂ < N₁ := Nat.cast_lt.mp (show (N₂ : ℝ) < (N₁ : ℝ) by linarith)
    have hle_N : N₁ ≤ N₂ + 1 := Nat.cast_le.mp (show (N₁ : ℝ) ≤ ((N₂ + 1 : ℕ) : ℝ) by
      push_cast; linarith)
    have htau_k'_one : tau k' = 1 := by
      have hNeq : N₁ = N₂ + 1 := by omega
      rw [show tau k' = (N₁ : ℝ) - (N₂ : ℝ) by linarith, hNeq]; push_cast; ring
    have hk'_one : k' = constOneSeq :=
      tau_injOn hk' constOneSeq_mem_infIndexSet (htau_k'_one.trans tau_constOne.symm)
    have htail1 : ∀ i, l ≤ i → k i = 1 := fun i hi ↦ by
      simpa [k', Nat.add_sub_of_le hi] using congr_fun hk'_one (i - l)
    have hk_ne : k ≠ constOneSeq := fun hEq ↦ by
      have : x = 1 := by rw [← htau_k, hEq, tau_constOne]
      linarith
    exact ⟨k, mem_dyadicIndexSet_of_tail_one hk hk_ne htail1, htau_k⟩

/-- Countability of $\tau(\widehat{\mathcal{T}}^R)$. -/
theorem countable_tau_dyadicIndexSet : (tau '' dyadicIndexSet).Countable := by
  rw [tau_image_dyadicIndexSet]
  refine Countable.mono ?_ (countable_iUnion fun l : ℕ ↦
    countable_iUnion fun m : ℕ ↦ countable_singleton ((m : ℝ) / (2 : ℝ) ^ l))
  rintro x ⟨_, l, m, hlm⟩
  refine mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨m, ?_⟩⟩
  simp only [mem_singleton_iff]
  exact eq_div_of_mul_eq (by positivity) (by linarith)

/-- Density of $\tau(\widehat{\mathcal{T}}^R)$ in $[0, 1]$: every nonempty open subinterval
$(a, b) \subseteq (0, 1)$ contains a point of $\tau(\widehat{\mathcal{T}}^R)$. -/
theorem dense_tau_dyadicIndexSet :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ y ∈ tau '' dyadicIndexSet, a < y ∧ y < b := by
  intro a b ha0 hab hb1
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (2 / (b - a)) (by norm_num : (1 : ℝ) < 2)
  have h2lt : 2 < (2 : ℝ) ^ l * (b - a) := by
    rw [div_lt_iff₀ (sub_pos.mpr hab)] at hl; simpa [mul_comm] using hl
  have hpow : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  let m : ℕ := ⌊(2 : ℝ) ^ l * a⌋₊ + 1
  let y : ℝ := (m : ℝ) / (2 : ℝ) ^ l
  have hm_gt : (2 : ℝ) ^ l * a < (m : ℝ) := by push_cast [m]; exact Nat.lt_floor_add_one _
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ l * b := by
    have := Nat.floor_le (mul_nonneg hpow.le ha0); push_cast [m]; linarith
  have hay : a < y := (lt_div_iff₀ hpow).mpr (by linarith)
  have hyb : y < b := (div_lt_iff₀ hpow).mpr (by linarith)
  refine ⟨y, ?_, hay, hyb⟩
  rw [tau_image_dyadicIndexSet]
  refine ⟨⟨lt_of_le_of_lt ha0 hay, lt_of_lt_of_le hyb hb1⟩, l, m, ?_⟩
  simp only [y]; field_simp [hpow.ne']

end DyadicCharacterization

section PrefixStability

private lemma tailConstSeq_succ_mem_infIndexSet {k : ℕ → ℕ} (hk : k ∈ infIndexSet) (r : ℕ) :
    tailConstSeq ((List.ofFn fun i : Fin r ↦ k i) ++ [k r + 1]) 1 ∈ infIndexSet := by
  refine tailConstSeq_mem_infIndexSet (fun c hc ↦ ?_) le_rfl
  simp only [List.mem_append, List.mem_ofFn, List.mem_singleton] at hc
  rcases hc with ⟨i, rfl⟩ | rfl
  · exact hk i.1
  · exact Nat.le_add_left 1 _

private lemma tailConstSeq_succ_agree {k : ℕ → ℕ} (r : ℕ) :
    ∀ i < r, k i = tailConstSeq ((List.ofFn fun i : Fin r ↦ k i) ++ [k r + 1]) 1 i := by
  intro i hi
  have hi' : i < (List.ofFn fun i : Fin r ↦ k i).length := by simpa using hi
  rw [tailConstSeq_of_lt (Nat.lt_trans hi' (by simp)), List.getElem_append_left hi',
    List.getElem_ofFn]

/-- Quantitative difference bounds on $\widehat{\mathcal{T}}_2$: if `k, l ∈ infIndexSetGe 2` agree
strictly before `r₀` and `k r₀ < l r₀`, then
`1/3 * 2^(-prefixSumSeq k (r₀ + 1)) ≤ tau k - tau l ≤ 4/3 * 2^(-prefixSumSeq k (r₀ + 1))`. -/
theorem tau_sub_tau_bounds_ge_two {k l : ℕ → ℕ} (hk : k ∈ infIndexSetGe 2)
    (hl : l ∈ infIndexSetGe 2) {r₀ : ℕ} (hpre : ∀ i < r₀, k i = l i) (hlt : k r₀ < l r₀) :
    (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1) ≤ tau k - tau l ∧
      tau k - tau l ≤ (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1) := by
  have hk1 := infIndexSetGe_subset_infIndexSet (by decide) hk
  have hl1 := infIndexSetGe_subset_infIndexSet (by decide) hl
  rw [tau_split hk1 r₀, tau_split hl1 r₀, tau_prefix_sum_eq hpre, ← prefixSumSeq_congr hpre]
  have hsub :
      (∑ i ∈ Finset.range r₀, (2 : ℝ)⁻¹ ^ prefixSumSeq l (i + 1) +
        (2 : ℝ)⁻¹ ^ prefixSumSeq k r₀ * tau fun i ↦ k (r₀ + i)) -
      (∑ i ∈ Finset.range r₀, (2 : ℝ)⁻¹ ^ prefixSumSeq l (i + 1) +
        (2 : ℝ)⁻¹ ^ prefixSumSeq k r₀ * tau fun i ↦ l (r₀ + i)) =
      (2 : ℝ)⁻¹ ^ prefixSumSeq k r₀ * (tau (fun i ↦ k (r₀ + i)) - tau (fun i ↦ l (r₀ + i))) := by
    ring
  rw [hsub, prefixSumSeq_succ, pow_add]
  let k' := fun i ↦ k (r₀ + i)
  let l' := fun i ↦ l (r₀ + i)
  have hk' : k' ∈ infIndexSet := fun i ↦ hk1 (r₀ + i)
  have hl' : l' ∈ infIndexSet := fun i ↦ hl1 (r₀ + i)
  have hk'_pos : (0 : ℝ) < tau fun i ↦ k' (i + 1) :=
    tau_pos_of_mem fun i ↦ hk1 (r₀ + (i + 1))
  have hk'_le : tau (fun i ↦ k' (i + 1)) ≤ 1 / 3 :=
    tau_le_one_third_of_mem_ge_two fun i ↦ hk (r₀ + (i + 1))
  have hl'_pos : (0 : ℝ) < tau fun i ↦ l' (i + 1) :=
    tau_pos_of_mem fun i ↦ hl1 (r₀ + (i + 1))
  have hl'_le : tau (fun i ↦ l' (i + 1)) ≤ 1 / 3 :=
    tau_le_one_third_of_mem_ge_two fun i ↦ hl (r₀ + (i + 1))
  have hpow : (2 : ℝ)⁻¹ ^ l r₀ ≤ (2 : ℝ)⁻¹ ^ (k r₀ + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) hlt
  have htau_k'_ge : (2 : ℝ)⁻¹ ^ k r₀ ≤ tau k' := by
    rw [tau_succ_shift hk']; exact le_mul_of_one_le_right (by positivity) (by linarith)
  have htau_k'_le : tau k' ≤ (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ k r₀ := by
    rw [tau_succ_shift hk']
    have hk'0 : k' 0 = k r₀ := rfl
    have h1 : 1 + tau (fun i ↦ k' (i + 1)) ≤ 1 + 1 / 3 := by linarith
    calc (2 : ℝ)⁻¹ ^ k' 0 * (1 + tau fun i ↦ k' (i + 1))
        ≤ (2 : ℝ)⁻¹ ^ k' 0 * (1 + 1 / 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ k r₀ := by rw [hk'0]; ring
  have htau_l'_le : tau l' ≤ (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ k r₀ := by
    rw [tau_succ_shift hl']
    calc (2 : ℝ)⁻¹ ^ l r₀ * (1 + tau fun i ↦ l' (i + 1))
        ≤ (2 : ℝ)⁻¹ ^ (k r₀ + 1) * (1 + 1 / 3) :=
          mul_le_mul hpow (by linarith) (by positivity) (by positivity)
      _ = (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ k r₀ := by rw [pow_succ]; ring
  have htau_l'_pos : (0 : ℝ) < tau l' := tau_pos_of_mem hl'
  have hlo : (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ k r₀ ≤ tau k' - tau l' := by linarith
  have hhi : tau k' - tau l' ≤ (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ k r₀ := by linarith
  exact ⟨(by ring_nf : (1 / 3 : ℝ) * ((2 : ℝ)⁻¹ ^ prefixSumSeq k r₀ * (2 : ℝ)⁻¹ ^ k r₀) =
      (2 : ℝ)⁻¹ ^ prefixSumSeq k r₀ * ((1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ k r₀)).symm ▸
      mul_le_mul_of_nonneg_left hlo (by positivity),
    (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq (by ring)⟩

/-- Prefix stability of `tauInv` at any point of $(0, 1] \setminus \tau(\widehat{\mathcal{T}}^R)$,
including left convergence at $x_0 = 1$. -/
theorem eventually_tauInv_eq_prefix_of_notMem_dyadic {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioc (0 : ℝ) 1 \ tau '' dyadicIndexSet) (r : ℕ) :
    ∃ δ > (0 : ℝ), ∀ y ∈ Ioc (0 : ℝ) 1, |y - x₀| < δ → ∀ i < r, tauInv y i = tauInv x₀ i := by
  let k := tauInv x₀
  have hk : k ∈ infIndexSet := tauInv_mem_infIndexSet x₀
  have htau_k : tau k = x₀ := tau_tauInv hx₀.1
  let b := tailConstSeq ((List.ofFn fun i : Fin r ↦ k i) ++ [k r + 1]) 1
  have hb : b ∈ infIndexSet := tailConstSeq_succ_mem_infIndexSet hk r
  have hkb_agree : ∀ i < r, k i = b i := tailConstSeq_succ_agree r
  have hkb_lt : tau b < x₀ := htau_k ▸ (tau_lt_tau_iff hk hb).mp (revLexGt_tailConstSeq_succ k r)
  by_cases hx₀_one : x₀ = 1
  · subst hx₀_one
    refine ⟨1 - tau b, sub_pos.mpr hkb_lt, fun y hy hyd i hi ↦ ?_⟩
    rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · rfl
    · have hby : tau b < y := by linarith [(abs_lt.mp hyd).1]
      have hkm : RevLexGt k (tauInv y) :=
        (tau_lt_tau_iff hk (tauInv_mem_infIndexSet y)).mpr
          (by rw [tau_tauInv hy, htau_k]; exact hy1)
      have hmb : RevLexGt (tauInv y) b :=
        (tau_lt_tau_iff (tauInv_mem_infIndexSet y) hb).mpr (by rw [tau_tauInv hy]; exact hby)
      exact revLexGt_sandwich hkm hmb hkb_agree i hi
  · let a := tailConstSeq (List.ofFn fun i : Fin r ↦ k i) 1
    have ha : a ∈ infIndexSet := tailConstSeq_mem_infIndexSet
      (fun c hc ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc; exact hk i.1) le_rfl
    have hak_ne : a ≠ k := fun hEq ↦ by
      have htail1 : ∀ i, r ≤ i → k i = 1 := fun i hi ↦ by
        have hEq_i := congr_fun hEq i
        dsimp only [a] at hEq_i
        rw [tailConstSeq_of_le (by simpa using hi)] at hEq_i; exact hEq_i.symm
      have hk_ne : k ≠ constOneSeq := fun hk1 ↦
        hx₀_one (by rw [← htau_k, hk1, tau_constOne])
      exact hx₀.2 ⟨k, mem_dyadicIndexSet_of_tail_one hk hk_ne htail1, htau_k⟩
    have hak_gt : RevLexGt a k :=
      (revLexGt_tailConstSeq_of_mem_ge (p := 1) hk r).resolve_right hak_ne
    have hka_lt : x₀ < tau a := htau_k ▸ (tau_lt_tau_iff ha hk).mp hak_gt
    have hak_agree : ∀ i < r, a i = k i := fun i hi ↦ by
      have hi' : i < (List.ofFn fun j : Fin r ↦ k j).length := by simpa using hi
      dsimp only [a]; rw [tailConstSeq_of_lt hi', List.getElem_ofFn]
    refine ⟨min (tau a - x₀) (x₀ - tau b), lt_min (sub_pos.mpr hka_lt) (sub_pos.mpr hkb_lt),
      fun y hy hyd i hi ↦ ?_⟩
    have hlo : tau b < y := by
      linarith [(abs_lt.mp hyd).1, min_le_right (tau a - x₀) (x₀ - tau b)]
    have hhi : y < tau a := by
      linarith [(abs_lt.mp hyd).2, min_le_left (tau a - x₀) (x₀ - tau b)]
    have ham : RevLexGt a (tauInv y) :=
      (tau_lt_tau_iff ha (tauInv_mem_infIndexSet y)).mpr (by rw [tau_tauInv hy]; exact hhi)
    have hmb : RevLexGt (tauInv y) b :=
      (tau_lt_tau_iff (tauInv_mem_infIndexSet y) hb).mpr (by rw [tau_tauInv hy]; exact hlo)
    exact (revLexGt_sandwich ham hmb
      (fun j hj ↦ (hak_agree j hj).trans (hkb_agree j hj)) i hi).trans (hak_agree i hi)

/-- Left-side prefix stabilization at a dyadic point `x₀ = tau (dyadicFinRep u)`. -/
theorem eventually_tauInv_eq_left_dyadic {u : List ℕ} (hu : u ≠ []) (hu1 : ∀ c ∈ u, 1 ≤ c)
    (l : ℕ) :
    ∃ δ > (0 : ℝ), ∀ y : ℝ, tau (dyadicFinRep u) - δ < y → y < tau (dyadicFinRep u) → 0 < y →
      ∀ i < u.length + l, tauInv y i = dyadicFinRep u i := by
  let k := dyadicFinRep u
  have hk : k ∈ infIndexSet := dyadicFinRep_mem_infIndexSet hu1
  have hk_lt1 : tau k < 1 := tau_lt_one_of_dyadic (dyadicFinRep_mem_dyadicIndexSet hu hu1)
  let b := tailConstSeq ((List.ofFn fun i : Fin (u.length + l) ↦ k i) ++ [k (u.length + l) + 1]) 1
  have hb : b ∈ infIndexSet := tailConstSeq_succ_mem_infIndexSet hk (u.length + l)
  have hbk_lt : tau b < tau k :=
    (tau_lt_tau_iff hk hb).mp (revLexGt_tailConstSeq_succ k (u.length + l))
  refine ⟨tau k - tau b, sub_pos.mpr hbk_lt, fun y hlo hhi hy0 i hi ↦ ?_⟩
  have hy_mem : y ∈ Ioc (0 : ℝ) 1 := ⟨hy0, (lt_trans hhi hk_lt1).le⟩
  have hkm : RevLexGt k (tauInv y) :=
    (tau_lt_tau_iff hk (tauInv_mem_infIndexSet y)).mpr (by rw [tau_tauInv hy_mem]; exact hhi)
  have hmb : RevLexGt (tauInv y) b :=
    (tau_lt_tau_iff (tauInv_mem_infIndexSet y) hb).mpr (by rw [tau_tauInv hy_mem]; linarith)
  exact revLexGt_sandwich hkm hmb (tailConstSeq_succ_agree (u.length + l)) i hi

/-- Right-side prefix stabilization at a dyadic point `x₀ = tau (dyadicFinRep u)`. -/
theorem eventually_tauInv_eq_right_dyadic {u : List ℕ} (hu : u ≠ []) (hu1 : ∀ c ∈ u, 1 ≤ c)
    (l : ℕ) :
    ∃ δ > (0 : ℝ), ∀ y : ℝ, tau (dyadicFinRep u) < y → y < tau (dyadicFinRep u) + δ → y ≤ 1 →
      (∀ i < u.length, tauInv y i = u[i]!) ∧ l < tauInv y u.length := by
  let k := dyadicFinRep u
  have hk : k ∈ infIndexSet := dyadicFinRep_mem_infIndexSet hu1
  let a := tailConstSeq (u ++ [l + 1]) 1
  have ha : a ∈ infIndexSet := tailConstSeq_mem_infIndexSet (fun c hc ↦ by
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hu1 c hc
    · exact Nat.le_add_left 1 _) le_rfl
  have hka_lt : tau k < tau a := (tau_lt_tau_iff ha hk).mp (revLexGt_tailConstSeq_dyadicFinRep hu l)
  have hpos := List.length_pos_of_ne_nil hu
  have hak_agree : ∀ i < u.length - 1, a i = k i := fun i hi ↦ by
    have hi_u : i < u.length := by omega
    dsimp only [a, k]
    rw [tailConstSeq_of_lt (Nat.lt_trans hi_u (by simp)), List.getElem_append_left hi_u,
      dyadicFinRep_of_lt_pred (by omega)]
  refine ⟨tau a - tau k, sub_pos.mpr hka_lt, fun y hlo hhi hy1 ↦ ?_⟩
  have hy_mem : y ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans (tau_pos_of_mem hk) hlo, hy1⟩
  let m := tauInv y
  have hm : m ∈ infIndexSet := tauInv_mem_infIndexSet y
  have htau_m : tau m = y := tau_tauInv hy_mem
  have ham : RevLexGt a m := (tau_lt_tau_iff ha hm).mpr (by rw [htau_m]; linarith)
  have hmk : RevLexGt m k := (tau_lt_tau_iff hm hk).mpr (by rw [htau_m]; exact hlo)
  have hm_pre := revLexGt_sandwich ham hmk hak_agree
  have hlt1 := Nat.sub_lt hpos zero_lt_one
  have ha_last : a (u.length - 1) = u[u.length - 1]! := by
    dsimp only [a]
    rw [tailConstSeq_of_lt (Nat.lt_trans hlt1 (by simp)), List.getElem_append_left hlt1,
      getElem!_pos u (u.length - 1) hlt1]
  have hk_last : k (u.length - 1) = u[u.length - 1]! + 1 := by
    dsimp only [k]
    rw [dyadicFinRep_last hu, getElem!_pos u (u.length - 1) hlt1]
  have hm_last_ge : u[u.length - 1]! ≤ m (u.length - 1) := by
    by_contra hlt_m
    exact revLexGt_asymm ham ⟨u.length - 1, fun i hi ↦ (hm_pre i hi).trans rfl,
      by rw [ha_last]; exact Nat.lt_of_not_ge hlt_m⟩
  have hm_last_le : m (u.length - 1) ≤ u[u.length - 1]! + 1 := by
    by_contra hgt_m
    exact revLexGt_asymm hmk
      ⟨u.length - 1, fun i hi ↦ (hak_agree i hi).symm.trans (hm_pre i hi).symm,
        by rw [hk_last]; exact Nat.lt_of_not_ge hgt_m⟩
  have hm_last_ne : m (u.length - 1) ≠ u[u.length - 1]! + 1 := fun hm_eq ↦ by
    refine revLexGt_asymm hmk (revLexGt_of_le_ne (fun i ↦ ?_) fun hEq ↦ ?_)
    · rcases lt_trichotomy i (u.length - 1) with hi | rfl | hi
      · rw [← hak_agree i hi, hm_pre i hi]
      · rw [hk_last, hm_eq]
      · dsimp only [k]
        rw [dyadicFinRep_of_le (by omega)]
        exact hm i
    · have : tau k = y := by rw [hEq, htau_m]
      linarith
  have hm_all : ∀ i < u.length, m i = u[i]! := fun i hi ↦ by
    rcases lt_or_eq_of_le (show i ≤ u.length - 1 by omega) with hi_pred | rfl
    · dsimp only [a] at hm_pre
      rw [hm_pre i hi_pred, tailConstSeq_of_lt (Nat.lt_trans hi (by simp)),
        List.getElem_append_left hi, getElem!_pos u i hi]
    · omega
  have hm_r : l + 1 ≤ m u.length := by
    by_contra hlt_r
    refine revLexGt_asymm ham ⟨u.length, fun i hi ↦ ?_, ?_⟩
    · dsimp only [a]
      rw [tailConstSeq_of_lt (Nat.lt_trans hi (by simp)), List.getElem_append_left hi,
        ← getElem!_pos u i hi, ← hm_all i hi]
    · dsimp only [a]
      rw [tailConstSeq_of_lt (by simp), List.getElem_append_right le_rfl]
      simpa using Nat.lt_of_not_ge hlt_r
  change (∀ i < u.length, m i = u[i]!) ∧ l < m u.length
  exact ⟨hm_all, by omega⟩

end PrefixStability

end Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation
