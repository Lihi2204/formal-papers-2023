module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Classification of
   Elements of Function Space $F(\mathbb{R},\mathbb{R})$", arXiv:2308.06297 (v1),
   https://arxiv.org/abs/2308.06297, DOI: https://doi.org/10.3390/math11173715. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2308_06297.Defs
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.RatLemmas

/-!
# Preliminaries: Set Theory, Function-Space Cardinalities, and Hamel Dimension

This module formalizes all set-theoretic, linear-algebraic, and Cantor-set preliminary propositions
of Section 2 of `arXiv:2308.06297v1`.

## Main declarations

* `Papers.arxiv_2308_06297.prop_card_dichotomy`: four-way cardinality classification of any
  `A : Set ℝ` (Proposition 2.1).
* `Papers.arxiv_2308_06297.prop_propcard_one`, `Papers.arxiv_2308_06297.prop_propcard_two`:
  uncountable disjoint-union pigeonhole and cardinality monotonicity on subsets of $\mathbb{R}$
  (Proposition 2.3).
* `Papers.arxiv_2308_06297.cantorIntervalLeft`,
  `Papers.arxiv_2308_06297.cantorIntervalRight`,
  `Papers.arxiv_2308_06297.preCantorSet_eq_iUnion_Icc`,
  `Papers.arxiv_2308_06297.card_uncountable_subsets_cantorSet`: finite-stage interval
  decomposition of the ternary Cantor set and cardinality $2^{\mathfrak{c}}$ of its continuum-size
  subsets (Proposition 2.4 and Remark 2.5).
* `Papers.arxiv_2308_06297.differentiabilitySet_cantorFunction`,
  `Papers.arxiv_2308_06297.diffFuncSpace_ssubset_contFuncSpace`,
  `Papers.arxiv_2308_06297.contFuncSpace_ssubset_realFuncSpace`,
  `Papers.arxiv_2308_06297.card_realFuncSpace`,
  `Papers.arxiv_2308_06297.card_contFuncSpace`,
  `Papers.arxiv_2308_06297.card_diffFuncSpace`: exact differentiability locus of the Cantor
  function, strict inclusions, and cardinalities $2^{\mathfrak{c}}, \mathfrak{c}, \mathfrak{c}$
  of $F(\mathbb{R}, \mathbb{R})$, $C(\mathbb{R}, \mathbb{R})$, and $D(\mathbb{R}, \mathbb{R})$
  (Proposition 2.8).
* `Papers.arxiv_2308_06297.rank_realFuncSpace`: $\dim_{\mathbb{R}} F(\mathbb{R}, \mathbb{R}) =
  2^{\mathfrak{c}}$ (Proposition 2.9).

## Source correspondence

* `main.tex` (`arXiv:2308.06297v1`):
  - `\label{prop.card}`: `prop_card_dichotomy`.
  - `\label{prop.propcard}`: `prop_propcard_one`, `prop_propcard_two`.
  - `\label{prop.propcantor}`: `cantorIntervalLeft`, `cantorIntervalRight`,
    `preCantorSet_eq_iUnion_Icc`.
  - `\label{CantorUncSubset}`: `card_uncountable_subsets_cantorSet`.
  - `\label{prop.funcspace.relat}`: `diffFuncSpace_ssubset_contFuncSpace`,
    `contFuncSpace_ssubset_realFuncSpace`, `card_realFuncSpace`, `card_contFuncSpace`,
    `card_diffFuncSpace`.
  - `\label{prop.funcspace.dim}`: `rank_realFuncSpace`.

## Formalization Notes

In Proposition 2.4 (`\label{prop.propcantor}`, line 106), the index range for the $2^n$ intervals
$I_{n,k}$ is misprinted as $1 \le k \le n$ rather than $1 \le k \le 2^n$ (correctly written as
$k = 1, \dots, 2^n$ in Definition 2.12). Here `preCantorSet_eq_iUnion_Icc` uses `k : Fin (2 ^ n)`.
-/

public section

open Cardinal Filter Set Topology
open scoped Cardinal Matrix

namespace Papers.arxiv_2308_06297

/-! ### Set-theoretic cardinality preliminaries (Propositions 2.1 and 2.3) -/

/-- Proposition 2.1: every subset `A : Set ℝ` is either empty, non-empty
finite, denumerable, or uncountable, corresponding to the four values of `cardClass A`. -/
theorem prop_card_dichotomy (A : Set ℝ) :
    (A = ∅ ∧ cardClass A = .empty) ∨
    ((A.Nonempty ∧ A.Finite) ∧ cardClass A = .nonemptyFinite) ∨
    ((A.Countable ∧ A.Infinite) ∧ cardClass A = .denumerable) ∨
    (¬ A.Countable ∧ cardClass A = .uncountable) := by
  cases h : cardClass A with
  | empty => exact Or.inl ⟨(cardClass_eq_empty_iff A).mp h, rfl⟩
  | nonemptyFinite => exact Or.inr (Or.inl ⟨(cardClass_eq_nonemptyFinite_iff A).mp h, rfl⟩)
  | denumerable => exact Or.inr (Or.inr (Or.inl ⟨(cardClass_eq_denumerable_iff A).mp h, rfl⟩))
  | uncountable => exact Or.inr (Or.inr (Or.inr ⟨(cardClass_eq_uncountable_iff A).mp h, rfl⟩))

/-- Proposition 2.3(i): if an uncountable subset `A : Set ℝ` is a
disjoint union `A₁ ∪ A₂`, then `A₁` is uncountable or `A₂` is uncountable. -/
theorem prop_propcard_one {A A₁ A₂ : Set ℝ} (hA : ¬ A.Countable) (_hdisj : Disjoint A₁ A₂)
    (hunion : A = A₁ ∪ A₂) : ¬ A₁.Countable ∨ ¬ A₂.Countable := by
  by_contra! h
  rw [hunion] at hA
  exact hA (h.1.union h.2)

/-- Proposition 2.3(ii): for `A ⊆ B` in `ℝ`,
`0 ≤ #A ≤ #B ≤ 𝔠`. -/
theorem prop_propcard_two {A B : Set ℝ} (hAB : A ⊆ B) :
    0 ≤ #A ∧ #A ≤ #B ∧ #B ≤ 𝔠 := by
  refine ⟨by simp, Cardinal.mk_le_mk_of_subset hAB, ?_⟩
  rw [← Cardinal.mk_real]
  exact Cardinal.mk_set_le B

/-! ### Ternary Cantor set interval decomposition (Proposition 2.4 & Remark 2.5) -/

/-- Left endpoint $a_{n,k}$ of the $k$-th closed interval ($0 \le k < 2^n$) in `preCantorSet n`. -/
noncomputable def cantorIntervalLeft : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k =>
    if k < 2 ^ n then cantorIntervalLeft n k / 3
    else (2 + cantorIntervalLeft n (k - 2 ^ n)) / 3

/-- Right endpoint $b_{n,k}$ of the $k$-th closed interval ($0 \le k < 2^n$) in
`preCantorSet n`. -/
noncomputable def cantorIntervalRight : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k =>
    if k < 2 ^ n then cantorIntervalRight n k / 3
    else (2 + cantorIntervalRight n (k - 2 ^ n)) / 3

/-- Each stage-$n$ Cantor interval has length $3^{-n}$. -/
theorem cantorIntervalRight_sub_left (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    cantorIntervalRight n k - cantorIntervalLeft n k = (1 / 3 : ℝ) ^ n := by
  induction n generalizing k with
  | zero =>
    simp [cantorIntervalRight, cantorIntervalLeft]
  | succ n ih =>
    simp only [cantorIntervalRight, cantorIntervalLeft]
    split_ifs with hkn
    · rw [← sub_div, ih hkn, pow_succ]
      ring
    · have hk' : k - 2 ^ n < 2 ^ n := by
        rw [pow_succ, mul_two] at hk
        omega
      rw [show (2 + cantorIntervalRight n (k - 2 ^ n)) / 3 -
          (2 + cantorIntervalLeft n (k - 2 ^ n)) / 3 =
          (cantorIntervalRight n (k - 2 ^ n) - cantorIntervalLeft n (k - 2 ^ n)) / 3 by ring,
        ih hk', pow_succ]
      ring

/-- Endpoints of stage-$n$ Cantor intervals lie in `[0, 1]`. -/
theorem cantorInterval_mem_Icc (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    0 ≤ cantorIntervalLeft n k ∧ cantorIntervalRight n k ≤ 1 := by
  induction n generalizing k with
  | zero => simp [cantorIntervalLeft, cantorIntervalRight]
  | succ n ih =>
    simp only [cantorIntervalLeft, cantorIntervalRight]
    split_ifs with hkn
    · obtain ⟨h0, h1⟩ := ih hkn
      exact ⟨by linarith, by linarith⟩
    · have hk' : k - 2 ^ n < 2 ^ n := by
        rw [pow_succ, mul_two] at hk
        omega
      obtain ⟨h0, h1⟩ := ih hk'
      exact ⟨by linarith, by linarith⟩

/-- Stage-$n$ Cantor intervals are strictly ordered from left to right. -/
theorem cantorIntervalRight_lt_left (n : ℕ) {k₁ k₂ : ℕ} (hk₁₂ : k₁ < k₂) (hk₂ : k₂ < 2 ^ n) :
    cantorIntervalRight n k₁ < cantorIntervalLeft n k₂ := by
  induction n generalizing k₁ k₂ with
  | zero => omega
  | succ n ih =>
    have hk₁ : k₁ < 2 ^ (n + 1) := lt_trans hk₁₂ hk₂
    simp only [cantorIntervalLeft, cantorIntervalRight]
    by_cases h1 : k₁ < 2 ^ n <;> by_cases h2 : k₂ < 2 ^ n
    · simp only [h1, h2, ↓reduceIte]
      linarith [ih hk₁₂ h2]
    · simp only [h1, h2, ↓reduceIte]
      obtain ⟨_, hb1⟩ := cantorInterval_mem_Icc n h1
      have hk2' : k₂ - 2 ^ n < 2 ^ n := by
        rw [pow_succ, mul_two] at hk₂
        omega
      obtain ⟨ha2, _⟩ := cantorInterval_mem_Icc n hk2'
      linarith
    · omega
    · simp only [h1, h2, ↓reduceIte]
      have hk1' : k₁ - 2 ^ n < 2 ^ n := by
        rw [pow_succ, mul_two] at hk₁
        omega
      have hk2' : k₂ - 2 ^ n < 2 ^ n := by
        rw [pow_succ, mul_two] at hk₂
        omega
      linarith [ih (by omega : k₁ - 2 ^ n < k₂ - 2 ^ n) hk2']

/-- Proposition 2.4: `preCantorSet n` is the union of the $2^n$
disjoint closed intervals `[cantorIntervalLeft n k, cantorIntervalRight n k]`. -/
theorem preCantorSet_eq_iUnion_Icc (n : ℕ) :
    preCantorSet n =
      ⋃ k : Fin (2 ^ n), Set.Icc (cantorIntervalLeft n k) (cantorIntervalRight n k) := by
  induction n with
  | zero =>
    ext x
    simp [preCantorSet_zero, cantorIntervalLeft, cantorIntervalRight]
  | succ n ih =>
    ext x
    rw [preCantorSet_succ, ih, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · rw [Set.mem_iUnion] at hy
        obtain ⟨⟨k, hk⟩, hya, hyb⟩ := hy
        have hk' : k < 2 ^ (n + 1) :=
          lt_trans hk (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
        refine ⟨⟨k, hk'⟩, ?_⟩
        simp only [cantorIntervalLeft, cantorIntervalRight, hk, ↓reduceIte, Set.mem_Icc]
        exact ⟨by linarith, by linarith⟩
      · rw [Set.mem_iUnion] at hy
        obtain ⟨⟨k, hk⟩, hya, hyb⟩ := hy
        have hk' : k + 2 ^ n < 2 ^ (n + 1) := by
          rw [pow_succ, mul_two]
          omega
        have hnot : ¬ (k + 2 ^ n < 2 ^ n) := by omega
        refine ⟨⟨k + 2 ^ n, hk'⟩, ?_⟩
        simp only [cantorIntervalLeft, cantorIntervalRight, hnot, ↓reduceIte, Nat.add_sub_cancel,
          Set.mem_Icc]
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨⟨k, hk⟩, hxa, hxb⟩
      simp only [cantorIntervalLeft, cantorIntervalRight] at hxa hxb
      by_cases hkn : k < 2 ^ n
      · simp only [hkn, ↓reduceIte] at hxa hxb
        left
        refine ⟨3 * x, Set.mem_iUnion.mpr ⟨⟨k, hkn⟩, ⟨by linarith, by linarith⟩⟩, by ring⟩
      · simp only [hkn, ↓reduceIte] at hxa hxb
        have hk' : k - 2 ^ n < 2 ^ n := by
          rw [pow_succ, mul_two] at hk
          omega
        right
        refine ⟨3 * x - 2, Set.mem_iUnion.mpr ⟨⟨k - 2 ^ n, hk'⟩,
          ⟨by linarith, by linarith⟩⟩, by ring⟩

/-- The cardinality of the ternary Cantor set is $\mathfrak{c}$. -/
theorem card_cantorSet : #cantorSet = 𝔠 := by
  rw [Cardinal.eq.mpr ⟨cantorSetEquivNatToBool⟩, Cardinal.mk_arrow]
  simp [Cardinal.two_power_aleph0]

/-- Helper: the left third `cantorSet ∩ Icc 0 (1 / 3)` has cardinality $\mathfrak{c}$. -/
private lemma card_cantorSet_inter_left : #(cantorSet ∩ Set.Icc (0 : ℝ) (1 / 3) : Set ℝ) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · exact le_trans (Cardinal.mk_le_mk_of_subset Set.inter_subset_left) card_cantorSet.le
  · rw [← card_cantorSet]
    have hsplit : ∀ z : ℝ, z ∈ cantorSet ↔
        z ∈ (· / 3) '' cantorSet ∪ (fun t ↦ (2 + t) / 3) '' cantorSet :=
      Set.ext_iff.mp cantorSet_eq_union_halves
    refine Cardinal.mk_le_of_injective (f := fun x : cantorSet ↦
      (⟨(x : ℝ) / 3, by
        refine ⟨(hsplit _).mpr (Or.inl ⟨(x : ℝ), x.2, rfl⟩), ?_⟩
        obtain ⟨h0, h1⟩ := cantorSet_subset_unitInterval x.2
        exact ⟨by linarith, by linarith⟩⟩ : (cantorSet ∩ Set.Icc (0 : ℝ) (1 / 3) : Set ℝ))) ?_
    intro x y h
    have hxy : (x : ℝ) / 3 = (y : ℝ) / 3 := congrArg Subtype.val h
    exact Subtype.ext (by linarith)

/-- Helper: the right third `cantorSet ∩ Icc (2 / 3) 1` has cardinality $\mathfrak{c}$. -/
private lemma card_cantorSet_inter_right : #(cantorSet ∩ Set.Icc (2 / 3 : ℝ) 1 : Set ℝ) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · exact le_trans (Cardinal.mk_le_mk_of_subset Set.inter_subset_left) card_cantorSet.le
  · rw [← card_cantorSet]
    have hsplit : ∀ z : ℝ, z ∈ cantorSet ↔
        z ∈ (· / 3) '' cantorSet ∪ (fun t ↦ (2 + t) / 3) '' cantorSet :=
      Set.ext_iff.mp cantorSet_eq_union_halves
    refine Cardinal.mk_le_of_injective (f := fun x : cantorSet ↦
      (⟨(2 + (x : ℝ)) / 3, by
        refine ⟨(hsplit _).mpr (Or.inr ⟨(x : ℝ), x.2, rfl⟩), ?_⟩
        obtain ⟨h0, h1⟩ := cantorSet_subset_unitInterval x.2
        exact ⟨by linarith, by linarith⟩⟩ : (cantorSet ∩ Set.Icc (2 / 3 : ℝ) 1 : Set ℝ))) ?_
    intro x y h
    have hxy : (2 + (x : ℝ)) / 3 = (2 + (y : ℝ)) / 3 := congrArg Subtype.val h
    exact Subtype.ext (by linarith)

/-- Remark 2.5: the collection of subsets of the Cantor set of
cardinality $\mathfrak{c}$ has cardinality $2^{\mathfrak{c}}$. -/
theorem card_uncountable_subsets_cantorSet :
    #{A : Set ℝ // A ⊆ cantorSet ∧ #A = 𝔠} = 2 ^ 𝔠 := by
  refine le_antisymm ?_ ?_
  · have hinj : Function.Injective (fun A : {A : Set ℝ // A ⊆ cantorSet ∧ #A = 𝔠} ↦
        ({x : cantorSet | (x : ℝ) ∈ A.1} : Set cantorSet)) := by
      intro A B h
      ext x
      exact ⟨fun hx ↦ (Set.ext_iff.mp h ⟨x, A.2.1 hx⟩).mp hx,
        fun hx ↦ (Set.ext_iff.mp h ⟨x, B.2.1 hx⟩).mpr hx⟩
    calc #{A : Set ℝ // A ⊆ cantorSet ∧ #A = 𝔠}
      _ ≤ #(Set cantorSet) := Cardinal.mk_le_of_injective hinj
      _ = 2 ^ #cantorSet := Cardinal.mk_set
      _ = 2 ^ 𝔠 := by rw [card_cantorSet]
  · let L : Set ℝ := cantorSet ∩ Set.Icc 0 (1 / 3)
    let R : Set ℝ := cantorSet ∩ Set.Icc (2 / 3) 1
    have hLR : Disjoint L R := by
      rw [Set.disjoint_left]
      intro x hxL hxR
      linarith [hxL.2.2, hxR.2.1]
    have hRcard : #(Set R) = 2 ^ 𝔠 := by
      rw [Cardinal.mk_set, card_cantorSet_inter_right]
    rw [← hRcard]
    refine Cardinal.mk_le_of_injective (f := fun S : Set R ↦
      (⟨L ∪ Subtype.val '' S,
        Set.union_subset Set.inter_subset_left
          (Set.image_subset_iff.mpr fun x _ ↦ x.2.1),
        le_antisymm
          (le_trans (Cardinal.mk_le_mk_of_subset
            (Set.union_subset Set.inter_subset_left
              (Set.image_subset_iff.mpr fun x _ ↦ x.2.1))) card_cantorSet.le)
          (card_cantorSet_inter_left ▸ Cardinal.mk_le_mk_of_subset Set.subset_union_left)⟩ :
        {A : Set ℝ // A ⊆ cantorSet ∧ #A = 𝔠})) ?_
    intro S₁ S₂ h
    have heq : L ∪ Subtype.val '' S₁ = L ∪ Subtype.val '' S₂ := congrArg Subtype.val h
    ext ⟨x, hxR⟩
    have hxnotL : x ∉ L := fun hxL ↦ Set.disjoint_left.mp hLR hxL hxR
    constructor
    · intro hx1
      have : x ∈ L ∪ Subtype.val '' S₂ := heq ▸ Or.inr ⟨⟨x, hxR⟩, hx1, rfl⟩
      rcases this with hxL | ⟨y, hy2, hyx⟩
      · exact absurd hxL hxnotL
      · have hy_eq : y = ⟨x, hxR⟩ := Subtype.ext hyx
        subst hy_eq
        exact hy2
    · intro hx2
      have : x ∈ L ∪ Subtype.val '' S₁ := heq.symm ▸ Or.inr ⟨⟨x, hxR⟩, hx2, rfl⟩
      rcases this with hxL | ⟨y, hy1, hyx⟩
      · exact absurd hxL hxnotL
      · have hy_eq : y = ⟨x, hxR⟩ := Subtype.ext hyx
        subst hy_eq
        exact hy1

/-! ### Differentiability locus of the Cantor function -/

/-- Helper: difference of `ofDigits` on two sequences differing only at index `n`. -/
private lemma ofDigits_sub_update {b : ℕ} (f : ℕ → Fin b) (n : ℕ) (d : Fin b) :
    Real.ofDigits (Function.update f n d) - Real.ofDigits f =
      ((d : ℝ) - (f n : ℝ)) / (b : ℝ) ^ (n + 1) := by
  have h1 := Real.ofDigits_eq_sum_add_ofDigits (Function.update f n d) (n + 1)
  have h2 := Real.ofDigits_eq_sum_add_ofDigits f (n + 1)
  have htail : (fun i ↦ Function.update f n d (i + (n + 1))) = fun i ↦ f (i + (n + 1)) := by
    ext i
    have hne : i + (n + 1) ≠ n := by omega
    rw [Function.update_of_ne hne]
  have hhead : ∑ i ∈ Finset.range n, Real.ofDigitsTerm (Function.update f n d) i =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm f i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [Real.ofDigitsTerm, Function.update_of_ne (by omega : i ≠ n)]
  rw [h1, h2, htail, Finset.sum_range_succ, Finset.sum_range_succ, hhead]
  simp only [Real.ofDigitsTerm, Function.update_self, div_eq_mul_inv]
  ring

/-- The Cantor function is nowhere differentiable on the Cantor set. -/
theorem not_differentiableAt_cantorFunction_of_mem {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableAt ℝ TauCeti.cantorFunction x := by
  intro hd
  let s : ℕ → Bool := cantorSetEquivNatToBool ⟨x, hx⟩
  have hsx : (cantorSetEquivNatToBool.symm s : ℝ) = x :=
    congrArg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨x, hx⟩)
  let y : ℕ → ℝ := fun n ↦ (cantorSetEquivNatToBool.symm (Function.update s n (!s n)) : ℝ)
  have hdiff_y : ∀ n : ℕ, |y n - x| = 2 * (1 / 3 : ℝ) ^ (n + 1) := by
    intro n
    rw [← hsx]
    have hval : y n - (cantorSetEquivNatToBool.symm s : ℝ) =
        (((cond (!s n) (2 : Fin 3) 0 : Fin 3) : ℝ) - ((cond (s n) (2 : Fin 3) 0 : Fin 3) : ℝ)) /
          (3 : ℝ) ^ (n + 1) := by
      have hupd : (fun i ↦ cond (Function.update s n (!s n) i) (2 : Fin 3) 0) =
          Function.update (fun i ↦ cond (s i) (2 : Fin 3) 0) n (cond (!s n) (2 : Fin 3) 0) := by
        ext i
        by_cases hi : i = n <;> simp [hi]
      change Real.ofDigits (fun i ↦ cond (Function.update s n (!s n) i) (2 : Fin 3) 0) -
        Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) = _
      rw [hupd, ofDigits_sub_update]
      simp
    rw [hval]
    cases hs : s n <;> simp [div_eq_mul_inv]
  have hdiff_c : ∀ n : ℕ,
      |TauCeti.cantorFunction (y n) - TauCeti.cantorFunction x| = (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    rw [← hsx, TauCeti.cantorFunction_cantorSetEquivNatToBool_symm,
      TauCeti.cantorFunction_cantorSetEquivNatToBool_symm]
    have hupd : (fun i ↦ cond (Function.update s n (!s n) i) (1 : Fin 2) 0) =
        Function.update (fun i ↦ cond (s i) (1 : Fin 2) 0) n (cond (!s n) (1 : Fin 2) 0) := by
      ext i
      by_cases hi : i = n <;> simp [hi]
    rw [hupd, ofDigits_sub_update]
    cases hs : s n <;> simp [div_eq_mul_inv]
  have hy_tendsto : Filter.Tendsto y Filter.atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 2 * (1 / 3 : ℝ) ^ (n + 1)) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (1 / 3 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1) |>.const_mul 2
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, hdiff_y n]
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (1 / 3 : ℝ) ^ (n + 1))]
      using hN n hn
  have hy_ne : ∀ᶠ n in Filter.atTop, y n ≠ x := by
    refine Filter.Eventually.of_forall fun n heq ↦ ?_
    have h0 := hdiff_y n
    rw [heq, sub_self, abs_zero] at h0
    have hpos : 0 < 2 * (1 / 3 : ℝ) ^ (n + 1) := by positivity
    linarith
  have hslope := hd.hasDerivAt.tendsto_slope.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tendsto hy_ne)
  have hnorm : Filter.Tendsto (fun n : ℕ ↦
      (|y n - x|)⁻¹ * |TauCeti.cantorFunction (y n) - TauCeti.cantorFunction x|)
      Filter.atTop (𝓝 ‖deriv TauCeti.cantorFunction x‖) := by
    convert hslope.norm using 2 with n
    simp [slope_def_field, div_eq_mul_inv, mul_comm]
  have hnorm_eq : (fun n : ℕ ↦
      (|y n - x|)⁻¹ * |TauCeti.cantorFunction (y n) - TauCeti.cantorFunction x|) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (n + 1) := by
    ext n
    have h3 : (1 / 3 : ℝ)⁻¹ = 3 := by norm_num
    rw [hdiff_y n, hdiff_c n]
    ring_nf
    rw [h3, ← mul_pow]
    norm_num
  rw [hnorm_eq] at hnorm
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (n + 1))
      Filter.atTop Filter.atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).const_mul_atTop (by norm_num)
  exact not_tendsto_atTop_of_tendsto_nhds hnorm hdiv

/-- The differentiability set of `TauCeti.cantorFunction` is `cantorSetᶜ`. -/
theorem differentiabilitySet_cantorFunction :
    differentiabilitySet TauCeti.cantorFunction = cantorSetᶜ := by
  ext x
  simp only [mem_differentiabilitySet_iff, Set.mem_compl_iff]
  exact ⟨fun hd hx ↦ not_differentiableAt_cantorFunction_of_mem hx hd,
    fun hx ↦ (TauCeti.hasDerivAt_cantorFunction_of_notMem hx).differentiableAt⟩

/-! ### Function space inclusions, cardinalities, and dimension (Propositions 2.8 & 2.9) -/

/-- Proposition 2.8(i): $D(\mathbb{R}, \mathbb{R}) \subsetneq
C(\mathbb{R}, \mathbb{R})$. -/
theorem diffFuncSpace_ssubset_contFuncSpace : diffFuncSpace ⊂ contFuncSpace := by
  refine ⟨fun f hf ↦ mem_contFuncSpace_iff.mpr ((mem_diffFuncSpace_iff.mp hf).continuous),
    fun hsub ↦ ?_⟩
  have hc : TauCeti.cantorFunction ∈ contFuncSpace :=
    mem_contFuncSpace_iff.mpr TauCeti.continuous_cantorFunction
  have hd : DifferentiableAt ℝ TauCeti.cantorFunction 0 :=
    (mem_diffFuncSpace_iff.mp (hsub hc)) 0
  exact not_differentiableAt_cantorFunction_of_mem zero_mem_cantorSet hd

/-- Proposition 2.8(i): $C(\mathbb{R}, \mathbb{R}) \subsetneq
F(\mathbb{R}, \mathbb{R})$. -/
theorem contFuncSpace_ssubset_realFuncSpace : contFuncSpace ⊂ realFuncSpace := by
  refine ⟨fun _ _ ↦ mem_realFuncSpace_iff.mpr trivial, fun hsub ↦ ?_⟩
  let d : ℝ → ℝ := Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1
  have hd : Continuous d := mem_contFuncSpace_iff.mp (hsub (mem_realFuncSpace_iff.mpr trivial))
  have h0 : d 0 = 1 := by simp [d]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt 2 / (n + 1)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hcomp := (hd.tendsto 0).comp hlim
  rw [h0] at hcomp
  have hirr : ∀ n : ℕ, d (Real.sqrt 2 / (n + 1)) = 0 := by
    intro n
    apply Set.indicator_of_notMem
    rintro ⟨q, hq⟩
    have hsq : Irrational (Real.sqrt 2) := irrational_sqrt_two
    have hrat : (q * (n + 1 : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      calc (q : ℝ) * ((n : ℝ) + 1)
        _ = (Real.sqrt 2 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := by rw [hq]
        _ = Real.sqrt 2 := div_mul_cancel₀ _ hn
    exact hsq ⟨q * (n + 1 : ℚ), by exact_mod_cast hrat⟩
  simp only [Function.comp_def, hirr] at hcomp
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hcomp)

/-- Proposition 2.8(ii): $\# F(\mathbb{R}, \mathbb{R}) =
2^{\mathfrak{c}}$. -/
theorem card_realFuncSpace : #(ℝ → ℝ) = 2 ^ 𝔠 := by
  rw [Cardinal.mk_arrow, Cardinal.mk_real]
  simp only [Cardinal.lift_id]
  exact Cardinal.power_self_eq Cardinal.aleph0_le_continuum

/-- Helper: `#C(ℝ, ℝ) = 𝔠`. -/
theorem card_continuousMap_real : #C(ℝ, ℝ) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · have hinj : Function.Injective (fun f : C(ℝ, ℝ) ↦ fun q : ℚ ↦ f (q : ℝ)) := by
      intro f g h
      ext x
      have heq : EqOn f g (Set.range ((↑) : ℚ → ℝ)) := by
        rintro _ ⟨q, rfl⟩
        exact congr_fun h q
      exact congr_fun (Continuous.ext_on Rat.denseRange_cast f.continuous g.continuous heq) x
    calc #C(ℝ, ℝ)
      _ ≤ #(ℚ → ℝ) := Cardinal.mk_le_of_injective hinj
      _ = 𝔠 ^ ℵ₀ := by simp [Cardinal.mk_real]
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  · rw [← Cardinal.mk_real]
    refine Cardinal.mk_le_of_injective (f := fun c : ℝ ↦ ContinuousMap.const ℝ c) ?_
    intro a b h
    exact ContinuousMap.congr_fun h 0

/-- Proposition 2.8(iii): $\# C(\mathbb{R}, \mathbb{R}) =
\mathfrak{c}$. -/
theorem card_contFuncSpace : #contFuncSpace = 𝔠 := by
  have heq : #contFuncSpace = #C(ℝ, ℝ) :=
    Cardinal.eq.mpr ⟨⟨fun f ↦ ⟨f.1, mem_contFuncSpace_iff.mp f.2⟩,
      fun f ↦ ⟨f.1, mem_contFuncSpace_iff.mpr f.continuous⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  rw [heq, card_continuousMap_real]

/-- Proposition 2.8(iv): $\# D(\mathbb{R}, \mathbb{R}) =
\mathfrak{c}$. -/
theorem card_diffFuncSpace : #diffFuncSpace = 𝔠 := by
  refine le_antisymm ?_ ?_
  · rw [← card_contFuncSpace]
    exact Cardinal.mk_le_mk_of_subset diffFuncSpace_ssubset_contFuncSpace.1
  · rw [← Cardinal.mk_real]
    refine Cardinal.mk_le_of_injective
      (f := fun c : ℝ ↦
        (⟨fun _ ↦ c, mem_diffFuncSpace_iff.mpr (differentiable_const c)⟩ : diffFuncSpace)) ?_
    intro a b h
    exact congr_fun (congrArg Subtype.val h) 0

/-- Helper: cardinality of finitely supported functions `ℝ →₀ ℝ` is `𝔠`. -/
private lemma card_finsupp_real : #(ℝ →₀ ℝ) = 𝔠 := by
  rw [Cardinal.mk_finsupp_of_infinite, Cardinal.mk_real, max_self]

/-- Helper: any finite set of functions `ℝ → ℝ` is separated by a single finitely supported
linear functional `φ : ℝ →₀ ℝ`. -/
private lemma exists_finsupp_injOn (s : Finset (ℝ → ℝ)) :
    ∃ φ : ℝ →₀ ℝ, Set.InjOn (fun h : ℝ → ℝ ↦ φ.sum fun y c ↦ c * h y) s := by
  classical
  have hex : ∀ p ∈ s.offDiag, ∃ y : ℝ, p.1 y ≠ p.2 y := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    exact Function.ne_iff.mp hp.2.2
  choose y_diff hy_diff using hex
  let S : Finset ℝ := s.offDiag.attach.image fun p ↦ y_diff p.1 p.2
  let L : List ℝ := S.toList
  let poly : (ℝ → ℝ) × (ℝ → ℝ) → Polynomial ℝ := fun p ↦
    ∑ k ∈ Finset.range L.length, Polynomial.C (p.1 (L[k]!) - p.2 (L[k]!)) * Polynomial.X ^ k
  have hcoeff_sum : ∀ (m : ℕ) (c : ℕ → ℝ) (k : ℕ),
      (∑ j ∈ Finset.range m, Polynomial.C (c j) * Polynomial.X ^ j).coeff k =
        if k < m then c k else 0 := by
    intro m c k
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, Polynomial.coeff_add, ihm, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      split_ifs <;> simp_all <;> omega
  have hpoly_ne : ∀ p ∈ s.offDiag, poly p ≠ 0 := by
    intro p hp h0
    have hyS : y_diff p hp ∈ S := Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
    have hyL : y_diff p hp ∈ L := Finset.mem_toList.mpr hyS
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hyL
    have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff k) h0
    dsimp only [poly] at hcoeff
    rw [hcoeff_sum, Polynomial.coeff_zero] at hcoeff
    simp only [hk, ↓reduceIte] at hcoeff
    have hLk' : L[k]! = y_diff p hp := by simp [getElem!_pos L k hk, hLk]
    rw [hLk'] at hcoeff
    exact hy_diff p hp (sub_eq_zero.mp hcoeff)
  let bad : Finset ℝ := s.offDiag.attach.biUnion fun p ↦ (poly p.1).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let φ : ℝ →₀ ℝ := ∑ k ∈ Finset.range L.length, Finsupp.single (L[k]!) (t ^ k)
  have hsum_eq : ∀ h : ℝ → ℝ, (φ.sum fun y c ↦ c * h y) =
      ∑ k ∈ Finset.range L.length, t ^ k * h (L[k]!) := by
    intro h
    have hgen : ∀ m : ℕ,
        ((∑ k ∈ Finset.range m, Finsupp.single (L[k]!) (t ^ k)).sum fun y c ↦ c * h y) =
        ∑ k ∈ Finset.range m, t ^ k * h (L[k]!) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
          Finsupp.sum_single_index (by simp), ihm]
    exact hgen L.length
  refine ⟨φ, fun h₁ hh₁ h₂ hh₂ heq ↦ ?_⟩
  by_contra hne
  have hp : (h₁, h₂) ∈ s.offDiag := Finset.mem_offDiag.mpr ⟨hh₁, hh₂, hne⟩
  have ht_root : t ∈ bad := by
    refine Finset.mem_biUnion.mpr ⟨⟨(h₁, h₂), hp⟩, Finset.mem_attach _ _, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpoly_ne _ hp), Polynomial.IsRoot]
    have heval_poly : Polynomial.eval t (poly (h₁, h₂)) =
        ∑ k ∈ Finset.range L.length, (h₁ (L[k]!) - h₂ (L[k]!)) * t ^ k := by
      have heval_gen : ∀ m : ℕ,
          Polynomial.eval t
            (∑ k ∈ Finset.range m, Polynomial.C (h₁ (L[k]!) - h₂ (L[k]!)) * Polynomial.X ^ k) =
          ∑ k ∈ Finset.range m, (h₁ (L[k]!) - h₂ (L[k]!)) * t ^ k := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ihm,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact heval_gen L.length
    have hdiff_sum : ∑ k ∈ Finset.range L.length, (h₁ (L[k]!) - h₂ (L[k]!)) * t ^ k =
        (∑ k ∈ Finset.range L.length, t ^ k * h₁ (L[k]!)) -
        (∑ k ∈ Finset.range L.length, t ^ k * h₂ (L[k]!)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have heq' : (φ.sum fun y c ↦ c * h₁ y) = φ.sum fun y c ↦ c * h₂ y := heq
    rw [heval_poly, hdiff_sum, ← hsum_eq h₁, ← hsum_eq h₂, heq', sub_self]
  exact ht ht_root

/-- Proposition 2.9: $\dim_{\mathbb{R}} F(\mathbb{R}, \mathbb{R}) =
2^{\mathfrak{c}}$. -/
theorem rank_realFuncSpace : Module.rank ℝ (ℝ → ℝ) = 2 ^ 𝔠 := by
  refine le_antisymm ?_ ?_
  · rw [← card_realFuncSpace]
    let b := Module.Free.chooseBasis ℝ (ℝ → ℝ)
    rw [← b.mk_eq_rank'']
    exact Cardinal.mk_le_of_injective b.injective
  · have hidx : #((ℝ →₀ ℝ) × ℕ) = 𝔠 := by
      rw [Cardinal.mk_prod, card_finsupp_real, Cardinal.mk_nat]
      simp only [Cardinal.lift_id]
      exact Cardinal.mul_eq_left Cardinal.aleph0_le_continuum Cardinal.aleph0_le_continuum
        Cardinal.aleph0_ne_zero
    rw [← Cardinal.mk_real] at hidx
    obtain ⟨e⟩ := Cardinal.eq.mp hidx
    let fam : (ℝ → ℝ) → (ℝ → ℝ) := fun h x ↦
      ((e.symm x).1.sum fun y c ↦ c * h y) ^ (e.symm x).2
    have hli : LinearIndependent ℝ fam := by
      rw [linearIndependent_iff']
      intro s g hsum i hi
      obtain ⟨φ, hinj⟩ := exists_finsupp_injOn s
      let n := s.card
      let emb : Fin n ≃ s := (s.equivFin).symm
      let v : Fin n → ℝ := fun j ↦ φ.sum fun y c ↦ c * (emb j).1 y
      have hv_inj : Function.Injective v := by
        intro j₁ j₂ hv
        exact emb.injective (Subtype.ext (hinj (emb j₁).2 (emb j₂).2 hv))
      let M : Matrix (Fin n) (Fin n) ℝ := Matrix.vandermonde v
      have hdet : M.det ≠ 0 := by
        rw [Matrix.det_vandermonde]
        refine Finset.prod_ne_zero_iff.mpr fun j₁ _ ↦ Finset.prod_ne_zero_iff.mpr fun j₂ hj₂ ↦ ?_
        rw [Finset.mem_Ioi] at hj₂
        exact sub_ne_zero.mpr (hv_inj.ne (ne_of_gt hj₂))
      have hmul : Mᵀ.mulVec (fun j ↦ g (emb j).1) = 0 := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.vandermonde_apply,
          Pi.zero_apply]
        have heval := congr_fun hsum (e ⟨φ, k.val⟩)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, fam,
          Equiv.symm_apply_apply] at heval
        rw [← Finset.sum_coe_sort s (fun h ↦ g h * (φ.sum fun y c ↦ c * h y) ^ k.val),
          ← Equiv.sum_comp emb] at heval
        simpa [v, mul_comm] using heval
      have hvec0 : (fun j ↦ g (emb j).1) = 0 :=
        Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) hmul
      have hj₀ : emb (emb.symm ⟨i, hi⟩) = ⟨i, hi⟩ := emb.apply_symm_apply ⟨i, hi⟩
      have h0 := congr_fun hvec0 (emb.symm ⟨i, hi⟩)
      simpa [hj₀] using h0
    calc 2 ^ 𝔠
      _ = #(ℝ → ℝ) := card_realFuncSpace.symm
      _ ≤ Module.rank ℝ (ℝ → ℝ) := hli.cardinal_le_rank

end Papers.arxiv_2308_06297
