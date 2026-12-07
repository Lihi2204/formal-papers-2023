module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Meljanac, S. Mignemi, "Realizations of
   the Yang-Poisson model on canonical phase space", arXiv:2307.09828 (v2),
   https://arxiv.org/abs/2307.09828. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic

/-!
# Combinatorial and Polynomial Identities for the Yang-Poisson Realization

This module formalizes the combinatorial and polynomial identities for positive integer
compositions, ordered prefix products, and generalized binomial polynomials from Meljanac and
Mignemi, *Realizations of the Yang-Poisson model on canonical phase space*
(`arXiv:2307.09828v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09828.positiveCompositions`: the finite set of `l`-tuples of positive
  integers summing to `k`.
* `Papers.arxiv_2307_09828.compositionInvProdSum`: the sum of reciprocals of products
  `(k_1 * ... * k_l)⁻¹` over all positive compositions `(k_1, ..., k_l)` of `k`.
* `Papers.arxiv_2307_09828.prefixInvProdSum`: the sum of reciprocals of products
  `(q_1 * ... * q_{l-1})⁻¹` over `(l - 1)`-element subsets of `{1, ..., k - 1}`.
* `Papers.arxiv_2307_09828.prefixSubsetEquivTuple`: equivalence between `(l - 1)`-element
  subsets of `{1, ..., k - 1}` and strictly increasing `(l - 1)`-tuples in `{1, ..., k - 1}`.
* `Papers.arxiv_2307_09828.compositionInvProdSum_succ`: the inductive recurrence expressing
  the `(l + 1)`-part composition sum of `k` in terms of the `l`-part composition sums of
  `q ∈ {l, ..., k - 1}`.
* `Papers.arxiv_2307_09828.compositionInvProdSum_eq_factorial_div_mul_prefixInvProdSum`:
  identity relating `compositionInvProdSum k l` to `(l! / k) * prefixInvProdSum k l`.
* `Papers.arxiv_2307_09828.binomialPoly`: the generalized binomial polynomial
  `(k!)⁻¹ • ∏ j ∈ range k, (X - C j)` over `ℝ`, evaluating to `Ring.choose x k`.
* `Papers.arxiv_2307_09828.neg_one_pow_mul_iterated_deriv_binomialPoly_eval_zero` and
  `Papers.arxiv_2307_09828.compositionInvProdSum_eq_iterated_deriv_binomialPoly`:
  identity equating `(-1)^(k - l)` times the `l`-th derivative of `binomialPoly k` at `0`
  to `(l! / k) * prefixInvProdSum k l` and to `compositionInvProdSum k l`.
* `Papers.arxiv_2307_09828.binomialPoly_eq_sum_deriv`: Taylor expansion of `Ring.choose x k`
  in terms of iterated derivatives of `binomialPoly k` at `0`.
* `Papers.arxiv_2307_09828.not_iterated_deriv_binomialPoly_eval_zero_eq_without_sign`:
  counterexample at `k = 2, l = 1` showing that omitting the sign `(-1)^(k - l)` fails.

## Source correspondence

Formalizes the combinatorial definitions, inductive recurrence, iterated derivative formulas,
and Taylor expansion used in the perturbative Lie-series realization of `arXiv:2307.09828v2`.
-/

@[expose] public section

namespace Papers.arxiv_2307_09828

open Finset Polynomial

section Compositions

/-- The finite set of positive `l`-tuples of natural numbers summing to `k`. -/
def positiveCompositions (k l : ℕ) : Finset (Fin l → ℕ) :=
  (Fintype.piFinset fun (_ : Fin l) ↦ Finset.Icc 1 k).filter (fun f ↦ ∑ i, f i = k)

/-- Unfolding lemma for `positiveCompositions`. -/
theorem positiveCompositions_def (k l : ℕ) :
    positiveCompositions k l =
      (Fintype.piFinset fun (_ : Fin l) ↦ Finset.Icc 1 k).filter (fun f ↦ ∑ i, f i = k) :=
  rfl

/-- Membership characterization for `positiveCompositions`. -/
@[simp]
theorem mem_positiveCompositions {k l : ℕ} {f : Fin l → ℕ} :
    f ∈ positiveCompositions k l ↔ (∀ i, 1 ≤ f i ∧ f i ≤ k) ∧ ∑ i, f i = k := by
  simp [positiveCompositions_def]

/-- Simplified membership characterization for `positiveCompositions`, since `f i ≤ k` follows
from nonnegativity and `∑ i, f i = k`. -/
theorem mem_positiveCompositions_iff {k l : ℕ} {f : Fin l → ℕ} :
    f ∈ positiveCompositions k l ↔ (∀ i, 1 ≤ f i) ∧ ∑ i, f i = k := by
  rw [mem_positiveCompositions]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ⟨h1 i, ?_⟩, h2⟩⟩
  calc
    f i ≤ ∑ j : Fin l, f j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (f j)) (Finset.mem_univ i)
    _ = k := h2

/-- Sum of reciprocals of products `(k_1 * ... * k_l)⁻¹` over all positive compositions
`(k_1, ..., k_l)` of `k`. -/
noncomputable def compositionInvProdSum (k l : ℕ) : ℝ :=
  ∑ f ∈ positiveCompositions k l, (∏ i : Fin l, (f i : ℝ))⁻¹

/-- Unfolding lemma for `compositionInvProdSum`. -/
theorem compositionInvProdSum_def (k l : ℕ) :
    compositionInvProdSum k l =
      ∑ f ∈ positiveCompositions k l, (∏ i : Fin l, (f i : ℝ))⁻¹ :=
  rfl

/-- For `1 ≤ k`, the unique positive `1`-tuple summing to `k` is the constant function `k`. -/
theorem positiveCompositions_one {k : ℕ} (hk : 1 ≤ k) :
    positiveCompositions k 1 = {fun _ ↦ k} := by
  ext f
  rw [mem_positiveCompositions_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hsum⟩
    ext i
    rw [Fin.eq_zero i]
    simpa using hsum
  · rintro rfl
    exact ⟨fun _ ↦ hk, by simp⟩

/-- Base case `l = 1`: for `1 ≤ k`, the reciprocal-product sum over `1`-part compositions
of `k` equals `k⁻¹`. -/
theorem compositionInvProdSum_one {k : ℕ} (hk : 1 ≤ k) :
    compositionInvProdSum k 1 = (k : ℝ)⁻¹ := by
  rw [compositionInvProdSum_def, positiveCompositions_one hk, Finset.sum_singleton]
  simp

end Compositions

section Prefixes

/-- Sum of reciprocals of products `(q_1 * ... * q_{l-1})⁻¹` over `(l - 1)`-element subsets
of `{1, ..., k - 1}`. -/
noncomputable def prefixInvProdSum (k l : ℕ) : ℝ :=
  ∑ s ∈ (Finset.Icc 1 (k - 1)).powersetCard (l - 1), (∏ q ∈ s, (q : ℝ))⁻¹

/-- Unfolding lemma for `prefixInvProdSum`. -/
theorem prefixInvProdSum_def (k l : ℕ) :
    prefixInvProdSum k l =
      ∑ s ∈ (Finset.Icc 1 (k - 1)).powersetCard (l - 1), (∏ q ∈ s, (q : ℝ))⁻¹ :=
  rfl

/-- Base case `l = 1`: `prefixInvProdSum k 1 = 1` for every `k`. -/
@[simp]
theorem prefixInvProdSum_one (k : ℕ) : prefixInvProdSum k 1 = 1 := by
  simp [prefixInvProdSum_def]

/-- The finite set of strictly increasing `(l - 1)`-tuples in `{1, ..., k - 1}`. -/
def increasingPrefixes (k l : ℕ) : Finset (Fin (l - 1) → ℕ) :=
  (Fintype.piFinset fun (_ : Fin (l - 1)) ↦ Finset.Icc 1 (k - 1)).filter
    (fun q ↦ ∀ i j : Fin (l - 1), i < j → q i < q j)

/-- Unfolding lemma for `increasingPrefixes`. -/
theorem increasingPrefixes_def (k l : ℕ) :
    increasingPrefixes k l =
      (Fintype.piFinset fun (_ : Fin (l - 1)) ↦ Finset.Icc 1 (k - 1)).filter
        (fun q ↦ ∀ i j : Fin (l - 1), i < j → q i < q j) :=
  rfl

/-- Membership characterization for `increasingPrefixes`. -/
@[simp]
theorem mem_increasingPrefixes {k l : ℕ} {q : Fin (l - 1) → ℕ} :
    q ∈ increasingPrefixes k l ↔ (∀ i, 1 ≤ q i) ∧ StrictMono q ∧ (∀ i, q i ≤ k - 1) := by
  simp only [increasingPrefixes_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  have hmono : (∀ i j : Fin (l - 1), i < j → q i < q j) ↔ StrictMono q :=
    ⟨fun h _ _ hij ↦ h _ _ hij, fun h _ _ hij ↦ h hij⟩
  rw [hmono]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).1, h2, fun i ↦ (h1 i).2⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ ⟨h1 i, h3 i⟩, h2⟩⟩

/-- Equivalence between `(l - 1)`-element subsets of `{1, ..., k - 1}` and strictly increasing
`(l - 1)`-tuples `q : Fin (l - 1) → ℕ` satisfying `1 ≤ q i` and `q i ≤ k - 1`. -/
def prefixSubsetEquivTuple (k l : ℕ) :
    { s : Finset ℕ // s ∈ (Finset.Icc 1 (k - 1)).powersetCard (l - 1) } ≃
      { q : Fin (l - 1) → ℕ // (∀ i, 1 ≤ q i) ∧ StrictMono q ∧ (∀ i, q i ≤ k - 1) } where
  toFun s :=
    ⟨s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2, by
      have hs := (Finset.mem_powersetCard.mp s.2).1
      refine ⟨fun i ↦ ?_, (s.1.orderEmbOfFin _).strictMono, fun i ↦ ?_⟩
      · exact (Finset.mem_Icc.mp (hs (Finset.orderEmbOfFin_mem s.1 _ i))).1
      · exact (Finset.mem_Icc.mp (hs (Finset.orderEmbOfFin_mem s.1 _ i))).2⟩
  invFun q :=
    ⟨Finset.univ.image q.1, Finset.mem_powersetCard.mpr ⟨by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨q.2.1 i, q.2.2.2 i⟩, by
      rw [Finset.card_image_of_injective _ q.2.2.1.injective, Finset.card_univ,
        Fintype.card_fin]⟩⟩
  left_inv s := by
    ext x
    simp
  right_inv q := by
    ext i
    have hcard : (Finset.univ.image q.1).card = l - 1 := by
      rw [Finset.card_image_of_injective _ q.2.2.1.injective, Finset.card_univ,
        Fintype.card_fin]
    have hmem : ∀ j, q.1 j ∈ Finset.univ.image q.1 :=
      fun j ↦ Finset.mem_image_of_mem q.1 (Finset.mem_univ j)
    exact (congrFun (Finset.orderEmbOfFin_unique hcard hmem q.2.2.1) i).symm

/-- Evaluation of `prefixSubsetEquivTuple` on a subset. -/
@[simp]
theorem prefixSubsetEquivTuple_apply (k l : ℕ)
    (s : { s : Finset ℕ // s ∈ (Finset.Icc 1 (k - 1)).powersetCard (l - 1) }) :
    (prefixSubsetEquivTuple k l s).1 =
      s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 :=
  rfl

/-- Evaluation of the inverse of `prefixSubsetEquivTuple` on a strictly increasing tuple. -/
@[simp]
theorem prefixSubsetEquivTuple_symm_apply (k l : ℕ)
    (q : { q : Fin (l - 1) → ℕ // (∀ i, 1 ≤ q i) ∧ StrictMono q ∧ (∀ i, q i ≤ k - 1) }) :
    ((prefixSubsetEquivTuple k l).symm q).1 = Finset.univ.image q.1 :=
  rfl

/-- Expression of `prefixInvProdSum k l` as a sum over strictly increasing tuples in
`increasingPrefixes k l`. -/
theorem prefixInvProdSum_eq_sum_increasingPrefixes (k l : ℕ) :
    prefixInvProdSum k l =
      ∑ q ∈ increasingPrefixes k l, (∏ i : Fin (l - 1), (q i : ℝ))⁻¹ := by
  rw [prefixInvProdSum_def]
  refine Finset.sum_bij'
    (fun s hs ↦ (prefixSubsetEquivTuple k l ⟨s, hs⟩).1)
    (fun q hq ↦ ((prefixSubsetEquivTuple k l).symm ⟨q, mem_increasingPrefixes.mp hq⟩).1)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact mem_increasingPrefixes.mpr (prefixSubsetEquivTuple k l ⟨s, hs⟩).2
  · intro q hq
    exact ((prefixSubsetEquivTuple k l).symm ⟨q, mem_increasingPrefixes.mp hq⟩).2
  · intro s hs
    exact congrArg Subtype.val ((prefixSubsetEquivTuple k l).left_inv ⟨s, hs⟩)
  · intro q hq
    exact congrArg Subtype.val
      ((prefixSubsetEquivTuple k l).right_inv ⟨q, mem_increasingPrefixes.mp hq⟩)
  · intro s hs
    have hcard := (Finset.mem_powersetCard.mp hs).2
    have himg : Finset.univ.image (s.orderEmbOfFin hcard) = s :=
      Finset.image_orderEmbOfFin_univ s hcard
    have hinj : Function.Injective (s.orderEmbOfFin hcard) :=
      (s.orderEmbOfFin hcard).strictMono.injective
    have hprod :
        ∏ i : Fin (l - 1), ((s.orderEmbOfFin hcard i : ℕ) : ℝ) = ∏ q ∈ s, (q : ℝ) := by
      nth_rw 2 [← himg]
      rw [Finset.prod_image (fun x _ y _ hxy ↦ hinj hxy)]
    rw [prefixSubsetEquivTuple_apply, hprod]

/-- Prefix partial sums `q_i = ∑_{j ≤ i} f_j` of a composition `f : Fin l → ℕ`. -/
def prefixTupleOfComposition {l : ℕ} (f : Fin l → ℕ) (i : Fin (l - 1)) : ℕ :=
  ∑ j : Fin (i.1 + 1), f ⟨j.1, by omega⟩

/-- The prefix partial sums of any positive composition of `k` into `l` parts belong to
`increasingPrefixes k l`. -/
theorem prefixTupleOfComposition_mem_increasingPrefixes {k l : ℕ} {f : Fin l → ℕ}
    (hf : f ∈ positiveCompositions k l) :
    prefixTupleOfComposition f ∈ increasingPrefixes k l := by
  rw [mem_positiveCompositions_iff] at hf
  rcases hf with ⟨hpos, hsum⟩
  let g : ℕ → ℕ := fun m ↦ if h : m < l then f ⟨m, h⟩ else 0
  have hpref : ∀ i : Fin (l - 1),
      prefixTupleOfComposition f i = ∑ m ∈ Finset.range (i.1 + 1), g m := by
    intro i
    have hi := i.isLt
    rw [prefixTupleOfComposition, ← Fin.sum_univ_eq_sum_range (fun m ↦ g m) (i.1 + 1)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx := x.isLt
    simp [g, show x.1 < l by omega]
  rw [mem_increasingPrefixes]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hi := i.isLt
    rw [hpref i]
    have h0 : 0 ∈ Finset.range (i.1 + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ i.1)
    have hle : g 0 ≤ ∑ m ∈ Finset.range (i.1 + 1), g m :=
      Finset.single_le_sum (fun m _ ↦ Nat.zero_le (g m)) h0
    have hg0 : g 0 = f ⟨0, by omega⟩ := dite_eq_left (show 0 < l by omega)
    have hpos0 := hpos ⟨0, by omega⟩
    omega
  · have hi := i.isLt
    have hj := j.isLt
    have hij' : i.1 < j.1 := hij
    rw [hpref i, hpref j]
    have hsub : Finset.range (i.1 + 1) ⊆ Finset.range (j.1 + 1) := by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    have hnot : j.1 ∉ Finset.range (i.1 + 1) := by
      simp only [Finset.mem_range, not_lt]
      omega
    have hsub2 : insert j.1 (Finset.range (i.1 + 1)) ⊆ Finset.range (j.1 + 1) :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self j.1), hsub⟩
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun m _ _ ↦ Nat.zero_le (g m))
    rw [Finset.sum_insert hnot] at hsum_le
    have hgj : g j.1 = f ⟨j.1, by omega⟩ := dite_eq_left (show j.1 < l by omega)
    have hposj := hpos ⟨j.1, by omega⟩
    omega
  · have hi := i.isLt
    rw [hpref i]
    have hsub : Finset.range (i.1 + 1) ⊆ Finset.range l := by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    have hnot : l - 1 ∉ Finset.range (i.1 + 1) := by
      simp only [Finset.mem_range, not_lt]
      omega
    have hsub2 : insert (l - 1) (Finset.range (i.1 + 1)) ⊆ Finset.range l :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (by omega), hsub⟩
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun m _ _ ↦ Nat.zero_le (g m))
    rw [Finset.sum_insert hnot] at hsum_le
    have hfull : ∑ m ∈ Finset.range l, g m = k := by
      rw [← Fin.sum_univ_eq_sum_range (fun m ↦ g m) l, ← hsum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [g, x.isLt]
    have hglast : g (l - 1) = f ⟨l - 1, by omega⟩ := dite_eq_left (show l - 1 < l by omega)
    have hposlast := hpos ⟨l - 1, by omega⟩
    omega

end Prefixes

section RecurrenceAndFirstIdentity

private theorem sum_positiveCompositions_succ {k l : ℕ} (hl : 1 ≤ l) (hlk : l + 1 ≤ k)
    (G : (Fin (l + 1) → ℕ) → ℝ) :
    ∑ f ∈ positiveCompositions k (l + 1), G f =
      ∑ q ∈ Finset.Icc l (k - 1),
        ∑ g ∈ positiveCompositions q l, G (Fin.snoc g (k - q)) := by
  have hsnoc_eq : ∀ f ∈ positiveCompositions k (l + 1),
      Fin.snoc (fun i : Fin l ↦ f i.castSucc) (k - ∑ i : Fin l, f i.castSucc) = f := by
    intro f hf
    have hsum := (mem_positiveCompositions_iff.mp hf).2
    rw [Fin.sum_univ_castSucc] at hsum
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]
      omega
    · rw [Fin.snoc_castSucc]
  trans ∑ p ∈ (Finset.Icc l (k - 1)).sigma (fun q ↦ positiveCompositions q l),
      G (Fin.snoc p.2 (k - p.1))
  · refine Finset.sum_bij'
      (fun f _ ↦ ⟨∑ i : Fin l, f i.castSucc, fun i ↦ f i.castSucc⟩)
      (fun p _ ↦ Fin.snoc p.2 (k - p.1))
      ?_ ?_ ?_ ?_ ?_
    · intro f hf
      rw [mem_positiveCompositions_iff] at hf
      rcases hf with ⟨hpos, hsum⟩
      rw [Fin.sum_univ_castSucc] at hsum
      rw [Finset.mem_sigma, Finset.mem_Icc, mem_positiveCompositions_iff]
      refine ⟨⟨?_, ?_⟩, ⟨fun i ↦ hpos i.castSucc, rfl⟩⟩
      · calc
          l = ∑ _ : Fin l, 1 := by simp
          _ ≤ ∑ i : Fin l, f i.castSucc := Finset.sum_le_sum fun i _ ↦ hpos i.castSucc
      · have hlast := hpos (Fin.last l)
        dsimp only
        omega
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, mem_positiveCompositions_iff] at hp
      rcases hp with ⟨⟨hlq, hqk⟩, ⟨hpos, hsum⟩⟩
      rw [mem_positiveCompositions_iff]
      constructor
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_last]
          omega
        · rw [Fin.snoc_castSucc]
          exact hpos j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hsum]
        omega
    · intro f hf
      exact hsnoc_eq f hf
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, mem_positiveCompositions_iff] at hp
      rcases hp with ⟨_, ⟨_, hsum⟩⟩
      ext
      · simp [hsum]
      · simp
    · intro f hf
      exact congrArg G (hsnoc_eq f hf).symm
  · exact (Finset.sum_sigma' (Finset.Icc l (k - 1)) (fun q ↦ positiveCompositions q l)
      (fun q g ↦ G (Fin.snoc g (k - q)))).symm

private theorem sum_positiveCompositions_coord_eq {k l : ℕ} (hl : 1 ≤ l) (hlk : l + 1 ≤ k)
    (j : Fin (l + 1)) :
    (∑ f ∈ positiveCompositions k (l + 1),
      (f j : ℝ) * (∏ i : Fin (l + 1), (f i : ℝ))⁻¹) =
      ∑ q ∈ Finset.Icc l (k - 1), compositionInvProdSum q l := by
  let σ : Equiv.Perm (Fin (l + 1)) := Equiv.swap j (Fin.last l)
  have hswap :
      (∑ f ∈ positiveCompositions k (l + 1),
        (f j : ℝ) * (∏ i : Fin (l + 1), (f i : ℝ))⁻¹) =
      ∑ f ∈ positiveCompositions k (l + 1),
        (f (Fin.last l) : ℝ) * (∏ i : Fin (l + 1), (f i : ℝ))⁻¹ := by
    refine Finset.sum_bij' (fun f _ ↦ f ∘ σ) (fun f _ ↦ f ∘ σ) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      rw [mem_positiveCompositions_iff] at hf ⊢
      refine ⟨fun i ↦ hf.1 (σ i), ?_⟩
      simpa [σ] using (Equiv.sum_comp σ f).trans hf.2
    · intro f hf
      rw [mem_positiveCompositions_iff] at hf ⊢
      refine ⟨fun i ↦ hf.1 (σ i), ?_⟩
      simpa [σ] using (Equiv.sum_comp σ f).trans hf.2
    · intro f _
      ext i
      simp [σ]
    · intro f _
      ext i
      simp [σ]
    · intro f _
      have h1 : f (σ (Fin.last l)) = f j := by simp [σ]
      have h2 : (∏ i : Fin (l + 1), (f (σ i) : ℝ)) = ∏ i : Fin (l + 1), (f i : ℝ) :=
        Equiv.prod_comp σ (fun i ↦ (f i : ℝ))
      simp [h1, h2]
  rw [hswap, sum_positiveCompositions_succ hl hlk]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [compositionInvProdSum_def]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mem_Icc] at hq
  have hkq_ne : ((k - q : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < k - q := by omega
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, mul_inv]
  rw [mul_comm ((∏ x : Fin l, (g x : ℝ))⁻¹) (((k - q : ℕ) : ℝ)⁻¹), ← mul_assoc,
    mul_inv_cancel₀ hkq_ne, one_mul]

/-- Inductive recurrence relating `(l + 1)`-part compositions of `k` to `l`-part
compositions of `q ∈ {l, ..., k - 1}`. -/
theorem compositionInvProdSum_succ {k l : ℕ} (hl : 1 ≤ l) (hlk : l + 1 ≤ k) :
    compositionInvProdSum k (l + 1) =
      ((l + 1 : ℝ) / (k : ℝ)) * ∑ q ∈ Finset.Icc l (k - 1), compositionInvProdSum q l := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum :
      (∑ j : Fin (l + 1), ∑ f ∈ positiveCompositions k (l + 1),
        (f j : ℝ) * (∏ i : Fin (l + 1), (f i : ℝ))⁻¹) =
      (k : ℝ) * compositionInvProdSum k (l + 1) := by
    rw [Finset.sum_comm]
    rw [compositionInvProdSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [← Finset.sum_mul]
    have hsumf : ∑ j : Fin (l + 1), (f j : ℝ) = (k : ℝ) := by
      have hnat := (mem_positiveCompositions_iff.mp hf).2
      exact_mod_cast hnat
    rw [hsumf]
  have hconst :
      (∑ j : Fin (l + 1), ∑ f ∈ positiveCompositions k (l + 1),
        (f j : ℝ) * (∏ i : Fin (l + 1), (f i : ℝ))⁻¹) =
      (l + 1 : ℝ) * ∑ q ∈ Finset.Icc l (k - 1), compositionInvProdSum q l := by
    rw [Finset.sum_congr rfl (fun j _ ↦ sum_positiveCompositions_coord_eq hl hlk j)]
    simp [Nat.cast_add]
  have heq : (k : ℝ) * compositionInvProdSum k (l + 1) =
      (l + 1 : ℝ) * ∑ q ∈ Finset.Icc l (k - 1), compositionInvProdSum q l :=
    hsum.symm.trans hconst
  rw [div_mul_eq_mul_div, eq_div_iff hk_ne, mul_comm _ (k : ℝ)]
  exact heq

private theorem prefixInvProdSum_succ_step {k l : ℕ} (hl : 1 ≤ l) :
    (∑ q ∈ Finset.Icc l (k - 1), (q : ℝ)⁻¹ * prefixInvProdSum q l) =
      prefixInvProdSum k (l + 1) := by
  simp only [prefixInvProdSum_def, Finset.mul_sum, Nat.add_sub_cancel]
  trans ∑ p ∈ (Finset.Icc l (k - 1)).sigma (fun q ↦ (Finset.Icc 1 (q - 1)).powersetCard (l - 1)),
      (p.1 : ℝ)⁻¹ * (∏ r ∈ p.2, (r : ℝ))⁻¹
  · exact Finset.sum_sigma' (Finset.Icc l (k - 1))
      (fun q ↦ (Finset.Icc 1 (q - 1)).powersetCard (l - 1))
      (fun q s ↦ (q : ℝ)⁻¹ * (∏ r ∈ s, (r : ℝ))⁻¹)
  refine Finset.sum_bij'
    (fun p _ ↦ insert p.1 p.2)
    (fun t ht ↦
      ⟨t.max' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp ht).2]; omega)),
       t.erase (t.max' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp ht).2]; omega)))⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨hlq, hqk⟩, ⟨hs, hcard⟩⟩
    have hnot : p.1 ∉ p.2 := by
      intro hmem
      have hle := (Finset.mem_Icc.mp (hs hmem)).2
      omega
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hqk⟩, ?_⟩, ?_⟩
    · intro r hr
      have hr' := Finset.mem_Icc.mp (hs hr)
      exact Finset.mem_Icc.mpr ⟨hr'.1, by omega⟩
    · rw [Finset.card_insert_of_notMem hnot, hcard]
      omega
  · intro t ht
    have ht_pc := Finset.mem_powersetCard.mp ht
    have hne : t.Nonempty := Finset.card_pos.mp (by rw [ht_pc.2]; omega)
    set q := t.max' hne
    have hq_mem : q ∈ t := Finset.max'_mem t hne
    have hq_icc := Finset.mem_Icc.mp (ht_pc.1 hq_mem)
    have hs_sub : t.erase q ⊆ Finset.Icc 1 (q - 1) := by
      intro r hr
      have hr_ne : r ≠ q := Finset.ne_of_mem_erase hr
      have hr_t : r ∈ t := Finset.mem_of_mem_erase hr
      have hr_le : r ≤ q := Finset.le_max' t r hr_t
      have hr_icc := Finset.mem_Icc.mp (ht_pc.1 hr_t)
      exact Finset.mem_Icc.mpr ⟨hr_icc.1, by omega⟩
    have hs_card : (t.erase q).card = l - 1 := by
      rw [Finset.card_erase_of_mem hq_mem, ht_pc.2]
    have hlq : l ≤ q := by
      have hcard_le := Finset.card_le_card hs_sub
      rw [hs_card, Nat.card_Icc] at hcard_le
      omega
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_powersetCard]
    exact ⟨⟨hlq, hq_icc.2⟩, ⟨hs_sub, hs_card⟩⟩
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨hlq, _⟩, ⟨hs, _⟩⟩
    have hnot : p.1 ∉ p.2 := by
      intro hmem
      have hle := (Finset.mem_Icc.mp (hs hmem)).2
      omega
    have hne : (insert p.1 p.2).Nonempty := Finset.insert_nonempty p.1 p.2
    have hmax : (insert p.1 p.2).max' hne = p.1 := by
      refine le_antisymm (Finset.max'_le _ _ _ fun r hr ↦ ?_)
        (Finset.le_max' _ _ (Finset.mem_insert_self p.1 p.2))
      rcases Finset.mem_insert.mp hr with rfl | hr2
      · exact le_rfl
      · have hle := (Finset.mem_Icc.mp (hs hr2)).2
        omega
    ext
    · exact hmax
    · simp [hmax, Finset.erase_insert hnot]
  · intro t ht
    have ht_pc := Finset.mem_powersetCard.mp ht
    have hne : t.Nonempty := Finset.card_pos.mp (by rw [ht_pc.2]; omega)
    exact Finset.insert_erase (Finset.max'_mem t hne)
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨hlq, _⟩, ⟨hs, _⟩⟩
    have hnot : p.1 ∉ p.2 := by
      intro hmem
      have hle := (Finset.mem_Icc.mp (hs hmem)).2
      omega
    rw [Finset.prod_insert hnot, mul_inv]

/-- For `1 ≤ l ≤ k`, `compositionInvProdSum k l` equals `(l! / k) * prefixInvProdSum k l`. -/
theorem compositionInvProdSum_eq_factorial_div_mul_prefixInvProdSum {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l ≤ k) :
    compositionInvProdSum k l =
      ((Nat.factorial l : ℝ) / (k : ℝ)) * prefixInvProdSum k l := by
  induction l generalizing k with
  | zero => omega
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le hl with h1 | hl_gt
    · obtain rfl : l = 0 := by omega
      rw [compositionInvProdSum_one hlk, prefixInvProdSum_one]
      simp
    · have hl1 : 1 ≤ l := by omega
      rw [compositionInvProdSum_succ hl1 hlk]
      have hsum :
          (∑ q ∈ Finset.Icc l (k - 1), compositionInvProdSum q l) =
          (Nat.factorial l : ℝ) *
            ∑ q ∈ Finset.Icc l (k - 1), (q : ℝ)⁻¹ * prefixInvProdSum q l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [Finset.mem_Icc] at hq
        rw [ih hl1 hq.1]
        ring
      rw [hsum, prefixInvProdSum_succ_step hl1]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

end RecurrenceAndFirstIdentity

section BinomialPolynomial

/-- The generalized binomial polynomial `(k!)⁻¹ • ∏ j ∈ range k, (X - C j)` over `ℝ`,
whose evaluation at `x : ℝ` is `Ring.choose x k`. -/
noncomputable def binomialPoly (k : ℕ) : Polynomial ℝ :=
  ((Nat.factorial k : ℝ)⁻¹) • ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℝ))

/-- Unfolding lemma for `binomialPoly`. -/
theorem binomialPoly_def (k : ℕ) :
    binomialPoly k =
      ((Nat.factorial k : ℝ)⁻¹) • ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℝ)) :=
  rfl

private theorem descPochhammer_real_eq_prod_range (k : ℕ) :
    descPochhammer ℝ k = ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Finset.prod_range_succ, ih, C_eq_natCast]

/-- Relation between `binomialPoly k` and `descPochhammer ℝ k`. -/
theorem binomialPoly_eq_smul_descPochhammer (k : ℕ) :
    binomialPoly k = ((Nat.factorial k : ℝ)⁻¹) • descPochhammer ℝ k := by
  rw [binomialPoly_def, descPochhammer_real_eq_prod_range]

/-- Evaluating `binomialPoly k` at `x : ℝ` gives `Ring.choose x k`. -/
@[simp]
theorem binomialPoly_eval (k : ℕ) (x : ℝ) :
    (binomialPoly k).eval x = Ring.choose x k := by
  rw [binomialPoly_eq_smul_descPochhammer, eval_smul, smul_eq_mul]
  have hsmeval : (descPochhammer ℝ k).eval x = (descPochhammer ℤ k).smeval x := by
    rw [← descPochhammer_map (Int.castRingHom ℝ) k, eval_map,
      ← eval₂_smulOneHom_eq_smeval ℤ (descPochhammer ℤ k) x]
    congr 1
    exact RingHom.ext_int _ _
  rw [hsmeval, Ring.descPochhammer_eq_factorial_smul_choose x k, nsmul_eq_mul]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- The `l`-th derivative of any polynomial `p` evaluated at `0` equals `l! * p.coeff l`. -/
theorem iterated_deriv_eval_zero {R : Type*} [CommRing R] (p : R[X]) (l : ℕ) :
    (Polynomial.derivative^[l] p).eval 0 = (Nat.factorial l : R) * p.coeff l := by
  have h1 : Polynomial.derivative^[l] p = (Nat.factorial l • @hasseDeriv R _ l) p :=
    congrFun (factorial_smul_hasseDeriv (R := R) l).symm p
  rw [h1, LinearMap.smul_apply, nsmul_eq_mul, eval_mul, eval_natCast,
    ← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]

private theorem prod_Icc_one_eq_factorial (n : ℕ) :
    ∏ m ∈ Finset.Icc 1 n, (m : ℝ) = (Nat.factorial n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc, not_and, not_le]
      intro _
      omega
    rw [hIcc, Finset.prod_insert hnot, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private theorem sum_powersetCard_range_eq_factorial_mul {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l ≤ k) :
    (∑ t ∈ (Finset.range k).powersetCard (k - l), ∏ j ∈ t, (j : ℝ)) =
      ((k - 1).factorial : ℝ) * prefixInvProdSum k l := by
  have hsub :
      (Finset.Icc 1 (k - 1)).powersetCard (k - l) ⊆
        (Finset.range k).powersetCard (k - l) := by
    intro t ht
    rw [Finset.mem_powersetCard] at ht ⊢
    refine ⟨fun x hx ↦ ?_, ht.2⟩
    have hx' := Finset.mem_Icc.mp (ht.1 hx)
    exact Finset.mem_range.mpr (by omega)
  have hzero :
      ∀ t ∈ (Finset.range k).powersetCard (k - l),
        t ∉ (Finset.Icc 1 (k - 1)).powersetCard (k - l) →
        ∏ j ∈ t, (j : ℝ) = 0 := by
    intro t ht hnot
    rw [Finset.mem_powersetCard] at ht hnot
    have hnot_sub : ¬ t ⊆ Finset.Icc 1 (k - 1) := fun hs ↦ hnot ⟨hs, ht.2⟩
    rw [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨x, hx_t, hx_icc⟩
    have hx_range := Finset.mem_range.mp (ht.1 hx_t)
    rw [Finset.mem_Icc, not_and, not_le] at hx_icc
    have hx0 : x = 0 := by omega
    subst hx0
    exact Finset.prod_eq_zero hx_t (Nat.cast_zero)
  rw [← Finset.sum_subset hsub hzero, prefixInvProdSum_def, Finset.mul_sum]
  refine Finset.sum_bij'
    (fun t _ ↦ Finset.Icc 1 (k - 1) \ t)
    (fun s _ ↦ Finset.Icc 1 (k - 1) \ s)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_powersetCard] at ht ⊢
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr ht.1, Nat.card_Icc, ht.2]
    omega
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs.1, Nat.card_Icc, hs.2]
    omega
  · intro t ht
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp ht).1
  · intro s hs
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hs).1
  · intro t ht
    have ht_sub := (Finset.mem_powersetCard.mp ht).1
    set s := Finset.Icc 1 (k - 1) \ t
    have hdisj : Disjoint t s :=
      Finset.disjoint_left.mpr fun x hx hxs ↦ (Finset.mem_sdiff.mp hxs).2 hx
    have hunion : t ∪ s = Finset.Icc 1 (k - 1) := Finset.union_sdiff_of_subset ht_sub
    have hprod_eq :
        (∏ j ∈ t, (j : ℝ)) * (∏ q ∈ s, (q : ℝ)) = ((k - 1).factorial : ℝ) := by
      rw [← Finset.prod_union hdisj, hunion, prod_Icc_one_eq_factorial]
    have hs_ne : (∏ q ∈ s, (q : ℝ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      have hq_icc := Finset.mem_Icc.mp (Finset.sdiff_subset hq)
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [← hprod_eq, mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]

/-- For `1 ≤ l ≤ k`, `(-1)^(k - l)` times the `l`-th derivative of `binomialPoly k` at `0`
equals `(l! / k) * prefixInvProdSum k l`. -/
theorem neg_one_pow_mul_iterated_deriv_binomialPoly_eval_zero {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l ≤ k) :
    (-1 : ℝ) ^ (k - l) * ((Polynomial.derivative^[l] (binomialPoly k)).eval 0) =
      ((Nat.factorial l : ℝ) / (k : ℝ)) * prefixInvProdSum k l := by
  rw [iterated_deriv_eval_zero, binomialPoly_def, smul_eq_C_mul, coeff_C_mul]
  have hprod_coeff :
      (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℝ))).coeff l =
        (-1 : ℝ) ^ (k - l) *
          ∑ t ∈ (Finset.range k).powersetCard (k - l), ∏ j ∈ t, (j : ℝ) := by
    have hsub_add :
        (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℝ))) =
          ∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C (-(j : ℝ))) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_neg, sub_eq_add_neg]
    rw [hsub_add, Finset.prod_X_add_C_coeff (Finset.range k) (fun j ↦ -(j : ℝ))
      (by simpa using hlk)]
    simp only [Finset.card_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.prod_neg, (Finset.mem_powersetCard.mp ht).2]
  rw [hprod_coeff, sum_powersetCard_range_eq_factorial_mul hl hlk]
  have hsign : (-1 : ℝ) ^ (k - l) * (-1 : ℝ) ^ (k - l) = 1 := by
    rw [← mul_pow]
    norm_num
  have hfac_k : (Nat.factorial k : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_pred_ne : ((k - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  calc
    (-1 : ℝ) ^ (k - l) *
        ((Nat.factorial l : ℝ) * ((Nat.factorial k : ℝ)⁻¹ *
          ((-1 : ℝ) ^ (k - l) * (((k - 1).factorial : ℝ) * prefixInvProdSum k l))))
      = ((-1 : ℝ) ^ (k - l) * (-1 : ℝ) ^ (k - l)) *
          ((Nat.factorial l : ℝ) * ((k - 1).factorial : ℝ) / (Nat.factorial k : ℝ)) *
          prefixInvProdSum k l := by ring
    _ = ((Nat.factorial l : ℝ) / (k : ℝ)) * prefixInvProdSum k l := by
        rw [hsign, hfac_k]
        field_simp

/-- For `1 ≤ l ≤ k`, `compositionInvProdSum k l` equals `(-1)^(k - l)` times the `l`-th
derivative of `binomialPoly k` at `0`. -/
theorem compositionInvProdSum_eq_iterated_deriv_binomialPoly {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l ≤ k) :
    compositionInvProdSum k l =
      (-1 : ℝ) ^ (k - l) * ((Polynomial.derivative^[l] (binomialPoly k)).eval 0) :=
  (compositionInvProdSum_eq_factorial_div_mul_prefixInvProdSum hl hlk).trans
    (neg_one_pow_mul_iterated_deriv_binomialPoly_eval_zero hl hlk).symm

/-- Taylor expansion of `Ring.choose x k` in terms of the iterated derivatives of
`binomialPoly k` evaluated at `0`. -/
theorem binomialPoly_eq_sum_deriv (k : ℕ) (x : ℝ) :
    Ring.choose x k =
      ∑ l ∈ Finset.range (k + 1),
        ((Polynomial.derivative^[l] (binomialPoly k)).eval 0 / Nat.factorial l) * x ^ l := by
  rw [← binomialPoly_eval]
  have hdeg : (binomialPoly k).natDegree ≤ k := by
    rw [binomialPoly_eq_smul_descPochhammer]
    exact (natDegree_smul_le _ _).trans (descPochhammer_natDegree ℝ k).le
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [iterated_deriv_eval_zero]
  have hfac : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [mul_comm (Nat.factorial l : ℝ) _, mul_div_cancel_right₀ _ hfac]

end BinomialPolynomial

section Counterexample

/-- Explicit computation of the first derivative of `binomialPoly 2` at `0`. -/
theorem iterated_deriv_one_binomialPoly_two_eval_zero :
    (Polynomial.derivative^[1] (binomialPoly 2)).eval 0 = -1 / 2 := by
  have h :=
    neg_one_pow_mul_iterated_deriv_binomialPoly_eval_zero (k := 2) (l := 1) le_rfl (by omega)
  simp only [Nat.reduceSub, pow_one, neg_one_mul, Nat.factorial_one, Nat.cast_one,
    Nat.cast_ofNat, prefixInvProdSum_one, mul_one] at h
  linarith

/-- Explicit computation of `compositionInvProdSum 2 1`. -/
theorem compositionInvProdSum_two_one :
    compositionInvProdSum 2 1 = 1 / 2 := by
  rw [compositionInvProdSum_one (by omega)]
  norm_num

/-- At `k = 2, l = 1`, the first derivative of `binomialPoly 2` at `0` differs from
`compositionInvProdSum 2 1`. -/
theorem iterated_deriv_one_binomialPoly_two_ne :
    (Polynomial.derivative^[1] (binomialPoly 2)).eval 0 ≠ compositionInvProdSum 2 1 := by
  rw [iterated_deriv_one_binomialPoly_two_eval_zero, compositionInvProdSum_two_one]
  norm_num

/-- Counterexample showing that the sign factor `(-1)^(k - l)` cannot be omitted when
equating `(derivative^[l] (binomialPoly k)).eval 0` to `compositionInvProdSum k l`. -/
theorem not_iterated_deriv_binomialPoly_eval_zero_eq_without_sign :
    ¬ ∀ k l : ℕ, 1 ≤ l → l ≤ k →
      (Polynomial.derivative^[l] (binomialPoly k)).eval 0 = compositionInvProdSum k l := by
  intro h
  exact iterated_deriv_one_binomialPoly_two_ne (h 2 1 le_rfl (by omega))

end Counterexample

end Papers.arxiv_2307_09828
