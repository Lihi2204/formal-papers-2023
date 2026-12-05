module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Data Summarization beyond
   Monotonicity: Non-monotone Two-Stage Submodular Maximization", arXiv:2309.05183,
   https://arxiv.org/abs/2309.05183. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2309_05183.Algorithm

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Performance Analysis of `Sampling-Greedy`

This module formalizes Section 3.1 (Lemma 2, Theorem 1) and Section 3.2 (enhanced monotone
approximation bound) of Shaojie Tang, *Data Summarization beyond Monotonicity: Non-monotone
Two-Stage Submodular Maximization* (`arXiv:2309.05183`, `main.tex:204-344`), together with an
elementary self-contained proof of Lemma 2.2 of Buchbinder et al. (2014) and non-degenerate
joint-hypothesis witnesses under standard Lean axioms.

## Main definitions

- `optMarginalGain`, `IsMatchingMap`: matching-map abstraction for Lemma 2 (`main.tex:234-240`).

## Main results

- `exists_matchingMap`: existence of a valid matching map between any two subsets of cardinality
  at most `k`.
- `lemma_localGain_lower_bound`: Lemma 2 (, `main.tex:235-240`), lower-bounding
  `∇_i(x, T_i)` by `Δ_i(x, T_i) - Δ_i(π(x), T_i \ {π(x)})`.
- `expect_submodular_ge_one_sub_max_prob`: self-contained proof of Lemma 2.2 of Buchbinder et al.
  (2014) (`main.tex:304`), showing `𝔼[g(R)] ≥ (1 - p) g(∅)` when `Pr[x ∈ R] ≤ p` for all `x`.
- `theorem_samplingGreedy_nonmonotone`, `theorem_samplingGreedy_nonmonotone_opt`: Theorem 1
  (`main.tex:207-212`), proving `|S| ≤ l` and `𝔼[F(S)] ≥ (1 / (2e)) F(O)` for nonnegative
  non-monotone submodular functions.
- `theorem_samplingGreedy_monotone`, `theorem_samplingGreedy_monotone_opt`: Section 3.2
  (`main.tex:331-344`), proving `𝔼[F(S)] ≥ ((1 - 1/e²) / 2) F(O)` when each `f_i` is monotone.
- `exists_nonmonotone_instance`, `exists_monotone_instance`: concrete non-degenerate witnesses
  jointly inhabiting all hypotheses of both main theorems on `Fin 4`.
-/

public section

namespace Papers.arxiv_2309_05183

open Finset
open scoped BigOperators ENNReal

/-! ### 1. Matching Maps and Lemma 2 -/

section MatchingLemma

variable {α : Type*} [DecidableEq α]

/-- Reverse marginal gain `Δ(π(x), T \ {π(x)})`, defined to be `0` when `π(x) = none`
(`main.tex:238,258`). -/
def optMarginalGain (f : Finset α → ℝ) (T : Finset α) : Option α → ℝ
  | none => 0
  | some y => marginalGain f y (T.erase y)

/-- A matching map `π : α → Option α` from `O` into `T` as used in Lemma 2 (`main.tex:234`):
elements of `O ∩ T` map to themselves, elements of `O \ T` map either to `none` (possible only
when `|T| < k`) or to an element of `T \ O`, and no two elements of `O` map to the same element
of `T`. -/
structure IsMatchingMap (k : ℕ) (O T : Finset α) (π : α → Option α) : Prop where
  /-- Every item in `O ∩ T` is mapped to itself. -/
  mem_inter : ∀ x ∈ O, x ∈ T → π x = some x
  /-- Every item in `O \ T` is mapped to `none` (when `|T| < k`) or to an item in `T \ O`. -/
  mem_sdiff : ∀ x ∈ O, x ∉ T →
    (π x = none ∧ T.card < k) ∨ ∃ y ∈ T \ O, π x = some y
  /-- No two distinct items in `O` are mapped to the same item. -/
  injOn_some : ∀ x₁ ∈ O, ∀ x₂ ∈ O, ∀ y : α,
    π x₁ = some y → π x₂ = some y → x₁ = x₂

/-- For any two subsets `O, T` with `|O| ≤ k` and `|T| ≤ k`, there exists a valid matching map
`IsMatchingMap k O T π` (`main.tex:234`). -/
theorem exists_matchingMap {k : ℕ} {O T : Finset α}
    (hO : O.card ≤ k) (hT : T.card ≤ k) :
    ∃ π : α → Option α, IsMatchingMap k O T π := by
  classical
  let A : Finset α := O \ T
  let B : Finset α := T \ O
  have hOcard : A.card + (O ∩ T).card = O.card := card_sdiff_add_card_inter O T
  have hTcard : B.card + (O ∩ T).card = T.card := by
    rw [inter_comm]
    exact card_sdiff_add_card_inter T O
  by_cases hle : A.card ≤ B.card
  · have hcard_coe : Fintype.card A ≤ Fintype.card B := by
      simpa only [Fintype.card_coe] using hle
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard_coe
    refine ⟨fun x ↦ if x ∈ O ∩ T then some x else if hx : x ∈ A then some (e ⟨x, hx⟩).1 else none,
      ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hxO hxT
      have hmem : x ∈ O ∩ T := mem_inter.mpr ⟨hxO, hxT⟩
      simp only [hmem, ↓reduceIte]
    · intro x hxO hxT
      have hnot : x ∉ O ∩ T := fun h ↦ hxT (mem_inter.mp h).2
      have hxA : x ∈ A := mem_sdiff.mpr ⟨hxO, hxT⟩
      refine Or.inr ⟨(e ⟨x, hxA⟩).1, (e ⟨x, hxA⟩).2, ?_⟩
      simp only [hnot, ↓reduceIte, hxA, ↓reduceDIte]
    · intro x₁ hx₁ x₂ hx₂ y h1 h2
      by_cases hT₁ : x₁ ∈ T <;> by_cases hT₂ : x₂ ∈ T
      · have hm₁ : x₁ ∈ O ∩ T := mem_inter.mpr ⟨hx₁, hT₁⟩
        have hm₂ : x₂ ∈ O ∩ T := mem_inter.mpr ⟨hx₂, hT₂⟩
        simp only [hm₁, hm₂, ↓reduceIte, Option.some.injEq] at h1 h2
        exact h1.trans h2.symm
      · have hm₁ : x₁ ∈ O ∩ T := mem_inter.mpr ⟨hx₁, hT₁⟩
        have hn₂ : x₂ ∉ O ∩ T := fun h ↦ hT₂ (mem_inter.mp h).2
        have hxA₂ : x₂ ∈ A := mem_sdiff.mpr ⟨hx₂, hT₂⟩
        simp only [hm₁, hn₂, ↓reduceIte, hxA₂, ↓reduceDIte, Option.some.injEq] at h1 h2
        have hyB : y ∈ B := h2 ▸ (e ⟨x₂, hxA₂⟩).2
        exact ((mem_sdiff.mp hyB).2 (h1 ▸ hx₁)).elim
      · have hn₁ : x₁ ∉ O ∩ T := fun h ↦ hT₁ (mem_inter.mp h).2
        have hm₂ : x₂ ∈ O ∩ T := mem_inter.mpr ⟨hx₂, hT₂⟩
        have hxA₁ : x₁ ∈ A := mem_sdiff.mpr ⟨hx₁, hT₁⟩
        simp only [hn₁, hm₂, ↓reduceIte, hxA₁, ↓reduceDIte, Option.some.injEq] at h1 h2
        have hyB : y ∈ B := h1 ▸ (e ⟨x₁, hxA₁⟩).2
        exact ((mem_sdiff.mp hyB).2 (h2 ▸ hx₂)).elim
      · have hn₁ : x₁ ∉ O ∩ T := fun h ↦ hT₁ (mem_inter.mp h).2
        have hn₂ : x₂ ∉ O ∩ T := fun h ↦ hT₂ (mem_inter.mp h).2
        have hxA₁ : x₁ ∈ A := mem_sdiff.mpr ⟨hx₁, hT₁⟩
        have hxA₂ : x₂ ∈ A := mem_sdiff.mpr ⟨hx₂, hT₂⟩
        simp only [hn₁, hn₂, ↓reduceIte, hxA₁, hxA₂, ↓reduceDIte, Option.some.injEq] at h1 h2
        have heq : e ⟨x₁, hxA₁⟩ = e ⟨x₂, hxA₂⟩ := Subtype.ext (h1.trans h2.symm)
        exact congrArg Subtype.val (e.injective heq)
  · have hlt : T.card < k := by omega
    have hcard_coe : Fintype.card B ≤ Fintype.card A := by
      simp only [Fintype.card_coe]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard_coe
    refine ⟨fun x ↦ if x ∈ O ∩ T then some x
        else if h : ∃ y : B, (e y).1 = x then some (Classical.choose h).1 else none, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hxO hxT
      have hmem : x ∈ O ∩ T := mem_inter.mpr ⟨hxO, hxT⟩
      simp only [hmem, ↓reduceIte]
    · intro x hxO hxT
      have hnot : x ∉ O ∩ T := fun h ↦ hxT (mem_inter.mp h).2
      by_cases hex : ∃ y : B, (e y).1 = x
      · refine Or.inr ⟨(Classical.choose hex).1, (Classical.choose hex).2, ?_⟩
        simp only [hnot, ↓reduceIte, hex, ↓reduceDIte]
      · refine Or.inl ⟨?_, hlt⟩
        simp only [hnot, ↓reduceIte, hex, ↓reduceDIte]
    · intro x₁ hx₁ x₂ hx₂ y h1 h2
      by_cases hT₁ : x₁ ∈ T <;> by_cases hT₂ : x₂ ∈ T
      · have hm₁ : x₁ ∈ O ∩ T := mem_inter.mpr ⟨hx₁, hT₁⟩
        have hm₂ : x₂ ∈ O ∩ T := mem_inter.mpr ⟨hx₂, hT₂⟩
        simp only [hm₁, hm₂, ↓reduceIte, Option.some.injEq] at h1 h2
        exact h1.trans h2.symm
      · have hm₁ : x₁ ∈ O ∩ T := mem_inter.mpr ⟨hx₁, hT₁⟩
        have hn₂ : x₂ ∉ O ∩ T := fun h ↦ hT₂ (mem_inter.mp h).2
        simp only [hm₁, hn₂, ↓reduceIte] at h1 h2
        split_ifs at h2 with hex₂
        simp only [Option.some.injEq] at h1 h2
        have hyB : y ∈ B := h2 ▸ (Classical.choose hex₂).2
        exact ((mem_sdiff.mp hyB).2 (h1 ▸ hx₁)).elim
      · have hn₁ : x₁ ∉ O ∩ T := fun h ↦ hT₁ (mem_inter.mp h).2
        have hm₂ : x₂ ∈ O ∩ T := mem_inter.mpr ⟨hx₂, hT₂⟩
        simp only [hn₁, hm₂, ↓reduceIte] at h1 h2
        split_ifs at h1 with hex₁
        simp only [Option.some.injEq] at h1 h2
        have hyB : y ∈ B := h1 ▸ (Classical.choose hex₁).2
        exact ((mem_sdiff.mp hyB).2 (h2 ▸ hx₂)).elim
      · have hn₁ : x₁ ∉ O ∩ T := fun h ↦ hT₁ (mem_inter.mp h).2
        have hn₂ : x₂ ∉ O ∩ T := fun h ↦ hT₂ (mem_inter.mp h).2
        simp only [hn₁, hn₂, ↓reduceIte] at h1 h2
        split_ifs at h1 with hex₁
        split_ifs at h2 with hex₂
        simp only [Option.some.injEq] at h1 h2
        have hcho : Classical.choose hex₁ = Classical.choose hex₂ :=
          Subtype.ext (h1.trans h2.symm)
        have hx1eq := Classical.choose_spec hex₁
        have hx2eq := Classical.choose_spec hex₂
        rw [← hx1eq, ← hx2eq, hcho]

/-- **Lemma 2** (, `main.tex:235-240`): for any submodular `f`, trimmed `T` with
`|T| ≤ k`, matching map `π` for `(O, T)`, and item `x ∈ O`,
`∇(x, T) ≥ Δ(x, T) - Δ(π(x), T \ {π(x)})`. -/
theorem lemma_localGain_lower_bound {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) {k : ℕ} {O T : Finset α}
    (hTcard : T.card ≤ k) (hTtrim : IsTrimmed f T)
    {π : α → Option α} (hπ : IsMatchingMap k O T π)
    {x : α} (hx : x ∈ O) :
    marginalGain f x T - optMarginalGain f T (π x) ≤ localGain f k x T := by
  by_cases hxT : x ∈ T
  · have hpi : π x = some x := hπ.mem_inter x hx hxT
    have htrim : 0 ≤ f T - f (T.erase x) := hTtrim.sub_erase_nonneg hxT
    rw [hpi, optMarginalGain, marginalGain_of_mem f hxT, localGain_of_mem f k hxT,
      marginalGain_erase_eq_sub f hxT]
    linarith
  · rcases hπ.mem_sdiff x hx hxT with ⟨hnone, hlt⟩ | ⟨y, hy, hsome⟩
    · rw [hnone, optMarginalGain, sub_zero]
      exact marginalGain_le_localGain f hxT hlt
    · have hyT : y ∈ T := (mem_sdiff.mp hy).1
      have hxy : x ≠ y := fun h ↦ hxT (h ▸ hyT)
      have hswap : swapGain f x y T ≤ localGain f k x T :=
        swapGain_le_localGain f hxT hTcard hyT
      have hsub : T.erase y ⊆ (insert x T).erase y := erase_subset_erase y (subset_insert x T)
      have hdr : marginalGain f y ((insert x T).erase y) ≤ marginalGain f y (T.erase y) :=
        diminishingReturns_of_isSubmodular hf hsub (notMem_erase y _)
      have hcomm : (insert x T).erase y = insert x (T.erase y) := erase_insert_of_ne hxy
      have hins : insert y ((insert x T).erase y) = insert x T :=
        insert_erase (mem_insert_of_mem hyT)
      rw [hsome, optMarginalGain]
      rw [swapGain_eq_sub] at hswap
      rw [marginalGain_eq_sub, marginalGain_eq_sub, hins, hcomm] at hdr
      rw [marginalGain_eq_sub, marginalGain_eq_sub]
      linarith

/-- Sum of `optMarginalGain` over `O` is bounded above by `f T` (`main.tex:285`, Equation (5)). -/
theorem sum_optMarginalGain_le {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f)
    (hf0 : 0 ≤ f ∅) {k : ℕ} {O T : Finset α} (hTtrim : IsTrimmed f T)
    {π : α → Option α} (hπ : IsMatchingMap k O T π) :
    ∑ x ∈ O, optMarginalGain f T (π x) ≤ f T := by
  classical
  let hit : Finset α := O.filter (fun x ↦ (π x).isSome)
  have hsum_hit : ∑ x ∈ O, optMarginalGain f T (π x) = ∑ x ∈ hit, optMarginalGain f T (π x) := by
    symm
    refine sum_subset (filter_subset _ O) ?_
    intro x hxO hxnot
    have hnone : π x = none := by
      cases h : π x with
      | none => rfl
      | some y =>
        exfalso
        exact hxnot (mem_filter.mpr ⟨hxO, by simp only [h, Option.isSome_some]⟩)
    simp only [hnone, optMarginalGain]
  rw [hsum_hit]
  let g : α → α := fun x ↦ (π x).getD x
  have hmaps : ∀ x ∈ hit, g x ∈ T := by
    intro x hx
    have hxO : x ∈ O := (mem_filter.mp hx).1
    have hsome : (π x).isSome := (mem_filter.mp hx).2
    by_cases hxT : x ∈ T
    · have hpi := hπ.mem_inter x hxO hxT
      simp only [g, hpi, Option.getD_some]
      exact hxT
    · rcases hπ.mem_sdiff x hxO hxT with ⟨hnone, _⟩ | ⟨y, hy, hpi⟩
      · simp only [hnone, Option.isSome_none, Bool.false_eq_true] at hsome
      · simp only [g, hpi, Option.getD_some]
        exact (mem_sdiff.mp hy).1
  have hinj : Set.InjOn g hit := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hxO₁ : x₁ ∈ O := (mem_filter.mp hx₁).1
    have hxO₂ : x₂ ∈ O := (mem_filter.mp hx₂).1
    have hs₁ : (π x₁).isSome := (mem_filter.mp hx₁).2
    have hs₂ : (π x₂).isSome := (mem_filter.mp hx₂).2
    obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp hs₁
    obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp hs₂
    have hy : y₁ = y₂ := by
      simpa only [g, hy₁, hy₂, Option.getD_some] using heq
    exact hπ.injOn_some x₁ hxO₁ x₂ hxO₂ y₁ hy₁ (hy ▸ hy₂)
  have hcongr : ∑ x ∈ hit, optMarginalGain f T (π x) =
      ∑ x ∈ hit, marginalGain f (g x) (T.erase (g x)) := by
    refine sum_congr rfl fun x hx ↦ ?_
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hx).2
    simp only [g, hy, optMarginalGain, Option.getD_some]
  rw [hcongr, ← sum_image (f := fun y ↦ marginalGain f y (T.erase y)) hinj]
  have himg_sub : hit.image g ⊆ T := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hmaps x hx
  have hle_T : ∑ y ∈ hit.image g, marginalGain f y (T.erase y) ≤
      ∑ y ∈ T, marginalGain f y (T.erase y) := by
    refine sum_le_sum_of_subset_of_nonneg himg_sub ?_
    intro y hy _
    rw [marginalGain_erase_eq_sub f hy]
    exact hTtrim.sub_erase_nonneg hy
  have hrev := submodular_sum_reverse_marginal_le hf T
  linarith

/-- Single-function local-search sum lower bound (`main.tex:291-294`, Equation (16)):
`f (O ∪ T) - 2 f T ≤ ∑ x ∈ O, ∇(x, T)`. -/
theorem sum_localGain_ge_union_sub_two {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f)
    (hf0 : 0 ≤ f ∅) {k : ℕ} {O T : Finset α}
    (hOcard : O.card ≤ k) (hTcard : T.card ≤ k) (hTtrim : IsTrimmed f T) :
    f (O ∪ T) - 2 * f T ≤ ∑ x ∈ O, localGain f k x T := by
  obtain ⟨π, hπ⟩ := exists_matchingMap hOcard hTcard
  have h1 : ∑ x ∈ O, (marginalGain f x T - optMarginalGain f T (π x)) ≤
      ∑ x ∈ O, localGain f k x T :=
    sum_le_sum fun x hx ↦ lemma_localGain_lower_bound hf hTcard hTtrim hπ hx
  rw [sum_sub_distrib] at h1
  have h2 := submodular_sum_marginalGain_ge hf O T
  have h3 := sum_optMarginalGain_le hf hf0 hTtrim hπ
  linarith

/-- Deterministic per-round lower bound on the top-`l` average local gain
(`main.tex:224-294`, Equations (7), (8), (16)). -/
theorem round_topL_avg_gain_ge {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    {f : ι → Finset Ω → ℝ} (hsub : ∀ i, TauCeti.IsSubmodular (f i))
    (hnonneg : ∀ i A, 0 ≤ f i A) {k l t : ℕ} (hl : 0 < l)
    {st : SamplingGreedyState Ω ι l} (hst : IsValidState f k l t st)
    {O : Finset Ω} (hO : O.card ≤ l)
    {Osub : ι → Finset Ω} (hOsub_sub : ∀ i, Osub i ⊆ O) (hOsub_card : ∀ i, (Osub i).card ≤ k) :
    (1 / (l : ℝ)) *
        ∑ i : ι, (extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i) -
          2 * extendDummy (f i) (st.subSols i)) ≤
      (1 / (l : ℝ)) * ∑ x ∈ topLSet f k l st, combinedGain f k l st x := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let D : Finset (Ω ⊕ Fin l) :=
    ((Finset.univ : Finset (Fin l)).filter (fun d ↦ d.val < l - O.card)).map
      ⟨Sum.inr, Sum.inr_injective⟩
  let Oext : Finset (Ω ⊕ Fin l) := embedReal (l := l) O ∪ D
  have hdisj : Disjoint (embedReal (l := l) O) D := by
    rw [disjoint_left]
    intro z hz1 hz2
    rw [mem_embedReal] at hz1
    obtain ⟨x, _, rfl⟩ := hz1
    rw [mem_map] at hz2
    obtain ⟨d, _, hd⟩ := hz2
    exact Sum.inl_ne_inr hd.symm
  have hDcard : D.card = l - O.card := by
    simp only [D, card_map]
    have hbij : ((Finset.univ : Finset (Fin l)).filter (fun d ↦ d.val < l - O.card)).card =
        (Finset.range (l - O.card)).card := by
      refine card_bij (fun d _ ↦ d.val) ?_ ?_ ?_
      · intro d hd
        exact mem_range.mpr (mem_filter.mp hd).2
      · intro d₁ _ d₂ _ h
        exact Fin.ext h
      · intro b hb
        have hlt : b < l - O.card := mem_range.mp hb
        refine ⟨⟨b, by omega⟩, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
    rw [hbij, card_range]
  have hOext_card : Oext.card = l := by
    rw [card_union_of_disjoint hdisj, card_embedReal, hDcard]
    omega
  have hstep1 : ∑ x ∈ Oext, combinedGain f k l st x ≤
      ∑ x ∈ topLSet f k l st, combinedGain f k l st x :=
    sum_le_sum_topLSet f k l st hOext_card
  have hstep2 : ∑ x ∈ embedReal (l := l) O, combinedGain f k l st x ≤
      ∑ x ∈ Oext, combinedGain f k l st x :=
    sum_le_sum_of_subset_of_nonneg subset_union_left fun x _ _ ↦ combinedGain_nonneg f k l st x
  have hstep3 : ∑ i : ι, ∑ x ∈ embedReal (l := l) (Osub i),
      localGain (extendDummy (f i)) k x (st.subSols i) ≤
      ∑ x ∈ embedReal (l := l) O, combinedGain f k l st x := by
    simp only [combinedGain_eq_sum]
    rw [sum_comm]
    refine sum_le_sum fun i _ ↦ ?_
    have hsub_i : embedReal (l := l) (Osub i) ⊆ embedReal (l := l) O :=
      embedReal_mono (hOsub_sub i)
    exact sum_le_sum_of_subset_of_nonneg hsub_i fun x _ _ ↦ localGain_nonneg _ _ _ _
  have hstep4 : ∑ i : ι,
      (extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i) -
        2 * extendDummy (f i) (st.subSols i)) ≤
      ∑ i : ι, ∑ x ∈ embedReal (l := l) (Osub i),
        localGain (extendDummy (f i)) k x (st.subSols i) := by
    refine sum_le_sum fun i _ ↦ ?_
    refine sum_localGain_ge_union_sub_two (isSubmodular_extendDummy (hsub i))
      (extendDummy_nonneg (hnonneg i) ∅) ?_ (hst.subSols_card_le i) (hst.subSols_trimmed i)
    rw [card_embedReal]
    exact hOsub_card i
  exact hstep4.trans (hstep3.trans (hstep2.trans hstep1))

end MatchingLemma

/-! ### 2. Lemma 2.2 of Buchbinder et al. (2014) -/

section BuchbinderLemma

/-- Summation-by-parts identity underlying the Lovász-extension lower bound. -/
private theorem sum_by_parts_prefix (a v : ℕ → ℝ) :
    ∀ k : ℕ,
      v 0 + ∑ r ∈ Finset.range k, a r * (v (r + 1) - v r) =
        (1 - a 0) * v 0 + (∑ r ∈ Finset.range k, (a r - a (r + 1)) * v (r + 1)) +
          a k * v k := by
  intro k
  induction k with
  | zero =>
    simp only [range_zero, sum_empty, add_zero]
    ring
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith

/-- Self-contained proof of Lemma 2.2 of Buchbinder et al. (2014) (`main.tex:304`):
if `g : Finset α → ℝ` is nonnegative and submodular, and a random subset `R ~ μ` includes
each element `x : α` with probability at most `p` (with `0 ≤ p`), then
`𝔼[g(R)] ≥ (1 - p) g(∅)`. -/
theorem expect_submodular_ge_one_sub_max_prob {α : Type*} [Fintype α] [DecidableEq α]
    {g : Finset α → ℝ} (hg_sub : TauCeti.IsSubmodular g) (hg_nonneg : ∀ A, 0 ≤ g A)
    (μ : PMF (Finset α)) {p : ℝ} (hp0 : 0 ≤ p)
    (hprob : ∀ x : α, pmfExpect μ (fun R ↦ if x ∈ R then 1 else 0) ≤ p) :
    (1 - p) * g ∅ ≤ pmfExpect μ g := by
  let n : ℕ := Fintype.card α
  let e₀ : Fin n ≃ α := (Fintype.equivFin α).symm
  let q : α → ℝ := fun x ↦ pmfExpect μ (fun R ↦ if x ∈ R then 1 else 0)
  have hq_nonneg : ∀ x, 0 ≤ q x := fun x ↦
    pmfExpect_nonneg fun R ↦ by split_ifs <;> norm_num
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc (fun i : Fin n ↦ q (e₀ i))
  let e : Fin n ≃ α := σ.trans e₀
  have hanti : ∀ i j : Fin n, i ≤ j → q (e j) ≤ q (e i) :=
    fun i j hij ↦ Tuple.antitone_sortDesc (fun r : Fin n ↦ q (e₀ r)) hij
  let P : ℕ → Finset α :=
    fun j ↦ ((Finset.univ : Finset (Fin n)).filter (fun r ↦ r.val < j)).map e.toEmbedding
  have hP0 : P 0 = ∅ := by
    ext x
    simp only [P, mem_map, mem_filter, mem_univ, true_and, Nat.not_lt_zero, false_and,
      exists_false, notMem_empty]
  have hPn : P n = Finset.univ := by
    ext x
    simp only [P, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm x, (e.symm x).isLt, e.apply_symm_apply x⟩⟩
  have hPstep : ∀ (j : ℕ) (hj : j < n),
      e ⟨j, hj⟩ ∉ P j ∧ P (j + 1) = insert (e ⟨j, hj⟩) (P j) := by
    intro j hj
    constructor
    · intro hmem
      simp only [P, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding] at hmem
      obtain ⟨r, hr, heq⟩ := hmem
      have hrj : r = ⟨j, hj⟩ := e.injective heq
      rw [hrj] at hr
      exact Nat.lt_irrefl j hr
    · ext x
      simp only [P, mem_insert, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨r, hr, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact Or.inr ⟨r, hlt, rfl⟩
        · left
          congr 1
          exact Fin.ext heq
      · rintro (rfl | ⟨r, hr, rfl⟩)
        · exact ⟨⟨j, hj⟩, Nat.lt_succ_self j, rfl⟩
        · exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩
  have hpt : ∀ (R : Finset α) (j : ℕ), j ≤ n →
      g ∅ + ∑ r ∈ Finset.range j,
          (if h : r < n then
            (if e ⟨r, h⟩ ∈ R then (1 : ℝ) else 0) * (g (P (r + 1)) - g (P r))
          else 0) ≤ g (R ∩ P j) := by
    intro R j
    induction j with
    | zero =>
      intro _
      simp only [range_zero, sum_empty, add_zero, hP0, inter_empty, le_refl]
    | succ j ih =>
      intro hjn
      have hj : j < n := Nat.lt_of_succ_le hjn
      have hIH := ih (Nat.le_of_lt hj)
      obtain ⟨hnot, hPsucc⟩ := hPstep j hj
      rw [sum_range_succ, dite_eq_left hj, hPsucc]
      by_cases hmem : e ⟨j, hj⟩ ∈ R
      · have hinter : R ∩ insert (e ⟨j, hj⟩) (P j) = insert (e ⟨j, hj⟩) (R ∩ P j) := by
          ext z
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hzR, rfl | hzP⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hzR, hzP⟩
          · rintro (rfl | ⟨hzR, hzP⟩)
            · exact ⟨hmem, Or.inl rfl⟩
            · exact ⟨hzR, Or.inr hzP⟩
        have hdr := diminishingReturns_of_isSubmodular hg_sub
          (inter_subset_right (s₁ := R) (s₂ := P j)) hnot
        rw [hinter, ite_eq_left hmem, one_mul]
        rw [marginalGain_eq_sub, marginalGain_eq_sub] at hdr
        linarith
      · have hinter : R ∩ insert (e ⟨j, hj⟩) (P j) = R ∩ P j := by
          ext z
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hzR, rfl | hzP⟩
            · exact (hmem hzR).elim
            · exact ⟨hzR, hzP⟩
          · rintro ⟨hzR, hzP⟩
            exact ⟨hzR, Or.inr hzP⟩
        rw [hinter, ite_eq_right hmem, zero_mul, add_zero]
        exact hIH
  let a : ℕ → ℝ := fun r ↦ if h : r < n then q (e ⟨r, h⟩) else 0
  have hexp_ge : g ∅ + ∑ r ∈ Finset.range n, a r * (g (P (r + 1)) - g (P r)) ≤ pmfExpect μ g := by
    have hpt_n : ∀ R : Finset α,
        g ∅ + ∑ r ∈ Finset.range n,
          (if h : r < n then
            (if e ⟨r, h⟩ ∈ R then (1 : ℝ) else 0) * (g (P (r + 1)) - g (P r))
          else 0) ≤ g R := by
      intro R
      simpa only [hPn, inter_univ] using hpt R n le_rfl
    have hmono := pmfExpect_mono (μ := μ) hpt_n
    rw [pmfExpect_add, pmfExpect_const, pmfExpect_sum] at hmono
    have hsum_eq :
        ∑ r ∈ Finset.range n,
          pmfExpect μ (fun R ↦ if h : r < n then
            (if e ⟨r, h⟩ ∈ R then (1 : ℝ) else 0) * (g (P (r + 1)) - g (P r)) else 0) =
        ∑ r ∈ Finset.range n, a r * (g (P (r + 1)) - g (P r)) := by
      refine sum_congr rfl fun r hr ↦ ?_
      have hrn : r < n := mem_range.mp hr
      simp only [a, hrn, ↓reduceDIte]
      have hcomm :
          (fun R : Finset α ↦ (if e ⟨r, hrn⟩ ∈ R then (1 : ℝ) else 0) * (g (P (r + 1)) - g (P r))) =
          (fun R : Finset α ↦
            (g (P (r + 1)) - g (P r)) * (if e ⟨r, hrn⟩ ∈ R then (1 : ℝ) else 0)) := by
        funext R
        ring
      rw [hcomm, pmfExpect_const_mul]
      change (g (P (r + 1)) - g (P r)) * q (e ⟨r, hrn⟩) = q (e ⟨r, hrn⟩) * (g (P (r + 1)) - g (P r))
      ring
    rwa [hsum_eq] at hmono
  have hparts := sum_by_parts_prefix a (fun j ↦ g (P j)) n
  rw [hP0] at hparts
  have han : a n = 0 := by simp only [a, lt_irrefl, ↓reduceDIte]
  have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range n, (a r - a (r + 1)) * g (P (r + 1)) := by
    refine sum_nonneg fun r hr ↦ mul_nonneg ?_ (hg_nonneg _)
    have hrn : r < n := mem_range.mp hr
    by_cases hr1 : r + 1 < n
    · simp only [a, hrn, hr1, ↓reduceDIte, sub_nonneg]
      exact hanti ⟨r, hrn⟩ ⟨r + 1, hr1⟩ (Fin.mk_le_mk.mpr (Nat.le_succ r))
    · simp only [a, hrn, hr1, ↓reduceDIte, sub_zero]
      exact hq_nonneg _
  have ha0 : a 0 ≤ p := by
    by_cases h0 : 0 < n
    · simp only [a, h0, ↓reduceDIte]
      exact hprob _
    · simp only [a, h0, ↓reduceDIte]
      exact hp0
  have hlead : (1 - p) * g ∅ ≤ (1 - a 0) * g ∅ :=
    mul_le_mul_of_nonneg_right (by linarith) (hg_nonneg ∅)
  rw [han, zero_mul, add_zero] at hparts
  linarith

end BuchbinderLemma

/-! ### 3. Recurrence Relations and Exponential Bounds -/

section Recurrences

/-- Elementary exponential bound: `1 / e ≤ (1 - 1 / l)^(l - 1)` for all `l ≥ 1`
(`main.tex:329`). -/
theorem inv_exp_one_le_one_sub_inv_pow {l : ℕ} (hl : 0 < l) :
    1 / Real.exp 1 ≤ (1 - 1 / (l : ℝ)) ^ (l - 1) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl) with rfl | hgt
  · simp only [Nat.cast_one, div_self one_ne_zero, sub_self, Nat.sub_self, pow_zero]
    rw [div_le_one (Real.exp_pos 1)]
    exact Real.one_le_exp zero_le_one
  · set m : ℕ := l - 1
    have hm_pos : 0 < m := by omega
    have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hl_eq : (l : ℝ) = (m : ℝ) + 1 := by
      have : l = m + 1 := by omega
      exact_mod_cast this
    have hbase : 1 - 1 / (l : ℝ) = (1 + 1 / (m : ℝ))⁻¹ := by
      rw [hl_eq]
      field_simp
      ring
    have hexp : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      have h1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (m : ℝ))]
      calc
        (1 + 1 / (m : ℝ)) ^ m ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) h1 m
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp 1 := by
          congr 1
          field_simp
    rw [hbase, inv_pow, one_div]
    exact inv_anti₀ (by positivity) hexp

/-- Inductive recurrence for the non-monotone analysis (`main.tex:309-329`):
if `0 ≤ X 0`, `X t ≤ X (t + 1)`, and `X (t + 1) - X t ≥ (1/l)(1 - 1/l)^t F₀ - (2/l) X t`,
then `2 X t ≥ (t / l)(1 - 1/l)^(t - 1) F₀` for all `t ≥ 1`, hence `X l ≥ (1 / (2e)) F₀`. -/
theorem nonmonotone_recurrence {l : ℕ} (hl : 0 < l) {F₀ : ℝ} (hF : 0 ≤ F₀)
    {X : ℕ → ℝ} (hX0 : 0 ≤ X 0) (hmono : ∀ t, X t ≤ X (t + 1))
    (hrec : ∀ t, (1 / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ t * F₀ - (2 / (l : ℝ)) * X t ≤
      X (t + 1) - X t) :
    (1 / (2 * Real.exp 1)) * F₀ ≤ X l := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have h1_nonneg : 0 ≤ 1 - 1 / (l : ℝ) := by
    have h1le : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    rw [sub_nonneg, div_le_one hl_pos]
    exact h1le
  have hstep : ∀ t : ℕ,
      (1 / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ t * F₀ + (1 - 1 / (l : ℝ)) * (2 * X t) ≤
        2 * X (t + 1) := by
    intro t
    have h1 := hrec t
    have h2 := hmono t
    have halg : (1 - 1 / (l : ℝ)) * (2 * X t) = 2 * X t - (2 / (l : ℝ)) * X t := by ring
    rw [halg]
    linarith
  have hind : ∀ t : ℕ, 1 ≤ t →
      ((t : ℝ) / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ (t - 1) * F₀ ≤ 2 * X t := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro _
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · have h0 := hstep 0
        simp only [pow_zero, mul_one, Nat.sub_self] at h0 ⊢
        have hnonneg : 0 ≤ (1 - 1 / (l : ℝ)) * (2 * X 0) :=
          mul_nonneg h1_nonneg (by linarith)
        linarith
      · have hIH := ih ht
        have hst := hstep t
        have hmul := mul_le_mul_of_nonneg_left hIH h1_nonneg
        have hpow : (1 - 1 / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ (t - 1) =
            (1 - 1 / (l : ℝ)) ^ t := by
          rw [← pow_succ', Nat.sub_add_cancel ht]
        have hlhs : (1 / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ t * F₀ +
            (1 - 1 / (l : ℝ)) * (((t : ℝ) / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ (t - 1) * F₀) =
            (((t + 1 : ℕ) : ℝ) / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ t * F₀ := by
          push_cast
          calc
            (1 / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ t * F₀ +
                (1 - 1 / (l : ℝ)) * (((t : ℝ) / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ (t - 1) * F₀)
                = (1 / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ t * F₀ +
                  ((t : ℝ) / (l : ℝ)) * ((1 - 1 / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ (t - 1)) * F₀ := by
                  ring
            _ = (1 / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ t * F₀ +
                ((t : ℝ) / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ t * F₀ := by rw [hpow]
            _ = (((t : ℝ) + 1) / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ t * F₀ := by ring
        simp only [Nat.add_sub_cancel]
        linarith
  have hfinal := hind l hl
  have hdiv : ((l : ℝ) / (l : ℝ)) = 1 := div_self (ne_of_gt hl_pos)
  rw [hdiv, one_mul] at hfinal
  have hexp := inv_exp_one_le_one_sub_inv_pow hl
  have h1 : (1 / Real.exp 1) * F₀ ≤ (1 - 1 / (l : ℝ)) ^ (l - 1) * F₀ :=
    mul_le_mul_of_nonneg_right hexp hF
  have halg : (1 / (2 * Real.exp 1)) * F₀ = ((1 / Real.exp 1) * F₀) / 2 := by ring
  rw [halg]
  linarith

/-- Inductive recurrence for the monotone analysis (`main.tex:340-343`):
if `0 ≤ X 0`, `X t ≤ X (t + 1)`, and `X (t + 1) - X t ≥ (1/l) F₀ - (2/l) X t`,
then `X l ≥ ((1 - 1 / e²) / 2) F₀` for all `l ≥ 1`. -/
theorem monotone_recurrence {l : ℕ} (hl : 0 < l) {F₀ : ℝ} (hF : 0 ≤ F₀)
    {X : ℕ → ℝ} (hX0 : 0 ≤ X 0) (hmono : ∀ t, X t ≤ X (t + 1))
    (hrec : ∀ t, (1 / (l : ℝ)) * F₀ - (2 / (l : ℝ)) * X t ≤ X (t + 1) - X t) :
    ((1 - 1 / (Real.exp 1) ^ 2) / 2) * F₀ ≤ X l := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl) with rfl | hgt
  · have h1 := hrec 0
    have h2 := hmono 0
    simp only [Nat.cast_one, div_one, one_mul] at h1
    have hhalf : (1 / 2 : ℝ) * F₀ ≤ X 1 := by linarith
    have hexp_pos : (0 : ℝ) < 1 / (Real.exp 1) ^ 2 := by positivity
    have hcoef : (1 - 1 / (Real.exp 1) ^ 2) / 2 ≤ 1 / 2 := by linarith
    exact (mul_le_mul_of_nonneg_right hcoef hF).trans hhalf
  · have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    have h2_le : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hgt
    have hc_nonneg : 0 ≤ 1 - 2 / (l : ℝ) := by
      rw [sub_nonneg, div_le_one hl_pos]
      exact h2_le
    have hind : ∀ t : ℕ, ((1 - (1 - 2 / (l : ℝ)) ^ t) / 2) * F₀ ≤ X t := by
      intro t
      induction t with
      | zero =>
        simp only [pow_zero, sub_self, zero_div, zero_mul]
        exact hX0
      | succ t ih =>
        have hstep := hrec t
        have hmul := mul_le_mul_of_nonneg_left ih hc_nonneg
        have halg : (1 - 2 / (l : ℝ)) * (((1 - (1 - 2 / (l : ℝ)) ^ t) / 2) * F₀) +
            (1 / (l : ℝ)) * F₀ =
            ((1 - (1 - 2 / (l : ℝ)) ^ (t + 1)) / 2) * F₀ := by
          rw [pow_succ']
          ring
        have hstep' : (1 - 2 / (l : ℝ)) * X t + (1 / (l : ℝ)) * F₀ ≤ X (t + 1) := by linarith
        linarith
    have hfinal := hind l
    have hexp_le : (1 - 2 / (l : ℝ)) ^ l ≤ 1 / (Real.exp 1) ^ 2 := by
      have h1 : 1 - 2 / (l : ℝ) ≤ Real.exp (-(2 / (l : ℝ))) := by
        linarith [Real.add_one_le_exp (-(2 / (l : ℝ)))]
      calc
        (1 - 2 / (l : ℝ)) ^ l ≤ (Real.exp (-(2 / (l : ℝ)))) ^ l :=
          pow_le_pow_left₀ hc_nonneg h1 l
        _ = Real.exp ((l : ℝ) * -(2 / (l : ℝ))) := (Real.exp_nat_mul _ l).symm
        _ = Real.exp (-2) := by
          congr 1
          field_simp
        _ = 1 / (Real.exp 1) ^ 2 := by
          rw [Real.exp_neg, ← Real.exp_nat_mul, one_div]
          norm_num
    have hcoef : (1 - 1 / (Real.exp 1) ^ 2) / 2 ≤ (1 - (1 - 2 / (l : ℝ)) ^ l) / 2 := by linarith
    exact (mul_le_mul_of_nonneg_right hcoef hF).trans hfinal

end Recurrences

/-! ### 4. Main Approximation Theorems -/

section MainTheorems

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq Ω]

/-- Expected objective value after `t` rounds of `Sampling-Greedy`. -/
private noncomputable def roundExpect (f : ι → Finset Ω → ℝ) (k l : ℕ) (hl : 0 < l) (t : ℕ) : ℝ :=
  pmfExpect (samplingGreedyRounds f k l hl t) (stateValue f)

private theorem roundExpect_zero_nonneg {f : ι → Finset Ω → ℝ}
    (hnonneg : ∀ i A, 0 ≤ f i A) (k l : ℕ) (hl : 0 < l) :
    0 ≤ roundExpect f k l hl 0 := by
  simp only [roundExpect, samplingGreedyRounds_zero, pmfExpect_pure, stateValue_initState]
  exact sum_nonneg fun i _ ↦ hnonneg i ∅

private theorem roundExpect_mono {f : ι → Finset Ω → ℝ}
    (hsub : ∀ i, TauCeti.IsSubmodular (f i)) (k l : ℕ) (hl : 0 < l) (t : ℕ) :
    roundExpect f k l hl t ≤ roundExpect f k l hl (t + 1) := by
  simp only [roundExpect, samplingGreedyRounds_succ, pmfExpect_bind]
  refine pmfExpect_mono_of_support fun st hst ↦ ?_
  have hvalid := isValidState_of_mem_support_rounds hsub k l hl t st hst
  rw [pmfExpect_samplingGreedyStep]
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  calc
    stateValue f st = (1 / (l : ℝ)) * ∑ _x ∈ topLSet f k l st, stateValue f st := by
      rw [sum_const, topLSet_card, nsmul_eq_mul]
      field_simp
    _ ≤ (1 / (l : ℝ)) * ∑ x ∈ topLSet f k l st, stateValue f (updateState f k l st x) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun x _ ↦ stateValue_le_updateState f hvalid x) (by positivity)

private theorem roundExpect_le_final_obj {f : ι → Finset Ω → ℝ}
    (hsub : ∀ i, TauCeti.IsSubmodular (f i)) (k l : ℕ) (hl : 0 < l) :
    roundExpect f k l hl l ≤ pmfExpect (samplingGreedy f k l) (twoStageObj f k) := by
  rw [roundExpect, samplingGreedy_of_pos f k l hl, pmfExpect_map]
  refine pmfExpect_mono_of_support fun st hst ↦ ?_
  exact stateValue_le_twoStageObj f (isValidState_of_mem_support_rounds hsub k l hl l st hst)

private theorem roundExpect_step_ge {f : ι → Finset Ω → ℝ}
    (hsub : ∀ i, TauCeti.IsSubmodular (f i)) (hnonneg : ∀ i A, 0 ≤ f i A)
    {k l : ℕ} (hl : 0 < l) {O : Finset Ω} (hO : O.card ≤ l)
    {Osub : ι → Finset Ω} (hOsub_sub : ∀ i, Osub i ⊆ O) (hOsub_card : ∀ i, (Osub i).card ≤ k)
    (t : ℕ) :
    (1 / (l : ℝ)) *
        (∑ i : ι, pmfExpect (samplingGreedyRounds f k l hl t)
          (fun st ↦ extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i))) -
      (2 / (l : ℝ)) * roundExpect f k l hl t ≤
      roundExpect f k l hl (t + 1) - roundExpect f k l hl t := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have h1 : pmfExpect (samplingGreedyRounds f k l hl t)
      (fun st ↦ (1 / (l : ℝ)) * ∑ x ∈ topLSet f k l st, combinedGain f k l st x) ≤
      roundExpect f k l hl (t + 1) - roundExpect f k l hl t := by
    simp only [roundExpect, samplingGreedyRounds_succ, pmfExpect_bind, ← pmfExpect_sub]
    refine pmfExpect_mono_of_support fun st hst ↦ ?_
    have hvalid := isValidState_of_mem_support_rounds hsub k l hl t st hst
    rw [pmfExpect_samplingGreedyStep]
    have hconst : stateValue f st =
        (1 / (l : ℝ)) * ∑ _x ∈ topLSet f k l st, stateValue f st := by
      rw [sum_const, topLSet_card, nsmul_eq_mul]
      field_simp
    have hdiff :
        (1 / (l : ℝ)) * ∑ x ∈ topLSet f k l st, stateValue f (updateState f k l st x) -
          stateValue f st =
        (1 / (l : ℝ)) * ∑ x ∈ topLSet f k l st,
          (stateValue f (updateState f k l st x) - stateValue f st) := by
      rw [sum_sub_distrib, mul_sub, ← hconst]
    rw [hdiff]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (by positivity)
    linarith [stateValue_add_combinedGain_le f hvalid x]
  have h2 : pmfExpect (samplingGreedyRounds f k l hl t)
      (fun st ↦ (1 / (l : ℝ)) * ∑ i : ι,
        (extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i) -
          2 * extendDummy (f i) (st.subSols i))) ≤
      pmfExpect (samplingGreedyRounds f k l hl t)
        (fun st ↦ (1 / (l : ℝ)) * ∑ x ∈ topLSet f k l st, combinedGain f k l st x) :=
    pmfExpect_mono_of_support fun st hst ↦
      round_topL_avg_gain_ge hsub hnonneg hl
        (isValidState_of_mem_support_rounds hsub k l hl t st hst) hO hOsub_sub hOsub_card
  have heq : pmfExpect (samplingGreedyRounds f k l hl t)
      (fun st ↦ (1 / (l : ℝ)) * ∑ i : ι,
        (extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i) -
          2 * extendDummy (f i) (st.subSols i))) =
      (1 / (l : ℝ)) *
        (∑ i : ι, pmfExpect (samplingGreedyRounds f k l hl t)
          (fun st ↦ extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i))) -
      (2 / (l : ℝ)) * roundExpect f k l hl t := by
    rw [pmfExpect_const_mul, pmfExpect_sum]
    have hsub_split :
        ∑ i : ι, pmfExpect (samplingGreedyRounds f k l hl t)
          (fun st ↦ extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i) -
            2 * extendDummy (f i) (st.subSols i)) =
        (∑ i : ι, pmfExpect (samplingGreedyRounds f k l hl t)
          (fun st ↦ extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i))) -
        2 * roundExpect f k l hl t := by
      simp only [pmfExpect_sub, pmfExpect_const_mul, sum_sub_distrib, ← mul_sum]
      have hst : ∑ i : ι, pmfExpect (samplingGreedyRounds f k l hl t)
          (fun st ↦ extendDummy (f i) (st.subSols i)) = roundExpect f k l hl t := by
        rw [← pmfExpect_sum, roundExpect]
        congr 1
        funext st
        exact (stateValue_eq_sum f st).symm
      rw [hst]
    rw [hsub_split]
    ring
  rw [← heq]
  exact h2.trans h1

/-- **Theorem 1** (`main.tex:207-212`): for any family of nonnegative submodular functions
`f_1, ..., f_m`, `Sampling-Greedy` outputs a random set `S` of size at most `l` such that
`𝔼[F(S)] ≥ (1 / (2e)) F(O)` for every feasible set `O` with `|O| ≤ l`. -/
theorem theorem_samplingGreedy_nonmonotone {f : ι → Finset Ω → ℝ}
    (hsub : ∀ i, TauCeti.IsSubmodular (f i)) (hnonneg : ∀ i A, 0 ≤ f i A) (k l : ℕ) :
    (∀ S ∈ (samplingGreedy f k l).support, S.card ≤ l) ∧
    ∀ O : Finset Ω, O.card ≤ l →
      (1 / (2 * Real.exp 1)) * twoStageObj f k O ≤
        pmfExpect (samplingGreedy f k l) (twoStageObj f k) := by
  refine ⟨fun S hS ↦ samplingGreedy_card_le hsub k l hS, ?_⟩
  intro O hO
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hOe : O = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hO)
    rw [hOe, samplingGreedy_zero, pmfExpect_pure]
    have hF0 : 0 ≤ twoStageObj f k ∅ := twoStageObj_nonneg hnonneg k ∅
    have hcoef : 1 / (2 * Real.exp 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Real.one_le_exp zero_le_one]
    calc
      (1 / (2 * Real.exp 1)) * twoStageObj f k ∅ ≤ 1 * twoStageObj f k ∅ :=
        mul_le_mul_of_nonneg_right hcoef hF0
      _ = twoStageObj f k ∅ := one_mul _
  · choose Osub hOsub_sub hOsub_card hOsub_val using fun i ↦ exists_eq_bestValue (f i) k O
    have hF_eq : twoStageObj f k O = ∑ i : ι, f i (Osub i) := by
      simp only [twoStageObj_eq_sum, hOsub_val]
    have hrec : ∀ t : ℕ,
        (1 / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ t * twoStageObj f k O -
          (2 / (l : ℝ)) * roundExpect f k l hl t ≤
        roundExpect f k l hl (t + 1) - roundExpect f k l hl t := by
      intro t
      have hstep := roundExpect_step_ge hsub hnonneg hl hO hOsub_sub hOsub_card t
      have hbuch : (1 - 1 / (l : ℝ)) ^ t * twoStageObj f k O ≤
          ∑ i : ι, pmfExpect (samplingGreedyRounds f k l hl t)
            (fun st ↦ extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i)) := by
        rw [hF_eq, mul_sum]
        refine sum_le_sum fun i _ ↦ ?_
        have hmap : pmfExpect (samplingGreedyRounds f k l hl t)
            (fun st ↦ extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i)) =
            pmfExpect ((samplingGreedyRounds f k l hl t).map (fun st ↦ st.subSols i))
              (fun R ↦ extendDummy (f i) (embedReal (Osub i) ∪ R)) :=
          (pmfExpect_map (samplingGreedyRounds f k l hl t) (fun st ↦ st.subSols i)
            (fun R ↦ extendDummy (f i) (embedReal (Osub i) ∪ R))).symm
        rw [hmap]
        have hp0 : 0 ≤ 1 - (1 - 1 / (l : ℝ)) ^ t := by
          have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
          have h1_nonneg : 0 ≤ 1 - 1 / (l : ℝ) := by
            have h1le : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
            rw [sub_nonneg, div_le_one hl_pos]
            exact h1le
          have hle1 : 1 - 1 / (l : ℝ) ≤ 1 := by
            have : (0 : ℝ) ≤ 1 / (l : ℝ) := by positivity
            linarith
          linarith [pow_le_one₀ h1_nonneg hle1 (n := t)]
        have hprob : ∀ x : Ω ⊕ Fin l,
            pmfExpect ((samplingGreedyRounds f k l hl t).map (fun st ↦ st.subSols i))
              (fun R ↦ if x ∈ R then 1 else 0) ≤ 1 - (1 - 1 / (l : ℝ)) ^ t := by
          intro x
          rw [pmfExpect_map, ← memSubSolProb_eq_pmfExpect]
          exact memSubSolProb_rounds_le hsub k l hl t i x
        have hlem := expect_submodular_ge_one_sub_max_prob
          (isSubmodular_union_left (isSubmodular_extendDummy (hsub i)) (embedReal (Osub i)))
          (fun R ↦ extendDummy_nonneg (hnonneg i) _)
          ((samplingGreedyRounds f k l hl t).map (fun st ↦ st.subSols i))
          hp0 hprob
        simpa only [sub_sub_cancel, union_empty, extendDummy_embedReal] using hlem
      have hmul : (1 / (l : ℝ)) * ((1 - 1 / (l : ℝ)) ^ t * twoStageObj f k O) ≤
          (1 / (l : ℝ)) * ∑ i : ι, pmfExpect (samplingGreedyRounds f k l hl t)
            (fun st ↦ extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i)) :=
        mul_le_mul_of_nonneg_left hbuch (by positivity)
      linarith
    have hbound := nonmonotone_recurrence hl (twoStageObj_nonneg hnonneg k O)
      (roundExpect_zero_nonneg hnonneg k l hl) (roundExpect_mono hsub k l hl) hrec
    exact hbound.trans (roundExpect_le_final_obj hsub k l hl)

/-- **Theorem 1** (`main.tex:207-212`) stated directly for any optimal solution
`O ∈ argmax_{S ⊆ Ω, |S| ≤ l} F(S)`. -/
theorem theorem_samplingGreedy_nonmonotone_opt {f : ι → Finset Ω → ℝ}
    (hsub : ∀ i, TauCeti.IsSubmodular (f i)) (hnonneg : ∀ i A, 0 ≤ f i A) (k l : ℕ)
    {O : Finset Ω} (hO : IsOptimalSolution f k l O) :
    (∀ S ∈ (samplingGreedy f k l).support, S.card ≤ l) ∧
    (1 / (2 * Real.exp 1)) * twoStageObj f k O ≤
      pmfExpect (samplingGreedy f k l) (twoStageObj f k) :=
  let ⟨hcard, hbound⟩ := theorem_samplingGreedy_nonmonotone hsub hnonneg k l
  ⟨hcard, hbound O hO.card_le⟩

/-- **Enhanced monotone bound** (Section 3.2, `main.tex:331-344`): when every `f_i` is both
monotone and submodular (and nonnegative), `Sampling-Greedy` achieves
`𝔼[F(S)] ≥ ((1 - 1 / e²) / 2) F(O)` for every feasible `O` with `|O| ≤ l`. -/
theorem theorem_samplingGreedy_monotone {f : ι → Finset Ω → ℝ}
    (hsub : ∀ i, TauCeti.IsSubmodular (f i)) (hnonneg : ∀ i A, 0 ≤ f i A)
    (hmono : ∀ i, Monotone (f i)) (k l : ℕ) :
    (∀ S ∈ (samplingGreedy f k l).support, S.card ≤ l) ∧
    ∀ O : Finset Ω, O.card ≤ l →
      ((1 - 1 / (Real.exp 1) ^ 2) / 2) * twoStageObj f k O ≤
        pmfExpect (samplingGreedy f k l) (twoStageObj f k) := by
  refine ⟨fun S hS ↦ samplingGreedy_card_le hsub k l hS, ?_⟩
  intro O hO
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hOe : O = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hO)
    rw [hOe, samplingGreedy_zero, pmfExpect_pure]
    have hF0 : 0 ≤ twoStageObj f k ∅ := twoStageObj_nonneg hnonneg k ∅
    have hexp_pos : (0 : ℝ) < 1 / (Real.exp 1) ^ 2 := by positivity
    have hcoef : (1 - 1 / (Real.exp 1) ^ 2) / 2 ≤ 1 := by linarith
    calc
      ((1 - 1 / (Real.exp 1) ^ 2) / 2) * twoStageObj f k ∅ ≤ 1 * twoStageObj f k ∅ :=
        mul_le_mul_of_nonneg_right hcoef hF0
      _ = twoStageObj f k ∅ := one_mul _
  · choose Osub hOsub_sub hOsub_card hOsub_val using fun i ↦ exists_eq_bestValue (f i) k O
    have hF_eq : twoStageObj f k O = ∑ i : ι, f i (Osub i) := by
      simp only [twoStageObj_eq_sum, hOsub_val]
    have hrec : ∀ t : ℕ,
        (1 / (l : ℝ)) * twoStageObj f k O - (2 / (l : ℝ)) * roundExpect f k l hl t ≤
          roundExpect f k l hl (t + 1) - roundExpect f k l hl t := by
      intro t
      have hstep := roundExpect_step_ge hsub hnonneg hl hO hOsub_sub hOsub_card t
      have hmon_sum : twoStageObj f k O ≤
          ∑ i : ι, pmfExpect (samplingGreedyRounds f k l hl t)
            (fun st ↦ extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i)) := by
        rw [hF_eq]
        refine sum_le_sum fun i _ ↦ ?_
        calc
          f i (Osub i) = pmfExpect (samplingGreedyRounds f k l hl t) (fun _ ↦ f i (Osub i)) :=
            (pmfExpect_const _ _).symm
          _ ≤ pmfExpect (samplingGreedyRounds f k l hl t)
              (fun st ↦ extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i)) := by
            refine pmfExpect_mono fun st ↦ ?_
            have hle := extendDummy_monotone (l := l) (hmono i)
              (subset_union_left (s₁ := embedReal (l := l) (Osub i)) (s₂ := st.subSols i))
            simpa only [extendDummy_embedReal] using hle
      have hmul : (1 / (l : ℝ)) * twoStageObj f k O ≤
          (1 / (l : ℝ)) * ∑ i : ι, pmfExpect (samplingGreedyRounds f k l hl t)
            (fun st ↦ extendDummy (f i) (embedReal (Osub i) ∪ st.subSols i)) :=
        mul_le_mul_of_nonneg_left hmon_sum (by positivity)
      linarith
    have hbound := monotone_recurrence hl (twoStageObj_nonneg hnonneg k O)
      (roundExpect_zero_nonneg hnonneg k l hl) (roundExpect_mono hsub k l hl) hrec
    exact hbound.trans (roundExpect_le_final_obj hsub k l hl)

/-- **Enhanced monotone bound** (Section 3.2, `main.tex:331-344`) stated directly for any
optimal solution `O ∈ argmax_{S ⊆ Ω, |S| ≤ l} F(S)`. -/
theorem theorem_samplingGreedy_monotone_opt {f : ι → Finset Ω → ℝ}
    (hsub : ∀ i, TauCeti.IsSubmodular (f i)) (hnonneg : ∀ i A, 0 ≤ f i A)
    (hmono : ∀ i, Monotone (f i)) (k l : ℕ) {O : Finset Ω}
    (hO : IsOptimalSolution f k l O) :
    (∀ S ∈ (samplingGreedy f k l).support, S.card ≤ l) ∧
    ((1 - 1 / (Real.exp 1) ^ 2) / 2) * twoStageObj f k O ≤
      pmfExpect (samplingGreedy f k l) (twoStageObj f k) :=
  let ⟨hcard, hbound⟩ := theorem_samplingGreedy_monotone hsub hnonneg hmono k l
  ⟨hcard, hbound O hO.card_le⟩

end MainTheorems

/-! ### 5. Non-Degenerate Joint Non-Vacuity Witnesses -/

section Witnesses

/-- Undirected edge-cut indicator: `1` if the cut separates `u` and `v`, `0` otherwise. -/
private def cutEdge {α : Type*} [DecidableEq α] (u v : α) (A : Finset α) : ℝ :=
  if (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A) then 1 else 0

private theorem cutEdge_nonneg {α : Type*} [DecidableEq α] (u v : α) (A : Finset α) :
    0 ≤ cutEdge u v A := by
  unfold cutEdge
  split_ifs <;> norm_num

private theorem isSubmodular_cutEdge {α : Type*} [DecidableEq α] (u v : α) :
    TauCeti.IsSubmodular (cutEdge u v) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  change cutEdge u v (A ∪ B) + cutEdge u v (A ∩ B) ≤ cutEdge u v A + cutEdge u v B
  simp only [cutEdge, mem_union, mem_inter]
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
    by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;>
    simp [huA, hvA, huB, hvB]

/-- Non-degenerate non-monotone joint witness on `Fin 4` with `m = 2`, `k = 2`, `l = 2`:
both objective functions are nonnegative, submodular, and strictly non-monotone, the optimal
solution attains strictly positive value, and Theorem 1 gives a strictly positive expected
value lower bound. -/
theorem exists_nonmonotone_instance :
    ∃ (f : Fin 2 → Finset (Fin 4) → ℝ) (O : Finset (Fin 4)),
      (∀ i, TauCeti.IsSubmodular (f i)) ∧
      (∀ i A, 0 ≤ f i A) ∧
      (∀ i, ¬ Monotone (f i)) ∧
      IsOptimalSolution f 2 2 O ∧
      0 < twoStageObj f 2 O ∧
      (1 / (2 * Real.exp 1)) * twoStageObj f 2 O ≤
        pmfExpect (samplingGreedy f 2 2) (twoStageObj f 2) := by
  let f : Fin 2 → Finset (Fin 4) → ℝ
    | 0 => fun A ↦ cutEdge (0 : Fin 4) 1 A + cutEdge (1 : Fin 4) 2 A
    | 1 => fun A ↦ cutEdge (0 : Fin 4) 2 A + cutEdge (2 : Fin 4) 3 A
  have hsub : ∀ i, TauCeti.IsSubmodular (f i) := by
    intro i
    fin_cases i
    · exact (isSubmodular_cutEdge (0 : Fin 4) 1).add (isSubmodular_cutEdge 1 2)
    · exact (isSubmodular_cutEdge (0 : Fin 4) 2).add (isSubmodular_cutEdge 2 3)
  have hnonneg : ∀ i A, 0 ≤ f i A := by
    intro i A
    fin_cases i
    · exact add_nonneg (cutEdge_nonneg _ _ _) (cutEdge_nonneg _ _ _)
    · exact add_nonneg (cutEdge_nonneg _ _ _) (cutEdge_nonneg _ _ _)
  have hnotmono : ∀ i, ¬ Monotone (f i) := by
    intro i hm
    fin_cases i
    · have hle := hm (a := ({1} : Finset (Fin 4))) (b := {0, 1, 2}) (by decide)
      have h1 : f 0 {1} = 2 := by
        simp only [f, cutEdge]
        norm_num
      have h2 : f 0 {0, 1, 2} = 0 := by
        simp only [f, cutEdge]
        norm_num
      linarith
    · have hle := hm (a := ({2} : Finset (Fin 4))) (b := {0, 2, 3}) (by decide)
      have h1 : f 1 {2} = 2 := by
        simp only [f, cutEdge]
        norm_num
      have h2 : f 1 {0, 2, 3} = 0 := by
        simp only [f, cutEdge]
        norm_num
      linarith
  obtain ⟨O, hO⟩ := exists_isOptimalSolution f 2 2
  have hpos : 0 < twoStageObj f 2 O := by
    have hge := hO.le_of_card_le ({1, 2} : Finset (Fin 4)) (by decide)
    have h0 : 2 ≤ bestValue (f 0) 2 ({1, 2} : Finset (Fin 4)) := by
      have hb := le_bestValue (f 0) (k := 2) (S := {1, 2}) (A := {1}) (by decide) (by decide)
      have hv : f 0 {1} = 2 := by
        simp only [f, cutEdge]
        norm_num
      linarith
    have h1 : 2 ≤ bestValue (f 1) 2 ({1, 2} : Finset (Fin 4)) := by
      have hb := le_bestValue (f 1) (k := 2) (S := {1, 2}) (A := {2}) (by decide) (by decide)
      have hv : f 1 {2} = 2 := by
        simp only [f, cutEdge]
        norm_num
      linarith
    have hsum : (4 : ℝ) ≤ twoStageObj f 2 ({1, 2} : Finset (Fin 4)) := by
      simp only [twoStageObj_eq_sum, Fin.sum_univ_two]
      linarith
    linarith
  exact ⟨f, O, hsub, hnonneg, hnotmono, hO, hpos,
    (theorem_samplingGreedy_nonmonotone_opt hsub hnonneg 2 2 hO).2⟩

/-- Non-degenerate monotone joint witness on `Fin 4` with `m = 2`, `k = 2`, `l = 2`:
both objective functions are nonnegative, submodular, and monotone, the optimal solution attains
strictly positive value, and the enhanced monotone theorem gives a strictly positive bound. -/
theorem exists_monotone_instance :
    ∃ (f : Fin 2 → Finset (Fin 4) → ℝ) (O : Finset (Fin 4)),
      (∀ i, TauCeti.IsSubmodular (f i)) ∧
      (∀ i A, 0 ≤ f i A) ∧
      (∀ i, Monotone (f i)) ∧
      IsOptimalSolution f 2 2 O ∧
      0 < twoStageObj f 2 O ∧
      ((1 - 1 / (Real.exp 1) ^ 2) / 2) * twoStageObj f 2 O ≤
        pmfExpect (samplingGreedy f 2 2) (twoStageObj f 2) := by
  let w₀ : Fin 4 → ℝ
    | 0 => 3
    | 1 => 1
    | 2 => 2
    | 3 => 1
  let w₁ : Fin 4 → ℝ
    | 0 => 1
    | 1 => 3
    | 2 => 1
    | 3 => 2
  let f : Fin 2 → Finset (Fin 4) → ℝ
    | 0 => fun A ↦ ∑ x ∈ A, w₀ x
    | 1 => fun A ↦ ∑ x ∈ A, w₁ x
  have hw₀ : ∀ x, 0 ≤ w₀ x := by intro x; fin_cases x <;> norm_num [w₀]
  have hw₁ : ∀ x, 0 ≤ w₁ x := by intro x; fin_cases x <;> norm_num [w₁]
  have hsub : ∀ i, TauCeti.IsSubmodular (f i) := by
    intro i
    fin_cases i
    · exact TauCeti.isSubmodular_finsetSum w₀
    · exact TauCeti.isSubmodular_finsetSum w₁
  have hnonneg : ∀ i A, 0 ≤ f i A := by
    intro i A
    fin_cases i
    · exact sum_nonneg fun x _ ↦ hw₀ x
    · exact sum_nonneg fun x _ ↦ hw₁ x
  have hmono : ∀ i, Monotone (f i) := by
    intro i A B hAB
    fin_cases i
    · exact sum_le_sum_of_subset_of_nonneg hAB fun x _ _ ↦ hw₀ x
    · exact sum_le_sum_of_subset_of_nonneg hAB fun x _ _ ↦ hw₁ x
  obtain ⟨O, hO⟩ := exists_isOptimalSolution f 2 2
  have hpos : 0 < twoStageObj f 2 O := by
    have hge := hO.le_of_card_le ({0, 1} : Finset (Fin 4)) (by decide)
    have h0 : 4 ≤ bestValue (f 0) 2 ({0, 1} : Finset (Fin 4)) := by
      have hb := le_bestValue (f 0) (k := 2) (S := {0, 1}) (A := {0, 1}) (by decide) (by decide)
      have hv : f 0 {0, 1} = 4 := by
        simp only [f, w₀]
        norm_num
      linarith
    have h1 : 4 ≤ bestValue (f 1) 2 ({0, 1} : Finset (Fin 4)) := by
      have hb := le_bestValue (f 1) (k := 2) (S := {0, 1}) (A := {0, 1}) (by decide) (by decide)
      have hv : f 1 {0, 1} = 4 := by
        simp only [f, w₁]
        norm_num
      linarith
    have hsum : (8 : ℝ) ≤ twoStageObj f 2 ({0, 1} : Finset (Fin 4)) := by
      simp only [twoStageObj_eq_sum, Fin.sum_univ_two]
      linarith
    linarith
  exact ⟨f, O, hsub, hnonneg, hmono, hO, hpos,
    (theorem_samplingGreedy_monotone_opt hsub hnonneg hmono 2 2 hO).2⟩

end Witnesses

end Papers.arxiv_2309_05183
