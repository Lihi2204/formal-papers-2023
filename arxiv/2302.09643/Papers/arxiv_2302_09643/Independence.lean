module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Durrett, "Triple birthday matches in
   the Senate: Lies, damned lies and chatGPT", arXiv:2302.09643 (v1),
   https://arxiv.org/abs/2302.09643. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2302_09643.Defs
import Mathlib.Data.Fintype.CardEmbedding
import PaperLib.Probability.Combinatorics.Birthday.Basic
import TauCeti.Probability.UniformSampling

/-!
# Section 1: Pairwise vs. Mutual Independence and Conditional Day Multiplicities

This module formalizes the exact probability and independence calculations from Section 1 of Rick
Durrett, *Triple birthday matches in the Senate: Lies, damned lies and chatGPT*
(`arXiv:2302.09643v1`), on canonical finite uniform product spaces
`uniformOn (Set.univ : Set (ι → κ))` and `Fin n → Fin d`.

## Main declarations

- `Papers.«arxiv-2302.09643».prob_pairMatchEvent`,
  `Papers.«arxiv-2302.09643».prob_inter_pairMatchEvent_of_ne`,
  `Papers.«arxiv-2302.09643».indepSet_pairMatchEvent`: exact single-pair and distinct-pair
  intersection probabilities `1 / d` and `1 / d ^ 2`, establishing pairwise independence of the
  pair-coincidence events `A_{i,j}`.
- `Papers.«arxiv-2302.09643».inter_pairMatchEvent_triangle`,
  `Papers.«arxiv-2302.09643».prob_inter_pairMatchEvent_triangle`,
  `Papers.«arxiv-2302.09643».not_iIndepSet_pairMatchEvent_triangle`: the triangle identity
  `A_{i₁,i₂} ∩ A_{i₂,i₃} ∩ A_{i₃,i₁} = A_{i₁,i₂,i₃}` with probability `1 / d ^ 2 ≠ (1 / d) ^ 3`,
  refuting mutual independence (`iIndepSet`) of the pair-coincidence events.
- `Papers.«arxiv-2302.09643».prob_all_fibers_le_one`,
  `Papers.«arxiv-2302.09643».prob_all_fibers_le_one_fin`: exact probability
  `d.descFactorial n / d ^ n` that no two individuals share a birthday.
- `Papers.«arxiv-2302.09643».prob_tripleMatchEvent`,
  `Papers.«arxiv-2302.09643».prob_inter_tripleMatchEvent`,
  `Papers.«arxiv-2302.09643».prob_inter_tripleMatchEvent_gt_mul`,
  `Papers.«arxiv-2302.09643».not_prob_inter_tripleMatchEvent_lt_mul`,
  `Papers.«arxiv-2302.09643».not_indepSet_tripleMatchEvent`: exact triple-match probability
  `1 / d ^ 2` and overlapping triple intersection probability `1 / d ^ 3 > 1 / d ^ 4` (with an
  explicit disproof of the reversed `<` inequality), showing that triple-coincidence events
  `A_{i,j,k}` are not even pairwise independent.
- `Papers.«arxiv-2302.09643».prob_exactDayMatchEvent`,
  `Papers.«arxiv-2302.09643».prob_exactDayMatchEvent_fin`,
  `Papers.«arxiv-2302.09643».prob_exactDayMatchEvent_fin_eq_binomial`,
  `Papers.«arxiv-2302.09643».prob_inter_exactDayMatchEvent`,
  `Papers.«arxiv-2302.09643».cond_prob_exactDayMatchEvent`,
  `Papers.«arxiv-2302.09643».not_indepSet_exactDayMatchEvent`: exact `Binomial(n, 1/d)`
  probability of `B^r_b`, exact conditional probability `(uniformOn Set.univ)[B^r_{b₂} | B^r_{b₁}]`,
  and failure of independence between distinct single-day exact-multiplicity events.

## Source correspondence

- `SenateBD.tex` (`arXiv:2302.09643v1`), Section 1 (lines 71,
  114–166) and Section 2.2 (lines 247–248):
  - Lines 71 and 247–248: `prob_exactDayMatchEvent_fin_eq_binomial` (`Binomial(n, 1/d)` law).
  - Lines 114–121: `prob_pairMatchEvent`, `prob_inter_pairMatchEvent_of_ne`,
    `indepSet_pairMatchEvent`, `inter_pairMatchEvent_triangle`,
    `prob_inter_pairMatchEvent_triangle`, `not_iIndepSet_pairMatchEvent_triangle`.
  - Lines 122–128 (Equation `(1)`): `prob_all_fibers_le_one`, `prob_all_fibers_le_one_fin`.
  - Lines 130–147: `prob_tripleMatchEvent`, `prob_inter_tripleMatchEvent`,
    `prob_inter_tripleMatchEvent_gt_mul`, `not_prob_inter_tripleMatchEvent_lt_mul`,
    `not_indepSet_tripleMatchEvent`, `not_indepSet_tripleMatchEvent_fin`.
  - Lines 148–153: `prob_exactDayMatchEvent`, `prob_exactDayMatchEvent_fin`,
    `prob_inter_exactDayMatchEvent`, `cond_prob_exactDayMatchEvent`,
    `cond_prob_exactDayMatchEvent_fin`, `not_indepSet_exactDayMatchEvent`,
    `not_indepSet_exactDayMatchEvent_fin`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2302_09643

/-! ### Private Combinatorial Retraction and Fiber-Counting Helpers -/

section Helpers

private def retractEquiv {ι κ : Type*} (T : Finset ι) (π : ι → T)
    (hπ : ∀ t : T, π t.1 = t) (S : Set (ι → κ))
    (hS : ∀ f : ι → κ, f ∈ S ↔ ∀ x : ι, f x = f (π x).1) :
    {f : ι → κ // f ∈ S} ≃ (T → κ) where
  toFun f t := f.1 t.1
  invFun g := ⟨fun x ↦ g (π x), (hS _).mpr fun x ↦ by rw [hπ (π x)]⟩
  left_inv f := Subtype.ext (funext fun x ↦ ((hS f.1).mp f.2 x).symm)
  right_inv g := funext fun t ↦ congrArg g (hπ t)

private theorem uniformOn_real_retract {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (T : Finset ι) (π : ι → T) (hπ : ∀ t : T, π t.1 = t) (S : Set (ι → κ))
    (hS : ∀ f : ι → κ, f ∈ S ↔ ∀ x : ι, f x = f (π x).1) :
    (uniformOn (Set.univ : Set (ι → κ))).real S =
      1 / (Fintype.card κ : ℝ) ^ (Fintype.card ι - T.card) := by
  classical
  have hcard : Nat.card {f : ι → κ // f ∈ S} = Fintype.card κ ^ T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (retractEquiv T π hπ S hS),
      Fintype.card_fun, Fintype.card_coe]
  have huniv : Nat.card {f : ι → κ // f ∈ (Set.univ : Set (ι → κ))} =
      Fintype.card κ ^ Fintype.card ι := by
    rw [Nat.card_congr (Equiv.Set.univ (ι → κ)), Nat.card_fun,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hinter : {f : ι → κ // f ∈ (Set.univ : Set (ι → κ)) ∩ S} = {f : ι → κ // f ∈ S} := by
    simp
  rw [measureReal_def, TauCeti.Probability.uniformOn_toReal, hinter, hcard, huniv,
    Nat.cast_pow, Nat.cast_pow]
  have hle : T.card ≤ Fintype.card ι := Finset.card_le_univ T
  have hκ0 : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden : (Fintype.card κ : ℝ) ^ Fintype.card ι =
      (Fintype.card κ : ℝ) ^ T.card * (Fintype.card κ : ℝ) ^ (Fintype.card ι - T.card) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hden, div_mul_cancel_left₀ (pow_ne_zero _ hκ0), one_div]

private theorem uniformOn_real_retract_pair {ι κ : Type*} [Finite ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {a b u v : ι} (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (S : Set (ι → κ)) (hS : ∀ f : ι → κ, f ∈ S ↔ f a = f u ∧ f b = f v) :
    (uniformOn (Set.univ : Set (ι → κ))).real S = 1 / (Fintype.card κ : ℝ) ^ 2 := by
  classical
  cases nonempty_fintype ι
  let T : Finset ι := Finset.univ \ {a, b}
  have huT : u ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hua, hub]⟩
  have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hva, hvb]⟩
  let π : ι → T := fun x ↦
    if hxa : x = a then ⟨u, huT⟩
    else if hxb : x = b then ⟨v, hvT⟩
    else ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxa, hxb]⟩⟩
  have hπ : ∀ t : T, π t.1 = t := by
    intro t
    have ht : t.1 ∉ ({a, b} : Finset ι) := (Finset.mem_sdiff.mp t.2).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [π, ht.1, ht.2]
  have hS' : ∀ f : ι → κ, f ∈ S ↔ ∀ x : ι, f x = f (π x).1 := by
    intro f
    rw [hS]
    constructor
    · rintro ⟨hfa, hfb⟩ x
      by_cases hxa : x = a
      · subst hxa; simp [π, hfa]
      · by_cases hxb : x = b
        · subst hxb; simp [π, hxa, hfb]
        · simp [π, hxa, hxb]
    · intro hall
      refine ⟨?_, ?_⟩
      · simpa [π] using hall a
      · simpa [π, hab.symm] using hall b
  rw [uniformOn_real_retract T π hπ S hS']
  have hTcard : T.card = Fintype.card ι - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hab]
  have hle : 2 ≤ Fintype.card ι := by
    have hsub : ({a, b} : Finset ι).card ≤ Fintype.card ι := Finset.card_le_univ _
    rwa [Finset.card_pair hab] at hsub
  have hexp : Fintype.card ι - T.card = 2 := by omega
  rw [hexp]

private theorem card_subtype_finset_card (α : Type*) [Fintype α] (r : ℕ) :
    Fintype.card {S : Finset α // S.card = r} = (Fintype.card α).choose r := by
  classical
  have hcard : Fintype.card {S : Finset α // S.card = r} =
      ((Finset.univ : Finset α).powersetCard r).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard, Finset.card_powersetCard, Finset.card_univ]

private def singleDayEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (r : ℕ) (b : κ) :
    {f : ι → κ // f ∈ exactDayMatchEvent r b} ≃
      Σ S : {S : Finset ι // S.card = r}, ({i : ι // i ∉ S.1} → {y : κ // y ≠ b}) where
  toFun f :=
    ⟨⟨Finset.univ.filter fun i ↦ f.1 i = b, mem_exactDayMatchEvent_iff_filter_card.mp f.2⟩,
      fun i ↦ ⟨f.1 i.1, fun hfb ↦ i.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb⟩)⟩⟩
  invFun p :=
    ⟨fun i ↦ if hi : i ∈ p.1.1 then b else (p.2 ⟨i, hi⟩).1,
      mem_exactDayMatchEvent_iff_filter_card.mpr (by
        have hfilt : (Finset.univ.filter fun i : ι ↦
            (if hi : i ∈ p.1.1 then b else (p.2 ⟨i, hi⟩).1) = b) = p.1.1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ p.1.1
          · simp [hi]
          · simp [hi, (p.2 ⟨i, hi⟩).2]
        rw [hfilt, p.1.2])⟩
  left_inv f := by
    apply Subtype.ext; funext i
    by_cases hi : f.1 i = b
    · have hmem : i ∈ Finset.univ.filter (fun j ↦ f.1 j = b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simp [hmem, hi]
    · have hmem : i ∉ Finset.univ.filter (fun j ↦ f.1 j = b) := by simp [hi]
      simp [hmem]
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, g⟩
    let f : ι → κ := fun i ↦ if hi : i ∈ S then b else (g ⟨i, hi⟩).1
    have hfilt : (Finset.univ.filter fun i ↦ f i = b) = S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, (g ⟨i, hi⟩).2]
    have haux : ∀ (T : Finset ι) (hT : T = S) (hTcard : T.card = r)
        (hg : ∀ i : {i : ι // i ∉ T}, f i.1 ≠ b),
        (⟨⟨T, hTcard⟩, fun i ↦ ⟨f i.1, hg i⟩⟩ :
          Σ U : {U : Finset ι // U.card = r}, ({i : ι // i ∉ U.1} → {y : κ // y ≠ b})) =
        ⟨⟨S, hS⟩, g⟩ := by
      rintro T rfl hTcard hg
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext i
      apply Subtype.ext
      simp [f, i.2]
    exact haux _ hfilt _ _

private theorem card_exactDayMatchEvent {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ℕ) (b : κ) :
    Nat.card {f : ι → κ // f ∈ exactDayMatchEvent r b} =
      (Fintype.card ι).choose r * (Fintype.card κ - 1) ^ (Fintype.card ι - r) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (singleDayEquiv r b), Fintype.card_sigma]
  have hterm : ∀ S : {S : Finset ι // S.card = r},
      Fintype.card ({i : ι // i ∉ S.1} → {y : κ // y ≠ b}) =
        (Fintype.card κ - 1) ^ (Fintype.card ι - r) := by
    intro S
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, S.2]
    simp
  simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    card_subtype_finset_card ι r]

private def twoDayEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (r : ℕ) {b₁ b₂ : κ} (hb : b₁ ≠ b₂) :
    {f : ι → κ // f ∈ exactDayMatchEvent r b₂ ∩ exactDayMatchEvent r b₁} ≃
      Σ p : {p : Finset ι × Finset ι // p.1.card = r ∧ p.2.card = r ∧ Disjoint p.1 p.2},
        ({i : ι // i ∉ p.1.1 ∪ p.1.2} → {y : κ // y ≠ b₁ ∧ y ≠ b₂}) where
  toFun f :=
    ⟨⟨(Finset.univ.filter fun i ↦ f.1 i = b₁, Finset.univ.filter fun i ↦ f.1 i = b₂),
      mem_exactDayMatchEvent_iff_filter_card.mp f.2.2,
      mem_exactDayMatchEvent_iff_filter_card.mp f.2.1,
      Finset.disjoint_left.mpr fun i h1 h2 ↦
        hb ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)⟩,
      fun i ↦ ⟨f.1 i.1, by
        have hi := i.2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
        exact hi⟩⟩
  invFun q :=
    ⟨fun i ↦ if hi₁ : i ∈ q.1.1.1 then b₁
        else if hi₂ : i ∈ q.1.1.2 then b₂
        else (q.2 ⟨i, by simp [hi₁, hi₂]⟩).1,
      ⟨mem_exactDayMatchEvent_iff_filter_card.mpr (by
        have hfilt₂ : (Finset.univ.filter fun i : ι ↦
            (if hi₁ : i ∈ q.1.1.1 then b₁
              else if hi₂ : i ∈ q.1.1.2 then b₂
              else (q.2 ⟨i, by simp [hi₁, hi₂]⟩).1) = b₂) = q.1.1.2 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi₁ : i ∈ q.1.1.1
          · have hnot : i ∉ q.1.1.2 := Finset.disjoint_left.mp q.1.2.2.2 hi₁
            simp [hi₁, hnot, hb]
          · by_cases hi₂ : i ∈ q.1.1.2
            · simp [hi₁, hi₂]
            · simp [hi₁, hi₂, (q.2 ⟨i, by simp [hi₁, hi₂]⟩).2.2]
        rw [hfilt₂, q.1.2.2.1]),
      mem_exactDayMatchEvent_iff_filter_card.mpr (by
        have hfilt₁ : (Finset.univ.filter fun i : ι ↦
            (if hi₁ : i ∈ q.1.1.1 then b₁
              else if hi₂ : i ∈ q.1.1.2 then b₂
              else (q.2 ⟨i, by simp [hi₁, hi₂]⟩).1) = b₁) = q.1.1.1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi₁ : i ∈ q.1.1.1
          · simp [hi₁]
          · by_cases hi₂ : i ∈ q.1.1.2
            · simp [hi₁, hi₂, hb.symm]
            · simp [hi₁, hi₂, (q.2 ⟨i, by simp [hi₁, hi₂]⟩).2.1]
        rw [hfilt₁, q.1.2.1])⟩⟩
  left_inv f := by
    apply Subtype.ext; funext i
    by_cases hi₁ : f.1 i = b₁
    · have hm₁ : i ∈ Finset.univ.filter (fun j ↦ f.1 j = b₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩
      simp [hm₁, hi₁]
    · have hm₁ : i ∉ Finset.univ.filter (fun j ↦ f.1 j = b₁) := by simp [hi₁]
      by_cases hi₂ : f.1 i = b₂
      · have hm₂ : i ∈ Finset.univ.filter (fun j ↦ f.1 j = b₂) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂⟩
        simp [hm₁, hm₂, hi₂]
      · have hm₂ : i ∉ Finset.univ.filter (fun j ↦ f.1 j = b₂) := by simp [hi₂]
        simp [hm₁, hm₂]
  right_inv q := by
    rcases q with ⟨⟨⟨S₁, S₂⟩, h₁, h₂, hdisj⟩, g⟩
    let f : ι → κ := fun i ↦ if hi₁ : i ∈ S₁ then b₁
      else if hi₂ : i ∈ S₂ then b₂
      else (g ⟨i, by simp [hi₁, hi₂]⟩).1
    have hf₁ : (Finset.univ.filter fun i ↦ f i = b₁) = S₁ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      by_cases hi₁ : i ∈ S₁
      · simp [hi₁]
      · by_cases hi₂ : i ∈ S₂
        · simp [hi₁, hi₂, hb.symm]
        · simp [hi₁, hi₂, (g ⟨i, by simp [hi₁, hi₂]⟩).2.1]
    have hf₂ : (Finset.univ.filter fun i ↦ f i = b₂) = S₂ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      by_cases hi₁ : i ∈ S₁
      · have hnot : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi₁
        simp [hi₁, hnot, hb]
      · by_cases hi₂ : i ∈ S₂
        · simp [hi₁, hi₂]
        · simp [hi₁, hi₂, (g ⟨i, by simp [hi₁, hi₂]⟩).2.2]
    have haux : ∀ (T₁ T₂ : Finset ι) (hT₁ : T₁ = S₁) (hT₂ : T₂ = S₂)
        (hp : T₁.card = r ∧ T₂.card = r ∧ Disjoint T₁ T₂)
        (hg : ∀ i : {i : ι // i ∉ T₁ ∪ T₂}, f i.1 ≠ b₁ ∧ f i.1 ≠ b₂),
        (⟨⟨(T₁, T₂), hp⟩, fun i ↦ ⟨f i.1, hg i⟩⟩ :
          Σ p : {p : Finset ι × Finset ι // p.1.card = r ∧ p.2.card = r ∧ Disjoint p.1 p.2},
            ({i : ι // i ∉ p.1.1 ∪ p.1.2} → {y : κ // y ≠ b₁ ∧ y ≠ b₂})) =
        ⟨⟨(S₁, S₂), h₁, h₂, hdisj⟩, g⟩ := by
      rintro T₁ T₂ rfl rfl hp hg
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext i
      apply Subtype.ext
      have hi := i.2
      simp only [Finset.mem_union, not_or] at hi
      simp [f, hi.1, hi.2]
    exact haux _ _ hf₁ hf₂ _ _

private def disjointPairsEquiv {ι : Type*} [DecidableEq ι] (r : ℕ) :
    {p : Finset ι × Finset ι // p.1.card = r ∧ p.2.card = r ∧ Disjoint p.1 p.2} ≃
      Σ S₁ : {S₁ : Finset ι // S₁.card = r},
        {T : Finset {i : ι // i ∉ S₁.1} // T.card = r} where
  toFun p :=
    ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2.subtype (fun i ↦ i ∉ p.1.1), by
      rw [Finset.card_subtype]
      have hfilt : p.1.2.filter (fun i ↦ i ∉ p.1.1) = p.1.2 := by
        ext i
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact fun hi₂ hi₁ ↦ Finset.disjoint_left.mp p.2.2.2 hi₁ hi₂
      rw [hfilt, p.2.2.1]⟩⟩
  invFun q :=
    ⟨(q.1.1, q.2.1.map ⟨Subtype.val, Subtype.val_injective⟩), q.1.2,
      by simp [q.2.2],
      Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
        rcases Finset.mem_map.mp hi₂ with ⟨x, _, rfl⟩
        exact x.2 hi₁⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · ext i
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, hi₂, rfl⟩ ↦ hi₂,
        fun hi₂ ↦ ⟨i, fun hi₁ ↦ Finset.disjoint_left.mp p.2.2.2 hi₁ hi₂, hi₂, rfl⟩⟩
  right_inv q := by
    rcases q with ⟨⟨S₁, h₁⟩, ⟨T, hT⟩⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Subtype.ext; ext x
    simp

private theorem card_inter_exactDayMatchEvent {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ℕ) {b₁ b₂ : κ} (hb : b₁ ≠ b₂) :
    Nat.card {f : ι → κ // f ∈ exactDayMatchEvent r b₂ ∩ exactDayMatchEvent r b₁} =
      (Fintype.card ι).choose r * (Fintype.card ι - r).choose r *
        (Fintype.card κ - 2) ^ (Fintype.card ι - 2 * r) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (twoDayEquiv r hb), Fintype.card_sigma]
  have hterm : ∀ p : {p : Finset ι × Finset ι // p.1.card = r ∧ p.2.card = r ∧ Disjoint p.1 p.2},
      Fintype.card ({i : ι // i ∉ p.1.1 ∪ p.1.2} → {y : κ // y ≠ b₁ ∧ y ≠ b₂}) =
        (Fintype.card κ - 2) ^ (Fintype.card ι - 2 * r) := by
    intro p
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe,
      Finset.card_union_of_disjoint p.2.2.2, p.2.1, p.2.2.1]
    have hcod : Fintype.card {y : κ // y ≠ b₁ ∧ y ≠ b₂} = Fintype.card κ - 2 := by
      have heq : {y : κ // y ≠ b₁ ∧ y ≠ b₂} ≃ {y : κ // y ∉ ({b₁, b₂} : Finset κ)} :=
        Equiv.subtypeEquivRight fun y ↦ by simp [not_or]
      rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hb]
    rw [hcod, show r + r = 2 * r by omega]
  simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hpairs :
      Fintype.card {p : Finset ι × Finset ι // p.1.card = r ∧ p.2.card = r ∧ Disjoint p.1 p.2} =
        (Fintype.card ι).choose r * (Fintype.card ι - r).choose r := by
    rw [Fintype.card_congr (disjointPairsEquiv r), Fintype.card_sigma]
    have hsub : ∀ S₁ : {S₁ : Finset ι // S₁.card = r},
        Fintype.card {T : Finset {i : ι // i ∉ S₁.1} // T.card = r} =
          (Fintype.card ι - r).choose r := by
      intro S₁
      have hcardS : Fintype.card {i : ι // i ∉ S₁.1} = Fintype.card ι - r := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, S₁.2]
      rw [card_subtype_finset_card, hcardS]
    simp only [hsub, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_subtype_finset_card ι r]
  rw [hpairs]

private theorem sum_range_choose_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.choose_zero_right]
    simp_rw [Nat.choose_succ_succ]
    rw [Finset.sum_add_distrib]
    have hshift :
        ∑ x ∈ Finset.range (n + 1), n.choose (x + 1) + 1 =
          ∑ k ∈ Finset.range (n + 1), n.choose k := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        Finset.sum_range_succ', Nat.choose_zero_right]
    have h1 : ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := ih
    simp_rw [Nat.succ_eq_add_one]
    rw [pow_succ]
    omega

private theorem choose_mul_pow_ne {n r d : ℕ} (hr1 : 1 ≤ r) (hrn : 2 * r ≤ n) (hd : 2 ≤ d) :
    (n - r).choose r * (d - 2) ^ (n - 2 * r) * d ^ n ≠
      n.choose r * (d - 1) ^ (2 * n - 2 * r) := by
  intro heq
  by_cases hd3 : 3 ≤ d
  · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : d - 1 ≠ 1)
    have hpowdvd : p ^ (2 * n - 2 * r) ∣ (d - 1) ^ (2 * n - 2 * r) :=
      pow_dvd_pow_of_dvd hpdvd _
    have hcop_d : Nat.Coprime p d := by
      refine hp.coprime_iff_not_dvd.mpr fun hpd ↦ ?_
      have h1 : p ∣ d - (d - 1) := Nat.dvd_sub hpd hpdvd
      rw [show d - (d - 1) = 1 by omega] at h1
      exact hp.not_dvd_one h1
    have hcop_d2 : Nat.Coprime p (d - 2) := by
      refine hp.coprime_iff_not_dvd.mpr fun hpd2 ↦ ?_
      have h1 : p ∣ (d - 1) - (d - 2) := Nat.dvd_sub hpdvd hpd2
      rw [show (d - 1) - (d - 2) = 1 by omega] at h1
      exact hp.not_dvd_one h1
    have hcop_prod :
        Nat.Coprime (p ^ (2 * n - 2 * r)) ((d - 2) ^ (n - 2 * r) * d ^ n) :=
      (hcop_d2.pow _ _).mul_right (hcop_d.pow _ _)
    have hdvd_rhs :
        p ^ (2 * n - 2 * r) ∣ (n - r).choose r * ((d - 2) ^ (n - 2 * r) * d ^ n) := by
      rw [← mul_assoc, heq]
      exact dvd_mul_of_dvd_right hpowdvd _
    have hdvd_choose : p ^ (2 * n - 2 * r) ∣ (n - r).choose r :=
      hcop_prod.dvd_of_dvd_mul_right hdvd_rhs
    have hpos : 0 < (n - r).choose r := Nat.choose_pos (by omega)
    have hle_two : (n - r).choose r ≤ 2 ^ (n - r) := by
      rw [← sum_range_choose_two_pow]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have hlt : (n - r).choose r < p ^ (2 * n - 2 * r) :=
      calc
        (n - r).choose r ≤ 2 ^ (n - r) := hle_two
        _ < 2 ^ (2 * n - 2 * r) := Nat.pow_lt_pow_right (by omega) (by omega)
        _ ≤ p ^ (2 * n - 2 * r) := Nat.pow_le_pow_left hp.two_le _
    exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd_choose
  · have hd2 : d = 2 := by omega
    subst hd2
    by_cases h2r : 2 * r = n
    · subst h2r
      rw [show 2 - 2 = 0 by omega, show 2 - 1 = 1 by omega, show 2 * r - r = r by omega,
        show 2 * (2 * r) - 2 * r = 2 * r by omega] at heq
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, one_mul, one_pow] at heq
      have hsum_le :
          (2 * r).choose 0 + (2 * r).choose r ≤
            ∑ k ∈ Finset.range (2 * r + 1), (2 * r).choose k := by
        have hsub : ({0, r} : Finset ℕ) ⊆ Finset.range (2 * r + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
        have hsum := Finset.sum_le_sum_of_subset (f := fun k ↦ (2 * r).choose k) hsub
        rwa [Finset.sum_pair (by omega : (0 : ℕ) ≠ r)] at hsum
      rw [sum_range_choose_two_pow, Nat.choose_zero_right] at hsum_le
      omega
    · have hsub_ne : n - 2 * r ≠ 0 := by omega
      rw [show 2 - 2 = 0 by omega, show 2 - 1 = 1 by omega] at heq
      simp only [zero_pow hsub_ne, mul_zero, zero_mul, one_pow, mul_one] at heq
      have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
      omega

end Helpers

/-! ### Pairwise vs. Mutual Independence of Pair Coincidence Events -/

section PairIndependence

/-- Exact probability `1 / Fintype.card κ` that two distinct individuals share a birthday. -/
theorem prob_pairMatchEvent {ι κ : Type*} [Finite ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {i j : ι} (hij : i ≠ j) :
    (uniformOn (Set.univ : Set (ι → κ))).real (pairMatchEvent i j) =
      1 / (Fintype.card κ : ℝ) := by
  rw [measureReal_def, pairMatchEvent_def,
    TauCeti.Probability.uniformOn_apply_eq_apply i j hij, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast]

/-- Specialization of `prob_pairMatchEvent` to `Fin n → Fin d`. -/
theorem prob_pairMatchEvent_fin {n d : ℕ} [NeZero d] {i j : Fin n} (hij : i ≠ j) :
    (uniformOn (Set.univ : Set (Fin n → Fin d))).real (pairMatchEvent i j) =
      1 / (d : ℝ) := by
  simpa using prob_pairMatchEvent (ι := Fin n) (κ := Fin d) hij

/-- Any two distinct pairs `{i, j} ≠ {k, l}` (whether disjoint or sharing one individual) have
joint coincidence probability `1 / (Fintype.card κ) ^ 2`. -/
theorem prob_inter_pairMatchEvent_of_ne {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (hne : ({i, j} : Finset ι) ≠ {k, l}) :
    (uniformOn (Set.univ : Set (ι → κ))).real (pairMatchEvent i j ∩ pairMatchEvent k l) =
      1 / (Fintype.card κ : ℝ) ^ 2 := by
  by_cases hik : i = k
  · subst hik
    have hjl : j ≠ l := fun h ↦ hne (by rw [h])
    refine uniformOn_real_retract_pair (a := j) (b := l) (u := i) (v := i)
      hjl hij hkl hij hkl _ fun f ↦ ?_
    simp only [Set.mem_inter_iff, mem_pairMatchEvent_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  · by_cases hil : i = l
    · subst hil
      have hjk : j ≠ k := fun h ↦ hne (by rw [h, Finset.pair_comm])
      refine uniformOn_real_retract_pair (a := j) (b := k) (u := i) (v := i)
        hjk hij hkl.symm hij hkl.symm _ fun f ↦ ?_
      simp only [Set.mem_inter_iff, mem_pairMatchEvent_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
    · by_cases hjk : j = k
      · subst hjk
        have hil' : i ≠ l := fun h ↦ hne (by rw [h, Finset.pair_comm])
        refine uniformOn_real_retract_pair (a := i) (b := l) (u := j) (v := j)
          hil' hij.symm hkl hij.symm hkl _ fun f ↦ ?_
        simp only [Set.mem_inter_iff, mem_pairMatchEvent_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩
      · by_cases hjl : j = l
        · subst hjl
          refine uniformOn_real_retract_pair (a := i) (b := k) (u := j) (v := j)
            hik hij.symm hkl.symm hij.symm hkl.symm _ fun f ↦ ?_
          simp only [Set.mem_inter_iff, mem_pairMatchEvent_iff]
        · refine uniformOn_real_retract_pair (a := j) (b := l) (u := i) (v := k)
            hjl hij hil (Ne.symm hjk) hkl _ fun f ↦ ?_
          simp only [Set.mem_inter_iff, mem_pairMatchEvent_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩

/-- Distinct pair-coincidence events `pairMatchEvent i j` and `pairMatchEvent k l` are pairwise
independent under `uniformOn Set.univ`. -/
theorem indepSet_pairMatchEvent {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [Finite κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (hne : ({i, j} : Finset ι) ≠ {k, l}) :
    IndepSet (pairMatchEvent (κ := κ) i j) (pairMatchEvent k l) (uniformOn Set.univ) := by
  cases nonempty_fintype κ
  have hs : MeasurableSet (pairMatchEvent (κ := κ) i j) := (Set.toFinite _).measurableSet
  have ht : MeasurableSet (pairMatchEvent (κ := κ) k l) := (Set.toFinite _).measurableSet
  rw [indepSet_iff_measure_inter_eq_mul hs ht _]
  have hreal :
      (uniformOn (Set.univ : Set (ι → κ))).real (pairMatchEvent i j ∩ pairMatchEvent k l) =
        (uniformOn (Set.univ : Set (ι → κ))).real (pairMatchEvent i j) *
          (uniformOn (Set.univ : Set (ι → κ))).real (pairMatchEvent k l) := by
    rw [prob_inter_pairMatchEvent_of_ne hij hkl hne, prob_pairMatchEvent hij,
      prob_pairMatchEvent hkl]
    ring
  simp only [measureReal_def, ← ENNReal.toReal_mul] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp hreal

/-- Specialization of `indepSet_pairMatchEvent` to `Fin n → Fin d`. -/
theorem indepSet_pairMatchEvent_fin {n d : ℕ} [NeZero d]
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) (hne : ({i, j} : Finset (Fin n)) ≠ {k, l}) :
    IndepSet (pairMatchEvent (κ := Fin d) i j) (pairMatchEvent k l) (uniformOn Set.univ) :=
  indepSet_pairMatchEvent hij hkl hne

/-- The intersection of the three pair-coincidence events on a triangle `(i₁, i₂, i₃)` equals the
triple-coincidence event `tripleMatchEvent i₁ i₂ i₃`. -/
theorem inter_pairMatchEvent_triangle {ι κ : Type*} (i₁ i₂ i₃ : ι) :
    pairMatchEvent (κ := κ) i₁ i₂ ∩ pairMatchEvent i₂ i₃ ∩ pairMatchEvent i₃ i₁ =
      tripleMatchEvent i₁ i₂ i₃ := by
  ext f
  simp only [Set.mem_inter_iff, mem_pairMatchEvent_iff, mem_tripleMatchEvent_iff]
  exact ⟨fun ⟨⟨h12, h23⟩, _⟩ ↦ ⟨h12, h23⟩,
    fun ⟨h12, h23⟩ ↦ ⟨⟨h12, h23⟩, h23.symm.trans h12.symm⟩⟩

/-- Exact probability `1 / (Fintype.card κ) ^ 2` of the triangle pair intersection, which differs
from the independent product `(1 / Fintype.card κ) ^ 3` whenever `2 ≤ Fintype.card κ`. -/
theorem prob_inter_pairMatchEvent_triangle {ι κ : Type*} [Finite ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {i₁ i₂ i₃ : ι} (h₁₂ : i₁ ≠ i₂) (h₂₃ : i₂ ≠ i₃) (h₁₃ : i₁ ≠ i₃)
    (hκ : 2 ≤ Fintype.card κ) :
    (uniformOn (Set.univ : Set (ι → κ))).real
        (pairMatchEvent i₁ i₂ ∩ pairMatchEvent i₂ i₃ ∩ pairMatchEvent i₃ i₁) =
      1 / (Fintype.card κ : ℝ) ^ 2 ∧
    1 / (Fintype.card κ : ℝ) ^ 2 ≠ (1 / (Fintype.card κ : ℝ)) ^ 3 := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hprob :
      (uniformOn (Set.univ : Set (ι → κ))).real
          (pairMatchEvent i₁ i₂ ∩ pairMatchEvent i₂ i₃ ∩ pairMatchEvent i₃ i₁) =
        1 / (Fintype.card κ : ℝ) ^ 2 := by
    rw [inter_pairMatchEvent_triangle]
    refine uniformOn_real_retract_pair (a := i₂) (b := i₃) (u := i₁) (v := i₁)
      h₂₃ h₁₂ h₁₃ h₁₂ h₁₃ _ fun f ↦ ?_
    simp only [mem_tripleMatchEvent_iff]
    exact ⟨fun ⟨h12, h23⟩ ↦ ⟨h12.symm, h23.symm.trans h12.symm⟩,
      fun ⟨h21, h31⟩ ↦ ⟨h21.symm, h21.trans h31.symm⟩⟩
  refine ⟨hprob, ?_⟩
  have hd : (2 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hκ
  intro hEq
  have hmul : (1 / (Fintype.card κ : ℝ) ^ 2) * (Fintype.card κ : ℝ) ^ 3 =
      ((1 / (Fintype.card κ : ℝ)) ^ 3) * (Fintype.card κ : ℝ) ^ 3 := congrArg (· * _) hEq
  have hκ0 : (Fintype.card κ : ℝ) ≠ 0 := by linarith
  field_simp [hκ0] at hmul
  linarith

/-- The three pair-coincidence events along a cycle `(i₁, i₂), (i₂, i₃), (i₃, i₁)` are not
mutually independent (`iIndepSet`) whenever `2 ≤ Fintype.card κ`. -/
theorem not_iIndepSet_pairMatchEvent_triangle {ι κ : Type*} [Finite ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {i₁ i₂ i₃ : ι} (h₁₂ : i₁ ≠ i₂) (h₂₃ : i₂ ≠ i₃) (h₁₃ : i₁ ≠ i₃)
    (hκ : 2 ≤ Fintype.card κ) :
    ¬ iIndepSet
      (fun m : Fin 3 ↦ pairMatchEvent (κ := κ) (![i₁, i₂, i₃] m) (![i₁, i₂, i₃] (m + 1)))
      (uniformOn Set.univ) := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  intro hIndep
  have hinter :
      (⋂ m ∈ (Finset.univ : Finset (Fin 3)),
        pairMatchEvent (κ := κ) (![i₁, i₂, i₃] m) (![i₁, i₂, i₃] (m + 1))) =
        pairMatchEvent i₁ i₂ ∩ pairMatchEvent i₂ i₃ ∩ pairMatchEvent i₃ i₁ := by
    ext f
    simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Fin.forall_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, IsEmpty.forall_iff, and_true, Set.mem_inter_iff]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, h1⟩, h2⟩,
      fun ⟨⟨h0, h1⟩, h2⟩ ↦ ⟨h0, h1, h2⟩⟩
  have hmeas := hIndep.meas_biInter (Finset.univ : Finset (Fin 3))
  rw [hinter] at hmeas
  have hreal :
      (uniformOn (Set.univ : Set (ι → κ))).real
          (pairMatchEvent i₁ i₂ ∩ pairMatchEvent i₂ i₃ ∩ pairMatchEvent i₃ i₁) =
        ∏ m ∈ (Finset.univ : Finset (Fin 3)),
          (uniformOn (Set.univ : Set (ι → κ))).real
            (pairMatchEvent (κ := κ) (![i₁, i₂, i₃] m) (![i₁, i₂, i₃] (m + 1))) := by
    simp only [measureReal_def, hmeas, ENNReal.toReal_prod]
  have huniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
    ext m
    rcases m with ⟨_ | _ | _ | _, hm⟩
    · simp
    · simp
    · simp
    · omega
  rw [huniv3, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton] at hreal
  simp only [Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hreal
  rw [(prob_inter_pairMatchEvent_triangle h₁₂ h₂₃ h₁₃ hκ).1, prob_pairMatchEvent h₁₂,
    prob_pairMatchEvent h₂₃, prob_pairMatchEvent h₁₃.symm] at hreal
  have hprod :
      (1 / (Fintype.card κ : ℝ)) *
          ((1 / (Fintype.card κ : ℝ)) * (1 / (Fintype.card κ : ℝ))) =
        (1 / (Fintype.card κ : ℝ)) ^ 3 := by
    ring
  exact (prob_inter_pairMatchEvent_triangle h₁₂ h₂₃ h₁₃ hκ).2 (hreal.trans hprod)

/-- Exact probability that all birthday fibers have size at most `1` (no double birthdays). -/
theorem prob_all_fibers_le_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    (uniformOn (Set.univ : Set (ι → κ))).real
        {f | ∀ b : κ, {i : ι | f i = b}.ncard ≤ 1} =
      ((Fintype.card κ).descFactorial (Fintype.card ι) : ℝ) /
        (Fintype.card κ : ℝ) ^ Fintype.card ι := by
  classical
  have hset : {f : ι → κ | ∀ b : κ, {i : ι | f i = b}.ncard ≤ 1} =
      {f : ι → κ | Function.Injective f} := by
    ext f
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h i₁ i₂ hEq
      by_contra hne
      have hsub : ({i₁, i₂} : Set ι) ⊆ {i : ι | f i = f i₁} := by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · rfl
        · exact (Set.mem_singleton_iff.mp hx').symm ▸ hEq.symm
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_pair hne] at hle
      exact absurd (hle.trans (h (f i₁))) (by omega)
    · intro hinj b
      by_contra hlt
      push Not at hlt
      have hcard : 1 < (Finset.univ.filter fun i : ι ↦ f i = b).card := by
        convert hlt using 1
        rw [← Set.ncard_coe_finset]
        congr 1; ext; simp
      obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hcard
      exact hne (hinj ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm))
  let eInj :
      {f : ι → κ // f ∈ ({f : ι → κ | Function.Injective f} : Set (ι → κ))} ≃ (ι ↪ κ) :=
    { toFun := fun f ↦ ⟨f.1, Set.mem_ofPred_eq.mp f.2⟩
      invFun := fun e ↦ ⟨(e : ι → κ), Set.mem_ofPred_eq.mpr e.injective⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Function.Embedding.ext fun _ ↦ rfl }
  have hinter :
      {f : ι → κ // f ∈ (Set.univ : Set (ι → κ)) ∩ {f | Function.Injective f}} =
        {f : ι → κ // f ∈ ({f : ι → κ | Function.Injective f} : Set (ι → κ))} := by
    simp
  have hcard :
      Nat.card {f : ι → κ // f ∈ ({f : ι → κ | Function.Injective f} : Set (ι → κ))} =
        (Fintype.card κ).descFactorial (Fintype.card ι) := by
    rw [Nat.card_congr eInj, Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  have huniv : Nat.card {f : ι → κ // f ∈ (Set.univ : Set (ι → κ))} =
      Fintype.card κ ^ Fintype.card ι := by
    rw [Nat.card_congr (Equiv.Set.univ (ι → κ)), Nat.card_fun,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [hset, measureReal_def, TauCeti.Probability.uniformOn_toReal, hinter, hcard, huniv,
    Nat.cast_pow]

/-- Specialization of `prob_all_fibers_le_one` to `Fin n → Fin d`, giving the classical exact
no-collision probability `d.descFactorial n / d ^ n`. -/
theorem prob_all_fibers_le_one_fin (n d : ℕ) :
    (uniformOn (Set.univ : Set (Fin n → Fin d))).real
        {f | ∀ b : Fin d, {i : Fin n | f i = b}.ncard ≤ 1} =
      (d.descFactorial n : ℝ) / (d : ℝ) ^ n := by
  simpa using prob_all_fibers_le_one (ι := Fin n) (κ := Fin d)

end PairIndependence

/-! ### Triple Coincidence Events and Failure of Pairwise Independence -/

section TripleNonIndependence

/-- Exact probability `1 / (Fintype.card κ) ^ 2` that three distinct individuals share a
birthday. -/
theorem prob_tripleMatchEvent {ι κ : Type*} [Finite ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {i₁ i₂ i₃ : ι} (h₁₂ : i₁ ≠ i₂) (h₂₃ : i₂ ≠ i₃) (h₁₃ : i₁ ≠ i₃) :
    (uniformOn (Set.univ : Set (ι → κ))).real (tripleMatchEvent i₁ i₂ i₃) =
      1 / (Fintype.card κ : ℝ) ^ 2 := by
  refine uniformOn_real_retract_pair (a := i₂) (b := i₃) (u := i₁) (v := i₁)
    h₂₃ h₁₂ h₁₃ h₁₂ h₁₃ _ fun f ↦ ?_
  simp only [mem_tripleMatchEvent_iff]
  exact ⟨fun ⟨h12, h23⟩ ↦ ⟨h12.symm, h23.symm.trans h12.symm⟩,
    fun ⟨h21, h31⟩ ↦ ⟨h21.symm, h21.trans h31.symm⟩⟩

/-- Exact probability `1 / (Fintype.card κ) ^ 3` that two overlapping triples `(i₁, i₂, i₃)` and
`(i₂, i₃, i₄)` both share a birthday. -/
theorem prob_inter_tripleMatchEvent {ι κ : Type*} [Finite ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {i₁ i₂ i₃ i₄ : ι} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₁₄ : i₁ ≠ i₄)
    (h₂₃ : i₂ ≠ i₃) (h₂₄ : i₂ ≠ i₄) (h₃₄ : i₃ ≠ i₄) :
    (uniformOn (Set.univ : Set (ι → κ))).real
        (tripleMatchEvent i₁ i₂ i₃ ∩ tripleMatchEvent i₂ i₃ i₄) =
      1 / (Fintype.card κ : ℝ) ^ 3 := by
  classical
  cases nonempty_fintype ι
  let T : Finset ι := Finset.univ \ {i₂, i₃, i₄}
  have hi₁T : i₁ ∈ T :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h₁₂, h₁₃, h₁₄]⟩
  let π : ι → T := fun x ↦
    if hx : x = i₂ ∨ x = i₃ ∨ x = i₄ then ⟨i₁, hi₁T⟩
    else ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hx]⟩⟩
  have hπ : ∀ t : T, π t.1 = t := by
    intro t
    have ht : t.1 ∉ ({i₂, i₃, i₄} : Finset ι) := (Finset.mem_sdiff.mp t.2).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp [π, ht]
  have hS : ∀ f : ι → κ,
      f ∈ tripleMatchEvent i₁ i₂ i₃ ∩ tripleMatchEvent i₂ i₃ i₄ ↔ ∀ x : ι, f x = f (π x).1 := by
    intro f
    simp only [Set.mem_inter_iff, mem_tripleMatchEvent_iff]
    constructor
    · rintro ⟨⟨h12, h23⟩, ⟨_, h34'⟩⟩ x
      by_cases hx : x = i₂ ∨ x = i₃ ∨ x = i₄
      · simp only [π, dite_eq_left hx]
        rcases hx with rfl | rfl | rfl
        · exact h12.symm
        · exact h23.symm.trans h12.symm
        · exact h34'.symm.trans (h23.symm.trans h12.symm)
      · simp [π, hx]
    · intro hall
      have h21 : f i₂ = f i₁ := by simpa [π] using hall i₂
      have h31 : f i₃ = f i₁ := by simpa [π] using hall i₃
      have h41 : f i₄ = f i₁ := by simpa [π] using hall i₄
      exact ⟨⟨h21.symm, h21.trans h31.symm⟩, ⟨h21.trans h31.symm, h31.trans h41.symm⟩⟩
  rw [uniformOn_real_retract T π hπ _ hS]
  have hcard3 : ({i₂, i₃, i₄} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h₂₃, h₂₄]), Finset.card_pair h₃₄]
  have hTcard : T.card = Fintype.card ι - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard3]
  have hle : 3 ≤ Fintype.card ι := by
    have hsub : ({i₂, i₃, i₄} : Finset ι).card ≤ Fintype.card ι := Finset.card_le_univ _
    rwa [hcard3] at hsub
  have hexp : Fintype.card ι - T.card = 3 := by omega
  rw [hexp]

/-- Overlapping triple-coincidence events have joint probability `1 / d ^ 3`, which strictly
exceeds the independent-product value `1 / d ^ 4` whenever `2 ≤ d`. -/
theorem prob_inter_tripleMatchEvent_gt_mul {ι κ : Type*} [Finite ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {i₁ i₂ i₃ i₄ : ι} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₁₄ : i₁ ≠ i₄)
    (h₂₃ : i₂ ≠ i₃) (h₂₄ : i₂ ≠ i₄) (h₃₄ : i₃ ≠ i₄)
    (hκ : 2 ≤ Fintype.card κ) :
    1 / (Fintype.card κ : ℝ) ^ 4 < 1 / (Fintype.card κ : ℝ) ^ 3 ∧
    (uniformOn (Set.univ : Set (ι → κ))).real (tripleMatchEvent i₁ i₂ i₃) *
        (uniformOn (Set.univ : Set (ι → κ))).real (tripleMatchEvent i₂ i₃ i₄) <
      (uniformOn (Set.univ : Set (ι → κ))).real
        (tripleMatchEvent i₁ i₂ i₃ ∩ tripleMatchEvent i₂ i₃ i₄) := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hd : (2 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hκ
  have hpow3 : (0 : ℝ) < (Fintype.card κ : ℝ) ^ 3 := by positivity
  have hpow_lt : (Fintype.card κ : ℝ) ^ 3 < (Fintype.card κ : ℝ) ^ 4 := by
    calc
      (Fintype.card κ : ℝ) ^ 3 = (Fintype.card κ : ℝ) ^ 3 * 1 := by ring
      _ < (Fintype.card κ : ℝ) ^ 3 * (Fintype.card κ : ℝ) :=
        mul_lt_mul_of_pos_left (by linarith) hpow3
      _ = (Fintype.card κ : ℝ) ^ 4 := by ring
  have hstrict : 1 / (Fintype.card κ : ℝ) ^ 4 < 1 / (Fintype.card κ : ℝ) ^ 3 :=
    one_div_lt_one_div_of_lt hpow3 hpow_lt
  refine ⟨hstrict, ?_⟩
  rw [prob_tripleMatchEvent h₁₂ h₂₃ h₁₃, prob_tripleMatchEvent h₂₃ h₃₄ h₂₄,
    prob_inter_tripleMatchEvent h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄]
  convert hstrict using 1
  ring

/-- Explicit disproof of the reversed strict inequality
`P(A_{i₁,i₂,i₃} ∩ A_{i₂,i₃,i₄}) < P(A_{i₁,i₂,i₃}) * P(A_{i₂,i₃,i₄})` when `2 ≤ Fintype.card κ`. -/
theorem not_prob_inter_tripleMatchEvent_lt_mul {ι κ : Type*} [Finite ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {i₁ i₂ i₃ i₄ : ι} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₁₄ : i₁ ≠ i₄)
    (h₂₃ : i₂ ≠ i₃) (h₂₄ : i₂ ≠ i₄) (h₃₄ : i₃ ≠ i₄)
    (hκ : 2 ≤ Fintype.card κ) :
    ¬ ((uniformOn (Set.univ : Set (ι → κ))).real
          (tripleMatchEvent i₁ i₂ i₃ ∩ tripleMatchEvent i₂ i₃ i₄) <
        (uniformOn (Set.univ : Set (ι → κ))).real (tripleMatchEvent i₁ i₂ i₃) *
          (uniformOn (Set.univ : Set (ι → κ))).real (tripleMatchEvent i₂ i₃ i₄)) :=
  not_lt_of_gt (prob_inter_tripleMatchEvent_gt_mul h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hκ).2

/-- Overlapping triple-coincidence events `tripleMatchEvent i₁ i₂ i₃` and
`tripleMatchEvent i₂ i₃ i₄` are not pairwise independent whenever `2 ≤ Fintype.card κ`. -/
theorem not_indepSet_tripleMatchEvent {ι κ : Type*} [Finite ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {i₁ i₂ i₃ i₄ : ι} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₁₄ : i₁ ≠ i₄)
    (h₂₃ : i₂ ≠ i₃) (h₂₄ : i₂ ≠ i₄) (h₃₄ : i₃ ≠ i₄)
    (hκ : 2 ≤ Fintype.card κ) :
    ¬ IndepSet (tripleMatchEvent (κ := κ) i₁ i₂ i₃) (tripleMatchEvent i₂ i₃ i₄)
      (uniformOn Set.univ) := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hs : MeasurableSet (tripleMatchEvent (κ := κ) i₁ i₂ i₃) := (Set.toFinite _).measurableSet
  have ht : MeasurableSet (tripleMatchEvent (κ := κ) i₂ i₃ i₄) := (Set.toFinite _).measurableSet
  intro hIndep
  have hmeas := (indepSet_iff_measure_inter_eq_mul hs ht _).mp hIndep
  have hreal :
      (uniformOn (Set.univ : Set (ι → κ))).real
          (tripleMatchEvent i₁ i₂ i₃ ∩ tripleMatchEvent i₂ i₃ i₄) =
        (uniformOn (Set.univ : Set (ι → κ))).real (tripleMatchEvent i₁ i₂ i₃) *
          (uniformOn (Set.univ : Set (ι → κ))).real (tripleMatchEvent i₂ i₃ i₄) := by
    simp only [measureReal_def, hmeas, ENNReal.toReal_mul]
  exact (prob_inter_tripleMatchEvent_gt_mul h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hκ).2.ne hreal.symm

/-- Specialization of `not_indepSet_tripleMatchEvent` to `Fin n → Fin d`. -/
theorem not_indepSet_tripleMatchEvent_fin {n d : ℕ} (hd : 2 ≤ d)
    {i₁ i₂ i₃ i₄ : Fin n} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₁₄ : i₁ ≠ i₄)
    (h₂₃ : i₂ ≠ i₃) (h₂₄ : i₂ ≠ i₄) (h₃₄ : i₃ ≠ i₄) :
    ¬ IndepSet (tripleMatchEvent (κ := Fin d) i₁ i₂ i₃) (tripleMatchEvent i₂ i₃ i₄)
      (uniformOn Set.univ) :=
  not_indepSet_tripleMatchEvent h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ (by simpa using hd)

end TripleNonIndependence

/-! ### Exact Single-Day Multiplicity Events and Conditional Dependence -/

section ExactDayConditional

/-- Exact binomial probability that day `b : κ` is the birthday of **exactly** `r` individuals. -/
theorem prob_exactDayMatchEvent {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {r : ℕ} (b : κ) :
    (uniformOn (Set.univ : Set (ι → κ))).real (exactDayMatchEvent r b) =
      ((Fintype.card ι).choose r : ℝ) *
        ((Fintype.card κ - 1 : ℕ) : ℝ) ^ (Fintype.card ι - r) /
        (Fintype.card κ : ℝ) ^ Fintype.card ι := by
  rw [measureReal_def, TauCeti.Probability.uniformOn_toReal]
  have hinter :
      {f : ι → κ // f ∈ (Set.univ : Set (ι → κ)) ∩ exactDayMatchEvent r b} =
        {f : ι → κ // f ∈ exactDayMatchEvent r b} := by
    simp
  have huniv : Nat.card {f : ι → κ // f ∈ (Set.univ : Set (ι → κ))} =
      Fintype.card κ ^ Fintype.card ι := by
    rw [Nat.card_congr (Equiv.Set.univ (ι → κ)), Nat.card_fun,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [hinter, card_exactDayMatchEvent, huniv, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]

/-- Specialization of `prob_exactDayMatchEvent` to `Fin n → Fin d`. -/
theorem prob_exactDayMatchEvent_fin {n d r : ℕ} (b : Fin d) :
    (uniformOn (Set.univ : Set (Fin n → Fin d))).real (exactDayMatchEvent r b) =
      (n.choose r : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (n - r) / (d : ℝ) ^ n := by
  simpa using prob_exactDayMatchEvent (ι := Fin n) (κ := Fin d) (r := r) b

/-- The number of individuals born on a fixed day `b : Fin d` follows `Binomial(n, 1 / d)`. -/
theorem prob_exactDayMatchEvent_fin_eq_binomial {n d r : ℕ} (hd : 0 < d) (hr : r ≤ n) (b : Fin d) :
    (uniformOn (Set.univ : Set (Fin n → Fin d))).real (exactDayMatchEvent r b) =
      (n.choose r : ℝ) * (1 / (d : ℝ)) ^ r * (1 - 1 / (d : ℝ)) ^ (n - r) := by
  rw [prob_exactDayMatchEvent_fin b]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsub : 1 - 1 / (d : ℝ) = ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    field_simp [hd0]
  have hpow : (d : ℝ) ^ n = (d : ℝ) ^ r * (d : ℝ) ^ (n - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  rw [hsub, div_pow, div_pow, one_pow, hpow]
  ring

/-- Exact joint probability that two distinct days `b₁ ≠ b₂` each have multiplicity `r`. -/
theorem prob_inter_exactDayMatchEvent {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {r : ℕ} {b₁ b₂ : κ} (hb : b₁ ≠ b₂) :
    (uniformOn (Set.univ : Set (ι → κ))).real
        (exactDayMatchEvent r b₂ ∩ exactDayMatchEvent r b₁) =
      ((Fintype.card ι).choose r : ℝ) * ((Fintype.card ι - r).choose r : ℝ) *
        ((Fintype.card κ - 2 : ℕ) : ℝ) ^ (Fintype.card ι - 2 * r) /
        (Fintype.card κ : ℝ) ^ Fintype.card ι := by
  rw [measureReal_def, TauCeti.Probability.uniformOn_toReal]
  have hinter :
      {f : ι → κ // f ∈ (Set.univ : Set (ι → κ)) ∩
        (exactDayMatchEvent r b₂ ∩ exactDayMatchEvent r b₁)} =
        {f : ι → κ // f ∈ exactDayMatchEvent r b₂ ∩ exactDayMatchEvent r b₁} := by
    simp
  have huniv : Nat.card {f : ι → κ // f ∈ (Set.univ : Set (ι → κ))} =
      Fintype.card κ ^ Fintype.card ι := by
    rw [Nat.card_congr (Equiv.Set.univ (ι → κ)), Nat.card_fun,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [hinter, card_inter_exactDayMatchEvent r hb, huniv,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]

/-- Exact conditional probability that day `b₂` has multiplicity `r` given that day `b₁ ≠ b₂` has
multiplicity `r`. -/
theorem cond_prob_exactDayMatchEvent {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {r : ℕ} (hr : 2 * r ≤ Fintype.card ι) (hκ : 2 ≤ Fintype.card κ)
    {b₁ b₂ : κ} (hb : b₁ ≠ b₂) :
    ((uniformOn (Set.univ : Set (ι → κ)))[
        exactDayMatchEvent r b₂ | exactDayMatchEvent r b₁]).toReal =
      ((Fintype.card ι - r).choose r : ℝ) *
        ((Fintype.card κ - 2 : ℕ) : ℝ) ^ (Fintype.card ι - 2 * r) /
        ((Fintype.card κ - 1 : ℕ) : ℝ) ^ (Fintype.card ι - r) := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have ht : MeasurableSet (exactDayMatchEvent (ι := ι) r b₁) := (Set.toFinite _).measurableSet
  rw [cond_apply ht, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def,
    prob_exactDayMatchEvent b₁, prob_inter_exactDayMatchEvent hb]
  have hchoose_ne : ((Fintype.card ι).choose r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hκ0 : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hκ1 : ((Fintype.card κ - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpowκ : (Fintype.card κ : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ hκ0
  have hpowκ1 : ((Fintype.card κ - 1 : ℕ) : ℝ) ^ (Fintype.card ι - r) ≠ 0 := pow_ne_zero _ hκ1
  field_simp [hchoose_ne, hpowκ, hpowκ1]

/-- Specialization of `cond_prob_exactDayMatchEvent` to `Fin n → Fin d`. -/
theorem cond_prob_exactDayMatchEvent_fin {n d r : ℕ} (hr : 2 * r ≤ n) (hd : 2 ≤ d)
    {b₁ b₂ : Fin d} (hb : b₁ ≠ b₂) :
    ((uniformOn (Set.univ : Set (Fin n → Fin d)))[
        exactDayMatchEvent r b₂ | exactDayMatchEvent r b₁]).toReal =
      ((n - r).choose r : ℝ) * ((d - 2 : ℕ) : ℝ) ^ (n - 2 * r) /
        ((d - 1 : ℕ) : ℝ) ^ (n - r) := by
  simpa using cond_prob_exactDayMatchEvent (ι := Fin n) (κ := Fin d)
    (by simpa using hr) (by simpa using hd) hb

/-- Distinct single-day exact-multiplicity events `exactDayMatchEvent r b₁` and
`exactDayMatchEvent r b₂` are never independent when `1 ≤ r`, `2 * r ≤ Fintype.card ι`, and
`2 ≤ Fintype.card κ`. -/
theorem not_indepSet_exactDayMatchEvent {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ Fintype.card ι) (hκ : 2 ≤ Fintype.card κ)
    {b₁ b₂ : κ} (hb : b₁ ≠ b₂) :
    ¬ IndepSet (exactDayMatchEvent (ι := ι) r b₁) (exactDayMatchEvent r b₂)
      (uniformOn Set.univ) := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hs : MeasurableSet (exactDayMatchEvent (ι := ι) r b₁) := (Set.toFinite _).measurableSet
  have ht : MeasurableSet (exactDayMatchEvent (ι := ι) r b₂) := (Set.toFinite _).measurableSet
  intro hIndep
  have hmeas := (indepSet_iff_measure_inter_eq_mul hs ht _).mp hIndep
  have hreal :
      (uniformOn (Set.univ : Set (ι → κ))).real
          (exactDayMatchEvent r b₂ ∩ exactDayMatchEvent r b₁) =
        (uniformOn (Set.univ : Set (ι → κ))).real (exactDayMatchEvent r b₁) *
          (uniformOn (Set.univ : Set (ι → κ))).real (exactDayMatchEvent r b₂) := by
    rw [Set.inter_comm]
    simp only [measureReal_def, hmeas, ENNReal.toReal_mul]
  rw [prob_inter_exactDayMatchEvent hb,
    prob_exactDayMatchEvent b₁, prob_exactDayMatchEvent b₂] at hreal
  have hchoose_ne : ((Fintype.card ι).choose r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hκ0 : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpowκ : (Fintype.card κ : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ hκ0
  have hcross :
      ((Fintype.card ι - r).choose r : ℝ) *
        ((Fintype.card κ - 2 : ℕ) : ℝ) ^ (Fintype.card ι - 2 * r) *
        (Fintype.card κ : ℝ) ^ Fintype.card ι =
      ((Fintype.card ι).choose r : ℝ) *
        (((Fintype.card κ - 1 : ℕ) : ℝ) ^ (Fintype.card ι - r)) ^ 2 := by
    field_simp [hchoose_ne, hpowκ] at hreal
    linarith
  have hpow_sq :
      (((Fintype.card κ - 1 : ℕ) : ℝ) ^ (Fintype.card ι - r)) ^ 2 =
        ((Fintype.card κ - 1 : ℕ) : ℝ) ^ (2 * Fintype.card ι - 2 * r) := by
    rw [← pow_mul, show (Fintype.card ι - r) * 2 = 2 * Fintype.card ι - 2 * r by omega]
  rw [hpow_sq] at hcross
  have hnat :
      (Fintype.card ι - r).choose r * (Fintype.card κ - 2) ^ (Fintype.card ι - 2 * r) *
        Fintype.card κ ^ Fintype.card ι =
      (Fintype.card ι).choose r * (Fintype.card κ - 1) ^ (2 * Fintype.card ι - 2 * r) := by
    exact_mod_cast hcross
  exact choose_mul_pow_ne hr1 hr hκ hnat

/-- Specialization of `not_indepSet_exactDayMatchEvent` to `Fin n → Fin d`. -/
theorem not_indepSet_exactDayMatchEvent_fin {n d r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ n)
    (hd : 2 ≤ d) {b₁ b₂ : Fin d} (hb : b₁ ≠ b₂) :
    ¬ IndepSet (exactDayMatchEvent (ι := Fin n) r b₁) (exactDayMatchEvent r b₂)
      (uniformOn Set.univ) :=
  not_indepSet_exactDayMatchEvent hr1 (by simpa using hr) (by simpa using hd) hb

end ExactDayConditional

end Papers.arxiv_2302_09643
