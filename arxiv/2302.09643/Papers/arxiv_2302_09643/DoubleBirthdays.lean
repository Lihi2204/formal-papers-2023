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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2302_09643.Defs
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Probability.UniformSampling

/-!
# Exact Double-Birthday Moments and Hocking–Schwetman Distribution

This module formalizes Section 2.2 ("The number of double birthdays") of Rick Durrett,
*Triple birthday matches in the Senate: Lies, damned lies and chatGPT* (`arXiv:2302.09643v1`),
under standard Lean axioms on the canonical uniform sample space
`uniformOn (Set.univ : Set (Fin n → Fin d))`.

## Main declarations

- `Papers.«arxiv-2302.09643».integral_exactMatchCount_two`: exact expectation
  `𝔼[D] = C(n, 2) (1 / d) ((d - 1) / d)^{n - 2}` of the number of exact double birthdays.
- `Papers.«arxiv-2302.09643».integral_exactMatchCount_two_eq_mul_day_prob`: day-symmetry identity
  `𝔼[D] = d · P(B^2_b)` relating `𝔼[D]` to the binomial probability of exactly two hits on day `b`.
- `Papers.«arxiv-2302.09643».integral_exactMatchCount_two_mul_sub_one`,
  `Papers.«arxiv-2302.09643».integral_exactMatchCount_two_mul_sub_one_eq_mul`,
  `Papers.«arxiv-2302.09643».integral_exactMatchCount_two_mul_sub_one_lt_sq`,
  `Papers.«arxiv-2302.09643».variance_exactMatchCount_two_lt_integral`: exact second factorial
  moment `𝔼[D(D - 1)]`, sub-Poisson bound `𝔼[D(D - 1)] < (𝔼[D])^2`, and underdispersion
  `Var(D) < 𝔼[D]` for `2 ≤ d`, `4 ≤ n`, and `(d, n) ≠ (2, 4)`.
- `Papers.«arxiv-2302.09643».prob_exactMatchCount_two_and_no_triple_or_more`: exact joint
  probability `p_k(n, d)` that there are `k` double birthdays and no triple or higher matches
  (Hocking and Schwetman, 1986).
- `Papers.«arxiv-2302.09643».hockingSchwetmanProb_succ`,
  `Papers.«arxiv-2302.09643».hockingSchwetmanProb_succ_of_sub_lt`: one-step ratio recurrences
  relating `p_k(n, d)` to `p_{k-1}(n, d)` for `n ≤ d` and more generally `n - k < d`.
- `Papers.«arxiv-2302.09643».not_proportional_poisson_hockingSchwetmanProb`: proof that for
  `4 ≤ n ≤ d` the sequence `p_k(n, d)` is not proportional to any Poisson distribution.
- `Papers.«arxiv-2302.09643».sum_hockingSchwetmanProb_eq_prob_max_mult_le_two`: partition identity
  `∑_{k=0}^{⌊n/2⌋} p_k(n, d) = P(∀ b, |f⁻¹(b)| ≤ 2)`.
- `Papers.«arxiv-2302.09643».cond_integral_exactMatchCount_two_given_max_mult_le_two`: conditional
  expectation `𝔼[D | ∀ b, |f⁻¹(b)| ≤ 2] = (∑ k · p_k(n, d)) / (∑ p_k(n, d))`.

## Source correspondence

- `SenateBD.tex` (`arXiv:2302.09643v1`, Section 2.2, lines 236–301):
  - Equation `\eqref{Edouble}` (lines 239–244) and day-binomial identity (lines 246–249):
    `integral_exactMatchCount_two`, `integral_exactMatchCount_two_eq_mul_day_prob`.
  - Unnumbered display (lines 252–258): `integral_exactMatchCount_two_mul_sub_one`,
    `integral_exactMatchCount_two_mul_sub_one_eq_mul`,
    `integral_exactMatchCount_two_mul_sub_one_lt_sq`, `variance_exactMatchCount_two_lt_integral`.
  - Hocking–Schwetman formula (lines 261–284): `prob_exactMatchCount_two_and_no_triple_or_more`.
  - Ratio recurrence (lines 285–288): `hockingSchwetmanProb_succ`,
    `hockingSchwetmanProb_succ_of_sub_lt`.
  - Non-Poisson remark (line 289): `not_proportional_poisson_hockingSchwetmanProb`.
  - Equation `\eqref{notrip}` and conditional expectation (lines 289–295):
    `sum_hockingSchwetmanProb_eq_prob_max_mult_le_two`,
    `cond_integral_exactMatchCount_two_given_max_mult_le_two`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2302_09643

/-! ### Finite Uniform Probability and Combinatorial Fiber Counts -/

private lemma uniformOn_real_eq_ncard_div {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (A : Set Ω) :
    (uniformOn (Set.univ : Set Ω)).real A = (A.ncard : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [Measure.real_def, TauCeti.Probability.uniformOn_toReal, Set.univ_inter]
  have hU : (Set.univ : Set Ω).ncard = Fintype.card Ω := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  change (A.ncard : ℝ) / ((Set.univ : Set Ω).ncard : ℝ) = (A.ncard : ℝ) / (Fintype.card Ω : ℝ)
  rw [hU]

private lemma measurable_of_finite_local {Ω α : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace α] (g : Ω → α) :
    Measurable g :=
  fun s _ ↦ (Set.toFinite (g ⁻¹' s)).measurableSet

private lemma memLp_two_uniformOn_local {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (g : Ω → ℝ) :
    MemLp g 2 (uniformOn (Set.univ : Set Ω)) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : Ω, ‖g x‖ ≤ C := by
    by_cases hne : (Finset.univ : Finset Ω).Nonempty
    · refine ⟨(Finset.univ.image (fun x : Ω ↦ ‖g x‖)).max' (hne.image _), fun x ↦ ?_⟩
      exact Finset.le_max' (Finset.univ.image (fun x : Ω ↦ ‖g x‖)) ‖g x‖
        (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    · exact ⟨0, fun x ↦ (hne ⟨x, Finset.mem_univ x⟩).elim⟩
  exact MemLp.of_bound (measurable_of_finite_local g).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

private lemma integrable_uniformOn_local {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (g : Ω → ℝ) :
    Integrable g (uniformOn (Set.univ : Set Ω)) :=
  (memLp_two_uniformOn_local g).integrable one_le_two

private lemma integral_finset_sum_uniformOn {Ω α : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (s : Finset α) (g : α → Ω → ℝ) :
    ∫ x : Ω, ∑ a ∈ s, g a x ∂(uniformOn (Set.univ : Set Ω)) =
      ∑ a ∈ s, ∫ x : Ω, g a x ∂(uniformOn (Set.univ : Set Ω)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (integrable_uniformOn_local _) (integrable_uniformOn_local _), ih]

private lemma measureReal_biUnion_finset_disjoint {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset α) (F : α → Set Ω)
    (hmeas : ∀ a ∈ s, MeasurableSet (F a)) (hdisj : (s : Set α).PairwiseDisjoint F) :
    μ.real (⋃ a ∈ s, F a) = ∑ a ∈ s, μ.real (F a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hmeas_t : ∀ b ∈ t, MeasurableSet (F b) := fun b hb ↦ hmeas b (Finset.mem_insert_of_mem hb)
    have hmeas_ut : MeasurableSet (⋃ b ∈ t, F b) := by
      simpa using Finset.measurableSet_biUnion t hmeas_t
    have hdisj_at : Disjoint (F a) (⋃ b ∈ t, F b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb) (fun hab ↦ hat (hab ▸ hb))
    rw [Finset.set_biUnion_insert,
      measureReal_union hdisj_at hmeas_ut (measure_ne_top μ _) (measure_ne_top μ _),
      Finset.sum_insert hat, ih hmeas_t (hdisj.subset (Finset.subset_insert a t))]

private noncomputable def singleExactFiberEquiv {ι κ : Type*} [DecidableEq ι]
    (S : Finset ι) (b : κ) :
    {f : ι → κ // ∀ i : ι, f i = b ↔ i ∈ S} ≃ ({i : ι // i ∉ S} → {x : κ // x ≠ b}) where
  toFun f i := ⟨f.1 i.1, fun h ↦ i.2 ((f.2 i.1).mp h)⟩
  invFun g := ⟨fun i ↦ if hi : i ∈ S then b else (g ⟨i, hi⟩).1, fun i ↦ by
    by_cases hi : i ∈ S <;> simp [hi, (g ⟨i, _⟩).2]⟩
  left_inv f := by
    ext i; dsimp only
    by_cases hi : i ∈ S
    · rw [dite_eq_left hi]; exact ((f.2 i).mpr hi).symm
    · rw [dite_eq_right hi]
  right_inv g := by ext i; dsimp only; rw [dite_eq_right i.2]

private lemma ncard_exactSubsetMatchEvent {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S : Finset ι} (hS : S.Nonempty) :
    (exactSubsetMatchEvent (κ := κ) S).ncard =
      Fintype.card κ * (Fintype.card κ - 1) ^ (Fintype.card ι - S.card) := by
  classical
  let T : κ → Finset (ι → κ) := fun b ↦
    Finset.univ.filter fun f : ι → κ ↦ ∀ i : ι, f i = b ↔ i ∈ S
  have hT_card : ∀ b : κ, (T b).card = (Fintype.card κ - 1) ^ (Fintype.card ι - S.card) := by
    intro b
    have h1 : (T b).card = Fintype.card {f : ι → κ // ∀ i : ι, f i = b ↔ i ∈ S} :=
      (Fintype.card_of_subtype (T b) fun f ↦ by simp [T]).symm
    have hsub : Fintype.card {i : ι // i ∉ S} = Fintype.card ι - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hcod : Fintype.card {x : κ // x ≠ b} = Fintype.card κ - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_unique (α := {x : κ // x = b})]
    rw [h1, Fintype.card_congr (singleExactFiberEquiv S b), Fintype.card_fun, hsub, hcod]
  have hunion :
      (Finset.univ.filter fun f : ι → κ ↦ f ∈ exactSubsetMatchEvent S) =
        (Finset.univ : Finset κ).biUnion T := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_exactSubsetMatchEvent_iff,
      Finset.mem_biUnion, T]
  have hdisj : ((Finset.univ : Finset κ) : Set κ).PairwiseDisjoint T := by
    intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
    obtain ⟨i₀, hi₀⟩ := hS
    exact (((Finset.mem_filter.mp hf₁).2 i₀).mpr hi₀).symm.trans
      (((Finset.mem_filter.mp hf₂).2 i₀).mpr hi₀)
  have hset : exactSubsetMatchEvent (κ := κ) S =
      ((Finset.univ.filter fun f : ι → κ ↦ f ∈ exactSubsetMatchEvent S) : Set (ι → κ)) := by
    ext f; simp
  rw [hset, Set.ncard_coe_finset, hunion, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun b _ ↦ hT_card b, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private noncomputable def pairExactFiberEquiv {ι κ : Type*} [DecidableEq ι]
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) {b₁ b₂ : κ} (hb : b₁ ≠ b₂) :
    {f : ι → κ // (∀ i : ι, f i = b₁ ↔ i ∈ S₁) ∧ (∀ i : ι, f i = b₂ ↔ i ∈ S₂)} ≃
      ({i : ι // i ∉ S₁ ∪ S₂} → {x : κ // x ≠ b₁ ∧ x ≠ b₂}) where
  toFun f i := ⟨f.1 i.1,
    ⟨fun h ↦ i.2 (Finset.mem_union_left _ ((f.2.1 i.1).mp h)),
     fun h ↦ i.2 (Finset.mem_union_right _ ((f.2.2 i.1).mp h))⟩⟩
  invFun g :=
    ⟨fun i ↦ if hi₁ : i ∈ S₁ then b₁ else if hi₂ : i ∈ S₂ then b₂ else
      (g ⟨i, by simp [hi₁, hi₂]⟩).1,
     ⟨fun i ↦ by
       by_cases hi₁ : i ∈ S₁
       · simp [hi₁]
       · by_cases hi₂ : i ∈ S₂
         · simp [hi₁, hi₂, hb.symm]
         · simp [hi₁, hi₂, (g ⟨i, _⟩).2.1],
      fun i ↦ by
       by_cases hi₁ : i ∈ S₁
       · have hi₂ : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi₁
         simp [hi₁, hi₂, hb]
       · by_cases hi₂ : i ∈ S₂
         · simp [hi₁, hi₂]
         · simp [hi₁, hi₂, (g ⟨i, _⟩).2.2]⟩⟩
  left_inv f := by
    ext i; dsimp only
    by_cases hi₁ : i ∈ S₁
    · rw [dite_eq_left hi₁]; exact ((f.2.1 i).mpr hi₁).symm
    · rw [dite_eq_right hi₁]
      by_cases hi₂ : i ∈ S₂
      · rw [dite_eq_left hi₂]; exact ((f.2.2 i).mpr hi₂).symm
      · rw [dite_eq_right hi₂]
  right_inv g := by
    ext i; dsimp only
    have hi₁ : i.1 ∉ S₁ := fun h ↦ i.2 (Finset.mem_union_left _ h)
    have hi₂ : i.1 ∉ S₂ := fun h ↦ i.2 (Finset.mem_union_right _ h)
    rw [dite_eq_right hi₁, dite_eq_right hi₂]

private lemma ncard_inter_exactSubsetMatchEvent_of_disjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S₁ S₂ : Finset ι} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hdisj : Disjoint S₁ S₂) :
    (exactSubsetMatchEvent (κ := κ) S₁ ∩ exactSubsetMatchEvent S₂).ncard =
      Fintype.card κ * (Fintype.card κ - 1) *
        (Fintype.card κ - 2) ^ (Fintype.card ι - (S₁.card + S₂.card)) := by
  classical
  let P : Finset (κ × κ) := (Finset.univ : Finset (κ × κ)).filter fun p ↦ p.1 ≠ p.2
  let T : κ × κ → Finset (ι → κ) := fun p ↦
    Finset.univ.filter fun f : ι → κ ↦
      (∀ i : ι, f i = p.1 ↔ i ∈ S₁) ∧ (∀ i : ι, f i = p.2 ↔ i ∈ S₂)
  have hT_card : ∀ p ∈ P,
      (T p).card = (Fintype.card κ - 2) ^ (Fintype.card ι - (S₁.card + S₂.card)) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have h1 : (T p).card = Fintype.card
        {f : ι → κ // (∀ i : ι, f i = p.1 ↔ i ∈ S₁) ∧ (∀ i : ι, f i = p.2 ↔ i ∈ S₂)} :=
      (Fintype.card_of_subtype (T p) fun f ↦ by simp [T]).symm
    have hsub : Fintype.card {i : ι // i ∉ S₁ ∪ S₂} = Fintype.card ι - (S₁.card + S₂.card) := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
    have hcod : Fintype.card {x : κ // x ≠ p.1 ∧ x ≠ p.2} = Fintype.card κ - 2 := by
      have hset : {x : κ // x ≠ p.1 ∧ x ≠ p.2} ≃ {x : κ // x ∉ ({p.1, p.2} : Finset κ)} :=
        Equiv.subtypeEquivRight fun x ↦ by simp [not_or]
      rw [Fintype.card_congr hset, Fintype.card_subtype_compl, Fintype.card_coe,
        Finset.card_pair hne]
    rw [h1, Fintype.card_congr (pairExactFiberEquiv hdisj hne), Fintype.card_fun, hsub, hcod]
  have hunion :
      (Finset.univ.filter fun f : ι → κ ↦
        f ∈ exactSubsetMatchEvent S₁ ∩ exactSubsetMatchEvent S₂) = P.biUnion T := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      mem_exactSubsetMatchEvent_iff, Finset.mem_biUnion, P, T, Prod.exists]
    refine ⟨fun ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ ↦ ⟨b₁, b₂, fun hEq ↦ ?_, hb₁, hb₂⟩,
      fun ⟨b₁, b₂, _, hb₁, hb₂⟩ ↦ ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩⟩
    obtain ⟨i₁, hi₁⟩ := hS₁
    exact Finset.disjoint_left.mp hdisj hi₁ ((hb₂ i₁).mp (hEq ▸ (hb₁ i₁).mpr hi₁))
  have hdisjT : (P : Set (κ × κ)).PairwiseDisjoint T := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
    obtain ⟨i₁, hi₁⟩ := hS₁
    obtain ⟨i₂, hi₂⟩ := hS₂
    have h1 : p₁.1 = p₂.1 :=
      (((Finset.mem_filter.mp hf₁).2.1 i₁).mpr hi₁).symm.trans
        (((Finset.mem_filter.mp hf₂).2.1 i₁).mpr hi₁)
    have h2 : p₁.2 = p₂.2 :=
      (((Finset.mem_filter.mp hf₁).2.2 i₂).mpr hi₂).symm.trans
        (((Finset.mem_filter.mp hf₂).2.2 i₂).mpr hi₂)
    exact Prod.ext h1 h2
  have hP_card : P.card = Fintype.card κ * (Fintype.card κ - 1) := by
    have hpart : P = (Finset.univ : Finset κ).biUnion fun b₁ ↦
        (Finset.univ.erase b₁).image fun b₂ ↦ (b₁, b₂) := by
      ext ⟨b₁, b₂⟩
      simp [P, ne_comm]
    rw [hpart, Finset.card_biUnion (fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm)]
    have hsum : ∑ b₁ : κ, ((Finset.univ.erase b₁).image fun b₂ ↦ (b₁, b₂)).card =
        ∑ _b₁ : κ, (Fintype.card κ - 1) := by
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_erase_of_mem (Finset.mem_univ b₁), Finset.card_univ]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hset : (exactSubsetMatchEvent (κ := κ) S₁ ∩ exactSubsetMatchEvent S₂) =
      ((Finset.univ.filter fun f : ι → κ ↦
        f ∈ exactSubsetMatchEvent S₁ ∩ exactSubsetMatchEvent S₂) : Set (ι → κ)) := by
    ext f; simp
  rw [hset, Set.ncard_coe_finset, hunion, Finset.card_biUnion hdisjT,
    Finset.sum_congr rfl hT_card, Finset.sum_const, hP_card, smul_eq_mul]

/-! ### First and Second Factorial Moments of Double Birthdays -/

section Moments

/-- Exact expectation of the number of double birthdays among `n` people with `d` equally likely
birthdays (`0 < d`):
`𝔼[D] = C(n, 2) (1 / d) ((d - 1) / d)^{n - 2}`. -/
theorem integral_exactMatchCount_two {n d : ℕ} (hd : 0 < d) :
    ∫ f : Fin n → Fin d, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ) =
      (n.choose 2 : ℝ) * (1 / (d : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (n - 2) := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let 𝒫₂ : Finset (Finset (Fin n)) := Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = 2
  have hsum : (fun f : Fin n → Fin d ↦ (exactMatchCount 2 f : ℝ)) =
      fun f ↦ ∑ S ∈ 𝒫₂, Set.indicator (exactSubsetMatchEvent S) (fun _ ↦ (1 : ℝ)) f := by
    ext f; exact exactMatchCount_cast_eq_sum_subsetIndicator (by decide : 1 ≤ 2) f
  rw [hsum, integral_finset_sum_uniformOn]
  have hterm : ∀ S ∈ 𝒫₂,
      ∫ f : Fin n → Fin d, Set.indicator (exactSubsetMatchEvent S) (fun _ ↦ (1 : ℝ)) f
        ∂(uniformOn Set.univ) =
      (1 / (d : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (n - 2) := by
    intro S hS
    have hcard : S.card = 2 := (Finset.mem_filter.mp hS).2
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have h2le : 2 ≤ n := by simpa [hcard] using Finset.card_le_univ S
    rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one,
      uniformOn_real_eq_ncard_div, ncard_exactSubsetMatchEvent hS_ne,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hcard]
    push_cast
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hpow : (d : ℝ) ^ n = (d : ℝ) * (d : ℝ) * (d : ℝ) ^ (n - 2) := by
      have hn2 : n = 2 + (n - 2) := (Nat.add_sub_of_le h2le).symm
      conv_lhs => rw [hn2, pow_add, pow_two]
    rw [hpow, div_pow]
    field_simp [hd0, pow_ne_zero (n - 2) hd0]
  have h𝒫₂ : 𝒫₂.card = n.choose 2 := by
    have heq : 𝒫₂ = Finset.univ.powersetCard 2 := by
      ext S; simp [𝒫₂, Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, h𝒫₂]
  ring

/-- Day-symmetry identity for the expected number of double birthdays (`0 < d`, `b : Fin d`):
`𝔼[D] = d · P(B^2_b)`, where `B^2_b` is the event that exactly two people share birthday `b`. -/
theorem integral_exactMatchCount_two_eq_mul_day_prob {n d : ℕ} (hd : 0 < d) (b : Fin d) :
    ∫ f : Fin n → Fin d, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ) =
      (d : ℝ) * (uniformOn (Set.univ : Set (Fin n → Fin d))).real (exactDayMatchEvent 2 b) := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsum : (fun f : Fin n → Fin d ↦ (exactMatchCount 2 f : ℝ)) =
      fun f ↦ ∑ b' : Fin d, Set.indicator (exactDayMatchEvent 2 b') (fun _ ↦ (1 : ℝ)) f := by
    ext f; exact exactMatchCount_cast_eq_sum_dayIndicator 2 f
  rw [hsum, integral_finset_sum_uniformOn]
  have hsymm : ∀ b' : Fin d,
      ∫ f : Fin n → Fin d, Set.indicator (exactDayMatchEvent 2 b') (fun _ ↦ (1 : ℝ)) f
        ∂(uniformOn Set.univ) =
      (uniformOn (Set.univ : Set (Fin n → Fin d))).real (exactDayMatchEvent 2 b) := by
    intro b'
    rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one,
      uniformOn_real_eq_ncard_div, uniformOn_real_eq_ncard_div]
    congr 2
    let σ : Fin d ≃ Fin d := Equiv.swap b' b
    have himg : (fun f : Fin n → Fin d ↦ σ ∘ f) '' exactDayMatchEvent 2 b' =
        exactDayMatchEvent 2 b := by
      ext f
      simp only [Set.mem_image, mem_exactDayMatchEvent_iff]
      refine ⟨?_, fun hf ↦ ⟨σ ∘ f, ?_, funext fun i ↦ by simp [σ]⟩⟩
      · rintro ⟨g, hg, rfl⟩
        have hfib : {i : Fin n | (σ ∘ g) i = b} = {i : Fin n | g i = b'} := by
          ext i; simp [σ, ← Equiv.eq_symm_apply]
        rw [hfib, hg]
      · have hfib : {i : Fin n | (σ ∘ f) i = b'} = {i : Fin n | f i = b} := by
          ext i; simp [σ, ← Equiv.eq_symm_apply]
        rw [hfib, hf]
    have hinj : Function.Injective (fun f : Fin n → Fin d ↦ σ ∘ f) :=
      fun _ _ h ↦ funext fun i ↦ σ.injective (congrFun h i)
    rw [← himg, Set.ncard_image_of_injective _ hinj]
  rw [Finset.sum_congr rfl fun b' _ ↦ hsymm b', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma card_disjoint_two_subsets {n : ℕ} :
    ((Finset.univ.powersetCard 2 ×ˢ Finset.univ.powersetCard 2).filter
      fun p : Finset (Fin n) × Finset (Fin n) ↦ Disjoint p.1 p.2).card =
      n.choose 2 * (n - 2).choose 2 := by
  let 𝒫₂ : Finset (Finset (Fin n)) := Finset.univ.powersetCard 2
  let Q : Finset (Fin n) → Finset (Finset (Fin n) × Finset (Fin n)) := fun S₁ ↦
    ((Finset.univ \ S₁).powersetCard 2).image fun S₂ ↦ (S₁, S₂)
  have hpart :
      ((𝒫₂ ×ˢ 𝒫₂).filter fun p : Finset (Fin n) × Finset (Fin n) ↦ Disjoint p.1 p.2) =
        𝒫₂.biUnion Q := by
    ext ⟨S₁, S₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq,
      𝒫₂, Q]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨h1, h2⟩, hdisj⟩
      refine ⟨S₁, h1, S₂, ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj.symm⟩, h2⟩,
        rfl, rfl⟩
    · rintro ⟨S₁', h1, S₂', ⟨hsub, h2⟩, rfl, rfl⟩
      exact ⟨⟨h1, h2⟩, (Finset.subset_sdiff.mp hsub).2.symm⟩
  have hdisjQ : (𝒫₂ : Set (Finset (Fin n))).PairwiseDisjoint Q := by
    intro S₁ _ S₁' _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm
  have hQ_card : ∀ S₁ ∈ 𝒫₂, (Q S₁).card = (n - 2).choose 2 := by
    intro S₁ hS₁
    have h1 : S₁.card = 2 := (Finset.mem_powersetCard.mp hS₁).2
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, h1]
  rw [hpart, Finset.card_biUnion hdisjQ, Finset.sum_congr rfl hQ_card, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact second factorial moment of the number of double birthdays among `n` people with `d`
equally likely birthdays (`0 < d`):
`𝔼[D(D - 1)] = C(n, 2) (1 / d) C(n - 2, 2) ((d - 1) / d) (1 / d) ((d - 2) / d)^{n - 4}`. -/
theorem integral_exactMatchCount_two_mul_sub_one {n d : ℕ} (hd : 0 < d) :
    ∫ f : Fin n → Fin d,
        (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1) ∂(uniformOn Set.univ) =
      (n.choose 2 : ℝ) * (1 / (d : ℝ)) * ((n - 2).choose 2 : ℝ) *
        (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * (1 / (d : ℝ)) *
        (((d - 2 : ℕ) : ℝ) / (d : ℝ)) ^ (n - 4) := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let 𝒫₂ : Finset (Finset (Fin n)) := Finset.univ.powersetCard 2
  let ind : Finset (Fin n) → (Fin n → Fin d) → ℝ := fun S ↦
    Set.indicator (exactSubsetMatchEvent S) (fun _ ↦ (1 : ℝ))
  have hD : ∀ f : Fin n → Fin d, (exactMatchCount 2 f : ℝ) = ∑ S ∈ 𝒫₂, ind S f := by
    intro f
    rw [exactMatchCount_cast_eq_sum_subsetIndicator (by decide : 1 ≤ 2) f]
    congr 1; ext S; simp [𝒫₂, Finset.mem_powersetCard]
  have hD2 : ∀ f : Fin n → Fin d,
      (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1) =
        ∑ p ∈ (𝒫₂ ×ˢ 𝒫₂).filter (fun p ↦ Disjoint p.1 p.2),
          Set.indicator (exactSubsetMatchEvent p.1 ∩ exactSubsetMatchEvent p.2)
            (fun _ ↦ (1 : ℝ)) f := by
    intro f
    rw [hD f]
    have hsq : (∑ S ∈ 𝒫₂, ind S f) * ((∑ S ∈ 𝒫₂, ind S f) - 1) =
        (∑ S ∈ 𝒫₂, ∑ S' ∈ 𝒫₂, ind S f * ind S' f) - ∑ S ∈ 𝒫₂, ind S f := by
      rw [mul_sub, mul_one, Finset.sum_mul_sum]
    have hdiag : (∑ S ∈ 𝒫₂, ∑ S' ∈ 𝒫₂, ind S f * ind S' f) =
        (∑ S ∈ 𝒫₂, ind S f) +
          ∑ p ∈ (𝒫₂ ×ˢ 𝒫₂).filter (fun p ↦ p.1 ≠ p.2), ind p.1 f * ind p.2 f := by
      rw [← Finset.sum_product']
      have hsplit := Finset.sum_filter_add_sum_filter_not (𝒫₂ ×ˢ 𝒫₂)
        (fun p : Finset (Fin n) × Finset (Fin n) ↦ p.1 = p.2)
        (fun p ↦ ind p.1 f * ind p.2 f)
      rw [← hsplit]
      congr 1
      have hdiag_eq : ((𝒫₂ ×ˢ 𝒫₂).filter fun p : Finset (Fin n) × Finset (Fin n) ↦ p.1 = p.2) =
          𝒫₂.image fun S ↦ (S, S) := by
        ext ⟨S₁, S₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨h1, _⟩, hEq⟩ ↦ ⟨S₁, h1, rfl, hEq⟩,
          fun ⟨S, hS, h1, h2⟩ ↦ ⟨⟨h1 ▸ hS, h2 ▸ hS⟩, h1.symm.trans h2⟩⟩
      rw [hdiag_eq, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      dsimp only [ind]
      by_cases hf : f ∈ exactSubsetMatchEvent S <;> simp [hf]
    rw [hsq, hdiag, add_sub_cancel_left]
    have hdisj_split := Finset.sum_filter_add_sum_filter_not
      ((𝒫₂ ×ˢ 𝒫₂).filter fun p : Finset (Fin n) × Finset (Fin n) ↦ p.1 ≠ p.2)
      (fun p : Finset (Fin n) × Finset (Fin n) ↦ Disjoint p.1 p.2)
      (fun p ↦ ind p.1 f * ind p.2 f)
    have hzero_ndisj :
        ∑ p ∈ ((𝒫₂ ×ˢ 𝒫₂).filter fun p : Finset (Fin n) × Finset (Fin n) ↦ p.1 ≠ p.2) with
          ¬ Disjoint p.1 p.2, ind p.1 f * ind p.2 f = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      obtain ⟨hp1, hndisj⟩ := Finset.mem_filter.mp hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp1).2
      dsimp only [ind]
      by_cases hf₁ : f ∈ exactSubsetMatchEvent p.1
      · by_cases hf₂ : f ∈ exactSubsetMatchEvent p.2
        · exact (hndisj (disjoint_of_mem_exactSubsetMatchEvent hne hf₁ hf₂)).elim
        · simp [hf₂]
      · simp [hf₁]
    have hfilter_eq :
        ((𝒫₂ ×ˢ 𝒫₂).filter fun p : Finset (Fin n) × Finset (Fin n) ↦ p.1 ≠ p.2).filter
          (fun p ↦ Disjoint p.1 p.2) =
        (𝒫₂ ×ˢ 𝒫₂).filter (fun p ↦ Disjoint p.1 p.2) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨⟨h12, _⟩, hdisj⟩ ↦ ⟨h12, hdisj⟩,
        fun ⟨⟨h1, h2⟩, hdisj⟩ ↦ ⟨⟨⟨h1, h2⟩, fun hEq ↦ ?_⟩, hdisj⟩⟩
      rw [hEq] at hdisj
      have hemp : p.2 = ∅ := disjoint_self.mp hdisj
      rw [hemp] at h2
      simp [𝒫₂] at h2
    rw [← hdisj_split, hzero_ndisj, add_zero, hfilter_eq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [ind]
    by_cases hf₁ : f ∈ exactSubsetMatchEvent p.1 <;>
      by_cases hf₂ : f ∈ exactSubsetMatchEvent p.2 <;> simp [hf₁, hf₂]
  have hfun : (fun f : Fin n → Fin d ↦
      (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1)) =
      fun f ↦ ∑ p ∈ (𝒫₂ ×ˢ 𝒫₂).filter (fun p ↦ Disjoint p.1 p.2),
        Set.indicator (exactSubsetMatchEvent p.1 ∩ exactSubsetMatchEvent p.2)
          (fun _ ↦ (1 : ℝ)) f := funext hD2
  rw [hfun, integral_finset_sum_uniformOn]
  have hterm : ∀ p ∈ (𝒫₂ ×ˢ 𝒫₂).filter (fun p ↦ Disjoint p.1 p.2),
      ∫ f : Fin n → Fin d,
        Set.indicator (exactSubsetMatchEvent p.1 ∩ exactSubsetMatchEvent p.2)
          (fun _ ↦ (1 : ℝ)) f ∂(uniformOn Set.univ) =
      (1 / (d : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * (1 / (d : ℝ)) *
        (((d - 2 : ℕ) : ℝ) / (d : ℝ)) ^ (n - 4) := by
    intro p hp
    obtain ⟨hp12, hdisj⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp12
    have hc1 : p.1.card = 2 := (Finset.mem_powersetCard.mp h1).2
    have hc2 : p.2.card = 2 := (Finset.mem_powersetCard.mp h2).2
    have hS₁ : p.1.Nonempty := Finset.card_pos.mp (by omega)
    have hS₂ : p.2.Nonempty := Finset.card_pos.mp (by omega)
    have h4le : 4 ≤ n := by
      have hunion_le : (p.1 ∪ p.2).card ≤ n := by
        simpa using Finset.card_le_univ (p.1 ∪ p.2)
      rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hunion_le
      omega
    rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one,
      uniformOn_real_eq_ncard_div,
      ncard_inter_exactSubsetMatchEvent_of_disjoint hS₁ hS₂ hdisj,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hc1, hc2]
    push_cast
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hpow : (d : ℝ) ^ n =
        (d : ℝ) * (d : ℝ) * (d : ℝ) * (d : ℝ) * (d : ℝ) ^ (n - 4) := by
      have hn4 : n = 4 + (n - 4) := (Nat.add_sub_of_le h4le).symm
      conv_lhs => rw [hn4, pow_add]
      have h4 : (d : ℝ) ^ 4 = (d : ℝ) * (d : ℝ) * (d : ℝ) * (d : ℝ) := by ring
      rw [h4]
    rw [hpow, div_pow]
    field_simp [hd0, pow_ne_zero (n - 4) hd0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_disjoint_two_subsets,
    Nat.cast_mul]
  ring

/-- Factored comparison relating `𝔼[D(D - 1)]` to `𝔼[D]` for `2 ≤ d` and `4 ≤ n`. -/
theorem integral_exactMatchCount_two_mul_sub_one_eq_mul {n d : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    ∫ f : Fin n → Fin d,
        (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1) ∂(uniformOn Set.univ) =
      (∫ f : Fin n → Fin d, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ)) *
        ((n - 2).choose 2 : ℝ) * (1 / ((d - 1 : ℕ) : ℝ)) *
        (((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (n - 4) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd10 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_exactMatchCount_two_mul_sub_one (by omega : 0 < d),
    integral_exactMatchCount_two (by omega : 0 < d)]
  have hn2 : n - 2 = 2 + (n - 4) := by omega
  rw [hn2, pow_add, pow_two]
  simp only [div_pow]
  field_simp [hd0, hd10, pow_ne_zero (n - 4) hd0, pow_ne_zero (n - 4) hd10]

private lemma sub_poisson_ratio_lt_one {m y : ℕ} (hy : 2 ≤ y) :
    (((m + 2).choose 2 : ℝ) / ((m + 4).choose 2 : ℝ)) *
      (((y + 1 : ℝ) / (y : ℝ)) ^ 3) *
      ((((y : ℝ) ^ 2 - 1) / (y : ℝ) ^ 2) ^ m) < 1 := by
  have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have h1 : ((m + 2).choose 2 : ℝ) / ((m + 4).choose 2 : ℝ) =
      (((m : ℝ) + 2) * ((m : ℝ) + 1)) / (((m : ℝ) + 4) * ((m : ℝ) + 3)) := by
    have hc1 : (m + 2).choose 2 * 2 = (m + 2) * (m + 1) := by
      rw [Nat.choose_two_right (m + 2), show m + 2 - 1 = m + 1 by omega]
      exact Nat.div_mul_cancel
        (Even.two_dvd (by rw [mul_comm]; exact Nat.even_mul_succ_self (m + 1)))
    have hc2 : (m + 4).choose 2 * 2 = (m + 4) * (m + 3) := by
      rw [Nat.choose_two_right (m + 4), show m + 4 - 1 = m + 3 by omega]
      exact Nat.div_mul_cancel
        (Even.two_dvd (by rw [mul_comm]; exact Nat.even_mul_succ_self (m + 3)))
    have hc1R : ((m + 2).choose 2 : ℝ) * 2 = ((m : ℝ) + 2) * ((m : ℝ) + 1) := by exact_mod_cast hc1
    have hc2R : ((m + 4).choose 2 : ℝ) * 2 = ((m : ℝ) + 4) * ((m : ℝ) + 3) := by exact_mod_cast hc2
    have hden : (((m : ℝ) + 4) * ((m : ℝ) + 3)) ≠ 0 := by positivity
    have hc2_ne : ((m + 4).choose 2 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp [hden, hc2_ne]
    nlinarith
  have h2 : (((y : ℝ) ^ 2 - 1) / (y : ℝ) ^ 2) ^ m ≤ 1 / (1 + (m : ℝ) / (y : ℝ) ^ 2) := by
    have hbase0 : 0 ≤ ((y : ℝ) ^ 2 - 1) / (y : ℝ) ^ 2 := by
      have hy2 : (4 : ℝ) ≤ (y : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
        nlinarith
      exact div_nonneg (by linarith) (sq_nonneg _)
    have hge : (-2 : ℝ) ≤ 1 / (y : ℝ) ^ 2 := by
      linarith [show (0 : ℝ) ≤ 1 / (y : ℝ) ^ 2 by positivity]
    have hbern := one_add_mul_le_pow hge m
    have hprod : (((y : ℝ) ^ 2 - 1) / (y : ℝ) ^ 2) * (1 + 1 / (y : ℝ) ^ 2) ≤ 1 := by
      have : (((y : ℝ) ^ 2 - 1) / (y : ℝ) ^ 2) * (1 + 1 / (y : ℝ) ^ 2) =
          1 - 1 / (y : ℝ) ^ 4 := by field_simp [hy0.ne']; ring
      linarith [show (0 : ℝ) ≤ 1 / (y : ℝ) ^ 4 by positivity]
    have hpow_le : (((y : ℝ) ^ 2 - 1) / (y : ℝ) ^ 2) ^ m * (1 + 1 / (y : ℝ) ^ 2) ^ m ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg hbase0 (by positivity)) hprod
    have hden_pos : (0 : ℝ) < 1 + (m : ℝ) / (y : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos]
    rw [mul_one_div] at hbern
    exact (mul_le_mul_of_nonneg_left hbern (pow_nonneg hbase0 m)).trans hpow_le
  have hpoly :
      (((m : ℝ) + 2) * ((m : ℝ) + 1)) * ((y : ℝ) + 1) ^ 3 <
        (((m : ℝ) + 4) * ((m : ℝ) + 3)) * (y : ℝ) * ((y : ℝ) ^ 2 + (m : ℝ)) := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    set t : ℝ := (y : ℝ) - 2
    have ht : 0 ≤ t := by linarith
    rw [show (y : ℝ) = t + 2 by ring]
    have hquad :
        0 < 4 * (4 * (m : ℝ) + 10) * ((m : ℝ) ^ 3 - 8 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 90) -
          (-3 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 54) ^ 2 := by
      have hid :
          4 * (4 * (m : ℝ) + 10) * ((m : ℝ) ^ 3 - 8 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 90) -
            (-3 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 54) ^ 2 =
            7 * (m : ℝ) ^ 4 + 2 * (m : ℝ) ^ 3 + 19 * (m : ℝ) ^ 2 + 420 * (m : ℝ) + 684 := by ring
      rw [hid]; positivity
    have hcubic :
        0 ≤ (4 * (m : ℝ) + 10) * t ^ 3 + (-3 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 54) * t ^ 2 +
          ((m : ℝ) ^ 3 - 8 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 90) * t := by
      have hid :
          4 * (4 * (m : ℝ) + 10) *
              ((4 * (m : ℝ) + 10) * t ^ 3 + (-3 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 54) * t ^ 2 +
                ((m : ℝ) ^ 3 - 8 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 90) * t) =
            t * ((2 * (4 * (m : ℝ) + 10) * t + (-3 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 54)) ^ 2 +
              (4 * (4 * (m : ℝ) + 10) * ((m : ℝ) ^ 3 - 8 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 90) -
                (-3 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 54) ^ 2)) := by ring
      have hpos1 : (0 : ℝ) < 4 * (4 * (m : ℝ) + 10) := by positivity
      nlinarith [sq_nonneg (2 * (4 * (m : ℝ) + 10) * t + (-3 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 54))]
    have hconst : 0 < 2 * (m : ℝ) ^ 3 - 5 * (m : ℝ) ^ 2 - (m : ℝ) + 42 := by
      by_cases hm3 : (m : ℝ) ≤ 3
      · nlinarith [sq_nonneg ((m : ℝ) - 1)]
      · push Not at hm3; nlinarith [sq_nonneg (m : ℝ)]
    linarith [show (((m : ℝ) + 4) * ((m : ℝ) + 3)) * (t + 2) * ((t + 2) ^ 2 + (m : ℝ)) -
        (((m : ℝ) + 2) * ((m : ℝ) + 1)) * (t + 2 + 1) ^ 3 =
        ((4 * (m : ℝ) + 10) * t ^ 3 + (-3 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 54) * t ^ 2 +
          ((m : ℝ) ^ 3 - 8 * (m : ℝ) ^ 2 + 15 * (m : ℝ) + 90) * t) +
          (2 * (m : ℝ) ^ 3 - 5 * (m : ℝ) ^ 2 - (m : ℝ) + 42) by ring]
  rw [h1]
  have hnonneg1 : 0 ≤ (((m : ℝ) + 2) * ((m : ℝ) + 1)) / (((m : ℝ) + 4) * ((m : ℝ) + 3)) *
      (((y + 1 : ℝ) / (y : ℝ)) ^ 3) := by positivity
  calc
    (((m : ℝ) + 2) * ((m : ℝ) + 1)) / (((m : ℝ) + 4) * ((m : ℝ) + 3)) *
        (((y + 1 : ℝ) / (y : ℝ)) ^ 3) * ((((y : ℝ) ^ 2 - 1) / (y : ℝ) ^ 2) ^ m)
      ≤ (((m : ℝ) + 2) * ((m : ℝ) + 1)) / (((m : ℝ) + 4) * ((m : ℝ) + 3)) *
          (((y + 1 : ℝ) / (y : ℝ)) ^ 3) * (1 / (1 + (m : ℝ) / (y : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 hnonneg1
    _ < 1 := by
        have hden_pos :
            0 < (((m : ℝ) + 4) * ((m : ℝ) + 3)) * (y : ℝ) * ((y : ℝ) ^ 2 + (m : ℝ)) := by
          positivity
        have heq :
            (((m : ℝ) + 2) * ((m : ℝ) + 1)) / (((m : ℝ) + 4) * ((m : ℝ) + 3)) *
              (((y + 1 : ℝ) / (y : ℝ)) ^ 3) * (1 / (1 + (m : ℝ) / (y : ℝ) ^ 2)) =
              ((((m : ℝ) + 2) * ((m : ℝ) + 1)) * ((y : ℝ) + 1) ^ 3) /
                ((((m : ℝ) + 4) * ((m : ℝ) + 3)) * (y : ℝ) * ((y : ℝ) ^ 2 + (m : ℝ))) := by
          have hden2 : 1 + (m : ℝ) / (y : ℝ) ^ 2 ≠ 0 := by positivity
          have hden3 : ((m : ℝ) + 4) * ((m : ℝ) + 3) ≠ 0 := by positivity
          field_simp [hy0.ne', hden2, hden3]
        rw [heq, div_lt_one hden_pos]
        exact hpoly

/-- Strict sub-Poisson second factorial moment inequality `𝔼[D(D - 1)] < (𝔼[D])^2` for all
`2 ≤ d` and `4 ≤ n` outside the boundary case `(n, d) = (4, 2)`. -/
theorem integral_exactMatchCount_two_mul_sub_one_lt_sq {n d : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n)
    (hne : d ≠ 2 ∨ n ≠ 4) :
    ∫ f : Fin n → Fin d,
        (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1) ∂(uniformOn Set.univ) <
      (∫ f : Fin n → Fin d, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ)) ^ 2 := by
  have hED_pos : 0 < ∫ f : Fin n → Fin d, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ) := by
    rw [integral_exactMatchCount_two (by omega : 0 < d)]
    have hc : 0 < n.choose 2 := Nat.choose_pos (by omega)
    have hd1 : 0 < d - 1 := by omega
    positivity
  rw [integral_exactMatchCount_two_mul_sub_one_eq_mul hd hn, sq, mul_assoc, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ hED_pos
  by_cases hd2 : d = 2
  · subst hd2
    have hn5 : 5 ≤ n := by omega
    have hzero : (((2 - 2 : ℕ) : ℝ) / ((2 - 1 : ℕ) : ℝ)) ^ (n - 4) = 0 := by
      simp [zero_pow (by omega : n - 4 ≠ 0)]
    rw [hzero, mul_zero, mul_zero]
    exact hED_pos
  · have hd3 : 3 ≤ d := by omega
    rw [integral_exactMatchCount_two (by omega : 0 < d)]
    let m := n - 4
    let y := d - 1
    have hy : 2 ≤ y := by omega
    have hratio :
        ((n - 2).choose 2 : ℝ) * (1 / ((d - 1 : ℕ) : ℝ)) *
          (((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (n - 4) =
        ((n.choose 2 : ℝ) * (1 / (d : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (n - 2)) *
          ((((m + 2).choose 2 : ℝ) / ((m + 4).choose 2 : ℝ)) *
            (((y + 1 : ℝ) / (y : ℝ)) ^ 3) *
            ((((y : ℝ) ^ 2 - 1) / (y : ℝ) ^ 2) ^ m)) := by
      have hm4 : n = m + 4 := by omega
      have hm2 : n - 2 = m + 2 := by omega
      have hy1 : d = y + 1 := by omega
      have hy_sub : d - 2 = y - 1 := by omega
      have hcast_y : ((y - 1 : ℕ) : ℝ) = (y : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ y), Nat.cast_one]
      have hy0 : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hy10 : (y : ℝ) + 1 ≠ 0 := by positivity
      have hc4_ne : ((m + 4).choose 2 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hsplit : (((y : ℝ) ^ 2 - 1) / (y : ℝ) ^ 2) ^ m =
          (((y : ℝ) - 1) / (y : ℝ)) ^ m * (((y : ℝ) + 1) / (y : ℝ)) ^ m := by
        rw [← mul_pow]; congr 1; field_simp [hy0]; ring
      conv_lhs => rw [hm2, hy_sub]
      conv_rhs => rw [hm2, hm4, hy1]
      change (((m + 2).choose 2 : ℝ) * (1 / (y : ℝ)) * (((y - 1 : ℕ) : ℝ) / (y : ℝ)) ^ m) =
        (((m + 4).choose 2 : ℝ) * (1 / ((y + 1 : ℕ) : ℝ)) *
          (((y : ℝ) / ((y + 1 : ℕ) : ℝ)) ^ (m + 2))) *
        ((((m + 2).choose 2 : ℝ) / ((m + 4).choose 2 : ℝ)) *
          (((y + 1 : ℝ) / (y : ℝ)) ^ 3) *
          ((((y : ℝ) ^ 2 - 1) / (y : ℝ) ^ 2) ^ m))
      push_cast
      rw [hcast_y, hsplit, pow_add, pow_two]
      field_simp [hy0, hy10, hc4_ne, pow_ne_zero m hy0, pow_ne_zero m hy10]
      rw [mul_assoc, ← mul_pow]
      have hcancel : ((y : ℝ) / ((y : ℝ) + 1)) * (((y : ℝ) + 1) / (y : ℝ)) = 1 := by
        field_simp [hy0, hy10]
      rw [hcancel, one_pow, mul_one]
    rw [← mul_assoc, hratio]
    calc
      ((n.choose 2 : ℝ) * (1 / (d : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (n - 2)) *
          ((((m + 2).choose 2 : ℝ) / ((m + 4).choose 2 : ℝ)) *
            (((y + 1 : ℝ) / (y : ℝ)) ^ 3) *
            ((((y : ℝ) ^ 2 - 1) / (y : ℝ) ^ 2) ^ m))
        < ((n.choose 2 : ℝ) * (1 / (d : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (n - 2)) * 1 :=
          mul_lt_mul_of_pos_left (sub_poisson_ratio_lt_one hy)
            (by rw [← integral_exactMatchCount_two (by omega : 0 < d)]; exact hED_pos)
      _ = (n.choose 2 : ℝ) * (1 / (d : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (n - 2) :=
          mul_one _

/-- Underdispersion of the double-birthday count: `Var(D) < 𝔼[D]` for all `2 ≤ d` and `4 ≤ n`
outside the boundary case `(n, d) = (4, 2)`. -/
theorem variance_exactMatchCount_two_lt_integral {n d : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n)
    (hne : d ≠ 2 ∨ n ≠ 4) :
    variance (fun f : Fin n → Fin d ↦ (exactMatchCount 2 f : ℝ)) (uniformOn Set.univ) <
      ∫ f : Fin n → Fin d, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let X : (Fin n → Fin d) → ℝ := fun f ↦ (exactMatchCount 2 f : ℝ)
  have hsq : X ^ 2 = fun f ↦ X f * (X f - 1) + X f := by
    ext f; simp only [Pi.pow_apply]; ring
  rw [variance_eq_sub (memLp_two_uniformOn_local X), hsq,
    integral_add (integrable_uniformOn_local _) (integrable_uniformOn_local _)]
  linarith [integral_exactMatchCount_two_mul_sub_one_lt_sq hd hn hne]

end Moments

/-! ### Hocking–Schwetman Distribution, Ratio Recurrence, and Partition Identity -/

section HockingSchwetman

private def DisjointTwoTuples {ι : Type*} [DecidableEq ι] (k : ℕ) (U : Finset ι) :
    Finset (Fin k → Finset ι) :=
  ((Finset.univ : Finset (Fin k → U.powersetCard 2)).image (fun P j ↦ (P j).1)).filter
    fun P ↦ ∀ ⦃i j : Fin k⦄, i ≠ j → Disjoint (P i) (P j)

private lemma mem_disjointTwoTuples_iff {ι : Type*} [DecidableEq ι] {k : ℕ} {U : Finset ι}
    {P : Fin k → Finset ι} :
    P ∈ DisjointTwoTuples k U ↔
      (∀ j : Fin k, P j ⊆ U ∧ (P j).card = 2) ∧ ∀ ⦃i j : Fin k⦄, i ≠ j → Disjoint (P i) (P j) := by
  simp only [DisjointTwoTuples, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨Q, rfl⟩, hdisj⟩
    exact ⟨fun j ↦ (Finset.mem_powersetCard.mp (Q j).2), hdisj⟩
  · rintro ⟨hP, hdisj⟩
    exact ⟨⟨fun j ↦ ⟨P j, Finset.mem_powersetCard.mpr (hP j)⟩, rfl⟩, hdisj⟩

private lemma card_disjointTwoTuples {ι : Type*} [DecidableEq ι] (k : ℕ) (U : Finset ι) :
    (DisjointTwoTuples k U).card =
      ∏ j ∈ Finset.range k, (U.card - 2 * j).choose 2 := by
  induction k generalizing U with
  | zero =>
    have huniq : DisjointTwoTuples 0 U = {Fin.elim0} := by
      ext P
      simp only [mem_disjointTwoTuples_iff, Finset.mem_singleton]
      refine ⟨fun _ ↦ funext fun j ↦ j.elim0, ?_⟩
      rintro rfl
      exact ⟨fun j ↦ j.elim0, fun i ↦ i.elim0⟩
    rw [huniq, Finset.card_singleton, Finset.range_zero, Finset.prod_empty]
  | succ k ih =>
    let Q : Finset ι → Finset (Fin (k + 1) → Finset ι) := fun S₀ ↦
      (DisjointTwoTuples k (U \ S₀)).image (Fin.cons S₀)
    have hpart : DisjointTwoTuples (k + 1) U = (U.powersetCard 2).biUnion Q := by
      ext P
      simp only [mem_disjointTwoTuples_iff, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.mem_image, Q]
      constructor
      · rintro ⟨hP, hdisj⟩
        refine ⟨P 0, hP 0, fun j : Fin k ↦ P j.succ, ?_, ?_⟩
        · exact ⟨fun j ↦ ⟨Finset.subset_sdiff.mpr ⟨(hP j.succ).1,
            hdisj (Fin.succ_ne_zero j)⟩, (hP j.succ).2⟩,
            fun i j hij ↦ hdisj (Fin.succ_inj.ne.mpr hij)⟩
        · ext x; cases x using Fin.cases <;> rfl
      · rintro ⟨S₀, ⟨hS₀U, hS₀c⟩, P', ⟨⟨hP', hdisj'⟩, rfl⟩⟩
        refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
        · cases x using Fin.cases with
          | zero => exact ⟨hS₀U, hS₀c⟩
          | succ j => exact ⟨(Finset.subset_sdiff.mp (hP' j).1).1, (hP' j).2⟩
        · cases x using Fin.cases with
          | zero =>
            cases y using Fin.cases with
            | zero => exact (hxy rfl).elim
            | succ j => exact (Finset.subset_sdiff.mp (hP' j).1).2.symm
          | succ i =>
            cases y using Fin.cases with
            | zero => exact (Finset.subset_sdiff.mp (hP' i).1).2
            | succ j => exact hdisj' (fun hij ↦ hxy (congrArg Fin.succ hij))
    have hdisjQ : ((U.powersetCard 2 : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint Q := by
      intro S₁ _ S₂ _ hne
      refine Finset.disjoint_left.mpr fun P hP₁ hP₂ ↦ ?_
      rcases Finset.mem_image.mp hP₁ with ⟨P₁, _, rfl⟩
      rcases Finset.mem_image.mp hP₂ with ⟨P₂, _, hEq⟩
      exact hne (congrFun hEq 0).symm
    have hQ_card : ∀ S₀ ∈ U.powersetCard 2,
        (Q S₀).card = ∏ j ∈ Finset.range k, (U.card - 2 * (j + 1)).choose 2 := by
      intro S₀ hS₀
      obtain ⟨hS₀U, hS₀c⟩ := Finset.mem_powersetCard.mp hS₀
      have hinj : Function.Injective (Fin.cons (α := fun _ ↦ Finset ι) S₀ :
          (Fin k → Finset ι) → Fin (k + 1) → Finset ι) := by
        intro P₁ P₂ hEq
        funext j
        have h := congrFun hEq j.succ
        simp only [Fin.cons_succ] at h
        exact h
      change ((DisjointTwoTuples k (U \ S₀)).image
        (Fin.cons (α := fun _ ↦ Finset ι) S₀)).card = _
      rw [Finset.card_image_of_injective _ hinj, ih (U \ S₀)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.card_sdiff_of_subset hS₀U, hS₀c]
      congr 1; omega
    rw [hpart, Finset.card_biUnion hdisjQ, Finset.sum_congr rfl hQ_card, Finset.sum_const,
      Finset.card_powersetCard, smul_eq_mul, Finset.prod_range_succ', mul_comm]
    simp

private noncomputable def tupleAssignmentEquiv {n d k : ℕ}
    {P : Fin k → Finset (Fin n)} (hP : P ∈ DisjointTwoTuples k Finset.univ) :
    {f : Fin n → Fin d //
      (∀ j : Fin k, f ∈ exactSubsetMatchEvent (P j)) ∧
      (∀ i₁ i₂ : Fin n, (∀ j, i₁ ∉ P j) → (∀ j, i₂ ∉ P j) → f i₁ = f i₂ → i₁ = i₂)} ≃
      (Fin k ⊕ {i : Fin n // i ∉ Finset.univ.biUnion P} ↪ Fin d) := by
  classical
  obtain ⟨hP_card, hP_disj⟩ := mem_disjointTwoTuples_iff.mp hP
  let U : Finset (Fin n) := Finset.univ.biUnion P
  have hP_pos : ∀ j : Fin k, (P j).Nonempty := fun j ↦
    Finset.card_pos.mp (by rw [(hP_card j).2]; omega)
  let rep : Fin k → Fin n := fun j ↦ Classical.choose (hP_pos j)
  have hrep_mem : ∀ j : Fin k, rep j ∈ P j := fun j ↦ Classical.choose_spec (hP_pos j)
  refine
    { toFun := fun ⟨f, hf_sub, hf_inj⟩ ↦
        ⟨Sum.elim (fun j ↦ f (rep j)) (fun i ↦ f i.1), fun x y hxy ↦ ?_⟩
      invFun := fun e ↦
        ⟨fun i ↦ if hi : i ∈ U then
            e (Sum.inl (Classical.choose (Finset.mem_biUnion.mp hi)))
          else
            e (Sum.inr ⟨i, hi⟩),
         ⟨fun j ↦ mem_exactSubsetMatchEvent_iff.mpr ⟨e (Sum.inl j), fun i ↦ ?_⟩,
          fun i₁ i₂ hi₁ hi₂ hEq ↦ ?_⟩⟩
      left_inv := fun ⟨f, hf_sub, _⟩ ↦ ?_
      right_inv := fun e ↦ ?_ }
  · cases x with
    | inl j₁ =>
      cases y with
      | inl j₂ =>
        dsimp only [Sum.elim_inl] at hxy
        obtain ⟨b₁, hb₁⟩ := mem_exactSubsetMatchEvent_iff.mp (hf_sub j₁)
        obtain ⟨b₂, hb₂⟩ := mem_exactSubsetMatchEvent_iff.mp (hf_sub j₂)
        have hfb₁ : f (rep j₁) = b₁ := (hb₁ (rep j₁)).mpr (hrep_mem j₁)
        have hfb₂ : f (rep j₂) = b₂ := (hb₂ (rep j₂)).mpr (hrep_mem j₂)
        by_contra hne
        have hne' : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inl h)
        exact Finset.disjoint_left.mp (hP_disj hne') (hrep_mem j₁)
          ((hb₂ (rep j₁)).mp (hxy.trans hfb₂))
      | inr i =>
        dsimp only [Sum.elim_inl, Sum.elim_inr] at hxy
        obtain ⟨b, hb⟩ := mem_exactSubsetMatchEvent_iff.mp (hf_sub j₁)
        have hfb : f (rep j₁) = b := (hb (rep j₁)).mpr (hrep_mem j₁)
        have hi_mem : i.1 ∈ P j₁ := (hb i.1).mp (hxy.symm.trans hfb)
        exact (i.2 (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁, hi_mem⟩)).elim
    | inr i =>
      cases y with
      | inl j₂ =>
        dsimp only [Sum.elim_inl, Sum.elim_inr] at hxy
        obtain ⟨b, hb⟩ := mem_exactSubsetMatchEvent_iff.mp (hf_sub j₂)
        have hfb : f (rep j₂) = b := (hb (rep j₂)).mpr (hrep_mem j₂)
        have hi_mem : i.1 ∈ P j₂ := (hb i.1).mp (hxy.trans hfb)
        exact (i.2 (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ j₂, hi_mem⟩)).elim
      | inr i₂ =>
        dsimp only [Sum.elim_inr] at hxy
        have h1 : ∀ j, i.1 ∉ P j := fun j hj ↦
          i.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
        have h2 : ∀ j, i₂.1 ∉ P j := fun j hj ↦
          i₂.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
        exact congrArg Sum.inr (Subtype.ext (hf_inj i.1 i₂.1 h1 h2 hxy))
  · by_cases hi : i ∈ U
    · rw [dite_eq_left hi]
      let j₀ := Classical.choose (Finset.mem_biUnion.mp hi)
      have hj₀ : i ∈ P j₀ := (Classical.choose_spec (Finset.mem_biUnion.mp hi)).2
      rw [e.injective.eq_iff, Sum.inl.injEq]
      refine ⟨fun hEq ↦ hEq ▸ hj₀, fun hij ↦ ?_⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hP_disj hne) hj₀ hij
    · rw [dite_eq_right hi]
      have hij : i ∉ P j := fun h ↦ hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)
      simp [hij]
  · have hU₁ : i₁ ∉ U := by simpa [U] using hi₁
    have hU₂ : i₂ ∉ U := by simpa [U] using hi₂
    dsimp only at hEq
    rw [dite_eq_right hU₁, dite_eq_right hU₂, e.injective.eq_iff, Sum.inr.injEq,
      Subtype.mk.injEq] at hEq
    exact hEq
  · refine Subtype.ext (funext fun i ↦ ?_)
    dsimp only
    by_cases hi : i ∈ U
    · rw [dite_eq_left hi]
      let j₀ := Classical.choose (Finset.mem_biUnion.mp hi)
      have hj₀ : i ∈ P j₀ := (Classical.choose_spec (Finset.mem_biUnion.mp hi)).2
      obtain ⟨b, hb⟩ := mem_exactSubsetMatchEvent_iff.mp (hf_sub j₀)
      change f (rep j₀) = f i
      exact ((hb (rep j₀)).mpr (hrep_mem j₀)).trans ((hb i).mpr hj₀).symm
    · rw [dite_eq_right hi]; rfl
  · refine DFunLike.ext _ _ fun x ↦ ?_
    cases x with
    | inl j =>
      have hU_mem : rep j ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hrep_mem j⟩
      let j₀ := Classical.choose (Finset.mem_biUnion.mp hU_mem)
      have hj₀ : rep j ∈ P j₀ := (Classical.choose_spec (Finset.mem_biUnion.mp hU_mem)).2
      have hjj : j₀ = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj hne) hj₀ (hrep_mem j)
      change (if hi : rep j ∈ U then
        e (Sum.inl (Classical.choose (Finset.mem_biUnion.mp hi)))
      else e (Sum.inr ⟨rep j, hi⟩)) = e (Sum.inl j)
      rw [dite_eq_left hU_mem]
      change e (Sum.inl j₀) = e (Sum.inl j)
      rw [hjj]
    | inr i =>
      change (if hi : i.1 ∈ U then
        e (Sum.inl (Classical.choose (Finset.mem_biUnion.mp hi)))
      else e (Sum.inr ⟨i.1, hi⟩)) = e (Sum.inr i)
      rw [dite_eq_right i.2]

private lemma card_tupleAssignment_fiber {n d k : ℕ} (hk : 2 * k ≤ n)
    {P : Fin k → Finset (Fin n)} (hP : P ∈ DisjointTwoTuples k Finset.univ) :
    {f : Fin n → Fin d |
      (∀ j : Fin k, f ∈ exactSubsetMatchEvent (P j)) ∧
      (∀ i₁ i₂ : Fin n, (∀ j, i₁ ∉ P j) → (∀ j, i₂ ∉ P j) → f i₁ = f i₂ → i₁ = i₂)}.ncard =
      d.descFactorial (n - k) := by
  classical
  obtain ⟨hP_card, hP_disj⟩ := mem_disjointTwoTuples_iff.mp hP
  let U : Finset (Fin n) := Finset.univ.biUnion P
  have hU_card : U.card = 2 * k := by
    rw [Finset.card_biUnion (fun i _ j _ hne ↦ hP_disj hne)]
    simp [fun j ↦ (hP_card j).2, mul_comm]
  have hdom : Fintype.card (Fin k ⊕ {i : Fin n // i ∉ U}) = n - k := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_fin, hU_card]
    omega
  have heq_set :
      ({f : Fin n → Fin d |
        (∀ j : Fin k, f ∈ exactSubsetMatchEvent (P j)) ∧
        (∀ i₁ i₂ : Fin n, (∀ j, i₁ ∉ P j) → (∀ j, i₂ ∉ P j) → f i₁ = f i₂ → i₁ = i₂)} :
          Set (Fin n → Fin d)) =
      ((Finset.univ.filter fun f : Fin n → Fin d ↦
        (∀ j : Fin k, f ∈ exactSubsetMatchEvent (P j)) ∧
        (∀ i₁ i₂ : Fin n, (∀ j, i₁ ∉ P j) → (∀ j, i₂ ∉ P j) → f i₁ = f i₂ → i₁ = i₂) :
          Finset (Fin n → Fin d)) : Set (Fin n → Fin d)) := by
    ext f; simp
  rw [heq_set, Set.ncard_coe_finset,
    ← Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter),
    Fintype.card_congr
      ((Equiv.subtypeEquivRight fun _ ↦ by simp).trans (tupleAssignmentEquiv hP)),
    Fintype.card_embedding_eq, Fintype.card_fin, hdom]

private lemma card_exactPairs_of_max_mult_le_two {n d k : ℕ} {f : Fin n → Fin d}
    (hcnt : exactMatchCount 2 f = k) :
    {S : Finset (Fin n) | S.card = 2 ∧ f ∈ exactSubsetMatchEvent S}.ncard = k := by
  classical
  have hsum := exactMatchCount_cast_eq_sum_subsetIndicator (by decide : 1 ≤ 2) f
  rw [hcnt] at hsum
  have hboole :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 2),
        Set.indicator (exactSubsetMatchEvent S) (fun _ ↦ (1 : ℝ)) f) =
      (((Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 2)).filter
        (fun S ↦ f ∈ exactSubsetMatchEvent S)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : f ∈ exactSubsetMatchEvent S <;> simp [hS]
  rw [hboole] at hsum
  have hnat : k = ((Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 2)).filter
      (fun S ↦ f ∈ exactSubsetMatchEvent S)).card := by
    exact_mod_cast hsum
  have hset : {S : Finset (Fin n) | S.card = 2 ∧ f ∈ exactSubsetMatchEvent S} =
      (((Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 2)).filter
        (fun S ↦ f ∈ exactSubsetMatchEvent S)) : Set (Finset (Fin n))) := by
    ext S; simp
  rw [hset, Set.ncard_coe_finset, ← hnat]

/-- Exact Hocking–Schwetman probability `p_k(n, d)` that among `n` people with `d` equally
likely birthdays (`0 < d` and `2 * k ≤ n`), there are `k` double birthdays and no triple or
higher birthday matches. -/
theorem prob_exactMatchCount_two_and_no_triple_or_more {n d k : ℕ} (hd : 0 < d) (hk : 2 * k ≤ n) :
    (uniformOn (Set.univ : Set (Fin n → Fin d))).real
        {f | exactMatchCount 2 f = k ∧ ∀ b : Fin d, {i : Fin n | f i = b}.ncard ≤ 2} =
      hockingSchwetmanProb n d k := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let E : Finset (Fin n → Fin d) := Finset.univ.filter fun f ↦
    exactMatchCount 2 f = k ∧ ∀ b : Fin d, {i : Fin n | f i = b}.ncard ≤ 2
  let Ω_ord : Finset ((Fin k → Finset (Fin n)) × (Fin n → Fin d)) :=
    ((DisjointTwoTuples k Finset.univ) ×ˢ (Finset.univ : Finset (Fin n → Fin d))).filter
      fun p ↦ (∀ j : Fin k, p.2 ∈ exactSubsetMatchEvent (p.1 j)) ∧
        (∀ i₁ i₂ : Fin n, (∀ j, i₁ ∉ p.1 j) → (∀ j, i₂ ∉ p.1 j) → p.2 i₁ = p.2 i₂ → i₁ = i₂)
  have hway1 : Ω_ord.card =
      (∏ j ∈ Finset.range k, (n - 2 * j).choose 2) * d.descFactorial (n - k) := by
    let FibP : (Fin k → Finset (Fin n)) →
        Finset ((Fin k → Finset (Fin n)) × (Fin n → Fin d)) := fun P ↦
      (Finset.univ.filter fun f : Fin n → Fin d ↦
        (∀ j : Fin k, f ∈ exactSubsetMatchEvent (P j)) ∧
        (∀ i₁ i₂ : Fin n, (∀ j, i₁ ∉ P j) → (∀ j, i₂ ∉ P j) → f i₁ = f i₂ → i₁ = i₂)).image
        fun f ↦ (P, f)
    have hunion : Ω_ord = (DisjointTwoTuples k Finset.univ).biUnion FibP := by
      ext ⟨P, f⟩
      simp only [Ω_ord, FibP, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, true_and, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨hP, hf⟩ ↦ ⟨P, hP, f, hf, rfl, rfl⟩,
        fun ⟨P', hP', f', hf', h1, h2⟩ ↦ ⟨h1 ▸ hP', h1 ▸ h2 ▸ hf'⟩⟩
    have hdisj : ((DisjointTwoTuples k Finset.univ : Finset (Fin k → Finset (Fin n))) :
        Set (Fin k → Finset (Fin n))).PairwiseDisjoint FibP := by
      intro P₁ _ P₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
    have hFib_card : ∀ P ∈ DisjointTwoTuples k Finset.univ,
        (FibP P).card = d.descFactorial (n - k) := by
      intro P hP
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        ← Set.ncard_coe_finset]
      convert card_tupleAssignment_fiber hk hP using 2
      ext f; simp
    rw [hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hFib_card, Finset.sum_const,
      card_disjointTwoTuples, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hway2 : Ω_ord.card = E.card * k.factorial := by
    let FibF : (Fin n → Fin d) →
        Finset ((Fin k → Finset (Fin n)) × (Fin n → Fin d)) := fun f ↦
      ((DisjointTwoTuples k Finset.univ).filter fun P ↦
        ∀ j : Fin k, f ∈ exactSubsetMatchEvent (P j)).image fun P ↦ (P, f)
    have hunion : Ω_ord = E.biUnion FibF := by
      ext ⟨P, f⟩
      simp only [Ω_ord, FibF, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, and_true, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      refine ⟨fun ⟨hP, hf_sub, hf_inj⟩ ↦ ⟨f, ⟨?_, ?_⟩, P, ⟨hP, hf_sub⟩, rfl, rfl⟩,
        fun ⟨f', ⟨hcnt, hle⟩, P', ⟨hP', hf_sub⟩, h1, h2⟩ ↦
          ⟨h1 ▸ hP', h1 ▸ h2 ▸ hf_sub, ?_⟩⟩
      · obtain ⟨hP_card, hP_disj⟩ := mem_disjointTwoTuples_iff.mp hP
        let b : Fin k → Fin d := fun j ↦
          Classical.choose (mem_exactSubsetMatchEvent_iff.mp (hf_sub j))
        have hb : ∀ (j : Fin k) (i : Fin n), f i = b j ↔ i ∈ P j := fun j ↦
          Classical.choose_spec (mem_exactSubsetMatchEvent_iff.mp (hf_sub j))
        have hb_inj : Function.Injective b := by
          intro j₁ j₂ hEq
          by_contra hne
          have hS : P j₁ = P j₂ := by ext i; rw [← hb j₁ i, ← hb j₂ i, hEq]
          obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [(hP_card j₁).2]; omega)
          exact Finset.disjoint_left.mp (hP_disj hne) hi₀ (hS ▸ hi₀)
        have hfib2 : {c : Fin d | {i : Fin n | f i = c}.ncard = 2} = Set.range b := by
          ext c
          simp only [Set.mem_ofPred_eq, Set.mem_range]
          refine ⟨fun hc ↦ ?_, ?_⟩
          · obtain ⟨i₀, hi₀⟩ : {i : Fin n | f i = c}.Nonempty :=
              Set.nonempty_of_ncard_ne_zero (by omega)
            by_cases hex : ∃ j : Fin k, i₀ ∈ P j
            · rcases hex with ⟨j, hj⟩
              exact ⟨j, ((hb j i₀).mpr hj).symm.trans hi₀⟩
            · push Not at hex
              have hsub : {i : Fin n | f i = c} ⊆ {i₀} := by
                intro i hi
                simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hi hi₀ ⊢
                by_cases hex' : ∃ j : Fin k, i ∈ P j
                · rcases hex' with ⟨j, hj⟩
                  have hbc : b j = c := ((hb j i).mpr hj).symm.trans hi
                  exact (hex j ((hb j i₀).mp (hi₀.trans hbc.symm))).elim
                · push Not at hex'
                  exact hf_inj i i₀ hex' hex (hi.trans hi₀.symm)
              have hle1 : {i : Fin n | f i = c}.ncard ≤ 1 :=
                (Set.ncard_le_ncard hsub).trans (by simp)
              omega
          · rintro ⟨j, rfl⟩
            have hset : {i : Fin n | f i = b j} = (P j : Set (Fin n)) := by ext i; exact hb j i
            rw [hset, Set.ncard_coe_finset]
            exact (hP_card j).2
        rw [exactMatchCount_def, hfib2, Set.ncard_range_of_injective hb_inj,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      · intro c
        by_cases hex : ∃ j : Fin k, ∀ i : Fin n, f i = c ↔ i ∈ P j
        · rcases hex with ⟨j, hj⟩
          have hset : {i : Fin n | f i = c} = (P j : Set (Fin n)) := by ext i; exact hj i
          rw [hset, Set.ncard_coe_finset, ((mem_disjointTwoTuples_iff.mp hP).1 j).2]
        · by_cases hemp : {i : Fin n | f i = c}.Nonempty
          · obtain ⟨i₀, hi₀⟩ := hemp
            have hi₀_out : ∀ j : Fin k, i₀ ∉ P j := by
              intro j hj
              obtain ⟨b, hb⟩ := mem_exactSubsetMatchEvent_iff.mp (hf_sub j)
              have hbc : b = c := ((hb i₀).mpr hj).symm.trans hi₀
              exact hex ⟨j, fun i ↦ hbc ▸ hb i⟩
            have hsub : {i : Fin n | f i = c} ⊆ {i₀} := by
              intro i hi
              simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hi hi₀ ⊢
              have hi_out : ∀ j : Fin k, i ∉ P j := by
                intro j hj
                obtain ⟨b, hb⟩ := mem_exactSubsetMatchEvent_iff.mp (hf_sub j)
                have hbc : b = c := ((hb i).mpr hj).symm.trans hi
                exact hex ⟨j, fun i' ↦ hbc ▸ hb i'⟩
              exact hf_inj i i₀ hi_out hi₀_out (hi.trans hi₀.symm)
            exact (Set.ncard_le_ncard hsub).trans (by simp)
          · rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty]
            exact Nat.zero_le 2
      · subst h1; subst h2
        intro i₁ i₂ hi₁ hi₂ hEq
        by_contra hne
        let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ f' i = f' i₁
        have hS_sub : ({i₁, i₂} : Set (Fin n)) ⊆ (S : Set (Fin n)) := by
          intro i hi
          rcases Set.mem_insert_iff.mp hi with rfl | hi'
          · simp [S]
          · rw [Set.mem_singleton_iff.mp hi']; simp [S, hEq.symm]
        have hS_ge2 : 2 ≤ S.card := by
          rw [← Set.ncard_coe_finset]
          exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hS_sub)
        have hS_le2 : S.card ≤ 2 := by
          rw [← Set.ncard_coe_finset]
          simpa [S] using hle (f' i₁)
        have hS_card : S.card = 2 := by omega
        let ℱ := Finset.univ.filter fun S' : Finset (Fin n) ↦
          S'.card = 2 ∧ f' ∈ exactSubsetMatchEvent S'
        have hS_mem : S ∈ ℱ := by
          simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and, mem_exactSubsetMatchEvent_iff]
          exact ⟨hS_card, f' i₁, fun i ↦ by simp [S]⟩
        obtain ⟨hP'_card, hP'_disj⟩ := mem_disjointTwoTuples_iff.mp hP'
        let φ : Fin k → ℱ := fun j ↦
          ⟨P' j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP'_card j).2, hf_sub j⟩⟩
        have hφ_inj : Function.Injective φ := by
          intro j₁ j₂ hφ
          have hP_eq : P' j₁ = P' j₂ := congrArg Subtype.val hφ
          by_contra hjj
          obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [(hP'_card j₁).2]; omega)
          exact Finset.disjoint_left.mp (hP'_disj hjj) hi₀ (hP_eq ▸ hi₀)
        have hℱ_card : ℱ.card = k := by
          have hset : {S' : Finset (Fin n) | S'.card = 2 ∧ f' ∈ exactSubsetMatchEvent S'} =
              (ℱ : Set (Finset (Fin n))) := by ext S'; simp [ℱ]
          rw [← Set.ncard_coe_finset, ← hset]
          exact card_exactPairs_of_max_mult_le_two hcnt
        have hφ_surj : Function.Surjective φ :=
          ((Fintype.bijective_iff_injective_and_card φ).mpr
            ⟨hφ_inj, by rw [Fintype.card_fin, Fintype.card_coe, hℱ_card]⟩).2
        obtain ⟨j, hj⟩ := hφ_surj ⟨S, hS_mem⟩
        have hj_val : P' j = S := congrArg Subtype.val hj
        have hi₁_S : i₁ ∈ P' j := by rw [hj_val]; simp [S]
        exact hi₁ j hi₁_S
    have hdisj : (E : Set (Fin n → Fin d)).PairwiseDisjoint FibF := by
      intro f₁ _ f₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).2.symm
    have hFib_card : ∀ f ∈ E, (FibF f).card = k.factorial := by
      intro f hf
      obtain ⟨hcnt, _⟩ := (Finset.mem_filter.mp hf).2
      let ℱ := Finset.univ.filter fun S : Finset (Fin n) ↦
        S.card = 2 ∧ f ∈ exactSubsetMatchEvent S
      have hℱ_card : ℱ.card = k := by
        have hset : {S : Finset (Fin n) | S.card = 2 ∧ f ∈ exactSubsetMatchEvent S} =
            (ℱ : Set (Finset (Fin n))) := by ext S; simp [ℱ]
        rw [← Set.ncard_coe_finset, ← hset]
        exact card_exactPairs_of_max_mult_le_two hcnt
      let F_sub := (DisjointTwoTuples k Finset.univ).filter fun P ↦
        ∀ j : Fin k, f ∈ exactSubsetMatchEvent (P j)
      have hequiv : {P : Fin k → Finset (Fin n) // P ∈ F_sub} ≃ (Fin k ≃ ℱ) :=
        { toFun := fun ⟨P, hP⟩ ↦
            have hP' := (Finset.mem_filter.mp hP).1
            have hf' := (Finset.mem_filter.mp hP).2
            have hP'_card := (mem_disjointTwoTuples_iff.mp hP').1
            have hP'_disj := (mem_disjointTwoTuples_iff.mp hP').2
            let φ : Fin k → ℱ := fun j ↦
              ⟨P j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP'_card j).2, hf' j⟩⟩
            have hφ_inj : Function.Injective φ := by
              intro j₁ j₂ hφ
              have hP_eq : P j₁ = P j₂ := congrArg Subtype.val hφ
              by_contra hne
              obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [(hP'_card j₁).2]; omega)
              exact Finset.disjoint_left.mp (hP'_disj hne) hi₀ (hP_eq ▸ hi₀)
            Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
              ⟨hφ_inj, by rw [Fintype.card_fin, Fintype.card_coe, hℱ_card]⟩)
          invFun := fun e ↦
            ⟨fun j ↦ (e j).1, Finset.mem_filter.mpr
              ⟨mem_disjointTwoTuples_iff.mpr
                ⟨fun j ↦ ⟨Finset.subset_univ _, (Finset.mem_filter.mp (e j).2).2.1⟩,
                 fun j₁ j₂ hne ↦ by
                   have hneS : (e j₁).1 ≠ (e j₂).1 := fun hEq ↦
                     hne (e.injective (Subtype.ext hEq))
                   exact disjoint_of_mem_exactSubsetMatchEvent hneS
                     (Finset.mem_filter.mp (e j₁).2).2.2
                     (Finset.mem_filter.mp (e j₂).2).2.2⟩,
               fun j ↦ (Finset.mem_filter.mp (e j).2).2.2⟩⟩
          left_inv := fun ⟨P, _⟩ ↦ by ext j; rfl
          right_inv := fun e ↦ by ext j; rfl }
      have hcard_Fsub : F_sub.card = Fintype.card {P : Fin k → Finset (Fin n) // P ∈ F_sub} :=
        (Fintype.card_of_subtype F_sub (fun _ ↦ Iff.rfl)).symm
      have hℱ_eq : ℱ ≃ Fin k :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hℱ_card])
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), hcard_Fsub,
        Fintype.card_congr hequiv,
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) hℱ_eq),
        Fintype.card_perm, Fintype.card_fin]
    rw [hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hFib_card, Finset.sum_const,
      smul_eq_mul]
  have hncard_E :
      {f : Fin n → Fin d | exactMatchCount 2 f = k ∧
        ∀ b : Fin d, {i : Fin n | f i = b}.ncard ≤ 2}.ncard = E.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext f
    simp [E]
  rw [uniformOn_real_eq_ncard_div, hncard_E, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    hockingSchwetmanProb_def]
  have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hway_eq : (E.card : ℝ) * (k.factorial : ℝ) =
      (∏ j ∈ Finset.range k, ((n - 2 * j).choose 2 : ℝ)) * (d.descFactorial (n - k) : ℝ) := by
    have h := hway2.symm.trans hway1
    exact_mod_cast h
  push_cast
  field_simp [hk_fac, hd0, pow_ne_zero n hd0]
  linear_combination hway_eq

/-- One-step ratio recurrence for Hocking and Schwetman's probability `p_k(n, d)`:
for `1 ≤ k`, `2 * k ≤ n`, and `n ≤ d`,
`p_k(n, d) = p_{k - 1}(n, d) * (1 / k) * C(n - 2(k - 1), 2) * (1 / (d - n + k))`. -/
theorem hockingSchwetmanProb_succ {n d k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) (hnd : n ≤ d) :
    hockingSchwetmanProb n d k =
      hockingSchwetmanProb n d (k - 1) * (1 / (k : ℝ)) *
        (((n - 2 * (k - 1)).choose 2 : ℝ)) * (1 / ((d - n + k : ℕ) : ℝ)) := by
  rcases Nat.exists_eq_add_one.mpr hk1 with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel]
  rw [hockingSchwetmanProb_def, hockingSchwetmanProb_def, Finset.prod_range_succ,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm_le : m + 1 ≤ n := by omega
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  have hdesc : d.descFactorial (n - m) =
      (d - (n - (m + 1))) * d.descFactorial (n - (m + 1)) := by
    rw [hsub, Nat.descFactorial_succ]
  have hden_eq : d - (n - (m + 1)) = d - n + (m + 1) := by omega
  have hdescR : (d.descFactorial (n - m) : ℝ) =
      ((d - n + (m + 1) : ℕ) : ℝ) * (d.descFactorial (n - (m + 1)) : ℝ) := by
    rw [hdesc, hden_eq, Nat.cast_mul]
  rw [hdescR]
  have hm10 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hmfac0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  have hden0 : ((d - n + (m + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm10, hmfac0, hden0, hd0, pow_ne_zero n hd0]

/-- General one-step ratio recurrence for `p_k(n, d)` valid across the full range `n - k < d`
(including `n > d`):
`p_k(n, d) = p_{k - 1}(n, d) * (1 / k) * C(n - 2(k - 1), 2) * (1 / (d + k - n))`. -/
theorem hockingSchwetmanProb_succ_of_sub_lt {n d k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n)
    (hd : n - k < d) :
    hockingSchwetmanProb n d k =
      hockingSchwetmanProb n d (k - 1) * (1 / (k : ℝ)) *
        (((n - 2 * (k - 1)).choose 2 : ℝ)) * (1 / ((d + k - n : ℕ) : ℝ)) := by
  rcases Nat.exists_eq_add_one.mpr hk1 with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel]
  rw [hockingSchwetmanProb_def, hockingSchwetmanProb_def, Finset.prod_range_succ,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm_le : m + 1 ≤ n := by omega
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  have hdesc : d.descFactorial (n - m) =
      (d - (n - (m + 1))) * d.descFactorial (n - (m + 1)) := by
    rw [hsub, Nat.descFactorial_succ]
  have hden_eq : d - (n - (m + 1)) = d + (m + 1) - n := by omega
  have hdescR : (d.descFactorial (n - m) : ℝ) =
      ((d + (m + 1) - n : ℕ) : ℝ) * (d.descFactorial (n - (m + 1)) : ℝ) := by
    rw [hdesc, hden_eq, Nat.cast_mul]
  rw [hdescR]
  have hm10 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hmfac0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  have hden0 : ((d + (m + 1) - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm10, hmfac0, hden0, hd0, pow_ne_zero n hd0]

/-- For `4 ≤ n ≤ d`, the Hocking–Schwetman sequence `p_k(n, d)` is not proportional to any
Poisson distribution `α · e^{-λ} λ^k / k!`. -/
theorem not_proportional_poisson_hockingSchwetmanProb {n d : ℕ} (hn : 4 ≤ n) (hnd : n ≤ d) :
    ¬ ∃ (α lam : ℝ), 0 < α ∧
      ∀ k ≤ 2, hockingSchwetmanProb n d k = α * Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) := by
  rintro ⟨α, lam, hα, hP⟩
  have h0 : hockingSchwetmanProb n d 0 = α * Real.exp (-lam) := by
    simpa using hP 0 (by omega)
  have h1 : hockingSchwetmanProb n d 1 = α * Real.exp (-lam) * lam := by
    simpa using hP 1 (by omega)
  have h2 : hockingSchwetmanProb n d 2 = α * Real.exp (-lam) * lam ^ 2 / 2 := by
    simpa [Nat.factorial] using hP 2 (by omega)
  have hp0 : 0 < hockingSchwetmanProb n d 0 := by
    rw [h0]; exact mul_pos hα (Real.exp_pos (-lam))
  have hrec1 := hockingSchwetmanProb_succ (n := n) (d := d) (k := 1) (by omega) (by omega) hnd
  have hrec2 := hockingSchwetmanProb_succ (n := n) (d := d) (k := 2) (by omega) (by omega) hnd
  have hlam1 : lam = (n.choose 2 : ℝ) / ((d - n + 1 : ℕ) : ℝ) := by
    have heq : hockingSchwetmanProb n d 0 * lam =
        hockingSchwetmanProb n d 0 * ((n.choose 2 : ℝ) / ((d - n + 1 : ℕ) : ℝ)) := by
      have h1' : hockingSchwetmanProb n d 1 = hockingSchwetmanProb n d 0 * lam := by
        rw [h1, h0]
      rw [← h1', hrec1]; simp only [Nat.sub_self, mul_zero, Nat.sub_zero, Nat.cast_one, div_one,
        mul_one]; ring
    exact mul_left_cancel₀ hp0.ne' heq
  have hcn2_pos : (0 : ℝ) < ((n - 2).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n - 2)
  have hcn_lt : ((n - 2).choose 2 : ℝ) < (n.choose 2 : ℝ) := by
    have hlt : (n - 2).choose 2 < n.choose 2 := by
      have h1' : 2 * (n - 2).choose 2 = (n - 2) * (n - 2 - 1) := by
        simpa [Nat.choose_two_right] using
          Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 2)).two_dvd
      have h2' : 2 * n.choose 2 = n * (n - 1) := by
        simpa [Nat.choose_two_right] using Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have hmul : (n - 2) * (n - 2 - 1) < n * (n - 1) :=
        (Nat.mul_le_mul_left _ (by omega)).trans_lt
          (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
      omega
    exact_mod_cast hlt
  have hd1_pos : (0 : ℝ) < ((d - n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - n + 1)
  have hd2_pos : (0 : ℝ) < ((d - n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - n + 2)
  have hd_lt : ((d - n + 1 : ℕ) : ℝ) < ((d - n + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : d - n + 1 < d - n + 2)
  have hlam_pos : 0 < lam := by
    rw [hlam1]; exact div_pos (hcn2_pos.trans hcn_lt) hd1_pos
  have hp1 : 0 < hockingSchwetmanProb n d 1 := by
    rw [h1, ← h0]; exact mul_pos hp0 hlam_pos
  have hlam2 : lam = ((n - 2).choose 2 : ℝ) / ((d - n + 2 : ℕ) : ℝ) := by
    have heq : (hockingSchwetmanProb n d 1 * (1 / 2)) * lam =
        (hockingSchwetmanProb n d 1 * (1 / 2)) *
          (((n - 2).choose 2 : ℝ) / ((d - n + 2 : ℕ) : ℝ)) := by
      have h2' : hockingSchwetmanProb n d 2 = (hockingSchwetmanProb n d 1 * (1 / 2)) * lam := by
        rw [h2, h1]; ring
      rw [← h2', hrec2]; norm_num; ring
    exact mul_left_cancel₀ (mul_pos hp1 (by norm_num)).ne' heq
  have hcross : (n.choose 2 : ℝ) * ((d - n + 2 : ℕ) : ℝ) =
      ((n - 2).choose 2 : ℝ) * ((d - n + 1 : ℕ) : ℝ) := by
    have hEq := hlam1.symm.trans hlam2
    rw [div_eq_div_iff hd1_pos.ne' hd2_pos.ne'] at hEq
    exact hEq
  nlinarith

private lemma exactMatchCount_two_le_div_two {n d : ℕ} (f : Fin n → Fin d) :
    exactMatchCount 2 f ≤ n / 2 := by
  classical
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), mul_comm, exactMatchCount_eq_filter_card]
  let B₂ := Finset.univ.filter fun b : Fin d ↦
    (Finset.univ.filter fun i : Fin n ↦ f i = b).card = 2
  have hsum : 2 * B₂.card ≤ ∑ b ∈ B₂, (Finset.univ.filter fun i : Fin n ↦ f i = b).card := by
    calc
      2 * B₂.card = ∑ _b ∈ B₂, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ B₂, (Finset.univ.filter fun i : Fin n ↦ f i = b).card :=
        Finset.sum_le_sum fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]
  have hle_univ : ∑ b ∈ B₂, (Finset.univ.filter fun i : Fin n ↦ f i = b).card ≤ n := by
    calc
      ∑ b ∈ B₂, (Finset.univ.filter fun i : Fin n ↦ f i = b).card
        ≤ ∑ b : Fin d, (Finset.univ.filter fun i : Fin n ↦ f i = b).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B₂)
            (fun _ _ _ ↦ Nat.zero_le _)
      _ = n := by
        rw [← Finset.card_biUnion]
        · have huniv : (Finset.univ.biUnion fun b : Fin d ↦
              Finset.univ.filter fun i : Fin n ↦ f i = b) = Finset.univ := by
            ext i; simp
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        · intro b₁ _ b₂ _ hne
          exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
            hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  exact hsum.trans hle_univ

/-- Sum of the Hocking–Schwetman probabilities over `0 ≤ k ≤ ⌊n / 2⌋`:
`∑_{k=0}^{⌊n/2⌋} p_k(n, d)` equals the probability that no day has three or more people. -/
theorem sum_hockingSchwetmanProb_eq_prob_max_mult_le_two {n d : ℕ} (hd : 0 < d) :
    ∑ k ∈ Finset.range (n / 2 + 1), hockingSchwetmanProb n d k =
      (uniformOn (Set.univ : Set (Fin n → Fin d))).real
        {f | ∀ b : Fin d, {i : Fin n | f i = b}.ncard ≤ 2} := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let μ := uniformOn (Set.univ : Set (Fin n → Fin d))
  let F : ℕ → Set (Fin n → Fin d) := fun k ↦
    {f | exactMatchCount 2 f = k ∧ ∀ b : Fin d, {i : Fin n | f i = b}.ncard ≤ 2}
  have hunion : {f : Fin n → Fin d | ∀ b : Fin d, {i : Fin n | f i = b}.ncard ≤ 2} =
      ⋃ k ∈ Finset.range (n / 2 + 1), F k := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, F]
    refine ⟨fun hle ↦ ⟨exactMatchCount 2 f, Nat.lt_succ_of_le (exactMatchCount_two_le_div_two f),
      rfl, hle⟩, fun ⟨_, _, _, hle⟩ ↦ hle⟩
  have hdisj : ((Finset.range (n / 2 + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint F :=
    fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  rw [hunion, measureReal_biUnion_finset_disjoint μ _ F
    (fun k _ ↦ (Set.toFinite (F k)).measurableSet) hdisj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 * k ≤ n := by
    have hlt : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    omega
  exact (prob_exactMatchCount_two_and_no_triple_or_more hd hk2).symm

/-- Conditional expectation of the number of double birthdays given that no day has three or more
people (`0 < d`, `n ≤ 2 * d`):
`𝔼[D | ∀ b, |f⁻¹(b)| ≤ 2] = (∑_{k=0}^{⌊n/2⌋} k · p_k(n, d)) / (∑_{k=0}^{⌊n/2⌋} p_k(n, d))`. -/
theorem cond_integral_exactMatchCount_two_given_max_mult_le_two {n d : ℕ} (hd : 0 < d)
    (hnd : n ≤ 2 * d) :
    ∫ f : Fin n → Fin d, (exactMatchCount 2 f : ℝ)
        ∂((uniformOn Set.univ)[| {f | ∀ b : Fin d, {i : Fin n | f i = b}.ncard ≤ 2}]) =
      (∑ k ∈ Finset.range (n / 2 + 1), (k : ℝ) * hockingSchwetmanProb n d k) /
        (∑ k ∈ Finset.range (n / 2 + 1), hockingSchwetmanProb n d k) := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let μ := uniformOn (Set.univ : Set (Fin n → Fin d))
  let A : Set (Fin n → Fin d) := {f | ∀ b : Fin d, {i : Fin n | f i = b}.ncard ≤ 2}
  let F : ℕ → Set (Fin n → Fin d) := fun k ↦ {f | exactMatchCount 2 f = k ∧ f ∈ A}
  have hA_ne : A.Nonempty := by
    refine ⟨fun i ↦ ⟨i.1 / 2, by omega⟩, fun b ↦ ?_⟩
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hinj : Function.Injective
        (fun x : {i : Fin n // (⟨i.1 / 2, by omega⟩ : Fin d) = b} ↦
          (⟨x.1.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) := by
      intro x y hxy
      have hdiv : x.1.1 / 2 = y.1.1 / 2 :=
        congrArg Fin.val (x.2.trans y.2.symm)
      have hmod : x.1.1 % 2 = y.1.1 % 2 := congrArg Fin.val hxy
      exact Subtype.ext (Fin.ext (by omega))
    exact (Fintype.card_le_of_injective _ hinj).trans (by simp)
  have hA_pos : 0 < μ.real A := by
    rw [uniformOn_real_eq_ncard_div]
    exact div_pos (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite A)).mpr hA_ne))
      (Nat.cast_pos.mpr Fintype.card_pos)
  rw [sum_hockingSchwetmanProb_eq_prob_max_mult_le_two hd]
  change ∫ f : Fin n → Fin d, (exactMatchCount 2 f : ℝ) ∂(μ[| A]) =
    (∑ k ∈ Finset.range (n / 2 + 1), (k : ℝ) * hockingSchwetmanProb n d k) / μ.real A
  rw [eq_div_iff hA_pos.ne']
  have hcond : ∫ f : Fin n → Fin d, (exactMatchCount 2 f : ℝ) ∂(μ[| A]) =
      (μ.real A)⁻¹ * ∫ f in A, (exactMatchCount 2 f : ℝ) ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      Measure.real_def]
  rw [hcond, mul_comm, mul_inv_cancel_left₀ hA_pos.ne',
    ← integral_indicator (Set.toFinite A).measurableSet]
  have hind : (fun f : Fin n → Fin d ↦ A.indicator (fun g ↦ (exactMatchCount 2 g : ℝ)) f) =
      fun f ↦ ∑ k ∈ Finset.range (n / 2 + 1), (F k).indicator (fun _ ↦ (k : ℝ)) f := by
    ext f
    by_cases hf : f ∈ A
    · rw [Set.indicator_of_mem hf, Finset.sum_eq_single (exactMatchCount 2 f)]
      · rw [Set.indicator_of_mem (show f ∈ F (exactMatchCount 2 f) from ⟨rfl, hf⟩)]
      · intro k _ hne; exact Set.indicator_of_notMem (fun (h : f ∈ F k) ↦ hne h.1.symm) _
      · intro hnot
        exact (hnot (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (exactMatchCount_two_le_div_two f)))).elim
    · rw [Set.indicator_of_notMem hf]
      exact (Finset.sum_eq_zero fun k _ ↦
        Set.indicator_of_notMem (fun (h : f ∈ F k) ↦ hf h.2) _).symm
  rw [hind, integral_finset_sum_uniformOn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 * k ≤ n := by
    have hlt : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    omega
  rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_comm]
  exact congrArg ((k : ℝ) * ·) (prob_exactMatchCount_two_and_no_triple_or_more hd hk2)

end HockingSchwetman

end Papers.arxiv_2302_09643
