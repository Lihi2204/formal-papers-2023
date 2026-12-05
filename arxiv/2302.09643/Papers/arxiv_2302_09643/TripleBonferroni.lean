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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2302_09643.Defs
import PaperLib.Probability.Distributions.PoissonFactorialLimit
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Inclusion–Exclusion and Bonferroni Bounds for Triple Birthday Matches

This module formalizes Section 2.1 of Rick Durrett,
*Triple birthday matches in the Senate: Lies, damned lies and chatGPT* (`arXiv:2302.09643v1`),
computing the exact joint probabilities of exact triple-birthday events on `Fin n → Fin d` under
`ProbabilityTheory.uniformOn Set.univ`, the inclusion–exclusion sums `q_k(n, d)`, and the
alternating Bonferroni upper and lower bounds `u_m(n, d)` and `v_m(n, d)`.

## Main declarations

- `Papers.«arxiv-2302.09643».iInter_exactSubsetMatchEvent_three_eq_empty`,
  `Papers.«arxiv-2302.09643».prob_iInter_exactSubsetMatchEvent_three_of_pairwise_disjoint`,
  `Papers.«arxiv-2302.09643».prob_iInter_exactSubsetMatchEvent_three`: exact intersection
  probability `(d.descFactorial k : ℝ) * ((d - k : ℕ) : ℝ) ^ (n - 3 * k) / (d : ℝ) ^ n` for
  pairwise disjoint 3-element subsets and emptiness when two distinct subsets overlap.
- `Papers.«arxiv-2302.09643».card_pairwiseDisjoint_triples`: enumeration
  `(1 / k!) * ∏ j ∈ Finset.range k, (n - 3 * j).choose 3` of `k`-element families of pairwise
  disjoint 3-element subsets of `Fin n`.
- `Papers.«arxiv-2302.09643».sum_prob_iInter_exactSubsetMatchEvent_three`: identity equating the
  `k`-fold intersection sum over `k`-element families of 3-subsets with `tripleIncExcTerm n d k`.
- `Papers.«arxiv-2302.09643».integral_exactMatchCount_three`: exact expectation identity
  `𝔼[T] = q_1(n, d)`.
- `Papers.«arxiv-2302.09643».one_le_exactMatchCount_three_iff_mem_biUnion`,
  `Papers.«arxiv-2302.09643».prob_pos_exactMatchCount_three_eq_alternating_sum`,
  `Papers.«arxiv-2302.09643».exactTripleProb_zero_eq_one_sub_prob_pos`: union decomposition,
  exact alternating inclusion–exclusion formula for `ℙ(T ≥ 1)`, and complement bridge
  `τ_0(n, d) = 1 - ℙ(T ≥ 1)`.
- `Papers.«arxiv-2302.09643».bonferroniLower_le_prob_pos_exactMatchCount_three`,
  `Papers.«arxiv-2302.09643».prob_pos_exactMatchCount_three_le_bonferroniUpper`,
  `Papers.«arxiv-2302.09643».bonferroniLower_mono`,
  `Papers.«arxiv-2302.09643».bonferroniUpper_anti`: alternating Bonferroni inequalities and
  monotone bracketing recurrences.

## Source correspondence

- `SenateBD.tex` (`arXiv:2302.09643v1`), Section 2.1 (lines 172–234)
  and Section 2.3 bridge (line 337):
  - Display equations for `q_1`, `q_2`, `q_3`, `q_4`, and general `q_k(n, d)` (lines 175–211,
    229–233): `prob_iInter_exactSubsetMatchEvent_three`, `card_pairwiseDisjoint_triples`,
    `sum_prob_iInter_exactSubsetMatchEvent_three`.
  - Expectation `𝔼[T] = q_1` (line 180): `integral_exactMatchCount_three`.
  - Inclusion–exclusion and Bonferroni upper/lower bounds `u_m`, `v_m` (lines 180, 193, 203,
    217–226): `one_le_exactMatchCount_three_iff_mem_biUnion`,
    `prob_pos_exactMatchCount_three_eq_alternating_sum`,
    `bonferroniLower_le_prob_pos_exactMatchCount_three`,
    `prob_pos_exactMatchCount_three_le_bonferroniUpper`, `bonferroniLower_mono`,
    `bonferroniUpper_anti`.
  - Complement bridge `τ_0(n, d) = 1 - ℙ(T ≥ 1)` (Section 2.1 / Section 2.3, line 337):
    `exactTripleProb_zero_eq_one_sub_prob_pos`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Function

namespace Papers.arxiv_2302_09643

/-! ### Joint Intersection Probability of `k` Exact Triple Events -/

section JointTriples

private def chooseInTriple {n : ℕ} (T : Finset (Fin n)) (hT : T.card = 3) : Fin n :=
  Classical.choose (Finset.card_pos.mp (by rw [hT]; omega))

private theorem chooseInTriple_mem {n : ℕ} (T : Finset (Fin n)) (hT : T.card = 3) :
    chooseInTriple T hT ∈ T :=
  Classical.choose_spec (Finset.card_pos.mp (by rw [hT]; omega))

/-- If `k` distinct subsets of `Fin n` are not pairwise disjoint, then the intersection of their
exact subset-match events is empty. -/
theorem iInter_exactSubsetMatchEvent_three_eq_empty {n d k : ℕ}
    {S : Fin k → Finset (Fin n)} (hinj : Function.Injective S)
    (hndisj : ¬ Pairwise (Disjoint on S)) :
    (⋂ m : Fin k, exactSubsetMatchEvent (κ := Fin d) (S m)) = ∅ := by
  ext f
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hf
  apply hndisj
  intro m₁ m₂ hne
  exact disjoint_of_mem_exactSubsetMatchEvent (hinj.ne hne) (hf m₁) (hf m₂)

private theorem card_biUnion_pairwiseDisjoint_three {n k : ℕ}
    {S : Fin k → Finset (Fin n)} (hcard : ∀ m, (S m).card = 3)
    (hdisj : Pairwise (Disjoint on S)) :
    (Finset.univ.biUnion S).card = 3 * k := by
  rw [Finset.card_biUnion (fun m₁ _ m₂ _ hne ↦ hdisj hne)]
  simp [hcard, mul_comm]

private theorem exists_unique_block_of_mem_biUnion {n k : ℕ}
    {S : Fin k → Finset (Fin n)} (hdisj : Pairwise (Disjoint on S))
    {i : Fin n} (hi : i ∈ Finset.univ.biUnion S) :
    ∃! m : Fin k, i ∈ S m := by
  obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hi
  refine ⟨m, hm, fun m' hm' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hne) hm' hm

private def jointTripleToFun {n d k : ℕ}
    {S : Fin k → Finset (Fin n)} (hcard : ∀ m, (S m).card = 3)
    (hdisj : Pairwise (Disjoint on S))
    (f : Fin n → Fin d) (hf : f ∈ ⋂ m : Fin k, exactSubsetMatchEvent (S m)) :
    Σ b : Fin k ↪ Fin d,
      ({i : Fin n // i ∉ Finset.univ.biUnion S} →
        {y : Fin d // y ∉ Finset.univ.image b}) :=
  have hb_spec : ∀ m : Fin k, ∀ i : Fin n,
      f i = f (chooseInTriple (S m) (hcard m)) ↔ i ∈ S m := by
    intro m
    obtain ⟨b₀, hb₀⟩ := mem_exactSubsetMatchEvent_iff.mp (Set.mem_iInter.mp hf m)
    have hfm : f (chooseInTriple (S m) (hcard m)) = b₀ :=
      (hb₀ _).mpr (chooseInTriple_mem (S m) (hcard m))
    intro i
    rw [hfm]
    exact hb₀ i
  have hb_inj : Function.Injective (fun m : Fin k ↦ f (chooseInTriple (S m) (hcard m))) := by
    intro m₁ m₂ hEq
    by_contra hne
    have hmem : chooseInTriple (S m₁) (hcard m₁) ∈ S m₂ := (hb_spec m₂ _).mp hEq
    exact Finset.disjoint_left.mp (hdisj hne) (chooseInTriple_mem (S m₁) (hcard m₁)) hmem
  let b : Fin k ↪ Fin d := ⟨fun m ↦ f (chooseInTriple (S m) (hcard m)), hb_inj⟩
  ⟨b, fun x ↦ ⟨f x.1, by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, b]
    intro m hEq
    apply x.2
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, (hb_spec m x.1).mp hEq.symm⟩⟩⟩

private def jointTripleInvFun {n d k : ℕ}
    {S : Fin k → Finset (Fin n)} (hdisj : Pairwise (Disjoint on S))
    (b : Fin k ↪ Fin d)
    (g : {i : Fin n // i ∉ Finset.univ.biUnion S} → {y : Fin d // y ∉ Finset.univ.image b}) :
    {f : Fin n → Fin d // f ∈ ⋂ m : Fin k, exactSubsetMatchEvent (S m)} :=
  ⟨fun i ↦
    if hi : i ∈ Finset.univ.biUnion S then
      b (Classical.choose (exists_unique_block_of_mem_biUnion hdisj hi).exists)
    else
      (g ⟨i, hi⟩).1, by
    rw [Set.mem_iInter]
    intro m
    rw [mem_exactSubsetMatchEvent_iff]
    refine ⟨b m, fun i ↦ ?_⟩
    by_cases hi : i ∈ Finset.univ.biUnion S
    · simp only [hi, ↓reduceDIte]
      have hm₀ : i ∈ S (Classical.choose (exists_unique_block_of_mem_biUnion hdisj hi).exists) :=
        Classical.choose_spec (exists_unique_block_of_mem_biUnion hdisj hi).exists
      rw [b.injective.eq_iff]
      constructor
      · rintro rfl; exact hm₀
      · intro him
        exact (exists_unique_block_of_mem_biUnion hdisj hi).unique hm₀ him
    · simp only [hi, ↓reduceDIte]
      have hnot : i ∉ S m := fun him ↦
        hi (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, him⟩)
      have hne : (g ⟨i, hi⟩).1 ≠ b m := by
        intro hEq
        apply (g ⟨i, hi⟩).2
        exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hEq.symm⟩
      exact ⟨fun hEq ↦ absurd hEq hne, fun him ↦ absurd him hnot⟩⟩

private def jointTripleFiberEquiv {n d k : ℕ}
    {S : Fin k → Finset (Fin n)} (hcard : ∀ m, (S m).card = 3)
    (hdisj : Pairwise (Disjoint on S)) :
    {f : Fin n → Fin d // f ∈ ⋂ m : Fin k, exactSubsetMatchEvent (S m)} ≃
      Σ b : Fin k ↪ Fin d,
        ({i : Fin n // i ∉ Finset.univ.biUnion S} →
          {y : Fin d // y ∉ Finset.univ.image b}) where
  toFun := fun ⟨f, hf⟩ ↦ jointTripleToFun hcard hdisj f hf
  invFun := fun ⟨b, g⟩ ↦ jointTripleInvFun hdisj b g
  left_inv := fun ⟨f, hf⟩ ↦ by
    apply Subtype.ext
    funext i
    dsimp only [jointTripleToFun, jointTripleInvFun]
    by_cases hi : i ∈ Finset.univ.biUnion S
    · rw [dite_eq_left hi]
      set m₀ := Classical.choose (exists_unique_block_of_mem_biUnion hdisj hi).exists
      have hm₀ : i ∈ S m₀ :=
        Classical.choose_spec (exists_unique_block_of_mem_biUnion hdisj hi).exists
      obtain ⟨b₀, hb₀⟩ := mem_exactSubsetMatchEvent_iff.mp (Set.mem_iInter.mp hf m₀)
      have h1 : f i = b₀ := (hb₀ i).mpr hm₀
      have h2 : f (chooseInTriple (S m₀) (hcard m₀)) = b₀ :=
        (hb₀ _).mpr (chooseInTriple_mem (S m₀) (hcard m₀))
      exact h2.trans h1.symm
    · rw [dite_eq_right hi]
  right_inv := fun ⟨b, g⟩ ↦ by
    have hb_eq : (jointTripleToFun hcard hdisj
        (jointTripleInvFun hdisj b g).1 (jointTripleInvFun hdisj b g).2).1 = b := by
      refine Function.Embedding.ext fun m ↦ ?_
      have hi : chooseInTriple (S m) (hcard m) ∈ Finset.univ.biUnion S :=
        Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, chooseInTriple_mem (S m) (hcard m)⟩
      change (jointTripleInvFun hdisj b g).1 (chooseInTriple (S m) (hcard m)) = b m
      dsimp only [jointTripleInvFun]
      rw [dite_eq_left hi]
      congr 1
      exact (exists_unique_block_of_mem_biUnion hdisj hi).unique
        (Classical.choose_spec (exists_unique_block_of_mem_biUnion hdisj hi).exists)
        (chooseInTriple_mem (S m) (hcard m))
    dsimp only
    refine Sigma.ext hb_eq ?_
    refine Function.hfunext rfl fun x₁ x₂ hx ↦ ?_
    cases hx
    rw [Subtype.heq_iff_coe_eq (fun y ↦ by rw [hb_eq])]
    change (jointTripleInvFun hdisj b g).1 x₁.1 = (g x₁).1
    dsimp only [jointTripleInvFun]
    rw [dite_eq_right x₁.2]

/-- For `k` pairwise disjoint 3-element subsets of `Fin n`, the probability that every subset is
an exact triple birthday in `Fin n → Fin d` equals `P_{d, k} (d - k)^{n - 3k} / d^n`. -/
theorem prob_iInter_exactSubsetMatchEvent_three_of_pairwise_disjoint {n d k : ℕ}
    {S : Fin k → Finset (Fin n)}
    (hcard : ∀ m, (S m).card = 3) (hdisj : Pairwise (Disjoint on S)) :
    (uniformOn (Set.univ : Set (Fin n → Fin d))).real
        (⋂ m : Fin k, exactSubsetMatchEvent (S m)) =
      (d.descFactorial k : ℝ) * ((d - k : ℕ) : ℝ) ^ (n - 3 * k) / (d : ℝ) ^ n := by
  classical
  set E : Finset (Fin n → Fin d) :=
    Finset.univ.filter (fun f ↦ f ∈ ⋂ m : Fin k, exactSubsetMatchEvent (S m))
  have hE : (⋂ m : Fin k, exactSubsetMatchEvent (S m)) = (E : Set (Fin n → Fin d)) := by
    ext f; simp [E]
  rw [hE, Finset.uniformOn_univ_real_finset]
  have hcardE : E.card = d.descFactorial k * (d - k) ^ (n - 3 * k) := by
    have hcoe : E.card =
        Fintype.card {f : Fin n → Fin d // f ∈ ⋂ m : Fin k, exactSubsetMatchEvent (S m)} := by
      rw [Fintype.card_subtype]
    rw [hcoe, Fintype.card_congr (jointTripleFiberEquiv hcard hdisj), Fintype.card_sigma]
    have hfiber : ∀ b : Fin k ↪ Fin d,
        Fintype.card ({i : Fin n // i ∉ Finset.univ.biUnion S} →
          {y : Fin d // y ∉ Finset.univ.image b}) = (d - k) ^ (n - 3 * k) := by
      intro b
      rw [Fintype.card_fun]
      have hdom : Fintype.card {i : Fin n // i ∉ Finset.univ.biUnion S} = n - 3 * k := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe,
          card_biUnion_pairwiseDisjoint_three hcard hdisj, Fintype.card_fin]
      have hcod : Fintype.card {y : Fin d // y ∉ Finset.univ.image b} = d - k := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe,
          Finset.card_image_of_injective _ b.injective, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fin]
      rw [hdom, hcod]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, smul_eq_mul]
  rw [hcardE, Nat.cast_mul, Nat.cast_pow, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow]

/-- Exact probability dichotomy for the intersection of `k` distinct exact triple-birthday events:
`P_{d, k} (d - k)^{n - 3k} / d^n` if the `k` triples are pairwise disjoint, and `0` (with empty
intersection) otherwise. -/
theorem prob_iInter_exactSubsetMatchEvent_three {n d k : ℕ}
    {S : Fin k → Finset (Fin n)} (hinj : Function.Injective S)
    (hcard : ∀ m, (S m).card = 3) :
    (Pairwise (Disjoint on S) →
      (uniformOn (Set.univ : Set (Fin n → Fin d))).real
          (⋂ m : Fin k, exactSubsetMatchEvent (S m)) =
        (d.descFactorial k : ℝ) * ((d - k : ℕ) : ℝ) ^ (n - 3 * k) / (d : ℝ) ^ n) ∧
    (¬ Pairwise (Disjoint on S) →
      (⋂ m : Fin k, exactSubsetMatchEvent (κ := Fin d) (S m)) = ∅) :=
  ⟨fun hdisj ↦ prob_iInter_exactSubsetMatchEvent_three_of_pairwise_disjoint hcard hdisj,
   fun hndisj ↦ iInter_exactSubsetMatchEvent_three_eq_empty hinj hndisj⟩

end JointTriples

/-! ### Enumeration of Pairwise Disjoint Triples and `q_k(n, d)` -/

section Enumeration

private def orderedDisjointTriples (n k : ℕ) : Finset (Fin k → Finset (Fin n)) :=
  Finset.univ.filter (fun S : Fin k → Finset (Fin n) ↦
    (∀ m, (S m).card = 3) ∧ ∀ m₁ m₂ : Fin k, m₁ ≠ m₂ → Disjoint (S m₁) (S m₂))

private theorem mem_orderedDisjointTriples_iff {n k : ℕ} {S : Fin k → Finset (Fin n)} :
    S ∈ orderedDisjointTriples n k ↔
      (∀ m, (S m).card = 3) ∧ Pairwise (Disjoint on S) := by
  simp [orderedDisjointTriples, Pairwise, Function.onFun]

private def unorderedDisjointTriples (n k : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter (fun 𝒜 : Finset (Finset (Fin n)) ↦
    𝒜.card = k ∧ (∀ S ∈ 𝒜, S.card = 3) ∧
      ∀ S₁ ∈ 𝒜, ∀ S₂ ∈ 𝒜, S₁ ≠ S₂ → Disjoint S₁ S₂)

private theorem mem_unorderedDisjointTriples_iff {n k : ℕ} {𝒜 : Finset (Finset (Fin n))} :
    𝒜 ∈ unorderedDisjointTriples n k ↔
      𝒜.card = k ∧ (∀ S ∈ 𝒜, S.card = 3) ∧
        (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id := by
  simp [unorderedDisjointTriples, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun]

private theorem pairwise_disjoint_snoc_iff {n k : ℕ}
    (S : Fin k → Finset (Fin n)) (T : Finset (Fin n)) :
    Pairwise (Disjoint on Fin.snoc S T) ↔
      Pairwise (Disjoint on S) ∧ ∀ m : Fin k, Disjoint (S m) T := by
  constructor
  · intro h
    refine ⟨fun m₁ m₂ hne ↦ ?_, fun m ↦ ?_⟩
    · have h1 := h ((Fin.castSucc_injective k).ne hne)
      simpa [Function.onFun, Fin.snoc_castSucc] using h1
    · have h1 := h (Fin.castSucc_ne_last m)
      simpa [Function.onFun, Fin.snoc_castSucc, Fin.snoc_last] using h1
  · rintro ⟨hS, hT⟩ i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
    · exact absurd rfl hij
    · simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
      exact (hT j').symm
    · simp only [Function.onFun, Fin.snoc_castSucc, Fin.snoc_last]
      exact hT i'
    · simp only [Function.onFun, Fin.snoc_castSucc]
      exact hS (fun hEq ↦ hij (congrArg Fin.castSucc hEq))

private theorem card_orderedDisjointTriples (n k : ℕ) :
    (orderedDisjointTriples n k).card = ∏ j ∈ Finset.range k, (n - 3 * j).choose 3 := by
  induction k with
  | zero =>
    have huniq : orderedDisjointTriples n 0 = Finset.univ := by
      ext S
      rw [mem_orderedDisjointTriples_iff]
      simp only [Finset.mem_univ, iff_true]
      exact ⟨fun m ↦ Fin.elim0 m, fun m ↦ Fin.elim0 m⟩
    rw [huniq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
      Finset.range_zero, Finset.prod_empty]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    let step : (Fin k → Finset (Fin n)) → Finset (Finset (Fin n)) :=
      fun S ↦ (Finset.univ \ Finset.univ.biUnion S).powersetCard 3
    have hcard_step : ∀ S ∈ orderedDisjointTriples n k,
        (step S).card = (n - 3 * k).choose 3 := by
      intro S hS
      obtain ⟨hcard, hdisj⟩ := mem_orderedDisjointTriples_iff.mp hS
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin,
        card_biUnion_pairwiseDisjoint_three hcard hdisj]
    have hbij : (orderedDisjointTriples n (k + 1)).card =
        ((orderedDisjointTriples n k).sigma step).card := by
      refine Finset.card_bij
        (fun S _ ↦ ⟨Fin.init S, S (Fin.last k)⟩)
        (fun S hS ↦ ?_)
        (fun S₁ _ S₂ _ hEq ↦ ?_)
        (fun ⟨S', T⟩ hmem ↦ ?_)
      · obtain ⟨hcard, hdisj⟩ := mem_orderedDisjointTriples_iff.mp hS
        have hsnoc : Fin.snoc (Fin.init S) (S (Fin.last k)) = S := Fin.snoc_init_self S
        rw [← hsnoc] at hdisj
        obtain ⟨hdisj', hT⟩ := (pairwise_disjoint_snoc_iff _ _).mp hdisj
        rw [Finset.mem_sigma]
        refine ⟨mem_orderedDisjointTriples_iff.mpr ⟨fun m ↦ hcard m.castSucc, hdisj'⟩, ?_⟩
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hmem ↦ ?_⟩,
          hcard (Fin.last k)⟩
        obtain ⟨m, _, hxm⟩ := Finset.mem_biUnion.mp hmem
        exact Finset.disjoint_left.mp (hT m) hxm hx
      · have h1 : Fin.init S₁ = Fin.init S₂ := congrArg Sigma.fst hEq
        have h2 : S₁ (Fin.last k) = S₂ (Fin.last k) := by
          have := congrArg Sigma.snd hEq
          simpa using this
        rw [← Fin.snoc_init_self S₁, ← Fin.snoc_init_self S₂, h1, h2]
      · obtain ⟨hS', hT⟩ := Finset.mem_sigma.mp hmem
        obtain ⟨hcard', hdisj'⟩ := mem_orderedDisjointTriples_iff.mp hS'
        obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
        refine ⟨Fin.snoc S' T, mem_orderedDisjointTriples_iff.mpr ⟨?_, ?_⟩, ?_⟩
        · intro m
          refine Fin.lastCases ?_ (fun m' ↦ ?_) m
          · simp [hTcard]
          · simp [hcard' m']
        · refine (pairwise_disjoint_snoc_iff S' T).mpr ⟨hdisj', fun m ↦ ?_⟩
          rw [Finset.disjoint_left]
          intro x hxm hxT
          have hxnot := (Finset.mem_sdiff.mp (hTsub hxT)).2
          exact hxnot (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hxm⟩)
        · ext1 <;> simp
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hcard_step, Finset.sum_const, smul_eq_mul]

private theorem orderedDisjointTriples_inj {n k : ℕ} {S : Fin k → Finset (Fin n)}
    (hS : S ∈ orderedDisjointTriples n k) : Function.Injective S := by
  obtain ⟨hcard, hdisj⟩ := mem_orderedDisjointTriples_iff.mp hS
  intro m₁ m₂ hEq
  by_contra hne
  have hd : Disjoint (S m₁) (S m₂) := hdisj hne
  rw [hEq] at hd
  exact Finset.disjoint_left.mp hd
    (chooseInTriple_mem (S m₂) (hcard m₂)) (chooseInTriple_mem (S m₂) (hcard m₂))

/-- The number of `k`-element families of pairwise disjoint 3-element subsets of `Fin n` is
`(1 / k!) * ∏ j ∈ Finset.range k, (n - 3 * j).choose 3`. -/
theorem card_pairwiseDisjoint_triples {n k : ℕ} :
    ((Finset.univ.filter (fun 𝒜 : Finset (Finset (Fin n)) ↦
        𝒜.card = k ∧ (∀ S ∈ 𝒜, S.card = 3) ∧
          ∀ S₁ ∈ 𝒜, ∀ S₂ ∈ 𝒜, S₁ ≠ S₂ → Disjoint S₁ S₂)).card : ℝ) =
      (1 / (k.factorial : ℝ)) * ∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ) := by
  change ((unorderedDisjointTriples n k).card : ℝ) = _
  have hmaps : ∀ S ∈ orderedDisjointTriples n k,
      Finset.univ.image S ∈ unorderedDisjointTriples n k := by
    intro S hS
    have hinj := orderedDisjointTriples_inj hS
    obtain ⟨hcard, hdisj⟩ := mem_orderedDisjointTriples_iff.mp hS
    refine mem_unorderedDisjointTriples_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro T hT
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hT
      exact hcard m
    · intro T₁ hT₁ T₂ hT₂ hne
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hT₁
      obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp hT₂
      exact hdisj (fun hEq ↦ hne (congrArg S hEq))
  have hfiber : ∀ 𝒜 ∈ unorderedDisjointTriples n k,
      ((orderedDisjointTriples n k).filter
        (fun S ↦ Finset.univ.image S = 𝒜)).card = k.factorial := by
    intro 𝒜 h𝒜
    obtain ⟨h𝒜card, h𝒜3, h𝒜disj⟩ := mem_unorderedDisjointTriples_iff.mp h𝒜
    let e : (Fin k ≃ ↥𝒜) ≃
        {S // S ∈ (orderedDisjointTriples n k).filter (fun S ↦ Finset.univ.image S = 𝒜)} :=
      { toFun := fun σ ↦
          ⟨fun m ↦ (σ m).1, Finset.mem_filter.mpr
            ⟨mem_orderedDisjointTriples_iff.mpr ⟨fun m ↦ h𝒜3 (σ m).1 (σ m).2,
              fun m₁ m₂ hne ↦ h𝒜disj (σ m₁).2 (σ m₂).2
                (fun hEq ↦ hne (σ.injective (Subtype.ext hEq)))⟩, by
              ext T
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ (σ m).2,
                fun hT ↦ ⟨σ.symm ⟨T, hT⟩, by simp⟩⟩⟩⟩
        invFun := fun ⟨S, hS⟩ ↦
          have h1 := Finset.mem_filter.mp hS
          Equiv.ofBijective
            (fun m ↦ ⟨S m, h1.2 ▸ Finset.mem_image_of_mem S (Finset.mem_univ m)⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun m₁ m₂ hEq ↦
                orderedDisjointTriples_inj h1.1 (congrArg Subtype.val hEq),
               by simp [Fintype.card_coe, h𝒜card]⟩)
        left_inv := fun _ ↦ by ext m; rfl
        right_inv := fun _ ↦ by ext m; rfl }
    have hcoe_card : Fintype.card ↥𝒜 = Fintype.card (Fin k) := by
      simp [Fintype.card_coe, h𝒜card]
    rw [← Fintype.card_coe, ← Fintype.card_congr e,
      Fintype.card_equiv (Fintype.equivOfCardEq hcoe_card.symm), Fintype.card_fin]
  have htotal : (orderedDisjointTriples n k).card =
      (unorderedDisjointTriples n k).card * k.factorial := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
      Finset.sum_const, smul_eq_mul]
  have hcast : ((orderedDisjointTriples n k).card : ℝ) =
      ((unorderedDisjointTriples n k).card : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast htotal
  rw [card_orderedDisjointTriples, Nat.cast_prod] at hcast
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  calc
    ((unorderedDisjointTriples n k).card : ℝ)
      = (((unorderedDisjointTriples n k).card : ℝ) * (k.factorial : ℝ)) / (k.factorial : ℝ) := by
        field_simp [hkf]
    _ = (∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ)) / (k.factorial : ℝ) := by
        rw [← hcast]
    _ = (1 / (k.factorial : ℝ)) * ∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ) := by
        ring

/-- The sum of joint probabilities over all `k`-element families of 3-element subsets of `Fin n`
equals the `k`-th inclusion–exclusion term `tripleIncExcTerm n d k`. -/
theorem sum_prob_iInter_exactSubsetMatchEvent_three {n d k : ℕ} :
    ∑ 𝒜 ∈ Finset.univ.filter (fun 𝒜 : Finset (Finset (Fin n)) ↦
        𝒜.card = k ∧ ∀ S ∈ 𝒜, S.card = 3),
      (uniformOn (Set.univ : Set (Fin n → Fin d))).real
        (⋂ S ∈ 𝒜, exactSubsetMatchEvent S) =
      tripleIncExcTerm n d k := by
  classical
  let allFamilies : Finset (Finset (Finset (Fin n))) :=
    Finset.univ.filter (fun 𝒜 : Finset (Finset (Fin n)) ↦ 𝒜.card = k ∧ ∀ S ∈ 𝒜, S.card = 3)
  have hsplit :
      ∑ 𝒜 ∈ allFamilies,
        (uniformOn (Set.univ : Set (Fin n → Fin d))).real
          (⋂ S ∈ 𝒜, exactSubsetMatchEvent S) =
      ∑ 𝒜 ∈ allFamilies.filter
          (fun 𝒜 : Finset (Finset (Fin n)) ↦ (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id),
        (uniformOn (Set.univ : Set (Fin n → Fin d))).real
          (⋂ S ∈ 𝒜, exactSubsetMatchEvent S) := by
    symm
    refine Finset.sum_filter_of_ne fun 𝒜 h𝒜 hnonzero ↦ ?_
    obtain ⟨h𝒜card, _⟩ := (Finset.mem_filter.mp h𝒜).2
    by_contra hndisj
    apply hnonzero
    have hcoe_card : Fintype.card ↥𝒜 = k := by rw [Fintype.card_coe, h𝒜card]
    let e : Fin k ≃ ↥𝒜 := (Fintype.equivFinOfCardEq hcoe_card).symm
    let S : Fin k → Finset (Fin n) := fun m ↦ (e m).1
    have hinjS : Function.Injective S := fun m₁ m₂ hEq ↦ e.injective (Subtype.ext hEq)
    have hndisjS : ¬ Pairwise (Disjoint on S) := by
      intro hdisjS
      apply hndisj
      intro T₁ hT₁ T₂ hT₂ hne
      have h1 : Disjoint (S (e.symm ⟨T₁, hT₁⟩)) (S (e.symm ⟨T₂, hT₂⟩)) :=
        hdisjS (fun hEq ↦ hne (congrArg Subtype.val
          (e.symm.injective (a₁ := ⟨T₁, hT₁⟩) (a₂ := ⟨T₂, hT₂⟩) hEq)))
      simpa only [S, e.apply_symm_apply, Function.onFun, id_eq] using h1
    have hinter_eq : (⋂ T ∈ 𝒜, exactSubsetMatchEvent (κ := Fin d) T) =
        ⋂ m : Fin k, exactSubsetMatchEvent (κ := Fin d) (S m) := by
      ext f
      simp only [Set.mem_iInter, S]
      exact ⟨fun h m ↦ h (e m).1 (e m).2, fun h T hT ↦ by simpa using h (e.symm ⟨T, hT⟩)⟩
    rw [hinter_eq, iInter_exactSubsetMatchEvent_three_eq_empty hinjS hndisjS]
    simp
  have hfilt_eq :
      allFamilies.filter
          (fun 𝒜 : Finset (Finset (Fin n)) ↦ (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) =
        unorderedDisjointTriples n k := by
    ext 𝒜
    rw [mem_unorderedDisjointTriples_iff]
    simp only [allFamilies, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hconst : ∀ 𝒜 ∈ unorderedDisjointTriples n k,
      (uniformOn (Set.univ : Set (Fin n → Fin d))).real
        (⋂ S ∈ 𝒜, exactSubsetMatchEvent S) =
      (d.descFactorial k : ℝ) * ((d - k : ℕ) : ℝ) ^ (n - 3 * k) / (d : ℝ) ^ n := by
    intro 𝒜 h𝒜
    obtain ⟨h𝒜card, h𝒜3, h𝒜disj⟩ := mem_unorderedDisjointTriples_iff.mp h𝒜
    have hcoe_card : Fintype.card ↥𝒜 = k := by rw [Fintype.card_coe, h𝒜card]
    let e : Fin k ≃ ↥𝒜 := (Fintype.equivFinOfCardEq hcoe_card).symm
    let S : Fin k → Finset (Fin n) := fun m ↦ (e m).1
    have hcardS : ∀ m, (S m).card = 3 := fun m ↦ h𝒜3 (e m).1 (e m).2
    have hdisjS : Pairwise (Disjoint on S) := fun m₁ m₂ hne ↦
      h𝒜disj (e m₁).2 (e m₂).2 (fun hEq ↦ hne (e.injective (Subtype.ext hEq)))
    have hinter_eq : (⋂ T ∈ 𝒜, exactSubsetMatchEvent (κ := Fin d) T) =
        ⋂ m : Fin k, exactSubsetMatchEvent (κ := Fin d) (S m) := by
      ext f
      simp only [Set.mem_iInter, S]
      exact ⟨fun h m ↦ h (e m).1 (e m).2, fun h T hT ↦ by simpa using h (e.symm ⟨T, hT⟩)⟩
    rw [hinter_eq]
    exact prob_iInter_exactSubsetMatchEvent_three_of_pairwise_disjoint hcardS hdisjS
  rw [hsplit, hfilt_eq, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_unord : ((unorderedDisjointTriples n k).card : ℝ) =
      (1 / (k.factorial : ℝ)) * ∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ) :=
    card_pairwiseDisjoint_triples (n := n) (k := k)
  rw [hcard_unord, tripleIncExcTerm_def]

end Enumeration

/-! ### Inclusion–Exclusion and Bonferroni Bounds for `ℙ(T ≥ 1)` -/

section Bonferroni

/-- A birthday assignment `f : Fin n → Fin d` has at least one exact triple birthday (`T(f) ≥ 1`)
if and only if `f` lies in the union of `exactSubsetMatchEvent S` over all 3-element subsets `S`. -/
theorem one_le_exactMatchCount_three_iff_mem_biUnion {n d : ℕ} (f : Fin n → Fin d) :
    1 ≤ exactMatchCount 3 f ↔
      f ∈ ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 3),
        exactSubsetMatchEvent S := by
  have hsum := exactMatchCount_cast_eq_sum_subsetIndicator (by omega : 1 ≤ 3) f
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro h1
    have hpos : (0 : ℝ) < (exactMatchCount 3 f : ℝ) := by exact_mod_cast h1
    rw [hsum] at hpos
    by_contra hnone
    push Not at hnone
    have hzero :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 3),
          Set.indicator (exactSubsetMatchEvent S) (fun _ ↦ (1 : ℝ)) f = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      exact Set.indicator_of_notMem (hnone S hS) _
    linarith
  · rintro ⟨S₀, hS₀, hfS₀⟩
    have hle :
        Set.indicator (exactSubsetMatchEvent S₀) (fun _ ↦ (1 : ℝ)) f ≤
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 3),
            Set.indicator (exactSubsetMatchEvent S) (fun _ ↦ (1 : ℝ)) f :=
      Finset.single_le_sum
        (fun S _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) f) hS₀
    rw [← hsum, Set.indicator_of_mem hfS₀] at hle
    exact_mod_cast hle

private theorem powersetCard_tripleSubsets_eq (n k : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 3)).powersetCard k =
      Finset.univ.filter (fun 𝒜 : Finset (Finset (Fin n)) ↦
        𝒜.card = k ∧ ∀ S ∈ 𝒜, S.card = 3) := by
  ext 𝒜
  simp only [Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  tauto

private theorem bonferroni_triple_sandwich {n d : ℕ} (hd : 0 < d) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k ≤
      (uniformOn (Set.univ : Set (Fin n → Fin d))).real {f | 1 ≤ exactMatchCount 3 f}) ∧
    ((uniformOn (Set.univ : Set (Fin n → Fin d))).real {f | 1 ≤ exactMatchCount 3 f} ≤
      ∑ k ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let triples : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 3)
  let P : Measure (Fin n → Fin d) := uniformOn Set.univ
  have hmeas : ∀ S ∈ triples, MeasurableSet (exactSubsetMatchEvent (κ := Fin d) S) :=
    fun S _ ↦ (Set.toFinite _).measurableSet
  have hevent : {f : Fin n → Fin d | 1 ≤ exactMatchCount 3 f} =
      ⋃ S ∈ triples, exactSubsetMatchEvent S := by
    ext f; exact one_le_exactMatchCount_three_iff_mem_biUnion f
  rw [hevent]
  have hlow := ProbabilityTheory.bonferroni_union_lower (P := P) triples hmeas m
  have hupp := ProbabilityTheory.bonferroni_union_upper (P := P) triples hmeas m
  have hterm : ∀ k : ℕ,
      ∑ t ∈ triples.powersetCard k, P.real (⋂ S ∈ t, exactSubsetMatchEvent S) =
        tripleIncExcTerm n d k := by
    intro k
    rw [powersetCard_tripleSubsets_eq]
    exact sum_prob_iInter_exactSubsetMatchEvent_three
  simp_rw [hterm] at hlow hupp
  exact ⟨hlow, hupp⟩

private theorem sum_alt_tripleIncExcTerm_eq_Icc_div_three {n d N : ℕ}
    (hN : (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 3)).card ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k =
      ∑ k ∈ Finset.Icc 1 (n / 3), (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k := by
  let triples : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 3)
  have hvanish : ∀ k : ℕ, n / 3 < k → tripleIncExcTerm n d k = 0 := by
    intro k hk
    have hj_lt : n - 3 * (k - 1) < 3 := by omega
    rw [tripleIncExcTerm_def]
    have hprod : ∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ) = 0 := by
      refine Finset.prod_eq_zero (i := k - 1) (Finset.mem_range.mpr (by omega)) ?_
      rw [Nat.choose_eq_zero_of_lt hj_lt, Nat.cast_zero]
    rw [hprod]
    simp
  let M : ℕ := max N (n / 3)
  have h1 :
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k =
        ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun k hkM hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkM).1
    rw [Finset.mem_Icc] at hk
    push Not at hk
    have hgt : triples.card < k := lt_of_le_of_lt hN (hk hk1)
    have hpow0 : triples.powersetCard k = ∅ := Finset.powersetCard_eq_empty.mpr hgt
    have hq0 := sum_prob_iInter_exactSubsetMatchEvent_three (n := n) (d := d) (k := k)
    rw [← powersetCard_tripleSubsets_eq, hpow0, Finset.sum_empty] at hq0
    rw [← hq0, mul_zero]
  have h2 :
      ∑ k ∈ Finset.Icc 1 (n / 3), (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k =
        ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun k hkM hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkM).1
    rw [Finset.mem_Icc] at hk
    push Not at hk
    rw [hvanish k (hk hk1), mul_zero]
  exact h1.trans h2.symm

/-- Exact expectation of the number of exact triple birthdays among `n` people with `d` equally
likely birthdays: `𝔼[T] = q_1(n, d)`. -/
theorem integral_exactMatchCount_three {n d : ℕ} :
    ∫ f : Fin n → Fin d, (exactMatchCount 3 f : ℝ) ∂(uniformOn Set.univ) =
      tripleIncExcTerm n d 1 := by
  classical
  let triples : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 3)
  have hsum : (fun f : Fin n → Fin d ↦ (exactMatchCount 3 f : ℝ)) =
      fun f ↦ ∑ S ∈ triples, Set.indicator (exactSubsetMatchEvent S) (fun _ ↦ (1 : ℝ)) f := by
    ext f
    exact exactMatchCount_cast_eq_sum_subsetIndicator (by decide : 1 ≤ 3) f
  rw [hsum, TauCeti.Probability.integral_uniformOn_univ, Finset.sum_comm, Finset.smul_sum]
  have hind : ∀ S ∈ triples,
      (Fintype.card (Fin n → Fin d) : ℝ)⁻¹ •
          ∑ f : Fin n → Fin d, Set.indicator (exactSubsetMatchEvent S) (fun _ ↦ (1 : ℝ)) f =
      (uniformOn (Set.univ : Set (Fin n → Fin d))).real (exactSubsetMatchEvent S) := by
    intro S _
    set E : Finset (Fin n → Fin d) :=
      Finset.univ.filter (fun f ↦ f ∈ exactSubsetMatchEvent S)
    have hE : exactSubsetMatchEvent (κ := Fin d) S = (E : Set (Fin n → Fin d)) := by
      ext f; simp [E]
    have hsumE :
        ∑ f : Fin n → Fin d, Set.indicator (exactSubsetMatchEvent S) (fun _ ↦ (1 : ℝ)) f =
          (E.card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : f ∈ exactSubsetMatchEvent S <;> simp [hf]
    rw [hsumE, hE, Finset.uniformOn_univ_real_finset, smul_eq_mul, div_eq_inv_mul]
  rw [Finset.sum_congr rfl hind]
  have hbij :
      ∑ S ∈ triples,
          (uniformOn (Set.univ : Set (Fin n → Fin d))).real (exactSubsetMatchEvent S) =
        ∑ 𝒜 ∈ Finset.univ.filter (fun 𝒜 : Finset (Finset (Fin n)) ↦
            𝒜.card = 1 ∧ ∀ S ∈ 𝒜, S.card = 3),
          (uniformOn (Set.univ : Set (Fin n → Fin d))).real
            (⋂ S ∈ 𝒜, exactSubsetMatchEvent S) := by
    refine Finset.sum_bij (fun S _ ↦ ({S} : Finset (Finset (Fin n)))) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_singleton,
        Finset.mem_singleton, forall_eq]
      exact (Finset.mem_filter.mp hS).2
    · intro S₁ _ S₂ _ hEq
      exact Finset.singleton_injective hEq
    · intro 𝒜 h𝒜
      obtain ⟨hcard, h3⟩ := (Finset.mem_filter.mp h𝒜).2
      obtain ⟨S, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, h3 S (Finset.mem_singleton_self S)⟩, rfl⟩
    · intro S _
      simp
  rw [hbij]
  exact sum_prob_iInter_exactSubsetMatchEvent_three

/-- **Exact alternating inclusion–exclusion formula** for the probability `ℙ(T ≥ 1)` of at least
one exact triple birthday among `n` people with `d` equally likely birthdays. -/
theorem prob_pos_exactMatchCount_three_eq_alternating_sum {n d : ℕ} (hd : 0 < d) :
    (uniformOn (Set.univ : Set (Fin n → Fin d))).real {f | 1 ≤ exactMatchCount 3 f} =
      ∑ k ∈ Finset.Icc 1 (n / 3), (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k := by
  let c : ℕ := (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 3)).card
  obtain ⟨hlow, hupp⟩ := bonferroni_triple_sandwich (n := n) hd c
  rw [sum_alt_tripleIncExcTerm_eq_Icc_div_three (by omega : c ≤ 2 * c)] at hlow
  rw [sum_alt_tripleIncExcTerm_eq_Icc_div_three (by omega : c ≤ 2 * c + 1)] at hupp
  exact le_antisymm hupp hlow

/-- Complement bridge between `τ_0(n, d) = ℙ(T = 0)` and `ℙ(T ≥ 1)` for `0 < d`. -/
theorem exactTripleProb_zero_eq_one_sub_prob_pos {n d : ℕ} (hd : 0 < d) :
    exactTripleProb n d 0 =
      1 - (uniformOn (Set.univ : Set (Fin n → Fin d))).real {f | 1 ≤ exactMatchCount 3 f} := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [exactTripleProb_def]
  have hcompl : {f : Fin n → Fin d | exactMatchCount 3 f = 0} =
      {f : Fin n → Fin d | 1 ≤ exactMatchCount 3 f}ᶜ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    omega
  rw [hcompl]
  exact probReal_compl_eq_one_sub (Set.toFinite _).measurableSet

/-- **Bonferroni lower bound** `v_m(n, d) ≤ ℙ(T ≥ 1)` for every `m : ℕ`. -/
theorem bonferroniLower_le_prob_pos_exactMatchCount_three {n d : ℕ} (hd : 0 < d) (m : ℕ) :
    bonferroniLower n d m ≤
      (uniformOn (Set.univ : Set (Fin n → Fin d))).real {f | 1 ≤ exactMatchCount 3 f} := by
  rw [bonferroniLower_def]
  exact (bonferroni_triple_sandwich hd m).1

/-- **Bonferroni upper bound** `ℙ(T ≥ 1) ≤ u_m(n, d)` for every `1 ≤ m`. -/
theorem prob_pos_exactMatchCount_three_le_bonferroniUpper {n d : ℕ} (hd : 0 < d)
    {m : ℕ} (hm : 1 ≤ m) :
    (uniformOn (Set.univ : Set (Fin n → Fin d))).real {f | 1 ≤ exactMatchCount 3 f} ≤
      bonferroniUpper n d m := by
  rw [bonferroniUpper_def]
  have h := (bonferroni_triple_sandwich (n := n) hd (m - 1)).2
  have hidx : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  rwa [hidx] at h

/-- First Bonferroni upper bound `u_1(n, d) = q_1(n, d)`. -/
@[simp]
theorem bonferroniUpper_one (n d : ℕ) :
    bonferroniUpper n d 1 = tripleIncExcTerm n d 1 := by
  rw [bonferroniUpper_def]
  simp

private theorem sum_Icc_one_succ (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 (N + 1), f k = (∑ k ∈ Finset.Icc 1 N, f k) + f (N + 1) := by
  have hset : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  ring

/-- Recurrence `v_{m+1}(n, d) = v_m(n, d) + q_{2m+1}(n, d) - q_{2m+2}(n, d)`. -/
theorem bonferroniLower_succ (n d m : ℕ) :
    bonferroniLower n d (m + 1) =
      bonferroniLower n d m + tripleIncExcTerm n d (2 * m + 1) -
        tripleIncExcTerm n d (2 * m + 2) := by
  rw [bonferroniLower_def, bonferroniLower_def, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
    sum_Icc_one_succ, sum_Icc_one_succ]
  have hp1 : (-1 : ℝ) ^ (2 * m + 1 - 1) = 1 := by
    rw [show 2 * m + 1 - 1 = 2 * m by omega, pow_mul]
    norm_num
  have hp2 : (-1 : ℝ) ^ (2 * m + 2 - 1) = -1 := by
    rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega, pow_succ, pow_mul]
    norm_num
  rw [hp1, hp2]
  ring

/-- Recurrence `u_{m+1}(n, d) = u_m(n, d) - q_{2m}(n, d) + q_{2m+1}(n, d)` for `1 ≤ m`. -/
theorem bonferroniUpper_succ {m : ℕ} (hm : 1 ≤ m) (n d : ℕ) :
    bonferroniUpper n d (m + 1) =
      bonferroniUpper n d m - tripleIncExcTerm n d (2 * m) +
        tripleIncExcTerm n d (2 * m + 1) := by
  rw [bonferroniUpper_def, bonferroniUpper_def]
  have hidx : 2 * (m + 1) - 1 = (2 * m - 1) + 1 + 1 := by omega
  rw [hidx, sum_Icc_one_succ, sum_Icc_one_succ]
  have h1 : (2 * m - 1) + 1 = 2 * m := by omega
  rw [h1]
  have hp1 : (-1 : ℝ) ^ (2 * m - 1) = -1 := by
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hp2 : (-1 : ℝ) ^ (2 * m + 1 - 1) = 1 := by
    rw [show 2 * m + 1 - 1 = 2 * m by omega, pow_mul]
    norm_num
  rw [hp1, hp2]
  ring

/-- Monotone step bound `q_{k+1}(n, d) ≤ q_k(n, d)` whenever `C(n - 3k, 3) ≤ (k + 1)(d - k)^2`. -/
theorem tripleIncExcTerm_succ_le {n d k : ℕ}
    (hk : (n - 3 * k).choose 3 ≤ (k + 1) * (d - k) ^ 2) :
    tripleIncExcTerm n d (k + 1) ≤ tripleIncExcTerm n d k := by
  have hnonneg : 0 ≤ tripleIncExcTerm n d k := by
    rw [tripleIncExcTerm_def]
    positivity
  by_cases hd : d < k + 1
  · rw [tripleIncExcTerm_def, Nat.descFactorial_eq_zero_iff_lt.mpr hd]
    simpa using hnonneg
  by_cases hn : n < 3 * (k + 1)
  · have hj_lt : n - 3 * k < 3 := by omega
    rw [tripleIncExcTerm_def]
    have hprod : ∏ j ∈ Finset.range (k + 1), ((n - 3 * j).choose 3 : ℝ) = 0 := by
      refine Finset.prod_eq_zero (i := k) (Finset.mem_range.mpr (Nat.lt_succ_self k)) ?_
      rw [Nat.choose_eq_zero_of_lt hj_lt, Nat.cast_zero]
    rw [hprod]
    simpa using hnonneg
  have hdk : 1 ≤ d - k := by omega
  have hnk : 3 * (k + 1) ≤ n := Nat.le_of_not_gt hn
  have hk_cast : ((n - 3 * k).choose 3 : ℝ) ≤ (k + 1 : ℝ) * ((d - k : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hk
  have hpow_le : ((d - (k + 1) : ℕ) : ℝ) ^ (n - 3 * (k + 1)) ≤
      ((d - k : ℕ) : ℝ) ^ (n - 3 * (k + 1)) := by
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
    exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ k) d
  have hpow_split : ((d - k : ℕ) : ℝ) ^ (n - 3 * k) =
      ((d - k : ℕ) : ℝ) ^ 3 * ((d - k : ℕ) : ℝ) ^ (n - 3 * (k + 1)) := by
    rw [← pow_add, show 3 + (n - 3 * (k + 1)) = n - 3 * k by omega]
  have hdk_ne : ((d - k : ℕ) : ℝ) ≠ 0 := by positivity
  have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [tripleIncExcTerm_def, tripleIncExcTerm_def, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul, hpow_split]
  have hstep :
      (1 / ((k + 1 : ℝ) * (k.factorial : ℝ))) *
          ((∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ)) * ((n - 3 * k).choose 3 : ℝ)) *
          ((((d - k : ℕ) : ℝ) * (d.descFactorial k : ℝ)) *
            ((d - (k + 1) : ℕ) : ℝ) ^ (n - 3 * (k + 1)) / (d : ℝ) ^ n) ≤
        (1 / ((k + 1 : ℝ) * (k.factorial : ℝ))) *
          ((∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ)) *
            ((k + 1 : ℝ) * ((d - k : ℕ) : ℝ) ^ 2)) *
          ((((d - k : ℕ) : ℝ) * (d.descFactorial k : ℝ)) *
            ((d - k : ℕ) : ℝ) ^ (n - 3 * (k + 1)) / (d : ℝ) ^ n) := by
    gcongr
  calc
    (1 / ((k + 1 : ℝ) * (k.factorial : ℝ))) *
        ((∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ)) * ((n - 3 * k).choose 3 : ℝ)) *
        ((((d - k : ℕ) : ℝ) * (d.descFactorial k : ℝ)) *
          ((d - (k + 1) : ℕ) : ℝ) ^ (n - 3 * (k + 1)) / (d : ℝ) ^ n)
      ≤ (1 / ((k + 1 : ℝ) * (k.factorial : ℝ))) *
          ((∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ)) *
            ((k + 1 : ℝ) * ((d - k : ℕ) : ℝ) ^ 2)) *
          ((((d - k : ℕ) : ℝ) * (d.descFactorial k : ℝ)) *
            ((d - k : ℕ) : ℝ) ^ (n - 3 * (k + 1)) / (d : ℝ) ^ n) := hstep
    _ = (1 / (k.factorial : ℝ)) * (∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ)) *
          ((d.descFactorial k : ℝ) *
            (((d - k : ℕ) : ℝ) ^ 3 * ((d - k : ℕ) : ℝ) ^ (n - 3 * (k + 1))) / (d : ℝ) ^ n) := by
        field_simp [hk1_ne, hkf_ne]

/-- Monotone increasing step `v_m(n, d) ≤ v_{m+1}(n, d)` for the Bonferroni lower bounds. -/
theorem bonferroniLower_mono {n d m : ℕ}
    (h : (n - 3 * (2 * m + 1)).choose 3 ≤ (2 * m + 2) * (d - (2 * m + 1)) ^ 2) :
    bonferroniLower n d m ≤ bonferroniLower n d (m + 1) := by
  rw [bonferroniLower_succ]
  have hle := tripleIncExcTerm_succ_le (n := n) (d := d) (k := 2 * m + 1)
    (by simpa [show 2 * m + 1 + 1 = 2 * m + 2 by omega] using h)
  linarith

/-- Monotone decreasing step `u_{m+1}(n, d) ≤ u_m(n, d)` for the Bonferroni upper bounds
(`1 ≤ m`). -/
theorem bonferroniUpper_anti {n d m : ℕ} (hm : 1 ≤ m)
    (h : (n - 3 * (2 * m)).choose 3 ≤ (2 * m + 1) * (d - 2 * m) ^ 2) :
    bonferroniUpper n d (m + 1) ≤ bonferroniUpper n d m := by
  rw [bonferroniUpper_succ hm]
  have hle := tripleIncExcTerm_succ_le (n := n) (d := d) (k := 2 * m) h
  linarith

end Bonferroni

end Papers.arxiv_2302_09643
