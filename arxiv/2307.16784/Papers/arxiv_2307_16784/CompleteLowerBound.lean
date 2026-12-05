module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "On bipartite coverings of
   graphs and multigraphs", arXiv:2307.16784, https://arxiv.org/abs/2307.16784v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16784.Defs
import Papers.arxiv_2307_16784.MantelTightness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset

/-!
# Probabilistic and Convexity Lower Bound on Complete Multigraph Coverings

Formalization of the random binary vector disjoint-events inequality, the convexity of
`x ↦ (x / r)^r 2^{-x}` on `[2r + 1, ∞)`, and the combined `max` lower bound on `cap(n, λ)` in
Noga Alon, *On bipartite coverings of graphs and multigraphs* (`arXiv:2307.16784v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_16784.sum_binomialTail_le_one` and
  `Papers.arxiv_2307_16784.sum_div_pow_mul_two_rpow_neg_le_one`: the pairwise-disjoint random
  binary vector event bound and its `(x_j / r)^r 2^{-x_j}` consequence.
- `Papers.arxiv_2307_16784.convexOn_div_pow_mul_two_rpow_neg`: convexity of
  `x ↦ (x / r)^r 2^{-x}` on `[2r + 1, ∞)` for `r ≥ 1`.
- `Papers.arxiv_2307_16784.second_lower_bound_minCoverCapacity`,
  `Papers.arxiv_2307_16784.max_le_minCoverCapacity`, and
  `Papers.arxiv_2307_16784.max_floor_le_minCoverCapacity`: the probabilistic-convexity lower
  bound and the combined `max` lower bound on `cap(n, λ)`.

## Source correspondence

- `main.tex`, Theorem 1.1 (`\label{t11}`, lines 122–131):
  `natCast_sub_one_div_two_eq_floor`, `max_le_minCoverCapacity`, `max_floor_le_minCoverCapacity`.
- `main.tex`, §2.1 lines 228–272 and Equation (1) (`\label{e21}`,
  line 271): `le_bipartiteCoverMemDegree_of_multiplicity`, `sum_binomialTail_le_one`,
  `div_pow_le_choose`, `sum_div_pow_mul_two_rpow_neg_le_one`.
- `main.tex`, §2.1 lines 273–299:
  `convexOn_div_pow_mul_two_rpow_neg`, `card_mul_logb_le_coverCapacity`,
  `second_lower_bound_coverCapacity`, `second_lower_bound_minCoverCapacity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_16784

open Finset

/-! ### 1. Random Binary Vector Events and Binomial Tail Sum -/

/-- In any `λ`-fold bipartite covering with extracted color classes `(L, R)` on a vertex set `V`
with `2 ≤ |V|`, every vertex belongs to at least `lam` bipartite subgraphs:
`lam ≤ SimpleGraph.bipartiteCoverMemDegree L R j`. -/
theorem le_bipartiteCoverMemDegree_of_multiplicity {V ι : Type*} [Fintype V] [Fintype ι]
    {lam : ℕ} (hn : 2 ≤ Fintype.card V) {L R : ι → Set V}
    (hcov : ∀ ⦃u v : V⦄, u ≠ v →
      lam ≤ {i : ι | (u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i)}.ncard)
    (j : V) : lam ≤ SimpleGraph.bipartiteCoverMemDegree L R j := by
  obtain ⟨u, huj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) j
  rw [SimpleGraph.bipartiteCoverMemDegree_def]
  refine (hcov huj).trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
  rintro i (⟨-, hjR⟩ | ⟨hjL, -⟩)
  · exact Or.inr hjR
  · exact Or.inl hjL

private noncomputable def badCoordCount {V ι : Type*} (L R : ι → Set V) (j : V)
    (v : ι → Bool) : ℕ :=
  {i : ι | (j ∈ L i ∧ v i = true) ∨ (j ∈ R i ∧ v i = false)}.ncard

private lemma badCoordCount_eq_card_filter {V ι : Type*} [Fintype ι] (L R : ι → Set V) (j : V)
    (v : ι → Bool)
    [DecidablePred fun i : ι ↦ (j ∈ L i ∧ v i = true) ∨ (j ∈ R i ∧ v i = false)] :
    badCoordCount L R j v =
      #(Finset.univ.filter fun i : ι ↦ (j ∈ L i ∧ v i = true) ∨ (j ∈ R i ∧ v i = false)) := by
  have hset : ((Finset.univ.filter
      fun i : ι ↦ (j ∈ L i ∧ v i = true) ∨ (j ∈ R i ∧ v i = false)) : Set ι) =
      {i : ι | (j ∈ L i ∧ v i = true) ∨ (j ∈ R i ∧ v i = false)} := by
    ext i
    simp
  rw [badCoordCount, ← hset, Set.ncard_coe_finset]

private noncomputable def lowBadEvent {V ι : Type*} [Fintype ι] (L R : ι → Set V) (r : ℕ)
    (j : V) : Finset (ι → Bool) := by
  classical
  exact Finset.univ.filter fun v : ι → Bool ↦ badCoordCount L R j v ≤ r

private lemma mem_lowBadEvent_iff {V ι : Type*} [Fintype ι] (L R : ι → Set V) (r : ℕ) (j : V)
    (v : ι → Bool) : v ∈ lowBadEvent L R r j ↔ badCoordCount L R j v ≤ r := by
  classical
  simp [lowBadEvent]

private theorem disjoint_lowBadEvent {V ι : Type*} [Fintype ι] {lam : ℕ} (hlam : 1 ≤ lam)
    {L R : ι → Set V}
    (hcov : ∀ ⦃u v : V⦄, u ≠ v →
      lam ≤ {i : ι | (u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i)}.ncard) :
    ∀ ⦃j j' : V⦄, j ≠ j' →
      Disjoint (lowBadEvent L R ((lam - 1) / 2) j) (lowBadEvent L R ((lam - 1) / 2) j') := by
  classical
  intro j j' hjj'
  rw [Finset.disjoint_left]
  intro v hvj hvj'
  rw [mem_lowBadEvent_iff] at hvj hvj'
  let cross : Finset ι := Finset.univ.filter fun i : ι ↦
    (j ∈ L i ∧ j' ∈ R i) ∨ (j' ∈ L i ∧ j ∈ R i)
  have hcross_card : lam ≤ #cross := by
    have hset : (cross : Set ι) = {i : ι | (j ∈ L i ∧ j' ∈ R i) ∨ (j' ∈ L i ∧ j ∈ R i)} := by
      ext i
      simp [cross]
    rw [← Set.ncard_coe_finset, hset]
    exact hcov hjj'
  have hsum_le : #cross ≤ badCoordCount L R j v + badCoordCount L R j' v := by
    rw [badCoordCount_eq_card_filter, badCoordCount_eq_card_filter]
    dsimp only [cross]
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hc : (j ∈ L i ∧ j' ∈ R i) ∨ (j' ∈ L i ∧ j ∈ R i)
    · rcases hc with ⟨hjL, hj'R⟩ | ⟨hj'L, hjR⟩ <;> cases v i
      · simp [hjL, hj'R]
      · simp [hjL, hj'R]
      · simp [hj'L, hjR]
      · simp [hj'L, hjR]
    · simp [hc]
  omega

private theorem card_lowBadEvent {V ι : Type*} [Fintype ι] {L R : ι → Set V}
    (hdisj : ∀ i, Disjoint (L i) (R i)) (r : ℕ) (j : V) :
    #(lowBadEvent L R r j) =
      (∑ q ∈ Finset.range (r + 1), (SimpleGraph.bipartiteCoverMemDegree L R j).choose q) *
        2 ^ (Fintype.card ι - SimpleGraph.bipartiteCoverMemDegree L R j) := by
  classical
  let act : Finset ι := Finset.univ.filter fun i : ι ↦ j ∈ L i ∨ j ∈ R i
  have hact_card : #act = SimpleGraph.bipartiteCoverMemDegree L R j := by
    have hset : (act : Set ι) = {i : ι | j ∈ L i ∨ j ∈ R i} := by
      ext i
      simp [act]
    rw [SimpleGraph.bipartiteCoverMemDegree_def, ← hset, Set.ncard_coe_finset]
  let lowSub : Finset (Finset ι) := (Finset.range (r + 1)).biUnion act.powersetCard
  have hlowSub_card : #lowSub = ∑ q ∈ Finset.range (r + 1), (#act).choose q := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun q _ ↦ Finset.card_powersetCard q act
    · intro q₁ _ q₂ _ hne
      change Disjoint (act.powersetCard q₁) (act.powersetCard q₂)
      rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      exact hne ((Finset.mem_powersetCard.mp hT₁).2.symm.trans (Finset.mem_powersetCard.mp hT₂).2)
  have hrest_card : #((actᶜ).powerset) = 2 ^ (Fintype.card ι - #act) := by
    rw [Finset.card_powerset, Finset.card_compl]
  rw [← hact_card, ← hlowSub_card, ← hrest_card, ← Finset.card_product]
  let fwd : (ι → Bool) → Finset ι × Finset ι := fun v ↦
    (Finset.univ.filter (fun i ↦ (j ∈ L i ∧ v i = true) ∨ (j ∈ R i ∧ v i = false)),
      (actᶜ).filter (fun i ↦ v i = true))
  let inv : Finset ι × Finset ι → (ι → Bool) := fun P i ↦
    if i ∈ act then (if j ∈ L i then decide (i ∈ P.1) else !decide (i ∈ P.1))
    else decide (i ∈ P.2)
  refine Finset.card_bij (fun v _ ↦ fwd v) (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_)
    (fun P hP ↦ ⟨inv P, ?_, ?_⟩)
  · rw [mem_lowBadEvent_iff, badCoordCount_eq_card_filter] at hv
    refine Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hv), ?_⟩,
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    refine Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, rfl⟩
    simp only [fwd, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.imp And.left And.left⟩
  · have h1 : (fwd v₁).1 = (fwd v₂).1 := congrArg Prod.fst h
    have h2 : (fwd v₁).2 = (fwd v₂).2 := congrArg Prod.snd h
    funext i
    by_cases hi : i ∈ act
    · have hi' : j ∈ L i ∨ j ∈ R i := (Finset.mem_filter.mp hi).2
      have hmem := Finset.ext_iff.mp h1 i
      simp only [fwd, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hi' with hjL | hjR
      · have hjR : j ∉ R i := Set.disjoint_left.mp (hdisj i) hjL
        simp only [hjL, hjR, true_and, false_and, or_false] at hmem
        exact Bool.eq_iff_iff.mpr hmem
      · have hjL : j ∉ L i := Set.disjoint_right.mp (hdisj i) hjR
        simp only [hjL, hjR, true_and, false_and, false_or] at hmem
        cases hv1 : v₁ i <;> cases hv2 : v₂ i <;> simp_all
    · have hmem := Finset.ext_iff.mp h2 i
      have hic : i ∈ actᶜ := Finset.mem_compl.mpr hi
      simp only [fwd, Finset.mem_filter, hic, true_and] at hmem
      exact Bool.eq_iff_iff.mpr hmem
  · obtain ⟨hP1, _⟩ := Finset.mem_product.mp hP
    obtain ⟨q, hq, hPq⟩ := Finset.mem_biUnion.mp hP1
    obtain ⟨hP1_sub, hP1_card⟩ := Finset.mem_powersetCard.mp hPq
    have hfilt_eq : (Finset.univ.filter fun i : ι ↦
        (j ∈ L i ∧ inv P i = true) ∨ (j ∈ R i ∧ inv P i = false)) = P.1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ act
      · have hi' : j ∈ L i ∨ j ∈ R i := (Finset.mem_filter.mp hi).2
        rcases hi' with hjL | hjR
        · have hjR : j ∉ R i := Set.disjoint_left.mp (hdisj i) hjL
          simp [inv, hi, hjL, hjR]
        · have hjL : j ∉ L i := Set.disjoint_right.mp (hdisj i) hjR
          simp [inv, hi, hjL, hjR]
      · refine ⟨fun h ↦ False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          h.imp And.left And.left⟩)), fun hiP ↦ False.elim (hi (hP1_sub hiP))⟩
    rw [mem_lowBadEvent_iff, badCoordCount_eq_card_filter, hfilt_eq, hP1_card]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  · obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp hP
    obtain ⟨_, _, hPq⟩ := Finset.mem_biUnion.mp hP1
    have hP1_sub : P.1 ⊆ act := (Finset.mem_powersetCard.mp hPq).1
    have hP2_sub : P.2 ⊆ actᶜ := Finset.mem_powerset.mp hP2
    refine Prod.ext ?_ ?_
    · ext i
      simp only [fwd, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ act
      · rcases (Finset.mem_filter.mp hi).2 with hjL | hjR
        · have hjR : j ∉ R i := Set.disjoint_left.mp (hdisj i) hjL
          simp [inv, hi, hjL, hjR]
        · have hjL : j ∉ L i := Set.disjoint_right.mp (hdisj i) hjR
          simp [inv, hi, hjL, hjR]
      · exact ⟨fun h ↦ False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          h.imp And.left And.left⟩)), fun hiP ↦ False.elim (hi (hP1_sub hiP))⟩
    · ext i
      simp only [fwd, Finset.mem_filter]
      by_cases hic : i ∈ actᶜ
      · have hi : i ∉ act := Finset.mem_compl.mp hic
        simp [inv, hic, hi]
      · exact ⟨fun h ↦ False.elim (hic h.1), fun hiP ↦ False.elim (hic (hP2_sub hiP))⟩

/-- Probabilistic disjoint-events inequality: for any `λ`-fold color-class covering `(L, R)` on `V`
with `1 ≤ lam` and `r = (lam - 1) / 2`,
`∑ j : V, (∑ q ∈ range (r + 1), (x_j choose q)) * 2^{-x_j} ≤ 1`, where
`x_j = SimpleGraph.bipartiteCoverMemDegree L R j`. -/
theorem sum_binomialTail_le_one {V ι : Type*} [Fintype V] [Fintype ι] {lam : ℕ} (hlam : 1 ≤ lam)
    {L R : ι → Set V} (hdisj : ∀ i, Disjoint (L i) (R i))
    (hcov : ∀ ⦃u v : V⦄, u ≠ v →
      lam ≤ {i : ι | (u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i)}.ncard) :
    ∑ j : V, (∑ q ∈ Finset.range ((lam - 1) / 2 + 1),
      ((SimpleGraph.bipartiteCoverMemDegree L R j).choose q : ℝ)) *
        (2 : ℝ) ^ (-(SimpleGraph.bipartiteCoverMemDegree L R j : ℝ)) ≤ 1 := by
  classical
  let r := (lam - 1) / 2
  have hpair := disjoint_lowBadEvent hlam hcov
  have hsum_nat : ∑ j : V, #(lowBadEvent L R r j) ≤ 2 ^ Fintype.card ι := by
    have hbiU : #(Finset.univ.biUnion (lowBadEvent L R r)) = ∑ j : V, #(lowBadEvent L R r j) :=
      Finset.card_biUnion fun j _ j' _ hne ↦ hpair hne
    calc
      ∑ j : V, #(lowBadEvent L R r j) = #(Finset.univ.biUnion (lowBadEvent L R r)) := hbiU.symm
      _ ≤ #(Finset.univ : Finset (ι → Bool)) := Finset.card_le_univ _
      _ = 2 ^ Fintype.card ι := by simp
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  rw [← mul_le_mul_iff_left₀ hpow_pos, one_mul, Finset.sum_mul]
  have hterm : ∀ j : V,
      (∑ q ∈ Finset.range (r + 1), ((SimpleGraph.bipartiteCoverMemDegree L R j).choose q : ℝ)) *
        (2 : ℝ) ^ (-(SimpleGraph.bipartiteCoverMemDegree L R j : ℝ)) *
          (2 : ℝ) ^ Fintype.card ι = (#(lowBadEvent L R r j) : ℝ) := by
    intro j
    let x := SimpleGraph.bipartiteCoverMemDegree L R j
    have hx_le : x ≤ Fintype.card ι := by
      dsimp only [x]
      rw [SimpleGraph.bipartiteCoverMemDegree_def]
      calc
        {i : ι | j ∈ L i ∨ j ∈ R i}.ncard ≤ (Set.univ : Set ι).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _)
        _ = Fintype.card ι := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have h2 : (2 : ℝ) ^ (-(x : ℝ)) * (2 : ℝ) ^ Fintype.card ι =
        (2 : ℝ) ^ (Fintype.card ι - x) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
      have hsplit : (2 : ℝ) ^ Fintype.card ι = (2 : ℝ) ^ (Fintype.card ι - x) * (2 : ℝ) ^ x := by
        rw [← pow_add, Nat.sub_add_cancel hx_le]
      rw [hsplit]
      have hx0 : (2 : ℝ) ^ x ≠ 0 := by positivity
      field_simp [hx0]
    rw [card_lowBadEvent hdisj r j, mul_assoc, h2, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  exact_mod_cast hsum_nat

/-- Elementary lower bound `(x / r)^r ≤ x.choose r` for all natural numbers `r ≤ x`. -/
theorem div_pow_le_choose {x r : ℕ} (hrx : r ≤ x) :
    ((x : ℝ) / (r : ℝ)) ^ r ≤ (x.choose r : ℝ) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
    have hrm : r ≤ m := by omega
    have hid : ((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ) =
        (((m + 1).choose (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m r
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp
    · have hfrac : ((m + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) / (r : ℝ) := by
        have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
        have hr1R : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hr1R hrR]
        push_cast
        have hrmR : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrm
        linarith
      have hpow : (((m + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ r ≤ (m.choose r : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hfrac r).trans (ih hrm)
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      calc
        (((m + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1)
            = (((m + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) *
                (((m + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ r := by ring
        _ ≤ (((m + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) * (m.choose r : ℝ) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (((m + 1).choose (r + 1) : ℕ) : ℝ) := by
            rw [div_mul_eq_mul_div, hid, mul_div_cancel_right₀ _ hr1_pos.ne']

/-- Lower-tail power inequality for `2 ≤ |V|` and `1 ≤ lam`: with `r = (lam - 1) / 2` and
`x_j = SimpleGraph.bipartiteCoverMemDegree L R j`,
`∑ j : V, (x_j / r)^r * 2^{-x_j} ≤ 1`. -/
theorem sum_div_pow_mul_two_rpow_neg_le_one {V ι : Type*} [Fintype V] [Fintype ι] {lam : ℕ}
    (hn : 2 ≤ Fintype.card V) (hlam : 1 ≤ lam) {L R : ι → Set V}
    (hdisj : ∀ i, Disjoint (L i) (R i))
    (hcov : ∀ ⦃u v : V⦄, u ≠ v →
      lam ≤ {i : ι | (u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i)}.ncard) :
    ∑ j : V, ((SimpleGraph.bipartiteCoverMemDegree L R j : ℝ) / (((lam - 1) / 2 : ℕ) : ℝ)) ^
        ((lam - 1) / 2) * (2 : ℝ) ^ (-(SimpleGraph.bipartiteCoverMemDegree L R j : ℝ)) ≤ 1 := by
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (sum_binomialTail_le_one hlam hdisj hcov)
  let r := (lam - 1) / 2
  let x := SimpleGraph.bipartiteCoverMemDegree L R j
  have hrx : r ≤ x := by
    have hlam_x : lam ≤ x := le_bipartiteCoverMemDegree_of_multiplicity hn hcov j
    omega
  have hchoose_le : (x.choose r : ℝ) ≤ ∑ q ∈ Finset.range (r + 1), (x.choose q : ℝ) :=
    Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self r))
  exact mul_le_mul_of_nonneg_right ((div_pow_le_choose hrx).trans hchoose_le) (by positivity)

/-! ### 2. Convexity and the Probabilistic Lower Bound -/

/-- Hansel / Kraft capacity lower bound (`r = 0` specialization): for any `λ`-fold bipartite
covering `H` on `V` with `1 ≤ |V|` and `1 ≤ lam`, `|V| * log₂ |V| ≤ coverCapacity H`. -/
theorem card_mul_logb_le_coverCapacity {V ι : Type*} [Fintype V] [Fintype ι] {lam : ℕ}
    (hn : 1 ≤ Fintype.card V) (hlam : 1 ≤ lam) {H : ι → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsCompleteMultigraphBipartiteCover V lam H) :
    (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V) ≤ (coverCapacity H : ℝ) := by
  obtain ⟨L, R, hdisj, -, hcov1, hcap⟩ :=
    exists_color_classes_of_isCompleteMultigraphBipartiteCover (hH.mono_lam hlam)
  have hkraft : ∑ j : V, (2 : ℝ) ^ (-(SimpleGraph.bipartiteCoverMemDegree L R j : ℝ)) ≤ 1 := by
    simpa using sum_binomialTail_le_one (le_refl 1) hdisj hcov1
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (2 : ℝ) ^ (-t)) := by
    have heq : (fun t : ℝ ↦ (2 : ℝ) ^ (-t)) = fun t : ℝ ↦ ((2 : ℝ)⁻¹) ^ t := by
      ext t
      rw [Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
    rw [heq]
    exact convexOn_rpow_left (by positivity)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjensen := hconv.map_sum_le (t := Finset.univ) (w := fun _ : V ↦ (Fintype.card V : ℝ)⁻¹)
    (p := fun j : V ↦ (SimpleGraph.bipartiteCoverMemDegree L R j : ℝ))
    (fun _ _ ↦ by positivity)
    (by simp [hn_pos.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hsum_eq : (Fintype.card V : ℝ)⁻¹ *
      ∑ j : V, (SimpleGraph.bipartiteCoverMemDegree L R j : ℝ) =
      (coverCapacity H : ℝ) / (Fintype.card V : ℝ) := by
    rw [hcap, Nat.cast_sum, inv_mul_eq_div]
  rw [hsum_eq] at hjensen
  have hbound : (2 : ℝ) ^ (-((coverCapacity H : ℝ) / (Fintype.card V : ℝ))) ≤
      (Fintype.card V : ℝ)⁻¹ :=
    hjensen.trans (mul_le_of_le_one_right (by positivity) hkraft)
  have hrpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((coverCapacity H : ℝ) / (Fintype.card V : ℝ)) := by
    positivity
  have hn_le_rpow : (Fintype.card V : ℝ) ≤
      (2 : ℝ) ^ ((coverCapacity H : ℝ) / (Fintype.card V : ℝ)) := by
    rw [Real.rpow_neg zero_le_two, inv_le_inv₀ hrpow_pos hn_pos] at hbound
    exact hbound
  have hlog : Real.logb 2 (Fintype.card V) ≤ (coverCapacity H : ℝ) / (Fintype.card V : ℝ) := by
    calc
      Real.logb 2 (Fintype.card V)
          ≤ Real.logb 2 ((2 : ℝ) ^ ((coverCapacity H : ℝ) / (Fintype.card V : ℝ))) :=
            Real.logb_le_logb_of_le one_lt_two hn_pos hn_le_rpow
      _ = (coverCapacity H : ℝ) / (Fintype.card V : ℝ) :=
          Real.logb_rpow (by norm_num) (by norm_num)
  have hmul := (le_div_iff₀ hn_pos).mp hlog
  linarith

private lemma hasDerivAt_two_rpow_neg (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (-x)) (-Real.log 2 * (2 : ℝ) ^ (-t)) t := by
  have heq : (fun x : ℝ ↦ (2 : ℝ) ^ (-x)) = fun x : ℝ ↦ Real.exp (-Real.log 2 * x) := by
    ext x
    rw [Real.rpow_def_of_pos zero_lt_two]
    ring_nf
  rw [heq]
  have hlin : HasDerivAt (fun x : ℝ ↦ -Real.log 2 * x) (-Real.log 2) t := by
    simpa using (hasDerivAt_id t).const_mul (-Real.log 2)
  have hexp := (Real.hasDerivAt_exp (-Real.log 2 * t)).comp t hlin
  have hval : Real.exp (-Real.log 2 * t) * -Real.log 2 = -Real.log 2 * (2 : ℝ) ^ (-t) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    ring_nf
  exact hval ▸ hexp

/-- For every integer `r ≥ 1`, the function `t ↦ (t / r)^r * 2^{-t}` is convex on
`[2 r + 1, ∞)`. -/
theorem convexOn_div_pow_mul_two_rpow_neg {r : ℕ} (hr : 1 ≤ r) :
    ConvexOn ℝ (Set.Ici (2 * (r : ℝ) + 1)) (fun t : ℝ ↦ (t / (r : ℝ)) ^ r * (2 : ℝ) ^ (-t)) := by
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rcases eq_or_lt_of_le hr with rfl | hr2
  · let f : ℝ → ℝ := fun t ↦ (t / ((1 : ℕ) : ℝ)) ^ (1 : ℕ) * (2 : ℝ) ^ (-t)
    let f' : ℝ → ℝ := fun t ↦ (1 - Real.log 2 * t) * (2 : ℝ) ^ (-t)
    let f'' : ℝ → ℝ := fun t ↦ Real.log 2 * (Real.log 2 * t - 2) * (2 : ℝ) ^ (-t)
    have hf1 : ∀ t : ℝ, HasDerivAt f (f' t) t := by
      intro t
      have hf_eq : f = fun x : ℝ ↦ x * (2 : ℝ) ^ (-x) := by ext x; simp [f]
      rw [hf_eq]
      have hd : HasDerivAt (fun x : ℝ ↦ x * (2 : ℝ) ^ (-x))
          (1 * (2 : ℝ) ^ (-t) + t * (-Real.log 2 * (2 : ℝ) ^ (-t))) t :=
        (hasDerivAt_id' t).mul (hasDerivAt_two_rpow_neg t)
      have hval : 1 * (2 : ℝ) ^ (-t) + t * (-Real.log 2 * (2 : ℝ) ^ (-t)) = f' t := by
        change _ = (1 - Real.log 2 * t) * (2 : ℝ) ^ (-t)
        ring
      exact hval ▸ hd
    have hf2 : ∀ t : ℝ, HasDerivAt f' (f'' t) t := by
      intro t
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - Real.log 2 * x) (-Real.log 2) t := by
        simpa using ((hasDerivAt_id' t).const_mul (Real.log 2)).const_sub 1
      have hd : HasDerivAt f'
          (-Real.log 2 * (2 : ℝ) ^ (-t) +
            (1 - Real.log 2 * t) * (-Real.log 2 * (2 : ℝ) ^ (-t))) t :=
        hlin.mul (hasDerivAt_two_rpow_neg t)
      have hval : -Real.log 2 * (2 : ℝ) ^ (-t) +
          (1 - Real.log 2 * t) * (-Real.log 2 * (2 : ℝ) ^ (-t)) = f'' t := by
        change _ = Real.log 2 * (Real.log 2 * t - 2) * (2 : ℝ) ^ (-t)
        ring
      exact hval ▸ hd
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
      (fun t _ ↦ (hf1 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf1 t).hasDerivWithinAt)
      (fun t _ ↦ (hf2 t).hasDerivWithinAt) ?_
    intro t ht
    have ht3 : (3 : ℝ) ≤ t := by
      have := interior_subset ht
      simp only [Set.mem_Ici, Nat.cast_one] at this
      linarith
    have hpos1 : 0 ≤ Real.log 2 := by linarith
    have hpos2 : 0 ≤ Real.log 2 * t - 2 := by nlinarith
    have hpos3 : 0 ≤ (2 : ℝ) ^ (-t) := by positivity
    exact mul_nonneg (mul_nonneg hpos1 hpos2) hpos3
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
    let R : ℝ := ((m + 2 : ℕ) : ℝ)
    have hR_pos : 0 < R := by positivity
    let f : ℝ → ℝ := fun t ↦ (t / R) ^ (m + 2) * (2 : ℝ) ^ (-t)
    let f' : ℝ → ℝ :=
      fun t ↦ ((t / R) ^ (m + 1) - Real.log 2 * (t / R) ^ (m + 2)) * (2 : ℝ) ^ (-t)
    let f'' : ℝ → ℝ := fun t ↦
      (t / R) ^ m * (((t / R) * Real.log 2 - 1) ^ 2 - 1 / R) * (2 : ℝ) ^ (-t)
    have hdiv_deriv : ∀ k : ℕ, ∀ t : ℝ,
        HasDerivAt (fun x : ℝ ↦ (x / R) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) / R * (t / R) ^ k) t := by
      intro k t
      have hlin : HasDerivAt (fun x : ℝ ↦ x / R) (1 / R) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' t).mul_const R⁻¹
      have hp := hlin.pow (k + 1)
      rw [Nat.add_sub_cancel] at hp
      have hval : ((k + 1 : ℕ) : ℝ) * (t / R) ^ k * (1 / R) =
          ((k + 1 : ℕ) : ℝ) / R * (t / R) ^ k := by ring
      exact hval ▸ hp
    have hf1 : ∀ t : ℝ, HasDerivAt f (f' t) t := by
      intro t
      have hp := hdiv_deriv (m + 1) t
      have hR1 : ((m + 1 + 1 : ℕ) : ℝ) / R = 1 := div_self hR_pos.ne'
      rw [hR1, one_mul] at hp
      have hd : HasDerivAt f
          ((t / R) ^ (m + 1) * (2 : ℝ) ^ (-t) +
            (t / R) ^ (m + 2) * (-Real.log 2 * (2 : ℝ) ^ (-t))) t :=
        hp.mul (hasDerivAt_two_rpow_neg t)
      have hval : (t / R) ^ (m + 1) * (2 : ℝ) ^ (-t) +
          (t / R) ^ (m + 2) * (-Real.log 2 * (2 : ℝ) ^ (-t)) = f' t := by
        change _ = ((t / R) ^ (m + 1) - Real.log 2 * (t / R) ^ (m + 2)) * (2 : ℝ) ^ (-t)
        ring
      exact hval ▸ hd
    have hf2 : ∀ t : ℝ, HasDerivAt f' (f'' t) t := by
      intro t
      have hp1 := hdiv_deriv m t
      have hp2 := hdiv_deriv (m + 1) t
      have hR1 : ((m + 1 + 1 : ℕ) : ℝ) / R = 1 := div_self hR_pos.ne'
      rw [hR1, one_mul] at hp2
      have hsub : HasDerivAt (fun x : ℝ ↦ (x / R) ^ (m + 1) - Real.log 2 * (x / R) ^ (m + 2))
          (((m + 1 : ℕ) : ℝ) / R * (t / R) ^ m - Real.log 2 * (t / R) ^ (m + 1)) t :=
        hp1.sub (hp2.const_mul (Real.log 2))
      have hd : HasDerivAt f'
          ((((m + 1 : ℕ) : ℝ) / R * (t / R) ^ m - Real.log 2 * (t / R) ^ (m + 1)) *
            (2 : ℝ) ^ (-t) +
            ((t / R) ^ (m + 1) - Real.log 2 * (t / R) ^ (m + 2)) *
              (-Real.log 2 * (2 : ℝ) ^ (-t))) t :=
        hsub.mul (hasDerivAt_two_rpow_neg t)
      have hmR : ((m + 1 : ℕ) : ℝ) / R = 1 - 1 / R := by
        have hsum : ((m + 1 : ℕ) : ℝ) + 1 = R := by dsimp [R]; push_cast; ring
        field_simp [hR_pos.ne']
        linarith
      have hval : (((m + 1 : ℕ) : ℝ) / R * (t / R) ^ m - Real.log 2 * (t / R) ^ (m + 1)) *
            (2 : ℝ) ^ (-t) +
          ((t / R) ^ (m + 1) - Real.log 2 * (t / R) ^ (m + 2)) *
            (-Real.log 2 * (2 : ℝ) ^ (-t)) = f'' t := by
        change _ = (t / R) ^ m * (((t / R) * Real.log 2 - 1) ^ 2 - 1 / R) * (2 : ℝ) ^ (-t)
        rw [hmR]
        ring
      exact hval ▸ hd
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
      (fun t _ ↦ (hf1 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf1 t).hasDerivWithinAt)
      (fun t _ ↦ (hf2 t).hasDerivWithinAt) ?_
    intro t ht
    have ht_ge : 2 * R + 1 ≤ t := interior_subset ht
    have ht_pos : 0 ≤ t / R := by
      have : 0 ≤ t := by linarith
      positivity
    have hquad : 0 ≤ ((t / R) * Real.log 2 - 1) ^ 2 - 1 / R := by
      have hu : 0.386 * R + 0.693 ≤ t * Real.log 2 - R := by nlinarith
      have hsq : R ≤ (t * Real.log 2 - R) ^ 2 := by
        have hsq0 : (0.386 * R + 0.693) ^ 2 ≤ (t * Real.log 2 - R) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hu 2
        nlinarith [sq_nonneg (R - 3 / 2)]
      have hdiv : 1 / R ≤ ((t * Real.log 2 - R) / R) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hR_pos (pow_pos hR_pos 2)]
        nlinarith
      have heq : (t * Real.log 2 - R) / R = (t / R) * Real.log 2 - 1 := by
        field_simp [hR_pos.ne']
      rw [heq] at hdiv
      linarith
    exact mul_nonneg (mul_nonneg (pow_nonneg ht_pos m) hquad) (by positivity)

/-- Probabilistic-convexity lower bound for any `λ`-fold bipartite covering `H` of `K_V^λ` with
`2 ≤ |V|` and `1 ≤ lam`. -/
theorem second_lower_bound_coverCapacity {V ι : Type*} [Fintype V] [Fintype ι] {lam : ℕ}
    (hn : 2 ≤ Fintype.card V) (hlam : 1 ≤ lam) {H : ι → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsCompleteMultigraphBipartiteCover V lam H) :
    (Fintype.card V : ℝ) * (Real.logb 2 (Fintype.card V) + (((lam - 1) / 2 : ℕ) : ℝ) *
      Real.logb 2 (2 * Real.logb 2 (Fintype.card V) / ((lam : ℝ) - 1))) ≤
      (coverCapacity H : ℝ) := by
  let n := Fintype.card V
  let r := (lam - 1) / 2
  have hkraft_cap : (n : ℝ) * Real.logb 2 n ≤ (coverCapacity H : ℝ) :=
    card_mul_logb_le_coverCapacity (by omega) hlam hH
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · simpa [n, r, hr0] using hkraft_cap
  · obtain ⟨L, R, hdisj, -, hcov, hcap⟩ :=
      exists_color_classes_of_isCompleteMultigraphBipartiteCover hH
    have he21 : ∑ j : V, ((SimpleGraph.bipartiteCoverMemDegree L R j : ℝ) / (r : ℝ)) ^ r *
        (2 : ℝ) ^ (-(SimpleGraph.bipartiteCoverMemDegree L R j : ℝ)) ≤ 1 :=
      sum_div_pow_mul_two_rpow_neg_le_one hn hlam hdisj hcov
    have hconv := convexOn_div_pow_mul_two_rpow_neg hr_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrR_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    have hmem : ∀ j : V, (SimpleGraph.bipartiteCoverMemDegree L R j : ℝ) ∈
        Set.Ici (2 * (r : ℝ) + 1) := by
      intro j
      have hxj : 2 * r + 1 ≤ SimpleGraph.bipartiteCoverMemDegree L R j := by
        have hlam_xj := le_bipartiteCoverMemDegree_of_multiplicity hn hcov j
        omega
      rw [Set.mem_Ici]
      exact_mod_cast hxj
    have hjensen := hconv.map_sum_le (t := Finset.univ) (w := fun _ : V ↦ (n : ℝ)⁻¹)
      (p := fun j : V ↦ (SimpleGraph.bipartiteCoverMemDegree L R j : ℝ))
      (fun _ _ ↦ by positivity)
      (by simp [n, hn_pos.ne'])
      (fun j _ ↦ hmem j)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    have hsum_eq : (n : ℝ)⁻¹ * ∑ j : V, (SimpleGraph.bipartiteCoverMemDegree L R j : ℝ) =
        (coverCapacity H : ℝ) / (n : ℝ) := by
      rw [hcap, Nat.cast_sum, inv_mul_eq_div]
    rw [hsum_eq, div_div] at hjensen
    have hbound1 : (((coverCapacity H : ℝ) / ((n : ℝ) * (r : ℝ))) ^ r *
        (2 : ℝ) ^ (-((coverCapacity H : ℝ) / (n : ℝ)))) ≤ (n : ℝ)⁻¹ :=
      hjensen.trans (mul_le_of_le_one_right (by positivity) he21)
    have hlogn_ge_one : 1 ≤ Real.logb 2 n := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le one_lt_two zero_lt_two hn2
    have hcap_pos : (0 : ℝ) < (coverCapacity H : ℝ) := by nlinarith
    have hrpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((coverCapacity H : ℝ) / (n : ℝ)) := by positivity
    have hmul_le_rpow : (n : ℝ) * ((coverCapacity H : ℝ) / ((n : ℝ) * (r : ℝ))) ^ r ≤
        (2 : ℝ) ^ ((coverCapacity H : ℝ) / (n : ℝ)) := by
      rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, div_le_iff₀ hrpow_pos] at hbound1
      have h := mul_le_mul_of_nonneg_left hbound1 hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h
    have hquot_pos : 0 < (coverCapacity H : ℝ) / ((n : ℝ) * (r : ℝ)) := by positivity
    have hlog_step : Real.logb 2 n + (r : ℝ) *
        Real.logb 2 ((coverCapacity H : ℝ) / ((n : ℝ) * (r : ℝ))) ≤
        (coverCapacity H : ℝ) / (n : ℝ) := by
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hmul_le_rpow
      rw [Real.logb_mul hn_pos.ne' (pow_ne_zero r hquot_pos.ne'), Real.logb_pow,
        Real.logb_rpow (by norm_num) (by norm_num)] at hlog
      exact hlog
    have hlam_ge3 : 3 ≤ lam := by omega
    have hlam1_pos : (0 : ℝ) < (lam : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_ge3
      linarith
    have h2r_le : 2 * (r : ℝ) ≤ (lam : ℝ) - 1 := by
      have hnat : 2 * r + 1 ≤ lam := by omega
      have hR : (2 : ℝ) * (r : ℝ) + 1 ≤ (lam : ℝ) := by exact_mod_cast hnat
      linarith
    have hinner_pos : 0 < 2 * Real.logb 2 n / ((lam : ℝ) - 1) := by positivity
    have hinner_le : 2 * Real.logb 2 n / ((lam : ℝ) - 1) ≤
        (coverCapacity H : ℝ) / ((n : ℝ) * (r : ℝ)) := by
      calc
        2 * Real.logb 2 n / ((lam : ℝ) - 1)
            ≤ 2 * Real.logb 2 n / (2 * (r : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h2r_le
        _ = Real.logb 2 n / (r : ℝ) := by field_simp [hrR_pos.ne']
        _ ≤ ((coverCapacity H : ℝ) / (n : ℝ)) / (r : ℝ) :=
            div_le_div_of_nonneg_right ((le_div_iff₀ hn_pos).mpr (by linarith [hkraft_cap]))
              hrR_pos.le
        _ = (coverCapacity H : ℝ) / ((n : ℝ) * (r : ℝ)) := div_div _ _ _
    have hlog_inner : Real.logb 2 (2 * Real.logb 2 n / ((lam : ℝ) - 1)) ≤
        Real.logb 2 ((coverCapacity H : ℝ) / ((n : ℝ) * (r : ℝ))) :=
      Real.logb_le_logb_of_le one_lt_two hinner_pos hinner_le
    have hsum_le : Real.logb 2 n + (r : ℝ) * Real.logb 2 (2 * Real.logb 2 n / ((lam : ℝ) - 1)) ≤
        (coverCapacity H : ℝ) / (n : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hlog_inner hrR_pos.le]
    have hmul := (le_div_iff₀ hn_pos).mp hsum_le
    linarith

/-- Second lower bound on `minCoverCapacity`: for `2 ≤ n` and `1 ≤ lam`,
`n * (log₂ n + ((lam - 1) / 2) * log₂ (2 log₂ n / (lam - 1))) ≤ cap(n, lam)`. -/
theorem second_lower_bound_minCoverCapacity {n lam : ℕ} (hn : 2 ≤ n) (hlam : 1 ≤ lam) :
    (n : ℝ) * (Real.logb 2 n + (((lam - 1) / 2 : ℕ) : ℝ) *
      Real.logb 2 (2 * Real.logb 2 n / ((lam : ℝ) - 1))) ≤
      (minCoverCapacity n lam : ℝ) := by
  obtain ⟨m, H, hH, hcap⟩ := exists_isCompleteMultigraphBipartiteCover_eq_minCoverCapacity n lam
  rw [← hcap]
  simpa [Fintype.card_fin] using second_lower_bound_coverCapacity (by simpa using hn) hlam hH

/-! ### 3. Combined `max` Lower Bound on `minCoverCapacity` -/

/-- Equivalence between integer division `(lam - 1) / 2` in `ℕ` and the real floor
`⌊((lam : ℝ) - 1) / 2⌋` for `1 ≤ lam`. -/
theorem natCast_sub_one_div_two_eq_floor {lam : ℕ} (hlam : 1 ≤ lam) :
    (((lam - 1) / 2 : ℕ) : ℝ) = (⌊((lam : ℝ) - 1) / 2⌋ : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.cast_add_one, add_sub_cancel_right]
  have hfloor : ⌊(m : ℝ) / (2 : ℕ)⌋ = ((m / 2 : ℕ) : ℤ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast]
    rfl
  rw [show ((m : ℝ) / 2) = (m : ℝ) / (2 : ℕ) by norm_num, hfloor, Int.cast_natCast]

/-- Combined lower bound on `minCoverCapacity n lam` for `2 ≤ n` and `1 ≤ lam`:
`max (2 * lam * (n - 1)) (n * (log₂ n + ⌊(lam - 1) / 2⌋ * log₂ (2 log₂ n / (lam - 1)))) ≤
minCoverCapacity n lam`. -/
theorem max_le_minCoverCapacity {n lam : ℕ} (hn : 2 ≤ n) (hlam : 1 ≤ lam) :
    max (2 * (lam : ℝ) * ((n : ℝ) - 1))
      ((n : ℝ) * (Real.logb 2 n + (((lam - 1) / 2 : ℕ) : ℝ) *
        Real.logb 2 (2 * Real.logb 2 n / ((lam : ℝ) - 1)))) ≤
      (minCoverCapacity n lam : ℝ) := by
  refine max_le ?_ (second_lower_bound_minCoverCapacity hn hlam)
  have h1 := two_mul_sub_one_le_minCoverCapacity (lam := lam) hn
  have hcast : ((2 * lam * (n - 1) : ℕ) : ℝ) = 2 * (lam : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hcast]
  exact Nat.cast_le.mpr h1

/-- Companion formulation of `max_le_minCoverCapacity` written directly with the real floor
`⌊((lam : ℝ) - 1) / 2⌋`. -/
theorem max_floor_le_minCoverCapacity {n lam : ℕ} (hn : 2 ≤ n) (hlam : 1 ≤ lam) :
    max (2 * (lam : ℝ) * ((n : ℝ) - 1))
      ((n : ℝ) * (Real.logb 2 n + (⌊((lam : ℝ) - 1) / 2⌋ : ℝ) *
        Real.logb 2 (2 * Real.logb 2 n / ((lam : ℝ) - 1)))) ≤
      (minCoverCapacity n lam : ℝ) := by
  rw [← natCast_sub_one_div_two_eq_floor hlam]
  exact max_le_minCoverCapacity hn hlam

end Papers.arxiv_2307_16784
