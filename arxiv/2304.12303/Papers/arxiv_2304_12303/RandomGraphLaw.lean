module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason DiCicco, Henry Poskanzer, Daniel
   Reichman, "Inoculation strategies for bounded degree graphs", arXiv:2304.12303,
   https://arxiv.org/abs/2304.12303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import CslibFrontier.Foundations.MeasureTheory.Constructions.SimpleGraph
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Sum Law and Two-Round Sprinkling for Binomial Random Graphs

Provides the finite-sum representation, monotonicity, and two-round sprinkling coupling for
Mathlib's `SimpleGraph.binomialRandom (Fin n) q` used in the proof of **Theorem `th:randomPOA`**.

## Main results

* `binomialRandom_real_eq_sum`: finite-sum expansion of `G(Fin n, q).real S`.
* `binomialRandom_real_sprinkle_fail`: two-round sprinkling failure bound for monotone graph
  properties.
-/

public section

namespace Papers.arxiv_2304_12303

open Finset MeasureTheory SimpleGraph
open scoped unitInterval

section FiniteGraphLaw

/-- Non-diagonal unordered pairs of vertices on `Fin n` (potential edges). -/
abbrev EdgeSlot (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Construct an edge slot from two distinct vertices `u ≠ v`. -/
@[expose] def mkSlot {n : ℕ} {u v : Fin n} (h : u ≠ v) : EdgeSlot n :=
  ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using h⟩

/-- The underlying unordered pair of `mkSlot h` is `s(u, v)`. -/
theorem mkSlot_val {n : ℕ} {u v : Fin n} (h : u ≠ v) : (mkSlot h).1 = s(u, v) := rfl

/-- The number of edge slots on `Fin n` is `n.choose 2`. -/
theorem card_edgeSlot (n : ℕ) : Fintype.card (EdgeSlot n) = n.choose 2 := by
  classical
  have h1 : Fintype.card (EdgeSlot n) = Fintype.card (↥(Sym2.diagSet (α := Fin n))ᶜ) :=
    Fintype.card_congr (Equiv.refl _)
  rw [h1, Sym2.card_diagSet_compl, Fintype.card_fin]

/-- Equivalence between simple graphs on `Fin n` and Boolean vectors indexed by `EdgeSlot n`. -/
noncomputable def graphEquivVec (n : ℕ) : SimpleGraph (Fin n) ≃ (EdgeSlot n → Bool) := by
  classical
  exact
    { toFun := fun G e ↦ decide (e.1 ∈ G.edgeSet)
      invFun := fun x ↦ SimpleGraph.fromEdgeSet
        {e : Sym2 (Fin n) | ∃ h : ¬ e.IsDiag, x ⟨e, h⟩ = true}
      left_inv := fun G ↦ by
        apply SimpleGraph.edgeSet_inj.mp
        ext e
        simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
          Sym2.diagSet, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨_, he⟩, _⟩; exact he
        · intro he; exact ⟨⟨G.not_isDiag_of_mem_edgeSet he, he⟩, G.not_isDiag_of_mem_edgeSet he⟩
      right_inv := fun x ↦ by
        funext ⟨e, he⟩
        simp [SimpleGraph.edgeSet_fromEdgeSet, he] }

theorem graphEquivVec_apply_eq_true {n : ℕ} (G : SimpleGraph (Fin n)) (e : EdgeSlot n) :
    graphEquivVec n G e = true ↔ e.1 ∈ G.edgeSet := by
  classical
  simp only [graphEquivVec, Equiv.coe_fn_mk, decide_eq_true_eq]

private lemma graphEquivVec_sup {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) (e : EdgeSlot n) :
    graphEquivVec n (G₁ ⊔ G₂) e = (graphEquivVec n G₁ e || graphEquivVec n G₂ e) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [graphEquivVec_apply_eq_true, Bool.or_eq_true, SimpleGraph.edgeSet_sup, Set.mem_union]

/-- Product Bernoulli weight of an edge vector `x : EdgeSlot n → Bool` with parameter `q`. -/
@[expose] def vecWeight {n : ℕ} (q : I) (x : EdgeSlot n → Bool) : ℝ :=
  ∏ e : EdgeSlot n, if x e then (q : ℝ) else 1 - (q : ℝ)

/-- Product-of-slots formula for `vecWeight`. -/
theorem vecWeight_eq_prod {n : ℕ} (q : I) (x : EdgeSlot n → Bool) :
    vecWeight q x = ∏ e : EdgeSlot n, if x e then (q : ℝ) else 1 - (q : ℝ) := rfl

private lemma vecWeight_nonneg {n : ℕ} (q : I) (x : EdgeSlot n → Bool) : 0 ≤ vecWeight q x :=
  Finset.prod_nonneg fun e _ ↦ by
    cases x e
    · simp [sub_nonneg.mpr q.2.2]
    · simp [q.2.1]

theorem vecWeight_eq_binomialRandom_singleton {n : ℕ} (q : I) (G : SimpleGraph (Fin n)) :
    vecWeight q (graphEquivVec n G) = (SimpleGraph.binomialRandom (Fin n) q).real {G} := by
  classical
  have hsing := SimpleGraph.binomialRandom_singleton q G
  rw [Measure.real, hsing, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.coe_toReal, ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
  unfold vecWeight
  have hsplit : ∏ e : EdgeSlot n, (if graphEquivVec n G e = true then (q : ℝ) else 1 - (q : ℝ)) =
      (q : ℝ) ^ (Finset.univ.filter fun e : EdgeSlot n ↦ graphEquivVec n G e = true).card *
      (1 - (q : ℝ)) ^
        (Finset.univ.filter fun e : EdgeSlot n ↦ ¬ graphEquivVec n G e = true).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  rw [hsplit]
  have hpos_card : (Finset.univ.filter fun e : EdgeSlot n ↦ graphEquivVec n G e = true).card =
      G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]
    have hinj : Function.Injective (Subtype.val : EdgeSlot n → Sym2 (Fin n)) :=
      Subtype.val_injective
    rw [← Set.ncard_image_of_injective _ hinj]
    congr 1
    ext e
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      graphEquivVec_apply_eq_true]
    constructor
    · rintro ⟨⟨e', _⟩, h, rfl⟩; exact h
    · intro h; exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet h⟩, h, rfl⟩
  have hneg_card : (Finset.univ.filter fun e : EdgeSlot n ↦ ¬ graphEquivVec n G e = true).card =
      n.choose 2 - G.edgeSet.ncard := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (EdgeSlot n))) (p := fun e ↦ graphEquivVec n G e = true)
    rw [Finset.card_univ, card_edgeSlot, hpos_card] at hsum
    omega
  rw [hpos_card, hneg_card]

/-- Finite-sum formula for the probability of an event `S` under `G(Fin n, q)`. -/
theorem binomialRandom_real_eq_sum {n : ℕ} (q : I) (S : Set (SimpleGraph (Fin n)))
    [DecidablePred (· ∈ S)] :
    (SimpleGraph.binomialRandom (Fin n) q).real S =
      ∑ G : SimpleGraph (Fin n), if G ∈ S then vecWeight q (graphEquivVec n G) else 0 := by
  have hS_eq : S =
      ⋃ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ S), ({G} : Set _) := by
    ext G; simp
  conv_lhs => rw [Measure.real, hS_eq]
  rw [MeasureTheory.measure_biUnion_finset]
  · rw [ENNReal.toReal_sum (fun G _ ↦ MeasureTheory.measure_ne_top _ _), Finset.sum_filter]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    split_ifs
    · exact (vecWeight_eq_binomialRandom_singleton q G).symm
    · rfl
  · intro G₁ _ G₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  · intro G _
    exact MeasurableSet.singleton G

private lemma vecWeight_or_sum {n : ℕ} (q₁ q₂ : I) (x : EdgeSlot n → Bool) :
    let q₁₂ : I := ⟨1 - (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)), by
      constructor <;> nlinarith [q₁.2.1, q₁.2.2, q₂.2.1, q₂.2.2]⟩
    ∑ x₁ : EdgeSlot n → Bool, ∑ x₂ : EdgeSlot n → Bool,
        (if (fun e ↦ x₁ e || x₂ e) = x then vecWeight q₁ x₁ * vecWeight q₂ x₂ else 0) =
      vecWeight q₁₂ x := by
  intro q₁₂
  let f : EdgeSlot n → Bool × Bool → ℝ := fun e p ↦
    if (p.1 || p.2) = x e then
      (if p.1 then (q₁ : ℝ) else 1 - (q₁ : ℝ)) * (if p.2 then (q₂ : ℝ) else 1 - (q₂ : ℝ))
    else 0
  have hprod : ∀ x₁ x₂ : EdgeSlot n → Bool,
      (if (fun e ↦ x₁ e || x₂ e) = x then vecWeight q₁ x₁ * vecWeight q₂ x₂ else 0) =
        ∏ e : EdgeSlot n, f e (x₁ e, x₂ e) := by
    intro x₁ x₂
    by_cases h : (fun e ↦ x₁ e || x₂ e) = x
    · simp only [h, ↓reduceIte]
      unfold vecWeight
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      have he : (x₁ e || x₂ e) = x e := congrFun h e
      simp [f, he]
    · simp only [h, ↓reduceIte]
      have hex : ∃ e, (x₁ e || x₂ e) ≠ x e := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨e₀, he₀⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [f, he₀])
  have hsum_pair :
      (∑ x₁ : EdgeSlot n → Bool, ∑ x₂ : EdgeSlot n → Bool, ∏ e : EdgeSlot n, f e (x₁ e, x₂ e)) =
        ∑ p : EdgeSlot n → Bool × Bool, ∏ e : EdgeSlot n, f e (p e) := by
    rw [← Fintype.sum_prod_type']
    let eqv : (EdgeSlot n → Bool) × (EdgeSlot n → Bool) ≃ (EdgeSlot n → Bool × Bool) :=
      { toFun := fun p e ↦ (p.1 e, p.2 e)
        invFun := fun q ↦ (fun e ↦ (q e).1, fun e ↦ (q e).2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.sum_equiv eqv _ _ fun ⟨_, _⟩ ↦ rfl
  simp_rw [hprod]
  rw [hsum_pair, ← Fintype.prod_sum]
  unfold vecWeight
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases hx : x e
  · simp only [f, hx, Fintype.sum_prod_type, Fintype.sum_bool, Bool.or_true, Bool.or_false,
      Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true, zero_add]
    change (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)) = 1 - (1 - (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)))
    ring
  · simp only [f, hx, Fintype.sum_prod_type, Fintype.sum_bool, Bool.or_true, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, add_zero]
    change (q₁ : ℝ) * (q₂ : ℝ) + (q₁ : ℝ) * (1 - (q₂ : ℝ)) + (1 - (q₁ : ℝ)) * (q₂ : ℝ) =
      1 - (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ))
    ring

private lemma binomialRandom_real_sup_eq {n : ℕ} (q₁ q₂ : I) (S : Set (SimpleGraph (Fin n))) :
    let q₁₂ : I := ⟨1 - (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)), by
      constructor <;> nlinarith [q₁.2.1, q₁.2.2, q₂.2.1, q₂.2.2]⟩
    (SimpleGraph.binomialRandom (Fin n) q₁₂).real S =
      ∑ G₁ : SimpleGraph (Fin n),
        (SimpleGraph.binomialRandom (Fin n) q₁).real {G₁} *
          (SimpleGraph.binomialRandom (Fin n) q₂).real {G₂ | G₁ ⊔ G₂ ∈ S} := by
  classical
  intro q₁₂
  rw [binomialRandom_real_eq_sum q₁₂ S]
  have hrhs : ∀ G₁ : SimpleGraph (Fin n),
      (SimpleGraph.binomialRandom (Fin n) q₁).real {G₁} *
          (SimpleGraph.binomialRandom (Fin n) q₂).real {G₂ | G₁ ⊔ G₂ ∈ S} =
        ∑ G₂ : SimpleGraph (Fin n),
          if G₁ ⊔ G₂ ∈ S then
            vecWeight q₁ (graphEquivVec n G₁) * vecWeight q₂ (graphEquivVec n G₂)
          else 0 := by
    intro G₁
    rw [← vecWeight_eq_binomialRandom_singleton q₁ G₁, binomialRandom_real_eq_sum q₂,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun G₂ _ ↦ ?_
    change _ * (if G₁ ⊔ G₂ ∈ S then _ else _) = _
    split_ifs <;> simp
  simp_rw [hrhs]
  have hinner : ∀ G : SimpleGraph (Fin n),
      vecWeight q₁₂ (graphEquivVec n G) =
        ∑ G₁ : SimpleGraph (Fin n), ∑ G₂ : SimpleGraph (Fin n),
          if G₁ ⊔ G₂ = G then
            vecWeight q₁ (graphEquivVec n G₁) * vecWeight q₂ (graphEquivVec n G₂)
          else 0 := by
    intro G
    rw [← vecWeight_or_sum q₁ q₂ (graphEquivVec n G)]
    refine Fintype.sum_equiv (graphEquivVec n).symm _ _ fun x₁ ↦ ?_
    refine Fintype.sum_equiv (graphEquivVec n).symm _ _ fun x₂ ↦ ?_
    have heq_iff : ((graphEquivVec n).symm x₁ ⊔ (graphEquivVec n).symm x₂ = G) ↔
        ((fun e ↦ x₁ e || x₂ e) = graphEquivVec n G) := by
      rw [← (graphEquivVec n).apply_eq_iff_eq]
      constructor
      · intro h; funext e
        have h1 := congrFun h e
        rw [graphEquivVec_sup] at h1
        simpa using h1
      · intro h; funext e
        rw [graphEquivVec_sup]
        simpa using congrFun h e
    simp only [Equiv.apply_symm_apply, heq_iff]
  calc ∑ G : SimpleGraph (Fin n), (if G ∈ S then vecWeight q₁₂ (graphEquivVec n G) else 0)
      = ∑ G : SimpleGraph (Fin n), ∑ G₁ : SimpleGraph (Fin n), ∑ G₂ : SimpleGraph (Fin n),
          if G₁ ⊔ G₂ = G ∧ G ∈ S then
            vecWeight q₁ (graphEquivVec n G₁) * vecWeight q₂ (graphEquivVec n G₂)
          else 0 := by
        refine Finset.sum_congr rfl fun G _ ↦ ?_
        by_cases hG : G ∈ S
        · simp only [hG, ↓reduceIte, and_true]; exact hinner G
        · simp [hG]
    _ = ∑ G₁ : SimpleGraph (Fin n), ∑ G₂ : SimpleGraph (Fin n), ∑ G : SimpleGraph (Fin n),
          if G₁ ⊔ G₂ = G ∧ G ∈ S then
            vecWeight q₁ (graphEquivVec n G₁) * vecWeight q₂ (graphEquivVec n G₂)
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun G₁ _ ↦ Finset.sum_comm
    _ = ∑ G₁ : SimpleGraph (Fin n), ∑ G₂ : SimpleGraph (Fin n),
          if G₁ ⊔ G₂ ∈ S then
            vecWeight q₁ (graphEquivVec n G₁) * vecWeight q₂ (graphEquivVec n G₂)
          else 0 := by
        refine Finset.sum_congr rfl fun G₁ _ ↦ Finset.sum_congr rfl fun G₂ _ ↦ ?_
        by_cases hS : G₁ ⊔ G₂ ∈ S
        · rw [Finset.sum_eq_single (G₁ ⊔ G₂)]
          · simp [hS]
          · intro G _ hne; simp [hne.symm]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · rw [Finset.sum_eq_zero]
          · simp [hS]
          · intro G _
            by_cases heq : G₁ ⊔ G₂ = G
            · subst heq; simp [hS]
            · simp [heq]

private lemma binomialRandom_real_antitone_of_antitone {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (hmono : ∀ G H, G ≤ H → P G → P H) {q₁ q₂ : I} (hq : (q₁ : ℝ) ≤ (q₂ : ℝ)) :
    (SimpleGraph.binomialRandom (Fin n) q₂).real {G | ¬ P G} ≤
      (SimpleGraph.binomialRandom (Fin n) q₁).real {G | ¬ P G} := by
  classical
  by_cases hq1 : (q₁ : ℝ) = 1
  · have hq2 : (q₂ : ℝ) = 1 := le_antisymm q₂.2.2 (hq1 ▸ hq)
    have hEq : q₁ = q₂ := Subtype.ext (hq1.trans hq2.symm)
    rw [hEq]
  · have hden : 0 < 1 - (q₁ : ℝ) := lt_of_le_of_ne (sub_nonneg.mpr q₁.2.2) (by
      intro h; exact hq1 (by linarith))
    let r : I := ⟨((q₂ : ℝ) - (q₁ : ℝ)) / (1 - (q₁ : ℝ)), by
      constructor
      · exact div_nonneg (by linarith) hden.le
      · rw [div_le_one hden]; linarith [q₂.2.2]⟩
    have hq2_eq : q₂ = ⟨1 - (1 - (q₁ : ℝ)) * (1 - (r : ℝ)), by
        constructor <;> nlinarith [q₁.2.1, q₁.2.2, r.2.1, r.2.2]⟩ := by
      apply Subtype.ext
      change (q₂ : ℝ) = 1 - (1 - (q₁ : ℝ)) * (1 - ((q₂ : ℝ) - (q₁ : ℝ)) / (1 - (q₁ : ℝ)))
      field_simp [hden.ne']
      ring
    rw [hq2_eq, binomialRandom_real_sup_eq q₁ r {G | ¬ P G}]
    rw [binomialRandom_real_eq_sum q₁ {G | ¬ P G}]
    refine Finset.sum_le_sum fun G₁ _ ↦ ?_
    by_cases hP : P G₁
    · have hemp : {G₂ : SimpleGraph (Fin n) | ¬ P (G₁ ⊔ G₂)} = ∅ := by
        ext G₂; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact hmono G₁ (G₁ ⊔ G₂) le_sup_left hP
      simp [hP, hemp]
    · simp only [Set.mem_ofPred_eq, hP, not_false_eq_true, ↓reduceIte,
        vecWeight_eq_binomialRandom_singleton]
      have hle1 : (SimpleGraph.binomialRandom (Fin n) r).real {G₂ | ¬ P (G₁ ⊔ G₂)} ≤ 1 := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using MeasureTheory.prob_le_one)
      have hnn : 0 ≤ (SimpleGraph.binomialRandom (Fin n) q₁).real {G₁} := ENNReal.toReal_nonneg
      nlinarith

theorem binomialRandom_real_sprinkle_fail {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (hmono : ∀ G H, G ≤ H → P G → P H) {q₁ q₂ q : I}
    (hq : 1 - (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)) ≤ (q : ℝ)) :
    (SimpleGraph.binomialRandom (Fin n) q).real {G | ¬ P G} ≤
      ∑ G₁ : SimpleGraph (Fin n),
        (SimpleGraph.binomialRandom (Fin n) q₁).real {G₁} *
          (SimpleGraph.binomialRandom (Fin n) q₂).real {G₂ | ¬ P (G₁ ⊔ G₂)} := by
  let q₁₂ : I := ⟨1 - (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)), by
    constructor <;> nlinarith [q₁.2.1, q₁.2.2, q₂.2.1, q₂.2.2]⟩
  calc (SimpleGraph.binomialRandom (Fin n) q).real {G | ¬ P G}
      ≤ (SimpleGraph.binomialRandom (Fin n) q₁₂).real {G | ¬ P G} :=
        binomialRandom_real_antitone_of_antitone hmono hq
    _ = ∑ G₁ : SimpleGraph (Fin n),
          (SimpleGraph.binomialRandom (Fin n) q₁).real {G₁} *
            (SimpleGraph.binomialRandom (Fin n) q₂).real {G₂ | ¬ P (G₁ ⊔ G₂)} :=
        binomialRandom_real_sup_eq q₁ q₂ {G | ¬ P G}

end FiniteGraphLaw

end Papers.arxiv_2304_12303
