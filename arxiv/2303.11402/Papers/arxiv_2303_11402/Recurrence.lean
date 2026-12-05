module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Phase transition in percolation games on rooted Galton-Watson
   trees", arXiv:2303.11402, https://arxiv.org/abs/2303.11402. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11402.Measures

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Galton–Watson Percolation Game Recurrences, Fixed-Point Theorems, and Phase-Transition Criterion

This module formalizes the Galton–Watson recurrence relations, analytic and fixed-point theory of
the recurrence map `gwGameMap` and its second iterate, the main characterization theorems for both
the bond and site percolation games, the deterministic bond–site reduction, and the general
derivative/inflection criterion for zero-draw phase transitions, in Lean under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2303_11402.bondWinByProb_succ`,
  `Papers.arxiv_2303_11402.bondLoseByProb_succ`,
  `Papers.arxiv_2303_11402.bondLoseByTrans_succ`,
  `Papers.arxiv_2303_11402.bondWinByTrans_add_two`: exact Galton–Watson finite-horizon
  recurrence relations for the bond percolation game, plus the degenerate $\chi(\{0\}) = 1$
  case.
- `Papers.arxiv_2303_11402.gwFixedPoint`, `Papers.arxiv_2303_11402.gwGameMap_gwFixedPoint`,
  `Papers.arxiv_2303_11402.gwFixedPoint_unique`: unique fixed point $\alpha_{p,q} \in (0, 1)$
  of $g_{p,q}$, together with continuity, monotonicity, endpoint bounds, real analyticity, and
  positivity of the derivative of $g_{p,q}^{(2)}$ on $(0, 1)$.
- `Papers.arxiv_2303_11402.isLeast_bondWinTrans_pos`,
  `Papers.arxiv_2303_11402.bondLoseTrans_eq`,
  `Papers.arxiv_2303_11402.bondWinTrans_eq_gwFixedPoint_iff`,
  `Papers.arxiv_2303_11402.bondDrawProb_eq_zero_iff`,
  `Papers.arxiv_2303_11402.main_gw_bond`: complete fixed-point characterization of win, loss,
  and draw probabilities in the bond percolation game.
- `Papers.arxiv_2303_11402.edgeToSiteLabels`,
  `Papers.arxiv_2303_11402.siteWinByProb_succ`,
  `Papers.arxiv_2303_11402.siteLoseByProb_succ`,
  `Papers.arxiv_2303_11402.siteWinByProb_add_two`,
  `Papers.arxiv_2303_11402.siteWinProb_eq_bondWinTrans`,
  `Papers.arxiv_2303_11402.siteLoseProb_eq_bondLoseProb`,
  `Papers.arxiv_2303_11402.siteDrawProb_eq_bondDrawProb`,
  `Papers.arxiv_2303_11402.main_gw_site`: deterministic edge-to-site reduction, direct site
  recurrences for all $n \in \mathbb{N}$, exact bond–site probability bridge, and main site
  percolation game theorem.
- `Papers.arxiv_2303_11402.unique_fixedPoint_of_deriv_le_one`,
  `Papers.arxiv_2303_11402.bondDrawProb_eq_zero_iff_of_inflection`: derivative bound and
  inflection criterion for zero-draw regimes.

## Source correspondence

- `Paper_draft_4.tex`:
  - §1.3: `main_gw_bond`, `main_gw_site`.
  - §2.1 (`\label{GW_recurrence_1}`–`\label{GW_recurrence_3}`): `bondWinByProb_succ`,
    `bondLoseByProb_succ`, `bondWinByTrans_add_two`.
  - §2.2 (`\label{GW_recurrence_4}`, `\label{g_{p,q}^{(2)}(0)_lower_bound_1}`,
    `\label{g_{p,q}^{(2)}(0)_lower_bound_2}`, `\label{g_{p,q}^{(2)}(1)_upper_bound_1}`,
    `\label{g_{p,q}^{(2)}(1)_upper_bound_2}`):
    `bondLoseByTrans_succ`, `p_le_gwGameMap_iter_two_zero`, `gwGameMap_iter_two_zero_pos`,
    `gwGameMap_iter_two_one_lt_one`, `deriv_gwGameMap_iter_two_pos`, `isLeast_bondWinTrans_pos`,
    `bondLoseTrans_eq`.
  - §2.3:
    `gwFixedPoint`, `bondDrawProb_eq_zero_iff_fixedPoint_gwGameMap`,
    `bondWinTrans_eq_gwFixedPoint_iff`, `bondDrawProb_eq_zero_iff`.
  - §3:
    `siteWinByProb_succ`, `siteLoseByProb_succ`, `siteWinByProb_add_two`, `main_gw_site`.
  - §3.1: `edgeToSiteLabels`,
    `siteWinProb_eq_bondWinTrans`, `siteLoseProb_eq_bondLoseProb`, `siteDrawProb_eq_bondDrawProb`.
  - §4.1:
    `unique_fixedPoint_of_deriv_le_one`, `bondDrawProb_eq_zero_iff_of_inflection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11402

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

/-! ### 1. Product-measure disintegration and exact Galton–Watson bond recurrences -/

section BondRecurrence

private lemma measurePreserving_infinitePi_sumEquiv {α β ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (e : α ⊕ β ≃ ι) :
    MeasurePreserving (fun f : ι → X ↦ (fun a ↦ f (e (.inl a)), fun b ↦ f (e (.inr b))))
      (Measure.infinitePi fun _ : ι ↦ μ)
      ((Measure.infinitePi fun _ : α ↦ μ).prod (Measure.infinitePi fun _ : β ↦ μ)) := by
  let toSplit : (ι → X) → (α → X) × (β → X) := fun f ↦
    (fun a ↦ f (e (.inl a)), fun b ↦ f (e (.inr b)))
  let fromSplit : (α → X) × (β → X) → (ι → X) := fun p i ↦ Sum.elim p.1 p.2 (e.symm i)
  have hto : Measurable toSplit :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hfrom : Measurable fromSplit := measurable_pi_iff.mpr fun i ↦ by
    cases h : e.symm i with
    | inl a => simp only [fromSplit, h]; exact (measurable_pi_apply a).comp measurable_fst
    | inr b => simp only [fromSplit, h]; exact (measurable_pi_apply b).comp measurable_snd
  have hmap_from :
      ((Measure.infinitePi fun _ : α ↦ μ).prod (Measure.infinitePi fun _ : β ↦ μ)).map
        fromSplit = Measure.infinitePi fun _ : ι ↦ μ := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    classical
    let sA : Finset α := s.preimage (fun a ↦ e (.inl a)) (e.injective.comp Sum.inl_injective).injOn
    let sB : Finset β := s.preimage (fun b ↦ e (.inr b)) (e.injective.comp Sum.inr_injective).injOn
    have hpre : fromSplit ⁻¹' Set.pi (s : Set ι) t =
        (Set.pi (sA : Set α) fun a ↦ t (e (.inl a))) ×ˢ
          (Set.pi (sB : Set β) fun b ↦ t (e (.inr b))) := by
      ext ⟨fa, fb⟩
      simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, Finset.mem_preimage,
        sA, sB, fromSplit]
      refine ⟨fun h ↦ ⟨fun a ha ↦ by simpa using h _ ha, fun b hb ↦ by simpa using h _ hb⟩,
        fun ⟨ha, hb⟩ i hi ↦ ?_⟩
      cases he : e.symm i with
      | inl a =>
        have hi_eq : e (.inl a) = i := (e.symm_apply_eq.mp he).symm
        simpa [← hi_eq] using ha a (hi_eq.symm ▸ hi)
      | inr b =>
        have hi_eq : e (.inr b) = i := (e.symm_apply_eq.mp he).symm
        simpa [← hi_eq] using hb b (hi_eq.symm ▸ hi)
    have hsU : s = sA.image (fun a ↦ e (.inl a)) ∪ sB.image (fun b ↦ e (.inr b)) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_preimage, sA, sB]
      refine ⟨fun hi ↦ ?_, by rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption⟩
      cases he : e.symm i with
      | inl a =>
        have hi_eq : e (.inl a) = i := (e.symm_apply_eq.mp he).symm
        exact Or.inl ⟨a, hi_eq.symm ▸ hi, hi_eq⟩
      | inr b =>
        have hi_eq : e (.inr b) = i := (e.symm_apply_eq.mp he).symm
        exact Or.inr ⟨b, hi_eq.symm ▸ hi, hi_eq⟩
    have hdisj : Disjoint (sA.image fun a ↦ e (.inl a)) (sB.image fun b ↦ e (.inr b)) := by
      rw [Finset.disjoint_left]
      rintro _ ha hb
      rcases Finset.mem_image.mp ha with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b, _, heq⟩
      cases e.injective heq
    rw [Measure.map_apply hfrom (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i), hpre,
      Measure.prod_prod, Measure.infinitePi_pi _ (fun a _ ↦ ht _),
      Measure.infinitePi_pi _ (fun b _ ↦ ht _)]
    conv_rhs => rw [hsU]
    rw [Finset.prod_union hdisj,
      Finset.prod_image (fun a₁ _ a₂ _ heq ↦ Sum.inl.inj (e.injective heq)),
      Finset.prod_image (fun b₁ _ b₂ _ heq ↦ Sum.inr.inj (e.injective heq))]
  refine ⟨hto, ?_⟩
  have hid : toSplit ∘ fromSplit = id := by ext ⟨fa, fb⟩ x <;> simp [toSplit, fromSplit]
  rw [← hmap_from, Measure.map_map hto hfrom, hid, Measure.map_id]

private def edgeSplitEquiv : ℕ ⊕ (ℕ × (List ℕ × ℕ)) ≃ List ℕ × ℕ where
  toFun := Sum.elim (fun j ↦ ([], j)) fun p ↦ (p.1 :: p.2.1, p.2.2)
  invFun | ([], j) => .inl j | (i :: u, j) => .inr (i, (u, j))
  left_inv := by rintro (j | ⟨i, u, j⟩) <;> rfl
  right_inv := by rintro ⟨_ | ⟨i, u⟩, j⟩ <;> rfl

private lemma measurePreserving_edgeRootSplit (μ : Measure PercolationLabel)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun ω : List ℕ × ℕ → PercolationLabel ↦
        (fun i : ℕ ↦ ω ([], i), fun i : ℕ ↦ bondEdgeShift [i] ω))
      (Measure.infinitePi fun _ : List ℕ × ℕ ↦ μ)
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod
        (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ × ℕ ↦ μ)) := by
  have h2 : MeasurePreserving (MeasurableEquiv.curry ℕ (List ℕ × ℕ) PercolationLabel)
      (Measure.infinitePi fun _ : ℕ × (List ℕ × ℕ) ↦ μ)
      (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ × ℕ ↦ μ) :=
    ⟨(MeasurableEquiv.curry ℕ (List ℕ × ℕ) PercolationLabel).measurable,
      Measure.infinitePi_map_curry fun _ _ ↦ μ⟩
  exact ((MeasurePreserving.id _).prod h2).comp
    (measurePreserving_infinitePi_sumEquiv μ edgeSplitEquiv)

private lemma measurePreserving_infinitePi_zip {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (ℕ → α) × (ℕ → β) ↦ fun i : ℕ ↦ (p.1 i, p.2 i))
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν))
      (Measure.infinitePi fun _ : ℕ ↦ μ.prod ν) := by
  have hzip : Measurable (fun p : (ℕ → α) × (ℕ → β) ↦ fun i : ℕ ↦ (p.1 i, p.2 i)) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hzip,
    ((Measure.isProjectiveLimit_infinitePi fun _ : ℕ ↦ μ.prod ν).unique fun s ↦ ?_).symm⟩
  have hcomp : s.restrict ∘ (fun p : (ℕ → α) × (ℕ → β) ↦ fun i : ℕ ↦ (p.1 i, p.2 i)) =
      (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘ Prod.map s.restrict s.restrict := rfl
  rw [Measure.map_map (Finset.measurable_restrict s) hzip, hcomp,
    ← Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm.measurable
      ((Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s)),
    ← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  exact (measurePreserving_arrowProdEquivProdArrow α β s (fun _ ↦ μ) (fun _ ↦ ν)).symm.map_eq

private lemma measurePreserving_prodSwapLeft {A B R : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace R]
    (μA : Measure A) (μB : Measure B) (μR : Measure R)
    [SFinite μA] [SFinite μB] [SFinite μR] :
    MeasurePreserving (fun x : A × (B × R) ↦ (x.2.1, (x.1, x.2.2)))
      (μA.prod (μB.prod μR)) (μB.prod (μA.prod μR)) :=
  (measurePreserving_prodAssoc μB μA μR).comp
    (((Measure.measurePreserving_swap (μ := μA) (ν := μB)).prod (MeasurePreserving.id μR)).comp
      (measurePreserving_prodAssoc μA μB μR).symm)

private lemma measurePreserving_interleave {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD] :
    MeasurePreserving (fun x : (A × B) × (C × D) ↦ (x.1.1, (x.2.1, (x.1.2, x.2.2))))
      ((μA.prod μB).prod (μC.prod μD)) (μA.prod (μC.prod (μB.prod μD))) :=
  ((MeasurePreserving.id μA).prod (measurePreserving_prodSwapLeft μB μC μD)).comp
    (measurePreserving_prodAssoc μA μB (μC.prod μD))

private lemma measurePreserving_gwRootShift (χ : Measure ℕ) [IsProbabilityMeasure χ] :
    MeasurePreserving (fun τ : List ℕ → ℕ ↦ (τ [], fun i : ℕ ↦ ulamHarrisShift [i] τ))
      (gwTreeMeasure χ) (χ.prod (Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure χ)) where
  measurable := (measurable_pi_apply []).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
  map_eq := gwTreeMeasure_map_root_shift χ

private def bondRootSplit
    (x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel)) :
    ℕ × (ℕ → PercolationLabel × ((List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel))) :=
  (x.1 [], fun i : ℕ ↦ (x.2 ([], i), (ulamHarrisShift [i] x.1, bondEdgeShift [i] x.2)))

private lemma measurePreserving_bondRootSplit (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) :
    MeasurePreserving bondRootSplit (bondGameMeasure χ p q)
      (χ.prod (Measure.infinitePi fun _ : ℕ ↦
        (labelMeasure p q).prod (bondGameMeasure χ p q))) := by
  have := hpq.isProbabilityMeasure_labelMeasure
  have := isProbabilityMeasure_bondGameMeasure χ hpq
  have h12 := (measurePreserving_gwRootShift χ).prod
    (measurePreserving_edgeRootSplit (labelMeasure p q))
  have hrearr := measurePreserving_interleave χ
    (Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure χ)
    (Measure.infinitePi fun _ : ℕ ↦ labelMeasure p q)
    (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ × ℕ ↦ labelMeasure p q)
  have hzip1 := measurePreserving_infinitePi_zip (gwTreeMeasure χ)
    (Measure.infinitePi fun _ : List ℕ × ℕ ↦ labelMeasure p q)
  have hzip2 := measurePreserving_infinitePi_zip (labelMeasure p q) (bondGameMeasure χ p q)
  exact (((MeasurePreserving.id χ).prod
    (hzip2.comp ((MeasurePreserving.id _).prod hzip1))).comp hrearr).comp h12

private lemma set_forall_fin_eq {β : Type*} (A : Set β) :
    {u : ℕ × (ℕ → β) | ∀ i : Fin u.1, u.2 i.val ∈ A} =
      ⋃ m : ℕ, {m} ×ˢ Set.pi (Finset.range m : Set ℕ) (fun _ ↦ A) := by
  ext ⟨m, z⟩
  simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff, Set.mem_pi,
    Finset.mem_coe, Finset.mem_range]
  exact ⟨fun h ↦ ⟨m, rfl, fun i hi ↦ h ⟨i, hi⟩⟩, by rintro ⟨k, rfl, h⟩ i; exact h i.val i.isLt⟩

private lemma measurableSet_forall_fin {β : Type*} [MeasurableSpace β] {A : Set β}
    (hA : MeasurableSet A) :
    MeasurableSet {u : ℕ × (ℕ → β) | ∀ i : Fin u.1, u.2 i.val ∈ A} := by
  rw [set_forall_fin_eq]
  exact MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod
    (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hA)

private lemma measureReal_forall_fin_eq_pgf (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    {A : Set β} (hA : MeasurableSet A) :
    (χ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).real
        {p : ℕ × (ℕ → β) | ∀ i : Fin p.1, p.2 i.val ∈ A} =
      TauCeti.Probability.pgf id χ (ν.real A) := by
  have hdisj : Pairwise fun m n : ℕ ↦ Disjoint
      (({m} : Set ℕ) ×ˢ Set.pi (Finset.range m : Set ℕ) (fun _ ↦ A))
      (({n} : Set ℕ) ×ˢ Set.pi (Finset.range n : Set ℕ) (fun _ ↦ A)) := by
    intro m n hmn; rw [Set.disjoint_left]; rintro ⟨k, _⟩ ⟨rfl, _⟩ ⟨rfl, _⟩; exact hmn rfl
  have hm : ∀ m : ℕ,
      MeasurableSet (({m} : Set ℕ) ×ˢ Set.pi (Finset.range m : Set ℕ) (fun _ ↦ A)) := fun m ↦
    (measurableSet_singleton m).prod (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hA)
  rw [Measure.real, set_forall_fin_eq, measure_iUnion hdisj hm]
  have hterm : ∀ m : ℕ,
      (χ.prod (Measure.infinitePi fun _ : ℕ ↦ ν))
          (({m} : Set ℕ) ×ˢ Set.pi (Finset.range m : Set ℕ) (fun _ ↦ A)) =
        ENNReal.ofReal (χ.real {m} * (ν.real A) ^ m) := fun m ↦ by
    rw [Measure.prod_prod, Measure.infinitePi_pi _ (fun _ _ ↦ hA), Finset.prod_const,
      Finset.card_range, ENNReal.ofReal_mul measureReal_nonneg,
      ENNReal.ofReal_pow measureReal_nonneg, Measure.real, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top χ _), ENNReal.ofReal_toReal (measure_ne_top ν _)]
  simp_rw [hterm]
  have hsum : HasSum (fun m : ℕ ↦ χ.real {m} * (ν.real A) ^ m)
      (TauCeti.Probability.pgf id χ (ν.real A)) :=
    TauCeti.Probability.hasSum_pgf χ
      (abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := ν) (s := A)], measureReal_le_one⟩)
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (pow_nonneg measureReal_nonneg _))]
  exact hsum.tsum_eq

private lemma measurableSet_label_union_safe {α : Type*} [MeasurableSpace α]
    (c₀ : PercolationLabel) {S : Set α} (hS : MeasurableSet S) :
    MeasurableSet (({c₀} ×ˢ (univ : Set α)) ∪ ({PercolationLabel.safe} ×ˢ S)) :=
  ((measurableSet_singleton c₀).prod MeasurableSet.univ).union
    ((measurableSet_singleton _).prod hS)

private lemma measureReal_label_union_safe {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {p q : ℝ} (hpq : MemGameParams p q) {c₀ : PercolationLabel}
    (hc₀ : c₀ ≠ .safe) {S : Set α} (hS : MeasurableSet S) :
    ((labelMeasure p q).prod μ).real (({c₀} ×ˢ univ) ∪ ({PercolationLabel.safe} ×ˢ S)) =
      (labelMeasure p q).real {c₀} + (1 - p - q) * μ.real S := by
  have := hpq.isProbabilityMeasure_labelMeasure
  have hdisj : Disjoint ({c₀} ×ˢ (univ : Set α)) ({PercolationLabel.safe} ×ˢ S) := by
    rw [Set.disjoint_left]; rintro ⟨c, _⟩ ⟨hc1, _⟩ ⟨hc2, _⟩; exact hc₀ (hc1.symm.trans hc2)
  rw [Measure.real, measure_union hdisj ((measurableSet_singleton _).prod hS),
    Measure.prod_prod, Measure.prod_prod,
    ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, measure_univ,
    ENNReal.toReal_one, mul_one, ← Measure.real, ← Measure.real, ← Measure.real,
    labelMeasure_real_safe hpq.add_le_one]

private lemma measureReal_preimage_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β} (hmp : MeasurePreserving f μ ν) {s : Set β}
    (hs : MeasurableSet s) : μ.real (f ⁻¹' s) = ν.real s := by
  rw [Measure.real, hmp.measure_preimage hs.nullMeasurableSet, ← Measure.real]

private lemma bondWinByProb_succ_aux (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) (n : ℕ) :
    1 - bondWinByProb χ p q (n + 1) =
      TauCeti.Probability.pgf id χ ((1 - q) - (1 - p - q) * bondLoseByProb χ p q n) := by
  have := isProbabilityMeasure_bondGameMeasure χ hpq
  have := hpq.isProbabilityMeasure_labelMeasure
  let A : Set (PercolationLabel × ((List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel))) :=
    ({PercolationLabel.target} ×ˢ univ) ∪
      ({PercolationLabel.safe} ×ˢ {y | [] ∈ bondLoseBy y.1 y.2 n})
  have hAm : MeasurableSet A := measurableSet_label_union_safe _ (measurableSet_bondLoseBy [] n)
  have hcompl : {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      [] ∈ bondWinBy x.1 x.2 (n + 1)}ᶜ =
      bondRootSplit ⁻¹' {u | ∀ i : Fin u.1, u.2 i.val ∈ Aᶜ} := by
    ext ⟨τ, ω⟩
    simp only [mem_compl_iff, mem_ofPred_eq, mem_preimage, bondRootSplit, A, mem_union, mem_prod,
      mem_singleton_iff, mem_univ, and_true]
    rw [mem_bondWinBy_succ_iff]; push Not
    refine ⟨fun ⟨hnt, hns⟩ i ↦ ⟨hnt i, fun hs ↦ ?_⟩,
      fun h ↦ ⟨fun i ↦ (h i).1, fun i hs ↦ ?_⟩⟩
    · rw [bondEdgeShift_def, ← mem_bondLoseBy_iff_root_shift τ ω [i.val] n]; exact hns i hs
    · rw [List.nil_append, mem_bondLoseBy_iff_root_shift τ ω [i.val] n, ← bondEdgeShift_def]
      exact (h i).2 hs
  rw [bondWinByProb_def, ← probReal_compl_eq_one_sub (measurableSet_bondWinBy [] (n + 1)), hcompl,
    measureReal_preimage_eq (measurePreserving_bondRootSplit χ hpq)
      (measurableSet_forall_fin hAm.compl),
    measureReal_forall_fin_eq_pgf χ _ hAm.compl, probReal_compl_eq_one_sub hAm,
    measureReal_label_union_safe _ hpq (by decide) (measurableSet_bondLoseBy [] n),
    labelMeasure_real_target hpq.q_nonneg, ← bondLoseByProb_def]
  ring_nf

/-- Finite-horizon winning-probability recurrence in the bond percolation game:
$w_{n+1} = 1 - G_\chi\bigl((1 - q) - (1 - p - q)\ell_n\bigr)$. -/
theorem bondWinByProb_succ (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) (n : ℕ) :
    bondWinByProb χ p q (n + 1) =
      1 - TauCeti.Probability.pgf id χ ((1 - q) - (1 - p - q) * bondLoseByProb χ p q n) := by
  linarith [bondWinByProb_succ_aux χ hpq n]

/-- Finite-horizon losing-probability recurrence in the bond percolation game:
$\ell_{n+1} = G_\chi\bigl(p + (1 - p - q) w_n\bigr)$. -/
theorem bondLoseByProb_succ (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) (n : ℕ) :
    bondLoseByProb χ p q (n + 1) =
      TauCeti.Probability.pgf id χ (p + (1 - p - q) * bondWinByProb χ p q n) := by
  have := isProbabilityMeasure_bondGameMeasure χ hpq
  have := hpq.isProbabilityMeasure_labelMeasure
  let B : Set (PercolationLabel × ((List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel))) :=
    ({PercolationLabel.trap} ×ˢ univ) ∪
      ({PercolationLabel.safe} ×ˢ {y | [] ∈ bondWinBy y.1 y.2 n})
  have hBm : MeasurableSet B := measurableSet_label_union_safe _ (measurableSet_bondWinBy [] n)
  have hset : {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      [] ∈ bondLoseBy x.1 x.2 (n + 1)} =
      bondRootSplit ⁻¹' {u | ∀ i : Fin u.1, u.2 i.val ∈ B} := by
    ext ⟨τ, ω⟩
    simp only [mem_ofPred_eq, mem_preimage, bondRootSplit, B, mem_union, mem_prod,
      mem_singleton_iff, mem_univ, and_true]
    rw [mem_bondLoseBy_succ_iff]
    refine ⟨fun ⟨hnt, hsw⟩ i ↦ ?_, fun h ↦ ⟨fun i ht ↦ ?_, fun i hs ↦ ?_⟩⟩
    · cases hlbl : ω ([], i.val) with
      | trap => exact Or.inl rfl
      | target => exact (hnt i hlbl).elim
      | safe =>
        refine Or.inr ⟨rfl, ?_⟩
        rw [bondEdgeShift_def, ← mem_bondWinBy_iff_root_shift τ ω [i.val] n]; exact hsw i hlbl
    · rcases h i with h1 | ⟨h2, _⟩
      · rw [ht] at h1; cases h1
      · rw [ht] at h2; cases h2
    · rcases h i with h1 | ⟨_, h2⟩
      · rw [hs] at h1; cases h1
      · rw [List.nil_append, mem_bondWinBy_iff_root_shift τ ω [i.val] n, ← bondEdgeShift_def]
        exact h2
  rw [bondLoseByProb_def, hset,
    measureReal_preimage_eq (measurePreserving_bondRootSplit χ hpq) (measurableSet_forall_fin hBm),
    measureReal_forall_fin_eq_pgf χ _ hBm,
    measureReal_label_union_safe _ hpq (by decide) (measurableSet_bondWinBy [] n),
    labelMeasure_real_trap hpq.p_nonneg, ← bondWinByProb_def]

/-- Transformed losing-probability recurrence $\ell'_{n+1} = (1 - q) - g_{p,q}(w'_n)$ in the bond
percolation game. -/
theorem bondLoseByTrans_succ (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) (n : ℕ) :
    bondLoseByTrans χ p q (n + 1) =
      (1 - q) - gwGameMap χ p q (bondWinByTrans χ p q n) := by
  rw [bondLoseByTrans_def, bondLoseByProb_succ χ hpq n, ← bondWinByTrans_def, gwGameMap_apply]; ring

/-- Two-step recurrence $w'_{n+2} = g_{p,q}^{(2)}(w'_n)$ for the transformed finite-horizon
winning probabilities in the bond percolation game. -/
theorem bondWinByTrans_add_two (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) (n : ℕ) :
    bondWinByTrans χ p q (n + 2) = (gwGameMap χ p q)^[2] (bondWinByTrans χ p q n) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, gwGameMap_apply,
    bondWinByTrans_def, bondWinByProb_succ χ hpq (n + 1), ← bondLoseByTrans_def,
    bondLoseByTrans_succ χ hpq n]
  have harg : (1 - q) - ((1 - q) - gwGameMap χ p q (bondWinByTrans χ p q n)) =
      gwGameMap χ p q (bondWinByTrans χ p q n) := by ring
  rw [harg]; ring

/-- Every finite-horizon bond winning probability `bondWinByProb χ p q n` lies in $[0, 1]$. -/
theorem bondWinByProb_mem_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) (n : ℕ) : bondWinByProb χ p q n ∈ Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_bondGameMeasure χ hpq
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Every finite-horizon bond losing probability `bondLoseByProb χ p q n` lies in $[0, 1]$. -/
theorem bondLoseByProb_mem_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) (n : ℕ) : bondLoseByProb χ p q n ∈ Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_bondGameMeasure χ hpq
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Every transformed finite-horizon bond winning probability `bondWinByTrans χ p q n` lies in
$[p, 1 - q] \subseteq [0, 1]$. -/
theorem bondWinByTrans_mem_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) (n : ℕ) : bondWinByTrans χ p q n ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hw0, hw1⟩ := bondWinByProb_mem_Icc χ hpq n
  have hs := hpq.safe_nonneg
  rw [bondWinByTrans_def]; exact ⟨by nlinarith [hpq.p_nonneg], by nlinarith [hpq.q_nonneg]⟩

/-- The transformed bond winning probability `bondWinTrans χ p q` lies in $[0, 1]$. -/
theorem bondWinTrans_mem_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) : bondWinTrans χ p q ∈ Icc (0 : ℝ) 1 := by
  have hw := (bondWinByProb_tendsto χ hpq).2.2.2.2.2.2.1
  have hs := hpq.safe_nonneg
  rw [bondWinTrans_def]
  exact ⟨by nlinarith [hpq.p_nonneg, hw.1], by nlinarith [hpq.q_nonneg, hw.2]⟩

/-- When $\chi(\{0\}) = 1$, the probability generating function $G_\chi$ is identically $1$ on
$[-1, 1]$. -/
theorem pgf_eq_one_of_measureReal_singleton_zero_eq_one (χ : Measure ℕ)
    [IsProbabilityMeasure χ] (hχ0 : χ.real {0} = 1) {x : ℝ} (hx : |x| ≤ 1) :
    TauCeti.Probability.pgf id χ x = 1 := by
  have hzero : ∀ k : ℕ, k ≠ 0 → χ.real {k} = 0 := fun k hk ↦ by
    have hsum : HasSum (fun m : ℕ ↦ χ.real {m} * 1 ^ m) (TauCeti.Probability.pgf id χ 1) :=
      TauCeti.Probability.hasSum_pgf χ (by norm_num)
    simp only [one_pow, mul_one, TauCeti.Probability.pgf_one, probReal_univ] at hsum
    by_contra hne
    have hpos : 0 < χ.real {k} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have hle : χ.real {0} + χ.real {k} ≤ ∑' m : ℕ, χ.real {m} := by
      have hfin : ∑ m ∈ ({0, k} : Finset ℕ), χ.real {m} = χ.real {0} + χ.real {k} :=
        Finset.sum_pair hk.symm
      rw [← hfin]; exact hsum.summable.sum_le_tsum _ fun _ _ ↦ measureReal_nonneg
    linarith [hsum.tsum_eq]
  rw [TauCeti.Probability.pgf_eq_tsum χ hx, tsum_eq_single 0 fun k hk ↦ by simp [hzero k hk]]
  simp [hχ0]

/-- When $\chi(\{0\}) = 1$, the root of $T_\chi$ has no children almost surely, so player $A$
wins the bond percolation game with probability $0$, loses with probability $1$, and draws with
probability $0$. -/
theorem bondWinProb_eq_zero_of_zero_eq_one (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} = 1) {p q : ℝ} (hpq : MemGameParams p q) :
    bondWinProb χ p q = 0 ∧ bondLoseProb χ p q = 1 ∧ bondDrawProb χ p q = 0 := by
  have ht := bondWinByProb_tendsto χ hpq
  have hs := hpq.safe_nonneg
  have hW : ∀ n : ℕ, bondWinByProb χ p q n = 0 := fun n ↦ by
    cases n with
    | zero => exact bondWinByProb_zero χ p q
    | succ n =>
      obtain ⟨hl0, hl1⟩ := bondLoseByProb_mem_Icc χ hpq n
      have harg : |(1 - q) - (1 - p - q) * bondLoseByProb χ p q n| ≤ 1 :=
        abs_le.mpr ⟨by nlinarith [hpq.p_nonneg, hpq.q_nonneg], by nlinarith [hpq.q_nonneg]⟩
      rw [bondWinByProb_succ χ hpq n, pgf_eq_one_of_measureReal_singleton_zero_eq_one χ hχ0 harg,
        sub_self]
  have hL : ∀ n : ℕ, bondLoseByProb χ p q (n + 1) = 1 := fun n ↦ by
    obtain ⟨hw0, hw1⟩ := bondWinByProb_mem_Icc χ hpq n
    have harg : |p + (1 - p - q) * bondWinByProb χ p q n| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [hpq.p_nonneg], by nlinarith [hpq.q_nonneg]⟩
    rw [bondLoseByProb_succ χ hpq n, pgf_eq_one_of_measureReal_singleton_zero_eq_one χ hχ0 harg]
  have hw_eq : bondWinProb χ p q = 0 :=
    tendsto_nhds_unique ht.2.2.1 ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (hW n).symm)
  have hl_eq : bondLoseProb χ p q = 1 :=
    tendsto_nhds_unique ((Filter.tendsto_add_atTop_iff_nat 1).mpr ht.2.2.2.1)
      ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ (hL n).symm)
  exact ⟨hw_eq, hl_eq, by rw [ht.2.2.2.2.2.2.2.2.2, hw_eq, hl_eq]; ring⟩

end BondRecurrence

/-! ### 2. Analytic and fixed-point properties of `pgf`, `gwGameMap`, and `(gwGameMap)^[2]` -/

section AnalyticAndFixedPoint

/-- Continuity of the probability generating function `TauCeti.Probability.pgf id χ` on $[-1, 1]$
for any finite measure $\chi$ on $\mathbb{N}$. -/
theorem continuousOn_pgf_Icc (χ : Measure ℕ) [IsFiniteMeasure χ] :
    ContinuousOn (TauCeti.Probability.pgf id χ) (Icc (-1 : ℝ) 1) := by
  have hsum : Summable (fun k : ℕ ↦ χ.real {k}) := by
    simpa using summable_measureReal_mul_norm_of_integrable (integrable_const (μ := χ) (1 : ℝ))
  have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (t : ℝ) ↦ ∑ k ∈ s, χ.real {k} * t ^ k)
      (fun t : ℝ ↦ ∑' k : ℕ, χ.real {k} * t ^ k) Filter.atTop (Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum hsum fun k t ht ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht))
  exact (hunif.continuousOn ((Filter.Eventually.of_forall fun s : Finset ℕ ↦
    continuousOn_finsetSum s fun k _ ↦ continuousOn_const.mul (continuousOn_pow k)).frequently)
    ).congr fun t ht ↦ TauCeti.Probability.pgf_eq_tsum χ (abs_le.mpr ht)

/-- Nonnegativity of `TauCeti.Probability.pgf id χ x` for $x \ge 0$. -/
theorem pgf_nonneg_of_nonneg (χ : Measure ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ TauCeti.Probability.pgf id χ x := by
  rw [TauCeti.Probability.pgf_def]; exact integral_nonneg fun k ↦ pow_nonneg hx k

/-- Upper bound `TauCeti.Probability.pgf id χ x ≤ 1` for $x \in [0, 1]$ under a probability
measure $\chi$. -/
theorem pgf_le_one_of_mem_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ] {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : TauCeti.Probability.pgf id χ x ≤ 1 := by
  rw [TauCeti.Probability.pgf_def]
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun k ↦ pow_nonneg hx.1 k)
    (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun k ↦
      pow_le_one₀ hx.1 hx.2)).trans_eq (by simp)

/-- Monotonicity of `TauCeti.Probability.pgf id χ` on $[0, 1]$ for any finite measure $\chi$. -/
theorem monotoneOn_pgf_Icc (χ : Measure ℕ) [IsFiniteMeasure χ] :
    MonotoneOn (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  exact integral_mono
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩))
    fun k ↦ pow_le_pow_left₀ hx.1 hxy k

/-- If $\chi$ is a probability measure on $\mathbb{N}$ with $\chi(\{0\}) < 1$, then there exists
$m \ge 1$ with $\chi(\{m\}) > 0$. -/
theorem exists_pos_measureReal_singleton_of_lt_one (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) : ∃ m : ℕ, 1 ≤ m ∧ 0 < χ.real {m} := by
  by_contra hno; push Not at hno
  have hzero : ∀ m : ℕ, m ≠ 0 → χ.real {m} = 0 := fun m hm ↦
    le_antisymm (hno m (Nat.one_le_iff_ne_zero.mpr hm)) measureReal_nonneg
  have hsum := TauCeti.Probability.hasSum_pgf χ (t := 1) (by norm_num)
  simp only [one_pow, mul_one, TauCeti.Probability.pgf_one, probReal_univ] at hsum
  have h1 : (∑' m : ℕ, χ.real {m}) = χ.real {0} := tsum_eq_single 0 fun m hm ↦ hzero m hm
  linarith [hsum.tsum_eq]

/-- Strict monotonicity of `TauCeti.Probability.pgf id χ` on $[0, 1]$ whenever
$\chi(\{0\}) < 1$. -/
theorem strictMonoOn_pgf_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1) :
    StrictMonoOn (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) := by
  obtain ⟨m, hm1, hm_pos⟩ := exists_pos_measureReal_singleton_of_lt_one χ hχ0
  intro x hx y hy hxy
  have hdiff : HasSum (fun k : ℕ ↦ χ.real {k} * y ^ k - χ.real {k} * x ^ k)
      (TauCeti.Probability.pgf id χ y - TauCeti.Probability.pgf id χ x) :=
    (TauCeti.Probability.hasSum_pgf χ (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)).sub
      (TauCeti.Probability.hasSum_pgf χ (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))
  have hterm_nn : ∀ k : ℕ, 0 ≤ χ.real {k} * y ^ k - χ.real {k} * x ^ k := fun k ↦ by
    rw [← mul_sub]
    exact mul_nonneg measureReal_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx.1 hxy.le k))
  have hm_lt : χ.real {m} * y ^ m - χ.real {m} * x ^ m > 0 := by
    rw [← mul_sub]
    exact mul_pos hm_pos (sub_pos.mpr (pow_lt_pow_left₀ hxy hx.1 (Nat.ne_of_gt hm1)))
  have hm_le : χ.real {m} * y ^ m - χ.real {m} * x ^ m ≤
      TauCeti.Probability.pgf id χ y - TauCeti.Probability.pgf id χ x :=
    hdiff.tsum_eq ▸ hdiff.summable.le_tsum m fun k _ ↦ hterm_nn k
  linarith

/-- Strict upper bound `TauCeti.Probability.pgf id χ x < 1` on $[0, 1)$ when $\chi(\{0\}) < 1$. -/
theorem pgf_lt_one_of_mem_Ico (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : TauCeti.Probability.pgf id χ x < 1 := by
  simpa using strictMonoOn_pgf_Icc χ hχ0 ⟨hx.1, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2

/-- Positivity of `TauCeti.Probability.pgf id χ x` on $(0, 1]$ when $\chi(\{0\}) < 1$. -/
theorem pgf_pos_of_mem_Ioc (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < TauCeti.Probability.pgf id χ x :=
  (pgf_nonneg_of_nonneg χ le_rfl).trans_lt
    (strictMonoOn_pgf_Icc χ hχ0 ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2⟩ hx.1)

/-- Differentiability of `TauCeti.Probability.pgf id χ` on $(-1, 1)$. -/
theorem differentiableAt_pgf (χ : Measure ℕ) [IsFiniteMeasure χ] {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ (TauCeti.Probability.pgf id χ) x :=
  (TauCeti.Probability.analyticOnNhd_pgf χ x hx).differentiableAt

/-- Positivity of the derivative of `TauCeti.Probability.pgf id χ` on $(0, 1)$ whenever
$\chi(\{0\}) < 1$. -/
theorem deriv_pgf_pos (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < deriv (TauCeti.Probability.pgf id χ) x := by
  obtain ⟨m, hm1, hm_pos⟩ := exists_pos_measureReal_singleton_of_lt_one χ hχ0
  have hx_ball : ‖x‖ₑ < (1 : ℝ≥0∞) := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have hid :=
    (TauCeti.Probability.hasFPowerSeriesOnBall_pgf χ).iteratedDeriv_eq_tsum_descFactorial_mul_pow
      hx_ball 1
  rw [iteratedDeriv_one] at hid; simp only [Nat.descFactorial_one] at hid
  have hsum_geom : Summable fun k : ℕ ↦ (k : ℝ) * x ^ (k - 1) := by
    have hs : Summable fun k : ℕ ↦ ((k : ℝ) ^ 1 * x ^ k) * x⁻¹ :=
      (summable_pow_mul_geometric_of_norm_lt_one 1
        (by simpa [Real.norm_eq_abs, abs_of_pos hx.1] using hx.2)).mul_right x⁻¹
    refine hs.congr ?_
    rintro (_ | k)
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hx.1.ne']
  have hsum : Summable fun k : ℕ ↦ (k : ℝ) * χ.real {k} * x ^ (k - 1) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg k)
      measureReal_nonneg) (pow_nonneg hx.1.le _)) (fun k ↦ ?_) hsum_geom
    calc (k : ℝ) * χ.real {k} * x ^ (k - 1)
        = χ.real {k} * ((k : ℝ) * x ^ (k - 1)) := by ring
      _ ≤ 1 * ((k : ℝ) * x ^ (k - 1)) := mul_le_mul_of_nonneg_right measureReal_le_one
          (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hx.1.le _))
      _ = (k : ℝ) * x ^ (k - 1) := one_mul _
  have hm_lt : 0 < (m : ℝ) * χ.real {m} * x ^ (m - 1) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hm_pos) (pow_pos hx.1 _)
  rw [hid]
  exact hm_lt.trans_le (hsum.le_tsum m fun k _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg) (pow_nonneg hx.1.le _))

/-- The recurrence map `gwGameMap χ p q` maps $[0, 1]$ into $[p, 1 - q]$. -/
theorem mapsTo_gwGameMap_Icc_sub (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) : MapsTo (gwGameMap χ p q) (Icc (0 : ℝ) 1) (Icc p (1 - q)) := by
  intro x hx
  have h0 := pgf_nonneg_of_nonneg χ hx.1
  have h1 := pgf_le_one_of_mem_Icc χ hx
  have hs := hpq.safe_nonneg
  rw [mem_Icc, gwGameMap_apply]; exact ⟨by nlinarith, by nlinarith⟩

/-- The recurrence map `gwGameMap χ p q` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_gwGameMap_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) : MapsTo (gwGameMap χ p q) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
  (mapsTo_gwGameMap_Icc_sub χ hpq).mono_right
    (Icc_subset_Icc hpq.p_nonneg (by linarith [hpq.q_nonneg]))

/-- When $\chi(\{0\}) < 1$, `gwGameMap χ p q` maps $(0, 1)$ into $(0, 1)$. -/
theorem mapsTo_gwGameMap_Ioo (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {p q : ℝ} (hpq : MemGameParams p q) :
    MapsTo (gwGameMap χ p q) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := by
  intro x hx
  have hpos := pgf_pos_of_mem_Ioc χ hχ0 ⟨hx.1, hx.2.le⟩
  have hlt := pgf_lt_one_of_mem_Ico χ hχ0 ⟨hx.1.le, hx.2⟩
  have hs := hpq.safe_pos
  rw [mem_Ioo, gwGameMap_apply]; exact ⟨by nlinarith [hpq.p_nonneg], by nlinarith [hpq.q_nonneg]⟩

/-- Continuity of `gwGameMap χ p q` on $[0, 1]$. -/
theorem continuousOn_gwGameMap_Icc (χ : Measure ℕ) [IsFiniteMeasure χ] (p q : ℝ) :
    ContinuousOn (gwGameMap χ p q) (Icc (0 : ℝ) 1) :=
  continuousOn_const.sub (continuousOn_const.mul
    ((continuousOn_pgf_Icc χ).mono (Icc_subset_Icc (by norm_num) le_rfl)))

/-- Strict antitonicity of `gwGameMap χ p q` on $[0, 1]$ whenever $\chi(\{0\}) < 1$. -/
theorem strictAntiOn_gwGameMap_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    StrictAntiOn (gwGameMap χ p q) (Icc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
  rw [gwGameMap_apply, gwGameMap_apply]
  nlinarith [strictMonoOn_pgf_Icc χ hχ0 hx hy hxy, hpq.safe_pos]

/-- Strict positivity $g_{p,q}(0) > p \ge 0$ when $\chi(\{0\}) < 1$. -/
theorem p_lt_gwGameMap_zero (χ : Measure ℕ) (hχ0 : χ.real {0} < 1) {p q : ℝ}
    (hpq : MemGameParams p q) : p < gwGameMap χ p q 0 := by
  rw [gwGameMap_apply, TauCeti.Probability.pgf_zero]; nlinarith [hpq.safe_pos]

/-- Strict positivity $0 < g_{p,q}(0)$ when $\chi(\{0\}) < 1$. -/
theorem gwGameMap_zero_pos (χ : Measure ℕ) (hχ0 : χ.real {0} < 1) {p q : ℝ}
    (hpq : MemGameParams p q) : 0 < gwGameMap χ p q 0 :=
  lt_of_le_of_lt hpq.p_nonneg (p_lt_gwGameMap_zero χ hχ0 hpq)

/-- Boundary evaluation $g_{p,q}(1) = p < 1$. -/
theorem gwGameMap_one (χ : Measure ℕ) [IsProbabilityMeasure χ] (p q : ℝ) :
    gwGameMap χ p q 1 = p := by simp [gwGameMap_apply]

/-- Real analyticity of `gwGameMap χ p q` on $(-1, 1)$. -/
theorem analyticOnNhd_gwGameMap (χ : Measure ℕ) [IsFiniteMeasure χ] (p q : ℝ) :
    AnalyticOnNhd ℝ (gwGameMap χ p q) (Ioo (-1 : ℝ) 1) := by
  rw [funext (gwGameMap_apply χ p q)]
  exact analyticOnNhd_const.sub (analyticOnNhd_const.mul (TauCeti.Probability.analyticOnNhd_pgf χ))

/-- Strict negativity of the derivative of `gwGameMap χ p q` on $(0, 1)$ when $\chi(\{0\}) < 1$. -/
theorem deriv_gwGameMap_neg (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {p q : ℝ} (hpq : MemGameParams p q) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (gwGameMap χ p q) x < 0 := by
  have hpgf : HasDerivAt (TauCeti.Probability.pgf id χ)
      (deriv (TauCeti.Probability.pgf id χ) x) x :=
    (differentiableAt_pgf χ ⟨by linarith [hx.1], hx.2⟩).hasDerivAt
  have hg : HasDerivAt (gwGameMap χ p q)
      (-((1 - p - q) * deriv (TauCeti.Probability.pgf id χ) x)) x := by
    rw [funext (gwGameMap_apply χ p q)]; exact (hpgf.const_mul (1 - p - q)).const_sub (1 - q)
  rw [hg.deriv]; exact neg_lt_zero.mpr (mul_pos hpq.safe_pos (deriv_pgf_pos χ hχ0 hx))

private lemma exists_gwFixedPoint (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    ∃ x ∈ Ioo (0 : ℝ) 1, gwGameMap χ p q x = x := by
  let h : ℝ → ℝ := fun x ↦ gwGameMap χ p q x - x
  have hcont : ContinuousOn h (Icc (0 : ℝ) 1) :=
    (continuousOn_gwGameMap_Icc χ p q).sub continuousOn_id
  have h0 : 0 < h 0 := sub_pos.mpr (gwGameMap_zero_pos χ hχ0 hpq)
  have h1 : h 1 < 0 := by
    change gwGameMap χ p q 1 - 1 < 0; rw [gwGameMap_one]; linarith [hpq.p_lt_one]
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont ⟨h1.le, h0.le⟩
  have hgx : gwGameMap χ p q x = x := sub_eq_zero.mp hxeq
  have hxne0 : x ≠ 0 := by rintro rfl; exact h0.ne' (sub_eq_zero.mpr hgx)
  have hxne1 : x ≠ 1 := by rintro rfl; exact h1.ne (sub_eq_zero.mpr hgx)
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 hxne0.symm, lt_of_le_of_ne hx.2 hxne1⟩, hgx⟩

/-- The unique fixed point $\alpha_{p,q} \in (0, 1)$ of the generating-function recurrence map
`gwGameMap χ p q` when $\chi(\{0\}) < 1$ and $(p, q)$ is an admissible parameter pair. -/
noncomputable def gwFixedPoint (χ : Measure ℕ) (p q : ℝ) : ℝ := by
  classical
  exact if h : ∃ x ∈ Ioo (0 : ℝ) 1, gwGameMap χ p q x = x then h.choose else 0

/-- Definitional unfolding of `gwFixedPoint`. -/
theorem gwFixedPoint_def (χ : Measure ℕ) (p q : ℝ) :
    gwFixedPoint χ p q = by
      classical
      exact if h : ∃ x ∈ Ioo (0 : ℝ) 1, gwGameMap χ p q x = x then h.choose else 0 := by
  classical rfl

/-- Membership `gwFixedPoint χ p q ∈ (0, 1)` under $\chi(\{0\}) < 1$ and `MemGameParams p q`. -/
theorem gwFixedPoint_mem_Ioo (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {p q : ℝ} (hpq : MemGameParams p q) : gwFixedPoint χ p q ∈ Ioo (0 : ℝ) 1 := by
  classical
  have h := exists_gwFixedPoint χ hχ0 hpq
  simp only [gwFixedPoint, h, ↓reduceDIte]; exact h.choose_spec.1

/-- Membership `gwFixedPoint χ p q ∈ [0, 1]` under $\chi(\{0\}) < 1$ and `MemGameParams p q`. -/
theorem gwFixedPoint_mem_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {p q : ℝ} (hpq : MemGameParams p q) : gwFixedPoint χ p q ∈ Icc (0 : ℝ) 1 :=
  Ioo_subset_Icc_self (gwFixedPoint_mem_Ioo χ hχ0 hpq)

/-- Fixed-point equation $g_{p,q}(\alpha_{p,q}) = \alpha_{p,q}$. -/
theorem gwGameMap_gwFixedPoint (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {p q : ℝ} (hpq : MemGameParams p q) :
    gwGameMap χ p q (gwFixedPoint χ p q) = gwFixedPoint χ p q := by
  classical
  have h := exists_gwFixedPoint χ hχ0 hpq
  simp only [gwFixedPoint, h, ↓reduceDIte]; exact h.choose_spec.2

/-- Uniqueness of the fixed point of `gwGameMap χ p q` on $[0, 1]$: any $x \in [0, 1]$ with
$g_{p,q}(x) = x$ equals `gwFixedPoint χ p q`. -/
theorem gwFixedPoint_unique (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {p q : ℝ} (hpq : MemGameParams p q) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hfix : gwGameMap χ p q x = x) : x = gwFixedPoint χ p q := by
  have hα := gwFixedPoint_mem_Icc χ hχ0 hpq
  have hgα := gwGameMap_gwFixedPoint χ hχ0 hpq
  have hanti := strictAntiOn_gwGameMap_Icc χ hχ0 hpq
  rcases lt_trichotomy x (gwFixedPoint χ p q) with hlt | rfl | hgt
  · exfalso; linarith [hanti hx hα hlt]
  · rfl
  · exfalso; linarith [hanti hα hx hgt]

/-- Explicit unfolding of `(gwGameMap χ p q)^[2] x` as `gwGameMap χ p q (gwGameMap χ p q x)`. -/
theorem gwGameMap_iter_two_apply (χ : Measure ℕ) (p q x : ℝ) :
    (gwGameMap χ p q)^[2] x = gwGameMap χ p q (gwGameMap χ p q x) := by rfl

/-- Continuity of `(gwGameMap χ p q)^[2]` on $[0, 1]$. -/
theorem continuousOn_gwGameMap_iter_two_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) :
    ContinuousOn ((gwGameMap χ p q)^[2]) (Icc (0 : ℝ) 1) :=
  (continuousOn_gwGameMap_Icc χ p q).comp (continuousOn_gwGameMap_Icc χ p q)
    (mapsTo_gwGameMap_Icc χ hpq)

/-- Strict monotonicity of `(gwGameMap χ p q)^[2]` on $[0, 1]$ when $\chi(\{0\}) < 1$. -/
theorem strictMonoOn_gwGameMap_iter_two_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    StrictMonoOn ((gwGameMap χ p q)^[2]) (Icc (0 : ℝ) 1) := fun _ hx _ hy hxy ↦
  let hanti := strictAntiOn_gwGameMap_Icc χ hχ0 hpq
  let hmap := mapsTo_gwGameMap_Icc χ hpq
  hanti (hmap hy) (hmap hx) (hanti hx hy hxy)

/-- Lower bound $p \le g_{p,q}^{(2)}(0)$. -/
theorem p_le_gwGameMap_iter_two_zero (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) : p ≤ (gwGameMap χ p q)^[2] 0 := by
  have hle1 := pgf_le_one_of_mem_Icc χ (mapsTo_gwGameMap_Icc χ hpq ⟨le_rfl, by norm_num⟩)
  rw [gwGameMap_iter_two_apply, gwGameMap_apply]; nlinarith [hpq.safe_nonneg]

/-- Strict positivity $0 < g_{p,q}^{(2)}(0)$ when $\chi(\{0\}) < 1$ and `MemGameParams p q`. -/
theorem gwGameMap_iter_two_zero_pos (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    0 < (gwGameMap χ p q)^[2] 0 := by
  rcases eq_or_lt_of_le hpq.p_nonneg with hp0 | hp_pos
  · subst hp0
    have h1 := mapsTo_gwGameMap_Icc_sub χ hpq ⟨le_rfl, by norm_num⟩
    have hlt := pgf_lt_one_of_mem_Ico χ hχ0
      ⟨le_trans hpq.p_nonneg h1.1, lt_of_le_of_lt h1.2 (by linarith [hpq.add_pos])⟩
    rw [gwGameMap_iter_two_apply, gwGameMap_apply]; nlinarith [hpq.q_lt_one]
  · exact lt_of_lt_of_le hp_pos (p_le_gwGameMap_iter_two_zero χ hpq)

/-- Strict upper bound $g_{p,q}^{(2)}(1) < 1$ when $\chi(\{0\}) < 1$ and `MemGameParams p q`. -/
theorem gwGameMap_iter_two_one_lt_one (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    (gwGameMap χ p q)^[2] 1 < 1 := by
  rw [gwGameMap_iter_two_apply, gwGameMap_one, gwGameMap_apply]
  rcases eq_or_lt_of_le hpq.p_nonneg with hp0 | hp_pos
  · nlinarith [hpq.add_pos, pgf_nonneg_of_nonneg χ hpq.p_nonneg, hpq.safe_pos]
  · nlinarith [pgf_pos_of_mem_Ioc χ hχ0 ⟨hp_pos, hpq.p_lt_one.le⟩, hpq.safe_pos, hpq.q_nonneg]

/-- `(gwGameMap χ p q)^[2]` maps $[0, 1]$ into $(0, 1)$ when $\chi(\{0\}) < 1$. -/
theorem mapsTo_gwGameMap_iter_two_Ioo (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    MapsTo ((gwGameMap χ p q)^[2]) (Icc (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := fun x hx ↦
  let hmono := (strictMonoOn_gwGameMap_iter_two_Icc χ hχ0 hpq).monotoneOn
  ⟨(gwGameMap_iter_two_zero_pos χ hχ0 hpq).trans_le (hmono ⟨le_rfl, by norm_num⟩ hx hx.1),
    (hmono hx ⟨by norm_num, le_rfl⟩ hx.2).trans_lt (gwGameMap_iter_two_one_lt_one χ hχ0 hpq)⟩

/-- Real analyticity of `(gwGameMap χ p q)^[2]` on $(0, 1)$ when $\chi(\{0\}) < 1$. -/
theorem analyticOnNhd_gwGameMap_iter_two (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    AnalyticOnNhd ℝ ((gwGameMap χ p q)^[2]) (Ioo (0 : ℝ) 1) := fun x hx ↦
  let hgx := mapsTo_gwGameMap_Ioo χ hχ0 hpq hx
  (analyticOnNhd_gwGameMap χ p q _ ⟨by linarith [hgx.1], hgx.2⟩).comp
    (analyticOnNhd_gwGameMap χ p q x ⟨by linarith [hx.1], hx.2⟩)

/-- Strict positivity of the derivative of `(gwGameMap χ p q)^[2]` on $(0, 1)$ when
$\chi(\{0\}) < 1$. -/
theorem deriv_gwGameMap_iter_two_pos (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < deriv ((gwGameMap χ p q)^[2]) x := by
  have hgx := mapsTo_gwGameMap_Ioo χ hχ0 hpq hx
  have hcomp : HasDerivAt ((gwGameMap χ p q)^[2])
      (deriv (gwGameMap χ p q) (gwGameMap χ p q x) * deriv (gwGameMap χ p q) x) x :=
    (analyticOnNhd_gwGameMap χ p q _ ⟨by linarith [hgx.1], hgx.2⟩).differentiableAt.hasDerivAt.comp
      x (analyticOnNhd_gwGameMap χ p q x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.hasDerivAt
  rw [hcomp.deriv]
  exact mul_pos_of_neg_of_neg (deriv_gwGameMap_neg χ hχ0 hpq hgx) (deriv_gwGameMap_neg χ hχ0 hpq hx)

end AnalyticAndFixedPoint

/-! ### 3. Main theorem for the bond percolation game on rooted Galton–Watson trees -/

section MainBondGW

/-- The transformed bond winning probability $w' = p + (1 - p - q) w$ is a fixed point of
`(gwGameMap χ p q)^[2]`. -/
theorem gwGameMap_iter_two_bondWinTrans (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) :
    (gwGameMap χ p q)^[2] (bondWinTrans χ p q) = bondWinTrans χ p q := by
  have ht := (bondWinByProb_tendsto χ hpq).2.2.2.2.1
  have ht_even := ht.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n (hn : N ≤ n) ↦
    show N ≤ 2 * n by omega⟩)
  have ht_succ := ht.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n (hn : N ≤ n) ↦
    show N ≤ 2 * n + 2 by omega⟩)
  have hlim := (continuousOn_gwGameMap_iter_two_Icc χ hpq _
    (bondWinTrans_mem_Icc χ hpq)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_even
      (Filter.Eventually.of_forall fun n ↦ bondWinByTrans_mem_Icc χ hpq (2 * n)))
  exact tendsto_nhds_unique
    (hlim.congr fun n ↦ (bondWinByTrans_add_two χ hpq (2 * n)).symm) ht_succ

/-- When $\chi(\{0\}) < 1$, the transformed bond winning probability $w'$ lies in $(0, 1)$. -/
theorem bondWinTrans_mem_Ioo (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {p q : ℝ} (hpq : MemGameParams p q) : bondWinTrans χ p q ∈ Ioo (0 : ℝ) 1 := by
  rw [← gwGameMap_iter_two_bondWinTrans χ hpq]
  exact mapsTo_gwGameMap_iter_two_Ioo χ hχ0 hpq (bondWinTrans_mem_Icc χ hpq)

/-- Least fixed-point characterization on $[0, 1]$: $w'$ is the smallest element of
$\{x \in [0, 1] \mid g_{p,q}^{(2)}(x) = x\}$. -/
theorem isLeast_bondWinTrans_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {p q : ℝ} (hpq : MemGameParams p q) :
    IsLeast {x ∈ Icc (0 : ℝ) 1 | (gwGameMap χ p q)^[2] x = x} (bondWinTrans χ p q) := by
  refine ⟨⟨bondWinTrans_mem_Icc χ hpq, gwGameMap_iter_two_bondWinTrans χ hpq⟩, ?_⟩
  rintro γ ⟨hγ, hfix⟩
  have hmono := (strictMonoOn_gwGameMap_iter_two_Icc χ hχ0 hpq).monotoneOn
  have hle_even : ∀ n : ℕ, bondWinByTrans χ p q (2 * n) ≤ γ := fun n ↦ by
    induction n with
    | zero =>
      simp only [Nat.mul_zero, bondWinByTrans_zero]
      exact (p_le_gwGameMap_iter_two_zero χ hpq).trans
        ((hmono ⟨le_rfl, by norm_num⟩ hγ hγ.1).trans hfix.le)
    | succ n ih =>
      rw [Nat.mul_add, Nat.mul_one, bondWinByTrans_add_two χ hpq (2 * n), ← hfix]
      exact hmono (bondWinByTrans_mem_Icc χ hpq (2 * n)) hγ ih
  exact le_of_tendsto ((bondWinByProb_tendsto χ hpq).2.2.2.2.1.comp
    (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n (hn : N ≤ n) ↦ show N ≤ 2 * n by omega⟩))
    (Filter.Eventually.of_forall hle_even)

/-- Least positive fixed-point characterization: $w'$ is the smallest element of
$\{x \in (0, 1] \mid g_{p,q}^{(2)}(x) = x\}$. -/
theorem isLeast_bondWinTrans_pos (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {p q : ℝ} (hpq : MemGameParams p q) :
    IsLeast {x ∈ Ioc (0 : ℝ) 1 | (gwGameMap χ p q)^[2] x = x} (bondWinTrans χ p q) := by
  have hl := isLeast_bondWinTrans_Icc χ hχ0 hpq
  have hw := bondWinTrans_mem_Ioo χ hχ0 hpq
  exact ⟨⟨⟨hw.1, hw.2.le⟩, hl.1.2⟩, fun γ hγ ↦ hl.2 ⟨⟨hγ.1.1.le, hγ.1.2⟩, hγ.2⟩⟩

/-- Relation between transformed losing and winning probabilities in the bond percolation game:
$\ell' = (1 - q) - g_{p,q}(w')$. -/
theorem bondLoseTrans_eq (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) :
    bondLoseTrans χ p q = (1 - q) - gwGameMap χ p q (bondWinTrans χ p q) := by
  have ht := bondWinByProb_tendsto χ hpq
  have ht_succ := (Filter.tendsto_add_atTop_iff_nat 1).mpr ht.2.2.2.2.2.1
  have hlim := (tendsto_const_nhds (x := 1 - q)).sub ((continuousOn_gwGameMap_Icc χ p q _
    (bondWinTrans_mem_Icc χ hpq)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht.2.2.2.2.1
      (Filter.Eventually.of_forall fun n ↦ bondWinByTrans_mem_Icc χ hpq n)))
  exact tendsto_nhds_unique (ht_succ.congr (bondLoseByTrans_succ χ hpq)) hlim

/-- Equivalence between zero draw probability in the bond percolation game and $w'$ being the
unique fixed point $\alpha_{p,q}$ of $g_{p,q}$. -/
theorem bondDrawProb_eq_zero_iff_fixedPoint_gwGameMap (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    bondDrawProb χ p q = 0 ↔ bondWinTrans χ p q = gwFixedPoint χ p q := by
  have ht := bondWinByProb_tendsto χ hpq
  have hs := hpq.safe_pos
  have hdraw : bondDrawProb χ p q = 0 ↔ bondWinProb χ p q + bondLoseProb χ p q = 1 := by
    rw [ht.2.2.2.2.2.2.2.2.2]; constructor <;> intro h <;> linarith
  have htrans : bondWinProb χ p q + bondLoseProb χ p q = 1 ↔
      bondWinTrans χ p q + bondLoseTrans χ p q = 1 - q := by
    rw [bondWinTrans_def, bondLoseTrans_def]
    refine ⟨fun h ↦ by linear_combination (1 - p - q) * h, fun h ↦ ?_⟩
    exact mul_left_cancel₀ hs.ne' (by linarith)
  have hfix : bondWinTrans χ p q + bondLoseTrans χ p q = 1 - q ↔
      gwGameMap χ p q (bondWinTrans χ p q) = bondWinTrans χ p q := by
    rw [bondLoseTrans_eq χ hpq]; constructor <;> intro h <;> linarith
  rw [hdraw, htrans, hfix]
  refine ⟨fun h ↦ gwFixedPoint_unique χ hχ0 hpq (bondWinTrans_mem_Icc χ hpq) h, fun h ↦ ?_⟩
  rw [h, gwGameMap_gwFixedPoint χ hχ0 hpq]

/-- The minimum positive fixed point $w'$ of $g_{p,q}^{(2)}$ equals $\alpha_{p,q}$ if and only if
$g_{p,q}^{(2)}$ has a unique fixed point in $[0, 1]$. -/
theorem bondWinTrans_eq_gwFixedPoint_iff (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    bondWinTrans χ p q = gwFixedPoint χ p q ↔
      ∃! x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ (gwGameMap χ p q)^[2] x = x := by
  have hl := isLeast_bondWinTrans_Icc χ hχ0 hpq
  have hα_mem := gwFixedPoint_mem_Icc χ hχ0 hpq
  have hα_fix : (gwGameMap χ p q)^[2] (gwFixedPoint χ p q) = gwFixedPoint χ p q := by
    rw [gwGameMap_iter_two_apply, gwGameMap_gwFixedPoint χ hχ0 hpq,
      gwGameMap_gwFixedPoint χ hχ0 hpq]
  refine ⟨fun heq ↦ ⟨gwFixedPoint χ p q, ⟨hα_mem, hα_fix⟩, fun β ⟨hβ_mem, hβ_fix⟩ ↦ ?_⟩,
    fun ⟨_, _, huniq⟩ ↦ (huniq _ hl.1).trans (huniq _ ⟨hα_mem, hα_fix⟩).symm⟩
  rcases eq_or_lt_of_le (heq ▸ hl.2 ⟨hβ_mem, hβ_fix⟩) with rfl | hlt
  · rfl
  · exfalso
    have hgβ_lt : gwGameMap χ p q β < gwFixedPoint χ p q := by
      have h := strictAntiOn_gwGameMap_Icc χ hχ0 hpq hα_mem hβ_mem hlt
      rwa [gwGameMap_gwFixedPoint χ hχ0 hpq] at h
    have hgβ_fix : (gwGameMap χ p q)^[2] (gwGameMap χ p q β) = gwGameMap χ p q β := by
      rw [← Function.iterate_succ_apply (gwGameMap χ p q) 2 β,
        Function.iterate_succ_apply' (gwGameMap χ p q) 2 β, hβ_fix]
    linarith [show gwFixedPoint χ p q ≤ gwGameMap χ p q β from
      heq ▸ hl.2 ⟨mapsTo_gwGameMap_Icc χ hpq hβ_mem, hgβ_fix⟩]

/-- Necessary and sufficient condition for the bond percolation game on $T_\chi$ to draw with
probability $0$: `(gwGameMap χ p q)^[2]` has a unique fixed point in $[0, 1]$. -/
theorem bondDrawProb_eq_zero_iff (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {p q : ℝ} (hpq : MemGameParams p q) :
    bondDrawProb χ p q = 0 ↔ ∃! x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ (gwGameMap χ p q)^[2] x = x :=
  (bondDrawProb_eq_zero_iff_fixedPoint_gwGameMap χ hχ0 hpq).trans
    (bondWinTrans_eq_gwFixedPoint_iff χ hχ0 hpq)

/-- Main theorem for the bond percolation game on $T_\chi$:
(i) $w' = p + (1 - p - q) w$ is the least positive fixed point of $g_{p,q}^{(2)}$;
(ii) $\ell' = (1 - p - q) \ell = (1 - q) - g_{p,q}(w')$;
(iii) $\mathbb{P}(\phi \in D) = 0$ iff $g_{p,q}^{(2)}$ has a unique fixed point in $[0, 1]$. -/
theorem main_gw_bond (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {p q : ℝ} (hpq : MemGameParams p q) :
    IsLeast {x ∈ Ioc (0 : ℝ) 1 | (gwGameMap χ p q)^[2] x = x} (bondWinTrans χ p q) ∧
      bondLoseTrans χ p q = (1 - q) - gwGameMap χ p q (bondWinTrans χ p q) ∧
      (bondDrawProb χ p q = 0 ↔ ∃! x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ (gwGameMap χ p q)^[2] x = x) :=
  ⟨isLeast_bondWinTrans_pos χ hχ0 hpq, bondLoseTrans_eq χ hpq,
    bondDrawProb_eq_zero_iff χ hχ0 hpq⟩

end MainBondGW

/-! ### 4. Site percolation game recurrences, bond–site bridge, and main site theorem -/

section MainSiteGW

/-- Deterministic assignment of vertex labels $\widetilde{\omega}$ induced by directed-edge
labels $\omega$: the root is `.safe`, and each non-root child $u \mathbin{++} [i]$ inherits the
label $\omega(u, i)$ of its incoming directed edge. -/
def edgeToSiteLabels (ω : List ℕ × ℕ → PercolationLabel) : List ℕ → PercolationLabel
  | [] => .safe
  | i :: u => ω ((i :: u).dropLast, (i :: u).getLast (List.cons_ne_nil i u))

/-- At the root $[]$, `edgeToSiteLabels ω [] = .safe`. -/
@[simp, grind =]
theorem edgeToSiteLabels_nil (ω : List ℕ × ℕ → PercolationLabel) :
    edgeToSiteLabels ω [] = .safe := by rfl

/-- On any child vertex $u \mathbin{++} [i]$, `edgeToSiteLabels ω (u ++ [i]) = ω (u, i)`. -/
@[simp, grind =]
theorem edgeToSiteLabels_append_singleton (ω : List ℕ × ℕ → PercolationLabel) (u : List ℕ)
    (i : ℕ) : edgeToSiteLabels ω (u ++ [i]) = ω (u, i) := by
  have hne : u ++ [i] ≠ [] := List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil i [])
  cases hkl : u ++ [i] with
  | nil => exact (hne hkl).elim
  | cons k l =>
    have hd : (k :: l).dropLast = u := by
      have : (u ++ [i]).dropLast = u := by simp
      rwa [hkl] at this
    have hg : (k :: l).getLast (List.cons_ne_nil k l) = i := by
      have : (u ++ [i]).getLast hne = i := by simp
      simpa [hkl] using this
    dsimp only [edgeToSiteLabels]; rw [hd, hg]

/-- Deterministic bond–site equivalence for winning from the root:
$[] \in \widetilde{W}(\tau, \widetilde{\omega}) \iff [] \in W(\tau, \omega)$. -/
theorem nil_mem_siteWin_edgeToSiteLabels_iff (τ : List ℕ → ℕ)
    (ω : List ℕ × ℕ → PercolationLabel) :
    [] ∈ siteWin τ (edgeToSiteLabels ω) ↔ [] ∈ bondWin τ ω := by
  rw [mem_siteWin_iff_bondWin, edgeToSiteLabels_nil]
  simp only [reduceCtorEq, true_and, false_or]
  rw [show (fun p : List ℕ × ℕ ↦ edgeToSiteLabels ω (p.1 ++ [p.2])) = ω from
    funext fun p ↦ edgeToSiteLabels_append_singleton ω p.1 p.2]

/-- Deterministic bond–site equivalence for losing from the root:
$[] \in \widetilde{L}(\tau, \widetilde{\omega}) \iff [] \in L(\tau, \omega)$. -/
theorem nil_mem_siteLose_edgeToSiteLabels_iff (τ : List ℕ → ℕ)
    (ω : List ℕ × ℕ → PercolationLabel) :
    [] ∈ siteLose τ (edgeToSiteLabels ω) ↔ [] ∈ bondLose τ ω := by
  rw [mem_siteLose_iff_bondLose, edgeToSiteLabels_nil]
  simp only [reduceCtorEq, true_and, false_or]
  rw [show (fun p : List ℕ × ℕ ↦ edgeToSiteLabels ω (p.1 ++ [p.2])) = ω from
    funext fun p ↦ edgeToSiteLabels_append_singleton ω p.1 p.2]

/-- Deterministic bond–site equivalence for a draw from the root:
$[] \in \widetilde{D}(\tau, \widetilde{\omega}) \iff [] \in D(\tau, \omega)$. -/
theorem nil_mem_siteDraw_edgeToSiteLabels_iff (τ : List ℕ → ℕ)
    (ω : List ℕ × ℕ → PercolationLabel) :
    [] ∈ siteDraw τ (edgeToSiteLabels ω) ↔ [] ∈ bondDraw τ ω := by
  rw [mem_siteDraw_iff_bondDraw, edgeToSiteLabels_nil]; simp only [true_and]
  rw [show (fun p : List ℕ × ℕ ↦ edgeToSiteLabels ω (p.1 ++ [p.2])) = ω from
    funext fun p ↦ edgeToSiteLabels_append_singleton ω p.1 p.2]

private def vertexRootChildrenEquiv : Unit ⊕ (ℕ × List ℕ) ≃ List ℕ where
  toFun := Sum.elim (fun _ ↦ []) fun p ↦ p.1 :: p.2
  invFun | [] => .inl () | i :: u => .inr (i, u)
  left_inv := by rintro (⟨⟩ | ⟨i, u⟩) <;> rfl
  right_inv := by rintro (_ | ⟨i, u⟩) <;> rfl

private lemma measurePreserving_vertexRootChildrenSplit (μ : Measure PercolationLabel)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun ω : List ℕ → PercolationLabel ↦
        (ω [], fun i : ℕ ↦ fun u : List ℕ ↦ ω (i :: u)))
      (Measure.infinitePi fun _ : List ℕ ↦ μ)
      (μ.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ ↦ μ)) := by
  have heval : MeasurePreserving (fun f : Unit → PercolationLabel ↦ f ())
      (Measure.infinitePi fun _ : Unit ↦ μ) μ :=
    ⟨measurable_pi_apply (), Measure.infinitePi_map_eval _ ()⟩
  have hcurry : MeasurePreserving (MeasurableEquiv.curry ℕ (List ℕ) PercolationLabel)
      (Measure.infinitePi fun _ : ℕ × List ℕ ↦ μ)
      (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ ↦ μ) :=
    ⟨(MeasurableEquiv.curry ℕ (List ℕ) PercolationLabel).measurable,
      Measure.infinitePi_map_curry fun _ _ ↦ μ⟩
  exact (heval.prod hcurry).comp (measurePreserving_infinitePi_sumEquiv μ vertexRootChildrenEquiv)

private def siteSubtreeSplit
    (x : (List ℕ → ℕ) × (List ℕ → PercolationLabel)) :
    PercolationLabel × (ℕ × (ℕ → (List ℕ → ℕ) × (List ℕ → PercolationLabel))) :=
  (x.2 [], (x.1 [], fun i : ℕ ↦ (ulamHarrisShift [i] x.1, fun u ↦ x.2 (i :: u))))

private lemma measurePreserving_siteSubtreeSplit (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) :
    MeasurePreserving siteSubtreeSplit (siteGameMeasure χ p q)
      ((labelMeasure p q).prod
        (χ.prod (Measure.infinitePi fun _ : ℕ ↦ siteGameMeasure χ p q))) := by
  have := hpq.isProbabilityMeasure_labelMeasure
  have := isProbabilityMeasure_siteGameMeasure χ hpq
  have h12 := (measurePreserving_gwRootShift χ).prod
    (measurePreserving_vertexRootChildrenSplit (labelMeasure p q))
  have hrearr := measurePreserving_interleave χ
    (Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure χ) (labelMeasure p q)
    (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ ↦ labelMeasure p q)
  have hswap := measurePreserving_prodSwapLeft χ (labelMeasure p q)
    ((Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure χ).prod
      (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ ↦ labelMeasure p q))
  have hzip := (MeasurePreserving.id (labelMeasure p q)).prod
    ((MeasurePreserving.id χ).prod (measurePreserving_infinitePi_zip (gwTreeMeasure χ)
      (Measure.infinitePi fun _ : List ℕ ↦ labelMeasure p q)))
  exact (hzip.comp (hswap.comp hrearr)).comp h12

/-- Direct site-game winning recurrence:
$\widetilde{w}_{n+1} = (1 - q) - (1 - p - q) G_\chi(1 - \widetilde{\ell}_n)$ for all
$n \in \mathbb{N}$. -/
theorem siteWinByProb_succ (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) (n : ℕ) :
    siteWinByProb χ p q (n + 1) =
      (1 - q) - (1 - p - q) * TauCeti.Probability.pgf id χ (1 - siteLoseByProb χ p q n) := by
  have := isProbabilityMeasure_siteGameMeasure χ hpq
  have := hpq.isProbabilityMeasure_labelMeasure
  let L : Set ((List ℕ → ℕ) × (List ℕ → PercolationLabel)) := {y | [] ∈ siteLoseBy y.1 y.2 n}
  have hLm : MeasurableSet L := measurableSet_siteLoseBy [] n
  let E : Set (ℕ × (ℕ → (List ℕ → ℕ) × (List ℕ → PercolationLabel))) :=
    {u | ∀ i : Fin u.1, u.2 i.val ∈ Lᶜ}
  have hEm : MeasurableSet E := measurableSet_forall_fin hLm.compl
  have hset : {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
      [] ∈ siteWinBy x.1 x.2 (n + 1)} =
      siteSubtreeSplit ⁻¹' (({PercolationLabel.trap} ×ˢ univ) ∪
        ({PercolationLabel.safe} ×ˢ Eᶜ)) := by
    ext ⟨τ, ω⟩
    simp only [mem_ofPred_eq, mem_preimage, siteSubtreeSplit, mem_union, mem_prod,
      mem_singleton_iff, mem_univ, and_true, mem_compl_iff, E, L]
    rw [mem_siteWinBy_succ_iff]
    refine or_congr_right (and_congr_right fun _ ↦ ?_); push Not
    exact exists_congr fun i ↦ mem_siteLoseBy_iff_root_shift τ ω [i.val] n
  rw [siteWinByProb_def, hset,
    measureReal_preimage_eq (measurePreserving_siteSubtreeSplit χ hpq)
      (measurableSet_label_union_safe _ hEm.compl),
    measureReal_label_union_safe _ hpq (by decide) hEm.compl, labelMeasure_real_trap hpq.p_nonneg,
    probReal_compl_eq_one_sub hEm, measureReal_forall_fin_eq_pgf χ _ hLm.compl,
    probReal_compl_eq_one_sub hLm, ← siteLoseByProb_def]
  ring

/-- Direct site-game losing recurrence:
$\widetilde{\ell}_{n+1} = q + (1 - p - q) G_\chi(\widetilde{w}_n)$ for all $n \in \mathbb{N}$. -/
theorem siteLoseByProb_succ (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) (n : ℕ) :
    siteLoseByProb χ p q (n + 1) =
      q + (1 - p - q) * TauCeti.Probability.pgf id χ (siteWinByProb χ p q n) := by
  have := isProbabilityMeasure_siteGameMeasure χ hpq
  have := hpq.isProbabilityMeasure_labelMeasure
  let W : Set ((List ℕ → ℕ) × (List ℕ → PercolationLabel)) := {y | [] ∈ siteWinBy y.1 y.2 n}
  have hWm : MeasurableSet W := measurableSet_siteWinBy [] n
  let E : Set (ℕ × (ℕ → (List ℕ → ℕ) × (List ℕ → PercolationLabel))) :=
    {u | ∀ i : Fin u.1, u.2 i.val ∈ W}
  have hEm : MeasurableSet E := measurableSet_forall_fin hWm
  have hset : {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
      [] ∈ siteLoseBy x.1 x.2 (n + 1)} =
      siteSubtreeSplit ⁻¹' (({PercolationLabel.target} ×ˢ univ) ∪
        ({PercolationLabel.safe} ×ˢ E)) := by
    ext ⟨τ, ω⟩
    simp only [mem_ofPred_eq, mem_preimage, siteSubtreeSplit, mem_union, mem_prod,
      mem_singleton_iff, mem_univ, and_true, E, W]
    rw [mem_siteLoseBy_succ_iff]
    exact or_congr_right (and_congr_right fun _ ↦
      forall_congr' fun i ↦ mem_siteWinBy_iff_root_shift τ ω [i.val] n)
  rw [siteLoseByProb_def, hset,
    measureReal_preimage_eq (measurePreserving_siteSubtreeSplit χ hpq)
      (measurableSet_label_union_safe _ hEm),
    measureReal_label_union_safe _ hpq (by decide) hEm, labelMeasure_real_target hpq.q_nonneg,
    measureReal_forall_fin_eq_pgf χ _ hWm, ← siteWinByProb_def]

/-- Direct two-step site-game recurrence $\widetilde{w}_{n+2} = g_{p,q}^{(2)}(\widetilde{w}_n)$ for
all $n \in \mathbb{N}$. -/
theorem siteWinByProb_add_two (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) (n : ℕ) :
    siteWinByProb χ p q (n + 2) = (gwGameMap χ p q)^[2] (siteWinByProb χ p q n) := by
  rw [gwGameMap_iter_two_apply, gwGameMap_apply, gwGameMap_apply,
    siteWinByProb_succ χ hpq (n + 1), siteLoseByProb_succ χ hpq n]
  congr 3; ring

private def siteSplitEquiv : Unit ⊕ (List ℕ × ℕ) ≃ List ℕ where
  toFun := Sum.elim (fun _ ↦ []) fun p ↦ p.1 ++ [p.2]
  invFun w := if h : w = [] then .inl () else .inr (w.dropLast, w.getLast h)
  left_inv
    | .inl () => rfl
    | .inr p => by
      dsimp only
      have hne : p.1 ++ [p.2] ≠ [] :=
        List.append_ne_nil_of_right_ne_nil p.1 (List.cons_ne_nil _ _)
      split_ifs with h
      · exact (hne h).elim
      · simp
  right_inv
    | [] => rfl
    | i :: u => by simp [List.dropLast_append_getLast]

private def siteRootSplit
    (x : (List ℕ → ℕ) × (List ℕ → PercolationLabel)) :
    PercolationLabel × ((List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel)) :=
  (x.2 [], (x.1, fun p ↦ x.2 (p.1 ++ [p.2])))

private lemma measurePreserving_siteRootSplit (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) :
    MeasurePreserving siteRootSplit (siteGameMeasure χ p q)
      ((labelMeasure p q).prod (bondGameMeasure χ p q)) := by
  have := hpq.isProbabilityMeasure_labelMeasure
  have := isProbabilityMeasure_bondGameMeasure χ hpq
  have heval : MeasurePreserving (fun f : Unit → PercolationLabel ↦ f ())
      (Measure.infinitePi fun _ : Unit ↦ labelMeasure p q) (labelMeasure p q) :=
    ⟨measurable_pi_apply (), Measure.infinitePi_map_eval _ ()⟩
  have hsplit_lbl := (heval.prod (MeasurePreserving.id _)).comp
    (measurePreserving_infinitePi_sumEquiv (labelMeasure p q) siteSplitEquiv)
  exact (measurePreserving_prodSwapLeft (gwTreeMeasure χ) (labelMeasure p q)
    (Measure.infinitePi fun _ : List ℕ × ℕ ↦ labelMeasure p q)).comp
    ((MeasurePreserving.id (gwTreeMeasure χ)).prod hsplit_lbl)

/-- Bridge identity for the infinite-horizon site winning probability:
$\widetilde{w} = p + (1 - p - q) w = w'$. -/
theorem siteWinProb_eq_bondWinTrans (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) : siteWinProb χ p q = bondWinTrans χ p q := by
  have := isProbabilityMeasure_bondGameMeasure χ hpq
  have := isProbabilityMeasure_siteGameMeasure χ hpq
  let S : Set (PercolationLabel × ((List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel))) :=
    ({PercolationLabel.trap} ×ˢ univ) ∪
      ({PercolationLabel.safe} ×ˢ {y | [] ∈ bondWin y.1 y.2})
  have hset : {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) | [] ∈ siteWin x.1 x.2} =
      siteRootSplit ⁻¹' S := by
    ext ⟨τ, ω⟩
    simp only [mem_ofPred_eq, mem_preimage, siteRootSplit, S, mem_union, mem_prod,
      mem_singleton_iff, mem_univ, and_true, mem_siteWin_iff_bondWin]
  rw [siteWinProb_def, hset,
    measureReal_preimage_eq (measurePreserving_siteRootSplit χ hpq)
      (measurableSet_label_union_safe _ (measurableSet_bondWin [])),
    measureReal_label_union_safe _ hpq (by decide) (measurableSet_bondWin []),
    labelMeasure_real_trap hpq.p_nonneg, ← bondWinProb_def, ← bondWinTrans_def]

/-- Bridge identity for the infinite-horizon site losing probability:
$\widetilde{\ell} = q + (1 - p - q) \ell$. -/
theorem siteLoseProb_eq_bondLoseProb (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) :
    siteLoseProb χ p q = q + (1 - p - q) * bondLoseProb χ p q := by
  have := isProbabilityMeasure_bondGameMeasure χ hpq
  have := isProbabilityMeasure_siteGameMeasure χ hpq
  let S : Set (PercolationLabel × ((List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel))) :=
    ({PercolationLabel.target} ×ˢ univ) ∪
      ({PercolationLabel.safe} ×ˢ {y | [] ∈ bondLose y.1 y.2})
  have hset : {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) | [] ∈ siteLose x.1 x.2} =
      siteRootSplit ⁻¹' S := by
    ext ⟨τ, ω⟩
    simp only [mem_ofPred_eq, mem_preimage, siteRootSplit, S, mem_union, mem_prod,
      mem_singleton_iff, mem_univ, and_true, mem_siteLose_iff_bondLose]
  rw [siteLoseProb_def, hset,
    measureReal_preimage_eq (measurePreserving_siteRootSplit χ hpq)
      (measurableSet_label_union_safe _ (measurableSet_bondLose [])),
    measureReal_label_union_safe _ hpq (by decide) (measurableSet_bondLose []),
    labelMeasure_real_target hpq.q_nonneg, ← bondLoseProb_def]

/-- Bridge identity for the infinite-horizon site draw probability:
$\mathbb{P}(\phi \in \widetilde{D}) = (1 - p - q) \mathbb{P}(\phi \in D)$. -/
theorem siteDrawProb_eq_bondDrawProb (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) :
    siteDrawProb χ p q = (1 - p - q) * bondDrawProb χ p q := by
  rw [(siteWinByProb_tendsto χ hpq).2.2.2.2.2.2.2,
    (bondWinByProb_tendsto χ hpq).2.2.2.2.2.2.2.2.2, siteWinProb_eq_bondWinTrans χ hpq,
    bondWinTrans_def, siteLoseProb_eq_bondLoseProb χ hpq]
  ring

/-- The site percolation game and bond percolation game have zero draw probability for the exact
same parameter pairs $(p, q)$. -/
theorem siteDrawProb_eq_zero_iff_bondDrawProb_eq_zero (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) : siteDrawProb χ p q = 0 ↔ bondDrawProb χ p q = 0 := by
  rw [siteDrawProb_eq_bondDrawProb χ hpq, mul_eq_zero]; exact or_iff_right hpq.safe_pos.ne'

/-- Main theorem for the site percolation game on $T_\chi$:
(i) $\widetilde{w}$ is the least positive fixed point of $g_{p,q}^{(2)}$;
(ii) $\widetilde{\ell} = q + (1 - p - q) G_\chi(\widetilde{w})$;
(iii) $\mathbb{P}(\phi \in \widetilde{D}) = 0$ iff $g_{p,q}^{(2)}$ has a unique fixed point in
$[0, 1]$. -/
theorem main_gw_site (χ : Measure ℕ) [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1)
    {p q : ℝ} (hpq : MemGameParams p q) :
    IsLeast {x ∈ Ioc (0 : ℝ) 1 | (gwGameMap χ p q)^[2] x = x} (siteWinProb χ p q) ∧
      siteLoseProb χ p q =
        q + (1 - p - q) * TauCeti.Probability.pgf id χ (siteWinProb χ p q) ∧
      (siteDrawProb χ p q = 0 ↔ ∃! x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ (gwGameMap χ p q)^[2] x = x) := by
  have hbond := main_gw_bond χ hχ0 hpq
  rw [siteWinProb_eq_bondWinTrans χ hpq, siteLoseProb_eq_bondLoseProb χ hpq,
    siteDrawProb_eq_zero_iff_bondDrawProb_eq_zero χ hpq]
  refine ⟨hbond.1, ?_, hbond.2.2⟩
  have h2 := hbond.2.1; rw [bondLoseTrans_def, gwGameMap_apply] at h2; linarith

end MainSiteGW

/-! ### 5. General derivative and inflection criterion for zero-draw regimes -/

section GenTech

/-- If $\frac{d}{dx} g_{p,q}^{(2)}(x) \le 1$ throughout $(0, 1)$, then $g_{p,q}^{(2)}$ has a
unique fixed point in $[0, 1]$. -/
theorem unique_fixedPoint_of_deriv_le_one (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, deriv ((gwGameMap χ p q)^[2]) x ≤ 1) :
    ∃! x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ (gwGameMap χ p q)^[2] x = x := by
  refine ⟨bondWinTrans χ p q,
    ⟨bondWinTrans_mem_Icc χ hpq, gwGameMap_iter_two_bondWinTrans χ hpq⟩, fun β ⟨hβ, hfix⟩ ↦ ?_⟩
  let a := bondWinTrans χ p q
  have ha_mem : a ∈ Ioo (0 : ℝ) 1 := bondWinTrans_mem_Ioo χ hχ0 hpq
  rcases eq_or_lt_of_le ((isLeast_bondWinTrans_Icc χ hχ0 hpq).2 ⟨hβ, hfix⟩) with rfl | hlt
  · rfl
  · exfalso
    have hβ_lt1 : β < 1 := lt_of_le_of_ne hβ.2 fun h1 ↦ by
      linarith [gwGameMap_iter_two_one_lt_one χ hχ0 hpq, h1 ▸ hfix]
    have hβ_mem : β ∈ Ioo (0 : ℝ) 1 := ⟨ha_mem.1.trans hlt, hβ_lt1⟩
    let h : ℝ → ℝ := fun x ↦ (gwGameMap χ p q)^[2] x - x
    have hcont : ContinuousOn h (Icc (0 : ℝ) 1) :=
      (continuousOn_gwGameMap_iter_two_Icc χ hpq).sub continuousOn_id
    have hdiff_pt : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ ((gwGameMap χ p q)^[2]) x :=
      fun x hx ↦ (analyticOnNhd_gwGameMap_iter_two χ hχ0 hpq x hx).differentiableAt
    have hdiff : DifferentiableOn ℝ h (interior (Icc (0 : ℝ) 1)) := by
      rw [interior_Icc]
      exact fun x hx ↦ ((hdiff_pt x hx).fun_sub differentiableAt_id).differentiableWithinAt
    have hnonpos : ∀ x ∈ interior (Icc (0 : ℝ) 1), deriv h x ≤ 0 := by
      rw [interior_Icc]; intro x hx
      have hsub : deriv h x = deriv ((gwGameMap χ p q)^[2]) x - 1 :=
        ((hdiff_pt x hx).hasDerivAt.fun_sub (hasDerivAt_id x)).deriv
      linarith [hderiv x hx]
    have hanti : AntitoneOn h (Icc (0 : ℝ) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont hdiff hnonpos
    have ha0 : h a = 0 := sub_eq_zero.mpr (gwGameMap_iter_two_bondWinTrans χ hpq)
    have hβ0 : h β = 0 := sub_eq_zero.mpr hfix
    have hzero_on : ∀ x ∈ Ioo a β, h x = 0 := fun x hx ↦ by
      have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨(ha_mem.1.trans hx.1).le, (hx.2.trans hβ_mem.2).le⟩
      linarith [hanti hxIcc hβ hx.2.le, hanti (Ioo_subset_Icc_self ha_mem) hxIcc hx.1.le]
    have han : AnalyticOnNhd ℝ h (Ioo (0 : ℝ) 1) :=
      (analyticOnNhd_gwGameMap_iter_two χ hχ0 hpq).sub analyticOnNhd_id
    let z₀ : ℝ := (a + β) / 2
    have hz₀_ab : z₀ ∈ Ioo a β := ⟨by dsimp only [z₀]; linarith, by dsimp only [z₀]; linarith⟩
    have hz₀_01 : z₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp only [z₀]; linarith [ha_mem.1], by dsimp only [z₀]; linarith [hβ_mem.2]⟩
    have heq_on : EqOn h 0 (Ioo (0 : ℝ) 1) :=
      han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hz₀_01
        (Filter.eventually_of_mem (Ioo_mem_nhds hz₀_ab.1 hz₀_ab.2) hzero_on)
    have hseq : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hmem_seq : ∀ n : ℕ, (1 : ℝ) / (n + 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
      have hn : (0 : ℝ) < n + 2 := by positivity
      exact ⟨one_div_pos.mpr hn, (div_lt_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hlim_zero : Filter.Tendsto (fun n : ℕ ↦ h ((1 : ℝ) / (n + 2 : ℝ))) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n ↦ (heq_on (hmem_seq n)).symm
    have hlim_h0 : Filter.Tendsto (fun n : ℕ ↦ h ((1 : ℝ) / (n + 2 : ℝ))) Filter.atTop (𝓝 (h 0)) :=
      (hcont 0 ⟨le_rfl, by norm_num⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Filter.Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hmem_seq n)))
    have hh0 : (gwGameMap χ p q)^[2] 0 - 0 = 0 := tendsto_nhds_unique hlim_h0 hlim_zero
    linarith [gwGameMap_iter_two_zero_pos χ hχ0 hpq]

/-- If $\frac{d}{dx} g_{p,q}^{(2)}(x) \le 1$ on $(0, 1)$, then the bond percolation game draws
with probability $0$. -/
theorem bondDrawProb_eq_zero_of_deriv_le_one (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, deriv ((gwGameMap χ p q)^[2]) x ≤ 1) :
    bondDrawProb χ p q = 0 :=
  (bondDrawProb_eq_zero_iff χ hχ0 hpq).mpr (unique_fixedPoint_of_deriv_le_one χ hχ0 hpq hderiv)

/-- Upper bound $w' \le x_0$ whenever $x_0 \in [0, 1]$ satisfies $g_{p,q}^{(2)}(x_0) \le x_0$. -/
theorem bondWinTrans_le_of_gwGameMap_iter_two_le (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hle : (gwGameMap χ p q)^[2] x₀ ≤ x₀) :
    bondWinTrans χ p q ≤ x₀ := by
  let h : ℝ → ℝ := fun x ↦ (gwGameMap χ p q)^[2] x - x
  have hcont : ContinuousOn h (Icc (0 : ℝ) x₀) :=
    ((continuousOn_gwGameMap_iter_two_Icc χ hpq).mono (Icc_subset_Icc_right hx₀.2)).sub
      continuousOn_id
  obtain ⟨γ, hγ, hγeq⟩ := intermediate_value_Icc' hx₀.1 hcont
    ⟨sub_nonpos.mpr hle, sub_nonneg.mpr (gwGameMap_iter_two_zero_pos χ hχ0 hpq).le⟩
  exact ((isLeast_bondWinTrans_Icc χ hχ0 hpq).2
    ⟨⟨hγ.1, hγ.2.trans hx₀.2⟩, sub_eq_zero.mp hγeq⟩).trans hγ.2

/-- Strict lower bound $x_0 < \alpha_{p,q}$ whenever $x_0 \in [0, 1]$ satisfies
$x_0 < g_{p,q}(x_0)$. -/
theorem lt_gwFixedPoint_of_lt_gwGameMap (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hlt : x₀ < gwGameMap χ p q x₀) :
    x₀ < gwFixedPoint χ p q := by
  by_contra hle; push Not at hle
  have hmap := (strictAntiOn_gwGameMap_Icc χ hχ0 hpq).antitoneOn
    (gwFixedPoint_mem_Icc χ hχ0 hpq) hx₀ hle
  rw [gwGameMap_gwFixedPoint χ hχ0 hpq] at hmap; linarith

/-- General inflection-point criterion for phase transitions in the bond percolation game:
if $M \le 1$ implies $\frac{d}{dx} g_{p,q}^{(2)}(x) \le 1$ on $(0, 1)$, while $1 < M$ yields a
point $x_0 \in (0, 1)$ with $g_{p,q}^{(2)}(x_0) \le x_0 < g_{p,q}(x_0)$, then
$\mathbb{P}(\phi \in D) = 0 \iff M \le 1$. -/
theorem bondDrawProb_eq_zero_iff_of_inflection (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) (M x₀ : ℝ)
    (h_le : M ≤ 1 → ∀ x ∈ Ioo (0 : ℝ) 1, deriv ((gwGameMap χ p q)^[2]) x ≤ 1)
    (h_gt : 1 < M →
      x₀ ∈ Ioo (0 : ℝ) 1 ∧ (gwGameMap χ p q)^[2] x₀ ≤ x₀ ∧ x₀ < gwGameMap χ p q x₀) :
    bondDrawProb χ p q = 0 ↔ M ≤ 1 := by
  refine ⟨fun hdraw ↦ ?_, fun hM ↦ bondDrawProb_eq_zero_of_deriv_le_one χ hχ0 hpq (h_le hM)⟩
  by_contra hM
  obtain ⟨hx₀, hx₀_two, hx₀_one⟩ := h_gt (lt_of_not_ge hM)
  linarith [bondWinTrans_le_of_gwGameMap_iter_two_le χ hχ0 hpq (Ioo_subset_Icc_self hx₀) hx₀_two,
    lt_gwFixedPoint_of_lt_gwGameMap χ hχ0 hpq (Ioo_subset_Icc_self hx₀) hx₀_one,
    (bondDrawProb_eq_zero_iff_fixedPoint_gwGameMap χ hχ0 hpq).mp hdraw]

/-- General inflection-point criterion for phase transitions in the site percolation game. -/
theorem siteDrawProb_eq_zero_iff_of_inflection (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) (M x₀ : ℝ)
    (h_le : M ≤ 1 → ∀ x ∈ Ioo (0 : ℝ) 1, deriv ((gwGameMap χ p q)^[2]) x ≤ 1)
    (h_gt : 1 < M →
      x₀ ∈ Ioo (0 : ℝ) 1 ∧ (gwGameMap χ p q)^[2] x₀ ≤ x₀ ∧ x₀ < gwGameMap χ p q x₀) :
    siteDrawProb χ p q = 0 ↔ M ≤ 1 :=
  (siteDrawProb_eq_zero_iff_bondDrawProb_eq_zero χ hpq).trans
    (bondDrawProb_eq_zero_iff_of_inflection χ hχ0 hpq M x₀ h_le h_gt)

end GenTech

end Papers.arxiv_2303_11402
