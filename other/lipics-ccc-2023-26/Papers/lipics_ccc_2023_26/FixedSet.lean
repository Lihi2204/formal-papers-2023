/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "New Sampling Lower Bounds
   via the Separator", lipics-ccc-2023-26, DOI: https://doi.org/10.4230/LIPIcs.CCC.2023.26.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2023_26.Defs

import all Papers.lipics_ccc_2023_26.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Distributions and the Fixed-Set Lemma

This module formalizes product distributions on finite word-vector spaces (`IsProductDist`),
partial coordinate restrictions (`partialAssignFinset`, `partialAssignPMF`), depth-bounded
decision-tree indistinguishability (`TreesIndistinguishable`), and the Fixed-Set Lemma (`lemma_19`)
from Appendix A of Emanuele Viola's CCC 2023 paper, strictly under standard Lean axioms.

## Main definitions

* `Papers.«lipics-ccc-2023-26».IsProductDist`: predicate asserting that a `PMF` on
  `Fin s → Word w` factors as the product of its coordinate marginals.
* `Papers.«lipics-ccc-2023-26».partialAssignFinset`, `partialAssignPMF`: the set of word vectors
  fixing coordinates `F` to `vals`, and the uniform distribution on it.
* `Papers.«lipics-ccc-2023-26».TreesIndistinguishable`: statistical indistinguishability under all
  decision trees of depth at most `d`.

## Main results

* `Papers.«lipics-ccc-2023-26».isProductDist_partialAssignPMF`,
  `Papers.«lipics-ccc-2023-26».isProductDist_uniformOfFintype`,
  `Papers.«lipics-ccc-2023-26».IsProductDist.prob_restrict_eq_prod`,
  `Papers.«lipics-ccc-2023-26».IsProductDist.prob_restrict_disjoint`: product structure and
  coordinate-restriction factorization for partial-fixing and product distributions.
* `Papers.«lipics-ccc-2023-26».treesIndistinguishable_lift`: lifting depth-`d` tree
  indistinguishability across arbitrary output universes.
* `Papers.«lipics-ccc-2023-26».lemma_19`: the Fixed-Set Lemma for arbitrary depth `d`.
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped BigOperators Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF

/-! ### 1. Product Distributions and Partial Assignments -/

/-- A distribution `R` on `Fin s → Word w` is a product distribution if its probability mass
factors as the product of its coordinate marginals. -/
def IsProductDist {s w : ℕ} (R : PMF (Fin s → Word w)) : Prop :=
  ∀ x : Fin s → Word w, (R x).toReal = ∏ i : Fin s, ((R.map (· i)) (x i)).toReal

/-- The finset of word vectors in `Fin s → Word w` agreeing with `vals` on every index in `F`. -/
def partialAssignFinset {s w : ℕ} (F : Finset (Fin s)) (vals : Fin s → Word w) :
    Finset (Fin s → Word w) :=
  Finset.univ.filter fun x => ∀ i ∈ F, x i = vals i

theorem mem_partialAssignFinset {s w : ℕ} {F : Finset (Fin s)} {vals x : Fin s → Word w} :
    x ∈ partialAssignFinset F vals ↔ ∀ i ∈ F, x i = vals i := by
  simp [partialAssignFinset]

theorem partialAssignFinset_empty {s w : ℕ} (vals : Fin s → Word w) :
    partialAssignFinset (∅ : Finset (Fin s)) vals = Finset.univ := by
  ext x
  simp [mem_partialAssignFinset]

theorem partialAssignFinset_union_of_disjoint {s w : ℕ} {F I : Finset (Fin s)}
    (hdisj : Disjoint I F) (vals a : Fin s → Word w) :
    partialAssignFinset (F ∪ I) (fun i => if i ∈ I then a i else vals i) =
      partialAssignFinset F vals ∩ partialAssignFinset I a := by
  ext x
  simp only [Finset.mem_inter, mem_partialAssignFinset, Finset.mem_union]
  constructor
  · intro hx
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hnot : i ∉ I := Finset.disjoint_right.mp hdisj hi
      simpa [hnot] using hx i (Or.inl hi)
    · simpa [hi] using hx i (Or.inr hi)
  · rintro ⟨hF, hI⟩ i (hi | hi)
    · have hnot : i ∉ I := Finset.disjoint_right.mp hdisj hi
      simpa [hnot] using hF i hi
    · simpa [hi] using hI i hi

theorem mem_partialAssignFinset_insert_of_notMem {s w : ℕ} {I : Finset (Fin s)} {addr : Fin s}
    (haddr : addr ∉ I) (a : Fin s → Word w) (v : Word w) (x : Fin s → Word w) :
    x ∈ partialAssignFinset (insert addr I) (Function.update a addr v) ↔
      x addr = v ∧ x ∈ partialAssignFinset I a := by
  simp only [mem_partialAssignFinset, Finset.mem_insert]
  constructor
  · intro hx
    refine ⟨by simpa using hx addr (Or.inl rfl), fun i hi => ?_⟩
    have hne : i ≠ addr := fun h => haddr (h ▸ hi)
    simpa [Function.update, hne] using hx i (Or.inr hi)
  · rintro ⟨hxa, hI⟩ i (rfl | hi)
    · simpa using hxa
    · have hne : i ≠ addr := fun h => haddr (h ▸ hi)
      simpa [Function.update, hne] using hI i hi

theorem partialAssignFinset_nonempty {s w : ℕ} (F : Finset (Fin s)) (vals : Fin s → Word w) :
    (partialAssignFinset F vals).Nonempty :=
  ⟨vals, mem_partialAssignFinset.mpr fun _ _ => rfl⟩

theorem card_partialAssignFinset {s w : ℕ} (F : Finset (Fin s)) (vals : Fin s → Word w) :
    (partialAssignFinset F vals).card = (2 ^ w) ^ (s - F.card) := by
  let e : {x : Fin s → Word w // x ∈ partialAssignFinset F vals} ≃
      ({i : Fin s // i ∈ Fᶜ} → Word w) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun y =>
        ⟨fun i => if hi : i ∈ F then vals i else y ⟨i, Finset.mem_compl.mpr hi⟩,
          mem_partialAssignFinset.mpr fun i hi => by simp [hi]⟩
      left_inv := fun x => Subtype.ext <| funext fun i => by
        by_cases hi : i ∈ F
        · simp [hi, mem_partialAssignFinset.mp x.2 i hi]
        · simp [hi]
      right_inv := fun y => funext fun i => by
        have hi : i.1 ∉ F := Finset.mem_compl.mp i.2
        simp [hi] }
  calc
    (partialAssignFinset F vals).card
      = Fintype.card {x : Fin s → Word w // x ∈ partialAssignFinset F vals} :=
        (Fintype.card_coe (partialAssignFinset F vals)).symm
    _ = Fintype.card ({i : Fin s // i ∈ Fᶜ} → Word w) := Fintype.card_congr e
    _ = Fintype.card (Word w) ^ Fintype.card {i : Fin s // i ∈ Fᶜ} := Fintype.card_fun
    _ = (2 ^ w) ^ (s - F.card) := by
        have hcompl : Fintype.card {i : Fin s // i ∈ Fᶜ} = s - F.card := by
          rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
        rw [card_word, hcompl]

/-- The uniform distribution on all word vectors agreeing with `vals` on `F`. -/
noncomputable def partialAssignPMF {s w : ℕ} (F : Finset (Fin s)) (vals : Fin s → Word w) :
    PMF (Fin s → Word w) :=
  uniformOfFinset (partialAssignFinset F vals) (partialAssignFinset_nonempty F vals)

theorem partialAssignPMF_apply_toReal {s w : ℕ} (F : Finset (Fin s)) (vals : Fin s → Word w)
    (x : Fin s → Word w) :
    (partialAssignPMF F vals x).toReal =
      if x ∈ partialAssignFinset F vals then ((2 ^ w : ℝ) ^ (s - F.card))⁻¹ else 0 := by
  unfold partialAssignPMF
  by_cases hx : x ∈ partialAssignFinset F vals
  · simp [hx, uniformOfFinset_apply, card_partialAssignFinset]
  · simp [hx, uniformOfFinset_apply]

theorem partialAssignPMF_empty {s w : ℕ} (vals : Fin s → Word w) :
    partialAssignPMF (∅ : Finset (Fin s)) vals = uniformOfFintype (Fin s → Word w) := by
  ext x
  simp [partialAssignPMF, partialAssignFinset_empty, uniformOfFinset_apply,
    uniformOfFintype_apply]

private lemma pmf_map_apply_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (P : PMF α) (f : α → β) (b : β) :
    ((P.map f) b).toReal = ∑ a : α, if b = f a then (P a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  · intro a _
    split_ifs
    · exact P.apply_ne_top a
    · exact ENNReal.zero_ne_top

private lemma partialAssignPMF_map_coord_mem_toReal {s w : ℕ} (F : Finset (Fin s))
    (vals : Fin s → Word w) {i : Fin s} (hi : i ∈ F) (v : Word w) :
    ((partialAssignPMF F vals).map (· i) v).toReal = if v = vals i then 1 else 0 := by
  rw [pmf_map_apply_toReal]
  have hterm : ∀ x : Fin s → Word w,
      (if v = x i then (partialAssignPMF F vals x).toReal else 0) =
        if x ∈ partialAssignFinset F vals then
          (if v = vals i then ((2 ^ w : ℝ) ^ (s - F.card))⁻¹ else 0)
        else 0 := by
    intro x
    rw [partialAssignPMF_apply_toReal]
    by_cases hx : x ∈ partialAssignFinset F vals
    · have hxi : x i = vals i := mem_partialAssignFinset.mp hx i hi
      simp [hx, hxi]
    · simp [hx]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    card_partialAssignFinset]
  split_ifs with hv
  · have hpos : (0 : ℝ) < (2 ^ w : ℝ) ^ (s - F.card) := by positivity
    push_cast
    exact mul_inv_cancel₀ hpos.ne'
  · simp

private lemma partialAssignPMF_map_coord_notMem_toReal {s w : ℕ} (F : Finset (Fin s))
    (vals : Fin s → Word w) {i : Fin s} (hi : i ∉ F) (v : Word w) :
    ((partialAssignPMF F vals).map (· i) v).toReal = ((2 ^ w : ℝ))⁻¹ := by
  rw [pmf_map_apply_toReal]
  have hterm : ∀ x : Fin s → Word w,
      (if v = x i then (partialAssignPMF F vals x).toReal else 0) =
        if x ∈ partialAssignFinset (insert i F) (Function.update vals i v) then
          ((2 ^ w : ℝ) ^ (s - F.card))⁻¹
        else 0 := by
    intro x
    simp only [partialAssignPMF_apply_toReal, mem_partialAssignFinset_insert_of_notMem hi]
    by_cases hxi : v = x i
    · by_cases hx : x ∈ partialAssignFinset F vals <;> simp [hxi, hx]
    · have hxi' : x i ≠ v := fun h => hxi h.symm
      simp [hxi, hxi']
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    card_partialAssignFinset, Finset.card_insert_of_notMem hi]
  have hle : F.card + 1 ≤ s := by
    have hsub : (insert i F).card ≤ Fintype.card (Fin s) := Finset.card_le_univ _
    simpa [Finset.card_insert_of_notMem hi] using hsub
  have hexp : s - F.card = (s - (F.card + 1)) + 1 := by omega
  have hpos : (0 : ℝ) < (2 ^ w : ℝ) ^ (s - (F.card + 1)) := by positivity
  rw [hexp, pow_succ]
  push_cast
  field_simp [hpos.ne']

theorem isProductDist_partialAssignPMF {s w : ℕ} (F : Finset (Fin s)) (vals : Fin s → Word w) :
    IsProductDist (partialAssignPMF F vals) := by
  intro x
  rw [partialAssignPMF_apply_toReal]
  by_cases hx : x ∈ partialAssignFinset F vals
  · simp only [hx, ↓reduceIte]
    rw [← Finset.prod_mul_prod_compl F]
    have hF : ∏ i ∈ F, (((partialAssignPMF F vals).map (· i)) (x i)).toReal = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      rw [partialAssignPMF_map_coord_mem_toReal F vals hi, mem_partialAssignFinset.mp hx i hi]
      simp
    have hFc : ∏ i ∈ Fᶜ, (((partialAssignPMF F vals).map (· i)) (x i)).toReal =
        ((2 ^ w : ℝ) ^ (s - F.card))⁻¹ := by
      have hconst : ∀ i ∈ Fᶜ,
          (((partialAssignPMF F vals).map (· i)) (x i)).toReal = ((2 ^ w : ℝ))⁻¹ :=
        fun i hi => partialAssignPMF_map_coord_notMem_toReal F vals (Finset.mem_compl.mp hi) (x i)
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
        inv_pow]
    rw [hF, one_mul, hFc]
  · simp only [hx, ↓reduceIte]
    rw [mem_partialAssignFinset] at hx
    push Not at hx
    obtain ⟨i, hi, hne⟩ := hx
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [partialAssignPMF_map_coord_mem_toReal F vals hi]
    simp [hne]

theorem isProductDist_uniformOfFintype {s w : ℕ} :
    IsProductDist (uniformOfFintype (Fin s → Word w)) := by
  rw [← partialAssignPMF_empty (vals := fun _ _ => false)]
  exact isProductDist_partialAssignPMF ∅ _

theorem IsProductDist.prob_restrict_eq_prod {s w : ℕ} {R : PMF (Fin s → Word w)}
    (hR : IsProductDist R) (I : Finset (Fin s)) (a : Fin s → Word w) :
    ∑ x ∈ partialAssignFinset I a, (R x).toReal =
      ∏ i ∈ I, ((R.map (· i)) (a i)).toReal := by
  let f : Fin s → Word w → ℝ := fun i v =>
    if i ∈ I then (if v = a i then ((R.map (· i)) v).toReal else 0)
    else ((R.map (· i)) v).toReal
  have hpoint : ∀ x : Fin s → Word w,
      (if x ∈ partialAssignFinset I a then (R x).toReal else 0) =
        ∏ i : Fin s, f i (x i) := by
    intro x
    by_cases hx : x ∈ partialAssignFinset I a
    · simp only [hx, ↓reduceIte, hR x]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [f]
      by_cases hi : i ∈ I
      · simp [hi, mem_partialAssignFinset.mp hx i hi]
      · simp [hi]
    · simp only [hx, ↓reduceIte]
      rw [mem_partialAssignFinset] at hx
      push Not at hx
      obtain ⟨i, hi, hne⟩ := hx
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [f, hi, hne]
  calc
    ∑ x ∈ partialAssignFinset I a, (R x).toReal
      = ∑ x : Fin s → Word w, if x ∈ partialAssignFinset I a then (R x).toReal else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ x : Fin s → Word w, ∏ i : Fin s, f i (x i) :=
          Finset.sum_congr rfl fun x _ => hpoint x
    _ = ∏ i : Fin s, ∑ v : Word w, f i v := (Fintype.prod_sum f).symm
    _ = ∏ i : Fin s, (if i ∈ I then ((R.map (· i)) (a i)).toReal else 1) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [f]
          by_cases hi : i ∈ I
          · simp [hi]
          · simp only [hi, ↓reduceIte]
            exact sum_toReal (R.map (· i))
    _ = ∏ i ∈ I, ((R.map (· i)) (a i)).toReal := by
          rw [Finset.prod_ite_mem, Finset.univ_inter]

theorem IsProductDist.prob_restrict_disjoint {s w : ℕ} {R : PMF (Fin s → Word w)}
    (hR : IsProductDist R) {I₁ I₂ : Finset (Fin s)} (hdisj : Disjoint I₁ I₂)
    (a₁ a₂ : Fin s → Word w) :
    ∑ x ∈ partialAssignFinset I₁ a₁ ∩ partialAssignFinset I₂ a₂, (R x).toReal =
      (∑ x ∈ partialAssignFinset I₁ a₁, (R x).toReal) *
        (∑ x ∈ partialAssignFinset I₂ a₂, (R x).toReal) := by
  rw [← partialAssignFinset_union_of_disjoint hdisj.symm a₁ a₂,
    hR.prob_restrict_eq_prod, Finset.prod_union hdisj,
    hR.prob_restrict_eq_prod, hR.prob_restrict_eq_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hnot : i ∉ I₂ := Finset.disjoint_left.mp hdisj hi
    simp [hnot]
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [hi]

/-! ### 2. Tree-Indistinguishability and the Fixed-Set Lemma -/

/-- Two distributions on `Fin s → Word w` are `α`-indistinguishable to depth-`d` decision trees
if every decision tree of depth at most `d` induces output distributions at statistical distance
at most `α`. -/
def TreesIndistinguishable {s w d : ℕ} (X Y : PMF (Fin s → Word w)) (α : ℝ) : Prop :=
  ∀ {Out : Type} [Fintype Out] (g : DTree (Fin s) (Word w) Out),
    g.depth ≤ d → dist (X.map g.eval) (Y.map g.eval) ≤ α

/-- Depth-`d` decision-tree indistinguishability lifts from `Type` to any finite output alphabet
in an arbitrary universe. -/
theorem treesIndistinguishable_lift {s w d : ℕ} {X Y : PMF (Fin s → Word w)} {α : ℝ}
    (h : TreesIndistinguishable (d := d) X Y α) {Out : Type*} [Fintype Out]
    (g : DTree (Fin s) (Word w) Out) (hg : g.depth ≤ d) :
    dist (X.map g.eval) (Y.map g.eval) ≤ α := by
  let e : Out ≃ Fin (Fintype.card Out) := Fintype.equivFin Out
  let g' : DTree (Fin s) (Word w) (Fin (Fintype.card Out)) := g.relabel id id e
  have hg' : g'.depth ≤ d := (DTree.depth_relabel_le id id e g).trans hg
  have heval : g'.eval = e ∘ g.eval := by
    funext x
    simp [g', DTree.eval_relabel]
  have hX : (X.map g'.eval).map e.symm = X.map g.eval := by
    rw [heval, PMF.map_comp]
    congr 1
    funext x
    simp
  have hY : (Y.map g'.eval).map e.symm = Y.map g.eval := by
    rw [heval, PMF.map_comp]
    congr 1
    funext x
    simp
  calc
    dist (X.map g.eval) (Y.map g.eval)
      = dist ((X.map g'.eval).map e.symm) ((Y.map g'.eval).map e.symm) := by rw [hX, hY]
    _ ≤ dist (X.map g'.eval) (Y.map g'.eval) := dist_map_le _ _ e.symm
    _ ≤ α := h g' hg'

private lemma entropyLoss_eq_logb_card_div {α : Type*} (D' D : Finset α) :
    entropyLoss D' D = Real.logb 2 ((D.card : ℝ) / (D'.card : ℝ)) :=
  rfl

private lemma le_logb_two_one_add {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    α ≤ Real.logb 2 (1 + α) := by
  have hexp : Real.exp (α * Real.log 2) ≤ 1 + α := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
      (show (0 : ℝ) ≤ 1 - α by linarith) h0 (by ring)
    have hlog2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, hlog2] at hconv
    linarith
  have hlog : α * Real.log 2 ≤ Real.log (1 + α) := by
    calc
      α * Real.log 2 = Real.log (Real.exp (α * Real.log 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (1 + α) := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
  exact hlog

private lemma entropyLoss_partialAssignFinset {s w : ℕ} (F : Finset (Fin s))
    (vals : Fin s → Word w) :
    entropyLoss (partialAssignFinset F vals) Finset.univ = (w : ℝ) * (F.card : ℝ) := by
  rw [entropyLoss_eq_logb_card_div, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    card_partialAssignFinset]
  rw [card_word]
  have hle : F.card ≤ s := by
    have h := Finset.card_le_univ F
    simpa using h
  have hsub : s = (s - F.card) + F.card := by omega
  have hpos : (0 : ℝ) < (2 ^ w : ℝ) ^ (s - F.card) := by positivity
  have hdiv : (((2 ^ w) ^ s : ℕ) : ℝ) / (((2 ^ w) ^ (s - F.card) : ℕ) : ℝ) =
      (2 : ℝ) ^ (w * F.card) := by
    push_cast
    conv_lhs => arg 1; rw [hsub, pow_add]
    rw [mul_div_cancel_left₀ _ hpos.ne', ← pow_mul]
  rw [hdiv, Real.logb_pow]
  have h2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  rw [h2, mul_one, Nat.cast_mul]

private lemma exists_fixed_set_from {s w d : ℕ} (B : Finset (Fin s → Word w))
    {b α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    ∀ n : ℕ, ∀ (F : Finset (Fin s)) (vals : Fin s → Word w) (k : ℕ),
      s - F.card ≤ n →
      (B ∩ partialAssignFinset F vals).Nonempty →
      F.card ≤ d * k →
      entropyLoss (B ∩ partialAssignFinset F vals) (partialAssignFinset F vals) +
          (k : ℝ) * α ≤ b →
      ∃ (F' : Finset (Fin s)) (vals' : Fin s → Word w) (k' : ℕ),
        (B ∩ partialAssignFinset F' vals').Nonempty ∧
        F'.card ≤ d * k' ∧
        entropyLoss (B ∩ partialAssignFinset F' vals') (partialAssignFinset F' vals') +
            (k' : ℝ) * α ≤ b ∧
        ∀ (I : Finset (Fin s)) (a : Fin s → Word w),
          Disjoint I F' → I.card ≤ d →
          (((B ∩ partialAssignFinset F' vals') ∩ partialAssignFinset I a).card : ℝ) /
              ((B ∩ partialAssignFinset F' vals').card : ℝ) ≤
            (1 + α) / ((2 ^ w : ℝ) ^ I.card) := by
  intro n
  induction n with
  | zero =>
    intro F vals k hle hne hFcard hloss
    refine ⟨F, vals, k, hne, hFcard, hloss, fun I a hdisj _ => ?_⟩
    have hFu : F = Finset.univ := by
      have hcard : F.card = Fintype.card (Fin s) := by
        have h1 : F.card ≤ s := by simpa using Finset.card_le_univ F
        rw [Fintype.card_fin]
        omega
      exact Finset.eq_univ_of_card F hcard
    have hI : I = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        Finset.disjoint_left.mp hdisj hx (hFu ▸ Finset.mem_univ x)
    subst hI
    have hpos : (0 : ℝ) < ((B ∩ partialAssignFinset F vals).card : ℝ) :=
      Nat.cast_pos.mpr hne.card_pos
    rw [partialAssignFinset_empty, Finset.inter_univ, div_self hpos.ne']
    simp only [Finset.card_empty, pow_zero, div_one]
    linarith
  | succ n ih =>
    intro F vals k hle hne hFcard hloss
    by_cases hstop :
        ∀ (I : Finset (Fin s)) (a : Fin s → Word w),
          Disjoint I F → I.card ≤ d →
          (((B ∩ partialAssignFinset F vals) ∩ partialAssignFinset I a).card : ℝ) /
              ((B ∩ partialAssignFinset F vals).card : ℝ) ≤
            (1 + α) / ((2 ^ w : ℝ) ^ I.card)
    · exact ⟨F, vals, k, hne, hFcard, hloss, hstop⟩
    · push Not at hstop
      obtain ⟨I, a, hdisj, hIcard, hgt⟩ := hstop
      have hBpos : (0 : ℝ) < ((B ∩ partialAssignFinset F vals).card : ℝ) :=
        Nat.cast_pos.mpr hne.card_pos
      have hI_ne : I.Nonempty := by
        by_contra hIempty
        rw [Finset.not_nonempty_iff_eq_empty] at hIempty
        subst hIempty
        rw [partialAssignFinset_empty, Finset.inter_univ, div_self hBpos.ne'] at hgt
        simp only [Finset.card_empty, pow_zero, div_one] at hgt
        linarith
      let F₁ : Finset (Fin s) := F ∪ I
      let vals₁ : Fin s → Word w := fun i => if i ∈ I then a i else vals i
      have hP₁ : partialAssignFinset F₁ vals₁ =
          partialAssignFinset F vals ∩ partialAssignFinset I a :=
        partialAssignFinset_union_of_disjoint hdisj vals a
      have hB₁_eq : B ∩ partialAssignFinset F₁ vals₁ =
          (B ∩ partialAssignFinset F vals) ∩ partialAssignFinset I a := by
        rw [hP₁, Finset.inter_assoc]
      have hB₁_pos : (0 : ℝ) < ((B ∩ partialAssignFinset F₁ vals₁).card : ℝ) := by
        rw [hB₁_eq]
        have hrhs_pos : (0 : ℝ) < (1 + α) / ((2 ^ w : ℝ) ^ I.card) := by positivity
        have hdiv_pos : (0 : ℝ) <
            (((B ∩ partialAssignFinset F vals) ∩ partialAssignFinset I a).card : ℝ) /
              ((B ∩ partialAssignFinset F vals).card : ℝ) :=
          hrhs_pos.trans hgt
        exact (div_pos_iff_of_pos_right hBpos).mp hdiv_pos
      have hB₁_ne : (B ∩ partialAssignFinset F₁ vals₁).Nonempty :=
        Finset.card_pos.mp (Nat.cast_pos.mp hB₁_pos)
      have hF₁_card_eq : F₁.card = F.card + I.card :=
        Finset.card_union_of_disjoint hdisj.symm
      have hF₁_le_s : F₁.card ≤ s := by simpa using Finset.card_le_univ F₁
      have hrem : s - F₁.card ≤ n := by
        have hIpos : 0 < I.card := hI_ne.card_pos
        omega
      have hF₁_dk : F₁.card ≤ d * (k + 1) := by
        rw [hF₁_card_eq, Nat.mul_add, mul_one]
        exact Nat.add_le_add hFcard hIcard
      have hdrop :
          entropyLoss (B ∩ partialAssignFinset F₁ vals₁) (partialAssignFinset F₁ vals₁) + α ≤
            entropyLoss (B ∩ partialAssignFinset F vals) (partialAssignFinset F vals) := by
        have hlogα : α ≤ Real.logb 2 (1 + α) := le_logb_two_one_add hα_pos.le hα_le
        have hpos1 : (0 : ℝ) < ((partialAssignFinset F₁ vals₁).card : ℝ) /
            ((B ∩ partialAssignFinset F₁ vals₁).card : ℝ) :=
          div_pos (Nat.cast_pos.mpr (partialAssignFinset_nonempty F₁ vals₁).card_pos) hB₁_pos
        have hratio : (1 + α) * (((partialAssignFinset F₁ vals₁).card : ℝ) /
              ((B ∩ partialAssignFinset F₁ vals₁).card : ℝ)) ≤
            ((partialAssignFinset F vals).card : ℝ) /
              ((B ∩ partialAssignFinset F vals).card : ℝ) := by
          have hexp : s - F.card = (s - F₁.card) + I.card := by omega
          have hP_ratio : ((partialAssignFinset F vals).card : ℝ) =
              ((partialAssignFinset F₁ vals₁).card : ℝ) * ((2 ^ w : ℝ) ^ I.card) := by
            rw [card_partialAssignFinset, card_partialAssignFinset, hexp, pow_add]
            push_cast
            ring
          rw [hP_ratio]
          have hpow_pos : (0 : ℝ) < (2 ^ w : ℝ) ^ I.card := by positivity
          have hgt' : (1 + α) * ((B ∩ partialAssignFinset F vals).card : ℝ) <
              ((B ∩ partialAssignFinset F₁ vals₁).card : ℝ) * ((2 ^ w : ℝ) ^ I.card) := by
            rw [hB₁_eq]
            have h1 := (div_lt_div_iff₀ hpow_pos hBpos).mp hgt
            linarith
          have hP₁_nonneg : (0 : ℝ) ≤ ((partialAssignFinset F₁ vals₁).card : ℝ) :=
            Nat.cast_nonneg _
          rw [← mul_div_assoc, div_le_div_iff₀ hB₁_pos hBpos]
          have hmul := mul_le_mul_of_nonneg_left hgt'.le hP₁_nonneg
          linarith
        have hlog_le : Real.logb 2 (1 + α) +
            entropyLoss (B ∩ partialAssignFinset F₁ vals₁) (partialAssignFinset F₁ vals₁) ≤
            entropyLoss (B ∩ partialAssignFinset F vals) (partialAssignFinset F vals) := by
          rw [entropyLoss_eq_logb_card_div, entropyLoss_eq_logb_card_div,
            ← Real.logb_mul (by linarith) hpos1.ne']
          exact Real.logb_le_logb_of_le (by norm_num) (mul_pos (by linarith) hpos1) hratio
        linarith
      have hloss₁ :
          entropyLoss (B ∩ partialAssignFinset F₁ vals₁) (partialAssignFinset F₁ vals₁) +
              ((k + 1 : ℕ) : ℝ) * α ≤ b := by
        push_cast
        linarith
      exact ih F₁ vals₁ (k + 1) hrem hB₁_ne hF₁_dk hloss₁

private lemma bool_tree_prob_le {s w d : ℕ} {B₁ : Finset (Fin s → Word w)}
    {F : Finset (Fin s)} {vals : Fin s → Word w} (hsub : B₁ ⊆ partialAssignFinset F vals)
    {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hstop : ∀ (I : Finset (Fin s)) (a : Fin s → Word w),
      Disjoint I F → I.card ≤ d →
      ((B₁ ∩ partialAssignFinset I a).card : ℝ) / (B₁.card : ℝ) ≤
        (1 + α) / ((2 ^ w : ℝ) ^ I.card)) :
    ∀ (t : DTree (Fin s) (Word w) Bool) (I₀ : Finset (Fin s)) (a : Fin s → Word w),
      Disjoint I₀ F → I₀.card + t.depth ≤ d →
      ((B₁.filter fun x => x ∈ partialAssignFinset I₀ a ∧ t.eval x = true).card : ℝ) /
          (B₁.card : ℝ) ≤
        (1 + α) *
          (((partialAssignFinset F vals).filter fun x =>
              x ∈ partialAssignFinset I₀ a ∧ t.eval x = true).card : ℝ) /
          ((partialAssignFinset F vals).card : ℝ) := by
  intro t
  induction t with
  | leaf b =>
    intro I₀ a hdisj hcard
    cases b with
    | false =>
      simp
    | true =>
      have h1 : (B₁.filter fun x => x ∈ partialAssignFinset I₀ a ∧
          (DTree.leaf true : DTree (Fin s) (Word w) Bool).eval x = true) =
          B₁ ∩ partialAssignFinset I₀ a := by
        ext x
        simp
      have h2 : ((partialAssignFinset F vals).filter fun x => x ∈ partialAssignFinset I₀ a ∧
          (DTree.leaf true : DTree (Fin s) (Word w) Bool).eval x = true) =
          partialAssignFinset (F ∪ I₀) (fun i => if i ∈ I₀ then a i else vals i) := by
        rw [partialAssignFinset_union_of_disjoint hdisj vals a]
        ext x
        simp
      rw [h1, h2, card_partialAssignFinset, card_partialAssignFinset,
        Finset.card_union_of_disjoint hdisj.symm]
      have hle_s : F.card + I₀.card ≤ s := by
        have h := Finset.card_le_univ (F ∪ I₀)
        rw [Finset.card_union_of_disjoint hdisj.symm, Fintype.card_fin] at h
        exact h
      have hexp : s - F.card = (s - (F.card + I₀.card)) + I₀.card := by omega
      have hpos : (0 : ℝ) < (2 ^ w : ℝ) ^ (s - (F.card + I₀.card)) := by positivity
      have hrhs : (1 + α) * ((((2 ^ w) ^ (s - (F.card + I₀.card)) : ℕ) : ℝ)) /
            ((((2 ^ w) ^ (s - F.card) : ℕ) : ℝ)) =
          (1 + α) / ((2 ^ w : ℝ) ^ I₀.card) := by
        rw [hexp, pow_add]
        push_cast
        field_simp [hpos.ne']
      rw [hrhs]
      exact hstop I₀ a hdisj (by simpa using hcard)
  | node addr k ih =>
    intro I₀ a hdisj hcard
    have hdepth_sub : ∀ v : Word w, I₀.card + 1 + (k v).depth ≤ d := by
      intro v
      have hv : (k v).depth + 1 ≤ (DTree.node addr k).depth := by
        rw [DTree.depth_node, Nat.add_comm 1]
        exact Nat.add_le_add_right
          (Finset.le_sup (f := fun u => (k u).depth) (Finset.mem_univ v)) 1
      omega
    by_cases hF : addr ∈ F
    · have hB_eq :
          (B₁.filter fun x => x ∈ partialAssignFinset I₀ a ∧ (DTree.node addr k).eval x = true) =
          (B₁.filter fun x => x ∈ partialAssignFinset I₀ a ∧ (k (vals addr)).eval x = true) := by
        refine Finset.filter_congr fun x hx => ?_
        have hxa : x addr = vals addr := mem_partialAssignFinset.mp (hsub hx) addr hF
        simp [hxa]
      have hP_eq :
          ((partialAssignFinset F vals).filter fun x =>
              x ∈ partialAssignFinset I₀ a ∧ (DTree.node addr k).eval x = true) =
          ((partialAssignFinset F vals).filter fun x =>
              x ∈ partialAssignFinset I₀ a ∧ (k (vals addr)).eval x = true) := by
        refine Finset.filter_congr fun x hx => ?_
        have hxa : x addr = vals addr := mem_partialAssignFinset.mp hx addr hF
        simp [hxa]
      rw [hB_eq, hP_eq]
      exact ih (vals addr) I₀ a hdisj (by have := hdepth_sub (vals addr); omega)
    · by_cases hI : addr ∈ I₀
      · have hB_eq :
            (B₁.filter fun x => x ∈ partialAssignFinset I₀ a ∧ (DTree.node addr k).eval x = true) =
            (B₁.filter fun x => x ∈ partialAssignFinset I₀ a ∧ (k (a addr)).eval x = true) := by
          refine Finset.filter_congr fun x _ => ?_
          by_cases hxI : x ∈ partialAssignFinset I₀ a
          · have hxa : x addr = a addr := mem_partialAssignFinset.mp hxI addr hI
            simp [hxI, hxa]
          · simp [hxI]
        have hP_eq :
            ((partialAssignFinset F vals).filter fun x =>
                x ∈ partialAssignFinset I₀ a ∧ (DTree.node addr k).eval x = true) =
            ((partialAssignFinset F vals).filter fun x =>
                x ∈ partialAssignFinset I₀ a ∧ (k (a addr)).eval x = true) := by
          refine Finset.filter_congr fun x _ => ?_
          by_cases hxI : x ∈ partialAssignFinset I₀ a
          · have hxa : x addr = a addr := mem_partialAssignFinset.mp hxI addr hI
            simp [hxI, hxa]
          · simp [hxI]
        rw [hB_eq, hP_eq]
        exact ih (a addr) I₀ a hdisj (by have := hdepth_sub (a addr); omega)
      · have hpart : ∀ S : Finset (Fin s → Word w),
            (S.filter fun x => x ∈ partialAssignFinset I₀ a ∧
                (DTree.node addr k).eval x = true).card =
              ∑ v : Word w,
                (S.filter fun x =>
                  x ∈ partialAssignFinset (insert addr I₀) (Function.update a addr v) ∧
                  (k v).eval x = true).card := by
          intro S
          have hunion :
              (S.filter fun x => x ∈ partialAssignFinset I₀ a ∧
                  (DTree.node addr k).eval x = true) =
                Finset.univ.biUnion fun v : Word w =>
                  S.filter fun x =>
                    x ∈ partialAssignFinset (insert addr I₀) (Function.update a addr v) ∧
                    (k v).eval x = true := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
              mem_partialAssignFinset_insert_of_notMem hI, DTree.eval_node]
            constructor
            · rintro ⟨hxS, hxI, hev⟩
              exact ⟨x addr, hxS, ⟨rfl, hxI⟩, hev⟩
            · rintro ⟨v, hxS, ⟨hxv, hxI⟩, hev⟩
              exact ⟨hxS, hxI, hxv ▸ hev⟩
          have hpdisj : ((Finset.univ : Finset (Word w)) : Set (Word w)).PairwiseDisjoint fun v =>
              S.filter fun x =>
                x ∈ partialAssignFinset (insert addr I₀) (Function.update a addr v) ∧
                (k v).eval x = true := by
            intro v₁ _ v₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro x hx₁ hx₂
            simp only [Finset.mem_filter, mem_partialAssignFinset_insert_of_notMem hI] at hx₁ hx₂
            exact hne (hx₁.2.1.1.symm.trans hx₂.2.1.1)
          rw [hunion, Finset.card_biUnion hpdisj]
        rw [hpart B₁, hpart (partialAssignFinset F vals), Nat.cast_sum, Nat.cast_sum,
          Finset.sum_div, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun v _ => ?_
        have hdisj' : Disjoint (insert addr I₀) F := Finset.disjoint_insert_left.mpr ⟨hF, hdisj⟩
        have hcard' : (insert addr I₀).card + (k v).depth ≤ d := by
          rw [Finset.card_insert_of_notMem hI]
          exact hdepth_sub v
        exact ih v (insert addr I₀) (Function.update a addr v) hdisj' hcard'

private lemma sum_map_uniformOfFinset_toReal {s w : ℕ} {Out : Type} [DecidableEq Out]
    (S : Finset (Fin s → Word w)) (hS : S.Nonempty) (g : DTree (Fin s) (Word w) Out)
    (T : Finset Out) :
    ∑ o ∈ T, (((uniformOfFinset S hS).map g.eval) o).toReal =
      ((S.filter fun x => g.eval x ∈ T).card : ℝ) / (S.card : ℝ) := by
  simp_rw [pmf_map_apply_toReal]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin s → Word w,
      (∑ o ∈ T, if o = g.eval x then ((uniformOfFinset S hS) x).toReal else 0) =
        if x ∈ S.filter (fun x => g.eval x ∈ T) then (S.card : ℝ)⁻¹ else 0 := by
    intro x
    rw [Finset.sum_ite_eq']
    by_cases hxT : g.eval x ∈ T
    · by_cases hxS : x ∈ S
      · simp [hxT, hxS, uniformOfFinset_apply]
      · simp [hxT, hxS, uniformOfFinset_apply]
    · simp [hxT]
  simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

/-- Fixed-Set Lemma: any nonempty subset `B` of `Fin s → Word w` with entropy loss at most `b`
admits a nonempty restriction `B₁ = B ∩ partialAssignFinset F vals` fixing at most
`d * ⌊b / α⌋` coordinates, with total entropy loss at most `b * (w * d / α + 1)`, such that the
uniform distribution on `B₁` is `α`-indistinguishable from `partialAssignPMF F vals` to all
depth-`d` decision trees. -/
theorem lemma_19 {s w d : ℕ} (B : Finset (Fin s → Word w)) (hB : B.Nonempty)
    {b α : ℝ} (hb : entropyLoss B Finset.univ ≤ b) (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    ∃ (B₁ : Finset (Fin s → Word w)) (hB₁ : B₁.Nonempty)
      (F : Finset (Fin s)) (vals : Fin s → Word w),
      B₁ ⊆ B ∧
      B₁ = B ∩ partialAssignFinset F vals ∧
      F.card ≤ d * Nat.floor (b / α) ∧
      (F.card : ℝ) ≤ (d : ℝ) * b / α ∧
      entropyLoss B₁ Finset.univ ≤ b * ((w : ℝ) * (d : ℝ) / α + 1) ∧
      TreesIndistinguishable (s := s) (w := w) (d := d)
        (uniformOfFinset B₁ hB₁) (partialAssignPMF F vals) α := by
  let vals₀ : Fin s → Word w := fun _ _ => false
  have hne₀ : (B ∩ partialAssignFinset (∅ : Finset (Fin s)) vals₀).Nonempty := by
    simpa [partialAssignFinset_empty] using hB
  have hloss₀ :
      entropyLoss (B ∩ partialAssignFinset (∅ : Finset (Fin s)) vals₀)
          (partialAssignFinset ∅ vals₀) + ((0 : ℕ) : ℝ) * α ≤ b := by
    simpa [partialAssignFinset_empty] using hb
  obtain ⟨F, vals, k, hB₁, hFcard, hloss, hstop⟩ :=
    exists_fixed_set_from B hα_pos hα_le s ∅ vals₀ 0 (by simp) hne₀ (by simp) hloss₀
  let B₁ : Finset (Fin s → Word w) := B ∩ partialAssignFinset F vals
  have hB₁_sub_B : B₁ ⊆ B := Finset.inter_subset_left
  have hB₁_sub_P : B₁ ⊆ partialAssignFinset F vals := Finset.inter_subset_right
  have hL_nonneg : 0 ≤ entropyLoss B₁ (partialAssignFinset F vals) :=
    entropyLoss_nonneg_of_subset hB₁_sub_P hB₁
  have hk_le : (k : ℝ) ≤ b / α := by
    rw [le_div_iff₀ hα_pos]
    linarith
  have hk_floor : k ≤ Nat.floor (b / α) := Nat.le_floor hk_le
  have hF_floor : F.card ≤ d * Nat.floor (b / α) :=
    hFcard.trans (Nat.mul_le_mul_left d hk_floor)
  have hF_real : (F.card : ℝ) ≤ (d : ℝ) * b / α := by
    have h1 : (F.card : ℝ) ≤ (d : ℝ) * (k : ℝ) := by exact_mod_cast hFcard
    calc
      (F.card : ℝ) ≤ (d : ℝ) * (k : ℝ) := h1
      _ ≤ (d : ℝ) * (b / α) := mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg d)
      _ = (d : ℝ) * b / α := by ring
  have hentropy : entropyLoss B₁ Finset.univ ≤ b * ((w : ℝ) * (d : ℝ) / α + 1) := by
    rw [entropyLoss_trans hB₁ (partialAssignFinset_nonempty F vals) Finset.univ_nonempty,
      entropyLoss_partialAssignFinset F vals]
    have hL_le_b : entropyLoss B₁ (partialAssignFinset F vals) ≤ b := by
      have hkα : (0 : ℝ) ≤ (k : ℝ) * α := mul_nonneg (Nat.cast_nonneg k) hα_pos.le
      linarith
    have hwF : (w : ℝ) * (F.card : ℝ) ≤ (w : ℝ) * ((d : ℝ) * b / α) :=
      mul_le_mul_of_nonneg_left hF_real (Nat.cast_nonneg w)
    linarith [show (w : ℝ) * ((d : ℝ) * b / α) + b = b * ((w : ℝ) * (d : ℝ) / α + 1) by ring]
  have hind : TreesIndistinguishable (s := s) (w := w) (d := d)
      (uniformOfFinset B₁ hB₁) (partialAssignPMF F vals) α := by
    intro Out _ g hg
    classical
    let X := uniformOfFinset B₁ hB₁
    let Y := partialAssignPMF F vals
    let p := X.map g.eval
    let q := Y.map g.eval
    let T : Finset Out := Finset.univ.filter fun o => (q o).toReal < (p o).toReal
    let t : DTree (Fin s) (Word w) Bool := g.relabel id id fun o => decide (o ∈ T)
    have ht_depth : t.depth ≤ d := (DTree.depth_relabel_le id id _ g).trans hg
    have ht_eval : ∀ x : Fin s → Word w, t.eval x = true ↔ g.eval x ∈ T := by
      intro x
      simp [t, DTree.eval_relabel]
    have hbool := bool_tree_prob_le hB₁_sub_P hα_pos.le hstop t ∅ vals
      (Finset.disjoint_empty_left F) (by simpa using ht_depth)
    have hp_sum : ∑ o ∈ T, (p o).toReal =
        ((B₁.filter fun x => x ∈ partialAssignFinset ∅ vals ∧ t.eval x = true).card : ℝ) /
          (B₁.card : ℝ) := by
      rw [sum_map_uniformOfFinset_toReal B₁ hB₁ g T]
      congr 3
      ext x
      simp [partialAssignFinset_empty, ht_eval]
    have hq_sum : ∑ o ∈ T, (q o).toReal =
        (((partialAssignFinset F vals).filter fun x =>
            x ∈ partialAssignFinset ∅ vals ∧ t.eval x = true).card : ℝ) /
          ((partialAssignFinset F vals).card : ℝ) := by
      change ∑ o ∈ T, (((uniformOfFinset (partialAssignFinset F vals)
          (partialAssignFinset_nonempty F vals)).map g.eval) o).toReal = _
      rw [sum_map_uniformOfFinset_toReal (partialAssignFinset F vals)
        (partialAssignFinset_nonempty F vals) g T]
      congr 3
      ext x
      simp [partialAssignFinset_empty, ht_eval]
    have hbound : ∑ o ∈ T, (p o).toReal ≤ (1 + α) * ∑ o ∈ T, (q o).toReal := by
      rw [hp_sum, hq_sum, ← mul_div_assoc]
      exact hbool
    have hq_le_one : ∑ o ∈ T, (q o).toReal ≤ 1 := by
      calc
        ∑ o ∈ T, (q o).toReal ≤ ∑ o ∈ Finset.univ, (q o).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        _ = 1 := sum_toReal q
    rw [dist_eq_sum_filter_lt p q, Finset.sum_sub_distrib]
    calc
      (∑ o ∈ T, (p o).toReal) - ∑ o ∈ T, (q o).toReal
        ≤ α * ∑ o ∈ T, (q o).toReal := by linarith
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left hq_le_one hα_pos.le
      _ = α := mul_one α
  exact ⟨B₁, hB₁, F, vals, hB₁_sub_B, rfl, hF_floor, hF_real, hentropy, hind⟩

end Papers.lipics_ccc_2023_26
