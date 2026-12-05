module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candida Bowtell, Patrick Morris, Yanitsa
   Pehova, Katherine Staden, "Universality for transversal Hamilton cycles", arXiv:2310.04138,
   https://arxiv.org/abs/2310.04138, DOI: https://doi.org/10.1112/blms.13223. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Papers.arxiv_2310_04138.GadgetGraph

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Papers.arxiv_2310_04138.DegenerateEmbed

/-!
# Degeneracy Ordering and Robust Existence of Absorbing Gadgets

This module formalizes the explicit `2`-degeneracy elimination ordering of the absorbing gadget
graph $F_\ell$ and the robust existence of $L$-absorbing gadgets in high-minimum-degree graph
collections from *Universality for transversal Hamilton cycles* under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_04138.card_absorbingGadget_verts`: the vertex type of
  `absorbingGadgetGraph ℓ` has cardinality `5 * ℓ + 3`.
- `Papers.arxiv_2310_04138.absorbingGadgetOrdering`,
  `Papers.arxiv_2310_04138.absorbingGadgetOrdering_def`,
  `Papers.arxiv_2310_04138.absorbingGadgetOrdering_mem_inl_iff`: explicit vertex ordering of
  `absorbingGadgetGraph ℓ` with initial segment `A = Sum.inl '' univ`.
- `Papers.arxiv_2310_04138.isDegeneracyOrdering_absorbingGadgetOrdering`,
  `Papers.arxiv_2310_04138.exists_degeneracyOrdering_absorbingGadgetGraph`: proof that
  `absorbingGadgetOrdering ℓ` is a `2`-degeneracy ordering of `absorbingGadgetGraph ℓ`.
- `Papers.arxiv_2310_04138.IsAbsorbingGadget.disjoint_union_sdiff_iff`,
  `Papers.arxiv_2310_04138.IsAbsorbingGadget.disjoint_union_sdiff`: equivalence between
  `Disjoint (L ∪ R) (U \ L)` and `Disjoint R (U ∪ L)` for any `L`-absorbing gadget.
- `Papers.arxiv_2310_04138.exists_absorbingGadget_avoiding`,
  `Papers.arxiv_2310_04138.exists_absorbingGadget_avoiding_sdiff`,
  `Papers.arxiv_2310_04138.exists_absorbingGadget_avoiding_of_le`,
  `Papers.arxiv_2310_04138.exists_absorbingGadget_avoiding_le_forty`: robust existence of
  `L`-absorbing gadgets avoiding forbidden vertex sets under minimum-degree bounds, together with
  uniform vertex-count thresholds over bounded `ℓ` (including `ℓ ≤ 40`).
- `Papers.arxiv_2310_04138.isAbsorbingGadget_top_fin_eight`,
  `Papers.arxiv_2310_04138.not_isAbsorbingGadget_bot_fin_eight`: concrete positive and negative
  witnesses for `ℓ = 1` on `Fin 8`.

## Source correspondence

Corresponds to Subsection 5.1 of `colour_patterns_arxiv.tex`:

- `\label{lemma:absgag}` (lines 462–464, 499–501):
  `card_absorbingGadget_verts`, `absorbingGadgetOrdering`,
  `isDegeneracyOrdering_absorbingGadgetOrdering`,
  `exists_degeneracyOrdering_absorbingGadgetGraph`,
  `IsAbsorbingGadget.disjoint_union_sdiff_iff`, `IsAbsorbingGadget.disjoint_union_sdiff`,
  `exists_absorbingGadget_avoiding`, `exists_absorbingGadget_avoiding_sdiff`,
  `exists_absorbingGadget_avoiding_of_le`, `exists_absorbingGadget_avoiding_le_forty`,
  `isAbsorbingGadget_top_fin_eight`, `not_isAbsorbingGadget_bot_fin_eight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04138

open SimpleGraph

/-! ### 1. Explicit 2-Degeneracy Ordering of `F_ℓ` -/

section DegeneracyOrdering

/-- Total number of vertices in `absorbingGadgetGraph ℓ` equals `5 * ℓ + 3`. -/
lemma card_absorbingGadget_verts (ℓ : ℕ) :
    Fintype.card (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ) = 5 * ℓ + 3 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Explicit `2`-degeneracy ordering of `absorbingGadgetGraph ℓ` listing `A` first, then
`b_0, b_1`, then triples `(c_k, b_{3k+3}, b_{3k+4})`, and finally `b_{3k+2}`. -/
def absorbingGadgetOrdering (ℓ : ℕ) :
    Fin (Fintype.card (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ)) ≃
      (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ) :=
  (finCongr (card_absorbingGadget_verts ℓ)).trans
    { toFun := fun t ↦
        if h1 : t.val < ℓ + 1 then
          .inl ⟨t.val, h1⟩
        else if h2 : t.val < ℓ + 3 then
          .inr (.inl ⟨t.val - (ℓ + 1), by omega⟩)
        else if h3 : t.val < 4 * ℓ + 3 then
          if hmod : (t.val - (ℓ + 3)) % 3 = 0 then
            .inr (.inr ⟨(t.val - (ℓ + 3)) / 3, by omega⟩)
          else
            .inr (.inl ⟨t.val - (ℓ + 1), by omega⟩)
        else
          .inr (.inl ⟨3 * (t.val - (4 * ℓ + 3)) + 2, by omega⟩)
      invFun := fun w ↦
        match w with
        | .inl i => ⟨i.val, by omega⟩
        | .inr (.inl j) =>
            if _h2 : j.val % 3 = 2 then
              ⟨4 * ℓ + 3 + j.val / 3, by have := j.isLt; omega⟩
            else
              ⟨ℓ + 1 + j.val, by have := j.isLt; omega⟩
        | .inr (.inr k) => ⟨ℓ + 3 + 3 * k.val, by omega⟩
      left_inv := fun t ↦ by
        have ht := t.isLt
        ext
        dsimp only
        by_cases h1 : t.val < ℓ + 1
        · rw [dite_eq_left_of_eq_true (eq_true h1)]
        · rw [dite_eq_right_of_eq_false (eq_false h1)]
          by_cases h2 : t.val < ℓ + 3
          · rw [dite_eq_left_of_eq_true (eq_true h2)]
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false (by omega))]
            dsimp only; omega
          · rw [dite_eq_right_of_eq_false (eq_false h2)]
            by_cases h3 : t.val < 4 * ℓ + 3
            · rw [dite_eq_left_of_eq_true (eq_true h3)]
              by_cases hmod : (t.val - (ℓ + 3)) % 3 = 0
              · rw [dite_eq_left_of_eq_true (eq_true hmod)]
                dsimp only; omega
              · rw [dite_eq_right_of_eq_false (eq_false hmod)]
                dsimp only
                rw [dite_eq_right_of_eq_false (eq_false (by omega))]
                dsimp only; omega
            · rw [dite_eq_right_of_eq_false (eq_false h3)]
              dsimp only
              rw [dite_eq_left_of_eq_true (eq_true (by omega))]
              dsimp only; omega
      right_inv := fun w ↦ by
        rcases w with i | (j | k)
        · have hi := i.isLt
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hi)]
        · have hj := j.isLt
          dsimp only
          by_cases h2 : j.val % 3 = 2
          · rw [dite_eq_left_of_eq_true (eq_true h2)]
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false (by omega)),
              dite_eq_right_of_eq_false (eq_false (by omega)),
              dite_eq_right_of_eq_false (eq_false (by omega))]
            congr 2; ext; dsimp only; omega
          · rw [dite_eq_right_of_eq_false (eq_false h2)]
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false (by omega))]
            by_cases hlt2 : j.val < 2
            · rw [dite_eq_left_of_eq_true (eq_true (by omega))]
              congr 2; ext; dsimp only; omega
            · rw [dite_eq_right_of_eq_false (eq_false (by omega)),
                dite_eq_left_of_eq_true (eq_true (by omega)),
                dite_eq_right_of_eq_false (eq_false (by omega))]
              congr 2; ext; dsimp only; omega
        · have hk := k.isLt
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_left_of_eq_true (eq_true (by omega)),
            dite_eq_left_of_eq_true (eq_true (by omega))]
          congr 2; ext; dsimp only; omega }

/-- Definitional unfolding of `absorbingGadgetOrdering` evaluated at an index `t`. -/
lemma absorbingGadgetOrdering_def (ℓ : ℕ)
    (t : Fin (Fintype.card (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ))) :
    absorbingGadgetOrdering ℓ t =
      if h1 : t.val < ℓ + 1 then
        .inl ⟨t.val, h1⟩
      else if _h2 : t.val < ℓ + 3 then
        .inr (.inl ⟨t.val - (ℓ + 1), by omega⟩)
      else if _h3 : t.val < 4 * ℓ + 3 then
        if _hmod : (t.val - (ℓ + 3)) % 3 = 0 then
          .inr (.inr ⟨(t.val - (ℓ + 3)) / 3, by omega⟩)
        else
          .inr (.inl ⟨t.val - (ℓ + 1), by omega⟩)
      else
        .inr (.inl ⟨3 * (t.val - (4 * ℓ + 3)) + 2, by
          have := t.isLt; have := card_absorbingGadget_verts ℓ; omega⟩) := by
  simp only [absorbingGadgetOrdering, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply,
    Fin.val_cast]

/-- Position of `.inl i` (`a_i ∈ A`) in `absorbingGadgetOrdering ℓ`. -/
@[simp, grind =]
lemma absorbingGadgetOrdering_symm_inl {ℓ : ℕ} (i : Fin (ℓ + 1)) :
    ((absorbingGadgetOrdering ℓ).symm (.inl i)).val = i.val := by
  have hi := i.isLt
  have hcard := card_absorbingGadget_verts ℓ
  have h : (absorbingGadgetOrdering ℓ).symm (.inl i) = ⟨i.val, by omega⟩ := by
    rw [Equiv.symm_apply_eq, absorbingGadgetOrdering_def]
    rw [dite_eq_left_of_eq_true (eq_true (by dsimp only; omega))]
  rw [h]

private lemma absorbingGadgetOrdering_symm_b {ℓ : ℕ} (j : Fin (3 * ℓ + 2)) :
    ((absorbingGadgetOrdering ℓ).symm (.inr (.inl j))).val =
      if j.val % 3 = 2 then 4 * ℓ + 3 + j.val / 3 else ℓ + 1 + j.val := by
  have hj := j.isLt
  have hcard := card_absorbingGadget_verts ℓ
  by_cases h2 : j.val % 3 = 2
  · simp only [h2, ↓reduceIte]
    have h : (absorbingGadgetOrdering ℓ).symm (.inr (.inl j)) =
        ⟨4 * ℓ + 3 + j.val / 3, by omega⟩ := by
      rw [Equiv.symm_apply_eq, absorbingGadgetOrdering_def]
      rw [dite_eq_right_of_eq_false (eq_false (by dsimp only; omega)),
        dite_eq_right_of_eq_false (eq_false (by dsimp only; omega)),
        dite_eq_right_of_eq_false (eq_false (by dsimp only; omega))]
      congr 2; ext; dsimp only; omega
    rw [h]
  · simp only [h2, ↓reduceIte]
    have h : (absorbingGadgetOrdering ℓ).symm (.inr (.inl j)) = ⟨ℓ + 1 + j.val, by omega⟩ := by
      rw [Equiv.symm_apply_eq, absorbingGadgetOrdering_def]
      rw [dite_eq_right_of_eq_false (eq_false (by dsimp only; omega))]
      by_cases hlt2 : j.val < 2
      · rw [dite_eq_left_of_eq_true (eq_true (by dsimp only; omega))]
        congr 2; ext; dsimp only; omega
      · rw [dite_eq_right_of_eq_false (eq_false (by dsimp only; omega)),
          dite_eq_left_of_eq_true (eq_true (by dsimp only; omega)),
          dite_eq_right_of_eq_false (eq_false (by dsimp only; omega))]
        congr 2; ext; dsimp only; omega
    rw [h]

private lemma absorbingGadgetOrdering_symm_c {ℓ : ℕ} (k : Fin ℓ) :
    ((absorbingGadgetOrdering ℓ).symm (.inr (.inr k))).val = ℓ + 3 + 3 * k.val := by
  have hk := k.isLt
  have hcard := card_absorbingGadget_verts ℓ
  have h : (absorbingGadgetOrdering ℓ).symm (.inr (.inr k)) = ⟨ℓ + 3 + 3 * k.val, by omega⟩ := by
    rw [Equiv.symm_apply_eq, absorbingGadgetOrdering_def]
    rw [dite_eq_right_of_eq_false (eq_false (by dsimp only; omega)),
      dite_eq_right_of_eq_false (eq_false (by dsimp only; omega)),
      dite_eq_left_of_eq_true (eq_true (by dsimp only; omega)),
      dite_eq_left_of_eq_true (eq_true (by dsimp only; omega))]
    congr 2; ext; dsimp only; omega
  rw [h]

/-- An index `i` maps into the initial part `A = Sum.inl '' univ` under
`absorbingGadgetOrdering ℓ` if and only if `i.val < ℓ + 1`. -/
lemma absorbingGadgetOrdering_mem_inl_iff (ℓ : ℕ)
    (i : Fin (Fintype.card (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ))) :
    absorbingGadgetOrdering ℓ i ∈
        (Finset.univ.image Sum.inl :
          Finset (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ)) ↔
      i.val < ℓ + 1 := by
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨a, -, ha⟩
    have ha' := congrArg (fun w ↦ ((absorbingGadgetOrdering ℓ).symm w).val) ha
    rw [Equiv.symm_apply_apply, absorbingGadgetOrdering_symm_inl] at ha'
    omega
  · intro hi
    refine Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
    apply (absorbingGadgetOrdering ℓ).symm.injective
    rw [Equiv.symm_apply_apply]
    ext
    rw [absorbingGadgetOrdering_symm_inl]

private lemma earlier_adj_subset_pair (ℓ : ℕ) (v : Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ) :
    ∃ S : Finset (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ), S.card ≤ 2 ∧
      ∀ u, ((absorbingGadgetOrdering ℓ).symm u).val <
          ((absorbingGadgetOrdering ℓ).symm v).val →
        (absorbingGadgetGraph ℓ).Adj u v → u ∈ S := by
  rcases v with a | (j | k)
  · have ha := a.isLt
    refine ⟨∅, by simp, fun u hlt hadj ↦ ?_⟩
    rw [absorbingGadgetOrdering_symm_inl] at hlt
    rcases u with a' | (j' | k')
    · exact absurd hadj (not_absorbingGadgetGraph_adj_inl_inl a' a)
    · rw [absorbingGadgetOrdering_symm_b] at hlt
      split_ifs at hlt <;> omega
    · exact absurd hadj (not_absorbingGadgetGraph_adj_inr_inr_inl k' a)
  · have hj := j.isLt
    by_cases hmod : j.val % 3 = 2
    · refine ⟨{.inr (.inl ⟨j.val - 1, by omega⟩), .inr (.inl ⟨j.val + 1, by omega⟩)},
        Finset.card_le_two, fun u _ hadj ↦ ?_⟩
      rcases u with a' | (j' | k')
      · rw [absorbingGadgetGraph_adj_inl_inr_inl] at hadj
        omega
      · rw [absorbingGadgetGraph_adj_inr_inl_inr_inl] at hadj
        have hj' := j'.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hjlt : j'.val < j.val
        · left; congr 2; ext; dsimp only; omega
        · right; congr 2; ext; dsimp only; omega
      · rw [absorbingGadgetGraph_adj_inr_inr_inr_inl] at hadj
        omega
    · by_cases hlt3 : j.val < 3
      · refine ⟨{.inl ⟨0, by omega⟩}, by simp, fun u hlt hadj ↦ ?_⟩
        simp only [absorbingGadgetOrdering_symm_b, hmod, ↓reduceIte] at hlt
        rcases u with a' | (j' | k')
        · rw [absorbingGadgetGraph_adj_inl_inr_inl] at hadj
          simp only [Finset.mem_singleton]
          congr 1; ext; dsimp only; omega
        · rw [absorbingGadgetGraph_adj_inr_inl_inr_inl] at hadj
          rw [absorbingGadgetOrdering_symm_b] at hlt
          have hj' := j'.isLt
          split_ifs at hlt <;> omega
        · rw [absorbingGadgetGraph_adj_inr_inr_inr_inl] at hadj
          rw [absorbingGadgetOrdering_symm_c] at hlt
          omega
      · refine ⟨{.inl ⟨j.val / 3, by omega⟩, .inr (.inr ⟨j.val / 3 - 1, by omega⟩)},
          Finset.card_le_two, fun u hlt hadj ↦ ?_⟩
        simp only [absorbingGadgetOrdering_symm_b, hmod, ↓reduceIte] at hlt
        rcases u with a' | (j' | k')
        · rw [absorbingGadgetGraph_adj_inl_inr_inl] at hadj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          left; congr 1; ext; dsimp only; omega
        · rw [absorbingGadgetGraph_adj_inr_inl_inr_inl] at hadj
          rw [absorbingGadgetOrdering_symm_b] at hlt
          have hj' := j'.isLt
          split_ifs at hlt <;> omega
        · rw [absorbingGadgetGraph_adj_inr_inr_inr_inl] at hadj
          rw [absorbingGadgetOrdering_symm_c] at hlt
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; congr 2; ext; dsimp only; omega
  · have hk := k.isLt
    refine ⟨{.inr (.inl ⟨3 * k.val, by omega⟩), .inr (.inl ⟨3 * k.val + 1, by omega⟩)},
      Finset.card_le_two, fun u hlt hadj ↦ ?_⟩
    rw [absorbingGadgetOrdering_symm_c] at hlt
    rcases u with a' | (j' | k')
    · exact absurd hadj (not_absorbingGadgetGraph_adj_inl_inr_inr a' k)
    · rw [absorbingGadgetGraph_adj_inr_inl_inr_inr] at hadj
      rw [absorbingGadgetOrdering_symm_b] at hlt
      have hj' := j'.isLt
      split_ifs at hlt
      · omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hadj with h0 | h1 | h2 | h3
        · left; congr 2; ext; dsimp only; omega
        · right; congr 2; ext; dsimp only; omega
        · omega
        · omega
    · exact absurd hadj (not_absorbingGadgetGraph_adj_inr_inr_inr_inr k' k)

/-- `absorbingGadgetOrdering ℓ` is a `2`-degeneracy ordering of `absorbingGadgetGraph ℓ`. -/
theorem isDegeneracyOrdering_absorbingGadgetOrdering (ℓ : ℕ) :
    (absorbingGadgetGraph ℓ).IsDegeneracyOrdering 2 (absorbingGadgetOrdering ℓ) := by
  rw [isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
  intro i
  obtain ⟨S, hScard, hSmem⟩ := earlier_adj_subset_pair ℓ (absorbingGadgetOrdering ℓ i)
  have hcard :
      ((absorbingGadgetGraph ℓ).earlierNeighborFinset (absorbingGadgetOrdering ℓ) i).card ≤
        S.card := by
    refine Finset.card_le_card_of_injOn (absorbingGadgetOrdering ℓ) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, mem_earlierNeighborFinset] at hj
      refine Finset.mem_coe.mpr (hSmem (absorbingGadgetOrdering ℓ j) ?_ hj.2)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hj.1
    · intro j₁ _ j₂ _ h
      exact (absorbingGadgetOrdering ℓ).injective h
  exact hcard.trans hScard

/-- Existence of a `2`-degeneracy ordering of `absorbingGadgetGraph ℓ` whose initial `ℓ + 1`
vertices form the set `A = Sum.inl '' univ`. -/
theorem exists_degeneracyOrdering_absorbingGadgetGraph (ℓ : ℕ) :
    ∃ ord : Fin (Fintype.card (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ)) ≃
        (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ),
      (absorbingGadgetGraph ℓ).IsDegeneracyOrdering 2 ord ∧
        ∀ i : Fin (Fintype.card (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ)),
          ord i ∈ (Finset.univ.image Sum.inl :
            Finset (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ)) ↔ i.val < ℓ + 1 :=
  ⟨absorbingGadgetOrdering ℓ, isDegeneracyOrdering_absorbingGadgetOrdering ℓ,
    absorbingGadgetOrdering_mem_inl_iff ℓ⟩

end DegeneracyOrdering

/-! ### 2. Robust Existence of Absorbing Gadgets -/

section LemmaAbsGag

/-- For any `L`-absorbing gadget `(L, R, x, y)`, the full gadget vertex set `L ∪ R` avoids `U \ L`
if and only if the gadget body `R` is disjoint from `U ∪ L`. -/
lemma IsAbsorbingGadget.disjoint_union_sdiff_iff {V : Type*} [DecidableEq V] {ℓ : ℕ}
    {G : Fin (4 * ℓ + 2) → SimpleGraph V} {L R U : Finset V} {x y : V}
    (h : IsAbsorbingGadget G L R x y) :
    Disjoint (L ∪ R) (U \ L) ↔ Disjoint R (U ∪ L) := by
  simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · intro hdisj v hvR hvUL
    have hv_notL : v ∉ L := Finset.disjoint_right.mp h.disjoint hvR
    rcases hvUL with hvU | hvL
    · exact hdisj (Or.inr hvR) ⟨hvU, hv_notL⟩
    · exact hv_notL hvL
  · intro hdisj v hvLR ⟨hvU, hv_notL⟩
    rcases hvLR with hvL | hvR
    · exact hv_notL hvL
    · exact hdisj hvR (Or.inl hvU)

/-- If the body `R` of an `L`-absorbing gadget is disjoint from `U ∪ L`, then the full gadget
vertex set `L ∪ R` is disjoint from `U \ L`. -/
lemma IsAbsorbingGadget.disjoint_union_sdiff {V : Type*} [DecidableEq V] {ℓ : ℕ}
    {G : Fin (4 * ℓ + 2) → SimpleGraph V} {L R U : Finset V} {x y : V}
    (h : IsAbsorbingGadget G L R x y) (hR : Disjoint R (U ∪ L)) :
    Disjoint (L ∪ R) (U \ L) :=
  h.disjoint_union_sdiff_iff.mpr hR

private def inlEquiv (ℓ : ℕ) :
    Fin (ℓ + 1) ≃
      ↥(Finset.univ.image Sum.inl : Finset (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ)) where
  toFun i := ⟨.inl i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  invFun x :=
    match hx : x.1 with
    | .inl i => i
    | .inr _ =>
        False.elim (by
          have hmem := x.2
          rw [hx] at hmem
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨_, hc⟩
          exact Sum.inl_ne_inr hc)
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨w, hw⟩
    rcases w with i | r
    · rfl
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨_, hc⟩
      exact (Sum.inl_ne_inr hc).elim

private lemma inlEquiv_symm_inl {ℓ : ℕ}
    (x : ↥(Finset.univ.image Sum.inl : Finset (Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ))) :
    (.inl ((inlEquiv ℓ).symm x) : Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ) = x.1 := by
  rcases x with ⟨_ | r, hw⟩
  · rfl
  · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨_, hc⟩
    exact (Sum.inl_ne_inr hc).elim

/-- Uniform robust existence of absorbing gadgets for bounded `ℓ ≤ M`: for any `M : ℕ` and
`0 < α ≤ 1`, there exists a single threshold `n₀ ≥ 1` such that for every `ℓ ≤ M`, in every graph
collection `G : Fin (4 * ℓ + 2) → SimpleGraph V` on `|V| ≥ n₀` vertices with
`collectionMinDegree G ≥ (1 / 2 + α) * |V|`, every forbidden set `U` of size at most
`α * |V| / 4` and every `L ⊆ V` of size `ℓ + 1` admit an `L`-absorbing gadget `(L, R, x, y)` in
`G` with `Disjoint R (U ∪ L)`. -/
theorem exists_absorbingGadget_avoiding_of_le {M : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ {ℓ : ℕ}, ℓ ≤ M →
        ∀ {V : Type*} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
          ∀ (G : Fin (4 * ℓ + 2) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj],
            (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
              ∀ (U L : Finset V), (U.card : ℝ) ≤ α * Fintype.card V / 4 → L.card = ℓ + 1 →
                ∃ (R : Finset V) (x y : V), Disjoint R (U ∪ L) ∧ IsAbsorbingGadget G L R x y := by
  obtain ⟨n₀, hn₀_gt⟩ := exists_nat_gt (4 * ((5 * M + 3 : ℕ) : ℝ) / α)
  have hn₀_ge1 : 1 ≤ n₀ := by
    have h1 : (1 : ℝ) ≤ 4 * ((5 * M + 3 : ℕ) : ℝ) := by
      have h5 : (1 : ℝ) ≤ ((5 * M + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 5 * M + 3)
      linarith
    have h2 : 4 * ((5 * M + 3 : ℕ) : ℝ) ≤ 4 * ((5 * M + 3 : ℕ) : ℝ) / α :=
      (le_div_iff₀ hα0).mpr (mul_le_of_le_one_right (by positivity) hα1)
    have h3 : (1 : ℝ) < (n₀ : ℝ) := (h1.trans h2).trans_lt hn₀_gt
    exact Nat.le_of_lt (by exact_mod_cast h3)
  refine ⟨n₀, hn₀_ge1, fun {ℓ} hℓM {V} _ _ hnV G _ hdeg U L hU hL ↦ ?_⟩
  let W := Fin (ℓ + 1) ⊕ Fin (3 * ℓ + 2) ⊕ Fin ℓ
  let I : Finset W := Finset.univ.image Sum.inl
  let eL : Fin (ℓ + 1) ≃ ↥L :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL])).symm
  let f : ↥I ↪ V :=
    ((inlEquiv ℓ).symm.trans eL).toEmbedding.trans (Function.Embedding.subtype _)
  have hf_img : Finset.univ.image f = L := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.trans_apply, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨x, rfl⟩
      exact (eL ((inlEquiv ℓ).symm x)).2
    · intro hv
      exact ⟨inlEquiv ℓ (eL.symm ⟨v, hv⟩), by simp⟩
  have hW_bound : (Fintype.card W : ℝ) ≤ α * Fintype.card V / 4 := by
    have hcardW : (Fintype.card W : ℝ) = ((5 * ℓ + 3 : ℕ) : ℝ) := by
      exact_mod_cast card_absorbingGadget_verts ℓ
    have hℓ_le_M : ((5 * ℓ + 3 : ℕ) : ℝ) ≤ ((5 * M + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 5 * ℓ + 3 ≤ 5 * M + 3)
    have h4 : 4 * ((5 * M + 3 : ℕ) : ℝ) / α ≤ (Fintype.card V : ℝ) :=
      hn₀_gt.le.trans (Nat.cast_le.mpr hnV)
    have hmul : 4 * ((5 * M + 3 : ℕ) : ℝ) ≤ α * Fintype.card V := by
      linarith [(div_le_iff₀ hα0).mp h4]
    rw [hcardW]
    linarith
  have hU'_bound : ((U \ L).card : ℝ) ≤ α * Fintype.card V / 4 := by
    have hle : ((U \ L).card : ℝ) ≤ (U.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
    exact hle.trans hU
  have hI_indep : (absorbingGadgetGraph ℓ).IsIndepSet (I : Set W) := by
    intro u hu v hv _ hadj
    simp only [I, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    rcases hu with ⟨i₁, rfl⟩
    rcases hv with ⟨i₂, rfl⟩
    exact not_absorbingGadgetGraph_adj_inl_inl i₁ i₂ hadj
  obtain ⟨ord, hord, hord_init⟩ := exists_degeneracyOrdering_absorbingGadgetGraph ℓ
  have hI_init : ∀ i j : Fin (Fintype.card W), j < i → ord i ∈ I → ord j ∈ I := by
    intro i j hji hi
    have hi' : i.val < ℓ + 1 := (hord_init i).mp hi
    exact (hord_init j).mpr (lt_trans hji hi')
  have hdeg' : (((2 - 1 : ℕ) : ℝ) / 2 + α) * Fintype.card V ≤ collectionMinDegree G := by
    norm_num
    exact hdeg
  obtain ⟨g, hg_emb, hg_pin, hg_avoid⟩ :=
    exists_isPatternEmbedding_of_collectionMinDegree
      G (absorbingGadgetGraph ℓ) (absorbingGadgetColor ℓ) I f (U \ L)
      (k := 2) (ord := ord) (α := α) (by omega) hW_bound hU'_bound hI_indep hI_init hord hdeg'
  have hg_img_L : Finset.univ.image (fun i ↦ g (.inl i)) = L := by
    rw [← hf_img]
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨inlEquiv ℓ i, (hg_pin (inlEquiv ℓ i)).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨(inlEquiv ℓ).symm x, ?_⟩
      rw [inlEquiv_symm_inl x, hg_pin x]
  let R : Finset V := Finset.univ.image (fun r ↦ g (.inr r))
  refine ⟨R, g (.inr (.inl 0)), g (.inr (.inl (Fin.last (3 * ℓ + 1)))), ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvR hvUL
    rcases Finset.mem_image.mp hvR with ⟨r, -, rfl⟩
    have hv_notL : g (.inr r) ∉ L := by
      rw [← hg_img_L]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      exact Sum.inl_ne_inr (g.injective hi)
    have hv_U : g (.inr r) ∈ U := by
      rcases Finset.mem_union.mp hvUL with hUmem | hLmem
      · exact hUmem
      · exact (hv_notL hLmem).elim
    have hv_avoid := hg_avoid (.inr r)
    rw [hf_img] at hv_avoid
    exact hv_avoid (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv_U, hv_notL⟩, hv_notL⟩)
  · have hgag := isAbsorbingGadget_of_isPatternEmbedding hg_emb
    rwa [hg_img_L] at hgag

/-- Robust existence of absorbing gadgets: for any `ℓ : ℕ` and `0 < α ≤ 1`, there exists `n₀ ≥ 1`
such that in every graph collection `G : Fin (4 * ℓ + 2) → SimpleGraph V` on `|V| ≥ n₀` vertices
with `collectionMinDegree G ≥ (1 / 2 + α) * |V|`, for every forbidden set `U` of size at most
`α * |V| / 4` and every `L ⊆ V` of size `ℓ + 1`, there exists an `L`-absorbing gadget
`(L, R, x, y)` in `G` with `Disjoint R (U ∪ L)` (equivalently, `Disjoint (L ∪ R) (U \ L)` by
`IsAbsorbingGadget.disjoint_union_sdiff_iff`). -/
theorem exists_absorbingGadget_avoiding {ℓ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∀ (G : Fin (4 * ℓ + 2) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj],
          (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
            ∀ (U L : Finset V), (U.card : ℝ) ≤ α * Fintype.card V / 4 → L.card = ℓ + 1 →
              ∃ (R : Finset V) (x y : V), Disjoint R (U ∪ L) ∧ IsAbsorbingGadget G L R x y := by
  obtain ⟨n₀, hn₀, hex⟩ := exists_absorbingGadget_avoiding_of_le (M := ℓ) hα0 hα1
  exact ⟨n₀, hn₀, fun hnV ↦ hex le_rfl hnV⟩

/-- Robust existence of absorbing gadgets stated directly in terms of `Disjoint (L ∪ R) (U \ L)`:
for any `ℓ : ℕ` and `0 < α ≤ 1`, there exists `n₀ ≥ 1` such that in every graph collection
`G : Fin (4 * ℓ + 2) → SimpleGraph V` on `|V| ≥ n₀` vertices with
`collectionMinDegree G ≥ (1 / 2 + α) * |V|`, for every `U` with `|U| ≤ α * |V| / 4` and every
`L` of size `ℓ + 1`, there exists an `L`-absorbing gadget whose full vertex set `L ∪ R` avoids
`U \ L`. -/
theorem exists_absorbingGadget_avoiding_sdiff {ℓ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∀ (G : Fin (4 * ℓ + 2) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj],
          (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
            ∀ (U L : Finset V), (U.card : ℝ) ≤ α * Fintype.card V / 4 → L.card = ℓ + 1 →
              ∃ (R : Finset V) (x y : V),
                Disjoint (L ∪ R) (U \ L) ∧ IsAbsorbingGadget G L R x y := by
  obtain ⟨n₀, hn₀, hex⟩ := exists_absorbingGadget_avoiding hα0 hα1
  refine ⟨n₀, hn₀, fun hnV G _ hdeg U L hU hL ↦ ?_⟩
  obtain ⟨R, x, y, hdisj, hgag⟩ := hex hnV G hdeg U L hU hL
  exact ⟨R, x, y, hgag.disjoint_union_sdiff hdisj, hgag⟩

/-- Uniform robust existence of absorbing gadgets across all `ℓ ≤ 40`: a single vertex threshold
`n₀ ≥ 1` suffices simultaneously for every `ℓ ≤ 40`. -/
theorem exists_absorbingGadget_avoiding_le_forty {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ {ℓ : ℕ}, ℓ ≤ 40 →
        ∀ {V : Type*} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
          ∀ (G : Fin (4 * ℓ + 2) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj],
            (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
              ∀ (U L : Finset V), (U.card : ℝ) ≤ α * Fintype.card V / 4 → L.card = ℓ + 1 →
                ∃ (R : Finset V) (x y : V), Disjoint R (U ∪ L) ∧ IsAbsorbingGadget G L R x y :=
  exists_absorbingGadget_avoiding_of_le hα0 hα1

end LemmaAbsGag

/-! ### 3. Concrete Witnesses for `ℓ = 1` on `Fin 8` -/

section Witnesses

private def finEightGadgetEmb : (Fin 2 ⊕ Fin 5 ⊕ Fin 1) ↪ Fin 8 :=
  { toFun := fun w ↦
      match w with
      | .inl i => ⟨i.val, by omega⟩
      | .inr (.inl j) => ⟨j.val + 2, by omega⟩
      | .inr (.inr _) => 7
    inj' := fun w₁ w₂ h ↦ by
      rcases w₁ with i₁ | (j₁ | k₁) <;> rcases w₂ with i₂ | (j₂ | k₂) <;>
        have hv := congrArg Fin.val h <;> simp only at hv
      · congr 1; ext; exact hv
      · omega
      · omega
      · omega
      · congr 2; ext; omega
      · omega
      · omega
      · omega
      · congr 2; ext; omega }

/-- Positive concrete witness for `ℓ = 1`: in the constant collection of `⊤ : SimpleGraph (Fin 8)`
with `6 = 4 * 1 + 2` colors, `L = {0, 1}` and `R = {2, 3, 4, 5, 6, 7}` form an absorbing gadget
with endpoints `x = 2` and `y = 6`. -/
theorem isAbsorbingGadget_top_fin_eight :
    IsAbsorbingGadget (fun _ : Fin (4 * 1 + 2) ↦ (⊤ : SimpleGraph (Fin 8)))
      ({0, 1} : Finset (Fin 8)) ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) 2 6 := by
  have hemb : IsPatternEmbedding (fun _ : Fin (4 * 1 + 2) ↦ (⊤ : SimpleGraph (Fin 8)))
      (absorbingGadgetGraph 1) (absorbingGadgetColor 1) finEightGadgetEmb := by
    rw [isPatternEmbedding_iff]
    intro u v hadj
    rw [top_adj]
    exact fun heq ↦ hadj.ne (finEightGadgetEmb.injective heq)
  have hgag := isAbsorbingGadget_of_isPatternEmbedding hemb
  have hL :
      (Finset.univ.image fun i ↦ finEightGadgetEmb (.inl i)) = ({0, 1} : Finset (Fin 8)) := by
    decide
  have hR : (Finset.univ.image fun r ↦ finEightGadgetEmb (.inr r)) =
      ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) := by
    decide
  have hx : finEightGadgetEmb (.inr (.inl 0)) = 2 := rfl
  have hy : finEightGadgetEmb (.inr (.inl (Fin.last (3 * 1 + 1)))) = 6 := rfl
  rwa [hL, hR, hx, hy] at hgag

/-- Negative concrete witness for `ℓ = 1`: the empty graph collection on `Fin 8` admits no
absorbing gadget for `L = {0, 1}`, `R = {2, 3, 4, 5, 6, 7}` with endpoints `x = 2` and `y = 6`. -/
theorem not_isAbsorbingGadget_bot_fin_eight :
    ¬ IsAbsorbingGadget (fun _ : Fin (4 * 1 + 2) ↦ (⊥ : SimpleGraph (Fin 8)))
      ({0, 1} : Finset (Fin 8)) ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) 2 6 := by
  intro h
  obtain ⟨p, hp, -⟩ := h.exists_path (by decide : (0 : Fin 8) ∈ ({0, 1} : Finset (Fin 8)))
  exact (bot_adj (p 0) (p 1)).mp (hp.adj 0)

end Witnesses

end Papers.arxiv_2310_04138
